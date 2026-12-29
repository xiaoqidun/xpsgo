// Copyright 2026 肖其顿 (XIAO QI DUN)
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
// http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

package xpsgo

import (
	"bytes"
	"context"
	"crypto"
	"crypto/dsa"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/rsa"
	"crypto/sha1"
	"crypto/sha256"
	"crypto/sha512"
	"crypto/subtle"
	"crypto/x509"
	"encoding/asn1"
	"encoding/base64"
	"encoding/binary"
	"encoding/xml"
	"errors"
	"fmt"
	"hash"
	"io"
	"maps"
	"math"
	"math/big"
	"mime"
	"net/url"
	"regexp"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

// signatureMaxCertificates 限制单个签名的候选证书数量，避免无界的解析和公钥验证
const signatureMaxCertificates = 256

// signatureMinDSABits 等常量限制数字签名非对称密钥位宽范围
const (
	signatureMinDSABits = 1024
	signatureMaxKeyBits = 32768
)

// SignatureUnknown 等常量表示数字签名验证结果状态枚举
const (
	// SignatureUnknown 表示尚未完成数字签名状态判断
	SignatureUnknown SignatureStatus = iota
	// SignatureIncompliant 表示签名结构或覆盖范围不合规
	SignatureIncompliant
	// SignatureBroken 表示签名摘要或密码学校验失败
	SignatureBroken
	// SignatureQuestionable 表示签名密码学通过但证书信任或扩展存在疑问
	SignatureQuestionable
	// SignatureValid 表示签名完整且通过验证
	SignatureValid
)

// signatureDefinitionNumber 匹配xs:double的有限数值词法，不套用固定页面实数的额外限制
var signatureDefinitionNumber = regexp.MustCompile(`^[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?$`)

// ErrTrust 表示调用方信任策略未接受签名证书，不表示文档摘要或签名值已经损坏
var ErrTrust = errors.New("signer certificate is not trusted")

// ErrSignature 表示摘要或签名值不匹配，不用于表示证书信任或XPS签名覆盖状态
var ErrSignature = errors.New("signature verification failed")

// signatureParseCertificate 解析X509证书DER字节，供测试观测验签路径解析次数
var signatureParseCertificate = x509.ParseCertificate

// SignatureSignOptions 设置签署标识、请求绑定、声明时间、算法、规范化与可选覆盖，Hash缺省时按密钥类型自动选择
// SpotID非空时须匹配文档SignatureDefinitions中的请求标识并自动用作Signature.Id，若同时提供ID须一致
// PSS非nil且签名器为RSA时采用RSASSA-PSS；SeparateCertificate为true时证书写入独立部件并建立证书关系
// SignCertificateParts在SeparateCertificate为true时按规范可选条款将独立证书部件及证书关系纳入签名清单，默认false以兼容Windows原生签名策略
// ProtectSignatures按类型组覆盖已有及本次签名关系；存在MCE或签署票据时须提供Validate校验原始内容
type SignatureSignOptions struct {
	ID                   string
	SpotID               string
	Time                 time.Time
	Hash                 crypto.Hash
	PSS                  *rsa.PSSOptions
	Canonicalization     string
	InclusiveNamespaces  []string
	SeparateCertificate  bool
	SignCertificateParts bool
	Parts                []string
	ProtectSignatures    bool
	Validate             func(context.Context, PartInfo, []byte) error
}

// SignatureDefinitionPart 保存签署请求及引用它的固定文档，不表示已经存在真实签名
type SignatureDefinitionPart struct {
	Part        PartInfo
	Documents   []string
	Definitions []SignatureDefinition
}

// SignatureDefinition 保存声明的签名位置及签署说明，字符串指针区分省略和空值
// ID为SpotID，不限定为GUID；SignBy保留UTC声明，不用于回溯证书有效性
type SignatureDefinition struct {
	ID              string
	SignerName      *string
	Language        *string
	Spot            *SignatureSpot
	Intent          *string
	SignBy          *string
	SigningLocation *string
}

// SignatureSpot 保存页面URI及位置声明，不访问外部URI或推断签名图形的大小
// 坐标按xs:double解析，可包含非有限值；实际显示前须判断位置是否可用
type SignatureSpot struct {
	PageURI string
	Start   Point
}

// signatureVerifier 保存同一次签名读取及累计处理预算，读取与变换处理分别受包字节上限约束
type signatureVerifier struct {
	graph  *signaturePartGraph
	limits Limits
	work   int64
}

// signatureWorkBudget 以原子计数器在并发摘要验签Worker间共享处理字节配额
type signatureWorkBudget struct {
	remaining atomic.Int64
}

// SignatureSigner 保存公钥签名及调用方证书链策略均已验证的签名者，不表示XPS签名覆盖合规
// 所有证书及链均为独立解析结果，不共享调用方证书池中的可变证书对象
type SignatureSigner struct {
	Certificate *x509.Certificate
	Chains      [][]*x509.Certificate
}

// signatureRetrievalPart 缓存本次证书检索读取的部件及按需解析的XML标识
type signatureRetrievalPart struct {
	data        []byte
	media       string
	root        *xmlElement
	ids         map[string]*xmlElement
	certificate bool
}

// SignatureStatus 表示当前方言签名策略下的判断，零值不表示验证已经完成
type SignatureStatus uint8

// SignatureVerifyOptions 设置公钥、显式证书信任、证书撤销检查回调与调用方理解的MCE扩展命名空间，调用期间不得修改
// PublicKey非nil时直接用该公钥验签而不强制证书链校验；未提供Trust.Roots时不使用系统根
// CheckRevocation非nil时在证书链信任验证通过后对验证链执行外部撤销检查，返回非nil错误视为信任失败
// Namespaces仅声明调用方扩展理解，不为本库渲染器增加对应功能
type SignatureVerifyOptions struct {
	PublicKey       crypto.PublicKey
	Trust           x509.VerifyOptions
	CheckRevocation func(context.Context, []*x509.Certificate) error
	Namespaces      []string
}

// SignatureVerification 保存单份签名的策略判定、密码学、信任及MCE证据，SignatureVerified仅在全部摘要与签名验证后为true
// MatchedCertificate保存证书模式下通过密码学验签的独立证书副本，信任链失败时仍保留
// Signer非nil表示显式证书链策略及可选撤销检查均接受了签名者，不包含可信时间戳结论
type SignatureVerification struct {
	Part               PartInfo
	Status             SignatureStatus
	Coverage           *SignatureCoverage
	SignatureVerified  bool
	MatchedCertificate *x509.Certificate
	Signer             *SignatureSigner
	SignatureError     error
	TrustError         error
	UnknownNamespaces  []SignatureNamespace
}

// PackageSignatureDefinitionStatus 保存单个签署请求槽位的定义来源、绑定签名部件及有效签名满足状态
// Signatures列出所有Signature.Id匹配该SpotID的签名部件，ValidSignatures仅列出其中状态为SignatureValid的签名部件
// Satisfied仅在ValidSignatures非空时为true
type PackageSignatureDefinitionStatus struct {
	DefinitionPart  PartInfo
	Definition      SignatureDefinition
	Signatures      []PartInfo
	ValidSignatures []PartInfo
	Satisfied       bool
}

// PackageSignatureSummary 保存整个XPS包的聚合数字签名验证结果、签署请求槽位满足明细及包级整体签名状态
// HasSignatures为false表示包内不含关联数字签名，此时Status为SignatureUnknown
// AllDefinitionsSatisfied在不存在未满足签署请求槽位时为true，存在未满足槽位时整体Status不会判定为SignatureValid
type PackageSignatureSummary struct {
	Status                  SignatureStatus
	HasSignatures           bool
	AllDefinitionsSatisfied bool
	Signatures              []*SignatureVerification
	Definitions             []PackageSignatureDefinitionStatus
}

// EncodeSignatureDefinitions 将签署请求编码为独立UTF-8部件，不创建数字签名或文档关联
// 模型、字符及预算校验失败不写入输出；底层写入失败可能留下部分字节
// 入参: ctx 取消Context，nil采用Background, output 输出流, definitions 请求列表，不得为空, options 编码选项，nil采用默认值
// 返回: int64 已写字节数, error 模型、资源、取消或输出错误
func EncodeSignatureDefinitions(ctx context.Context, output io.Writer, definitions []SignatureDefinition, options *EncodeOptions) (int64, error) {
	ctx = normalizeContext(ctx)
	if output == nil || len(definitions) == 0 {
		return 0, fmt.Errorf("%w: missing signature definitions or output", ErrInvalid)
	}
	configuration := EncodeOptions{Format: FormatOpenXPS, Limits: DefaultLimits()}
	if options != nil {
		if options.Format != FormatUnknown {
			configuration.Format = options.Format
		}
		configuration.Limits = mergeLimits(configuration.Limits, options.Limits)
	}
	if err := validateLimits(configuration.Limits); err != nil {
		return 0, err
	}
	namespace := formatNamespace(configuration.Format)
	if namespace == "" {
		return 0, fmt.Errorf("%w: signature definition format", ErrInvalid)
	}
	namespace += "/signature-definitions"
	limits := configuration.Limits
	limits.MaxPartBytes = min(limits.MaxPartBytes, limits.MaxMetadataBytes, limits.MaxPackageBytes)
	p := pageEncoder{ns: namespace, limits: limits, ctx: ctx, scope: map[string]string{"": namespace, "xml": xmlNamespace}}
	root, err := p.node("SignatureDefinitions", 1)
	if err != nil {
		return 0, err
	}
	for _, value := range definitions {
		node, err := p.node("SignatureDefinition", 2)
		if err != nil {
			return 0, err
		}
		if err := p.attr(node, "SpotID", strings.Trim(value.ID, " \t\r\n")); err != nil {
			return 0, err
		}
		for _, attribute := range []struct {
			name  xml.Name
			value *string
		}{{xml.Name{Local: "SignerName"}, value.SignerName}, {xml.Name{Space: xmlNamespace, Local: "lang"}, value.Language}} {
			if attribute.value != nil {
				if err := p.attribute(node, attribute.name, *attribute.value); err != nil {
					return 0, err
				}
			}
		}
		if value.Spot != nil {
			spot, err := p.node("SpotLocation", 3)
			if err != nil {
				return 0, err
			}
			for _, attribute := range []struct{ name, value string }{
				{"PageURI", value.Spot.PageURI}, {"StartX", encodeSignatureDefinitionDouble(value.Spot.Start.X)}, {"StartY", encodeSignatureDefinitionDouble(value.Spot.Start.Y)},
			} {
				if err := p.attr(spot, attribute.name, attribute.value); err != nil {
					return 0, err
				}
			}
			node.Children = append(node.Children, spot)
		}
		for _, field := range []struct {
			name  string
			value *string
		}{{"Intent", value.Intent}, {"SignBy", value.SignBy}, {"SigningLocation", value.SigningLocation}} {
			if field.value == nil {
				continue
			}
			child, err := p.node(field.name, 3)
			if err != nil {
				return 0, err
			}
			child.Text = *field.value
			if !xmlTextValid(child.Text) {
				return 0, fmt.Errorf("%w: invalid signature definition text", ErrInvalid)
			}
			size := int64(len(child.Text))
			for _, character := range child.Text {
				if err := checkContext(p.ctx); err != nil {
					return 0, err
				}
				switch character {
				case '&', '\r', '\t', '\n', '\'', '"':
					size += 4
				case '<', '>':
					size += 3
				}
			}
			if err := p.reserve(size); err != nil {
				return 0, err
			}
			node.Children = append(node.Children, child)
		}
		root.Children = append(root.Children, node)
	}
	data, err := createdMarkup(root, limits, p.ctx)
	if err != nil {
		return 0, err
	}
	if _, err := readSignatureDefinitions(data, namespace, limits, p.ctx); err != nil {
		return 0, err
	}
	counted := packageOutput{writer: output, context: p.ctx, limit: limits.MaxPartBytes}
	if _, err := counted.Write(data); err != nil {
		return counted.count, err
	}
	return counted.count, checkContext(p.ctx)
}

// signatureSigningMethod 确定XML签名方法、摘要及RSA-PSS签名参数，不以未知算法替换标准选择
// 入参: public 签名器公钥, hash 摘要选择，零值按密钥类型选择, pss 可选RSA-PSS参数
// 返回: string 签名方法URI, string 摘要方法URI, *SignaturePSSParams PSS参数, crypto.SignerOpts 签名器选项, error 算法或参数错误
func signatureSigningMethod(public crypto.PublicKey, hash crypto.Hash, pss *rsa.PSSOptions) (string, string, *SignaturePSSParams, crypto.SignerOpts, error) {
	method := ""
	switch key := public.(type) {
	case *rsa.PublicKey:
		if pss != nil {
			if err := signatureKey(signatureMethodRSAPSS, key); err != nil {
				return "", "", nil, nil, err
			}
			if pss.Hash != 0 {
				if hash != 0 && hash != pss.Hash {
					return "", "", nil, nil, fmt.Errorf("%w: RSA-PSS hash conflict", ErrInvalid)
				}
				hash = pss.Hash
			}
			if hash == 0 {
				hash = crypto.SHA256
			}
			digest := ""
			switch hash {
			case crypto.SHA1:
				digest = xmlSignatureNamespace + "sha1"
			case crypto.SHA256:
				digest = "http://www.w3.org/2001/04/xmlenc#sha256"
			case crypto.SHA384:
				digest = "http://www.w3.org/2001/04/xmldsig-more#sha384"
			case crypto.SHA512:
				digest = "http://www.w3.org/2001/04/xmlenc#sha512"
			default:
				return "", "", nil, nil, fmt.Errorf("%w: RSA-PSS hash algorithm", ErrUnsupported)
			}
			saltLen := pss.SaltLength
			if saltLen == rsa.PSSSaltLengthAuto || saltLen == rsa.PSSSaltLengthEqualsHash {
				saltLen = hash.Size()
			}
			emLen := (key.N.BitLen() - 1 + 7) / 8
			if saltLen <= 0 || emLen < hash.Size()+2 || saltLen > emLen-hash.Size()-2 {
				return "", "", nil, nil, fmt.Errorf("%w: RSA-PSS salt length", ErrInvalid)
			}
			params := &SignaturePSSParams{DigestMethod: digest, MGFMethod: signatureMethodMGF1, MGFDigest: digest, SaltLength: saltLen, TrailerField: 1}
			return signatureMethodRSAPSS, digest, params, &rsa.PSSOptions{SaltLength: saltLen, Hash: hash}, nil
		}
		if hash == 0 {
			hash = crypto.SHA256
		}
		switch hash {
		case crypto.SHA1:
			method = xmlSignatureNamespace + "rsa-sha1"
		case crypto.SHA256:
			method = "http://www.w3.org/2001/04/xmldsig-more#rsa-sha256"
		case crypto.SHA384:
			method = "http://www.w3.org/2001/04/xmldsig-more#rsa-sha384"
		case crypto.SHA512:
			method = "http://www.w3.org/2001/04/xmldsig-more#rsa-sha512"
		}
	case *ecdsa.PublicKey:
		if pss != nil {
			return "", "", nil, nil, fmt.Errorf("%w: RSA-PSS options require RSA key", ErrInvalid)
		}
		if key == nil || key.Curve == nil {
			return "", "", nil, nil, fmt.Errorf("%w: ECDSA signing key", ErrInvalid)
		}
		if hash == 0 {
			switch key.Curve {
			case elliptic.P256():
				hash = crypto.SHA256
			case elliptic.P384():
				hash = crypto.SHA384
			case elliptic.P521():
				hash = crypto.SHA512
			default:
				return "", "", nil, nil, fmt.Errorf("%w: ECDSA signing curve", ErrUnsupported)
			}
		}
		switch hash {
		case crypto.SHA256:
			method = signatureMethodECDSA256
		case crypto.SHA384:
			method = signatureMethodECDSA384
		case crypto.SHA512:
			method = signatureMethodECDSA512
		}
	case *dsa.PublicKey:
		if pss != nil {
			return "", "", nil, nil, fmt.Errorf("%w: RSA-PSS options require RSA key", ErrInvalid)
		}
		if hash == 0 {
			if key != nil && key.P != nil && key.Q != nil && key.Q.BitLen() == 256 && key.P.BitLen() >= 2048 {
				hash = crypto.SHA256
			} else if key == nil || key.Q == nil || key.Q.BitLen() == 160 {
				hash = crypto.SHA1
			}
		}
		switch hash {
		case crypto.SHA1:
			method = xmlSignatureNamespace + "dsa-sha1"
		case crypto.SHA256:
			method = signatureMethodDSA256
		}
	}
	if method == "" {
		return "", "", nil, nil, fmt.Errorf("%w: document signing key or hash", ErrUnsupported)
	}
	digest, err := signatureMethodHash(method)
	return method, digest, nil, hash, err
}

// signatureSigningCertificates 复制并校验调用方证书，确认存在与签名器匹配且可用于签署的证书
// 入参: input 证书列表, public 签名器公钥, limits 资源上限, ctx 取消Context
// 返回: [][]byte 独立DER列表, error 证书、用途、匹配、资源或取消错误
func signatureSigningCertificates(input []*x509.Certificate, public crypto.PublicKey, limits Limits, ctx context.Context) ([][]byte, error) {
	if len(input) == 0 {
		return nil, fmt.Errorf("%w: signing certificate count", ErrInvalid)
	}
	if len(input) > min(signatureMaxCertificates, limits.MaxPartCount) {
		return nil, fmt.Errorf("%w: signing certificate count", ErrLimit)
	}
	var result [][]byte
	var total int64
	matched := false
	for _, value := range input {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		if value == nil || len(value.Raw) == 0 {
			return nil, fmt.Errorf("%w: missing signing certificate DER", ErrInvalid)
		}
		if int64(len(value.Raw)) > limits.MaxMetadataBytes-total {
			return nil, fmt.Errorf("%w: signing certificate byte budget", ErrLimit)
		}
		der := slices.Clone(value.Raw)
		certificate, err := x509.ParseCertificate(der)
		if err != nil {
			return nil, fmt.Errorf("%w: signing certificate DER: %w", ErrInvalid, err)
		}
		match := false
		if key, ok := certificate.PublicKey.(interface{ Equal(crypto.PublicKey) bool }); ok {
			match = key.Equal(public)
		} else if key, ok := certificate.PublicKey.(*dsa.PublicKey); ok {
			if other, ok := public.(*dsa.PublicKey); ok {
				match = key.P.Cmp(other.P) == 0 && key.Q.Cmp(other.Q) == 0 && key.G.Cmp(other.G) == 0 && key.Y.Cmp(other.Y) == 0
			}
		}
		if match {
			if err := signatureCertificateUsage(certificate); err != nil {
				return nil, err
			}
			matched = true
		}
		total += int64(len(der))
		result = append(result, der)
	}
	if !matched {
		return nil, fmt.Errorf("%w: no certificate matches signing key", ErrInvalid)
	}
	return result, nil
}

// signatureSigningSpot 校验SpotID已在当前包的固定文档SignatureDefinitions中定义
// 入参: reader 当前候选快照, spotID 已规范化的签署请求标识, ctx 取消Context
// 返回: error 请求缺失、关联、模式、资源或取消错误
func signatureSigningSpot(reader *Reader, spotID string, ctx context.Context) error {
	parts, err := reader.SignatureDefinitions(ctx)
	if err != nil {
		return err
	}
	for _, part := range parts {
		for _, definition := range part.Definitions {
			if definition.ID == spotID {
				return nil
			}
		}
	}
	return fmt.Errorf("%w: signature spot ID %q is not defined in document SignatureDefinitions", ErrInvalid, spotID)
}

// signatureSigningOrigin 检查原有签名关联并返回唯一签名源，不改写或移除已有签名
// 入参: reader 当前候选快照, ctx 取消Context
// 返回: string 原有签名源URI，无签名源时为空, error 关联、资源或取消错误
func signatureSigningOrigin(reader *Reader, ctx context.Context) (string, error) {
	if _, err := reader.SignatureParts(ctx); err != nil {
		return "", err
	}
	for key := range reader.pkg.parts {
		if err := ctx.Err(); err != nil {
			return "", err
		}
		if key == strings.ToLower(opcTypesName) {
			continue
		}
		media, err := reader.pkg.contentType(key)
		if err != nil {
			return "", err
		}
		if strings.EqualFold(media, opcSignatureOriginType) {
			return reader.pkg.parts[key].name, nil
		}
	}
	return "", nil
}

// encodeDocumentSignature 编码标准包专用对象，计算原始部件、关系筛选及对象摘要后调用签名器
// 入参: options 签署选项, certificates 独立DER, references 包部件引用, graph 私有读取预算, method 签名URI, digest 摘要URI, pss 可选RSA-PSS参数, signerOpts 签名器选项, signer 外部签名器
// 返回: []byte 完整UTF-8签名XML, error 结构、摘要、签名器、资源或取消错误
func encodeDocumentSignature(options SignatureSignOptions, certificates [][]byte, references []SignatureReference, graph *signaturePartGraph, method, digest string, pss *SignaturePSSParams, signerOpts crypto.SignerOpts, signer crypto.Signer) ([]byte, error) {
	ctx, limits := graph.context, graph.pkg.limits
	root := createdNode(xmlSignatureNamespace, "Signature")
	root.Attr = []xml.Attr{{Name: xml.Name{Local: "xmlns"}, Value: xmlSignatureNamespace}, {Name: xml.Name{Local: "Id"}, Value: options.ID}}
	info := createdNode(xmlSignatureNamespace, "SignedInfo")
	canonicalization := signatureSigningCanonicalNode("CanonicalizationMethod", options.Canonicalization, options.InclusiveNamespaces)
	signatureMethod := signatureSigningMethodNode(method, pss)
	objectReference := signatureSigningNode("Reference", "URI", "#"+url.PathEscape("idPackageObject"))
	objectReference.Attr = append(objectReference.Attr, xml.Attr{Name: xml.Name{Local: "Type"}, Value: xmlSignatureNamespace + "Object"})
	objectReference.Children = []*xmlElement{signatureSigningTransforms([]SignatureTransform{{Algorithm: options.Canonicalization, InclusiveNamespaces: options.InclusiveNamespaces}}), signatureSigningNode("DigestMethod", "Algorithm", digest), signatureSigningText("DigestValue", "AA==")}
	info.Children = []*xmlElement{canonicalization, signatureMethod, objectReference}
	value := signatureSigningText("SignatureValue", "AA==")
	object := signatureSigningNode("Object", "Id", "idPackageObject")
	manifest := createdNode(xmlSignatureNamespace, "Manifest")
	v := signatureVerifier{graph: graph, limits: limits, work: limits.MaxPackageBytes}
	for _, reference := range references {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		reference.DigestMethod = digest
		computed, err := v.computePartDigest(reference)
		if err != nil {
			return nil, &PartError{Part: reference.Part, Err: err}
		}
		node := signatureSigningNode("Reference", "URI", reference.URI)
		if len(reference.Transforms) != 0 {
			node.Children = append(node.Children, signatureSigningTransforms(reference.Transforms))
		}
		node.Children = append(node.Children, signatureSigningNode("DigestMethod", "Algorithm", digest), signatureSigningText("DigestValue", base64.StdEncoding.EncodeToString(computed)))
		manifest.Children = append(manifest.Children, node)
	}
	properties := createdNode(xmlSignatureNamespace, "SignatureProperties")
	property := signatureSigningNode("SignatureProperty", "Id", "idSignatureTime")
	property.Attr = append(property.Attr, xml.Attr{Name: xml.Name{Local: "Target"}, Value: "#" + url.PathEscape(options.ID)})
	stamp := createdNode(opcSignatureNamespace, "SignatureTime")
	stamp.Attr = []xml.Attr{{Name: xml.Name{Local: "xmlns"}, Value: opcSignatureNamespace}}
	format, date := createdNode(opcSignatureNamespace, "Format"), createdNode(opcSignatureNamespace, "Value")
	format.Text, date.Text = "YYYY-MM-DDThh:mm:ssTZD", options.Time.UTC().Format("2006-01-02T15:04:05Z")
	if !signatureTimeValue(format.Text, date.Text) {
		return nil, fmt.Errorf("%w: signing time", ErrInvalid)
	}
	stamp.Children = []*xmlElement{format, date}
	property.Children = []*xmlElement{stamp}
	properties.Children = []*xmlElement{property}
	object.Children = []*xmlElement{manifest, properties}
	if options.SeparateCertificate {
		root.Children = []*xmlElement{info, value, object}
	} else {
		keyInfo := createdNode(xmlSignatureNamespace, "KeyInfo")
		x509Data := createdNode(xmlSignatureNamespace, "X509Data")
		for _, certificate := range certificates {
			if err := ctx.Err(); err != nil {
				return nil, err
			}
			x509Data.Children = append(x509Data.Children, signatureSigningText("X509Certificate", base64.StdEncoding.EncodeToString(certificate)))
		}
		keyInfo.Children = []*xmlElement{x509Data}
		root.Children = []*xmlElement{info, value, keyInfo, object}
	}
	ancestors := []*xmlElement{root}
	canonicalOpts := canonicalXMLOptions{
		limits:    limits,
		maxBytes:  limits.MaxMetadataBytes,
		comments:  false,
		exclusive: signatureCanonicalExclusive(options.Canonicalization),
		version11: options.Canonicalization == signatureCanonical11 || options.Canonicalization == signatureComments11,
		inclusive: signatureInclusiveSet(options.InclusiveNamespaces),
		context:   ctx,
	}
	canonical, err := canonicalXMLElement(ancestors, object, canonicalOpts)
	if err != nil {
		return nil, err
	}
	if err := v.charge(int64(len(canonical))); err != nil {
		return nil, err
	}
	hasher, _, err := signatureHash(digest)
	if err != nil {
		return nil, err
	}
	if err := signatureHashBytes(ctx, hasher, canonical); err != nil {
		return nil, err
	}
	objectReference.Children[len(objectReference.Children)-1].Text = base64.StdEncoding.EncodeToString(hasher.Sum(nil))
	canonicalOpts.comments = signatureCanonicalComments(options.Canonicalization)
	canonical, err = canonicalXMLElement(ancestors, info, canonicalOpts)
	if err != nil {
		return nil, err
	}
	if err := v.charge(int64(len(canonical))); err != nil {
		return nil, err
	}
	hasher.Reset()
	if err := signatureHashBytes(ctx, hasher, canonical); err != nil {
		return nil, err
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	signed, err := signer.Sign(rand.Reader, hasher.Sum(nil), signerOpts)
	if err != nil {
		return nil, fmt.Errorf("signing provider: %w", err)
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if public, ok := signer.Public().(*ecdsa.PublicKey); ok {
		var pair struct {
			R, S *big.Int
		}
		rest, err := asn1.Unmarshal(signed, &pair)
		if err != nil || len(rest) != 0 || pair.R == nil || pair.S == nil || pair.R.Sign() <= 0 || pair.S.Sign() <= 0 || pair.R.Cmp(public.Curve.Params().N) >= 0 || pair.S.Cmp(public.Curve.Params().N) >= 0 {
			return nil, fmt.Errorf("%w: signing provider ECDSA value", ErrSignature)
		}
		nBytes := (public.Curve.Params().BitSize + 7) / 8
		encoded := make([]byte, 2*nBytes)
		pair.R.FillBytes(encoded[:nBytes])
		pair.S.FillBytes(encoded[nBytes:])
		signed = encoded
	}
	if len(signed) > signatureMaxKeyBits/8 || int64(len(signed)) > limits.MaxMetadataBytes {
		return nil, fmt.Errorf("%w: signing provider value size", ErrLimit)
	}
	if err := verifySignatureValueParams(ctx, method, pss, signer.Public(), canonical, signed); err != nil {
		return nil, err
	}
	value.Text = base64.StdEncoding.EncodeToString(signed)
	return signatureSigningMarkup(root, limits, ctx)
}

// signatureSigningCanonicalNode 创建规范化元素并在Exclusive C14N存在前缀列表时附加InclusiveNamespaces子元素
// 入参: name 元素名称, algorithm 规范化算法URI, inclusive 可选前缀列表
// 返回: *xmlElement 独立规范化元素节点
func signatureSigningCanonicalNode(name, algorithm string, inclusive []string) *xmlElement {
	node := signatureSigningNode(name, "Algorithm", algorithm)
	if signatureCanonicalExclusive(algorithm) && len(inclusive) != 0 {
		child := createdNode(signatureExcNamespace, "InclusiveNamespaces")
		child.Attr = []xml.Attr{{Name: xml.Name{Local: "xmlns"}, Value: signatureExcNamespace}, {Name: xml.Name{Local: "PrefixList"}, Value: strings.Join(inclusive, " ")}}
		node.Children = append(node.Children, child)
	}
	return node
}

// signatureSigningMethodNode 创建SignatureMethod元素并在RSA-PSS时编码标准RSAPSSParams参数结构
// 入参: method 签名方法URI, pss 可选RSA-PSS参数
// 返回: *xmlElement 独立签名方法节点
func signatureSigningMethodNode(method string, pss *SignaturePSSParams) *xmlElement {
	node := signatureSigningNode("SignatureMethod", "Algorithm", method)
	if method != signatureMethodRSAPSS || pss == nil {
		return node
	}
	params := createdNode(signaturePSSNamespace, "RSAPSSParams")
	params.Attr = []xml.Attr{{Name: xml.Name{Local: "xmlns"}, Value: signaturePSSNamespace}}
	digestNode := createdNode(xmlSignatureNamespace, "DigestMethod")
	digestNode.Attr = []xml.Attr{{Name: xml.Name{Local: "xmlns"}, Value: xmlSignatureNamespace}, {Name: xml.Name{Local: "Algorithm"}, Value: pss.DigestMethod}}
	mgfNode := createdNode(signaturePSSNamespace, "MaskGenerationFunction")
	mgfNode.Attr = []xml.Attr{{Name: xml.Name{Local: "Algorithm"}, Value: pss.MGFMethod}}
	mgfDigest := createdNode(xmlSignatureNamespace, "DigestMethod")
	mgfDigest.Attr = []xml.Attr{{Name: xml.Name{Local: "xmlns"}, Value: xmlSignatureNamespace}, {Name: xml.Name{Local: "Algorithm"}, Value: pss.MGFDigest}}
	mgfNode.Children = []*xmlElement{mgfDigest}
	saltNode := createdNode(signaturePSSNamespace, "SaltLength")
	saltNode.Text = strconv.Itoa(pss.SaltLength)
	trailerNode := createdNode(signaturePSSNamespace, "TrailerField")
	trailerNode.Text = strconv.Itoa(pss.TrailerField)
	params.Children = []*xmlElement{digestNode, mgfNode, saltNode, trailerNode}
	node.Children = []*xmlElement{params}
	return node
}

// signatureSigningMarkup 单遍紧凑编码自生成签名XML并直接闭合空元素，消除中间编码与词元回扫
// 入参: root 生成节点, limits XML及输出上限, ctx 取消Context
// 返回: []byte UTF-8签名XML, error 编码、资源或取消错误
func signatureSigningMarkup(root *xmlElement, limits Limits, ctx context.Context) ([]byte, error) {
	limit := min(limits.MaxPartBytes, limits.MaxMetadataBytes, limits.MaxPackageBytes)
	var output bytes.Buffer
	counted := packageOutput{writer: &output, context: ctx, limit: limit}
	nodes := 0
	var writeNode func(*xmlElement, int) error
	writeNode = func(node *xmlElement, depth int) error {
		if err := checkContext(ctx); err != nil {
			return err
		}
		nodes++
		if nodes > limits.MaxXMLNodes || depth > limits.MaxXMLDepth {
			return fmt.Errorf("%w: generated XML complexity", ErrLimit)
		}
		if !xmlTextValid(node.Text) || len(node.Children) != 0 && !xmlWhitespace(node.Text) {
			return fmt.Errorf("%w: invalid or ambiguous generated XML text", ErrInvalid)
		}
		if _, err := io.WriteString(&counted, "<"+node.Name.Local); err != nil {
			return err
		}
		for _, attr := range node.Attr {
			if !xmlTextValid(attr.Value) {
				return fmt.Errorf("%w: invalid generated XML attribute", ErrInvalid)
			}
			if _, err := io.WriteString(&counted, " "+attr.Name.Local+`="`); err != nil {
				return err
			}
			if err := xml.EscapeText(&counted, []byte(attr.Value)); err != nil {
				return err
			}
			if _, err := io.WriteString(&counted, `"`); err != nil {
				return err
			}
		}
		if len(node.Children) == 0 && node.Text == "" {
			_, err := io.WriteString(&counted, "/>")
			return err
		}
		if _, err := io.WriteString(&counted, ">"); err != nil {
			return err
		}
		if node.Text != "" {
			if err := xml.EscapeText(&counted, []byte(node.Text)); err != nil {
				return err
			}
		}
		for _, child := range node.Children {
			if err := writeNode(child, depth+1); err != nil {
				return err
			}
		}
		_, err := io.WriteString(&counted, "</"+node.Name.Local+">")
		return err
	}
	if err := writeNode(root, 1); err != nil {
		return nil, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return output.Bytes(), nil
}

// signatureSigningNode 创建XML签名元素及一个无命名空间属性，不手工拼接未转义输入
// 入参: name 元素名称, attribute 属性名称, value 属性值
// 返回: *xmlElement 独立节点
func signatureSigningNode(name, attribute, value string) *xmlElement {
	node := createdNode(xmlSignatureNamespace, name)
	node.Attr = []xml.Attr{{Name: xml.Name{Local: attribute}, Value: value}}
	return node
}

// signatureSigningText 创建XML签名的标量元素，实际字符及预算由编码器检查
// 入参: name 元素名称, text 标量内容
// 返回: *xmlElement 独立节点
func signatureSigningText(name, text string) *xmlElement {
	node := createdNode(xmlSignatureNamespace, name)
	node.Text = text
	return node
}

// signatureSigningTransforms 按顺序构造关系筛选及规范化变换，不补造关系ID或目标模式
// 入参: transforms 已确定的变换
// 返回: *xmlElement 独立变换容器
func signatureSigningTransforms(transforms []SignatureTransform) *xmlElement {
	root := createdNode(xmlSignatureNamespace, "Transforms")
	for _, transform := range transforms {
		node := signatureSigningCanonicalNode("Transform", transform.Algorithm, transform.InclusiveNamespaces)
		for _, kind := range transform.RelationshipTypes {
			filter := createdNode(opcSignatureNamespace, "RelationshipsGroupReference")
			filter.Attr = []xml.Attr{{Name: xml.Name{Local: "xmlns"}, Value: opcSignatureNamespace}, {Name: xml.Name{Local: "SourceType"}, Value: kind}}
			node.Children = append(node.Children, filter)
		}
		for _, id := range transform.RelationshipIDs {
			filter := createdNode(opcSignatureNamespace, "RelationshipReference")
			filter.Attr = []xml.Attr{{Name: xml.Name{Local: "xmlns"}, Value: opcSignatureNamespace}, {Name: xml.Name{Local: "SourceId"}, Value: id}}
			node.Children = append(node.Children, filter)
		}
		root.Children = append(root.Children, node)
	}
	return root
}

// signatureSigningReferences 生成单次签署的完整覆盖引用清单并校验可选额外部件
// 入参: reader 候选快照, options 签署选项, ctx 取消Context
// 返回: []SignatureReference 有序引用, *signaturePartGraph 私有累计读取预算, error 策略、目标、资源或取消错误
func signatureSigningReferences(reader *Reader, options SignatureSignOptions, ctx context.Context) ([]SignatureReference, *signaturePartGraph, error) {
	g := &signaturePartGraph{context: ctx, remaining: reader.limits.MaxPackageBytes}
	pkg := *reader.pkg
	pkg.beforeRead, g.pkg = g.readAllowance, &pkg
	c := signatureCoverageGraph{
		graph: g, format: reader.format, owners: make(map[string]string), parts: make(map[string]bool), required: make(map[string]bool),
		relations: make(map[signatureCoverageKey]SignatureRelationship), modes: make(map[signatureCoverageKey]int), targets: make(map[signatureCoverageKey]string), bySource: make(map[string][]Relationship),
	}
	if err := c.collect(reader); err != nil {
		return nil, nil, err
	}
	if len(options.Parts) > reader.limits.MaxPartCount {
		return nil, nil, fmt.Errorf("%w: optional signed part count", ErrLimit)
	}
	signed := make(map[string]bool, len(c.required)+len(options.Parts))
	for key := range c.required {
		signed[key] = true
	}
	for _, part := range options.Parts {
		if err := ctx.Err(); err != nil {
			return nil, nil, err
		}
		name, err := opcPartName(part)
		if err != nil {
			return nil, nil, err
		}
		key := strings.ToLower(name)
		if !c.parts[key] {
			return nil, nil, fmt.Errorf("%w: part %s is outside document signing policy", ErrInvalid, name)
		}
		signed[key] = true
	}
	var result []SignatureReference
	for _, key := range slices.Sorted(maps.Keys(signed)) {
		media, err := pkg.contentType(key)
		if err != nil {
			return nil, nil, err
		}
		name := pkg.parts[key].name
		if err := signatureSigningXML(g, name, media, signatureSigningTicket(c, key), options.Validate); err != nil {
			return nil, nil, err
		}
		result = append(result, SignatureReference{URI: signatureSigningURI(name, media), Part: name, ContentType: media})
	}
	type signatureRelationGroup struct {
		source string
		typ    string
	}
	totals := make(map[signatureRelationGroup]int)
	included := make(map[signatureRelationGroup][]string)
	for key, relationship := range c.relations {
		if err := ctx.Err(); err != nil {
			return nil, nil, err
		}
		group := signatureRelationGroup{source: key.source, typ: relationship.Relationship.Type}
		totals[group]++
		mode := c.modes[key]
		include := mode == signatureCoverageRequiredPart || mode == signatureCoverageRequiredRelationship || mode == signatureCoverageOptionalPart && signed[c.targets[key]]
		if !include && !(mode == signatureCoverageGroup && options.ProtectSignatures) {
			continue
		}
		included[group] = append(included[group], relationship.Relationship.ID)
	}
	bySource := make(map[string]SignatureTransform)
	addGroupType := func(source, typ string) {
		transform := bySource[source]
		transform.Algorithm = signatureRelationships
		if !slices.Contains(transform.RelationshipTypes, typ) {
			transform.RelationshipTypes = append(transform.RelationshipTypes, typ)
		}
		bySource[source] = transform
	}
	for group, ids := range included {
		if err := ctx.Err(); err != nil {
			return nil, nil, err
		}
		if len(ids) == totals[group] {
			addGroupType(group.source, group.typ)
		} else {
			transform := bySource[group.source]
			transform.Algorithm = signatureRelationships
			transform.RelationshipIDs = append(transform.RelationshipIDs, ids...)
			bySource[group.source] = transform
		}
	}
	ns := formatNamespace(reader.format)
	printTicketRel := ns + "/printticket"
	anyPrintTicket := false
	for key, relationship := range c.relations {
		if relationship.Relationship.Type == printTicketRel && signed[c.targets[key]] {
			anyPrintTicket = true
			break
		}
	}
	for source, owner := range c.owners {
		switch owner {
		case "root":
			addGroupType(source, ns+"/fixedrepresentation")
			addGroupType(source, thumbnailRelationship)
		case "sequence":
			if anyPrintTicket {
				group := signatureRelationGroup{source: source, typ: printTicketRel}
				if totals[group] == 0 || len(included[group]) == totals[group] {
					addGroupType(source, printTicketRel)
				}
			}
		case "document":
			addGroupType(source, ns+"/documentstructure")
			addGroupType(source, ns+"/restricted-font")
			addGroupType(source, ns+"/signature-definitions")
			if anyPrintTicket {
				group := signatureRelationGroup{source: source, typ: printTicketRel}
				if totals[group] == 0 || len(included[group]) == totals[group] {
					addGroupType(source, printTicketRel)
				}
			}
		case "page":
			addGroupType(source, ns+"/required-resource")
			addGroupType(source, ns+"/storyfragments")
			addGroupType(source, thumbnailRelationship)
			if anyPrintTicket {
				group := signatureRelationGroup{source: source, typ: printTicketRel}
				if totals[group] == 0 || len(included[group]) == totals[group] {
					addGroupType(source, printTicketRel)
				}
			}
		}
	}
	for _, source := range slices.Sorted(maps.Keys(bySource)) {
		realSource := source
		if source != "/" {
			if srcName := pkg.parts[source].name; srcName != "" {
				realSource = srcName
			}
		}
		name := createdRelationshipPart(realSource)
		key := strings.ToLower(name)
		existingEntry, exists := pkg.parts[key]
		if exists && existingEntry.name != "" {
			name = existingEntry.name
		}
		transform := bySource[source]
		slices.Sort(transform.RelationshipTypes)
		slices.Sort(transform.RelationshipIDs)
		if exists {
			if err := signatureSigningXML(g, name, opcRelsType, false, options.Validate); err != nil {
				return nil, nil, err
			}
		}
		result = append(result, SignatureReference{URI: signatureSigningURI(name, opcRelsType), Part: name, ContentType: opcRelsType, Transforms: []SignatureTransform{transform, {Algorithm: options.Canonicalization, InclusiveNamespaces: slices.Clone(options.InclusiveNamespaces)}}})
	}
	if err := ctx.Err(); err != nil {
		return nil, nil, err
	}
	return result, g, nil
}

// signatureSigningURI 按OPC引用语法保留内容类型的斜杠，只转义URI所需字符而不按表单查询处理加号
// 入参: part 部件URI, media 声明内容类型
// 返回: string 含ContentType的签名引用
func signatureSigningURI(part, media string) string {
	return part + "?ContentType=" + strings.ReplaceAll(url.PathEscape(media), "%2F", "/")
}

// signatureSigningTicket 判断所选目标是否具有当前方言的票据关联或标准打印票据媒体类型，不猜测私有票据
// 入参: graph 覆盖图, part 规范化的小写部件键
// 返回: bool 是否需要调用方声明完整理解票据
func signatureSigningTicket(graph signatureCoverageGraph, part string) bool {
	for key, target := range graph.targets {
		if target == part && graph.relations[key].Relationship.Type == formatNamespace(graph.format)+"/printticket" {
			return true
		}
	}
	media, _ := graph.graph.pkg.contentType(part)
	known, capabilities := printResourceMedia(media)
	return known && !capabilities
}

// signatureSigningXML 检查XML编码及MCE存在性，需要扩展或票据理解时将独立字节交由校验器确认
// 入参: graph 私有读取预算, part 部件URI, media 内容类型, ticket 是否为票据, validate 调用方完整理解校验器
// 返回: error XML、理解策略、校验器、资源或取消错误
func signatureSigningXML(graph *signaturePartGraph, part, media string, ticket bool, validate func(context.Context, PartInfo, []byte) error) error {
	typeName, _, err := mime.ParseMediaType(media)
	if err != nil {
		return fmt.Errorf("%w: signed part media: %w", ErrInvalid, err)
	}
	xmlPart := compositionXML(typeName)
	if !xmlPart && !ticket {
		return graph.context.Err()
	}
	key := strings.ToLower(part)
	limit := signaturePartByteLimit(part, typeName, graph.pkg.limits)
	if ticket {
		limit = min(limit, graph.pkg.limits.MaxMetadataBytes)
	}
	data, err := graph.pkg.readItemsContext(graph.context, key, limit)
	if err != nil {
		return &PartError{Part: part, Err: err}
	}
	compatibility := false
	if xmlPart {
		_, err = decodeXMLVisit(data, graph.pkg.limits, func(token xml.Token, node *xmlElement) error {
			if err := graph.context.Err(); err != nil {
				return err
			}
			if _, start := token.(xml.StartElement); start {
				for _, attribute := range node.Attr {
					if (attribute.Name.Space == xmlnsNamespace || attribute.Name == (xml.Name{Local: "xmlns"})) && attribute.Value == mcNamespace {
						compatibility = true
					}
				}
			}
			return nil
		})
		if err != nil {
			return &PartError{Part: part, Err: err}
		}
	}
	if validate == nil {
		if compatibility || ticket {
			return &PartError{Part: part, Err: fmt.Errorf("%w: signing requires complete MCE or PrintTicket understanding", ErrUnsupported)}
		}
		return graph.context.Err()
	}
	if err := validate(graph.context, PartInfo{Name: part, ContentType: media, Size: int64(len(data))}, slices.Clone(data)); err != nil {
		return &PartError{Part: part, Err: err}
	}
	return graph.context.Err()
}

// signatureSigningMutableXML 在修改签名源关联前检查原始MCE，避免重建关系后漏掉理解要求
// 入参: reader 原始候选快照, origin 已有签名源URI，空值表示尚未创建, validate 原始内容校验器, ctx 取消Context
// 返回: error 理解策略、校验器、资源或取消错误
func signatureSigningMutableXML(reader *Reader, origin string, validate func(context.Context, PartInfo, []byte) error, ctx context.Context) error {
	graph := &signaturePartGraph{context: ctx, remaining: reader.limits.MaxPackageBytes}
	pkg := *reader.pkg
	pkg.beforeRead, graph.pkg = graph.readAllowance, &pkg
	parts := []string{"/_rels/.rels"}
	if origin != "" {
		name := createdRelationshipPart(origin)
		if entry, exists := pkg.parts[strings.ToLower(name)]; exists {
			parts = append(parts, entry.name)
		}
	}
	for _, part := range parts {
		if err := signatureSigningXML(graph, part, opcRelsType, false, validate); err != nil {
			return err
		}
	}
	return ctx.Err()
}

// readSignatureDefinitions 检查两套正式模式共有的顺序、标识及字段规则，不截断签署意图
// 入参: data XML字节, namespace 对应格式命名空间, limits XML上限, ctx 取消Context
// 返回: []SignatureDefinition 独立请求, error XML、模式、资源或取消错误
func readSignatureDefinitions(data []byte, namespace string, limits Limits, ctx context.Context) ([]SignatureDefinition, error) {
	if int64(len(data)) > min(limits.MaxMetadataBytes, limits.MaxPartBytes, limits.MaxPackageBytes) {
		return nil, fmt.Errorf("%w: signature definition bytes", ErrLimit)
	}
	root, content, err := decodeXMLContent(data, limits, ctx)
	if err != nil {
		return nil, err
	}
	processor := compatibilityProcessor{understood: map[string]bool{namespace: true, mcNamespace: true, xmlNamespace: true}, content: content.nodes, context: ctx}
	fragment, err := processor.element(root, compatibilityScope{})
	if err != nil {
		return nil, err
	}
	if len(fragment.elements) != 1 || !xmlWhitespace(fragment.text) {
		return nil, fmt.Errorf("%w: signature definition root", ErrInvalid)
	}
	root = fragment.elements[0]
	if root.Name != (xml.Name{Space: namespace, Local: "SignatureDefinitions"}) || len(root.Children) == 0 {
		return nil, fmt.Errorf("%w: signature definition root or empty requests", ErrInvalid)
	}
	if _, err := structureAttributes(root, namespace); err != nil {
		return nil, err
	}
	ids := make(map[string]bool)
	var result []SignatureDefinition
	for _, node := range root.Children {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		definition, err := parseSignatureDefinition(node, namespace)
		if err != nil {
			return nil, err
		}
		if ids[definition.ID] {
			return nil, fmt.Errorf("%w: duplicate signature spot ID", ErrInvalid)
		}
		ids[definition.ID] = true
		result = append(result, definition)
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return result, nil
}

// parseSignatureDefinition 读取单个签署请求，严格区分字符串、XML标识、UTC期限与位置数值
// 入参: node 已完成MCE的请求节点, namespace 格式命名空间
// 返回: SignatureDefinition 请求, error 模式或值错误
func parseSignatureDefinition(node *xmlElement, namespace string) (SignatureDefinition, error) {
	var result SignatureDefinition
	if node.Name.Local != "SignatureDefinition" {
		return result, fmt.Errorf("%w: expected signature definition", ErrInvalid)
	}
	attrs, err := structureAttributes(node, namespace, "SpotID", "SignerName", "xml:lang")
	if err != nil {
		return result, err
	}
	result.ID = strings.Trim(attrs["SpotID"], " \t\r\n")
	if !xmlNCName(result.ID) {
		return result, fmt.Errorf("%w: signature spot XML ID", ErrInvalid)
	}
	result.SignerName = structureString(attrs, "SignerName")
	result.Language, err = structureLanguage(attrs, false)
	if err != nil {
		return result, err
	}
	order := 0
	for _, child := range node.Children {
		rank := 0
		switch child.Name.Local {
		case "SpotLocation":
			rank = 1
		case "Intent":
			rank = 2
		case "SignBy":
			rank = 3
		case "SigningLocation":
			rank = 4
		}
		if rank <= order || len(child.Children) != 0 {
			return result, fmt.Errorf("%w: signature definition child order or content", ErrInvalid)
		}
		order = rank
		if rank == 1 {
			attrs, err := structureAttributes(child, namespace, "PageURI", "StartX", "StartY")
			if err != nil {
				return result, err
			}
			page, present := attrs["PageURI"]
			pageURI := structureURI(page)
			if !present || pageURI == "" || !uriReference(pageURI) {
				return result, fmt.Errorf("%w: invalid or missing signature spot page URI", ErrInvalid)
			}
			x, err := signatureDefinitionDouble(attrs["StartX"])
			if err != nil {
				return result, err
			}
			y, err := signatureDefinitionDouble(attrs["StartY"])
			if err != nil {
				return result, err
			}
			result.Spot = &SignatureSpot{PageURI: pageURI, Start: Point{x, y}}
			continue
		}
		copy := *child
		copy.Text = ""
		if _, err := structureAttributes(&copy, namespace); err != nil {
			return result, err
		}
		value := child.Text
		switch rank {
		case 2:
			result.Intent = &value
		case 3:
			value = strings.Trim(value, " \t\r\n")
			tIndex := strings.IndexByte(value, 'T')
			if !strings.HasSuffix(value, "Z") || !xmlDateValue(value, true) || value[0] == '-' || tIndex < 10 || value[tIndex+1:tIndex+3] == "24" {
				return result, fmt.Errorf("%w: signature deadline requires UTC dateTime", ErrInvalid)
			}
			result.SignBy = &value
		case 4:
			result.SigningLocation = &value
		}
	}
	return result, nil
}

// signatureDefinitionDouble 按xs:double解析位置声明，保留特殊值和浮点范围溢出的结果
// 入参: value 数值词法
// 返回: float64 双精度值, error 非法词法错误
func signatureDefinitionDouble(value string) (float64, error) {
	value = strings.Trim(value, " \t\r\n")
	switch value {
	case "INF":
		return math.Inf(1), nil
	case "-INF":
		return math.Inf(-1), nil
	case "NaN":
		return math.NaN(), nil
	}
	if !signatureDefinitionNumber.MatchString(value) {
		return 0, fmt.Errorf("%w: signature spot double", ErrInvalid)
	}
	result, err := strconv.ParseFloat(value, 64)
	if err != nil && !errors.Is(err, strconv.ErrRange) {
		return 0, fmt.Errorf("%w: signature spot double: %w", ErrInvalid, err)
	}
	return result, nil
}

// encodeSignatureDefinitionDouble 输出xs:double词法，保留符号零与非有限声明
// 入参: value 位置声明
// 返回: string XML双精度数值
func encodeSignatureDefinitionDouble(value float64) string {
	if math.IsNaN(value) {
		return "NaN"
	}
	if math.IsInf(value, 1) {
		return "INF"
	}
	if math.IsInf(value, -1) {
		return "-INF"
	}
	return strconv.FormatFloat(value, 'g', -1, 64)
}

// signatureTransformsCacheKey 将有序变换链序列化为无碰撞规范缓存键，用于跨签名共享摘要与关系规范化结果
// 入参: transforms 引用声明的有序变换切片
// 返回: string 规范化缓存键
func signatureTransformsCacheKey(transforms []SignatureTransform) string {
	if len(transforms) == 0 {
		return ""
	}
	var b strings.Builder
	for _, tr := range transforms {
		b.WriteString(tr.Algorithm)
		b.WriteByte('\x01')
		for _, inc := range tr.InclusiveNamespaces {
			b.WriteString(inc)
			b.WriteByte('\x02')
		}
		b.WriteByte('\x03')
		for _, id := range tr.RelationshipIDs {
			b.WriteString(id)
			b.WriteByte('\x02')
		}
		b.WriteByte('\x03')
		for _, typ := range tr.RelationshipTypes {
			b.WriteString(typ)
			b.WriteByte('\x02')
		}
		b.WriteByte('\x00')
	}
	return b.String()
}

// computePartDigestStateless 计算单个包部件引用在指定Context与共享配额扣减回调下的实际摘要，支持并发与跨签名共享缓存
// 入参: ctx 取消Context, graph 共享签名图与缓存, limits 校验上限, charge 共享工作字节配额扣减回调, reference 已校验包部件引用
// 返回: []byte 实际摘要字节, error 读取、算法、变换、预算或取消错误
func computePartDigestStateless(ctx context.Context, graph *signaturePartGraph, limits Limits, charge func(context.Context, int64) error, reference SignatureReference) ([]byte, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	h, _, err := signatureHash(reference.DigestMethod)
	if err != nil {
		return nil, err
	}
	partKey := strings.ToLower(reference.Part)
	trKey := signatureTransformsCacheKey(reference.Transforms)
	digestKey := signatureDigestKey{part: partKey, digestMethod: reference.DigestMethod, transformKey: trKey}
	if graph.cache != nil {
		graph.cache.mu.Lock()
		cached, ok := graph.cache.digests[digestKey]
		graph.cache.mu.Unlock()
		if ok {
			if err := charge(ctx, cached.work); err != nil {
				return nil, err
			}
			return cached.digest, nil
		}
	}
	if len(reference.Transforms) == 0 {
		size, err := graph.pkg.partSize(partKey)
		if err != nil {
			return nil, err
		}
		if size > uint64(math.MaxInt64) {
			return nil, fmt.Errorf("%w: signature part digest work", ErrLimit)
		}
		work := int64(size)
		if err := charge(ctx, work); err != nil {
			return nil, err
		}
		media, _, _ := mime.ParseMediaType(reference.ContentType)
		if err := signatureHashPartAndMCE(ctx, graph.pkg, reference.Part, media, h, graph.cache, limits); err != nil {
			return nil, err
		}
		digest := h.Sum(nil)
		if graph.cache != nil {
			graph.cache.mu.Lock()
			graph.cache.digests[digestKey] = signatureDigestCacheEntry{digest: digest, work: work}
			graph.cache.mu.Unlock()
		}
		return digest, nil
	}
	relsKey := signatureRelsKey{part: partKey, transformKey: trKey}
	var transformed []byte
	var work int64
	relsHit := false
	if graph.cache != nil {
		graph.cache.mu.Lock()
		if cached, ok := graph.cache.rels[relsKey]; ok {
			transformed, work, relsHit = cached.data, cached.work, true
		}
		graph.cache.mu.Unlock()
	}
	if relsHit {
		if err := charge(ctx, work); err != nil {
			return nil, err
		}
	} else {
		media, _, err := mime.ParseMediaType(reference.ContentType)
		if err != nil {
			return nil, fmt.Errorf("%w: signed part media: %w", ErrInvalid, err)
		}
		limit := signaturePartByteLimit(reference.Part, media, limits)
		data, err := graph.pkg.readItemsContext(ctx, partKey, limit)
		if err != nil {
			if errors.Is(err, ErrNotFound) && signatureReferenceHasRelationshipTransform(reference) {
				data = []byte(opcEmptyRelationshipsXML)
			} else {
				return nil, err
			}
		}
		for _, transform := range reference.Transforms {
			step := int64(len(data))
			if err := charge(ctx, step); err != nil {
				return nil, err
			}
			if step > math.MaxInt64-work {
				return nil, fmt.Errorf("%w: signature processing byte budget", ErrLimit)
			}
			work += step
			if transform.Algorithm == signatureRelationships {
				data, err = signatureRelationshipXML(data, transform, limits, ctx)
			} else {
				if !signatureCanonicalMethod(transform.Algorithm) {
					return nil, fmt.Errorf("%w: signature canonicalization algorithm", ErrUnsupported)
				}
				data, err = signatureCanonicalXML(data, signatureCanonicalOptions{
					limits:    limits,
					maxBytes:  limit,
					algorithm: transform.Algorithm,
					comments:  signatureCanonicalComments(transform.Algorithm),
					inclusive: signatureInclusiveSet(transform.InclusiveNamespaces),
					context:   ctx,
				})
			}
			if err != nil {
				return nil, err
			}
		}
		transformed = data
		if graph.cache != nil {
			graph.cache.mu.Lock()
			graph.cache.rels[relsKey] = signatureRelsCacheEntry{data: transformed, work: work}
			graph.cache.mu.Unlock()
		}
	}
	finalStep := int64(len(transformed))
	if err := charge(ctx, finalStep); err != nil {
		return nil, err
	}
	if finalStep > math.MaxInt64-work {
		return nil, fmt.Errorf("%w: signature processing byte budget", ErrLimit)
	}
	totalWork := work + finalStep
	if err := signatureHashBytes(ctx, h, transformed); err != nil {
		return nil, err
	}
	digest := h.Sum(nil)
	if graph.cache != nil {
		graph.cache.mu.Lock()
		graph.cache.digests[digestKey] = signatureDigestCacheEntry{digest: digest, work: totalWork}
		graph.cache.mu.Unlock()
	}
	return digest, nil
}

// signatureDigestMatch 按固定时序比较摘要字节，错误中保留引用位置但不输出原始内容
// 入参: digest 实际摘要, reference 声明摘要及引用
// 返回: error 摘要不匹配错误
func signatureDigestMatch(digest []byte, reference SignatureReference) error {
	if subtle.ConstantTimeCompare(digest, reference.Digest) != 1 {
		return fmt.Errorf("%w: digest for %s", ErrSignature, reference.URI)
	}
	return nil
}

// signatureTrustOptions 复制调用方证书池与用途，未提供根时使用空池，不读取系统证书库
// 入参: options 信任参数，调用期间不得修改
// 返回: x509.VerifyOptions 本次验证专用参数
func signatureTrustOptions(options x509.VerifyOptions) x509.VerifyOptions {
	if options.Roots == nil {
		options.Roots = x509.NewCertPool()
	} else {
		options.Roots = options.Roots.Clone()
	}
	if options.Intermediates == nil {
		options.Intermediates = x509.NewCertPool()
	} else {
		options.Intermediates = options.Intermediates.Clone()
	}
	options.KeyUsages = slices.Clone(options.KeyUsages)
	if len(options.KeyUsages) == 0 {
		options.KeyUsages = []x509.ExtKeyUsage{x509.ExtKeyUsageAny}
	}
	return options
}

// verifySignatureSignerWithRevocation 在完成摘要、包内证书匹配与显式证书链信任验证后执行可选证书撤销回调
// 入参: info 同次读取的声明, data 原始签名XML, graph 私有读取预算, limits 处理上限, options 独立信任参数, checkRevocation 可选证书链撤销检查回调
// 返回: *SignatureSigner 已信任签名者, *x509.Certificate 通过密码学验签的独立证书副本, bool 签名值是否曾由包内证书或公钥验证, error 数据、密码学、信任、能力、资源或取消错误
func verifySignatureSignerWithRevocation(info *SignatureInfo, data []byte, graph *signaturePartGraph, limits Limits, options x509.VerifyOptions, checkRevocation func(context.Context, []*x509.Certificate) error) (*SignatureSigner, *x509.Certificate, bool, error) {
	ctx := graph.context
	certificates, err := loadSignatureCertificates(info, graph)
	if err != nil {
		return nil, nil, false, err
	}
	v := signatureVerifier{graph: graph, limits: limits, work: limits.MaxPackageBytes}
	canonical, err := v.prepare(info, data)
	if err != nil {
		return nil, nil, false, err
	}
	if len(certificates) == 0 {
		verified, signatureMismatch, keyCapErr, err := verifySignaturePublicKeys(ctx, info, canonical)
		if err != nil {
			return nil, nil, false, err
		}
		if verified {
			return nil, nil, true, fmt.Errorf("%w: no document signer certificates", ErrTrust)
		}
		if signatureMismatch {
			return nil, nil, false, fmt.Errorf("%w: no key value matches the signature value", ErrSignature)
		}
		if keyCapErr != nil {
			return nil, nil, false, keyCapErr
		}
		return nil, nil, false, fmt.Errorf("%w: no document signer certificates", ErrTrust)
	}
	localCerts := make(map[*x509.Certificate]bool, len(certificates))
	for _, certificate := range certificates {
		localCerts[certificate] = true
		options.Intermediates.AddCert(certificate)
	}
	var trustError error
	var capabilityError error
	var matchedCert *x509.Certificate
	matched := false
	signatureMismatch := false
	for _, certificate := range certificates {
		if err := ctx.Err(); err != nil {
			return nil, nil, false, err
		}
		if err := signatureKey(info.Method, certificate.PublicKey); err != nil {
			if errors.Is(err, ErrInvalid) {
				continue
			}
			capabilityError = err
			continue
		}
		if err := verifySignatureValueParams(ctx, info.Method, info.PSS, certificate.PublicKey, canonical, info.Value); err != nil {
			if errors.Is(err, ErrSignature) {
				signatureMismatch = true
				continue
			}
			if errors.Is(err, ErrUnsupported) || errors.Is(err, ErrLimit) {
				capabilityError = err
				continue
			}
			return nil, nil, false, err
		}
		matched = true
		if matchedCert == nil {
			matchedCert = certificate
		}
		if err := signatureCertificateUsage(certificate); err != nil {
			trustError = err
			continue
		}
		chains, err := certificate.Verify(options)
		if err != nil {
			trustError = fmt.Errorf("%w: %w", ErrTrust, err)
			continue
		}
		if err := ctx.Err(); err != nil {
			return nil, nil, true, err
		}
		if checkRevocation != nil {
			var validChains [][]*x509.Certificate
			var revocationErr error
			for _, chain := range chains {
				if err := ctx.Err(); err != nil {
					return nil, nil, true, err
				}
				chainCopy, err := cloneSignatureCertificateChain(ctx, chain)
				if err != nil {
					return nil, nil, true, err
				}
				if err := checkRevocation(ctx, chainCopy); err != nil {
					if errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
						return nil, nil, true, err
					}
					if ctxErr := ctx.Err(); ctxErr != nil {
						return nil, nil, true, ctxErr
					}
					if revocationErr == nil {
						if errors.Is(err, ErrTrust) {
							revocationErr = err
						} else {
							revocationErr = fmt.Errorf("%w: certificate revocation: %w", ErrTrust, err)
						}
					}
					continue
				}
				validChains = append(validChains, chain)
			}
			if len(validChains) == 0 {
				trustError = revocationErr
				continue
			}
			chains = validChains
		}
		signer, err := buildSignatureSigner(ctx, certificate, chains, localCerts)
		if err != nil {
			return nil, nil, true, err
		}
		matchedCopy, err := copySignatureCertificate(certificate)
		if err != nil {
			return nil, nil, true, err
		}
		return signer, matchedCopy, true, nil
	}
	if matched && trustError != nil {
		return nil, matchedCert, true, trustError
	}
	if len(info.PublicKeys) != 0 {
		verified, keyMismatch, keyCapErr, err := verifySignaturePublicKeys(ctx, info, canonical)
		if err != nil {
			return nil, nil, false, err
		}
		if verified {
			return nil, nil, true, fmt.Errorf("%w: no matching signer certificate", ErrTrust)
		}
		signatureMismatch = signatureMismatch || keyMismatch
		if capabilityError == nil && keyCapErr != nil {
			capabilityError = keyCapErr
		}
	}
	if signatureMismatch {
		return nil, nil, false, fmt.Errorf("%w: no certificate matches the signature value", ErrSignature)
	}
	if capabilityError != nil {
		return nil, nil, false, capabilityError
	}
	return nil, nil, false, fmt.Errorf("%w: no certificate matches the signature value", ErrSignature)
}

// cloneSignatureCertificateChain 通过DER重解析深拷贝单条验证证书链，避免外部撤销回调修改内部或证书池对象
// 入参: ctx 取消Context, chain 已验证的证书链
// 返回: []*x509.Certificate 独立证书链副本, error 取消或证书重解析错误
func cloneSignatureCertificateChain(ctx context.Context, chain []*x509.Certificate) ([]*x509.Certificate, error) {
	result := make([]*x509.Certificate, 0, len(chain))
	for _, item := range chain {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		copied, err := copySignatureCertificate(item)
		if err != nil {
			return nil, err
		}
		result = append(result, copied)
	}
	return result, checkContext(ctx)
}

// verifySignaturePublicKeys 依次使用KeyInfo解析出的公钥尝试验证签名值，区分密码学通过、不匹配与能力错误
// 入参: ctx 取消Context, info 已解析签名声明, canonical 规范化SignedInfo字节
// 返回: bool 是否有公钥验证通过, bool 是否存在签名值不匹配, error 能力或上限错误, error 取消或其他致命错误
func verifySignaturePublicKeys(ctx context.Context, info *SignatureInfo, canonical []byte) (bool, bool, error, error) {
	var keyCapErr error
	signatureMismatch := false
	for _, key := range info.PublicKeys {
		if err := ctx.Err(); err != nil {
			return false, false, nil, err
		}
		if err := signatureKey(info.Method, key); err != nil {
			if !errors.Is(err, ErrInvalid) {
				keyCapErr = err
			}
			continue
		}
		if err := verifySignatureValueParams(ctx, info.Method, info.PSS, key, canonical, info.Value); err != nil {
			if errors.Is(err, ErrSignature) {
				signatureMismatch = true
				continue
			}
			if errors.Is(err, ErrUnsupported) || errors.Is(err, ErrLimit) {
				keyCapErr = err
				continue
			}
			return false, false, nil, err
		}
		return true, false, nil, nil
	}
	return false, signatureMismatch, keyCapErr, nil
}

// loadSignatureCertificates 优先使用KeyInfo已指定的证书，合并重复DER，损坏证书不触发来源回退
// 入参: info 本次签名声明, graph 本次关联读取及预算
// 返回: []*x509.Certificate 独立证书, error 编码、读取、预算或取消错误
func loadSignatureCertificates(info *SignatureInfo, graph *signaturePartGraph) ([]*x509.Certificate, error) {
	limit := min(signatureMaxCertificates, graph.pkg.limits.MaxPartCount)
	data := info.Certificates
	if len(data) > limit {
		return nil, fmt.Errorf("%w: KeyInfo signer certificate count", ErrLimit)
	}
	if len(data) == 0 {
		parts, err := graph.certificates(info.Part.Name)
		if err != nil {
			return nil, err
		}
		if len(parts) > limit {
			return nil, fmt.Errorf("%w: signer certificate part count", ErrLimit)
		}
		for _, part := range parts {
			der, err := graph.pkg.readItemsContext(graph.context, strings.ToLower(part.Name), min(graph.pkg.limits.MaxMetadataBytes, graph.pkg.limits.MaxPartBytes))
			if err != nil {
				return nil, &PartError{Part: part.Name, Err: err}
			}
			data = append(data, der)
		}
	}
	seen := make(map[[32]byte]bool)
	result := make([]*x509.Certificate, 0, len(data))
	for _, der := range data {
		if err := graph.context.Err(); err != nil {
			return nil, err
		}
		if len(der) == 0 {
			return nil, fmt.Errorf("%w: empty signer certificate DER", ErrInvalid)
		}
		key := sha256.Sum256(der)
		if seen[key] {
			continue
		}
		certificate := graph.certs[key]
		if certificate != nil {
			delete(graph.certs, key)
		} else {
			var err error
			certificate, err = signatureParseCertificate(bytes.Clone(der))
			if err != nil {
				return nil, fmt.Errorf("%w: signer certificate DER: %w", ErrInvalid, err)
			}
		}
		seen[key] = true
		result = append(result, certificate)
	}
	return result, nil
}

// signatureCertificateUsage 检查已声明的密钥用途，允许数字签名或内容承诺，不擅自要求证书必须有该扩展
// 入参: certificate 已解析证书
// 返回: error 证书用途不适合文档签名的信任错误
func signatureCertificateUsage(certificate *x509.Certificate) error {
	for _, extension := range certificate.Extensions {
		if extension.Id.Equal(asn1.ObjectIdentifier{2, 5, 29, 15}) && certificate.KeyUsage&(x509.KeyUsageDigitalSignature|x509.KeyUsageContentCommitment) == 0 {
			return fmt.Errorf("%w: certificate key usage forbids document signing", ErrTrust)
		}
	}
	return nil
}

// buildSignatureSigner 复用已解析的本地证书并经DER重解析隔离共享节点，避免与证书池共享内存
// 入参: ctx 取消Context, certificate 匹配签名的本地独占证书, chains 已验证的证书链, localCerts 本次调用解析出的本地证书集合
// 返回: *SignatureSigner 独立结果, error 证书克隆或取消错误
func buildSignatureSigner(ctx context.Context, certificate *x509.Certificate, chains [][]*x509.Certificate, localCerts map[*x509.Certificate]bool) (*SignatureSigner, error) {
	owned := make(map[*x509.Certificate]bool, len(localCerts))
	owned[certificate] = true
	result := &SignatureSigner{Certificate: certificate, Chains: make([][]*x509.Certificate, len(chains))}
	for index, chain := range chains {
		items := make([]*x509.Certificate, 0, len(chain))
		for _, item := range chain {
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
			if localCerts[item] && !owned[item] {
				owned[item] = true
				items = append(items, item)
			} else {
				copied, err := copySignatureCertificate(item)
				if err != nil {
					return nil, err
				}
				items = append(items, copied)
			}
		}
		result.Chains[index] = items
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return result, nil
}

// copySignatureCertificate 通过重新解析独立DER字节深拷贝X509证书，自动覆盖各Go版本全部字段并避免共享内存
// 入参: src 源证书
// 返回: *x509.Certificate 独立深拷贝证书, error 证书重新解析错误
func copySignatureCertificate(src *x509.Certificate) (*x509.Certificate, error) {
	copied, err := x509.ParseCertificate(bytes.Clone(src.Raw))
	if err != nil {
		return nil, fmt.Errorf("%w: clone signature certificate: %w", ErrInvalid, err)
	}
	return copied, nil
}

// signatureHash 按XML签名算法URI创建对应的标准摘要器
// 入参: algorithm 摘要算法URI
// 返回: hash.Hash 摘要器, crypto.Hash 算法标识, error 算法能力错误
func signatureHash(algorithm string) (hash.Hash, crypto.Hash, error) {
	switch algorithm {
	case xmlSignatureNamespace + "sha1":
		h := sha1.New()
		if _, err := h.Write(nil); err != nil {
			return nil, 0, fmt.Errorf("%w: SHA1 disabled by runtime: %w", ErrUnsupported, err)
		}
		return h, crypto.SHA1, nil
	case "http://www.w3.org/2001/04/xmlenc#sha256":
		return sha256.New(), crypto.SHA256, nil
	case "http://www.w3.org/2001/04/xmldsig-more#sha384":
		return sha512.New384(), crypto.SHA384, nil
	case "http://www.w3.org/2001/04/xmlenc#sha512":
		return sha512.New(), crypto.SHA512, nil
	default:
		return nil, 0, fmt.Errorf("%w: signature digest algorithm", ErrUnsupported)
	}
}

// signatureMethodHash 确定RSA、DSA、ECDSA或RSA-PSS签名方法的摘要URI，不以密钥类型推测签名声明
// 入参: method 签名方法URI
// 返回: string 摘要算法URI, error 算法能力错误
func signatureMethodHash(method string) (string, error) {
	switch method {
	case xmlSignatureNamespace + "rsa-sha1", xmlSignatureNamespace + "dsa-sha1":
		return xmlSignatureNamespace + "sha1", nil
	case "http://www.w3.org/2001/04/xmldsig-more#rsa-sha256", signatureMethodDSA256, signatureMethodECDSA256, signatureMethodPSS256, signatureMethodRSAPSS:
		return "http://www.w3.org/2001/04/xmlenc#sha256", nil
	case "http://www.w3.org/2001/04/xmldsig-more#rsa-sha384", signatureMethodECDSA384, signatureMethodPSS384:
		return "http://www.w3.org/2001/04/xmldsig-more#sha384", nil
	case "http://www.w3.org/2001/04/xmldsig-more#rsa-sha512", signatureMethodECDSA512, signatureMethodPSS512:
		return "http://www.w3.org/2001/04/xmlenc#sha512", nil
	default:
		return "", fmt.Errorf("%w: signature method", ErrUnsupported)
	}
}

// signatureMethodPSS 判断签名方法URI是否采用RSASSA-PSS填充方案
// 入参: method 签名方法URI
// 返回: bool 是否为RSA-PSS方法
func signatureMethodPSS(method string) bool {
	return method == signatureMethodRSAPSS || method == signatureMethodPSS256 || method == signatureMethodPSS384 || method == signatureMethodPSS512
}

// signatureMethodECDSA 判断签名方法URI是否采用ECDSA算法
// 入参: method 签名方法URI
// 返回: bool 是否为ECDSA方法
func signatureMethodECDSA(method string) bool {
	return method == signatureMethodECDSA256 || method == signatureMethodECDSA384 || method == signatureMethodECDSA512
}

// signatureMethodDigest 校验RSA-PSS参数或普通签名方法并返回实际摘要算法URI
// 入参: method 签名方法URI, pss 可选RSA-PSS参数
// 返回: string 摘要算法URI, error 参数或算法能力错误
func signatureMethodDigest(method string, pss *SignaturePSSParams) (string, error) {
	if !signatureMethodPSS(method) {
		return signatureMethodHash(method)
	}
	resolved := pss
	if resolved == nil {
		switch method {
		case signatureMethodRSAPSS, signatureMethodPSS256:
			resolved = &SignaturePSSParams{DigestMethod: "http://www.w3.org/2001/04/xmlenc#sha256", MGFMethod: signatureMethodMGF1, MGFDigest: "http://www.w3.org/2001/04/xmlenc#sha256", SaltLength: 32, TrailerField: 1}
		case signatureMethodPSS384:
			resolved = &SignaturePSSParams{DigestMethod: "http://www.w3.org/2001/04/xmldsig-more#sha384", MGFMethod: signatureMethodMGF1, MGFDigest: "http://www.w3.org/2001/04/xmldsig-more#sha384", SaltLength: 48, TrailerField: 1}
		default:
			resolved = &SignaturePSSParams{DigestMethod: "http://www.w3.org/2001/04/xmlenc#sha512", MGFMethod: signatureMethodMGF1, MGFDigest: "http://www.w3.org/2001/04/xmlenc#sha512", SaltLength: 64, TrailerField: 1}
		}
	}
	if _, _, err := signatureHash(resolved.DigestMethod); err != nil {
		return "", err
	}
	if resolved.MGFMethod != signatureMethodMGF1 || resolved.MGFDigest != resolved.DigestMethod || resolved.TrailerField != 1 || resolved.SaltLength < 0 {
		return "", fmt.Errorf("%w: unsupported RSA-PSS parameters", ErrUnsupported)
	}
	return resolved.DigestMethod, nil
}

// signatureKey 检查调用方公钥的必要字段及运算上限，不建立证书信任或替代密钥来源认证
// 入参: method 签名方法URI, key 调用方提供且在验证期间保持不变的公钥
// 返回: error 密钥字段、算法匹配或资源错误
func signatureKey(method string, key crypto.PublicKey) error {
	if _, err := signatureMethodHash(method); err != nil {
		return err
	}
	if method == xmlSignatureNamespace+"dsa-sha1" || method == signatureMethodDSA256 {
		public, ok := key.(*dsa.PublicKey)
		if !ok || public == nil || public.Y == nil {
			return fmt.Errorf("%w: DSA verification key", ErrInvalid)
		}
		if public.P == nil || public.Q == nil || public.G == nil {
			if public.Y.Sign() > 0 && (public.P == nil) == (public.Q == nil) {
				return fmt.Errorf("%w: implicit DSA domain parameters", ErrUnsupported)
			}
			return fmt.Errorf("%w: DSA verification key", ErrInvalid)
		}
		if public.P.Sign() <= 0 || public.Q.Sign() <= 0 || public.G.Cmp(big.NewInt(1)) <= 0 || public.Y.Cmp(big.NewInt(1)) <= 0 || public.Q.Cmp(public.P) >= 0 || public.G.Cmp(public.P) >= 0 || public.Y.Cmp(public.P) >= 0 {
			return fmt.Errorf("%w: DSA verification key", ErrInvalid)
		}
		if public.P.BitLen() < signatureMinDSABits {
			return fmt.Errorf("%w: DSA verification key size", ErrInvalid)
		}
		if public.P.BitLen() > signatureMaxKeyBits {
			return fmt.Errorf("%w: DSA verification key size", ErrLimit)
		}
		if method == xmlSignatureNamespace+"dsa-sha1" && public.Q.BitLen() != 160 {
			return fmt.Errorf("%w: DSA-SHA1 subgroup size", ErrUnsupported)
		}
		if method == signatureMethodDSA256 && (public.P.BitLen() < 2048 || public.Q.BitLen() != 256) {
			return fmt.Errorf("%w: DSA-SHA256 parameter size", ErrUnsupported)
		}
		return nil
	}
	if signatureMethodECDSA(method) {
		public, ok := key.(*ecdsa.PublicKey)
		if !ok || public == nil || public.Curve == nil || public.X == nil || public.Y == nil {
			return fmt.Errorf("%w: ECDSA verification key", ErrInvalid)
		}
		if public.Curve != elliptic.P256() && public.Curve != elliptic.P384() && public.Curve != elliptic.P521() {
			return fmt.Errorf("%w: ECDSA verification curve", ErrUnsupported)
		}
		if public.X.Sign() < 0 || public.Y.Sign() < 0 || public.X.Cmp(public.Curve.Params().P) >= 0 || public.Y.Cmp(public.Curve.Params().P) >= 0 || !public.Curve.IsOnCurve(public.X, public.Y) {
			return fmt.Errorf("%w: ECDSA verification key point", ErrInvalid)
		}
		return nil
	}
	public, ok := key.(*rsa.PublicKey)
	if !ok || public == nil || public.N == nil || public.N.Sign() <= 0 || public.N.Bit(0) == 0 || public.E < 3 || public.E&1 == 0 || uint64(public.E) > 1<<31-1 || public.N.Cmp(big.NewInt(int64(public.E))) <= 0 {
		return fmt.Errorf("%w: RSA verification key", ErrInvalid)
	}
	if public.N.BitLen() > signatureMaxKeyBits {
		return fmt.Errorf("%w: RSA verification key size", ErrLimit)
	}
	return nil
}

// verifySignatureValueParams 按指定算法与可选RSA-PSS参数验证签名值，DSA与ECDSA采用定长r||s编码
// 入参: ctx 取消Context, method 签名方法URI, pss 可选RSA-PSS参数, key 调用方公钥, data 规范化SignedInfo, value 解码后的签名值
// 返回: error 摘要、签名、算法、密钥、资源或取消错误
func verifySignatureValueParams(ctx context.Context, method string, pss *SignaturePSSParams, key crypto.PublicKey, data, value []byte) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	if err := signatureKey(method, key); err != nil {
		return err
	}
	algorithm, err := signatureMethodDigest(method, pss)
	if err != nil {
		return err
	}
	h, identifier, err := signatureHash(algorithm)
	if err != nil {
		return err
	}
	if err := signatureHashBytes(ctx, h, data); err != nil {
		return err
	}
	digest := h.Sum(nil)
	switch {
	case method == xmlSignatureNamespace+"dsa-sha1":
		if len(value) != 40 {
			return fmt.Errorf("%w: DSA signature size", ErrSignature)
		}
		r, s := new(big.Int).SetBytes(value[:20]), new(big.Int).SetBytes(value[20:])
		if !dsa.Verify(key.(*dsa.PublicKey), digest, r, s) {
			return fmt.Errorf("%w: DSA signature value", ErrSignature)
		}
	case method == signatureMethodDSA256:
		if len(value) != 64 {
			return fmt.Errorf("%w: DSA-SHA256 signature size", ErrSignature)
		}
		r, s := new(big.Int).SetBytes(value[:32]), new(big.Int).SetBytes(value[32:])
		if !dsa.Verify(key.(*dsa.PublicKey), digest, r, s) {
			return fmt.Errorf("%w: DSA-SHA256 signature value", ErrSignature)
		}
	case signatureMethodECDSA(method):
		public := key.(*ecdsa.PublicKey)
		nBytes := (public.Curve.Params().BitSize + 7) / 8
		if len(value) != 2*nBytes {
			return fmt.Errorf("%w: ECDSA signature size", ErrSignature)
		}
		r, s := new(big.Int).SetBytes(value[:nBytes]), new(big.Int).SetBytes(value[nBytes:])
		if !ecdsa.Verify(public, digest, r, s) {
			return fmt.Errorf("%w: ECDSA signature value", ErrSignature)
		}
	case signatureMethodPSS(method):
		public := key.(*rsa.PublicKey)
		saltLength := identifier.Size()
		if pss != nil {
			saltLength = pss.SaltLength
		}
		emLen := (public.N.BitLen() - 1 + 7) / 8
		if emLen < identifier.Size()+2 || saltLength > emLen-identifier.Size()-2 {
			return fmt.Errorf("%w: RSA-PSS salt length", ErrInvalid)
		}
		if saltLength == 0 {
			if err := verifyRSAPSSZeroSalt(public, identifier, digest, value); err != nil {
				return err
			}
		} else if err := rsa.VerifyPSS(public, identifier, digest, value, &rsa.PSSOptions{SaltLength: saltLength, Hash: identifier}); err != nil {
			if errors.Is(err, rsa.ErrVerification) {
				return fmt.Errorf("%w: RSA-PSS signature value", ErrSignature)
			}
			return fmt.Errorf("%w: RSA-PSS verification unavailable: %w", ErrUnsupported, err)
		}
	default:
		if err := rsa.VerifyPKCS1v15(key.(*rsa.PublicKey), identifier, digest, value); err != nil {
			if errors.Is(err, rsa.ErrVerification) {
				return fmt.Errorf("%w: RSA signature value", ErrSignature)
			}
			return fmt.Errorf("%w: RSA verification unavailable: %w", ErrUnsupported, err)
		}
	}
	return checkContext(ctx)
}

// verifyRSAPSSZeroSalt 按RFC8017第9.1.2节严格验证盐长为零的RSASSA-PSS签名，避免Go标准库将0视作自动盐长
// 入参: public RSA公钥, hashAlg 摘要算法, digest 原始消息摘要, sig 原始签名字节
// 返回: error 签名或算法错误
func verifyRSAPSSZeroSalt(public *rsa.PublicKey, hashAlg crypto.Hash, digest, sig []byte) error {
	k := (public.N.BitLen() + 7) / 8
	if len(sig) != k {
		return fmt.Errorf("%w: RSA-PSS signature value", ErrSignature)
	}
	s := new(big.Int).SetBytes(sig)
	if s.Cmp(public.N) >= 0 {
		return fmt.Errorf("%w: RSA-PSS signature value", ErrSignature)
	}
	m := new(big.Int).Exp(s, big.NewInt(int64(public.E)), public.N)
	emBits := public.N.BitLen() - 1
	emLen := (emBits + 7) / 8
	hLen := hashAlg.Size()
	if m.BitLen() > emBits {
		return fmt.Errorf("%w: RSA-PSS signature value", ErrSignature)
	}
	em := make([]byte, emLen)
	m.FillBytes(em)
	if em[emLen-1] != 0xbc {
		return fmt.Errorf("%w: RSA-PSS signature value", ErrSignature)
	}
	dbLen := emLen - hLen - 1
	maskedDB := em[:dbLen]
	h := em[dbLen : dbLen+hLen]
	unusedBits := uint(8*emLen - emBits)
	if unusedBits > 0 && maskedDB[0]&^(byte(0xff)>>unusedBits) != 0 {
		return fmt.Errorf("%w: RSA-PSS signature value", ErrSignature)
	}
	db := make([]byte, dbLen)
	copy(db, maskedDB)
	hasher := hashAlg.New()
	var counter [4]byte
	var mask []byte
	for offset, index := 0, uint32(0); offset < dbLen; index++ {
		binary.BigEndian.PutUint32(counter[:], index)
		hasher.Reset()
		hasher.Write(h)
		hasher.Write(counter[:])
		mask = hasher.Sum(mask[:0])
		for i := 0; i < len(mask) && offset < dbLen; i, offset = i+1, offset+1 {
			db[offset] ^= mask[i]
		}
	}
	if unusedBits > 0 {
		db[0] &= byte(0xff) >> unusedBits
	}
	for i := range dbLen - 1 {
		if db[i] != 0 {
			return fmt.Errorf("%w: RSA-PSS signature value", ErrSignature)
		}
	}
	if db[dbLen-1] != 0x01 {
		return fmt.Errorf("%w: RSA-PSS signature value", ErrSignature)
	}
	hasher.Reset()
	var prefix [8]byte
	hasher.Write(prefix[:])
	hasher.Write(digest)
	expected := hasher.Sum(nil)
	if subtle.ConstantTimeCompare(h, expected) != 1 {
		return fmt.Errorf("%w: RSA-PSS signature value", ErrSignature)
	}
	return nil
}

// signatureHashBytes 分段计算摘要并检查取消，不复制完整输入
// 入参: ctx 取消Context, h 标准摘要器, data 输入字节
// 返回: error 取消或摘要器错误
func signatureHashBytes(ctx context.Context, h hash.Hash, data []byte) error {
	for at := 0; at < len(data); {
		if err := checkContext(ctx); err != nil {
			return err
		}
		end := at + min(len(data)-at, 32<<10)
		if _, err := h.Write(data[at:end]); err != nil {
			return err
		}
		at = end
	}
	return checkContext(ctx)
}

// signatureRetrievalTarget 按XPointer的裸ID、元素子序列或整文档形式选择节点，不执行XPath
// 入参: root XML根元素, ids 模式ID索引, fragment URI中的原始片段，不含井号
// 返回: *xmlElement 所选元素, bool 是否保留注释, error 语法、定位或表达式能力错误
func signatureRetrievalTarget(root *xmlElement, ids map[string]*xmlElement, fragment string) (*xmlElement, bool, error) {
	value, err := url.PathUnescape(fragment)
	if err != nil {
		return nil, false, fmt.Errorf("%w: certificate retrieval fragment encoding", ErrInvalid)
	}
	if value == "xpointer(/)" {
		return root, true, nil
	}
	if !strings.HasPrefix(value, "xpointer(") && strings.Contains(value, "/") {
		anchor, steps, _ := strings.Cut(value, "/")
		target := ids[anchor]
		if anchor == "" {
			target = &xmlElement{Children: []*xmlElement{root}}
		} else if !xmlNCName(anchor) {
			return nil, false, fmt.Errorf("%w: certificate retrieval child-sequence anchor", ErrInvalid)
		}
		for _, step := range strings.Split(steps, "/") {
			if step == "" || step[0] < '1' || step[0] > '9' {
				return nil, false, fmt.Errorf("%w: certificate retrieval child-sequence number", ErrInvalid)
			}
			for _, digit := range step {
				if digit < '0' || digit > '9' {
					return nil, false, fmt.Errorf("%w: certificate retrieval child-sequence number", ErrInvalid)
				}
			}
			position, err := strconv.ParseUint(step, 10, 64)
			if err != nil || target == nil || position > uint64(len(target.Children)) {
				return nil, false, fmt.Errorf("%w: unresolved certificate retrieval child sequence", ErrInvalid)
			}
			target = target.Children[int(position)-1]
		}
		return target, false, nil
	}
	id, retain, err := signatureFragment("#" + fragment)
	if err != nil {
		return nil, false, err
	}
	if ids[id] == nil {
		return nil, false, fmt.Errorf("%w: unresolved certificate retrieval fragment", ErrInvalid)
	}
	return ids[id], retain, nil
}

// cloneSignatureDefinition 深拷贝单个签署请求定义及其可选指针字段
// 入参: src 源签署请求定义
// 返回: SignatureDefinition 独立签署请求副本
func cloneSignatureDefinition(src SignatureDefinition) SignatureDefinition {
	dst := SignatureDefinition{ID: src.ID}
	if src.SignerName != nil {
		v := *src.SignerName
		dst.SignerName = &v
	}
	if src.Language != nil {
		v := *src.Language
		dst.Language = &v
	}
	if src.Spot != nil {
		v := *src.Spot
		dst.Spot = &v
	}
	if src.Intent != nil {
		v := *src.Intent
		dst.Intent = &v
	}
	if src.SignBy != nil {
		v := *src.SignBy
		dst.SignBy = &v
	}
	if src.SigningLocation != nil {
		v := *src.SigningLocation
		dst.SigningLocation = &v
	}
	return dst
}

// aggregatePackageSignatureStatus 按最严重状态优先级汇总包内全部签名的整体状态并结合签署请求满足情况判定
// 入参: signatures 包内全部签名验证结论, allDefinitionsSatisfied 是否全部签署请求槽位均已由有效签名满足
// 返回: SignatureStatus 包级整体签名状态
func aggregatePackageSignatureStatus(signatures []*SignatureVerification, allDefinitionsSatisfied bool) SignatureStatus {
	if len(signatures) == 0 {
		return SignatureUnknown
	}
	hasBroken, hasIncompliant, hasQuestionable := false, false, false
	for _, item := range signatures {
		switch item.Status {
		case SignatureBroken:
			hasBroken = true
		case SignatureIncompliant:
			hasIncompliant = true
		case SignatureQuestionable, SignatureUnknown:
			hasQuestionable = true
		}
	}
	if hasBroken {
		return SignatureBroken
	}
	if hasIncompliant {
		return SignatureIncompliant
	}
	if hasQuestionable || !allDefinitionsSatisfied {
		return SignatureQuestionable
	}
	return SignatureValid
}

// validateSignatureVerifyOptions 校验验证配置中显式声明的扩展命名空间
// 入参: ctx 非nil取消Context, configuration 验证配置, limits 阅读器上限
// 返回: error 扩展声明、预算或取消错误
func validateSignatureVerifyOptions(ctx context.Context, configuration SignatureVerifyOptions, limits Limits) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if len(configuration.Namespaces) > limits.MaxXMLNodes {
		return fmt.Errorf("%w: signature extension namespace count", ErrLimit)
	}
	var size int64
	for _, namespace := range configuration.Namespaces {
		if err := ctx.Err(); err != nil {
			return err
		}
		if int64(len(namespace)) > limits.MaxMetadataBytes-size {
			return fmt.Errorf("%w: signature extension namespace bytes", ErrLimit)
		}
		if namespace == "" || namespace == xmlnsNamespace || !uriReference(namespace) {
			return fmt.Errorf("%w: signature extension namespace URI", ErrInvalid)
		}
		size += int64(len(namespace))
	}
	return nil
}

// Sign 按当前方言创建完整文档数字签名并保留已有签名，失败时不修改包状态；certificates须包含与signer匹配的证书
// 支持RSA、RSA-PSS、ECDSA及DSA签名器，DSA-SHA1与DSA-SHA256签名器分别须返回40或64字节r||s值，ECDSA签名器遵循crypto.Signer返回ASN.1签名
// 入参: ctx 取消Context，nil采用Background, signer 可用且调用期间不变的签名器, certificates 与签名器匹配的X509证书列表, options 可选签署参数，nil采用默认值
// 返回: PartInfo 新签名部件，失败为零值, error 结构、策略、算法、证书、签名器、预算或取消错误
func (p *Package) Sign(ctx context.Context, signer crypto.Signer, certificates []*x509.Certificate, options *SignatureSignOptions) (PartInfo, error) {
	if err := p.lock(); err != nil {
		return PartInfo{}, err
	}
	defer p.mu.Unlock()
	ctx = normalizeContext(ctx)
	if err := ctx.Err(); err != nil {
		return PartInfo{}, err
	}
	if signer == nil {
		return PartInfo{}, fmt.Errorf("%w: signing needs a signer", ErrInvalid)
	}
	configuration := SignatureSignOptions{}
	if options != nil {
		configuration = *options
		configuration.InclusiveNamespaces = slices.Clone(options.InclusiveNamespaces)
		configuration.Parts = slices.Clone(options.Parts)
		if options.PSS != nil {
			pssCopy := *options.PSS
			configuration.PSS = &pssCopy
		}
	}
	spotID := strings.Trim(configuration.SpotID, " \t\r\n")
	if configuration.SpotID != "" {
		if int64(len(spotID)) > p.limits.MaxMetadataBytes {
			return PartInfo{}, fmt.Errorf("%w: signing spot ID byte budget", ErrLimit)
		}
		if !xmlNCName(spotID) || spotID == "idPackageObject" || spotID == "idSignatureTime" {
			return PartInfo{}, fmt.Errorf("%w: signing spot ID", ErrInvalid)
		}
		if trimmedID := strings.Trim(configuration.ID, " \t\r\n"); trimmedID != "" && trimmedID != spotID {
			return PartInfo{}, fmt.Errorf("%w: signing ID conflicts with SpotID", ErrInvalid)
		}
		configuration.ID = spotID
	}
	if configuration.Canonicalization == "" {
		configuration.Canonicalization = signatureCanonical
	}
	if !signatureCanonicalMethod(configuration.Canonicalization) {
		return PartInfo{}, fmt.Errorf("%w: signing canonicalization method", ErrUnsupported)
	}
	if len(configuration.InclusiveNamespaces) != 0 {
		if !signatureCanonicalExclusive(configuration.Canonicalization) {
			return PartInfo{}, fmt.Errorf("%w: InclusiveNamespaces requires exclusive canonicalization", ErrInvalid)
		}
		for _, prefix := range configuration.InclusiveNamespaces {
			if prefix != "#default" && (!xmlNCName(prefix) || prefix == "xmlns") {
				return PartInfo{}, fmt.Errorf("%w: InclusiveNamespaces prefix %q", ErrInvalid, prefix)
			}
		}
	}
	public := signer.Public()
	method, digest, pssParams, signerOpts, err := signatureSigningMethod(public, configuration.Hash, configuration.PSS)
	if err != nil {
		return PartInfo{}, err
	}
	if err := signatureKey(method, public); err != nil {
		return PartInfo{}, err
	}
	derCertificates, err := signatureSigningCertificates(certificates, public, p.limits, ctx)
	if err != nil {
		return PartInfo{}, err
	}
	q := p.signingCopy()
	collect, flush := newWarningBuffer(p.warning)
	q.warning = collect
	reader, err := q.reader(ctx)
	if err != nil {
		return PartInfo{}, err
	}
	defer reader.Close()
	origin, err := signatureSigningOrigin(reader, ctx)
	if err == nil && spotID != "" {
		err = signatureSigningSpot(reader, spotID, ctx)
	}
	if err == nil {
		err = signatureSigningMutableXML(reader, origin, configuration.Validate, ctx)
	}
	if err != nil {
		return PartInfo{}, err
	}
	if origin == "" {
		origin, err = q.newName("/Signatures/%d.psdsor", ctx)
		if err != nil {
			return PartInfo{}, err
		}
		if err := q.store(origin, opcSignatureOriginType, nil); err != nil {
			return PartInfo{}, err
		}
		q.commitName("/Signatures/%d.psdsor", origin)
		root := slices.Clone(q.relations["/"])
		nextID := createdRelationshipIDs(append(slices.Clone(root), q.originalRels["/"]...))
		root = append(root, Relationship{ID: nextID(), Type: opcSignatureOriginRel, Target: origin, TargetMode: TargetModeInternal})
		replaced := q.dirtyRels["/"]
		if err := q.setRelationships("/", root); err != nil {
			return PartInfo{}, err
		}
		q.dirtyRels["/"] = replaced
	}
	part, err := q.newName("/Signatures/%d.xml", ctx)
	if err != nil {
		return PartInfo{}, err
	}
	if configuration.ID == "" {
		configuration.ID = "Signature" + strings.TrimSuffix(strings.TrimPrefix(part, "/Signatures/"), ".xml")
	}
	configuration.ID = strings.Trim(configuration.ID, " \t\r\n")
	if int64(len(configuration.ID)) > q.limits.MaxMetadataBytes {
		return PartInfo{}, fmt.Errorf("%w: signing root ID byte budget", ErrLimit)
	}
	if !xmlNCName(configuration.ID) || configuration.ID == "idPackageObject" || configuration.ID == "idSignatureTime" {
		return PartInfo{}, fmt.Errorf("%w: signing root ID", ErrInvalid)
	}
	if configuration.Time.IsZero() {
		configuration.Time = time.Now()
	}
	if err := q.store(part, opcSignatureType, nil); err != nil {
		return PartInfo{}, err
	}
	q.commitName("/Signatures/%d.xml", part)
	relations := slices.Clone(q.relations[strings.ToLower(origin)])
	nextID := createdRelationshipIDs(append(slices.Clone(relations), q.originalRels[strings.ToLower(origin)]...))
	relations = append(relations, Relationship{ID: nextID(), Type: opcSignatureRel, Target: part, TargetMode: TargetModeInternal})
	replaced := q.dirtyRels[strings.ToLower(origin)]
	if err := q.setRelationships(origin, relations); err != nil {
		return PartInfo{}, err
	}
	q.dirtyRels[strings.ToLower(origin)] = replaced
	var certParts []string
	if configuration.SeparateCertificate {
		certRels := make([]Relationship, 0, len(derCertificates))
		certNextID := createdRelationshipIDs(nil)
		for _, der := range derCertificates {
			certPart, err := q.newName("/Signatures/%d.cer", ctx)
			if err != nil {
				return PartInfo{}, err
			}
			if err := q.store(certPart, opcCertificateType, der); err != nil {
				return PartInfo{}, err
			}
			q.commitName("/Signatures/%d.cer", certPart)
			certParts = append(certParts, certPart)
			certRels = append(certRels, Relationship{ID: certNextID(), Type: opcCertificateRel, Target: certPart, TargetMode: TargetModeInternal})
		}
		if err := q.setRelationships(part, certRels); err != nil {
			return PartInfo{}, err
		}
	}
	if err := q.signingParts(reader, origin, part, certParts, ctx); err != nil {
		return PartInfo{}, err
	}
	if configuration.SeparateCertificate && configuration.SignCertificateParts && len(certParts) != 0 {
		configuration.Parts = append(configuration.Parts, certParts...)
	}
	references, graph, err := signatureSigningReferences(reader, configuration, ctx)
	if err != nil {
		return PartInfo{}, err
	}
	data, err := encodeDocumentSignature(configuration, derCertificates, references, graph, method, digest, pssParams, signerOpts, signer)
	if err != nil {
		return PartInfo{}, err
	}
	if err := q.store(part, opcSignatureType, data); err != nil {
		return PartInfo{}, err
	}
	createdPut(reader.pkg, part, opcSignatureType, data)
	if err := q.validateSigningResult(reader.pkg, ctx); err != nil {
		return PartInfo{}, err
	}
	p.commitSigning(q)
	flush()
	return PartInfo{Name: part, ContentType: opcSignatureType, Size: int64(len(data))}, nil
}

// AddSignatureDefinitions 将签署请求编码为独立部件并关联至指定固定文档，自动避开已有路径并校验全局SpotID唯一
// 失败时不修改包状态，不自动创建数字签名
// 入参: ctx 取消Context，nil采用Background, docIndex 从零开始的固定文档序号, definitions 非空签署请求列表
// 返回: PartInfo 新建的签名定义部件信息，失败为零值, error 序号、模型、重复标识、资源或取消错误
func (p *Package) AddSignatureDefinitions(ctx context.Context, docIndex int, definitions []SignatureDefinition) (PartInfo, error) {
	ctx = normalizeContext(ctx)
	if err := p.lock(); err != nil {
		return PartInfo{}, err
	}
	defer p.mu.Unlock()
	if err := ctx.Err(); err != nil {
		return PartInfo{}, err
	}
	if docIndex < 0 || docIndex >= len(p.documents) || len(definitions) == 0 {
		return PartInfo{}, fmt.Errorf("%w: signature definition document index or empty requests", ErrInvalid)
	}
	var encoded bytes.Buffer
	if _, err := EncodeSignatureDefinitions(ctx, &encoded, definitions, &EncodeOptions{Format: p.format, Limits: p.limits}); err != nil {
		return PartInfo{}, err
	}
	q := p.signingCopy()
	collect, flush := newWarningBuffer(p.warning)
	q.warning = collect
	part, err := q.newName("/Metadata/SignatureDefinitions_%d.xml", ctx)
	if err != nil {
		return PartInfo{}, err
	}
	media := signatureDefinitionsContentType(p.format)
	if err := q.store(part, media, encoded.Bytes()); err != nil {
		return PartInfo{}, err
	}
	q.commitName("/Metadata/SignatureDefinitions_%d.xml", part)
	source := q.documents[docIndex].Part
	key := strings.ToLower(source)
	relations := slices.Clone(q.relations[key])
	nextID := createdRelationshipIDs(append(slices.Clone(relations), q.originalRels[key]...))
	relations = append(relations, Relationship{ID: nextID(), Type: formatNamespace(q.format) + "/signature-definitions", Target: part, TargetMode: TargetModeInternal})
	if err := q.setRelationships(source, relations); err != nil {
		return PartInfo{}, err
	}
	view, err := q.reader(ctx)
	if err != nil {
		return PartInfo{}, err
	}
	_ = view.Close()
	if err := ctx.Err(); err != nil {
		return PartInfo{}, err
	}
	p.commitSigning(q)
	flush()
	return PartInfo{Name: part, ContentType: media, Size: int64(encoded.Len())}, nil
}

// SignatureDefinitions 读取固定文档关联的签署请求，合并同一部件的引用并检查请求标识全局唯一
// 只读取固定布局关联，不把请求或相同标识视为已经验证的数字签名
// 入参: ctx 取消Context，nil采用Background
// 返回: []SignatureDefinitionPart 独立请求部件，未关联时为空, error 关联、模式、预算、关闭或取消错误
func (r *Reader) SignatureDefinitions(ctx context.Context) ([]SignatureDefinitionPart, error) {
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	ctx = normalizeContext(ctx)
	g := signaturePartGraph{context: ctx, remaining: r.limits.MaxPackageBytes}
	pkg := *r.pkg
	pkg.beforeRead, g.pkg = g.readAllowance, &pkg
	return g.definitions(r.documents, r.format, r.limits)
}

// String 返回数字签名状态的可读名称
// 返回: string 状态名称
func (s SignatureStatus) String() string {
	switch s {
	case SignatureUnknown:
		return "unknown"
	case SignatureIncompliant:
		return "incompliant"
	case SignatureBroken:
		return "broken"
	case SignatureQuestionable:
		return "questionable"
	case SignatureValid:
		return "valid"
	default:
		return fmt.Sprintf("SignatureStatus(%d)", s)
	}
}

// SignatureCertificates 读取并去重签名的X509证书，存在内嵌证书时优先使用，不建立信任或访问远程库
// 证书读取共用包字节预算，数量上限为256且不超过MaxPartCount，失败时不返回部分证书
// 入参: ctx 取消Context，nil采用Background, part 签名部件包根URI
// 返回: []*x509.Certificate 独立证书，无证书时为空, error 关联、编码、预算、关闭或取消错误
func (r *Reader) SignatureCertificates(ctx context.Context, part string) ([]*x509.Certificate, error) {
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	ctx = normalizeContext(ctx)
	info, _, graph, err := r.loadSignature(ctx, part)
	if err != nil {
		return nil, err
	}
	return loadSignatureCertificates(info, graph)
}

// VerifySignatures 一次性遍历并验证包内全部关联数字签名及全部SignatureDefinitions签署请求槽位
// 返回每份签名的独立验证结论、各签署请求槽位的有效签名满足明细及包级整体签名状态，失败时不返回部分结果
// 入参: ctx 取消Context，nil采用Background, options 验证参数，nil不信任任何根
// 返回: *PackageSignatureSummary 包级聚合签名验证摘要, error 结构、能力、资源、关闭或取消错误
func (r *Reader) VerifySignatures(ctx context.Context, options *SignatureVerifyOptions) (*PackageSignatureSummary, error) {
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	ctx = normalizeContext(ctx)
	configuration := SignatureVerifyOptions{}
	if options != nil {
		configuration = *options
	}
	if err := validateSignatureVerifyOptions(ctx, configuration, r.limits); err != nil {
		return nil, err
	}
	g := signaturePartGraph{context: ctx, remaining: r.limits.MaxPackageBytes, maximum: r.limits.MaxPartCount, cache: newSignatureVerifyCache()}
	pkg := *r.pkg
	pkg.beforeRead, g.pkg = g.readAllowance, &pkg
	requests, err := g.definitions(r.documents, r.format, r.limits)
	if err != nil {
		return nil, err
	}
	parts, err := g.read()
	if err != nil {
		return nil, err
	}
	boundAll := make(map[string][]PartInfo)
	boundValid := make(map[string][]PartInfo)
	verifications := make([]*SignatureVerification, 0, len(parts))
	for _, part := range parts {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		info, data, err := r.loadSignaturePart(part.Part, &g)
		if err != nil {
			return nil, err
		}
		verification, err := r.verifyLoadedDocumentSignature(info, data, &g, configuration)
		if err != nil {
			return nil, err
		}
		verifications = append(verifications, verification)
		if info.ID != "" {
			boundAll[info.ID] = append(boundAll[info.ID], part.Part)
			if verification.Status == SignatureValid {
				boundValid[info.ID] = append(boundValid[info.ID], part.Part)
			}
		}
	}
	var defStatuses []PackageSignatureDefinitionStatus
	allSatisfied := true
	for _, reqPart := range requests {
		for _, def := range reqPart.Definitions {
			if err := ctx.Err(); err != nil {
				return nil, err
			}
			validParts := slices.Clone(boundValid[def.ID])
			satisfied := len(validParts) > 0
			if !satisfied {
				allSatisfied = false
			}
			defStatuses = append(defStatuses, PackageSignatureDefinitionStatus{
				DefinitionPart:  reqPart.Part,
				Definition:      cloneSignatureDefinition(def),
				Signatures:      slices.Clone(boundAll[def.ID]),
				ValidSignatures: validParts,
				Satisfied:       satisfied,
			})
		}
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	return &PackageSignatureSummary{
		Status:                  aggregatePackageSignatureStatus(verifications, allSatisfied),
		HasSignatures:           len(verifications) > 0,
		AllDefinitionsSatisfied: allSatisfied,
		Signatures:              verifications,
		Definitions:             defStatuses,
	}, nil
}

// VerifySignature 按当前方言覆盖规则、OPC密码学、公钥或显式证书信任及MCE规则综合判定单个签名
// PublicKey非nil时直接用该公钥验签而无需证书链校验；资源、取消或结构错误直接返回错误而非验证结论
// 入参: ctx 取消Context，nil采用Background, part 已关联签名部件包根URI, options 验证参数，nil不信任任何根
// 返回: *SignatureVerification 独立结论与证据，操作失败无部分结果, error 结构、能力、资源、关闭或取消错误
func (r *Reader) VerifySignature(ctx context.Context, part string, options *SignatureVerifyOptions) (*SignatureVerification, error) {
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	ctx = normalizeContext(ctx)
	configuration := SignatureVerifyOptions{}
	if options != nil {
		configuration = *options
	}
	if err := validateSignatureVerifyOptions(ctx, configuration, r.limits); err != nil {
		return nil, err
	}
	info, data, graph, err := r.loadSignature(ctx, part)
	if err != nil {
		return nil, err
	}
	return r.verifyLoadedDocumentSignature(info, data, graph, configuration)
}

// validateSigningResult 在已有已校验快照上校验新增签名后的内容类型表、部件数量及包字节预算，避免全包重复解析与重哈希
// 入参: pkg 已同步写入新签名及关系的私有包读取器, ctx 取消Context
// 返回: error 部件数量、内容类型、资源上限或取消错误
func (p *Package) validateSigningResult(pkg *packageReader, ctx context.Context) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	types := createdNode(opcTypesNS, "Types")
	for _, key := range slices.Sorted(maps.Keys(pkg.parts)) {
		if key == strings.ToLower(opcTypesName) {
			continue
		}
		child := createdNode(opcTypesNS, "Override")
		child.Attr = []xml.Attr{{Name: xml.Name{Local: "PartName"}, Value: pkg.parts[key].name}, {Name: xml.Name{Local: "ContentType"}, Value: pkg.overrides[key]}}
		types.Children = append(types.Children, child)
	}
	typesData, err := createdMarkup(types, p.limits, ctx)
	if err != nil {
		return err
	}
	createdPut(pkg, opcTypesName, "", typesData)
	if len(pkg.parts) > p.limits.MaxPartCount {
		return fmt.Errorf("%w: generated package part count", ErrLimit)
	}
	var total int64
	for _, key := range slices.Sorted(maps.Keys(pkg.parts)) {
		entry := pkg.parts[key]
		if !entry.hasData {
			continue
		}
		raw := entry.data
		if int64(len(raw)) > p.limits.MaxPartBytes {
			return fmt.Errorf("%w: generated package byte budget", ErrLimit)
		}
		if int64(len(raw)) > p.limits.MaxPackageBytes-total {
			return fmt.Errorf("%w: generated package byte budget", ErrLimit)
		}
		total += int64(len(raw))
	}
	return checkContext(ctx)
}

// signingParts 向私有快照补入待签署部件、独立证书部件与签名源关系供覆盖清单及摘要计算使用
// 入参: reader 签署前的私有快照, origin 签名源部件, part 待签名部件, certificates 独立证书部件列表, ctx 取消Context
// 返回: error 部件、关系或取消错误
func (p *Package) signingParts(reader *Reader, origin, part string, certificates []string, ctx context.Context) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	candidates := append([]string{origin, part}, certificates...)
	for _, name := range candidates {
		value, present := p.parts[strings.ToLower(name)]
		if !present {
			return fmt.Errorf("%w: missing signing candidate part", ErrInvalid)
		}
		createdPut(reader.pkg, value.name, value.media, value.data)
	}
	wanted := []Relationship{{Type: formatNamespace(p.format) + "/fixedrepresentation", Target: p.sequence, TargetMode: TargetModeInternal}}
	if err := p.composeRelationships(reader.pkg, "/", wanted, ctx); err != nil {
		return err
	}
	if err := p.composeRelationships(reader.pkg, origin, nil, ctx); err != nil {
		return err
	}
	if len(certificates) != 0 {
		if err := p.composeRelationships(reader.pkg, part, nil, ctx); err != nil {
			return err
		}
	}
	return checkContext(ctx)
}

// signingCopy 复制候选签署状态的可变索引，资源与原始部件继续共享不可变字节，不复制整个文件
// 返回: *Package 独立候选状态
func (p *Package) signingCopy() *Package {
	return &Package{
		format: p.format, limits: p.limits, warning: p.warning, sequence: p.sequence, documents: p.documents, pageCount: p.pageCount, maxImagePixels: p.maxImagePixels, compact: p.compact,
		parts: maps.Clone(p.parts), relations: maps.Clone(p.relations), relationSizes: maps.Clone(p.relationSizes), total: p.total,
		names: maps.Clone(p.names), layout: p.layout, parents: maps.Clone(p.parents), allocated: maps.Clone(p.allocated),
		original: p.original, originalRels: p.originalRels, comment: p.comment, dirty: maps.Clone(p.dirty), dirtyRels: maps.Clone(p.dirtyRels), deleted: maps.Clone(p.deleted), protected: p.protected,
	}
}

// definitions 在单次操作的累计预算内读取固定文档的签署请求，不创建独立或重复的读取预算
// 入参: documents 固定文档索引, format 文档格式, limits 请求解析上限
// 返回: []SignatureDefinitionPart 独立请求部件, error 关联、模式、资源或取消错误
func (g *signaturePartGraph) definitions(documents []Document, format Format, limits Limits) ([]SignatureDefinitionPart, error) {
	pkg, ctx := g.pkg, g.context
	namespace := formatNamespace(format) + "/signature-definitions"
	seen := make(map[string]int)
	ids := make(map[string]bool)
	var result []SignatureDefinitionPart
	for _, document := range documents {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		relations, err := pkg.relationshipsContext(ctx, document.Part)
		if err != nil {
			return nil, err
		}
		for _, relation := range relations {
			if err := ctx.Err(); err != nil {
				return nil, err
			}
			if relation.Type != namespace {
				continue
			}
			part, err := g.target(document.Part, relation, signatureDefinitionsContentType(format))
			if err != nil {
				return nil, err
			}
			key := strings.ToLower(part.Name)
			if index, found := seen[key]; found {
				if !strings.EqualFold(result[index].Documents[len(result[index].Documents)-1], document.Part) {
					result[index].Documents = append(result[index].Documents, document.Part)
				}
				continue
			}
			data, err := pkg.readItemsContext(ctx, key, min(limits.MaxPartBytes, limits.MaxMetadataBytes))
			if err != nil {
				return nil, &PartError{Part: part.Name, Err: err}
			}
			definitions, err := readSignatureDefinitions(data, namespace, limits, ctx)
			if err != nil {
				return nil, &PartError{Part: part.Name, Element: "SignatureDefinitions", Err: err}
			}
			for _, definition := range definitions {
				if len(ids) >= limits.MaxXMLNodes {
					return nil, fmt.Errorf("%w: global signature definition count", ErrLimit)
				}
				if ids[definition.ID] {
					return nil, &PartError{Part: part.Name, Err: fmt.Errorf("%w: duplicate global signature spot ID %q", ErrInvalid, definition.ID)}
				}
				ids[definition.ID] = true
			}
			seen[key] = len(result)
			result = append(result, SignatureDefinitionPart{Part: part, Documents: []string{document.Part}, Definitions: definitions})
		}
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	return result, nil
}

// validateSignatureDefinitionLinks 校验包内签名定义部件模式、当前方言文档关联及请求标识全局唯一性
// 入参: ctx 非nil取消Context
// 返回: error 来源、目标、模式、重复标识、资源或取消错误
func (r *Reader) validateSignatureDefinitionLinks(ctx context.Context) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	g := signaturePartGraph{context: ctx, remaining: r.limits.MaxPackageBytes}
	pkg := *r.pkg
	pkg.beforeRead, g.pkg = g.readAllowance, &pkg
	namespace := formatNamespace(r.format) + "/signature-definitions"
	ids := make(map[string]bool)
	linked := make(map[string]bool)
	sigDefType := signatureDefinitionsContentType(r.format)
	keys := slices.Sorted(maps.Keys(pkg.parts))
	for _, key := range keys {
		if err := checkContext(ctx); err != nil {
			return err
		}
		if !opcRelationshipName(key) {
			continue
		}
		source := relationshipSource(pkg.parts[key].name)
		relations, err := pkg.relationshipsContext(ctx, source)
		if err != nil {
			return err
		}
		for _, relation := range relations {
			if err := checkContext(ctx); err != nil {
				return err
			}
			if relation.Type != namespace {
				continue
			}
			media, err := pkg.contentType(source)
			if err != nil || !strings.EqualFold(media, fixedContentType("fixeddocument")) {
				return &PartError{Part: source, Err: fmt.Errorf("%w: signature definition source is not a fixed document", ErrInvalid)}
			}
			target, err := g.target(source, relation, sigDefType)
			if err != nil {
				return &PartError{Part: source, Err: err}
			}
			linked[strings.ToLower(target.Name)] = true
		}
	}
	for _, key := range keys {
		if err := checkContext(ctx); err != nil {
			return err
		}
		if opcRelationshipName(key) || key == strings.ToLower(opcTypesName) {
			continue
		}
		media, err := pkg.contentType(key)
		if err != nil {
			return err
		}
		if r.format == FormatXPS {
			if !linked[key] {
				continue
			}
		} else if !strings.EqualFold(media, fixedContentType("signaturedefinitions")) {
			continue
		}
		partName := pkg.parts[key].name
		data, err := pkg.readItemsContext(ctx, key, min(r.limits.MaxPartBytes, r.limits.MaxMetadataBytes))
		if err != nil {
			return &PartError{Part: partName, Err: err}
		}
		definitions, err := readSignatureDefinitions(data, namespace, r.limits, ctx)
		if err != nil {
			return &PartError{Part: partName, Element: "SignatureDefinitions", Err: err}
		}
		for _, definition := range definitions {
			if len(ids) >= r.limits.MaxXMLNodes {
				return fmt.Errorf("%w: global signature definition count", ErrLimit)
			}
			if ids[definition.ID] {
				return &PartError{Part: partName, Err: fmt.Errorf("%w: duplicate global signature spot ID %q", ErrInvalid, definition.ID)}
			}
			ids[definition.ID] = true
		}
	}
	return checkContext(ctx)
}

// signatureDefinitionParts 收集阅读器中属于当前方言的SignatureDefinitions部件键集合
// 入参: ctx 取消Context
// 返回: map[string]bool 规范化小写部件键集合, error 关系、类型或取消错误
func (r *Reader) signatureDefinitionParts(ctx context.Context) (map[string]bool, error) {
	result := make(map[string]bool)
	relType := formatNamespace(r.format) + "/signature-definitions"
	for _, doc := range r.documents {
		relations, err := r.pkg.relationshipsContext(ctx, doc.Part)
		if err != nil {
			return nil, err
		}
		for _, relation := range relations {
			if relation.Type != relType || relation.TargetMode != TargetModeInternal {
				continue
			}
			target, err := resolvePart(doc.Part, relation.Target)
			if err != nil {
				continue
			}
			key := strings.ToLower(target)
			if _, ok := r.pkg.parts[key]; !ok {
				continue
			}
			media, err := r.pkg.contentType(target)
			if err == nil && matchSignatureDefinitionsContentType(r.format, media) {
				result[key] = true
			}
		}
	}
	if r.format == FormatOpenXPS {
		for key, entry := range r.pkg.parts {
			if media, err := r.pkg.contentType(entry.name); err == nil && strings.EqualFold(media, fixedContentType("signaturedefinitions")) {
				result[key] = true
			}
		}
	}
	return result, checkContext(ctx)
}

// charge 原子检查取消并从并发共享配额中扣减工作字节，防止多部件并发校验放大处理预算
// 入参: ctx 取消Context, size 待扣减工作字节数
// 返回: error 取消或配额不足错误
func (b *signatureWorkBudget) charge(ctx context.Context, size int64) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	if size < 0 {
		return fmt.Errorf("%w: signature processing byte budget", ErrLimit)
	}
	if size == 0 {
		return nil
	}
	for {
		cur := b.remaining.Load()
		if size > cur {
			return fmt.Errorf("%w: signature processing byte budget", ErrLimit)
		}
		if b.remaining.CompareAndSwap(cur, cur-size) {
			return nil
		}
	}
}

// prepare 验证所有引用摘要并生成同一次输入的SignedInfo，对独立包部件启用多核共享配额并发解压哈希与首错即取消
// 入参: info 已解析的声明, data 原始签名XML
// 返回: []byte 规范化SignedInfo, error 引用、摘要、变换、预算或取消错误
func (v *signatureVerifier) prepare(info *SignatureInfo, data []byte) ([]byte, error) {
	for _, reference := range info.References {
		if err := v.elementDigest(data, reference); err != nil {
			return nil, &PartError{Part: info.Part.Name, Element: "Reference", Err: err}
		}
	}
	workers := min(len(info.Parts), runtime.GOMAXPROCS(0))
	if len(info.Parts) > 1 && workers > 1 && v.graph.pkg.open == nil {
		var budget signatureWorkBudget
		budget.remaining.Store(v.work)
		runCtx, cancel := context.WithCancel(v.graph.context)
		defer cancel()
		outs := make([]error, len(info.Parts))
		var next atomic.Int64
		var wg sync.WaitGroup
		wg.Add(workers)
		for range workers {
			go func() {
				defer wg.Done()
				for runCtx.Err() == nil {
					i := int(next.Add(1) - 1)
					if i >= len(info.Parts) {
						return
					}
					reference := info.Parts[i]
					digest, err := computePartDigestStateless(runCtx, v.graph, v.limits, budget.charge, reference)
					if err == nil {
						err = signatureDigestMatch(digest, reference)
					}
					if err != nil {
						outs[i] = err
						cancel()
						return
					}
				}
			}()
		}
		wg.Wait()
		v.work = budget.remaining.Load()
		var cancelErr error
		cancelIdx := -1
		for i, err := range outs {
			if err == nil {
				continue
			}
			if !errors.Is(err, context.Canceled) && !errors.Is(err, context.DeadlineExceeded) {
				return nil, &PartError{Part: info.Parts[i].Part, Element: "Reference", Err: err}
			}
			if cancelErr == nil {
				cancelErr = err
				cancelIdx = i
			}
		}
		if err := checkContext(v.graph.context); err != nil {
			if cancelIdx >= 0 {
				return nil, &PartError{Part: info.Parts[cancelIdx].Part, Element: "Reference", Err: err}
			}
			return nil, &PartError{Part: info.Parts[0].Part, Element: "Reference", Err: err}
		}
		if cancelErr != nil {
			return nil, &PartError{Part: info.Parts[cancelIdx].Part, Element: "Reference", Err: cancelErr}
		}
	} else {
		for _, reference := range info.Parts {
			if err := v.partDigest(reference); err != nil {
				return nil, &PartError{Part: reference.Part, Element: "Reference", Err: err}
			}
		}
	}
	canonical, err := v.canonicalExclusive(data, info.Canonicalization, info.InclusiveNamespaces, signatureCanonicalComments(info.Canonicalization), v.limits.MaxMetadataBytes, func(node *xmlElement, path []xml.Name) bool {
		return len(path) == 2 && path[0] == (xml.Name{Space: xmlSignatureNamespace, Local: "Signature"}) && node.Name == (xml.Name{Space: xmlSignatureNamespace, Local: "SignedInfo"})
	})
	if err != nil {
		return nil, err
	}
	if err := v.charge(int64(len(canonical))); err != nil {
		return nil, err
	}
	return canonical, nil
}

// charge 检查取消并累计每次变换或摘要输入的工作字节，不重复使用共享阅读器的状态
// 入参: size 待处理的字节数
// 返回: error 取消或预算错误
func (v *signatureVerifier) charge(size int64) error {
	if err := checkContext(v.graph.context); err != nil {
		return err
	}
	if size < 0 || size > v.work {
		return fmt.Errorf("%w: signature processing byte budget", ErrLimit)
	}
	v.work -= size
	return nil
}

// canonicalExclusive 按指定字节上限与可选InclusiveNamespaces前缀列表对XML执行规范化
// 入参: data XML字节, algorithm 规范化算法, inclusive Exc-C14N前缀列表, comments 是否保留注释, maxBytes 允许输出字节上限, selectElement 可选子树选择
// 返回: []byte 独立规范化输出, error 规范化、预算或取消错误
func (v *signatureVerifier) canonicalExclusive(data []byte, algorithm string, inclusive []string, comments bool, maxBytes int64, selectElement func(*xmlElement, []xml.Name) bool) ([]byte, error) {
	if !signatureCanonicalMethod(algorithm) {
		return nil, fmt.Errorf("%w: signature canonicalization algorithm", ErrUnsupported)
	}
	if err := v.charge(int64(len(data))); err != nil {
		return nil, err
	}
	return signatureCanonicalXML(data, signatureCanonicalOptions{limits: v.limits, maxBytes: maxBytes, algorithm: algorithm, comments: comments, inclusive: signatureInclusiveSet(inclusive), context: v.graph.context, selectElement: selectElement})
}

// elementDigest 验证同文档引用，首次节点集转换遵守裸ID移除注释及完整XPointer保留注释的区别
// 入参: data 完整原始签名XML, reference 已解析引用
// 返回: error 引用、变换、摘要、预算或取消错误
func (v *signatureVerifier) elementDigest(data []byte, reference SignatureReference) error {
	id, retain, err := signatureFragment(reference.URI)
	if err != nil {
		return err
	}
	algorithm := signatureCanonical
	var inclusive []string
	if len(reference.Transforms) != 0 {
		algorithm = reference.Transforms[0].Algorithm
		inclusive = reference.Transforms[0].InclusiveNamespaces
	}
	converted, err := v.canonicalExclusive(data, algorithm, inclusive, retain && signatureCanonicalComments(algorithm), v.limits.MaxMetadataBytes, func(node *xmlElement, _ []xml.Name) bool {
		for _, attr := range node.Attr {
			if signatureIDAttribute(node, attr) && strings.Trim(attr.Value, " \t\r\n") == id {
				return true
			}
		}
		return false
	})
	if err != nil {
		return err
	}
	for _, transform := range reference.Transforms[min(1, len(reference.Transforms)):] {
		converted, err = v.canonicalExclusive(converted, transform.Algorithm, transform.InclusiveNamespaces, signatureCanonicalComments(transform.Algorithm), v.limits.MaxMetadataBytes, nil)
		if err != nil {
			return err
		}
	}
	return v.digestBytes(converted, reference)
}

// computePartDigest 计算原始部件或声明关系变换后的摘要，复用跨签名共享缓存并在单遍中同步完成无DOM的XML MCE快检
// 入参: reference 已通过内容类型及引用校验的包部件声明
// 返回: []byte 实际摘要字节, error 读取、算法、变换、预算或取消错误
func (v *signatureVerifier) computePartDigest(reference SignatureReference) ([]byte, error) {
	return computePartDigestStateless(v.graph.context, v.graph, v.limits, func(ctx context.Context, size int64) error {
		if err := checkContext(ctx); err != nil {
			return err
		}
		return v.charge(size)
	}, reference)
}

// partDigest 验证包部件的摘要，原始字节引用采用分块读取，不把关系变换当作普通XML规范化
// 入参: reference 已通过内容类型及引用校验的包部件声明
// 返回: error 读取、变换、摘要、预算或取消错误
func (v *signatureVerifier) partDigest(reference SignatureReference) error {
	digest, err := v.computePartDigest(reference)
	if err != nil {
		return err
	}
	return signatureDigestMatch(digest, reference)
}

// digestBytes 计算有界变换输出的摘要并与声明摘要比对
// 入参: data 变换后的字节, reference 摘要声明
// 返回: error 摘要算法、匹配、预算或取消错误
func (v *signatureVerifier) digestBytes(data []byte, reference SignatureReference) error {
	if err := v.charge(int64(len(data))); err != nil {
		return err
	}
	h, _, err := signatureHash(reference.DigestMethod)
	if err != nil {
		return err
	}
	if err := signatureHashBytes(v.graph.context, h, data); err != nil {
		return err
	}
	return signatureDigestMatch(h.Sum(nil), reference)
}

// retrievalCharge 累计证书解码及检索变换的工作字节，不修改共享阅读器预算
// 入参: size 本次处理字节数
// 返回: error 取消或处理上限错误
func (p *signatureXML) retrievalCharge(size int64) error {
	if err := checkContext(p.context); err != nil {
		return err
	}
	if size < 0 || size > p.work {
		return fmt.Errorf("%w: certificate retrieval processing bytes", ErrLimit)
	}
	p.work -= size
	return nil
}

// retrievalCertificates 读取KeyInfo的包内证书引用，按OPC规则仅接受C14N检索变换
// 入参: uri 已校验的包内引用URI, typ 已规范化的Type属性, transforms 已校验的C14N检索变换列表
// 返回: [][]byte 独立证书，非证书引用为空, bool 证书是否位于当前签名XML, error 引用、存储、变换、预算或取消错误
func (p *signatureXML) retrievalCertificates(uri, typ string, transforms []SignatureTransform) ([][]byte, bool, error) {
	part, target, ordinal, retain, err := p.retrievalInput(uri)
	if err != nil {
		return nil, false, err
	}
	data := part.data
	for _, transform := range transforms {
		if err := p.retrievalCharge(int64(len(data))); err != nil {
			return nil, false, err
		}
		var selectElement func(*xmlElement, []xml.Name) bool
		if target != nil && ordinal != 0 {
			remaining := ordinal
			selectElement = func(*xmlElement, []xml.Name) bool {
				remaining--
				return remaining == 0
			}
		}
		data, err = signatureCanonicalXML(data, signatureCanonicalOptions{limits: p.limits, maxBytes: min(p.limits.MaxMetadataBytes, p.limits.MaxPartBytes), algorithm: transform.Algorithm, comments: (target == nil || retain) && signatureCanonicalComments(transform.Algorithm), inclusive: signatureInclusiveSet(transform.InclusiveNamespaces), context: p.context, selectElement: selectElement})
		if err != nil {
			return nil, false, err
		}
		target, ordinal = nil, 0
	}
	if part.media == opcCertificateType {
		if typ == xmlSignatureNamespace+"X509Data" {
			return nil, false, fmt.Errorf("%w: X509Data retrieval targets raw certificate bytes", ErrInvalid)
		}
		if err := p.retrievalCharge(int64(len(data))); err != nil {
			return nil, false, err
		}
		if !part.certificate {
			parsed, err := signatureParseCertificate(bytes.Clone(data))
			if err != nil {
				return nil, false, fmt.Errorf("%w: retrieved certificate DER: %w", ErrInvalid, err)
			}
			part.certificate = true
			if p.graph != nil {
				if p.graph.certs == nil {
					p.graph.certs = make(map[[32]byte]*x509.Certificate)
				}
				p.graph.certs[sha256.Sum256(data)] = parsed
			}
		}
		return [][]byte{bytes.Clone(data)}, false, nil
	}
	if typ == xmlSignatureNamespace+"rawX509Certificate" {
		return nil, false, fmt.Errorf("%w: raw certificate retrieval has XML output", ErrInvalid)
	}
	if target == nil {
		if err := p.retrievalCharge(int64(len(data))); err != nil {
			return nil, false, err
		}
		target, err = decodeXMLVisit(data, p.limits, func(xml.Token, *xmlElement) error { return checkContext(p.context) })
		if err != nil {
			return nil, false, err
		}
	}
	if target.Name != (xml.Name{Space: xmlSignatureNamespace, Local: "X509Data"}) {
		if typ == "" {
			return nil, false, fmt.Errorf("%w: unclassified certificate retrieval output", ErrUnsupported)
		}
		return nil, false, fmt.Errorf("%w: certificate retrieval output differs from Type", ErrInvalid)
	}
	certificates, _, err := p.certificates(&xmlElement{Children: []*xmlElement{target}})
	return certificates, part.root == p.root, err
}

// retrievalInput 按部件基准URI读取包内证书或签名XML，证书部件须与当前签名关联
// 入参: uri 已校验的包内URI
// 返回: *signatureRetrievalPart 本次输入, *xmlElement 所选XML节点或nil, int 所选元素的先序位置，整文档为0, bool 是否保留注释, error 读取或引用错误
func (p *signatureXML) retrievalInput(uri string) (*signatureRetrievalPart, *xmlElement, int, bool, error) {
	path, fragment, hasFragment := strings.Cut(uri, "#")
	if strings.Contains(path, "?") {
		return nil, nil, 0, false, fmt.Errorf("%w: certificate retrieval URI query", ErrUnsupported)
	}
	name := p.source
	var err error
	if path != "" {
		if p.graph == nil {
			return nil, nil, 0, false, fmt.Errorf("%w: certificate retrieval requires a package", ErrUnsupported)
		}
		name, err = resolvePart(p.source, path)
		if err != nil {
			return nil, nil, 0, false, err
		}
	}
	part := &signatureRetrievalPart{data: p.data, media: opcSignatureType, root: p.root, ids: p.ids}
	if path != "" && !strings.EqualFold(name, p.source) {
		key := strings.ToLower(name)
		part = p.loaded[key]
		if part == nil {
			media, err := p.graph.pkg.contentType(name)
			if err != nil {
				return nil, nil, 0, false, err
			}
			if strings.EqualFold(media, opcCertificateType) {
				if err := p.retrievalCertificatePart(name); err != nil {
					return nil, nil, 0, false, err
				}
				media = opcCertificateType
			} else if !strings.EqualFold(media, opcSignatureType) {
				return nil, nil, 0, false, fmt.Errorf("%w: XPS M10.18 certificate storage content type", ErrInvalid)
			} else {
				media = opcSignatureType
			}
			data, err := p.graph.pkg.readItemsContext(p.graph.context, key, min(p.limits.MaxMetadataBytes, p.limits.MaxPartBytes))
			if err != nil {
				return nil, nil, 0, false, &PartError{Part: name, Err: err}
			}
			if p.loaded == nil {
				p.loaded = make(map[string]*signatureRetrievalPart)
			}
			part = &signatureRetrievalPart{data: data, media: media}
			p.loaded[key] = part
		}
	}
	if part.media == opcCertificateType {
		if hasFragment {
			return nil, nil, 0, false, fmt.Errorf("%w: certificate DER has no XML fragment", ErrInvalid)
		}
		return part, nil, 0, false, nil
	}
	if part.root == nil {
		if err := p.retrievalCharge(int64(len(part.data))); err != nil {
			return nil, nil, 0, false, err
		}
		part.root, err = decodeXMLVisit(part.data, p.limits, func(xml.Token, *xmlElement) error { return checkContext(p.context) })
		if err != nil {
			return nil, nil, 0, false, err
		}
		if part.root.Name != (xml.Name{Space: xmlSignatureNamespace, Local: "Signature"}) {
			return nil, nil, 0, false, fmt.Errorf("%w: certificate source is not signature XML", ErrInvalid)
		}
		index := signatureXML{context: p.context, ids: make(map[string]*xmlElement)}
		if err := index.identifiers(part.root); err != nil {
			return nil, nil, 0, false, err
		}
		part.ids = index.ids
	}
	if !hasFragment {
		return part, part.root, 0, path != "", nil
	}
	target, retain, err := signatureRetrievalTarget(part.root, part.ids, fragment)
	if err != nil {
		return nil, nil, 0, false, err
	}
	if target == part.root {
		return part, target, 0, retain, nil
	}
	stack := []*xmlElement{part.root}
	ordinal := 0
	for len(stack) != 0 {
		if err := p.retrievalCharge(1); err != nil {
			return nil, nil, 0, false, err
		}
		node := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		ordinal++
		if node == target {
			return part, target, ordinal, retain, nil
		}
		for index := len(node.Children) - 1; index >= 0; index-- {
			stack = append(stack, node.Children[index])
		}
	}
	return nil, nil, 0, false, fmt.Errorf("%w: unresolved certificate retrieval selection", ErrInvalid)
}

// retrievalCertificatePart 检查被检索证书是否由当前签名的证书关系定位
// 入参: name 证书部件URI
// 返回: error 缺少关联、资源或取消错误
func (p *signatureXML) retrievalCertificatePart(name string) error {
	if p.certificateParts == nil {
		parts, err := p.graph.certificates(p.source)
		if err != nil {
			return err
		}
		p.certificateParts = make(map[string]bool, len(parts))
		for _, part := range parts {
			p.certificateParts[strings.ToLower(part.Name)] = true
		}
	}
	if p.certificateParts[strings.ToLower(name)] {
		return nil
	}
	return fmt.Errorf("%w: certificate retrieval lacks its signature certificate relationship", ErrInvalid)
}

// verifyLoadedDocumentSignature 复用同次读取的声明及预算判定签名，不重复获取阅读器锁
// 入参: info 已加载声明, data 原始签名XML, graph 本次私有读取图, configuration 验证配置
// 返回: *SignatureVerification 独立结论，操作失败为空, error 结构、能力、资源或取消错误
func (r *Reader) verifyLoadedDocumentSignature(info *SignatureInfo, data []byte, graph *signaturePartGraph, configuration SignatureVerifyOptions) (*SignatureVerification, error) {
	ctx := graph.context
	if configuration.PublicKey != nil {
		if err := signatureKey(info.Method, configuration.PublicKey); err != nil {
			return nil, err
		}
	}
	if _, err := signatureMethodDigest(info.Method, info.PSS); err != nil {
		return nil, err
	}
	coverage, err := r.signatureCoverage(info, graph)
	if err != nil {
		return nil, err
	}
	result := &SignatureVerification{Part: info.Part, Coverage: coverage}
	if configuration.PublicKey != nil {
		v := signatureVerifier{graph: graph, limits: r.limits, work: r.limits.MaxPackageBytes}
		canonical, err := v.prepare(info, data)
		if err == nil {
			err = verifySignatureValueParams(ctx, info.Method, info.PSS, configuration.PublicKey, canonical, info.Value)
		}
		if err != nil {
			var failure *packageReadError
			if errors.As(err, &failure) {
				return nil, err
			}
			switch {
			case errors.Is(err, ErrSignature), errors.Is(err, ErrInvalid):
				result.SignatureError = err
			default:
				return nil, err
			}
		} else {
			result.SignatureVerified = true
		}
	} else {
		signer, matchedCert, verified, err := verifySignatureSignerWithRevocation(info, data, graph, r.limits, signatureTrustOptions(configuration.Trust), configuration.CheckRevocation)
		result.SignatureVerified, result.MatchedCertificate = verified, matchedCert
		if err != nil {
			var failure *packageReadError
			if errors.As(err, &failure) {
				return nil, err
			}
			switch {
			case errors.Is(err, ErrTrust):
				result.TrustError = err
			case errors.Is(err, ErrSignature), errors.Is(err, ErrInvalid):
				result.SignatureError = err
			default:
				return nil, err
			}
		} else {
			result.Signer = signer
		}
	}
	if len(coverage.UnexpectedParts)+len(coverage.UnexpectedRelationships)+len(coverage.UngroupedSignatures) != 0 {
		result.Status = SignatureIncompliant
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		return result, nil
	}
	if len(coverage.MissingParts)+len(coverage.MissingRelationships) != 0 {
		result.Status = SignatureBroken
		if r.format == FormatXPS {
			result.Status = SignatureIncompliant
		}
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		return result, nil
	}
	if result.SignatureError != nil {
		result.Status = SignatureBroken
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		return result, nil
	}
	if result.TrustError != nil {
		result.Status = SignatureQuestionable
	} else {
		result.Status = SignatureValid
	}
	result.UnknownNamespaces, err = signatureNamespaces(info, data, graph, r.format, configuration.Namespaces)
	if err != nil {
		return nil, err
	}
	if len(result.UnknownNamespaces) != 0 {
		result.Status = SignatureQuestionable
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	return result, nil
}

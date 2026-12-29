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
	"encoding/xml"
	"errors"
	"fmt"
	"io"
	"math"
	"slices"
	"strconv"
	"strings"
	"unicode"
)

// FragmentUnknown 等常量表示页面故事片段的类型枚举
const (
	// FragmentUnknown 表示未知的故事片段类型
	FragmentUnknown FragmentType = iota
	// FragmentContent 表示页面正文故事片段
	FragmentContent
	// FragmentHeader 表示页眉故事片段
	FragmentHeader
	// FragmentFooter 表示页脚故事片段
	FragmentFooter
)

// StructureUnknown 等常量表示文档语义结构节点的类型枚举
const (
	// StructureUnknown 表示未知语义结构节点类型
	StructureUnknown StructureKind = iota
	// StructureSection 表示章节结构节点
	StructureSection
	// StructureParagraph 表示段落结构节点
	StructureParagraph
	// StructureTable 表示表格结构节点
	StructureTable
	// StructureRowGroup 表示表格行组结构节点
	StructureRowGroup
	// StructureRow 表示表格行结构节点
	StructureRow
	// StructureCell 表示表格单元格结构节点
	StructureCell
	// StructureList 表示列表结构节点
	StructureList
	// StructureListItem 表示列表项结构节点
	StructureListItem
	// StructureFigure 表示图形或插图结构节点
	StructureFigure
	// StructureNamedElement 表示命名元素引用结构节点
	StructureNamedElement
)

// opcCoreNS 等常量定义OPC核心属性与Dublin Core元数据命名空间及内容类型
const (
	opcCoreNS    = "http://schemas.openxmlformats.org/package/2006/metadata/core-properties"
	opcCoreRel   = opcRelsNS + "/metadata/core-properties"
	opcCoreType  = "application/vnd.openxmlformats-package.core-properties+xml"
	dcNamespace  = "http://purl.org/dc/elements/1.1/"
	dcTermsNS    = "http://purl.org/dc/terms/"
	xsiNamespace = "http://www.w3.org/2001/XMLSchema-instance"
)

// thumbnailRelationship 定义OPC缩略图关系类型
const thumbnailRelationship = opcRelsNS + "/metadata/thumbnail"

// nameStartRanges 保存固定布局和文档结构名称共用的首字符Unicode类别表
var nameStartRanges = []*unicode.RangeTable{unicode.Lu, unicode.Ll, unicode.Lt, unicode.Lo, unicode.Nl}

// structureNameContinueRanges 保存文档结构名称允许的后续Unicode类别表
var structureNameContinueRanges = []*unicode.RangeTable{unicode.Mn, unicode.Mc, unicode.Nd, unicode.Lm}

// fixedNameContinueRanges 保存固定布局名称允许的后续Unicode类别表
var fixedNameContinueRanges = []*unicode.RangeTable{unicode.Mn, unicode.Mc, unicode.Nd}

// errPageHeaderStop 表示流式读取FixedPage根开始标签完成后的内部早停信号
var errPageHeaderStop = errors.New("page header read stop")

// corePropertyNames 保存固定写出顺序，读取时仍接受模式允许的任意属性顺序
var corePropertyNames = []xml.Name{
	{Space: opcCoreNS, Local: "category"}, {Space: opcCoreNS, Local: "contentStatus"}, {Space: opcCoreNS, Local: "contentType"},
	{Space: dcTermsNS, Local: "created"}, {Space: dcNamespace, Local: "creator"}, {Space: dcNamespace, Local: "description"},
	{Space: dcNamespace, Local: "identifier"}, {Space: opcCoreNS, Local: "keywords"}, {Space: dcNamespace, Local: "language"},
	{Space: opcCoreNS, Local: "lastModifiedBy"}, {Space: opcCoreNS, Local: "lastPrinted"}, {Space: dcTermsNS, Local: "modified"},
	{Space: opcCoreNS, Local: "revision"}, {Space: dcNamespace, Local: "subject"}, {Space: dcNamespace, Local: "title"}, {Space: opcCoreNS, Local: "version"},
}

// Document 保存固定文档及其页面索引
type Document struct {
	Part  string
	Pages []PageReference
}

// PageReference 保存页面部件、建议尺寸及链接目标
type PageReference struct {
	Part        string
	Width       float64
	Height      float64
	LinkTargets []string
}

// PageHeader 保存固定页面根元素的轻量元数据及校验诊断信息，不含子元素树与资源图
type PageHeader struct {
	Part          string
	Width         float64
	Height        float64
	ContentBox    Rect
	BleedBox      Rect
	HasContentBox bool
	HasBleedBox   bool
	Language      string
	Name          string
	Diagnostics   []Diagnostic
}

// StoryElementBounds 保存故事片段内单个命名元素引用对应的片段上下文、语义祖先路径及页面空间包围盒
// 未在页面绘制元素中匹配到NameReference时，Element为nil且HasBounds为false
type StoryElementBounds struct {
	StoryName     *string
	FragmentName  *string
	FragmentType  FragmentType
	FragmentIndex int
	StructurePath []StructureKind
	NameReference string
	Element       Element
	Transform     Matrix
	Bounds        Rect
	HasBounds     bool
}

// storyNamedTarget 保存页面内已命名绘制元素及其累积页面空间变换矩阵
type storyNamedTarget struct {
	element   Element
	transform Matrix
}

// Page 保存固定页面的方言、尺寸、区域、显式链接目标、资源字典及内容，Has字段保留区域属性的显式声明状态
// Width、Height、ContentBox与BleedBox均采用XPS标准的1/96英寸设备无关单位
type Page struct {
	Format        Format
	Part          string
	Width         float64
	Height        float64
	Language      string
	Name          string
	ContentBox    Rect
	BleedBox      Rect
	HasContentBox bool
	HasBleedBox   bool
	LinkTargets   []string
	Resources     *ResourceDictionary
	Diagnostics   []Diagnostic
	Elements      []Element
	root          *xmlElement
	resources     *resourceGraph
	visuals       map[*xmlElement]Element
}

// Diagnostic 记录文档或打印校验的非致命诊断信息，按场景可选填充部件、元素、属性及说明
type Diagnostic struct {
	Part      string
	Element   string
	Attribute string
	Message   string
}

// DocumentStructure 保存固定文档关联的目录与故事定义，不推断页面布局的阅读顺序
type DocumentStructure struct {
	Part    string
	Outline *DocumentOutline
	Stories []Story
}

// DocumentOutline 保存目录语言及声明顺序的条目，层级不限制为逐级递增
type DocumentOutline struct {
	Language string
	Entries  []OutlineEntry
}

// OutlineEntry 保存目录层级、目标及描述，Language为nil时继承目录语言
type OutlineEntry struct {
	Level       int32
	Target      string
	Description string
	Language    *string
}

// Story 保存同一固定文档内的故事名称及作者指定的片段顺序
type Story struct {
	Name      string
	Fragments []StoryFragmentReference
}

// StoryFragmentReference 以一基的文档内页码定位片段，FragmentName保留省略与空值的区别
type StoryFragmentReference struct {
	PageNumber   int
	FragmentName *string
}

// FragmentType 表示故事片段的正文、页眉或页脚类型
type FragmentType uint8

// StructureKind 表示内容结构中的语义节点类型
type StructureKind uint8

// StoryFragments 保存单个固定页面关联的片段，顺序保持作者声明顺序
type StoryFragments struct {
	Part      string
	Fragments []StoryFragment
}

// StoryFragment 保存故事关联、片段标识、前后断点及内容结构，名称指针保留省略语义
type StoryFragment struct {
	StoryName    *string
	FragmentName *string
	Type         FragmentType
	BreakBefore  bool
	BreakAfter   bool
	Content      []ContentStructure
}

// ContentStructure 保存有序的语义结构，跨片段表格续接所需的空单元格不被丢弃
// Marker用于列表项目，RowSpan和ColumnSpan用于单元格，NameReference用于命名元素
type ContentStructure struct {
	Kind          StructureKind
	NameReference string
	Marker        *string
	RowSpan       int32
	ColumnSpan    int32
	Children      []ContentStructure
}

// LinkTarget 保存解析后的链接目标，不执行外部访问
// Page为主阅读索引的零基页号，未列入主索引时为-1；页面定位以Part为准，Element为nil时定位页首
// Name保存已声明的命名地址，Transform将目标元素局部坐标映射到页面坐标
type LinkTarget struct {
	URI       string
	Part      string
	Page      int
	Name      string
	Element   Element
	Transform Matrix
	External  bool
}

// geometryArcParam 保存椭圆弧中心参数化后的主轴基向量、起止角度、扫描角与归一化半径
type geometryArcParam struct {
	u      Point
	v      Point
	rx     float64
	ry     float64
	sinPhi float64
	cosPhi float64
	theta1 float64
	theta2 float64
	dtheta float64
}

// CoreKeyword 表示核心属性keywords中的词条，IsText为true表示直接混合文本，否则表示cp:value子元素
type CoreKeyword struct {
	Value    string
	Language *string
	IsText   bool
}

// CoreProperties 保存OPC核心属性，nil字段表示省略，非nil空字符串表示显式空值
// Languages映射允许xml:lang的元素本地名到语言标签，KeywordValues保存cp:keywords中的混合cp:value结构
// 日期保留已校验的声明精度与时区，不补入当前用户、软件名称或时间；启用宽松日期选项时Diagnostics记录跳过的无效日期声明
type CoreProperties struct {
	Part           string
	Category       *string
	ContentStatus  *string
	ContentType    *string
	Created        *string
	Creator        *string
	Description    *string
	Identifier     *string
	Keywords       *string
	KeywordValues  []CoreKeyword
	Language       *string
	Languages      map[string]string
	LastModifiedBy *string
	LastPrinted    *string
	Modified       *string
	Revision       *string
	Subject        *string
	Title          *string
	Version        *string
	Diagnostics    []Diagnostic
}

// CorePropertiesOptions 设置读取核心属性时的容错选项
type CorePropertiesOptions struct {
	RelaxInvalidDates bool
}

// DiscardHint 保存资源释放提示，SentinelPage为首次不再需要Target的固定页面，仅作流式消费提示
type DiscardHint struct {
	Target       string
	SentinelPage string
}

// DiscardControl 保存包级资源释放提示及忽略的无效引用数量，Hints采用规范化绝对部件URI
type DiscardControl struct {
	Part    PartInfo
	Hints   []DiscardHint
	Ignored int
}

// encodeCorePropertiesBytes 按OPC 2006核心属性模式零反射直写UTF-8 XML字节，与CoreProperties.MarshalXML输出等价
// 入参: p 核心属性模型
// 返回: []byte UTF-8 XML字节, error 属性校验错误
func encodeCorePropertiesBytes(p *CoreProperties) ([]byte, error) {
	if p == nil {
		return nil, fmt.Errorf("%w: nil core properties", ErrInvalid)
	}
	if err := corePropertyEncodeLanguages(p); err != nil {
		return nil, err
	}
	combinedKeywords, hasKeywordValues, err := corePropertyEncodeKeywords(p)
	if err != nil {
		return nil, err
	}
	buf := acquireEncodeBuffer()
	defer releaseEncodeBuffer(buf)
	buf.WriteString(`<coreProperties xmlns="`)
	buf.WriteString(opcCoreNS)
	buf.WriteString(`" xmlns:dc="`)
	buf.WriteString(dcNamespace)
	buf.WriteString(`" xmlns:t="`)
	buf.WriteString(dcTermsNS)
	buf.WriteString(`" xmlns:xsi="`)
	buf.WriteString(xsiNamespace)
	buf.WriteString(`">`)
	for _, name := range corePropertyNames {
		var value string
		if name == (xml.Name{Space: opcCoreNS, Local: "keywords"}) && hasKeywordValues {
			value = combinedKeywords
		} else {
			field := corePropertyField(p, name)
			if field == nil || *field == nil {
				continue
			}
			value = **field
			if !xmlTextValid(value) {
				return nil, fmt.Errorf("%w: core property %s XML text", ErrInvalid, name.Local)
			}
			date := name.Space == dcTermsNS && (name.Local == "created" || name.Local == "modified")
			printed := name == (xml.Name{Space: opcCoreNS, Local: "lastPrinted"})
			if date || printed {
				value = strings.Trim(value, " \t\r\n")
				if !xmlDateValue(value, printed) {
					return nil, fmt.Errorf("%w: core property %s date declaration", ErrInvalid, name.Local)
				}
			}
		}
		buf.WriteByte('<')
		switch name.Space {
		case dcNamespace:
			buf.WriteString("dc:")
			buf.WriteString(name.Local)
			buf.WriteByte('>')
			writeXMLEscapedString(buf, value, false)
			buf.WriteString("</dc:")
			buf.WriteString(name.Local)
			buf.WriteByte('>')
		case dcTermsNS:
			buf.WriteString("t:")
			buf.WriteString(name.Local)
			buf.WriteString(` xsi:type="t:W3CDTF">`)
			writeXMLEscapedString(buf, value, false)
			buf.WriteString("</t:")
			buf.WriteString(name.Local)
			buf.WriteByte('>')
		default:
			buf.WriteString(name.Local)
			buf.WriteByte('>')
			writeXMLEscapedString(buf, value, false)
			buf.WriteString("</")
			buf.WriteString(name.Local)
			buf.WriteByte('>')
		}
	}
	buf.WriteString("</coreProperties>")
	return bytes.Clone(buf.Bytes()), nil
}

// DefaultCorePropertiesOptions 返回默认核心属性读取选项
// 返回: CorePropertiesOptions 核心属性读取选项
func DefaultCorePropertiesOptions() CorePropertiesOptions {
	return CorePropertiesOptions{}
}

// EncodeDiscardControl 输出独立UTF-8释放提示，按包根规范化两项URI，允许空提示列表
// 模型及预算错误不写入输出，底层写入错误可能留下部分字节，不关闭调用方输出流
// 入参: ctx 取消Context，nil采用Background, output 输出流, hints 提示顺序, options 方言及预算，nil采用默认值
// 返回: int64 已写字节数, error 模型、资源、取消或写入错误
func EncodeDiscardControl(ctx context.Context, output io.Writer, hints []DiscardHint, options *EncodeOptions) (int64, error) {
	ctx = normalizeContext(ctx)
	if output == nil {
		return 0, fmt.Errorf("%w: missing discard control output", ErrInvalid)
	}
	configuration := DefaultEncodeOptions()
	if options != nil {
		configuration = *options
		if configuration.Format == FormatUnknown {
			configuration.Format = FormatOpenXPS
		}
		configuration.Limits = mergeLimits(DefaultLimits(), configuration.Limits)
	}
	if err := validateLimits(configuration.Limits); err != nil {
		return 0, err
	}
	namespace := formatNamespace(configuration.Format)
	if namespace == "" {
		return 0, fmt.Errorf("%w: discard control format", ErrInvalid)
	}
	if configuration.Part != "" {
		part, err := opcPartName(configuration.Part)
		if err != nil {
			return 0, err
		}
		configuration.Part = part
	}
	limits := configuration.Limits
	limits.MaxPartBytes = min(limits.MaxPartBytes, limits.MaxMetadataBytes, limits.MaxPackageBytes)
	p := pageEncoder{ns: namespace + "/discard-control", limits: limits, ctx: ctx, scope: map[string]string{"": namespace + "/discard-control", "xml": xmlNamespace}}
	root, err := p.node("DiscardControl", 1)
	if err != nil {
		return 0, err
	}
	for _, hint := range hints {
		if err := checkContext(p.ctx); err != nil {
			return 0, err
		}
		target, err := resolvePart("/", structureURI(hint.Target))
		if err != nil {
			return 0, err
		}
		sentinel, err := resolvePart("/", structureURI(hint.SentinelPage))
		if err != nil {
			return 0, err
		}
		if configuration.Part != "" && (strings.EqualFold(configuration.Part, target) || strings.EqualFold(configuration.Part, sentinel)) {
			return 0, fmt.Errorf("%w: discard control references itself", ErrInvalid)
		}
		node, err := p.node("Discard", 2)
		if err != nil {
			return 0, err
		}
		if err := p.attr(node, "Target", target); err != nil {
			return 0, err
		}
		if err := p.attr(node, "SentinelPage", sentinel); err != nil {
			return 0, err
		}
		root.Children = append(root.Children, node)
	}
	data, err := createdMarkup(root, limits, p.ctx)
	if err != nil {
		return 0, err
	}
	counted := packageOutput{writer: output, context: p.ctx, limit: limits.MaxPartBytes}
	if _, err := counted.Write(data); err != nil {
		return counted.count, err
	}
	return counted.count, nil
}

// extractDocumentReferences 从已校验的FixedDocumentSequence树提取唯一文档部件列表
// 入参: ctx 取消Context, sequence 文档序列部件URI, root 根节点
// 返回: []string 唯一文档URI, error 引用或取消错误
func extractDocumentReferences(ctx context.Context, sequence string, root *xmlElement) ([]string, error) {
	parts := make([]string, 0, len(root.Children))
	seenDocuments := make(map[string]bool, len(root.Children))
	for _, child := range root.Children {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		part, err := referencePart(sequence, child)
		if err != nil {
			return nil, err
		}
		key := strings.ToLower(part)
		if seenDocuments[key] {
			return nil, &PartError{Part: sequence, Element: child.Name.Local, Err: fmt.Errorf("%w: duplicate document reference %s", ErrInvalid, part)}
		}
		seenDocuments[key] = true
		parts = append(parts, part)
	}
	return parts, nil
}

// parseDocumentReferencesFlat 直接从无指针扁平XML表校验并提取FixedDocumentSequence文档引用，遇结构异常回退标准校验报错
// 入参: ctx 取消Context, doc 无指针扁平文档, sequence 序列部件URI, nsID 方言命名空间编号
// 返回: []string 唯一文档URI, bool 是否由快速路径处理, error 引用或取消错误
func parseDocumentReferencesFlat(ctx context.Context, doc *flatXMLDoc, sequence string, nsID uint16) ([]string, bool, error) {
	rn := &doc.nodes[doc.root]
	if rn.spaceID != nsID || rn.localID != flatNameFixedDocumentSequence || rn.childCount == 0 {
		return nil, false, nil
	}
	for i := rn.firstAttr; i < rn.firstAttr+rn.attrCount; i++ {
		if doc.attrs[i].flags&flatAttrIsXMLNS == 0 {
			return nil, false, nil
		}
	}
	parts := make([]string, 0, rn.childCount)
	seenDocuments := make(map[string]bool, rn.childCount)
	for c := rn.firstChild; c >= 0; c = doc.nodes[c].nextSib {
		if err := checkContext(ctx); err != nil {
			return nil, true, err
		}
		cn := &doc.nodes[c]
		if cn.spaceID != nsID || cn.localID != flatNameDocumentReference || cn.childCount != 0 {
			return nil, false, nil
		}
		var srcAttr flatXMLAttr
		hasSrc := false
		for i := cn.firstAttr; i < cn.firstAttr+cn.attrCount; i++ {
			a := doc.attrs[i]
			if a.flags&flatAttrIsXMLNS != 0 {
				continue
			}
			if a.spaceID != flatNSEmpty || a.localID != flatNameSource || hasSrc {
				return nil, false, nil
			}
			srcAttr, hasSrc = a, true
		}
		if !hasSrc {
			return nil, false, nil
		}
		target := doc.attrString(srcAttr)
		if target == "" {
			return nil, true, &PartError{Part: sequence, Element: "DocumentReference", Err: fmt.Errorf("%w: missing Source", ErrInvalid)}
		}
		part, err := resolvePart(sequence, target)
		if err != nil {
			return nil, true, &PartError{Part: sequence, Element: "DocumentReference", Err: err}
		}
		key := strings.ToLower(part)
		if seenDocuments[key] {
			return nil, true, &PartError{Part: sequence, Element: "DocumentReference", Err: fmt.Errorf("%w: duplicate document reference %s", ErrInvalid, part)}
		}
		seenDocuments[key] = true
		parts = append(parts, part)
	}
	return parts, true, nil
}

// parseDocumentPagesFlat 直接从无指针扁平XML表校验并提取FixedDocument页面引用与链接目标，遇结构异常回退标准校验报错
// 入参: ctx 取消Context, doc 无指针扁平文档, source 文档部件URI, format 文档格式, nsID 方言命名空间编号
// 返回: []PageReference 页面引用列表, bool 是否由快速路径处理, error 属性、名称或取消错误
func parseDocumentPagesFlat(ctx context.Context, doc *flatXMLDoc, source string, format Format, nsID uint16) ([]PageReference, bool, error) {
	rn := &doc.nodes[doc.root]
	if rn.spaceID != nsID || rn.localID != flatNameFixedDocument || rn.childCount == 0 {
		return nil, false, nil
	}
	for i := rn.firstAttr; i < rn.firstAttr+rn.attrCount; i++ {
		if doc.attrs[i].flags&flatAttrIsXMLNS == 0 {
			return nil, false, nil
		}
	}
	pages := make([]PageReference, 0, rn.childCount)
	var seenNames map[string]struct{}
	for c := rn.firstChild; c >= 0; c = doc.nodes[c].nextSib {
		if err := checkContext(ctx); err != nil {
			return nil, true, err
		}
		cn := &doc.nodes[c]
		if cn.spaceID != nsID || cn.localID != flatNamePageContent || cn.childCount > 1 {
			return nil, false, nil
		}
		var srcAttr, widthAttr, heightAttr flatXMLAttr
		var hasSrc, hasWidth, hasHeight bool
		for i := cn.firstAttr; i < cn.firstAttr+cn.attrCount; i++ {
			a := doc.attrs[i]
			if a.flags&flatAttrIsXMLNS != 0 {
				continue
			}
			if a.spaceID != flatNSEmpty {
				return nil, false, nil
			}
			switch a.localID {
			case flatNameSource:
				if hasSrc {
					return nil, false, nil
				}
				srcAttr, hasSrc = a, true
			case flatNameWidth:
				if hasWidth {
					return nil, false, nil
				}
				widthAttr, hasWidth = a, true
			case flatNameHeight:
				if hasHeight {
					return nil, false, nil
				}
				heightAttr, hasHeight = a, true
			default:
				return nil, false, nil
			}
		}
		if !hasSrc {
			return nil, false, nil
		}
		var linkTargets []string
		if cn.childCount == 1 {
			ltContainer := &doc.nodes[cn.firstChild]
			if ltContainer.spaceID != nsID || ltContainer.localID != flatNamePageContentLinkTargets || ltContainer.childCount == 0 {
				return nil, false, nil
			}
			for i := ltContainer.firstAttr; i < ltContainer.firstAttr+ltContainer.attrCount; i++ {
				if doc.attrs[i].flags&flatAttrIsXMLNS == 0 {
					return nil, false, nil
				}
			}
			linkTargets = make([]string, 0, ltContainer.childCount)
			for t := ltContainer.firstChild; t >= 0; t = doc.nodes[t].nextSib {
				tn := &doc.nodes[t]
				if tn.spaceID != nsID || tn.localID != flatNameLinkTarget || tn.childCount != 0 {
					return nil, false, nil
				}
				var nameAttr flatXMLAttr
				hasName := false
				for i := tn.firstAttr; i < tn.firstAttr+tn.attrCount; i++ {
					a := doc.attrs[i]
					if a.flags&flatAttrIsXMLNS != 0 {
						continue
					}
					if a.spaceID != flatNSEmpty || a.localID != flatNameName || hasName {
						return nil, false, nil
					}
					nameAttr, hasName = a, true
				}
				if !hasName {
					return nil, false, nil
				}
				identifier := format != FormatOpenXPS
				rawBytes := doc.attrBytes(nameAttr)
				valBytes := rawBytes
				if identifier {
					valBytes = bytes.Trim(rawBytes, " \t\r\n")
				}
				valView := bytesViewString(valBytes)
				if !fixedNamePattern(valView) || identifier && !xmlNCName(valView) {
					return nil, true, &PartError{Part: source, Element: "FixedDocument", Err: fmt.Errorf("%w: invalid or duplicate Name %q on LinkTarget", ErrInvalid, string(rawBytes))}
				}
				if identifier {
					if seenNames == nil {
						seenNames = make(map[string]struct{}, ltContainer.childCount)
					}
					if _, dup := seenNames[valView]; dup {
						return nil, true, &PartError{Part: source, Element: "FixedDocument", Err: fmt.Errorf("%w: invalid or duplicate Name %q on LinkTarget", ErrInvalid, string(rawBytes))}
					}
					nameCopy := string(valBytes)
					seenNames[nameCopy] = struct{}{}
					linkTargets = append(linkTargets, nameCopy)
				} else {
					linkTargets = append(linkTargets, string(valBytes))
				}
			}
		}
		target := doc.attrString(srcAttr)
		if target == "" {
			return nil, true, &PartError{Part: source, Element: "PageContent", Err: fmt.Errorf("%w: missing Source", ErrInvalid)}
		}
		part, err := resolvePart(source, target)
		if err != nil {
			return nil, true, &PartError{Part: source, Element: "PageContent", Err: err}
		}
		page := PageReference{Part: part, LinkTargets: linkTargets}
		if hasWidth {
			value, err := xmlNumber(doc.attrView(widthAttr))
			if err != nil || value < 1 {
				return nil, true, &PartError{Part: source, Element: "PageContent", Err: fmt.Errorf("%w: invalid Width", ErrInvalid)}
			}
			page.Width = value
		}
		if hasHeight {
			value, err := xmlNumber(doc.attrView(heightAttr))
			if err != nil || value < 1 {
				return nil, true, &PartError{Part: source, Element: "PageContent", Err: fmt.Errorf("%w: invalid Height", ErrInvalid)}
			}
			page.Height = value
		}
		pages = append(pages, page)
	}
	return pages, true, nil
}

// validateFixedPageRootFlat 校验无指针扁平表中的FixedPage根属性白名单、重复性、必需字段与直接子元素
// 入参: doc 无指针扁平XML文档, nsID 期望固定布局命名空间编号
// 返回: error 结构或属性错误
func validateFixedPageRootFlat(doc *flatXMLDoc, nsID uint16) error {
	if doc == nil || doc.root < 0 {
		return fmt.Errorf("%w: invalid fixed structure namespace", ErrInvalid)
	}
	rn := &doc.nodes[doc.root]
	if rn.spaceID != nsID || rn.localID != flatNameFixedPage {
		return fmt.Errorf("%w: invalid fixed structure namespace", ErrInvalid)
	}
	if rn.textLen > 0 && !xmlWhitespaceBytes(doc.nodeTextBytes(rn)) {
		return fmt.Errorf("%w: unexpected text in FixedPage", ErrInvalid)
	}
	var seenMask uint8
	for i := rn.firstAttr; i < rn.firstAttr+rn.attrCount; i++ {
		a := doc.attrs[i]
		if a.flags&flatAttrIsXMLNS != 0 {
			continue
		}
		if a.spaceID == flatNSXML && a.localID == flatNameLang {
			if seenMask&1 != 0 {
				return fmt.Errorf("%w: duplicate attribute {%s}lang on FixedPage", ErrInvalid, xmlNamespace)
			}
			seenMask |= 1
			if !fixedLanguageTag(doc.attrView(a)) {
				return fmt.Errorf("%w: invalid xml:lang on FixedPage", ErrInvalid)
			}
			continue
		}
		if a.spaceID != flatNSEmpty {
			return fmt.Errorf("%w: unexpected attribute {%s}%s on FixedPage", ErrInvalid, doc.nsString(a.spaceID), doc.nameString(a.localID))
		}
		var bit uint8
		switch a.localID {
		case flatNameWidth:
			bit = 2
		case flatNameHeight:
			bit = 4
		case flatNameContentBox:
			bit = 8
		case flatNameBleedBox:
			bit = 16
		case flatNameName:
			bit = 32
		default:
			return fmt.Errorf("%w: unexpected attribute {%s}%s on FixedPage", ErrInvalid, doc.nsString(a.spaceID), doc.nameString(a.localID))
		}
		if seenMask&bit != 0 {
			return fmt.Errorf("%w: duplicate attribute {%s}%s on FixedPage", ErrInvalid, doc.nsString(a.spaceID), doc.nameString(a.localID))
		}
		seenMask |= bit
	}
	if seenMask&2 == 0 {
		return fmt.Errorf("%w: missing Width on FixedPage", ErrInvalid)
	}
	if seenMask&4 == 0 {
		return fmt.Errorf("%w: missing Height on FixedPage", ErrInvalid)
	}
	if seenMask&1 == 0 {
		return fmt.Errorf("%w: missing xml:lang on FixedPage", ErrInvalid)
	}
	for c := rn.firstChild; c >= 0; c = doc.nodes[c].nextSib {
		cn := &doc.nodes[c]
		if cn.spaceID != nsID {
			return fmt.Errorf("%w: invalid child namespace in FixedPage", ErrInvalid)
		}
		switch cn.localID {
		case flatNameFixedPageResources:
			if c != rn.firstChild {
				return fmt.Errorf("%w: unexpected child FixedPage.Resources in FixedPage", ErrInvalid)
			}
		case flatNamePath, flatNameGlyphs, flatNameCanvas:
		default:
			return fmt.Errorf("%w: unexpected child %s in FixedPage", ErrInvalid, doc.nameString(cn.localID))
		}
	}
	return nil
}

// parsePageHeaderFlat 从无指针扁平FixedPage根节点零拷贝解析页面尺寸、语言、名称与内容/出血区域
// 入参: doc 无指针扁平文档, part 页面URI, format 文档格式
// 返回: *Page 页面头信息, error 数值、区域词法或尺寸错误
func parsePageHeaderFlat(doc *flatXMLDoc, part string, format Format) (*Page, error) {
	rn := &doc.nodes[doc.root]
	page := &Page{Format: format, Part: part}
	var contentBoxAttr, bleedBoxAttr flatXMLAttr
	var hasWidth, hasHeight, hasContentBox, hasBleedBox bool
	for i := rn.firstAttr; i < rn.firstAttr+rn.attrCount; i++ {
		a := doc.attrs[i]
		if a.flags&flatAttrIsXMLNS != 0 {
			continue
		}
		if a.spaceID == flatNSXML && a.localID == flatNameLang {
			page.Language = internFlatAttrConst(bytes.Trim(doc.attrBytes(a), " \t\r\n"))
			continue
		}
		if a.spaceID != flatNSEmpty {
			continue
		}
		switch a.localID {
		case flatNameWidth:
			value, err := xmlNumber(doc.attrView(a))
			if err != nil || value < 1 {
				return nil, &PartError{Part: part, Element: "FixedPage", Err: fmt.Errorf("%w: invalid Width", ErrInvalid)}
			}
			page.Width, hasWidth = value, true
		case flatNameHeight:
			value, err := xmlNumber(doc.attrView(a))
			if err != nil || value < 1 {
				return nil, &PartError{Part: part, Element: "FixedPage", Err: fmt.Errorf("%w: invalid Height", ErrInvalid)}
			}
			page.Height, hasHeight = value, true
		case flatNameName:
			page.Name = doc.attrString(a)
		case flatNameContentBox:
			contentBoxAttr, hasContentBox = a, true
		case flatNameBleedBox:
			bleedBoxAttr, hasBleedBox = a, true
		}
	}
	if !hasWidth {
		return nil, &PartError{Part: part, Element: "FixedPage", Err: fmt.Errorf("%w: invalid Width", ErrInvalid)}
	}
	if !hasHeight {
		return nil, &PartError{Part: part, Element: "FixedPage", Err: fmt.Errorf("%w: invalid Height", ErrInvalid)}
	}
	page.ContentBox = Rect{Width: page.Width, Height: page.Height}
	page.BleedBox = page.ContentBox
	if hasContentBox {
		box, err := parsePageBox(doc.attrView(contentBoxAttr), false)
		if err != nil {
			return nil, &PartError{Part: part, Element: "FixedPage", Err: fmt.Errorf("ContentBox: %w", err)}
		}
		if box.X >= 0 && box.Y >= 0 && box.X < page.Width && box.Y < page.Height && box.Width <= page.Width-box.X && box.Height <= page.Height-box.Y {
			page.ContentBox = box
			page.HasContentBox = true
		} else {
			page.Diagnostics = append(page.Diagnostics, Diagnostic{Part: part, Element: "FixedPage", Attribute: "ContentBox", Message: "invalid page box; page bounds used"})
		}
	}
	if hasBleedBox {
		box, err := parsePageBox(doc.attrView(bleedBoxAttr), true)
		if err != nil {
			return nil, &PartError{Part: part, Element: "FixedPage", Err: fmt.Errorf("BleedBox: %w", err)}
		}
		if box.X <= 0 && box.Y <= 0 && box.Width >= page.Width-box.X && box.Height >= page.Height-box.Y {
			page.BleedBox = box
			page.HasBleedBox = true
		} else {
			page.Diagnostics = append(page.Diagnostics, Diagnostic{Part: part, Element: "FixedPage", Attribute: "BleedBox", Message: "invalid page box; page bounds used"})
		}
	}
	return page, nil
}

// parsePageHeader 共用页面尺寸、语言和区域值处理，不把页面引用中的建议尺寸作为页面尺寸
// 入参: root 已完成兼容处理及结构校验的页面根, part 页面URI, format 格式
// 返回: *Page 页面头信息, error 数值、区域词法或尺寸错误
func parsePageHeader(root *xmlElement, part string, format Format) (*Page, error) {
	page := &Page{Format: format, Part: part, root: root}
	for _, attribute := range []struct {
		name  string
		value *float64
	}{{"Width", &page.Width}, {"Height", &page.Height}} {
		text, ok := root.attribute(attribute.name)
		value, err := xmlNumber(text)
		if !ok || err != nil || value < 1 {
			return nil, &PartError{Part: part, Element: root.Name.Local, Err: fmt.Errorf("%w: invalid %s", ErrInvalid, attribute.name)}
		}
		*attribute.value = value
	}
	language, _ := root.attributeNS(xmlNamespace, "lang")
	page.Language = strings.Trim(language, " \t\r\n")
	page.Name, _ = root.attribute("Name")
	page.ContentBox = Rect{Width: page.Width, Height: page.Height}
	page.BleedBox = page.ContentBox
	for _, attribute := range []struct {
		name  string
		value *Rect
	}{{"ContentBox", &page.ContentBox}, {"BleedBox", &page.BleedBox}} {
		if text, ok := root.attribute(attribute.name); ok {
			box, err := parsePageBox(text, attribute.name == "BleedBox")
			if err != nil {
				return nil, &PartError{Part: part, Element: root.Name.Local, Err: fmt.Errorf("%s: %w", attribute.name, err)}
			}
			var valid bool
			if attribute.name == "BleedBox" {
				valid = box.X <= 0 && box.Y <= 0 && box.Width >= page.Width-box.X && box.Height >= page.Height-box.Y
			} else {
				valid = box.X >= 0 && box.Y >= 0 && box.X < page.Width && box.Y < page.Height && box.Width <= page.Width-box.X && box.Height <= page.Height-box.Y
			}
			if !valid {
				page.Diagnostics = append(page.Diagnostics, Diagnostic{Part: part, Element: root.Name.Local, Attribute: attribute.name, Message: "invalid page box; page bounds used"})
				continue
			}
			*attribute.value = box
			if attribute.name == "ContentBox" {
				page.HasContentBox = true
			} else {
				page.HasBleedBox = true
			}
		}
	}
	return page, nil
}

// fixedChild 核对固定布局子元素的展开名称
// 入参: node 子元素, format 文档格式, name 预期名称
// 返回: error 错误信息
func fixedChild(node *xmlElement, format Format, name string) error {
	if node.Name.Space != formatNamespace(format) {
		return fmt.Errorf("%w: namespace %s", ErrUnsupported, node.Name.Space)
	}
	if node.Name.Local != name {
		return fmt.Errorf("%w: expected %s, got %s", ErrInvalid, name, node.Name.Local)
	}
	if !xmlWhitespace(node.Text) {
		return fmt.Errorf("%w: unexpected text in %s", ErrInvalid, name)
	}
	return nil
}

// referencePart 将Source属性解析为包内部件名称
// 入参: source 来源部件, node 引用元素
// 返回: string 部件名称, error 错误信息
func referencePart(source string, node *xmlElement) (string, error) {
	target, ok := node.attribute("Source")
	if !ok || target == "" {
		return "", &PartError{Part: source, Element: node.Name.Local, Err: fmt.Errorf("%w: missing Source", ErrInvalid)}
	}
	part, err := resolvePart(source, target)
	if err != nil {
		return "", &PartError{Part: source, Element: node.Name.Local, Err: err}
	}
	return part, nil
}

// parsePageBox 解析页面区域的四个坐标值
// 入参: text 区域文本, bleed 是否为出血区域
// 返回: Rect 页面区域, error 错误信息
func parsePageBox(text string, bleed bool) (Rect, error) {
	var values [4]float64
	rest := text
	for i := range 4 {
		item, tail, hasMore := strings.Cut(rest, ",")
		if (i < 3) != hasMore {
			return Rect{}, fmt.Errorf("%w: expected four page box coordinates", ErrInvalid)
		}
		if (!bleed || i >= 2) && strings.HasPrefix(strings.Trim(item, " \t\r\n"), "-") {
			return Rect{}, fmt.Errorf("%w: negative sign in page box", ErrInvalid)
		}
		value, err := xmlNumber(item)
		if err != nil {
			return Rect{}, err
		}
		values[i] = value
		rest = tail
	}
	if values[2] < 0 || values[3] < 0 {
		return Rect{}, fmt.Errorf("%w: negative page box size", ErrInvalid)
	}
	return Rect{X: values[0], Y: values[1], Width: values[2], Height: values[3]}, nil
}

// parseDocumentStructure 校验可选目录与故事的顺序，不把普通故事字符串当作XML标识符
// 入参: root 结构根节点, namespace 结构命名空间, pages 所属固定文档的页面数量
// 返回: *DocumentStructure 完整结构数据, error 模式或引用错误
func parseDocumentStructure(root *xmlElement, namespace string, pages int) (*DocumentStructure, error) {
	if _, err := structureAttributes(root, namespace); err != nil {
		return nil, err
	}
	result := &DocumentStructure{}
	names := make(map[string]bool)
	for index, child := range root.Children {
		switch child.Name.Local {
		case "DocumentStructure.Outline":
			if index != 0 || result.Outline != nil {
				return nil, fmt.Errorf("%w: outline must precede stories and occur once", ErrInvalid)
			}
			if _, err := structureAttributes(child, namespace); err != nil {
				return nil, err
			}
			if len(child.Children) != 1 || child.Children[0].Name.Local != "DocumentOutline" {
				return nil, fmt.Errorf("%w: document outline container", ErrInvalid)
			}
			outline, err := parseDocumentOutline(child.Children[0], namespace)
			if err != nil {
				return nil, err
			}
			result.Outline = outline
		case "Story":
			story, err := parseStory(child, namespace, pages)
			if err != nil {
				return nil, err
			}
			if names[story.Name] {
				return nil, fmt.Errorf("%w: duplicate story name %q", ErrInvalid, story.Name)
			}
			names[story.Name] = true
			result.Stories = append(result.Stories, story)
		default:
			return nil, fmt.Errorf("%w: document structure child %s", ErrInvalid, child.Name.Local)
		}
	}
	return result, nil
}

// parseDocumentOutline 读取必需语言及至少一个目录条目，保留原始描述文字
// 入参: root 目录根节点, namespace 结构命名空间
// 返回: *DocumentOutline 目录, error 模式或属性错误
func parseDocumentOutline(root *xmlElement, namespace string) (*DocumentOutline, error) {
	attrs, err := structureAttributes(root, namespace, "xml:lang")
	if err != nil {
		return nil, err
	}
	language, err := structureLanguage(attrs, true)
	if err != nil {
		return nil, err
	}
	if len(root.Children) == 0 {
		return nil, fmt.Errorf("%w: empty document outline", ErrInvalid)
	}
	result := &DocumentOutline{Language: *language}
	for _, child := range root.Children {
		if child.Name.Local != "OutlineEntry" || len(child.Children) != 0 {
			return nil, fmt.Errorf("%w: outline entry content", ErrInvalid)
		}
		attrs, err := structureAttributes(child, namespace, "OutlineLevel", "OutlineTarget", "Description", "xml:lang")
		if err != nil {
			return nil, err
		}
		level, err := structureInt(attrs, "OutlineLevel", 1)
		if err != nil {
			return nil, err
		}
		target, hasTarget := attrs["OutlineTarget"]
		description, hasDescription := attrs["Description"]
		if !hasTarget || !hasDescription {
			return nil, fmt.Errorf("%w: missing outline target or description", ErrInvalid)
		}
		target = structureURI(target)
		if target == "" || !uriReference(target) {
			return nil, fmt.Errorf("%w: invalid outline target %q", ErrInvalid, target)
		}
		language, err := structureLanguage(attrs, false)
		if err != nil {
			return nil, err
		}
		result.Entries = append(result.Entries, OutlineEntry{Level: level, Target: target, Description: description, Language: language})
	}
	return result, nil
}

// parseStory 校验必需名称、片段序列及文档内页码，仅显式片段名参与名称唯一性检查
// 入参: root 故事节点, namespace 结构命名空间, pages 所属文档页面数
// 返回: Story 故事定义, error 模式或页码错误
func parseStory(root *xmlElement, namespace string, pages int) (Story, error) {
	attrs, err := structureAttributes(root, namespace, "StoryName")
	if err != nil {
		return Story{}, err
	}
	name, present := attrs["StoryName"]
	if !present || len(root.Children) == 0 {
		return Story{}, fmt.Errorf("%w: story name or fragments missing", ErrInvalid)
	}
	result := Story{Name: name}
	names := make(map[string]bool)
	for _, child := range root.Children {
		if child.Name.Local != "StoryFragmentReference" || len(child.Children) != 0 {
			return Story{}, fmt.Errorf("%w: story fragment reference content", ErrInvalid)
		}
		attrs, err := structureAttributes(child, namespace, "Page", "FragmentName")
		if err != nil {
			return Story{}, err
		}
		page, err := structureInt(attrs, "Page", 0)
		if err != nil {
			return Story{}, err
		}
		if int64(page) > int64(pages) {
			return Story{}, fmt.Errorf("%w: story page %d outside its fixed document", ErrInvalid, page)
		}
		fragment := structureString(attrs, "FragmentName")
		if fragment != nil {
			if names[*fragment] {
				return Story{}, fmt.Errorf("%w: duplicate fragment name %q in story", ErrInvalid, *fragment)
			}
			names[*fragment] = true
		}
		result.Fragments = append(result.Fragments, StoryFragmentReference{PageNumber: int(page), FragmentName: fragment})
	}
	return result, nil
}

// validateFixedStructure 校验完成MCE处理后的固定布局结构、属性白名单及页面语言，不展开视觉树和资源字典
// 入参: root 结构根元素, format 文档格式
// 返回: error 结构或属性错误，尺寸、URI和名称值语义由对应解析器校验
func validateFixedStructure(root *xmlElement, format Format) error {
	return validateFixedStructureElement(root, format, true)
}

// validateFixedStructureElement 共用固定布局属性及子结构校验，未结束根元素暂缓最少子元素数量检查
// 入参: root 当前结构根, format 文档格式, complete 根元素是否已经结束
// 返回: error 结构、属性或数量错误
func validateFixedStructureElement(root *xmlElement, format Format, complete bool) error {
	namespace := formatNamespace(format)
	if namespace == "" || root == nil || root.Name.Space != namespace {
		return fmt.Errorf("%w: invalid fixed structure namespace", ErrInvalid)
	}
	name := root.Name.Local
	var allowed, required []string
	var childName string
	minimum, maximum := 0, 0
	switch name {
	case "FixedDocumentSequence":
		childName, minimum, maximum = "DocumentReference", 1, -1
	case "DocumentReference":
		allowed, required = []string{"Source"}, []string{"Source"}
	case "FixedDocument":
		childName, minimum, maximum = "PageContent", 1, -1
	case "PageContent":
		allowed, required = []string{"Source", "Width", "Height"}, []string{"Source"}
		childName, maximum = "PageContent.LinkTargets", 1
	case "PageContent.LinkTargets":
		childName, minimum, maximum = "LinkTarget", 1, -1
	case "LinkTarget":
		allowed, required = []string{"Name"}, []string{"Name"}
	case "FixedPage":
		allowed = []string{"Width", "Height", "ContentBox", "BleedBox", "Name"}
		required = []string{"Width", "Height"}
		maximum = -1
	case "FixedPage.Resources":
		childName, minimum, maximum = "ResourceDictionary", 1, 1
	default:
		return fmt.Errorf("%w: unexpected fixed structure element %s", ErrInvalid, name)
	}
	if !xmlWhitespace(root.Text) {
		return fmt.Errorf("%w: unexpected text in %s", ErrInvalid, name)
	}
	seen := make(map[xml.Name]bool, len(root.Attr))
	for _, attr := range root.Attr {
		if attr.Name.Space == xmlnsNamespace || attr.Name == (xml.Name{Local: "xmlns"}) {
			continue
		}
		if seen[attr.Name] {
			return fmt.Errorf("%w: duplicate attribute {%s}%s on %s", ErrInvalid, attr.Name.Space, attr.Name.Local, name)
		}
		seen[attr.Name] = true
		if name == "FixedPage" && attr.Name == (xml.Name{Space: xmlNamespace, Local: "lang"}) {
			if !fixedLanguageTag(attr.Value) {
				return fmt.Errorf("%w: invalid xml:lang on FixedPage", ErrInvalid)
			}
			continue
		}
		if attr.Name.Space != "" || !slices.Contains(allowed, attr.Name.Local) {
			return fmt.Errorf("%w: unexpected attribute {%s}%s on %s", ErrInvalid, attr.Name.Space, attr.Name.Local, name)
		}
	}
	for _, attr := range required {
		if !seen[xml.Name{Local: attr}] {
			return fmt.Errorf("%w: missing %s on %s", ErrInvalid, attr, name)
		}
	}
	if name == "FixedPage" && !seen[xml.Name{Space: xmlNamespace, Local: "lang"}] {
		return fmt.Errorf("%w: missing xml:lang on FixedPage", ErrInvalid)
	}
	if complete && len(root.Children) < minimum || maximum >= 0 && len(root.Children) > maximum {
		return fmt.Errorf("%w: invalid child count in %s", ErrInvalid, name)
	}
	for i, child := range root.Children {
		if child == nil || child.Name.Space != namespace {
			return fmt.Errorf("%w: invalid child namespace in %s", ErrInvalid, name)
		}
		if name == "FixedPage" {
			switch child.Name.Local {
			case "Path", "Glyphs", "Canvas":
				continue
			case "FixedPage.Resources":
				if i != 0 {
					return fmt.Errorf("%w: page resources must precede drawing elements", ErrInvalid)
				}
			default:
				return fmt.Errorf("%w: unexpected child %s in FixedPage", ErrInvalid, child.Name.Local)
			}
		} else if child.Name.Local != childName {
			return fmt.Errorf("%w: unexpected child %s in %s", ErrInvalid, child.Name.Local, name)
		}
		if name != "FixedPage.Resources" {
			if err := validateFixedStructure(child, format); err != nil {
				return err
			}
		}
	}
	return nil
}

// fixedLanguageTag 校验固定布局非空语言标签词法，允许首尾XML空白折叠
// 入参: value 语言属性值
// 返回: bool 是否符合语言标签词法
func fixedLanguageTag(value string) bool {
	value = strings.Trim(value, " \t\r\n")
	rest := value
	for i := 0; ; i++ {
		subtag, tail, hasMore := strings.Cut(rest, "-")
		if len(subtag) < 1 || len(subtag) > 8 {
			return false
		}
		for j := range len(subtag) {
			c := subtag[j]
			if c >= 'A' && c <= 'Z' || c >= 'a' && c <= 'z' || i > 0 && c >= '0' && c <= '9' {
				continue
			}
			return false
		}
		if !hasMore {
			return true
		}
		rest = tail
	}
}

// structureNamespace 返回文档结构和故事片段使用的命名空间
// 入参: format 文档格式
// 返回: string 命名空间，未知格式返回空字符串
func structureNamespace(format Format) string {
	if namespace := formatNamespace(format); namespace != "" {
		return namespace + "/documentstructure"
	}
	return ""
}

// structureNamespaces 返回允许解析的文档结构和故事片段命名空间列表
// 入参: format 文档格式, relax 是否兼容混用XPS 1.0与OpenXPS标准结构命名空间
// 返回: []string 命名空间列表
func structureNamespaces(format Format, relax bool) []string {
	primary := structureNamespace(format)
	if primary == "" {
		return nil
	}
	if !relax {
		return []string{primary}
	}
	other := structureNamespace(FormatXPS)
	if format == FormatXPS {
		other = structureNamespace(FormatOpenXPS)
	}
	return []string{primary, other}
}

// matchStructureNamespace 校验命名空间是否为当前格式允许的文档结构命名空间
// 入参: space 待校验命名空间, format 文档格式, relax 是否兼容混用XPS 1.0与OpenXPS标准结构命名空间
// 返回: bool 是否允许
func matchStructureNamespace(space string, format Format, relax bool) bool {
	if space == "" {
		return false
	}
	if space == structureNamespace(format) {
		return true
	}
	if !relax {
		return false
	}
	return space == structureNamespace(FormatXPS) || space == structureNamespace(FormatOpenXPS)
}

// structureAttributes 校验结构节点的命名空间、空白文本及属性集合，不合并不同命名空间中的同名属性
// 入参: node 已完成兼容性处理的节点, namespace 结构命名空间, allowed 允许的属性名，xml:lang单独列出
// 返回: map[string]string 属性值, error 节点或属性错误
func structureAttributes(node *xmlElement, namespace string, allowed ...string) (map[string]string, error) {
	if node == nil || node.Name.Space != namespace || !xmlWhitespace(node.Text) {
		return nil, fmt.Errorf("%w: document structure node or text", ErrInvalid)
	}
	attrs := make(map[string]string, len(node.Attr))
	for _, attribute := range node.Attr {
		if attribute.Name.Space == xmlnsNamespace || attribute.Name.Space == "" && attribute.Name.Local == "xmlns" {
			continue
		}
		name := attribute.Name.Local
		if attribute.Name.Space == xmlNamespace && name == "lang" {
			name = "xml:lang"
		} else if attribute.Name.Space != "" {
			return nil, fmt.Errorf("%w: namespaced structure attribute %s", ErrInvalid, name)
		}
		if !slices.Contains(allowed, name) {
			return nil, fmt.Errorf("%w: unexpected %s attribute on %s", ErrInvalid, name, node.Name.Local)
		}
		if _, exists := attrs[name]; exists {
			return nil, fmt.Errorf("%w: duplicate structure attribute %s", ErrInvalid, name)
		}
		attrs[name] = attribute.Value
	}
	return attrs, nil
}

// structureInt 解析结构模式要求的正32位XML整数，省略可选字段时使用指定默认值
// 入参: attrs 已校验的属性, name 属性名, fallback 默认值，零表示必需属性
// 返回: int32 正整数, error 词法、范围或缺少属性错误
func structureInt(attrs map[string]string, name string, fallback int32) (int32, error) {
	text, present := attrs[name]
	if !present {
		if fallback > 0 {
			return fallback, nil
		}
		return 0, fmt.Errorf("%w: missing structure attribute %s", ErrInvalid, name)
	}
	value, err := strconv.ParseInt(strings.Trim(text, " \t\r\n"), 10, 32)
	if err != nil || value < 1 {
		return 0, fmt.Errorf("%w: invalid structure integer %s", ErrInvalid, name)
	}
	return int32(value), nil
}

// structureString 保留可选字符串属性的存在性，空字符串不等同于省略
// 入参: attrs 已校验属性, name 属性名
// 返回: *string 独立字符串值，省略时为nil
func structureString(attrs map[string]string, name string) *string {
	if value, present := attrs[name]; present {
		return &value
	}
	return nil
}

// structureLanguage 校验并折叠结构元素的语言属性，不改动故事名称或普通字符串
// 入参: attrs 已校验属性, required 是否要求语言属性
// 返回: *string 规范化语言，省略可选属性时为nil, error 缺少或非法语言错误
func structureLanguage(attrs map[string]string, required bool) (*string, error) {
	value, present := attrs["xml:lang"]
	if !present && !required {
		return nil, nil
	}
	if present && !required && value == "" {
		return &value, nil
	}
	value = strings.Trim(value, " \t\r\n")
	if !present || !fixedLanguageTag(value) {
		return nil, fmt.Errorf("%w: structure element language", ErrInvalid)
	}
	return &value, nil
}

// structureURI 折叠目录目标URI的XML空白并原样保留声明文本
// 入参: value 原始属性值
// 返回: string 折叠后的URI声明
func structureURI(value string) string {
	return strings.Join(compatibilityWords(value), " ")
}

// structureName 校验结构模式的ST_Name，不套用固定页面名称的不同字符规则
// 入参: value 未折叠的名称
// 返回: bool 是否符合结构名称模式
func structureName(value string) bool {
	if value == "" {
		return false
	}
	for index, character := range value {
		if unicode.IsOneOf(nameStartRanges, character) {
			continue
		}
		if index == 0 || character != '_' && !unicode.IsOneOf(structureNameContinueRanges, character) {
			return false
		}
	}
	return true
}

// parseStoryFragments 读取至少一个片段，并按XML部件范围校验列表标记的ID唯一性
// 入参: root 片段根节点, namespace 结构命名空间, maxDepth 结构深度上限
// 返回: *StoryFragments 完整片段集合, error 模式或标识错误
func parseStoryFragments(root *xmlElement, namespace string, maxDepth int) (*StoryFragments, error) {
	if _, err := structureAttributes(root, namespace); err != nil {
		return nil, err
	}
	if len(root.Children) == 0 {
		return nil, fmt.Errorf("%w: empty story fragments", ErrInvalid)
	}
	result := &StoryFragments{}
	identifiers := make(map[string]bool)
	for _, child := range root.Children {
		if child.Name.Local != "StoryFragment" {
			return nil, fmt.Errorf("%w: story fragments child %s", ErrInvalid, child.Name.Local)
		}
		fragment, err := parseStoryFragment(child, namespace, identifiers, maxDepth)
		if err != nil {
			return nil, err
		}
		result.Fragments = append(result.Fragments, fragment)
	}
	return result, nil
}

// parseStoryFragment 保留首尾断点，不将中间StoryBreak当作有效内容或补入缺少的FragmentType
// 入参: root 片段节点, namespace 结构命名空间, identifiers 当前部件的XML标识集合, maxDepth 结构深度上限
// 返回: StoryFragment 片段, error 模式或标识错误
func parseStoryFragment(root *xmlElement, namespace string, identifiers map[string]bool, maxDepth int) (StoryFragment, error) {
	attrs, err := structureAttributes(root, namespace, "StoryName", "FragmentName", "FragmentType")
	if err != nil {
		return StoryFragment{}, err
	}
	result := StoryFragment{StoryName: structureString(attrs, "StoryName"), FragmentName: structureString(attrs, "FragmentName")}
	switch attrs["FragmentType"] {
	case "Content":
		result.Type = FragmentContent
	case "Header":
		result.Type = FragmentHeader
	case "Footer":
		result.Type = FragmentFooter
	default:
		return StoryFragment{}, fmt.Errorf("%w: missing or invalid fragment type", ErrInvalid)
	}
	for index, child := range root.Children {
		if child.Name.Local == "StoryBreak" {
			if _, err := structureAttributes(child, namespace); err != nil {
				return StoryFragment{}, err
			}
			if len(child.Children) != 0 {
				return StoryFragment{}, fmt.Errorf("%w: story break content", ErrInvalid)
			}
			if index == 0 {
				result.BreakBefore = true
			} else if index == len(root.Children)-1 {
				result.BreakAfter = true
			} else {
				return StoryFragment{}, fmt.Errorf("%w: story break must be first or last", ErrInvalid)
			}
			continue
		}
		node, err := parseContentStructure(child, namespace, identifiers, 0, maxDepth)
		if err != nil {
			return StoryFragment{}, err
		}
		if node.Kind != StructureSection && node.Kind != StructureParagraph && node.Kind != StructureList && node.Kind != StructureTable && node.Kind != StructureFigure {
			return StoryFragment{}, fmt.Errorf("%w: story fragment block type", ErrInvalid)
		}
		result.Content = append(result.Content, node)
	}
	if len(result.Content) == 0 {
		return StoryFragment{}, fmt.Errorf("%w: story fragment requires a content block", ErrInvalid)
	}
	return result, nil
}

// parseContentStructure 按文档结构模式读取语义树，空段落、图形、列表项目及单元格保持为空
// 入参: root 语义节点, namespace 结构命名空间, identifiers 当前部件ID集合, depth 当前结构深度, maxDepth 深度上限
// 返回: ContentStructure 独立语义节点, error 模式、标识或深度错误
func parseContentStructure(root *xmlElement, namespace string, identifiers map[string]bool, depth, maxDepth int) (ContentStructure, error) {
	if depth >= maxDepth {
		return ContentStructure{}, fmt.Errorf("%w: content structure depth", ErrLimit)
	}
	result := ContentStructure{}
	minimum := 1
	var allowed []string
	switch root.Name.Local {
	case "SectionStructure":
		result.Kind = StructureSection
	case "ParagraphStructure":
		result.Kind, minimum = StructureParagraph, 0
	case "TableStructure":
		result.Kind = StructureTable
	case "TableRowGroupStructure":
		result.Kind = StructureRowGroup
	case "TableRowStructure":
		result.Kind = StructureRow
	case "TableCellStructure":
		result.Kind, minimum, allowed = StructureCell, 0, []string{"RowSpan", "ColumnSpan"}
	case "ListStructure":
		result.Kind = StructureList
	case "ListItemStructure":
		result.Kind, minimum, allowed = StructureListItem, 0, []string{"Marker"}
	case "FigureStructure":
		result.Kind, minimum = StructureFigure, 0
	case "NamedElement":
		result.Kind, minimum, allowed = StructureNamedElement, 0, []string{"NameReference"}
	default:
		return ContentStructure{}, fmt.Errorf("%w: content structure element %s", ErrInvalid, root.Name.Local)
	}
	attrs, err := structureAttributes(root, namespace, allowed...)
	if err != nil {
		return ContentStructure{}, err
	}
	if len(root.Children) < minimum || result.Kind == StructureNamedElement && len(root.Children) != 0 {
		return ContentStructure{}, fmt.Errorf("%w: content structure child count", ErrInvalid)
	}
	if result.Kind == StructureNamedElement {
		result.NameReference = attrs["NameReference"]
		if !structureName(result.NameReference) {
			return ContentStructure{}, fmt.Errorf("%w: structure name reference", ErrInvalid)
		}
	}
	if result.Kind == StructureCell {
		result.RowSpan, err = structureInt(attrs, "RowSpan", 1)
		if err == nil {
			result.ColumnSpan, err = structureInt(attrs, "ColumnSpan", 1)
		}
		if err != nil {
			return ContentStructure{}, err
		}
	}
	if marker, present := attrs["Marker"]; present {
		marker = strings.Trim(marker, " \t\r\n")
		if !structureName(marker) || !xmlNCName(marker) || identifiers[marker] {
			return ContentStructure{}, fmt.Errorf("%w: invalid or duplicate list marker ID %q", ErrInvalid, marker)
		}
		identifiers[marker] = true
		result.Marker = &marker
	}
	for _, child := range root.Children {
		node, err := parseContentStructure(child, namespace, identifiers, depth+1, maxDepth)
		if err != nil {
			return ContentStructure{}, err
		}
		if !structureChild(result.Kind, node.Kind) {
			return ContentStructure{}, fmt.Errorf("%w: %s child of %s", ErrInvalid, child.Name.Local, root.Name.Local)
		}
		result.Children = append(result.Children, node)
	}
	return result, nil
}

// structureChild 判断模式允许的直接父子关系，不把段落、分节或表格层次互换
// 入参: parent 父节点类型, child 子节点类型
// 返回: bool 是否允许该直接子节点
func structureChild(parent, child StructureKind) bool {
	switch parent {
	case StructureSection, StructureCell, StructureListItem:
		return child == StructureParagraph || child == StructureList || child == StructureTable || child == StructureFigure
	case StructureParagraph, StructureFigure:
		return child == StructureNamedElement
	case StructureTable:
		return child == StructureRowGroup
	case StructureRowGroup:
		return child == StructureRow
	case StructureRow:
		return child == StructureCell
	case StructureList:
		return child == StructureListItem
	}
	return false
}

// validateLinkFragment 按实际布局类型检查片段，不把未索引的辅助布局当作普通资源
// 入参: media 目标部件类型, fragment 已解码片段, indexed 是否具有主阅读索引中的地址范围
// 返回: error 地址形式错误或辅助布局范围尚未索引
func validateLinkFragment(media, fragment string, indexed bool) error {
	if fragment == "" {
		return nil
	}
	page := matchStandardContentType(FormatOpenXPS, media, fixedContentType("fixedpage"))
	document := matchStandardContentType(FormatOpenXPS, media, fixedContentType("fixeddocument"))
	sequence := matchStandardContentType(FormatOpenXPS, media, fixedContentType("fixeddocumentsequence"))
	if page || document && linkPageNumber(fragment) {
		return fmt.Errorf("%w: internal fragment address targets the wrong fixed layout type", ErrInvalid)
	}
	if !indexed && (document || sequence) {
		return fmt.Errorf("%w: auxiliary fixed layout address scope is not indexed", ErrUnsupported)
	}
	return nil
}

// linkExternal 按URI方案名或网络路径前缀区分外部声明，不将所有方案的授权部分当作服务器地址
// 入参: value 已折叠XML空白的URI声明
// 返回: bool 是否为外部目标
func linkExternal(value string) bool {
	if strings.HasPrefix(value, "//") {
		return true
	}
	scheme, _, present := strings.Cut(value, ":")
	return present && uriScheme(scheme)
}

// linkPageNumber 判断片段是否只含十进制页号字符，数值范围由序列检查
// 入参: value 已解码的片段
// 返回: bool 是否为页号形式
func linkPageNumber(value string) bool {
	if value == "" {
		return false
	}
	for i := range len(value) {
		if value[i] < '0' || value[i] > '9' {
			return false
		}
	}
	return true
}

// cloneLinkElement 为缓存命中的命名链接锚点返回独立元素副本，避免调用方修改字段污染Reader内部缓存
// 入参: elem 缓存的只读元素
// 返回: Element 独立结构体副本
func cloneLinkElement(elem Element) Element {
	switch typed := elem.(type) {
	case *Path:
		copied := *typed
		return &copied
	case *Glyphs:
		copied := *typed
		return &copied
	case *Canvas:
		copied := *typed
		if len(typed.Elements) > 0 {
			copied.Elements = make([]Element, len(typed.Elements))
			for i, child := range typed.Elements {
				copied.Elements[i] = cloneLinkElement(child)
			}
		}
		return &copied
	default:
		return elem
	}
}

// indexNamedLinkAnchors 按标记顺序单遍收集页面中已声明的命名元素及其累计页面变换矩阵，集齐即早停
// 入参: elements 绘制元素列表, parent 祖先变换矩阵, depth 当前深度, maxDepth 深度上限, wanted 待匹配名称集合, anchors 输出锚点映射
// 返回: error 深度、元素类型或变换范围错误
func indexNamedLinkAnchors(elements []Element, parent Matrix, depth, maxDepth int, wanted map[string]struct{}, anchors map[string]*namedLinkAnchor) error {
	if depth >= maxDepth {
		return fmt.Errorf("%w: link target depth", ErrLimit)
	}
	for _, element := range elements {
		properties := contentProperties(element)
		if properties == nil {
			return fmt.Errorf("%w: link target element", ErrInvalid)
		}
		transform := parent
		if properties.RenderTransform != nil {
			transform = strokePathCompose(parent, *properties.RenderTransform)
			if !geometryFillMatrixFinite(transform) {
				return fmt.Errorf("%w: link target transform range", ErrLimit)
			}
		}
		if properties.Name != "" {
			if _, want := wanted[properties.Name]; want {
				if _, exists := anchors[properties.Name]; !exists {
					anchors[properties.Name] = &namedLinkAnchor{element: element, transform: transform}
					if len(anchors) == len(wanted) {
						return nil
					}
				}
			}
		}
		if canvas, ok := element.(*Canvas); ok && len(canvas.Elements) != 0 {
			if err := indexNamedLinkAnchors(canvas.Elements, transform, depth+1, maxDepth, wanted, anchors); err != nil {
				return err
			}
			if len(anchors) == len(wanted) {
				return nil
			}
		}
	}
	return nil
}

// linkElement 按标记顺序查找直接页面元素，不进入视觉画刷或资源定义
// 入参: elements 绘制元素, name 名称, parent 祖先变换, depth 当前深度, maxDepth 深度上限
// 返回: Element 独立元素，未找到返回nil, Matrix 有效页面变换, error 深度或变换错误
func linkElement(elements []Element, name string, parent Matrix, depth, maxDepth int) (Element, Matrix, error) {
	if depth >= maxDepth {
		return nil, Matrix{}, fmt.Errorf("%w: link target depth", ErrLimit)
	}
	for _, element := range elements {
		properties := contentProperties(element)
		if properties == nil {
			return nil, Matrix{}, fmt.Errorf("%w: link target element", ErrInvalid)
		}
		transform := parent
		if properties.RenderTransform != nil {
			transform = strokePathCompose(parent, *properties.RenderTransform)
			if !geometryFillMatrixFinite(transform) {
				return nil, Matrix{}, fmt.Errorf("%w: link target transform range", ErrLimit)
			}
		}
		if properties.Name == name {
			return element, transform, nil
		}
		if canvas, ok := element.(*Canvas); ok && len(canvas.Elements) != 0 {
			value, matrix, err := linkElement(canvas.Elements, name, transform, depth+1, maxDepth)
			if err != nil || value != nil {
				return value, matrix, err
			}
		}
	}
	return nil, Matrix{}, nil
}

// fixedNamePattern 校验固定布局名称和资源键允许的Unicode字符类别
// 入参: value 待校验名称
// 返回: bool 是否符合名称模式
func fixedNamePattern(value string) bool {
	if value == "" {
		return false
	}
	c0 := value[0]
	if c0 < 0x80 {
		if !(c0 >= 'A' && c0 <= 'Z' || c0 >= 'a' && c0 <= 'z' || c0 == '_') {
			return false
		}
		for i := 1; i < len(value); i++ {
			c := value[i]
			if c >= 0x80 {
				for _, r := range value[i:] {
					if r != '_' && !unicode.IsOneOf(nameStartRanges, r) && !unicode.IsOneOf(fixedNameContinueRanges, r) {
						return false
					}
				}
				return true
			}
			if !(c >= 'A' && c <= 'Z' || c >= 'a' && c <= 'z' || c >= '0' && c <= '9' || c == '_') {
				return false
			}
		}
		return true
	}
	for i, c := range value {
		if c == '_' || unicode.IsOneOf(nameStartRanges, c) {
			continue
		}
		if i == 0 || !unicode.IsOneOf(fixedNameContinueRanges, c) {
			return false
		}
	}
	return true
}

// indexNamedElements 按标记顺序收集页面直接视觉元素树中全部带Name属性的元素及其累积页面变换矩阵
// 入参: elements 待遍历绘制元素切片, parent 祖先变换矩阵, depth 当前递归深度, maxDepth 最大允许深度, named 名称到目标映射表
// 返回: error 深度、元素类型或矩阵溢出错误
func indexNamedElements(elements []Element, parent Matrix, depth, maxDepth int, named map[string]storyNamedTarget) error {
	if depth >= maxDepth {
		return fmt.Errorf("%w: story bounds element depth", ErrLimit)
	}
	for _, element := range elements {
		properties := contentProperties(element)
		if properties == nil {
			return fmt.Errorf("%w: story bounds element type", ErrInvalid)
		}
		transform := parent
		if properties.RenderTransform != nil {
			transform = strokePathCompose(parent, *properties.RenderTransform)
			if !geometryFillMatrixFinite(transform) {
				return fmt.Errorf("%w: story bounds transform range", ErrLimit)
			}
		}
		if properties.Name != "" {
			if _, exists := named[properties.Name]; !exists {
				named[properties.Name] = storyNamedTarget{element: element, transform: transform}
			}
		}
		if canvas, ok := element.(*Canvas); ok {
			if err := indexNamedElements(canvas.Elements, transform, depth+1, maxDepth, named); err != nil {
				return err
			}
		}
	}
	return nil
}

// transformedGeometryBounds 单遍精确计算局部几何应用任意仿射矩阵后的轴对齐包围盒，直线、贝塞尔曲线与旋转椭圆弧均采用精确极值
// 入参: g 局部几何, m 仿射变换矩阵
// 返回: Rect 变换后轴对齐包围盒, bool 是否非空, error 几何或数值溢出错误
func transformedGeometryBounds(g *Geometry, m Matrix) (Rect, bool, error) {
	if g == nil || len(g.Figures) == 0 {
		return Rect{}, false, nil
	}
	var minX, minY, maxX, maxY float64
	have := false
	addPoint := func(p Point) error {
		if !finite2(p.X, p.Y) {
			return fmt.Errorf("%w: transformed geometry bounds overflow", ErrLimit)
		}
		if !have {
			minX, minY, maxX, maxY, have = p.X, p.Y, p.X, p.Y, true
			return nil
		}
		minX, minY = math.Min(minX, p.X), math.Min(minY, p.Y)
		maxX, maxY = math.Max(maxX, p.X), math.Max(maxY, p.Y)
		return nil
	}
	for _, fig := range g.Figures {
		current := fig.StartPoint
		if !finite2(current.X, current.Y) {
			return Rect{}, false, fmt.Errorf("%w: non-finite figure coordinate", ErrInvalid)
		}
		tCurrent := m.Transform(current)
		if err := addPoint(tCurrent); err != nil {
			return Rect{}, false, err
		}
		for _, seg := range fig.Segments {
			if !finite2(seg.Point.X, seg.Point.Y) {
				return Rect{}, false, fmt.Errorf("%w: non-finite segment coordinate", ErrInvalid)
			}
			tEnd := m.Transform(seg.Point)
			if err := addPoint(tEnd); err != nil {
				return Rect{}, false, err
			}
			switch seg.Kind {
			case GeometryLine:
			case GeometryQuadratic, GeometryCubic:
				if !finite2(seg.Control1.X, seg.Control1.Y) || (seg.Kind == GeometryCubic && !finite2(seg.Control2.X, seg.Control2.Y)) {
					return Rect{}, false, fmt.Errorf("%w: non-finite curve coordinate", ErrInvalid)
				}
				var controls []Point
				if seg.Kind == GeometryQuadratic {
					controls = []Point{tCurrent, m.Transform(seg.Control1), tEnd}
				} else {
					controls = []Point{tCurrent, m.Transform(seg.Control1), m.Transform(seg.Control2), tEnd}
				}
				for _, pt := range controls {
					if !finite2(pt.X, pt.Y) {
						return Rect{}, false, fmt.Errorf("%w: transformed geometry bounds overflow", ErrLimit)
					}
				}
				for _, axis := range []bool{false, true} {
					for _, t := range geometryExtrema(controls, axis) {
						if t > 0 && t < 1 {
							if err := addPoint(geometryBezier(controls, t)); err != nil {
								return Rect{}, false, err
							}
						}
					}
				}
			case GeometryArc:
				extrema, err := transformedArcExtrema(current, seg, m)
				if err != nil {
					return Rect{}, false, err
				}
				for _, pt := range extrema {
					if err := addPoint(pt); err != nil {
						return Rect{}, false, err
					}
				}
			default:
				return Rect{}, false, fmt.Errorf("%w: unknown geometry segment kind %d", ErrInvalid, seg.Kind)
			}
			current = seg.Point
			tCurrent = tEnd
		}
	}
	if !have {
		return Rect{}, false, nil
	}
	r := Rect{X: minX, Y: minY, Width: maxX - minX, Height: maxY - minY}
	if r.X+r.Width < maxX {
		r.Width = math.Nextafter(r.Width, math.Inf(1))
	}
	if r.Y+r.Height < maxY {
		r.Height = math.Nextafter(r.Height, math.Inf(1))
	}
	if !finite2(r.Width, r.Height) {
		return Rect{}, false, fmt.Errorf("%w: transformed geometry bounds overflow", ErrLimit)
	}
	return r, true, nil
}

// geometryArcCenter 采用归一化分量完成椭圆弧中心参数化，消除大半径四次方溢出并供极值与切线共用
// 入参: start 局部圆弧起点, seg 局部圆弧段
// 返回: geometryArcParam 椭圆弧主轴基向量与角度参数, bool 是否为非退化圆弧, error 参数或数值溢出错误
func geometryArcCenter(start Point, seg GeometrySegment) (geometryArcParam, bool, error) {
	rx, ry := seg.RadiusX, seg.RadiusY
	if !finite3(rx, ry, seg.RotationAngle) || rx < 0 || ry < 0 {
		return geometryArcParam{}, false, fmt.Errorf("%w: invalid arc radii or rotation", ErrInvalid)
	}
	if start == seg.Point || rx == 0 || ry == 0 {
		return geometryArcParam{}, false, nil
	}
	sinPhi, cosPhi := geometryArcRotation(seg.RotationAngle)
	dx, dy := geometryHalfDifference(start.X, seg.Point.X), geometryHalfDifference(start.Y, seg.Point.Y)
	mx, my := geometryHalfDifference(start.X, -seg.Point.X), geometryHalfDifference(start.Y, -seg.Point.Y)
	x1p := cosPhi*dx + sinPhi*dy
	y1p := -sinPhi*dx + cosPhi*dy
	if !finite4(x1p, y1p, mx, my) {
		return geometryArcParam{}, false, fmt.Errorf("%w: rotated arc chord exceeds finite float64 range", ErrLimit)
	}
	ux, uy := x1p/rx, y1p/ry
	r := fastHypot(ux, uy)
	if !finite1(r) {
		return geometryArcParam{}, false, fmt.Errorf("%w: arc normalization exceeds float64 range", ErrLimit)
	}
	if r == 0 {
		return geometryArcParam{}, false, nil
	}
	if r > 1 {
		rx *= r
		ry *= r
		if !finite2(rx, ry) || rx == 0 || ry == 0 {
			return geometryArcParam{}, false, fmt.Errorf("%w: arc normalization exceeds float64 range", ErrLimit)
		}
		ux, uy = x1p/rx, y1p/ry
		r = fastHypot(ux, uy)
		if r == 0 {
			return geometryArcParam{}, false, nil
		}
		if r > 1 {
			r = 1
		}
	}
	nx, ny := ux/r, uy/r
	k := math.Sqrt(max(0, (1-r)*(1+r)))
	if seg.IsLargeArc == seg.SweepClockwise {
		k = -k
	}
	cxpUnit := k * ny
	cypUnit := -k * nx
	cxp := rx * cxpUnit
	cyp := ry * cypUnit
	center := Point{X: cosPhi*cxp - sinPhi*cyp + mx, Y: sinPhi*cxp + cosPhi*cyp + my}
	u := Point{X: rx * cosPhi, Y: rx * sinPhi}
	v := Point{X: -ry * sinPhi, Y: ry * cosPhi}
	theta1 := math.Atan2(uy-cypUnit, ux-cxpUnit)
	theta2 := math.Atan2(-uy-cypUnit, -ux-cxpUnit)
	absSweep := 2 * math.Asin(min(1, r))
	if seg.IsLargeArc {
		absSweep = 2*math.Pi - absSweep
	}
	dtheta := absSweep
	if !seg.SweepClockwise {
		dtheta = -dtheta
	}
	if !(finite6(center.X, center.Y, u.X, u.Y, v.X, v.Y) && finite3(theta1, theta2, dtheta)) {
		return geometryArcParam{}, false, fmt.Errorf("%w: arc center parameterization overflow", ErrLimit)
	}
	return geometryArcParam{
		u:      u,
		v:      v,
		rx:     rx,
		ry:     ry,
		sinPhi: sinPhi,
		cosPhi: cosPhi,
		theta1: theta1,
		theta2: theta2,
		dtheta: dtheta,
	}, true, nil
}

// transformedArcExtrema 计算椭圆弧经仿射矩阵变换后的精确轴向极值点，避免旋转外包矩形角点夸大
// 入参: start 局部圆弧起点, s 局部圆弧段, m 仿射变换矩阵
// 返回: []Point 变换空间内落于弧段角度区间上的轴向极值点, error 参数或数值溢出错误
func transformedArcExtrema(start Point, s GeometrySegment, m Matrix) ([]Point, error) {
	arc, ok, err := geometryArcCenter(start, s)
	if err != nil || !ok {
		return nil, err
	}
	tStart := m.Transform(start)
	tEnd := m.Transform(s.Point)
	tu := Point{X: m.A*arc.u.X + m.C*arc.u.Y, Y: m.B*arc.u.X + m.D*arc.u.Y}
	tv := Point{X: m.A*arc.v.X + m.C*arc.v.Y, Y: m.B*arc.v.X + m.D*arc.v.Y}
	if !(finite6(tStart.X, tStart.Y, tEnd.X, tEnd.Y, tu.X, tu.Y) && finite2(tv.X, tv.Y)) {
		return nil, fmt.Errorf("%w: transformed arc bounds overflow", ErrLimit)
	}
	var candidates [4]float64
	nCand := 0
	if tu.X != 0 || tv.X != 0 {
		tx := math.Atan2(tv.X, tu.X)
		candidates[nCand] = tx
		candidates[nCand+1] = tx + math.Pi
		nCand += 2
	}
	if tu.Y != 0 || tv.Y != 0 {
		ty := math.Atan2(tv.Y, tu.Y)
		candidates[nCand] = ty
		candidates[nCand+1] = ty + math.Pi
		nCand += 2
	}
	absSweep := math.Abs(arc.dtheta)
	var out []Point
	for i := range nCand {
		angle := candidates[i]
		var offset float64
		if s.SweepClockwise {
			offset = math.Mod(angle-arc.theta1, 2*math.Pi)
		} else {
			offset = math.Mod(arc.theta1-angle, 2*math.Pi)
		}
		if offset < 0 {
			offset += 2 * math.Pi
		}
		if offset > 0 && offset < absSweep {
			base := tStart
			baseTheta := arc.theta1
			delta := offset
			if !s.SweepClockwise {
				delta = -offset
			}
			if offset > 0.5*absSweep {
				base = tEnd
				baseTheta = arc.theta2
				delta = absSweep - offset
				if s.SweepClockwise {
					delta = -delta
				}
			}
			sinM, cosM := math.Sincos(baseTheta + 0.5*delta)
			k := 2 * math.Sin(0.5*delta)
			dCos := -k * sinM
			dSin := k * cosM
			pt := Point{X: base.X + tu.X*dCos + tv.X*dSin, Y: base.Y + tu.Y*dCos + tv.Y*dSin}
			if !finite2(pt.X, pt.Y) {
				return nil, fmt.Errorf("%w: transformed arc bounds overflow", ErrLimit)
			}
			out = append(out, pt)
		}
	}
	return out, nil
}

// geometryStrokedOnly 提取几何中全部显式描边段与隐式闭合段，避免纯描边路径受非描边段包围盒污染
// 入参: data 原始路径几何
// 返回: *Geometry 仅含描边段的新几何
func geometryStrokedOnly(data *Geometry) *Geometry {
	out := &Geometry{FillRule: data.FillRule}
	for _, fig := range data.Figures {
		cur := fig.StartPoint
		var active *GeometryFigure
		flush := func() {
			if active != nil {
				out.Figures = append(out.Figures, *active)
				active = nil
			}
		}
		for _, seg := range fig.Segments {
			if seg.IsStroked {
				if active == nil {
					active = &GeometryFigure{StartPoint: cur}
				}
				active.Segments = append(active.Segments, seg)
			} else {
				flush()
			}
			cur = seg.Point
		}
		if fig.IsClosed && cur != fig.StartPoint {
			if active == nil {
				active = &GeometryFigure{StartPoint: cur}
			}
			active.Segments = append(active.Segments, GeometrySegment{Kind: GeometryLine, Point: fig.StartPoint, IsStroked: true})
		}
		flush()
	}
	return out
}

// pathElementBounds 计算Path元素几何及描边（含MiterLimit斜接尖角与方帽/三角帽扩展）在指定变换矩阵下的精确轴对齐包围盒
// 入参: path 路径元素, local 有效页面变换矩阵
// 返回: Rect 变换后含描边外延的轴对齐包围盒, bool 是否非空, error 变换、几何或数值溢出错误
func pathElementBounds(path *Path, local Matrix) (Rect, bool, error) {
	if path == nil || path.Data == nil || len(path.Data.Figures) == 0 {
		return Rect{}, false, nil
	}
	data := path.Data
	dataMat := IdentityMatrix()
	geomMatrix := local
	if data.Transform != nil {
		if !geometryFillMatrixFinite(*data.Transform) {
			return Rect{}, false, fmt.Errorf("%w: path data transform", ErrInvalid)
		}
		dataMat = *data.Transform
		geomMatrix = strokePathCompose(local, dataMat)
		if !geometryFillMatrixFinite(geomMatrix) {
			return Rect{}, false, fmt.Errorf("%w: path data transform overflow", ErrLimit)
		}
	}
	if path.Stroke != nil && (!finite1(path.StrokeThickness) || path.StrokeThickness < 0) {
		return Rect{}, false, fmt.Errorf("%w: path stroke thickness", ErrInvalid)
	}
	if path.Stroke == nil || path.StrokeThickness <= 0 {
		if path.Fill == nil && path.Stroke != nil {
			return Rect{}, false, nil
		}
		return transformedGeometryBounds(data, geomMatrix)
	}
	if !finite1(path.StrokeMiterLimit) {
		return Rect{}, false, fmt.Errorf("%w: path stroke miter limit", ErrInvalid)
	}
	var fillBox Rect
	hasFill := false
	if path.Fill != nil {
		var err error
		fillBox, hasFill, err = transformedGeometryBounds(data, geomMatrix)
		if err != nil {
			return Rect{}, false, err
		}
	}
	box, hasBox, err := transformedGeometryBounds(geometryStrokedOnly(data), geomMatrix)
	if err != nil {
		return Rect{}, false, err
	}
	if !hasBox {
		return fillBox, hasFill, nil
	}
	half := 0.5 * path.StrokeThickness
	baseScale := 1.0
	if len(path.StrokeDashArray) > 0 && path.StrokeDashCap == LineCapSquare {
		baseScale = math.Sqrt2
	}
	padX := baseScale * half * fastHypot(local.A, local.C)
	padY := baseScale * half * fastHypot(local.B, local.D)
	if !finite2(padX, padY) {
		return Rect{}, false, fmt.Errorf("%w: path stroke padding overflow", ErrLimit)
	}
	minX, minY := box.X-padX, box.Y-padY
	maxX, maxY := box.X+box.Width+padX, box.Y+box.Height+padY
	includeLocal := func(pt Point) error {
		t := local.Transform(pt)
		if !finite2(t.X, t.Y) {
			return fmt.Errorf("%w: path stroke bounds overflow", ErrLimit)
		}
		minX, minY = math.Min(minX, t.X), math.Min(minY, t.Y)
		maxX, maxY = math.Max(maxX, t.X), math.Max(maxY, t.Y)
		return nil
	}
	addCap := func(pt, outDir Point, capStyle LineCap) error {
		switch capStyle {
		case LineCapSquare:
			n := Point{X: -outDir.Y, Y: outDir.X}
			if err := includeLocal(Point{X: pt.X + half*(outDir.X+n.X), Y: pt.Y + half*(outDir.Y+n.Y)}); err != nil {
				return err
			}
			return includeLocal(Point{X: pt.X + half*(outDir.X-n.X), Y: pt.Y + half*(outDir.Y-n.Y)})
		case LineCapTriangle:
			return includeLocal(Point{X: pt.X + half*outDir.X, Y: pt.Y + half*outDir.Y})
		}
		return nil
	}
	useMiter := path.StrokeLineJoin == "" || path.StrokeLineJoin == LineJoinMiter
	miterLimit := path.StrokeMiterLimit
	if miterLimit <= 0 {
		miterLimit = 10
	}
	if miterLimit < 1 {
		miterLimit = 1
	}
	addMiter := func(vertex, tIn, tOut Point) error {
		if !useMiter {
			return nil
		}
		u1 := Point{X: -tIn.X, Y: -tIn.Y}
		u2 := tOut
		bisector := Point{X: -(u1.X + u2.X), Y: -(u1.Y + u2.Y)}
		bLen := fastHypot(bisector.X, bisector.Y)
		if bLen <= 1e-12 {
			return nil
		}
		sinHalf := 0.5 * fastHypot(u1.X-u2.X, u1.Y-u2.Y)
		if sinHalf <= 1e-12 {
			if bLen <= 1 {
				return nil
			}
			dir := Point{X: -u1.X, Y: -u1.Y}
			bevelDist := half * miterLimit
			tangent := Point{X: -dir.Y, Y: dir.X}
			if err := includeLocal(Point{X: vertex.X + bevelDist*dir.X + half*tangent.X, Y: vertex.Y + bevelDist*dir.Y + half*tangent.Y}); err != nil {
				return err
			}
			return includeLocal(Point{X: vertex.X + bevelDist*dir.X - half*tangent.X, Y: vertex.Y + bevelDist*dir.Y - half*tangent.Y})
		}
		ratio := 1 / sinHalf
		if ratio <= 1 {
			return nil
		}
		dir := Point{X: bisector.X / bLen, Y: bisector.Y / bLen}
		if ratio <= miterLimit {
			return includeLocal(Point{X: vertex.X + half*ratio*dir.X, Y: vertex.Y + half*ratio*dir.Y})
		}
		bevelDist := half * miterLimit
		tangent := Point{X: -dir.Y, Y: dir.X}
		cosHalf := bLen / 2
		halfClip := (ratio - miterLimit) * half * sinHalf / max(cosHalf, 1e-12)
		if halfClip < 0 {
			halfClip = 0
		}
		if err := includeLocal(Point{X: vertex.X + bevelDist*dir.X + halfClip*tangent.X, Y: vertex.Y + bevelDist*dir.Y + halfClip*tangent.Y}); err != nil {
			return err
		}
		return includeLocal(Point{X: vertex.X + bevelDist*dir.X - halfClip*tangent.X, Y: vertex.Y + bevelDist*dir.Y - halfClip*tangent.Y})
	}
	type strokeSegDir struct {
		start   Point
		end     Point
		startT  Point
		endT    Point
		stroked bool
	}
	for _, fig := range data.Figures {
		var segs []strokeSegDir
		cur := fig.StartPoint
		for _, seg := range fig.Segments {
			st, et, ok := strokeSegmentUnitTangents(cur, seg, dataMat)
			if ok {
				segs = append(segs, strokeSegDir{
					start:   dataMat.Transform(cur),
					end:     dataMat.Transform(seg.Point),
					startT:  st,
					endT:    et,
					stroked: seg.IsStroked,
				})
			} else if !seg.IsStroked {
				segs = append(segs, strokeSegDir{stroked: false})
			}
			cur = seg.Point
		}
		if fig.IsClosed && cur != fig.StartPoint {
			p0, p1 := dataMat.Transform(cur), dataMat.Transform(fig.StartPoint)
			if d, ok := strokeUnitVector(p1.X-p0.X, p1.Y-p0.Y); ok {
				segs = append(segs, strokeSegDir{start: p0, end: p1, startT: d, endT: d, stroked: true})
			}
		}
		if len(segs) == 0 {
			continue
		}
		for i, s := range segs {
			if !s.stroked {
				continue
			}
			prevConnected := false
			if i > 0 && segs[i-1].stroked {
				prevConnected = true
			} else if fig.IsClosed && i == 0 && len(segs) > 1 && segs[len(segs)-1].stroked {
				prevConnected = true
			}
			nextConnected := false
			if i+1 < len(segs) && segs[i+1].stroked {
				nextConnected = true
				if err := addMiter(s.end, s.endT, segs[i+1].startT); err != nil {
					return Rect{}, false, err
				}
			} else if fig.IsClosed && i+1 == len(segs) && len(segs) > 1 && segs[0].stroked {
				nextConnected = true
				if err := addMiter(s.end, s.endT, segs[0].startT); err != nil {
					return Rect{}, false, err
				}
			}
			if !prevConnected {
				if err := addCap(s.start, Point{X: -s.startT.X, Y: -s.startT.Y}, path.StrokeStartLineCap); err != nil {
					return Rect{}, false, err
				}
			}
			if !nextConnected {
				if err := addCap(s.end, s.endT, path.StrokeEndLineCap); err != nil {
					return Rect{}, false, err
				}
			}
		}
	}
	out := Rect{X: minX, Y: minY, Width: maxX - minX, Height: maxY - minY}
	if hasFill {
		out = rectUnion(fillBox, out)
	}
	if !finite6(out.X, out.Y, out.Width, out.Height, out.X+out.Width, out.Y+out.Height) {
		return Rect{}, false, fmt.Errorf("%w: path stroke bounds overflow", ErrLimit)
	}
	return out, true, nil
}

// strokeUnitVector 将二维向量归一化为单位向量，零长或非有限向量返回false
// 入参: dx 横向分量, dy 纵向分量
// 返回: Point 单位向量, bool 是否有效归一化
func strokeUnitVector(dx, dy float64) (Point, bool) {
	length := fastHypot(dx, dy)
	if !finite1(length) || length <= 1e-12 {
		return Point{}, false
	}
	return Point{X: dx / length, Y: dy / length}, true
}

// strokeSegmentUnitTangents 计算单个几何段在经dataMat映射后起点与终点的单位前进切向量
// 入参: start 局部起点, seg 局部几何段, dataMat 路径几何附加变换矩阵
// 返回: Point 起点单位切线, Point 终点单位切线, bool 线段是否非退化
func strokeSegmentUnitTangents(start Point, seg GeometrySegment, dataMat Matrix) (Point, Point, bool) {
	p0 := dataMat.Transform(start)
	p1 := dataMat.Transform(seg.Point)
	switch seg.Kind {
	case GeometryLine:
		d, ok := strokeUnitVector(p1.X-p0.X, p1.Y-p0.Y)
		return d, d, ok
	case GeometryQuadratic:
		c := dataMat.Transform(seg.Control1)
		st, okS := strokeUnitVector(c.X-p0.X, c.Y-p0.Y)
		if !okS {
			st, okS = strokeUnitVector(p1.X-p0.X, p1.Y-p0.Y)
		}
		et, okE := strokeUnitVector(p1.X-c.X, p1.Y-c.Y)
		if !okE {
			et, okE = strokeUnitVector(p1.X-p0.X, p1.Y-p0.Y)
		}
		return st, et, okS && okE
	case GeometryCubic:
		c1, c2 := dataMat.Transform(seg.Control1), dataMat.Transform(seg.Control2)
		st, okS := strokeUnitVector(c1.X-p0.X, c1.Y-p0.Y)
		if !okS {
			st, okS = strokeUnitVector(c2.X-p0.X, c2.Y-p0.Y)
		}
		if !okS {
			st, okS = strokeUnitVector(p1.X-p0.X, p1.Y-p0.Y)
		}
		et, okE := strokeUnitVector(p1.X-c2.X, p1.Y-c2.Y)
		if !okE {
			et, okE = strokeUnitVector(p1.X-c1.X, p1.Y-c1.Y)
		}
		if !okE {
			et, okE = strokeUnitVector(p1.X-p0.X, p1.Y-p0.Y)
		}
		return st, et, okS && okE
	case GeometryArc:
		arc, ok, err := geometryArcCenter(start, seg)
		if err != nil || !ok {
			d, ok := strokeUnitVector(p1.X-p0.X, p1.Y-p0.Y)
			return d, d, ok
		}
		sign := 1.0
		if !seg.SweepClockwise {
			sign = -1
		}
		scale := max(arc.rx, arc.ry)
		rxN, ryN := arc.rx/scale, arc.ry/scale
		u := Point{X: rxN * arc.cosPhi, Y: rxN * arc.sinPhi}
		v := Point{X: -ryN * arc.sinPhi, Y: ryN * arc.cosPhi}
		tanAt := func(theta float64) (Point, bool) {
			s, c := math.Sincos(theta)
			lx := sign * (-u.X*s + v.X*c)
			ly := sign * (-u.Y*s + v.Y*c)
			return strokeUnitVector(dataMat.A*lx+dataMat.C*ly, dataMat.B*lx+dataMat.D*ly)
		}
		st, okS := tanAt(arc.theta1)
		et, okE := tanAt(arc.theta2)
		return st, et, okS && okE
	default:
		return Point{}, Point{}, false
	}
}

// rectUnion 返回两个轴对齐矩形的最小并集矩形
// 入参: a 第一个矩形, b 第二个矩形
// 返回: Rect 合并后的最小外接矩形
func rectUnion(a, b Rect) Rect {
	minX := min(a.X, b.X)
	minY := min(a.Y, b.Y)
	maxX := max(a.X+a.Width, b.X+b.Width)
	maxY := max(a.Y+a.Height, b.Y+b.Height)
	return Rect{X: minX, Y: minY, Width: maxX - minX, Height: maxY - minY}
}

// rectIntersect 计算两个轴对齐矩形的交集，不相交时返回零矩形和false
// 入参: a 第一个矩形, b 第二个矩形
// 返回: Rect 交集矩形, bool 是否存在非空交集
func rectIntersect(a, b Rect) (Rect, bool) {
	minX := max(a.X, b.X)
	minY := max(a.Y, b.Y)
	maxX := min(a.X+a.Width, b.X+b.Width)
	maxY := min(a.Y+a.Height, b.Y+b.Height)
	if maxX < minX || maxY < minY {
		return Rect{}, false
	}
	return Rect{X: minX, Y: minY, Width: maxX - minX, Height: maxY - minY}, true
}

// validateFixedNames 规范化固定布局名称并校验部件内的标识唯一性
// 入参: root 部件根元素, format 文档格式
// 返回: error 错误信息
func validateFixedNames(root *xmlElement, format Format) error {
	return validateFixedNamesSeen(root, format, make(map[string]bool))
}

// validateFixedNamesSeen 共用名称校验并累积部件内标识，用于已闭合引用的增量处理
// 入参: root 当前元素树, format 文档格式, seen 本部件已经使用的标识
// 返回: error 名称或重复标识错误
func validateFixedNamesSeen(root *xmlElement, format Format, seen map[string]bool) error {
	namespace := formatNamespace(format)
	var visit func(*xmlElement, bool) error
	visit = func(node *xmlElement, resource bool) error {
		if node.Name.Space != namespace {
			return nil
		}
		switch node.Name.Local {
		case "FixedPage", "Canvas", "Path", "Glyphs", "LinkTarget":
			for i, attr := range node.Attr {
				if attr.Name.Space != "" || attr.Name.Local != "Name" {
					continue
				}
				identifier := format != FormatOpenXPS || node.Name.Local != "LinkTarget"
				value := attr.Value
				if identifier {
					value = strings.Trim(value, " \t\r\n")
				}
				if resource || !fixedNamePattern(value) || identifier && (!xmlNCName(value) || seen[value]) {
					return fmt.Errorf("%w: invalid or duplicate Name %q on %s", ErrInvalid, attr.Value, node.Name.Local)
				}
				if identifier {
					seen[value] = true
				}
				node.Attr[i].Value = value
			}
		}
		for _, child := range node.Children {
			if err := visit(child, resource || node.Name.Local == "ResourceDictionary"); err != nil {
				return err
			}
		}
		return nil
	}
	return visit(root, false)
}

// corePropertyEncodeLanguages 校验核心属性语言映射的允许元素与语言标签词法
// 入参: p 核心属性
// 返回: error 元素不支持、属性省略或标签错误
func corePropertyEncodeLanguages(p *CoreProperties) error {
	for local, raw := range p.Languages {
		var name xml.Name
		found := false
		for _, candidate := range corePropertyNames {
			if candidate.Local == local && corePropertyAllowsLanguage(candidate) {
				name, found = candidate, true
				break
			}
		}
		if !found {
			return fmt.Errorf("%w: xml:lang not allowed on core property %q", ErrInvalid, local)
		}
		present := false
		if local == "keywords" {
			present = p.Keywords != nil || len(p.KeywordValues) != 0
		} else if field := corePropertyField(p, name); field != nil && *field != nil {
			present = true
		}
		if !present {
			return fmt.Errorf("%w: xml:lang specified for omitted core property %q", ErrInvalid, local)
		}
		if _, err := corePropertyLanguage(raw); err != nil {
			return err
		}
	}
	return nil
}

// corePropertyEncodeKeywords 校验cp:keywords混合词条并核对与Keywords聚合文本的一致性
// 入参: p 核心属性
// 返回: string 聚合关键词文本, bool 是否包含KeywordValues词条, error 文本、语言或聚合冲突错误
func corePropertyEncodeKeywords(p *CoreProperties) (string, bool, error) {
	if len(p.KeywordValues) == 0 {
		return "", false, nil
	}
	var combined strings.Builder
	for _, item := range p.KeywordValues {
		if !xmlTextValid(item.Value) {
			return "", false, fmt.Errorf("%w: core property keywords XML text", ErrInvalid)
		}
		if item.IsText {
			if item.Language != nil {
				return "", false, fmt.Errorf("%w: core property keywords text fragment cannot carry xml:lang", ErrInvalid)
			}
		} else if item.Language != nil {
			if _, err := corePropertyLanguage(*item.Language); err != nil {
				return "", false, err
			}
		}
		combined.WriteString(item.Value)
	}
	text := combined.String()
	if p.Keywords != nil && *p.Keywords != text {
		return "", false, fmt.Errorf("%w: core property keywords text conflicts with KeywordValues", ErrInvalid)
	}
	return text, true, nil
}

// parseCorePropertiesWithOptions 按OPC模式及可选日期容错策略解析核心属性，跳过无效日期时写入诊断信息
// 入参: root 部件根节点, content 可选有序内容索引, part 部件URI, relaxDates 是否跳过无效日期声明
// 返回: *CoreProperties 独立核心属性, error 根节点、属性、语言、重复或日期错误
func parseCorePropertiesWithOptions(root *xmlElement, content *xmlContentReader, part string, relaxDates bool) (*CoreProperties, error) {
	if root == nil || root.Name != (xml.Name{Space: opcCoreNS, Local: "coreProperties"}) || !xmlWhitespace(root.Text) {
		return nil, fmt.Errorf("%w: core properties root or text", ErrInvalid)
	}
	if _, err := corePropertyAttributes(root, false, false); err != nil {
		return nil, err
	}
	result := &CoreProperties{}
	seen := make(map[xml.Name]bool, len(root.Children))
	for _, child := range root.Children {
		field := corePropertyField(result, child.Name)
		isKeywords := child.Name == (xml.Name{Space: opcCoreNS, Local: "keywords"})
		if field == nil || seen[child.Name] || !isKeywords && len(child.Children) != 0 {
			return nil, fmt.Errorf("%w: unknown, repeated or nested core property {%s}%s", ErrInvalid, child.Name.Space, child.Name.Local)
		}
		seen[child.Name] = true
		date := child.Name.Space == dcTermsNS && (child.Name.Local == "created" || child.Name.Local == "modified")
		lang, typeErr, err := corePropertyAttributesWithMode(child, date, corePropertyAllowsLanguage(child.Name), relaxDates)
		if err != nil {
			return nil, err
		}
		if typeErr != "" {
			result.Diagnostics = append(result.Diagnostics, Diagnostic{Part: part, Element: child.Name.Local, Attribute: "xsi:type", Message: typeErr})
			continue
		}
		if isKeywords && len(child.Children) != 0 {
			combined, values, err := parseCoreKeywords(child, content)
			if err != nil {
				return nil, err
			}
			if lang != nil {
				if result.Languages == nil {
					result.Languages = make(map[string]string)
				}
				result.Languages[child.Name.Local] = *lang
			}
			*field = &combined
			result.KeywordValues = values
			continue
		}
		value := child.Text
		printed := child.Name == (xml.Name{Space: opcCoreNS, Local: "lastPrinted"})
		if date || printed {
			value = strings.Trim(value, " \t\r\n")
			if !xmlDateValue(value, printed) {
				if relaxDates {
					result.Diagnostics = append(result.Diagnostics, Diagnostic{Part: part, Element: child.Name.Local, Message: fmt.Sprintf("core property %s date declaration", child.Name.Local)})
					continue
				}
				return nil, fmt.Errorf("%w: core property %s date declaration", ErrInvalid, child.Name.Local)
			}
		}
		if lang != nil {
			if result.Languages == nil {
				result.Languages = make(map[string]string)
			}
			result.Languages[child.Name.Local] = *lang
		}
		*field = &value
	}
	return result, nil
}

// parseCoreKeywords 解析cp:keywords内的混合文本及cp:value子元素，并保持文档顺序
// 入参: node keywords元素, content 可选有序内容索引
// 返回: string 聚合关键词文本, []CoreKeyword 有序混合条目, error 非法子元素或属性错误
func parseCoreKeywords(node *xmlElement, content *xmlContentReader) (string, []CoreKeyword, error) {
	byNode := make(map[*xmlElement]CoreKeyword, len(node.Children))
	for _, child := range node.Children {
		if child.Name != (xml.Name{Space: opcCoreNS, Local: "value"}) || len(child.Children) != 0 {
			return "", nil, fmt.Errorf("%w: invalid cp:keywords child {%s}%s", ErrInvalid, child.Name.Space, child.Name.Local)
		}
		lang, err := corePropertyAttributes(child, false, true)
		if err != nil {
			return "", nil, err
		}
		byNode[child] = CoreKeyword{Value: child.Text, Language: lang}
	}
	var combined strings.Builder
	var values []CoreKeyword
	appendText := func(text string) {
		if text == "" {
			return
		}
		combined.WriteString(text)
		if len(values) != 0 && values[len(values)-1].IsText {
			values[len(values)-1].Value += text
			return
		}
		values = append(values, CoreKeyword{Value: text, IsText: true})
	}
	if content != nil {
		if items, ok := content.nodes[node]; ok {
			for _, item := range items {
				if item.element != nil {
					entry := byNode[item.element]
					combined.WriteString(entry.Value)
					values = append(values, entry)
				} else if data, ok := item.token.(xml.CharData); ok {
					appendText(string(data))
				}
			}
			return combined.String(), values, nil
		}
	}
	appendText(node.Text)
	for _, child := range node.Children {
		entry := byNode[child]
		combined.WriteString(entry.Value)
		values = append(values, entry)
	}
	return combined.String(), values, nil
}

// corePropertyAllowsLanguage 判断核心属性元素按OPC第二版规范是否允许携带xml:lang属性
// 入参: name 元素展开名称
// 返回: bool 是否允许xml:lang
func corePropertyAllowsLanguage(name xml.Name) bool {
	return name.Space == dcNamespace || name.Space == dcTermsNS && (name.Local == "created" || name.Local == "modified") || name == (xml.Name{Space: opcCoreNS, Local: "keywords"}) || name == (xml.Name{Space: opcCoreNS, Local: "value"})
}

// corePropertyLanguage 按XML Schema xsd:language空白折叠规则与xml:lang语义校验语言标签
// 入参: value 语言属性值
// 返回: string 规范化语言标签, error 非法文本、全空白或语言标签错误
func corePropertyLanguage(value string) (string, error) {
	if !xmlTextValid(value) {
		return "", fmt.Errorf("%w: core property xml:lang XML text", ErrInvalid)
	}
	trimmed := strings.Trim(value, " \t\r\n")
	if trimmed == "" {
		if value != "" {
			return "", fmt.Errorf("%w: invalid core property xml:lang %q", ErrInvalid, value)
		}
		return "", nil
	}
	if !fixedLanguageTag(trimmed) {
		return "", fmt.Errorf("%w: invalid core property xml:lang %q", ErrInvalid, value)
	}
	return trimmed, nil
}

// corePropertyField 将扩展名称映射到对应字段，不合并不同命名空间中的同名属性
// 入参: properties 目标属性, name 元素扩展名称
// 返回: **string 字段位置，非核心属性返回nil
func corePropertyField(properties *CoreProperties, name xml.Name) **string {
	switch name.Space {
	case opcCoreNS:
		switch name.Local {
		case "category":
			return &properties.Category
		case "contentStatus":
			return &properties.ContentStatus
		case "contentType":
			return &properties.ContentType
		case "keywords":
			return &properties.Keywords
		case "lastModifiedBy":
			return &properties.LastModifiedBy
		case "lastPrinted":
			return &properties.LastPrinted
		case "revision":
			return &properties.Revision
		case "version":
			return &properties.Version
		}
	case dcNamespace:
		switch name.Local {
		case "creator":
			return &properties.Creator
		case "description":
			return &properties.Description
		case "identifier":
			return &properties.Identifier
		case "language":
			return &properties.Language
		case "subject":
			return &properties.Subject
		case "title":
			return &properties.Title
		}
	case dcTermsNS:
		switch name.Local {
		case "created":
			return &properties.Created
		case "modified":
			return &properties.Modified
		}
	}
	return nil
}

// corePropertyAttributes 校验OPC核心属性允许的属性集合、可选xml:lang及日期字段必需的QName类型
// 入参: node 属性节点, date 是否为创建或修改日期, allowLanguage 是否允许xml:lang
// 返回: *string 可选语言标签, error 属性、语言或类型声明错误
func corePropertyAttributes(node *xmlElement, date, allowLanguage bool) (*string, error) {
	lang, _, err := corePropertyAttributesWithMode(node, date, allowLanguage, false)
	return lang, err
}

// corePropertyAttributesWithMode 校验核心属性节点属性，在宽松日期模式下将缺失或非法的xsi:type作为诊断文本返回
// 入参: node 属性节点, date 是否为创建或修改日期, allowLanguage 是否允许xml:lang, relaxDateType 是否放宽日期类型错误
// 返回: *string 可选语言标签, string 宽松模式下跳过的日期类型诊断, error 致命属性或语言错误
func corePropertyAttributesWithMode(node *xmlElement, date, allowLanguage, relaxDateType bool) (*string, string, error) {
	typed := false
	dateTypeErr := ""
	var language *string
	for _, attribute := range node.Attr {
		if attribute.Name.Space == xmlnsNamespace || attribute.Name == (xml.Name{Local: "xmlns"}) {
			continue
		}
		if attribute.Name == (xml.Name{Space: xmlNamespace, Local: "lang"}) {
			if !allowLanguage {
				return nil, "", fmt.Errorf("%w: xml:lang not allowed on core property %s", ErrInvalid, node.Name.Local)
			}
			lang, err := corePropertyLanguage(attribute.Value)
			if err != nil {
				return nil, "", err
			}
			language = &lang
			continue
		}
		if attribute.Name.Space != xsiNamespace {
			return nil, "", fmt.Errorf("%w: core property attribute {%s}%s", ErrInvalid, attribute.Name.Space, attribute.Name.Local)
		}
		switch attribute.Name.Local {
		case "type":
			if !date || !coreDateType(node, attribute.Value) {
				if date && relaxDateType {
					dateTypeErr = "core property date type"
					continue
				}
				return nil, "", fmt.Errorf("%w: core property date type", ErrInvalid)
			}
			typed = true
		case "nil":
			return nil, "", fmt.Errorf("%w: xsi:nil on a non-nillable core property", ErrInvalid)
		case "schemaLocation", "noNamespaceSchemaLocation":
		default:
			return nil, "", fmt.Errorf("%w: core property schema attribute %s", ErrInvalid, attribute.Name.Local)
		}
	}
	if date && !typed {
		if relaxDateType {
			if dateTypeErr == "" {
				dateTypeErr = "missing core property date type"
			}
			return language, dateTypeErr, nil
		}
		return nil, "", fmt.Errorf("%w: missing core property date type", ErrInvalid)
	}
	return language, dateTypeErr, nil
}

// coreDateType 按节点的命名空间作用域解析日期类型，不固定dcterms前缀名称
// 入参: node 日期节点, value QName类型声明
// 返回: bool 是否解析为Dublin Core的W3CDTF
func coreDateType(node *xmlElement, value string) bool {
	value = strings.Trim(value, " \t\r\n")
	prefix, local := "", value
	if colon := strings.IndexByte(value, ':'); colon >= 0 {
		prefix, local = value[:colon], value[colon+1:]
		if !xmlNCName(prefix) {
			return false
		}
	}
	return xmlNCName(local) && local == "W3CDTF" && node.Namespaces[prefix] == dcTermsNS
}

// discardControlTarget 校验释放提示的单一包级关系，不把同目标的重复关系视为合法合并
// 入参: relations 包根关系, format 包格式
// 返回: string 规范化部件名，未关联为空, error 数量、模式或目标错误
func discardControlTarget(relations []Relationship, format Format) (string, error) {
	kind := formatNamespace(format) + "/discard-control"
	part := ""
	for _, relation := range relations {
		if relation.Type != kind {
			continue
		}
		if part != "" {
			return "", fmt.Errorf("%w: multiple discard control relationships", ErrInvalid)
		}
		if relation.TargetMode != "" && relation.TargetMode != TargetModeInternal {
			return "", fmt.Errorf("%w: external discard control relationship", ErrInvalid)
		}
		var err error
		part, err = resolvePart("/", relation.Target)
		if err != nil {
			return "", err
		}
	}
	return part, nil
}

// readDiscardControl 校验释放提示结构，以包根解析引用，保留顺序、重复提示及空列表
// 入参: data 原始XML, part 提示部件名，用于自引用检查, format 格式, limits 包上限, ctx 取消Context
// 返回: *DiscardControl 独立结果, error XML、结构、自引用或取消错误
func readDiscardControl(data []byte, part string, format Format, limits Limits, ctx context.Context) (*DiscardControl, error) {
	if formatNamespace(format) == "" {
		return nil, fmt.Errorf("%w: discard control format", ErrInvalid)
	}
	if int64(len(data)) > min(limits.MaxMetadataBytes, limits.MaxPartBytes, limits.MaxPackageBytes) {
		return nil, fmt.Errorf("%w: discard control byte budget", ErrLimit)
	}
	root, err := decodeXMLVisit(data, limits, func(_ xml.Token, _ *xmlElement) error { return checkContext(ctx) })
	if err != nil {
		return nil, err
	}
	return processDiscardControl(root, part, format, ctx)
}

// processDiscardControl 按格式预处理释放提示兼容标记并校验结构，OpenXPS启用MCE，XPS 1.0按严格模式校验
// 入参: root 原始根节点, part 提示部件名, format 格式, ctx 取消Context
// 返回: *DiscardControl 独立提示, error 兼容性、结构、自引用或取消错误
func processDiscardControl(root *xmlElement, part string, format Format, ctx context.Context) (*DiscardControl, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	namespace := formatNamespace(format) + "/discard-control"
	if format == FormatOpenXPS {
		var err error
		root, err = preprocessXMLContext(root, []string{namespace}, ctx)
		if err != nil {
			return nil, err
		}
	}
	result, err := parseDiscardControl(root, part, namespace, func() error { return checkContext(ctx) })
	if err != nil {
		return nil, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return result, nil
}

// parseDiscardControl 解析两套正式模式共有的结构及包根引用语义，不解释未知扩展
// 入参: root 已完成相应格式兼容处理的根节点, part 提示部件名, namespace 提示命名空间, step 逐提示取消或预算检查
// 返回: *DiscardControl 已解析提示, error 结构、自引用或检查错误
func parseDiscardControl(root *xmlElement, part, namespace string, step func() error) (*DiscardControl, error) {
	if root.Name != (xml.Name{Space: namespace, Local: "DiscardControl"}) || !xmlWhitespace(root.Text) {
		return nil, fmt.Errorf("%w: discard control root", ErrInvalid)
	}
	for _, a := range root.Attr {
		if a.Name.Space != xmlnsNamespace && a.Name != (xml.Name{Local: "xmlns"}) {
			return nil, fmt.Errorf("%w: discard control attribute", ErrInvalid)
		}
	}
	result := &DiscardControl{}
	for _, node := range root.Children {
		if err := step(); err != nil {
			return nil, err
		}
		if node.Name != (xml.Name{Space: namespace, Local: "Discard"}) || len(node.Children) != 0 || !xmlWhitespace(node.Text) {
			return nil, fmt.Errorf("%w: discard hint element", ErrInvalid)
		}
		for _, a := range node.Attr {
			if a.Name.Space == xmlnsNamespace || a.Name == (xml.Name{Local: "xmlns"}) {
				continue
			}
			if a.Name.Space != "" || a.Name.Local != "Target" && a.Name.Local != "SentinelPage" {
				return nil, fmt.Errorf("%w: discard hint attribute", ErrInvalid)
			}
		}
		target, hasTarget := node.attribute("Target")
		sentinel, hasSentinel := node.attribute("SentinelPage")
		if !hasTarget || !hasSentinel {
			return nil, fmt.Errorf("%w: missing discard hint reference", ErrInvalid)
		}
		target, targetErr := resolvePart("/", structureURI(target))
		sentinel, sentinelErr := resolvePart("/", structureURI(sentinel))
		if targetErr != nil || sentinelErr != nil {
			result.Ignored++
			continue
		}
		if part != "" && (strings.EqualFold(part, target) || strings.EqualFold(part, sentinel)) {
			return nil, fmt.Errorf("%w: discard control references itself", ErrInvalid)
		}
		result.Hints = append(result.Hints, DiscardHint{Target: target, SentinelPage: sentinel})
	}
	return result, nil
}

// thumbnailTargets 校验内部缩略图关系，固定页面与MS-XPS 1.0固定文档只允许一个不同目标，包根不虚设额外数量限制
// 入参: source 来源部件, relations 原始关系, single 是否为固定页面或MS-XPS 1.0固定文档等单目标来源
// 返回: []string 去重目标，保留首次声明顺序, error 模式、URI或单目标数量错误
func thumbnailTargets(source string, relations []Relationship, single bool) ([]string, error) {
	seen := make(map[string]bool)
	var result []string
	for _, relation := range relations {
		if relation.Type != thumbnailRelationship {
			continue
		}
		if relation.TargetMode != "" && relation.TargetMode != TargetModeInternal {
			return nil, fmt.Errorf("%w: external thumbnail relationship", ErrInvalid)
		}
		part, err := resolvePart(source, relation.Target)
		if err != nil {
			return nil, err
		}
		key := strings.ToLower(part)
		if seen[key] {
			continue
		}
		seen[key] = true
		result = append(result, part)
		if single && len(result) > 1 {
			return nil, fmt.Errorf("%w: multiple page thumbnail parts", ErrInvalid)
		}
	}
	return result, nil
}

// thumbnailMedia 判断内容类型是否为允许的JPEG或PNG缩略图格式
// 入参: media 无参数内容类型
// 返回: bool 是否为JPEG或PNG
func thumbnailMedia(media string) bool {
	return strings.EqualFold(media, "image/jpeg") || strings.EqualFold(media, "image/png")
}

// String 返回故事片段类型的可读名称
// 返回: string 片段类型名称
func (t FragmentType) String() string {
	switch t {
	case FragmentContent:
		return "content"
	case FragmentHeader:
		return "header"
	case FragmentFooter:
		return "footer"
	default:
		return "unknown"
	}
}

// String 返回语义结构节点类型的可读名称
// 返回: string 节点类型名称
func (k StructureKind) String() string {
	switch k {
	case StructureSection:
		return "section"
	case StructureParagraph:
		return "paragraph"
	case StructureTable:
		return "table"
	case StructureRowGroup:
		return "rowgroup"
	case StructureRow:
		return "row"
	case StructureCell:
		return "cell"
	case StructureList:
		return "list"
	case StructureListItem:
		return "listitem"
	case StructureFigure:
		return "figure"
	case StructureNamedElement:
		return "namedelement"
	default:
		return "unknown"
	}
}

// Page 按文档序列中的顺序加载页面，尺寸以页面部件为准
// 入参: ctx 取消Context，nil采用Background, pageIndex 从零开始的页面序号
// 返回: *Page 页面内容, error 错误信息
func (r *Reader) Page(ctx context.Context, pageIndex int) (*Page, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	return r.readPageSceneLoaders(pageIndex, false, nil, nil, ctx)
}

// PagePart 按包内部件URI加载固定页面及资源，包括未列入主索引的辅助页面，不改变主阅读页序
// 入参: ctx 取消Context，nil采用Background, part 页面部件的包根URI，不含查询或片段
// 返回: *Page 独立页面内容，失败为nil, error 状态、URI、类型、结构、取消或资源错误
func (r *Reader) PagePart(ctx context.Context, part string) (*Page, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	page, err := r.readPagePartHeader(part, nil, ctx)
	if err != nil {
		return nil, err
	}
	return r.readPageSceneContentMode(page, false, false, nil, ctx)
}

// DocumentStructure 读取指定固定文档的结构，未关联结构部件时返回nil
// 入参: ctx 取消Context，nil采用Background, docIndex 从零开始的固定文档序号
// 返回: *DocumentStructure 独立结构数据, error 读取、模式、取消或页码错误
func (r *Reader) DocumentStructure(ctx context.Context, docIndex int) (*DocumentStructure, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	return r.readDocumentStructureContext(ctx, docIndex)
}

// StoryFragments 读取指定页面关联的全部故事片段，未关联部件时返回nil
// 入参: ctx 取消Context，nil采用Background, pageIndex 从零开始的全局页面序号
// 返回: *StoryFragments 独立片段数据, error 读取、取消或模式错误
func (r *Reader) StoryFragments(ctx context.Context, pageIndex int) (*StoryFragments, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	return r.readStoryFragmentsContext(ctx, pageIndex)
}

// ResolveLink 相对于源部件解析包内或外部链接，按声明顺序定位命名元素或页号，忽略未识别片段
// 未列入主阅读索引的页面Page为-1，外部目标保留原始声明且不执行网络访问
// 入参: ctx 取消Context，nil采用Background, source 源部件的包根URI, target 链接声明
// 返回: LinkTarget 目标及页面定位, error 输入、目标部件、取消或页面读取错误
func (r *Reader) ResolveLink(ctx context.Context, source, target string) (LinkTarget, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return LinkTarget{}, err
	}
	defer r.mu.RUnlock()
	result, _, _, err := r.resolveLinkLocked(ctx, source, target)
	return result, err
}

// StoryBounds 将指定页面关联的StoryFragments命名元素与页面绘制元素关联并计算其精确页面空间包围盒
// 按StoryFragments声明顺序深度优先返回全部NamedElement条目，页面未关联StoryFragments时返回nil, nil
// 入参: ctx 取消Context，nil采用Background, pageIndex 从零开始的全局页面序号
// 返回: []StoryElementBounds 按语义顺序排列的命名元素与包围盒列表, error 状态、页号、结构、页面、字体或取消错误
func (r *Reader) StoryBounds(ctx context.Context, pageIndex int) ([]StoryElementBounds, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	fragments, diag, err := r.readStoryFragmentsWithDiagnostic(ctx, pageIndex)
	if err != nil || fragments == nil {
		return nil, err
	}
	page, err := r.readPageSceneLoaders(pageIndex, false, nil, nil, ctx)
	if err != nil {
		return nil, err
	}
	named := make(map[string]storyNamedTarget)
	if err := indexNamedElements(page.Elements, IdentityMatrix(), 0, r.limits.MaxXMLDepth, named); err != nil {
		return nil, err
	}
	collect, flush := newWarningBuffer(r.warning)
	if diag != nil {
		emitWarning(collect, *diag)
	}
	pkg := *r.pkg
	pkg.warning = collect
	fonts := &fontCache{
		pkg:       &pkg,
		reader:    r,
		ctx:       ctx,
		locked:    true,
		data:      make(map[string][]byte),
		faces:     make(map[fontCacheKey]*fontSource),
		remaining: r.limits.MaxPackageBytes,
		maxFaces:  r.limits.MaxPartCount,
	}
	var out []StoryElementBounds
	var walkNodes func(fragIdx int, frag StoryFragment, nodes []ContentStructure, path []StructureKind) error
	walkNodes = func(fragIdx int, frag StoryFragment, nodes []ContentStructure, path []StructureKind) error {
		for _, node := range nodes {
			if err := checkContext(ctx); err != nil {
				return err
			}
			if node.Kind == StructureNamedElement {
				item := StoryElementBounds{
					StoryName:     cloneOptionalString(frag.StoryName),
					FragmentName:  cloneOptionalString(frag.FragmentName),
					FragmentType:  frag.Type,
					FragmentIndex: fragIdx,
					StructurePath: slices.Clone(path),
					NameReference: node.NameReference,
				}
				if target, ok := named[node.NameReference]; ok {
					box, hasBox, bErr := r.elementBoundsRecursive(ctx, page.Part, target.element, target.transform, false, 0, fonts)
					if bErr != nil {
						return bErr
					}
					item.Element = target.element
					item.Transform = target.transform
					item.Bounds = box
					item.HasBounds = hasBox
				}
				out = append(out, item)
				continue
			}
			if len(node.Children) > 0 {
				if err := walkNodes(fragIdx, frag, node.Children, append(path, node.Kind)); err != nil {
					return err
				}
			}
		}
		return nil
	}
	for idx, frag := range fragments.Fragments {
		if err := walkNodes(idx, frag, frag.Content, nil); err != nil {
			return nil, err
		}
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	fonts.replayWarnings()
	flush()
	return out, nil
}

// PageHeader 仅流式读取FixedPage根标签属性返回页面尺寸、裁剪区域、语言、名称与诊断信息，不解析整页子元素
// 入参: ctx 取消Context，nil采用Background, pageIndex 从零开始的全局页号
// 返回: *PageHeader 轻量页面头信息, error 状态、序号、媒体类型、XML、结构或取消错误
func (r *Reader) PageHeader(ctx context.Context, pageIndex int) (*PageHeader, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	if pageIndex < 0 || pageIndex >= len(r.pages) {
		return nil, fmt.Errorf("%w: page index out of range: %d", ErrInvalid, pageIndex)
	}
	return r.readPageHeaderStream(ctx, r.pages[pageIndex].Part)
}

// ElementBounds 计算Path、Glyphs或Canvas在指定页面及初始变换矩阵下的精确页面空间轴对齐包围盒
// 递归展开Canvas并结合字体真实度量与轮廓边界计算Glyphs包围盒，支持RenderTransform、完整描边（含斜接尖角与端帽）与Clip裁剪
// 入参: ctx 取消Context，nil采用Background, pageIndex 全局页号, elem 目标绘制元素, transform 初始父变换矩阵，零值按单位矩阵处理
// 返回: Rect 页面空间轴对齐包围盒, bool 是否存在非空有效包围盒, error 参数、字体、变换或取消错误
func (r *Reader) ElementBounds(ctx context.Context, pageIndex int, elem Element, transform Matrix) (Rect, bool, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return Rect{}, false, err
	}
	if err := r.readLock(); err != nil {
		return Rect{}, false, err
	}
	defer r.mu.RUnlock()
	if pageIndex < 0 || pageIndex >= len(r.pages) {
		return Rect{}, false, fmt.Errorf("%w: page index out of range: %d", ErrInvalid, pageIndex)
	}
	if elem == nil {
		return Rect{}, false, nil
	}
	if transform == (Matrix{}) {
		transform = IdentityMatrix()
	}
	if !geometryFillMatrixFinite(transform) {
		return Rect{}, false, fmt.Errorf("%w: non-finite element transform", ErrInvalid)
	}
	return r.elementBoundsInPart(ctx, r.pages[pageIndex].Part, elem, transform, true)
}

// ResolveLinkBounds 解析链接目标并同步返回其目标元素或目标页面的精确页面空间包围盒
// 外部链接或非固定页面资源返回有效LinkTarget并将bool置为false
// 入参: ctx 取消Context，nil采用Background, sourcePart 源部件包根URI, uri 待解析链接URI
// 返回: *LinkTarget 已解析链接目标, Rect 目标页面空间包围盒, bool 是否具备有效包围盒, error 解析、字体或取消错误
func (r *Reader) ResolveLinkBounds(ctx context.Context, sourcePart, uri string) (*LinkTarget, Rect, bool, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, Rect{}, false, err
	}
	defer r.mu.RUnlock()
	target, entry, anchor, err := r.resolveLinkLocked(ctx, sourcePart, uri)
	if err != nil {
		return nil, Rect{}, false, err
	}
	if target.External {
		return &target, Rect{}, false, nil
	}
	if target.Element != nil {
		if anchor != nil {
			anchor.boundsMu.Lock()
			if anchor.boundsReady {
				box, ok := anchor.bounds, anchor.hasBounds
				anchor.boundsMu.Unlock()
				return &target, box, ok, nil
			}
			anchor.boundsMu.Unlock()
		}
		box, ok, boundsErr := r.elementBoundsInPart(ctx, target.Part, target.Element, target.Transform, false)
		if boundsErr != nil {
			return nil, Rect{}, false, boundsErr
		}
		if anchor != nil && r.warning == nil {
			anchor.boundsMu.Lock()
			anchor.bounds, anchor.hasBounds, anchor.boundsReady = box, ok, true
			anchor.boundsMu.Unlock()
		}
		return &target, box, ok, nil
	}
	if target.Page >= 0 {
		if entry != nil && entry.pageWidth > 0 && entry.pageHeight > 0 {
			return &target, Rect{Width: entry.pageWidth, Height: entry.pageHeight}, true, nil
		}
		hdr, hdrErr := r.readPageHeaderStream(ctx, target.Part)
		if hdrErr != nil {
			return nil, Rect{}, false, hdrErr
		}
		return &target, Rect{Width: hdr.Width, Height: hdr.Height}, true, nil
	}
	if target.Part != "" {
		media, mediaErr := r.pkg.contentType(target.Part)
		if mediaErr != nil {
			return nil, Rect{}, false, &PartError{Part: target.Part, Err: mediaErr}
		}
		if matchStandardContentType(r.format, media, fixedContentType("fixedpage")) {
			hdr, hdrErr := r.readPageHeaderStream(ctx, target.Part)
			if hdrErr != nil {
				return nil, Rect{}, false, hdrErr
			}
			return &target, Rect{Width: hdr.Width, Height: hdr.Height}, true, nil
		}
	}
	return &target, Rect{}, false, nil
}

// CoreProperties 读取包级关系指向的核心属性，未关联时返回nil，不访问外部Schema或属性扩展
// 入参: ctx 取消Context，nil采用Background
// 返回: *CoreProperties 独立属性数据, error 关系、模式、日期、取消或资源错误
func (r *Reader) CoreProperties(ctx context.Context) (*CoreProperties, error) {
	return r.CorePropertiesWithOptions(ctx, nil)
}

// CorePropertiesWithOptions 按可选容错策略读取包级关系指向的核心属性，未关联时返回nil，不访问外部Schema或属性扩展
// 入参: ctx 取消Context，nil采用Background, options 读取选项，nil采用严格默认行为
// 返回: *CoreProperties 独立属性数据, error 关系、模式、日期、取消或资源错误
func (r *Reader) CorePropertiesWithOptions(ctx context.Context, options *CorePropertiesOptions) (*CoreProperties, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	relaxDates := options != nil && options.RelaxInvalidDates
	relations, err := r.pkg.relationshipsContext(ctx, "/")
	if err != nil {
		return nil, &PartError{Part: "/", Err: err}
	}
	part := ""
	for _, relation := range relations {
		if relation.Type != opcCoreRel {
			continue
		}
		if part != "" {
			return nil, fmt.Errorf("%w: multiple package core properties relationships", ErrInvalid)
		}
		if relation.TargetMode != TargetModeInternal {
			return nil, fmt.Errorf("%w: external package core properties", ErrInvalid)
		}
		part, err = resolvePart("/", relation.Target)
		if err != nil {
			return nil, err
		}
	}
	if part == "" {
		return nil, nil
	}
	media, err := r.pkg.contentType(part)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	if !strings.EqualFold(media, opcCoreType) {
		return nil, &PartError{Part: part, Err: fmt.Errorf("%w: core properties content type %q", ErrInvalid, media)}
	}
	data, err := r.pkg.readItemsContext(ctx, strings.ToLower(part), min(r.limits.MaxMetadataBytes, r.limits.MaxPartBytes))
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	root, content, err := decodeXMLContent(data, r.limits, ctx)
	if err == nil {
		var result *CoreProperties
		result, err = parseCorePropertiesWithOptions(root, content, part, relaxDates)
		if err == nil {
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
			result.Part = part
			return result, nil
		}
	}
	return nil, &PartError{Part: part, Err: err}
}

// DiscardControl 读取唯一包级释放提示关联，不执行资源释放或外部访问
// 结构错误单独报告，不影响调用方继续随机访问页面；包外及无效部件引用按规则忽略
// 入参: ctx 取消Context，nil采用Background
// 返回: *DiscardControl 独立提示，未关联时为nil, error 关联、结构、类型、资源、关闭或取消错误
func (r *Reader) DiscardControl(ctx context.Context) (*DiscardControl, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	relations, err := r.pkg.relationshipsContext(ctx, "/")
	if err != nil {
		return nil, err
	}
	part, err := discardControlTarget(relations, r.format)
	if err != nil || part == "" {
		return nil, err
	}
	media, err := r.pkg.contentType(part)
	if err != nil {
		return nil, err
	}
	if !matchStandardContentType(r.format, media, fixedContentType("discard-control")) {
		return nil, &PartError{Part: part, Err: fmt.Errorf("%w: discard control content type", ErrInvalid)}
	}
	data, err := r.pkg.readItemsContext(ctx, strings.ToLower(part), min(r.limits.MaxMetadataBytes, r.limits.MaxPartBytes, r.limits.MaxPackageBytes))
	if err != nil {
		return nil, err
	}
	result, err := readDiscardControl(data, part, r.format, r.limits, ctx)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	result.Part = PartInfo{Name: r.pkg.parts[strings.ToLower(part)].name, ContentType: media, Size: int64(len(data))}
	return result, nil
}

// ThumbnailParts 枚举包级、页面及MS-XPS 1.0固定文档缩略图并按部件身份去重，不读取图像内容
// 空来源或斜线表示包根，OpenXPS忽略文档级缩略图，其他非允许来源关联的缩略图予以忽略
// 入参: ctx 取消Context，nil采用Background, source 来源部件
// 返回: []PartInfo 独立目标索引，未关联为空, error 来源、关联、类型、数量、资源或关闭错误
func (r *Reader) ThumbnailParts(ctx context.Context, source string) ([]PartInfo, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	return r.thumbnailParts(source, ctx)
}

// Thumbnail 读取单一缩略图并保留原图数据，沿用Image的解码与资源上限
// 包根存在多个不同缩略图时返回ErrUnsupported，调用方可先枚举目标再使用Image明确选择
// 入参: ctx 取消Context，nil采用Background, source 包根、页面或MS-XPS 1.0固定文档, options 图像参数，nil采用默认值
// 返回: *ImageResource 独立图像，未关联为nil, error 关联、选择、解码、资源或关闭错误
func (r *Reader) Thumbnail(ctx context.Context, source string, options *ImageOptions) (*ImageResource, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	parts, err := r.thumbnailParts(source, ctx)
	if err != nil || len(parts) == 0 {
		return nil, err
	}
	if len(parts) > 1 {
		return nil, fmt.Errorf("%w: multiple package thumbnails require explicit selection", ErrUnsupported)
	}
	return r.readImage(ctx, parts[0].Name, options)
}

// readSequence 读取包级关系、文档序列及页面索引
// 返回: error 错误信息
func (r *Reader) readSequence() error {
	return r.readSequenceContext(nil)
}

// readSequenceContext 在取消检查下读取包级关系、文档序列及页面索引
// 入参: ctx 取消Context
// 返回: error 错误信息
func (r *Reader) readSequenceContext(ctx context.Context) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	parts, err := r.readDocumentPartsContext(ctx)
	if err != nil {
		return err
	}
	seenPages := make(map[string]bool)
	for _, part := range parts {
		if err := checkContext(ctx); err != nil {
			return err
		}
		doc, err := r.readDocumentContext(ctx, part, seenPages)
		if err != nil {
			return err
		}
		r.documents = append(r.documents, doc)
	}
	r.buildLinkIndexes()
	return checkContext(ctx)
}

// buildLinkIndexes 按声明顺序建立文档级命名链接倒排索引与部件页号映射，支撑O(1)链接与位置查询
func (r *Reader) buildLinkIndexes() {
	pageCount := len(r.pages)
	if pageCount > 0 {
		r.pageIndexByPart = make(map[string]int, pageCount)
		for index, page := range r.pages {
			r.pageIndexByPart[strings.ToLower(page.Part)] = index
		}
	}
	docCount := len(r.documents)
	if docCount > 0 {
		r.docRangeByPart = make(map[string][2]int, docCount)
		first := 0
		for docIndex, doc := range r.documents {
			r.docRangeByPart[strings.ToLower(doc.Part)] = [2]int{docIndex, first}
			first += len(doc.Pages)
		}
	}
	totalTargets := 0
	for i := range r.pages {
		totalTargets += len(r.pages[i].LinkTargets)
	}
	if totalTargets == 0 {
		return
	}
	r.namedLinkPage = make(map[string]int, totalTargets)
	if docCount > 1 {
		r.docNamedLinkPage = make([]map[string]int, docCount)
	}
	offset := 0
	for docIndex, doc := range r.documents {
		var docMap map[string]int
		if docCount > 1 {
			docTargets := 0
			for local := range doc.Pages {
				docTargets += len(doc.Pages[local].LinkTargets)
			}
			if docTargets > 0 {
				docMap = make(map[string]int, docTargets)
				r.docNamedLinkPage[docIndex] = docMap
			}
		}
		for local := range doc.Pages {
			globalIndex := offset + local
			for _, name := range r.pages[globalIndex].LinkTargets {
				if _, exists := r.namedLinkPage[name]; !exists {
					r.namedLinkPage[name] = globalIndex
				}
				if docMap != nil {
					if _, exists := docMap[name]; !exists {
						docMap[name] = globalIndex
					}
				}
			}
		}
		offset += len(doc.Pages)
	}
}

// readDocumentPartsContext 在取消检查下校验固定表示关联及文档序列，按声明顺序返回唯一文档URI
// 入参: ctx 取消Context
// 返回: []string 文档部件URI, error 关联、序列、引用、取消或读取错误
func (r *Reader) readDocumentPartsContext(ctx context.Context) ([]string, error) {
	if err := r.readFixedRepresentationContext(ctx); err != nil {
		return nil, err
	}
	return r.readDocumentReferencesContext(ctx)
}

// readFixedRepresentation 校验包根中的唯一内部固定表示关联，不要求序列部件已经到达
// 返回: error 关联、URI或读取错误
func (r *Reader) readFixedRepresentation() error {
	return r.readFixedRepresentationContext(nil)
}

// readFixedRepresentationContext 在取消检查下校验包根中的唯一内部固定表示关联，不要求序列部件已经到达
// 入参: ctx 取消Context
// 返回: error 关联、URI、取消或读取错误
func (r *Reader) readFixedRepresentationContext(ctx context.Context) error {
	rels, err := r.pkg.relationshipsContext(ctx, "/")
	if err != nil {
		return err
	}
	sequence := ""
	var selected Format
	for _, rel := range rels {
		var format Format
		switch rel.Type {
		case xpsNamespace + "/fixedrepresentation":
			format = FormatXPS
		case openXPSNamespace + "/fixedrepresentation":
			format = FormatOpenXPS
		default:
			continue
		}
		if sequence != "" {
			return fmt.Errorf("%w: multiple fixed representations", ErrInvalid)
		}
		if rel.TargetMode == TargetModeExternal {
			return fmt.Errorf("%w: external fixed representation", ErrInvalid)
		}
		sequence, err = resolvePart("/", rel.Target)
		if err != nil {
			return err
		}
		selected = format
	}
	if sequence == "" {
		return fmt.Errorf("%w: missing fixed representation relationship", ErrInvalid)
	}
	r.sequence, r.format = sequence, selected
	return nil
}

// readDocumentReferences 按已确认的固定表示读取完整文档序列，不重新解析包根关联
// 返回: []string 唯一文档URI, error 序列、引用或读取错误
func (r *Reader) readDocumentReferences() ([]string, error) {
	return r.readDocumentReferencesContext(nil)
}

// readDocumentReferencesContext 在取消检查下按已确认的固定表示读取完整文档序列
// 入参: ctx 取消Context
// 返回: []string 唯一文档URI, error 序列、引用、取消或读取错误
func (r *Reader) readDocumentReferencesContext(ctx context.Context) ([]string, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if r.fixedXML == nil {
		typeName, err := r.pkg.contentType(r.sequence)
		if err != nil {
			return nil, &PartError{Part: r.sequence, Err: err}
		}
		if !matchStandardContentType(r.format, typeName, fixedContentType("fixeddocumentsequence")) {
			return nil, &PartError{Part: r.sequence, Err: fmt.Errorf("%w: unexpected content type %q", ErrInvalid, typeName)}
		}
		doc, root, err := r.pkg.readXMLPartFlat(r.sequence, ctx, r.limits)
		if err != nil {
			return nil, &PartError{Part: r.sequence, Err: err}
		}
		if doc != nil {
			nsID := formatFlatNSID(r.format)
			keyNSID := formatFlatKeyNSID(r.format)
			if !doc.hasMCE && !doc.hasNonWSText && doc.root >= 0 && doc.namespacesUnderstood(nsID, keyNSID) {
				parts, ok, ferr := parseDocumentReferencesFlat(ctx, doc, r.sequence, nsID)
				if ok {
					releaseFlatXMLDoc(doc)
					return parts, ferr
				}
			}
			root, err = doc.toXMLElement(ctx)
			releaseFlatXMLDoc(doc)
			if err != nil {
				return nil, &PartError{Part: r.sequence, Err: err}
			}
		}
		root, err = r.validateFixedRoot(r.sequence, "FixedDocumentSequence", root, ctx)
		if err != nil {
			return nil, err
		}
		return extractDocumentReferences(ctx, r.sequence, root)
	}
	root, err := r.readFixedPartLoader(r.sequence, "fixeddocumentsequence", "FixedDocumentSequence", nil, ctx)
	if err != nil {
		return nil, err
	}
	return extractDocumentReferences(ctx, r.sequence, root)
}

// readDocument 读取单个固定文档并收集页面索引
// 入参: part 文档部件, seenPages 已引用页面
// 返回: Document 文档索引, error 错误信息
func (r *Reader) readDocument(part string, seenPages map[string]bool) (Document, error) {
	return r.readDocumentContext(nil, part, seenPages)
}

// readDocumentContext 在取消检查下读取单个固定文档并收集页面索引
// 入参: ctx 取消Context, part 文档部件, seenPages 已引用页面
// 返回: Document 文档索引, error 错误信息
func (r *Reader) readDocumentContext(ctx context.Context, part string, seenPages map[string]bool) (Document, error) {
	if err := checkContext(ctx); err != nil {
		return Document{}, err
	}
	if r.fixedXML == nil {
		typeName, err := r.pkg.contentType(part)
		if err != nil {
			return Document{}, &PartError{Part: part, Err: err}
		}
		if !matchStandardContentType(r.format, typeName, fixedContentType("fixeddocument")) {
			return Document{}, &PartError{Part: part, Err: fmt.Errorf("%w: unexpected content type %q", ErrInvalid, typeName)}
		}
		docXML, root, err := r.pkg.readXMLPartFlat(part, ctx, r.limits)
		if err != nil {
			return Document{}, &PartError{Part: part, Err: err}
		}
		if docXML != nil {
			nsID := formatFlatNSID(r.format)
			keyNSID := formatFlatKeyNSID(r.format)
			if !docXML.hasMCE && !docXML.hasNonWSText && docXML.root >= 0 && docXML.namespacesUnderstood(nsID, keyNSID) {
				pages, ok, ferr := parseDocumentPagesFlat(ctx, docXML, part, r.format, nsID)
				if ok {
					releaseFlatXMLDoc(docXML)
					if ferr != nil {
						return Document{Part: part}, ferr
					}
					doc := Document{Part: part, Pages: make([]PageReference, 0, len(pages))}
					for _, page := range pages {
						if err := r.appendDocumentPage(&doc, page, seenPages); err != nil {
							return doc, err
						}
					}
					return doc, nil
				}
			}
			root, err = docXML.toXMLElement(ctx)
			releaseFlatXMLDoc(docXML)
			if err != nil {
				return Document{}, &PartError{Part: part, Err: err}
			}
		}
		root, err = r.validateFixedRoot(part, "FixedDocument", root, ctx)
		if err != nil {
			return Document{}, err
		}
		return r.extractDocumentPages(ctx, part, root, seenPages)
	}
	root, err := r.readFixedPartLoader(part, "fixeddocument", "FixedDocument", nil, ctx)
	if err != nil {
		return Document{}, err
	}
	return r.extractDocumentPages(ctx, part, root, seenPages)
}

// extractDocumentPages 从已校验的FixedDocument树提取并追加页面引用索引
// 入参: ctx 取消Context, part 文档部件URI, root 根节点, seenPages 已引用页面集合
// 返回: Document 文档索引, error 页面引用或预算错误
func (r *Reader) extractDocumentPages(ctx context.Context, part string, root *xmlElement, seenPages map[string]bool) (Document, error) {
	doc := Document{Part: part}
	for _, child := range root.Children {
		if err := checkContext(ctx); err != nil {
			return Document{}, err
		}
		page, err := r.readPageReference(part, child)
		if err != nil {
			return doc, err
		}
		if err := r.appendDocumentPage(&doc, page, seenPages); err != nil {
			return doc, err
		}
	}
	return doc, nil
}

// validateFixedRoot 对已解码的固定布局XML树执行MCE预处理、根名称、结构与名称校验
// 入参: part 部件URI, rootName 预期根本地名, root 原始根节点, ctx 取消Context
// 返回: *xmlElement 预处理后的根节点, error 预处理、结构、名称或取消错误
func (r *Reader) validateFixedRoot(part, rootName string, root *xmlElement, ctx context.Context) (*xmlElement, error) {
	namespace := formatNamespace(r.format)
	var err error
	root, err = preprocessXMLContext(root, []string{namespace, formatKeyNamespace(r.format)}, ctx)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	if root.Name.Space != namespace || root.Name.Local != rootName {
		return nil, &PartError{Part: part, Element: root.Name.Local, Err: fmt.Errorf("%w: unexpected root {%s}%s", ErrInvalid, root.Name.Space, root.Name.Local)}
	}
	if err := validateFixedStructure(root, r.format); err != nil {
		return nil, &PartError{Part: part, Element: root.Name.Local, Err: err}
	}
	if err := validateFixedNames(root, r.format); err != nil {
		return nil, &PartError{Part: part, Element: root.Name.Local, Err: err}
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return root, nil
}

// appendDocumentPage 将已校验引用加入文档及全局索引，限制总页数并排除跨文档重复页面
// 入参: document 所属文档, page 页面引用, seenPages 已引用页面
// 返回: error 页数预算或引用重复错误
func (r *Reader) appendDocumentPage(document *Document, page PageReference, seenPages map[string]bool) error {
	if len(r.pages) >= r.limits.MaxPageCount {
		return fmt.Errorf("%w: page count", ErrLimit)
	}
	key := strings.ToLower(page.Part)
	if seenPages[key] {
		return &PartError{Part: document.Part, Element: "PageContent", Err: fmt.Errorf("%w: duplicate page reference %s", ErrInvalid, page.Part)}
	}
	seenPages[key] = true
	document.Pages = append(document.Pages, page)
	r.pages = append(r.pages, page)
	return nil
}

// readPageReference 读取页面引用及其链接目标
// 入参: source 来源文档部件, node 已完成结构与名称校验的页面引用元素
// 返回: PageReference 页面引用, error 错误信息
func (r *Reader) readPageReference(source string, node *xmlElement) (PageReference, error) {
	page := PageReference{}
	part, err := referencePart(source, node)
	if err != nil {
		return page, err
	}
	page.Part = part
	for _, attribute := range []struct {
		name  string
		value *float64
	}{{"Width", &page.Width}, {"Height", &page.Height}} {
		if text, ok := node.attribute(attribute.name); ok {
			value, err := xmlNumber(text)
			if err != nil || value < 1 {
				return page, &PartError{Part: source, Element: node.Name.Local, Err: fmt.Errorf("%w: invalid %s", ErrInvalid, attribute.name)}
			}
			*attribute.value = value
		}
	}
	for _, container := range node.Children {
		for _, target := range container.Children {
			name, _ := target.attribute("Name")
			page.LinkTargets = append(page.LinkTargets, name)
		}
	}
	return page, nil
}

// pageLocation 按全局零基页号查找所属固定文档部件、文档序号与文档内局部零基页号
// 入参: index 全局零基页号
// 返回: string 所属固定文档部件URI, int 文档序号, int 文档内局部页号，未命中时返回空串及两个-1
func (r *Reader) pageLocation(index int) (string, int, int) {
	if index < 0 {
		return "", -1, -1
	}
	offset := 0
	for docIndex, doc := range r.documents {
		if index < offset+len(doc.Pages) {
			return doc.Part, docIndex, index - offset
		}
		offset += len(doc.Pages)
	}
	return "", -1, -1
}

// readPage 在调用方持有阅读器读锁时加载页面及绑定资源
// 入参: index 页面序号
// 返回: *Page 独立页面, error 读取或解析错误
func (r *Reader) readPage(index int) (*Page, error) {
	return r.readPageSceneLoaders(index, false, nil, nil, nil)
}

// readPageSceneLoaders 共用页面解析流程，允许调用方提供私有XML读取与字典缓存
// 入参: index 页面序号, retainVisuals 是否保留视觉索引, load 页面XML读取器, dictionaries 字典读取器, ctx 取消Context
// 返回: *Page 独立页面, error 读取、解析、预算或取消错误
func (r *Reader) readPageSceneLoaders(index int, retainVisuals bool, load xmlPartLoader, dictionaries resourceLoader, ctx context.Context) (*Page, error) {
	page, err := r.readPageHeader(index, load, ctx)
	if err != nil {
		return nil, err
	}
	page.LinkTargets = slices.Clone(r.pages[index].LinkTargets)
	return r.readPageSceneContentMode(page, retainVisuals, false, dictionaries, ctx)
}

// readPageHeader 加载并校验页面树及尺寸，不解析资源或物化场景
// 入参: index 页面序号, load 页面XML读取器, ctx 取消Context
// 返回: *Page 私有页面头及源树, error 状态、读取、结构或尺寸错误
func (r *Reader) readPageHeader(index int, load xmlPartLoader, ctx context.Context) (*Page, error) {
	if r.closed {
		return nil, ErrClosed
	}
	if index < 0 || index >= len(r.pages) {
		return nil, fmt.Errorf("%w: page index out of range: %d", ErrInvalid, index)
	}
	return r.readPagePartHeader(r.pages[index].Part, load, ctx)
}

// readPagePartHeader 共用按部件URI加载的页面头校验，不通过临时主索引读取辅助页面
// 入参: part 页面部件URI, load 页面XML读取器, ctx 取消Context
// 返回: *Page 私有页面头及源树，失败为nil, error 状态、URI、读取、结构或尺寸错误
func (r *Reader) readPagePartHeader(part string, load xmlPartLoader, ctx context.Context) (*Page, error) {
	if r.closed {
		return nil, ErrClosed
	}
	if r.pkg == nil {
		return nil, fmt.Errorf("%w: uninitialized reader", ErrInvalid)
	}
	part, err := opcPartName(part)
	if err != nil {
		return nil, err
	}
	root, err := r.readFixedPartLoader(part, "fixedpage", "FixedPage", load, ctx)
	if err != nil {
		return nil, err
	}
	return parsePageHeader(root, part, r.format)
}

// readPageHeaderFlatOrXML 优先用无指针扁平XML表读取并校验FixedPage页头，含MCE或资源字典时按需转xmlElement回退
// 入参: ctx 取消Context, index 全局零基页号（负值表示按part加载）, part 可选页面部件URI
// 返回: *Page 已校验页面头, *flatXMLDoc 扁平XML句柄（非nil时调用方须归还）, error 状态、读取、结构或取消错误
func (r *Reader) readPageHeaderFlatOrXML(ctx context.Context, index int, part string) (*Page, *flatXMLDoc, error) {
	if err := checkContext(ctx); err != nil {
		return nil, nil, err
	}
	if r.closed {
		return nil, nil, ErrClosed
	}
	if r.pkg == nil {
		return nil, nil, fmt.Errorf("%w: uninitialized reader", ErrInvalid)
	}
	if index >= 0 {
		if index >= len(r.pages) {
			return nil, nil, fmt.Errorf("%w: page index out of range: %d", ErrInvalid, index)
		}
		part = r.pages[index].Part
	}
	if r.fixedXML != nil {
		var page *Page
		var err error
		if index >= 0 {
			page, err = r.readPageHeader(index, nil, ctx)
		} else {
			page, err = r.readPagePartHeader(part, nil, ctx)
		}
		return page, nil, err
	}
	canonical, err := opcPartName(part)
	if err != nil {
		return nil, nil, err
	}
	typeName, err := r.pkg.contentType(canonical)
	if err != nil {
		return nil, nil, &PartError{Part: canonical, Err: err}
	}
	if !matchStandardContentType(r.format, typeName, fixedContentType("fixedpage")) {
		return nil, nil, &PartError{Part: canonical, Err: fmt.Errorf("%w: unexpected content type %q", ErrInvalid, typeName)}
	}
	doc, root, err := r.pkg.readXMLPartFlat(canonical, ctx, r.limits)
	if err != nil {
		return nil, nil, &PartError{Part: canonical, Err: err}
	}
	if doc != nil {
		nsID := formatFlatNSID(r.format)
		keyNSID := formatFlatKeyNSID(r.format)
		if !doc.hasMCE && !doc.hasNonWSText && doc.root >= 0 && doc.nodes[doc.root].spaceID == nsID && doc.nodes[doc.root].localID == flatNameFixedPage && doc.namespacesUnderstood(nsID, keyNSID) {
			if err := validateFixedPageRootFlat(doc, nsID); err != nil {
				releaseFlatXMLDoc(doc)
				return nil, nil, &PartError{Part: canonical, Element: "FixedPage", Err: err}
			}
			page, err := parsePageHeaderFlat(doc, canonical, r.format)
			if err != nil {
				releaseFlatXMLDoc(doc)
				return nil, nil, err
			}
			return page, doc, nil
		}
		root, err = doc.toXMLElement(ctx)
		releaseFlatXMLDoc(doc)
		if err != nil {
			return nil, nil, &PartError{Part: canonical, Err: err}
		}
	}
	root, err = r.validateFixedRoot(canonical, "FixedPage", root, ctx)
	if err != nil {
		return nil, nil, err
	}
	page, err := parsePageHeader(root, canonical, r.format)
	if err != nil {
		return nil, nil, err
	}
	return page, nil, nil
}

// completeFlatPageScene 从无指针扁平XML文档单遍物化页面场景并校验必需资源依赖，全程零xmlElement分配
// 入参: ctx 取消Context, page 已校验页头, doc 无指针扁平文档, readOnly 是否允许复用只读纯色画刷, skipSourceLink 是否解除源节点链接, sceneArena 可选页级场景Arena
// 返回: *Page 完整页面场景, error 名称、资源、场景或取消错误
func (r *Reader) completeFlatPageScene(ctx context.Context, page *Page, doc *flatXMLDoc, readOnly, skipSourceLink bool, sceneArena *sceneArena) (*Page, error) {
	parser := newSceneParser(r.format, &resourceGraph{PagePart: page.Part})
	parser.attachArena(sceneArena)
	parser.skipPageElementCache = true
	parser.shareSolid = readOnly
	parser.skipSourceLink = skipSourceLink
	parser.fastCollectDeps = true
	parser.checkNames = doc.hasNames
	parser.flatLimits = r.limits
	parser.flatNodes = len(doc.nodes)
	parser.flatLoadDict = func(part string) (*readerDictEntry, error) {
		if r.dictCache != nil && r.fixedXML == nil && r.pkg != nil && r.pkg.beforeRead == nil && r.pkg.open == nil && r.pkg.cache == nil {
			return r.dictCache.load(ctx, r, part)
		}
		root, err := r.readResourceDictionaryLoader(part, nil, ctx)
		if err != nil {
			return nil, err
		}
		nodeCount, maxDepth, est := estimateXMLElementTreeStats(root)
		return &readerDictEntry{
			part:      part,
			root:      root,
			nodeCount: nodeCount,
			maxDepth:  maxDepth,
			estBytes:  est,
		}, nil
	}
	if parser.checkNames {
		if nameAttr, hasName := doc.findAttr(doc.root, flatNSEmpty, flatNameName); hasName {
			checkedName, nameErr := parser.checkElementNameFlat(page.Part, "FixedPage", doc.attrBytes(nameAttr))
			if nameErr != nil {
				parser.syncArena()
				return nil, nameErr
			}
			page.Name = checkedName
		}
	}
	var err error
	page.Elements, err = parser.parseFlatContext(ctx, doc)
	parser.syncArena()
	if err != nil {
		return nil, err
	}
	if _, err := r.validateRequiredResourcesList(ctx, page.Part, parser.deps); err != nil {
		return nil, err
	}
	page.root = nil
	page.resources = nil
	return page, checkContext(ctx)
}

// readPageForWalkArena 为Walk独占场景遍历加载单页并将场景结构直接落入可选页级池化sceneArena
// 入参: ctx 取消Context, index 全局零基页号（负值表示按part加载）, part 可选页面部件URI, sceneArena 可选页级池化场景Arena
// 返回: *Page 独占只读页面场景（不持有XML树引用）, error 读取、结构、资源、预算或取消错误
func (r *Reader) readPageForWalkArena(ctx context.Context, index int, part string, sceneArena *sceneArena) (*Page, error) {
	page, doc, err := r.readPageHeaderFlatOrXML(ctx, index, part)
	if err != nil {
		return nil, err
	}
	if doc != nil {
		defer releaseFlatXMLDoc(doc)
		return r.completeFlatPageScene(ctx, page, doc, true, true, sceneArena)
	}
	page, err = r.readPageSceneContentModeWithArena(page, false, true, true, nil, sceneArena, ctx)
	if err != nil {
		return nil, err
	}
	page.root = nil
	page.resources = nil
	return page, nil
}

// readPageForStreamArena 在流式页面交付准备阶段借用页级sceneArena构建只读页面并保留资源图元数据
// 入参: ctx 取消Context, pageIndex 零基全局页号, arena 页级池化场景Arena
// 返回: *Page 只读页面, error 读取、解析、预算或取消错误
func (r *Reader) readPageForStreamArena(ctx context.Context, pageIndex int, arena *sceneArena) (*Page, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	page, err := r.readPageHeader(pageIndex, nil, ctx)
	if err != nil {
		return nil, err
	}
	page.LinkTargets = slices.Clone(r.pages[pageIndex].LinkTargets)
	return r.readPageSceneContentModeWithArena(page, false, true, false, nil, arena, ctx)
}

// readPageSceneContentMode 复用已校验的页面树绑定资源并构建场景，支持只读消费复用纯色画刷
// 入参: page 私有页面头及源树, retainVisuals 是否保留视觉索引, readOnly 是否允许复用只读纯色画刷, dictionaries 字典读取器, ctx 取消Context
// 返回: *Page 完整页面, error 资源、场景或取消错误
func (r *Reader) readPageSceneContentMode(page *Page, retainVisuals, readOnly bool, dictionaries resourceLoader, ctx context.Context) (*Page, error) {
	return r.readPageSceneContentModeWithArena(page, retainVisuals, readOnly, false, dictionaries, nil, ctx)
}

// readPageSceneContentModeWithArena 复用已校验的页面树绑定资源并在可选页级池化sceneArena中构建场景
// 入参: page 私有页面头及源树, retainVisuals 是否保留视觉索引, readOnly 是否允许复用只读纯色画刷, skipSourceLink 是否解除元素对XML节点引用, dictionaries 字典读取器, sceneArena 可选页级场景Arena, ctx 取消Context
// 返回: *Page 完整页面, error 资源、场景或取消错误
func (r *Reader) readPageSceneContentModeWithArena(page *Page, retainVisuals, readOnly, skipSourceLink bool, dictionaries resourceLoader, sceneArena *sceneArena, ctx context.Context) (*Page, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if !retainVisuals && readOnly && skipSourceLink && dictionaries == nil && page.root != nil && page.root.decoded != nil && !page.root.decoded.hasMCE && !page.root.decoded.hasResources && !page.root.decoded.hasNonWSText {
		parser := newSceneParser(r.format, &resourceGraph{PagePart: page.Part})
		parser.attachArena(sceneArena)
		parser.skipPageElementCache = true
		parser.shareSolid = readOnly
		parser.skipSourceLink = skipSourceLink
		parser.fastCollectDeps = true
		var err error
		page.Elements, err = parser.parseContext(ctx, page.root)
		parser.syncArena()
		if err != nil {
			return nil, err
		}
		if _, err := r.validateRequiredResourcesList(ctx, page.Part, parser.deps); err != nil {
			return nil, err
		}
		return page, checkContext(ctx)
	}
	if dictionaries == nil {
		dictionaries = func(part string) (*xmlElement, error) {
			return r.readResourceDictionaryLoader(part, nil, ctx)
		}
	}
	resources, err := parseResourceGraphContext(page.Part, page.root, r.format, r.limits, dictionaries, ctx)
	if err != nil {
		return nil, err
	}
	page.resources = resources
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	parser := newSceneParser(r.format, page.resources)
	parser.attachArena(sceneArena)
	parser.skipPageElementCache = !retainVisuals
	parser.shareSolid = readOnly
	parser.skipSourceLink = skipSourceLink
	page.Elements, err = parser.parseContext(ctx, page.root)
	parser.syncArena()
	if err != nil {
		return nil, err
	}
	page.Resources = parser.pageResources
	if retainVisuals {
		page.visuals = parser.elements
	}
	if _, err := r.validateRequiredResources(ctx, page.Part, page.resources); err != nil {
		return nil, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return page, nil
}

// readFixedPartLoader 共用固定布局校验，私有读取器不调用StreamPage专用的fixedXML钩子
// 入参: part 部件URI, kind 媒体类型种类, rootName 根名称, load 可选XML读取器, ctx 取消Context
// 返回: *xmlElement 预处理根元素, error 读取、结构或取消错误
func (r *Reader) readFixedPartLoader(part, kind, rootName string, load xmlPartLoader, ctx context.Context) (*xmlElement, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	var root *xmlElement
	var handled bool
	var err error
	if load == nil && kind == "fixedpage" && r.fixedXML != nil {
		root, handled, err = r.fixedXML(part)
		if err != nil {
			return nil, err
		}
	}
	var typeName string
	if handled {
		typeName = r.pkg.declaredContentType(part)
	} else {
		typeName, err = r.pkg.contentType(part)
	}
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	if !matchStandardContentType(r.format, typeName, fixedContentType(kind)) {
		return nil, &PartError{Part: part, Err: fmt.Errorf("%w: unexpected content type %q", ErrInvalid, typeName)}
	}
	if !handled {
		if load != nil {
			root, err = load(part)
		} else {
			root, err = r.pkg.readXMLPart(part, ctx)
		}
		if err != nil {
			return nil, &PartError{Part: part, Err: err}
		}
	}
	namespace := formatNamespace(r.format)
	root, err = preprocessXMLContext(root, []string{namespace, formatKeyNamespace(r.format)}, ctx)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	if root.Name.Space != formatNamespace(r.format) || root.Name.Local != rootName {
		return nil, &PartError{Part: part, Element: root.Name.Local, Err: fmt.Errorf("%w: unexpected root {%s}%s", ErrInvalid, root.Name.Space, root.Name.Local)}
	}
	if err := validateFixedStructure(root, r.format); err != nil {
		return nil, &PartError{Part: part, Element: root.Name.Local, Err: err}
	}
	if err := validateFixedNames(root, r.format); err != nil {
		return nil, &PartError{Part: part, Element: root.Name.Local, Err: err}
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return root, nil
}

// readDocumentStructure 在调用方持有读锁时读取固定文档关联的结构
// 入参: index 文档序号
// 返回: *DocumentStructure 独立结构数据, error 读取或结构错误
func (r *Reader) readDocumentStructure(index int) (*DocumentStructure, error) {
	return r.readDocumentStructureContext(nil, index)
}

// readDocumentStructureContext 在调用方持有读锁且响应取消时读取固定文档关联的结构
// 入参: ctx 取消Context, index 文档序号
// 返回: *DocumentStructure 独立结构数据, error 读取、取消或结构错误
func (r *Reader) readDocumentStructureContext(ctx context.Context, index int) (*DocumentStructure, error) {
	if r.closed {
		return nil, ErrClosed
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if index < 0 || index >= len(r.documents) {
		return nil, fmt.Errorf("%w: document index out of range: %d", ErrInvalid, index)
	}
	document := r.documents[index]
	part, root, diag, err := r.readStructurePartContext(ctx, document.Part, "documentstructure", "DocumentStructure")
	if err != nil || root == nil {
		return nil, err
	}
	result, err := parseDocumentStructure(root, root.Name.Space, len(document.Pages))
	if err != nil {
		return nil, &PartError{Part: part, Element: root.Name.Local, Err: err}
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if diag != nil {
		emitWarning(r.warning, *diag)
	}
	result.Part = part
	return result, nil
}

// readStructurePartContext 在持有读锁下加载包内关联的结构部件，未关联返回nil，多目标报错
// 入参: ctx 取消Context, source 来源文档或页面部件, kind 关联类型, rootName 根元素名
// 返回: string 目标部件, *xmlElement 预处理后的根元素，未关联时为nil, *Diagnostic 跨方言恢复诊断，未触发为nil, error 读取、取消或结构错误
func (r *Reader) readStructurePartContext(ctx context.Context, source, kind, rootName string) (string, *xmlElement, *Diagnostic, error) {
	if err := checkContext(ctx); err != nil {
		return "", nil, nil, err
	}
	relations, err := r.pkg.relationshipsContext(ctx, source)
	if err != nil {
		return "", nil, nil, &PartError{Part: source, Err: err}
	}
	part := ""
	for _, relation := range relations {
		if relation.Type != formatNamespace(r.format)+"/"+kind {
			continue
		}
		if relation.TargetMode != TargetModeInternal {
			return "", nil, nil, &PartError{Part: source, Err: fmt.Errorf("%w: external %s part", ErrInvalid, rootName)}
		}
		target, err := resolvePart(source, relation.Target)
		if err != nil {
			return "", nil, nil, &PartError{Part: source, Err: err}
		}
		if part != "" && !strings.EqualFold(part, target) {
			return "", nil, nil, &PartError{Part: source, Err: fmt.Errorf("%w: multiple distinct %s parts", ErrInvalid, rootName)}
		}
		part = target
	}
	if part == "" {
		return "", nil, nil, nil
	}
	media, err := r.pkg.contentType(part)
	if err != nil {
		return "", nil, nil, &PartError{Part: part, Err: err}
	}
	if !matchStandardContentType(r.format, media, fixedContentType(kind)) {
		return "", nil, nil, &PartError{Part: part, Err: fmt.Errorf("%w: %s content type %q", ErrInvalid, rootName, media)}
	}
	data, err := r.pkg.readItemsContext(ctx, strings.ToLower(part), r.limits.MaxPartBytes)
	if err != nil {
		return "", nil, nil, &PartError{Part: part, Err: err}
	}
	relax := r.warning != nil
	root, err := decodeXMLContext(data, r.limits, ctx)
	if err == nil {
		root, err = preprocessXMLContext(root, structureNamespaces(r.format, relax), ctx)
	}
	if err != nil {
		return "", nil, nil, &PartError{Part: part, Err: err}
	}
	if !matchStructureNamespace(root.Name.Space, r.format, relax) || root.Name.Local != rootName {
		return "", nil, nil, &PartError{Part: part, Element: root.Name.Local, Err: fmt.Errorf("%w: expected %s root", ErrInvalid, rootName)}
	}
	var diag *Diagnostic
	if root.Name.Space != structureNamespace(r.format) {
		diag = &Diagnostic{Part: part, Element: root.Name.Local, Message: fmt.Sprintf("cross-dialect structure namespace %q used in %s document", root.Name.Space, r.format)}
	}
	return part, root, diag, nil
}

// readStoryFragments 在调用方持有读锁时读取页面关联的故事片段
// 入参: index 全局页面序号
// 返回: *StoryFragments 独立片段数据, error 读取或模式错误
func (r *Reader) readStoryFragments(index int) (*StoryFragments, error) {
	return r.readStoryFragmentsContext(nil, index)
}

// readStoryFragmentsContext 在调用方持有读锁且响应取消时读取页面关联的故事片段
// 入参: ctx 取消Context, index 全局页面序号
// 返回: *StoryFragments 独立片段数据, error 读取、取消或模式错误
func (r *Reader) readStoryFragmentsContext(ctx context.Context, index int) (*StoryFragments, error) {
	result, diag, err := r.readStoryFragmentsWithDiagnostic(ctx, index)
	if err != nil || result == nil {
		return nil, err
	}
	if diag != nil {
		emitWarning(r.warning, *diag)
	}
	return result, nil
}

// readStoryFragmentsWithDiagnostic 在持有读锁时读取页面关联的故事片段并延后返回跨方言恢复诊断
// 入参: ctx 取消Context, index 全局页面序号
// 返回: *StoryFragments 独立片段数据, *Diagnostic 跨方言恢复诊断，未触发为nil, error 读取、取消或模式错误
func (r *Reader) readStoryFragmentsWithDiagnostic(ctx context.Context, index int) (*StoryFragments, *Diagnostic, error) {
	if r.closed {
		return nil, nil, ErrClosed
	}
	if err := checkContext(ctx); err != nil {
		return nil, nil, err
	}
	if index < 0 || index >= len(r.pages) {
		return nil, nil, fmt.Errorf("%w: page index out of range: %d", ErrInvalid, index)
	}
	part, root, diag, err := r.readStructurePartContext(ctx, r.pages[index].Part, "storyfragments", "StoryFragments")
	if err != nil || root == nil {
		return nil, nil, err
	}
	result, err := parseStoryFragments(root, root.Name.Space, r.limits.MaxXMLDepth)
	if err != nil {
		return nil, nil, &PartError{Part: part, Element: root.Name.Local, Err: err}
	}
	if err := checkContext(ctx); err != nil {
		return nil, nil, err
	}
	result.Part = part
	return result, diag, nil
}

// resolveLinkLocked 在调用方已持阅读器读锁时解析链接，并在命中主索引命名锚点或页首时附带缓存项
// 入参: ctx 已规范化取消Context, source 源部件URI, target 链接声明
// 返回: LinkTarget 目标及页面定位, *namedLinkPageEntry 命中页缓存，未命中为nil, *namedLinkAnchor 命中锚点，未命中为nil, error 错误信息
func (r *Reader) resolveLinkLocked(ctx context.Context, source, target string) (LinkTarget, *namedLinkPageEntry, *namedLinkAnchor, error) {
	if err := checkContext(ctx); err != nil {
		return LinkTarget{}, nil, nil, err
	}
	source, err := opcPartName(source)
	if err != nil {
		return LinkTarget{}, nil, nil, err
	}
	sourceKey := strings.ToLower(source)
	sourceEntry, exists := r.pkg.parts[sourceKey]
	if !exists {
		return LinkTarget{}, nil, nil, fmt.Errorf("%w: link source part %s is absent", ErrInvalid, source)
	}
	if r.pkg.warning != nil && r.pkg.declaredContentType(sourceEntry.name) == "" {
		return LinkTarget{}, nil, nil, &PartError{Part: sourceEntry.name, Err: fmt.Errorf("%w: no content type", ErrInvalid)}
	}
	target = structureURI(target)
	result := LinkTarget{URI: target, Page: -1, Transform: IdentityMatrix()}
	if linkExternal(target) {
		result.External = true
		return result, nil, nil, nil
	}
	escapedPath, fragment, hasQuery, err := parseInternalURI(target)
	if err != nil {
		return LinkTarget{}, nil, nil, fmt.Errorf("%w: link URI: %w", ErrInvalid, err)
	}
	if hasQuery {
		return LinkTarget{}, nil, nil, fmt.Errorf("%w: query in package link", ErrUnsupported)
	}
	part := source
	if escapedPath != "" {
		part, err = resolvePart(source, escapedPath)
		if err != nil {
			return LinkTarget{}, nil, nil, err
		}
	}
	if _, exists := r.pkg.parts[strings.ToLower(part)]; !exists {
		return LinkTarget{}, nil, nil, fmt.Errorf("%w: link target part %s is absent", ErrInvalid, part)
	}
	result.Part = part
	document, first, count := r.linkScope(part)
	if count == 0 {
		aux, auxErr := r.resolveAuxiliaryLink(ctx, source, result, fragment)
		return aux, nil, nil, auxErr
	}
	result.Page, result.Part = first, r.pages[first].Part
	if fragment == "" {
		return result, nil, nil, nil
	}
	if linkPageNumber(fragment) {
		if !strings.EqualFold(part, r.sequence) {
			return LinkTarget{}, nil, nil, fmt.Errorf("%w: internal page address must target the fixed document sequence", ErrInvalid)
		}
		number, err := strconv.ParseUint(fragment, 10, 64)
		if err == nil && number > 0 && number <= uint64(len(r.pages)) {
			result.Page = int(number) - 1
			result.Part = r.pages[result.Page].Part
		}
		return result, nil, nil, nil
	}
	if document < 0 {
		if !strings.EqualFold(part, r.sequence) {
			return LinkTarget{}, nil, nil, fmt.Errorf("%w: internal named address must target a fixed document", ErrInvalid)
		}
		return r.resolveNamedLinkCached(ctx, result, fragment, -1, 0, len(r.pages))
	}
	return r.resolveNamedLinkCached(ctx, result, fragment, document, first, count)
}

// linkScope 返回目标部件对应的文档序号及页面范围，非固定布局资源返回空范围
// 入参: part 已校验的包内部件
// 返回: int 文档序号，序列或页面为-1, int 首页号, int 页面数量
func (r *Reader) linkScope(part string) (int, int, int) {
	if strings.EqualFold(part, r.sequence) {
		return -1, 0, len(r.pages)
	}
	key := strings.ToLower(part)
	if r.docRangeByPart != nil {
		if loc, ok := r.docRangeByPart[key]; ok {
			return loc[0], loc[1], len(r.documents[loc[0]].Pages)
		}
	} else {
		first := 0
		for index, document := range r.documents {
			if strings.EqualFold(part, document.Part) {
				return index, first, len(document.Pages)
			}
			first += len(document.Pages)
		}
	}
	if r.pageIndexByPart != nil {
		if index, ok := r.pageIndexByPart[key]; ok {
			return -1, index, 1
		}
		return -1, 0, 0
	}
	for index, page := range r.pages {
		if strings.EqualFold(part, page.Part) {
			return -1, index, 1
		}
	}
	return -1, 0, 0
}

// lookupNamedLinkPage 按倒排索引在指定文档或全序列范围内以O(1)定位首次声明该命名地址的全局页号
// 入参: name 命名地址, docIndex 文档序号，全序列查询为-1, first 范围首张页面, count 页面数量
// 返回: int 命中页号，未声明返回-1
func (r *Reader) lookupNamedLinkPage(name string, docIndex, first, count int) int {
	if docIndex >= 0 && len(r.docNamedLinkPage) > docIndex {
		if docMap := r.docNamedLinkPage[docIndex]; docMap != nil {
			if idx, ok := docMap[name]; ok {
				return idx
			}
		}
		return -1
	}
	if first == 0 && count == len(r.pages) && r.namedLinkPage != nil {
		if idx, ok := r.namedLinkPage[name]; ok {
			return idx
		}
		return -1
	}
	for index := first; index < first+count; index++ {
		for _, declared := range r.pages[index].LinkTargets {
			if declared == name {
				return index
			}
		}
	}
	return -1
}

// resolveNamedLinkCached 基于文档倒排索引与并发安全按页锚点缓存执行O(1)命名链接解析
// 入参: ctx 取消Context, result 默认目标, name 命名地址, docIndex 文档序号，全序列为-1, first 范围首页号, count 页数
// 返回: LinkTarget 页面定位, *namedLinkPageEntry 命中页缓存项, *namedLinkAnchor 命中锚点, error 页面、取消或变换错误
func (r *Reader) resolveNamedLinkCached(ctx context.Context, result LinkTarget, name string, docIndex, first, count int) (LinkTarget, *namedLinkPageEntry, *namedLinkAnchor, error) {
	if err := checkContext(ctx); err != nil {
		return LinkTarget{}, nil, nil, err
	}
	index := r.lookupNamedLinkPage(name, docIndex, first, count)
	if index < 0 {
		return result, nil, nil, nil
	}
	if r.fixedXML != nil || r.linkCache == nil {
		page, err := r.readPageSceneLoaders(index, false, nil, nil, ctx)
		if err != nil {
			return LinkTarget{}, nil, nil, err
		}
		result.Page, result.Part, result.Name = index, page.Part, name
		if page.Name == name {
			return result, nil, nil, nil
		}
		element, transform, err := linkElement(page.Elements, name, IdentityMatrix(), 0, r.limits.MaxXMLDepth)
		if err != nil {
			return LinkTarget{}, nil, nil, err
		}
		if element != nil {
			result.Element, result.Transform = element, transform
		}
		return result, nil, nil, nil
	}
	entry, err := r.loadNamedLinkPage(ctx, index)
	if err != nil {
		return LinkTarget{}, nil, nil, err
	}
	result.Page, result.Part, result.Name = index, entry.part, name
	if entry.pageName == name {
		return result, entry, nil, nil
	}
	if anchor := entry.anchors[name]; anchor != nil {
		result.Element, result.Transform = cloneLinkElement(anchor.element), anchor.transform
		return result, entry, anchor, nil
	}
	if entry.walkErr != nil {
		page, err := r.readPageSceneLoaders(index, false, nil, nil, ctx)
		if err != nil {
			return LinkTarget{}, nil, nil, err
		}
		element, transform, err := linkElement(page.Elements, name, IdentityMatrix(), 0, r.limits.MaxXMLDepth)
		if err != nil {
			return LinkTarget{}, nil, nil, err
		}
		if element != nil {
			result.Element, result.Transform = element, transform
		}
	}
	return result, entry, nil, nil
}

// loadNamedLinkPage 通过RWMutex与singleflight按需加载并索引单页全部已声明命名锚点，单页最多解析一次
// 入参: ctx 取消Context, pageIndex 全局零基页号
// 返回: *namedLinkPageEntry 只读页锚点缓存项, error 页面读取、关闭或取消错误
func (r *Reader) loadNamedLinkPage(ctx context.Context, pageIndex int) (*namedLinkPageEntry, error) {
	cache := r.linkCache
	for {
		cache.mu.RLock()
		closed := cache.closed
		entry := cache.pages[pageIndex]
		cache.mu.RUnlock()
		if closed {
			return nil, ErrClosed
		}
		if entry != nil {
			return entry, nil
		}
		cache.mu.Lock()
		if cache.closed {
			cache.mu.Unlock()
			return nil, ErrClosed
		}
		if entry = cache.pages[pageIndex]; entry != nil {
			cache.mu.Unlock()
			return entry, nil
		}
		if existing := cache.inflight[pageIndex]; existing != nil {
			cache.mu.Unlock()
			select {
			case <-existing.done:
			case <-ctx.Done():
				return nil, ctx.Err()
			}
			if existing.panicked {
				return nil, existing.err
			}
			if existing.err == nil && existing.entry != nil {
				return existing.entry, nil
			}
			if errors.Is(existing.err, context.Canceled) || errors.Is(existing.err, context.DeadlineExceeded) {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
				continue
			}
			return nil, existing.err
		}
		call := &namedLinkPageCall{done: make(chan struct{})}
		if cache.inflight == nil {
			cache.inflight = make(map[int]*namedLinkPageCall)
		}
		cache.inflight[pageIndex] = call
		cache.mu.Unlock()
		var loaded *namedLinkPageEntry
		var loadErr error
		done := false
		func() {
			defer func() {
				cache.mu.Lock()
				delete(cache.inflight, pageIndex)
				if !done {
					if loadErr == nil {
						call.panicked = true
						call.err = errCacheSingleflightPanicked
					} else {
						call.err = loadErr
					}
				} else if loadErr == nil && loaded != nil {
					if !cache.closed {
						if cache.pages == nil {
							cache.pages = make(map[int]*namedLinkPageEntry)
						}
						cache.pages[pageIndex] = loaded
					}
					call.entry = loaded
				} else {
					call.err = loadErr
				}
				close(call.done)
				cache.mu.Unlock()
			}()
			page, doc, err := r.readPageHeaderFlatOrXML(ctx, pageIndex, "")
			if err != nil {
				loadErr = err
				return
			}
			if doc != nil {
				page, err = r.completeFlatPageScene(ctx, page, doc, false, true, nil)
				releaseFlatXMLDoc(doc)
			} else {
				page, err = r.readPageSceneContentMode(page, false, false, nil, ctx)
			}
			if err != nil {
				loadErr = err
				return
			}
			targets := r.pages[pageIndex].LinkTargets
			wanted := make(map[string]struct{}, len(targets))
			for _, targetName := range targets {
				if targetName != page.Name {
					wanted[targetName] = struct{}{}
				}
			}
			anchors := make(map[string]*namedLinkAnchor, len(wanted))
			var walkErr error
			if len(wanted) > 0 {
				walkErr = indexNamedLinkAnchors(page.Elements, IdentityMatrix(), 0, r.limits.MaxXMLDepth, wanted, anchors)
			}
			loaded = &namedLinkPageEntry{
				part:       page.Part,
				pageName:   page.Name,
				pageWidth:  page.Width,
				pageHeight: page.Height,
				anchors:    anchors,
				walkErr:    walkErr,
			}
			done = true
		}()
		if loadErr != nil {
			return nil, loadErr
		}
		return loaded, nil
	}
}

// resolveAuxiliaryLink 在独立索引中解析辅助布局地址，调用方须持有阅读器读锁
// 入参: ctx 取消Context, source 源部件URI, result 已解析的内部目标, fragment 已解码片段
// 返回: LinkTarget 实际页面及主索引页号, error 目标结构、读取、取消或预算错误
func (r *Reader) resolveAuxiliaryLink(ctx context.Context, source string, result LinkTarget, fragment string) (LinkTarget, error) {
	if err := checkContext(ctx); err != nil {
		return LinkTarget{}, err
	}
	media, err := r.pkg.contentType(result.Part)
	if err != nil {
		return LinkTarget{}, err
	}
	if err := validateLinkFragment(media, fragment, true); err != nil {
		return LinkTarget{}, err
	}
	document := matchStandardContentType(r.format, media, fixedContentType("fixeddocument"))
	sequence := matchStandardContentType(r.format, media, fixedContentType("fixeddocumentsequence"))
	if !document && !sequence {
		return result, nil
	}
	view := &Reader{pkg: r.pkg, format: r.format, limits: r.limits, warning: r.warning, fixedXML: r.fixedXML, fontCache: r.fontCache, linkCache: &readerLinkCache{}}
	parts := []string{result.Part}
	if sequence {
		view.sequence = result.Part
		parts, err = view.readDocumentReferencesContext(ctx)
		if err != nil {
			return LinkTarget{}, err
		}
	}
	seen := make(map[string]bool)
	for _, part := range parts {
		if err := checkContext(ctx); err != nil {
			return LinkTarget{}, err
		}
		doc, err := view.readDocumentContext(ctx, part, seen)
		if err != nil {
			return LinkTarget{}, err
		}
		view.documents = append(view.documents, doc)
	}
	view.buildLinkIndexes()
	resolved, err := view.ResolveLink(ctx, source, result.URI)
	if err != nil {
		return LinkTarget{}, err
	}
	media, err = r.pkg.contentType(resolved.Part)
	if err != nil {
		return LinkTarget{}, err
	}
	if !matchStandardContentType(r.format, media, fixedContentType("fixedpage")) {
		return LinkTarget{}, fmt.Errorf("%w: auxiliary link target is not a fixed page", ErrInvalid)
	}
	resolved.Page = -1
	if r.pageIndexByPart != nil {
		if idx, ok := r.pageIndexByPart[strings.ToLower(resolved.Part)]; ok {
			resolved.Page = idx
		}
	} else {
		for index, page := range r.pages {
			if strings.EqualFold(page.Part, resolved.Part) {
				resolved.Page = index
				break
			}
		}
	}
	return resolved, nil
}

// readPageHeaderStream 在持有阅读器读锁时流式读取并严格校验指定页面部件的FixedPage根元素属性
// 入参: ctx 已规范化取消Context, part 页面部件包根URI
// 返回: *PageHeader 轻量页面头信息, error 部件、媒体类型、XML、结构或取消错误
func (r *Reader) readPageHeaderStream(ctx context.Context, part string) (*PageHeader, error) {
	canonical, err := opcPartName(part)
	if err != nil {
		return nil, err
	}
	media, err := r.pkg.contentType(canonical)
	if err != nil {
		return nil, &PartError{Part: canonical, Err: err}
	}
	if !matchStandardContentType(r.format, media, fixedContentType("fixedpage")) {
		return nil, &PartError{Part: canonical, Err: fmt.Errorf("%w: unexpected content type %q", ErrInvalid, media)}
	}
	stream, err := r.pkg.openPartStream(ctx, strings.ToLower(canonical), PartReadOptions{MaxBytes: r.limits.MaxPartBytes})
	if err != nil {
		return nil, &PartError{Part: canonical, Err: err}
	}
	defer stream.Close()
	namespace := formatNamespace(r.format)
	var root *xmlElement
	fallbackFull := false
	scanErr := scanXMLReader(stream, r.limits, ctx, func(token xml.Token, node *xmlElement, _, _ int64) error {
		if _, ok := token.(xml.StartElement); ok {
			if node.Name.Space == namespace && node.Name.Local == "FixedPage" {
				root = node
			} else {
				fallbackFull = true
			}
			return errPageHeaderStop
		}
		return nil
	})
	_ = stream.Close()
	if scanErr != nil && !errors.Is(scanErr, errPageHeaderStop) {
		return nil, &PartError{Part: canonical, Err: scanErr}
	}
	if fallbackFull {
		root, err = r.pkg.readXMLPart(canonical, ctx)
		if err != nil {
			return nil, &PartError{Part: canonical, Err: err}
		}
	}
	if root == nil {
		return nil, &PartError{Part: canonical, Err: fmt.Errorf("%w: empty XML", ErrInvalid)}
	}
	root, err = preprocessXMLContext(root, []string{namespace, namespace + "/resourcedictionary-key"}, ctx)
	if err != nil {
		return nil, &PartError{Part: canonical, Err: err}
	}
	if root.Name.Space != namespace || root.Name.Local != "FixedPage" {
		return nil, &PartError{Part: canonical, Element: root.Name.Local, Err: fmt.Errorf("%w: unexpected root {%s}%s", ErrInvalid, root.Name.Space, root.Name.Local)}
	}
	if err := validateFixedStructureElement(root, r.format, fallbackFull); err != nil {
		return nil, &PartError{Part: canonical, Element: root.Name.Local, Err: err}
	}
	if err := validateFixedNames(root, r.format); err != nil {
		return nil, &PartError{Part: canonical, Element: root.Name.Local, Err: err}
	}
	page, err := parsePageHeader(root, canonical, r.format)
	if err != nil {
		return nil, err
	}
	return &PageHeader{
		Part:          page.Part,
		Width:         page.Width,
		Height:        page.Height,
		ContentBox:    page.ContentBox,
		BleedBox:      page.BleedBox,
		HasContentBox: page.HasContentBox,
		HasBleedBox:   page.HasBleedBox,
		Language:      page.Language,
		Name:          page.Name,
		Diagnostics:   page.Diagnostics,
	}, nil
}

// elementBoundsInPart 在持有阅读器读锁时计算指定页面部件内单个元素的页面空间包围盒
// 入参: ctx 已规范化取消Context, pagePart 所属页面部件URI, elem 绘制元素, transform 变换矩阵, applySelfTransform 是否叠加元素自身RenderTransform
// 返回: Rect 页面空间包围盒, bool 是否非空, error 计算或取消错误
func (r *Reader) elementBoundsInPart(ctx context.Context, pagePart string, elem Element, transform Matrix, applySelfTransform bool) (Rect, bool, error) {
	collect, flush := newWarningBuffer(r.warning)
	var fonts *fontCache
	if r.fontCache == nil || r.warning != nil {
		pkg := *r.pkg
		pkg.warning = collect
		fonts = &fontCache{
			pkg:       &pkg,
			reader:    r,
			ctx:       ctx,
			locked:    true,
			data:      make(map[string][]byte),
			faces:     make(map[fontCacheKey]*fontSource),
			remaining: r.limits.MaxPackageBytes,
			maxFaces:  r.limits.MaxPartCount,
		}
	}
	box, ok, err := r.elementBoundsRecursive(ctx, pagePart, elem, transform, applySelfTransform, 0, fonts)
	if err != nil {
		return Rect{}, false, err
	}
	fonts.replayWarnings()
	flush()
	return box, ok, nil
}

// elementBoundsRecursive 递归计算Path、Glyphs与Canvas的变换后包围盒并应用Clip交集
// 入参: ctx 已规范化取消Context, pagePart 页面部件URI, elem 绘制元素, parent 变换矩阵, applySelf 是否叠加元素自身RenderTransform, depth 当前嵌套深度, fonts 字体缓存
// 返回: Rect 轴对齐包围盒, bool 是否非空, error 深度、字体、变换或取消错误
func (r *Reader) elementBoundsRecursive(ctx context.Context, pagePart string, elem Element, parent Matrix, applySelf bool, depth int, fonts *fontCache) (Rect, bool, error) {
	if err := checkContext(ctx); err != nil {
		return Rect{}, false, err
	}
	if depth >= r.limits.MaxXMLDepth {
		return Rect{}, false, fmt.Errorf("%w: element bounds depth", ErrLimit)
	}
	props := contentProperties(elem)
	if props == nil {
		return Rect{}, false, fmt.Errorf("%w: unsupported element type", ErrInvalid)
	}
	local := parent
	if applySelf && props.RenderTransform != nil {
		if !geometryFillMatrixFinite(*props.RenderTransform) {
			return Rect{}, false, fmt.Errorf("%w: element render transform", ErrInvalid)
		}
		local = strokePathCompose(parent, *props.RenderTransform)
		if !geometryFillMatrixFinite(local) {
			return Rect{}, false, fmt.Errorf("%w: element bounds transform overflow", ErrLimit)
		}
	}
	var box Rect
	hasBox := false
	switch typed := elem.(type) {
	case *Path:
		if typed.Data != nil {
			var err error
			box, hasBox, err = pathElementBounds(typed, local)
			if err != nil {
				return Rect{}, false, err
			}
		}
	case *Glyphs:
		var err error
		box, hasBox, err = r.glyphsElementBounds(ctx, pagePart, typed, local, fonts)
		if err != nil {
			return Rect{}, false, err
		}
	case *Canvas:
		for _, child := range typed.Elements {
			childBox, childOK, err := r.elementBoundsRecursive(ctx, pagePart, child, local, true, depth+1, fonts)
			if err != nil {
				return Rect{}, false, err
			}
			if !childOK {
				continue
			}
			if !hasBox {
				box, hasBox = childBox, true
			} else {
				box = rectUnion(box, childBox)
			}
		}
	}
	if hasBox && props.Clip != nil {
		clipMatrix := local
		if props.Clip.Transform != nil {
			if !geometryFillMatrixFinite(*props.Clip.Transform) {
				return Rect{}, false, fmt.Errorf("%w: element clip transform", ErrInvalid)
			}
			clipMatrix = strokePathCompose(local, *props.Clip.Transform)
			if !geometryFillMatrixFinite(clipMatrix) {
				return Rect{}, false, fmt.Errorf("%w: clip transform overflow", ErrLimit)
			}
		}
		clipBox, clipOK, err := transformedGeometryBounds(props.Clip, clipMatrix)
		if err != nil {
			return Rect{}, false, err
		}
		if !clipOK {
			return Rect{}, false, nil
		}
		box, hasBox = rectIntersect(box, clipBox)
	}
	return box, hasBox, nil
}

// glyphsElementBounds 结合字体度量、真实轮廓边界与字形排布计算Glyphs在指定变换矩阵下的页面包围盒
// 入参: ctx 已规范化取消Context, pagePart 页面部件URI, glyphs 字形元素, local 有效变换矩阵, fonts 字体缓存
// 返回: Rect 页面空间包围盒, bool 是否非空, error 字体或排布错误
func (r *Reader) glyphsElementBounds(ctx context.Context, pagePart string, glyphs *Glyphs, local Matrix, fonts *fontCache) (Rect, bool, error) {
	resolved := *glyphs
	if resolved.FontPart == "" && resolved.FontURI != "" {
		uri, face, hasFace, err := ParseFontURI(strings.Trim(resolved.FontURI, " \t\r\n"))
		if err != nil {
			return Rect{}, false, err
		}
		part, err := resolvePart(pagePart, uri)
		if err != nil {
			return Rect{}, false, err
		}
		resolved.FontPart = part
		if hasFace {
			resolved.CollectionIndex, resolved.HasCollectionIndex = face, true
		}
	}
	var source *fontSource
	var err error
	if fonts != nil {
		source, err = fonts.load(&resolved)
	} else if resolved.FontPart != "" {
		source, _, err = r.loadCachedFontSourceMode(ctx, resolved.FontPart, resolved.CollectionIndex, -1, true)
	} else {
		err = fmt.Errorf("%w: missing glyph font part", ErrInvalid)
	}
	if err != nil {
		return Rect{}, false, err
	}
	run, err := source.resolveGlyphRun(ctx, &resolved)
	if err != nil {
		return Rect{}, false, err
	}
	if len(run.glyphs) == 0 {
		return Rect{}, false, nil
	}
	em := float64(source.metrics.unitsPerEm)
	asc, desc := float64(source.metrics.hhea.ascender), float64(source.metrics.hhea.descender)
	if asc == 0 && desc == 0 && source.metrics.os2 != nil {
		asc, desc = float64(source.metrics.os2.typoAscender), float64(source.metrics.os2.typoDescender)
	}
	if asc == 0 && desc == 0 {
		asc, desc = 0.85*em, -0.15*em
	}
	direction := 1.0
	if run.rtl {
		direction = -1
	}
	type cachedBox struct {
		box Rect
		ok  bool
	}
	boxCache := make(map[uint16]cachedBox)
	have := false
	var minX, minY, maxX, maxY float64
	includePoint := func(pt Point) {
		if !finite2(pt.X, pt.Y) {
			return
		}
		if !have {
			minX, minY, maxX, maxY, have = pt.X, pt.Y, pt.X, pt.Y, true
		} else {
			minX, minY = min(minX, pt.X), min(minY, pt.Y)
			maxX, maxY = max(maxX, pt.X), max(maxY, pt.Y)
		}
	}
	for _, pg := range run.glyphs {
		gm := strokePathCompose(local, pg.matrix)
		entry, seen := boxCache[pg.gid]
		if !seen {
			b, ok, boxErr := source.glyphDesignBox(pg.gid)
			if boxErr != nil && !errors.Is(boxErr, ErrUnsupported) {
				return Rect{}, false, boxErr
			}
			entry = cachedBox{box: b, ok: ok}
			boxCache[pg.gid] = entry
		}
		if entry.ok {
			b := entry.box
			if run.bold {
				b.X -= run.boldRadius
				b.Y -= run.boldRadius
				b.Width += 2 * run.boldRadius
				b.Height += 2 * run.boldRadius
			}
			includePoint(gm.Transform(Point{X: b.X, Y: b.Y}))
			includePoint(gm.Transform(Point{X: b.X + b.Width, Y: b.Y}))
			includePoint(gm.Transform(Point{X: b.X, Y: b.Y + b.Height}))
			includePoint(gm.Transform(Point{X: b.X + b.Width, Y: b.Y + b.Height}))
		}
		if pg.advance == 0 && entry.ok {
			continue
		}
		base0 := local.Transform(pg.origin)
		base1 := local.Transform(Point{X: pg.origin.X + direction*pg.advance, Y: pg.origin.Y})
		var v0, v1 Point
		if !run.sideways {
			v0 = Point{X: gm.C * asc, Y: gm.D * asc}
			v1 = Point{X: gm.C * desc, Y: gm.D * desc}
		} else if entry.ok {
			anchorX := 0.0
			if resolved.FontRenderingEmSize > 0 {
				anchorX = pg.verticalOrigin.X * em / resolved.FontRenderingEmSize
			}
			left := entry.box.X - anchorX
			right := entry.box.X + entry.box.Width - anchorX
			if run.bold {
				left -= run.boldRadius
				right += run.boldRadius
			}
			v0 = Point{X: gm.A * left, Y: gm.B * left}
			v1 = Point{X: gm.A * right, Y: gm.B * right}
		} else {
			half := em / 2
			if hw, _, hErr := source.metrics.horizontal(pg.gid); hErr == nil && hw > 0 {
				half = float64(hw) / 2
			}
			v0 = Point{X: gm.A * half, Y: gm.B * half}
			v1 = Point{X: -v0.X, Y: -v0.Y}
		}
		includePoint(Point{X: base0.X + v0.X, Y: base0.Y + v0.Y})
		includePoint(Point{X: base1.X + v0.X, Y: base1.Y + v0.Y})
		includePoint(Point{X: base0.X + v1.X, Y: base0.Y + v1.Y})
		includePoint(Point{X: base1.X + v1.X, Y: base1.Y + v1.Y})
	}
	if !have {
		return Rect{}, false, nil
	}
	return Rect{X: minX, Y: minY, Width: maxX - minX, Height: maxY - minY}, true, nil
}

// discardResourceLifetimes 计算包内页面索引、各资源最晚使用页号以及不可追踪X3D模型的最晚活跃页号
// 入参: budget 共享资源遍历预算
// 返回: *resourceReachability 资源引用图, map[string]int 页面小写URI到页号映射, map[string]int 资源小写URI到最晚使用页号映射, int 不确定X3D最晚页号, error 解析、预算或取消错误
func (r *Reader) discardResourceLifetimes(budget *resourceMergeBudget) (*resourceReachability, map[string]int, map[string]int, int, error) {
	graph, err := r.resourceReferenceGraphMode(budget, false, true)
	if err != nil {
		return nil, nil, nil, -1, err
	}
	last := make(map[string]int)
	uncertain := -1
	pages := make(map[string]int, len(r.pages))
	for index, page := range r.pages {
		if err := checkContext(budget.context); err != nil {
			return nil, nil, nil, -1, err
		}
		pageKey := strings.ToLower(page.Part)
		pages[pageKey] = index
		seen, err := graph.reachableFrom(map[string]bool{pageKey: true}, false)
		if err != nil {
			return nil, nil, nil, -1, err
		}
		for key := range seen {
			last[key] = index
			if graph.models[key] {
				uncertain = index
			}
		}
	}
	recordScope := func(source string, scopeLast int) error {
		if scopeLast < 0 || source == "" {
			return nil
		}
		sourceKey := strings.ToLower(source)
		if prev, exists := last[sourceKey]; !exists || scopeLast > prev {
			last[sourceKey] = scopeLast
		}
		relations, err := r.pkg.relationshipsContext(budget.context, source)
		if err != nil {
			return err
		}
		restrictedType := formatNamespace(r.format) + "/restricted-font"
		roots := make(map[string]bool)
		for _, relation := range relations {
			if relation.Type == restrictedType || relation.TargetMode != "" && relation.TargetMode != TargetModeInternal {
				continue
			}
			target, err := resolvePart(source, relation.Target)
			if err != nil {
				return err
			}
			roots[strings.ToLower(target)] = true
		}
		if len(roots) == 0 {
			return nil
		}
		seen, err := graph.reachableFrom(roots, false)
		if err != nil {
			return err
		}
		for key := range seen {
			if prev, exists := last[key]; !exists || scopeLast > prev {
				last[key] = scopeLast
			}
			if graph.models[key] && scopeLast > uncertain {
				uncertain = scopeLast
			}
		}
		return nil
	}
	for _, doc := range r.documents {
		if err := checkContext(budget.context); err != nil {
			return nil, nil, nil, -1, err
		}
		if len(doc.Pages) == 0 {
			continue
		}
		docLast := -1
		for _, page := range doc.Pages {
			if idx, ok := pages[strings.ToLower(page.Part)]; ok && idx > docLast {
				docLast = idx
			}
		}
		if err := recordScope(doc.Part, docLast); err != nil {
			return nil, nil, nil, -1, err
		}
	}
	if len(r.pages) != 0 {
		if err := recordScope(r.sequence, len(r.pages)-1); err != nil {
			return nil, nil, nil, -1, err
		}
	}
	return graph, pages, last, uncertain, nil
}

// validateDiscardLifetime 校验图形及页面与文档关联部件在哨兵页及后续页面不再被引用，无法证明安全时返回ErrUnsupported
// 入参: control 已解析提示, ctx 取消Context
// 返回: error 过早释放、未知引用语义、预算或取消错误
func (r *Reader) validateDiscardLifetime(control *DiscardControl, ctx context.Context) error {
	budget := resourceMergeBudget{bytes: r.limits.MaxPackageBytes, work: r.limits.MaxXMLNodes, seen: make(map[string]bool), context: ctx}
	graph, pages, last, uncertain, err := r.discardResourceLifetimes(&budget)
	if err != nil {
		return err
	}
	for _, hint := range control.Hints {
		if err := budget.charge(1); err != nil {
			return err
		}
		media, err := r.pkg.contentType(hint.Target)
		if err != nil {
			return err
		}
		sentinel, exists := pages[strings.ToLower(hint.SentinelPage)]
		if !exists {
			return fmt.Errorf("%w: discard sentinel is not a fixed page", ErrInvalid)
		}
		targetKey := strings.ToLower(hint.Target)
		if index, used := last[targetKey]; used && index >= sentinel {
			return &PartError{Part: hint.Target, Err: fmt.Errorf("%w: discard precedes last resource use", ErrInvalid)}
		}
		if (graphicResourceMedia(media) || graph.models[targetKey]) && uncertain >= sentinel {
			return &PartError{Part: hint.Target, Err: fmt.Errorf("%w: resource lifetime depends on opaque X3D content", ErrUnsupported)}
		}
	}
	return checkContext(ctx)
}

// thumbnailParts 在读锁内校验缩略图来源及目标，并按格式纳入MS-XPS 1.0固定文档缩略图检查，不通过文件扩展名推断媒体类型
// 入参: source 包根或来源部件, ctx 取消Context
// 返回: []PartInfo 按部件名排序的不同目标, error 元数据或取消错误
func (r *Reader) thumbnailParts(source string, ctx context.Context) ([]PartInfo, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if source == "" {
		source = "/"
	}
	single := false
	if source != "/" {
		canonical, err := opcPartName(source)
		if err != nil {
			return nil, err
		}
		source = canonical
		sourceKey := strings.ToLower(source)
		sourceEntry, exists := r.pkg.parts[sourceKey]
		if !exists {
			return nil, fmt.Errorf("%w: missing thumbnail source", ErrInvalid)
		}
		if r.pkg.warning != nil && r.pkg.declaredContentType(sourceEntry.name) == "" {
			return nil, &PartError{Part: sourceEntry.name, Err: fmt.Errorf("%w: no content type", ErrInvalid)}
		}
		for _, value := range r.pages {
			if strings.EqualFold(value.Part, source) {
				single = true
				break
			}
		}
		if !single && r.format == FormatXPS {
			for _, value := range r.documents {
				if strings.EqualFold(value.Part, source) {
					single = true
					break
				}
			}
		}
		if !single {
			return nil, nil
		}
	}
	relations, err := r.pkg.relationshipsContext(ctx, source)
	if err != nil {
		return nil, err
	}
	targets, err := thumbnailTargets(source, relations, single)
	if err != nil {
		return nil, err
	}
	var result []PartInfo
	for _, part := range targets {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		media, err := r.pkg.contentType(part)
		if err != nil {
			return nil, err
		}
		if !thumbnailMedia(media) {
			return nil, &PartError{Part: part, Err: fmt.Errorf("%w: thumbnail requires JPEG or PNG", ErrInvalid)}
		}
		size, err := r.pkg.partSize(strings.ToLower(part))
		if err != nil {
			return nil, err
		}
		result = append(result, PartInfo{Name: r.pkg.parts[strings.ToLower(part)].name, ContentType: media, Size: int64(size)})
	}
	slices.SortFunc(result, func(a, b PartInfo) int { return strings.Compare(strings.ToLower(a.Name), strings.ToLower(b.Name)) })
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return result, nil
}

// MarshalXML 按OPC 2006核心属性模式编码非nil字段，不输出xml:lang与cp:value元素以确保XPS与OpenXPS互操作
// 所有字段在输出前校验，不写入Part位置或自动补造身份、时间及软件信息，底层写入错误原样返回
// 入参: encoder XML编码器, start 标准库提供的起始标记，根名称按OPC规范固定
// 返回: error 属性、编码或写入错误
func (p *CoreProperties) MarshalXML(encoder *xml.Encoder, start xml.StartElement) error {
	if p == nil {
		return fmt.Errorf("%w: nil core properties", ErrInvalid)
	}
	if encoder == nil {
		return fmt.Errorf("%w: nil XML encoder", ErrInvalid)
	}
	if err := corePropertyEncodeLanguages(p); err != nil {
		return err
	}
	combinedKeywords, hasKeywordValues, err := corePropertyEncodeKeywords(p)
	if err != nil {
		return err
	}
	type corePropertyEntry struct {
		name  xml.Name
		value string
	}
	var entries [16]corePropertyEntry
	count := 0
	for _, name := range corePropertyNames {
		if name == (xml.Name{Space: opcCoreNS, Local: "keywords"}) && hasKeywordValues {
			entries[count] = corePropertyEntry{name: name, value: combinedKeywords}
			count++
			continue
		}
		field := corePropertyField(p, name)
		if field == nil || *field == nil {
			continue
		}
		value := **field
		if !xmlTextValid(value) {
			return fmt.Errorf("%w: core property %s XML text", ErrInvalid, name.Local)
		}
		date := name.Space == dcTermsNS && (name.Local == "created" || name.Local == "modified")
		printed := name == (xml.Name{Space: opcCoreNS, Local: "lastPrinted"})
		if date || printed {
			value = strings.Trim(value, " \t\r\n")
			if !xmlDateValue(value, printed) {
				return fmt.Errorf("%w: core property %s date declaration", ErrInvalid, name.Local)
			}
		}
		entries[count] = corePropertyEntry{name: name, value: value}
		count++
	}
	start = xml.StartElement{Name: xml.Name{Local: "coreProperties"}, Attr: []xml.Attr{
		{Name: xml.Name{Local: "xmlns"}, Value: opcCoreNS},
		{Name: xml.Name{Local: "xmlns:dc"}, Value: dcNamespace},
		{Name: xml.Name{Local: "xmlns:t"}, Value: dcTermsNS},
		{Name: xml.Name{Local: "xmlns:xsi"}, Value: xsiNamespace},
	}}
	if err := encoder.EncodeToken(start); err != nil {
		return err
	}
	for _, entry := range entries[:count] {
		name := entry.name.Local
		var attributes []xml.Attr
		if entry.name.Space == dcNamespace {
			name = "dc:" + name
		} else if entry.name.Space == dcTermsNS {
			name = "t:" + name
			attributes = append(attributes, xml.Attr{Name: xml.Name{Local: "xsi:type"}, Value: "t:W3CDTF"})
		}
		child := xml.StartElement{Name: xml.Name{Local: name}, Attr: attributes}
		if err := encoder.EncodeElement(entry.value, child); err != nil {
			return err
		}
	}
	return encoder.EncodeToken(start.End())
}

// SetCoreProperties 编码并写入包级OPC核心属性，复用已有或分配/docProps/core.xml并保留其他根关系
// 入参: props 核心属性数据，nil字段表示省略
// 返回: error 属性校验、编辑许可、关系或预算错误，失败时不改变包
func (p *Package) SetCoreProperties(props CoreProperties) error {
	if err := p.lock(); err != nil {
		return err
	}
	defer p.mu.Unlock()
	data, err := encodeCorePropertiesBytes(&props)
	if err != nil {
		return err
	}
	if int64(len(data)) > min(p.limits.MaxPartBytes, p.limits.MaxMetadataBytes) {
		return fmt.Errorf("%w: core properties byte budget", ErrLimit)
	}
	relations := slices.Clone(p.relations["/"])
	part, id, pattern := "", "", ""
	retained := make([]Relationship, 0, len(relations)+1)
	for _, relation := range relations {
		if relation.Type != opcCoreRel {
			retained = append(retained, relation)
			continue
		}
		if part != "" {
			return fmt.Errorf("%w: multiple package core properties relationships", ErrInvalid)
		}
		if relation.TargetMode != "" && relation.TargetMode != TargetModeInternal {
			return fmt.Errorf("%w: external package core properties", ErrInvalid)
		}
		target, err := resolvePart("/", relation.Target)
		if err != nil {
			return err
		}
		if p.managed(target) || opcRelationshipName(target) {
			return fmt.Errorf("%w: managed package part", ErrInvalid)
		}
		part, id = target, relation.ID
	}
	if part == "" {
		part = "/docProps/core.xml"
		if err := p.available(part); err != nil {
			pattern = "/docProps/core%d.xml"
			part, err = p.newName(pattern, nil)
			if err != nil {
				return err
			}
		}
	}
	if id == "" {
		id = createdRelationshipIDs(append(slices.Clone(relations), p.originalRels["/"]...))()
	}
	retained = append(retained, Relationship{ID: id, Type: opcCoreRel, Target: part, TargetMode: TargetModeInternal})
	q := p.signingCopy()
	if err := q.editable(part); err != nil {
		return err
	}
	if err := q.store(part, opcCoreType, data); err != nil {
		return err
	}
	if err := q.setRelationships("/", retained); err != nil {
		return err
	}
	q.commitName(pattern, part)
	p.commitSigning(q)
	return nil
}

// validateThumbnailLinks 校验包快照的缩略图关联并对新增或修改的缩略图图像执行解码检查
// 入参: r 当前快照, ctx 取消Context
// 返回: error 关联、图像、资源或取消错误
func (p *Package) validateThumbnailLinks(r *Reader, ctx context.Context) error {
	sources := []string{"/"}
	if r.format == FormatXPS {
		for _, doc := range r.documents {
			sources = append(sources, doc.Part)
		}
	}
	for _, page := range r.pages {
		sources = append(sources, page.Part)
	}
	checked := make(map[string]bool)
	remaining := p.limits.MaxPackageBytes
	pixels := p.maxImagePixels
	for _, source := range sources {
		parts, err := r.thumbnailParts(source, ctx)
		if err != nil {
			return err
		}
		for _, part := range parts {
			if err := checkContext(ctx); err != nil {
				return err
			}
			key := strings.ToLower(part.Name)
			changed := p.original == nil || p.dirty[key] || p.dirtyRels[strings.ToLower(source)]
			if checked[key] || !changed {
				continue
			}
			data, err := r.pkg.readItemsContext(ctx, key, min(remaining, p.limits.MaxPartBytes))
			if err != nil {
				return err
			}
			image, err := decodeRasterImageWithWarning(ctx, data, part.ContentType, pixels, 0, part.Name, r.warning)
			if err != nil {
				return &PartError{Part: part.Name, Err: err}
			}
			units := image.pixelUnits()
			if units > pixels {
				return fmt.Errorf("%w: thumbnail decode capacity", ErrLimit)
			}
			pixels -= units
			remaining -= int64(len(data))
			checked[key] = true
		}
	}
	return checkContext(ctx)
}

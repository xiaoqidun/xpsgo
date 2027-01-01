// Copyright 2026-2027 肖其顿 (XIAO QI DUN)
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
	"archive/zip"
	"bufio"
	"bytes"
	"context"
	"encoding/binary"
	"encoding/xml"
	"errors"
	"fmt"
	"hash/crc32"
	"io"
	"maps"
	"math"
	"math/bits"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"
	"unicode/utf8"

	"github.com/xiaoqidun/gfxgo"
)

// hexUpperDigits 定义大写十六进制颜色查表字符
const hexUpperDigits = "0123456789ABCDEF"

// numberDigitPairs 保存00到99的两位十进制查找表，供零分配紧凑数值格式化使用
const numberDigitPairs = "00010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899"

// CompressionOriginal 等常量表示写出ZIP条目时的压缩策略枚举
const (
	// CompressionOriginal 表示写出时保留原有压缩载荷与方式
	CompressionOriginal Compression = iota
	// CompressionStore 表示写出时采用无压缩直接存储
	CompressionStore
	// CompressionDeflate 表示写出时统一使用Deflate重新压缩
	CompressionDeflate
	// CompressionOptimize 表示写出时尝试无损压缩并在体积更小时采用
	CompressionOptimize
)

// compressionBufferLimit 定义写出压缩候选缓冲的内存上限
const compressionBufferLimit = 8 << 20

// interleaveActiveParts 定义交错写出时同时活跃的逻辑部件并发窗口大小
const interleaveActiveParts = 16

// zipFlateDefaultLevel 定义ZIP标准Deflate条目的默认无损压缩级别
const zipFlateDefaultLevel = 6

// encodeBufPool 复用页面与XML直写字节缓冲区以降低频繁小对象分配
var encodeBufPool = sync.Pool{New: func() any { return bytes.NewBuffer(make([]byte, 0, 4096)) }}

// directPageEncoderPool 复用单遍页面直写编码器及其内部映射与临时字节切片以降低高频页面编码分配
var directPageEncoderPool = sync.Pool{New: func() any {
	return &directPageEncoder{scratch: make([]byte, 0, 512)}
}}

// errCompressionBuffer 表示候选压缩载荷达到内存预算，调用方回退采用原始载荷
var errCompressionBuffer = errors.New("compression buffer limit exceeded")

// zipFlateWriterPool 池化ZIP条目自定义DEFLATE压缩器适配外壳，消除每次CreateHeader堆分配
var zipFlateWriterPool = sync.Pool{New: func() any { return new(zipFlateWriter) }}

// writeCopyBufPool 池化32KiB写入拷贝缓冲区，减少写出与预压缩临时堆分配
var writeCopyBufPool sync.Pool

// zipBufioWriterPool 池化64KiB底层ZIP写缓冲，复用并取代archive/zip内部4KiB写缓冲
var zipBufioWriterPool = sync.Pool{New: func() any { return bufio.NewWriterSize(nil, 64<<10) }}

// EncodeOptions 设置页面、资源字典或释放提示编码的方言、部件名、紧凑输出及资源上限，零值字段采用默认值
// Format未指定时页面编码沿用Page.Format，缺省采用OpenXPS；Part用于EncodeDiscardControl或EncodeResourceDictionary
// Compact启用后连ContextColor实色画刷也按属性简写输出；MaxPartBytes、MaxXMLDepth与MaxXMLNodes分别约束输出字节、嵌套深度与模型展开工作量
type EncodeOptions struct {
	Format  Format
	Limits  Limits
	Part    string
	Compact bool
}

// pageEncoder 构造独立的固定页面或资源字典标记，限制展开工作量、检测引用循环并隔离共享元素与VisualBrush内联命名冲突
type pageEncoder struct {
	format          Format
	ns              string
	part            string
	limits          Limits
	compact         bool
	ctx             context.Context
	active          map[any]bool
	elemCount       map[Element]int
	mainElemCount   map[Element]int
	emittedName     map[Element]bool
	inVisualBrush   int
	prescanWork     int
	work            int
	bytes           int64
	scope           map[string]string
	refCache        map[pageRefKey]pageRefTarget
	relCache        map[string]string
	scratch         []byte
	hasResourceKeys bool
	hasRemoteDict   bool
}

// pageRefKey 按来源部件与目标引用缓存页面相对URI
type pageRefKey struct {
	source string
	uri    string
}

// pageRefTarget 保存解析后的规范目标部件URI与相对于当前页面的引用路径
type pageRefTarget struct {
	target string
	rel    string
}

// encodedGlyphUsage 保存直写编码阶段收集的字形序列模型引用，免去延迟字体子集对Indices的反解析
type encodedGlyphUsage struct {
	fontPart  string
	faceIndex uint32
	text      string
	indices   []GlyphCluster
}

// encodedPageResult 保存单遍直写固定页面输出的UTF-8字节与同步收集的目标名称、导航、依赖及字形使用元数据
type encodedPageResult struct {
	data            []byte
	pageTargetNames []string
	pageNavs        []string
	deps            []streamResourceRef
	glyphUsages     []encodedGlyphUsage
}

// directResourceScope 在单遍直写页面编码期间维护资源字典键与类型作用域链
type directResourceScope struct {
	parent  *directResourceScope
	entries map[string]string
	remote  bool
}

// directDepKey 用于单遍直写页面期间对直接资源依赖去重
type directDepKey struct {
	part      string
	kind      requiredResourceKind
	faceIndex uint32
	hasFace   bool
}

// directNamedElemState 记录单遍直写期间带Name元素在主树、资源字典或VisualBrush中的出现状态
type directNamedElemState struct {
	name        string
	elemName    string
	emitted     bool
	inMain      bool
	inDictOnly  bool
	vbAttrStart int
	vbAttrEnd   int
}

// directByteSpan 保存单遍直写期间需在收尾阶段原地剔除的缓冲字节区间
type directByteSpan struct {
	start int
	end   int
}

// directPageEncoder 单遍将Page或ResourceDictionary模型校验、直写标准UTF-8 XML并同步收集目标、导航、依赖与字形使用信息
type directPageEncoder struct {
	format              Format
	ns                  string
	part                string
	limits              Limits
	compact             bool
	collectMeta         bool
	inRemoteDict        bool
	ctx                 context.Context
	hasCancel           bool
	buf                 *bytes.Buffer
	scratch             []byte
	active              map[any]bool
	nameStates          map[Element]directNamedElemState
	dictOnlyNameCount   int
	vbNamedCount        int
	removeSpans         []directByteSpan
	removedBytes        int
	seenNames           map[string]Element
	remoteSeen          map[string]bool
	remoteCount         int
	inVisualBrush       int
	inResourceDict      int
	work                int
	refCache            map[pageRefKey]pageRefTarget
	relCache            map[string]string
	rootNSInsertPos     int
	rootWroteKeyNS      bool
	pendingRootKeyNSLen int
	hasResourceKeys     bool
	pageTargetNames     []string
	pageNavs            []string
	depSeen             map[directDepKey]bool
	deps                []streamResourceRef
	glyphUsages         []encodedGlyphUsage
}

// Compression 选择保留原压缩数据、直接存储、重新Deflate或无损优化，不改变逻辑部件内容
type Compression uint8

// WriteOptions 设置整包写出压缩方式、字体子集化、紧凑字形重映射、交错分片、普通部件顺序及输出字节上限
// 零值保留原压缩数据（内存包沿用导入方法或Deflate），Optimize仅在候选更小时替换，SubsetFonts与CompactFontGIDs仅作用于Package写出
// InterleaveBytes非零时按至多8MiB分片并按元数据优先与PartOrder轮转写出，MaxBytes零值沿用包上限
type WriteOptions struct {
	Compression     Compression
	SubsetFonts     bool
	CompactFontGIDs bool
	InterleaveBytes int64
	PartOrder       []string
	MaxBytes        int64
}

// packageOutput 记录实际写出的字节并约束输出预算，不接管调用方的Writer生命周期
type packageOutput struct {
	writer  io.Writer
	context context.Context
	limit   int64
	count   int64
}

// compressionBuffer 按需增长候选载荷缓冲，不接收超出预算的部分，供一次写出的条目复用
type compressionBuffer struct {
	bytes.Buffer
	limit int
}

// interleavePart 保存逻辑部件的分片输出状态，输入流仅在开始输出该部件时打开
type interleavePart struct {
	key       string
	header    zip.FileHeader
	remaining uint64
	index     int
	priority  int
	input     *partStream
	done      bool
}

// zipEntryWriter 提供已有ZIP条目写出逻辑需要的两个创建入口
type zipEntryWriter interface {
	CreateHeader(*zip.FileHeader) (io.Writer, error)
	CreateRaw(*zip.FileHeader) (io.Writer, error)
}

// zipMetadataWriter 封装标准库ZIP写出器，在创建与关闭阶段检查含ZIP64扩展的头元数据长度
type zipMetadataWriter struct {
	*zip.Writer
	bw      *bufio.Writer
	headers []*zip.FileHeader
	context context.Context
}

// zipFlateWriter 适配gfxgo.FlateWriter为archive/zip自定义压缩器并在Close时自动归还压缩器与自身外壳
type zipFlateWriter struct {
	fw *gfxgo.FlateWriter
}

// partNameRegistry 维护已占用部件名称及祖先路径引用计数，统一执行OPC M1.11派生路径冲突检测与回滚
type partNameRegistry struct {
	names   map[string]bool
	parents map[string]int
}

// DefaultEncodeOptions 返回默认编码选项
// 返回: EncodeOptions 编码选项
func DefaultEncodeOptions() EncodeOptions {
	return EncodeOptions{Format: FormatOpenXPS, Limits: DefaultLimits()}
}

// EncodePage 将页面模型编码为UTF-8固定页面XML，不验证外部资源二进制内容，调用期间模型不得修改
// 资源URI按所属模型Part转为页面相对路径，Page.Part为空时以包根为基准，FontPart非空时优先于FontURI
// 入参: ctx 取消Context，nil采用Background, output 输出流, page 页面模型, options 编码选项，nil采用默认值
// 返回: int64 已写字节数，输出失败时可能部分写入, error 模型、资源、取消或写出错误
func EncodePage(ctx context.Context, output io.Writer, page *Page, options *EncodeOptions) (int64, error) {
	ctx = normalizeContext(ctx)
	if output == nil || page == nil {
		return 0, fmt.Errorf("%w: missing page or output", ErrInvalid)
	}
	buf, limits, _, err := encodePageDirectBuffer(ctx, page, options, false)
	if err != nil {
		return 0, err
	}
	defer releaseEncodeBuffer(buf)
	counted := packageOutput{writer: output, context: ctx, limit: limits.MaxPartBytes}
	if _, err := counted.Write(buf.Bytes()); err != nil {
		return counted.count, err
	}
	return counted.count, checkContext(ctx)
}

// DefaultWriteOptions 返回默认整包写出选项
// 返回: WriteOptions 写出选项
func DefaultWriteOptions() WriteOptions {
	return WriteOptions{Compression: CompressionOriginal, MaxBytes: DefaultLimits().MaxPackageBytes}
}

// acquireZIPFlateWriter 从复用池借用ZIP条目高速无损DEFLATE压缩器（级别6）
// 入参: out ZIP底层压缩载荷输出流
// 返回: *zipFlateWriter 压缩写入器
func acquireZIPFlateWriter(out io.Writer) *zipFlateWriter {
	w := zipFlateWriterPool.Get().(*zipFlateWriter)
	w.fw = gfxgo.AcquireFlateWriter(out, zipFlateDefaultLevel)
	return w
}

// acquireDirectPageEncoder 从对象池借用并初始化单遍页面直写编码器
// 返回: *directPageEncoder 可用编码器实例
func acquireDirectPageEncoder() *directPageEncoder {
	return directPageEncoderPool.Get().(*directPageEncoder)
}

// releaseDirectPageEncoder 清空单遍页面直写编码器引用并在容量受控时归还对象池
// 入参: d 待归还编码器
func releaseDirectPageEncoder(d *directPageEncoder) {
	if d == nil {
		return
	}
	d.ctx = nil
	d.hasCancel = false
	d.buf = nil
	d.ns = ""
	d.part = ""
	d.inRemoteDict = false
	d.remoteCount = 0
	d.inVisualBrush = 0
	d.inResourceDict = 0
	d.dictOnlyNameCount = 0
	d.vbNamedCount = 0
	d.work = 0
	d.removedBytes = 0
	d.rootNSInsertPos = 0
	d.rootWroteKeyNS = false
	d.pendingRootKeyNSLen = 0
	d.hasResourceKeys = false
	d.pageTargetNames = nil
	d.pageNavs = nil
	d.deps = nil
	d.glyphUsages = nil
	if cap(d.removeSpans) > 64 {
		d.removeSpans = nil
	} else {
		d.removeSpans = d.removeSpans[:0]
	}
	if cap(d.scratch) > 64<<10 {
		d.scratch = make([]byte, 0, 512)
	} else {
		d.scratch = d.scratch[:0]
	}
	if len(d.active) > 256 {
		d.active = nil
	} else if len(d.active) > 0 {
		clear(d.active)
	}
	if len(d.nameStates) > 256 {
		d.nameStates = nil
	} else if len(d.nameStates) > 0 {
		clear(d.nameStates)
	}
	if len(d.seenNames) > 256 {
		d.seenNames = nil
	} else if len(d.seenNames) > 0 {
		clear(d.seenNames)
	}
	if len(d.remoteSeen) > 256 {
		d.remoteSeen = nil
	} else if len(d.remoteSeen) > 0 {
		clear(d.remoteSeen)
	}
	if len(d.refCache) > 256 {
		d.refCache = nil
	} else if len(d.refCache) > 0 {
		clear(d.refCache)
	}
	if len(d.relCache) > 256 {
		d.relCache = nil
	} else if len(d.relCache) > 0 {
		clear(d.relCache)
	}
	if len(d.depSeen) > 256 {
		d.depSeen = nil
	} else if len(d.depSeen) > 0 {
		clear(d.depSeen)
	}
	directPageEncoderPool.Put(d)
}

// acquireEncodeBuffer 从对象池借用并清空字节缓冲区
// 返回: *bytes.Buffer 可写空缓冲区
func acquireEncodeBuffer() *bytes.Buffer {
	buf := encodeBufPool.Get().(*bytes.Buffer)
	buf.Reset()
	return buf
}

// releaseEncodeBuffer 将容量受控的字节缓冲区清空后归还对象池
// 入参: buf 待归还缓冲区
func releaseEncodeBuffer(buf *bytes.Buffer) {
	if buf == nil || buf.Cap() > 1<<20 {
		return
	}
	buf.Reset()
	encodeBufPool.Put(buf)
}

// encodePageDirect 单遍校验页面模型并直写UTF-8 XML字节，同步收集目标名称、导航引用、直接依赖与字形使用列表
// 入参: ctx 已规范化取消Context, page 页面模型, options 编码选项，nil采用默认值
// 返回: *encodedPageResult 页面直写字节与同步元数据, error 模型、资源、取消或预算错误
func encodePageDirect(ctx context.Context, page *Page, options *EncodeOptions) (*encodedPageResult, error) {
	buf, _, res, err := encodePageDirectBuffer(ctx, page, options, true)
	if err != nil {
		return nil, err
	}
	res.data = bytes.Clone(buf.Bytes())
	releaseEncodeBuffer(buf)
	return res, nil
}

// encodePageDirectBuffer 单遍校验并直写页面至池化缓冲，调用方负责归还缓冲
// 入参: ctx 已规范化取消Context, page 页面模型, options 编码选项, collectMeta 是否同步收集依赖、目标、导航与字形使用信息
// 返回: *bytes.Buffer 已写缓冲, Limits 生效资源上限, *encodedPageResult 可选同步元数据, error 模型、资源、取消或预算错误
func encodePageDirectBuffer(ctx context.Context, page *Page, options *EncodeOptions, collectMeta bool) (*bytes.Buffer, Limits, *encodedPageResult, error) {
	configuration := EncodeOptions{Format: page.Format, Limits: DefaultLimits()}
	if options != nil {
		if options.Format != FormatUnknown {
			configuration.Format = options.Format
		}
		configuration.Limits = mergeLimits(configuration.Limits, options.Limits)
		configuration.Compact = options.Compact
	}
	if configuration.Format == FormatUnknown {
		configuration.Format = FormatOpenXPS
	}
	if err := validateLimits(configuration.Limits); err != nil {
		return nil, Limits{}, nil, err
	}
	ns := formatNamespace(configuration.Format)
	if ns == "" {
		return nil, Limits{}, nil, fmt.Errorf("%w: invalid page format", ErrInvalid)
	}
	part := page.Part
	if part == "" {
		part = "/"
	} else {
		var err error
		if part, err = opcPartName(part); err != nil {
			return nil, Limits{}, nil, err
		}
	}
	buf := acquireEncodeBuffer()
	d := acquireDirectPageEncoder()
	d.format = configuration.Format
	d.ns = ns
	d.part = part
	d.limits = configuration.Limits
	d.compact = configuration.Compact
	d.collectMeta = collectMeta
	d.inRemoteDict = false
	d.ctx = ctx
	d.hasCancel = ctx != nil && ctx.Done() != nil
	d.buf = buf
	d.remoteCount = 0
	d.inVisualBrush = 0
	d.inResourceDict = 0
	d.dictOnlyNameCount = 0
	d.vbNamedCount = 0
	d.work = 0
	d.removedBytes = 0
	d.rootNSInsertPos = 0
	d.rootWroteKeyNS = false
	d.pendingRootKeyNSLen = 0
	d.hasResourceKeys = false
	if err := d.writePage(page); err != nil {
		releaseDirectPageEncoder(d)
		releaseEncodeBuffer(buf)
		return nil, Limits{}, nil, err
	}
	if err := checkContext(ctx); err != nil {
		releaseDirectPageEncoder(d)
		releaseEncodeBuffer(buf)
		return nil, Limits{}, nil, err
	}
	var res *encodedPageResult
	if collectMeta {
		res = &encodedPageResult{
			pageTargetNames: d.pageTargetNames,
			pageNavs:        d.pageNavs,
			deps:            d.deps,
			glyphUsages:     d.glyphUsages,
		}
	}
	releaseDirectPageEncoder(d)
	return buf, configuration.Limits, res, nil
}

// encodeResourceDictionaryDirectBuffer 单遍校验并直写独立远程资源字典至池化缓冲，可选同步收集依赖、导航与字形使用信息
// 入参: ctx 已规范化取消Context, dict 资源字典模型，Source必须为空, options 编码选项, collectMeta 是否同步收集依赖、导航与字形使用信息
// 返回: *bytes.Buffer 已写缓冲, Limits 生效资源上限, *encodedPageResult 可选同步元数据, error 模型、校验、取消或预算错误
func encodeResourceDictionaryDirectBuffer(ctx context.Context, dict *ResourceDictionary, options *EncodeOptions, collectMeta bool) (*bytes.Buffer, Limits, *encodedPageResult, error) {
	if dict == nil || dict.Source != "" {
		return nil, Limits{}, nil, fmt.Errorf("%w: remote resource dictionary cannot specify Source", ErrInvalid)
	}
	configuration := DefaultEncodeOptions()
	if options != nil {
		if options.Format != FormatUnknown {
			configuration.Format = options.Format
		}
		configuration.Limits = mergeLimits(configuration.Limits, options.Limits)
		configuration.Part = options.Part
		configuration.Compact = options.Compact
	}
	if err := validateLimits(configuration.Limits); err != nil {
		return nil, Limits{}, nil, err
	}
	ns := formatNamespace(configuration.Format)
	if ns == "" {
		return nil, Limits{}, nil, fmt.Errorf("%w: invalid resource dictionary format", ErrInvalid)
	}
	part := configuration.Part
	var err error
	if part == "" {
		part = "/Resources/Dictionary.dict"
	} else if part, err = opcPartName(part); err != nil {
		return nil, Limits{}, nil, err
	}
	buf := acquireEncodeBuffer()
	d := acquireDirectPageEncoder()
	d.format = configuration.Format
	d.ns = ns
	d.part = part
	d.limits = configuration.Limits
	d.compact = configuration.Compact
	d.collectMeta = collectMeta
	d.inRemoteDict = true
	d.ctx = ctx
	d.hasCancel = ctx != nil && ctx.Done() != nil
	d.buf = buf
	d.remoteCount = 0
	d.inVisualBrush = 0
	d.inResourceDict = 0
	d.dictOnlyNameCount = 0
	d.vbNamedCount = 0
	d.work = 0
	d.removedBytes = 0
	d.rootNSInsertPos = 0
	d.rootWroteKeyNS = false
	d.pendingRootKeyNSLen = 0
	d.hasResourceKeys = false
	if err := d.writeRemoteResourceDictionary(dict); err != nil {
		releaseDirectPageEncoder(d)
		releaseEncodeBuffer(buf)
		return nil, Limits{}, nil, err
	}
	if err := checkContext(ctx); err != nil {
		releaseDirectPageEncoder(d)
		releaseEncodeBuffer(buf)
		return nil, Limits{}, nil, err
	}
	var res *encodedPageResult
	if collectMeta {
		res = &encodedPageResult{
			pageNavs:    d.pageNavs,
			deps:        d.deps,
			glyphUsages: d.glyphUsages,
		}
	}
	releaseDirectPageEncoder(d)
	return buf, configuration.Limits, res, nil
}

// encodePageTree 编码并校验页面模型，同时返回已校验XML节点树与UTF-8序列化字节，消除写侧二次解码
// 入参: ctx 已规范化取消Context, page 页面模型, options 编码选项，nil采用默认值
// 返回: *xmlElement 已校验FixedPage根节点, []byte UTF-8页面XML字节, error 模型、资源、取消或编码错误
func encodePageTree(ctx context.Context, page *Page, options *EncodeOptions) (*xmlElement, []byte, error) {
	root, limits, err := encodePageRoot(ctx, page, options)
	if err != nil {
		return nil, nil, err
	}
	buf := acquireEncodeBuffer()
	defer releaseEncodeBuffer(buf)
	if err := writeXMLNodeToBuffer(ctx, buf, root, limits.MaxPartBytes); err != nil {
		return nil, nil, err
	}
	return root, bytes.Clone(buf.Bytes()), nil
}

// encodePageRoot 构造并校验页面XML节点树，编码期间同步验证视觉、画刷、几何与字形属性并完成资源图检查
// 入参: ctx 已规范化取消Context, page 页面模型, options 编码选项，nil采用默认值
// 返回: *xmlElement 已校验FixedPage根节点, Limits 生效资源上限, error 模型、资源、取消或预算错误
func encodePageRoot(ctx context.Context, page *Page, options *EncodeOptions) (*xmlElement, Limits, error) {
	configuration := EncodeOptions{Format: page.Format, Limits: DefaultLimits()}
	if options != nil {
		if options.Format != FormatUnknown {
			configuration.Format = options.Format
		}
		configuration.Limits = mergeLimits(configuration.Limits, options.Limits)
		configuration.Compact = options.Compact
	}
	if configuration.Format == FormatUnknown {
		configuration.Format = FormatOpenXPS
	}
	if err := validateLimits(configuration.Limits); err != nil {
		return nil, Limits{}, err
	}
	if formatNamespace(configuration.Format) == "" {
		return nil, Limits{}, fmt.Errorf("%w: invalid page format", ErrInvalid)
	}
	p := pageEncoder{format: configuration.Format, ns: formatNamespace(configuration.Format), part: page.Part, limits: configuration.Limits, compact: configuration.Compact, ctx: ctx}
	p.scope = map[string]string{"": p.ns, "xml": xmlNamespace}
	var err error
	if p.part == "" {
		p.part = "/"
	} else if p.part, err = opcPartName(p.part); err != nil {
		return nil, Limits{}, err
	}
	if err := p.prescanPage(page); err != nil {
		return nil, Limits{}, err
	}
	if p.hasResourceKeys {
		p.scope["r"] = p.ns + "/resourcedictionary-key"
	}
	root, err := p.page(page)
	if err != nil {
		return nil, Limits{}, err
	}
	if err := validateFixedStructure(root, p.format); err != nil {
		return nil, Limits{}, err
	}
	if err := validateFixedNames(root, p.format); err != nil {
		return nil, Limits{}, err
	}
	part := p.part
	if part == "/" {
		part = "/FixedPage.fpage"
	}
	graph, err := parseResourceGraphMode(part, root, p.format, p.limits, nil, p.ctx, p.hasRemoteDict)
	if err != nil {
		return nil, Limits{}, err
	}
	if _, err := collectRequiredResources(graph, p.format); err != nil {
		return nil, Limits{}, err
	}
	if err := checkContext(p.ctx); err != nil {
		return nil, Limits{}, err
	}
	return root, p.limits, nil
}

// writeEncodedXMLNode 将已校验XML节点树受预算约束地直写到目标输出流，免除encoding/xml逐词元装箱
// 入参: ctx 已规范化取消Context, output 输出流, root 根节点, maxBytes 字节上限
// 返回: int64 已写字节数, error 预算、取消或输出错误
func writeEncodedXMLNode(ctx context.Context, output io.Writer, root *xmlElement, maxBytes int64) (int64, error) {
	buf := acquireEncodeBuffer()
	defer releaseEncodeBuffer(buf)
	if err := writeXMLNodeToBuffer(ctx, buf, root, maxBytes); err != nil {
		return 0, err
	}
	counted := packageOutput{writer: output, context: ctx, limit: maxBytes}
	if _, err := counted.Write(buf.Bytes()); err != nil {
		return counted.count, err
	}
	return counted.count, checkContext(ctx)
}

// writeXMLNodeToBuffer 将已校验XML节点树直接序列化为UTF-8字节并受预算约束
// 入参: ctx 已规范化取消Context, buf 目标缓冲, node 当前节点, maxBytes 字节上限
// 返回: error 命名空间、非法字符、取消或字节预算错误
func writeXMLNodeToBuffer(ctx context.Context, buf *bytes.Buffer, node *xmlElement, maxBytes int64) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	buf.WriteByte('<')
	buf.WriteString(node.Name.Local)
	rKeyNS := node.Name.Space + "/resourcedictionary-key"
	for _, attr := range node.Attr {
		buf.WriteByte(' ')
		switch attr.Name.Space {
		case "":
			if attr.Name.Local == "xmlns" {
				if err := xmlNamespaceOutput("", attr.Value); err != nil {
					return err
				}
			}
			buf.WriteString(attr.Name.Local)
		case xmlnsNamespace:
			if err := xmlNamespaceOutput(attr.Name.Local, attr.Value); err != nil {
				return err
			}
			buf.WriteString("xmlns:")
			buf.WriteString(attr.Name.Local)
		case xmlNamespace:
			buf.WriteString("xml:")
			buf.WriteString(attr.Name.Local)
		case rKeyNS:
			buf.WriteString("r:")
			buf.WriteString(attr.Name.Local)
		default:
			return fmt.Errorf("%w: encoding attribute namespace", ErrInvalid)
		}
		buf.WriteString(`="`)
		writeXMLEscapedString(buf, attr.Value, true)
		buf.WriteByte('"')
		if int64(buf.Len()) > maxBytes {
			return fmt.Errorf("%w: package output byte budget", ErrLimit)
		}
	}
	buf.WriteByte('>')
	if node.Text != "" {
		savedLen := buf.Len()
		if !writeXMLValidEscapedString(buf, node.Text, false) {
			buf.Truncate(savedLen)
			return fmt.Errorf("%w: invalid generated XML text", ErrInvalid)
		}
	}
	if int64(buf.Len()) > maxBytes {
		return fmt.Errorf("%w: package output byte budget", ErrLimit)
	}
	for _, child := range node.Children {
		if err := writeXMLNodeToBuffer(ctx, buf, child, maxBytes); err != nil {
			return err
		}
	}
	buf.WriteString("</")
	buf.WriteString(node.Name.Local)
	buf.WriteByte('>')
	if int64(buf.Len()) > maxBytes {
		return fmt.Errorf("%w: package output byte budget", ErrLimit)
	}
	return nil
}

// xmlSWAREscapeMask 计算8字节块中控制字符、非ASCII字节或XML特殊字符(& < > " ')的最高位掩码
// 入参: w 小端加载的8字节字
// 返回: uint64 非安全字节位置对应bit7置位的掩码
func xmlSWAREscapeMask(w uint64) uint64 {
	x1 := w ^ 0x2222222222222222
	x2 := w ^ 0x2626262626262626
	x3 := w ^ 0x2727272727272727
	x4 := w ^ 0x3C3C3C3C3C3C3C3C
	x5 := w ^ 0x3E3E3E3E3E3E3E3E
	return (w | (w - xmlSWARLo20) |
		((x1 - xmlSWARLo01) & ^x1) |
		((x2 - xmlSWARLo01) & ^x2) |
		((x3 - xmlSWARLo01) & ^x3) |
		((x4 - xmlSWARLo01) & ^x4) |
		((x5 - xmlSWARLo01) & ^x5)) & xmlSWARHi80
}

// writeXMLValidEscapedString 单遍64位SWAR融合校验XML 1.0合法性与转义写出，遇非法字符立即返回false供调用方回滚
// 入参: buf 目标缓冲区, src 待校验转义文本, escapeAttr 是否按属性值规则额外转义换行符
// 返回: bool 是否为合法UTF-8及XML 1.0文本并完成写出
func writeXMLValidEscapedString(buf *bytes.Buffer, src string, escapeAttr bool) bool {
	n := len(src)
	last := 0
	i := 0
	for i < n {
		if i+8 <= n {
			w := uint64(src[i]) | uint64(src[i+1])<<8 | uint64(src[i+2])<<16 | uint64(src[i+3])<<24 |
				uint64(src[i+4])<<32 | uint64(src[i+5])<<40 | uint64(src[i+6])<<48 | uint64(src[i+7])<<56
			if mask := xmlSWAREscapeMask(w); mask == 0 {
				i += 8
				continue
			} else {
				i += bits.TrailingZeros64(mask) >> 3
			}
		}
		c := src[i]
		if c >= utf8.RuneSelf {
			r, size := utf8.DecodeRuneInString(src[i:])
			if r == utf8.RuneError && size == 1 || r == 0xfffe || r == 0xffff {
				return false
			}
			i += size
			continue
		}
		var esc string
		switch c {
		case '"':
			esc = "&#34;"
		case '\'':
			esc = "&#39;"
		case '&':
			esc = "&amp;"
		case '<':
			esc = "&lt;"
		case '>':
			esc = "&gt;"
		case '\r':
			esc = "&#xD;"
		case '\t':
			esc = "&#x9;"
		case '\n':
			if !escapeAttr {
				i++
				continue
			}
			esc = "&#xA;"
		default:
			if c < 0x20 {
				return false
			}
			i++
			continue
		}
		if last < i {
			buf.WriteString(src[last:i])
		}
		buf.WriteString(esc)
		i++
		last = i
	}
	if last < n {
		buf.WriteString(src[last:])
	}
	return true
}

// writeXMLEscapedString 使用64位SWAR快扫按XML 1.0规范直接将转义后的字符串写入缓冲区，与encoding/xml逐字节等价
// 入参: buf 目标缓冲区, src 已校验待转义文本, escapeAttr 是否按属性值规则额外转义制表符与换行符
func writeXMLEscapedString(buf *bytes.Buffer, src string, escapeAttr bool) {
	n := len(src)
	last := 0
	i := 0
	for i < n {
		if i+8 <= n {
			w := uint64(src[i]) | uint64(src[i+1])<<8 | uint64(src[i+2])<<16 | uint64(src[i+3])<<24 |
				uint64(src[i+4])<<32 | uint64(src[i+5])<<40 | uint64(src[i+6])<<48 | uint64(src[i+7])<<56
			if mask := xmlSWAREscapeMask(w); mask == 0 {
				i += 8
				continue
			} else {
				i += bits.TrailingZeros64(mask) >> 3
			}
		}
		var esc string
		switch src[i] {
		case '"':
			esc = "&#34;"
		case '\'':
			esc = "&#39;"
		case '&':
			esc = "&amp;"
		case '<':
			esc = "&lt;"
		case '>':
			esc = "&gt;"
		case '\r':
			esc = "&#xD;"
		case '\t':
			esc = "&#x9;"
		case '\n':
			if !escapeAttr {
				i++
				continue
			}
			esc = "&#xA;"
		default:
			i++
			continue
		}
		if last < i {
			buf.WriteString(src[last:i])
		}
		buf.WriteString(esc)
		i++
		last = i
	}
	if last < n {
		buf.WriteString(src[last:])
	}
}

// writeXMLEscapedBytes 按XML 1.0规范直接将转义后的字节切片写入缓冲区
// 入参: buf 目标缓冲区, src 待转义字节切片, escapeAttr 是否按属性值规则额外转义制表符与换行符
func writeXMLEscapedBytes(buf *bytes.Buffer, src []byte, escapeAttr bool) {
	last := 0
	for i, c := range src {
		var esc string
		switch c {
		case '"':
			esc = "&#34;"
		case '\'':
			esc = "&#39;"
		case '&':
			esc = "&amp;"
		case '<':
			esc = "&lt;"
		case '>':
			esc = "&gt;"
		case '\r':
			esc = "&#xD;"
		case '\t':
			esc = "&#x9;"
		case '\n':
			if !escapeAttr {
				continue
			}
			esc = "&#xA;"
		default:
			continue
		}
		if last < i {
			buf.Write(src[last:i])
		}
		buf.WriteString(esc)
		last = i + 1
	}
	if last < len(src) {
		buf.Write(src[last:])
	}
}

// brushMayCycle 判断画刷是否指向VisualBrush从而存在潜在循环引用风险
// 入参: b 待检查画刷
// 返回: bool 是否可能递归引用绘制元素
func brushMayCycle(b *Brush) bool {
	return b != nil && b.Kind == BrushVisual && b.Visual != nil
}

// appendNumber 将标准实数零分配追加至目标缓冲，并将负零规范为零，与strconv.AppendFloat('g',-1,64)逐字节等价
// 入参: dst 目标缓冲, value 有限数值
// 返回: []byte 追加后的缓冲
func appendNumber(dst []byte, value float64) []byte {
	if out, ok := appendFixed6(dst, value, 0.0001); ok {
		return out
	}
	return strconv.AppendFloat(dst, value, 'g', -1, 64)
}

// appendDecimal 将不含指数的十进制实数零分配追加至目标缓冲，满足颜色词法要求，与strconv.AppendFloat('f',-1,64)逐字节等价
// 入参: dst 目标缓冲, value 有限数值
// 返回: []byte 追加后的缓冲
func appendDecimal(dst []byte, value float64) []byte {
	if out, ok := appendFixed6(dst, value, 0); ok {
		return out
	}
	if value >= -9007199254740991 && value <= 9007199254740991 {
		iv := int64(value)
		if float64(iv) == value {
			return strconv.AppendInt(dst, iv, 10)
		}
	}
	return strconv.AppendFloat(dst, value, 'f', -1, 64)
}

// appendFixed6 尝试将(-1000000,1000000)内的有限实数按整数或最多6位小数零分配追加至目标缓冲，并将负零规范为零
// 入参: dst 目标缓冲, value 有限数值, minFrac 允许6位小数快路径的最小绝对值下界
// 返回: []byte 追加后的缓冲, bool 是否命中快速路径
func appendFixed6(dst []byte, value, minFrac float64) ([]byte, bool) {
	neg := value < 0
	abs := value
	if neg {
		abs = -value
	}
	if !(abs < 1000000) {
		return dst, false
	}
	iv := uint32(abs)
	if float64(iv) == abs {
		if neg {
			dst = append(dst, '-')
		}
		return appendUint6(dst, iv), true
	}
	if abs >= minFrac {
		if n := uint64(abs*1000000 + 0.5); n != 0 && float64(n)/1000000 == abs {
			if neg {
				dst = append(dst, '-')
			}
			ip := uint32(n / 1000000)
			dst = appendUint6(dst, ip)
			if frac := uint32(n - uint64(ip)*1000000); frac != 0 {
				dst = appendFrac6(dst, frac)
			}
			return dst, true
		}
	}
	return dst, false
}

// appendUint6 将小于1000000的非负整数以两字符查表零分配追加至目标缓冲
// 入参: dst 目标缓冲, v 小于1000000的无符号整数
// 返回: []byte 追加后的缓冲
func appendUint6(dst []byte, v uint32) []byte {
	if v < 10 {
		return append(dst, byte('0'+v))
	}
	if v < 100 {
		o := v * 2
		return append(dst, numberDigitPairs[o], numberDigitPairs[o+1])
	}
	if v < 1000 {
		q := v / 100
		o := (v - q*100) * 2
		return append(dst, byte('0'+q), numberDigitPairs[o], numberDigitPairs[o+1])
	}
	if v < 10000 {
		q := v / 100
		o1 := q * 2
		o2 := (v - q*100) * 2
		return append(dst, numberDigitPairs[o1], numberDigitPairs[o1+1], numberDigitPairs[o2], numberDigitPairs[o2+1])
	}
	if v < 100000 {
		q := v / 10000
		rem := v - q*10000
		m := rem / 100
		o1 := m * 2
		o2 := (rem - m*100) * 2
		return append(dst, byte('0'+q), numberDigitPairs[o1], numberDigitPairs[o1+1], numberDigitPairs[o2], numberDigitPairs[o2+1])
	}
	q := v / 10000
	rem := v - q*10000
	m := rem / 100
	o0 := q * 2
	o1 := m * 2
	o2 := (rem - m*100) * 2
	return append(dst, numberDigitPairs[o0], numberDigitPairs[o0+1], numberDigitPairs[o1], numberDigitPairs[o1+1], numberDigitPairs[o2], numberDigitPairs[o2+1])
}

// appendFrac6 将百万分位小数部分按去尾零十进制格式零分配追加至目标缓冲
// 入参: dst 目标缓冲, frac 取值[1,999999]的小数部分
// 返回: []byte 追加后的缓冲
func appendFrac6(dst []byte, frac uint32) []byte {
	var buf [7]byte
	buf[0] = '.'
	hi := frac / 10000
	rem := frac - hi*10000
	mid := rem / 100
	lo := rem - mid*100
	o0, o1, o2 := hi*2, mid*2, lo*2
	buf[1], buf[2] = numberDigitPairs[o0], numberDigitPairs[o0+1]
	buf[3], buf[4] = numberDigitPairs[o1], numberDigitPairs[o1+1]
	buf[5], buf[6] = numberDigitPairs[o2], numberDigitPairs[o2+1]
	end := 7
	for end > 2 && buf[end-1] == '0' {
		end--
	}
	return append(dst, buf[:end]...)
}

// appendPoint 将标准二维点坐标零分配追加至目标缓冲
// 入参: dst 目标缓冲, value 二维点
// 返回: []byte 追加后的缓冲
func appendPoint(dst []byte, value Point) []byte {
	dst = appendNumber(dst, value.X)
	dst = append(dst, ',')
	return appendNumber(dst, value.Y)
}

// appendRect 将标准矩形四元组零分配追加至目标缓冲
// 入参: dst 目标缓冲, value 矩形
// 返回: []byte 追加后的缓冲
func appendRect(dst []byte, value Rect) []byte {
	dst = appendNumber(dst, value.X)
	dst = append(dst, ',')
	dst = appendNumber(dst, value.Y)
	dst = append(dst, ',')
	dst = appendNumber(dst, value.Width)
	dst = append(dst, ',')
	return appendNumber(dst, value.Height)
}

// appendMatrix 将标准仿射矩阵六系数零分配追加至目标缓冲
// 入参: dst 目标缓冲, value 仿射矩阵
// 返回: []byte 追加后的缓冲
func appendMatrix(dst []byte, value Matrix) []byte {
	dst = appendNumber(dst, value.A)
	dst = append(dst, ',')
	dst = appendNumber(dst, value.B)
	dst = append(dst, ',')
	dst = appendNumber(dst, value.C)
	dst = append(dst, ',')
	dst = appendNumber(dst, value.D)
	dst = append(dst, ',')
	dst = appendNumber(dst, value.E)
	dst = append(dst, ',')
	return appendNumber(dst, value.F)
}

// appendColorFormatted 按源色彩空间校验分量并将标准颜色表达式零分配追加至目标缓冲
// 入参: dst 目标缓冲, value 颜色模型, part 颜色定义部件, format 文档方言, resolveRef 解析ICC相对URI的回调
// 返回: []byte 追加后的缓冲, error 颜色、通道数、范围或URI错误
func appendColorFormatted(dst []byte, value Color, part string, format Format, resolveRef func(string, string) (string, error)) ([]byte, error) {
	if !finite1(value.Alpha) || value.Alpha < 0 || value.Alpha > 1 {
		return nil, fmt.Errorf("%w: color alpha", ErrInvalid)
	}
	switch value.Space {
	case ColorSRGB, ColorScRGB:
		if len(value.Components) != 3 {
			return nil, fmt.Errorf("%w: RGB channel count", ErrInvalid)
		}
	case ColorContext:
		minimum := 1
		if format == FormatXPS {
			minimum = 3
		}
		if len(value.Components) < minimum || len(value.Components) > 8 {
			return nil, fmt.Errorf("%w: ICC color channel count", ErrInvalid)
		}
	default:
		return nil, fmt.Errorf("%w: unknown color space", ErrInvalid)
	}
	for _, component := range value.Components {
		if !finite1(component) {
			return nil, fmt.Errorf("%w: non-finite color component", ErrInvalid)
		}
	}
	if value.Space == ColorSRGB {
		var channels [4]uint8
		channels[0] = uint8(math.Round(value.Alpha * 255))
		for i, component := range value.Components {
			if component < 0 || component > 1 {
				return nil, fmt.Errorf("%w: sRGB component range", ErrInvalid)
			}
			channels[i+1] = uint8(math.Round(component * 255))
		}
		dst = append(dst, '#')
		if channels[0] != 0xff {
			dst = append(dst, hexUpperDigits[channels[0]>>4], hexUpperDigits[channels[0]&15])
		}
		dst = append(dst,
			hexUpperDigits[channels[1]>>4], hexUpperDigits[channels[1]&15],
			hexUpperDigits[channels[2]>>4], hexUpperDigits[channels[2]&15],
			hexUpperDigits[channels[3]>>4], hexUpperDigits[channels[3]&15],
		)
		return dst, nil
	}
	if value.Space == ColorContext {
		for _, component := range value.Components {
			if component < 0 || component > 1 {
				return nil, fmt.Errorf("%w: ICC color component range", ErrInvalid)
			}
		}
		profile, err := resolveRef(part, value.ProfileURI)
		if err != nil {
			return nil, err
		}
		if !xmlTextValid(profile) {
			return nil, fmt.Errorf("%w: invalid XML text in Color", ErrInvalid)
		}
		dst = append(dst, "ContextColor "...)
		dst = append(dst, profile...)
		dst = append(dst, ' ')
	} else {
		dst = append(dst, "sc#"...)
	}
	dst = appendDecimal(dst, value.Alpha)
	for _, component := range value.Components {
		dst = append(dst, ',')
		dst = appendDecimal(dst, component)
	}
	return dst, nil
}

// validateGlyphTextForWrite 单遍校验已去转义字形文本属性的UTF-8、XML字符及XPS换行约束，并返回是否需前导{}转义
// 入参: text 纯文本, format 输出方言
// 返回: bool 是否以左花括号开头需前导{}转义, error 编码、XML字符或换行约束错误
func validateGlyphTextForWrite(text string, format Format) (bool, error) {
	if text == "" {
		return false, nil
	}
	needsEscape := text[0] == '{'
	isXPS := format == FormatXPS
	for i := 0; i < len(text); {
		b := text[i]
		if b < utf8.RuneSelf {
			if b < 0x20 && b != '\t' && b != '\n' && b != '\r' {
				return false, fmt.Errorf("%w: invalid XML text", ErrInvalid)
			}
			if isXPS && (b == '\r' || b == '\n') && (needsEscape || i > 0) {
				return false, fmt.Errorf("%w: XPS UnicodeString cannot contain line breaks after its initial character", ErrInvalid)
			}
			i++
			continue
		}
		r, size := utf8.DecodeRuneInString(text[i:])
		if r == utf8.RuneError && size == 1 {
			return false, fmt.Errorf("%w: invalid UnicodeString encoding", ErrInvalid)
		}
		if r == 0xfffe || r == 0xffff {
			return false, fmt.Errorf("%w: invalid XML text", ErrInvalid)
		}
		i += size
	}
	return needsEscape, nil
}

// validateUnmappedBMPText 校验无显式簇覆盖的合法UTF-8尾部文本不包含需显式簇映射的补充平面码点
// 入参: text 已校验合法UTF-8的剩余文本
// 返回: error 含补充平面码点时返回ErrInvalid
func validateUnmappedBMPText(text string) error {
	for i := 0; i < len(text); {
		if text[i] < utf8.RuneSelf {
			i++
			continue
		}
		r, size := utf8.DecodeRuneInString(text[i:])
		if r > 0xffff {
			return fmt.Errorf("%w: supplementary Unicode character requires an explicit cluster mapping", ErrInvalid)
		}
		i += size
	}
	return nil
}

// appendUintInt 将非负整数零分配追加至目标缓冲，小于1000000时走appendUint6查表快路径
// 入参: dst 目标缓冲, v 非负整数
// 返回: []byte 追加后的缓冲
func appendUintInt(dst []byte, v int) []byte {
	if uint(v) < 1000000 {
		return appendUint6(dst, uint32(v))
	}
	return strconv.AppendInt(dst, int64(v), 10)
}

// appendValidatedGlyphIndices 单遍融合校验字形簇与已去转义文本的UTF-16映射并直写Indices属性字节，批量扣减工作预算消除闭包调用
// 入参: dst 目标缓冲, values 非空字形簇切片, text 已去转义合法UTF-8文本, ctx 取消Context, hasCancel 是否需检查取消, work 已消耗工作量指针, maxWork 工作量上限, depth 所属节点深度, maxDepth 深度上限, maxLen 本属性允许最大字节数
// 返回: []byte 追加后的缓冲, bool 是否包含除分号外的有效内容, error 簇结构、映射、数值或预算错误
func appendValidatedGlyphIndices(dst []byte, values []GlyphCluster, text string, ctx context.Context, hasCancel bool, work *int, maxWork, depth, maxDepth int, maxLen int64) ([]byte, bool, error) {
	if hasCancel {
		if err := checkContext(ctx); err != nil {
			return nil, false, err
		}
	}
	start := len(dst)
	remaining := text
	hasText := text != ""
	entries := 0
	hasNonSemicolon := false
	w := *work
	defer func() { *work = w }()
	for i, cluster := range values {
		if cluster.CodeUnitCount < 1 || len(cluster.Glyphs) == 0 {
			return nil, false, fmt.Errorf("%w: cluster %d: counts must be positive", ErrInvalid, i)
		}
		if !cluster.HasMapping && (cluster.CodeUnitCount != 1 || len(cluster.Glyphs) != 1 || cluster.HasGlyphCount) {
			return nil, false, fmt.Errorf("%w: cluster %d: missing cluster mapping", ErrInvalid, i)
		}
		if !cluster.HasGlyphCount && len(cluster.Glyphs) != 1 {
			return nil, false, fmt.Errorf("%w: cluster %d: missing explicit glyph count", ErrInvalid, i)
		}
		if hasText {
			scalars := 0
			for units := cluster.CodeUnitCount; units > 0; {
				if remaining == "" {
					return nil, false, fmt.Errorf("%w: cluster %d: exceeds UnicodeString UTF-16 length", ErrInvalid, i)
				}
				if remaining[0] < utf8.RuneSelf {
					units--
					remaining = remaining[1:]
					scalars++
					continue
				}
				r, size := utf8.DecodeRuneInString(remaining)
				width := 1
				if r > 0xffff {
					width = 2
					if !cluster.HasMapping || units < width {
						return nil, false, fmt.Errorf("%w: cluster %d: surrogate pair requires an unsplit explicit mapping", ErrInvalid, i)
					}
				}
				units -= width
				remaining = remaining[size:]
				scalars++
			}
			if len(cluster.Glyphs) == 1 && !cluster.Glyphs[0].HasIndex && scalars != 1 {
				return nil, false, fmt.Errorf("%w: cluster %d: glyph index cannot be inferred", ErrInvalid, i)
			}
		}
		glyphCount := len(cluster.Glyphs)
		batchOK := !hasCancel && depth <= maxDepth && w+glyphCount <= maxWork
		if batchOK {
			w += glyphCount
		}
		for index, glyph := range cluster.Glyphs {
			if !batchOK {
				if hasCancel {
					if err := checkContext(ctx); err != nil {
						return nil, false, err
					}
				}
				if depth > maxDepth || w >= maxWork {
					return nil, false, fmt.Errorf("%w: page encoding complexity", ErrLimit)
				}
				w++
			}
			if !glyph.HasIndex && (!hasText || glyphCount != 1) {
				return nil, false, fmt.Errorf("%w: cluster %d: glyph index cannot be inferred", ErrInvalid, i)
			}
			if glyph.HasAdvanceWidth && (!finite1(glyph.AdvanceWidth) || glyph.AdvanceWidth < 0) || glyph.HasUOffset && !finite1(glyph.UOffset) || glyph.HasVOffset && !finite1(glyph.VOffset) {
				return nil, false, fmt.Errorf("%w: invalid glyph index metrics", ErrInvalid)
			}
			if entries != 0 {
				dst = append(dst, ';')
			}
			entries++
			if index == 0 && cluster.HasMapping {
				hasNonSemicolon = true
				dst = append(dst, '(')
				dst = appendUintInt(dst, cluster.CodeUnitCount)
				if cluster.HasGlyphCount {
					dst = append(dst, ':')
					dst = appendUintInt(dst, glyphCount)
				}
				dst = append(dst, ')')
			}
			if glyph.HasIndex {
				hasNonSemicolon = true
				dst = appendUint6(dst, uint32(glyph.Index))
			}
			last := -1
			if glyph.HasVOffset {
				last = 2
			} else if glyph.HasUOffset {
				last = 1
			} else if glyph.HasAdvanceWidth {
				last = 0
			}
			if last >= 0 {
				hasNonSemicolon = true
				dst = append(dst, ',')
				if glyph.HasAdvanceWidth {
					dst = appendNumber(dst, glyph.AdvanceWidth)
				}
			}
			if last >= 1 {
				dst = append(dst, ',')
				if glyph.HasUOffset {
					dst = appendNumber(dst, glyph.UOffset)
				}
			}
			if last >= 2 {
				dst = append(dst, ',')
				if glyph.HasVOffset {
					dst = appendNumber(dst, glyph.VOffset)
				}
			}
			if int64(len(dst)-start) > maxLen {
				return nil, false, fmt.Errorf("%w: glyph encoding bytes", ErrLimit)
			}
		}
	}
	if err := validateUnmappedBMPText(remaining); err != nil {
		return nil, false, err
	}
	return dst, hasNonSemicolon, nil
}

// appendGlyphIndices 将字形簇列表按标准Indices词法零分配追加至目标缓冲，批量扣减工作预算消除闭包调用
// 入参: dst 目标缓冲, values 字形簇切片, ctx 取消Context, hasCancel 是否需检查取消, work 已消耗工作量指针, maxWork 工作量上限, depth 所属节点深度, maxDepth 深度上限, maxLen 本属性允许最大字节数
// 返回: []byte 追加后的缓冲, error 簇结构、数值或预算错误
func appendGlyphIndices(dst []byte, values []GlyphCluster, ctx context.Context, hasCancel bool, work *int, maxWork, depth, maxDepth int, maxLen int64) ([]byte, error) {
	if hasCancel {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
	}
	start := len(dst)
	entries := 0
	w := *work
	defer func() { *work = w }()
	for _, cluster := range values {
		glyphCount := len(cluster.Glyphs)
		if cluster.CodeUnitCount < 1 || glyphCount == 0 || !cluster.HasMapping && (cluster.CodeUnitCount != 1 || glyphCount != 1 || cluster.HasGlyphCount) || !cluster.HasGlyphCount && glyphCount != 1 {
			return nil, fmt.Errorf("%w: glyph cluster structure", ErrInvalid)
		}
		batchOK := !hasCancel && depth <= maxDepth && w+glyphCount <= maxWork
		if batchOK {
			w += glyphCount
		}
		for index, glyph := range cluster.Glyphs {
			if !batchOK {
				if hasCancel {
					if err := checkContext(ctx); err != nil {
						return nil, err
					}
				}
				if depth > maxDepth || w >= maxWork {
					return nil, fmt.Errorf("%w: page encoding complexity", ErrLimit)
				}
				w++
			}
			if glyph.HasAdvanceWidth && (!finite1(glyph.AdvanceWidth) || glyph.AdvanceWidth < 0) || glyph.HasUOffset && !finite1(glyph.UOffset) || glyph.HasVOffset && !finite1(glyph.VOffset) {
				return nil, fmt.Errorf("%w: invalid glyph index metrics", ErrInvalid)
			}
			if entries != 0 {
				dst = append(dst, ';')
			}
			entries++
			if index == 0 && cluster.HasMapping {
				dst = append(dst, '(')
				dst = appendUintInt(dst, cluster.CodeUnitCount)
				if cluster.HasGlyphCount {
					dst = append(dst, ':')
					dst = appendUintInt(dst, glyphCount)
				}
				dst = append(dst, ')')
			}
			if glyph.HasIndex {
				dst = appendUint6(dst, uint32(glyph.Index))
			}
			last := -1
			if glyph.HasVOffset {
				last = 2
			} else if glyph.HasUOffset {
				last = 1
			} else if glyph.HasAdvanceWidth {
				last = 0
			}
			if last >= 0 {
				dst = append(dst, ',')
				if glyph.HasAdvanceWidth {
					dst = appendNumber(dst, glyph.AdvanceWidth)
				}
			}
			if last >= 1 {
				dst = append(dst, ',')
				if glyph.HasUOffset {
					dst = appendNumber(dst, glyph.UOffset)
				}
			}
			if last >= 2 {
				dst = append(dst, ',')
				if glyph.HasVOffset {
					dst = appendNumber(dst, glyph.VOffset)
				}
			}
			if int64(len(dst)-start) > maxLen {
				return nil, fmt.Errorf("%w: glyph encoding bytes", ErrLimit)
			}
		}
	}
	return dst, nil
}

// appendGeometryFigures 将紧凑绝对几何路径零分配追加至目标缓冲，批量扣减工作预算消除闭包调用
// 入参: dst 目标缓冲, values 子路径列表, ctx 取消Context, hasCancel 是否需检查取消, work 已消耗工作量指针, maxWork 工作量上限, depth 所属节点深度, maxDepth 深度上限, maxLen 本属性允许最大字节数
// 返回: []byte 追加后的缓冲, error 路径结构、数值或预算错误
func appendGeometryFigures(dst []byte, values []GeometryFigure, ctx context.Context, hasCancel bool, work *int, maxWork, depth, maxDepth int, maxLen int64) ([]byte, error) {
	if hasCancel {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
	}
	start := len(dst)
	w := *work
	defer func() { *work = w }()
	for figIdx, figure := range values {
		if hasCancel {
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
		}
		if depth > maxDepth || w >= maxWork {
			return nil, fmt.Errorf("%w: page encoding complexity", ErrLimit)
		}
		w++
		segCount := len(figure.Segments)
		if segCount == 0 {
			return nil, fmt.Errorf("%w: geometry figure requires a segment", ErrInvalid)
		}
		if !finite2(figure.StartPoint.X, figure.StartPoint.Y) {
			return nil, fmt.Errorf("%w: non-finite geometry StartPoint", ErrInvalid)
		}
		if figIdx != 0 {
			dst = append(dst, ' ')
		}
		dst = append(dst, 'M')
		dst = appendPoint(dst, figure.StartPoint)
		batchOK := !hasCancel && w+segCount <= maxWork
		if batchOK {
			w += segCount
		}
		for _, segment := range figure.Segments {
			if !batchOK {
				if hasCancel {
					if err := checkContext(ctx); err != nil {
						return nil, err
					}
				}
				if w >= maxWork {
					return nil, fmt.Errorf("%w: page encoding complexity", ErrLimit)
				}
				w++
			}
			if !finite2(segment.Point.X, segment.Point.Y) {
				return nil, fmt.Errorf("%w: non-finite geometry point", ErrInvalid)
			}
			switch segment.Kind {
			case GeometryLine:
				dst = append(dst, " L"...)
			case GeometryCubic:
				if !finite4(segment.Control1.X, segment.Control1.Y, segment.Control2.X, segment.Control2.Y) {
					return nil, fmt.Errorf("%w: non-finite geometry control point", ErrInvalid)
				}
				dst = append(dst, " C"...)
				dst = appendPoint(dst, segment.Control1)
				dst = append(dst, ' ')
				dst = appendPoint(dst, segment.Control2)
				dst = append(dst, ' ')
			case GeometryQuadratic:
				if !finite2(segment.Control1.X, segment.Control1.Y) {
					return nil, fmt.Errorf("%w: non-finite geometry control point", ErrInvalid)
				}
				dst = append(dst, " Q"...)
				dst = appendPoint(dst, segment.Control1)
				dst = append(dst, ' ')
			case GeometryArc:
				if !finite3(segment.RadiusX, segment.RadiusY, segment.RotationAngle) || segment.RadiusX < 0 || segment.RadiusY < 0 {
					return nil, fmt.Errorf("%w: invalid geometry arc parameters", ErrInvalid)
				}
				dst = append(dst, " A"...)
				dst = appendNumber(dst, segment.RadiusX)
				dst = append(dst, ',')
				dst = appendNumber(dst, segment.RadiusY)
				dst = append(dst, ' ')
				dst = appendNumber(dst, segment.RotationAngle)
				dst = append(dst, ' ')
				if segment.IsLargeArc {
					dst = append(dst, '1')
				} else {
					dst = append(dst, '0')
				}
				dst = append(dst, ' ')
				if segment.SweepClockwise {
					dst = append(dst, '1')
				} else {
					dst = append(dst, '0')
				}
				dst = append(dst, ' ')
			default:
				return nil, fmt.Errorf("%w: unknown geometry segment", ErrInvalid)
			}
			dst = appendPoint(dst, segment.Point)
			if int64(len(dst)-start) > maxLen {
				return nil, fmt.Errorf("%w: geometry encoding bytes", ErrLimit)
			}
		}
		if figure.IsClosed {
			dst = append(dst, " Z"...)
		}
	}
	return dst, nil
}

// bytesAllSemicolon 判断字节切片是否全部由分号组成（包含空切片）
// 入参: data 待检查字节切片
// 返回: bool 是否全为分号
func bytesAllSemicolon(data []byte) bool {
	for _, b := range data {
		if b != ';' {
			return false
		}
	}
	return true
}

// encodeNumber 输出无多余精度损失的标准实数，将负零规范为零以适配无符号类型
// 入参: value 有限数值
// 返回: string 十进制实数
func encodeNumber(value float64) string {
	if value == 0 {
		return "0"
	}
	return strconv.FormatFloat(value, 'g', -1, 64)
}

// encodePoint 输出标准点坐标
// 入参: value 二维点
// 返回: string 逗号分隔坐标
func encodePoint(value Point) string {
	var buf [64]byte
	return string(appendPoint(buf[:0], value))
}

// encodeRect 输出标准矩形坐标
// 入参: value 矩形
// 返回: string 逗号分隔矩形
func encodeRect(value Rect) string {
	var buf [128]byte
	return string(appendRect(buf[:0], value))
}

// encodeMatrix 输出标准仿射矩阵
// 入参: value 矩阵
// 返回: string 逗号分隔六个系数
func encodeMatrix(value Matrix) string {
	var buf [192]byte
	return string(appendMatrix(buf[:0], value))
}

// writeEntryHeader 保留可传递的条目元数据，移除旧ZIP64字段，重压缩时不追加时间戳或沿用压缩级别标志
// 入参: file 原始条目, compression 输出压缩方式
// 返回: zip.FileHeader 独立条目头, error 扩展字段结构错误
func writeEntryHeader(file *zip.File, compression Compression) (zip.FileHeader, error) {
	header := file.FileHeader
	if err := validateZIPMetadata(len(header.Name), len(header.Extra), len(header.Comment)); err != nil {
		return zip.FileHeader{}, &PartError{Part: file.Name, Err: err}
	}
	header.Extra = nil
	hasTimestamp := false
	for extra := file.Extra; len(extra) != 0; {
		if len(extra) < 4 {
			return zip.FileHeader{}, fmt.Errorf("%w: ZIP entry %s has truncated extra field", ErrInvalid, file.Name)
		}
		length := 4 + int(binary.LittleEndian.Uint16(extra[2:4]))
		if length > len(extra) {
			return zip.FileHeader{}, fmt.Errorf("%w: ZIP entry %s has truncated extra data", ErrInvalid, file.Name)
		}
		tag := binary.LittleEndian.Uint16(extra[:2])
		if tag == 0x5455 {
			hasTimestamp = true
		}
		if tag != 1 {
			header.Extra = append(header.Extra, extra[:length]...)
		}
		extra = extra[length:]
	}
	if compression == CompressionStore || compression == CompressionDeflate {
		header.Modified = time.Time{}
		header.Flags &^= 6
	} else if hasTimestamp {
		header.Modified = time.Time{}
	}
	return header, nil
}

// copyWriteEntry 保留原始压缩载荷，同时使ZIP64记录适应新的容器偏移
// 入参: archive 输出ZIP, pkg 源封装读取器（可为nil）, file 输入条目, recIdx 物理校验槽位索引, buffer 复用缓冲区
// 返回: error 读取或输出错误
func copyWriteEntry(archive zipEntryWriter, pkg *packageReader, file *zip.File, recIdx int32, buffer []byte) error {
	header, err := writeEntryHeader(file, CompressionOriginal)
	if err != nil {
		return err
	}
	input, err := pkg.openZIPRawEntry(file, recIdx)
	if err != nil {
		return err
	}
	output, err := archive.CreateRaw(&header)
	if err != nil {
		return err
	}
	_, err = io.CopyBuffer(output, input, buffer)
	return err
}

// validateWriteEntry 在任何输出前完整检查物理条目，不依赖曾读取的固定布局页面或中央目录声明尺寸
// 入参: pkg 源封装读取器（可为nil）, file ZIP条目, recIdx 物理校验槽位索引, buffer 复用缓冲区, ctx 取消Context
// 返回: error 解压、CRC、尺寸或取消错误
func validateWriteEntry(pkg *packageReader, file *zip.File, recIdx int32, buffer []byte, ctx context.Context) error {
	reader, err := pkg.openZIPEntryStream(file, recIdx)
	if err != nil {
		return fmt.Errorf("%w: ZIP entry %s: %w", ErrInvalid, file.Name, err)
	}
	var count uint64
	for {
		if err := checkContext(ctx); err != nil {
			_ = reader.Close()
			return err
		}
		n, err := reader.Read(buffer)
		if uint64(n) > file.UncompressedSize64-count {
			_ = reader.Close()
			return fmt.Errorf("%w: ZIP entry %s exceeds declared size", ErrInvalid, file.Name)
		}
		count += uint64(n)
		if err != nil {
			closeErr := reader.Close()
			if err != io.EOF {
				return fmt.Errorf("%w: ZIP entry %s: %w", ErrInvalid, file.Name, err)
			}
			if closeErr != nil || count != file.UncompressedSize64 {
				return fmt.Errorf("%w: ZIP entry %s size or close", ErrInvalid, file.Name)
			}
			return nil
		}
		if n == 0 {
			_ = reader.Close()
			return fmt.Errorf("%w: ZIP entry %s: %w", ErrInvalid, file.Name, io.ErrNoProgress)
		}
	}
}

// isPrecompressedMediaExt 判断文件扩展名是否属于不可再压缩的已压缩图像媒体格式
// 入参: ext 不含前导点的扩展名
// 返回: bool 是否为已压缩媒体扩展名
func isPrecompressedMediaExt(ext string) bool {
	return strings.EqualFold(ext, "jpg") || strings.EqualFold(ext, "jpeg") || strings.EqualFold(ext, "png") || strings.EqualFold(ext, "wdp") || strings.EqualFold(ext, "jxr") || strings.EqualFold(ext, "hdp") || strings.EqualFold(ext, "hdphoto")
}

// isPrecompressedMediaEntry 判断ZIP条目名称（含OPC交错分片路径）是否对应已压缩图像媒体
// 入参: name ZIP物理条目路径
// 返回: bool 是否应直接采用Store存储
func isPrecompressedMediaEntry(name string) bool {
	if strings.HasSuffix(name, ".piece") {
		if idx := strings.LastIndex(name, "/["); idx > 0 {
			tail := name[idx+2 : len(name)-len(".piece")]
			tail = strings.TrimSuffix(tail, ".last")
			if len(tail) > 1 && tail[len(tail)-1] == ']' {
				digits := tail[:len(tail)-1]
				allDigit := true
				for i := range len(digits) {
					if digits[i] < '0' || digits[i] > '9' {
						allDigit = false
						break
					}
				}
				if allDigit {
					name = name[:idx]
				}
			}
		}
	}
	if slash := strings.LastIndexByte(name, '/'); slash >= 0 {
		name = name[slash+1:]
	}
	dot := strings.LastIndexByte(name, '.')
	if dot < 0 || dot == len(name)-1 {
		return false
	}
	return isPrecompressedMediaExt(name[dot+1:])
}

// rewriteEntry 重写单个物理条目的压缩封装，不拼接交错部件或修改内容字节
// 入参: archive 输出ZIP, pkg 源封装读取器（可为nil）, file 输入条目, recIdx 物理校验槽位索引, compression 压缩方式, buffer 复用缓冲区, ctx 取消Context
// 返回: error 读取、取消或输出错误
func rewriteEntry(archive zipEntryWriter, pkg *packageReader, file *zip.File, recIdx int32, compression Compression, buffer []byte, ctx context.Context) error {
	header, err := writeEntryHeader(file, compression)
	if err != nil {
		return err
	}
	header.Method = zip.Store
	if compression == CompressionDeflate && !isPrecompressedMediaEntry(file.Name) {
		header.Method = zip.Deflate
	}
	writer, err := archive.CreateHeader(&header)
	if err != nil {
		return err
	}
	reader, err := pkg.openZIPEntryStream(file, recIdx)
	if err != nil {
		return err
	}
	readErr := writeCompressionInput(writer, reader, buffer, ctx)
	closeErr := reader.Close()
	if readErr != nil {
		return readErr
	}
	return closeErr
}

// optimizeWriteEntry 尝试最佳级别Deflate，仅在压缩载荷更小且未超缓冲上限时替换原载荷，已压缩媒体直接Store存储
// 入参: archive 输出ZIP, pkg 源封装读取器（可为nil）, file 输入条目, recIdx 物理校验槽位索引, buffer 读取缓冲区, ctx 取消Context, compressor 本次写出独占的压缩器, candidate 本次写出复用的候选缓冲
// 返回: error 读取、取消或写出错误
func optimizeWriteEntry(archive zipEntryWriter, pkg *packageReader, file *zip.File, recIdx int32, buffer []byte, ctx context.Context, compressor *gfxgo.FlateWriter, candidate *compressionBuffer) error {
	if isPrecompressedMediaEntry(file.Name) {
		if file.Method == zip.Store {
			return copyWriteEntry(archive, pkg, file, recIdx, buffer)
		}
		return rewriteEntry(archive, pkg, file, recIdx, CompressionStore, buffer, ctx)
	}
	limit := compressionBufferLimit
	if file.CompressedSize64 < uint64(limit) {
		limit = int(file.CompressedSize64)
	}
	if limit == 0 {
		return copyWriteEntry(archive, pkg, file, recIdx, buffer)
	}
	candidate.reset(limit)
	compressor.Reset(candidate)
	input, err := pkg.openZIPEntryStream(file, recIdx)
	if err != nil {
		_ = compressor.Close()
		return err
	}
	copyErr := writeCompressionInput(compressor, input, buffer, ctx)
	closeInputErr := input.Close()
	closeOutputErr := compressor.Close()
	if closeInputErr != nil {
		return closeInputErr
	}
	if err := checkContext(ctx); err != nil {
		return err
	}
	if copyErr != nil && !errors.Is(copyErr, errCompressionBuffer) {
		return copyErr
	}
	if closeOutputErr != nil && !errors.Is(closeOutputErr, errCompressionBuffer) {
		return closeOutputErr
	}
	if copyErr != nil || closeOutputErr != nil || uint64(candidate.Len()) >= file.CompressedSize64 {
		return copyWriteEntry(archive, pkg, file, recIdx, buffer)
	}
	header, err := writeEntryHeader(file, CompressionOriginal)
	if err != nil {
		return err
	}
	header.Method = zip.Deflate
	header.Flags &^= 0xe
	header.ReaderVersion = 20
	header.CreatorVersion = header.CreatorVersion&0xff00 | 20
	header.CompressedSize, header.CompressedSize64 = uint32(candidate.Len()), uint64(candidate.Len())
	output, err := archive.CreateRaw(&header)
	if err != nil {
		return err
	}
	return writeCompressionBytes(output, candidate.Bytes(), len(buffer), ctx)
}

// writeCompressionInput 逐块读取部件并检查取消，不让压缩器接管输入或输出的生命周期
// 入参: output 压缩器, input 部件流, buffer 复用缓冲区, ctx 取消Context
// 返回: error 读取、短写、取消或压缩错误
func writeCompressionInput(output io.Writer, input io.Reader, buffer []byte, ctx context.Context) error {
	for {
		if err := checkContext(ctx); err != nil {
			return err
		}
		n, readErr := input.Read(buffer)
		if n != 0 {
			written, err := output.Write(buffer[:n])
			if err != nil {
				return err
			}
			if written != n {
				return io.ErrShortWrite
			}
		}
		if readErr != nil {
			if readErr == io.EOF {
				return nil
			}
			return readErr
		}
		if n == 0 {
			return io.ErrNoProgress
		}
	}
}

// writeCompressionBytes 分块直写内存字节切片并检查取消，免去bytes.Reader与拷贝缓冲中转
// 入参: output 目标写入器, data 待写字节切片, chunk 分块检查取消的字节步长, ctx 取消Context
// 返回: error 短写、取消或写入错误
func writeCompressionBytes(output io.Writer, data []byte, chunk int, ctx context.Context) error {
	if chunk <= 0 {
		chunk = 32 << 10
	}
	for start := 0; start < len(data); start += chunk {
		if err := checkContext(ctx); err != nil {
			return err
		}
		part := data[start:min(start+chunk, len(data))]
		written, err := output.Write(part)
		if err != nil {
			return err
		}
		if written != len(part) {
			return io.ErrShortWrite
		}
	}
	return nil
}

// writeCompressionBytesWithCRCUpdate 分块增量计算IEEE CRC32并写入压缩器，支持两段零拷贝流式写出
// 入参: crc 初始CRC32值, output 压缩写入器, data 待压缩字节, chunk 分块步长, ctx 取消Context, prevErr 前段累计压缩缓冲超限错误
// 返回: uint32 更新后的CRC32校验值, error 取消、短写或压缩错误
func writeCompressionBytesWithCRCUpdate(crc uint32, output io.Writer, data []byte, chunk int, ctx context.Context, prevErr error) (uint32, error) {
	if chunk <= 0 {
		chunk = 32 << 10
	}
	writeErr := prevErr
	for start := 0; start < len(data); start += chunk {
		if err := checkContext(ctx); err != nil {
			return 0, err
		}
		part := data[start:min(start+chunk, len(data))]
		crc = crc32.Update(crc, crc32.IEEETable, part)
		if writeErr == nil {
			written, err := output.Write(part)
			if err != nil {
				writeErr = err
				if !errors.Is(err, errCompressionBuffer) {
					return 0, err
				}
			} else if written != len(part) {
				return 0, io.ErrShortWrite
			}
		}
	}
	return crc, writeErr
}

// writeCompressionBytesWithCRC 分块单遍融合计算IEEE CRC32并同步写入压缩器，压缩提前触及缓冲上限时继续算完剩余CRC供Store回退
// 入参: output 压缩写入器, data 待压缩原始字节, chunk 分块步长, ctx 取消Context
// 返回: uint32 全量原始数据的IEEE CRC32校验值, error 取消、短写或压缩错误
func writeCompressionBytesWithCRC(output io.Writer, data []byte, chunk int, ctx context.Context) (uint32, error) {
	return writeCompressionBytesWithCRCUpdate(0, output, data, chunk, ctx, nil)
}

// interleavePieceHeader 为新分片构造名称，增长提示只保留在首片，不沿用旧尺寸和压缩标志
// 入参: part 部件状态, index 分片编号, last 是否末片
// 返回: zip.FileHeader 独立分片头
func interleavePieceHeader(part *interleavePart, index int, last bool) zip.FileHeader {
	header := part.header
	header.Name += "/[" + strconv.Itoa(index) + "]"
	if last {
		header.Name += ".last"
	}
	header.Name += ".piece"
	if index != 0 {
		header.Extra = nil
		for extra := part.header.Extra; len(extra) != 0; {
			size := int(binary.LittleEndian.Uint16(extra[2:4])) + 4
			if binary.LittleEndian.Uint16(extra) != 0xa220 {
				header.Extra = append(header.Extra, extra[:size]...)
			}
			extra = extra[size:]
		}
	}
	header.Flags &^= 0xe
	header.ReaderVersion = 20
	header.CreatorVersion = header.CreatorVersion&0xff00 | 20
	header.CompressedSize, header.UncompressedSize = 0, 0
	header.CompressedSize64, header.UncompressedSize64, header.CRC32 = 0, 0, 0
	return header
}

// acquireWriteCopyBuf 从对象池借用32KiB写入拷贝缓冲区句柄
// 返回: *[]byte 长度为32KiB的字节切片句柄
func acquireWriteCopyBuf() *[]byte {
	if pooled := writeCopyBufPool.Get(); pooled != nil {
		return pooled.(*[]byte)
	}
	buf := make([]byte, 32<<10)
	return &buf
}

// releaseWriteCopyBuf 将32KiB写入拷贝缓冲区安全归还对象池
// 入参: holder 缓冲区句柄，nil时忽略
func releaseWriteCopyBuf(holder *[]byte) {
	if holder == nil || len(*holder) != 32<<10 {
		return
	}
	writeCopyBufPool.Put(holder)
}

// acquireZIPBufioWriter 从对象池借用64KiB写缓冲并绑定至指定底层输出流
// 入参: output 底层输出流
// 返回: *bufio.Writer 绑定后的64KiB缓冲写出器
func acquireZIPBufioWriter(output io.Writer) *bufio.Writer {
	bw := zipBufioWriterPool.Get().(*bufio.Writer)
	bw.Reset(output)
	return bw
}

// releaseZIPBufioWriter 解除底层引用并将64KiB写缓冲安全归还对象池
// 入参: bw 缓冲写出器，nil时忽略
func releaseZIPBufioWriter(bw *bufio.Writer) {
	if bw == nil {
		return
	}
	bw.Reset(nil)
	zipBufioWriterPool.Put(bw)
}

// newZIPMetadataWriter 为包输出建立元数据校验入口并注册池化高速DEFLATE压缩器，不接管输出流生命周期
// 入参: output 输出流, ctx 取消Context
// 返回: *zipMetadataWriter 使用池化64KiB写缓冲、高速压缩和标准库目录生成的写出器
func newZIPMetadataWriter(output io.Writer, ctx context.Context) *zipMetadataWriter {
	bw := acquireZIPBufioWriter(output)
	zw := zip.NewWriter(bw)
	zw.RegisterCompressor(zip.Deflate, func(out io.Writer) (io.WriteCloser, error) {
		return acquireZIPFlateWriter(out), nil
	})
	return &zipMetadataWriter{Writer: zw, bw: bw, context: ctx}
}

// writeZIPStoreRawEntry 使用已知IEEE CRC32以无压缩Store方式通过CreateRaw写入ZIP条目，保持时间戳和UTF-8标志一致
// 入参: ctx 已规范化取消Context, archive 输出ZIP写入器, header 目标条目头, data 载荷字节, crc 已计算的IEEE CRC32, buffer 复制缓冲区
// 返回: error 取消或ZIP写出错误
func writeZIPStoreRawEntry(ctx context.Context, archive zipEntryWriter, header zip.FileHeader, data []byte, crc uint32, buffer []byte) error {
	header.Method = zip.Store
	header.CRC32 = crc
	header.UncompressedSize64, header.CompressedSize64 = uint64(len(data)), uint64(len(data))
	header.UncompressedSize, header.CompressedSize = 0, 0
	if header.UncompressedSize64 < uint64(^uint32(0)) {
		header.UncompressedSize, header.CompressedSize = uint32(len(data)), uint32(len(data))
	}
	header.Flags &^= 0xe
	header.ReaderVersion, header.CreatorVersion = 20, header.CreatorVersion&0xff00|20
	prepareRawZIPHeader(&header)
	writer, err := archive.CreateRaw(&header)
	if err != nil {
		return err
	}
	return writeCompressionBytes(writer, data, len(buffer), ctx)
}

// writeZIPBufferEntry 将内存载荷按指定压缩策略写入单个ZIP条目，支持Store、Deflate与无损Optimize模式，已压缩媒体直接Store存储
// 入参: ctx 已规范化取消Context, archive 输出ZIP写入器, header 目标条目头, data 未压缩载荷字节, compression 压缩策略, optimizer Optimize模式复用压缩器, candidate Optimize模式复用候选缓冲, buffer 复制缓冲区
// 返回: error 压缩、取消或ZIP写出错误
func writeZIPBufferEntry(ctx context.Context, archive zipEntryWriter, header zip.FileHeader, data []byte, compression Compression, optimizer *gfxgo.FlateWriter, candidate *compressionBuffer, buffer []byte) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	if (compression == CompressionDeflate || compression == CompressionOptimize) && isPrecompressedMediaEntry(header.Name) {
		compression = CompressionStore
	}
	if compression == CompressionStore {
		header.Method = zip.Store
	} else if compression == CompressionDeflate {
		header.Method = zip.Deflate
	}
	if compression == CompressionOptimize {
		limit := min(len(data), compressionBufferLimit)
		candidate.reset(limit)
		optimizer.Reset(candidate)
		crc, copyErr := writeCompressionBytesWithCRC(optimizer, data, len(buffer), ctx)
		closeErr := optimizer.Close()
		if err := checkContext(ctx); err != nil {
			return err
		}
		if copyErr != nil && !errors.Is(copyErr, errCompressionBuffer) {
			return copyErr
		}
		if closeErr != nil && !errors.Is(closeErr, errCompressionBuffer) {
			return closeErr
		}
		header.Method = zip.Store
		payload := data
		if copyErr == nil && closeErr == nil && candidate.Len() < len(data) {
			header.Method = zip.Deflate
			payload = candidate.Bytes()
		}
		header.CRC32 = crc
		header.UncompressedSize64 = uint64(len(data))
		header.CompressedSize64 = uint64(len(payload))
		header.UncompressedSize, header.CompressedSize = 0, 0
		if header.UncompressedSize64 < uint64(^uint32(0)) && header.CompressedSize64 < uint64(^uint32(0)) {
			header.UncompressedSize = uint32(len(data))
			header.CompressedSize = uint32(len(payload))
		}
		header.Flags &^= 0xe
		header.ReaderVersion, header.CreatorVersion = 20, header.CreatorVersion&0xff00|20
		prepareRawZIPHeader(&header)
		writer, err := archive.CreateRaw(&header)
		if err != nil {
			return err
		}
		return writeCompressionBytes(writer, payload, len(buffer), ctx)
	}
	if header.Method == zip.Store && (compression == CompressionStore || header.Modified.IsZero()) {
		crc, err := zipChunkedCRC32(ctx, data, len(buffer))
		if err != nil {
			return err
		}
		return writeZIPStoreRawEntry(ctx, archive, header, data, crc, buffer)
	}
	writer, err := archive.CreateHeader(&header)
	if err != nil {
		return err
	}
	return writeCompressionBytes(writer, data, len(buffer), ctx)
}

// writeZIPBufferEntryPrefix 将前缀与尾部两段载荷按指定压缩策略零拷贝写入单个ZIP条目
// 入参: ctx 已规范化取消Context, archive 输出ZIP写入器, header 目标条目头, prefix 前缀字节, tail 尾部字节, compression 压缩策略, optimizer Optimize模式复用压缩器, candidate Optimize模式复用候选缓冲, buffer 复制缓冲区
// 返回: error 压缩、取消或ZIP写出错误
func writeZIPBufferEntryPrefix(ctx context.Context, archive zipEntryWriter, header zip.FileHeader, prefix, tail []byte, compression Compression, optimizer *gfxgo.FlateWriter, candidate *compressionBuffer, buffer []byte) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	totalLen := len(prefix) + len(tail)
	if (compression == CompressionDeflate || compression == CompressionOptimize) && isPrecompressedMediaEntry(header.Name) {
		compression = CompressionStore
	}
	if compression == CompressionStore {
		header.Method = zip.Store
	} else if compression == CompressionDeflate {
		header.Method = zip.Deflate
	}
	if compression == CompressionOptimize {
		limit := min(totalLen, compressionBufferLimit)
		candidate.reset(limit)
		optimizer.Reset(candidate)
		crc, copyErr := writeCompressionBytesWithCRCUpdate(0, optimizer, prefix, len(buffer), ctx, nil)
		if copyErr == nil || errors.Is(copyErr, errCompressionBuffer) {
			crc, copyErr = writeCompressionBytesWithCRCUpdate(crc, optimizer, tail, len(buffer), ctx, copyErr)
		}
		closeErr := optimizer.Close()
		if err := checkContext(ctx); err != nil {
			return err
		}
		if copyErr != nil && !errors.Is(copyErr, errCompressionBuffer) {
			return copyErr
		}
		if closeErr != nil && !errors.Is(closeErr, errCompressionBuffer) {
			return closeErr
		}
		useDeflate := copyErr == nil && closeErr == nil && candidate.Len() < totalLen
		header.CRC32 = crc
		header.UncompressedSize64 = uint64(totalLen)
		if useDeflate {
			header.Method = zip.Deflate
			header.CompressedSize64 = uint64(candidate.Len())
		} else {
			header.Method = zip.Store
			header.CompressedSize64 = uint64(totalLen)
		}
		header.UncompressedSize, header.CompressedSize = 0, 0
		if header.UncompressedSize64 < uint64(^uint32(0)) && header.CompressedSize64 < uint64(^uint32(0)) {
			header.UncompressedSize = uint32(header.UncompressedSize64)
			header.CompressedSize = uint32(header.CompressedSize64)
		}
		header.Flags &^= 0xe
		header.ReaderVersion, header.CreatorVersion = 20, header.CreatorVersion&0xff00|20
		prepareRawZIPHeader(&header)
		writer, err := archive.CreateRaw(&header)
		if err != nil {
			return err
		}
		if useDeflate {
			return writeCompressionBytes(writer, candidate.Bytes(), len(buffer), ctx)
		}
		if err := writeCompressionBytes(writer, prefix, len(buffer), ctx); err != nil {
			return err
		}
		return writeCompressionBytes(writer, tail, len(buffer), ctx)
	}
	if header.Method == zip.Store && (compression == CompressionStore || header.Modified.IsZero()) {
		crc := crc32.Update(0, crc32.IEEETable, prefix)
		for start := 0; start < len(tail); start += len(buffer) {
			if err := checkContext(ctx); err != nil {
				return err
			}
			crc = crc32.Update(crc, crc32.IEEETable, tail[start:min(start+len(buffer), len(tail))])
		}
		header.Method = zip.Store
		header.CRC32 = crc
		header.UncompressedSize64, header.CompressedSize64 = uint64(totalLen), uint64(totalLen)
		header.UncompressedSize, header.CompressedSize = 0, 0
		if header.UncompressedSize64 < uint64(^uint32(0)) {
			header.UncompressedSize, header.CompressedSize = uint32(totalLen), uint32(totalLen)
		}
		header.Flags &^= 0xe
		header.ReaderVersion, header.CreatorVersion = 20, header.CreatorVersion&0xff00|20
		prepareRawZIPHeader(&header)
		writer, err := archive.CreateRaw(&header)
		if err != nil {
			return err
		}
		if err := writeCompressionBytes(writer, prefix, len(buffer), ctx); err != nil {
			return err
		}
		return writeCompressionBytes(writer, tail, len(buffer), ctx)
	}
	writer, err := archive.CreateHeader(&header)
	if err != nil {
		return err
	}
	if err := writeCompressionBytes(writer, prefix, len(buffer), ctx); err != nil {
		return err
	}
	return writeCompressionBytes(writer, tail, len(buffer), ctx)
}

// prepareRawZIPHeader 在CreateRaw前按PKWARE与Go archive/zip规则补齐DOS时间、0x5455扩展时间戳及UTF-8标志位
// 入参: header 待写出的ZIP条目头指针
func prepareRawZIPHeader(header *zip.FileHeader) {
	if !header.NonUTF8 && (zipNeedsUTF8(header.Name) || zipNeedsUTF8(header.Comment)) {
		header.Flags |= 0x800
	}
	if header.Modified.IsZero() {
		return
	}
	if header.ModifiedDate == 0 && header.ModifiedTime == 0 {
		t := header.Modified
		year := t.Year()
		if year < 1980 {
			header.ModifiedDate = uint16(1<<5 | 1)
			header.ModifiedTime = 0
		} else if year > 2107 {
			header.ModifiedDate = uint16((2107-1980)<<9 | 12<<5 | 31)
			header.ModifiedTime = uint16(23<<11 | 59<<5 | 29)
		} else {
			header.ModifiedDate = uint16((year-1980)<<9 | int(t.Month())<<5 | t.Day())
			header.ModifiedTime = uint16(t.Hour()<<11 | t.Minute()<<5 | t.Second()/2)
		}
	}
	if zipExtraHasTag(header.Extra, 0x5455) {
		return
	}
	unix := header.Modified.Unix()
	if unix < math.MinInt32 || unix > math.MaxInt32 {
		return
	}
	extra := make([]byte, len(header.Extra), len(header.Extra)+9)
	copy(extra, header.Extra)
	extra = binary.LittleEndian.AppendUint16(extra, 0x5455)
	extra = binary.LittleEndian.AppendUint16(extra, 5)
	extra = append(extra, 1)
	extra = binary.LittleEndian.AppendUint32(extra, uint32(int32(unix)))
	header.Extra = extra
}

// zipNeedsUTF8 判断字符串是否为包含非ASCII字节的合法UTF-8序列，用于设置ZIP通用标志位Bit 11
// 入参: text 待检查文件名或注释
// 返回: bool 是否需要置位UTF-8标志
func zipNeedsUTF8(text string) bool {
	if !utf8.ValidString(text) {
		return false
	}
	for i := range len(text) {
		if text[i] >= 0x80 {
			return true
		}
	}
	return false
}

// zipExtraHasTag 检查ZIP扩展字段缓冲区中是否已存在指定标识块，避免重复追加时间戳等扩展记录
// 入参: extra 原始扩展字段字节, target 目标两字节扩展块标识
// 返回: bool 是否已包含目标标识块
func zipExtraHasTag(extra []byte, target uint16) bool {
	for len(extra) >= 4 {
		tag := binary.LittleEndian.Uint16(extra[:2])
		size := int(binary.LittleEndian.Uint16(extra[2:4]))
		if 4+size > len(extra) {
			return false
		}
		if tag == target {
			return true
		}
		extra = extra[4+size:]
	}
	return false
}

// zipChunkedCRC32 分块计算内存载荷的IEEE CRC32并在块间响应取消信号
// 入参: ctx 取消Context, data 待校验字节, chunk 单块大小
// 返回: uint32 CRC32校验值, error 取消错误
func zipChunkedCRC32(ctx context.Context, data []byte, chunk int) (uint32, error) {
	checksum := crc32.NewIEEE()
	for start := 0; start < len(data); start += chunk {
		if err := checkContext(ctx); err != nil {
			return 0, err
		}
		_, _ = checksum.Write(data[start:min(start+chunk, len(data))])
	}
	return checksum.Sum32(), nil
}

// newPartNameRegistry 创建空OPC部件名称与派生路径冲突登记表
// 返回: partNameRegistry 初始化完成的登记表
func newPartNameRegistry() partNameRegistry {
	return partNameRegistry{names: make(map[string]bool), parents: make(map[string]int)}
}

// String 返回压缩方式的可读名称
// 返回: string 压缩方式名称
func (c Compression) String() string {
	switch c {
	case CompressionOriginal:
		return "original"
	case CompressionStore:
		return "store"
	case CompressionDeflate:
		return "deflate"
	case CompressionOptimize:
		return "optimize"
	default:
		return "unknown"
	}
}

// WriteTo 将已打开文档写入输出流，保留原压缩数据与部件内容，不验证签名且不关闭输出流
// 入参: output 输出流
// 返回: int64 已写字节数, error 校验、读取或写出错误
func (r *Reader) WriteTo(output io.Writer) (int64, error) {
	return r.Write(context.Background(), output, nil)
}

// Write 校验全部物理条目的解压尺寸与CRC后写出整包，默认保留原顺序与未知部件，不验证内容或签名
// 指定InterleaveBytes时重新分片并移除目录条目，按OPC规则重建ZIP64记录，不关闭输出流
// 入参: ctx 取消Context，nil采用Background, output 输出流, options 写出参数，nil采用默认值
// 返回: int64 已写字节数，失败时可能已写入部分容器, error 校验、读取、资源、取消或写出错误
func (r *Reader) Write(ctx context.Context, output io.Writer, options *WriteOptions) (int64, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return 0, err
	}
	defer r.mu.RUnlock()
	configuration := WriteOptions{Compression: CompressionOriginal, MaxBytes: r.limits.MaxPackageBytes}
	if options != nil {
		configuration.Compression = options.Compression
		configuration.InterleaveBytes, configuration.PartOrder = options.InterleaveBytes, options.PartOrder
		if options.MaxBytes != 0 {
			configuration.MaxBytes = options.MaxBytes
		}
	}
	if output == nil || configuration.MaxBytes < 1 || configuration.Compression > CompressionOptimize || configuration.InterleaveBytes < 0 || configuration.InterleaveBytes > compressionBufferLimit || configuration.InterleaveBytes == 0 && len(configuration.PartOrder) != 0 {
		return 0, fmt.Errorf("%w: package write parameters", ErrInvalid)
	}
	if err := checkContext(ctx); err != nil {
		return 0, err
	}
	if configuration.InterleaveBytes != 0 {
		return r.writeInterleaved(ctx, output, configuration)
	}
	if r.pkg.memory {
		return r.writeMemory(ctx, output, configuration)
	}
	if _, err := r.pkg.validateAllZIPLocals(ctx); err != nil {
		return 0, err
	}
	copyBufHolder := acquireWriteCopyBuf()
	defer releaseWriteCopyBuf(copyBufHolder)
	buffer := *copyBufHolder
	for i, file := range r.pkg.files {
		if _, err := writeEntryHeader(file, configuration.Compression); err != nil {
			return 0, err
		}
		if err := validateWriteEntry(r.pkg, file, r.pkg.fileRec(i), buffer, ctx); err != nil {
			return 0, err
		}
	}
	counted := packageOutput{writer: output, context: ctx, limit: configuration.MaxBytes}
	archive := newZIPMetadataWriter(&counted, ctx)
	defer archive.release()
	if err := archive.SetComment(r.pkg.comment); err != nil {
		return 0, err
	}
	var optimizer *gfxgo.FlateWriter
	var candidate compressionBuffer
	if configuration.Compression == CompressionOptimize {
		optimizer = gfxgo.AcquireFlateWriter(io.Discard, gfxgo.FlateBestCompression)
		defer gfxgo.ReleaseFlateWriter(optimizer)
	}
	for i, file := range r.pkg.files {
		if err := checkContext(ctx); err != nil {
			return counted.count, err
		}
		if file.FileInfo().IsDir() {
			continue
		}
		var err error
		recIdx := r.pkg.fileRec(i)
		if configuration.Compression == CompressionOriginal {
			err = copyWriteEntry(archive, r.pkg, file, recIdx, buffer)
		} else if configuration.Compression == CompressionOptimize {
			err = optimizeWriteEntry(archive, r.pkg, file, recIdx, buffer, ctx, optimizer, &candidate)
		} else {
			err = rewriteEntry(archive, r.pkg, file, recIdx, configuration.Compression, buffer, ctx)
		}
		if err != nil {
			return counted.count, err
		}
	}
	return counted.count, archive.Close()
}

// Write 约束一次底层输出，保留短写和原始错误，计数始终反映调用方实际接收的字节
// 入参: data 待写数据
// 返回: int 已接收字节数, error 输出、取消或预算错误
func (w *packageOutput) Write(data []byte) (int, error) {
	if err := checkContext(w.context); err != nil {
		return 0, err
	}
	if int64(len(data)) > w.limit-w.count {
		return 0, fmt.Errorf("%w: package output byte budget", ErrLimit)
	}
	n, err := w.writer.Write(data)
	if n < 0 || n > len(data) {
		return 0, fmt.Errorf("%w: output writer returned invalid byte count", ErrInvalid)
	}
	w.count += int64(n)
	if n < len(data) && err == nil {
		err = io.ErrShortWrite
	}
	return n, err
}

// Write 将候选载荷写入有界缓冲，超过预算时保持已有数据并拒绝本次写入
// 入参: data 压缩数据
// 返回: int 接收字节数, error 缓冲预算错误
func (b *compressionBuffer) Write(data []byte) (int, error) {
	if len(data) > b.limit-b.Len() {
		return 0, errCompressionBuffer
	}
	if len(data) > b.Available() {
		needed := b.Len() + len(data)
		capacity := b.limit
		if b.Cap() <= b.limit/2 {
			capacity = max(needed, b.Cap()*2)
		}
		buffer := make([]byte, b.Len(), capacity)
		copy(buffer, b.Bytes())
		b.Buffer = *bytes.NewBuffer(buffer)
	}
	return b.Buffer.Write(data)
}

// CreateHeader 检查自动时间戳所占字节，再保留标准库实际创建的头供最终检查
// 入参: header 标准库接管的条目头，调用后不得修改
// 返回: io.Writer 未压缩载荷入口, error 元数据、取消或标准库错误
func (w *zipMetadataWriter) CreateHeader(header *zip.FileHeader) (io.Writer, error) {
	if err := checkContext(w.context); err != nil {
		return nil, err
	}
	extra := len(header.Extra)
	if !header.Modified.IsZero() {
		extra += 9
	}
	if err := validateZIPMetadata(len(header.Name), extra, len(header.Comment)); err != nil {
		return nil, err
	}
	output, err := w.Writer.CreateHeader(header)
	if err != nil {
		return nil, err
	}
	if err := validateZIPMetadata(len(header.Name), len(header.Extra), len(header.Comment)); err != nil {
		return nil, err
	}
	w.headers = append(w.headers, header)
	return output, nil
}

// CreateRaw 检查已知尺寸触发的本地和中央ZIP64字段，偏移扩展在关闭后按实际头检查
// 入参: header 标准库接管的条目头，调用后不得修改
// 返回: io.Writer 原始压缩载荷入口, error 元数据、取消或标准库错误
func (w *zipMetadataWriter) CreateRaw(header *zip.FileHeader) (io.Writer, error) {
	if err := checkContext(w.context); err != nil {
		return nil, err
	}
	extra := len(header.Extra)
	if header.Flags&8 == 0 && (header.CompressedSize64 >= 1<<32-1 || header.UncompressedSize64 >= 1<<32-1) {
		extra += 20
	}
	if err := validateZIPMetadata(len(header.Name), extra, 0); err != nil {
		return nil, err
	}
	extra = len(header.Extra)
	for _, size := range [...]uint64{header.UncompressedSize64, header.CompressedSize64} {
		if size >= 1<<32-1 {
			if extra == len(header.Extra) {
				extra += 4
			}
			extra += 8
		}
	}
	if err := validateZIPMetadata(len(header.Name), extra, len(header.Comment)); err != nil {
		return nil, err
	}
	output, err := w.Writer.CreateRaw(header)
	if err != nil {
		return nil, err
	}
	w.headers = append(w.headers, header)
	return output, nil
}

// Write 将未压缩字节委托给底层高速DEFLATE压缩器
// 入参: p 待压缩字节切片
// 返回: int 已写入字节数, error 写入错误
func (w *zipFlateWriter) Write(p []byte) (int, error) {
	return w.fw.Write(p)
}

// Close 完成当前ZIP条目DEFLATE终结块并幂等归还底层FlateWriter与外壳至复用池
// 返回: error 关闭写入错误
func (w *zipFlateWriter) Close() error {
	if w.fw == nil {
		return nil
	}
	err := w.fw.Close()
	gfxgo.ReleaseFlateWriter(w.fw)
	w.fw = nil
	zipFlateWriterPool.Put(w)
	return err
}

// Flush 将ZIP容器及底层池化写缓冲中的数据立即刷新到底层输出流
// 返回: error 刷盘错误
func (w *zipMetadataWriter) Flush() error {
	if err := w.Writer.Flush(); err != nil {
		return err
	}
	if w.bw != nil {
		return w.bw.Flush()
	}
	return nil
}

// release 幂等归还ZIP写出器借用的64KiB池化写缓冲
func (w *zipMetadataWriter) release() {
	if w == nil || w.bw == nil {
		return
	}
	releaseZIPBufioWriter(w.bw)
	w.bw = nil
}

// Close 完成标准库目录写出并复核最终条目头元数据长度，越界时返回错误
// 返回: error 标准库、取消或最终元数据长度错误
func (w *zipMetadataWriter) Close() error {
	defer w.release()
	if err := checkContext(w.context); err != nil {
		return err
	}
	if err := w.Writer.Close(); err != nil {
		return err
	}
	if w.bw != nil {
		if err := w.bw.Flush(); err != nil {
			return err
		}
	}
	for _, header := range w.headers {
		if err := checkContext(w.context); err != nil {
			return err
		}
		if err := validateZIPMetadata(len(header.Name), len(header.Extra), len(header.Comment)); err != nil {
			return err
		}
	}
	return checkContext(w.context)
}

// lookup 从内到外按字符精确匹配已加入作用域的资源定义类别
// 入参: key 资源键名
// 返回: string 资源类别，未找到为空字符串
func (s *directResourceScope) lookup(key string) string {
	for cur := s; cur != nil; cur = cur.parent {
		if kind := cur.entries[key]; kind != "" {
			return kind
		}
	}
	return ""
}

// hasRemote 判断当前作用域链上是否存在远程资源字典占位作用域
// 返回: bool 是否包含远程资源字典
func (s *directResourceScope) hasRemote() bool {
	for cur := s; cur != nil; cur = cur.parent {
		if cur.remote {
			return true
		}
	}
	return false
}

// step 累计单遍直写展开工作量并检查深度、复杂度与取消信号
// 入参: depth 当前XML深度
// 返回: error 取消或复杂度错误
func (d *directPageEncoder) step(depth int) error {
	if d.hasCancel {
		if err := checkContext(d.ctx); err != nil {
			return err
		}
	}
	if depth > d.limits.MaxXMLDepth || d.work >= d.limits.MaxXMLNodes {
		return fmt.Errorf("%w: page encoding complexity", ErrLimit)
	}
	d.work++
	return nil
}

// remainingBudget 计算当前单遍直写缓冲剩余可用字节预算（计入待插入xmlns:r与待剔除共享Name字节差）
// 返回: int64 剩余可用字节数
func (d *directPageEncoder) remainingBudget() int64 {
	return d.limits.MaxPartBytes - int64(d.buf.Len()+d.pendingRootKeyNSLen-d.removedBytes)
}

// checkBudget 检查当前直写缓冲区字节长度是否超出单部件字节预算上限
// 返回: error 字节预算超限错误
func (d *directPageEncoder) checkBudget() error {
	if int64(d.buf.Len()+d.pendingRootKeyNSLen-d.removedBytes) > d.limits.MaxPartBytes {
		return fmt.Errorf("%w: page encoding byte budget", ErrLimit)
	}
	return nil
}

// finalizeDirectXML 在单遍直写收尾阶段核验仅现于字典的非法Name、原地剔除已迁移至主树的VisualBrush Name片段并补插根xmlns:r声明
// 返回: error 非法字典命名或字节预算错误
func (d *directPageEncoder) finalizeDirectXML() error {
	if d.dictOnlyNameCount > 0 {
		for _, st := range d.nameStates {
			if st.inDictOnly {
				return fmt.Errorf("%w: invalid or duplicate Name %q on %s", ErrInvalid, st.name, st.elemName)
			}
		}
	}
	if len(d.removeSpans) != 0 {
		if len(d.removeSpans) > 1 {
			slices.SortFunc(d.removeSpans, func(a, b directByteSpan) int {
				if a.start < b.start {
					return -1
				}
				if a.start > b.start {
					return 1
				}
				return 0
			})
		}
		raw := d.buf.Bytes()
		writePos := d.removeSpans[0].start
		readPos := writePos
		for _, span := range d.removeSpans {
			if span.start > readPos {
				copy(raw[writePos:], raw[readPos:span.start])
				writePos += span.start - readPos
			}
			readPos = span.end
		}
		if readPos < len(raw) {
			copy(raw[writePos:], raw[readPos:])
			writePos += len(raw) - readPos
		}
		d.buf.Truncate(writePos)
		d.removedBytes = 0
	}
	if d.pendingRootKeyNSLen > 0 {
		ins := ` xmlns:r="` + d.ns + `/resourcedictionary-key"`
		oldLen := d.buf.Len()
		d.buf.Grow(len(ins))
		d.buf.WriteString(ins)
		raw := d.buf.Bytes()
		copy(raw[d.rootNSInsertPos+len(ins):], raw[d.rootNSInsertPos:oldLen])
		copy(raw[d.rootNSInsertPos:], ins)
		d.pendingRootKeyNSLen = 0
	}
	return d.checkBudget()
}

// writeAttrGlyphString 按已通过合法性校验的字形文本属性直写，按需补齐前导{}转义并免去临时拼接分配
// 入参: name 属性名, value 已通过validateGlyphTextForWrite校验的纯文本, needsEscape 是否需要写前导{}
// 返回: error 字节预算错误
func (d *directPageEncoder) writeAttrGlyphString(name, value string, needsEscape bool) error {
	d.buf.WriteByte(' ')
	d.buf.WriteString(name)
	d.buf.WriteString(`="`)
	if needsEscape {
		d.buf.WriteString("{}")
	}
	writeXMLEscapedString(d.buf, value, true)
	d.buf.WriteByte('"')
	return d.checkBudget()
}

// writeAttrString 单遍融合校验XML文本合法性与转义写出属性值并检查字节预算，遇非法字符回滚缓冲
// 入参: name 属性名（可含xml:或r:前缀）, value 属性文本
// 返回: error 非法字符或字节预算错误
func (d *directPageEncoder) writeAttrString(name, value string) error {
	savedLen := d.buf.Len()
	d.buf.WriteByte(' ')
	d.buf.WriteString(name)
	d.buf.WriteString(`="`)
	if !writeXMLValidEscapedString(d.buf, value, true) {
		d.buf.Truncate(savedLen)
		return fmt.Errorf("%w: invalid XML text in %s", ErrInvalid, name)
	}
	d.buf.WriteByte('"')
	return d.checkBudget()
}

// writeAttrRaw 零转义直写仅含安全ASCII字符（数字、颜色、路径、标识等）的属性并检查字节预算
// 入参: name 属性名, value 保证无XML特殊字符的安全文本
// 返回: error 字节预算错误
func (d *directPageEncoder) writeAttrRaw(name, value string) error {
	d.buf.WriteByte(' ')
	d.buf.WriteString(name)
	d.buf.WriteString(`="`)
	d.buf.WriteString(value)
	d.buf.WriteByte('"')
	return d.checkBudget()
}

// writeAttrRawBytes 零转义直写安全ASCII字节切片属性并检查字节预算
// 入参: name 属性名, value 保证无XML特殊字符的安全字节切片
// 返回: error 字节预算错误
func (d *directPageEncoder) writeAttrRawBytes(name string, value []byte) error {
	d.buf.WriteByte(' ')
	d.buf.WriteString(name)
	d.buf.WriteString(`="`)
	d.buf.Write(value)
	d.buf.WriteByte('"')
	return d.checkBudget()
}

// source 返回模型的有效来源部件，缺省采用当前页面路径
// 入参: part 模型来源部件
// 返回: string 基准来源部件
func (d *directPageEncoder) source(part string) string {
	if part == "" {
		return d.part
	}
	return part
}

// relative 缓存规范化目标部件相对于当前页面的引用路径
// 入参: target 已规范化目标部件URI
// 返回: string 页面相对引用, error 路径计算错误
func (d *directPageEncoder) relative(target string) (string, error) {
	if d.relCache != nil {
		if cached, ok := d.relCache[target]; ok {
			return cached, nil
		}
	}
	rel, err := relativePart(d.part, target)
	if err != nil {
		return "", err
	}
	if d.relCache == nil {
		d.relCache = make(map[string]string, 8)
	}
	d.relCache[target] = rel
	return rel, nil
}

// referenceResolved 按来源部件解析目标规范部件URI并计算页面相对引用，同时缓存结果
// 入参: part 来源部件, uri 原始引用
// 返回: string 规范目标部件URI, string 页面相对引用, error 路径解析错误
func (d *directPageEncoder) referenceResolved(part, uri string) (string, string, error) {
	key := pageRefKey{source: d.source(part), uri: uri}
	if d.refCache != nil {
		if cached, ok := d.refCache[key]; ok {
			return cached.target, cached.rel, nil
		}
	}
	target, err := resolvePart(key.source, uri)
	if err != nil {
		return "", "", err
	}
	rel, err := d.relative(target)
	if err != nil {
		return "", "", err
	}
	if d.refCache == nil {
		d.refCache = make(map[pageRefKey]pageRefTarget, 8)
	}
	d.refCache[key] = pageRefTarget{target: target, rel: rel}
	return target, rel, nil
}

// addDep 记录页面的直接外部资源依赖并按部件、用途与字体面去重
// 入参: target 规范目标部件URI, kind 资源类别, faceIndex 字体面索引, hasFace 是否携带字体面索引
func (d *directPageEncoder) addDep(target string, kind requiredResourceKind, faceIndex uint32, hasFace bool) {
	if !d.collectMeta {
		return
	}
	key := directDepKey{part: strings.ToLower(target), kind: kind, faceIndex: faceIndex, hasFace: hasFace}
	if d.depSeen == nil {
		d.depSeen = make(map[directDepKey]bool, 8)
	}
	if d.depSeen[key] {
		return
	}
	d.depSeen[key] = true
	d.deps = append(d.deps, streamResourceRef{part: target, kind: kind, faceIndex: faceIndex, hasFace: hasFace})
}

// checkStaticResource 校验StaticResource引用的键名词法、作用域可见性与资源类型兼容性
// 入参: scope 当前资源作用域, key 资源键名, expected 期望资源类别, elemName 所属元素名, attrName 所属属性名
// 返回: error 键名非法、未定义或类型不兼容错误
func (d *directPageEncoder) checkStaticResource(scope *directResourceScope, key, expected, elemName, attrName string) error {
	if !fixedNamePattern(key) {
		return fmt.Errorf("%w: invalid %s resource key %q on %s", ErrInvalid, attrName, key, elemName)
	}
	found := scope.lookup(key)
	if found == "" {
		if scope.hasRemote() {
			return nil
		}
		return fmt.Errorf("%w: unresolved or incompatible resource %s for %s on %s", ErrInvalid, key, attrName, elemName)
	}
	if found != expected {
		return fmt.Errorf("%w: unresolved or incompatible resource %s for %s on %s", ErrInvalid, key, attrName, elemName)
	}
	return nil
}

// writeNameAttrForOwner 校验并直写元素Name属性，按单表登记归属元素并支持ASCII标识符零重复扫描快路径
// 入参: owner 所属元素指针（FixedPage或直写器传nil）, raw 原始Name值, elemName 元素名
// 返回: string 规范化名称, bool 是否实际写出（同一主树指针重复出现为false）, error 非法、重复或字节预算错误
func (d *directPageEncoder) writeNameAttrForOwner(owner Element, raw, elemName string) (string, bool, error) {
	if d.inResourceDict > 0 {
		return "", false, fmt.Errorf("%w: invalid or duplicate Name %q on %s", ErrInvalid, raw, elemName)
	}
	trimmed := raw
	fastASCII := len(raw) > 0 && raw[0] < utf8.RuneSelf && (raw[0] >= 'A' && raw[0] <= 'Z' || raw[0] >= 'a' && raw[0] <= 'z' || raw[0] == '_')
	if fastASCII {
		for i := 1; i < len(raw); i++ {
			c := raw[i]
			if !(c >= 'A' && c <= 'Z' || c >= 'a' && c <= 'z' || c >= '0' && c <= '9' || c == '_') {
				fastASCII = false
				break
			}
		}
	}
	if !fastASCII {
		if !xmlTextValid(raw) {
			return "", false, fmt.Errorf("%w: invalid XML text in Name", ErrInvalid)
		}
		trimmed = strings.Trim(raw, " \t\r\n")
		if !fixedNamePattern(trimmed) || !xmlNCName(trimmed) {
			return "", false, fmt.Errorf("%w: invalid or duplicate Name %q on %s", ErrInvalid, raw, elemName)
		}
	}
	if d.seenNames != nil {
		if prev, dup := d.seenNames[trimmed]; dup {
			if owner != nil && prev == owner {
				return trimmed, false, nil
			}
			return "", false, fmt.Errorf("%w: invalid or duplicate Name %q on %s", ErrInvalid, raw, elemName)
		}
	} else {
		d.seenNames = make(map[string]Element, 4)
	}
	d.seenNames[trimmed] = owner
	if d.collectMeta && d.inVisualBrush == 0 && d.inResourceDict == 0 {
		d.pageTargetNames = append(d.pageTargetNames, trimmed)
	}
	return trimmed, true, d.writeAttrRaw("Name", trimmed)
}

// writeNameAttr 校验并直写元素Name属性，执行唯一性、NCName与字典禁止命名约束并记录页面直属导航目标
// 入参: raw 原始Name值, elemName 元素名
// 返回: error 非法、重复或字节预算错误
func (d *directPageEncoder) writeNameAttr(raw, elemName string) error {
	_, _, err := d.writeNameAttrForOwner(nil, raw, elemName)
	return err
}

// writePage 单遍校验并直写FixedPage根元素及其资源字典和全部绘制元素
// 入参: value 页面模型
// 返回: error 模型、资源、命名、取消或预算错误
func (d *directPageEncoder) writePage(value *Page) error {
	if !finite2(value.Width, value.Height) || value.Width < 1 || value.Height < 1 || !fixedLanguageTag(value.Language) {
		return fmt.Errorf("%w: page dimensions or language", ErrInvalid)
	}
	if err := d.step(1); err != nil {
		return err
	}
	d.buf.WriteString("<FixedPage")
	if err := d.writeAttrRaw("xmlns", d.ns); err != nil {
		return err
	}
	if value.Resources != nil && value.Resources.Source == "" && len(value.Resources.Entries) != 0 {
		d.hasResourceKeys = true
		d.rootWroteKeyNS = true
		if err := d.writeAttrRaw("xmlns:r", d.ns+"/resourcedictionary-key"); err != nil {
			return err
		}
	} else {
		d.rootNSInsertPos = d.buf.Len()
	}
	d.scratch = appendNumber(d.scratch[:0], value.Width)
	if err := d.writeAttrRawBytes("Width", d.scratch); err != nil {
		return err
	}
	d.scratch = appendNumber(d.scratch[:0], value.Height)
	if err := d.writeAttrRawBytes("Height", d.scratch); err != nil {
		return err
	}
	if err := d.writeAttrString("xml:lang", value.Language); err != nil {
		return err
	}
	if value.Name != "" {
		if err := d.writeNameAttr(value.Name, "FixedPage"); err != nil {
			return err
		}
	}
	if value.HasContentBox || value.ContentBox != (Rect{}) && value.ContentBox != (Rect{Width: value.Width, Height: value.Height}) {
		b := value.ContentBox
		if !finite4(b.X, b.Y, b.Width, b.Height) || b.Width < 0 || b.Height < 0 || b.X < 0 || b.Y < 0 || b.X >= value.Width || b.Y >= value.Height || b.Width > value.Width-b.X || b.Height > value.Height-b.Y {
			return fmt.Errorf("%w: invalid page ContentBox", ErrInvalid)
		}
		d.scratch = appendRect(d.scratch[:0], b)
		if err := d.writeAttrRawBytes("ContentBox", d.scratch); err != nil {
			return err
		}
	}
	if value.HasBleedBox || value.BleedBox != (Rect{}) && value.BleedBox != (Rect{Width: value.Width, Height: value.Height}) {
		b := value.BleedBox
		if !finite4(b.X, b.Y, b.Width, b.Height) || b.Width < 0 || b.Height < 0 || b.X > 0 || b.Y > 0 || b.Width < value.Width-b.X || b.Height < value.Height-b.Y {
			return fmt.Errorf("%w: invalid page BleedBox", ErrInvalid)
		}
		d.scratch = appendRect(d.scratch[:0], b)
		if err := d.writeAttrRawBytes("BleedBox", d.scratch); err != nil {
			return err
		}
	}
	d.buf.WriteByte('>')
	if err := d.checkBudget(); err != nil {
		return err
	}
	var scope *directResourceScope
	if value.Resources != nil {
		if err := d.step(2); err != nil {
			return err
		}
		d.buf.WriteString("<FixedPage.Resources>")
		if err := d.checkBudget(); err != nil {
			return err
		}
		var err error
		scope, err = d.writeResourceDictionary(value.Resources, 3, nil)
		if err != nil {
			return err
		}
		d.buf.WriteString("</FixedPage.Resources>")
		if err := d.checkBudget(); err != nil {
			return err
		}
	}
	for _, element := range value.Elements {
		if err := d.writeElement(element, 2, scope, ""); err != nil {
			return err
		}
	}
	d.buf.WriteString("</FixedPage>")
	return d.finalizeDirectXML()
}

// writeRemoteResourceDictionary 单遍校验并直写独立远程资源字典根元素及其全部定义项
// 入参: dict 独立资源字典模型，Source必须为空
// 返回: error 模型、键名、引用、循环或预算错误
func (d *directPageEncoder) writeRemoteResourceDictionary(dict *ResourceDictionary) error {
	if _, err := d.writeResourceDictionary(dict, 1, nil); err != nil {
		return err
	}
	return d.finalizeDirectXML()
}

// writeResourceDictionary 单遍直写页面、画布或独立远程资源字典并返回新作用域
// 入参: dict 资源字典模型, depth 节点深度, parent 外层作用域
// 返回: *directResourceScope 新建字典作用域, error 键名、循环、引用或预算错误
func (d *directPageEncoder) writeResourceDictionary(dict *ResourceDictionary, depth int, parent *directResourceScope) (*directResourceScope, error) {
	if d.active != nil && d.active[dict] {
		return nil, fmt.Errorf("%w: cyclic resource dictionary", ErrInvalid)
	}
	if err := d.step(depth); err != nil {
		return nil, err
	}
	if d.active == nil {
		d.active = make(map[any]bool, 4)
	}
	d.active[dict] = true
	d.inResourceDict++
	defer func() {
		d.inResourceDict--
		delete(d.active, dict)
	}()
	d.buf.WriteString("<ResourceDictionary")
	if depth == 1 && d.inRemoteDict {
		if err := d.writeAttrRaw("xmlns", d.ns); err != nil {
			return nil, err
		}
		if len(dict.Entries) != 0 {
			d.hasResourceKeys = true
			d.rootWroteKeyNS = true
			if err := d.writeAttrRaw("xmlns:r", d.ns+"/resourcedictionary-key"); err != nil {
				return nil, err
			}
		}
	} else if dict.Source == "" && len(dict.Entries) != 0 && !d.hasResourceKeys {
		d.hasResourceKeys = true
		d.pendingRootKeyNSLen = len(` xmlns:r="`) + len(d.ns) + len(`/resourcedictionary-key"`)
		if err := d.checkBudget(); err != nil {
			return nil, err
		}
	}
	if dict.Source != "" {
		if d.inRemoteDict || len(dict.Entries) != 0 {
			return nil, fmt.Errorf("%w: resource dictionary Source conflicts with local entries or remote root", ErrInvalid)
		}
		target, rel, err := d.referenceResolved("", dict.Source)
		if err != nil {
			return nil, err
		}
		key := strings.ToLower(target)
		if d.remoteSeen == nil {
			d.remoteSeen = make(map[string]bool, 4)
		}
		if !d.remoteSeen[key] {
			if d.remoteCount >= d.limits.MaxPartCount || depth+1 > d.limits.MaxXMLDepth {
				return nil, fmt.Errorf("%w: remote dictionary count or depth", ErrLimit)
			}
			d.remoteSeen[key] = true
			d.remoteCount++
		}
		d.addDep(target, requiredDictionary, 0, false)
		if err := d.writeAttrString("Source", rel); err != nil {
			return nil, err
		}
		d.buf.WriteString("></ResourceDictionary>")
		if err := d.checkBudget(); err != nil {
			return nil, err
		}
		return &directResourceScope{parent: parent, remote: true}, nil
	}
	d.buf.WriteByte('>')
	if err := d.checkBudget(); err != nil {
		return nil, err
	}
	scope := &directResourceScope{parent: parent, entries: make(map[string]string, len(dict.Entries))}
	for _, entry := range dict.Entries {
		if !fixedNamePattern(entry.Key) || scope.entries[entry.Key] != "" {
			return nil, fmt.Errorf("%w: invalid or duplicate resource key %q", ErrInvalid, entry.Key)
		}
		var kind string
		switch typed := entry.Value.(type) {
		case *Brush:
			if typed == nil || typed.ResourceKey != "" {
				return nil, fmt.Errorf("%w: invalid brush resource definition %q", ErrInvalid, entry.Key)
			}
			if err := d.writeBrush(typed, depth+1, scope, entry.Key); err != nil {
				return nil, err
			}
			kind = "Brush"
		case *Geometry:
			if typed == nil || typed.ResourceKey != "" {
				return nil, fmt.Errorf("%w: invalid geometry resource definition %q", ErrInvalid, entry.Key)
			}
			if err := d.writeGeometry(typed, depth+1, true, scope, entry.Key); err != nil {
				return nil, err
			}
			kind = "Geometry"
		case *Matrix:
			if typed == nil || !geometryFillMatrixFinite(*typed) {
				return nil, fmt.Errorf("%w: invalid matrix resource definition %q", ErrInvalid, entry.Key)
			}
			if err := d.step(depth + 1); err != nil {
				return nil, err
			}
			d.buf.WriteString("<MatrixTransform")
			d.scratch = appendMatrix(d.scratch[:0], *typed)
			if err := d.writeAttrRawBytes("Matrix", d.scratch); err != nil {
				return nil, err
			}
			if err := d.writeAttrString("r:Key", entry.Key); err != nil {
				return nil, err
			}
			d.buf.WriteString("></MatrixTransform>")
			if err := d.checkBudget(); err != nil {
				return nil, err
			}
			kind = "Transform"
		case Matrix:
			if !geometryFillMatrixFinite(typed) {
				return nil, fmt.Errorf("%w: invalid matrix resource definition %q", ErrInvalid, entry.Key)
			}
			if err := d.step(depth + 1); err != nil {
				return nil, err
			}
			d.buf.WriteString("<MatrixTransform")
			d.scratch = appendMatrix(d.scratch[:0], typed)
			if err := d.writeAttrRawBytes("Matrix", d.scratch); err != nil {
				return nil, err
			}
			if err := d.writeAttrString("r:Key", entry.Key); err != nil {
				return nil, err
			}
			d.buf.WriteString("></MatrixTransform>")
			if err := d.checkBudget(); err != nil {
				return nil, err
			}
			kind = "Transform"
		case *Canvas:
			if typed == nil || typed.Name != "" {
				return nil, fmt.Errorf("%w: visual resource definition cannot be nil or carry Name", ErrInvalid)
			}
			d.inVisualBrush++
			err := d.writeElement(typed, depth+1, scope, entry.Key)
			d.inVisualBrush--
			if err != nil {
				return nil, err
			}
			kind = "Visual"
		case *Path:
			if typed == nil || typed.Name != "" {
				return nil, fmt.Errorf("%w: visual resource definition cannot be nil or carry Name", ErrInvalid)
			}
			d.inVisualBrush++
			err := d.writeElement(typed, depth+1, scope, entry.Key)
			d.inVisualBrush--
			if err != nil {
				return nil, err
			}
			kind = "Visual"
		case *Glyphs:
			if typed == nil || typed.Name != "" {
				return nil, fmt.Errorf("%w: visual resource definition cannot be nil or carry Name", ErrInvalid)
			}
			d.inVisualBrush++
			err := d.writeElement(typed, depth+1, scope, entry.Key)
			d.inVisualBrush--
			if err != nil {
				return nil, err
			}
			kind = "Visual"
		default:
			return nil, fmt.Errorf("%w: unsupported resource definition value for %q", ErrInvalid, entry.Key)
		}
		scope.entries[entry.Key] = kind
	}
	d.buf.WriteString("</ResourceDictionary>")
	if err := d.checkBudget(); err != nil {
		return nil, err
	}
	return scope, nil
}

// writeElement 单遍直写Canvas、Path或Glyphs元素，严格保持属性顺序、作用域规则及子元素顺序
// 入参: value 绘制元素, depth 当前深度, scope 外层资源作用域, resourceKey 字典定义r:Key，空表示非字典项
// 返回: error 模型、资源、循环、命名或预算错误
func (d *directPageEncoder) writeElement(value Element, depth int, scope *directResourceScope, resourceKey string) error {
	var name string
	var properties ElementProperties
	mayCycle := false
	switch typed := value.(type) {
	case *Canvas:
		if typed == nil {
			return fmt.Errorf("%w: nil Canvas", ErrInvalid)
		}
		name, properties, mayCycle = "Canvas", typed.ElementProperties, true
	case *Path:
		if typed == nil {
			return fmt.Errorf("%w: nil Path", ErrInvalid)
		}
		name, properties = "Path", typed.ElementProperties
		mayCycle = brushMayCycle(typed.OpacityMask) || brushMayCycle(typed.Fill) || brushMayCycle(typed.Stroke)
	case *Glyphs:
		if typed == nil {
			return fmt.Errorf("%w: nil Glyphs", ErrInvalid)
		}
		name, properties = "Glyphs", typed.ElementProperties
		mayCycle = brushMayCycle(typed.OpacityMask) || brushMayCycle(typed.Fill)
	default:
		return fmt.Errorf("%w: unknown drawing model", ErrInvalid)
	}
	if mayCycle {
		if d.active != nil && d.active[value] {
			return fmt.Errorf("%w: cyclic drawing model", ErrInvalid)
		}
		if d.active == nil {
			d.active = make(map[any]bool, 4)
		}
		d.active[value] = true
		defer delete(d.active, value)
	}
	if err := d.step(depth); err != nil {
		return err
	}
	d.buf.WriteByte('<')
	d.buf.WriteString(name)
	clipElem, clipAllowAbbrev, opacityMaskElem, err := d.writeCommonAttrs(value, name, properties, depth, scope)
	if err != nil {
		return err
	}
	switch typed := value.(type) {
	case *Canvas:
		if typed.EdgeMode != "" && typed.EdgeMode != EdgeModeAliased {
			return fmt.Errorf("%w: invalid EdgeMode %q", ErrInvalid, typed.EdgeMode)
		}
		if typed.EdgeMode != "" {
			if err := d.writeAttrRaw("RenderOptions.EdgeMode", string(typed.EdgeMode)); err != nil {
				return err
			}
		}
		if typed.AutomationName != "" {
			if err := d.writeAttrString("AutomationProperties.Name", typed.AutomationName); err != nil {
				return err
			}
		}
		if typed.AutomationHelpText != "" {
			if err := d.writeAttrString("AutomationProperties.HelpText", typed.AutomationHelpText); err != nil {
				return err
			}
		}
		if resourceKey != "" {
			if err := d.writeAttrString("r:Key", resourceKey); err != nil {
				return err
			}
		}
		d.buf.WriteByte('>')
		if err := d.checkBudget(); err != nil {
			return err
		}
		childScope := scope
		if typed.Resources != nil {
			if err := d.step(depth + 1); err != nil {
				return err
			}
			d.buf.WriteString("<Canvas.Resources>")
			if err := d.checkBudget(); err != nil {
				return err
			}
			childScope, err = d.writeResourceDictionary(typed.Resources, depth+2, scope)
			if err != nil {
				return err
			}
			d.buf.WriteString("</Canvas.Resources>")
			if err := d.checkBudget(); err != nil {
				return err
			}
		}
		if clipElem {
			if err := d.writeGeometryPropElement("Canvas.Clip", properties.Clip, depth+1, clipAllowAbbrev, childScope); err != nil {
				return err
			}
		}
		if opacityMaskElem {
			if err := d.writeBrushPropElement("Canvas.OpacityMask", properties.OpacityMask, depth+1, childScope); err != nil {
				return err
			}
		}
		for _, child := range typed.Elements {
			if err := d.writeElement(child, depth+1, childScope, ""); err != nil {
				return err
			}
		}
		d.buf.WriteString("</Canvas>")
	case *Path:
		fillElem, strokeElem, dataElem, dataAllowAbbrev, err := d.writePathAttrs(typed, depth, scope)
		if err != nil {
			return err
		}
		if resourceKey != "" {
			if err := d.writeAttrString("r:Key", resourceKey); err != nil {
				return err
			}
		}
		d.buf.WriteByte('>')
		if err := d.checkBudget(); err != nil {
			return err
		}
		if clipElem {
			if err := d.writeGeometryPropElement("Path.Clip", properties.Clip, depth+1, clipAllowAbbrev, scope); err != nil {
				return err
			}
		}
		if opacityMaskElem {
			if err := d.writeBrushPropElement("Path.OpacityMask", properties.OpacityMask, depth+1, scope); err != nil {
				return err
			}
		}
		if fillElem {
			if err := d.writeBrushPropElement("Path.Fill", typed.Fill, depth+1, scope); err != nil {
				return err
			}
		}
		if strokeElem {
			if err := d.writeBrushPropElement("Path.Stroke", typed.Stroke, depth+1, scope); err != nil {
				return err
			}
		}
		if dataElem {
			if err := d.writeGeometryPropElement("Path.Data", typed.Data, depth+1, dataAllowAbbrev, scope); err != nil {
				return err
			}
		}
		d.buf.WriteString("</Path>")
	case *Glyphs:
		fillElem, err := d.writeGlyphsAttrs(typed, depth, scope)
		if err != nil {
			return err
		}
		if resourceKey != "" {
			if err := d.writeAttrString("r:Key", resourceKey); err != nil {
				return err
			}
		}
		d.buf.WriteByte('>')
		if err := d.checkBudget(); err != nil {
			return err
		}
		if clipElem {
			if err := d.writeGeometryPropElement("Glyphs.Clip", properties.Clip, depth+1, clipAllowAbbrev, scope); err != nil {
				return err
			}
		}
		if opacityMaskElem {
			if err := d.writeBrushPropElement("Glyphs.OpacityMask", properties.OpacityMask, depth+1, scope); err != nil {
				return err
			}
		}
		if fillElem {
			if err := d.writeBrushPropElement("Glyphs.Fill", typed.Fill, depth+1, scope); err != nil {
				return err
			}
		}
		d.buf.WriteString("</Glyphs>")
	}
	return d.checkBudget()
}

// writeCommonAttrs 直写绘制元素的共同属性并返回需延迟为属性元素的Clip与OpacityMask状态
// 入参: owner 当前元素指针, elemName 元素名, value 共同属性, depth 元素深度, scope 当前资源作用域
// 返回: bool Clip是否需属性元素, bool Clip属性元素是否允许缩写检查, bool OpacityMask是否需属性元素, error 校验或预算错误
func (d *directPageEncoder) writeCommonAttrs(owner Element, elemName string, value ElementProperties, depth int, scope *directResourceScope) (bool, bool, bool, error) {
	if !finite1(value.Opacity) || value.Opacity < 0 || value.Opacity > 1 {
		return false, false, false, fmt.Errorf("%w: element opacity", ErrInvalid)
	}
	if value.Opacity != 1 {
		d.scratch = appendNumber(d.scratch[:0], value.Opacity)
		if err := d.writeAttrRawBytes("Opacity", d.scratch); err != nil {
			return false, false, false, err
		}
	}
	if value.Name != "" {
		if d.inRemoteDict {
			return false, false, false, fmt.Errorf("%w: invalid or duplicate Name %q on %s", ErrInvalid, value.Name, elemName)
		}
		if d.inResourceDict > 0 {
			trimmed := strings.Trim(value.Name, " \t\r\n")
			if d.seenNames != nil {
				if prev, dup := d.seenNames[trimmed]; dup && prev == owner {
					goto nameDone
				}
			}
			if _, seen := d.nameStates[owner]; !seen {
				if d.nameStates == nil {
					d.nameStates = make(map[Element]directNamedElemState, 4)
				}
				d.nameStates[owner] = directNamedElemState{name: value.Name, elemName: elemName, inDictOnly: true}
				d.dictOnlyNameCount++
			}
		} else if d.inVisualBrush > 0 {
			if d.dictOnlyNameCount > 0 || d.vbNamedCount > 0 {
				if _, seen := d.nameStates[owner]; seen {
					goto nameDone
				}
			}
			start := d.buf.Len()
			trimmed, wrote, err := d.writeNameAttrForOwner(owner, value.Name, elemName)
			if err != nil {
				return false, false, false, err
			}
			if wrote {
				end := d.buf.Len()
				if d.nameStates == nil {
					d.nameStates = make(map[Element]directNamedElemState, 4)
				}
				d.nameStates[owner] = directNamedElemState{name: trimmed, elemName: elemName, emitted: true, vbAttrStart: start, vbAttrEnd: end}
				d.vbNamedCount++
			}
		} else {
			if d.dictOnlyNameCount > 0 || d.vbNamedCount > 0 {
				if st, seen := d.nameStates[owner]; seen {
					delete(d.nameStates, owner)
					if st.inDictOnly {
						d.dictOnlyNameCount--
					} else {
						d.vbNamedCount--
						d.removeSpans = append(d.removeSpans, directByteSpan{start: st.vbAttrStart, end: st.vbAttrEnd})
						d.removedBytes += st.vbAttrEnd - st.vbAttrStart
						if d.collectMeta {
							d.pageTargetNames = append(d.pageTargetNames, st.name)
						}
						if err := d.writeAttrRaw("Name", st.name); err != nil {
							return false, false, false, err
						}
						goto nameDone
					}
				}
			}
			if _, _, err := d.writeNameAttrForOwner(owner, value.Name, elemName); err != nil {
				return false, false, false, err
			}
		}
	nameDone:
	}
	if value.Language != nil {
		if *value.Language != "" && !fixedLanguageTag(*value.Language) {
			return false, false, false, fmt.Errorf("%w: invalid xml:lang on %s", ErrInvalid, elemName)
		}
		if err := d.writeAttrString("xml:lang", *value.Language); err != nil {
			return false, false, false, err
		}
	}
	if value.NavigateURI != nil {
		rawNav := *value.NavigateURI
		if strings.HasPrefix(strings.TrimLeft(rawNav, " \t\r\n"), "{StaticResource") {
			return false, false, false, fmt.Errorf("%w: resource reference on FixedPage.NavigateUri", ErrInvalid)
		}
		normalized := structureURI(rawNav)
		if normalized != "" {
			if _, _, _, err := parseInternalURI(normalized); err != nil {
				return false, false, false, fmt.Errorf("%w: invalid FixedPage.NavigateUri: %w", ErrInvalid, err)
			}
		}
		if err := d.writeAttrString("FixedPage.NavigateUri", rawNav); err != nil {
			return false, false, false, err
		}
		if d.collectMeta {
			d.pageNavs = append(d.pageNavs, rawNav)
		}
	}
	if value.RenderTransform != nil && value.RenderTransformResource != "" {
		return false, false, false, fmt.Errorf("%w: conflicting element transform and transform resource", ErrInvalid)
	}
	if value.RenderTransformResource != "" {
		if err := d.checkStaticResource(scope, value.RenderTransformResource, "Transform", elemName, "RenderTransform"); err != nil {
			return false, false, false, err
		}
		if err := d.writeStaticResourceAttr("RenderTransform", value.RenderTransformResource); err != nil {
			return false, false, false, err
		}
	} else if value.RenderTransform != nil {
		if !geometryFillMatrixFinite(*value.RenderTransform) {
			return false, false, false, fmt.Errorf("%w: element matrix", ErrInvalid)
		}
		d.scratch = appendMatrix(d.scratch[:0], *value.RenderTransform)
		if err := d.writeAttrRawBytes("RenderTransform", d.scratch); err != nil {
			return false, false, false, err
		}
	}
	clipElem, clipAllowAbbrev, err := d.writeGeometryAttr("Clip", elemName, value.Clip, depth, scope)
	if err != nil {
		return false, false, false, err
	}
	opacityMaskElem, err := d.writeBrushAttr("OpacityMask", elemName, value.OpacityMask, scope)
	if err != nil {
		return false, false, false, err
	}
	return clipElem, clipAllowAbbrev, opacityMaskElem, nil
}

// writeStaticResourceAttr 零分配直写StaticResource标记扩展属性
// 入参: attrName 属性名, key 已校验的资源键名
// 返回: error 字节预算错误
func (d *directPageEncoder) writeStaticResourceAttr(attrName, key string) error {
	d.buf.WriteByte(' ')
	d.buf.WriteString(attrName)
	d.buf.WriteString(`="{StaticResource `)
	writeXMLEscapedString(d.buf, key, true)
	d.buf.WriteString(`}"`)
	return d.checkBudget()
}

// writeGeometryAttr 按StaticResource或紧凑缩写尝试以属性形式写出几何，不可简写时指示改用属性元素
// 入参: attrName 属性名, elemName 所属元素名, value 几何模型, depth 元素深度, scope 资源作用域
// 返回: bool 是否需作为属性元素写出, bool 属性元素阶段是否仍需检测缩写, error 几何或预算错误
func (d *directPageEncoder) writeGeometryAttr(attrName, elemName string, value *Geometry, depth int, scope *directResourceScope) (bool, bool, error) {
	if value == nil {
		return false, false, nil
	}
	if value.ResourceKey != "" {
		if err := d.checkStaticResource(scope, value.ResourceKey, "Geometry", elemName, attrName); err != nil {
			return false, false, err
		}
		return false, false, d.writeStaticResourceAttr(attrName, value.ResourceKey)
	}
	if value.FillRule > GeometryNonZero {
		return false, false, fmt.Errorf("%w: geometry model", ErrInvalid)
	}
	allowAbbreviated := true
	if value.Transform == nil && value.TransformResource == "" && len(value.Figures) != 0 {
		abbreviated, err := d.geometryCanAbbreviate(value.Figures, depth)
		if err != nil {
			return false, false, err
		}
		if abbreviated {
			d.scratch = d.scratch[:0]
			if value.FillRule == GeometryNonZero {
				d.scratch = append(d.scratch, "F1 "...)
			}
			maxLen := d.remainingBudget()
			d.scratch, err = appendGeometryFigures(d.scratch, value.Figures, d.ctx, d.hasCancel, &d.work, d.limits.MaxXMLNodes, depth, d.limits.MaxXMLDepth, maxLen)
			if err != nil {
				return false, false, err
			}
			return false, false, d.writeAttrRawBytes(attrName, d.scratch)
		}
		allowAbbreviated = false
	}
	return true, allowAbbreviated, nil
}

// writeBrushAttr 按StaticResource或实色简写尝试以属性形式写出画刷，复杂画刷指示改用属性元素
// 入参: attrName 属性名, elemName 所属元素名, value 画刷模型, scope 资源作用域
// 返回: bool 是否需作为属性元素写出, error 画刷、颜色或预算错误
func (d *directPageEncoder) writeBrushAttr(attrName, elemName string, value *Brush, scope *directResourceScope) (bool, error) {
	if value == nil {
		return false, nil
	}
	if value.ResourceKey != "" {
		if err := d.checkStaticResource(scope, value.ResourceKey, "Brush", elemName, attrName); err != nil {
			return false, err
		}
		return false, d.writeStaticResourceAttr(attrName, value.ResourceKey)
	}
	if attrName != "OpacityMask" && value.Kind == BrushSolidColor && value.Opacity == 1 && value.Transform == nil && value.TransformResource == "" {
		if value.Color.Space == ColorSRGB || value.Color.Space == ColorScRGB || value.Color.Space == ColorContext && d.compact {
			var err error
			d.scratch, err = d.appendColor(d.scratch[:0], value.Color, value.Part)
			if err != nil {
				return false, err
			}
			d.buf.WriteByte(' ')
			d.buf.WriteString(attrName)
			d.buf.WriteString(`="`)
			writeXMLEscapedBytes(d.buf, d.scratch, true)
			d.buf.WriteByte('"')
			return false, d.checkBudget()
		}
	}
	return true, nil
}

// writeGeometryPropElement 直写包装PathGeometry的属性元素
// 入参: propTag 属性元素名, value 几何模型, propDepth 属性元素深度, allowAbbreviated 是否允许缩写Figures, scope 资源作用域
// 返回: error 几何、引用或预算错误
func (d *directPageEncoder) writeGeometryPropElement(propTag string, value *Geometry, propDepth int, allowAbbreviated bool, scope *directResourceScope) error {
	if err := d.step(propDepth); err != nil {
		return err
	}
	d.buf.WriteByte('<')
	d.buf.WriteString(propTag)
	d.buf.WriteByte('>')
	if err := d.checkBudget(); err != nil {
		return err
	}
	if err := d.writeGeometry(value, propDepth+1, allowAbbreviated, scope, ""); err != nil {
		return err
	}
	d.buf.WriteString("</")
	d.buf.WriteString(propTag)
	d.buf.WriteByte('>')
	return d.checkBudget()
}

// writeBrushPropElement 直写包装画刷的属性元素
// 入参: propTag 属性元素名, value 画刷模型, propDepth 属性元素深度, scope 资源作用域
// 返回: error 画刷、引用或预算错误
func (d *directPageEncoder) writeBrushPropElement(propTag string, value *Brush, propDepth int, scope *directResourceScope) error {
	if err := d.step(propDepth); err != nil {
		return err
	}
	d.buf.WriteByte('<')
	d.buf.WriteString(propTag)
	d.buf.WriteByte('>')
	if err := d.checkBudget(); err != nil {
		return err
	}
	if err := d.writeBrush(value, propDepth+1, scope, ""); err != nil {
		return err
	}
	d.buf.WriteString("</")
	d.buf.WriteString(propTag)
	d.buf.WriteByte('>')
	return d.checkBudget()
}

// writePathAttrs 校验并直写Path特有属性，返回需延后写出的Fill、Stroke与Data属性元素状态
// 入参: value 路径模型, depth 路径深度, scope 资源作用域
// 返回: bool Fill属性元素, bool Stroke属性元素, bool Data属性元素, bool Data是否允许缩写, error 校验或预算错误
func (d *directPageEncoder) writePathAttrs(value *Path, depth int, scope *directResourceScope) (bool, bool, bool, bool, error) {
	if !finite1(value.StrokeThickness) || value.StrokeThickness < 0 {
		return false, false, false, false, fmt.Errorf("%w: invalid StrokeThickness", ErrInvalid)
	}
	if value.Stroke != nil && value.StrokeThickness != 1 || value.Stroke == nil && value.StrokeThickness != 0 && value.StrokeThickness != 1 {
		d.scratch = appendNumber(d.scratch[:0], value.StrokeThickness)
		if err := d.writeAttrRawBytes("StrokeThickness", d.scratch); err != nil {
			return false, false, false, false, err
		}
	}
	if value.StrokeMiterLimit != 0 {
		if !finite1(value.StrokeMiterLimit) || value.StrokeMiterLimit < 1 {
			return false, false, false, false, fmt.Errorf("%w: invalid StrokeMiterLimit", ErrInvalid)
		}
		if value.StrokeMiterLimit != 10 {
			d.scratch = appendNumber(d.scratch[:0], value.StrokeMiterLimit)
			if err := d.writeAttrRawBytes("StrokeMiterLimit", d.scratch); err != nil {
				return false, false, false, false, err
			}
		}
	}
	if !finite1(value.StrokeDashOffset) {
		return false, false, false, false, fmt.Errorf("%w: invalid StrokeDashOffset", ErrInvalid)
	}
	if value.StrokeDashOffset != 0 {
		d.scratch = appendNumber(d.scratch[:0], value.StrokeDashOffset)
		if err := d.writeAttrRawBytes("StrokeDashOffset", d.scratch); err != nil {
			return false, false, false, false, err
		}
	}
	if value.StrokeDashCap != "" && !strokeOutlineCapValid(value.StrokeDashCap) {
		return false, false, false, false, fmt.Errorf("%w: invalid StrokeDashCap %q", ErrInvalid, value.StrokeDashCap)
	}
	if value.StrokeStartLineCap != "" && !strokeOutlineCapValid(value.StrokeStartLineCap) {
		return false, false, false, false, fmt.Errorf("%w: invalid StrokeStartLineCap %q", ErrInvalid, value.StrokeStartLineCap)
	}
	if value.StrokeEndLineCap != "" && !strokeOutlineCapValid(value.StrokeEndLineCap) {
		return false, false, false, false, fmt.Errorf("%w: invalid StrokeEndLineCap %q", ErrInvalid, value.StrokeEndLineCap)
	}
	if value.StrokeLineJoin != "" && value.StrokeLineJoin != LineJoinMiter && value.StrokeLineJoin != LineJoinBevel && value.StrokeLineJoin != LineJoinRound {
		return false, false, false, false, fmt.Errorf("%w: invalid StrokeLineJoin %q", ErrInvalid, value.StrokeLineJoin)
	}
	if value.StrokeDashCap != "" && value.StrokeDashCap != LineCapFlat {
		if err := d.writeAttrRaw("StrokeDashCap", string(value.StrokeDashCap)); err != nil {
			return false, false, false, false, err
		}
	}
	if value.StrokeStartLineCap != "" && value.StrokeStartLineCap != LineCapFlat {
		if err := d.writeAttrRaw("StrokeStartLineCap", string(value.StrokeStartLineCap)); err != nil {
			return false, false, false, false, err
		}
	}
	if value.StrokeEndLineCap != "" && value.StrokeEndLineCap != LineCapFlat {
		if err := d.writeAttrRaw("StrokeEndLineCap", string(value.StrokeEndLineCap)); err != nil {
			return false, false, false, false, err
		}
	}
	if value.StrokeLineJoin != "" && value.StrokeLineJoin != LineJoinMiter {
		if err := d.writeAttrRaw("StrokeLineJoin", string(value.StrokeLineJoin)); err != nil {
			return false, false, false, false, err
		}
	}
	if value.AutomationName != "" {
		if err := d.writeAttrString("AutomationProperties.Name", value.AutomationName); err != nil {
			return false, false, false, false, err
		}
	}
	if value.AutomationHelpText != "" {
		if err := d.writeAttrString("AutomationProperties.HelpText", value.AutomationHelpText); err != nil {
			return false, false, false, false, err
		}
	}
	if value.SnapsToDevicePixels != nil {
		val := "false"
		if *value.SnapsToDevicePixels {
			val = "true"
		}
		if err := d.writeAttrRaw("SnapsToDevicePixels", val); err != nil {
			return false, false, false, false, err
		}
	}
	if len(value.StrokeDashArray) != 0 {
		if len(value.StrokeDashArray) < 2 || len(value.StrokeDashArray)%2 != 0 {
			return false, false, false, false, fmt.Errorf("%w: StrokeDashArray requires a nonempty even number of values", ErrInvalid)
		}
		if len(value.StrokeDashArray) > d.limits.MaxXMLNodes-d.work {
			return false, false, false, false, fmt.Errorf("%w: dash encoding complexity", ErrLimit)
		}
		d.scratch = d.scratch[:0]
		for i, item := range value.StrokeDashArray {
			if err := d.step(depth); err != nil {
				return false, false, false, false, err
			}
			if !finite1(item) || item < 0 {
				return false, false, false, false, fmt.Errorf("%w: invalid dash length", ErrInvalid)
			}
			if i != 0 {
				d.scratch = append(d.scratch, ' ')
			}
			d.scratch = appendNumber(d.scratch, item)
			if int64(len(d.scratch)) > d.limits.MaxPartBytes-int64(d.buf.Len()) {
				return false, false, false, false, fmt.Errorf("%w: page encoding byte budget", ErrLimit)
			}
		}
		if err := d.writeAttrRawBytes("StrokeDashArray", d.scratch); err != nil {
			return false, false, false, false, err
		}
	}
	fillElem, err := d.writeBrushAttr("Fill", "Path", value.Fill, scope)
	if err != nil {
		return false, false, false, false, err
	}
	strokeElem, err := d.writeBrushAttr("Stroke", "Path", value.Stroke, scope)
	if err != nil {
		return false, false, false, false, err
	}
	dataElem, dataAllowAbbrev, err := d.writeGeometryAttr("Data", "Path", value.Data, depth, scope)
	if err != nil {
		return false, false, false, false, err
	}
	return fillElem, strokeElem, dataElem, dataAllowAbbrev, nil
}

// writeGlyphsAttrs 校验并直写Glyphs特有属性，同步记录字体依赖与延迟字体字形使用集合
// 入参: value 字形模型, depth 节点深度, scope 资源作用域
// 返回: bool Fill是否需作为属性元素写出, error 校验或预算错误
func (d *directPageEncoder) writeGlyphsAttrs(value *Glyphs, depth int, scope *directResourceScope) (bool, error) {
	if !finite3(value.FontRenderingEmSize, value.Origin.X, value.Origin.Y) || value.FontRenderingEmSize < 0 {
		return false, fmt.Errorf("%w: invalid glyphs font size or origin", ErrInvalid)
	}
	if value.BidiLevel < 0 || value.BidiLevel > 61 || value.IsSideways && value.BidiLevel%2 != 0 {
		return false, fmt.Errorf("%w: invalid glyphs BidiLevel or IsSideways", ErrInvalid)
	}
	switch value.StyleSimulations {
	case "", StyleSimulationNone, StyleSimulationItalic, StyleSimulationBold, StyleSimulationBoldItalic:
	default:
		return false, fmt.Errorf("%w: invalid StyleSimulations %q", ErrInvalid, value.StyleSimulations)
	}
	var targetPart, relFont string
	index, present := value.CollectionIndex, value.HasCollectionIndex
	var err error
	if value.FontPart != "" {
		targetPart, err = opcPartName(value.FontPart)
		if err == nil {
			relFont, err = d.relative(targetPart)
		}
	} else {
		var uri string
		var uriIndex uint32
		var uriPresent bool
		uri, uriIndex, uriPresent, err = ParseFontURI(value.FontURI)
		if !present {
			index, present = uriIndex, uriPresent
		}
		if err == nil {
			targetPart, relFont, err = d.referenceResolved(value.Part, uri)
		}
	}
	if err != nil {
		return false, err
	}
	if !value.HasCollectionIndex && value.CollectionIndex != 0 {
		return false, fmt.Errorf("%w: collection index needs an explicit presence flag", ErrInvalid)
	}
	d.addDep(targetPart, requiredFont, index, true)
	unicodeNeedsEscape, err := validateGlyphTextForWrite(value.Text, d.format)
	if err != nil {
		return false, fmt.Errorf("UnicodeString: %w", err)
	}
	deviceFontNeedsEscape, err := validateGlyphTextForWrite(value.DeviceFontName, d.format)
	if err != nil {
		return false, fmt.Errorf("DeviceFontName: %w", err)
	}
	if value.CaretStops != "" {
		if _, _, err := validateCaretStopsCount(value.CaretStops, value.Text); err != nil {
			return false, err
		}
	}
	if len(value.Indices) == 0 {
		if value.Text == "" {
			return false, fmt.Errorf("%w: neither UnicodeString nor glyph indices are present", ErrInvalid)
		}
		if err := validateUnmappedBMPText(value.Text); err != nil {
			return false, err
		}
	}
	if present {
		if !xmlTextValid(relFont) {
			return false, fmt.Errorf("%w: invalid XML text in FontUri", ErrInvalid)
		}
		d.scratch = append(d.scratch[:0], relFont...)
		d.scratch = append(d.scratch, '#')
		d.scratch = strconv.AppendUint(d.scratch, uint64(index), 10)
		d.buf.WriteString(` FontUri="`)
		writeXMLEscapedBytes(d.buf, d.scratch, true)
		d.buf.WriteByte('"')
		if err := d.checkBudget(); err != nil {
			return false, err
		}
	} else if err := d.writeAttrString("FontUri", relFont); err != nil {
		return false, err
	}
	d.scratch = appendNumber(d.scratch[:0], value.FontRenderingEmSize)
	if err := d.writeAttrRawBytes("FontRenderingEmSize", d.scratch); err != nil {
		return false, err
	}
	d.scratch = appendNumber(d.scratch[:0], value.Origin.X)
	if err := d.writeAttrRawBytes("OriginX", d.scratch); err != nil {
		return false, err
	}
	d.scratch = appendNumber(d.scratch[:0], value.Origin.Y)
	if err := d.writeAttrRawBytes("OriginY", d.scratch); err != nil {
		return false, err
	}
	if value.CaretStops != "" {
		if err := d.writeAttrString("CaretStops", value.CaretStops); err != nil {
			return false, err
		}
	}
	if value.BidiLevel != 0 {
		d.scratch = strconv.AppendInt(d.scratch[:0], int64(value.BidiLevel), 10)
		if err := d.writeAttrRawBytes("BidiLevel", d.scratch); err != nil {
			return false, err
		}
	}
	if value.IsSideways {
		if err := d.writeAttrRaw("IsSideways", "true"); err != nil {
			return false, err
		}
	}
	if value.StyleSimulations != "" && value.StyleSimulations != StyleSimulationNone {
		if err := d.writeAttrRaw("StyleSimulations", string(value.StyleSimulations)); err != nil {
			return false, err
		}
	}
	if value.Text != "" {
		if err := d.writeAttrGlyphString("UnicodeString", value.Text, unicodeNeedsEscape); err != nil {
			return false, err
		}
	}
	if value.DeviceFontName != "" {
		if err := d.writeAttrGlyphString("DeviceFontName", value.DeviceFontName, deviceFontNeedsEscape); err != nil {
			return false, err
		}
	}
	var usedIndices []GlyphCluster
	if len(value.Indices) != 0 {
		maxLen := d.remainingBudget()
		var hasNonSemicolon bool
		d.scratch, hasNonSemicolon, err = appendValidatedGlyphIndices(d.scratch[:0], value.Indices, value.Text, d.ctx, d.hasCancel, &d.work, d.limits.MaxXMLNodes, depth, d.limits.MaxXMLDepth, maxLen)
		if err != nil {
			return false, err
		}
		if !hasNonSemicolon {
			if value.Text == "" {
				return false, fmt.Errorf("%w: glyphs requires UnicodeString or non-empty Indices", ErrInvalid)
			}
		} else {
			if err := d.writeAttrRawBytes("Indices", d.scratch); err != nil {
				return false, err
			}
			usedIndices = value.Indices
		}
	}
	if d.collectMeta {
		d.glyphUsages = append(d.glyphUsages, encodedGlyphUsage{
			fontPart:  targetPart,
			faceIndex: index,
			text:      value.Text,
			indices:   usedIndices,
		})
	}
	return d.writeBrushAttr("Fill", "Glyphs", value.Fill, scope)
}

// writeBrush 单遍直写五类画刷元素并收集图像、ICC配置及视觉引用依赖
// 入参: value 画刷模型, depth 节点深度, scope 资源作用域, resourceKey 字典定义r:Key
// 返回: error 属性、资源、循环或预算错误
func (d *directPageEncoder) writeBrush(value *Brush, depth int, scope *directResourceScope, resourceKey string) error {
	if value == nil || value.Kind < BrushSolidColor || value.Kind > BrushVisual || !finite1(value.Opacity) || value.Opacity < 0 || value.Opacity > 1 {
		return fmt.Errorf("%w: brush model", ErrInvalid)
	}
	mayCycle := brushMayCycle(value)
	if mayCycle {
		if d.active != nil && d.active[value] {
			return fmt.Errorf("%w: cyclic brush model", ErrInvalid)
		}
		if d.active == nil {
			d.active = make(map[any]bool, 4)
		}
		d.active[value] = true
		defer delete(d.active, value)
	}
	if err := d.step(depth); err != nil {
		return err
	}
	var name string
	switch value.Kind {
	case BrushSolidColor:
		name = "SolidColorBrush"
	case BrushLinearGradient:
		name = "LinearGradientBrush"
	case BrushRadialGradient:
		name = "RadialGradientBrush"
	case BrushImage:
		name = "ImageBrush"
	case BrushVisual:
		name = "VisualBrush"
	}
	d.buf.WriteByte('<')
	d.buf.WriteString(name)
	if value.Opacity != 1 {
		d.scratch = appendNumber(d.scratch[:0], value.Opacity)
		if err := d.writeAttrRawBytes("Opacity", d.scratch); err != nil {
			return err
		}
	}
	if value.Transform != nil && value.TransformResource != "" {
		return fmt.Errorf("%w: conflicting brush transform and transform resource", ErrInvalid)
	}
	if value.TransformResource != "" {
		if value.Kind == BrushSolidColor {
			return fmt.Errorf("%w: brush transform resource", ErrInvalid)
		}
		if err := d.checkStaticResource(scope, value.TransformResource, "Transform", name, "Transform"); err != nil {
			return err
		}
		if err := d.writeStaticResourceAttr("Transform", value.TransformResource); err != nil {
			return err
		}
	} else if value.Transform != nil {
		if value.Kind == BrushSolidColor || !geometryFillMatrixFinite(*value.Transform) {
			return fmt.Errorf("%w: brush matrix", ErrInvalid)
		}
		d.scratch = appendMatrix(d.scratch[:0], *value.Transform)
		if err := d.writeAttrRawBytes("Transform", d.scratch); err != nil {
			return err
		}
	}
	if value.Kind == BrushSolidColor {
		var err error
		d.scratch, err = d.appendColor(d.scratch[:0], value.Color, value.Part)
		if err != nil {
			return err
		}
		d.buf.WriteString(` Color="`)
		writeXMLEscapedBytes(d.buf, d.scratch, true)
		d.buf.WriteByte('"')
		if resourceKey != "" {
			if err := d.writeAttrString("r:Key", resourceKey); err != nil {
				return err
			}
		}
		d.buf.WriteString("></SolidColorBrush>")
		return d.checkBudget()
	}
	if value.Kind == BrushLinearGradient || value.Kind == BrushRadialGradient {
		return d.writeGradientTail(name, value, depth, resourceKey)
	}
	if value.TileMode > TileFlipXY {
		return fmt.Errorf("%w: tile brush mode", ErrInvalid)
	}
	if !finite4(value.Viewbox.X, value.Viewbox.Y, value.Viewbox.Width, value.Viewbox.Height) || value.Viewbox.Width < 0 || value.Viewbox.Height < 0 {
		return fmt.Errorf("%w: invalid brush Viewbox", ErrInvalid)
	}
	d.scratch = appendRect(d.scratch[:0], value.Viewbox)
	if err := d.writeAttrRawBytes("Viewbox", d.scratch); err != nil {
		return err
	}
	if !finite4(value.Viewport.X, value.Viewport.Y, value.Viewport.Width, value.Viewport.Height) || value.Viewport.Width < 0 || value.Viewport.Height < 0 {
		return fmt.Errorf("%w: invalid brush Viewport", ErrInvalid)
	}
	d.scratch = appendRect(d.scratch[:0], value.Viewport)
	if err := d.writeAttrRawBytes("Viewport", d.scratch); err != nil {
		return err
	}
	if err := d.writeAttrRaw("ViewboxUnits", "Absolute"); err != nil {
		return err
	}
	if err := d.writeAttrRaw("ViewportUnits", "Absolute"); err != nil {
		return err
	}
	if value.TileMode != TileNone {
		tileNames := [5]string{"None", "Tile", "FlipX", "FlipY", "FlipXY"}
		if err := d.writeAttrRaw("TileMode", tileNames[value.TileMode]); err != nil {
			return err
		}
	}
	if value.Kind == BrushImage {
		imgTarget, imgRel, err := d.referenceResolved(value.Part, value.ImageSource)
		if err != nil {
			return err
		}
		d.addDep(imgTarget, requiredImage, 0, false)
		if value.ImageProfileURI != "" {
			profTarget, profRel, err := d.referenceResolved(value.Part, value.ImageProfileURI)
			if err != nil {
				return err
			}
			if !xmlTextValid(imgRel) || !xmlTextValid(profRel) {
				return fmt.Errorf("%w: invalid XML text in ImageSource", ErrInvalid)
			}
			d.addDep(profTarget, requiredProfile, 0, false)
			d.scratch = append(d.scratch[:0], "{ColorConvertedBitmap "...)
			d.scratch = append(d.scratch, imgRel...)
			d.scratch = append(d.scratch, ' ')
			d.scratch = append(d.scratch, profRel...)
			d.scratch = append(d.scratch, '}')
			d.buf.WriteString(` ImageSource="`)
			writeXMLEscapedBytes(d.buf, d.scratch, true)
			d.buf.WriteByte('"')
		} else if err := d.writeAttrString("ImageSource", imgRel); err != nil {
			return err
		}
		if resourceKey != "" {
			if err := d.writeAttrString("r:Key", resourceKey); err != nil {
				return err
			}
		}
		d.buf.WriteString("></ImageBrush>")
		return d.checkBudget()
	}
	if value.VisualReference != "" {
		if value.Visual != nil {
			return fmt.Errorf("%w: visual brush reference conflict or invalid key", ErrInvalid)
		}
		if err := d.checkStaticResource(scope, value.VisualReference, "Visual", "VisualBrush", "Visual"); err != nil {
			return err
		}
		if err := d.writeStaticResourceAttr("Visual", value.VisualReference); err != nil {
			return err
		}
		if resourceKey != "" {
			if err := d.writeAttrString("r:Key", resourceKey); err != nil {
				return err
			}
		}
		d.buf.WriteString("></VisualBrush>")
		return d.checkBudget()
	}
	if contentProperties(value.Visual) == nil {
		return fmt.Errorf("%w: missing or unknown brush visual", ErrInvalid)
	}
	if resourceKey != "" {
		if err := d.writeAttrString("r:Key", resourceKey); err != nil {
			return err
		}
	}
	d.buf.WriteByte('>')
	if err := d.checkBudget(); err != nil {
		return err
	}
	if err := d.step(depth + 1); err != nil {
		return err
	}
	d.buf.WriteString("<VisualBrush.Visual>")
	if err := d.checkBudget(); err != nil {
		return err
	}
	d.inVisualBrush++
	err := d.writeElement(value.Visual, depth+2, scope, "")
	d.inVisualBrush--
	if err != nil {
		return err
	}
	d.buf.WriteString("</VisualBrush.Visual></VisualBrush>")
	return d.checkBudget()
}

// writeGradientTail 直写渐变画刷的属性、GradientStops容器与闭合标签
// 入参: name 渐变元素名, value 渐变模型, depth 渐变节点深度, resourceKey 字典定义r:Key
// 返回: error 参数、颜色或预算错误
func (d *directPageEncoder) writeGradientTail(name string, value *Brush, depth int, resourceKey string) error {
	if value.ColorInterpolationMode > ColorInterpolationScRGB || value.SpreadMethod > SpreadRepeat || len(value.Stops) < 2 {
		return fmt.Errorf("%w: gradient model", ErrInvalid)
	}
	if err := d.writeAttrRaw("MappingMode", "Absolute"); err != nil {
		return err
	}
	if value.ColorInterpolationMode != ColorInterpolationSRGB {
		if err := d.writeAttrRaw("ColorInterpolationMode", "ScRgbLinearInterpolation"); err != nil {
			return err
		}
	}
	if value.SpreadMethod != SpreadPad {
		spreads := [3]string{"Pad", "Reflect", "Repeat"}
		if err := d.writeAttrRaw("SpreadMethod", spreads[value.SpreadMethod]); err != nil {
			return err
		}
	}
	if value.Kind == BrushRadialGradient {
		if !finite1(value.RadiusX) || value.RadiusX < 0 {
			return fmt.Errorf("%w: invalid gradient RadiusX", ErrInvalid)
		}
		d.scratch = appendNumber(d.scratch[:0], value.RadiusX)
		if err := d.writeAttrRawBytes("RadiusX", d.scratch); err != nil {
			return err
		}
		if !finite1(value.RadiusY) || value.RadiusY < 0 {
			return fmt.Errorf("%w: invalid gradient RadiusY", ErrInvalid)
		}
		d.scratch = appendNumber(d.scratch[:0], value.RadiusY)
		if err := d.writeAttrRawBytes("RadiusY", d.scratch); err != nil {
			return err
		}
		if !finite2(value.Center.X, value.Center.Y) {
			return fmt.Errorf("%w: invalid gradient Center", ErrInvalid)
		}
		d.scratch = appendPoint(d.scratch[:0], value.Center)
		if err := d.writeAttrRawBytes("Center", d.scratch); err != nil {
			return err
		}
		if !finite2(value.GradientOrigin.X, value.GradientOrigin.Y) {
			return fmt.Errorf("%w: invalid gradient GradientOrigin", ErrInvalid)
		}
		d.scratch = appendPoint(d.scratch[:0], value.GradientOrigin)
		if err := d.writeAttrRawBytes("GradientOrigin", d.scratch); err != nil {
			return err
		}
	} else {
		if !finite2(value.StartPoint.X, value.StartPoint.Y) {
			return fmt.Errorf("%w: invalid gradient StartPoint", ErrInvalid)
		}
		d.scratch = appendPoint(d.scratch[:0], value.StartPoint)
		if err := d.writeAttrRawBytes("StartPoint", d.scratch); err != nil {
			return err
		}
		if !finite2(value.EndPoint.X, value.EndPoint.Y) {
			return fmt.Errorf("%w: invalid gradient EndPoint", ErrInvalid)
		}
		d.scratch = appendPoint(d.scratch[:0], value.EndPoint)
		if err := d.writeAttrRawBytes("EndPoint", d.scratch); err != nil {
			return err
		}
	}
	if resourceKey != "" {
		if err := d.writeAttrString("r:Key", resourceKey); err != nil {
			return err
		}
	}
	d.buf.WriteByte('>')
	if err := d.step(depth + 1); err != nil {
		return err
	}
	d.buf.WriteByte('<')
	d.buf.WriteString(name)
	d.buf.WriteString(".GradientStops>")
	if err := d.checkBudget(); err != nil {
		return err
	}
	for _, stop := range value.Stops {
		if !finite1(stop.Offset) {
			return fmt.Errorf("%w: invalid gradient stop offset", ErrInvalid)
		}
		if err := d.step(depth + 2); err != nil {
			return err
		}
		var err error
		d.scratch, err = d.appendColor(d.scratch[:0], stop.Color, value.Part)
		if err != nil {
			return err
		}
		d.buf.WriteString(`<GradientStop Color="`)
		writeXMLEscapedBytes(d.buf, d.scratch, true)
		d.buf.WriteString(`" Offset="`)
		d.scratch = appendNumber(d.scratch[:0], stop.Offset)
		d.buf.Write(d.scratch)
		d.buf.WriteString(`"></GradientStop>`)
		if err := d.checkBudget(); err != nil {
			return err
		}
	}
	d.buf.WriteString("</")
	d.buf.WriteString(name)
	d.buf.WriteString(".GradientStops></")
	d.buf.WriteString(name)
	d.buf.WriteByte('>')
	return d.checkBudget()
}

// writeGeometry 单遍直写PathGeometry元素，支持紧凑Figures缩写与显式PathFigure子段
// 入参: value 几何模型, depth 节点深度, allowAbbreviated 是否允许缩写Figures, scope 资源作用域, resourceKey 字典定义r:Key
// 返回: error 模型、引用或预算错误
func (d *directPageEncoder) writeGeometry(value *Geometry, depth int, allowAbbreviated bool, scope *directResourceScope, resourceKey string) error {
	if value.FillRule > GeometryNonZero {
		return fmt.Errorf("%w: geometry model", ErrInvalid)
	}
	if err := d.step(depth); err != nil {
		return err
	}
	d.buf.WriteString("<PathGeometry")
	if value.FillRule == GeometryNonZero {
		if err := d.writeAttrRaw("FillRule", "NonZero"); err != nil {
			return err
		}
	}
	if value.Transform != nil && value.TransformResource != "" {
		return fmt.Errorf("%w: conflicting geometry transform and transform resource", ErrInvalid)
	}
	if value.TransformResource != "" {
		if err := d.checkStaticResource(scope, value.TransformResource, "Transform", "PathGeometry", "Transform"); err != nil {
			return err
		}
		if err := d.writeStaticResourceAttr("Transform", value.TransformResource); err != nil {
			return err
		}
	} else if value.Transform != nil {
		if !geometryFillMatrixFinite(*value.Transform) {
			return fmt.Errorf("%w: geometry matrix", ErrInvalid)
		}
		d.scratch = appendMatrix(d.scratch[:0], *value.Transform)
		if err := d.writeAttrRawBytes("Transform", d.scratch); err != nil {
			return err
		}
	}
	if allowAbbreviated && len(value.Figures) != 0 {
		abbreviated, err := d.geometryCanAbbreviate(value.Figures, depth)
		if err != nil {
			return err
		}
		if abbreviated {
			maxLen := d.remainingBudget()
			d.scratch, err = appendGeometryFigures(d.scratch[:0], value.Figures, d.ctx, d.hasCancel, &d.work, d.limits.MaxXMLNodes, depth, d.limits.MaxXMLDepth, maxLen)
			if err != nil {
				return err
			}
			if err := d.writeAttrRawBytes("Figures", d.scratch); err != nil {
				return err
			}
			if resourceKey != "" {
				if err := d.writeAttrString("r:Key", resourceKey); err != nil {
					return err
				}
			}
			d.buf.WriteString("></PathGeometry>")
			return d.checkBudget()
		}
	}
	if resourceKey != "" {
		if err := d.writeAttrString("r:Key", resourceKey); err != nil {
			return err
		}
	}
	d.buf.WriteByte('>')
	if err := d.checkBudget(); err != nil {
		return err
	}
	for _, figure := range value.Figures {
		if len(figure.Segments) == 0 {
			return fmt.Errorf("%w: explicit PathFigure requires a segment", ErrInvalid)
		}
		if !finite2(figure.StartPoint.X, figure.StartPoint.Y) {
			return fmt.Errorf("%w: non-finite geometry StartPoint", ErrInvalid)
		}
		if err := d.step(depth + 1); err != nil {
			return err
		}
		d.buf.WriteString("<PathFigure")
		d.scratch = appendPoint(d.scratch[:0], figure.StartPoint)
		if err := d.writeAttrRawBytes("StartPoint", d.scratch); err != nil {
			return err
		}
		if figure.IsClosed {
			if err := d.writeAttrRaw("IsClosed", "true"); err != nil {
				return err
			}
		}
		if !figure.IsFilled {
			if err := d.writeAttrRaw("IsFilled", "false"); err != nil {
				return err
			}
		}
		d.buf.WriteByte('>')
		if err := d.checkBudget(); err != nil {
			return err
		}
		for _, segment := range figure.Segments {
			if err := d.writeGeometrySegment(segment, depth+2); err != nil {
				return err
			}
		}
		d.buf.WriteString("</PathFigure>")
		if err := d.checkBudget(); err != nil {
			return err
		}
	}
	d.buf.WriteString("</PathGeometry>")
	return d.checkBudget()
}

// writeGeometrySegment 单遍直写显式路径段元素
// 入参: value 路径段, depth 段节点深度
// 返回: error 参数或预算错误
func (d *directPageEncoder) writeGeometrySegment(value GeometrySegment, depth int) error {
	if !finite2(value.Point.X, value.Point.Y) {
		return fmt.Errorf("%w: non-finite geometry point", ErrInvalid)
	}
	var name string
	d.scratch = d.scratch[:0]
	switch value.Kind {
	case GeometryLine:
		name = "PolyLineSegment"
		d.scratch = appendPoint(d.scratch, value.Point)
	case GeometryCubic:
		if !finite4(value.Control1.X, value.Control1.Y, value.Control2.X, value.Control2.Y) {
			return fmt.Errorf("%w: non-finite geometry control point", ErrInvalid)
		}
		name = "PolyBezierSegment"
		d.scratch = appendPoint(d.scratch, value.Control1)
		d.scratch = append(d.scratch, ' ')
		d.scratch = appendPoint(d.scratch, value.Control2)
		d.scratch = append(d.scratch, ' ')
		d.scratch = appendPoint(d.scratch, value.Point)
	case GeometryQuadratic:
		if !finite2(value.Control1.X, value.Control1.Y) {
			return fmt.Errorf("%w: non-finite geometry control point", ErrInvalid)
		}
		name = "PolyQuadraticBezierSegment"
		d.scratch = appendPoint(d.scratch, value.Control1)
		d.scratch = append(d.scratch, ' ')
		d.scratch = appendPoint(d.scratch, value.Point)
	case GeometryArc:
		if !finite3(value.RadiusX, value.RadiusY, value.RotationAngle) || value.RadiusX < 0 || value.RadiusY < 0 {
			return fmt.Errorf("%w: invalid geometry arc parameters", ErrInvalid)
		}
		name = "ArcSegment"
	default:
		return fmt.Errorf("%w: unknown geometry segment", ErrInvalid)
	}
	if err := d.step(depth); err != nil {
		return err
	}
	d.buf.WriteByte('<')
	d.buf.WriteString(name)
	stroked := "false"
	if value.IsStroked {
		stroked = "true"
	}
	if err := d.writeAttrRaw("IsStroked", stroked); err != nil {
		return err
	}
	if value.Kind != GeometryArc {
		if err := d.writeAttrRawBytes("Points", d.scratch); err != nil {
			return err
		}
		d.buf.WriteString("></")
		d.buf.WriteString(name)
		d.buf.WriteByte('>')
		return d.checkBudget()
	}
	d.scratch = appendPoint(d.scratch[:0], value.Point)
	if err := d.writeAttrRawBytes("Point", d.scratch); err != nil {
		return err
	}
	d.scratch = appendNumber(d.scratch[:0], value.RadiusX)
	d.scratch = append(d.scratch, ',')
	d.scratch = appendNumber(d.scratch, value.RadiusY)
	if err := d.writeAttrRawBytes("Size", d.scratch); err != nil {
		return err
	}
	d.scratch = appendNumber(d.scratch[:0], value.RotationAngle)
	if err := d.writeAttrRawBytes("RotationAngle", d.scratch); err != nil {
		return err
	}
	largeArc := "false"
	if value.IsLargeArc {
		largeArc = "true"
	}
	if err := d.writeAttrRaw("IsLargeArc", largeArc); err != nil {
		return err
	}
	sweep := "Counterclockwise"
	if value.SweepClockwise {
		sweep = "Clockwise"
	}
	if err := d.writeAttrRaw("SweepDirection", sweep); err != nil {
		return err
	}
	d.buf.WriteString("></ArcSegment>")
	return d.checkBudget()
}

// geometryCanAbbreviate 判断子路径列表是否全部采用默认填充与描边标志
// 入参: figures 子路径切片, depth 节点深度
// 返回: bool 是否可缩写编码, error 深度、复杂度或取消错误
func (d *directPageEncoder) geometryCanAbbreviate(figures []GeometryFigure, depth int) (bool, error) {
	if depth > d.limits.MaxXMLDepth {
		return false, fmt.Errorf("%w: page encoding complexity", ErrLimit)
	}
	scanned := 0
	remaining := d.limits.MaxXMLNodes - d.work
	for _, figure := range figures {
		if err := checkContext(d.ctx); err != nil {
			return false, err
		}
		scanned++
		if scanned > remaining {
			return false, fmt.Errorf("%w: page encoding complexity", ErrLimit)
		}
		if !figure.IsFilled {
			return false, nil
		}
		for _, segment := range figure.Segments {
			if err := checkContext(d.ctx); err != nil {
				return false, err
			}
			scanned++
			if scanned > remaining {
				return false, fmt.Errorf("%w: page encoding complexity", ErrLimit)
			}
			if !segment.IsStroked {
				return false, nil
			}
		}
	}
	return true, nil
}

// appendColor 将颜色按源色彩空间零分配追加至目标缓冲并记录ContextColor的ICC配置依赖
// 入参: dst 目标缓冲, value 颜色模型, part 颜色来源部件
// 返回: []byte 追加后的缓冲, error 颜色、通道数、范围或URI错误
func (d *directPageEncoder) appendColor(dst []byte, value Color, part string) ([]byte, error) {
	return appendColorFormatted(dst, value, part, d.format, func(srcPart, uri string) (string, error) {
		target, rel, err := d.referenceResolved(srcPart, uri)
		if err != nil {
			return "", err
		}
		d.addDep(target, requiredProfile, 0, false)
		return rel, nil
	})
}

// prescanStep 累计预扫描工作量并检查深度、复杂度与取消信号
// 入参: depth 当前对象图深度
// 返回: error 取消或复杂度错误
func (p *pageEncoder) prescanStep(depth int) error {
	if err := checkContext(p.ctx); err != nil {
		return err
	}
	if depth > p.limits.MaxXMLDepth || p.prescanWork >= p.limits.MaxXMLNodes {
		return fmt.Errorf("%w: page encoding complexity", ErrLimit)
	}
	p.prescanWork++
	return nil
}

// prescanPage 预扫描整页资源字典、元素与VisualBrush指针引用计数，区分正文主树与画刷内联展开位置
// 入参: value 页面模型
// 返回: error 循环引用、复杂度或取消错误
func (p *pageEncoder) prescanPage(value *Page) error {
	if err := p.prescanStep(1); err != nil {
		return err
	}
	if value.Resources != nil {
		if err := p.prescanDictionary(value.Resources, 2); err != nil {
			return err
		}
	}
	for _, element := range value.Elements {
		if err := p.prescanElement(element, 2, false); err != nil {
			return err
		}
	}
	return nil
}

// prescanDictionary 预扫描资源字典中的远程引用标志、内联键标志与嵌套元素循环
// 入参: dict 资源字典, depth 当前深度
// 返回: error 循环引用、复杂度或取消错误
func (p *pageEncoder) prescanDictionary(dict *ResourceDictionary, depth int) error {
	if p.active != nil && p.active[dict] {
		return fmt.Errorf("%w: cyclic resource dictionary", ErrInvalid)
	}
	if err := p.prescanStep(depth); err != nil {
		return err
	}
	if p.active == nil {
		p.active = make(map[any]bool, 4)
	}
	p.active[dict] = true
	if dict.Source != "" {
		p.hasRemoteDict = true
		delete(p.active, dict)
		return nil
	}
	if len(dict.Entries) != 0 {
		p.hasResourceKeys = true
	}
	for _, entry := range dict.Entries {
		switch typed := entry.Value.(type) {
		case *Brush:
			if err := p.prescanBrush(typed, depth+1); err != nil {
				delete(p.active, dict)
				return err
			}
		case Element:
			if err := p.prescanElement(typed, depth+1, true); err != nil {
				delete(p.active, dict)
				return err
			}
		}
	}
	delete(p.active, dict)
	return nil
}

// prescanElement 递归统计带Name元素指针出现次数，并仅对可成环对象执行循环检测
// 入参: value 绘制元素, depth 当前深度, inBrush 是否位于VisualBrush内联展开中
// 返回: error 循环引用、复杂度或取消错误
func (p *pageEncoder) prescanElement(value Element, depth int, inBrush bool) error {
	switch typed := value.(type) {
	case *Canvas:
		if typed == nil {
			return nil
		}
		if p.active != nil && p.active[value] {
			return fmt.Errorf("%w: cyclic drawing model", ErrInvalid)
		}
		if err := p.prescanStep(depth); err != nil {
			return err
		}
		if typed.Name != "" {
			if p.elemCount == nil {
				p.elemCount = make(map[Element]int, 4)
				p.mainElemCount = make(map[Element]int, 4)
			}
			p.elemCount[value]++
			if !inBrush {
				p.mainElemCount[value]++
			}
		}
		if p.active == nil {
			p.active = make(map[any]bool, 4)
		}
		p.active[value] = true
		if err := p.prescanBrush(typed.OpacityMask, depth+2); err != nil {
			delete(p.active, value)
			return err
		}
		if typed.Resources != nil {
			if err := p.prescanDictionary(typed.Resources, depth+1); err != nil {
				delete(p.active, value)
				return err
			}
		}
		for _, child := range typed.Elements {
			if err := p.prescanElement(child, depth+1, inBrush); err != nil {
				delete(p.active, value)
				return err
			}
		}
		delete(p.active, value)
	case *Path:
		if typed == nil {
			return nil
		}
		mayCycle := brushMayCycle(typed.OpacityMask) || brushMayCycle(typed.Fill) || brushMayCycle(typed.Stroke)
		if mayCycle && p.active != nil && p.active[value] {
			return fmt.Errorf("%w: cyclic drawing model", ErrInvalid)
		}
		if err := p.prescanStep(depth); err != nil {
			return err
		}
		if typed.Name != "" {
			if p.elemCount == nil {
				p.elemCount = make(map[Element]int, 4)
				p.mainElemCount = make(map[Element]int, 4)
			}
			p.elemCount[value]++
			if !inBrush {
				p.mainElemCount[value]++
			}
		}
		if !mayCycle {
			return nil
		}
		if p.active == nil {
			p.active = make(map[any]bool, 4)
		}
		p.active[value] = true
		if err := p.prescanBrush(typed.OpacityMask, depth+2); err != nil {
			delete(p.active, value)
			return err
		}
		if err := p.prescanBrush(typed.Fill, depth+2); err != nil {
			delete(p.active, value)
			return err
		}
		if err := p.prescanBrush(typed.Stroke, depth+2); err != nil {
			delete(p.active, value)
			return err
		}
		delete(p.active, value)
	case *Glyphs:
		if typed == nil {
			return nil
		}
		mayCycle := brushMayCycle(typed.OpacityMask) || brushMayCycle(typed.Fill)
		if mayCycle && p.active != nil && p.active[value] {
			return fmt.Errorf("%w: cyclic drawing model", ErrInvalid)
		}
		if err := p.prescanStep(depth); err != nil {
			return err
		}
		if typed.Name != "" {
			if p.elemCount == nil {
				p.elemCount = make(map[Element]int, 4)
				p.mainElemCount = make(map[Element]int, 4)
			}
			p.elemCount[value]++
			if !inBrush {
				p.mainElemCount[value]++
			}
		}
		if !mayCycle {
			return nil
		}
		if p.active == nil {
			p.active = make(map[any]bool, 4)
		}
		p.active[value] = true
		if err := p.prescanBrush(typed.OpacityMask, depth+2); err != nil {
			delete(p.active, value)
			return err
		}
		if err := p.prescanBrush(typed.Fill, depth+2); err != nil {
			delete(p.active, value)
			return err
		}
		delete(p.active, value)
	}
	return nil
}

// prescanBrush 预扫描画刷中的VisualBrush子树并检测画刷循环引用
// 入参: value 画刷模型, depth 当前深度
// 返回: error 循环引用、复杂度或取消错误
func (p *pageEncoder) prescanBrush(value *Brush, depth int) error {
	if !brushMayCycle(value) {
		return nil
	}
	if p.active != nil && p.active[value] {
		return fmt.Errorf("%w: cyclic brush model", ErrInvalid)
	}
	if p.active == nil {
		p.active = make(map[any]bool, 4)
	}
	p.active[value] = true
	err := p.prescanElement(value.Visual, depth+2, true)
	delete(p.active, value)
	return err
}

// step 累计一次模型展开工作，不以共享对象数量代替实际输出复杂度
// 入参: depth 当前XML深度
// 返回: error 取消或复杂度错误
func (p *pageEncoder) step(depth int) error {
	if err := checkContext(p.ctx); err != nil {
		return err
	}
	if depth > p.limits.MaxXMLDepth || p.work >= p.limits.MaxXMLNodes {
		return fmt.Errorf("%w: page encoding complexity", ErrLimit)
	}
	p.work++
	return nil
}

// node 创建具有正确展开名称的元素，声明词法命名空间由最终写出步骤统一处理
// 入参: name 元素名称, depth 元素深度
// 返回: *xmlElement 新元素, error 取消或复杂度错误
func (p *pageEncoder) node(name string, depth int) (*xmlElement, error) {
	if err := p.step(depth); err != nil {
		return nil, err
	}
	if err := p.reserve(int64(len(name)*2 + 5)); err != nil {
		return nil, err
	}
	return &xmlElement{Name: xml.Name{Space: p.ns, Local: name}, Namespaces: p.scope}, nil
}

// reserve 累计编码后的字节量，不在输出前消耗调用方的Writer
// 入参: size 待计入的字节数
// 返回: error 字节预算错误
func (p *pageEncoder) reserve(size int64) error {
	if size > p.limits.MaxPartBytes-p.bytes {
		return fmt.Errorf("%w: page encoding byte budget", ErrLimit)
	}
	p.bytes += size
	return nil
}

// attribute 添加经字符检查的属性并累计实际转义字节量，不允许编码器替换非法字符
// 入参: node 属性所属节点, name 属性展开名称, value 属性值
// 返回: error 字符或字节预算错误
func (p *pageEncoder) attribute(node *xmlElement, name xml.Name, value string) error {
	if !xmlTextValid(value) {
		return fmt.Errorf("%w: invalid XML text in %s", ErrInvalid, name.Local)
	}
	size := int64(len(value))
	for i := range len(value) {
		switch value[i] {
		case '&', '\'', '"', '\t', '\n', '\r':
			size += 4
		case '<', '>':
			size += 3
		}
	}
	size += int64(len(name.Local) + 4)
	switch name.Space {
	case "":
	case xmlNamespace:
		size += 4
	case xmlnsNamespace:
		size += 6
	case p.ns + "/resourcedictionary-key":
		size += 2
	default:
		return fmt.Errorf("%w: encoding attribute namespace", ErrInvalid)
	}
	if err := p.reserve(size); err != nil {
		return err
	}
	node.Attr = append(node.Attr, xml.Attr{Name: name, Value: value})
	return nil
}

// attr 添加无命名空间的属性
// 入参: node 属性所属节点, name 本地名称, value 属性值
// 返回: error 字符或字节预算错误
func (p *pageEncoder) attr(node *xmlElement, name, value string) error {
	return p.attribute(node, xml.Name{Local: name}, value)
}

// page 构造页面尺寸、区域和绘制内容，不将非法区域替换为另一块区域后写出
// 入参: value 页面模型
// 返回: *xmlElement 页面节点, error 模型或预算错误
func (p *pageEncoder) page(value *Page) (*xmlElement, error) {
	if !finite2(value.Width, value.Height) || value.Width < 1 || value.Height < 1 || !fixedLanguageTag(value.Language) {
		return nil, fmt.Errorf("%w: page dimensions or language", ErrInvalid)
	}
	root, err := p.node("FixedPage", 1)
	if err != nil {
		return nil, err
	}
	if err := p.attr(root, "xmlns", p.ns); err != nil {
		return nil, err
	}
	if p.hasResourceKeys {
		if err := p.attribute(root, xml.Name{Space: xmlnsNamespace, Local: "r"}, p.ns+"/resourcedictionary-key"); err != nil {
			return nil, err
		}
	}
	if err := p.attr(root, "Width", encodeNumber(value.Width)); err != nil {
		return nil, err
	}
	if err := p.attr(root, "Height", encodeNumber(value.Height)); err != nil {
		return nil, err
	}
	if err := p.attribute(root, xml.Name{Space: xmlNamespace, Local: "lang"}, value.Language); err != nil {
		return nil, err
	}
	if value.Name != "" {
		if err := p.attr(root, "Name", value.Name); err != nil {
			return nil, err
		}
	}
	for _, box := range [2]struct {
		name    string
		value   Rect
		present bool
	}{{"ContentBox", value.ContentBox, value.HasContentBox}, {"BleedBox", value.BleedBox, value.HasBleedBox}} {
		if !box.present && (box.value == (Rect{}) || box.value == (Rect{Width: value.Width, Height: value.Height})) {
			continue
		}
		b := box.value
		valid := finite4(b.X, b.Y, b.Width, b.Height) && b.Width >= 0 && b.Height >= 0
		if box.name == "ContentBox" {
			valid = valid && b.X >= 0 && b.Y >= 0 && b.X < value.Width && b.Y < value.Height && b.Width <= value.Width-b.X && b.Height <= value.Height-b.Y
		} else {
			valid = valid && b.X <= 0 && b.Y <= 0 && b.Width >= value.Width-b.X && b.Height >= value.Height-b.Y
		}
		if !valid {
			return nil, fmt.Errorf("%w: invalid page %s", ErrInvalid, box.name)
		}
		if err := p.attr(root, box.name, encodeRect(b)); err != nil {
			return nil, err
		}
	}
	if value.Resources != nil {
		dictNode, err := p.resourceDictionary(value.Resources, 3, false)
		if err != nil {
			return nil, err
		}
		if err := p.property(root, "Resources", dictNode, 2); err != nil {
			return nil, err
		}
	}
	for _, element := range value.Elements {
		child, err := p.element(element, 2)
		if err != nil {
			return nil, err
		}
		root.Children = append(root.Children, child)
	}
	return root, nil
}

// resourceDictionary 编码页面内联字典、远程字典引用或独立远程资源字典节点
// 入参: dict 资源字典模型, depth 节点深度, remoteRoot 是否为独立远程资源字典根元素
// 返回: *xmlElement 资源字典节点, error 键名、类型、循环或预算错误
func (p *pageEncoder) resourceDictionary(dict *ResourceDictionary, depth int, remoteRoot bool) (*xmlElement, error) {
	if p.active != nil && p.active[dict] {
		return nil, fmt.Errorf("%w: cyclic resource dictionary", ErrInvalid)
	}
	if p.active == nil {
		p.active = make(map[any]bool, 4)
	}
	p.active[dict] = true
	defer delete(p.active, dict)
	node, err := p.node("ResourceDictionary", depth)
	if err != nil {
		return nil, err
	}
	if remoteRoot {
		if err := p.attr(node, "xmlns", p.ns); err != nil {
			return nil, err
		}
		if len(dict.Entries) != 0 {
			if err := p.attribute(node, xml.Name{Space: xmlnsNamespace, Local: "r"}, p.ns+"/resourcedictionary-key"); err != nil {
				return nil, err
			}
		}
	}
	if dict.Source != "" {
		if remoteRoot || len(dict.Entries) != 0 {
			return nil, fmt.Errorf("%w: resource dictionary Source conflicts with local entries or remote root", ErrInvalid)
		}
		source, err := p.reference("", dict.Source)
		if err != nil {
			return nil, err
		}
		p.hasRemoteDict = true
		return node, p.attr(node, "Source", source)
	}
	seen := make(map[string]bool, len(dict.Entries))
	keyAttr := xml.Name{Space: p.ns + "/resourcedictionary-key", Local: "Key"}
	for _, entry := range dict.Entries {
		if !fixedNamePattern(entry.Key) || seen[entry.Key] {
			return nil, fmt.Errorf("%w: invalid or duplicate resource key %q", ErrInvalid, entry.Key)
		}
		seen[entry.Key] = true
		var child *xmlElement
		switch typed := entry.Value.(type) {
		case *Brush:
			if typed == nil || typed.ResourceKey != "" {
				return nil, fmt.Errorf("%w: invalid brush resource definition %q", ErrInvalid, entry.Key)
			}
			child, err = p.brush(typed, depth+1)
		case *Geometry:
			if typed == nil || typed.ResourceKey != "" {
				return nil, fmt.Errorf("%w: invalid geometry resource definition %q", ErrInvalid, entry.Key)
			}
			child, err = p.geometryWithMode(typed, depth+1, true)
		case *Matrix:
			if typed == nil || !geometryFillMatrixFinite(*typed) {
				return nil, fmt.Errorf("%w: invalid matrix resource definition %q", ErrInvalid, entry.Key)
			}
			child, err = p.node("MatrixTransform", depth+1)
			if err == nil {
				err = p.attr(child, "Matrix", encodeMatrix(*typed))
			}
		case Matrix:
			if !geometryFillMatrixFinite(typed) {
				return nil, fmt.Errorf("%w: invalid matrix resource definition %q", ErrInvalid, entry.Key)
			}
			child, err = p.node("MatrixTransform", depth+1)
			if err == nil {
				err = p.attr(child, "Matrix", encodeMatrix(typed))
			}
		case *Canvas:
			if typed == nil || typed.Name != "" {
				return nil, fmt.Errorf("%w: visual resource definition cannot be nil or carry Name", ErrInvalid)
			}
			p.inVisualBrush++
			child, err = p.element(typed, depth+1)
			p.inVisualBrush--
		case *Path:
			if typed == nil || typed.Name != "" {
				return nil, fmt.Errorf("%w: visual resource definition cannot be nil or carry Name", ErrInvalid)
			}
			p.inVisualBrush++
			child, err = p.element(typed, depth+1)
			p.inVisualBrush--
		case *Glyphs:
			if typed == nil || typed.Name != "" {
				return nil, fmt.Errorf("%w: visual resource definition cannot be nil or carry Name", ErrInvalid)
			}
			p.inVisualBrush++
			child, err = p.element(typed, depth+1)
			p.inVisualBrush--
		default:
			return nil, fmt.Errorf("%w: unsupported resource definition value for %q", ErrInvalid, entry.Key)
		}
		if err != nil {
			return nil, err
		}
		if err := p.attribute(child, keyAttr, entry.Key); err != nil {
			return nil, err
		}
		node.Children = append(node.Children, child)
	}
	return node, nil
}

// source 返回模型的有效来源部件，缺省时采用当前页面来源
// 入参: part 模型记录的来源部件
// 返回: string 来源URI
func (p *pageEncoder) source(part string) string {
	if part == "" {
		return p.part
	}
	return part
}

// reference 按模型定义部件绑定资源，生成相对于输出页面的引用
// 入参: part 模型定义部件，空值使用页面地址, uri 模型资源引用
// 返回: string 页面相对引用, error 定义地址或资源引用错误
func (p *pageEncoder) reference(part, uri string) (string, error) {
	key := pageRefKey{source: p.source(part), uri: uri}
	if p.refCache != nil {
		if cached, ok := p.refCache[key]; ok {
			return cached.rel, nil
		}
	}
	target, err := resolvePart(key.source, uri)
	if err != nil {
		return "", err
	}
	rel, err := p.relative(target)
	if err != nil {
		return "", err
	}
	if p.refCache == nil {
		p.refCache = make(map[pageRefKey]pageRefTarget, 8)
	}
	p.refCache[key] = pageRefTarget{target: target, rel: rel}
	return rel, nil
}

// relative 缓存目标部件相对于当前页面的URI以减少重复解析与拼接
// 入参: target 已规范化的目标部件URI
// 返回: string 页面相对引用, error 相对路径计算错误
func (p *pageEncoder) relative(target string) (string, error) {
	if p.relCache != nil {
		if cached, ok := p.relCache[target]; ok {
			return cached, nil
		}
	}
	rel, err := relativePart(p.part, target)
	if err != nil {
		return "", err
	}
	if p.relCache == nil {
		p.relCache = make(map[string]string, 8)
	}
	p.relCache[target] = rel
	return rel, nil
}

// color 按源色彩空间编码颜色分量，sRGB分量校验[0,1]后四舍五入量化为8位，其余保留浮点精度
// 入参: value 源颜色, part 颜色的定义部件
// 返回: string 标准颜色表达式, error 颜色、URI或表示范围错误
func (p *pageEncoder) color(value Color, part string) (string, error) {
	var err error
	p.scratch, err = appendColorFormatted(p.scratch[:0], value, part, p.format, p.reference)
	if err != nil {
		return "", err
	}
	return string(p.scratch), nil
}

// brush 编码五类画刷的实际参数，支持StaticResource变换及视觉引用，内联视觉输出VisualBrush.Visual属性元素
// 入参: value 画刷模型, depth 画刷节点深度
// 返回: *xmlElement 画刷节点, error 属性、资源、循环或预算错误
func (p *pageEncoder) brush(value *Brush, depth int) (*xmlElement, error) {
	if value == nil || value.Kind < BrushSolidColor || value.Kind > BrushVisual || !finite1(value.Opacity) || value.Opacity < 0 || value.Opacity > 1 {
		return nil, fmt.Errorf("%w: brush model", ErrInvalid)
	}
	if brushMayCycle(value) {
		if p.active != nil && p.active[value] {
			return nil, fmt.Errorf("%w: cyclic brush model", ErrInvalid)
		}
		if p.active == nil {
			p.active = make(map[any]bool, 4)
		}
		p.active[value] = true
		defer delete(p.active, value)
	}
	names := [6]string{"", "SolidColorBrush", "LinearGradientBrush", "RadialGradientBrush", "ImageBrush", "VisualBrush"}
	node, err := p.node(names[value.Kind], depth)
	if err != nil {
		return nil, err
	}
	if value.Opacity != 1 {
		if err := p.attr(node, "Opacity", encodeNumber(value.Opacity)); err != nil {
			return nil, err
		}
	}
	if value.Transform != nil && value.TransformResource != "" {
		return nil, fmt.Errorf("%w: conflicting brush transform and transform resource", ErrInvalid)
	}
	if value.TransformResource != "" {
		if value.Kind == BrushSolidColor || !fixedNamePattern(value.TransformResource) {
			return nil, fmt.Errorf("%w: brush transform resource", ErrInvalid)
		}
		if err := p.attr(node, "Transform", "{StaticResource "+value.TransformResource+"}"); err != nil {
			return nil, err
		}
	} else if value.Transform != nil {
		if value.Kind == BrushSolidColor || !geometryFillMatrixFinite(*value.Transform) {
			return nil, fmt.Errorf("%w: brush matrix", ErrInvalid)
		}
		if err := p.attr(node, "Transform", encodeMatrix(*value.Transform)); err != nil {
			return nil, err
		}
	}
	if value.Kind == BrushSolidColor {
		text, err := p.color(value.Color, value.Part)
		if err != nil {
			return nil, err
		}
		return node, p.attr(node, "Color", text)
	}
	if value.Kind == BrushLinearGradient || value.Kind == BrushRadialGradient {
		return node, p.gradient(node, value, depth)
	}
	if value.TileMode > TileFlipXY {
		return nil, fmt.Errorf("%w: tile brush mode", ErrInvalid)
	}
	for _, box := range [2]struct {
		name  string
		value Rect
	}{{"Viewbox", value.Viewbox}, {"Viewport", value.Viewport}} {
		if !finite4(box.value.X, box.value.Y, box.value.Width, box.value.Height) || box.value.Width < 0 || box.value.Height < 0 {
			return nil, fmt.Errorf("%w: invalid brush %s", ErrInvalid, box.name)
		}
		if err := p.attr(node, box.name, encodeRect(box.value)); err != nil {
			return nil, err
		}
	}
	if err := p.attr(node, "ViewboxUnits", "Absolute"); err != nil {
		return nil, err
	}
	if err := p.attr(node, "ViewportUnits", "Absolute"); err != nil {
		return nil, err
	}
	if value.TileMode != TileNone {
		tileNames := [5]string{"None", "Tile", "FlipX", "FlipY", "FlipXY"}
		if err := p.attr(node, "TileMode", tileNames[value.TileMode]); err != nil {
			return nil, err
		}
	}
	if value.Kind == BrushImage {
		image, err := p.reference(value.Part, value.ImageSource)
		if err != nil {
			return nil, err
		}
		if value.ImageProfileURI != "" {
			profile, err := p.reference(value.Part, value.ImageProfileURI)
			if err != nil {
				return nil, err
			}
			image = "{ColorConvertedBitmap " + image + " " + profile + "}"
		}
		return node, p.attr(node, "ImageSource", image)
	}
	if value.VisualReference != "" {
		if value.Visual != nil || !fixedNamePattern(value.VisualReference) {
			return nil, fmt.Errorf("%w: visual brush reference conflict or invalid key", ErrInvalid)
		}
		return node, p.attr(node, "Visual", "{StaticResource "+value.VisualReference+"}")
	}
	if contentProperties(value.Visual) == nil {
		return nil, fmt.Errorf("%w: missing or unknown brush visual", ErrInvalid)
	}
	p.inVisualBrush++
	defer func() { p.inVisualBrush-- }()
	visual, err := p.element(value.Visual, depth+2)
	if err != nil {
		return nil, err
	}
	return node, p.property(node, "Visual", visual, depth+1)
}

// brushProperty 按属性简写、StaticResource引用或属性元素形式编码画刷属性
// 入参: node 属性所属节点, name 属性名, value 画刷模型, depth 所属节点深度
// 返回: error 属性、颜色、引用或预算错误
func (p *pageEncoder) brushProperty(node *xmlElement, name string, value *Brush, depth int) error {
	if value == nil {
		return nil
	}
	if value.ResourceKey != "" {
		if !fixedNamePattern(value.ResourceKey) {
			return fmt.Errorf("%w: invalid brush resource key %q", ErrInvalid, value.ResourceKey)
		}
		return p.attr(node, name, "{StaticResource "+value.ResourceKey+"}")
	}
	if name != "OpacityMask" && value.Kind == BrushSolidColor && value.Opacity == 1 && value.Transform == nil && value.TransformResource == "" {
		if value.Color.Space == ColorSRGB || value.Color.Space == ColorScRGB || value.Color.Space == ColorContext && p.compact {
			text, err := p.color(value.Color, value.Part)
			if err != nil {
				return err
			}
			return p.attr(node, name, text)
		}
	}
	brush, err := p.brush(value, depth+2)
	if err != nil {
		return err
	}
	return p.property(node, name, brush, depth+1)
}

// gradient 编码渐变参数与停靠点，省略标准默认插值空间与延展方式并保留停靠点顺序
// 入参: node 画刷节点, value 渐变模型, depth 节点深度
// 返回: error 属性、颜色或预算错误
func (p *pageEncoder) gradient(node *xmlElement, value *Brush, depth int) error {
	if value.ColorInterpolationMode > ColorInterpolationScRGB || value.SpreadMethod > SpreadRepeat || len(value.Stops) < 2 {
		return fmt.Errorf("%w: gradient model", ErrInvalid)
	}
	if err := p.attr(node, "MappingMode", "Absolute"); err != nil {
		return err
	}
	if value.ColorInterpolationMode != ColorInterpolationSRGB {
		if err := p.attr(node, "ColorInterpolationMode", "ScRgbLinearInterpolation"); err != nil {
			return err
		}
	}
	if value.SpreadMethod != SpreadPad {
		spreads := [3]string{"Pad", "Reflect", "Repeat"}
		if err := p.attr(node, "SpreadMethod", spreads[value.SpreadMethod]); err != nil {
			return err
		}
	}
	points := [2]struct {
		name  string
		value Point
	}{{"StartPoint", value.StartPoint}, {"EndPoint", value.EndPoint}}
	if value.Kind == BrushRadialGradient {
		points = [2]struct {
			name  string
			value Point
		}{{"Center", value.Center}, {"GradientOrigin", value.GradientOrigin}}
		for _, radius := range [2]struct {
			name  string
			value float64
		}{{"RadiusX", value.RadiusX}, {"RadiusY", value.RadiusY}} {
			if !finite1(radius.value) || radius.value < 0 {
				return fmt.Errorf("%w: invalid gradient %s", ErrInvalid, radius.name)
			}
			if err := p.attr(node, radius.name, encodeNumber(radius.value)); err != nil {
				return err
			}
		}
	}
	for _, point := range points {
		if !finite2(point.value.X, point.value.Y) {
			return fmt.Errorf("%w: invalid gradient %s", ErrInvalid, point.name)
		}
		if err := p.attr(node, point.name, encodePoint(point.value)); err != nil {
			return err
		}
	}
	container, err := p.node(node.Name.Local+".GradientStops", depth+1)
	if err != nil {
		return err
	}
	for _, stop := range value.Stops {
		if !finite1(stop.Offset) {
			return fmt.Errorf("%w: invalid gradient stop offset", ErrInvalid)
		}
		child, err := p.node("GradientStop", depth+2)
		if err != nil {
			return err
		}
		text, err := p.color(stop.Color, value.Part)
		if err != nil {
			return err
		}
		if err := p.attr(child, "Color", text); err != nil {
			return err
		}
		if err := p.attr(child, "Offset", encodeNumber(stop.Offset)); err != nil {
			return err
		}
		container.Children = append(container.Children, child)
	}
	node.Children = append(node.Children, container)
	return nil
}

// element 编码三类绘制元素，保持局部属性和子元素顺序，不把共享模型视为可重复声明的XML标识
// 入参: value 绘制模型, depth 当前XML深度
// 返回: *xmlElement 绘制节点, error 模型、循环或预算错误
func (p *pageEncoder) element(value Element, depth int) (*xmlElement, error) {
	var name string
	var properties ElementProperties
	mayCycle := false
	switch typed := value.(type) {
	case *Canvas:
		if typed == nil {
			return nil, fmt.Errorf("%w: nil Canvas", ErrInvalid)
		}
		name, properties, mayCycle = "Canvas", typed.ElementProperties, true
	case *Path:
		if typed == nil {
			return nil, fmt.Errorf("%w: nil Path", ErrInvalid)
		}
		name, properties = "Path", typed.ElementProperties
		mayCycle = brushMayCycle(typed.OpacityMask) || brushMayCycle(typed.Fill) || brushMayCycle(typed.Stroke)
	case *Glyphs:
		if typed == nil {
			return nil, fmt.Errorf("%w: nil Glyphs", ErrInvalid)
		}
		name, properties = "Glyphs", typed.ElementProperties
		mayCycle = brushMayCycle(typed.OpacityMask) || brushMayCycle(typed.Fill)
	default:
		return nil, fmt.Errorf("%w: unknown drawing model", ErrInvalid)
	}
	if mayCycle {
		if p.active != nil && p.active[value] {
			return nil, fmt.Errorf("%w: cyclic drawing model", ErrInvalid)
		}
		if p.active == nil {
			p.active = make(map[any]bool, 4)
		}
		p.active[value] = true
		defer delete(p.active, value)
	}
	node, err := p.node(name, depth)
	if err != nil {
		return nil, err
	}
	if canvas, ok := value.(*Canvas); ok && canvas.Resources != nil {
		dictNode, err := p.resourceDictionary(canvas.Resources, depth+2, false)
		if err != nil {
			return nil, err
		}
		if err := p.property(node, "Resources", dictNode, depth+1); err != nil {
			return nil, err
		}
	}
	if err := p.properties(node, value, properties, depth); err != nil {
		return nil, err
	}
	switch value := value.(type) {
	case *Canvas:
		if value.EdgeMode != "" && value.EdgeMode != EdgeModeAliased {
			return nil, fmt.Errorf("%w: invalid EdgeMode %q", ErrInvalid, value.EdgeMode)
		}
		if value.EdgeMode != "" {
			if err := p.attr(node, "RenderOptions.EdgeMode", string(value.EdgeMode)); err != nil {
				return nil, err
			}
		}
		if value.AutomationName != "" {
			if err := p.attr(node, "AutomationProperties.Name", value.AutomationName); err != nil {
				return nil, err
			}
		}
		if value.AutomationHelpText != "" {
			if err := p.attr(node, "AutomationProperties.HelpText", value.AutomationHelpText); err != nil {
				return nil, err
			}
		}
		for _, child := range value.Elements {
			element, err := p.element(child, depth+1)
			if err != nil {
				return nil, err
			}
			node.Children = append(node.Children, element)
		}
	case *Path:
		if err := p.path(node, value, depth); err != nil {
			return nil, err
		}
	case *Glyphs:
		if err := p.glyphs(node, value, depth); err != nil {
			return nil, err
		}
	}
	return node, nil
}

// properties 编码所有绘制元素的共同局部属性，显式零透明度不会被当作缺省值，共享指针仅在主树或首次展开保留唯一Name
// 入参: node 目标节点, owner 当前元素指针, value 局部属性, depth 节点深度
// 返回: error 属性、循环或预算错误
func (p *pageEncoder) properties(node *xmlElement, owner Element, value ElementProperties, depth int) error {
	if !finite1(value.Opacity) || value.Opacity < 0 || value.Opacity > 1 {
		return fmt.Errorf("%w: element opacity", ErrInvalid)
	}
	if value.Opacity != 1 {
		if err := p.attr(node, "Opacity", encodeNumber(value.Opacity)); err != nil {
			return err
		}
	}
	if value.Name != "" {
		emitName := p.elemCount[owner] <= 1
		if !emitName && (p.emittedName == nil || !p.emittedName[owner]) {
			if p.mainElemCount[owner] > 0 {
				emitName = p.inVisualBrush == 0
			} else {
				emitName = true
			}
		}
		if emitName {
			if err := p.attr(node, "Name", value.Name); err != nil {
				return err
			}
			if p.emittedName == nil {
				p.emittedName = make(map[Element]bool, 4)
			}
			p.emittedName[owner] = true
		}
	}
	if value.Language != nil {
		if *value.Language != "" && !fixedLanguageTag(*value.Language) {
			return fmt.Errorf("%w: invalid xml:lang on %s", ErrInvalid, node.Name.Local)
		}
		if err := p.attribute(node, xml.Name{Space: xmlNamespace, Local: "lang"}, *value.Language); err != nil {
			return err
		}
	}
	if value.NavigateURI != nil {
		normalized := structureURI(*value.NavigateURI)
		if normalized != "" {
			if _, _, _, err := parseInternalURI(normalized); err != nil {
				return fmt.Errorf("%w: invalid FixedPage.NavigateUri: %w", ErrInvalid, err)
			}
		}
		if err := p.attr(node, "FixedPage.NavigateUri", *value.NavigateURI); err != nil {
			return err
		}
	}
	if value.RenderTransform != nil && value.RenderTransformResource != "" {
		return fmt.Errorf("%w: conflicting element transform and transform resource", ErrInvalid)
	}
	if value.RenderTransformResource != "" {
		if !fixedNamePattern(value.RenderTransformResource) {
			return fmt.Errorf("%w: element transform resource", ErrInvalid)
		}
		if err := p.attr(node, "RenderTransform", "{StaticResource "+value.RenderTransformResource+"}"); err != nil {
			return err
		}
	} else if value.RenderTransform != nil {
		if !geometryFillMatrixFinite(*value.RenderTransform) {
			return fmt.Errorf("%w: element matrix", ErrInvalid)
		}
		if err := p.attr(node, "RenderTransform", encodeMatrix(*value.RenderTransform)); err != nil {
			return err
		}
	}
	if err := p.geometryProperty(node, "Clip", value.Clip, depth); err != nil {
		return err
	}
	if err := p.brushProperty(node, "OpacityMask", value.OpacityMask, depth); err != nil {
		return err
	}
	return nil
}

// property 将已构造的值放入唯一的属性元素
// 入参: node 属性所属节点, name 属性名称, value 属性值节点, depth 属性元素深度
// 返回: error 复杂度或预算错误
func (p *pageEncoder) property(node *xmlElement, name string, value *xmlElement, depth int) error {
	container, err := p.node(node.Name.Local+"."+name, depth)
	if err != nil {
		return err
	}
	container.Children = []*xmlElement{value}
	node.Children = append(node.Children, container)
	return nil
}

// geometryProperty 按StaticResource引用、紧凑缩写属性或PathGeometry属性元素形式编码几何属性
// 入参: node 所属元素节点, name 属性名, value 几何模型, depth 所属节点深度
// 返回: error 几何、引用或预算错误
func (p *pageEncoder) geometryProperty(node *xmlElement, name string, value *Geometry, depth int) error {
	if value == nil {
		return nil
	}
	if value.ResourceKey != "" {
		if !fixedNamePattern(value.ResourceKey) {
			return fmt.Errorf("%w: invalid geometry resource key %q", ErrInvalid, value.ResourceKey)
		}
		return p.attr(node, name, "{StaticResource "+value.ResourceKey+"}")
	}
	if value.FillRule > GeometryNonZero {
		return fmt.Errorf("%w: geometry model", ErrInvalid)
	}
	allowAbbreviated := true
	if value.Transform == nil && value.TransformResource == "" && len(value.Figures) != 0 {
		abbreviated, err := p.geometryCanAbbreviate(value.Figures, depth)
		if err != nil {
			return err
		}
		if abbreviated {
			p.scratch = p.scratch[:0]
			if value.FillRule == GeometryNonZero {
				p.scratch = append(p.scratch, "F1 "...)
			}
			p.scratch, err = appendGeometryFigures(p.scratch, value.Figures, p.ctx, p.ctx != nil && p.ctx.Done() != nil, &p.work, p.limits.MaxXMLNodes, depth, p.limits.MaxXMLDepth, p.limits.MaxPartBytes-p.bytes)
			if err != nil {
				return err
			}
			return p.attr(node, name, string(p.scratch))
		}
		allowAbbreviated = false
	}
	geometry, err := p.geometryWithMode(value, depth+2, allowAbbreviated)
	if err != nil {
		return err
	}
	return p.property(node, name, geometry, depth+1)
}

// path 编码路径描边、画刷及几何，省略标准默认描边属性并在无描边时省略零值描边参数
// 入参: node 路径节点, value 路径模型, depth 节点深度
// 返回: error 属性、几何或预算错误
func (p *pageEncoder) path(node *xmlElement, value *Path, depth int) error {
	if !finite1(value.StrokeThickness) || value.StrokeThickness < 0 {
		return fmt.Errorf("%w: invalid StrokeThickness", ErrInvalid)
	}
	if value.Stroke != nil && value.StrokeThickness != 1 || value.Stroke == nil && value.StrokeThickness != 0 && value.StrokeThickness != 1 {
		if err := p.attr(node, "StrokeThickness", encodeNumber(value.StrokeThickness)); err != nil {
			return err
		}
	}
	if value.StrokeMiterLimit != 0 {
		if !finite1(value.StrokeMiterLimit) || value.StrokeMiterLimit < 1 {
			return fmt.Errorf("%w: invalid StrokeMiterLimit", ErrInvalid)
		}
		if value.StrokeMiterLimit != 10 {
			if err := p.attr(node, "StrokeMiterLimit", encodeNumber(value.StrokeMiterLimit)); err != nil {
				return err
			}
		}
	}
	if !finite1(value.StrokeDashOffset) {
		return fmt.Errorf("%w: invalid StrokeDashOffset", ErrInvalid)
	}
	if value.StrokeDashOffset != 0 {
		if err := p.attr(node, "StrokeDashOffset", encodeNumber(value.StrokeDashOffset)); err != nil {
			return err
		}
	}
	for _, capItem := range [3]struct {
		name  string
		value LineCap
	}{{"StrokeDashCap", value.StrokeDashCap}, {"StrokeStartLineCap", value.StrokeStartLineCap}, {"StrokeEndLineCap", value.StrokeEndLineCap}} {
		if capItem.value != "" && !strokeOutlineCapValid(capItem.value) {
			return fmt.Errorf("%w: invalid %s %q", ErrInvalid, capItem.name, capItem.value)
		}
	}
	if value.StrokeLineJoin != "" && value.StrokeLineJoin != LineJoinMiter && value.StrokeLineJoin != LineJoinBevel && value.StrokeLineJoin != LineJoinRound {
		return fmt.Errorf("%w: invalid StrokeLineJoin %q", ErrInvalid, value.StrokeLineJoin)
	}
	for _, attr := range [6]struct {
		name  string
		value string
		def   string
	}{
		{"StrokeDashCap", string(value.StrokeDashCap), string(LineCapFlat)},
		{"StrokeStartLineCap", string(value.StrokeStartLineCap), string(LineCapFlat)},
		{"StrokeEndLineCap", string(value.StrokeEndLineCap), string(LineCapFlat)},
		{"StrokeLineJoin", string(value.StrokeLineJoin), string(LineJoinMiter)},
		{"AutomationProperties.Name", value.AutomationName, ""},
		{"AutomationProperties.HelpText", value.AutomationHelpText, ""},
	} {
		if attr.value != "" && attr.value != attr.def {
			if err := p.attr(node, attr.name, attr.value); err != nil {
				return err
			}
		}
	}
	if value.SnapsToDevicePixels != nil {
		if err := p.attr(node, "SnapsToDevicePixels", strconv.FormatBool(*value.SnapsToDevicePixels)); err != nil {
			return err
		}
	}
	if len(value.StrokeDashArray) != 0 {
		if len(value.StrokeDashArray) < 2 || len(value.StrokeDashArray)%2 != 0 {
			return fmt.Errorf("%w: StrokeDashArray requires a nonempty even number of values", ErrInvalid)
		}
		if len(value.StrokeDashArray) > p.limits.MaxXMLNodes-p.work {
			return fmt.Errorf("%w: dash encoding complexity", ErrLimit)
		}
		p.scratch = p.scratch[:0]
		for i, item := range value.StrokeDashArray {
			if err := p.step(depth); err != nil {
				return err
			}
			if !finite1(item) || item < 0 {
				return fmt.Errorf("%w: invalid dash length", ErrInvalid)
			}
			if i != 0 {
				p.scratch = append(p.scratch, ' ')
			}
			p.scratch = appendNumber(p.scratch, item)
		}
		if err := p.attr(node, "StrokeDashArray", string(p.scratch)); err != nil {
			return err
		}
	}
	if err := p.brushProperty(node, "Fill", value.Fill, depth); err != nil {
		return err
	}
	if err := p.brushProperty(node, "Stroke", value.Stroke, depth); err != nil {
		return err
	}
	return p.geometryProperty(node, "Data", value.Data, depth)
}

// glyphs 编码字形簇、原始文字和定位信息，省略标准默认属性且不从Unicode重新推断显式字形索引
// 入参: node 字形节点, value 字形模型, depth 节点深度
// 返回: error 字形、资源或预算错误
func (p *pageEncoder) glyphs(node *xmlElement, value *Glyphs, depth int) error {
	if !finite3(value.FontRenderingEmSize, value.Origin.X, value.Origin.Y) || value.FontRenderingEmSize < 0 {
		return fmt.Errorf("%w: invalid glyphs font size or origin", ErrInvalid)
	}
	if value.BidiLevel < 0 || value.BidiLevel > 61 || value.IsSideways && value.BidiLevel%2 != 0 {
		return fmt.Errorf("%w: invalid glyphs BidiLevel or IsSideways", ErrInvalid)
	}
	switch value.StyleSimulations {
	case "", StyleSimulationNone, StyleSimulationItalic, StyleSimulationBold, StyleSimulationBoldItalic:
	default:
		return fmt.Errorf("%w: invalid StyleSimulations %q", ErrInvalid, value.StyleSimulations)
	}
	font := value.FontPart
	index, present := value.CollectionIndex, value.HasCollectionIndex
	var err error
	if font != "" {
		font, err = p.relative(font)
	} else {
		var uriIndex uint32
		var uriPresent bool
		font, uriIndex, uriPresent, err = ParseFontURI(value.FontURI)
		if !present {
			index, present = uriIndex, uriPresent
		}
		if err == nil {
			font, err = p.reference(value.Part, font)
		}
	}
	if err != nil {
		return err
	}
	if !value.HasCollectionIndex && value.CollectionIndex != 0 {
		return fmt.Errorf("%w: collection index needs an explicit presence flag", ErrInvalid)
	}
	if present {
		font += "#" + strconv.FormatUint(uint64(index), 10)
	}
	rawUnicode := ""
	if value.Text != "" {
		rawUnicode = EscapeUnicodeString(value.Text)
		if err := validateUnicodeString(rawUnicode, p.format); err != nil {
			return fmt.Errorf("UnicodeString: %w", err)
		}
	}
	rawDeviceFont := ""
	if value.DeviceFontName != "" {
		rawDeviceFont = EscapeUnicodeString(value.DeviceFontName)
		if err := validateUnicodeString(rawDeviceFont, p.format); err != nil {
			return fmt.Errorf("DeviceFontName: %w", err)
		}
	}
	if value.CaretStops != "" {
		if _, err := ParseCaretStops(value.CaretStops, rawUnicode); err != nil {
			return err
		}
	}
	if err := ValidateGlyphIndices(value.Indices, rawUnicode); err != nil {
		return err
	}
	if err := p.attr(node, "FontUri", font); err != nil {
		return err
	}
	if err := p.attr(node, "FontRenderingEmSize", encodeNumber(value.FontRenderingEmSize)); err != nil {
		return err
	}
	if err := p.attr(node, "OriginX", encodeNumber(value.Origin.X)); err != nil {
		return err
	}
	if err := p.attr(node, "OriginY", encodeNumber(value.Origin.Y)); err != nil {
		return err
	}
	if value.CaretStops != "" {
		if err := p.attr(node, "CaretStops", value.CaretStops); err != nil {
			return err
		}
	}
	if value.BidiLevel != 0 {
		if err := p.attr(node, "BidiLevel", strconv.Itoa(value.BidiLevel)); err != nil {
			return err
		}
	}
	if value.IsSideways {
		if err := p.attr(node, "IsSideways", "true"); err != nil {
			return err
		}
	}
	if value.StyleSimulations != "" && value.StyleSimulations != StyleSimulationNone {
		if err := p.attr(node, "StyleSimulations", string(value.StyleSimulations)); err != nil {
			return err
		}
	}
	if rawUnicode != "" {
		if err := p.attr(node, "UnicodeString", rawUnicode); err != nil {
			return err
		}
	}
	if rawDeviceFont != "" {
		if err := p.attr(node, "DeviceFontName", rawDeviceFont); err != nil {
			return err
		}
	}
	if len(value.Indices) != 0 {
		p.scratch, err = appendGlyphIndices(p.scratch[:0], value.Indices, p.ctx, p.ctx != nil && p.ctx.Done() != nil, &p.work, p.limits.MaxXMLNodes, depth, p.limits.MaxXMLDepth, p.limits.MaxPartBytes-p.bytes)
		if err != nil {
			return err
		}
		if bytesAllSemicolon(p.scratch) {
			if value.Text == "" {
				return fmt.Errorf("%w: glyphs requires UnicodeString or non-empty Indices", ErrInvalid)
			}
		} else if err := p.attr(node, "Indices", string(p.scratch)); err != nil {
			return err
		}
	}
	if value.Fill != nil {
		return p.brushProperty(node, "Fill", value.Fill, depth)
	}
	return nil
}

// geometryWithMode 按可选缩写判定编码PathGeometry节点，避免非紧凑路径在属性预检后重复消耗预算
// 入参: value 几何模型, depth 几何节点深度, allowAbbreviated 是否检查并允许紧凑Figures缩写
// 返回: *xmlElement 几何节点, error 模型或预算错误
func (p *pageEncoder) geometryWithMode(value *Geometry, depth int, allowAbbreviated bool) (*xmlElement, error) {
	if value.FillRule > GeometryNonZero {
		return nil, fmt.Errorf("%w: geometry model", ErrInvalid)
	}
	node, err := p.node("PathGeometry", depth)
	if err != nil {
		return nil, err
	}
	if value.FillRule == GeometryNonZero {
		if err := p.attr(node, "FillRule", "NonZero"); err != nil {
			return nil, err
		}
	}
	if value.Transform != nil && value.TransformResource != "" {
		return nil, fmt.Errorf("%w: conflicting geometry transform and transform resource", ErrInvalid)
	}
	if value.TransformResource != "" {
		if !fixedNamePattern(value.TransformResource) {
			return nil, fmt.Errorf("%w: geometry transform resource", ErrInvalid)
		}
		if err := p.attr(node, "Transform", "{StaticResource "+value.TransformResource+"}"); err != nil {
			return nil, err
		}
	} else if value.Transform != nil {
		if !geometryFillMatrixFinite(*value.Transform) {
			return nil, fmt.Errorf("%w: geometry matrix", ErrInvalid)
		}
		if err := p.attr(node, "Transform", encodeMatrix(*value.Transform)); err != nil {
			return nil, err
		}
	}
	if allowAbbreviated && len(value.Figures) != 0 {
		abbreviated, err := p.geometryCanAbbreviate(value.Figures, depth)
		if err != nil {
			return nil, err
		}
		if abbreviated {
			p.scratch, err = appendGeometryFigures(p.scratch[:0], value.Figures, p.ctx, p.ctx != nil && p.ctx.Done() != nil, &p.work, p.limits.MaxXMLNodes, depth, p.limits.MaxXMLDepth, p.limits.MaxPartBytes-p.bytes)
			if err != nil {
				return nil, err
			}
			if err := p.attr(node, "Figures", string(p.scratch)); err != nil {
				return nil, err
			}
			return node, nil
		}
	}
	for _, figure := range value.Figures {
		if len(figure.Segments) == 0 {
			return nil, fmt.Errorf("%w: explicit PathFigure requires a segment", ErrInvalid)
		}
		if !finite2(figure.StartPoint.X, figure.StartPoint.Y) {
			return nil, fmt.Errorf("%w: non-finite geometry StartPoint", ErrInvalid)
		}
		child, err := p.node("PathFigure", depth+1)
		if err != nil {
			return nil, err
		}
		if err := p.attr(child, "StartPoint", encodePoint(figure.StartPoint)); err != nil {
			return nil, err
		}
		if figure.IsClosed {
			if err := p.attr(child, "IsClosed", "true"); err != nil {
				return nil, err
			}
		}
		if !figure.IsFilled {
			if err := p.attr(child, "IsFilled", "false"); err != nil {
				return nil, err
			}
		}
		for _, segment := range figure.Segments {
			entry, err := p.geometrySegment(segment, depth+2)
			if err != nil {
				return nil, err
			}
			child.Children = append(child.Children, entry)
		}
		node.Children = append(node.Children, child)
	}
	return node, nil
}

// geometryCanAbbreviate 判断子路径列表是否全部采用默认填充与描边标志，校验深度与上限但不重复扣减节点工作量
// 入参: figures 子路径切片, depth 节点深度
// 返回: bool 是否可缩写编码, error 深度、复杂度或取消错误
func (p *pageEncoder) geometryCanAbbreviate(figures []GeometryFigure, depth int) (bool, error) {
	if depth > p.limits.MaxXMLDepth {
		return false, fmt.Errorf("%w: page encoding complexity", ErrLimit)
	}
	scanned := 0
	remaining := p.limits.MaxXMLNodes - p.work
	for _, figure := range figures {
		if err := checkContext(p.ctx); err != nil {
			return false, err
		}
		scanned++
		if scanned > remaining {
			return false, fmt.Errorf("%w: page encoding complexity", ErrLimit)
		}
		if !figure.IsFilled {
			return false, nil
		}
		for _, segment := range figure.Segments {
			if err := checkContext(p.ctx); err != nil {
				return false, err
			}
			scanned++
			if scanned > remaining {
				return false, fmt.Errorf("%w: page encoding complexity", ErrLimit)
			}
			if !segment.IsStroked {
				return false, nil
			}
		}
	}
	return true, nil
}

// geometrySegment 编码单个显式段，保留段级描边标志及圆弧方向
// 入参: value 路径段, depth 段节点深度
// 返回: *xmlElement 段元素, error 类型或预算错误
func (p *pageEncoder) geometrySegment(value GeometrySegment, depth int) (*xmlElement, error) {
	if !finite2(value.Point.X, value.Point.Y) {
		return nil, fmt.Errorf("%w: non-finite geometry point", ErrInvalid)
	}
	name := ""
	p.scratch = p.scratch[:0]
	switch value.Kind {
	case GeometryLine:
		name = "PolyLineSegment"
		p.scratch = appendPoint(p.scratch, value.Point)
	case GeometryCubic:
		if !finite4(value.Control1.X, value.Control1.Y, value.Control2.X, value.Control2.Y) {
			return nil, fmt.Errorf("%w: non-finite geometry control point", ErrInvalid)
		}
		name = "PolyBezierSegment"
		p.scratch = appendPoint(p.scratch, value.Control1)
		p.scratch = append(p.scratch, ' ')
		p.scratch = appendPoint(p.scratch, value.Control2)
		p.scratch = append(p.scratch, ' ')
		p.scratch = appendPoint(p.scratch, value.Point)
	case GeometryQuadratic:
		if !finite2(value.Control1.X, value.Control1.Y) {
			return nil, fmt.Errorf("%w: non-finite geometry control point", ErrInvalid)
		}
		name = "PolyQuadraticBezierSegment"
		p.scratch = appendPoint(p.scratch, value.Control1)
		p.scratch = append(p.scratch, ' ')
		p.scratch = appendPoint(p.scratch, value.Point)
	case GeometryArc:
		if !finite3(value.RadiusX, value.RadiusY, value.RotationAngle) || value.RadiusX < 0 || value.RadiusY < 0 {
			return nil, fmt.Errorf("%w: invalid geometry arc parameters", ErrInvalid)
		}
		name = "ArcSegment"
	default:
		return nil, fmt.Errorf("%w: unknown geometry segment", ErrInvalid)
	}
	node, err := p.node(name, depth)
	if err != nil {
		return nil, err
	}
	if err := p.attr(node, "IsStroked", strconv.FormatBool(value.IsStroked)); err != nil {
		return nil, err
	}
	if value.Kind != GeometryArc {
		return node, p.attr(node, "Points", string(p.scratch))
	}
	sweep := "Counterclockwise"
	if value.SweepClockwise {
		sweep = "Clockwise"
	}
	if err := p.attr(node, "Point", encodePoint(value.Point)); err != nil {
		return nil, err
	}
	p.scratch = appendNumber(p.scratch[:0], value.RadiusX)
	p.scratch = append(p.scratch, ',')
	p.scratch = appendNumber(p.scratch, value.RadiusY)
	if err := p.attr(node, "Size", string(p.scratch)); err != nil {
		return nil, err
	}
	if err := p.attr(node, "RotationAngle", encodeNumber(value.RotationAngle)); err != nil {
		return nil, err
	}
	if err := p.attr(node, "IsLargeArc", strconv.FormatBool(value.IsLargeArc)); err != nil {
		return nil, err
	}
	if err := p.attr(node, "SweepDirection", sweep); err != nil {
		return nil, err
	}
	return node, nil
}

// interleavePriorities 计算交错写出优先级，将流式前置元数据、签名、票据及文档目录部件置于普通部件之前
// 入参: ctx 取消Context
// 返回: map[string]int 优先级, error 部件类型、票据引用或取消错误
func (r *Reader) interleavePriorities(ctx context.Context) (map[string]int, error) {
	priority := map[string]int{strings.ToLower(opcTypesName): 7, "/_rels/.rels": 6}
	discardMedia := fixedContentType("discard-control")
	for key, entry := range r.pkg.parts {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		if key == strings.ToLower(opcTypesName) || r.pkg.isSkippedUntypedPart(entry.name, r.pkg.warning != nil) {
			continue
		}
		media, err := r.pkg.contentType(entry.name)
		if err != nil {
			return nil, err
		}
		lower := strings.ToLower(media)
		if lower == discardMedia {
			priority[key] = max(priority[key], 5)
		} else if slices.Contains([]string{opcSignatureOriginType, opcSignatureType, opcCertificateType}, lower) {
			priority[key] = max(priority[key], 4)
			relKey := strings.ToLower(createdRelationshipPart(entry.name))
			priority[relKey] = max(priority[relKey], 4)
		}
	}
	rootRels, err := r.pkg.relationshipsContext(ctx, "/")
	if err != nil {
		return nil, err
	}
	target, err := discardControlTarget(rootRels, r.format)
	if err != nil {
		return nil, err
	}
	if target != "" {
		key := strings.ToLower(target)
		if _, exists := r.pkg.parts[key]; !exists {
			return nil, fmt.Errorf("%w: discard control part %q missing", ErrInvalid, target)
		}
		if _, err := r.pkg.contentType(target); err != nil {
			return nil, err
		}
		priority[key] = max(priority[key], 5)
	}
	seqKey := strings.ToLower(r.sequence)
	priority[seqKey] = max(priority[seqKey], 2)
	seqRelKey := strings.ToLower(createdRelationshipPart(r.sequence))
	priority[seqRelKey] = max(priority[seqRelKey], 2)
	owners := []string{r.sequence}
	for _, document := range r.documents {
		docKey := strings.ToLower(document.Part)
		priority[docKey] = max(priority[docKey], 1)
		docRelKey := strings.ToLower(createdRelationshipPart(document.Part))
		priority[docRelKey] = max(priority[docRelKey], 1)
		owners = append(owners, document.Part)
		for _, page := range document.Pages {
			owners = append(owners, page.Part)
		}
	}
	for _, owner := range owners {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		relations, err := r.pkg.relationshipsContext(ctx, owner)
		if err != nil {
			return nil, err
		}
		for _, relation := range relations {
			if relation.Type != formatNamespace(r.format)+"/printticket" {
				continue
			}
			if relation.TargetMode == TargetModeExternal {
				return nil, fmt.Errorf("%w: external interleaved PrintTicket", ErrInvalid)
			}
			target, err := resolvePart(owner, relation.Target)
			if err != nil {
				return nil, err
			}
			key := strings.ToLower(target)
			if _, exists := r.pkg.parts[key]; !exists {
				return nil, fmt.Errorf("%w: missing interleaved PrintTicket %s", ErrInvalid, target)
			}
			if _, err := r.pkg.contentType(target); err != nil {
				return nil, err
			}
			priority[key] = max(priority[key], 3)
		}
	}
	return priority, nil
}

// reset 清空候选长度并更新载荷上限，保留本次写出已分配的缓冲容量
// 入参: limit 本条目的候选字节上限
func (b *compressionBuffer) reset(limit int) {
	b.Buffer.Reset()
	b.limit = limit
}

// writeInterleaved 校验输入与分片计划后按有界窗口交错写出分片，复用首条目元数据与首片增长提示
// 入参: ctx 取消Context, output 输出流, options 已校验分片参数
// 返回: int64 实际写出字节数, error 输入、计划、压缩、取消或输出错误
func (r *Reader) writeInterleaved(ctx context.Context, output io.Writer, options WriteOptions) (int64, error) {
	if _, err := r.pkg.validateAllZIPLocals(ctx); err != nil {
		return 0, err
	}
	plan, err := r.interleavePlan(ctx, options)
	if err != nil {
		return 0, err
	}
	copyBufHolder := acquireWriteCopyBuf()
	defer releaseWriteCopyBuf(copyBufHolder)
	buffer := *copyBufHolder
	for i, file := range r.pkg.files {
		if _, err := writeEntryHeader(file, CompressionDeflate); err != nil {
			return 0, err
		}
		if err := validateWriteEntry(r.pkg, file, r.pkg.fileRec(i), buffer, ctx); err != nil {
			return 0, err
		}
	}
	var maximum uint64
	for _, part := range plan {
		maximum = max(maximum, min(uint64(options.InterleaveBytes), part.remaining))
	}
	payload := make([]byte, int(maximum))
	counted := packageOutput{writer: output, context: ctx, limit: options.MaxBytes}
	archive := newZIPMetadataWriter(&counted, ctx)
	defer archive.release()
	if err := archive.SetComment(r.pkg.comment); err != nil {
		return 0, err
	}
	var compressor *gfxgo.FlateWriter
	if options.Compression == CompressionOptimize {
		compressor = gfxgo.AcquireFlateWriter(io.Discard, gfxgo.FlateBestCompression)
		defer gfxgo.ReleaseFlateWriter(compressor)
	}
	defer func() {
		for _, part := range plan {
			if part.input != nil {
				_ = part.input.Close()
			}
		}
	}()
	var candidate compressionBuffer
	for start := 0; start < len(plan); {
		end := min(len(plan), start+interleaveActiveParts)
		if plan[start].priority != 0 {
			end = start + 1
		}
		remaining := end - start
		for remaining > 0 {
			for _, part := range plan[start:end] {
				if part.done {
					continue
				}
				if err := checkContext(ctx); err != nil {
					return counted.count, err
				}
				if part.input == nil {
					part.input, err = r.pkg.openPartStream(ctx, part.key, PartReadOptions{MaxBytes: r.limits.MaxPartBytes})
					if err != nil {
						return counted.count, err
					}
				}
				count := int(min(uint64(options.InterleaveBytes), part.remaining))
				if _, err := io.ReadFull(part.input, payload[:count]); err != nil {
					return counted.count, err
				}
				part.remaining -= uint64(count)
				last := part.remaining == 0
				if last {
					var extra [1]byte
					if n, err := part.input.Read(extra[:]); n != 0 || err != io.EOF {
						if err != nil && err != io.EOF {
							return counted.count, err
						}
						return counted.count, &PartError{Part: r.pkg.parts[part.key].name, Err: fmt.Errorf("%w: interleaved source ending", ErrInvalid)}
					}
					if err := part.input.Close(); err != nil {
						return counted.count, err
					}
					part.input = nil
				}
				header := interleavePieceHeader(part, part.index, last)
				if err := writeZIPBufferEntry(ctx, archive, header, payload[:count], options.Compression, compressor, &candidate, buffer); err != nil {
					return counted.count, err
				}
				part.index++
				if last {
					part.done = true
					remaining--
				}
			}
		}
		start = end
	}
	return counted.count, archive.Close()
}

// interleavePlan 检查完整输出分片数及名称，再安排元数据优先级和调用方指定的普通部件顺序
// 入参: ctx 取消Context, options 分片大小及部件顺序参数
// 返回: []*interleavePart 独立输出状态, error 部件、名称、数量或取消错误
func (r *Reader) interleavePlan(ctx context.Context, options WriteOptions) ([]*interleavePart, error) {
	priority, err := r.interleavePriorities(ctx)
	if err != nil {
		return nil, err
	}
	if len(options.PartOrder) > r.limits.MaxPartCount {
		return nil, fmt.Errorf("%w: interleaved part order count", ErrLimit)
	}
	order := make(map[string]int)
	for index, name := range options.PartOrder {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		part, err := opcPartName(name)
		if err != nil {
			return nil, err
		}
		key := strings.ToLower(part)
		entry, exists := r.pkg.parts[key]
		if !exists {
			return nil, fmt.Errorf("%w: interleaved order part %s missing", ErrInvalid, part)
		}
		if key != strings.ToLower(opcTypesName) {
			if _, err := r.pkg.contentType(entry.name); err != nil {
				return nil, err
			}
		}
		if _, duplicate := order[key]; duplicate {
			return nil, fmt.Errorf("%w: interleaved order part %s repeated", ErrInvalid, part)
		}
		order[key] = index
	}
	var plan []*interleavePart
	var entries uint64
	for _, key := range slices.Sorted(maps.Keys(r.pkg.parts)) {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		entry := r.pkg.parts[key]
		if r.pkg.isSkippedUntypedPart(entry.name, r.pkg.warning != nil) {
			continue
		}
		size, err := r.pkg.partSize(key)
		if err != nil {
			return nil, err
		}
		limit := min(r.limits.MaxPartBytes, r.limits.MaxPackageBytes)
		if opcRelationshipName(entry.name) || key == strings.ToLower(opcTypesName) {
			limit = min(limit, r.limits.MaxMetadataBytes)
		}
		if size > uint64(limit) {
			return nil, &PartError{Part: entry.name, Err: fmt.Errorf("%w: interleaved logical part bytes", ErrLimit)}
		}
		count := uint64(1)
		if size != 0 {
			count += (size - 1) / uint64(options.InterleaveBytes)
		}
		maxEntries := uint64(streamMaxPhysicalEntries(r.limits.MaxPartCount))
		if count > maxEntries-entries {
			return nil, fmt.Errorf("%w: interleaved ZIP entry count", ErrLimit)
		}
		entries += count
		var first zip.FileHeader
		if r.pkg.memory {
			first = r.pkg.memoryItems(key)[0].header
		} else {
			first = entry.firstFile().FileHeader
		}
		header, err := writeEntryHeader(&zip.File{FileHeader: first}, CompressionDeflate)
		if err != nil {
			return nil, err
		}
		header.Name = strings.TrimPrefix(entry.name, "/")
		part := &interleavePart{key: key, header: header, remaining: size, priority: priority[key]}
		last := interleavePieceHeader(part, int(count-1), true)
		firstPiece := interleavePieceHeader(part, 0, count == 1)
		if err := validateZIPMetadata(len(firstPiece.Name), len(firstPiece.Extra), len(firstPiece.Comment)); err != nil {
			return nil, err
		}
		if err := validateZIPMetadata(len(last.Name), len(last.Extra), len(last.Comment)); err != nil {
			return nil, err
		}
		plan = append(plan, part)
	}
	slices.SortStableFunc(plan, func(a, b *interleavePart) int {
		if a.priority != b.priority {
			return b.priority - a.priority
		}
		left, first := order[a.key]
		right, second := order[b.key]
		if first != second {
			if first {
				return -1
			}
			return 1
		}
		if first && left != right {
			return left - right
		}
		return strings.Compare(a.key, b.key)
	})
	return plan, checkContext(ctx)
}

// writeMemory 写出内存包，保留未修改条目的元数据与分片，Original沿用导入压缩方法且新条目采用Deflate
// 入参: ctx 取消Context, output 输出流, options 已校验的写出选项
// 返回: int64 实际写出字节数, error 取消、压缩或输出错误
func (r *Reader) writeMemory(ctx context.Context, output io.Writer, options WriteOptions) (int64, error) {
	keys := make([]string, 0, len(r.pkg.parts))
	for key, entry := range r.pkg.parts {
		if entry.hasData {
			keys = append(keys, key)
		}
	}
	slices.Sort(keys)
	type memoryWriteItem struct {
		key    string
		header zip.FileHeader
		start  int
		end    int
	}
	planned := make([]memoryWriteItem, 0, len(keys))
	count := 0
	for _, key := range keys {
		if err := checkContext(ctx); err != nil {
			return 0, err
		}
		items := r.pkg.memoryItems(key)
		if len(items) > r.limits.MaxPartCount-count {
			return 0, fmt.Errorf("%w: output ZIP entry count", ErrLimit)
		}
		count += len(items)
		for _, item := range items {
			header, err := writeEntryHeader(&zip.File{FileHeader: item.header}, options.Compression)
			if err != nil {
				return 0, err
			}
			planned = append(planned, memoryWriteItem{key: key, header: header, start: item.start, end: item.end})
		}
	}
	counted := packageOutput{writer: output, context: ctx, limit: options.MaxBytes}
	archive := newZIPMetadataWriter(&counted, ctx)
	defer archive.release()
	if err := archive.SetComment(r.pkg.comment); err != nil {
		return 0, err
	}
	copyBufHolder := acquireWriteCopyBuf()
	defer releaseWriteCopyBuf(copyBufHolder)
	buffer := *copyBufHolder
	var optimizer *gfxgo.FlateWriter
	var candidate compressionBuffer
	if options.Compression == CompressionOptimize {
		optimizer = gfxgo.AcquireFlateWriter(io.Discard, gfxgo.FlateBestCompression)
		defer gfxgo.ReleaseFlateWriter(optimizer)
	}
	for _, item := range planned {
		if err := checkContext(ctx); err != nil {
			return counted.count, err
		}
		data := r.pkg.parts[item.key].data[item.start:item.end]
		if err := writeZIPBufferEntry(ctx, archive, item.header, data, options.Compression, optimizer, &candidate, buffer); err != nil {
			return counted.count, err
		}
	}
	return counted.count, archive.Close()
}

// memoryItems 为未修改部件沿用原物理条目，修改后的部件以完整条目写出
// 入参: key 内存部件索引
// 返回: []packageItem 输出条目及数据范围
func (p *packageReader) memoryItems(key string) []packageItem {
	entry := p.parts[key]
	data := entry.data
	old, exists := p.original[key]
	if exists && old.name == entry.name && len(old.items) != 0 && bytes.Equal(old.data, data) {
		return old.items
	}
	header := zip.FileHeader{Name: strings.TrimPrefix(entry.name, "/"), Method: zip.Deflate}
	if exists && len(old.items) == 1 {
		header = old.items[0].header
		header.Name = strings.TrimPrefix(entry.name, "/")
	}
	return []packageItem{{header: header, end: len(data)}}
}

// init 惰性初始化零值登记表的底层映射
func (r *partNameRegistry) init() {
	if r.names == nil {
		r.names = make(map[string]bool)
	}
	if r.parents == nil {
		r.parents = make(map[string]int)
	}
}

// clone 复制独立的部件名称与祖先计数登记表，用于事务回滚快照
// 返回: partNameRegistry 独立副本
func (r *partNameRegistry) clone() partNameRegistry {
	return partNameRegistry{names: maps.Clone(r.names), parents: maps.Clone(r.parents)}
}

// count 返回当前已登记的逻辑部件名称总数
// 返回: int 名称数量
func (r *partNameRegistry) count() int {
	return len(r.names)
}

// has 判断已规范化部件名称是否已被占用
// 入参: part 规范化部件URI
// 返回: bool 是否已登记
func (r *partNameRegistry) has(part string) bool {
	return r.names[strings.ToLower(part)]
}

// hasKey 按已小写部件键判断是否已被占用，避免调用方重复小写转换
// 入参: key 小写部件键
// 返回: bool 是否已登记
func (r *partNameRegistry) hasKey(key string) bool {
	return r.names[key]
}

// available 检查部件名称及其祖先、后代路径是否均未被占用，强制遵守OPC M1.11派生路径约束
// 入参: part 已规范化部件URI
// 返回: error 同名或派生路径冲突错误
func (r *partNameRegistry) available(part string) error {
	return r.availableKey(strings.ToLower(part), part)
}

// availableKey 按已小写部件键检查同名及祖先、后代路径冲突，避免重复分配小写字符串
// 入参: key 小写部件键, part 原始规范化部件URI
// 返回: error 同名或派生路径冲突错误
func (r *partNameRegistry) availableKey(key, part string) error {
	if r.names[key] || r.parents[key] != 0 {
		return fmt.Errorf("%w: part name collision %s", ErrInvalid, part)
	}
	for slash := strings.LastIndexByte(key, '/'); slash > 0; slash = strings.LastIndexByte(key[:slash], '/') {
		if r.names[key[:slash]] {
			return fmt.Errorf("%w: derived part name %s", ErrInvalid, part)
		}
	}
	return nil
}

// register 幂等登记部件名称并递增全部祖先路径占用计数
// 入参: part 已规范化部件URI
func (r *partNameRegistry) register(part string) {
	r.registerKey(strings.ToLower(part))
}

// registerKey 按已小写部件键幂等登记并递增全部祖先路径占用计数，避免重复小写转换
// 入参: key 小写部件键
func (r *partNameRegistry) registerKey(key string) {
	r.init()
	if r.names[key] {
		return
	}
	r.names[key] = true
	for slash := strings.LastIndexByte(key, '/'); slash > 0; slash = strings.LastIndexByte(key[:slash], '/') {
		r.parents[key[:slash]]++
	}
}

// unregister 幂等撤销部件名称并递减全部祖先路径占用计数
// 入参: part 已规范化部件URI
func (r *partNameRegistry) unregister(part string) {
	key := strings.ToLower(part)
	if !r.names[key] {
		return
	}
	delete(r.names, key)
	for slash := strings.LastIndexByte(key, '/'); slash > 0; slash = strings.LastIndexByte(key[:slash], '/') {
		parent := key[:slash]
		if r.parents[parent] <= 1 {
			delete(r.parents, parent)
		} else {
			r.parents[parent]--
		}
	}
}

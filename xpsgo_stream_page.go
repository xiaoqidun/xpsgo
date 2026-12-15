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
	"archive/zip"
	"context"
	"crypto"
	"encoding/xml"
	"errors"
	"fmt"
	"image"
	"io"
	"io/fs"
	"maps"
	"math"
	"math/big"
	"slices"
	"strings"
	"sync"
)

// StreamPage 表示前向流读取中资源已就绪的临时页面视图，Index为零基全局页号，DocumentPart为所属文档URI
// Page、PageHeader、Walk、WalkPrint、Font、Image、ImageInfo、DecodeImageRows、ReadPart、ColorProfile、ColorProfileFrom、StoryFragments、Resources、Relationships、ThumbnailParts、Thumbnail、ResolveColor、ResolveColorFrom、ResolveGradientStops、NewColorResolver、PrintTicketHierarchy、PrintSettings、PrintColorPlan、PrintLayout、CoreProperties、CorePropertiesWithOptions、DocumentStructure、Render、RenderDevice、RenderElement、RenderElementMapped、RenderBrushTile与RenderBrushTileWithState仅在OnPage回调期间可用
// 回调结束后视图自动关闭，返回的页面数据、资源及图像独立于视图；Read或ConsumeStream成功前均为临时结果
type StreamPage struct {
	Index        int
	DocumentPart string
	Reference    PageReference
	streamReaderView
}

// StreamPrintWalkOptions 设置流式单页打印遍历的基础票据、物理介质、票据解析预算与未支持Feature忽略策略
type StreamPrintWalkOptions struct {
	Defaults                  *PrintSettings
	Media                     PrintMedia
	Settings                  PrintSettingsOptions
	IgnoreUnsupportedFeatures bool
}

// streamReaderView 为流式页面与流式纸张视图提供共享的视图锁校验、Context合并与只读阅读器访问能力
type streamReaderView struct {
	view *streamPageView
}

// streamPageView 保存临时流式视图的生命周期锁、关闭标记、只读阅读器、方言、页号、文档位置、模式、资源清单、读取进度、签名验证状态、未完流标志、所属流状态、单页解析缓存与流取消Context
type streamPageView struct {
	mu                sync.RWMutex
	closed            bool
	reader            *Reader
	owner             *streamPackage
	format            Format
	mode              PrintStreamMode
	index             int
	documentIndex     int
	pageIndex         int
	resources         []string
	progress          StreamProgress
	signaturePolicy   PrintSignaturePolicy
	sigVerified       bool
	sigVerifiedPolicy PrintSignaturePolicy
	sigVerifiedOpts   *PrintSignatureOptions
	streamIncomplete  bool
	context           context.Context
	pageMu            sync.Mutex
	parsedPage        *Page
	parsedPageArena   *sceneArena
	parsedPageShared  bool
	parsedHeader      *PageHeader
}

// streamPartialPage 保存跨分片解析的页面标记与已校验根内容
type streamPartialPage struct {
	root     *xmlElement
	stack    []*xmlElement
	texts    [][]byte
	names    map[string]bool
	children int
	closed   bool
	deferred bool
}

// streamPartialLayout 保存固定序列或文档的已闭合引用，只保留当前直接子树及必要的索引状态
type streamPartialLayout struct {
	root       *xmlElement
	stack      []*xmlElement
	texts      [][]byte
	documents  []string
	pages      []PageReference
	references map[string]bool
	names      map[string]bool
	closed     bool
	deferred   bool
}

// streamPartialRelationships 保存已闭合的OPC关系和部件内ID，不把关系前缀登记为完整部件
type streamPartialRelationships struct {
	root     *xmlElement
	stack    []*xmlElement
	texts    [][]byte
	items    []Relationship
	ids      map[string]bool
	discards map[string]int
	fixed    bool
	closed   bool
	deferred bool
}

// StreamPlanPage 描述输入到流式拼版器的单个源页面序号、归属文档、物理尺寸、可选盒边界及可选页级打印设置
// PageIndex为零基全局页序号，DocumentIndex为零基文档序号，DocumentPageIndex为零基文档内页序号
// Width与Height采用XPS标准的1/96英寸单位，Settings可为已合并页级设置或相对作业默认的增量设置，nil沿用作业默认设置
type StreamPlanPage struct {
	PageIndex         int
	DocumentIndex     int
	DocumentPageIndex int
	Width             float64
	Height            float64
	ContentBox        Rect
	BleedBox          Rect
	HasContentBox     bool
	HasBleedBox       bool
	Settings          *PrintSettings
}

// StreamPrintSummary 汇总流式打印拼版或消费完成后的作业装订、各文档装订、非致命诊断与可选数字签名报告
type StreamPrintSummary struct {
	JobFinishing      PrintFinishing
	DocumentFinishing []PrintFinishing
	Diagnostics       []Diagnostic
	Signatures        *PrintSignatureReport
}

// StreamPrintOptions 设置前向流式有界窗口拼版消费的读取参数、打印计划参数、常驻锁定部件列表、物理纸张回调与完流汇总回调
// Stream配置输入存储、内存配额与票据等待策略，OnPage非nil时在拼版前按页序交付页面视图；Plan配置默认票据、物理介质、预算与忽略策略
// PinParts指定流式消费全程保持引用计数锁定的包内部件URI列表，防止外部水印字体等资源被自动丢弃或提前回收
// OnSheet在窗口凑满物理纸张时实时交付临时纸张视图，回调返回后自动释放不再被窗口引用的页面与资源存储
// OnComplete在全部纸张交付完毕后触发，提供与Reader.PrintPlan等价的装订意图、去重诊断及数字签名报告
// 若有效票据要求逆序、小册子、逐份多副本、非单调页范围或非Ignore签名策略，则在完整接收流后于收尾阶段统一编排或验签交付OnSheet
type StreamPrintOptions struct {
	Stream     StreamReadOptions
	Plan       PrintPlanOptions
	PinParts   []string
	OnSheet    func(context.Context, *StreamPrintSheet) error
	OnComplete func(context.Context, StreamPrintSummary) error
}

// StreamPrintSheet 表示前向流式拼版消费中窗口资源已就绪的临时物理纸张视图，Index为零基纸张序号
// WalkPrintSide、RenderPrintSide、RenderPrintSideDevice、Font、Image、ImageInfo、DecodeImageRows、ReadPart、ColorProfile、ColorProfileFrom、ResolveColor、ResolveColorFrom、ResolveGradientStops、NewColorResolver、RenderElement、RenderElementMapped与RenderBrushTileWithState仅在OnSheet回调期间可用
// 回调结束后视图自动关闭并回收不再被后续窗口引用的源页面存储，ConsumeStreamPrintPlan成功返回前均为临时结果
type StreamPrintSheet struct {
	Index int
	Sheet PrintSheet
	streamReaderView
}

// streamPendingSheet 保存因等待晚到票据包内ICC部件或完流数字签名校验而暂缓交付的物理纸张与待到达键集合
type streamPendingSheet struct {
	sheet    PrintSheet
	waitKeys map[string]bool
	waitSig  bool
	pinKeys  []string
}

// streamPrintCoordinator 协调前向流页面到达、有界窗口页资源锁定、晚到票据ICC等待、延迟签名验签、StreamPrintPlanner编排与及时内存回收
type streamPrintCoordinator struct {
	planOptions       PrintPlanOptions
	onSheet           func(context.Context, *StreamPrintSheet) error
	onComplete        func(context.Context, StreamPrintSummary) error
	planner           *StreamPrintPlanner
	owner             *streamPackage
	lastDoc           int
	sheetIndex        int
	sigPolicy         PrintSignaturePolicy
	sigReport         *PrintSignatureReport
	sigVerified       bool
	sigVerifiedPolicy PrintSignaturePolicy
	sigVerifiedOpts   *PrintSignatureOptions
	pinnedByPage      map[int][]string
	pendingSheets     []streamPendingSheet
	warnFlush         func()
}

// streamDocumentConfig 保存单个文档在当前作业基线上合并后的有效打印设置与编排参数
type streamDocumentConfig struct {
	settings       *PrintSettings
	docFinishing   PrintFinishing
	finishing      PrintFinishing
	copies         int
	collated       bool
	nup            int
	direction      string
	duplex         PrintDuplex
	manual         bool
	hasDuplex      bool
	separate       bool
	separateCopies bool
	pageRanges     string
	hasPageRanges  bool
	rangeSpans     []printPageRangeSpan
	sheetCopies    int
	needsBuffer    bool
}

// streamBufferedDocument 保存随机访问模式下按文档分组缓冲的已选中轻量页面稀疏映射、原始页数与文档级编排配置
type streamBufferedDocument struct {
	documentIndex int
	config        streamDocumentConfig
	pageCount     int
	pages         map[int]printPlanPage
}

// StreamPrintPlanner 基于PrintSchema语义提供纯前向直通、滑动窗口与随机访问回退的流式拼版规划器
// 直通或滑动窗口模式下攒满单张物理纸张即刻产出PrintSheet并清空窗口内存，逆序、小册子、逐份多副本或非单调页范围在Flush或文档边界统一编排输出
type StreamPrintPlanner struct {
	capability         PrintStreamCapability
	options            PrintPlanOptions
	settings           printSettingsConfig
	jobSettings        *PrintSettings
	jobFinishing       PrintFinishing
	docFinishings      []PrintFinishing
	diagnostics        []Diagnostic
	diagnosticSeen     map[Diagnostic]struct{}
	jobCopies          int
	jobCollated        bool
	reverseOrder       bool
	jobNUp             int
	jobDirection       string
	jobDuplex          PrintDuplex
	jobManual          bool
	jobHasDuplex       bool
	defaultDoc         streamDocumentConfig
	activeDoc          streamDocumentConfig
	activeDocSet       bool
	activeDocIndex     int
	activeDocPages     map[int]printPlanPage
	activeDocPageCount int
	readySheets        []PrintSheet
	seenDocs           map[int]bool
	builder            printPlanBuilder
	batch              PrintPlan
	packer             printSheetPacker
	docPageCount       int
	docExplicitPageIdx bool
	totalPushed        int
	bufferedDocs       []streamBufferedDocument
	flushed            bool
}

// DocumentIndex 返回当前页面所属文档在固定文档序列中的零基序号，无效或未初始化返回-1
// 返回: int 零基文档序号
func (p *StreamPage) DocumentIndex() int {
	if p == nil || p.view == nil {
		return -1
	}
	return p.view.documentIndex
}

// PageIndex 返回当前页面在所属文档中的零基页序号，无效或未初始化返回-1
// 返回: int 零基文档内页序号
func (p *StreamPage) PageIndex() int {
	if p == nil || p.view == nil {
		return -1
	}
	return p.view.pageIndex
}

// Part 返回当前页面的规范部件URI，接收者为nil返回空字符串
// 返回: string 页面部件URI
func (p *StreamPage) Part() string {
	if p == nil {
		return ""
	}
	return p.Reference.Part
}

// Format 返回当前文档的XPS或OpenXPS方言，无效或未初始化返回FormatUnknown
// 返回: Format 文档方言
func (p *StreamPage) Format() Format {
	if p == nil || p.view == nil {
		return FormatUnknown
	}
	return p.view.format
}

// Progress 返回交付当前页面时的流式读取字节数、已交付页数、已发现页数与已完结文档数快照
// 返回: StreamProgress 当前流式消费进度快照
func (p *StreamPage) Progress() StreamProgress {
	if p == nil || p.view == nil {
		return StreamProgress{}
	}
	return p.view.progress
}

// PageHeader 仅读取当前临时页FixedPage根标签属性返回页面尺寸、裁剪区域、语言、名称与诊断，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context
// 返回: *PageHeader 轻量页面头信息, error 状态、媒体类型、XML、取消或关闭错误
func (p *StreamPage) PageHeader(ctx context.Context) (*PageHeader, error) {
	r, headerCtx, release, err := p.lockReader(ctx)
	if err != nil {
		return nil, err
	}
	defer release()
	return p.pageHeaderModel(r, headerCtx)
}

// ResolveColorFrom 以指定基准部件解析sRGB、scRGB及含ICC配置的ContextColor，支持远程资源字典相对ICC引用，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, basePart 基准部件URI，空值回退为包根, value 待解析颜色, options 色彩解析选项，nil采用默认值
// 返回: ResolvedColor 解析后的多空间颜色结果, error 参数、部件、配置、转换、取消或关闭错误
func (v *streamReaderView) ResolveColorFrom(ctx context.Context, basePart string, value Color, options *ColorResolveOptions) (ResolvedColor, error) {
	r, colorCtx, cleanup, err := v.prepareCall(ctx)
	if err != nil {
		return ResolvedColor{}, err
	}
	defer cleanup()
	if basePart == "" {
		basePart = "/"
	}
	return r.ResolveColor(colorCtx, basePart, value, options)
}

// ColorProfileFrom 以指定基准部件解析URI并读取已到达ICC配置部件原始字节，支持远程资源字典相对ICC引用，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, basePart 基准部件URI，空值回退为包根, profileURI 相对或包根ICC配置URI
// 返回: []byte 独立ICC配置字节, error URI、类型、不存在、预算、取消或关闭错误
func (v *streamReaderView) ColorProfileFrom(ctx context.Context, basePart, profileURI string) ([]byte, error) {
	if v == nil {
		return nil, ErrClosed
	}
	if basePart == "" {
		basePart = "/"
	}
	return v.colorProfile(ctx, basePart, profileURI)
}

// Page 解析当前临时页面及资源绑定，不访问未到达部件或外部地址
// 未指定Context时沿用流读取Context并同时响应两者取消信号，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context
// 返回: *Page 独立页面内容, error 解析、资源、预算、取消或关闭错误
func (p *StreamPage) Page(ctx context.Context) (*Page, error) {
	r, pageCtx, release, err := p.lockReader(ctx)
	if err != nil {
		return nil, err
	}
	defer release()
	p.view.pageMu.Lock()
	if p.view.parsedPage != nil && !p.view.parsedPageShared && p.view.parsedPageArena == nil {
		cached := p.view.parsedPage
		if p.view.parsedHeader == nil {
			p.view.parsedHeader = pageHeaderFromPage(cached)
		}
		p.view.parsedPage = nil
		p.view.pageMu.Unlock()
		return cached, nil
	}
	p.view.pageMu.Unlock()
	return r.readPageSceneLoaders(p.view.index, false, nil, nil, pageCtx)
}

// PrintTicketHierarchy 按作业、文档及页面顺序读取当前临时页关联的PrintTicket链，省略未关联层级
// 未指定Context时沿用流读取Context并同时响应两者取消信号，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context
// 返回: []PrintTicket 独立票据数据, error 关联、读取、资源、取消或关闭错误
func (p *StreamPage) PrintTicketHierarchy(ctx context.Context) ([]PrintTicket, error) {
	r, ticketCtx, release, err := p.lockReader(ctx)
	if err != nil {
		return nil, err
	}
	defer release()
	return r.streamPrintTicketHierarchy(ticketCtx, p.view.index, r.limits)
}

// Walk 在前向读取回调期间按严格绘制顺序遍历当前临时页面场景
// 回调期间不持有阅读器读锁，允许回调安全调用Font或Image读取已到达资源；回调完成后返回ErrClosed
// 回调交付的所有事件指针、切片及底层数据仅在当前回调返回前只读有效，不得修改且不得在回调返回后保留任何指针或切片引用（如需跨回调保留请自行深拷贝）
// 入参: ctx 取消Context，nil沿用流读取Context, visitor 事件回调集合, options 遍历选项，nil采用默认值
// 返回: error 页面读取、参数、资源上限、取消、关闭或回调返回的错误
func (p *StreamPage) Walk(ctx context.Context, visitor *SceneVisitor, options *WalkOptions) error {
	r, walkCtx, cleanup, err := p.prepareCall(ctx)
	if err != nil {
		return err
	}
	defer cleanup()
	config, err := r.walkConfig(options)
	if err != nil {
		return err
	}
	if config.limits == r.limits {
		p.view.pageMu.Lock()
		cached := p.view.parsedPage
		if cached != nil {
			p.view.parsedPageShared = true
		}
		p.view.pageMu.Unlock()
		if cached != nil {
			return r.walkPageModel(walkCtx, cached, p.view.index, p.view.documentIndex, p.view.pageIndex, visitor, config)
		}
	}
	return r.Walk(walkCtx, p.view.index, visitor, options)
}

// Font 在前向读取回调期间相对当前页解析URI并读取解混淆后的已到达字体资源，支持#index集合索引
// 未指定Context时沿用流读取Context并同时响应两者取消信号，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, fontURI 相对或包根字体URI，可附#index集合索引
// 返回: *FontResource 独立只读字体资源, error URI、读取、格式、取消或关闭错误
func (p *StreamPage) Font(ctx context.Context, fontURI string) (*FontResource, error) {
	r, fontCtx, cleanup, err := p.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	partURI, collectionIndex, hasCollectionIndex, err := ParseFontURI(strings.Trim(fontURI, " \t\r\n"))
	if err != nil {
		return nil, err
	}
	part, err := resolvePart(p.Reference.Part, partURI)
	if err != nil {
		return nil, err
	}
	resolved := part
	if hasCollectionIndex {
		resolved = fmt.Sprintf("%s#%d", part, collectionIndex)
	}
	return r.Font(fontCtx, resolved)
}

// ResolveGlyphsOutlines 在前向读取回调期间按需解析单行字形事件的矢量轮廓列表，复用流式阅读器字体与轮廓缓存
// 入参: ctx 取消Context，nil沿用流读取Context, event Walk回调交付的字形绘制事件
// 返回: []*Geometry 只读轮廓视图切片, error 参数、字体、纯位图无矢量轮廓、限额、取消或关闭错误
func (p *StreamPage) ResolveGlyphsOutlines(ctx context.Context, event WalkGlyphsEvent) ([]*Geometry, error) {
	r, outlineCtx, cleanup, err := p.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	if event.State.PagePart == "" {
		event.State.PagePart = p.Reference.Part
	}
	return r.ResolveGlyphsOutlines(outlineCtx, event)
}

// Image 在前向读取回调期间相对当前页或包根解析URI并读取已到达图像资源，不访问未到达部件
// 未指定Context时沿用流读取Context并同时响应两者取消信号，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, part 相对或包根图像部件URI, options 图像参数，nil采用默认值
// 返回: *ImageResource 独立图像数据, error 输入、URI、解码、资源、取消或关闭错误
func (p *StreamPage) Image(ctx context.Context, part string, options *ImageOptions) (*ImageResource, error) {
	r, imageCtx, cleanup, err := p.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	resolved, err := resolvePart(p.Reference.Part, part)
	if err != nil {
		return nil, err
	}
	return r.Image(imageCtx, resolved, options)
}

// ImageInfo 相对当前页或包根解析URI并仅读取已到达图像文件头元数据，不解码像素，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, part 相对或包根图像部件URI
// 返回: *ImageInfo 轻量图像头元数据, error URI、媒体类型、文件头、预算、取消或关闭错误
func (p *StreamPage) ImageInfo(ctx context.Context, part string) (*ImageInfo, error) {
	r, imageCtx, cleanup, err := p.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	resolved, err := resolvePart(p.Reference.Part, part)
	if err != nil {
		return nil, err
	}
	return r.ImageInfo(imageCtx, resolved)
}

// DecodeImageRows 在前向读取回调期间按行流式解码并色彩管理导出已到达图像为八位非预乘sRGB行字节，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, part 相对或包根图像部件URI, options 图像解码选项，nil采用默认值, convert 色彩转换选项，nil采用默认值, fn 逐行消费回调
// 返回: error 状态、参数、URI、媒体类型、解码、色彩、回调、关闭或取消错误
func (p *StreamPage) DecodeImageRows(ctx context.Context, part string, options *ImageOptions, convert *ImageConvertOptions, fn func(y int, nrgba []byte) error) error {
	r, imageCtx, cleanup, err := p.prepareCall(ctx)
	if err != nil {
		return err
	}
	defer cleanup()
	resolved, err := resolvePart(p.Reference.Part, part)
	if err != nil {
		return err
	}
	return r.DecodeImageRows(imageCtx, resolved, options, convert, fn)
}

// StoryFragments 返回当前页已关联且已到达的故事片段独立副本，未关联或尚未到达时返回nil，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context
// 返回: *StoryFragments 独立片段数据或nil, error 关系、媒体类型、结构、预算、取消或关闭错误
func (p *StreamPage) StoryFragments(ctx context.Context) (*StoryFragments, error) {
	r, sfCtx, release, err := p.lockReader(ctx)
	if err != nil {
		return nil, err
	}
	defer release()
	if p.view.owner != nil && p.view.owner.storyFragCached != nil {
		if cached := p.view.owner.storyFragCached[p.view.index]; cached != nil {
			return cloneStoryFragments(cached), nil
		}
	}
	return r.streamReadStoryFragmentsIfPresent(sfCtx, p.Reference.Part)
}

// Resources 返回当前页已解析去重并按字典序稳定排列的规范必需资源部件URI列表，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context
// 返回: []string 规范必需资源部件URI列表, error 取消或关闭错误
func (p *StreamPage) Resources(ctx context.Context) ([]string, error) {
	_, _, release, err := p.lockReader(ctx)
	if err != nil {
		return nil, err
	}
	defer release()
	return slices.Clone(p.view.resources), nil
}

// Relationships 返回当前页已到达的OPC关系列表独立副本，未关联关系部件时返回空切片，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context
// 返回: []Relationship 独立关系列表, error 关系、预算、取消或关闭错误
func (p *StreamPage) Relationships(ctx context.Context) ([]Relationship, error) {
	r, relCtx, release, err := p.lockReader(ctx)
	if err != nil {
		return nil, err
	}
	defer release()
	items, err := r.pkg.relationshipsContext(relCtx, p.Reference.Part)
	if err != nil {
		return nil, err
	}
	return slices.Clone(items), nil
}

// ThumbnailParts 枚举当前页已关联且已到达的缩略图部件元数据并按名称排序，未关联或目标尚未到达时返回空切片，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context
// 返回: []PartInfo 独立缩略图部件列表, error 关系、类型、数量、预算、取消或关闭错误
func (p *StreamPage) ThumbnailParts(ctx context.Context) ([]PartInfo, error) {
	r, thumbCtx, release, err := p.lockReader(ctx)
	if err != nil {
		return nil, err
	}
	defer release()
	relations, err := r.pkg.relationshipsContext(thumbCtx, p.Reference.Part)
	if err != nil {
		return nil, err
	}
	targets, err := thumbnailTargets(p.Reference.Part, relations, true)
	if err != nil {
		return nil, err
	}
	var result []PartInfo
	for _, part := range targets {
		if err := checkContext(thumbCtx); err != nil {
			return nil, err
		}
		key := strings.ToLower(part)
		if _, exists := r.pkg.parts[key]; !exists {
			continue
		}
		media, err := r.pkg.contentType(part)
		if err != nil {
			return nil, err
		}
		if !thumbnailMedia(media) {
			return nil, &PartError{Part: part, Err: fmt.Errorf("%w: thumbnail requires JPEG or PNG", ErrInvalid)}
		}
		size, err := r.pkg.partSize(key)
		if err != nil {
			return nil, err
		}
		name := r.pkg.names[key]
		if name == "" {
			name = part
		}
		result = append(result, PartInfo{Name: name, ContentType: media, Size: int64(size)})
	}
	slices.SortFunc(result, func(a, b PartInfo) int { return strings.Compare(strings.ToLower(a.Name), strings.ToLower(b.Name)) })
	if err := checkContext(thumbCtx); err != nil {
		return nil, err
	}
	return result, nil
}

// Thumbnail 读取当前页已关联且已到达的缩略图图像资源，未关联或目标尚未到达时返回nil，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, options 图像参数，nil采用默认值
// 返回: *ImageResource 独立缩略图图像或nil, error 关系、类型、解码、资源、取消或关闭错误
func (p *StreamPage) Thumbnail(ctx context.Context, options *ImageOptions) (*ImageResource, error) {
	parts, err := p.ThumbnailParts(ctx)
	if err != nil || len(parts) == 0 {
		return nil, err
	}
	r, thumbCtx, cleanup, err := p.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	return r.Image(thumbCtx, parts[0].Name, options)
}

// ResolveColor 以当前页部件为基准解析sRGB、scRGB及含ICC配置的ContextColor，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, value 待解析颜色, options 色彩解析选项，nil采用默认值
// 返回: ResolvedColor 解析后的多空间颜色结果, error 参数、部件、配置、转换、取消或关闭错误
func (p *StreamPage) ResolveColor(ctx context.Context, value Color, options *ColorResolveOptions) (ResolvedColor, error) {
	if p == nil {
		return ResolvedColor{}, ErrClosed
	}
	return p.ResolveColorFrom(ctx, p.Reference.Part, value, options)
}

// ResolveColorFrom 以指定基准部件解析sRGB、scRGB及含ICC配置的ContextColor，支持远程资源字典相对ICC引用，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, basePart 基准部件URI，空值回退为当前页部件, value 待解析颜色, options 色彩解析选项，nil采用默认值
// 返回: ResolvedColor 解析后的多空间颜色结果, error 参数、部件、配置、转换、取消或关闭错误
func (p *StreamPage) ResolveColorFrom(ctx context.Context, basePart string, value Color, options *ColorResolveOptions) (ResolvedColor, error) {
	if p == nil {
		return ResolvedColor{}, ErrClosed
	}
	if basePart == "" {
		basePart = p.Reference.Part
	}
	return p.streamReaderView.ResolveColorFrom(ctx, basePart, value, options)
}

// ResolveGradientStops 在前向读取回调期间以当前页为默认基准规范化解算渐变停靠点与几何，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, brush 线性或径向渐变画刷, state 当前图形与打印色彩状态, options 可选解算参数
// 返回: *ResolvedGradient 规范化渐变模型, error 参数、色彩、几何、数值、关闭或取消错误
func (p *StreamPage) ResolveGradientStops(ctx context.Context, brush *Brush, state WalkState, options *GradientResolveOptions) (*ResolvedGradient, error) {
	r, gradCtx, cleanup, err := p.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	basePart := state.PagePart
	if basePart == "" {
		basePart = p.Reference.Part
	}
	return ResolveGradientStops(gradCtx, r, brush, basePart, state, options)
}

// NewColorResolver 创建绑定当前临时页面视图生命周期的有界ICC缓存颜色解析器，回调结束后调用安全返回ErrClosed
// 返回: *ColorResolver 受视图生命周期守卫保护的颜色解析器
func (p *StreamPage) NewColorResolver() *ColorResolver {
	if p == nil {
		return newStreamColorResolver(&streamPageView{closed: true})
	}
	return p.streamReaderView.newColorResolver()
}

// ReadPart 按安全受限方式读取已到达的任意包内部件原始字节，未到达部件返回ErrNotFound，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, name 部件包根URI
// 返回: []byte 独立部件字节, error URI、不存在、预算、取消或关闭错误
func (p *StreamPage) ReadPart(ctx context.Context, name string) ([]byte, error) {
	r, partCtx, release, err := p.lockReader(ctx)
	if err != nil {
		return nil, err
	}
	defer release()
	return r.pkg.readPartContext(partCtx, name)
}

// ColorProfile 相对当前页部件解析URI并读取已到达ICC配置部件原始字节，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, uri 相对或包根ICC配置URI
// 返回: []byte 独立ICC配置字节, error URI、类型、不存在、预算、取消或关闭错误
func (p *StreamPage) ColorProfile(ctx context.Context, uri string) ([]byte, error) {
	if p == nil {
		return nil, ErrClosed
	}
	return p.ColorProfileFrom(ctx, p.Reference.Part, uri)
}

// ColorProfileFrom 以指定基准部件解析URI并读取已到达ICC配置部件原始字节，支持远程资源字典相对ICC引用，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, basePart 基准部件URI，空值回退为当前页部件, profileURI 相对或包根ICC配置URI
// 返回: []byte 独立ICC配置字节, error URI、类型、不存在、预算、取消或关闭错误
func (p *StreamPage) ColorProfileFrom(ctx context.Context, basePart, profileURI string) ([]byte, error) {
	if p == nil {
		return nil, ErrClosed
	}
	if basePart == "" {
		basePart = p.Reference.Part
	}
	return p.streamReaderView.ColorProfileFrom(ctx, basePart, profileURI)
}

// PrintSettings 在回调期间合并基础设置与当前临时页的三级PrintTicket，不修改输入设置
// 未指定Context时沿用流读取Context并同时响应两者取消信号，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, defaults 基础设置，nil为空设置, options 输出作用域及资源参数
// 返回: *PrintSettings 独立有效设置, error 票据格式、关联、资源、取消或关闭错误
func (p *StreamPage) PrintSettings(ctx context.Context, defaults *PrintSettings, options *PrintSettingsOptions) (*PrintSettings, error) {
	r, settingsCtx, release, err := p.lockReader(ctx)
	if err != nil {
		return nil, err
	}
	defer release()
	return r.streamReadPrintSettingsCached(settingsCtx, p.view.index, defaults, options, p.view.owner)
}

// PrintColorPlan 在回调期间解析当前临时页生效的颜色管理计划，未声明时返回nil
// 未指定Context时沿用流读取Context并同时响应两者取消信号，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, defaults 基础设置，nil为空设置, options 票据解析预算
// 返回: *PrintColorPlan 独立颜色计划，未声明为nil, error 结构、引用、资源、取消或关闭错误
func (p *StreamPage) PrintColorPlan(ctx context.Context, defaults *PrintSettings, options *PrintSettingsOptions) (*PrintColorPlan, error) {
	r, colorCtx, release, err := p.lockReader(ctx)
	if err != nil {
		return nil, err
	}
	defer release()
	settings, err := r.streamReadPrintSettingsCached(colorCtx, p.view.index, defaults, options, p.view.owner)
	if err != nil {
		return nil, err
	}
	_, result, err := printColorPlanSettings(colorCtx, settings, options)
	return result, err
}

// PrintLayout 基于当前临时页已合并有效票据直接计算物理打印布局，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, options 基础票据、介质及解析预算，nil采用默认值
// 返回: *PrintLayout 独立打印布局, error 页面、票据、设置、预算、取消或关闭错误
func (p *StreamPage) PrintLayout(ctx context.Context, options *PrintLayoutOptions) (*PrintLayout, error) {
	r, layoutCtx, release, err := p.lockReader(ctx)
	if err != nil {
		return nil, err
	}
	defer release()
	configuration := DefaultPrintLayoutOptions()
	if options != nil {
		configuration = *options
	}
	if configuration.Settings.Scope != PrintScopeUnknown {
		return nil, fmt.Errorf("%w: scope on print page layout", ErrInvalid)
	}
	settings, err := r.streamReadPrintSettingsCached(layoutCtx, p.view.index, configuration.Defaults, &configuration.Settings, p.view.owner)
	if err != nil {
		return nil, err
	}
	header, err := p.pageHeaderModel(r, layoutCtx)
	if err != nil {
		return nil, err
	}
	page := pageStubFromHeader(header)
	effective := settings
	if configuration.IgnoreUnsupportedFeatures {
		effective = printStripPrivateExtensions(settings)
	}
	return effective.Layout(layoutCtx, page, configuration.Media, &configuration.Settings)
}

// CoreProperties 返回已到达的包级核心属性独立副本，未关联或尚未到达时返回nil，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context
// 返回: *CoreProperties 独立核心属性或nil, error 关系、格式、预算、取消或关闭错误
func (p *StreamPage) CoreProperties(ctx context.Context) (*CoreProperties, error) {
	return p.CorePropertiesWithOptions(ctx, nil)
}

// CorePropertiesWithOptions 按可选容错策略返回已到达的包级核心属性独立副本，未关联或尚未到达时返回nil，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, options 读取选项，nil沿用流读取选项或严格默认行为
// 返回: *CoreProperties 独立核心属性或nil, error 关系、格式、预算、取消或关闭错误
func (p *StreamPage) CorePropertiesWithOptions(ctx context.Context, options *CorePropertiesOptions) (*CoreProperties, error) {
	r, propsCtx, release, err := p.lockReader(ctx)
	if err != nil {
		return nil, err
	}
	defer release()
	relaxDates := false
	if options != nil {
		relaxDates = options.RelaxInvalidDates
	} else if p.view.owner != nil {
		relaxDates = p.view.owner.options.CoreProperties.RelaxInvalidDates
	}
	if p.view.owner != nil && p.view.owner.corePropsCached != nil && p.view.owner.options.CoreProperties.RelaxInvalidDates == relaxDates {
		return cloneCoreProperties(p.view.owner.corePropsCached), nil
	}
	if p.view.owner != nil && p.view.owner.corePropsTarget != "" {
		props, _, err := r.streamReadCorePropertiesPart(propsCtx, p.view.owner.corePropsTarget, relaxDates)
		return props, err
	}
	props, _, err := r.streamReadCorePropertiesIfPresent(propsCtx, relaxDates)
	return props, err
}

// DocumentStructure 返回当前页所属文档已到达的文档结构独立副本，未关联或尚未到达时返回nil，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context
// 返回: *DocumentStructure 独立文档结构或nil, error 关系、格式、预算、取消或关闭错误
func (p *StreamPage) DocumentStructure(ctx context.Context) (*DocumentStructure, error) {
	r, structCtx, release, err := p.lockReader(ctx)
	if err != nil {
		return nil, err
	}
	defer release()
	docIdx := p.view.documentIndex
	if p.view.owner != nil && p.view.owner.docStructCached != nil {
		if cached := p.view.owner.docStructCached[docIdx]; cached != nil {
			return cloneDocumentStructure(cached), nil
		}
	}
	pageLimit := math.MaxInt32
	if p.view.owner == nil || docIdx < p.view.owner.document {
		if docIdx >= 0 && docIdx < len(r.documents) {
			pageLimit = len(r.documents[docIdx].Pages)
		}
	}
	ds, _, _, err := r.streamReadDocumentStructureIfPresent(structCtx, p.DocumentPart, pageLimit)
	return ds, err
}

// Render 使用文档引擎现有渲染器绘制当前页面，不重新封装ZIP或另行解释页面语义
// 未指定绘制Context时沿用前向读取Context，同时响应两者的取消信号，不修改调用方参数
// 入参: ctx 取消Context，nil沿用流读取Context, options 绘制参数，nil采用默认值
// 返回: *image.NRGBA 独立页面图像, error 绘制、资源、预算、取消或关闭错误
func (p *StreamPage) Render(ctx context.Context, options *RenderOptions) (*image.NRGBA, error) {
	r, renderCtx, cleanup, err := p.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	return r.Render(renderCtx, p.view.index, options)
}

// RenderDevice 在前向读取回调中绘制目标ICC分量，缺省沿用流读取Context并兼顾流取消
// 入参: ctx 取消Context，nil沿用流读取Context, device 必需目标配置, options 绘制参数
// 返回: *DeviceImage 独立设备图像，失败为nil, error 关闭、资源、转换或取消错误
func (p *StreamPage) RenderDevice(ctx context.Context, device *DeviceColorTarget, options *RenderOptions) (*DeviceImage, error) {
	r, renderCtx, cleanup, err := p.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	return r.RenderDevice(renderCtx, p.view.index, device, options)
}

// RenderElement 在前向读取回调中以当前页为默认资源基准隔离光栅化单个元素到透明背景画布，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, elem 单个Canvas/Path/Glyphs元素, state 有效图形与打印色彩状态, options 绘制参数，nil采用默认值
// 返回: *image.NRGBA 透明背景隔离图像, Rect 图像在页面或纸面坐标系中的包围盒, error 参数、资源、预算、取消或关闭错误
func (p *StreamPage) RenderElement(ctx context.Context, elem Element, state WalkState, options *RenderOptions) (*image.NRGBA, Rect, error) {
	r, renderCtx, cleanup, err := p.prepareCall(ctx)
	if err != nil {
		return nil, Rect{}, err
	}
	defer cleanup()
	basePart := state.PagePart
	if basePart == "" {
		basePart = p.Reference.Part
	}
	return r.RenderElement(renderCtx, basePart, elem, state, options)
}

// RenderElementMapped 在前向读取回调中隔离光栅化单个元素并返回PixelToPage仿射映射矩阵，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, elem 单个Canvas/Path/Glyphs元素, state 有效图形与打印色彩状态, options 绘制参数，nil采用默认值
// 返回: *RenderedElement 含图像、包围盒与映射矩阵的结果, error 参数、资源、预算、取消或关闭错误
func (p *StreamPage) RenderElementMapped(ctx context.Context, elem Element, state WalkState, options *RenderOptions) (*RenderedElement, error) {
	r, renderCtx, cleanup, err := p.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	if state.PagePart == "" {
		state.PagePart = p.Reference.Part
	}
	return r.RenderElementMapped(renderCtx, elem, state, options)
}

// RenderBrushTile 在前向读取回调中以当前页为默认资源基准隔离光栅化单个画刷瓦片，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, brush 待光栅化画刷, options 绘制参数，nil采用默认值
// 返回: *image.NRGBA 透明背景单瓦片图像, Rect 瓦片物理范围矩形, error 参数、画刷、资源、预算、取消或关闭错误
func (p *StreamPage) RenderBrushTile(ctx context.Context, brush *Brush, options *RenderOptions) (*image.NRGBA, Rect, error) {
	r, renderCtx, cleanup, err := p.prepareCall(ctx)
	if err != nil {
		return nil, Rect{}, err
	}
	defer cleanup()
	return r.RenderBrushTileWithState(renderCtx, brush, p.Reference.Part, WalkState{PagePart: p.Reference.Part, Opacity: 1, Matrix: IdentityMatrix()}, options)
}

// RenderBrushTileWithState 在前向读取回调中按指定图形与打印色彩状态隔离光栅化单个画刷瓦片，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, brush 待光栅化画刷, state 图形与打印色彩状态, options 绘制参数，nil采用默认值
// 返回: *image.NRGBA 透明背景单瓦片图像, Rect 瓦片物理范围矩形, error 参数、画刷、资源、预算、取消或关闭错误
func (p *StreamPage) RenderBrushTileWithState(ctx context.Context, brush *Brush, state WalkState, options *RenderOptions) (*image.NRGBA, Rect, error) {
	r, renderCtx, cleanup, err := p.prepareCall(ctx)
	if err != nil {
		return nil, Rect{}, err
	}
	defer cleanup()
	basePart := state.PagePart
	if basePart == "" {
		basePart = p.Reference.Part
	}
	return r.RenderBrushTileWithState(renderCtx, brush, basePart, state, options)
}

// WalkPrint 结合当前临时页有效PrintSettings、PrintLayout、PrintColorPlan与PrintWatermark合成单页PrintSide并复用WalkPrintSide遍历
// 遇非恒等拼版特征（N-Up、Poster、Booklet、Duplex）或未完流下要求数字签名验证时显式返回ErrUnsupported
// 回调期间不持有阅读器读锁，允许回调安全调用Font、Image或RenderElement；回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, options 基础票据、介质与解析预算，nil采用默认值, visitor 事件回调集合, walkOptions 遍历选项，nil采用默认值
// 返回: error 票据、布局、页面读取、签名、预算、取消、关闭或回调返回的错误
func (p *StreamPage) WalkPrint(ctx context.Context, options *StreamPrintWalkOptions, visitor *SceneVisitor, walkOptions *WalkOptions) error {
	r, walkCtx, cleanup, err := p.prepareCall(ctx)
	if err != nil {
		return err
	}
	defer cleanup()
	r.mu.RLock()
	if r.closed {
		r.mu.RUnlock()
		return ErrClosed
	}
	side, effectiveWalk, err := p.buildStreamPrintSide(r, walkCtx, options, walkOptions)
	r.mu.RUnlock()
	if err != nil {
		return err
	}
	return r.WalkPrintSide(walkCtx, side, visitor, effectiveWalk)
}

// NewStreamPrintPlanner 按作业默认打印设置与编排选项创建流式拼版规划器并分析流式可行性模式
// 入参: ctx 取消Context，nil采用Background, defaults 作业级有效或默认打印设置，nil采用空默认设置, options 介质、预算与忽略策略，nil采用默认值
// 返回: *StreamPrintPlanner 独立流式拼版器, error 设置、冲突、预算或取消错误
func NewStreamPrintPlanner(ctx context.Context, defaults *PrintSettings, options *PrintPlanOptions) (*StreamPrintPlanner, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	configuration := DefaultPrintPlanOptions()
	if options != nil {
		configuration = *options
		if configuration.MaxSheets == 0 {
			configuration.MaxSheets = 1 << 16
		}
		if configuration.MaxPlacements == 0 {
			configuration.MaxPlacements = 1 << 18
		}
		if configuration.MaxWork == 0 {
			configuration.MaxWork = 1 << 28
		}
	}
	if configuration.MaxSheets < 1 || configuration.MaxPlacements < 1 || configuration.Print.Settings.Scope != PrintScopeUnknown {
		return nil, fmt.Errorf("%w: stream print planner options", ErrInvalid)
	}
	if err := validatePrintMedia(configuration.Print.Media); err != nil {
		return nil, err
	}
	settingsCfg, err := printSettingsOptions(ctx, &configuration.Print.Settings)
	if err != nil {
		return nil, err
	}
	settingsCfg.ignoreUnsupported = configuration.Print.IgnoreUnsupportedFeatures
	jobSettings := &PrintSettings{Version: 1}
	if configuration.Print.Defaults != nil {
		jobSettings, err = mergeStreamPrintSettings(ctx, jobSettings, configuration.Print.Defaults, settingsCfg, PrintScopeUnknown)
		if err != nil {
			return nil, err
		}
	}
	if defaults != nil {
		jobSettings, err = mergeStreamPrintSettings(ctx, jobSettings, defaults, settingsCfg, PrintScopeUnknown)
		if err != nil {
			return nil, err
		}
	}
	if settingsCfg.ignoreUnsupported {
		jobSettings = printStripPrivateExtensions(jobSettings)
	}
	capability, err := AnalyzePrintStreamCapability(ctx, jobSettings, &settingsCfg.PrintSettingsOptions)
	if err != nil {
		return nil, err
	}
	control := newPrintLayoutSettings(jobSettings, settingsCfg)
	if err := control.checkBindingConflict(); err != nil {
		return nil, err
	}
	jobFinishing, _, err := control.binding("JobBindAllDocuments")
	if err != nil {
		return nil, err
	}
	jobCopies, err := control.count("JobCopiesAllDocuments", 1, configuration.MaxPlacements)
	if err != nil {
		return nil, err
	}
	jobCollate, err := control.choice("JobCollateAllDocuments", "Collated", "Collated", "Uncollated")
	if err != nil {
		return nil, err
	}
	pageOrder, err := control.choice("JobPageOrder", "Standard", "Standard", "Reverse")
	if err != nil {
		return nil, err
	}
	jobNUp, jobDirection, err := control.nup("JobNUpAllDocumentsContiguously", configuration.MaxPlacements)
	if err != nil {
		return nil, err
	}
	jobDuplex, jobManual, err := control.duplex("JobDuplexAllDocumentsContiguously")
	if err != nil {
		return nil, err
	}
	jobDuplexOpt, _, _ := control.option(jobSettings.Elements, "JobDuplexAllDocumentsContiguously")
	jobHasDuplex := jobDuplexOpt != nil
	settingsCfg.context = nil
	planner := &StreamPrintPlanner{
		capability:   capability,
		options:      configuration,
		settings:     settingsCfg,
		jobSettings:  jobSettings,
		jobFinishing: jobFinishing,
		jobCopies:    jobCopies,
		jobCollated:  jobCollate == "Collated",
		reverseOrder: pageOrder == "Reverse",
		jobNUp:       jobNUp,
		jobDirection: jobDirection,
		jobDuplex:    jobDuplex,
		jobManual:    jobManual,
		jobHasDuplex: jobHasDuplex,
		seenDocs:     make(map[int]bool),
	}
	planner.builder = printPlanBuilder{
		options:      configuration,
		settings:     settingsCfg,
		remaining:    configuration.MaxWork,
		jobFinishing: jobFinishing,
	}
	planner.packer = printSheetPacker{
		builder: &planner.builder,
		output:  &planner.batch,
	}
	defaultDoc, err := planner.resolveDocumentConfig(ctx, nil)
	if err != nil {
		return nil, err
	}
	planner.defaultDoc = defaultDoc
	planner.activeDoc = defaultDoc
	return planner, nil
}

// Summary 返回当前流式拼版规划器已收集的作业装订、各文档装订与去重非致命诊断独立副本
// 返回: StreamPrintSummary 流式拼版汇总结果
func (p *StreamPrintPlanner) Summary() StreamPrintSummary {
	if p == nil {
		return StreamPrintSummary{}
	}
	return StreamPrintSummary{
		JobFinishing:      p.jobFinishing,
		DocumentFinishing: slices.Clone(p.docFinishings),
		Diagnostics:       slices.Clone(p.diagnostics),
	}
}

// BeginDocument 在进入新文档边界时注册文档级打印设置并与作业基线合并，支持多文档异构票据编排并立即返回上一文档已结算的物理纸张
// 入参: ctx 取消Context，nil采用Background, docIndex 零基文档序号, docSettings 当前文档级打印设置，nil沿用作业默认设置
// 返回: []PrintSheet 切换文档边界时立即结算产出的物理纸张，无产出为nil, error 序号、冲突、票据、预算、关闭或取消错误
func (p *StreamPrintPlanner) BeginDocument(ctx context.Context, docIndex int, docSettings *PrintSettings) ([]PrintSheet, error) {
	if p == nil || p.seenDocs == nil {
		return nil, fmt.Errorf("%w: nil stream print planner", ErrInvalid)
	}
	if p.flushed {
		return nil, ErrClosed
	}
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if docIndex < 0 {
		return nil, fmt.Errorf("%w: negative stream plan document index", ErrInvalid)
	}
	if p.seenDocs[docIndex] || p.activeDocSet && p.activeDocIndex == docIndex {
		return nil, fmt.Errorf("%w: duplicate stream plan document index %d", ErrInvalid, docIndex)
	}
	p.builder.settings.context = ctx
	defer func() { p.builder.settings.context = nil }()
	nextCfg, err := p.resolveDocumentConfig(ctx, docSettings)
	if err != nil {
		return nil, err
	}
	if p.activeDocSet {
		if err := p.finishActiveDocument(ctx, &nextCfg); err != nil {
			return nil, err
		}
		p.seenDocs[p.activeDocIndex] = true
	}
	p.activeDoc = nextCfg
	p.activeDocIndex = docIndex
	p.activeDocSet = true
	p.activeDocPages = nil
	p.activeDocPageCount = 0
	p.docPageCount = 0
	p.docExplicitPageIdx = false
	p.recordDocumentFinishing(docIndex, nextCfg.docFinishing)
	return p.takeReadySheets(), nil
}

// Capability 返回当前流式拼版器的流式执行模式、窗口页数、页码范围与分析原因独立副本
// 返回: PrintStreamCapability 流式可行性分析结果
func (p *StreamPrintPlanner) Capability() PrintStreamCapability {
	if p == nil {
		return PrintStreamCapability{}
	}
	result := p.capability
	result.Reasons = slices.Clone(p.capability.Reasons)
	return result
}

// PushPage 输入单个源页面，自动按页码范围过滤；直通或滑动窗口模式攒满物理纸张后立即返回对应PrintSheet并释放窗口内存，随机访问模式缓冲页头待Flush统一编排
// 入参: ctx 取消Context，nil采用Background, page 源页面尺寸、盒子与可选页级打印设置
// 返回: []PrintSheet 本次产出的完整物理纸张，未凑满窗口或缓冲模式返回nil, error 参数、票据、几何、容量、关闭或取消错误
func (p *StreamPrintPlanner) PushPage(ctx context.Context, page StreamPlanPage) ([]PrintSheet, error) {
	sheets, _, err := p.pushPageWithColorPlan(ctx, page)
	return sheets, err
}

// Flush 结束当前作业并补齐滑动窗口尾张，或对逆序、小册子、逐份多副本及非单调页范围模式一次性输出完整纸张计划
// 重复调用幂等返回nil；调用完成后规划器标记关闭，后续PushPage与BeginDocument将返回ErrClosed
// 入参: ctx 取消Context，nil采用Background
// 返回: []PrintSheet 最终产出的物理纸张列表, error 编排、容量或取消错误
func (p *StreamPrintPlanner) Flush(ctx context.Context) ([]PrintSheet, error) {
	if p == nil || p.seenDocs == nil {
		return nil, fmt.Errorf("%w: nil stream print planner", ErrInvalid)
	}
	if p.flushed {
		return nil, nil
	}
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	p.builder.settings.context = ctx
	defer func() { p.builder.settings.context = nil }()
	if p.capability.Mode != PrintStreamRandomAccess {
		if p.activeDocSet {
			if err := p.finishActiveDocument(ctx, nil); err != nil {
				return nil, err
			}
		} else {
			if err := p.packer.flush(); err != nil {
				return nil, err
			}
			drained, err := p.drainBatchSheets(p.activeDoc.sheetCopies)
			if err != nil {
				return nil, err
			}
			p.readySheets = append(p.readySheets, drained...)
		}
		sheets := p.takeReadySheets()
		p.flushed = true
		return sheets, checkContext(ctx)
	}
	sheets, err := p.flushRandomAccess(ctx)
	if err != nil {
		return nil, err
	}
	p.bufferedDocs = nil
	p.flushed = true
	return sheets, checkContext(ctx)
}

// Mode 返回当前流式拼版规划器的执行模式，无效或未初始化返回PrintStreamPassthrough
// 返回: PrintStreamMode 流式执行模式
func (s *StreamPrintSheet) Mode() PrintStreamMode {
	if s == nil || s.view == nil {
		return PrintStreamPassthrough
	}
	return s.view.mode
}

// Format 返回当前文档的XPS或OpenXPS方言，无效或未初始化返回FormatUnknown
// 返回: Format 文档方言
func (s *StreamPrintSheet) Format() Format {
	if s == nil || s.view == nil {
		return FormatUnknown
	}
	return s.view.format
}

// Progress 返回交付当前物理纸张时的流式消费进度快照，无效或未初始化返回零值
// 返回: StreamProgress 流式消费进度快照
func (s *StreamPrintSheet) Progress() StreamProgress {
	if s == nil || s.view == nil {
		return StreamProgress{}
	}
	return s.view.progress
}

// WalkPrintSide 在OnSheet回调期间遍历指定拼版纸面场景，回调期间不持有读锁，回调完成后返回ErrClosed
// 回调交付的所有事件指针、切片及底层数据仅在当前回调返回前只读有效，不得修改且不得在回调返回后保留任何指针或切片引用（如需跨回调保留请自行深拷贝）
// 入参: ctx 取消Context，nil沿用流读取Context, side 纸面布局（通常为&Sheet.Front或Sheet.Back）, visitor 事件回调集合, options 遍历选项，nil采用默认值
// 返回: error 纸面布局、页面读取、签名、预算、取消、关闭或回调返回的错误
func (s *StreamPrintSheet) WalkPrintSide(ctx context.Context, side *PrintSide, visitor *SceneVisitor, options *WalkOptions) error {
	r, walkCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return err
	}
	defer cleanup()
	var reqSig *PrintSignatureOptions
	if options != nil {
		reqSig = options.Signatures
	}
	sigOpts, err := s.resolveSignatureOptions(side, reqSig)
	if err != nil {
		return err
	}
	effective := WalkOptions{}
	if options != nil {
		effective = *options
	}
	effective.Signatures = sigOpts
	return r.WalkPrintSide(walkCtx, side, visitor, &effective)
}

// RenderPrintSide 在OnSheet回调期间光栅化指定拼版纸面，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, side 纸面布局, options 打印及绘制预算参数，nil采用默认值
// 返回: *image.NRGBA 独立纸面图像, error 布局、资源、签名、绘制、预算、取消或关闭错误
func (s *StreamPrintSheet) RenderPrintSide(ctx context.Context, side *PrintSide, options *PrintRenderOptions) (*image.NRGBA, error) {
	r, renderCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	var reqSig *PrintSignatureOptions
	if options != nil {
		reqSig = options.Signatures
	}
	sigOpts, err := s.resolveSignatureOptions(side, reqSig)
	if err != nil {
		return nil, err
	}
	effective := DefaultPrintRenderOptions()
	if options != nil {
		effective = *options
	}
	effective.Signatures = sigOpts
	return r.RenderPrintSide(renderCtx, side, &effective)
}

// RenderPrintSideDevice 在OnSheet回调期间将指定拼版纸面编码至目标ICC设备图像，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, side 纸面布局, device 必需目标设备配置, options 打印及加载参数，nil采用默认值
// 返回: *DeviceImage 独立纸面设备图像, error 布局、资源、签名、转换、预算、取消或关闭错误
func (s *StreamPrintSheet) RenderPrintSideDevice(ctx context.Context, side *PrintSide, device *DeviceColorTarget, options *PrintRenderOptions) (*DeviceImage, error) {
	r, renderCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	var reqSig *PrintSignatureOptions
	if options != nil {
		reqSig = options.Signatures
	}
	sigOpts, err := s.resolveSignatureOptions(side, reqSig)
	if err != nil {
		return nil, err
	}
	effective := DefaultPrintRenderOptions()
	if options != nil {
		effective = *options
	}
	effective.Signatures = sigOpts
	return r.RenderPrintSideDevice(renderCtx, side, device, &effective)
}

// Font 在OnSheet回调期间读取已到达的包根字体资源，支持#index集合索引，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, fontURI 包根字体URI，可附#index集合索引
// 返回: *FontResource 独立只读字体资源, error URI、读取、格式、取消或关闭错误
func (s *StreamPrintSheet) Font(ctx context.Context, fontURI string) (*FontResource, error) {
	r, fontCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	return r.Font(fontCtx, fontURI)
}

// ResolveGlyphsOutlines 在OnSheet回调期间按需解析单行字形事件的矢量轮廓列表，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, event Walk回调交付的字形绘制事件
// 返回: []*Geometry 只读轮廓视图切片, error 参数、字体、纯位图无矢量轮廓、限额、取消或关闭错误
func (s *StreamPrintSheet) ResolveGlyphsOutlines(ctx context.Context, event WalkGlyphsEvent) ([]*Geometry, error) {
	r, outlineCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	return r.ResolveGlyphsOutlines(outlineCtx, event)
}

// Image 在OnSheet回调期间读取已到达的包根图像资源，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, part 包根图像部件URI, options 图像参数，nil采用默认值
// 返回: *ImageResource 独立图像数据, error 输入、解码、资源、取消或关闭错误
func (s *StreamPrintSheet) Image(ctx context.Context, part string, options *ImageOptions) (*ImageResource, error) {
	r, imageCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	return r.Image(imageCtx, part, options)
}

// ImageInfo 在OnSheet回调期间读取已到达图像的轻量文件头元数据，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, part 包根图像部件URI
// 返回: *ImageInfo 轻量图像头元数据, error URI、媒体类型、文件头、预算、取消或关闭错误
func (s *StreamPrintSheet) ImageInfo(ctx context.Context, part string) (*ImageInfo, error) {
	r, imageCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	return r.ImageInfo(imageCtx, part)
}

// DecodeImageRows 在OnSheet回调期间按行流式解码并色彩管理导出已到达图像为八位非预乘sRGB行字节，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, part 包根图像部件URI, options 图像解码选项，nil采用默认值, convert 色彩转换选项，nil采用默认值, fn 逐行消费回调
// 返回: error 状态、参数、URI、媒体类型、解码、色彩、回调、关闭或取消错误
func (s *StreamPrintSheet) DecodeImageRows(ctx context.Context, part string, options *ImageOptions, convert *ImageConvertOptions, fn func(y int, nrgba []byte) error) error {
	r, imageCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return err
	}
	defer cleanup()
	return r.DecodeImageRows(imageCtx, part, options, convert, fn)
}

// ReadPart 在OnSheet回调期间读取已到达的任意包内部件原始字节，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, name 部件包根URI
// 返回: []byte 独立部件字节, error URI、不存在、预算、取消或关闭错误
func (s *StreamPrintSheet) ReadPart(ctx context.Context, name string) ([]byte, error) {
	r, partCtx, release, err := s.lockReader(ctx)
	if err != nil {
		return nil, err
	}
	defer release()
	return r.pkg.readPartContext(partCtx, name)
}

// ColorProfile 在OnSheet回调期间以包根为基准解析URI并读取已到达ICC配置部件原始字节，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, uri 包根或相对包根ICC配置URI
// 返回: []byte 独立ICC配置字节, error URI、类型、不存在、预算、取消或关闭错误
func (s *StreamPrintSheet) ColorProfile(ctx context.Context, uri string) ([]byte, error) {
	if s == nil {
		return nil, ErrClosed
	}
	return s.streamReaderView.colorProfile(ctx, "/", uri)
}

// ColorProfileFrom 在OnSheet回调期间以指定基准部件解析URI并读取已到达ICC配置部件原始字节，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, basePart 基准部件URI，空值回退包根, profileURI 相对或包根ICC配置URI
// 返回: []byte 独立ICC配置字节, error URI、类型、不存在、预算、取消或关闭错误
func (s *StreamPrintSheet) ColorProfileFrom(ctx context.Context, basePart, profileURI string) ([]byte, error) {
	if s == nil {
		return nil, ErrClosed
	}
	return s.streamReaderView.ColorProfileFrom(ctx, basePart, profileURI)
}

// ResolveColor 在OnSheet回调期间以指定基准部件解析颜色，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, basePart 解析相对ICC的基准部件URI, value 待解析颜色, options 色彩解析选项，nil采用默认值
// 返回: ResolvedColor 多空间颜色结果, error 参数、部件、配置、转换、取消或关闭错误
func (s *StreamPrintSheet) ResolveColor(ctx context.Context, basePart string, value Color, options *ColorResolveOptions) (ResolvedColor, error) {
	r, colorCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return ResolvedColor{}, err
	}
	defer cleanup()
	return r.ResolveColor(colorCtx, basePart, value, options)
}

// ResolveColorFrom 在OnSheet回调期间以指定基准部件解析颜色，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, basePart 基准部件URI，空值回退包根, value 待解析颜色, options 色彩解析选项，nil采用默认值
// 返回: ResolvedColor 多空间颜色结果, error 参数、部件、配置、转换、取消或关闭错误
func (s *StreamPrintSheet) ResolveColorFrom(ctx context.Context, basePart string, value Color, options *ColorResolveOptions) (ResolvedColor, error) {
	if s == nil {
		return ResolvedColor{}, ErrClosed
	}
	return s.streamReaderView.ResolveColorFrom(ctx, basePart, value, options)
}

// ResolveGradientStops 在OnSheet回调期间以指定基准部件规范化解算渐变停靠点与几何，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, brush 线性或径向渐变画刷, basePart 相对资源解析基准部件URI, state 当前图形与打印色彩状态, options 可选解算参数
// 返回: *ResolvedGradient 规范化渐变模型, error 参数、色彩、几何、数值、关闭或取消错误
func (s *StreamPrintSheet) ResolveGradientStops(ctx context.Context, brush *Brush, basePart string, state WalkState, options *GradientResolveOptions) (*ResolvedGradient, error) {
	r, gradCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	return ResolveGradientStops(gradCtx, r, brush, basePart, state, options)
}

// NewColorResolver 创建绑定当前临时纸张视图生命周期的有界ICC缓存颜色解析器，回调结束后调用安全返回ErrClosed
// 返回: *ColorResolver 受视图生命周期守卫保护的颜色解析器
func (s *StreamPrintSheet) NewColorResolver() *ColorResolver {
	if s == nil {
		return newStreamColorResolver(&streamPageView{closed: true})
	}
	return s.streamReaderView.newColorResolver()
}

// RenderElement 在OnSheet回调期间隔离光栅化单个元素到透明背景画布，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, basePart 默认资源基准部件URI, elem 单个视觉元素, state 图形与打印色彩状态, options 绘制参数，nil采用默认值
// 返回: *image.NRGBA 透明背景隔离图像, Rect 包围盒, error 参数、资源、预算、取消或关闭错误
func (s *StreamPrintSheet) RenderElement(ctx context.Context, basePart string, elem Element, state WalkState, options *RenderOptions) (*image.NRGBA, Rect, error) {
	r, renderCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return nil, Rect{}, err
	}
	defer cleanup()
	return r.RenderElement(renderCtx, basePart, elem, state, options)
}

// RenderElementMapped 在OnSheet回调期间隔离光栅化单个元素并返回像素到页面映射矩阵，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, elem 单个视觉元素, state 图形与打印色彩状态, options 绘制参数，nil采用默认值
// 返回: *RenderedElement 含图像、包围盒与映射矩阵的结果, error 参数、资源、预算、取消或关闭错误
func (s *StreamPrintSheet) RenderElementMapped(ctx context.Context, elem Element, state WalkState, options *RenderOptions) (*RenderedElement, error) {
	r, renderCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	return r.RenderElementMapped(renderCtx, elem, state, options)
}

// RenderBrushTileWithState 在OnSheet回调期间按指定图形与打印色彩状态隔离光栅化单个画刷瓦片，回调完成后返回ErrClosed
// 入参: ctx 取消Context，nil沿用流读取Context, brush 待光栅化画刷, basePart 默认资源基准部件URI, state 图形与打印色彩状态, options 绘制参数，nil采用默认值
// 返回: *image.NRGBA 透明背景单瓦片图像, Rect 瓦片物理范围矩形, error 参数、画刷、资源、预算、取消或关闭错误
func (s *StreamPrintSheet) RenderBrushTileWithState(ctx context.Context, brush *Brush, basePart string, state WalkState, options *RenderOptions) (*image.NRGBA, Rect, error) {
	r, renderCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return nil, Rect{}, err
	}
	defer cleanup()
	return r.RenderBrushTileWithState(renderCtx, brush, basePart, state, options)
}

// ConsumeStreamPrintPlan 以有界窗口流式消费XPS或OpenXPS输入并实时驱动StreamPrintPlanner产出物理纸张视图
// 在OnSheet回调期间可直接执行WalkPrintSide、RenderPrintSide或RenderPrintSideDevice，窗口滑出后立即释放不再被引用的源页面与资源存储
// 内存占用严格受Stream.MaxMemoryBytes约束；支持非Ignore数字签名延迟验签、错误报告纸与OnComplete完流汇总回调，并与Reader.PrintPlan保持等价
// 入参: ctx 取消Context，nil采用Background, input 前向输入, options 流式读取、打印计划、纸张与完流汇总回调参数，nil采用默认值
// 返回: error 输入、封装、票据、拼版、签名、存储、回调、预算或取消错误
func ConsumeStreamPrintPlan(ctx context.Context, input io.Reader, options *StreamPrintOptions) error {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return err
	}
	streamOpts := DefaultStreamReadOptions()
	planOpts := DefaultPrintPlanOptions()
	var onSheet func(context.Context, *StreamPrintSheet) error
	var onComplete func(context.Context, StreamPrintSummary) error
	var userOnPage func(context.Context, *StreamPage) error
	var pinKeys []string
	pinSeen := make(map[string]bool)
	addPin := func(part string) error {
		canonical, err := opcPartName(part)
		if err != nil {
			return err
		}
		key := strings.ToLower(canonical)
		if !pinSeen[key] {
			pinSeen[key] = true
			pinKeys = append(pinKeys, key)
		}
		return nil
	}
	if options != nil {
		streamOpts = options.Stream
		userOnPage = options.Stream.OnPage
		planOpts = options.Plan
		if planOpts.MaxSheets == 0 {
			planOpts.MaxSheets = 1 << 16
		}
		if planOpts.MaxPlacements == 0 {
			planOpts.MaxPlacements = 1 << 18
		}
		if planOpts.MaxWork == 0 {
			planOpts.MaxWork = 1 << 28
		}
		onSheet = options.OnSheet
		onComplete = options.OnComplete
		for _, part := range options.PinParts {
			if err := addPin(part); err != nil {
				return err
			}
		}
	}
	if planOpts.MaxSheets < 1 || planOpts.MaxPlacements < 1 || planOpts.Print.Settings.Scope != PrintScopeUnknown {
		return fmt.Errorf("%w: stream print options", ErrInvalid)
	}
	if err := validatePrintMedia(planOpts.Print.Media); err != nil {
		return err
	}
	if planOpts.Signatures != nil && planOpts.Signatures.Policy > PrintSignatureRequireValid {
		return fmt.Errorf("%w: stream print signature policy", ErrInvalid)
	}
	if planOpts.Signatures != nil && planOpts.Signatures.ReportPage != "" {
		if err := addPin(planOpts.Signatures.ReportPage); err != nil {
			return err
		}
	}
	needFullStream := false
	if planOpts.Signatures != nil && planOpts.Signatures.Policy != PrintSignatureIgnore && planOpts.Signatures.Policy != PrintSignatureFromTicket {
		needFullStream = true
	} else if (planOpts.Signatures == nil || planOpts.Signatures.Policy == PrintSignatureFromTicket) && planOpts.Print.Defaults != nil {
		if defPolicy, err := printSignaturePolicy(planOpts.Print.Defaults, ctx); err == nil && defPolicy != PrintSignatureIgnore {
			needFullStream = true
		}
	}
	if needFullStream && streamOpts.Storage == nil {
		limits := mergeLimits(DefaultLimits(), streamOpts.Limits)
		maxInput := streamOpts.MaxInputBytes
		if maxInput == 0 {
			maxInput = limits.MaxPackageBytes
		}
		memLimit := streamOpts.MaxMemoryBytes
		if memLimit == 0 {
			memLimit = maxInput
		}
		if maxInput > 0 && maxInput < memLimit {
			memLimit = maxInput
		}
		if memLimit > 0 && maxInput > 0 {
			retained := &streamMemory{limit: memLimit, reclaim: false}
			defer retained.Close()
			streamOpts.Storage = retained
		}
	}
	warnFlush := func() {}
	if streamOpts.Warning != nil && !hasStreamReadCallbacks(streamOpts) {
		var warnCollect func(Diagnostic)
		warnCollect, warnFlush = newWarningBuffer(wrapWarning(streamOpts.Warning))
		streamOpts.Warning = warnCollect
	}
	coord := &streamPrintCoordinator{
		planOptions:  planOpts,
		onSheet:      onSheet,
		onComplete:   onComplete,
		lastDoc:      -1,
		sigPolicy:    PrintSignatureIgnore,
		pinnedByPage: make(map[int][]string),
		warnFlush:    warnFlush,
	}
	defer coord.releaseAll()
	streamOpts.OnPage = func(pageCtx context.Context, sp *StreamPage) error {
		if userOnPage != nil {
			if err := userOnPage(pageCtx, sp); err != nil {
				return err
			}
			if err := checkContext(pageCtx); err != nil {
				return err
			}
		}
		return coord.handlePage(pageCtx, sp)
	}
	hooks := &streamConsumeHooks{
		pinParts: pinKeys,
		onPartReady: func(key string) error {
			return coord.handlePartReady(ctx, key)
		},
		onFinish: func(source *Reader, complete bool) error {
			return coord.finish(ctx, source, complete)
		},
	}
	if err := consumeStreamInternal(ctx, input, &streamOpts, hooks); err != nil {
		return err
	}
	warnFlush()
	return nil
}

// clonePageHeader 构造PageHeader的独立深拷贝，避免调用方修改Diagnostics影响视图缓存
// 入参: src 原始页面头信息
// 返回: *PageHeader 独立页面头副本
func clonePageHeader(src *PageHeader) *PageHeader {
	copied := *src
	copied.Diagnostics = slices.Clone(src.Diagnostics)
	return &copied
}

// pageHeaderFromPage 从已解析Page模型提取完整PageHeader并深拷贝Diagnostics
// 入参: page 已解析页面模型
// 返回: *PageHeader 独立页面头信息
func pageHeaderFromPage(page *Page) *PageHeader {
	if page == nil {
		return nil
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
		Diagnostics:   slices.Clone(page.Diagnostics),
	}
}

// pageStubFromHeader 将轻量PageHeader包装为仅含页头几何属性的Page，供打印布局计算复用
// 入参: header 轻量页面头信息
// 返回: *Page 仅含页头字段的轻量Page
func pageStubFromHeader(header *PageHeader) *Page {
	return &Page{
		Part:          header.Part,
		Width:         header.Width,
		Height:        header.Height,
		ContentBox:    header.ContentBox,
		BleedBox:      header.BleedBox,
		HasContentBox: header.HasContentBox,
		HasBleedBox:   header.HasBleedBox,
		Language:      header.Language,
		Name:          header.Name,
		Diagnostics:   slices.Clone(header.Diagnostics),
	}
}

// pageHeaderModel 在持有阅读器读锁期间优先复用缓存页头或流式根标签读取，回退路径完整保留Diagnostics
// 入参: r 有效只读阅读器, ctx 取消Context
// 返回: *PageHeader 独立页面头副本, error 状态、媒体类型、XML或取消错误
func (p *StreamPage) pageHeaderModel(r *Reader, ctx context.Context) (*PageHeader, error) {
	p.view.pageMu.Lock()
	if p.view.parsedHeader != nil {
		result := clonePageHeader(p.view.parsedHeader)
		p.view.pageMu.Unlock()
		return result, nil
	}
	if p.view.parsedPage != nil {
		header := pageHeaderFromPage(p.view.parsedPage)
		p.view.parsedHeader = header
		result := clonePageHeader(header)
		p.view.pageMu.Unlock()
		return result, nil
	}
	p.view.pageMu.Unlock()
	canonical, err := opcPartName(p.Reference.Part)
	if err != nil {
		return nil, err
	}
	var header *PageHeader
	if _, exists := r.pkg.parts[strings.ToLower(canonical)]; exists {
		header, err = r.readPageHeaderStream(ctx, canonical)
		if err != nil {
			return nil, err
		}
	} else {
		page, err := r.readPageHeader(p.view.index, nil, ctx)
		if err != nil {
			return nil, err
		}
		header = pageHeaderFromPage(page)
	}
	p.view.pageMu.Lock()
	if p.view.parsedHeader == nil {
		p.view.parsedHeader = clonePageHeader(header)
	}
	p.view.pageMu.Unlock()
	return header, nil
}

// close 关闭临时流式视图并标记关闭状态，等待进行中的读锁调用完成后释放页面缓存
func (v *streamPageView) close() {
	if v == nil {
		return
	}
	v.mu.Lock()
	v.closed = true
	v.pageMu.Lock()
	v.parsedPage = nil
	releaseSceneArena(v.parsedPageArena)
	v.parsedPageArena = nil
	v.parsedPageShared = false
	v.parsedHeader = nil
	v.pageMu.Unlock()
	v.mu.Unlock()
}

// lockReader 校验视图状态、获取视图与阅读器读锁并合并检查Context，成功时调用方须立即通过Defer执行清理函数
// 入参: ctx 取消Context，nil沿用流读取Context
// 返回: *Reader 有效只读阅读器, context.Context 合并后的Context, func() 释放清理函数, error 关闭或取消错误
func (v *streamPageView) lockReader(ctx context.Context) (*Reader, context.Context, func(), error) {
	if v == nil {
		return nil, nil, nil, ErrClosed
	}
	v.mu.RLock()
	if v.closed || v.reader == nil {
		v.mu.RUnlock()
		return nil, nil, nil, ErrClosed
	}
	r := v.reader
	r.mu.RLock()
	if r.closed {
		r.mu.RUnlock()
		v.mu.RUnlock()
		return nil, nil, nil, ErrClosed
	}
	merged, stop := mergeContext(ctx, v.context)
	if err := checkContext(merged); err != nil {
		stop()
		r.mu.RUnlock()
		v.mu.RUnlock()
		return nil, nil, nil, err
	}
	return r, merged, func() {
		stop()
		r.mu.RUnlock()
		v.mu.RUnlock()
	}, nil
}

// prepareCall 校验视图与底层阅读器未关闭并合并检查流取消Context，仅持有视图读锁而不持有阅读器读锁
// 入参: ctx 取消Context，nil沿用流读取Context
// 返回: *Reader 有效只读阅读器, context.Context 合并后的Context, func() 取消与视图读锁清理函数, error 关闭或取消错误
func (v *streamPageView) prepareCall(ctx context.Context) (*Reader, context.Context, func(), error) {
	if v == nil {
		return nil, nil, nil, ErrClosed
	}
	v.mu.RLock()
	if v.closed || v.reader == nil {
		v.mu.RUnlock()
		return nil, nil, nil, ErrClosed
	}
	r := v.reader
	r.mu.RLock()
	closed := r.closed
	r.mu.RUnlock()
	if closed {
		v.mu.RUnlock()
		return nil, nil, nil, ErrClosed
	}
	merged, cleanup := mergeContext(ctx, v.context)
	if err := checkContext(merged); err != nil {
		cleanup()
		v.mu.RUnlock()
		return nil, nil, nil, err
	}
	return r, merged, func() {
		cleanup()
		v.mu.RUnlock()
	}, nil
}

// lockReader 委托底层视图获取读锁并合并检查Context
// 入参: ctx 取消Context，nil沿用流读取Context
// 返回: *Reader 有效只读阅读器, context.Context 合并后的Context, func() 释放清理函数, error 关闭或取消错误
func (v *streamReaderView) lockReader(ctx context.Context) (*Reader, context.Context, func(), error) {
	if v == nil {
		return nil, nil, nil, ErrClosed
	}
	return v.view.lockReader(ctx)
}

// prepareCall 委托底层视图获取无阅读器锁的调用Context
// 入参: ctx 取消Context，nil沿用流读取Context
// 返回: *Reader 有效只读阅读器, context.Context 合并后的Context, func() 释放清理函数, error 关闭或取消错误
func (v *streamReaderView) prepareCall(ctx context.Context) (*Reader, context.Context, func(), error) {
	if v == nil {
		return nil, nil, nil, ErrClosed
	}
	return v.view.prepareCall(ctx)
}

// newColorResolver 创建绑定当前流式视图生命周期守卫的有界ICC缓存颜色解析器
// 返回: *ColorResolver 受视图生命周期守卫保护的颜色解析器
func (v *streamReaderView) newColorResolver() *ColorResolver {
	if v == nil || v.view == nil {
		return newStreamColorResolver(&streamPageView{closed: true})
	}
	return newStreamColorResolver(v.view)
}

// colorProfile 相对基准部件解析URI并读取已到达ICC配置部件原始字节
// 入参: ctx 取消Context，nil沿用流读取Context, basePart 基准部件URI, uri 相对或包根ICC配置URI
// 返回: []byte 独立ICC配置字节, error URI、类型、不存在、预算、取消或关闭错误
func (v *streamReaderView) colorProfile(ctx context.Context, basePart, uri string) ([]byte, error) {
	r, profileCtx, release, err := v.lockReader(ctx)
	if err != nil {
		return nil, err
	}
	defer release()
	part, err := resolvePart(basePart, uri)
	if err != nil {
		return nil, err
	}
	media, err := r.pkg.contentType(part)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	if !requiredResourceMedia(requiredProfile, media) {
		return nil, &PartError{Part: part, Err: fmt.Errorf("%w: unexpected color profile content type %q", ErrInvalid, media)}
	}
	data, err := r.pkg.readPartContext(profileCtx, part)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	return data, nil
}

// lockReader 校验临时页面视图、获取读锁、合并并检查Context，成功时调用方须立即通过Defer执行清理函数
// 入参: ctx 取消Context，nil沿用流读取Context
// 返回: *Reader 有效只读阅读器, context.Context 合并后的Context, func() 释放清理函数, error 关闭或取消错误
func (p *StreamPage) lockReader(ctx context.Context) (*Reader, context.Context, func(), error) {
	if p == nil {
		return nil, nil, nil, ErrClosed
	}
	return p.streamReaderView.lockReader(ctx)
}

// prepareCall 校验临时页面视图与底层阅读器未关闭并合并检查流取消Context，不持有阅读器读锁
// 入参: ctx 取消Context，nil沿用流读取Context
// 返回: *Reader 有效只读阅读器, context.Context 合并后的Context, func() 取消监听清理函数, error 关闭或取消错误
func (p *StreamPage) prepareCall(ctx context.Context) (*Reader, context.Context, func(), error) {
	if p == nil {
		return nil, nil, nil, ErrClosed
	}
	return p.streamReaderView.prepareCall(ctx)
}

// buildStreamPrintSide 在持有阅读器读锁期间基于当前页合并后的有效打印票据合成单页PrintSide与有效遍历参数
// 入参: r 有效只读阅读器, ctx 已合并取消Context, options 打印遍历参数, walkOptions 遍历选项
// 返回: *PrintSide 合成单页纸面, *WalkOptions 有效遍历选项, error 票据、拼版、签名、布局、页面或取消错误
func (p *StreamPage) buildStreamPrintSide(r *Reader, ctx context.Context, options *StreamPrintWalkOptions, walkOptions *WalkOptions) (*PrintSide, *WalkOptions, error) {
	defaults := DefaultPrintLayoutOptions()
	configuration := StreamPrintWalkOptions{Defaults: defaults.Defaults, Media: defaults.Media, Settings: defaults.Settings, IgnoreUnsupportedFeatures: defaults.IgnoreUnsupportedFeatures}
	if options != nil {
		configuration = *options
	}
	if configuration.Settings.Scope != PrintScopeUnknown {
		return nil, nil, fmt.Errorf("%w: scope on stream print walk", ErrInvalid)
	}
	media := configuration.Media
	if err := validatePrintMedia(media); err != nil {
		return nil, nil, err
	}
	settingsCfg, err := printSettingsOptions(ctx, &configuration.Settings)
	if err != nil {
		return nil, nil, err
	}
	model, err := r.streamReadPrintSettingsCached(ctx, p.view.index, configuration.Defaults, &configuration.Settings, p.view.owner)
	if err != nil {
		return nil, nil, err
	}
	if configuration.IgnoreUnsupportedFeatures {
		model = printStripPrivateExtensions(model)
	}
	control := newPrintLayoutSettings(model, settingsCfg)
	if err := control.checkBindingConflict(); err != nil {
		return nil, nil, err
	}
	jobFin, _, err := control.binding("JobBindAllDocuments")
	if err != nil {
		return nil, nil, err
	}
	docFin, _, err := control.binding("DocumentBinding")
	if err != nil {
		return nil, nil, err
	}
	finishing := jobFin
	if docFin.Binding != PrintBindingNone {
		finishing = docFin
	}
	if finishing.Binding == PrintBindingBooklet {
		return nil, nil, fmt.Errorf("%w: booklet imposition requires print plan", ErrUnsupported)
	}
	maxInt := int(^uint(0) >> 1)
	nup, _, err := control.effectiveNUp(maxInt)
	if err != nil {
		return nil, nil, err
	}
	if nup > 1 {
		return nil, nil, fmt.Errorf("%w: N-up imposition requires print plan", ErrUnsupported)
	}
	poster, err := control.poster(maxInt)
	if err != nil {
		return nil, nil, err
	}
	if poster > 1 {
		return nil, nil, fmt.Errorf("%w: poster tiling requires print plan", ErrUnsupported)
	}
	duplex, _, err := control.effectiveDuplex()
	if err != nil {
		return nil, nil, err
	}
	if duplex != PrintSimplex {
		return nil, nil, fmt.Errorf("%w: duplex imposition requires print plan", ErrUnsupported)
	}
	sigPolicy, err := printSignaturePolicy(model, ctx)
	if err != nil {
		return nil, nil, err
	}
	effectivePolicy := sigPolicy
	if walkOptions != nil && walkOptions.Signatures != nil && walkOptions.Signatures.Policy != PrintSignatureFromTicket {
		if walkOptions.Signatures.Policy > PrintSignatureRequireValid {
			return nil, nil, fmt.Errorf("%w: print side signature policy", ErrInvalid)
		}
		effectivePolicy = walkOptions.Signatures.Policy
	}
	if effectivePolicy != PrintSignatureIgnore && p.view.streamIncomplete {
		return nil, nil, fmt.Errorf("%w: digital signature verification requires completed package stream", ErrUnsupported)
	}
	header, err := p.pageHeaderModel(r, ctx)
	if err != nil {
		return nil, nil, err
	}
	page := pageStubFromHeader(header)
	state, err := preparePrintPageState(ctx, model, settingsCfg, page, media, printPageStateOptions{
		validated:            true,
		stripSignatures:      true,
		stripPlanFeatures:    true,
		ignoreUnsupported:    configuration.IgnoreUnsupportedFeatures,
		ignoreColorPlanError: configuration.IgnoreUnsupportedFeatures,
	})
	if err != nil {
		return nil, nil, err
	}
	side := &PrintSide{
		Width:           state.layout.Width,
		Height:          state.layout.Height,
		MediaClip:       state.layout.MediaClip,
		Color:           state.outputColor,
		Resolution:      clonePrintResolution(state.resolution),
		SignaturePolicy: sigPolicy,
		Pages: []PrintPlacement{{
			Page:          p.view.index,
			DocumentIndex: p.view.documentIndex,
			Transform:     state.layout.Transform,
			PageClip:      state.layout.PageClip,
			MediaClip:     state.layout.MediaClip,
			Watermark:     state.watermark,
			Negative:      state.negative,
			Color:         state.colorPlan,
			Resolution:    clonePrintResolution(state.resolution),
		}},
	}
	side.Gutter = printBindingGutter(finishing, *side, PrintSimplex, false)
	effectiveWalk := walkOptions
	if walkOptions == nil || walkOptions.Signatures == nil {
		copied := WalkOptions{}
		if walkOptions != nil {
			copied = *walkOptions
		}
		copied.Signatures = &PrintSignatureOptions{Policy: sigPolicy}
		effectiveWalk = &copied
	} else if walkOptions.Signatures.Policy == PrintSignatureFromTicket {
		copied := *walkOptions
		sigCopy := *walkOptions.Signatures
		sigCopy.Policy = sigPolicy
		copied.Signatures = &sigCopy
		effectiveWalk = &copied
	}
	return side, effectiveWalk, nil
}

// registerPagePart 将完整部件接入前向读取后端，原始部件保存物理范围并释放已结束页面的增量树
// 入参: part 完整逻辑部件
func (p *streamPackage) registerPagePart(part *streamPart) {
	if !p.needsIndex() || part.reclaimed {
		return
	}
	p.preparePagePackage()
	key := strings.ToLower(part.name)
	if _, present := p.pagePkg.parts[key]; present {
		return
	}
	p.pagePkg.names[key] = part.name
	if part.compactData != nil {
		p.pagePkg.parts[key] = []*zip.File{{FileHeader: zip.FileHeader{Name: strings.TrimPrefix(part.name, "/"), UncompressedSize64: part.bytes}}}
	} else {
		for index := 0; index <= part.last; index++ {
			if entry := part.entries[index]; entry != nil {
				p.pagePkg.parts[key] = append(p.pagePkg.parts[key], &zip.File{FileHeader: entry.header})
			}
		}
	}
	part.page = nil
}

// preparePagePackage 建立临时完整部件后端，并通过独立关系快照支持未结束的元数据，不伪造完整部件
func (p *streamPackage) preparePagePackage() {
	if p.needsIndex() && p.pagePkg == nil {
		p.pagePkg = &packageReader{limits: p.options.Limits, warning: p.options.Warning, parts: make(map[string][]*zip.File), names: make(map[string]string), defaults: p.types.defaults, overrides: p.types.overrides, cache: p.cache}
		p.pagePkg.open = func(key string) (io.ReadCloser, error) {
			part := p.parts[key]
			if part == nil || part.reclaimed || part.partiallyReclaimed || part.compactData == nil && (!part.isComplete() || len(part.entries) != part.last+1) {
				return nil, fmt.Errorf("%w: streamed part %s: %w", ErrNotFound, key, fs.ErrNotExist)
			}
			return p.partReader(part), nil
		}
		p.pagePkg.missing = func(key string) {
			if p.pageWait != nil {
				p.pageWait[key] = true
			}
		}
		p.pagePkg.relation = p.relationshipSnapshot
	}
}

// emitPages 在元数据或页面依赖到达后按顺序提供元数据回调与可解析页面，未确认的缺失及关系错误留待最终校验
// 入参: name 到达部件名
// 返回: error 预算、输入、取消、已确定结构或调用方回调错误
func (p *streamPackage) emitPages(name string) error {
	if !p.needsIndex() || p.pagePkg == nil {
		return nil
	}
	if err := checkContext(p.context); err != nil {
		return err
	}
	if err := p.advanceRelationshipPart("/_rels/.rels"); err != nil {
		return err
	}
	if err := p.emitMetadataCallbacks(); err != nil {
		return err
	}
	if err := p.activateStreamIndex(); err != nil {
		return err
	}
	if p.index == nil {
		return nil
	}
	if p.options.OnPage != nil {
		if err := p.updateDiscard(p.index); err != nil {
			return err
		}
		if p.discard != nil && p.discard.checked && !p.discard.loaded {
			if part := p.parts[strings.ToLower(p.discard.target)]; part != nil {
				if err := p.advanceMetadataPart(part.name, "discard-control"); err != nil {
					return err
				}
			}
		}
	}
	if err := p.advanceLayoutIndex(); err != nil {
		return err
	}
	if err := p.emitMetadataCallbacks(); err != nil {
		return err
	}
	if p.options.OnPage == nil {
		return nil
	}
	if err := p.advancePageMarkup(); err != nil {
		return err
	}
	return p.emitReadyPages(name)
}

// streamPageMissingResources 从页面已到达关系中收集当前缺失的必需资源部件键，避免每缺失一项重复全解析整页
// 入参: index 待检查页面序号
// 返回: []string 尚未到达的必需资源小写键列表
func (p *streamPackage) streamPageMissingResources(index int) []string {
	pagePart := p.index.pages[index].Part
	relsKey := strings.ToLower(createdRelationshipPart(pagePart))
	var relations []Relationship
	if _, complete := p.pagePkg.parts[relsKey]; complete {
		items, err := p.index.pkg.relationshipsContext(p.context, pagePart)
		if err != nil {
			return nil
		}
		relations = items
	} else if relsPart := p.parts[relsKey]; relsPart != nil && relsPart.relations != nil && !relsPart.relations.deferred {
		relations = relsPart.relations.items
	} else {
		return nil
	}
	requiredType := formatNamespace(p.index.format) + "/required-resource"
	var missing []string
	seen := make(map[string]bool)
	for _, rel := range relations {
		if rel.Type != requiredType || rel.TargetMode != TargetModeInternal {
			continue
		}
		target, err := resolvePart(pagePart, rel.Target)
		if err != nil {
			return nil
		}
		key := strings.ToLower(target)
		if _, exists := p.pagePkg.parts[key]; !exists && !seen[key] {
			seen[key] = true
			missing = append(missing, key)
		}
	}
	return missing
}

// streamCollectResourceParts 提取单页资源图中全部直接与间接必需资源的规范化去重并按字典序稳定排列的部件URI列表
// 入参: graph 页面资源图, format 文档方言, names 包内原始规范部件名映射
// 返回: []string 规范资源部件URI列表
func streamCollectResourceParts(graph *resourceGraph, format Format, names map[string]string) []string {
	if graph == nil {
		return nil
	}
	resources, err := collectRequiredResources(graph, format)
	if err != nil || len(resources) == 0 {
		return nil
	}
	seen := make(map[string]bool, len(resources))
	parts := make([]string, 0, len(resources))
	for _, dep := range resources {
		key := strings.ToLower(dep.Part)
		if !seen[key] {
			seen[key] = true
			name := names[key]
			if name == "" {
				name = dep.Part
			}
			parts = append(parts, name)
		}
	}
	slices.Sort(parts)
	return parts
}

// emitReadyPages 按当前索引交付依赖完整的页面，缓存缺失必需资源清单与已校验状态以消除重复全解析
// 入参: name 当前到达或已消费的部件名
// 返回: error 页面、资源、预算或回调错误
func (p *streamPackage) emitReadyPages(name string) error {
	if p.options.OnPage == nil || p.index == nil {
		return nil
	}
	if err := p.releaseProcessed(); err != nil {
		return err
	}
	if p.pageHold {
		return nil
	}
	nameKey := strings.ToLower(name)
	if len(p.pageMissing) != 0 {
		if p.pageMissing[nameKey] {
			_, complete := p.pagePkg.parts[nameKey]
			part := p.parts[nameKey]
			relationUpdated := opcRelationshipName(nameKey) && part != nil && part.relations != nil && !part.relations.deferred
			pageClosed := part != nil && part.page != nil && part.page.closed && !part.page.deferred
			if complete || relationUpdated || pageClosed {
				delete(p.pageMissing, nameKey)
			}
		}
		if len(p.pageMissing) != 0 {
			return nil
		}
	} else if len(p.pageWait) != 0 && !p.pageWait[nameKey] {
		return nil
	}
	for p.pages < len(p.index.pages) {
		if err := checkContext(p.context); err != nil {
			return err
		}
		key := strings.ToLower(p.index.pages[p.pages].Part)
		if _, exists := p.pagePkg.parts[key]; !exists {
			part := p.parts[key]
			if part == nil || part.page == nil || !part.page.closed || part.page.deferred {
				p.pageMissing = map[string]bool{key: true}
				p.pageWait = nil
				return nil
			}
		}
		if !p.pageValidated {
			if missing := p.streamPageMissingResources(p.pages); len(missing) != 0 {
				p.pageMissing = make(map[string]bool, len(missing))
				for _, item := range missing {
					p.pageMissing[item] = true
				}
				p.pageWait = nil
				return nil
			}
			p.pageWait = make(map[string]bool)
			arena := acquireSceneArena()
			parsed, err := p.index.readPageForStreamArena(p.context, p.pages, arena)
			if err != nil {
				releaseSceneArena(arena)
				if errors.Is(err, ErrInvalid) || errors.Is(err, ErrUnsupported) || errors.Is(err, fs.ErrNotExist) {
					if len(p.pageWait) == 0 {
						p.pageHold = true
					} else {
						p.pageMissing = p.pageWait
					}
					p.pageWait = nil
					return nil
				}
				p.pageWait = nil
				return err
			}
			p.pageWait = nil
			p.pageMissing = nil
			p.pageValidated = true
			releaseSceneArena(p.pageArena)
			p.pageParsed = parsed
			p.pageArena = arena
			p.pageResources = streamCollectResourceParts(parsed.resources, p.index.format, p.index.pkg.names)
		}
		waits, hold, err := p.streamPageTicketsReady(p.pages)
		if err != nil {
			p.pageParsed = nil
			releaseSceneArena(p.pageArena)
			p.pageArena = nil
			return err
		}
		if hold {
			p.pageHold = true
			p.pageParsed = nil
			releaseSceneArena(p.pageArena)
			p.pageArena = nil
			return nil
		}
		if len(waits) != 0 {
			p.pageWait = make(map[string]bool, len(waits))
			for _, wait := range waits {
				p.pageWait[wait] = true
			}
			return nil
		}
		parsed := p.pageParsed
		arena := p.pageArena
		p.pageParsed = nil
		p.pageArena = nil
		if err := p.notifyPage(p.index, p.pages, parsed, arena); err != nil {
			return err
		}
		p.pages++
		p.pageValidated = false
		p.pageResources = nil
		p.pageWait = nil
		p.pageMissing = nil
		if err := p.advanceDocumentEvents(p.index, false); err != nil {
			return err
		}
	}
	return nil
}

// notifyPage 创建仅供本次回调使用的页面视图，记录交付状态并在纯前向消费模式下回收已消费页面存储
// 入参: source 当前文档索引, index 页面序号, parsed 可选已解析页面，用于复用资源清单与页面模型, parsedArena 与parsed关联的可选池化场景Arena
// 返回: error 回调或取消错误
func (p *streamPackage) notifyPage(source *Reader, index int, parsed *Page, parsedArena *sceneArena) error {
	p.pageWait = nil
	if err := p.advanceDocumentEvents(source, false); err != nil {
		releaseSceneArena(parsedArena)
		return err
	}
	if err := p.startDiscard(source, index); err != nil {
		releaseSceneArena(parsedArena)
		return err
	}
	view := &Reader{pkg: source.pkg, limits: source.limits, warning: source.warning, format: source.format, sequence: source.sequence, documents: source.documents, pages: source.pages, fixedXML: source.fixedXML}
	pageView := &streamPageView{reader: view, owner: p, format: source.format, index: index, streamIncomplete: source == p.index && (!p.centralVerified || p.reclaimed), context: p.context, parsedPage: parsed, parsedPageArena: parsedArena, parsedHeader: pageHeaderFromPage(parsed)}
	defer func() {
		pageView.close()
		view.Close()
	}()
	reference := source.pages[index]
	reference.LinkTargets = append([]string(nil), reference.LinkTargets...)
	docPart, docIndex, pageIndex := source.pageLocation(index)
	if docPart == "" {
		return fmt.Errorf("%w: streamed page document", ErrInvalid)
	}
	pageView.documentIndex = docIndex
	pageView.pageIndex = pageIndex
	if err := p.ensureDocumentStarted(source, docIndex); err != nil {
		return err
	}
	tickets, err := source.pageTicketTargets(p.context, index)
	if err != nil {
		return err
	}
	pageKey := strings.ToLower(reference.Part)
	_, partComplete := source.pkg.parts[pageKey]
	relsPart := createdRelationshipPart(reference.Part)
	relsKey := strings.ToLower(relsPart)
	_, relsComplete := source.pkg.parts[relsKey]
	relsCount := 0
	if rels, relErr := source.pkg.relationshipsContext(p.context, reference.Part); relErr == nil {
		relsCount = len(rels)
	}
	resources := p.pageResources
	if len(resources) == 0 && parsed != nil {
		resources = streamCollectResourceParts(parsed.resources, source.format, source.pkg.names)
	}
	resources = slices.Clone(resources)
	progress := StreamProgress{
		BytesRead:          p.input.count,
		DeliveredPages:     index + 1,
		DiscoveredPages:    len(source.pages),
		DeliveredDocuments: p.deliveredDocuments,
	}
	pageView.resources = resources
	pageView.progress = progress
	page := &StreamPage{Index: index, DocumentPart: docPart, Reference: reference, streamReaderView: streamReaderView{view: pageView}}
	if err := p.options.OnPage(p.context, page); err != nil {
		return err
	}
	if err := checkContext(p.context); err != nil {
		return err
	}
	if p.consumeOnly {
		if !p.deliveredJobSet {
			p.deliveredJobSet = true
			p.deliveredJobTicket = tickets[0]
		}
		if p.deliveredDocTickets == nil {
			p.deliveredDocTickets = make(map[int]string)
		}
		if _, recorded := p.deliveredDocTickets[docIndex]; !recorded {
			p.deliveredDocTickets[docIndex] = tickets[1]
		}
		if pagePart := p.parts[pageKey]; pagePart != nil {
			pagePart.pageDelivered = true
			relsClosed := relsComplete
			if rp := p.parts[relsKey]; rp != nil && rp.relations != nil && rp.relations.closed && !rp.relations.deferred {
				relsClosed = true
			}
			pagePart.deliveredRelsClosed = relsClosed
			if !relsClosed {
				pagePart.deliveredPageTicket = tickets[2]
			}
		}
	} else {
		resourceKeys := make([]string, len(resources))
		for i, res := range resources {
			resourceKeys[i] = strings.ToLower(res)
		}
		p.deliveredPages = append(p.deliveredPages, streamDeliveredPage{
			partComplete:  partComplete,
			relsPart:      relsPart,
			relsComplete:  relsComplete,
			relsCount:     relsCount,
			resourceParts: resourceKeys,
			tickets:       tickets,
		})
	}
	if err := p.reclaimDeliveredPage(source, reference.Part, index, docIndex, pageIndex); err != nil {
		return err
	}
	return p.releaseProcessed()
}

// pageNeedsFinalValidation 检查已流式交付页面在EOF前是否发生了可能影响校验结果的新增或变更
// 入参: r 最终阅读器, index 页面序号, delivered 流式交付时记录的状态
// 返回: bool 是否需要执行最终r.Page全量复检
func (p *streamPackage) pageNeedsFinalValidation(r *Reader, index int, delivered streamDeliveredPage) bool {
	if !delivered.partComplete {
		return true
	}
	relsKey := strings.ToLower(delivered.relsPart)
	_, hasFinalRels := r.pkg.parts[relsKey]
	if !delivered.relsComplete {
		if hasFinalRels {
			return true
		}
	} else if !hasFinalRels {
		return true
	} else if rels, err := r.pkg.relationshipsContext(p.context, r.pages[index].Part); err != nil || len(rels) != delivered.relsCount {
		return true
	}
	for _, resPart := range delivered.resourceParts {
		resRelsKey := strings.ToLower(createdRelationshipPart(resPart))
		if _, hasResRels := r.pkg.parts[resRelsKey]; hasResRels {
			return true
		}
	}
	return false
}

// finishPages 用最终索引核对已交付页面并跳过未发生新变更页的重复全解析，再交付尚未就绪页面
// 入参: r 已完成物理校验的最终阅读器
// 返回: error 页面、资源、回调、预算或取消错误
func (p *streamPackage) finishPages(r *Reader) error {
	if p.options.OnPage == nil {
		return nil
	}
	if p.pages > len(r.pages) {
		return fmt.Errorf("%w: streamed page index conflict", ErrInvalid)
	}
	if p.pages != 0 && (p.index == nil || p.index.format != r.format || p.index.sequence != r.sequence) {
		return fmt.Errorf("%w: streamed fixed representation conflict", ErrInvalid)
	}
	if err := p.updateDiscard(r); err != nil {
		return err
	}
	if p.discard != nil && p.discard.target != "" && !p.discard.loaded {
		if _, err := r.DiscardControl(p.context); err != nil {
			return err
		}
		p.discard.loaded = true
	}
	if err := p.releaseProcessed(); err != nil {
		return err
	}
	for index := range r.pages {
		if err := checkContext(p.context); err != nil {
			return err
		}
		tickets, err := r.pageTicketTargets(p.context, index)
		if err != nil {
			return err
		}
		if index < p.pages {
			if p.index == nil || index >= len(p.index.pages) || p.index.pages[index].Part != r.pages[index].Part || p.index.pages[index].Width != r.pages[index].Width || p.index.pages[index].Height != r.pages[index].Height || !slices.Equal(p.index.pages[index].LinkTargets, r.pages[index].LinkTargets) {
				return fmt.Errorf("%w: streamed page reference conflict", ErrInvalid)
			}
			if !p.consumeOnly {
				if index >= len(p.deliveredPages) || !slices.Equal(p.deliveredPages[index].tickets, tickets) {
					return fmt.Errorf("%w: streamed page print ticket conflict", ErrInvalid)
				}
				if p.pageNeedsFinalValidation(r, index, p.deliveredPages[index]) {
					if _, err := r.Page(p.context, index); err != nil {
						return err
					}
				}
			} else {
				_, docIndex, _ := r.pageLocation(index)
				if p.deliveredJobSet && tickets[0] != p.deliveredJobTicket {
					return fmt.Errorf("%w: streamed page print ticket conflict", ErrInvalid)
				}
				if deliveredDoc, ok := p.deliveredDocTickets[docIndex]; ok && tickets[1] != deliveredDoc {
					return fmt.Errorf("%w: streamed page print ticket conflict", ErrInvalid)
				}
				if pagePart := p.parts[strings.ToLower(r.pages[index].Part)]; pagePart != nil && pagePart.pageDelivered && !pagePart.deliveredRelsClosed && tickets[2] != pagePart.deliveredPageTicket {
					return fmt.Errorf("%w: streamed page print ticket conflict", ErrInvalid)
				}
			}
			continue
		}
		arena := acquireSceneArena()
		parsed, err := r.readPageForStreamArena(p.context, index, arena)
		if err != nil {
			releaseSceneArena(arena)
			return err
		}
		if err := p.notifyPage(r, index, parsed, arena); err != nil {
			return err
		}
		p.pages++
		if err := p.advanceDocumentEvents(r, true); err != nil {
			return err
		}
	}
	return p.releaseProcessed()
}

// streamPotentialPrintTicketMedia 判断内容类型声明在当前方言下是否可能表示打印票据部件
// 入参: format 文档方言, media 已解析的媒体类型字符串
// 返回: bool 是否可能用于打印票据
func streamPotentialPrintTicketMedia(format Format, media string) bool {
	base := opcMediaTypeBase(media)
	if base == "" {
		return false
	}
	if strings.EqualFold(base, printTicketType) {
		return true
	}
	if format != FormatOpenXPS {
		return false
	}
	if strings.EqualFold(base, printTicket2Type) {
		return true
	}
	if standardResourceMedia(base) != 0 {
		return false
	}
	lower := strings.ToLower(base)
	for _, prefix := range [...]string{"image/", "font/", "audio/", "video/", "model/", "application/font-", "application/x-font-"} {
		if strings.HasPrefix(lower, prefix) {
			return false
		}
	}
	for _, known := range []string{
		fixedContentType("fixeddocumentsequence"),
		fixedContentType("fixeddocument"),
		fixedContentType("fixedpage"),
		fixedContentType("documentstructure"),
		fixedContentType("storyfragments"),
		fixedContentType("discard-control"),
		fixedContentType("signaturedefinitions"),
		opcRelsType,
		opcCoreType,
		opcSignatureType,
		opcSignatureOriginType,
		opcCertificateType,
		"application/vnd.ms-package.3dmanufacturing-3dmodel+xml",
		"application/vnd.ms-printing.printcapabilities+xml",
		"application/vnd.ms-printschemacapabilities+xml",
		"application/vnd.ms-printdevicecapabilities+xml",
		"application/vnd.iccprofile",
		"application/pdf",
		"application/zip",
		"application/gzip",
		"application/x-zip-compressed",
	} {
		if strings.EqualFold(base, known) {
			return false
		}
	}
	return true
}

// mayHavePrintTicket 检查内容类型流是否声明了任何可能作为打印票据的媒体类型，内容类型流未完结前保守返回true
// 返回: bool 包内是否可能存在打印票据
func (p *streamPackage) mayHavePrintTicket() bool {
	if p.types == nil || p.index == nil {
		return false
	}
	if !p.typesComplete {
		return true
	}
	for _, media := range p.types.defaults {
		if streamPotentialPrintTicketMedia(p.index.format, media) {
			return true
		}
	}
	for _, media := range p.types.overrides {
		if streamPotentialPrintTicketMedia(p.index.format, media) {
			return true
		}
	}
	return false
}

// pageTicketTargets 按作业、文档及页面顺序提取规范化打印票据目标URI切片，用于流式交付一致性复核
// 入参: ctx 取消Context, index 全局页序号
// 返回: []string 三级票据目标小写URI切片, error 关系、取消或预算错误
func (r *Reader) pageTicketTargets(ctx context.Context, index int) ([]string, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if index < 0 || index >= len(r.pages) {
		return nil, fmt.Errorf("%w: page index out of range: %d", ErrInvalid, index)
	}
	pagePart := r.pages[index].Part
	docPart, _, _ := r.pageLocation(index)
	if docPart == "" {
		return nil, fmt.Errorf("%w: streamed page document", ErrInvalid)
	}
	result := make([]string, 3)
	for level, source := range [3]string{r.sequence, docPart, pagePart} {
		relations, err := r.pkg.relationshipsContext(ctx, source)
		if err != nil {
			return nil, err
		}
		target, err := printTicketTarget(source, relations, r.format)
		if err != nil {
			return nil, err
		}
		if target != "" {
			result[level] = strings.ToLower(target)
		}
	}
	return result, nil
}

// streamRelsPossible 检查内容类型流是否允许指定关系部件在包中出现，内容类型流未完结前保守返回true
// 入参: relsKey 关系部件的小写规范URI
// 返回: bool 该关系部件是否可能存在于当前包
func (p *streamPackage) streamRelsPossible(relsKey string) bool {
	if p.types == nil {
		return false
	}
	if !p.typesComplete {
		return true
	}
	if p.types.overrides[relsKey] != "" {
		return true
	}
	return p.types.defaults["rels"] != ""
}

// streamPageTicketsReady 按TicketPolicy检查页面三级关系及打印票据部件是否就绪
// 入参: index 待交付页面序号
// 返回: []string 等待到达的部件键列表, bool 是否遇到确定错误需暂缓至最终校验, error 预算或取消错误
func (p *streamPackage) streamPageTicketsReady(index int) ([]string, bool, error) {
	pagePart := p.index.pages[index].Part
	docPart, _, _ := p.index.pageLocation(index)
	if docPart == "" {
		return nil, false, nil
	}
	mayTicket := p.mayHavePrintTicket()
	strict := p.options.TicketPolicy != StreamTicketsInterleaved
	var waits []string
	for _, source := range []string{p.index.sequence, docPart, pagePart} {
		if err := checkContext(p.context); err != nil {
			return nil, false, err
		}
		relsKey := strings.ToLower(createdRelationshipPart(source))
		if _, complete := p.pagePkg.parts[relsKey]; complete {
			relations, err := p.index.pkg.relationshipsContext(p.context, source)
			if err != nil {
				if errors.Is(err, ErrLimit) || errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
					return nil, false, err
				}
				return nil, true, nil
			}
			target, err := printTicketTarget(source, relations, p.index.format)
			if err != nil {
				return nil, true, nil
			}
			if target != "" {
				targetKey := strings.ToLower(target)
				if _, exists := p.pagePkg.parts[targetKey]; !exists {
					waits = append(waits, targetKey)
				}
			}
			continue
		}
		if relsPart := p.parts[relsKey]; relsPart != nil && !relsPart.reclaimed {
			if relsPart.relations == nil || relsPart.relations.deferred {
				if mayTicket {
					waits = append(waits, relsKey)
				}
				continue
			}
			target, err := printTicketTarget(source, relsPart.relations.items, p.index.format)
			if err != nil {
				return nil, true, nil
			}
			if target != "" {
				targetKey := strings.ToLower(target)
				if _, exists := p.pagePkg.parts[targetKey]; !exists {
					waits = append(waits, targetKey)
				}
			} else if !relsPart.relations.closed && mayTicket && strict {
				waits = append(waits, relsKey)
			}
			continue
		}
		if strict && mayTicket && p.streamRelsPossible(relsKey) {
			waits = append(waits, relsKey)
		}
	}
	return waits, false, nil
}

// streamPrintTicketHierarchy 在流式视图读锁内按作业、文档及页面顺序读取已关联票据
// 入参: ctx 取消Context, index 页面序号, limits 载荷预算
// 返回: []PrintTicket 独立票据链, error 状态、关联、读取、资源或取消错误
func (r *Reader) streamPrintTicketHierarchy(ctx context.Context, index int, limits Limits) ([]PrintTicket, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if index < 0 || index >= len(r.pages) {
		return nil, fmt.Errorf("%w: page index out of range: %d", ErrInvalid, index)
	}
	page := r.pages[index].Part
	document, _, _ := r.pageLocation(index)
	if document == "" {
		return nil, fmt.Errorf("%w: streamed page document", ErrInvalid)
	}
	sources := [3]struct {
		part  string
		scope PrintScope
	}{
		{r.sequence, PrintScopeJob},
		{document, PrintScopeDocument},
		{page, PrintScopePage},
	}
	var result []PrintTicket
	remaining := min(r.limits.MaxPackageBytes, r.limits.MaxMetadataBytes, limits.MaxPackageBytes, limits.MaxMetadataBytes)
	for _, source := range sources {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		canonical, err := opcPartName(source.part)
		if err != nil {
			return nil, err
		}
		relations, err := r.pkg.relationshipsContext(ctx, canonical)
		if err != nil {
			return nil, err
		}
		part, err := printTicketTarget(canonical, relations, r.format)
		if err != nil {
			return nil, err
		}
		if part == "" {
			continue
		}
		typeName, err := r.pkg.contentType(part)
		if err != nil {
			return nil, &PartError{Part: part, Err: err}
		}
		sourceName := r.pkg.names[strings.ToLower(canonical)]
		if sourceName == "" {
			sourceName = canonical
		}
		partName := r.pkg.names[strings.ToLower(part)]
		if partName == "" {
			partName = part
		}
		ticket := PrintTicket{Source: sourceName, Part: partName, Scope: source.scope, ContentType: typeName}
		if err := r.readPrintTicketData(&ticket, min(remaining, r.limits.MaxPartBytes, limits.MaxPartBytes), ctx); err != nil {
			return nil, err
		}
		remaining -= int64(len(ticket.Data))
		result = append(result, ticket)
	}
	return result, nil
}

// streamReadPrintSettingsCached 在流式视图读锁内合并基础设置与三级PrintTicket，并复用作业与文档级已解析票据缓存
// 入参: ctx 取消Context, index 页面序号, defaults 基础设置, options 输出过滤及资源参数, owner 流式包缓存持有者，可为nil
// 返回: *PrintSettings 独立合并设置, error 状态、读取、合并或取消错误
func (r *Reader) streamReadPrintSettingsCached(ctx context.Context, index int, defaults *PrintSettings, options *PrintSettingsOptions, owner *streamPackage) (*PrintSettings, error) {
	configuration, err := printSettingsOptions(ctx, options)
	if err != nil {
		return nil, err
	}
	if err := checkContext(configuration.context); err != nil {
		return nil, err
	}
	if index < 0 || index >= len(r.pages) {
		return nil, fmt.Errorf("%w: page index out of range: %d", ErrInvalid, index)
	}
	pagePart := r.pages[index].Part
	docPart, _, _ := r.pageLocation(index)
	if docPart == "" {
		return nil, fmt.Errorf("%w: streamed page document", ErrInvalid)
	}
	outputScope := configuration.Scope
	configuration.Scope = PrintScopeUnknown
	empty := &PrintSettings{Version: 1}
	if defaults == nil {
		defaults = empty
	}
	result, err := validatePrintSettingsModel(defaults, configuration, printDocumentTicket)
	if err != nil {
		return nil, err
	}
	if err := validatePrintSettingsOutputBudget(result, configuration, printDocumentTicket); err != nil {
		return nil, err
	}
	sources := [3]struct {
		part  string
		scope PrintScope
	}{
		{r.sequence, PrintScopeJob},
		{docPart, PrintScopeDocument},
		{pagePart, PrintScopePage},
	}
	remaining := min(r.limits.MaxPackageBytes, r.limits.MaxMetadataBytes, configuration.Limits.MaxPackageBytes, configuration.Limits.MaxMetadataBytes)
	for _, source := range sources {
		if err := checkContext(configuration.context); err != nil {
			return nil, err
		}
		canonical, err := opcPartName(source.part)
		if err != nil {
			return nil, err
		}
		relations, err := r.pkg.relationshipsContext(configuration.context, canonical)
		if err != nil {
			return nil, err
		}
		part, err := printTicketTarget(canonical, relations, r.format)
		if err != nil {
			return nil, err
		}
		if part == "" {
			continue
		}
		partName := r.pkg.names[strings.ToLower(part)]
		if partName == "" {
			partName = part
		}
		local := configuration.PrintSettingsOptions
		local.Scope = source.scope
		cacheKey := streamTicketCacheKey{
			part:                 strings.ToLower(part),
			scope:                source.scope,
			limits:               local.Limits,
			maxNumericDigits:     local.MaxNumericDigits,
			maxOptionComparisons: local.MaxOptionComparisons,
		}
		var settings *PrintSettings
		if owner != nil && source.scope != PrintScopePage {
			if cached, hit := owner.getCachedTicket(cacheKey); hit {
				maxSingle := min(remaining, r.limits.MaxPartBytes, configuration.Limits.MaxPartBytes)
				if cached.size > maxSingle {
					return nil, &PartError{Part: partName, Err: fmt.Errorf("%w: print ticket bytes", ErrLimit)}
				}
				remaining -= cached.size
				settings = cached.settings
			}
		}
		if settings == nil {
			typeName, err := r.pkg.contentType(part)
			if err != nil {
				return nil, &PartError{Part: part, Err: err}
			}
			sourceName := r.pkg.names[strings.ToLower(canonical)]
			if sourceName == "" {
				sourceName = canonical
			}
			ticket := PrintTicket{Source: sourceName, Part: partName, Scope: source.scope, ContentType: typeName}
			if err := r.readPrintTicketData(&ticket, min(remaining, r.limits.MaxPartBytes, configuration.Limits.MaxPartBytes), configuration.context); err != nil {
				return nil, err
			}
			remaining -= int64(len(ticket.Data))
			settings, err = ticket.Settings(configuration.context, &local)
			if err != nil {
				return nil, &PartError{Part: ticket.Part, Err: err}
			}
			if owner != nil && source.scope != PrintScopePage {
				owner.putCachedTicket(cacheKey, settings, int64(len(ticket.Data)))
			}
		}
		result, err = mergeStreamPrintSettings(configuration.context, result, settings, configuration, PrintScopeUnknown)
		if err != nil {
			return nil, &PartError{Part: partName, Err: err}
		}
	}
	if outputScope != PrintScopeUnknown {
		configuration.Scope = outputScope
		filtered, err := validatePrintSettingsModel(result, configuration, printDocumentTicket)
		if err != nil {
			return nil, err
		}
		if err := validatePrintSettingsOutputBudget(filtered, configuration, printDocumentTicket); err != nil {
			return nil, err
		}
		return filtered, nil
	}
	return result, checkContext(configuration.context)
}

// getCachedTicket 并发安全读取作业或文档级已解析打印设置缓存
// 入参: key 票据缓存键
// 返回: streamCachedTicket 缓存设置与字节数, bool 是否命中
func (p *streamPackage) getCachedTicket(key streamTicketCacheKey) (streamCachedTicket, bool) {
	p.ticketMu.RLock()
	defer p.ticketMu.RUnlock()
	if p.ticketCache == nil {
		return streamCachedTicket{}, false
	}
	value, ok := p.ticketCache[key]
	return value, ok
}

// putCachedTicket 并发安全写入作业或文档级已解析打印设置缓存
// 入参: key 票据缓存键, settings 已校验只读设置, size 原始票据字节数
func (p *streamPackage) putCachedTicket(key streamTicketCacheKey, settings *PrintSettings, size int64) {
	p.ticketMu.Lock()
	defer p.ticketMu.Unlock()
	if p.ticketCache == nil {
		p.ticketCache = make(map[streamTicketCacheKey]streamCachedTicket)
	}
	p.ticketCache[key] = streamCachedTicket{settings: settings, size: size}
}

// evictDocumentTicketCache 清理文档级打印设置缓存条目以在多文档流式作业中控制内存
func (p *streamPackage) evictDocumentTicketCache() {
	p.ticketMu.Lock()
	defer p.ticketMu.Unlock()
	for key := range p.ticketCache {
		if key.scope == PrintScopeDocument {
			delete(p.ticketCache, key)
		}
	}
}

// streamReadCorePropertiesPart 直接按已确定的核心属性部件URI读取并校验核心属性，支持根关系已回收的后置到达场景
// 入参: ctx 取消Context, part 核心属性部件URI, relaxDates 是否跳过无效日期声明
// 返回: *CoreProperties 独立核心属性或nil, bool 是否已到达, error 类型、解析、预算或取消错误
func (r *Reader) streamReadCorePropertiesPart(ctx context.Context, part string, relaxDates bool) (*CoreProperties, bool, error) {
	if err := checkContext(ctx); err != nil {
		return nil, false, err
	}
	key := strings.ToLower(part)
	if _, exists := r.pkg.parts[key]; !exists {
		return nil, false, nil
	}
	media, err := r.pkg.contentType(part)
	if err != nil {
		return nil, false, &PartError{Part: part, Err: err}
	}
	if !strings.EqualFold(media, opcCoreType) {
		return nil, false, &PartError{Part: part, Err: fmt.Errorf("%w: core properties content type %q", ErrInvalid, media)}
	}
	data, err := r.pkg.readItemsContext(ctx, key, min(r.limits.MaxMetadataBytes, r.limits.MaxPartBytes))
	if err != nil {
		return nil, false, &PartError{Part: part, Err: err}
	}
	root, content, err := decodeXMLContent(data, r.limits, ctx)
	if err == nil {
		var result *CoreProperties
		result, err = parseCorePropertiesWithOptions(root, content, part, relaxDates)
		if err == nil {
			if err := checkContext(ctx); err != nil {
				return nil, false, err
			}
			result.Part = part
			return result, true, nil
		}
	}
	return nil, false, &PartError{Part: part, Err: err}
}

// streamCorePropertiesTarget 从包根关系列表中解析唯一的核心属性目标部件URI，未关联返回空字符串
// 入参: relations 包根关系列表
// 返回: string 目标部件URI, error 多重关系、外部目标或非法URI错误
func streamCorePropertiesTarget(relations []Relationship) (string, error) {
	part := ""
	for _, relation := range relations {
		if relation.Type != opcCoreRel {
			continue
		}
		if part != "" {
			return "", fmt.Errorf("%w: multiple package core properties relationships", ErrInvalid)
		}
		if relation.TargetMode != TargetModeInternal {
			return "", fmt.Errorf("%w: external package core properties", ErrInvalid)
		}
		var err error
		part, err = resolvePart("/", relation.Target)
		if err != nil {
			return "", err
		}
	}
	return part, nil
}

// streamReadCorePropertiesIfPresent 若包级核心属性已关联且目标部件已到达则解析返回，尚未到达时返回nil
// 入参: ctx 取消Context, relaxDates 是否跳过无效日期声明
// 返回: *CoreProperties 独立核心属性或nil, bool 是否命中已到达核心属性, error 关系、类型、解析、预算或取消错误
func (r *Reader) streamReadCorePropertiesIfPresent(ctx context.Context, relaxDates bool) (*CoreProperties, bool, error) {
	if err := checkContext(ctx); err != nil {
		return nil, false, err
	}
	relations, err := r.pkg.relationshipsContext(ctx, "/")
	if err != nil {
		return nil, false, &PartError{Part: "/", Err: err}
	}
	part, err := streamCorePropertiesTarget(relations)
	if err != nil || part == "" {
		return nil, false, err
	}
	return r.streamReadCorePropertiesPart(ctx, part, relaxDates)
}

// streamReadStoryFragmentsTarget 解析页面关系中的StoryFragments目标部件URI，未关联返回空字符串
// 入参: pagePart 页面部件URI, relations 页面关系列表, format 文档方言
// 返回: string 目标部件URI, error 外部目标、非法URI或多目标错误
func streamReadStoryFragmentsTarget(pagePart string, relations []Relationship, format Format) (string, error) {
	part := ""
	typeURI := formatNamespace(format) + "/storyfragments"
	for _, relation := range relations {
		if relation.Type != typeURI {
			continue
		}
		if relation.TargetMode != TargetModeInternal {
			return "", &PartError{Part: pagePart, Err: fmt.Errorf("%w: external StoryFragments part", ErrInvalid)}
		}
		target, err := resolvePart(pagePart, relation.Target)
		if err != nil {
			return "", &PartError{Part: pagePart, Err: err}
		}
		if part != "" && !strings.EqualFold(part, target) {
			return "", &PartError{Part: pagePart, Err: fmt.Errorf("%w: multiple distinct StoryFragments parts", ErrInvalid)}
		}
		part = target
	}
	return part, nil
}

// streamReadStoryFragmentsPart 直接按已确定的StoryFragments部件URI读取并校验故事片段，支持页面关系已被回收的后置到达场景
// 入参: ctx 取消Context, part 故事片段部件URI
// 返回: *StoryFragments 独立片段数据或nil, bool 是否已到达, error 媒体类型、结构、预算或取消错误
func (r *Reader) streamReadStoryFragmentsPart(ctx context.Context, part string) (*StoryFragments, bool, error) {
	if err := checkContext(ctx); err != nil {
		return nil, false, err
	}
	key := strings.ToLower(part)
	if _, exists := r.pkg.parts[key]; !exists {
		return nil, false, nil
	}
	media, err := r.pkg.contentType(part)
	if err != nil {
		return nil, false, &PartError{Part: part, Err: err}
	}
	if !matchStandardContentType(r.format, media, fixedContentType("storyfragments")) {
		return nil, false, &PartError{Part: part, Err: fmt.Errorf("%w: StoryFragments content type %q", ErrInvalid, media)}
	}
	data, err := r.pkg.readItemsContext(ctx, key, r.limits.MaxPartBytes)
	if err != nil {
		return nil, false, &PartError{Part: part, Err: err}
	}
	relax := r.warning != nil
	root, err := decodeXMLVisit(data, r.limits, func(_ xml.Token, _ *xmlElement) error { return checkContext(ctx) })
	if err == nil {
		root, err = preprocessXMLContext(root, structureNamespaces(r.format, relax), ctx)
	}
	if err != nil {
		return nil, false, &PartError{Part: part, Err: err}
	}
	if !matchStructureNamespace(root.Name.Space, r.format, relax) || root.Name.Local != "StoryFragments" {
		return nil, false, &PartError{Part: part, Element: root.Name.Local, Err: fmt.Errorf("%w: expected StoryFragments root", ErrInvalid)}
	}
	result, err := parseStoryFragments(root, root.Name.Space, r.limits.MaxXMLDepth)
	if err != nil {
		return nil, false, &PartError{Part: part, Element: root.Name.Local, Err: err}
	}
	if err := checkContext(ctx); err != nil {
		return nil, false, err
	}
	if root.Name.Space != structureNamespace(r.format) {
		emitWarning(r.warning, Diagnostic{Part: part, Element: root.Name.Local, Message: fmt.Sprintf("cross-dialect structure namespace %q used in %s document", root.Name.Space, r.format)})
	}
	result.Part = part
	return result, true, nil
}

// streamReadStoryFragmentsIfPresent 若指定页面已关联故事片段部件且目标已到达则解析返回，未关联或尚未到达时返回nil
// 入参: ctx 取消Context, pagePart 页面部件URI
// 返回: *StoryFragments 独立片段数据或nil, error 关系、媒体类型、结构、预算或取消错误
func (r *Reader) streamReadStoryFragmentsIfPresent(ctx context.Context, pagePart string) (*StoryFragments, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	relations, err := r.pkg.relationshipsContext(ctx, pagePart)
	if err != nil {
		return nil, &PartError{Part: pagePart, Err: err}
	}
	part, err := streamReadStoryFragmentsTarget(pagePart, relations, r.format)
	if err != nil || part == "" {
		return nil, err
	}
	result, _, err := r.streamReadStoryFragmentsPart(ctx, part)
	return result, err
}

// streamReadDocumentStructureTarget 解析文档关系中的DocumentStructure目标部件URI，未关联返回空字符串
// 入参: docPart 固定文档部件URI, relations 文档关系列表, format 文档方言
// 返回: string 目标部件URI, error 外部目标、非法URI或多目标错误
func streamReadDocumentStructureTarget(docPart string, relations []Relationship, format Format) (string, error) {
	part := ""
	typeURI := formatNamespace(format) + "/documentstructure"
	for _, relation := range relations {
		if relation.Type != typeURI {
			continue
		}
		if relation.TargetMode != TargetModeInternal {
			return "", &PartError{Part: docPart, Err: fmt.Errorf("%w: external DocumentStructure part", ErrInvalid)}
		}
		target, err := resolvePart(docPart, relation.Target)
		if err != nil {
			return "", &PartError{Part: docPart, Err: err}
		}
		if part != "" && !strings.EqualFold(part, target) {
			return "", &PartError{Part: docPart, Err: fmt.Errorf("%w: multiple distinct DocumentStructure parts", ErrInvalid)}
		}
		part = target
	}
	return part, nil
}

// streamReadDocumentStructurePart 直接按已确定的结构部件URI读取并校验文档结构，支持文档关系已被回收的后置到达场景
// 入参: ctx 取消Context, part 文档结构部件URI, pageLimit 当前允许校验的故事页码上限
// 返回: *DocumentStructure 独立文档结构或nil, bool 是否已到达, int 故事引用的最大页码, error 类型、格式、预算或取消错误
func (r *Reader) streamReadDocumentStructurePart(ctx context.Context, part string, pageLimit int) (*DocumentStructure, bool, int, error) {
	if err := checkContext(ctx); err != nil {
		return nil, false, 0, err
	}
	key := strings.ToLower(part)
	if _, exists := r.pkg.parts[key]; !exists {
		return nil, false, 0, nil
	}
	media, err := r.pkg.contentType(part)
	if err != nil {
		return nil, false, 0, &PartError{Part: part, Err: err}
	}
	if !matchStandardContentType(r.format, media, fixedContentType("documentstructure")) {
		return nil, false, 0, &PartError{Part: part, Err: fmt.Errorf("%w: DocumentStructure content type %q", ErrInvalid, media)}
	}
	data, err := r.pkg.readItemsContext(ctx, key, r.limits.MaxPartBytes)
	if err != nil {
		return nil, false, 0, &PartError{Part: part, Err: err}
	}
	relax := r.warning != nil
	root, err := decodeXMLVisit(data, r.limits, func(_ xml.Token, _ *xmlElement) error { return checkContext(ctx) })
	if err == nil {
		root, err = preprocessXMLContext(root, structureNamespaces(r.format, relax), ctx)
	}
	if err != nil {
		return nil, false, 0, &PartError{Part: part, Err: err}
	}
	if !matchStructureNamespace(root.Name.Space, r.format, relax) || root.Name.Local != "DocumentStructure" {
		return nil, false, 0, &PartError{Part: part, Element: root.Name.Local, Err: fmt.Errorf("%w: expected DocumentStructure root", ErrInvalid)}
	}
	result, err := parseDocumentStructure(root, root.Name.Space, pageLimit)
	if err != nil {
		return nil, false, 0, &PartError{Part: part, Element: root.Name.Local, Err: err}
	}
	if err := checkContext(ctx); err != nil {
		return nil, false, 0, err
	}
	if root.Name.Space != structureNamespace(r.format) {
		emitWarning(r.warning, Diagnostic{Part: part, Element: root.Name.Local, Message: fmt.Sprintf("cross-dialect structure namespace %q used in %s document", root.Name.Space, r.format)})
	}
	result.Part = part
	maxPage := 0
	for _, story := range result.Stories {
		for _, frag := range story.Fragments {
			if frag.PageNumber > maxPage {
				maxPage = frag.PageNumber
			}
		}
	}
	return result, true, maxPage, nil
}

// streamReadDocumentStructureIfPresent 若指定固定文档已关联结构部件且目标已到达则解析返回，尚未到达时返回nil
// 入参: ctx 取消Context, docPart 固定文档部件URI, pageLimit 当前允许校验的故事页码上限
// 返回: *DocumentStructure 独立文档结构或nil, bool 是否已到达, int 故事引用的最大页码, error 关系、格式、预算或取消错误
func (r *Reader) streamReadDocumentStructureIfPresent(ctx context.Context, docPart string, pageLimit int) (*DocumentStructure, bool, int, error) {
	if err := checkContext(ctx); err != nil {
		return nil, false, 0, err
	}
	relations, err := r.pkg.relationshipsContext(ctx, docPart)
	if err != nil {
		return nil, false, 0, &PartError{Part: docPart, Err: err}
	}
	part, err := streamReadDocumentStructureTarget(docPart, relations, r.format)
	if err != nil || part == "" {
		return nil, false, 0, err
	}
	return r.streamReadDocumentStructurePart(ctx, part, pageLimit)
}

// streamReadJobPrintSettingsIfPresent 若作业级PrintTicket已关联且目标部件已到达则解析返回并写入缓存
// 入参: ctx 取消Context, owner 流式包缓存持有者
// 返回: *PrintSettings 独立作业打印设置或nil, string 命中的票据部件URI, bool 是否已到达, error 关系、读取、格式、预算或取消错误
func (r *Reader) streamReadJobPrintSettingsIfPresent(ctx context.Context, owner *streamPackage) (*PrintSettings, string, bool, error) {
	if err := checkContext(ctx); err != nil {
		return nil, "", false, err
	}
	target := ""
	if owner.jobTicketTarget != "" {
		target = owner.jobTicketTarget
	} else {
		relations, err := r.pkg.relationshipsContext(ctx, r.sequence)
		if err != nil {
			if errors.Is(err, ErrNotFound) {
				return nil, "", false, nil
			}
			return nil, "", false, err
		}
		target, err = printTicketTarget(r.sequence, relations, r.format)
		if err != nil {
			return nil, "", false, err
		}
		if target != "" {
			owner.jobTicketTarget = target
		}
	}
	if target == "" {
		return nil, "", false, nil
	}
	key := strings.ToLower(target)
	if _, exists := r.pkg.parts[key]; !exists {
		return nil, target, false, nil
	}
	opts := PrintSettingsOptions{Scope: PrintScopeJob, Limits: r.limits}
	normalized, err := printSettingsOptions(ctx, &opts)
	if err != nil {
		return nil, target, false, err
	}
	cacheKey := streamTicketCacheKey{
		part:                 key,
		scope:                PrintScopeJob,
		limits:               normalized.Limits,
		maxNumericDigits:     normalized.MaxNumericDigits,
		maxOptionComparisons: normalized.MaxOptionComparisons,
	}
	if cached, hit := owner.getCachedTicket(cacheKey); hit {
		return printCloneSettings(cached.settings), target, true, nil
	}
	typeName, err := r.pkg.contentType(target)
	if err != nil {
		return nil, target, false, &PartError{Part: target, Err: err}
	}
	partName := r.pkg.names[key]
	if partName == "" {
		partName = target
	}
	sourceName := r.pkg.names[strings.ToLower(r.sequence)]
	if sourceName == "" {
		sourceName = r.sequence
	}
	ticket := PrintTicket{Source: sourceName, Part: partName, Scope: PrintScopeJob, ContentType: typeName}
	if err := r.readPrintTicketData(&ticket, min(r.limits.MaxMetadataBytes, r.limits.MaxPartBytes, r.limits.MaxPackageBytes), ctx); err != nil {
		return nil, target, false, err
	}
	if known, capabilities := printResourceMedia(ticket.ContentType); !known || capabilities {
		return nil, target, false, &PartError{Part: ticket.Part, Err: fmt.Errorf("%w: print ticket format %s", ErrUnsupported, ticket.ContentType)}
	}
	settings, err := decodeStreamPrintTicket(ctx, ticket.Data, normalized)
	if err != nil {
		return nil, target, false, &PartError{Part: ticket.Part, Err: err}
	}
	owner.putCachedTicket(cacheKey, settings, int64(len(ticket.Data)))
	if tp := owner.parts[key]; tp != nil {
		tp.ticketVerifiedScopes |= streamTicketScopeBit(PrintScopeJob)
	}
	return printCloneSettings(settings), target, true, nil
}

// cloneOptionalString 深拷贝可选字符串指针，确保调用方修改不影响流式缓存
// 入参: value 原始指针
// 返回: *string 独立指针副本
func cloneOptionalString(value *string) *string {
	if value == nil {
		return nil
	}
	copied := *value
	return &copied
}

// cloneCoreProperties 构造CoreProperties的完整独立深拷贝
// 入参: src 原始核心属性
// 返回: *CoreProperties 独立深拷贝
func cloneCoreProperties(src *CoreProperties) *CoreProperties {
	dst := &CoreProperties{
		Part:           src.Part,
		Category:       cloneOptionalString(src.Category),
		ContentStatus:  cloneOptionalString(src.ContentStatus),
		ContentType:    cloneOptionalString(src.ContentType),
		Created:        cloneOptionalString(src.Created),
		Creator:        cloneOptionalString(src.Creator),
		Description:    cloneOptionalString(src.Description),
		Identifier:     cloneOptionalString(src.Identifier),
		Keywords:       cloneOptionalString(src.Keywords),
		Language:       cloneOptionalString(src.Language),
		LastModifiedBy: cloneOptionalString(src.LastModifiedBy),
		LastPrinted:    cloneOptionalString(src.LastPrinted),
		Modified:       cloneOptionalString(src.Modified),
		Revision:       cloneOptionalString(src.Revision),
		Subject:        cloneOptionalString(src.Subject),
		Title:          cloneOptionalString(src.Title),
		Version:        cloneOptionalString(src.Version),
	}
	if len(src.KeywordValues) != 0 {
		dst.KeywordValues = make([]CoreKeyword, len(src.KeywordValues))
		for i, item := range src.KeywordValues {
			dst.KeywordValues[i] = CoreKeyword{Value: item.Value, Language: cloneOptionalString(item.Language), IsText: item.IsText}
		}
	}
	if len(src.Languages) != 0 {
		dst.Languages = maps.Clone(src.Languages)
	}
	if len(src.Diagnostics) != 0 {
		dst.Diagnostics = slices.Clone(src.Diagnostics)
	}
	return dst
}

// cloneDocumentStructure 构造DocumentStructure的完整独立深拷贝
// 入参: src 原始文档结构
// 返回: *DocumentStructure 独立深拷贝
func cloneDocumentStructure(src *DocumentStructure) *DocumentStructure {
	dst := &DocumentStructure{Part: src.Part}
	if src.Outline != nil {
		outline := &DocumentOutline{Language: src.Outline.Language}
		if len(src.Outline.Entries) != 0 {
			outline.Entries = make([]OutlineEntry, len(src.Outline.Entries))
			for i, entry := range src.Outline.Entries {
				outline.Entries[i] = OutlineEntry{Level: entry.Level, Target: entry.Target, Description: entry.Description, Language: cloneOptionalString(entry.Language)}
			}
		}
		dst.Outline = outline
	}
	if len(src.Stories) != 0 {
		dst.Stories = make([]Story, len(src.Stories))
		for i, story := range src.Stories {
			copied := Story{Name: story.Name}
			if len(story.Fragments) != 0 {
				copied.Fragments = make([]StoryFragmentReference, len(story.Fragments))
				for j, frag := range story.Fragments {
					copied.Fragments[j] = StoryFragmentReference{PageNumber: frag.PageNumber, FragmentName: cloneOptionalString(frag.FragmentName)}
				}
			}
			dst.Stories[i] = copied
		}
	}
	return dst
}

// cloneContentStructures 递归构造语义内容结构切片的独立深拷贝
// 入参: src 原始语义结构切片
// 返回: []ContentStructure 独立深拷贝切片
func cloneContentStructures(src []ContentStructure) []ContentStructure {
	if len(src) == 0 {
		return nil
	}
	dst := make([]ContentStructure, len(src))
	for i, item := range src {
		dst[i] = ContentStructure{
			Kind:          item.Kind,
			NameReference: item.NameReference,
			Marker:        cloneOptionalString(item.Marker),
			RowSpan:       item.RowSpan,
			ColumnSpan:    item.ColumnSpan,
			Children:      cloneContentStructures(item.Children),
		}
	}
	return dst
}

// cloneStoryFragments 构造StoryFragments的完整独立深拷贝
// 入参: src 原始故事片段
// 返回: *StoryFragments 独立深拷贝
func cloneStoryFragments(src *StoryFragments) *StoryFragments {
	dst := &StoryFragments{Part: src.Part}
	if len(src.Fragments) != 0 {
		dst.Fragments = make([]StoryFragment, len(src.Fragments))
		for i, frag := range src.Fragments {
			dst.Fragments[i] = StoryFragment{
				StoryName:    cloneOptionalString(frag.StoryName),
				FragmentName: cloneOptionalString(frag.FragmentName),
				Type:         frag.Type,
				BreakBefore:  frag.BreakBefore,
				BreakAfter:   frag.BreakAfter,
				Content:      cloneContentStructures(frag.Content),
			}
		}
	}
	return dst
}

// emitMetadataCallbacks 在作业票据、核心属性、文档结构或故事片段就绪时立即触发对应流式回调并缓存结果
// 返回: error 解析、预算、回调或取消错误
func (p *streamPackage) emitMetadataCallbacks() error {
	if p.pagePkg == nil {
		return nil
	}
	if p.options.OnJobPrintTicket != nil && !p.jobTicketDelivered && p.index != nil {
		if err := checkContext(p.context); err != nil {
			return err
		}
		settings, target, arrived, err := p.index.streamReadJobPrintSettingsIfPresent(p.context, p)
		if err != nil {
			return err
		}
		if arrived {
			p.jobTicketDelivered = true
			if err := p.options.OnJobPrintTicket(p.context, settings); err != nil {
				return err
			}
			if err := checkContext(p.context); err != nil {
				return err
			}
			if p.consumeOnly && p.ownedMemory != nil && p.options.OnPage == nil && target != "" {
				p.compactPartStorage(p.parts[strings.ToLower(target)], true)
			}
		}
	}
	if p.options.OnCoreProperties != nil && !p.corePropsDelivered {
		if err := checkContext(p.context); err != nil {
			return err
		}
		probe := &Reader{pkg: p.pagePkg, limits: p.options.Limits, warning: p.options.Warning}
		var props *CoreProperties
		var arrived bool
		var err error
		if p.corePropsTarget != "" {
			props, arrived, err = probe.streamReadCorePropertiesPart(p.context, p.corePropsTarget, p.options.CoreProperties.RelaxInvalidDates)
		} else {
			props, arrived, err = probe.streamReadCorePropertiesIfPresent(p.context, p.options.CoreProperties.RelaxInvalidDates)
		}
		if err != nil {
			return err
		}
		if arrived {
			p.corePropsDelivered = true
			p.corePropsCached = props
			if err := p.options.OnCoreProperties(p.context, cloneCoreProperties(props)); err != nil {
				return err
			}
			if err := checkContext(p.context); err != nil {
				return err
			}
			if p.consumeOnly && p.ownedMemory != nil {
				p.requestReclaimPart(strings.ToLower(props.Part))
			}
		}
	}
	if p.options.OnDocumentStructure != nil && p.index != nil {
		if p.docStructDelivered == nil {
			p.docStructDelivered = make(map[int]bool)
			p.docStructCached = make(map[int]*DocumentStructure)
			p.docStructMaxPage = make(map[int]int)
		}
		for docIdx := range p.index.documents {
			if p.docStructDelivered[docIdx] {
				continue
			}
			if err := checkContext(p.context); err != nil {
				return err
			}
			pageLimit := math.MaxInt32
			if docIdx < p.document {
				pageLimit = len(p.index.documents[docIdx].Pages)
			}
			var ds *DocumentStructure
			var arrived bool
			var maxPage int
			var err error
			docKey := strings.ToLower(p.index.documents[docIdx].Part)
			if target := p.docStructTargets[docKey]; target != "" {
				ds, arrived, maxPage, err = p.index.streamReadDocumentStructurePart(p.context, target, pageLimit)
			} else if docPart := p.parts[docKey]; docPart != nil && !docPart.reclaimed {
				relations, relErr := p.index.pkg.relationshipsContext(p.context, p.index.documents[docIdx].Part)
				if relErr != nil {
					return &PartError{Part: p.index.documents[docIdx].Part, Err: relErr}
				}
				resolvedTarget, targetErr := streamReadDocumentStructureTarget(p.index.documents[docIdx].Part, relations, p.index.format)
				if targetErr != nil {
					return targetErr
				}
				if resolvedTarget != "" {
					if p.docStructTargets == nil {
						p.docStructTargets = make(map[string]string)
					}
					p.docStructTargets[docKey] = resolvedTarget
					ds, arrived, maxPage, err = p.index.streamReadDocumentStructurePart(p.context, resolvedTarget, pageLimit)
				}
			}
			if err != nil {
				return err
			}
			if arrived {
				p.docStructDelivered[docIdx] = true
				if !p.reclaimedDocuments[docIdx] {
					p.docStructCached[docIdx] = ds
				}
				p.docStructMaxPage[docIdx] = maxPage
				delete(p.docStructTargets, docKey)
				if err := p.options.OnDocumentStructure(p.context, docIdx, cloneDocumentStructure(ds)); err != nil {
					return err
				}
				if err := checkContext(p.context); err != nil {
					return err
				}
				if p.consumeOnly && p.ownedMemory != nil {
					p.requestReclaimPart(strings.ToLower(ds.Part))
				}
			}
		}
	}
	if p.options.OnStoryFragments != nil && p.index != nil {
		if p.storyFragDelivered == nil {
			p.storyFragDelivered = make(map[int]bool)
			p.storyFragCached = make(map[int]*StoryFragments)
		}
		for p.storyFragNext < len(p.index.pages) {
			pageKey := strings.ToLower(p.index.pages[p.storyFragNext].Part)
			pagePart := p.parts[pageKey]
			doneNoTarget := pagePart != nil && pagePart.pageDelivered && pagePart.deliveredRelsClosed && p.storyFragTargets[pageKey] == ""
			if !p.storyFragDelivered[p.storyFragNext] && !doneNoTarget {
				break
			}
			p.storyFragNext++
		}
		for pageIdx := p.storyFragNext; pageIdx < len(p.index.pages); pageIdx++ {
			if p.storyFragDelivered[pageIdx] {
				continue
			}
			if err := checkContext(p.context); err != nil {
				return err
			}
			var sf *StoryFragments
			var arrived bool
			var err error
			pagePartName := p.index.pages[pageIdx].Part
			pageKey := strings.ToLower(pagePartName)
			if target := p.storyFragTargets[pageKey]; target != "" {
				sf, arrived, err = p.index.streamReadStoryFragmentsPart(p.context, target)
			} else if pagePart := p.parts[pageKey]; pagePart != nil && !pagePart.reclaimed {
				relations, relErr := p.index.pkg.relationshipsContext(p.context, pagePartName)
				if relErr != nil {
					return &PartError{Part: pagePartName, Err: relErr}
				}
				resolvedTarget, targetErr := streamReadStoryFragmentsTarget(pagePartName, relations, p.index.format)
				if targetErr != nil {
					return targetErr
				}
				if resolvedTarget != "" {
					if p.storyFragTargets == nil {
						p.storyFragTargets = make(map[string]string)
					}
					p.storyFragTargets[pageKey] = resolvedTarget
					sf, arrived, err = p.index.streamReadStoryFragmentsPart(p.context, resolvedTarget)
				}
			}
			if err != nil {
				return err
			}
			if arrived {
				p.storyFragDelivered[pageIdx] = true
				if pageIdx >= p.pages && p.options.OnPage != nil {
					p.storyFragCached[pageIdx] = sf
				}
				delete(p.storyFragTargets, pageKey)
				if err := p.options.OnStoryFragments(p.context, cloneStoryFragments(sf)); err != nil {
					return err
				}
				if err := checkContext(p.context); err != nil {
					return err
				}
				if p.consumeOnly && p.ownedMemory != nil {
					p.requestReclaimPart(strings.ToLower(sf.Part))
				}
			}
		}
	}
	return nil
}

// finishMetadataCallbacks 在EOF阶段补发此前因延迟或晚到未能触发的作业票据、核心属性、文档结构与故事片段回调，并校验故事页码上界
// 入参: r 已完成物理校验的最终阅读器
// 返回: error 解析、页码越界、回调或取消错误
func (p *streamPackage) finishMetadataCallbacks(r *Reader) error {
	if p.options.OnJobPrintTicket != nil && !p.jobTicketDelivered {
		if err := checkContext(p.context); err != nil {
			return err
		}
		settings, _, arrived, err := r.streamReadJobPrintSettingsIfPresent(p.context, p)
		if err != nil {
			return err
		}
		if arrived {
			p.jobTicketDelivered = true
			if err := p.options.OnJobPrintTicket(p.context, settings); err != nil {
				return err
			}
			if err := checkContext(p.context); err != nil {
				return err
			}
		}
	}
	if p.options.OnCoreProperties != nil && !p.corePropsDelivered {
		if err := checkContext(p.context); err != nil {
			return err
		}
		props, err := r.CorePropertiesWithOptions(p.context, &p.options.CoreProperties)
		if err != nil {
			return err
		}
		if props != nil {
			p.corePropsDelivered = true
			p.corePropsCached = props
			if err := p.options.OnCoreProperties(p.context, cloneCoreProperties(props)); err != nil {
				return err
			}
			if err := checkContext(p.context); err != nil {
				return err
			}
		}
	}
	if p.options.OnDocumentStructure != nil {
		for docIdx := range r.documents {
			if err := checkContext(p.context); err != nil {
				return err
			}
			if p.docStructDelivered != nil && p.docStructDelivered[docIdx] {
				if p.docStructMaxPage[docIdx] > len(r.documents[docIdx].Pages) {
					return fmt.Errorf("%w: story page %d outside its fixed document", ErrInvalid, p.docStructMaxPage[docIdx])
				}
				continue
			}
			ds, err := r.DocumentStructure(p.context, docIdx)
			if err != nil {
				return err
			}
			if ds != nil {
				if p.docStructDelivered == nil {
					p.docStructDelivered = make(map[int]bool)
				}
				p.docStructDelivered[docIdx] = true
				if err := p.options.OnDocumentStructure(p.context, docIdx, cloneDocumentStructure(ds)); err != nil {
					return err
				}
				if err := checkContext(p.context); err != nil {
					return err
				}
			}
		}
	}
	if p.options.OnStoryFragments != nil {
		for pageIdx := range r.pages {
			if err := checkContext(p.context); err != nil {
				return err
			}
			if p.storyFragDelivered != nil && p.storyFragDelivered[pageIdx] {
				continue
			}
			sf, err := r.StoryFragments(p.context, pageIdx)
			if err != nil {
				return err
			}
			if sf != nil {
				if p.storyFragDelivered == nil {
					p.storyFragDelivered = make(map[int]bool)
				}
				p.storyFragDelivered[pageIdx] = true
				if err := p.options.OnStoryFragments(p.context, cloneStoryFragments(sf)); err != nil {
					return err
				}
				if err := checkContext(p.context); err != nil {
					return err
				}
			}
		}
	}
	return nil
}

// selectedPage 对索引中的未完成页面启用增量处理，完整页面沿用现有读取路径
// 入参: name 部件URI, media 声明类型
// 返回: bool 是否为当前索引页面
func (p *streamPackage) selectedPage(name, media string) bool {
	key := strings.ToLower(name)
	if p.options.OnPage == nil || p.index == nil || !p.pageNames[key] || !matchStandardContentType(p.index.format, media, fixedContentType("fixedpage")) {
		return false
	}
	part := p.parts[key]
	return part != nil && !part.reclaimed && (part.page != nil || !part.isComplete())
}

// consumePageMarkup 保持页面解析状态，按闭合顶层内容共用MCE、结构、名称及绘制属性校验
// 入参: part 所选页面部件, event 独立词元
// 返回: error 页面、属性、名称、资源、回调或取消错误
func (p *streamPackage) consumePageMarkup(part *streamPart, event StreamXMLToken) error {
	if part.page == nil {
		part.page = &streamPartialPage{names: make(map[string]bool)}
	}
	s := part.page
	if s.deferred {
		return nil
	}
	switch token := event.Token.(type) {
	case xml.StartElement:
		node := &xmlElement{Name: token.Name, Attr: append([]xml.Attr(nil), token.Attr...), Namespaces: p.cloneEventNamespaces(event.Namespaces)}
		if len(s.stack) == 0 {
			if s.root != nil {
				return fmt.Errorf("%w: multiple streamed page roots", ErrInvalid)
			}
			s.root = node
			if node.Name != (xml.Name{Space: formatNamespace(p.index.format), Local: "FixedPage"}) {
				s.deferred = true
				return nil
			}
			root, err := p.pageFragment(part, nil)
			if err != nil {
				return err
			}
			if _, err := parsePageHeader(root, part.name, p.index.format); err != nil {
				return err
			}
			if err := validateFixedNamesSeen(root, p.index.format, s.names); err != nil {
				return err
			}
		} else {
			parent := s.stack[len(s.stack)-1]
			parent.Children = append(parent.Children, node)
		}
		s.stack = append(s.stack, node)
		s.texts = append(s.texts, nil)
	case xml.CharData:
		if len(s.stack) == 0 {
			return nil
		}
		if len(s.stack) == 1 {
			if !xmlWhitespace(string(token)) {
				return fmt.Errorf("%w: streamed page root text", ErrInvalid)
			}
			return nil
		}
		top := len(s.stack) - 1
		s.texts[top] = append(s.texts[top], token...)
	case xml.EndElement:
		if len(s.stack) == 0 {
			return fmt.Errorf("%w: streamed page end", ErrInvalid)
		}
		top := len(s.stack) - 1
		node := s.stack[top]
		if len(s.texts[top]) != 0 {
			node.Text = string(s.texts[top])
			s.texts[top] = nil
		}
		s.stack[top] = nil
		s.stack = s.stack[:top]
		s.texts = s.texts[:top]
		if len(s.stack) == 1 {
			root, err := p.pageFragment(part, node)
			if err != nil {
				return err
			}
			for _, child := range root.Children {
				if child.Name.Local == "FixedPage.Resources" {
					if s.children != 0 {
						return fmt.Errorf("%w: streamed page resources must precede drawing", ErrInvalid)
					}
				} else if err := validateVisual(child, p.index.format); err != nil {
					return err
				}
				if err := validateFixedNamesSeen(child, p.index.format, s.names); err != nil {
					return err
				}
				s.children++
			}
		} else if len(s.stack) == 0 {
			s.closed = true
			return p.emitReadyPages(part.name)
		}
	}
	return nil
}

// pageFragment 在页面根的原兼容作用域下处理一个闭合子树，不重新处理此前的图形内容
// 入参: part 所选页面, child 闭合子树，nil用于页面头校验
// 返回: *xmlElement 独立过滤片段, error MCE或固定结构错误
func (p *streamPackage) pageFragment(part *streamPart, child *xmlElement) (*xmlElement, error) {
	s := part.page
	fragment := &xmlElement{Name: s.root.Name, Attr: s.root.Attr, Namespaces: s.root.Namespaces}
	if child != nil {
		fragment.Children = []*xmlElement{child}
	}
	namespace := formatNamespace(p.index.format)
	root, err := preprocessXMLContext(fragment, []string{namespace, namespace + "/resourcedictionary-key"}, p.context)
	if err != nil {
		return nil, err
	}
	if err := validateFixedStructure(root, p.index.format); err != nil {
		return nil, err
	}
	return root, nil
}

// closedPageRoot 返回临时页面的只读完整根内容，不宣称原XML或逻辑部件已经结束
// 入参: name 页面URI
// 返回: *xmlElement 原始闭合根, bool 是否具备完整内容, error 恒为nil，满足fixedXML读取回调签名
func (p *streamPackage) closedPageRoot(name string) (*xmlElement, bool, error) {
	part := p.parts[strings.ToLower(name)]
	if part == nil || part.page == nil || !part.page.closed || part.page.deferred {
		return nil, false, nil
	}
	return part.page.root, true, nil
}

// advancePageMarkup 按页面顺序推进已到达标记，根内容或依赖未齐时继续接收，不在回调中驱动XML状态
// 返回: error 页面、XML、预算或回调错误
func (p *streamPackage) advancePageMarkup() error {
	for p.pages < len(p.index.pages) {
		before := p.pages
		name := p.index.pages[p.pages].Part
		if err := p.advanceMetadataPart(name, "fixedpage"); err != nil {
			return err
		}
		if err := p.emitReadyPages(name); err != nil {
			return err
		}
		if before == p.pages {
			break
		}
	}
	return nil
}

// selectedLayout 只解释已确认固定表示及其文档引用，不自动解释未关联的同类型附加部件
// 入参: name 部件名, media 声明媒体类型
// 返回: bool 是否属于当前固定布局索引
func (p *streamPackage) selectedLayout(name, media string) bool {
	if !p.needsIndex() || p.index == nil {
		return false
	}
	if strings.EqualFold(name, p.index.sequence) {
		return matchStandardContentType(p.index.format, media, fixedContentType("fixeddocumentsequence"))
	}
	return p.documentKeys[strings.ToLower(name)] && matchStandardContentType(p.index.format, media, fixedContentType("fixeddocument"))
}

// consumeLayout 组装一个已闭合直接子树，共用MCE与固定布局校验，再更新临时索引和就绪页面
// 入参: part 所选序列或文档, event 独立词元
// 返回: error 结构、引用、预算、回调或取消错误
func (p *streamPackage) consumeLayout(part *streamPart, event StreamXMLToken) error {
	if part.layout == nil {
		part.layout = &streamPartialLayout{references: make(map[string]bool), names: make(map[string]bool)}
	}
	s := part.layout
	if s.deferred {
		return nil
	}
	switch token := event.Token.(type) {
	case xml.StartElement:
		node := &xmlElement{Name: token.Name, Attr: append([]xml.Attr(nil), token.Attr...), Namespaces: p.cloneEventNamespaces(event.Namespaces)}
		if len(s.stack) == 0 {
			if s.root != nil {
				return fmt.Errorf("%w: multiple streamed layout roots", ErrInvalid)
			}
			s.root = node
			name := "FixedDocument"
			if strings.EqualFold(part.name, p.index.sequence) {
				name = "FixedDocumentSequence"
			}
			if node.Name.Space != formatNamespace(p.index.format) || node.Name.Local != name {
				s.deferred = true
				return nil
			}
			if _, err := p.layoutFragment(part, nil); err != nil {
				return err
			}
		} else if len(s.stack) > 1 {
			parent := s.stack[len(s.stack)-1]
			parent.Children = append(parent.Children, node)
		}
		s.stack = append(s.stack, node)
		s.texts = append(s.texts, nil)
	case xml.CharData:
		if len(s.stack) == 0 {
			return nil
		}
		if len(s.stack) == 1 {
			if !xmlWhitespace(string(token)) {
				return fmt.Errorf("%w: streamed layout root text", ErrInvalid)
			}
			return nil
		}
		top := len(s.stack) - 1
		s.texts[top] = append(s.texts[top], token...)
	case xml.EndElement:
		if len(s.stack) == 0 {
			return fmt.Errorf("%w: streamed layout end", ErrInvalid)
		}
		top := len(s.stack) - 1
		node := s.stack[top]
		if len(s.texts[top]) != 0 {
			node.Text = string(s.texts[top])
			s.texts[top] = nil
		}
		s.stack[top] = nil
		s.stack = s.stack[:top]
		s.texts = s.texts[:top]
		if len(s.stack) == 1 {
			root, err := p.layoutFragment(part, node)
			if err != nil {
				return err
			}
			if err := validateFixedNamesSeen(root, p.index.format, s.names); err != nil {
				return &PartError{Part: part.name, Err: err}
			}
			for _, child := range root.Children {
				if err := p.appendLayoutReference(part, child); err != nil {
					return err
				}
			}
		} else if len(s.stack) == 0 {
			if len(s.documents)+len(s.pages) == 0 {
				return &PartError{Part: part.name, Element: s.root.Name.Local, Err: fmt.Errorf("%w: missing streamed layout reference", ErrInvalid)}
			}
			s.closed = true
		} else {
			return nil
		}
		if err := p.applyLayoutIndex(); err != nil {
			return err
		}
		return p.emitReadyPages(part.name)
	}
	return nil
}

// layoutFragment 在原根的MCE作用域下处理已闭合直接子树，根结束前仅暂缓最少引用数量检查
// 入参: part 所选固定布局部件, child 已闭合子树，nil用于根属性校验
// 返回: *xmlElement 独立过滤片段, error MCE、根名称或结构错误
func (p *streamPackage) layoutFragment(part *streamPart, child *xmlElement) (*xmlElement, error) {
	s := part.layout
	fragment := &xmlElement{Name: s.root.Name, Attr: s.root.Attr, Namespaces: s.root.Namespaces}
	if child != nil {
		fragment.Children = []*xmlElement{child}
	}
	namespace := formatNamespace(p.index.format)
	root, err := preprocessXMLContext(fragment, []string{namespace, namespace + "/resourcedictionary-key"}, p.context)
	if err != nil {
		return nil, &PartError{Part: part.name, Err: err}
	}
	name := "FixedDocument"
	if strings.EqualFold(part.name, p.index.sequence) {
		name = "FixedDocumentSequence"
	}
	if root.Name.Space != namespace || root.Name.Local != name {
		return nil, &PartError{Part: part.name, Element: root.Name.Local, Err: fmt.Errorf("%w: streamed layout root", ErrInvalid)}
	}
	if err := validateFixedStructureElement(root, p.index.format, false); err != nil {
		return nil, &PartError{Part: part.name, Element: root.Name.Local, Err: err}
	}
	return root, nil
}

// appendLayoutReference 共用引用值解析并保存规范化部件身份，不保留已经消费的XML子树
// 入参: part 所选固定布局部件, node 已校验引用
// 返回: error URI、重复引用或预算错误
func (p *streamPackage) appendLayoutReference(part *streamPart, node *xmlElement) error {
	s := part.layout
	var target string
	var page PageReference
	var err error
	if strings.EqualFold(part.name, p.index.sequence) {
		target, err = referencePart(part.name, node)
	} else {
		if len(s.pages) >= p.options.Limits.MaxPageCount {
			return fmt.Errorf("%w: streamed document page count", ErrLimit)
		}
		page, err = p.index.readPageReference(part.name, node)
		target = page.Part
	}
	if err != nil {
		return err
	}
	key := strings.ToLower(target)
	if s.references[key] {
		return &PartError{Part: part.name, Element: node.Name.Local, Err: fmt.Errorf("%w: duplicate streamed reference %s", ErrInvalid, target)}
	}
	s.references[key] = true
	if page.Part == "" {
		s.documents = append(s.documents, target)
	} else {
		s.pages = append(s.pages, page)
	}
	return nil
}

// advanceLayoutIndex 接入已到达的所选元数据分片，再按文档顺序推进索引，不重入正在交付词元的解析器
// 返回: error 元数据、类型、索引或回调错误
func (p *streamPackage) advanceLayoutIndex() error {
	if !p.sequenceRead {
		if err := p.advanceMetadataPart(p.index.sequence, "fixeddocumentsequence"); err != nil {
			return err
		}
	}
	if err := p.applyLayoutIndex(); err != nil {
		return err
	}
	for p.document < len(p.documents) {
		before := p.document
		if err := p.advanceMetadataPart(p.documents[p.document], "fixeddocument"); err != nil {
			return err
		}
		if err := p.applyLayoutIndex(); err != nil {
			return err
		}
		if before == p.document {
			break
		}
	}
	return nil
}

// advanceMetadataPart 使用实际声明类型推进所选元数据，不把引用位置当作类型证明
// 入参: name 所选部件URI, kind 固定布局种类
// 返回: error 内容类型、XML或回调错误
func (p *streamPackage) advanceMetadataPart(name, kind string) error {
	part := p.parts[strings.ToLower(name)]
	if part == nil || part.reclaimed || p.types == nil {
		return nil
	}
	media := p.types.declaredContentType(name)
	if media == "" && !p.typesComplete {
		return nil
	}
	if !matchStandardContentType(p.index.format, media, fixedContentType(kind)) {
		return &PartError{Part: name, Err: fmt.Errorf("%w: streamed layout content type", ErrInvalid)}
	}
	if part.resolvedMedia == "" {
		part.resolvedMedia = media
	}
	return p.advanceXML(part, media)
}

// applyLayoutIndex 消费已经校验的引用前缀或完整延迟部件，前一文档未结束时不加入后一文档的页面
// 返回: error 索引、引用、预算或读取错误
func (p *streamPackage) applyLayoutIndex() error {
	if p.pageNames == nil {
		p.pageNames = make(map[string]bool)
	}
	before := len(p.index.pages)
	defer func() {
		for _, page := range p.index.pages[before:] {
			p.pageNames[strings.ToLower(page.Part)] = true
		}
	}()
	sequence := p.parts[strings.ToLower(p.index.sequence)]
	if sequence == nil {
		return nil
	}
	var references []string
	if p.sequenceRead {
		references = p.documents
	} else if sequence.layout != nil && !sequence.layout.deferred {
		references = sequence.layout.documents
		if sequence.layout.closed {
			p.sequenceRead = true
		}
	} else {
		if _, present := p.pagePkg.parts[strings.ToLower(sequence.name)]; !present {
			return nil
		}
		var err error
		references, err = p.index.readDocumentReferences()
		if err != nil {
			return err
		}
		p.sequenceRead = true
	}
	if len(references) < len(p.documents) {
		return fmt.Errorf("%w: streamed sequence prefix length", ErrInvalid)
	}
	for _, reference := range references[len(p.documents):] {
		p.documents = append(p.documents, reference)
		p.documentKeys[strings.ToLower(reference)] = true
	}
	for p.document < len(p.documents) {
		name := p.documents[p.document]
		part := p.parts[strings.ToLower(name)]
		if part == nil {
			return nil
		}
		if part.layout == nil || part.layout.deferred {
			if _, present := p.pagePkg.parts[strings.ToLower(name)]; !present {
				return nil
			}
			doc, err := p.index.readDocument(name, p.seenPages)
			if err != nil {
				return err
			}
			p.index.documents = append(p.index.documents, doc)
			finishedDoc := p.document
			if p.docStructMaxPage != nil && p.docStructMaxPage[finishedDoc] > len(doc.Pages) {
				return fmt.Errorf("%w: story page %d outside its fixed document", ErrInvalid, p.docStructMaxPage[finishedDoc])
			}
			p.document++
			if err := p.advanceDocumentEvents(p.index, false); err != nil {
				return err
			}
			if err := p.tryReclaimCompletedDocument(p.index, finishedDoc); err != nil {
				return err
			}
			continue
		}
		if len(p.index.documents) == p.document {
			p.index.documents = append(p.index.documents, Document{Part: name})
			if err := p.advanceDocumentEvents(p.index, false); err != nil {
				return err
			}
		}
		doc := &p.index.documents[p.document]
		for _, page := range part.layout.pages[len(doc.Pages):] {
			if err := p.index.appendDocumentPage(doc, page, p.seenPages); err != nil {
				return err
			}
		}
		if !part.layout.closed {
			return nil
		}
		finishedDoc := p.document
		if p.docStructMaxPage != nil && p.docStructMaxPage[finishedDoc] > len(doc.Pages) {
			return fmt.Errorf("%w: story page %d outside its fixed document", ErrInvalid, p.docStructMaxPage[finishedDoc])
		}
		p.document++
		if err := p.advanceDocumentEvents(p.index, false); err != nil {
			return err
		}
		if err := p.tryReclaimCompletedDocument(p.index, finishedDoc); err != nil {
			return err
		}
	}
	return nil
}

// addDiagnostic 按去重集合记录流式规划阶段的非致命诊断，与Reader.PrintPlan口径一致
// 入参: item 诊断条目
func (p *StreamPrintPlanner) addDiagnostic(item Diagnostic) {
	if p.diagnosticSeen == nil {
		p.diagnosticSeen = make(map[Diagnostic]struct{})
	}
	if _, exists := p.diagnosticSeen[item]; exists {
		return
	}
	p.diagnosticSeen[item] = struct{}{}
	p.diagnostics = append(p.diagnostics, item)
}

// recordDocumentFinishing 按文档索引顺序登记文档级装订意图供Summary输出
// 入参: docIndex 零基文档索引, finishing 文档级装订设置
func (p *StreamPrintPlanner) recordDocumentFinishing(docIndex int, finishing PrintFinishing) {
	if docIndex < 0 {
		return
	}
	if docIndex >= len(p.docFinishings) {
		grown := make([]PrintFinishing, docIndex+1)
		copy(grown, p.docFinishings)
		p.docFinishings = grown
	}
	p.docFinishings[docIndex] = finishing
}

// willSelectPage 预判当前活动文档内零基页号是否落入当前有效DocumentPageRanges范围内
// 入参: localIndex 零基文档内页序号
// 返回: bool 是否会被选中参与编排
func (p *StreamPrintPlanner) willSelectPage(localIndex int) bool {
	if !p.activeDoc.hasPageRanges {
		return true
	}
	return streamPageRangeContains(p.activeDoc.rangeSpans, int64(localIndex)+1)
}

// skipUnselectedPage 在流式消费预过滤确定页面不在DocumentPageRanges内时推进当前文档页数统计并跳过页级票据与布局解析
// 入参: ctx 取消Context, docIndex 零基文档序号, docPageIndex 零基文档内页序号
// 返回: error 参数、容量、关闭或取消错误
func (p *StreamPrintPlanner) skipUnselectedPage(ctx context.Context, docIndex, docPageIndex int) error {
	if p.flushed {
		return ErrClosed
	}
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return err
	}
	if docIndex < 0 || docPageIndex < 0 {
		return fmt.Errorf("%w: negative stream plan page index", ErrInvalid)
	}
	if p.totalPushed >= p.settings.Limits.MaxPageCount {
		return fmt.Errorf("%w: stream print planner page count", ErrLimit)
	}
	if docPageIndex != 0 {
		if docPageIndex != p.docPageCount {
			return fmt.Errorf("%w: non-sequential document page index %d", ErrInvalid, docPageIndex)
		}
	} else if p.docExplicitPageIdx {
		return fmt.Errorf("%w: non-sequential document page index %d", ErrInvalid, docPageIndex)
	}
	if p.capability.Mode == PrintStreamRandomAccess {
		if len(p.bufferedDocs) == 0 || p.bufferedDocs[len(p.bufferedDocs)-1].documentIndex != docIndex {
			p.bufferedDocs = append(p.bufferedDocs, streamBufferedDocument{documentIndex: docIndex, config: p.activeDoc})
		}
		p.bufferedDocs[len(p.bufferedDocs)-1].pageCount++
	} else if p.activeDoc.needsBuffer {
		p.activeDocPageCount++
	}
	p.docPageCount++
	if docPageIndex != 0 {
		p.docExplicitPageIdx = true
	}
	p.totalPushed++
	return nil
}

// pushPageWithColorPlan 输入单个源页面执行流式拼版或缓冲，在缓冲入队前按DocumentPageRanges预过滤并单次返回已解析的有效色彩计划
// 入参: ctx 取消Context，nil采用Background, page 源页面尺寸、盒子与可选页级打印设置
// 返回: []PrintSheet 本次产出的完整物理纸张，未凑满窗口或缓冲模式返回nil, *PrintColorPlan 当前页有效色彩计划，跳过或未声明时为nil, error 参数、票据、几何、容量、关闭或取消错误
func (p *StreamPrintPlanner) pushPageWithColorPlan(ctx context.Context, page StreamPlanPage) ([]PrintSheet, *PrintColorPlan, error) {
	if p == nil || p.seenDocs == nil {
		return nil, nil, fmt.Errorf("%w: nil stream print planner", ErrInvalid)
	}
	if p.flushed {
		return nil, nil, ErrClosed
	}
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, nil, err
	}
	p.builder.settings.context = ctx
	defer func() { p.builder.settings.context = nil }()
	if page.PageIndex < 0 || page.DocumentIndex < 0 || page.DocumentPageIndex < 0 {
		return nil, nil, fmt.Errorf("%w: negative stream plan page index", ErrInvalid)
	}
	if !finite2(page.Width, page.Height) || page.Width <= 0 || page.Height <= 0 {
		return nil, nil, fmt.Errorf("%w: stream plan page dimensions", ErrInvalid)
	}
	if p.totalPushed >= p.settings.Limits.MaxPageCount {
		return nil, nil, fmt.Errorf("%w: stream print planner page count", ErrLimit)
	}
	implicitSwitch := !p.activeDocSet || page.DocumentIndex != p.activeDocIndex
	if implicitSwitch && p.seenDocs[page.DocumentIndex] {
		return nil, nil, fmt.Errorf("%w: duplicate stream plan document index %d", ErrInvalid, page.DocumentIndex)
	}
	nextDocPageCount := p.docPageCount
	targetCfg := p.activeDoc
	if implicitSwitch {
		nextDocPageCount = 0
		targetCfg = p.defaultDoc
	}
	if page.DocumentPageIndex != 0 {
		if page.DocumentPageIndex != nextDocPageCount {
			return nil, nil, fmt.Errorf("%w: non-sequential document page index %d", ErrInvalid, page.DocumentPageIndex)
		}
	} else if !implicitSwitch && p.docExplicitPageIdx {
		return nil, nil, fmt.Errorf("%w: non-sequential document page index %d", ErrInvalid, page.DocumentPageIndex)
	}
	localIndex := nextDocPageCount
	applyDocSwitch := func() error {
		if !implicitSwitch {
			return nil
		}
		if p.activeDocSet {
			if err := p.finishActiveDocument(ctx, &targetCfg); err != nil {
				return err
			}
			p.seenDocs[p.activeDocIndex] = true
		}
		p.activeDoc = targetCfg
		p.activeDocIndex = page.DocumentIndex
		p.activeDocSet = true
		p.activeDocPages = nil
		p.activeDocPageCount = 0
		p.docExplicitPageIdx = false
		p.recordDocumentFinishing(page.DocumentIndex, targetCfg.docFinishing)
		return nil
	}
	commitPage := func() {
		p.docPageCount = nextDocPageCount + 1
		if page.DocumentPageIndex != 0 {
			p.docExplicitPageIdx = true
		}
		p.totalPushed++
	}
	selected := !targetCfg.hasPageRanges || streamPageRangeContains(targetCfg.rangeSpans, int64(localIndex)+1)
	if p.capability.Mode == PrintStreamRandomAccess {
		if !selected {
			if err := applyDocSwitch(); err != nil {
				return nil, nil, err
			}
			if len(p.bufferedDocs) == 0 || p.bufferedDocs[len(p.bufferedDocs)-1].documentIndex != page.DocumentIndex {
				p.bufferedDocs = append(p.bufferedDocs, streamBufferedDocument{documentIndex: page.DocumentIndex, config: p.activeDoc})
			}
			p.bufferedDocs[len(p.bufferedDocs)-1].pageCount++
			commitPage()
			return nil, nil, nil
		}
		planPage, err := p.preparePlanPage(ctx, page, targetCfg)
		if err != nil {
			return nil, nil, err
		}
		if err := checkContext(ctx); err != nil {
			return nil, nil, err
		}
		if err := applyDocSwitch(); err != nil {
			return nil, nil, err
		}
		if len(p.bufferedDocs) == 0 || p.bufferedDocs[len(p.bufferedDocs)-1].documentIndex != page.DocumentIndex {
			p.bufferedDocs = append(p.bufferedDocs, streamBufferedDocument{documentIndex: page.DocumentIndex, config: p.activeDoc})
		}
		docBuf := &p.bufferedDocs[len(p.bufferedDocs)-1]
		if docBuf.pages == nil {
			docBuf.pages = make(map[int]printPlanPage)
		}
		docBuf.pages[localIndex] = planPage
		docBuf.pageCount++
		commitPage()
		return nil, planPage.colorPlan, nil
	}
	if targetCfg.needsBuffer {
		if !selected {
			if err := applyDocSwitch(); err != nil {
				return nil, nil, err
			}
			p.activeDocPageCount++
			commitPage()
			return p.takeReadySheets(), nil, nil
		}
		planPage, err := p.preparePlanPage(ctx, page, targetCfg)
		if err != nil {
			return nil, nil, err
		}
		if err := checkContext(ctx); err != nil {
			return nil, nil, err
		}
		if err := applyDocSwitch(); err != nil {
			return nil, nil, err
		}
		if p.activeDocPages == nil {
			p.activeDocPages = make(map[int]printPlanPage)
		}
		p.activeDocPages[localIndex] = planPage
		p.activeDocPageCount++
		commitPage()
		return p.takeReadySheets(), planPage.colorPlan, nil
	}
	hits := 1
	if targetCfg.hasPageRanges {
		hits = streamPageRangeHits(targetCfg.rangeSpans, int64(localIndex)+1)
		if hits == 0 {
			if err := applyDocSwitch(); err != nil {
				return nil, nil, err
			}
			commitPage()
			return p.takeReadySheets(), nil, nil
		}
	}
	planPage, err := p.preparePlanPage(ctx, page, targetCfg)
	if err != nil {
		return nil, nil, err
	}
	docCfg := targetCfg.toWindowDocument()
	if planPage.poster > 1 && docCfg.nup != 1 {
		return nil, nil, fmt.Errorf("%w: poster and NUp require incompatible sheet counts", ErrUnsupported)
	}
	if planPage.poster > 1 && docCfg.duplex != PrintSimplex {
		p.addDiagnostic(Diagnostic{Element: "PagePoster", Message: "poster sheets use single-sided output"})
	}
	if err := applyDocSwitch(); err != nil {
		return nil, nil, err
	}
	for range hits {
		for range planPage.copies {
			if planPage.poster > 1 {
				if err := p.packer.poster(planPage, docCfg); err != nil {
					return nil, nil, err
				}
				continue
			}
			if err := p.packer.add(planPage, docCfg); err != nil {
				return nil, nil, err
			}
			if p.isActiveSheetFull() {
				if err := p.packer.flush(); err != nil {
					return nil, nil, err
				}
			}
		}
	}
	sheets, err := p.drainBatchSheets(p.activeDoc.sheetCopies)
	if err != nil {
		return nil, nil, err
	}
	commitPage()
	return p.prependReadySheets(sheets), planPage.colorPlan, nil
}

// mergeStreamPrintSettings 在纯内存中按作用域校验增量设置并使用内部免重复校验核心与基线合并，避免重复整树校验与XML往返
// 入参: ctx 取消Context, base 已校验基线设置, delta 待合并增量设置, cfg 解析与预算配置, scope 增量设置的作用域过滤
// 返回: *PrintSettings 独立合并设置, error 结构、预算或取消错误
func mergeStreamPrintSettings(ctx context.Context, base, delta *PrintSettings, cfg printSettingsConfig, scope PrintScope) (*PrintSettings, error) {
	deltaCfg := cfg
	deltaCfg.context = ctx
	deltaCfg.Scope = scope
	change, err := validatePrintSettingsModel(delta, deltaCfg, printDocumentTicket)
	if err != nil {
		return nil, err
	}
	mergeCfg := cfg
	mergeCfg.context = ctx
	mergeCfg.Scope = PrintScopeUnknown
	return mergePrintSettingsInternal(base, change, mergeCfg)
}

// resolveDocumentConfig 在当前作业基线上合并文档级打印设置并解析文档编排参数及流式缓冲策略
// 入参: ctx 已规范化取消Context, docSettings 文档级打印设置，nil沿用作业默认设置
// 返回: streamDocumentConfig 独立文档编排配置, error 票据、冲突、预算或取消错误
func (p *StreamPrintPlanner) resolveDocumentConfig(ctx context.Context, docSettings *PrintSettings) (streamDocumentConfig, error) {
	cfg := p.settings
	cfg.context = ctx
	model := p.jobSettings
	if docSettings != nil {
		merged, err := mergeStreamPrintSettings(ctx, p.jobSettings, docSettings, cfg, PrintScopeDocument)
		if err != nil {
			return streamDocumentConfig{}, err
		}
		if cfg.ignoreUnsupported {
			merged = printStripPrivateExtensions(merged)
		}
		model = merged
	}
	control := newPrintLayoutSettings(model, cfg)
	if err := control.checkBindingConflict(); err != nil {
		return streamDocumentConfig{}, err
	}
	docFinishing, _, err := control.binding("DocumentBinding")
	if err != nil {
		return streamDocumentConfig{}, err
	}
	finishing := p.jobFinishing
	separate := false
	separateCopies := false
	if docFinishing.Binding != PrintBindingNone {
		finishing = docFinishing
		separate = true
		if docFinishing.Binding == PrintBindingBooklet {
			separateCopies = true
		}
	}
	docCopies, err := control.count("DocumentCopiesAllPages", 1, p.options.MaxPlacements)
	if err != nil {
		return streamDocumentConfig{}, err
	}
	docCollate, err := control.choice("DocumentCollate", "Collated", "Collated", "Uncollated")
	if err != nil {
		return streamDocumentConfig{}, err
	}
	docNUp, docDirection, err := control.nup("DocumentNUp", p.options.MaxPlacements)
	if err != nil {
		return streamDocumentConfig{}, err
	}
	nup, direction := p.jobNUp, p.jobDirection
	if docNUp > 1 {
		if p.jobNUp > 1 {
			return streamDocumentConfig{}, fmt.Errorf("%w: simultaneous job and document NUp", ErrUnsupported)
		}
		nup, direction, separate = docNUp, docDirection, true
	} else if p.jobNUp > 1 {
		if option, _, _ := control.option(model.Elements, "DocumentNUp"); option != nil {
			return streamDocumentConfig{}, fmt.Errorf("%w: document NUp conflicts with job NUp", ErrUnsupported)
		}
	}
	if finishing.Binding == PrintBindingBooklet && nup > 1 {
		return streamDocumentConfig{}, fmt.Errorf("%w: booklet binding conflicts with NUp", ErrUnsupported)
	}
	docDuplex, docManual, err := control.duplex("DocumentDuplex")
	if err != nil {
		return streamDocumentConfig{}, err
	}
	docDuplexOpt, _, _ := control.option(model.Elements, "DocumentDuplex")
	duplex, manual := p.jobDuplex, p.jobManual
	if docDuplex != PrintSimplex {
		if p.jobDuplex != PrintSimplex {
			return streamDocumentConfig{}, fmt.Errorf("%w: simultaneous job and document duplex", ErrUnsupported)
		}
		duplex, manual, separate, separateCopies = docDuplex, docManual, true, true
	} else if p.jobDuplex != PrintSimplex {
		if docDuplexOpt != nil {
			return streamDocumentConfig{}, fmt.Errorf("%w: document simplex conflicts with job duplex", ErrUnsupported)
		}
	}
	continuous := p.jobNUp > 1 || p.jobDuplex != PrintSimplex
	if p.jobFinishing.Binding != PrintBindingBooklet && continuous && docCollate == "Uncollated" && (docCopies > 1 || !p.jobCollated && p.jobCopies > 1) {
		return streamDocumentConfig{}, fmt.Errorf("%w: uncollated copies conflict with job-contiguous sheet packing", ErrUnsupported)
	}
	pageRanges := ""
	hasPageRanges := false
	monotonicRange := true
	var rangeSpans []printPageRangeSpan
	if value := printParamValue(control.values, "DocumentPageRanges"); value != nil {
		if value.Type != (xml.Name{Space: printValueNS, Local: "string"}) {
			return streamDocumentConfig{}, fmt.Errorf("%w: document page ranges type", ErrInvalid)
		}
		monotonic, err := printPageRangesMonotonic(value.Text, cfg)
		if err != nil {
			return streamDocumentConfig{}, err
		}
		pageRanges = value.Text
		hasPageRanges = value.Text != ""
		monotonicRange = monotonic
		if hasPageRanges {
			rangeSpans, err = parsePrintPageRangeSpans(pageRanges, cfg)
			if err != nil {
				return streamDocumentConfig{}, err
			}
		}
	}
	collated := docCollate == "Collated"
	sheetCopies := 1
	needsBuffer := false
	if p.capability.Mode != PrintStreamRandomAccess {
		if finishing.Binding == PrintBindingBooklet || hasPageRanges && !monotonicRange {
			needsBuffer = true
		}
		if continuous {
			repeats := docCopies
			if !p.jobCollated {
				if p.jobCopies > p.options.MaxPlacements/repeats {
					return streamDocumentConfig{}, fmt.Errorf("%w: stream print planner copy product", ErrLimit)
				}
				repeats *= p.jobCopies
			}
			if repeats > 1 {
				needsBuffer = true
			}
		} else {
			if p.jobCopies > p.options.MaxPlacements/docCopies {
				return streamDocumentConfig{}, fmt.Errorf("%w: stream print planner copy product", ErrLimit)
			}
			totalCopies := p.jobCopies * docCopies
			if totalCopies > 1 && collated {
				needsBuffer = true
			} else if !needsBuffer {
				sheetCopies = totalCopies
			}
		}
	}
	return streamDocumentConfig{
		settings:       model,
		docFinishing:   docFinishing,
		finishing:      finishing,
		copies:         docCopies,
		collated:       collated,
		nup:            nup,
		direction:      direction,
		duplex:         duplex,
		manual:         manual,
		hasDuplex:      docDuplexOpt != nil,
		separate:       separate,
		separateCopies: separateCopies,
		pageRanges:     pageRanges,
		hasPageRanges:  hasPageRanges,
		rangeSpans:     rangeSpans,
		sheetCopies:    sheetCopies,
		needsBuffer:    needsBuffer,
	}, nil
}

// toWindowDocument 构造滑动窗口模式下的单份文档级编排参数快照
// 返回: printPlanDocument 文档级拼版与双面配置
func (c streamDocumentConfig) toWindowDocument() printPlanDocument {
	return printPlanDocument{
		copies:            1,
		collated:          c.collated,
		nup:               c.nup,
		direction:         c.direction,
		duplex:            c.duplex,
		manual:            c.manual,
		hasDuplex:         c.hasDuplex,
		separate:          c.separate,
		separateCopies:    c.separateCopies,
		finishing:         c.finishing,
		documentFinishing: c.docFinishing,
	}
}

// toPlanDocument 构造完整文档编排配置供随机访问或文档级缓冲收尾复用
// 入参: capacity 预分配页面切片容量
// 返回: printPlanDocument 文档级编排配置
func (c streamDocumentConfig) toPlanDocument(capacity int) printPlanDocument {
	return printPlanDocument{
		pages:             make([]printPlanPage, 0, capacity),
		copies:            c.copies,
		collated:          c.collated,
		nup:               c.nup,
		direction:         c.direction,
		duplex:            c.duplex,
		manual:            c.manual,
		hasDuplex:         c.hasDuplex,
		separate:          c.separate,
		separateCopies:    c.separateCopies,
		finishing:         c.finishing,
		documentFinishing: c.docFinishing,
	}
}

// finishActiveDocument 在文档切换或作业结束时结算前一个活跃文档的缓冲或窗口纸张并暂存至就绪队列
// 入参: ctx 已规范化取消Context, next 即将开启的新文档配置，Flush时为nil
// 返回: error 冲突、容量、预算或取消错误
func (p *StreamPrintPlanner) finishActiveDocument(ctx context.Context, next *streamDocumentConfig) error {
	if p.capability.Mode == PrintStreamRandomAccess {
		return nil
	}
	if p.activeDoc.needsBuffer {
		if err := p.flushBufferedDocument(ctx, p.activeDoc, p.activeDocPages, p.activeDocPageCount); err != nil {
			return err
		}
		p.activeDocPages = nil
		p.activeDocPageCount = 0
		if next == nil || p.activeDoc.separate || next.separate {
			if err := p.packer.flush(); err != nil {
				return err
			}
			drained, err := p.drainBatchSheets(1)
			if err != nil {
				return err
			}
			p.readySheets = append(p.readySheets, drained...)
		}
		return nil
	}
	if p.activeDoc.hasPageRanges && streamPageRangesOutOfBounds(p.activeDoc.rangeSpans, p.docPageCount) {
		p.addDiagnostic(Diagnostic{Element: "ParameterInit", Attribute: "name", Message: "out-of-range document pages ignored"})
	}
	if next == nil || p.activeDoc.separate || next.separate {
		if err := p.packer.flush(); err != nil {
			return err
		}
	}
	if len(p.batch.Sheets) != 0 {
		drained, err := p.drainBatchSheets(p.activeDoc.sheetCopies)
		if err != nil {
			return err
		}
		p.readySheets = append(p.readySheets, drained...)
	}
	return nil
}

// flushBufferedDocument 在流式作业中对单个含小册子、逐份副本或非单调页范围的文档执行与Reader.PrintPlan等价的编排
// 入参: ctx 已规范化取消Context, docCfg 当前文档配置, pages 当前文档稀疏缓冲页面映射, pageCount 当前文档原始总页数
// 返回: error 冲突、容量、预算或取消错误
func (p *StreamPrintPlanner) flushBufferedDocument(ctx context.Context, docCfg streamDocumentConfig, pages map[int]printPlanPage, pageCount int) error {
	if pageCount == 0 {
		return nil
	}
	if err := checkContext(ctx); err != nil {
		return err
	}
	indices, outside, err := printPageRanges(docCfg.pageRanges, pageCount, p.options.MaxPlacements-p.builder.selected, p.builder.settings)
	if err != nil {
		return err
	}
	if outside {
		p.addDiagnostic(Diagnostic{Element: "ParameterInit", Attribute: "name", Message: "out-of-range document pages ignored"})
	}
	p.builder.selected += len(indices)
	doc := docCfg.toPlanDocument(len(indices))
	for _, local := range indices {
		pg := pages[local]
		if pg.poster > 1 && doc.finishing.Binding == PrintBindingBooklet {
			return fmt.Errorf("%w: booklet binding conflicts with poster", ErrUnsupported)
		}
		if pg.poster > 1 && doc.nup != 1 {
			return fmt.Errorf("%w: poster and NUp require incompatible sheet counts", ErrUnsupported)
		}
		if pg.poster > 1 && doc.duplex != PrintSimplex {
			p.addDiagnostic(Diagnostic{Element: "PagePoster", Message: "poster sheets use single-sided output"})
		}
		doc.pages = append(doc.pages, pg)
	}
	if len(doc.pages) == 0 {
		return nil
	}
	continuous := p.jobNUp > 1 || p.jobDuplex != PrintSimplex
	if continuous {
		repeats := doc.copies
		if !p.jobCollated {
			if p.jobCopies > p.options.MaxPlacements/repeats {
				return fmt.Errorf("%w: print plan document copies", ErrLimit)
			}
			repeats *= p.jobCopies
		}
		if doc.separate {
			if err := p.packer.flush(); err != nil {
				return err
			}
		}
		for range repeats {
			if doc.separateCopies {
				if err := p.packer.flush(); err != nil {
					return err
				}
			}
			if err := p.packer.document(doc); err != nil {
				return err
			}
			if doc.separateCopies {
				if err := p.packer.flush(); err != nil {
					return err
				}
			}
		}
		if doc.separate {
			if err := p.packer.flush(); err != nil {
				return err
			}
		}
		drained, err := p.drainBatchSheets(1)
		if err != nil {
			return err
		}
		p.readySheets = append(p.readySheets, drained...)
		return nil
	}
	template := &PrintPlan{}
	packer := printSheetPacker{builder: &p.builder, output: template, temporary: true}
	if err := packer.document(doc); err != nil {
		return err
	}
	if err := packer.flush(); err != nil {
		return err
	}
	totalCopies := doc.copies
	if p.jobCopies > 1 {
		if doc.copies > p.options.MaxPlacements/p.jobCopies {
			return fmt.Errorf("%w: print document copy product", ErrLimit)
		}
		totalCopies *= p.jobCopies
	}
	out := &PrintPlan{}
	if err := p.builder.copyDocument(out, template.Sheets, totalCopies, doc.collated); err != nil {
		return err
	}
	p.readySheets = append(p.readySheets, out.Sheets...)
	return nil
}

// takeReadySheets 取出并清空暂存的已就绪物理纸张队列
// 返回: []PrintSheet 已就绪纸张切片
func (p *StreamPrintPlanner) takeReadySheets() []PrintSheet {
	if len(p.readySheets) == 0 {
		return nil
	}
	result := p.readySheets
	p.readySheets = nil
	return result
}

// prependReadySheets 将暂存就绪纸张与本批次新产出纸张按顺序合并并清空暂存队列
// 入参: sheets 本批次新产出的纸张
// 返回: []PrintSheet 合并后的物理纸张切片
func (p *StreamPrintPlanner) prependReadySheets(sheets []PrintSheet) []PrintSheet {
	if len(p.readySheets) == 0 {
		return sheets
	}
	result := append(p.readySheets, sheets...)
	p.readySheets = nil
	return result
}

// isActiveSheetFull 判断当前滑动窗口内的活动物理纸张是否已填满正反两面所有槽位
// 返回: bool 纸张是否已满可立即产出
func (p *StreamPrintPlanner) isActiveSheetFull() bool {
	if p.packer.sheet == nil {
		return false
	}
	frontFull := p.packer.frontDone || len(p.packer.sheet.Front.Pages) == p.packer.nup
	if !frontFull {
		return false
	}
	if p.packer.sheet.Duplex == PrintSimplex {
		return true
	}
	return p.packer.sheet.Back != nil && len(p.packer.sheet.Back.Pages) == p.packer.nup
}

// drainBatchSheets 在预检展开后总纸张、总放置与总工作预算满足上限后，取出本批次完整纸张并按需展开非逐份物理副本
// 入参: copies 当前物理纸张副本倍数
// 返回: []PrintSheet 独立物理纸张切片, error 容量或取消错误
func (p *StreamPrintPlanner) drainBatchSheets(copies int) ([]PrintSheet, error) {
	if len(p.batch.Sheets) == 0 {
		return nil, nil
	}
	raw := p.batch.Sheets
	if copies <= 1 {
		p.batch.Sheets = nil
		return raw, nil
	}
	extraCopies := copies - 1
	if len(raw) > (p.options.MaxSheets-p.builder.sheets)/extraCopies {
		return nil, fmt.Errorf("%w: print plan output capacity", ErrLimit)
	}
	var rawPlacements int
	for _, sheet := range raw {
		rawPlacements += len(sheet.Front.Pages)
		if sheet.Back != nil {
			rawPlacements += len(sheet.Back.Pages)
		}
	}
	if rawPlacements > (p.options.MaxPlacements-p.builder.placements)/extraCopies {
		return nil, fmt.Errorf("%w: print plan output capacity", ErrLimit)
	}
	extraWork := uint64(rawPlacements+len(raw)) * uint64(extraCopies)
	if extraWork > p.builder.remaining {
		return nil, fmt.Errorf("%w: print plan work", ErrLimit)
	}
	p.batch.Sheets = nil
	expanded := &PrintPlan{}
	for _, sheet := range raw {
		for copyIdx := range copies {
			if copyIdx == 0 {
				expanded.Sheets = append(expanded.Sheets, sheet)
				continue
			}
			if err := p.builder.appendSheet(expanded, sheet, false); err != nil {
				return nil, err
			}
		}
	}
	return expanded.Sheets, nil
}

// preparePlanPage 合并单页打印设置并复用preparePrintPageState计算正面及必要时的背面布局、水印、色彩与反相语义
// 入参: ctx 已规范化取消Context, page 输入页面描述, docCfg 当前文档有效配置
// 返回: printPlanPage 轻量可编排页面描述, error 参数、票据、布局或预算错误
func (p *StreamPrintPlanner) preparePlanPage(ctx context.Context, page StreamPlanPage, docCfg streamDocumentConfig) (printPlanPage, error) {
	if err := p.builder.step(1); err != nil {
		return printPlanPage{}, err
	}
	model := docCfg.settings
	if page.Settings != nil {
		merged, err := mergeStreamPrintSettings(ctx, docCfg.settings, page.Settings, p.settings, PrintScopeUnknown)
		if err != nil {
			return printPlanPage{}, err
		}
		if p.settings.ignoreUnsupported {
			merged = printStripPrivateExtensions(merged)
		}
		model = merged
	}
	control := newPrintLayoutSettings(model, p.builder.settings)
	copies, err := control.count("PageCopies", 1, p.options.MaxPlacements)
	if err != nil {
		return printPlanPage{}, err
	}
	front, err := control.choice("PageForceFrontSide", "None", "None", "ForceFrontSide")
	if err != nil {
		return printPlanPage{}, err
	}
	poster, err := control.poster(min(p.options.MaxSheets, p.options.MaxPlacements))
	if err != nil {
		return printPlanPage{}, err
	}
	headerPage, err := streamPlanPageHeader(page)
	if err != nil {
		return printPlanPage{}, err
	}
	state, err := preparePrintPageState(ctx, model, p.builder.settings, headerPage, p.options.Print.Media, printPageStateOptions{
		validated:            true,
		stripPlanFeatures:    true,
		ignoreUnsupported:    p.settings.ignoreUnsupported,
		ignoreColorPlanError: p.settings.ignoreUnsupported,
		computeBackLayout:    true,
	})
	if err != nil {
		return printPlanPage{}, err
	}
	return printPlanPage{
		index:      page.PageIndex,
		document:   page.DocumentIndex,
		layout:     *state.layout,
		backLayout: state.backLayout,
		rotation:   state.rotation,
		copies:     copies,
		force:      front == "ForceFrontSide",
		poster:     poster,
		watermark:  state.watermark,
		negative:   state.negative,
		color:      state.outputColor,
		colorPlan:  state.colorPlan,
		resolution: state.resolution,
	}, nil
}

// streamPlanPageHeader 将StreamPlanPage尺寸与盒边界转换为PrintLayout计算所需的轻量Page头并校验盒合法性
// 入参: page 流式输入页面描述
// 返回: *Page 仅含尺寸与盒信息的轻量页面对象, error 盒几何非法错误
func streamPlanPageHeader(page StreamPlanPage) (*Page, error) {
	result := &Page{
		Width:         page.Width,
		Height:        page.Height,
		ContentBox:    Rect{Width: page.Width, Height: page.Height},
		BleedBox:      Rect{Width: page.Width, Height: page.Height},
		HasContentBox: page.HasContentBox,
		HasBleedBox:   page.HasBleedBox,
	}
	if page.HasContentBox {
		box := page.ContentBox
		if !finite6(box.X, box.Y, box.Width, box.Height, box.X+box.Width, box.Y+box.Height) || box.Width < 0 || box.Height < 0 {
			return nil, fmt.Errorf("%w: stream plan page ContentBox", ErrInvalid)
		}
		result.ContentBox = box
	}
	if page.HasBleedBox {
		box := page.BleedBox
		if !finite6(box.X, box.Y, box.Width, box.Height, box.X+box.Width, box.Y+box.Height) || box.Width < 0 || box.Height < 0 {
			return nil, fmt.Errorf("%w: stream plan page BleedBox", ErrInvalid)
		}
		result.BleedBox = box
	}
	return result, nil
}

// flushRandomAccess 对随机访问缓冲模式下的所有缓冲文档执行与Reader.PrintPlan等价的完整选页、小册子、逐份与逆序编排
// 入参: ctx 已规范化取消Context
// 返回: []PrintSheet 最终物理纸张切片, error 冲突、容量或取消错误
func (p *StreamPrintPlanner) flushRandomAccess(ctx context.Context) ([]PrintSheet, error) {
	if len(p.bufferedDocs) == 0 {
		return nil, nil
	}
	var documents []printPlanDocument
	selected := 0
	for _, bufDoc := range p.bufferedDocs {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		indices, outside, err := printPageRanges(bufDoc.config.pageRanges, bufDoc.pageCount, p.options.MaxPlacements-selected, p.builder.settings)
		if err != nil {
			return nil, err
		}
		if outside {
			p.addDiagnostic(Diagnostic{Element: "ParameterInit", Attribute: "name", Message: "out-of-range document pages ignored"})
		}
		selected += len(indices)
		doc := bufDoc.config.toPlanDocument(len(indices))
		for _, local := range indices {
			pg := bufDoc.pages[local]
			if pg.poster > 1 && doc.finishing.Binding == PrintBindingBooklet {
				return nil, fmt.Errorf("%w: booklet binding conflicts with poster", ErrUnsupported)
			}
			if pg.poster > 1 && doc.nup != 1 {
				return nil, fmt.Errorf("%w: poster and NUp require incompatible sheet counts", ErrUnsupported)
			}
			if pg.poster > 1 && doc.duplex != PrintSimplex {
				p.addDiagnostic(Diagnostic{Element: "PagePoster", Message: "poster sheets use single-sided output"})
			}
			doc.pages = append(doc.pages, pg)
		}
		documents = append(documents, doc)
	}
	if selected == 0 {
		return nil, nil
	}
	plan := &PrintPlan{}
	if err := p.builder.assembleSheets(plan, documents, p.jobFinishing, p.jobCopies, p.jobCollated, p.reverseOrder, p.jobNUp, p.jobDuplex, p.jobManual, p.jobHasDuplex); err != nil {
		return nil, err
	}
	return plan.Sheets, nil
}

// retainedPages 收集规划器当前窗口、待吐队列与随机缓冲中仍被引用的全部源页面全局序号
// 返回: map[int]bool 仍被引用的源页序号集合
func (p *StreamPrintPlanner) retainedPages() map[int]bool {
	keep := make(map[int]bool)
	recordSheet := func(sheet *PrintSheet) {
		if sheet == nil {
			return
		}
		for _, pl := range sheet.Front.Pages {
			if pl.Page >= 0 {
				keep[pl.Page] = true
			}
		}
		if sheet.Back != nil {
			for _, pl := range sheet.Back.Pages {
				if pl.Page >= 0 {
					keep[pl.Page] = true
				}
			}
		}
	}
	recordSheet(p.packer.sheet)
	for i := range p.batch.Sheets {
		recordSheet(&p.batch.Sheets[i])
	}
	for i := range p.readySheets {
		recordSheet(&p.readySheets[i])
	}
	for _, pg := range p.activeDocPages {
		if pg.index >= 0 {
			keep[pg.index] = true
		}
	}
	for _, bufDoc := range p.bufferedDocs {
		for _, pg := range bufDoc.pages {
			if pg.index >= 0 {
				keep[pg.index] = true
			}
		}
	}
	return keep
}

// streamPageRangeHits 统计指定一基页码在单调页码范围区间列表中被命中的总次数
// 入参: spans 单调闭区间列表, pageNumber 一基文档内页码
// 返回: int 命中次数，未命中返回0
func streamPageRangeHits(spans []printPageRangeSpan, pageNumber int64) int {
	target := big.NewInt(pageNumber)
	hits := 0
	for _, span := range spans {
		if target.Cmp(span.start) >= 0 && target.Cmp(span.end) <= 0 {
			hits++
		}
	}
	return hits
}

// streamPageRangeContains 判断指定一基页码是否落入任意正向或反向页码范围闭区间内
// 入参: spans 页码闭区间列表, pageNumber 一基文档内页码
// 返回: bool 是否至少命中一个区间
func streamPageRangeContains(spans []printPageRangeSpan, pageNumber int64) bool {
	target := big.NewInt(pageNumber)
	for _, span := range spans {
		lo, hi := span.start, span.end
		if lo.Cmp(hi) > 0 {
			lo, hi = hi, lo
		}
		if target.Cmp(lo) >= 0 && target.Cmp(hi) <= 0 {
			return true
		}
	}
	return false
}

// streamPageRangesOutOfBounds 检查页码范围区间列表中是否存在超出文档实际页数的端点
// 入参: spans 页码闭区间列表, pageCount 文档实际页数
// 返回: bool 是否存在越界页码
func streamPageRangesOutOfBounds(spans []printPageRangeSpan, pageCount int) bool {
	one := big.NewInt(1)
	limit := big.NewInt(int64(pageCount))
	for _, span := range spans {
		lo, hi := span.start, span.end
		if lo.Cmp(hi) > 0 {
			lo, hi = hi, lo
		}
		if lo.Cmp(one) < 0 || hi.Cmp(limit) > 0 {
			return true
		}
	}
	return false
}

// prepareCall 校验临时纸张视图未关闭并合并检查流取消Context，不持有阅读器读锁
// 入参: ctx 取消Context，nil沿用流读取Context
// 返回: *Reader 有效只读阅读器, context.Context 合并后的Context, func() 取消监听清理函数, error 关闭或取消错误
func (s *StreamPrintSheet) prepareCall(ctx context.Context) (*Reader, context.Context, func(), error) {
	if s == nil {
		return nil, nil, nil, ErrClosed
	}
	return s.streamReaderView.prepareCall(ctx)
}

// lockReader 校验临时纸张视图、获取读锁并合并检查Context，成功时调用方须立即通过Defer执行清理函数
// 入参: ctx 取消Context，nil沿用流读取Context
// 返回: *Reader 有效只读阅读器, context.Context 合并后的Context, func() 释放清理函数, error 关闭或取消错误
func (s *StreamPrintSheet) lockReader(ctx context.Context) (*Reader, context.Context, func(), error) {
	if s == nil {
		return nil, nil, nil, ErrClosed
	}
	return s.streamReaderView.lockReader(ctx)
}

// streamPublicKeyEqual 比较两个可选公钥对象是否等价，不依赖reflect包
// 入参: a, b 待比较公钥
// 返回: bool 两公钥是否等价
func streamPublicKeyEqual(a, b any) bool {
	if a == nil && b == nil {
		return true
	}
	if a == nil || b == nil {
		return false
	}
	if eq, ok := a.(interface{ Equal(crypto.PublicKey) bool }); ok {
		return eq.Equal(b)
	}
	return false
}

// streamVerifyOptionsEqual 判断两次数字签名校验选项的公钥、信任池、验证时间、用途与扩展命名空间是否完全一致
// 入参: a, b 待比较的签名验证选项
// 返回: bool 验证选项是否完全一致
func streamVerifyOptionsEqual(a, b SignatureVerifyOptions) bool {
	if !streamPublicKeyEqual(a.PublicKey, b.PublicKey) {
		return false
	}
	if a.Trust.Roots != b.Trust.Roots || a.Trust.Intermediates != b.Trust.Intermediates || a.Trust.DNSName != b.Trust.DNSName || a.Trust.MaxConstraintComparisions != b.Trust.MaxConstraintComparisions {
		return false
	}
	if a.Trust.CurrentTime.IsZero() != b.Trust.CurrentTime.IsZero() || !a.Trust.CurrentTime.Equal(b.Trust.CurrentTime) {
		return false
	}
	if !slices.Equal(a.Trust.KeyUsages, b.Trust.KeyUsages) || !slices.Equal(a.Namespaces, b.Namespaces) {
		return false
	}
	return true
}

// streamSignatureOptionsUnchanged 判断纸面回调传入的签名选项相对完流阶段已通过的验签选项是否存在策略或预算覆盖
// 入参: base 完流验签使用的签名选项, req 回调传入的签名选项
// 返回: bool 是否未引入新的验签覆盖策略
func streamSignatureOptionsUnchanged(base, req *PrintSignatureOptions) bool {
	if req == nil {
		return true
	}
	var b PrintSignatureOptions
	if base != nil {
		b = *base
	}
	if req.ReportPage != "" && req.ReportPage != b.ReportPage {
		return false
	}
	if req.MaxSignatures != 0 && req.MaxSignatures != b.MaxSignatures {
		return false
	}
	if req.MaxBytes != 0 && req.MaxBytes != b.MaxBytes {
		return false
	}
	if req.MaxWork != 0 && req.MaxWork != b.MaxWork {
		return false
	}
	if req.MaxEvidence != 0 && req.MaxEvidence != b.MaxEvidence {
		return false
	}
	return streamVerifyOptionsEqual(b.Verify, req.Verify)
}

// resolveSignatureOptions 结合纸面最低策略与流式状态生成安全签名选项，完流已验签且未变更策略覆盖时跳过重复整包验签
// 入参: side 目标纸面, options 调用方可选签名选项
// 返回: *PrintSignatureOptions 生效签名选项, error 策略非法或未完流错误
func (s *StreamPrintSheet) resolveSignatureOptions(side *PrintSide, options *PrintSignatureOptions) (*PrintSignatureOptions, error) {
	var effective PrintSignaturePolicy
	if options != nil && options.Policy != PrintSignatureFromTicket {
		if options.Policy > PrintSignatureRequireValid {
			return nil, fmt.Errorf("%w: print side signature policy", ErrInvalid)
		}
		effective = options.Policy
	} else {
		effective = s.view.signaturePolicy
		if side != nil && side.SignaturePolicy > effective {
			if side.SignaturePolicy > PrintSignatureRequireValid {
				return nil, fmt.Errorf("%w: print side signature policy", ErrInvalid)
			}
			effective = side.SignaturePolicy
		}
		if effective == PrintSignatureFromTicket {
			effective = PrintSignatureIgnore
		}
	}
	if effective != PrintSignatureIgnore && s.view.streamIncomplete {
		return nil, fmt.Errorf("%w: digital signature verification requires completed package stream", ErrUnsupported)
	}
	if effective != PrintSignatureIgnore && s.view.sigVerified && effective <= s.view.sigVerifiedPolicy && streamSignatureOptionsUnchanged(s.view.sigVerifiedOpts, options) {
		return &PrintSignatureOptions{Policy: PrintSignatureIgnore}, nil
	}
	var copied PrintSignatureOptions
	if options != nil {
		copied = *options
	}
	copied.Policy = effective
	return &copied, nil
}

// promoteStreamMemoryToRetained 在流中途发现需要完流签名验签且尚未发生任何分块回收时，就地将可回收内存存储原子转换为有界非回收内存存储
// 入参: owner 流式包状态
// 返回: error 已回收、缺失分块或超限错误
func promoteStreamMemoryToRetained(owner *streamPackage) error {
	if owner.reclaimed {
		return fmt.Errorf("%w: digital signature verification requires completed package stream", ErrUnsupported)
	}
	mem := owner.ownedMemory
	if mem == nil {
		return nil
	}
	mem.mu.Lock()
	defer mem.mu.Unlock()
	if mem.closed {
		return ErrClosed
	}
	if mem.reclaim {
		if mem.size > mem.limit {
			return fmt.Errorf("%w: stream memory bytes", ErrLimit)
		}
		blockSize := mem.chunkSize
		if blockSize <= 0 {
			blockSize = streamBufferBytes
		}
		var chunks [][]byte
		var offset int64
		for offset < mem.size {
			chunkIdx := int(offset / blockSize)
			src := mem.liveChunks[chunkIdx]
			if src == nil {
				return fmt.Errorf("%w: digital signature verification requires completed package stream", ErrUnsupported)
			}
			remain := int(min(blockSize, mem.size-offset))
			data := src[:remain]
			for len(data) != 0 {
				dstIdx := int(offset / streamBufferBytes)
				dstPos := int(offset % streamBufferBytes)
				if dstIdx == len(chunks) {
					capacity := int(min(int64(streamBufferBytes), mem.limit-int64(dstIdx)*streamBufferBytes))
					chunks = append(chunks, make([]byte, capacity))
				}
				n := copy(chunks[dstIdx][dstPos:], data)
				offset += int64(n)
				data = data[n:]
			}
		}
		mem.chunks = chunks
		mem.liveChunks = nil
		mem.liveFreed = nil
		mem.chunkSize = 0
		mem.live = 0
		mem.reclaim = false
	}
	owner.ownedMemory = nil
	owner.input.ownedMemory = nil
	owner.input.onLimit = nil
	return nil
}

// readSingleScopePrintSettings 仅按指定作用域从单个固定布局部件关系中读取并解析打印票据，未关联时返回nil
// 入参: ctx 取消Context, r 有效只读阅读器, sourcePart 固定序列、文档或页面部件URI, scope 目标作用域, opts 票据解析预算选项
// 返回: *PrintSettings 单层独立打印设置或nil, error 关系、类型、读取、格式、预算或取消错误
func readSingleScopePrintSettings(ctx context.Context, r *Reader, sourcePart string, scope PrintScope, opts PrintSettingsOptions) (*PrintSettings, error) {
	canonical, err := opcPartName(sourcePart)
	if err != nil {
		return nil, err
	}
	relations, err := r.pkg.relationshipsContext(ctx, canonical)
	if err != nil {
		return nil, err
	}
	part, err := printTicketTarget(canonical, relations, r.format)
	if err != nil || part == "" {
		return nil, err
	}
	typeName, err := r.pkg.contentType(part)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	sourceName := r.pkg.names[strings.ToLower(canonical)]
	if sourceName == "" {
		sourceName = canonical
	}
	partName := r.pkg.names[strings.ToLower(part)]
	if partName == "" {
		partName = part
	}
	local := opts
	local.Scope = scope
	normalized, err := printSettingsOptions(ctx, &local)
	if err != nil {
		return nil, err
	}
	limit := min(r.limits.MaxMetadataBytes, r.limits.MaxPartBytes, r.limits.MaxPackageBytes, normalized.Limits.MaxMetadataBytes, normalized.Limits.MaxPartBytes, normalized.Limits.MaxPackageBytes)
	ticket := PrintTicket{Source: sourceName, Part: partName, Scope: scope, ContentType: typeName}
	if err := r.readPrintTicketData(&ticket, limit, ctx); err != nil {
		return nil, err
	}
	settings, err := ticket.Settings(ctx, &normalized.PrintSettingsOptions)
	if err != nil {
		return nil, &PartError{Part: ticket.Part, Err: err}
	}
	return settings, nil
}

// collectStreamPagePinKeys 收集单个页面及其关系、必需资源与可选颜色计划ICC配置的小写规范部件键
// 入参: owner 流式包状态, pagePart 页面部件URI, resources 已解析必需资源URI列表, colorPlan 可选有效颜色计划
// 返回: []string 去重后的小写规范部件键列表
func collectStreamPagePinKeys(owner *streamPackage, pagePart string, resources []string, colorPlan *PrintColorPlan) []string {
	seen := make(map[string]bool, len(resources)+4)
	var keys []string
	add := func(uri string) {
		if uri == "" {
			return
		}
		key := strings.ToLower(uri)
		if !seen[key] {
			seen[key] = true
			keys = append(keys, key)
		}
	}
	add(pagePart)
	add(createdRelationshipPart(pagePart))
	for _, res := range resources {
		add(res)
		resRels := strings.ToLower(createdRelationshipPart(res))
		if owner != nil && owner.parts[resRels] != nil {
			add(resRels)
		}
	}
	if colorPlan != nil {
		for _, uri := range [4]string{colorPlan.Device.URI, colorPlan.Source.URI, colorPlan.Destination.URI, colorPlan.Blend.URI} {
			if uri != "" {
				if canonical, err := opcPartName(uri); err == nil {
					add(canonical)
				}
			}
		}
	}
	return keys
}

// collectStreamSheetICCKeys 收集单张物理纸张全部放置页颜色计划引用的规范化包内ICC配置小写键列表
// 入参: sheet 待交付物理纸张
// 返回: []string 去重后的包内ICC配置小写键列表
func collectStreamSheetICCKeys(sheet PrintSheet) []string {
	var seen map[string]bool
	var keys []string
	addPlan := func(plan *PrintColorPlan) {
		if plan == nil {
			return
		}
		for _, uri := range [4]string{plan.Device.URI, plan.Source.URI, plan.Destination.URI, plan.Blend.URI} {
			if uri == "" {
				continue
			}
			canonical, err := opcPartName(uri)
			if err != nil {
				continue
			}
			key := strings.ToLower(canonical)
			if seen == nil {
				seen = make(map[string]bool, 4)
			}
			if !seen[key] {
				seen[key] = true
				keys = append(keys, key)
			}
		}
	}
	for _, pl := range sheet.Front.Pages {
		addPlan(pl.Color)
	}
	if sheet.Back != nil {
		for _, pl := range sheet.Back.Pages {
			addPlan(pl.Color)
		}
	}
	return keys
}

// handlePage 处理单页到达事件：按需初始化规划器、切换文档边界、按DocumentPageRanges预过滤跳过未选中页，锁定窗口页资源并及时交付或延迟暂存纸张
// 入参: ctx 取消Context, sp 当前到达的临时页面视图
// 返回: error 票据、拼版、签名、回调、预算或取消错误
func (c *streamPrintCoordinator) handlePage(ctx context.Context, sp *StreamPage) error {
	r, pageCtx, release, err := sp.lockReader(ctx)
	if err != nil {
		return err
	}
	owner := sp.view.owner
	if c.owner == nil && owner != nil {
		c.owner = owner
	}
	if c.planner == nil {
		jobTicket, err := readSingleScopePrintSettings(pageCtx, r, r.sequence, PrintScopeJob, c.planOptions.Print.Settings)
		if err != nil {
			release()
			return err
		}
		planner, err := NewStreamPrintPlanner(pageCtx, jobTicket, &c.planOptions)
		if err != nil {
			release()
			return err
		}
		ticketSig, err := printSignaturePolicy(planner.jobSettings, pageCtx)
		if err != nil {
			release()
			return err
		}
		effectiveSig := ticketSig
		if c.planOptions.Signatures != nil && c.planOptions.Signatures.Policy != PrintSignatureFromTicket {
			effectiveSig = c.planOptions.Signatures.Policy
		}
		c.sigPolicy = effectiveSig
		if effectiveSig != PrintSignatureIgnore {
			if err := promoteStreamMemoryToRetained(owner); err != nil {
				release()
				return err
			}
		}
		c.planner = planner
	}
	docIdx := sp.view.documentIndex
	var docTicket *PrintSettings
	needDocSwitch := docIdx != c.lastDoc
	if needDocSwitch {
		docTicket, err = readSingleScopePrintSettings(pageCtx, r, sp.DocumentPart, PrintScopeDocument, c.planOptions.Print.Settings)
		if err != nil {
			release()
			return err
		}
	}
	incomplete := sp.view.streamIncomplete
	progress := sp.view.progress
	if needDocSwitch {
		release()
		docSheets, err := c.planner.BeginDocument(ctx, docIdx, docTicket)
		if err != nil {
			return err
		}
		c.lastDoc = docIdx
		if len(docSheets) != 0 {
			if err := c.enqueueOrDeliverSheets(ctx, r, docSheets, progress, incomplete); err != nil {
				return err
			}
		}
	}
	if !c.planner.willSelectPage(sp.view.pageIndex) {
		if !needDocSwitch {
			release()
		}
		return c.planner.skipUnselectedPage(ctx, docIdx, sp.view.pageIndex)
	}
	if needDocSwitch {
		r, pageCtx, release, err = sp.lockReader(ctx)
		if err != nil {
			return err
		}
	}
	pageTicket, err := readSingleScopePrintSettings(pageCtx, r, sp.Reference.Part, PrintScopePage, c.planOptions.Print.Settings)
	if err != nil {
		release()
		return err
	}
	header, err := r.readPageHeader(sp.view.index, nil, pageCtx)
	if err != nil {
		release()
		return err
	}
	resources := slices.Clone(sp.view.resources)
	incomplete = sp.view.streamIncomplete
	progress = sp.view.progress
	release()
	sheets, colorPlan, err := c.planner.pushPageWithColorPlan(ctx, StreamPlanPage{
		PageIndex:         sp.Index,
		DocumentIndex:     docIdx,
		DocumentPageIndex: sp.view.pageIndex,
		Width:             header.Width,
		Height:            header.Height,
		ContentBox:        header.ContentBox,
		BleedBox:          header.BleedBox,
		HasContentBox:     header.HasContentBox,
		HasBleedBox:       header.HasBleedBox,
		Settings:          pageTicket,
	})
	if err != nil {
		return err
	}
	var retained map[int]bool
	if owner != nil {
		retained = c.planner.retainedPages()
		if retained[sp.Index] || streamSheetsContainPage(sheets, sp.Index) {
			keys := collectStreamPagePinKeys(owner, sp.Reference.Part, resources, colorPlan)
			for _, k := range keys {
				owner.pinPart(k)
			}
			c.pinnedByPage[sp.Index] = keys
		}
	}
	if len(sheets) == 0 {
		c.releaseUnusedPages(retained, nil)
		return nil
	}
	return c.enqueueOrDeliverSheets(ctx, r, sheets, progress, incomplete)
}

// enqueueOrDeliverSheets 检查待交付纸张引用的票据包内ICC部件与数字签名就绪状态，缺件或待完流验签时锁定并暂存待就绪后再交付
// 入参: ctx 取消Context, source 当前只读阅读器, sheets 待交付物理纸张列表, progress 进度快照, incomplete 未完流标志
// 返回: error 签名、回调或取消错误
func (c *streamPrintCoordinator) enqueueOrDeliverSheets(ctx context.Context, source *Reader, sheets []PrintSheet, progress StreamProgress, incomplete bool) error {
	mode := c.planner.Capability().Mode
	needSigHold := incomplete && c.sigPolicy != PrintSignatureIgnore
	for idx, sheet := range sheets {
		if err := checkContext(ctx); err != nil {
			return err
		}
		iccKeys := collectStreamSheetICCKeys(sheet)
		var waitKeys map[string]bool
		if source != nil && source.pkg != nil {
			for _, k := range iccKeys {
				if _, exists := source.pkg.parts[k]; !exists {
					if waitKeys == nil {
						waitKeys = make(map[string]bool)
					}
					waitKeys[k] = true
				}
			}
		}
		if len(c.pendingSheets) == 0 && len(waitKeys) == 0 && !needSigHold {
			sheet.Front.SignaturePolicy = c.sigPolicy
			if sheet.Back != nil {
				sheet.Back.SignaturePolicy = c.sigPolicy
			}
			if c.onSheet != nil {
				if err := c.deliverOneSheet(ctx, source, sheet, mode, progress, incomplete); err != nil {
					return err
				}
			}
			c.sheetIndex++
			c.releaseUnusedPages(nil, sheets[idx+1:])
			continue
		}
		var pinKeys []string
		if c.owner != nil && len(iccKeys) != 0 {
			pinKeys = iccKeys
			for _, k := range pinKeys {
				c.owner.pinPart(k)
			}
		}
		c.pendingSheets = append(c.pendingSheets, streamPendingSheet{
			sheet:    sheet,
			waitKeys: waitKeys,
			waitSig:  needSigHold,
			pinKeys:  pinKeys,
		})
	}
	c.releaseUnusedPages(nil, nil)
	return nil
}

// handlePartReady 在晚到部件完整就绪后解除对应暂存纸张的等待状态并按序立即交付队头就绪纸张
// 入参: ctx 取消Context, key 已完整到达的小写规范部件键
// 返回: error 签名、回调或取消错误
func (c *streamPrintCoordinator) handlePartReady(ctx context.Context, key string) error {
	if len(c.pendingSheets) == 0 || c.owner == nil || c.owner.index == nil {
		return nil
	}
	for i := range c.pendingSheets {
		delete(c.pendingSheets[i].waitKeys, key)
	}
	source := c.owner.index
	mode := c.planner.Capability().Mode
	for len(c.pendingSheets) != 0 && len(c.pendingSheets[0].waitKeys) == 0 && !c.pendingSheets[0].waitSig {
		if err := checkContext(ctx); err != nil {
			return err
		}
		item := c.pendingSheets[0]
		incomplete := !c.owner.centralVerified || c.owner.reclaimed
		c.pendingSheets = c.pendingSheets[1:]
		progress := StreamProgress{
			BytesRead:          c.owner.input.count,
			DeliveredPages:     c.owner.pages,
			DiscoveredPages:    len(source.pages),
			DeliveredDocuments: c.owner.deliveredDocuments,
		}
		item.sheet.Front.SignaturePolicy = c.sigPolicy
		if item.sheet.Back != nil {
			item.sheet.Back.SignaturePolicy = c.sigPolicy
		}
		var deliverErr error
		if c.onSheet != nil {
			deliverErr = c.deliverOneSheet(ctx, source, item.sheet, mode, progress, incomplete)
		}
		for _, k := range item.pinKeys {
			c.owner.unpinPart(k)
		}
		if deliverErr != nil {
			return deliverErr
		}
		c.sheetIndex++
		c.releaseUnusedPages(nil, nil)
	}
	if len(c.pendingSheets) == 0 {
		c.pendingSheets = nil
	}
	return nil
}

// streamSheetsContainPage 判断物理纸张列表中是否包含指定全局序号的源页面
// 入参: sheets 待检查的物理纸张列表, pageIndex 全局零基源页序号
// 返回: bool 是否至少被一张纸面引用
func streamSheetsContainPage(sheets []PrintSheet, pageIndex int) bool {
	for i := range sheets {
		for _, pl := range sheets[i].Front.Pages {
			if pl.Page == pageIndex {
				return true
			}
		}
		if sheets[i].Back != nil {
			for _, pl := range sheets[i].Back.Pages {
				if pl.Page == pageIndex {
					return true
				}
			}
		}
	}
	return false
}

// finish 在全流校验完成后执行延迟签名验签、生成可选错误报告纸、刷出残余等待队列与窗口或随机访问缓冲的全部物理纸张，并在交付后触发OnComplete与释放全部锁定资源
// 入参: ctx 取消Context, source 完整或终审只读阅读器, complete 整包压缩字节是否完整未回收
// 返回: error 签名、拼版、回调、预算或取消错误
func (c *streamPrintCoordinator) finish(ctx context.Context, source *Reader, complete bool) error {
	defer c.releaseAll()
	if c.planner == nil {
		if c.onComplete != nil {
			if err := c.onComplete(ctx, StreamPrintSummary{}); err != nil {
				return err
			}
		}
		return nil
	}
	var errorSheet *PrintSheet
	if c.sigPolicy != PrintSignatureIgnore {
		if !complete {
			return fmt.Errorf("%w: digital signature verification requires completed package stream", ErrUnsupported)
		}
		report, err := source.readPrintSignatures(ctx, c.planner.jobSettings, c.planOptions.Signatures)
		if err != nil {
			return err
		}
		c.sigReport = report
		if !report.Allowed {
			return &PrintSignatureError{Report: report}
		}
		c.sigPolicy = report.Policy
		c.sigVerified = true
		c.sigVerifiedPolicy = report.Policy
		c.sigVerifiedOpts = c.planOptions.Signatures
		if report.NeedsErrorSheet {
			c.planner.builder.settings.context = ctx
			built, err := c.planner.builder.buildSignatureErrorSheet(source)
			if err == nil {
				checkPlan := &PrintPlan{}
				if err = c.planner.builder.appendSheet(checkPlan, built, false); err == nil {
					built = checkPlan.Sheets[0]
				}
			}
			c.planner.builder.settings.context = nil
			if err != nil {
				return err
			}
			errorSheet = &built
		}
	}
	tailSheets, err := c.planner.Flush(ctx)
	if err != nil {
		return err
	}
	if errorSheet != nil {
		tailSheets = append(tailSheets, *errorSheet)
	}
	pending := c.pendingSheets
	c.pendingSheets = nil
	var progress StreamProgress
	if c.owner != nil {
		progress = StreamProgress{
			BytesRead:          c.owner.input.count,
			DeliveredPages:     c.owner.pages,
			DiscoveredPages:    len(source.pages),
			DeliveredDocuments: c.owner.deliveredDocuments,
		}
	}
	mode := c.planner.Capability().Mode
	incomplete := !complete
	for i := range pending {
		if err := checkContext(ctx); err != nil {
			for j := i; j < len(pending); j++ {
				for _, k := range pending[j].pinKeys {
					c.owner.unpinPart(k)
				}
			}
			return err
		}
		sheet := pending[i].sheet
		sheet.Front.SignaturePolicy = c.sigPolicy
		if sheet.Back != nil {
			sheet.Back.SignaturePolicy = c.sigPolicy
		}
		var deliverErr error
		if c.onSheet != nil {
			deliverErr = c.deliverOneSheet(ctx, source, sheet, mode, progress, incomplete)
		}
		if c.owner != nil {
			for _, k := range pending[i].pinKeys {
				c.owner.unpinPart(k)
			}
		}
		if deliverErr != nil {
			for j := i + 1; j < len(pending); j++ {
				for _, k := range pending[j].pinKeys {
					c.owner.unpinPart(k)
				}
			}
			return deliverErr
		}
		c.sheetIndex++
		remaining := make([]PrintSheet, 0, len(pending)-i-1+len(tailSheets))
		for j := i + 1; j < len(pending); j++ {
			remaining = append(remaining, pending[j].sheet)
		}
		remaining = append(remaining, tailSheets...)
		c.releaseUnusedPages(nil, remaining)
	}
	if len(tailSheets) != 0 {
		if err := c.deliverSheets(ctx, source, tailSheets, progress, incomplete); err != nil {
			return err
		}
	}
	if c.onComplete != nil {
		if c.warnFlush != nil {
			c.warnFlush()
		}
		summary := c.planner.Summary()
		summary.Signatures = c.sigReport
		if err := c.onComplete(ctx, summary); err != nil {
			return err
		}
	}
	return checkContext(ctx)
}

// deliverSheets 逐张创建临时StreamPrintSheet视图交付OnSheet，并在每张返回后立即释放不再被引用的窗口页面
// 入参: ctx 取消Context, source 当前只读阅读器, sheets 待交付物理纸张列表, progress 消费进度快照, incomplete 流是否未完结或已回收
// 返回: error 回调或取消错误
func (c *streamPrintCoordinator) deliverSheets(ctx context.Context, source *Reader, sheets []PrintSheet, progress StreamProgress, incomplete bool) error {
	mode := c.planner.Capability().Mode
	for idx, sheet := range sheets {
		if err := checkContext(ctx); err != nil {
			return err
		}
		sheet.Front.SignaturePolicy = c.sigPolicy
		if sheet.Back != nil {
			sheet.Back.SignaturePolicy = c.sigPolicy
		}
		if c.onSheet != nil {
			if err := c.deliverOneSheet(ctx, source, sheet, mode, progress, incomplete); err != nil {
				return err
			}
		}
		c.sheetIndex++
		c.releaseUnusedPages(nil, sheets[idx+1:])
	}
	return nil
}

// deliverOneSheet 为单张物理纸张创建受控临时视图并触发OnSheet，返回后立即关闭视图防止泄漏引用
// 入参: ctx 取消Context, source 底层只读阅读器, sheet 物理纸张, mode 规划器执行模式, progress 进度快照, incomplete 未完流标志
// 返回: error 回调或取消错误
func (c *streamPrintCoordinator) deliverOneSheet(ctx context.Context, source *Reader, sheet PrintSheet, mode PrintStreamMode, progress StreamProgress, incomplete bool) error {
	viewReader := &Reader{pkg: source.pkg, limits: source.limits, warning: source.warning, format: source.format, sequence: source.sequence, documents: source.documents, pages: source.pages, fixedXML: source.fixedXML}
	sheetView := &streamPageView{
		reader:            viewReader,
		format:            source.format,
		mode:              mode,
		progress:          progress,
		signaturePolicy:   c.sigPolicy,
		sigVerified:       c.sigVerified,
		sigVerifiedPolicy: c.sigVerifiedPolicy,
		sigVerifiedOpts:   c.sigVerifiedOpts,
		streamIncomplete:  incomplete,
		context:           ctx,
	}
	defer func() {
		sheetView.close()
		viewReader.Close()
	}()
	item := &StreamPrintSheet{
		Index:            c.sheetIndex,
		Sheet:            sheet,
		streamReaderView: streamReaderView{view: sheetView},
	}
	if c.warnFlush != nil {
		c.warnFlush()
	}
	if err := c.onSheet(ctx, item); err != nil {
		return err
	}
	return checkContext(ctx)
}

// releaseUnusedPages 释放已不再被规划器窗口、暂存队列及本批次后续纸张引用的全部源页面与资源引用计数
// 入参: keep 可选的已计算窗口保留页集合，nil时从规划器查询, remaining 本批次尚未交付给OnSheet的后续纸张
func (c *streamPrintCoordinator) releaseUnusedPages(keep map[int]bool, remaining []PrintSheet) {
	if c.owner == nil || len(c.pinnedByPage) == 0 {
		return
	}
	if keep == nil {
		keep = c.planner.retainedPages()
	}
	markSheet := func(sheet *PrintSheet) {
		for _, pl := range sheet.Front.Pages {
			if pl.Page >= 0 {
				keep[pl.Page] = true
			}
		}
		if sheet.Back != nil {
			for _, pl := range sheet.Back.Pages {
				if pl.Page >= 0 {
					keep[pl.Page] = true
				}
			}
		}
	}
	for i := range c.pendingSheets {
		markSheet(&c.pendingSheets[i].sheet)
	}
	for i := range remaining {
		markSheet(&remaining[i])
	}
	for pageIdx, keys := range c.pinnedByPage {
		if keep[pageIdx] {
			continue
		}
		for _, k := range keys {
			c.owner.unpinPart(k)
		}
		delete(c.pinnedByPage, pageIdx)
	}
}

// releaseAll 释放协调器当前仍持有的全部部件引用计数，保证正常结束与错误路径零内存泄漏
func (c *streamPrintCoordinator) releaseAll() {
	if c.owner == nil {
		c.pendingSheets = nil
		return
	}
	for i := range c.pendingSheets {
		for _, k := range c.pendingSheets[i].pinKeys {
			c.owner.unpinPart(k)
		}
	}
	c.pendingSheets = nil
	for pageIdx, keys := range c.pinnedByPage {
		for _, k := range keys {
			c.owner.unpinPart(k)
		}
		delete(c.pinnedByPage, pageIdx)
	}
}

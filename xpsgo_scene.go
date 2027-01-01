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
	"bytes"
	"context"
	"encoding/binary"
	"encoding/xml"
	"errors"
	"fmt"
	"image"
	"image/color"
	"io"
	"math"
	"math/bits"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"unicode/utf8"
)

// sceneTileSize 等常量定义场景光栅化图块边长、嵌套深度、复用池像素上限与场景Arena分块参数
const (
	sceneTileSize       = 32
	sceneScratchPoolMax = 32 * 8 * 32 * 8
	sceneMaxDepth       = 1024
	sceneArenaInitChunk = 128
	sceneArenaMaxChunk  = 256
	sceneArenaMaxBytes  = 8 << 20
)

// sceneWorkerPool 复用场景多核光栅化工作Goroutine的临时图块缓冲
var sceneWorkerPool sync.Pool

// sceneArenaPool 池化页级只读场景解析缓冲，在Walk/Render/StreamPage结束后清零含指针区段并归还
var sceneArenaPool sync.Pool

// renderStandardSRGBProfile 缓存用于打印色彩计划预览输出的标准sRGB ICC配置字节
var renderStandardSRGBProfile = buildRenderStandardSRGBICCProfile()

// 确保Reader、StreamPrintSheet与streamPageSceneSource实现SceneSource接口
var (
	_ SceneSource = (*Reader)(nil)
	_ SceneSource = (*StreamPrintSheet)(nil)
	_ SceneSource = (*streamPageSceneSource)(nil)
)

// RenderedElement 保存单元素隔离光栅化输出的原点归零图像、页面包围盒、像素到页面精确仿射矩阵及设备像素边界
type RenderedElement struct {
	Image       *image.NRGBA
	PageRect    Rect
	PixelToPage Matrix
	PixelBounds image.Rectangle
}

// sceneBrushRefKey 按画刷定义节点与静态资源键缓存独立引用副本，避免污染字典原始定义
type sceneBrushRefKey struct {
	element *xmlElement
	key     string
}

// scenePartURIKey 按源部件与原始URI缓存规范化解析结果
type scenePartURIKey struct {
	source string
	target string
}

// sceneParsedFontURI 保存同页内已解析并规范化的字体URI、字体部件与集合索引
type sceneParsedFontURI struct {
	fontURI            string
	fontPart           string
	collectionIndex    uint32
	hasCollectionIndex bool
}

// sceneSolidBrushKey 按所属部件与颜色文本缓存只读纯色画刷
type sceneSolidBrushKey struct {
	part string
	text string
}

// sceneResolvedPart 保存同页依赖解析缓存中的规范部件名与小写键
type sceneResolvedPart struct {
	part  string
	lower string
}

// sceneArena 保存单页只读场景解析可复用的无指针与含指针分块缓冲，归还时无指针区段仅重置长度零clear
type sceneArena struct {
	segs         []GeometrySegment
	glyphs       []GlyphIndex
	dashes       []float64
	colorChunks  [][][3]float64
	colorChunk   int
	colorOff     int
	matrixChunks [][]Matrix
	matrixChunk  int
	matrixOff    int
	boolChunks   [][]bool
	boolChunk    int
	boolOff      int
	geoms        []Geometry
	figs         []GeometryFigure
	clusters     []GlyphCluster
	elems        []Element
	glyphsChunks [][]Glyphs
	glyphsChunk  int
	glyphsOff    int
	pathChunks   [][]Path
	pathChunk    int
	pathOff      int
	brushChunks  [][]Brush
	brushChunk   int
	brushOff     int
	canvasChunks [][]Canvas
	canvasChunk  int
	canvasOff    int
	fontURIs     map[scenePartURIKey]sceneParsedFontURI
	solidBrushes map[sceneSolidBrushKey]*Brush
	seenNames    map[string]struct{}
	depSeen      map[reqResKey]struct{}
	depURICache  map[scenePartURIKey]sceneResolvedPart
	deps         []requiredResource
	textIntern   [128]string
}

// sceneParser 将资源图中的已绑定定义解析为页面绘制数据
type sceneParser struct {
	format               Format
	ns                   string
	keySpace             string
	resources            *resourceGraph
	context              context.Context
	pageResources        *ResourceDictionary
	arena                *sceneArena
	geometries           map[*xmlElement]*Geometry
	matrices             map[*xmlElement]Matrix
	brushes              map[*xmlElement]*Brush
	brushRefs            map[sceneBrushRefKey]*Brush
	elements             map[*xmlElement]Element
	fontURIs             map[scenePartURIKey]sceneParsedFontURI
	solidBrushes         map[sceneSolidBrushKey]*Brush
	localGeoms           []Geometry
	localFigs            []GeometryFigure
	localSegs            []GeometrySegment
	localClusters        []GlyphCluster
	localGlyphs          []GlyphIndex
	localDashes          []float64
	glyphsArena          []Glyphs
	pathArena            []Path
	brushArena           []Brush
	colorArena           [][3]float64
	matrixArena          []Matrix
	arenaHint            int
	budget               *printSideGeometryBudget
	allowUnresolved      bool
	shareSolid           bool
	skipPageElementCache bool
	skipSourceLink       bool
	fastCollectDeps      bool
	checkNames           bool
	seenNames            map[string]struct{}
	deps                 []requiredResource
	depSeen              map[reqResKey]struct{}
	depURICache          map[scenePartURIKey]sceneResolvedPart
	inDefinition         bool
	flatScope            *resourceScope
	flatLimits           Limits
	flatNodes            int
	flatRemoteScopes     map[string]*resourceScope
	flatLoadDict         func(part string) (*readerDictEntry, error)
}

// sceneRenderOptions 保存内部场景绘制器的采样精度、合成空间与资源预算
type sceneRenderOptions struct {
	samples       int
	tolerance     float64
	space         renderColorSpace
	pixels        int
	elements      int
	edges         int
	work          uint64
	glyphs        int
	fonts         int
	fontBytes     int64
	format        Format
	font          func(*Glyphs) (*fontSource, error)
	images        int
	imagePixels   uint64
	imageBytes    int64
	image         func(*Brush) (*rasterImage, error)
	profiles      int
	profileBytes  int64
	color         func(string, Color) (Color, error)
	context       context.Context
	background    renderColor
	negative      map[*Canvas]bool
	outputColor   PrintColorMode
	bitmapDensity *Matrix
	device        *deviceRenderState
	printPlan     map[*Canvas]*PrintColorPlan
	printOptions  *PrintColorOptions
	printProfiles *sceneColorCache
	printSide     bool
	workers       int
	hdrPeakNits   float64
	pageSubClip   *image.Rectangle
	clipAliased   map[*Canvas]bool
}

// sceneSample 同时接收当前覆盖采样点和所属设备像素中心，保持嵌套图块的采样相位
type sceneSample func(point, center Point) (renderColor, error)

// sceneSampleCached 使用工作Goroutine独占缓存执行并发安全画刷采样
type sceneSampleCached func(point, center Point, cache *imageSampleCache) (renderColor, error)

// sceneBrushMeta 记录最近构造画刷的快速路径与并发特性
type sceneBrushMeta struct {
	solid        bool
	solidColor   renderColor
	gradient     *gradientSampler
	image        *imageSampler
	visualTile   *visualTileSampler
	sampleCached sceneSampleCached
}

// sceneAxisRect 保存轴对齐单矩形区域在采样空间的解析边界，供直填与裁剪快路径免掩模使用
type sceneAxisRect struct {
	xLo   float64
	xHi   float64
	yLo   float64
	yHi   float64
	valid bool
	empty bool
}

// scenePaint 保存设备空间绘制区域及包含画刷透明度的颜色采样器
type scenePaint struct {
	regions       []rasterRegion
	regionIndices []*rasterRegionYIndex
	regionBounds  []image.Rectangle
	bounds        image.Rectangle
	axisRect      sceneAxisRect
	sample        sceneSample
	sampleCached  sceneSampleCached
	aliased       bool
	native        printNativeSample
	solid         bool
	solidColor    renderColor
	gradient      *gradientSampler
	image         *imageSampler
	visualTile    *visualTileSampler
}

// sceneNode 保存已解析局部绘制状态的隔离合成节点，不引用可变的源几何
type sceneNode struct {
	part         string
	kind         string
	bounds       image.Rectangle
	opacity      float64
	aliased      bool
	mask         sceneSample
	maskCached   sceneSampleCached
	maskGradient *gradientSampler
	maskImage    *imageSampler
	clip         *rasterRegion
	clipIndex    *rasterRegionYIndex
	clipRect     sceneAxisRect
	paints       []scenePaint
	children     []*sceneNode
	negative     bool
	color        *printColorRuntime
	nativeMask   printNativeSample
}

// sceneWorkerState 保存单个工作Goroutine独占的可复用扫描线、掩模及隔离表面缓冲
type sceneWorkerState struct {
	raster        rasterScratch
	regions       []rasterRegion
	regionIndices []*rasterRegionYIndex
	regionSpans   []rasterRegionYSpan
	mask          image.Alpha
	coarse        image.Alpha
	part          image.Alpha
	clip          image.Alpha
	clipStack     []*image.Alpha
	imageCache    imageSampleCache
	isolated      []*renderSurface
	printIsolated []*printSurfaceBuffer
	workLocal     uint64
	ctxTick       uint32
}

// sceneRenderer 保存一次绘制的独立状态及共享预算
type sceneRenderer struct {
	options          sceneRenderOptions
	active           map[Element]bool
	elements         int
	edges            int
	work             uint64
	workAtomic       atomic.Uint64
	workAtomicMode   bool
	workerCount      uint64
	live             int
	glyphs           int
	exact            int
	exactAtomic      atomic.Int64
	exactAtomicMode  bool
	printRuntime     *printColorRuntime
	nativeSample     printNativeSample
	printContext     map[*Canvas]*printColorRuntime
	printSideSpace   *printWorkingSpace
	brushMeta        sceneBrushMeta
	hasFiltered      bool
	maskOnly         bool
	concurrent       bool
	cancelled        atomic.Bool
	sceneHDRPeakNits atomic.Uint64
	budgetMu         sync.Mutex
	cleanups         []func()
	boldContours     map[boldContourKey]boldContourEntry
	boldScratch      *boldScratch
	boldWorkers      []*boldScratch
}

// SceneSource 统一抽象随机阅读器、流式页面视图与流式拼版纸张视图的场景资源访问与局部回退渲染能力
type SceneSource interface {
	Format() Format
	ReadPart(ctx context.Context, name string) ([]byte, error)
	Font(ctx context.Context, fontURI string) (*FontResource, error)
	ResolveGlyphsOutlines(ctx context.Context, event WalkGlyphsEvent) ([]*Geometry, error)
	Image(ctx context.Context, part string, options *ImageOptions) (*ImageResource, error)
	ImageInfo(ctx context.Context, part string) (*ImageInfo, error)
	DecodeImageRows(ctx context.Context, part string, options *ImageOptions, convert *ImageConvertOptions, fn func(y int, nrgba []byte) error) error
	ColorProfile(ctx context.Context, uri string) ([]byte, error)
	ColorProfileFrom(ctx context.Context, basePart, profileURI string) ([]byte, error)
	ResolveColor(ctx context.Context, basePart string, value Color, options *ColorResolveOptions) (ResolvedColor, error)
	ResolveGradientStops(ctx context.Context, brush *Brush, basePart string, state WalkState, options *GradientResolveOptions) (*ResolvedGradient, error)
	NewColorResolver() *ColorResolver
	RenderElement(ctx context.Context, basePart string, elem Element, state WalkState, options *RenderOptions) (*image.NRGBA, Rect, error)
	RenderElementMapped(ctx context.Context, elem Element, state WalkState, options *RenderOptions) (*RenderedElement, error)
	RenderBrushTileWithState(ctx context.Context, brush *Brush, basePart string, state WalkState, options *RenderOptions) (*image.NRGBA, Rect, error)
}

// streamPageSceneSource 将单页流式视图适配为统一的SceneSource接口
type streamPageSceneSource struct {
	*StreamPage
}

// DetectFormat 仅通过OPC包目录、内容类型表与包根关系轻量识别XPS 1.0或OpenXPS方言，不解压文档内容部件
// 入参: ctx 取消Context，nil采用Background, input 随机读取输入, size 输入总字节数
// 返回: Format 识别到的文档方言, error 封装、格式、上限或取消错误
func DetectFormat(ctx context.Context, input io.ReaderAt, size int64) (Format, error) {
	ctx = normalizeContext(ctx)
	if input == nil || size < 0 {
		return FormatUnknown, fmt.Errorf("%w: invalid input", ErrInvalid)
	}
	if err := checkContext(ctx); err != nil {
		return FormatUnknown, err
	}
	pkg, err := newPackageReaderWithWarning(ctx, input, size, DefaultLimits(), func(Diagnostic) {})
	if err != nil {
		return FormatUnknown, err
	}
	rels, err := pkg.relationshipsContext(ctx, "/")
	if err != nil {
		return FormatUnknown, err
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
			return FormatUnknown, fmt.Errorf("%w: multiple fixed representations", ErrInvalid)
		}
		if rel.TargetMode == TargetModeExternal {
			return FormatUnknown, fmt.Errorf("%w: external fixed representation", ErrInvalid)
		}
		sequence, err = resolvePart("/", rel.Target)
		if err != nil {
			return FormatUnknown, err
		}
		selected = format
	}
	if sequence == "" {
		return FormatUnknown, fmt.Errorf("%w: missing fixed representation relationship", ErrInvalid)
	}
	if _, exists := pkg.parts[strings.ToLower(sequence)]; !exists {
		return FormatUnknown, fmt.Errorf("%w: missing fixed document sequence %q", ErrInvalid, sequence)
	}
	media, err := pkg.contentType(sequence)
	if err != nil {
		return FormatUnknown, err
	}
	if !matchStandardContentType(selected, media, fixedContentType("fixeddocumentsequence")) {
		return FormatUnknown, fmt.Errorf("%w: fixed document sequence content type %q", ErrInvalid, media)
	}
	return selected, nil
}

// acquireSceneArena 从对象池借用已重置的页级只读场景解析Arena
// 返回: *sceneArena 可复用场景Arena
func acquireSceneArena() *sceneArena {
	if pooled := sceneArenaPool.Get(); pooled != nil {
		return pooled.(*sceneArena)
	}
	return &sceneArena{}
}

// clearSceneChunks 仅清空分块Arena中本页实际使用过的含指针前缀区间
// 入参: chunks 分块切片, usedChunk 当前最高已用块索引, usedOff 当前块内已用偏移
func clearSceneChunks[T any](chunks [][]T, usedChunk, usedOff int) {
	for i := 0; i <= usedChunk && i < len(chunks); i++ {
		limit := len(chunks[i])
		if i == usedChunk {
			limit = usedOff
		}
		clear(chunks[i][:limit])
	}
}

// releaseSceneArena 清空含指针slab与缓存后将容量受控的sceneArena归还对象池，无指针slab仅[:0]零clear
// 入参: a 待归还的场景Arena，nil时忽略
func releaseSceneArena(a *sceneArena) {
	if a == nil {
		return
	}
	if a.approxBytes() > sceneArenaMaxBytes {
		return
	}
	a.segs = a.segs[:0]
	a.glyphs = a.glyphs[:0]
	a.dashes = a.dashes[:0]
	a.colorChunk, a.colorOff = 0, 0
	a.matrixChunk, a.matrixOff = 0, 0
	a.boolChunk, a.boolOff = 0, 0
	clear(a.geoms)
	a.geoms = a.geoms[:0]
	clear(a.figs)
	a.figs = a.figs[:0]
	clear(a.clusters)
	a.clusters = a.clusters[:0]
	clear(a.elems)
	a.elems = a.elems[:0]
	clear(a.deps)
	a.deps = a.deps[:0]
	clearSceneChunks(a.glyphsChunks, a.glyphsChunk, a.glyphsOff)
	a.glyphsChunk, a.glyphsOff = 0, 0
	clearSceneChunks(a.pathChunks, a.pathChunk, a.pathOff)
	a.pathChunk, a.pathOff = 0, 0
	clearSceneChunks(a.brushChunks, a.brushChunk, a.brushOff)
	a.brushChunk, a.brushOff = 0, 0
	clearSceneChunks(a.canvasChunks, a.canvasChunk, a.canvasOff)
	a.canvasChunk, a.canvasOff = 0, 0
	if len(a.fontURIs) > 256 {
		a.fontURIs = nil
	} else {
		clear(a.fontURIs)
	}
	if len(a.solidBrushes) > 256 {
		a.solidBrushes = nil
	} else {
		clear(a.solidBrushes)
	}
	if len(a.seenNames) > 256 {
		a.seenNames = nil
	} else {
		clear(a.seenNames)
	}
	if len(a.depSeen) > 256 {
		a.depSeen = nil
	} else {
		clear(a.depSeen)
	}
	if len(a.depURICache) > 256 {
		a.depURICache = nil
	} else {
		clear(a.depURICache)
	}
	clear(a.textIntern[:])
	sceneArenaPool.Put(a)
}

// allocSceneChunked 从固定分块Arena按128起至256块递增分配单个稳定地址元素指针
// 入参: chunks 分块切片指针, chunkIdx 当前块索引指针, off 当前块偏移指针
// 返回: *T 稳定地址元素指针
func allocSceneChunked[T any](chunks *[][]T, chunkIdx, off *int) *T {
	if len(*chunks) == 0 {
		*chunks = append(*chunks, make([]T, sceneArenaInitChunk))
		*chunkIdx = 0
		*off = 0
	}
	c := (*chunks)[*chunkIdx]
	if *off == len(c) {
		*chunkIdx++
		*off = 0
		if *chunkIdx >= len(*chunks) {
			*chunks = append(*chunks, make([]T, sceneArenaMaxChunk))
		}
		c = (*chunks)[*chunkIdx]
	}
	ptr := &c[*off]
	*off++
	return ptr
}

// newSceneParser 创建独立页面的绘制数据解析器
// 入参: format 文档格式, resources 已完成引用绑定的资源图
// 返回: *sceneParser 页面解析器
func newSceneParser(format Format, resources *resourceGraph) *sceneParser {
	return &sceneParser{
		format:    format,
		ns:        formatNamespace(format),
		keySpace:  formatKeyNamespace(format),
		resources: resources,
	}
}

// parseFlatLineCap 将非逃逸线帽属性视图匹配为编译期常量枚举
// 入参: v 线帽视图字符串
// 返回: LineCap 常量枚举, bool 是否合法
func parseFlatLineCap(v string) (LineCap, bool) {
	switch v {
	case "Flat":
		return LineCapFlat, true
	case "Round":
		return LineCapRound, true
	case "Square":
		return LineCapSquare, true
	case "Triangle":
		return LineCapTriangle, true
	default:
		return "", false
	}
}

// cloneSceneBrush 返回画刷的独立浅拷贝，隔离停靠点、颜色分量及变换指针
// 入参: src 源画刷
// 返回: *Brush 独立副本，src为nil时返回nil
func cloneSceneBrush(src *Brush) *Brush {
	if src == nil {
		return nil
	}
	copied := *src
	if src.Transform != nil {
		m := *src.Transform
		copied.Transform = &m
	}
	if len(src.Color.Components) != 0 {
		copied.Color.Components = slices.Clone(src.Color.Components)
	}
	if len(src.Stops) != 0 {
		copied.Stops = make([]GradientStop, len(src.Stops))
		for i, stop := range src.Stops {
			stop.Color.Components = slices.Clone(stop.Color.Components)
			copied.Stops[i] = stop
		}
	}
	return &copied
}

// cloneSceneGeometry 返回几何数据的独立副本，隔离变换指针及子路径切片
// 入参: src 源几何
// 返回: *Geometry 独立副本，src为nil时返回nil
func cloneSceneGeometry(src *Geometry) *Geometry {
	if src == nil {
		return nil
	}
	copied := *src
	if src.Transform != nil {
		m := *src.Transform
		copied.Transform = &m
	}
	if len(src.Figures) != 0 {
		copied.Figures = make([]GeometryFigure, len(src.Figures))
		for i, fig := range src.Figures {
			fig.Segments = slices.Clone(fig.Segments)
			copied.Figures[i] = fig
		}
	}
	return &copied
}

// visualIgnoreAttr 判断属性是否为视觉元素通用可忽略的命名空间声明或资源字典键
// 入参: attr XML属性, keySpace 当前方言资源字典键命名空间
// 返回: bool 是否应跳过常规属性白名单校验
func visualIgnoreAttr(attr xml.Attr, keySpace string) bool {
	return attr.Name.Space == xmlnsNamespace || attr.Name.Space == "" && attr.Name.Local == "xmlns" || attr.Name.Space == keySpace && attr.Name.Local == "Key"
}

// parseVisualBool 解析视觉元素可选布尔属性值，空值使用缺省，非法字面量返回ErrInvalid
// 入参: name 属性名称, text 原始属性值
// 返回: bool 解析结果, error 非法布尔值错误
func parseVisualBool(name, text string) (bool, error) {
	switch strings.Trim(text, " \t\r\n") {
	case "true":
		return true, nil
	case "false":
		return false, nil
	default:
		return false, fmt.Errorf("%w: invalid boolean %s %q", ErrInvalid, name, text)
	}
}

// wrapPartError 为错误附加部件及元素位置，内层已含同部件PartError时保留最内层定位
// 入参: part 部件URI, element 可选元素名, err 原始错误
// 返回: error 包装后的错误，err为nil时返回nil
func wrapPartError(part, element string, err error) error {
	if err == nil {
		return nil
	}
	var existing *PartError
	if errors.As(err, &existing) && strings.EqualFold(existing.Part, part) {
		return err
	}
	return &PartError{Part: part, Element: element, Err: err}
}

// visualAttributes 校验绘制元素的属性集合和属性元素顺序
// 入参: node 绘制元素, format 文档格式
// 返回: map[string]string 无命名空间属性, error 错误信息
func visualAttributes(node *xmlElement, format Format) (map[string]string, error) {
	common := []string{"RenderTransform", "Clip", "Opacity", "OpacityMask", "Name", "FixedPage.NavigateUri"}
	var properties []string
	switch node.Name.Local {
	case "Canvas":
		common = append(common, "RenderOptions.EdgeMode", "AutomationProperties.Name", "AutomationProperties.HelpText")
		properties = []string{"Resources", "RenderTransform", "Clip", "OpacityMask"}
	case "Path":
		common = append(common, "Data", "Fill", "Stroke", "StrokeDashArray", "StrokeDashCap", "StrokeDashOffset", "StrokeEndLineCap", "StrokeStartLineCap", "StrokeLineJoin", "StrokeMiterLimit", "StrokeThickness", "SnapsToDevicePixels", "AutomationProperties.Name", "AutomationProperties.HelpText")
		properties = []string{"RenderTransform", "Clip", "OpacityMask", "Fill", "Stroke", "Data"}
	case "Glyphs":
		common = append(common, "FontUri", "FontRenderingEmSize", "OriginX", "OriginY", "Fill", "BidiLevel", "IsSideways", "Indices", "UnicodeString", "StyleSimulations", "CaretStops", "DeviceFontName")
		properties = []string{"RenderTransform", "Clip", "OpacityMask", "Fill"}
	default:
		return nil, fmt.Errorf("%w: unknown visual element %s", ErrInvalid, node.Name.Local)
	}
	attrs := make(map[string]string)
	for _, attr := range node.Attr {
		if attr.Name.Space == xmlnsNamespace || attr.Name.Space == "" && attr.Name.Local == "xmlns" || attr.Name.Space == xmlNamespace && attr.Name.Local == "lang" || attr.Name.Space == formatNamespace(format)+"/resourcedictionary-key" && attr.Name.Local == "Key" {
			continue
		}
		allowed := false
		for _, name := range common {
			if attr.Name.Space == "" && attr.Name.Local == name {
				allowed = true
				break
			}
		}
		if !allowed {
			return nil, fmt.Errorf("%w: unexpected attribute {%s}%s on %s", ErrInvalid, attr.Name.Space, attr.Name.Local, node.Name.Local)
		}
		attrs[attr.Name.Local] = attr.Value
	}
	last := -1
	for _, child := range node.Children {
		if child.Name.Space != formatNamespace(format) {
			return nil, fmt.Errorf("%w: visual child namespace %s", ErrInvalid, child.Name.Space)
		}
		if node.Name.Local == "Canvas" && (child.Name.Local == "Path" || child.Name.Local == "Glyphs" || child.Name.Local == "Canvas") {
			last = len(properties)
			continue
		}
		index := -1
		for i, property := range properties {
			if child.Name.Local == node.Name.Local+"."+property {
				index = i
				break
			}
		}
		if index < 0 || index <= last {
			return nil, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local)
		}
		if _, present := attrs[properties[index]]; present {
			return nil, fmt.Errorf("%w: attribute and element both specify %s", ErrInvalid, properties[index])
		}
		last = index
	}
	return attrs, nil
}

// validateVisual 校验绘制元素的数值、枚举及文字属性
// 入参: node 绘制元素, format 文档格式
// 返回: error 错误信息
func validateVisual(node *xmlElement, format Format) error {
	attrs, err := visualAttributes(node, format)
	if err != nil {
		return err
	}
	if language, present := node.attributeNS(xmlNamespace, "lang"); present && language != "" && !fixedLanguageTag(language) {
		return fmt.Errorf("%w: invalid xml:lang on %s", ErrInvalid, node.Name.Local)
	}
	if value, ok := attrs["Opacity"]; ok {
		n, err := xmlNumber(value)
		if err != nil || n < 0 || n > 1 {
			return fmt.Errorf("%w: invalid Opacity %q", ErrInvalid, value)
		}
	}
	switch node.Name.Local {
	case "Canvas":
		if value, ok := attrs["RenderOptions.EdgeMode"]; ok && EdgeMode(value) != EdgeModeAliased {
			return fmt.Errorf("%w: invalid EdgeMode %q", ErrInvalid, value)
		}
	case "Path":
		return validatePathAttributes(attrs)
	case "Glyphs":
		return validateGlyphAttributes(attrs, format)
	}
	return nil
}

// validatePathAttributes 校验描边参数和设备像素对齐提示
// 入参: attrs 路径属性
// 返回: error 错误信息
func validatePathAttributes(attrs map[string]string) error {
	for _, name := range []string{"StrokeDashOffset", "StrokeMiterLimit", "StrokeThickness"} {
		if value, ok := attrs[name]; ok {
			n, err := xmlNumber(value)
			if err != nil || name == "StrokeMiterLimit" && n < 1 || name == "StrokeThickness" && n < 0 {
				return fmt.Errorf("%w: invalid %s %q", ErrInvalid, name, value)
			}
		}
	}
	for _, name := range []string{"StrokeDashCap", "StrokeEndLineCap", "StrokeStartLineCap"} {
		if value, ok := attrs[name]; ok && !strokeOutlineCapValid(LineCap(value)) {
			return fmt.Errorf("%w: invalid %s %q", ErrInvalid, name, value)
		}
	}
	if value, ok := attrs["StrokeLineJoin"]; ok && LineJoin(value) != LineJoinMiter && LineJoin(value) != LineJoinBevel && LineJoin(value) != LineJoinRound {
		return fmt.Errorf("%w: invalid StrokeLineJoin %q", ErrInvalid, value)
	}
	if val, ok := attrs["SnapsToDevicePixels"]; ok {
		if _, err := geometryXMLParseBool(val, true, "SnapsToDevicePixels", false); err != nil {
			return err
		}
	}
	if value, ok := attrs["StrokeDashArray"]; ok {
		_, err := parseStrokeDashArray(value)
		return err
	}
	return nil
}

// parseStrokeDashArray 解析由偶数个非负数构成的描边虚线数组
// 入参: text XML属性值
// 返回: []float64 虚线长度数组, error 错误信息
func parseStrokeDashArray(text string) ([]float64, error) {
	return parseStrokeDashArrayInto(text, nil)
}

// parseStrokeDashArrayInto 将描边虚线数组解析至调用方连续无指针浮点切片，nil时独立分配
// 入参: text XML属性值, dst 目标连续浮点切片指针
// 返回: []float64 虚线长度数组, error 错误信息
func parseStrokeDashArrayInto(text string, dst *[]float64) ([]float64, error) {
	n := len(text)
	count := 0
	for i := 0; i < n; {
		for i < n && xmlSpace(text[i]) {
			i++
		}
		if i == n {
			break
		}
		count++
		for i < n && !xmlSpace(text[i]) {
			i++
		}
	}
	if count < 2 || count%2 != 0 {
		return nil, fmt.Errorf("%w: StrokeDashArray requires a nonempty even number of values", ErrInvalid)
	}
	var values []float64
	startIdx := 0
	if dst != nil {
		startIdx = len(*dst)
		if cap(*dst)-startIdx < count {
			*dst = slices.Grow(*dst, count)
		}
		values = *dst
	} else {
		values = make([]float64, 0, count)
	}
	for i := 0; i < n; {
		for i < n && xmlSpace(text[i]) {
			i++
		}
		if i == n {
			break
		}
		start := i
		for i < n && !xmlSpace(text[i]) {
			i++
		}
		item := text[start:i]
		value, err := xmlNumber(item)
		if err != nil || value < 0 || item[0] == '-' {
			if dst != nil {
				*dst = values[:startIdx]
			}
			return nil, fmt.Errorf("%w: invalid dash length %q", ErrInvalid, item)
		}
		values = append(values, value)
	}
	if dst != nil {
		*dst = values
		return values[startIdx:len(values):len(values)], nil
	}
	return values, nil
}

// validateGlyphAttributes 校验字形放置、方向、文本映射及光标停靠点
// 入参: attrs 字形属性, format 文档格式
// 返回: error 错误信息
func validateGlyphAttributes(attrs map[string]string, format Format) error {
	for _, name := range []string{"FontRenderingEmSize", "OriginX", "OriginY"} {
		value, present := attrs[name]
		n, err := xmlNumber(value)
		if !present || err != nil || name == "FontRenderingEmSize" && n < 0 {
			return fmt.Errorf("%w: missing or invalid %s", ErrInvalid, name)
		}
	}
	uri, present := attrs["FontUri"]
	if !present {
		return fmt.Errorf("%w: missing FontUri", ErrInvalid)
	}
	if _, _, _, err := ParseFontURI(strings.Trim(uri, " \t\r\n")); err != nil {
		return fmt.Errorf("FontUri: %w", err)
	}
	level := int64(0)
	if value, ok := attrs["BidiLevel"]; ok {
		var err error
		level, err = strconv.ParseInt(strings.Trim(value, " \t\r\n"), 10, 8)
		if err != nil || level < 0 || level > 61 {
			return fmt.Errorf("%w: invalid BidiLevel %q", ErrInvalid, value)
		}
	}
	sidewaysVal, hasSideways := attrs["IsSideways"]
	sideways, err := geometryXMLParseBool(sidewaysVal, hasSideways, "IsSideways", false)
	if err != nil {
		return err
	}
	if sideways && level%2 != 0 {
		return fmt.Errorf("%w: sideways Glyphs cannot use an odd BidiLevel", ErrInvalid)
	}
	if value, ok := attrs["StyleSimulations"]; ok {
		switch StyleSimulation(value) {
		case StyleSimulationNone, StyleSimulationItalic, StyleSimulationBold, StyleSimulationBoldItalic:
		default:
			return fmt.Errorf("%w: invalid StyleSimulations %q", ErrInvalid, value)
		}
	}
	for _, name := range []string{"UnicodeString", "DeviceFontName"} {
		if value, ok := attrs[name]; ok {
			if err := validateUnicodeString(value, format); err != nil {
				return fmt.Errorf("%s: %w", name, err)
			}
		}
	}
	indices, err := ParseGlyphIndices(attrs["Indices"])
	if err != nil {
		return fmt.Errorf("Indices: %w", err)
	}
	if err := ValidateGlyphIndices(indices, attrs["UnicodeString"]); err != nil {
		return err
	}
	if value, ok := attrs["CaretStops"]; ok {
		if _, err := ParseCaretStops(value, attrs["UnicodeString"]); err != nil {
			return err
		}
	}
	return nil
}

// validateUnicodeString 校验双格式UnicodeString的转义及换行规则
// 入参: value XML解码后的字符串, format 文档格式
// 返回: error 错误信息
func validateUnicodeString(value string, format Format) error {
	if !utf8.ValidString(value) {
		return fmt.Errorf("%w: invalid UnicodeString encoding", ErrInvalid)
	}
	if value == "" {
		return nil
	}
	var tail string
	if strings.HasPrefix(value, "{}") {
		tail = value[2:]
	} else {
		if value[0] == '{' {
			return fmt.Errorf("%w: leading brace requires {} escape", ErrInvalid)
		}
		_, size := utf8.DecodeRuneInString(value)
		tail = value[size:]
	}
	if format == FormatXPS && strings.ContainsAny(tail, "\r\n") {
		return fmt.Errorf("%w: XPS UnicodeString cannot contain line breaks after its initial character", ErrInvalid)
	}
	return nil
}

// acquireSceneWorker 从有界对象池获取工作Goroutine独占的复用缓冲状态
// 返回: *sceneWorkerState 独立工作状态
func acquireSceneWorker() *sceneWorkerState {
	if pooled, ok := sceneWorkerPool.Get().(*sceneWorkerState); ok && pooled != nil {
		return pooled
	}
	return &sceneWorkerState{}
}

// releaseSceneWorker 清理并归还工作状态，超大临时缓冲交由GC回收
// 入参: state 工作状态
func releaseSceneWorker(state *sceneWorkerState) {
	state.workLocal = 0
	state.ctxTick = 0
	for i, surface := range state.isolated {
		releaseRenderSurface(surface)
		state.isolated[i] = nil
	}
	state.isolated = state.isolated[:0]
	for i, surface := range state.printIsolated {
		releasePrintSurfaceBuffer(surface)
		state.printIsolated[i] = nil
	}
	state.printIsolated = state.printIsolated[:0]
	if cap(state.mask.Pix) > sceneScratchPoolMax {
		state.mask.Pix = nil
	}
	if cap(state.coarse.Pix) > sceneScratchPoolMax {
		state.coarse.Pix = nil
	}
	if cap(state.part.Pix) > sceneScratchPoolMax {
		state.part.Pix = nil
	}
	if cap(state.clip.Pix) > sceneScratchPoolMax {
		state.clip.Pix = nil
	}
	for i := range state.clipStack {
		if cap(state.clipStack[i].Pix) > sceneScratchPoolMax {
			state.clipStack[i].Pix = nil
		}
	}
	if len(state.clipStack) > 8 {
		for i := 8; i < len(state.clipStack); i++ {
			state.clipStack[i] = nil
		}
		state.clipStack = state.clipStack[:8]
	}
	if cap(state.raster.prepared) > 4096 || cap(state.raster.preparedBuf) > 4096 {
		state.raster = rasterScratch{}
	}
	if cap(state.regions) > 4096 {
		state.regions = nil
	} else {
		clear(state.regions)
		state.regions = state.regions[:0]
	}
	if cap(state.regionIndices) > 4096 {
		state.regionIndices = nil
	} else {
		clear(state.regionIndices)
		state.regionIndices = state.regionIndices[:0]
	}
	state.imageCache.sampler = nil
	state.imageCache.valid = false
	state.imageCache.jxr.source = nil
	state.imageCache.jxr.ctx = nil
	state.imageCache.jxr.valid = [2]bool{}
	sceneWorkerPool.Put(state)
}

// defaultSceneRenderOptions 返回有界图块绘制的默认参数
// 返回: sceneRenderOptions 八倍线性采样及资源上限
func defaultSceneRenderOptions() sceneRenderOptions {
	return sceneRenderOptions{samples: 8, tolerance: 0.025, space: renderSRGB, pixels: rasterMaxPixels, elements: 1 << 20, edges: 1 << 20, work: 1 << 30, glyphs: 1 << 20, fonts: 256, fontBytes: 64 << 20, format: FormatOpenXPS, images: 256, imagePixels: DefaultImageOptions().MaxPixels, imageBytes: DefaultLimits().MaxPartBytes, profiles: 256, profileBytes: 64 << 20, context: context.Background()}
}

// defaultScaledSceneWork 按输出像素面积与超采样率扩展默认工作量预算，不低于基准值且受安全上界约束
// 入参: bounds 输出像素范围, samples 线性超采样倍率, base 基准工作量预算
// 返回: uint64 扩展后的工作量预算
func defaultScaledSceneWork(bounds image.Rectangle, samples int, base uint64) uint64 {
	const maxDefaultWork = uint64(1) << 38
	if bounds.Empty() || samples <= 0 {
		return base
	}
	area := uint64(bounds.Dx()) * uint64(bounds.Dy())
	subScale := uint64(samples) * uint64(samples) * 16
	hi, scaled := bits.Mul64(area, subScale)
	if hi != 0 || scaled > maxDefaultWork {
		scaled = maxDefaultWork
	}
	if scaled > base {
		return scaled
	}
	return base
}

// renderPageCoversBounds 判断页面矩形经轴对齐有效变换后是否完全覆盖输出像素范围
// 入参: width 页面宽度, height 页面高度, transform 页面到设备的变换, bounds 输出像素范围
// 返回: bool 页面矩形是否完全覆盖输出范围
func renderPageCoversBounds(width, height float64, transform Matrix, bounds image.Rectangle) bool {
	if bounds.Empty() {
		return true
	}
	if !finite2(width, height) || width <= 0 || height <= 0 || !geometryFillMatrixFinite(transform) || geometryMatrixSingular(transform) {
		return false
	}
	if !(transform.B == 0 && transform.C == 0 || transform.A == 0 && transform.D == 0) {
		return false
	}
	p0, err0 := geometryFillPoint(transform, Point{})
	p1, err1 := geometryFillPoint(transform, Point{width, height})
	if err0 != nil || err1 != nil {
		return false
	}
	minX, maxX := min(p0.X, p1.X), max(p0.X, p1.X)
	minY, maxY := min(p0.Y, p1.Y), max(p0.Y, p1.Y)
	return minX <= float64(bounds.Min.X) && minY <= float64(bounds.Min.Y) && maxX >= float64(bounds.Max.X) && maxY >= float64(bounds.Max.Y)
}

// renderSubClipBound 求与光栅化像素中心归属规则一致的半开子像素边界整数索引
// 入参: v 子像素空间有限边界坐标
// 返回: int 满足idx+0.5>=v的最小整数索引
func renderSubClipBound(v float64) int {
	idx := int(math.Ceil(v - 0.5))
	for float64(idx-1)+0.5 >= v {
		idx--
	}
	for float64(idx)+0.5 < v {
		idx++
	}
	return idx
}

// renderSubClipInterval 将子像素实数区间裁剪至目标范围并换算为精确整数半开子像素区间
// 入参: lo 实数下界, hi 实数上界, minBound 目标范围下界, maxBound 目标范围上界
// 返回: int 整数下界, int 整数上界
func renderSubClipInterval(lo, hi float64, minBound, maxBound int) (int, int) {
	if hi <= float64(minBound)-0.5 || lo >= float64(maxBound)+0.5 {
		return minBound, minBound
	}
	start := minBound
	if lo > float64(minBound)-0.5 {
		start = max(minBound, renderSubClipBound(lo))
	}
	end := maxBound
	if hi < float64(maxBound)+0.5 {
		end = min(maxBound, renderSubClipBound(hi))
	}
	if end < start {
		return start, start
	}
	return start, end
}

// renderAxisAlignedPageClip 计算纯轴对齐变换页面矩形对应的精确子像素半开裁剪范围
// 入参: width 页面宽度, height 页面高度, transform 页面到设备的变换, bounds 输出像素范围, samples 线性采样倍率
// 返回: image.Rectangle 子像素半开裁剪范围, bool 变换是否为纯轴对齐且可无隔离裁剪
func renderAxisAlignedPageClip(width, height float64, transform Matrix, bounds image.Rectangle, samples int) (image.Rectangle, bool) {
	if !finite2(width, height) || width <= 0 || height <= 0 || !geometryFillMatrixFinite(transform) || geometryMatrixSingular(transform) || samples < 1 {
		return image.Rectangle{}, false
	}
	if !(transform.B == 0 && transform.C == 0 || transform.A == 0 && transform.D == 0) {
		return image.Rectangle{}, false
	}
	p0, err0 := geometryFillPoint(transform, Point{})
	p1, err1 := geometryFillPoint(transform, Point{width, height})
	if err0 != nil || err1 != nil {
		return image.Rectangle{}, false
	}
	scale := float64(samples)
	sx0, sx1 := min(p0.X, p1.X)*scale, max(p0.X, p1.X)*scale
	sy0, sy1 := min(p0.Y, p1.Y)*scale, max(p0.Y, p1.Y)*scale
	if !finite4(sx0, sx1, sy0, sy1) {
		return image.Rectangle{}, false
	}
	x0, x1 := renderSubClipInterval(sx0, sx1, bounds.Min.X*samples, bounds.Max.X*samples)
	y0, y1 := renderSubClipInterval(sy0, sy1, bounds.Min.Y*samples, bounds.Max.Y*samples)
	return image.Rect(x0, y0, x1, y1), true
}

// renderFloorDiv 计算向下取整的整数商，确保负子像素坐标映射至正确的粗像素索引
// 入参: a 被除数, b 正除数
// 返回: int 向下取整商
func renderFloorDiv(a, b int) int {
	q := a / b
	if a < 0 && a%b != 0 {
		q--
	}
	return q
}

// renderCeilDiv 计算向上取整的整数商，确保非对齐子像素上界覆盖完整粗像素
// 入参: a 被除数, b 正除数
// 返回: int 向上取整商
func renderCeilDiv(a, b int) int {
	q := a / b
	if a > 0 && a%b != 0 {
		q++
	}
	return q
}

// renderBoxGeometry 创建用于页面及介质裁剪的矩形路径，不修改调用方区域
// 入参: box 有限非负区域
// 返回: *Geometry 独立裁剪几何
func renderBoxGeometry(box Rect) *Geometry {
	return &Geometry{FillRule: GeometryNonZero, Figures: []GeometryFigure{{StartPoint: Point{box.X, box.Y}, IsFilled: true, IsClosed: true, Segments: []GeometrySegment{
		{Kind: GeometryLine, Point: Point{box.X + box.Width, box.Y}},
		{Kind: GeometryLine, Point: Point{box.X + box.Width, box.Y + box.Height}},
		{Kind: GeometryLine, Point: Point{box.X, box.Y + box.Height}},
	}}}}
}

// printColorPreviewMaxBytes 在防止64位乘法溢出的前提下计算打印色彩预览设备缓冲的字节上限
// 入参: pixels 场景允许的最大像素数
// 返回: int64 不小于64MiB且不溢出的最大字节数
func printColorPreviewMaxBytes(pixels int) int64 {
	const minBytes int64 = 64 << 20
	if pixels <= 0 {
		return minBytes
	}
	if uint64(pixels) > uint64(math.MaxInt64/8) {
		return math.MaxInt64
	}
	return max(minBytes, int64(pixels)*8)
}

// attachPrintColorPlanPreview 为NRGBA隔离渲染配置基于标准sRGB目标的打印色彩管理执行环境
// 入参: ctx 取消Context, settings 待配置的内部场景参数, config 渲染配置, root 承载颜色计划的根画布, plan 打印色彩管理计划
// 返回: error 目标初始化或参数错误
func attachPrintColorPlanPreview(ctx context.Context, settings *sceneRenderOptions, config RenderOptions, root *Canvas, plan *PrintColorPlan) error {
	deviceConfig := config
	deviceConfig.ColorSpace = ColorScRGB
	maxBytes := printColorPreviewMaxBytes(settings.pixels)
	devState, err := newDeviceRenderStateMode(ctx, &DeviceColorTarget{Profile: renderStandardSRGBProfile, MaxBytes: maxBytes}, deviceConfig, true)
	if err != nil {
		return err
	}
	printOpts := &PrintColorOptions{
		Profile:  renderStandardSRGBProfile,
		Override: true,
	}
	if plan.Management == PrintColorManagementNone {
		printOpts.Conditions = "srgb-preview"
		printOpts.Colorants = []string{"R", "G", "B"}
		printOpts.NativeProfiles = [][]byte{renderStandardSRGBProfile}
	}
	settings.device = devState
	settings.printPlan = map[*Canvas]*PrintColorPlan{root: clonePrintColorPlan(plan)}
	settings.printOptions = printOpts
	return nil
}

// runPreparedTiles 按像素预算与工作Goroutine数调度已准备节点树的单线程或并发图块光栅化
// 入参: r 场景渲染器, nodes 已准备场景节点树, bounds 目标设备整数像素范围, pixelScale 单像素工作缓冲放大系数, acquire 申请单图块表面回调, release 释放单图块表面回调, render 执行单图块渲染回调
// 返回: error 表面申请、预算、渲染或取消错误
func runPreparedTiles[S any](r *sceneRenderer, nodes []*sceneNode, bounds image.Rectangle, pixelScale uint64, acquire func(image.Rectangle) (S, error), release func(S), render func(S, image.Rectangle, *sceneWorkerState) error) error {
	samples := r.options.samples
	tileEdge := sceneTileSize
	if samples >= 8 && bounds.Dx()*bounds.Dy() >= 4096 {
		tileEdge = 16
	}
	cols := (bounds.Dx() + tileEdge - 1) / tileEdge
	rows := (bounds.Dy() + tileEdge - 1) / tileEdge
	tileCount := cols * rows
	tileW := min(tileEdge, bounds.Dx()) * samples
	tileH := min(tileEdge, bounds.Dy()) * samples
	first := image.Rect(bounds.Min.X*samples, bounds.Min.Y*samples, bounds.Min.X*samples+tileW, bounds.Min.Y*samples+tileH)
	workers := resolveXPSWorkers(r.options.workers, tileCount)
	if r.options.workers == 0 && (tileCount < 4 || bounds.Dx()*bounds.Dy() < 4096) {
		workers = 1
	}
	if workers > 1 {
		available := uint64(max(0, r.options.pixels-r.live))
		perWorker := uint64(tileW) * uint64(tileH) * pixelScale * uint64(1+sceneMaxIsolatedDepthMode(nodes, pixelScale > 1))
		if r.hasFiltered {
			if available <= perWorker*2 {
				workers = 1
			} else {
				workers = budgetXPSWorkers(workers, available/2, perWorker)
			}
		} else {
			workers = budgetXPSWorkers(workers, available, perWorker)
		}
	}
	if workers <= 1 {
		surface, err := acquire(first)
		if err != nil {
			return err
		}
		defer release(surface)
		worker := acquireSceneWorker()
		defer releaseSceneWorker(worker)
		for y := bounds.Min.Y; y < bounds.Max.Y; y += tileEdge {
			for x := bounds.Min.X; x < bounds.Max.X; x += tileEdge {
				tile := image.Rect(x, y, min(x+tileEdge, bounds.Max.X), min(y+tileEdge, bounds.Max.Y))
				if err := render(surface, tile, worker); err != nil {
					return err
				}
			}
		}
		return nil
	}
	surfaces := make([]S, workers)
	states := make([]*sceneWorkerState, workers)
	acquired := 0
	defer func() {
		for i := range acquired {
			releaseSceneWorker(states[i])
			release(surfaces[i])
		}
	}()
	for i := range workers {
		surface, err := acquire(first)
		if err != nil {
			return err
		}
		surfaces[i] = surface
		states[i] = acquireSceneWorker()
		acquired++
	}
	r.concurrent = true
	r.workAtomic.Store(r.work)
	r.exactAtomic.Store(int64(r.exact))
	r.exactAtomicMode = true
	r.workerCount = uint64(workers)
	r.workAtomicMode = true
	defer func() {
		var returned uint64
		for i := range acquired {
			returned += states[i].workLocal + states[i].imageCache.workLocal
			states[i].workLocal = 0
			states[i].imageCache.workLocal = 0
		}
		r.work = r.workAtomic.Load() + returned
		r.exact = int(max(0, r.exactAtomic.Load()))
		r.exactAtomicMode = false
		r.workAtomicMode = false
		r.concurrent = false
	}()
	return runXPSWorkerSlots(r.options.context, workers, tileCount, func(runCtx context.Context, slot, task int) error {
		if err := runCtx.Err(); err != nil {
			r.cancelled.Store(true)
			return err
		}
		tx := task % cols
		ty := task / cols
		x := bounds.Min.X + tx*tileEdge
		y := bounds.Min.Y + ty*tileEdge
		tile := image.Rect(x, y, min(x+tileEdge, bounds.Max.X), min(y+tileEdge, bounds.Max.Y))
		states[slot].imageCache.jxr.ctx = runCtx
		err := render(surfaces[slot], tile, states[slot])
		states[slot].imageCache.jxr.ctx = nil
		if err != nil {
			r.cancelled.Store(true)
			return err
		}
		if states[slot].workLocal > 0 && r.workAtomic.Load() < 65536 {
			r.workAtomic.Add(states[slot].workLocal)
			states[slot].workLocal = 0
		}
		return nil
	})
}

// deviceImageToNRGBA 将三通道十六位sRGB设备图像精确量化转换为八位非预乘NRGBA图像
// 入参: dev 三通道十六位sRGB设备图像
// 返回: *image.NRGBA 八位非预乘sRGB图像
func deviceImageToNRGBA(dev *DeviceImage) *image.NRGBA {
	if dev == nil || dev.Rect.Empty() {
		return image.NewNRGBA(image.Rectangle{})
	}
	w, h := dev.Rect.Dx(), dev.Rect.Dy()
	out := image.NewNRGBA(image.Rect(0, 0, w, h))
	for y := range h {
		srcRow := dev.Pix[y*dev.Stride : y*dev.Stride+w*4]
		dstRow := out.Pix[y*out.Stride : y*out.Stride+w*4]
		for x := range w {
			off := x * 4
			dstRow[off] = uint8((uint32(srcRow[off])*255 + 32767) / 65535)
			dstRow[off+1] = uint8((uint32(srcRow[off+1])*255 + 32767) / 65535)
			dstRow[off+2] = uint8((uint32(srcRow[off+2])*255 + 32767) / 65535)
			dstRow[off+3] = uint8((uint32(srcRow[off+3])*255 + 32767) / 65535)
		}
	}
	return out
}

// buildRenderStandardSRGBICCProfile 构造符合ICC.1 v4.2规范且与IEC 61966-2-1一致的标准D50适配sRGB矩阵-TRC ICC配置文件
// 返回: []byte 完整只读sRGB ICC配置字节
func buildRenderStandardSRGBICCProfile() []byte {
	encodeXYZ := func(x, y, z float64) []byte {
		buf := make([]byte, 20)
		copy(buf[0:4], "XYZ ")
		binary.BigEndian.PutUint32(buf[8:12], uint32(int32(math.Round(x*65536))))
		binary.BigEndian.PutUint32(buf[12:16], uint32(int32(math.Round(y*65536))))
		binary.BigEndian.PutUint32(buf[16:20], uint32(int32(math.Round(z*65536))))
		return buf
	}
	encodeMLUC := func(text string) []byte {
		buf := make([]byte, 28+len(text)*2)
		copy(buf[0:4], "mluc")
		binary.BigEndian.PutUint32(buf[8:12], 1)
		binary.BigEndian.PutUint32(buf[12:16], 12)
		copy(buf[16:20], "enUS")
		binary.BigEndian.PutUint32(buf[20:24], uint32(len(text)*2))
		binary.BigEndian.PutUint32(buf[24:28], 28)
		for i := range len(text) {
			binary.BigEndian.PutUint16(buf[28+i*2:], uint16(text[i]))
		}
		return buf
	}
	d65 := [3]float64{0.3127 / 0.3290, 1, (1 - 0.3127 - 0.3290) / 0.3290}
	coneSrc, coneDst := iccMatrixColor(cicpBradford, d65), iccMatrixColor(cicpBradford, iccPCSWhite)
	adapt := cicpBradford
	for row := range 3 {
		scale := coneDst[row] / coneSrc[row]
		for col := range 3 {
			adapt[row*3+col] *= scale
		}
	}
	chadMatrix := cicpMulMatrix3(cicpBradfordInverse, adapt)
	chad := make([]byte, 44)
	copy(chad[0:4], "sf32")
	for i, v := range chadMatrix {
		binary.BigEndian.PutUint32(chad[8+i*4:], uint32(int32(math.Round(v*65536))))
	}
	trc := make([]byte, 32)
	copy(trc[0:4], "para")
	binary.BigEndian.PutUint16(trc[8:10], 3)
	for i, v := range [5]float64{2.4, 1.0 / 1.055, 0.055 / 1.055, 1.0 / 12.92, 0.04045} {
		binary.BigEndian.PutUint32(trc[12+i*4:], uint32(int32(math.Round(v*65536))))
	}
	m := iccPCSFromLinearRGB
	entries := []struct {
		name string
		data []byte
	}{
		{"bTRC", trc},
		{"bXYZ", encodeXYZ(m[2], m[5], m[8])},
		{"chad", chad},
		{"cprt", encodeMLUC("Public Domain")},
		{"desc", encodeMLUC("sRGB IEC61966-2.1")},
		{"gTRC", trc},
		{"gXYZ", encodeXYZ(m[1], m[4], m[7])},
		{"rTRC", trc},
		{"rXYZ", encodeXYZ(m[0], m[3], m[6])},
		{"wtpt", encodeXYZ(iccPCSWhite[0], iccPCSWhite[1], iccPCSWhite[2])},
	}
	data := make([]byte, 132+12*len(entries))
	data[8] = 4
	data[9] = 0x20
	copy(data[12:16], "mntr")
	copy(data[16:20], "RGB ")
	copy(data[20:24], "XYZ ")
	binary.BigEndian.PutUint16(data[24:26], 2026)
	binary.BigEndian.PutUint16(data[26:28], 1)
	binary.BigEndian.PutUint16(data[28:30], 1)
	copy(data[36:40], "acsp")
	binary.BigEndian.PutUint32(data[64:68], 1)
	binary.BigEndian.PutUint32(data[68:72], uint32(int32(math.Round(iccPCSWhite[0]*65536))))
	binary.BigEndian.PutUint32(data[72:76], uint32(int32(math.Round(iccPCSWhite[1]*65536))))
	binary.BigEndian.PutUint32(data[76:80], uint32(int32(math.Round(iccPCSWhite[2]*65536))))
	binary.BigEndian.PutUint32(data[128:132], uint32(len(entries)))
	shared := make(map[string]uint32)
	for i, entry := range entries {
		key := string(entry.data)
		offset, ok := shared[key]
		if !ok {
			for len(data)%4 != 0 {
				data = append(data, 0)
			}
			offset = uint32(len(data))
			data = append(data, entry.data...)
			shared[key] = offset
		}
		dir := data[132+i*12:]
		copy(dir[0:4], entry.name)
		binary.BigEndian.PutUint32(dir[4:8], offset)
		binary.BigEndian.PutUint32(dir[8:12], uint32(len(entry.data)))
	}
	for len(data)%4 != 0 {
		data = append(data, 0)
	}
	binary.BigEndian.PutUint32(data[0:4], uint32(len(data)))
	return data
}

// isolateElementNode 浅拷贝单个顶层元素并用WalkState接管其变换、透明度与蒙版，同时补齐相对资源解析所需的基准部件
// 入参: element 单个绘制元素, basePart 规范化基准部件URI, state 顶层图形状态
// 返回: Element 独立顶层元素副本, error 空元素、未知元素或字体URI错误
func isolateElementNode(element Element, basePart string, state WalkState) (Element, error) {
	matrix := state.Matrix
	mask := cloneBrushWithPart(state.OpacityMask, basePart)
	applyProps := func(props *ElementProperties) {
		if props.Part == "" {
			props.Part = basePart
		}
		props.RenderTransform = &matrix
		props.Clip = nil
		props.Opacity = state.Opacity
		props.OpacityMask = mask
	}
	switch node := element.(type) {
	case *Canvas:
		if node == nil {
			return nil, fmt.Errorf("%w: nil canvas element", ErrInvalid)
		}
		copied := *node
		applyProps(&copied.ElementProperties)
		if copied.EdgeMode == "" && state.EdgeMode == EdgeModeAliased {
			copied.EdgeMode = EdgeModeAliased
		}
		return &copied, nil
	case *Path:
		if node == nil {
			return nil, fmt.Errorf("%w: nil path element", ErrInvalid)
		}
		copied := *node
		applyProps(&copied.ElementProperties)
		copied.Fill = cloneBrushWithPart(copied.Fill, copied.Part)
		copied.Stroke = cloneBrushWithPart(copied.Stroke, copied.Part)
		if copied.Stroke != nil {
			normalizePathStrokeDefaults(&copied)
		}
		return &copied, nil
	case *Glyphs:
		if node == nil {
			return nil, fmt.Errorf("%w: nil glyphs element", ErrInvalid)
		}
		copied := *node
		applyProps(&copied.ElementProperties)
		copied.Fill = cloneBrushWithPart(copied.Fill, copied.Part)
		if copied.FontPart == "" && copied.FontURI != "" {
			uri, index, hasIndex, err := ParseFontURI(strings.Trim(copied.FontURI, " \t\r\n"))
			if err != nil {
				return nil, err
			}
			resolveBase := copied.Part
			if resolveBase == "" {
				resolveBase = "/"
			}
			fontPart, err := resolvePart(resolveBase, uri)
			if err != nil {
				return nil, err
			}
			copied.FontPart = fontPart
			if hasIndex {
				copied.CollectionIndex = index
				copied.HasCollectionIndex = true
			}
		}
		return &copied, nil
	default:
		return nil, fmt.Errorf("%w: nil or unknown scene element", ErrInvalid)
	}
}

// cloneBrushWithPart 在画刷缺失基准部件时浅拷贝并补齐Part，不修改调用方原始画刷
// 入参: brush 源画刷, basePart 基准部件URI
// 返回: *Brush 原画刷或补齐基准部件的浅副本
func cloneBrushWithPart(brush *Brush, basePart string) *Brush {
	if brush == nil || brush.Part != "" || basePart == "" {
		return brush
	}
	copied := *brush
	copied.Part = basePart
	return &copied
}

// renderBoundsToPageRect 将设备像素矩形精确换算回页面或纸面坐标系包围盒
// 入参: bounds 非空设备整数像素范围, options 渲染配置, devTransform 页面到设备有效变换
// 返回: Rect 页面或纸面坐标系中的轴对齐矩形, error 逆变换或坐标溢出错误
func renderBoundsToPageRect(bounds image.Rectangle, options RenderOptions, devTransform Matrix) (Rect, error) {
	if options.Transform == nil {
		dpi := options.DPI
		if dpi == 0 {
			dpi = 96
		}
		scale := dpi / 96
		rect := Rect{
			X:      float64(bounds.Min.X) / scale,
			Y:      float64(bounds.Min.Y) / scale,
			Width:  float64(bounds.Dx()) / scale,
			Height: float64(bounds.Dy()) / scale,
		}
		if !finite6(rect.X, rect.Y, rect.Width, rect.Height, rect.X+rect.Width, rect.Y+rect.Height) {
			return Rect{}, fmt.Errorf("%w: element page bounds overflow", ErrLimit)
		}
		return rect, nil
	}
	inverse, err := devTransform.Inverse()
	if err != nil {
		return Rect{}, err
	}
	corners := [4]Point{
		{X: float64(bounds.Min.X), Y: float64(bounds.Min.Y)},
		{X: float64(bounds.Max.X), Y: float64(bounds.Min.Y)},
		{X: float64(bounds.Min.X), Y: float64(bounds.Max.Y)},
		{X: float64(bounds.Max.X), Y: float64(bounds.Max.Y)},
	}
	first, err := geometryFillPoint(inverse, corners[0])
	if err != nil {
		return Rect{}, err
	}
	minX, minY, maxX, maxY := first.X, first.Y, first.X, first.Y
	for _, corner := range corners[1:] {
		pt, err := geometryFillPoint(inverse, corner)
		if err != nil {
			return Rect{}, err
		}
		minX, minY = min(minX, pt.X), min(minY, pt.Y)
		maxX, maxY = max(maxX, pt.X), max(maxY, pt.Y)
	}
	width, height := maxX-minX, maxY-minY
	if !finite2(width, height) {
		return Rect{}, fmt.Errorf("%w: element page bounds overflow", ErrLimit)
	}
	return Rect{X: minX, Y: minY, Width: width, Height: height}, nil
}

// sceneMaxIsolatedDepthMode 计算场景树同时活跃的最大隔离表面嵌套深度，支持按路径选择是否将纯裁剪计入隔离
// 入参: nodes 已准备场景节点列表, includeClip 是否将纯裁剪节点计入隔离深度
// 返回: int 最大隔离深度
func sceneMaxIsolatedDepthMode(nodes []*sceneNode, includeClip bool) int {
	maximum := 0
	for _, node := range nodes {
		if node == nil || node.opacity == 0 {
			continue
		}
		depth := sceneMaxIsolatedDepthMode(node.children, includeClip)
		if node.opacity != 1 || node.mask != nil || node.negative || includeClip && node.clip != nil {
			depth++
		}
		if depth > maximum {
			maximum = depth
		}
	}
	return maximum
}

// renderScene 在统一子像素空间合成并降采样绘制已解析元素，失败时不返回部分图像
// 入参: elements 声明顺序的元素, transform 页面到设备的变换, bounds 输出范围, options 采样及资源参数
// 返回: *image.NRGBA 非预乘sRGB图像，设备模式写入私有目标并返回nil, error 结构、能力或资源错误
func renderScene(elements []Element, transform Matrix, bounds image.Rectangle, options sceneRenderOptions) (*image.NRGBA, error) {
	pixels, err := validateSceneOutput(bounds, transform, options)
	if err != nil {
		return nil, err
	}
	r := sceneRenderer{options: options, active: make(map[Element]bool), elements: options.elements, edges: options.edges, work: options.work, live: pixels, glyphs: options.glyphs, exact: rasterMaxExact}
	defer r.cleanup()
	if len(options.printPlan) != 0 {
		return r.renderPrintColorScene(elements, transform, bounds)
	}
	nodes, err := r.prepare(elements, transform, false, 0)
	if err != nil {
		return nil, err
	}
	return r.renderPrepared(nodes, bounds)
}

// validateSceneOutput 在加载或组合场景前检查输出参数、坐标和像素容量
// 入参: bounds 输出范围, transform 场景变换, options 绘制参数
// 返回: int 输出像素数, error 参数、能力或容量错误
func validateSceneOutput(bounds image.Rectangle, transform Matrix, options sceneRenderOptions) (int, error) {
	if options.outputColor > PrintColorMonochrome {
		return 0, fmt.Errorf("%w: print output color mode", ErrInvalid)
	}
	if options.workers < 0 || !finite1(options.hdrPeakNits) || options.hdrPeakNits < 0 || options.samples != 1 && options.samples != 2 && options.samples != 4 && options.samples != 8 || !finite1(options.tolerance) || options.tolerance <= 0 || options.pixels < 0 || options.elements < 0 || options.edges < 0 || options.glyphs < 0 || options.fonts < 0 || options.fontBytes < 0 || options.images < 0 || options.imageBytes < 0 || options.profiles < 0 || options.profileBytes < 0 || !geometryFillMatrixFinite(transform) {
		return 0, fmt.Errorf("%w: scene render options", ErrInvalid)
	}
	if options.edges > int(^uint(0)>>1)/4 {
		return 0, fmt.Errorf("%w: scene max edges", ErrLimit)
	}
	if options.space != renderSRGB && options.space != renderScRGB {
		return 0, fmt.Errorf("%w: scene color space", ErrUnsupported)
	}
	if err := options.background.validate(); err != nil {
		return 0, err
	}
	if bounds.Min.X > bounds.Max.X || bounds.Min.Y > bounds.Max.Y {
		return 0, fmt.Errorf("%w: scene bounds", ErrInvalid)
	}
	limit := (1 << 30) / options.samples
	width, height := int64(bounds.Max.X)-int64(bounds.Min.X), int64(bounds.Max.Y)-int64(bounds.Min.Y)
	if bounds.Min.X < -limit || bounds.Min.Y < -limit || bounds.Max.X > limit || bounds.Max.Y > limit || width > rasterMaxDimension || height > rasterMaxDimension {
		return 0, fmt.Errorf("%w: scene dimensions", ErrLimit)
	}
	pixels := uint64(width) * uint64(height)
	if pixels > uint64(options.pixels) || pixels > uint64(^uint(0)>>1)/4 {
		return 0, fmt.Errorf("%w: scene output pixels", ErrLimit)
	}
	if options.device != nil {
		if err := options.device.validateBounds(bounds); err != nil {
			return 0, err
		}
	}
	return int(pixels), nil
}

// contextHasCancel 判断Context是否具备取消或自定义Err检查能力，排除标准空Background与TODO
// 入参: ctx 待判断Context
// 返回: bool 是否需要执行Err取消检查
func contextHasCancel(ctx context.Context) bool {
	return ctx != nil && ctx != context.Background() && ctx != context.TODO()
}

// sceneRegionEdgeCost 统计区域内落入当前图块纵范围的非水平边数，用于按实际扫描规模计费
// 入参: region 采样空间区域, minY 图块纵范围下界, maxY 图块纵范围上界
// 返回: uint64 落入当前图块纵范围的边数
func sceneRegionEdgeCost(region rasterRegion, minY, maxY float64) uint64 {
	var count uint64
	for _, edge := range region.edges {
		lo, hi := edge.start.Y, edge.end.Y
		if lo == hi {
			continue
		}
		if lo > hi {
			lo, hi = hi, lo
		}
		if lo < maxY && hi > minY {
			count++
		}
	}
	return count
}

// sceneRegionEdgeCostAndSpan 单次内联二分同时统计落入图块纵范围的边数并返回可复用的Y索引切片边界
// 入参: region 采样空间区域, idx 可选Y轴区间索引, minY 图块纵范围下界, maxY 图块纵范围上界
// 返回: uint64 落入图块纵范围的边数, rasterRegionYSpan 可复用的索引切片边界
func sceneRegionEdgeCostAndSpan(region rasterRegion, idx *rasterRegionYIndex, minY, maxY float64) (uint64, rasterRegionYSpan) {
	if idx == nil {
		return sceneRegionEdgeCost(region, minY, maxY), rasterRegionYSpan{}
	}
	start, end := rasterRegionIndexBounds(idx, minY, maxY)
	span := rasterRegionYSpan{start: start, end: end, valid: true}
	if start >= end {
		return 0, span
	}
	edges := idx.edges
	var count uint64
	for i := start; i < end; i++ {
		if edges[i].b.Y > minY {
			count++
		}
	}
	return count, span
}

// extractAxisAlignedRect 识别区域是否等价于单个闭合轴对齐矩形，供准备阶段预计算并复用
// 入参: region 已准备的采样空间区域
// 返回: sceneAxisRect 解析矩形元数据，valid为false表示非轴对齐矩形
func extractAxisAlignedRect(region rasterRegion) sceneAxisRect {
	if region.rule != GeometryEvenOdd && region.rule != GeometryNonZero {
		return sceneAxisRect{}
	}
	var vEdges [2]geometryEdge
	count := 0
	for _, edge := range region.edges {
		if !finite4(edge.start.X, edge.start.Y, edge.end.X, edge.end.Y) {
			return sceneAxisRect{}
		}
		if edge.start.Y == edge.end.Y {
			continue
		}
		if edge.start.X != edge.end.X || count >= 2 {
			return sceneAxisRect{}
		}
		vEdges[count] = edge
		count++
	}
	if count == 0 {
		return sceneAxisRect{valid: true, empty: true}
	}
	if count != 2 {
		return sceneAxisRect{}
	}
	e0, e1 := vEdges[0], vEdges[1]
	if (e0.start.Y < e0.end.Y) == (e1.start.Y < e1.end.Y) {
		return sceneAxisRect{}
	}
	y0Lo, y0Hi := min(e0.start.Y, e0.end.Y), max(e0.start.Y, e0.end.Y)
	y1Lo, y1Hi := min(e1.start.Y, e1.end.Y), max(e1.start.Y, e1.end.Y)
	if y0Lo != y1Lo || y0Hi != y1Hi {
		return sceneAxisRect{}
	}
	xLo, xHi := min(e0.start.X, e1.start.X), max(e0.start.X, e1.start.X)
	if xLo >= xHi {
		return sceneAxisRect{valid: true, empty: true}
	}
	return sceneAxisRect{xLo: xLo, xHi: xHi, yLo: y0Lo, yHi: y0Hi, valid: true}
}

// axisAlignedRectSubClip 将已识别的轴对齐矩形解析换算并与subClip求交得到精确子像素半开范围
// 入参: rect 已识别的轴对齐矩形, aliased 区域是否采用粗像素空间, samples 线性采样倍率, subClip 当前有效子像素半开裁剪范围
// 返回: image.Rectangle 精确子像素半开覆盖范围
func axisAlignedRectSubClip(rect sceneAxisRect, aliased bool, samples int, subClip image.Rectangle) image.Rectangle {
	if rect.empty || subClip.Empty() {
		return image.Rectangle{}
	}
	if !aliased || samples == 1 {
		x0, x1 := renderSubClipInterval(rect.xLo, rect.xHi, subClip.Min.X, subClip.Max.X)
		y0, y1 := renderSubClipInterval(rect.yLo, rect.yHi, subClip.Min.Y, subClip.Max.Y)
		return image.Rect(x0, y0, x1, y1)
	}
	cx0, cx1 := renderSubClipInterval(rect.xLo, rect.xHi, renderFloorDiv(subClip.Min.X, samples), renderCeilDiv(subClip.Max.X, samples))
	cy0, cy1 := renderSubClipInterval(rect.yLo, rect.yHi, renderFloorDiv(subClip.Min.Y, samples), renderCeilDiv(subClip.Max.Y, samples))
	return image.Rect(cx0*samples, cy0*samples, cx1*samples, cy1*samples).Intersect(subClip)
}

// sceneIntersectAlphaMask 将目标二值覆盖掩模与父级裁剪掩模就地求交，交集范围外全部清零
// 入参: dst 待裁剪的目标二值掩模, clip 父级二值裁剪掩模
func sceneIntersectAlphaMask(dst, clip *image.Alpha) {
	if dst == nil || clip == nil || dst.Rect.Empty() {
		return
	}
	inter := dst.Rect.Intersect(clip.Rect)
	if inter.Empty() {
		clear(dst.Pix)
		return
	}
	width := dst.Rect.Dx()
	for y := dst.Rect.Min.Y; y < dst.Rect.Max.Y; y++ {
		dstRow := dst.Pix[(y-dst.Rect.Min.Y)*dst.Stride : (y-dst.Rect.Min.Y)*dst.Stride+width]
		if y < inter.Min.Y || y >= inter.Max.Y {
			clear(dstRow)
			continue
		}
		left := inter.Min.X - dst.Rect.Min.X
		right := inter.Max.X - dst.Rect.Min.X
		if left > 0 {
			clear(dstRow[:left])
		}
		if right < width {
			clear(dstRow[right:])
		}
		cOff := (y-clip.Rect.Min.Y)*clip.Stride + (inter.Min.X - clip.Rect.Min.X)
		clipRow := clip.Pix[cOff : cOff+inter.Dx()]
		for col, m := range clipRow {
			dstRow[left+col] &= m
		}
	}
}

// RenderElement 仅隔离光栅化单个元素到透明背景的最小外包整数像素画布，不混入页面其他背景元素
// state指定顶层元素在页面或纸面坐标系下的完整图形状态（Matrix、Clip、Opacity、OpacityMask、EdgeMode、Negative、PrintColor与PrintColorPlan）
// 顶层element自身的RenderTransform、Clip、Opacity与OpacityMask由state接管而不重复叠加，子元素局部属性正常生效
// 入参: ctx 取消Context，nil采用Background, part 相对资源解析基准部件URI，空值回退state.PagePart, element 单个Canvas/Path/Glyphs元素, state 有效图形状态, options 绘制参数，nil采用96DPI透明默认配置
// 返回: *image.NRGBA 原点归零的透明背景隔离图像, Rect 图像在页面或纸面坐标系中的精确包围盒, error 参数、资源、预算或取消错误
func (r *Reader) RenderElement(ctx context.Context, part string, element Element, state WalkState, options *RenderOptions) (*image.NRGBA, Rect, error) {
	mapped, err := r.renderElementMapped(ctx, part, element, state, options)
	if err != nil {
		return nil, Rect{}, err
	}
	return mapped.Image, mapped.PageRect, nil
}

// RenderElementMapped 隔离光栅化单个元素到透明背景画布，并同步返回像素坐标到页面96DPI坐标的精确仿射矩阵
// 支持透传state中的PrintColor、PrintColorPlan、Negative以及每层祖先Clip独立的锯齿边缘模式
// 入参: ctx 取消Context，nil采用Background, elem 单个Canvas/Path/Glyphs元素, state 有效图形与打印色彩状态, options 绘制参数，nil采用96DPI透明默认配置
// 返回: *RenderedElement 含图像、页面包围盒、PixelToPage矩阵与设备像素范围的结果, error 参数、资源、预算或取消错误
func (r *Reader) RenderElementMapped(ctx context.Context, elem Element, state WalkState, options *RenderOptions) (*RenderedElement, error) {
	return r.renderElementMapped(ctx, "", elem, state, options)
}

// ColorProfile 以包根为基准解析URI并读取ICC颜色配置部件原始字节
// 入参: ctx 取消Context，nil采用Background, uri 包根或相对包根ICC配置URI
// 返回: []byte 独立ICC配置字节, error URI、类型、不存在、预算、取消或关闭错误
func (r *Reader) ColorProfile(ctx context.Context, uri string) ([]byte, error) {
	return r.ColorProfileFrom(ctx, "/", uri)
}

// ColorProfileFrom 以指定基准部件解析URI并读取ICC颜色配置部件原始字节
// 入参: ctx 取消Context，nil沿用Background, basePart 基准部件URI，空值回退为包根, profileURI 相对或包根ICC配置URI
// 返回: []byte 独立ICC配置字节, error URI、类型、不存在、预算、取消或关闭错误
func (r *Reader) ColorProfileFrom(ctx context.Context, basePart, profileURI string) ([]byte, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if basePart == "" {
		basePart = "/"
	}
	part, err := resolvePart(basePart, profileURI)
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
	data, err := r.pkg.readPartContext(ctx, part)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	return data, nil
}

// ResolveGradientStops 以指定基准部件规范化解算渐变停靠点与椭圆分解几何
// 入参: ctx 取消Context，nil采用Background, brush 线性或径向渐变画刷, basePart 相对资源解析基准部件URI, state 当前图形状态, options 可选解算参数
// 返回: *ResolvedGradient 规范化渐变模型, error 参数、色彩、几何、数值、关闭或取消错误
func (r *Reader) ResolveGradientStops(ctx context.Context, brush *Brush, basePart string, state WalkState, options *GradientResolveOptions) (*ResolvedGradient, error) {
	if err := r.readLock(); err != nil {
		return nil, err
	}
	r.mu.RUnlock()
	return ResolveGradientStops(ctx, r, brush, basePart, state, options)
}

// renderLoadedPage 在调用方持有读锁时绘制已经解析的页面，单次调用独占所有资源缓存
// 入参: page 已解析页面, transform 页面到设备的变换, bounds 输出范围, options 绘制参数
// 返回: *image.NRGBA 页面图像, error 资源、绘制或能力错误
func (r *Reader) renderLoadedPage(page *Page, transform Matrix, bounds image.Rectangle, options sceneRenderOptions) (*image.NRGBA, error) {
	var clip *Geometry
	if !renderPageCoversBounds(page.Width, page.Height, transform, bounds) {
		if len(options.printPlan) == 0 {
			if subClip, ok := renderAxisAlignedPageClip(page.Width, page.Height, transform, bounds, options.samples); ok {
				options.pageSubClip = &subClip
			} else {
				clip = renderBoxGeometry(Rect{Width: page.Width, Height: page.Height})
			}
		} else {
			clip = renderBoxGeometry(Rect{Width: page.Width, Height: page.Height})
		}
	}
	root := &Canvas{ElementProperties: ElementProperties{Part: page.Part, Opacity: 1, Clip: clip}, Elements: page.Elements}
	return r.renderLoadedElements([]Element{root}, transform, bounds, options)
}

// renderLoadedElements 为已加载场景建立单次绘制预算视图并接入跨页共享只读资源缓存，供普通页面及物理介质输出共用
// 入参: elements 已加载元素, transform 场景到设备的变换, bounds 输出范围, options 绘制参数
// 返回: *image.NRGBA 图像, error 资源、绘制或取消错误
func (r *Reader) renderLoadedElements(elements []Element, transform Matrix, bounds image.Rectangle, options sceneRenderOptions) (*image.NRGBA, error) {
	fonts := fontCache{pkg: r.pkg, reader: r, ctx: options.context, locked: true, data: make(map[string][]byte), faces: make(map[fontCacheKey]*fontSource), remaining: options.fontBytes, maxFaces: options.fonts}
	return r.renderLoadedElementsFonts(elements, transform, bounds, options, &fonts)
}

// renderLoadedElementsFonts 复用本次调用的字体缓存，使生成内容与正文共享字体字节及字体面预算，并在成功后回放延迟警告
// 入参: elements 已加载元素, transform 场景到设备的变换, bounds 输出范围, options 绘制参数, fonts 私有字体缓存
// 返回: *image.NRGBA 图像, error 资源、绘制或取消错误
func (r *Reader) renderLoadedElementsFonts(elements []Element, transform Matrix, bounds image.Rectangle, options sceneRenderOptions, fonts *fontCache) (*image.NRGBA, error) {
	r.attachSceneCaches(&options, fonts)
	img, err := renderScene(elements, transform, bounds, options)
	if err != nil {
		return nil, err
	}
	fonts.replayWarnings()
	return img, nil
}

// attachSceneCaches 为单次场景绘制绑定独立的预算视图并接入Reader跨页共享只读色彩与图像缓存
// 入参: options 待填充资源加载回调的绘制参数, fonts 私有字体缓存
func (r *Reader) attachSceneCaches(options *sceneRenderOptions, fonts *fontCache) {
	options.font, options.format = fonts.load, r.format
	colors := sceneColorCache{pkg: r.pkg, shared: r.colorCache, profiles: make(map[string]*iccProfile), transforms: make(map[string][4]*iccTransform), bytes: options.profileBytes, maxProfiles: options.profiles}
	if options.device != nil {
		colors.sourceIntent = options.device.sourceIntent
	}
	options.color = colors.vector
	images := sceneImageCache{pkg: r.pkg, shared: r.imageCache, images: make(map[string]*rasterImage), bytes: options.imageBytes, pixels: options.imagePixels, maxImages: options.images, colors: &colors, context: withJXRDecodeWorkers(options.context, options.workers), format: r.format}
	images.deferColor = len(options.printPlan) != 0
	options.image = images.load
	options.printProfiles = &colors
}

// renderElementMapped 统一执行单元素隔离光栅化，精确隔离祖先Clip边缘模式、接入PrintColorPlan并计算PixelToPage矩阵
// 入参: ctx 取消Context，nil采用Background, part 可选基准部件覆盖, element 目标绘制元素, state 顶层图形与色彩状态, options 绘制参数
// 返回: *RenderedElement 完整映射渲染结果, error 参数、资源、预算或取消错误
func (r *Reader) renderElementMapped(ctx context.Context, part string, element Element, state WalkState, options *RenderOptions) (*RenderedElement, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	basePart := part
	if basePart == "" {
		basePart = state.PagePart
	}
	if basePart != "" {
		var err error
		basePart, err = opcPartName(basePart)
		if err != nil {
			return nil, err
		}
	}
	if !finite1(state.Opacity) || state.Opacity < 0 || state.Opacity > 1 || !geometryFillMatrixFinite(state.Matrix) {
		return nil, fmt.Errorf("%w: render element state", ErrInvalid)
	}
	if state.EdgeMode != "" && state.EdgeMode != EdgeModeAliased {
		return nil, fmt.Errorf("%w: render element edge mode", ErrInvalid)
	}
	if err := validatePrintColor(state.PrintColor); err != nil {
		return nil, err
	}
	for _, clip := range state.Clip {
		if clip.Geometry != nil && !geometryFillMatrixFinite(clip.Matrix) {
			return nil, fmt.Errorf("%w: render element clip transform", ErrInvalid)
		}
	}
	configuration := RenderOptions{}
	if options != nil {
		configuration = *options
	}
	configuration.Background = color.Transparent
	settings, devTransform, err := configuration.settings(ctx)
	if err != nil {
		return nil, err
	}
	settings.outputColor = state.PrintColor.Mode
	if configuration.Region != nil && (configuration.Region.Min.X > configuration.Region.Max.X || configuration.Region.Min.Y > configuration.Region.Max.Y) {
		return nil, fmt.Errorf("%w: render element region", ErrInvalid)
	}
	core, err := isolateElementNode(element, basePart, state)
	if err != nil {
		return nil, err
	}
	if state.Opacity == 0 || geometryMatrixSingular(state.Matrix) {
		return &RenderedElement{Image: image.NewNRGBA(image.Rectangle{})}, nil
	}
	current := core
	if state.EdgeMode == EdgeModeAliased {
		if canvas, ok := current.(*Canvas); !ok || canvas.EdgeMode != EdgeModeAliased {
			current = &Canvas{ElementProperties: ElementProperties{Part: basePart, Opacity: 1}, EdgeMode: EdgeModeAliased, Elements: []Element{current}}
		}
	}
	if state.Negative {
		negCanvas := &Canvas{ElementProperties: ElementProperties{Part: basePart, Opacity: 1}, Elements: []Element{current}}
		settings.negative = map[*Canvas]bool{negCanvas: true}
		current = negCanvas
	}
	for i := len(state.Clip) - 1; i >= 0; i-- {
		clip := state.Clip[i]
		if clip.Geometry == nil {
			continue
		}
		if geometryMatrixSingular(clip.Matrix) {
			return &RenderedElement{Image: image.NewNRGBA(image.Rectangle{})}, nil
		}
		clipGeom := *clip.Geometry
		if clipGeom.Transform == nil {
			m := clip.Matrix
			clipGeom.Transform = &m
		} else {
			if !geometryFillMatrixFinite(*clipGeom.Transform) {
				return nil, fmt.Errorf("%w: render element clip geometry transform", ErrInvalid)
			}
			composed := strokePathCompose(clip.Matrix, *clipGeom.Transform)
			if !geometryFillMatrixFinite(composed) {
				return nil, fmt.Errorf("%w: render element clip transform overflow", ErrLimit)
			}
			clipGeom.Transform = &composed
		}
		clipCanvas := &Canvas{ElementProperties: ElementProperties{Part: basePart, Opacity: 1, Clip: &clipGeom}, Elements: []Element{current}}
		if settings.clipAliased == nil {
			settings.clipAliased = make(map[*Canvas]bool)
		}
		settings.clipAliased[clipCanvas] = clip.Aliased
		current = clipCanvas
	}
	if state.PrintColorPlan != nil {
		planCanvas := &Canvas{ElementProperties: ElementProperties{Part: basePart, Opacity: 1}, Elements: []Element{current}}
		if err := attachPrintColorPlanPreview(ctx, &settings, configuration, planCanvas, state.PrintColorPlan); err != nil {
			return nil, err
		}
		current = planCanvas
	}
	view, flush := r.bufferedWarningView()
	fonts := &fontCache{pkg: view.pkg, reader: view, ctx: settings.context, locked: true, data: make(map[string][]byte), faces: make(map[fontCacheKey]*fontSource), remaining: settings.fontBytes, maxFaces: settings.fonts}
	view.attachSceneCaches(&settings, fonts)
	sr := sceneRenderer{options: settings, active: make(map[Element]bool), elements: settings.elements, edges: settings.edges, work: settings.work, glyphs: settings.glyphs, exact: rasterMaxExact}
	defer sr.cleanup()
	if len(settings.printPlan) != 0 {
		sr.printContext = make(map[*Canvas]*printColorRuntime)
		if err := sr.preparePrintColorContext([]Element{current}); err != nil {
			return nil, err
		}
	}
	nodes, err := sr.prepare([]Element{current}, devTransform, false, 0)
	if err != nil {
		return nil, err
	}
	bounds := nodes[0].bounds
	if configuration.Region != nil {
		bounds = bounds.Intersect(*configuration.Region)
	}
	if bounds.Empty() {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		fonts.replayWarnings()
		flush()
		return &RenderedElement{Image: image.NewNRGBA(image.Rectangle{})}, nil
	}
	pixels, err := validateSceneOutput(bounds, devTransform, settings)
	if err != nil {
		return nil, err
	}
	if configuration.Limits.MaxWork == 0 {
		if scaled := defaultScaledSceneWork(bounds, settings.samples, settings.work); scaled > settings.work {
			sr.work += scaled - settings.work
			settings.work = scaled
			sr.options.work = scaled
		}
	}
	if err := sr.reservePixels(pixels); err != nil {
		return nil, err
	}
	var output *image.NRGBA
	if len(settings.printPlan) != 0 {
		output, err = sr.renderPreparedPrintColor(nodes, bounds)
	} else {
		output, err = sr.renderPrepared(nodes, bounds)
	}
	if err != nil {
		return nil, err
	}
	invDev, err := devTransform.Inverse()
	if err != nil {
		return nil, err
	}
	pixelToPage := strokePathCompose(invDev, Matrix{A: 1, D: 1, E: float64(bounds.Min.X), F: float64(bounds.Min.Y)})
	if !geometryFillMatrixFinite(pixelToPage) {
		return nil, fmt.Errorf("%w: element pixel mapping overflow", ErrLimit)
	}
	pageRect, err := renderBoundsToPageRect(bounds, configuration, devTransform)
	if err != nil {
		return nil, err
	}
	output.Rect = image.Rect(0, 0, bounds.Dx(), bounds.Dy())
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	fonts.replayWarnings()
	flush()
	return &RenderedElement{
		Image:       output,
		PageRect:    pageRect,
		PixelToPage: pixelToPage,
		PixelBounds: bounds,
	}, nil
}

// renderLoadedElementsPrintPreview 在已配置PrintColorPlan的预览场景中渲染并转换为sRGB八位图像
// 入参: elements 待渲染元素, transform 场景到设备的变换, bounds 目标设备整数像素范围, options 含打印色彩计划的场景参数
// 返回: *image.NRGBA 八位非预乘sRGB图像, error 准备、渲染、预算或取消错误
func (r *Reader) renderLoadedElementsPrintPreview(elements []Element, transform Matrix, bounds image.Rectangle, options sceneRenderOptions) (*image.NRGBA, error) {
	fonts := &fontCache{pkg: r.pkg, reader: r, ctx: options.context, locked: true, data: make(map[string][]byte), faces: make(map[fontCacheKey]*fontSource), remaining: options.fontBytes, maxFaces: options.fonts}
	r.attachSceneCaches(&options, fonts)
	pixels, err := validateSceneOutput(bounds, transform, options)
	if err != nil {
		return nil, err
	}
	sr := sceneRenderer{options: options, active: make(map[Element]bool), elements: options.elements, edges: options.edges, work: options.work, live: pixels, glyphs: options.glyphs, exact: rasterMaxExact}
	defer sr.cleanup()
	sr.printContext = make(map[*Canvas]*printColorRuntime)
	if err := sr.preparePrintColorContext(elements); err != nil {
		return nil, err
	}
	nodes, err := sr.prepare(elements, transform, false, 0)
	if err != nil {
		return nil, err
	}
	img, err := sr.renderPreparedPrintColor(nodes, bounds)
	if err != nil {
		return nil, err
	}
	fonts.replayWarnings()
	return img, nil
}

// SceneSource 返回当前流式页面视图的统一SceneSource适配器，仅在OnPage回调期间可用
// 返回: SceneSource 统一场景资源访问接口
func (p *StreamPage) SceneSource() SceneSource {
	return &streamPageSceneSource{StreamPage: p}
}

// ColorProfile 以包根为基准读取ICC配置字节
// 入参: ctx 取消Context, uri ICC配置URI
// 返回: []byte 配置字节, error 读取错误
func (s *streamPageSceneSource) ColorProfile(ctx context.Context, uri string) ([]byte, error) {
	return s.ColorProfileFrom(ctx, "/", uri)
}

// ResolveColor 以指定基准部件解析颜色
// 入参: ctx 取消Context, basePart 基准部件URI, value 待解析颜色, options 色彩解析选项
// 返回: ResolvedColor 解析结果, error 解析错误
func (s *streamPageSceneSource) ResolveColor(ctx context.Context, basePart string, value Color, options *ColorResolveOptions) (ResolvedColor, error) {
	return s.ResolveColorFrom(ctx, basePart, value, options)
}

// ResolveGradientStops 以指定基准部件解算渐变停靠点与几何
// 入参: ctx 取消Context, brush 渐变画刷, basePart 基准部件URI, state 图形状态, options 解算选项
// 返回: *ResolvedGradient 规范化渐变模型, error 解算错误
func (s *streamPageSceneSource) ResolveGradientStops(ctx context.Context, brush *Brush, basePart string, state WalkState, options *GradientResolveOptions) (*ResolvedGradient, error) {
	r, gradCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	if basePart == "" {
		basePart = s.Reference.Part
	}
	return ResolveGradientStops(gradCtx, r, brush, basePart, state, options)
}

// RenderElement 按指定基准部件隔离光栅化单个元素
// 入参: ctx 取消Context, basePart 基准部件URI, elem 视觉元素, state 图形状态, options 渲染选项
// 返回: *image.NRGBA 隔离图像, Rect 包围盒, error 渲染错误
func (s *streamPageSceneSource) RenderElement(ctx context.Context, basePart string, elem Element, state WalkState, options *RenderOptions) (*image.NRGBA, Rect, error) {
	r, renderCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return nil, Rect{}, err
	}
	defer cleanup()
	if basePart == "" {
		basePart = s.Reference.Part
	}
	return r.RenderElement(renderCtx, basePart, elem, state, options)
}

// RenderBrushTileWithState 按指定基准部件与状态光栅化单个画刷瓦片
// 入参: ctx 取消Context, brush 画刷, basePart 基准部件URI, state 图形状态, options 渲染选项
// 返回: *image.NRGBA 瓦片图像, Rect 瓦片矩形, error 渲染错误
func (s *streamPageSceneSource) RenderBrushTileWithState(ctx context.Context, brush *Brush, basePart string, state WalkState, options *RenderOptions) (*image.NRGBA, Rect, error) {
	r, renderCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return nil, Rect{}, err
	}
	defer cleanup()
	if basePart == "" {
		basePart = s.Reference.Part
	}
	return r.RenderBrushTileWithState(renderCtx, brush, basePart, state, options)
}

// approxBytes 估算页级场景Arena当前持有的全部底池字节容量，避免超大页长期驻留对象池
// 返回: int 估算总字节数
func (a *sceneArena) approxBytes() int {
	total := cap(a.segs)*80 + cap(a.glyphs)*32 + cap(a.dashes)*8 + cap(a.geoms)*64 + cap(a.figs)*48 + cap(a.clusters)*40 + cap(a.elems)*16 + cap(a.deps)*72
	for _, c := range a.colorChunks {
		total += len(c) * 24
	}
	for _, c := range a.matrixChunks {
		total += len(c) * 48
	}
	for _, c := range a.boolChunks {
		total += len(c)
	}
	for _, c := range a.glyphsChunks {
		total += len(c) * 224
	}
	for _, c := range a.pathChunks {
		total += len(c) * 208
	}
	for _, c := range a.brushChunks {
		total += len(c) * 208
	}
	for _, c := range a.canvasChunks {
		total += len(c) * 160
	}
	return total
}

// allocElems 从页级场景Arena连续切片中一次性划出定长Element承载区间，避免嵌套Canvas交错覆盖
// 入参: count 所需元素槽位数
// 返回: []Element 长度与容量均为count的承载切片
func (a *sceneArena) allocElems(count int) []Element {
	if count <= 0 {
		return nil
	}
	start := len(a.elems)
	if cap(a.elems)-start < count {
		a.elems = slices.Grow(a.elems, count)
	}
	a.elems = a.elems[:start+count]
	return a.elems[start : start+count : start+count]
}

// attachArena 为只读页面解析绑定页级池化sceneArena并复用其中的页内缓存映射与依赖切片
// 入参: a 页级池化Arena，nil时忽略
func (p *sceneParser) attachArena(a *sceneArena) {
	if a == nil {
		return
	}
	p.arena = a
	p.fontURIs = a.fontURIs
	p.solidBrushes = a.solidBrushes
	p.seenNames = a.seenNames
	p.depSeen = a.depSeen
	p.depURICache = a.depURICache
	p.deps = a.deps[:0]
}

// syncArena 将解析期间惰性创建或扩容的页内缓存映射与依赖切片写回sceneArena以供下页复用
func (p *sceneParser) syncArena() {
	if p.arena == nil {
		return
	}
	p.arena.fontURIs = p.fontURIs
	p.arena.solidBrushes = p.solidBrushes
	p.arena.seenNames = p.seenNames
	p.arena.depSeen = p.depSeen
	p.arena.depURICache = p.depURICache
	p.arena.deps = p.deps
}

// localChunkCap 计算非池化场景解析的分块建议容量（最小32、最大256），平衡小页与密集页分配次数
// 返回: int 建议分块容量
func (p *sceneParser) localChunkCap() int {
	if p.arenaHint <= 32 {
		return 32
	}
	if p.arenaHint < sceneArenaMaxChunk {
		return max(sceneArenaInitChunk, p.arenaHint)
	}
	return sceneArenaMaxChunk
}

// allocCanvas 从页级Arena或独立堆分配默认初始化的Canvas结构体
// 返回: *Canvas 默认不透明度为1的画布元素
func (p *sceneParser) allocCanvas() *Canvas {
	if p.arena != nil {
		v := allocSceneChunked(&p.arena.canvasChunks, &p.arena.canvasChunk, &p.arena.canvasOff)
		v.Opacity = 1
		return v
	}
	return NewCanvas()
}

// allocGlyphs 从池化或页内大块Arena分配默认初始化的Glyphs结构体，减少大量独立堆对象开销
// 返回: *Glyphs 带默认不透明度与样式模拟的字形元素
func (p *sceneParser) allocGlyphs() *Glyphs {
	if p.arena != nil {
		v := allocSceneChunked(&p.arena.glyphsChunks, &p.arena.glyphsChunk, &p.arena.glyphsOff)
		v.Opacity = 1
		v.StyleSimulations = StyleSimulationNone
		return v
	}
	if len(p.glyphsArena) == 0 {
		p.glyphsArena = make([]Glyphs, p.localChunkCap())
	}
	v := &p.glyphsArena[0]
	p.glyphsArena = p.glyphsArena[1:]
	v.Opacity = 1
	v.StyleSimulations = StyleSimulationNone
	return v
}

// allocPath 从池化或页内大块Arena分配默认初始化的Path结构体，减少大量独立堆对象开销
// 返回: *Path 带默认描边参数的路径元素
func (p *sceneParser) allocPath() *Path {
	if p.arena != nil {
		v := allocSceneChunked(&p.arena.pathChunks, &p.arena.pathChunk, &p.arena.pathOff)
		v.Opacity = 1
		v.StrokeThickness = 1
		v.StrokeMiterLimit = 10
		v.StrokeDashCap = LineCapFlat
		v.StrokeStartLineCap = LineCapFlat
		v.StrokeEndLineCap = LineCapFlat
		v.StrokeLineJoin = LineJoinMiter
		return v
	}
	if len(p.pathArena) == 0 {
		p.pathArena = make([]Path, p.localChunkCap())
	}
	v := &p.pathArena[0]
	p.pathArena = p.pathArena[1:]
	v.Opacity = 1
	v.StrokeThickness = 1
	v.StrokeMiterLimit = 10
	v.StrokeDashCap = LineCapFlat
	v.StrokeStartLineCap = LineCapFlat
	v.StrokeEndLineCap = LineCapFlat
	v.StrokeLineJoin = LineJoinMiter
	return v
}

// allocSolidBrush 从池化或页内大块Arena分配纯色画刷结构体，减少独立小对象分配
// 返回: *Brush 不透明纯色画刷
func (p *sceneParser) allocSolidBrush() *Brush {
	if p.arena != nil {
		v := allocSceneChunked(&p.arena.brushChunks, &p.arena.brushChunk, &p.arena.brushOff)
		v.Kind = BrushSolidColor
		v.Opacity = 1
		return v
	}
	if len(p.brushArena) == 0 {
		p.brushArena = make([]Brush, p.localChunkCap())
	}
	v := &p.brushArena[0]
	p.brushArena = p.brushArena[1:]
	v.Kind = BrushSolidColor
	v.Opacity = 1
	return v
}

// allocRGBComponents 从池化或页内大块无指针Arena分配三通道浮点数组切片，避免纯色sRGB逐个逃逸分配
// 返回: []float64 长度与容量均为3的切片
func (p *sceneParser) allocRGBComponents() []float64 {
	if p.arena != nil {
		slot := allocSceneChunked(&p.arena.colorChunks, &p.arena.colorChunk, &p.arena.colorOff)
		return slot[:3:3]
	}
	if len(p.colorArena) == 0 {
		p.colorArena = make([][3]float64, p.localChunkCap())
	}
	slot := &p.colorArena[0]
	p.colorArena = p.colorArena[1:]
	return slot[:3:3]
}

// allocMatrix 从池化或页内大块无指针Arena分配仿射矩阵指针，避免RenderTransform逐元素逃逸
// 入参: m 仿射矩阵值
// 返回: *Matrix 稳定地址矩阵指针
func (p *sceneParser) allocMatrix(m Matrix) *Matrix {
	if p.arena != nil {
		slot := allocSceneChunked(&p.arena.matrixChunks, &p.arena.matrixChunk, &p.arena.matrixOff)
		*slot = m
		return slot
	}
	if len(p.matrixArena) == 0 {
		p.matrixArena = make([]Matrix, p.localChunkCap())
	}
	slot := &p.matrixArena[0]
	p.matrixArena = p.matrixArena[1:]
	*slot = m
	return slot
}

// allocBool 从页级无指针Arena或独立堆分配布尔指针
// 入参: v 布尔值
// 返回: *bool 稳定地址布尔指针
func (p *sceneParser) allocBool(v bool) *bool {
	if p.arena != nil {
		slot := allocSceneChunked(&p.arena.boolChunks, &p.arena.boolChunk, &p.arena.boolOff)
		*slot = v
		return slot
	}
	return &v
}

// parseGeometry 使用池化或页级分块无指针Segment切片解析路径缩写几何
// 入参: s 路径缩写文本
// 返回: *Geometry 绝对坐标几何, error 语法或预算错误
func (p *sceneParser) parseGeometry(s string) (*Geometry, error) {
	if p.arena != nil {
		return parseGeometryInto(s, p.budget.charge, &p.arena.geoms, &p.arena.figs, &p.arena.segs)
	}
	if len(p.localGeoms) == cap(p.localGeoms) {
		p.localGeoms = make([]Geometry, 0, p.localChunkCap())
	}
	if cap(p.localFigs)-len(p.localFigs) < 4 {
		p.localFigs = make([]GeometryFigure, 0, p.localChunkCap())
	}
	if cap(p.localSegs)-len(p.localSegs) < 16 {
		p.localSegs = make([]GeometrySegment, 0, max(p.localChunkCap()*2, 256))
	}
	return parseGeometryInto(s, p.budget.charge, &p.localGeoms, &p.localFigs, &p.localSegs)
}

// parseGlyphIndices 使用池化或页级分块无指针GlyphIndex切片解析字形索引属性，避免非池化倍增拷贝浪费
// 入参: text Indices属性文本
// 返回: []GlyphCluster 字形簇切片, error 语法或范围错误
func (p *sceneParser) parseGlyphIndices(text string) ([]GlyphCluster, error) {
	if p.arena != nil {
		return parseGlyphIndicesInto(text, &p.arena.clusters, &p.arena.glyphs)
	}
	trimmed := strings.Trim(text, " \t\r\n")
	if trimmed == "" {
		return nil, nil
	}
	entries := strings.Count(trimmed, ";") + 1
	if cap(p.localClusters)-len(p.localClusters) < entries {
		p.localClusters = make([]GlyphCluster, 0, max(entries, 256))
	}
	if cap(p.localGlyphs)-len(p.localGlyphs) < entries {
		p.localGlyphs = make([]GlyphIndex, 0, max(entries, 256))
	}
	cStart := len(p.localClusters)
	gStart := len(p.localGlyphs)
	cSlice, gSlice, err := parseGlyphIndicesAppend(trimmed, entries, p.localClusters, p.localGlyphs)
	if err != nil {
		clear(cSlice[cStart:])
		p.localClusters = cSlice[:cStart]
		p.localGlyphs = gSlice[:gStart]
		return nil, err
	}
	p.localClusters = cSlice
	p.localGlyphs = gSlice
	return cSlice[cStart:len(cSlice):len(cSlice)], nil
}

// parseStrokeDashArray 使用池化或页级分块无指针浮点切片解析虚线数组属性
// 入参: text StrokeDashArray属性文本
// 返回: []float64 虚线长度数组, error 语法错误
func (p *sceneParser) parseStrokeDashArray(text string) ([]float64, error) {
	if p.arena != nil {
		return parseStrokeDashArrayInto(text, &p.arena.dashes)
	}
	if cap(p.localDashes)-len(p.localDashes) < 8 {
		p.localDashes = make([]float64, 0, 64)
	}
	return parseStrokeDashArrayInto(text, &p.localDashes)
}

// checkElementName 在单遍无字典解析路径中规范化元素Name并校验部件内标识唯一性
// 入参: node 当前元素, raw 原始Name属性值
// 返回: string 规范化名称, error 非法或重复名称错误
func (p *sceneParser) checkElementName(node *xmlElement, raw string) (string, error) {
	trimmed := strings.Trim(raw, " \t\r\n")
	if !fixedNamePattern(trimmed) || !xmlNCName(trimmed) {
		return "", p.elementError(node, fmt.Errorf("%w: invalid or duplicate Name %q on %s", ErrInvalid, raw, node.Name.Local))
	}
	if p.seenNames == nil {
		p.seenNames = make(map[string]struct{}, 8)
	}
	if _, dup := p.seenNames[trimmed]; dup {
		return "", p.elementError(node, fmt.Errorf("%w: invalid or duplicate Name %q on %s", ErrInvalid, raw, node.Name.Local))
	}
	p.seenNames[trimmed] = struct{}{}
	return trimmed, nil
}

// recordDepResolved 记录已规范化目标部件的必需资源依赖并按类别与小写部件名去重
// 入参: targetPart 已规范化目标部件URI, kind 资源类别, sourcePart 来源部件URI, elem 元素名, attr 属性名
func (p *sceneParser) recordDepResolved(targetPart string, kind requiredResourceKind, sourcePart, elem, attr string) {
	rk := reqResKey{kind: kind, part: strings.ToLower(targetPart)}
	if p.depSeen == nil {
		p.depSeen = make(map[reqResKey]struct{}, 8)
	}
	if _, dup := p.depSeen[rk]; dup {
		return
	}
	p.depSeen[rk] = struct{}{}
	p.deps = append(p.deps, requiredResource{Part: targetPart, Kind: kind, SourcePart: sourcePart, Element: elem, Attribute: attr})
}

// recordDepURI 解析并缓存同页资源相对URI后记录必需资源依赖
// 入参: sourcePart 来源部件URI, rawURI 原始相对或绝对URI, kind 资源类别, elem 元素名, attr 属性名
// 返回: error URI解析错误
func (p *sceneParser) recordDepURI(sourcePart, rawURI string, kind requiredResourceKind, elem, attr string) error {
	key := scenePartURIKey{source: sourcePart, target: rawURI}
	resolved, hit := p.depURICache[key]
	if !hit {
		part, err := resolvePart(sourcePart, rawURI)
		if err != nil {
			return requiredResourceError(requiredResource{Kind: kind, SourcePart: sourcePart, Element: elem, Attribute: attr}, err)
		}
		resolved = sceneResolvedPart{part: part, lower: strings.ToLower(part)}
		if p.depURICache == nil {
			p.depURICache = make(map[scenePartURIKey]sceneResolvedPart, 8)
		}
		p.depURICache[key] = resolved
	}
	rk := reqResKey{kind: kind, part: resolved.lower}
	if p.depSeen == nil {
		p.depSeen = make(map[reqResKey]struct{}, 8)
	}
	if _, dup := p.depSeen[rk]; dup {
		return nil
	}
	p.depSeen[rk] = struct{}{}
	p.deps = append(p.deps, requiredResource{Part: resolved.part, Kind: kind, SourcePart: sourcePart, Element: elem, Attribute: attr})
	return nil
}

// resolveFontURICached 解析并缓存同页高频复用的FontUri与包内目标部件，消除重复URI解析与路径规范化
// 入参: part 所属源部件URI, raw 原始FontUri属性值
// 返回: sceneParsedFontURI 已解析的字体部件与集合索引, error URI或部件解析错误
func (p *sceneParser) resolveFontURICached(part, raw string) (sceneParsedFontURI, error) {
	key := scenePartURIKey{source: part, target: raw}
	if cached, ok := p.fontURIs[key]; ok {
		return cached, nil
	}
	font, index, hasIndex, err := ParseFontURI(strings.Trim(raw, " \t\r\n"))
	if err != nil {
		return sceneParsedFontURI{}, fmt.Errorf("FontUri: %w", err)
	}
	fontPart, err := resolvePart(part, font)
	if err != nil {
		return sceneParsedFontURI{}, err
	}
	parsed := sceneParsedFontURI{fontURI: raw, fontPart: fontPart, collectionIndex: index, hasCollectionIndex: hasIndex}
	if p.fontURIs == nil {
		p.fontURIs = make(map[scenePartURIKey]sceneParsedFontURI, 8)
	}
	p.fontURIs[key] = parsed
	return parsed, nil
}

// resolveFontURICachedFlat 以非逃逸字节视图查页内FontUri缓存，仅首次未命中时独立拷贝字符串并解析规范部件
// 入参: part 所属源部件URI, rawBytes 原始FontUri字节切片
// 返回: sceneParsedFontURI 已解析的独立字体URI、部件与集合索引, error URI或部件解析错误
func (p *sceneParser) resolveFontURICachedFlat(part string, rawBytes []byte) (sceneParsedFontURI, error) {
	keyView := scenePartURIKey{source: part, target: bytesViewString(rawBytes)}
	if cached, ok := p.fontURIs[keyView]; ok {
		return cached, nil
	}
	rawCopy := string(rawBytes)
	font, index, hasIndex, err := ParseFontURI(strings.Trim(rawCopy, " \t\r\n"))
	if err != nil {
		return sceneParsedFontURI{}, fmt.Errorf("FontUri: %w", err)
	}
	fontPart, err := resolvePart(part, font)
	if err != nil {
		return sceneParsedFontURI{}, err
	}
	parsed := sceneParsedFontURI{fontURI: rawCopy, fontPart: fontPart, collectionIndex: index, hasCollectionIndex: hasIndex}
	if p.fontURIs == nil {
		p.fontURIs = make(map[scenePartURIKey]sceneParsedFontURI, 8)
	}
	p.fontURIs[scenePartURIKey{source: part, target: rawCopy}] = parsed
	return parsed, nil
}

// internFlatText 安全去重短文本字节为独立字符串，池化场景下借助页内128槽直接映射表消灭重复UnicodeString分配
// 入参: b 文本字节切片
// 返回: string 独立安全字符串
func (p *sceneParser) internFlatText(b []byte) string {
	if len(b) == 0 {
		return ""
	}
	if p.arena != nil && len(b) <= 128 {
		return internFastXMLShort(b, &p.arena.textIntern)
	}
	return string(b)
}

// checkElementNameFlat 在无指针扁平路径中零拷贝校验元素Name并记录部件内唯一性
// 入参: part 所属部件, elemName 元素本地名, rawBytes 原始Name字节
// 返回: string 独立规范化名称, error 非法或重复名称错误
func (p *sceneParser) checkElementNameFlat(part, elemName string, rawBytes []byte) (string, error) {
	trimmedBytes := bytes.Trim(rawBytes, " \t\r\n")
	trimmedView := bytesViewString(trimmedBytes)
	if !fixedNamePattern(trimmedView) || !xmlNCName(trimmedView) {
		return "", wrapPartError(part, elemName, fmt.Errorf("%w: invalid or duplicate Name %q on %s", ErrInvalid, string(rawBytes), elemName))
	}
	if p.seenNames == nil {
		p.seenNames = make(map[string]struct{}, 8)
	}
	if _, dup := p.seenNames[trimmedView]; dup {
		return "", wrapPartError(part, elemName, fmt.Errorf("%w: invalid or duplicate Name %q on %s", ErrInvalid, string(rawBytes), elemName))
	}
	nameCopy := string(trimmedBytes)
	p.seenNames[nameCopy] = struct{}{}
	return nameCopy, nil
}

// parseFlatContext 从无指针扁平XML表直接单遍构建无字典FixedPage场景元素，彻底消除xmlElement与属性string堆分配
// 入参: ctx 可选取消Context, doc 无指针扁平XML文档
// 返回: []Element 页面绘制元素切片, error 取消或解析错误
func (p *sceneParser) parseFlatContext(ctx context.Context, doc *flatXMLDoc) ([]Element, error) {
	prev := p.context
	p.context = ctx
	defer func() { p.context = prev }()
	rn := &doc.nodes[doc.root]
	if int(rn.childCount) > p.arenaHint {
		p.arenaHint = int(rn.childCount)
	}
	if rn.childCount == 0 {
		return nil, checkContext(ctx)
	}
	var elements []Element
	if p.arena != nil {
		elements = p.arena.allocElems(int(rn.childCount))[:0]
	} else {
		elements = make([]Element, 0, rn.childCount)
	}
	nsID := formatFlatNSID(p.format)
	keyNSID := formatFlatKeyNSID(p.format)
	prevScope := p.flatScope
	defer func() { p.flatScope = prevScope }()
	first := true
	for c := rn.firstChild; c >= 0; c = doc.nodes[c].nextSib {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		if first && doc.nodes[c].spaceID == nsID && doc.nodes[c].localID == flatNameFixedPageResources {
			scope, err := p.parseFlatResourcesContainer(doc, c, "FixedPage", p.flatScope, 2, nsID)
			if err != nil {
				return nil, err
			}
			p.flatScope = scope
			first = false
			continue
		}
		first = false
		value, err := p.parseFlatElement(doc, c, nsID, keyNSID, 2)
		if err != nil {
			return nil, err
		}
		elements = append(elements, value)
	}
	if len(elements) == 0 {
		elements = nil
	}
	return elements, checkContext(ctx)
}

// flatXMLDictLoader 返回供内联字典中嵌套引用外部字典复用的XML加载器
// 返回: resourceLoader 外部字典加载函数
func (p *sceneParser) flatXMLDictLoader() resourceLoader {
	if p.flatLoadDict == nil {
		return nil
	}
	return func(part string) (*xmlElement, error) {
		entry, err := p.flatLoadDict(part)
		if err != nil {
			return nil, err
		}
		return entry.root, nil
	}
}

// validateInlineNames 校验内联属性元素子树中嵌套ResourceDictionary禁止携带Name属性
// 入参: node 内联XML子树根节点, inResource 是否已位于ResourceDictionary内
// 返回: error 字典内非法Name错误
func (p *sceneParser) validateInlineNames(node *xmlElement, inResource bool) error {
	if node == nil || node.Name.Space != p.ns {
		return nil
	}
	if inResource {
		switch node.Name.Local {
		case "FixedPage", "Canvas", "Path", "Glyphs":
			for _, attr := range node.Attr {
				if attr.Name.Space == "" && attr.Name.Local == "Name" {
					return wrapPartError(p.resources.PagePart, node.Name.Local, fmt.Errorf("%w: invalid or duplicate Name %q on %s", ErrInvalid, attr.Value, node.Name.Local))
				}
			}
		}
	}
	childInRes := inResource || node.Name.Local == "ResourceDictionary"
	for _, child := range node.Children {
		if err := p.validateInlineNames(child, childInRes); err != nil {
			return err
		}
	}
	return nil
}

// newFlatResourceParser 为局部XML子树按剩余节点预算构造共享资源解析器并记录初始基线
// 入参: elem 待解析局部XML元素
// 返回: *resourceParser 构造好的资源解析器, int 局部子树节点数, int 解析前节点基线, int 解析前定义基线
func (p *sceneParser) newFlatResourceParser(elem *xmlElement) (*resourceParser, int, int, int) {
	localNodes, _, _ := estimateXMLElementTreeStats(elem)
	prevNodes := len(p.resources.Nodes)
	prevDefs := len(p.resources.Definitions)
	rpLimits := p.flatLimits
	if rpLimits.MaxXMLNodes > 0 {
		remaining := rpLimits.MaxXMLNodes - p.flatNodes
		if remaining < 0 {
			remaining = 0
		}
		rpLimits.MaxXMLNodes = remaining + localNodes
	}
	rp := &resourceParser{
		format:  p.format,
		ns:      p.ns,
		keyNS:   p.keySpace,
		limits:  rpLimits,
		context: p.context,
		load:    p.flatXMLDictLoader(),
		graph:   p.resources,
		remote:  p.flatRemoteScopes,
	}
	return rp, localNodes, prevNodes, prevDefs
}

// finishFlatResourceParser 回写局部资源解析产生的远程作用域、节点计数、依赖记录与新增定义
// 入参: rp 已完成局部解析的资源解析器, localNodes 局部子树节点数, prevNodes 解析前节点基线, prevDefs 解析前定义基线
// 返回: error 依赖收集或定义解析错误
func (p *sceneParser) finishFlatResourceParser(rp *resourceParser, localNodes, prevNodes, prevDefs int) error {
	if rp.remote != nil {
		p.flatRemoteScopes = rp.remote
	}
	if extra := rp.nodes - localNodes; extra > 0 {
		p.flatNodes += extra
	}
	if p.fastCollectDeps && len(p.resources.Nodes) > prevNodes {
		deps, err := collectRequiredResourcesNodes(p.resources.Nodes[prevNodes:], p.resources, p.format)
		if err != nil {
			return err
		}
		for _, dep := range deps {
			p.recordDepResolved(dep.Part, dep.Kind, dep.SourcePart, dep.Element, dep.Attribute)
		}
	}
	if len(p.resources.Definitions) > prevDefs {
		if err := p.parseDefinitionsSlice(p.context, p.resources.Definitions[prevDefs:]); err != nil {
			return err
		}
	}
	return nil
}

// parseFlatResourcesContainer 按扁平事件流解析FixedPage.Resources或Canvas.Resources，外部字典跨页零xmlElement直挂，内联字典局部解析
// 入参: doc 扁平文档, containerIdx 资源容器节点索引, ownerName 宿主元素名, parentScope 外层作用域, depth 容器深度, nsID 当前方言命名空间编号
// 返回: *resourceScope 新建或挂接的资源作用域, error 结构、引用、命名或预算错误
func (p *sceneParser) parseFlatResourcesContainer(doc *flatXMLDoc, containerIdx int32, ownerName string, parentScope *resourceScope, depth int, nsID uint16) (*resourceScope, error) {
	part := p.resources.PagePart
	cn := &doc.nodes[containerIdx]
	containerName := ownerName + ".Resources"
	if p.flatLimits.MaxXMLDepth > 0 && depth+1 > p.flatLimits.MaxXMLDepth {
		return nil, wrapPartError(part, containerName, fmt.Errorf("%w: resource graph complexity", ErrLimit))
	}
	for i := cn.firstAttr; i < cn.firstAttr+cn.attrCount; i++ {
		if doc.attrs[i].flags&flatAttrIsXMLNS == 0 {
			return nil, wrapPartError(part, containerName, fmt.Errorf("%w: unexpected attribute %s on %s", ErrInvalid, doc.nameString(doc.attrs[i].localID), containerName))
		}
	}
	if cn.childCount != 1 {
		return nil, wrapPartError(part, containerName, fmt.Errorf("%w: resource container requires exactly one dictionary", ErrInvalid))
	}
	dictIdx := cn.firstChild
	dn := &doc.nodes[dictIdx]
	if dn.spaceID != nsID || dn.localID != flatNameResourceDictionary {
		return nil, wrapPartError(part, doc.nameString(dn.localID), fmt.Errorf("%w: expected ResourceDictionary", ErrInvalid))
	}
	var srcAttr flatXMLAttr
	hasSource := false
	for i := dn.firstAttr; i < dn.firstAttr+dn.attrCount; i++ {
		a := doc.attrs[i]
		if a.flags&flatAttrIsXMLNS != 0 {
			continue
		}
		if a.spaceID == flatNSEmpty && a.localID == flatNameSource {
			srcAttr, hasSource = a, true
			continue
		}
		return nil, wrapPartError(part, "ResourceDictionary", fmt.Errorf("%w: unexpected attribute %s on ResourceDictionary", ErrInvalid, doc.nameString(a.localID)))
	}
	if hasSource {
		if dn.childCount != 0 {
			return nil, wrapPartError(part, "ResourceDictionary", fmt.Errorf("%w: Source forbids local definitions and remote resource dictionaries cannot specify Source", ErrInvalid))
		}
		target, err := resolvePart(part, strings.Trim(doc.attrString(srcAttr), " \t\r\n"))
		if err != nil {
			return nil, wrapPartError(part, "ResourceDictionary", err)
		}
		if p.fastCollectDeps {
			p.recordDepResolved(target, requiredDictionary, part, "ResourceDictionary", "Source")
		}
		lower := strings.ToLower(target)
		if cached := p.flatRemoteScopes[lower]; cached != nil {
			return &resourceScope{Parent: parentScope, Entries: cached.Entries}, nil
		}
		if p.flatLimits.MaxPartCount > 0 && len(p.resources.RemoteParts) >= p.flatLimits.MaxPartCount || p.flatLimits.MaxXMLDepth > 0 && depth+2 > p.flatLimits.MaxXMLDepth {
			return nil, &PartError{Part: target, Err: fmt.Errorf("%w: remote dictionary count or depth", ErrLimit)}
		}
		if p.flatLoadDict == nil {
			return nil, &PartError{Part: target, Err: fmt.Errorf("%w: remote dictionary loader unavailable", ErrUnsupported)}
		}
		p.resources.RemoteParts = append(p.resources.RemoteParts, target)
		entry, err := p.flatLoadDict(target)
		if err != nil {
			return nil, err
		}
		if p.flatLimits.MaxXMLNodes > 0 && p.flatNodes+entry.nodeCount > p.flatLimits.MaxXMLNodes {
			return nil, &PartError{Part: target, Err: fmt.Errorf("%w: resource graph complexity", ErrLimit)}
		}
		if p.flatLimits.MaxXMLDepth > 0 && depth+1+entry.maxDepth > p.flatLimits.MaxXMLDepth {
			return nil, &PartError{Part: target, Err: fmt.Errorf("%w: resource graph complexity", ErrLimit)}
		}
		p.flatNodes += entry.nodeCount
		remoteScope, remoteGraph, remoteDeps, err := entry.parsedScope(p.context, p.format, p.flatLimits)
		if err != nil {
			return nil, err
		}
		p.resources.remoteGraphs = append(p.resources.remoteGraphs, remoteGraph)
		if p.fastCollectDeps {
			for _, dep := range remoteDeps {
				p.recordDepResolved(dep.Part, dep.Kind, dep.SourcePart, dep.Element, dep.Attribute)
			}
		}
		if p.flatRemoteScopes == nil {
			p.flatRemoteScopes = make(map[string]*resourceScope, 4)
		}
		p.flatRemoteScopes[lower] = remoteScope
		return &resourceScope{Parent: parentScope, Entries: remoteScope.Entries}, nil
	}
	dictElem := doc.nodeToXMLElement(dictIdx)
	if err := validateFixedNames(dictElem, p.format); err != nil {
		return nil, wrapPartError(part, "ResourceDictionary", err)
	}
	rp, localNodes, prevNodes, prevDefs := p.newFlatResourceParser(dictElem)
	scope, err := rp.dictionary(dictElem, part, parentScope, false, depth+1)
	if err != nil {
		return nil, err
	}
	if err := p.finishFlatResourceParser(rp, localNodes, prevNodes, prevDefs); err != nil {
		return nil, err
	}
	return scope, nil
}

// bindFlatInlineNode 校验内联属性元素类型并按需在当前扁平作用域中绑定内部资源引用与收集依赖
// 入参: doc 扁平文档, inline 已局部转换的属性子元素, expectedKind 预期资源种类, elemName 宿主元素名, depth 内联节点深度
// 返回: error 类型、资源引用、命名或预算错误
func (p *sceneParser) bindFlatInlineNode(doc *flatXMLDoc, inline *xmlElement, expectedKind, elemName string, depth int) error {
	part := p.resources.PagePart
	if inline == nil || resourceKind(inline.Name.Local) != expectedKind {
		return wrapPartError(part, elemName, fmt.Errorf("%w: invalid or duplicate resource-valued property", ErrInvalid))
	}
	if doc.hasNames {
		if err := p.validateInlineNames(inline, false); err != nil {
			return err
		}
	}
	if !doc.hasResources && p.flatScope == nil {
		return nil
	}
	rp, localNodes, prevNodes, prevDefs := p.newFlatResourceParser(inline)
	if err := rp.walk(inline, part, p.flatScope, false, false, depth); err != nil {
		return err
	}
	return p.finishFlatResourceParser(rp, localNodes, prevNodes, prevDefs)
}

// parseFlatElement 从无指针扁平节点单遍校验并构造Canvas、Path或Glyphs元素
// 入参: doc 无指针扁平文档, nodeIdx 当前节点索引, nsID 当前方言命名空间编号, keyNSID 资源键命名空间编号, depth 当前节点深度
// 返回: Element 绘制元素, error 校验或解析错误
func (p *sceneParser) parseFlatElement(doc *flatXMLDoc, nodeIdx int32, nsID, keyNSID uint16, depth int) (Element, error) {
	if err := checkContext(p.context); err != nil {
		return nil, err
	}
	if err := p.budget.charge(1, 0); err != nil {
		return nil, wrapPartError(p.resources.PagePart, doc.nameString(doc.nodes[nodeIdx].localID), err)
	}
	switch doc.nodes[nodeIdx].localID {
	case flatNameCanvas:
		return p.parseFlatCanvas(doc, nodeIdx, nsID, keyNSID, depth)
	case flatNamePath:
		return p.parseFlatPath(doc, nodeIdx, nsID, keyNSID, depth)
	case flatNameGlyphs:
		return p.parseFlatGlyphs(doc, nodeIdx, nsID, keyNSID, depth)
	default:
		name := doc.nameString(doc.nodes[nodeIdx].localID)
		return nil, wrapPartError(p.resources.PagePart, name, fmt.Errorf("%w: unknown visual element %s", ErrInvalid, name))
	}
}

// parseFlatPropChild 校验无指针扁平单值属性元素并将其唯一子节点局部转换为xmlElement供复杂内联元素复用解析器
// 入参: doc 扁平文档, parentName 宿主元素名, childIdx 属性元素节点索引, propName 属性名
// 返回: *xmlElement 内联属性值子节点, error 结构或属性错误
func (p *sceneParser) parseFlatPropChild(doc *flatXMLDoc, parentName string, childIdx int32, propName string) (*xmlElement, error) {
	part := p.resources.PagePart
	cn := &doc.nodes[childIdx]
	if cn.childCount != 1 {
		return nil, wrapPartError(part, parentName, fmt.Errorf("%w: invalid or repeated %s property", ErrInvalid, propName))
	}
	for i := cn.firstAttr; i < cn.firstAttr+cn.attrCount; i++ {
		if doc.attrs[i].flags&flatAttrIsXMLNS == 0 {
			childName := doc.nameString(cn.localID)
			return nil, wrapPartError(part, childName, fmt.Errorf("%w: unexpected attribute %s on %s", ErrInvalid, doc.nameString(doc.attrs[i].localID), childName))
		}
	}
	return doc.nodeToXMLElement(cn.firstChild), nil
}

// parseFlatBrushProp 从无指针扁平属性或内联子元素解析画刷，支持扁平作用域静态资源查找与纯色十六进制零分配快路径
// 入参: doc 扁平文档, elemName 宿主元素名, childIdx 内联属性子元素索引（无则为-1）, propName 属性名, attr 属性记录, hasAttr 是否存在属性, scope 当前资源作用域, depth 宿主元素深度
// 返回: *Brush 画刷，未指定时为nil, error 解析错误
func (p *sceneParser) parseFlatBrushProp(doc *flatXMLDoc, elemName string, childIdx int32, propName string, attr flatXMLAttr, hasAttr bool, scope *resourceScope, depth int) (*Brush, error) {
	part := p.resources.PagePart
	if childIdx >= 0 {
		inline, err := p.parseFlatPropChild(doc, elemName, childIdx, propName)
		if err != nil {
			return nil, err
		}
		if err := p.bindFlatInlineNode(doc, inline, "brush", elemName, depth+2); err != nil {
			return nil, err
		}
		return p.brush(inline, false)
	}
	if !hasAttr {
		return nil, nil
	}
	rawBytes := doc.attrBytes(attr)
	rawView := bytesViewString(rawBytes)
	if propName != "OpacityMask" && len(rawBytes) > 0 && rawBytes[0] == '#' {
		if p.shareSolid {
			if cached := p.solidBrushes[sceneSolidBrushKey{part: part, text: rawView}]; cached != nil {
				return cached, nil
			}
		}
		if len(rawBytes) == 7 || len(rawBytes) == 9 {
			if v, ok := parseColorHexUint32(rawView[1:]); ok {
				if p.ns != xpsNamespace && p.ns != openXPSNamespace {
					return nil, wrapPartError(part, elemName, fmt.Errorf("%w: invalid color namespace", ErrInvalid))
				}
				comps := p.allocRGBComponents()
				comps[0] = float64(v>>16&255) / 255
				comps[1] = float64(v>>8&255) / 255
				comps[2] = float64(v&255) / 255
				alpha := 1.0
				if len(rawBytes) == 9 {
					alpha = float64(v>>24) / 255
				}
				rawCopy := internFlatAttrConst(rawBytes)
				brush := p.allocSolidBrush()
				brush.Part = part
				brush.Color = Color{Space: ColorSRGB, Alpha: alpha, Components: comps, Raw: rawCopy}
				if p.shareSolid {
					if p.solidBrushes == nil {
						p.solidBrushes = make(map[sceneSolidBrushKey]*Brush, 8)
					}
					p.solidBrushes[sceneSolidBrushKey{part: part, text: rawCopy}] = brush
				}
				return brush, nil
			}
		}
	}
	key, reference, err := parseResourceReference(rawView)
	if err != nil {
		return nil, wrapPartError(part, elemName, err)
	}
	if reference {
		keyCopy := strings.Clone(key)
		definition := scope.lookup(keyCopy)
		if definition == nil || definition.Key != keyCopy || resourceKind(definition.Kind) != "brush" {
			return nil, wrapPartError(part, elemName, fmt.Errorf("%w: unresolved brush %q", ErrInvalid, keyCopy))
		}
		resolved, err := p.brush(definition.Element, true)
		if err != nil {
			return nil, err
		}
		if resolved.ResourceKey == "" || resolved.ResourceKey == keyCopy {
			resolved.ResourceKey = keyCopy
			return resolved, nil
		}
		refKey := sceneBrushRefKey{element: definition.Element, key: keyCopy}
		if cached := p.brushRefs[refKey]; cached != nil {
			return cached, nil
		}
		cloned := cloneSceneBrush(resolved)
		cloned.ResourceKey = keyCopy
		if p.brushRefs == nil {
			p.brushRefs = make(map[sceneBrushRefKey]*Brush, 4)
		}
		p.brushRefs[refKey] = cloned
		return cloned, nil
	}
	if propName == "OpacityMask" {
		return nil, wrapPartError(part, elemName, fmt.Errorf("%w: OpacityMask requires a brush", ErrInvalid))
	}
	if p.shareSolid {
		if cached := p.solidBrushes[sceneSolidBrushKey{part: part, text: rawView}]; cached != nil {
			return cached, nil
		}
	}
	rawCopy := internFlatAttrConst(rawBytes)
	color, err := parseBrushColor(rawCopy, p.ns)
	if err != nil {
		return nil, wrapPartError(part, elemName, err)
	}
	if p.fastCollectDeps && color.Space == ColorContext {
		if err := p.recordDepURI(part, color.ProfileURI, requiredProfile, elemName, propName); err != nil {
			return nil, err
		}
	}
	brush := p.allocSolidBrush()
	brush.Part = part
	brush.Color = color
	if p.shareSolid {
		if p.solidBrushes == nil {
			p.solidBrushes = make(map[sceneSolidBrushKey]*Brush, 8)
		}
		p.solidBrushes[sceneSolidBrushKey{part: part, text: rawCopy}] = brush
	}
	return brush, nil
}

// parseFlatGeometryProp 从无指针扁平属性或内联子元素解析路径几何，支持静态资源查找与缩写路径零拷贝视图直解
// 入参: doc 扁平文档, elemName 宿主元素名, childIdx 内联属性子元素索引（无则为-1）, propName 属性名, attr 属性记录, hasAttr 是否存在属性, scope 当前资源作用域, depth 宿主元素深度
// 返回: *Geometry 几何数据，未指定时为nil, error 解析错误
func (p *sceneParser) parseFlatGeometryProp(doc *flatXMLDoc, elemName string, childIdx int32, propName string, attr flatXMLAttr, hasAttr bool, scope *resourceScope, depth int) (*Geometry, error) {
	part := p.resources.PagePart
	if childIdx >= 0 {
		inline, err := p.parseFlatPropChild(doc, elemName, childIdx, propName)
		if err != nil {
			return nil, err
		}
		if err := p.bindFlatInlineNode(doc, inline, "geometry", elemName, depth+2); err != nil {
			return nil, err
		}
		return p.geometry(inline, false)
	}
	if !hasAttr {
		return nil, nil
	}
	rawView := doc.attrView(attr)
	key, reference, err := parseResourceReference(rawView)
	if err != nil {
		return nil, wrapPartError(part, elemName, err)
	}
	if reference {
		keyCopy := strings.Clone(key)
		definition := scope.lookup(keyCopy)
		if definition == nil || definition.Key != keyCopy || definition.Kind != "PathGeometry" {
			return nil, wrapPartError(part, elemName, fmt.Errorf("%w: unresolved %s resource %q", ErrInvalid, propName, keyCopy))
		}
		return p.geometry(definition.Element, true)
	}
	if err := p.budget.charge(1, 0); err != nil {
		return nil, wrapPartError(part, elemName, err)
	}
	value, err := p.parseGeometry(rawView)
	if err != nil {
		return nil, wrapPartError(part, elemName, err)
	}
	return value, nil
}

// parseFlatMatrixProp 从无指针扁平属性或内联子元素解析仿射变换矩阵，支持静态资源查找与零拷贝视图直解
// 入参: doc 扁平文档, elemName 宿主元素名, childIdx 内联属性子元素索引（无则为-1）, propName 属性名, attr 属性记录, hasAttr 是否存在属性, scope 当前资源作用域, depth 宿主元素深度
// 返回: *Matrix 矩阵指针，未指定时为nil, error 解析错误
func (p *sceneParser) parseFlatMatrixProp(doc *flatXMLDoc, elemName string, childIdx int32, propName string, attr flatXMLAttr, hasAttr bool, scope *resourceScope, depth int) (*Matrix, error) {
	part := p.resources.PagePart
	if childIdx >= 0 {
		inline, err := p.parseFlatPropChild(doc, elemName, childIdx, propName)
		if err != nil {
			return nil, err
		}
		if err := p.bindFlatInlineNode(doc, inline, "matrix", elemName, depth+2); err != nil {
			return nil, err
		}
		value, err := p.matrix(inline, false)
		if err != nil {
			return nil, err
		}
		return p.allocMatrix(value), nil
	}
	if !hasAttr {
		return nil, nil
	}
	rawView := doc.attrView(attr)
	key, reference, err := parseResourceReference(rawView)
	if err != nil {
		return nil, wrapPartError(part, elemName, err)
	}
	if reference {
		keyCopy := strings.Clone(key)
		definition := scope.lookup(keyCopy)
		if definition == nil || definition.Key != keyCopy || definition.Kind != "MatrixTransform" {
			return nil, wrapPartError(part, elemName, fmt.Errorf("%w: unresolved %s resource %q", ErrInvalid, propName, keyCopy))
		}
		value, err := p.matrix(definition.Element, true)
		if err != nil {
			return nil, wrapPartError(part, elemName, err)
		}
		return p.allocMatrix(value), nil
	}
	value, err := ParseMatrix(rawView)
	if err != nil {
		return nil, wrapPartError(part, elemName, err)
	}
	return p.allocMatrix(value), nil
}

// parseFlatCanvas 从无指针扁平节点单遍校验属性、Canvas.Resources与子元素顺序并构建Canvas元素
// 入参: doc 扁平文档, nodeIdx Canvas节点索引, nsID 页面命名空间编号, keyNSID 资源键命名空间编号, depth 当前节点深度
// 返回: *Canvas 画布元素, error 校验或解析错误
func (p *sceneParser) parseFlatCanvas(doc *flatXMLDoc, nodeIdx int32, nsID, keyNSID uint16, depth int) (*Canvas, error) {
	part := p.resources.PagePart
	node := &doc.nodes[nodeIdx]
	value := p.allocCanvas()
	value.Part = part
	var rtAttr, clipAttr, maskAttr flatXMLAttr
	var hasRT, hasClip, hasMask bool
	attrEnd := node.firstAttr + node.attrCount
	for i := node.firstAttr; i < attrEnd; i++ {
		a := doc.attrs[i]
		if a.flags&flatAttrIsXMLNS != 0 {
			continue
		}
		if a.spaceID == keyNSID && a.localID == flatNameKey {
			return nil, wrapPartError(part, "Canvas", fmt.Errorf("%w: Key must occur exactly on a dictionary definition", ErrInvalid))
		}
		if a.spaceID == flatNSXML && a.localID == flatNameLang {
			v := doc.attrView(a)
			if v != "" && !fixedLanguageTag(v) {
				return nil, wrapPartError(part, "Canvas", fmt.Errorf("%w: invalid xml:lang on Canvas", ErrInvalid))
			}
			lang := internFlatAttrConst(bytes.Trim(doc.attrBytes(a), " \t\r\n"))
			value.Language = &lang
			continue
		}
		if a.spaceID != flatNSEmpty {
			return nil, wrapPartError(part, "Canvas", fmt.Errorf("%w: unexpected attribute {%s}%s on Canvas", ErrInvalid, doc.nsString(a.spaceID), doc.nameString(a.localID)))
		}
		switch a.localID {
		case flatNameRenderTransform:
			rtAttr, hasRT = a, true
		case flatNameClip:
			clipAttr, hasClip = a, true
		case flatNameOpacity:
			v := doc.attrView(a)
			n, err := xmlNumber(v)
			if err != nil || n < 0 || n > 1 {
				return nil, wrapPartError(part, "Canvas", fmt.Errorf("%w: invalid Opacity %q", ErrInvalid, doc.attrString(a)))
			}
			value.Opacity = n
		case flatNameOpacityMask:
			maskAttr, hasMask = a, true
		case flatNameName:
			if p.checkNames {
				name, err := p.checkElementNameFlat(part, "Canvas", doc.attrBytes(a))
				if err != nil {
					return nil, err
				}
				value.Name = name
			} else {
				value.Name = doc.attrString(a)
			}
		case flatNameFixedPageNavigateUri:
			if strings.HasPrefix(strings.TrimLeft(doc.attrView(a), " \t\r\n"), "{StaticResource") {
				return nil, wrapPartError(part, "Canvas", fmt.Errorf("%w: resource reference on unsupported property FixedPage.NavigateUri", ErrInvalid))
			}
			nav := doc.attrString(a)
			value.NavigateURI = &nav
		case flatNameRenderOptionsEdgeMode:
			if doc.attrView(a) != string(EdgeModeAliased) {
				return nil, wrapPartError(part, "Canvas", fmt.Errorf("%w: invalid EdgeMode %q", ErrInvalid, doc.attrString(a)))
			}
			value.EdgeMode = EdgeModeAliased
		case flatNameAutomationPropertiesName:
			value.AutomationName = doc.attrString(a)
		case flatNameAutomationPropertiesHelpText:
			value.AutomationHelpText = doc.attrString(a)
		default:
			return nil, wrapPartError(part, "Canvas", fmt.Errorf("%w: unexpected attribute {%s}%s on Canvas", ErrInvalid, doc.nsString(a.spaceID), doc.nameString(a.localID)))
		}
	}
	resChild, rtChild, clipChild, maskChild := int32(-1), int32(-1), int32(-1), int32(-1)
	last := -1
	visualCount := 0
	for c := node.firstChild; c >= 0; c = doc.nodes[c].nextSib {
		cn := &doc.nodes[c]
		if cn.spaceID != nsID {
			return nil, wrapPartError(part, "Canvas", fmt.Errorf("%w: visual child namespace %s", ErrInvalid, doc.nsString(cn.spaceID)))
		}
		switch cn.localID {
		case flatNameCanvasResources:
			if c != node.firstChild || 0 <= last {
				return nil, wrapPartError(part, "Canvas", fmt.Errorf("%w: resource container must precede all other content on its owner", ErrInvalid))
			}
			last = 0
			resChild = c
		case flatNamePath, flatNameGlyphs, flatNameCanvas:
			last = 4
			visualCount++
		case flatNameCanvasRenderTransform:
			if 1 <= last {
				return nil, wrapPartError(part, "Canvas", fmt.Errorf("%w: unexpected or out-of-order child Canvas.RenderTransform", ErrInvalid))
			}
			if hasRT {
				return nil, wrapPartError(part, "Canvas", fmt.Errorf("%w: attribute and element both specify RenderTransform", ErrInvalid))
			}
			last = 1
			rtChild = c
		case flatNameCanvasClip:
			if 2 <= last {
				return nil, wrapPartError(part, "Canvas", fmt.Errorf("%w: unexpected or out-of-order child Canvas.Clip", ErrInvalid))
			}
			if hasClip {
				return nil, wrapPartError(part, "Canvas", fmt.Errorf("%w: attribute and element both specify Clip", ErrInvalid))
			}
			last = 2
			clipChild = c
		case flatNameCanvasOpacityMask:
			if 3 <= last {
				return nil, wrapPartError(part, "Canvas", fmt.Errorf("%w: unexpected or out-of-order child Canvas.OpacityMask", ErrInvalid))
			}
			if hasMask {
				return nil, wrapPartError(part, "Canvas", fmt.Errorf("%w: attribute and element both specify OpacityMask", ErrInvalid))
			}
			last = 3
			maskChild = c
		default:
			return nil, wrapPartError(part, "Canvas", fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, doc.nameString(cn.localID)))
		}
	}
	parentScope := p.flatScope
	var err error
	if hasRT {
		value.RenderTransform, err = p.parseFlatMatrixProp(doc, "Canvas", -1, "RenderTransform", rtAttr, true, parentScope, depth)
		if err != nil {
			return nil, err
		}
	}
	if hasClip {
		value.Clip, err = p.parseFlatGeometryProp(doc, "Canvas", -1, "Clip", clipAttr, true, parentScope, depth)
		if err != nil {
			return nil, err
		}
	}
	if hasMask {
		value.OpacityMask, err = p.parseFlatBrushProp(doc, "Canvas", -1, "OpacityMask", maskAttr, true, parentScope, depth)
		if err != nil {
			return nil, err
		}
	}
	if resChild >= 0 {
		childScope, err := p.parseFlatResourcesContainer(doc, resChild, "Canvas", parentScope, depth+1, nsID)
		if err != nil {
			return nil, err
		}
		p.flatScope = childScope
		defer func() { p.flatScope = parentScope }()
	}
	if rtChild >= 0 {
		value.RenderTransform, err = p.parseFlatMatrixProp(doc, "Canvas", rtChild, "RenderTransform", flatXMLAttr{}, false, p.flatScope, depth)
		if err != nil {
			return nil, err
		}
	}
	if clipChild >= 0 {
		value.Clip, err = p.parseFlatGeometryProp(doc, "Canvas", clipChild, "Clip", flatXMLAttr{}, false, p.flatScope, depth)
		if err != nil {
			return nil, err
		}
	}
	if maskChild >= 0 {
		value.OpacityMask, err = p.parseFlatBrushProp(doc, "Canvas", maskChild, "OpacityMask", flatXMLAttr{}, false, p.flatScope, depth)
		if err != nil {
			return nil, err
		}
	}
	if visualCount > 0 {
		if p.arena != nil {
			value.Elements = p.arena.allocElems(visualCount)[:0]
		} else {
			value.Elements = make([]Element, 0, visualCount)
		}
		for c := node.firstChild; c >= 0; c = doc.nodes[c].nextSib {
			switch doc.nodes[c].localID {
			case flatNamePath, flatNameGlyphs, flatNameCanvas:
				element, err := p.parseFlatElement(doc, c, nsID, keyNSID, depth+1)
				if err != nil {
					return nil, err
				}
				value.Elements = append(value.Elements, element)
			}
		}
	}
	return value, nil
}

// parseFlatPath 从无指针扁平节点单遍校验属性与子元素顺序并构建Path元素，全面零拷贝解析数值、枚举与几何
// 入参: doc 扁平文档, nodeIdx Path节点索引, nsID 页面命名空间编号, keyNSID 资源键命名空间编号, depth 当前节点深度
// 返回: *Path 路径元素, error 校验或解析错误
func (p *sceneParser) parseFlatPath(doc *flatXMLDoc, nodeIdx int32, nsID, keyNSID uint16, depth int) (*Path, error) {
	part := p.resources.PagePart
	node := &doc.nodes[nodeIdx]
	value := p.allocPath()
	value.Part = part
	var rtAttr, clipAttr, maskAttr, fillAttr, strokeAttr, dataAttr flatXMLAttr
	var hasRT, hasClip, hasMask, hasFill, hasStroke, hasData bool
	attrEnd := node.firstAttr + node.attrCount
	for i := node.firstAttr; i < attrEnd; i++ {
		a := doc.attrs[i]
		if a.flags&flatAttrIsXMLNS != 0 {
			continue
		}
		if a.spaceID == keyNSID && a.localID == flatNameKey {
			return nil, wrapPartError(part, "Path", fmt.Errorf("%w: Key must occur exactly on a dictionary definition", ErrInvalid))
		}
		if a.spaceID == flatNSXML && a.localID == flatNameLang {
			v := doc.attrView(a)
			if v != "" && !fixedLanguageTag(v) {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: invalid xml:lang on Path", ErrInvalid))
			}
			lang := internFlatAttrConst(bytes.Trim(doc.attrBytes(a), " \t\r\n"))
			value.Language = &lang
			continue
		}
		if a.spaceID != flatNSEmpty {
			return nil, wrapPartError(part, "Path", fmt.Errorf("%w: unexpected attribute {%s}%s on Path", ErrInvalid, doc.nsString(a.spaceID), doc.nameString(a.localID)))
		}
		switch a.localID {
		case flatNameRenderTransform:
			rtAttr, hasRT = a, true
		case flatNameClip:
			clipAttr, hasClip = a, true
		case flatNameOpacity:
			n, err := xmlNumber(doc.attrView(a))
			if err != nil || n < 0 || n > 1 {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: invalid Opacity %q", ErrInvalid, doc.attrString(a)))
			}
			value.Opacity = n
		case flatNameOpacityMask:
			maskAttr, hasMask = a, true
		case flatNameName:
			if p.checkNames {
				name, err := p.checkElementNameFlat(part, "Path", doc.attrBytes(a))
				if err != nil {
					return nil, err
				}
				value.Name = name
			} else {
				value.Name = doc.attrString(a)
			}
		case flatNameFixedPageNavigateUri:
			if strings.HasPrefix(strings.TrimLeft(doc.attrView(a), " \t\r\n"), "{StaticResource") {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: resource reference on unsupported property FixedPage.NavigateUri", ErrInvalid))
			}
			nav := doc.attrString(a)
			value.NavigateURI = &nav
		case flatNameData:
			dataAttr, hasData = a, true
		case flatNameFill:
			fillAttr, hasFill = a, true
		case flatNameStroke:
			strokeAttr, hasStroke = a, true
		case flatNameStrokeThickness:
			n, err := xmlNumber(doc.attrView(a))
			if err != nil || n < 0 {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: invalid StrokeThickness %q", ErrInvalid, doc.attrString(a)))
			}
			value.StrokeThickness = n
		case flatNameStrokeMiterLimit:
			n, err := xmlNumber(doc.attrView(a))
			if err != nil || n < 1 {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: invalid StrokeMiterLimit %q", ErrInvalid, doc.attrString(a)))
			}
			value.StrokeMiterLimit = n
		case flatNameStrokeDashOffset:
			n, err := xmlNumber(doc.attrView(a))
			if err != nil {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: invalid StrokeDashOffset %q", ErrInvalid, doc.attrString(a)))
			}
			value.StrokeDashOffset = n
		case flatNameStrokeDashCap:
			c, ok := parseFlatLineCap(doc.attrView(a))
			if !ok {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: invalid StrokeDashCap %q", ErrInvalid, doc.attrString(a)))
			}
			value.StrokeDashCap = c
		case flatNameStrokeStartLineCap:
			c, ok := parseFlatLineCap(doc.attrView(a))
			if !ok {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: invalid StrokeStartLineCap %q", ErrInvalid, doc.attrString(a)))
			}
			value.StrokeStartLineCap = c
		case flatNameStrokeEndLineCap:
			c, ok := parseFlatLineCap(doc.attrView(a))
			if !ok {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: invalid StrokeEndLineCap %q", ErrInvalid, doc.attrString(a)))
			}
			value.StrokeEndLineCap = c
		case flatNameStrokeLineJoin:
			switch doc.attrView(a) {
			case "Miter":
				value.StrokeLineJoin = LineJoinMiter
			case "Bevel":
				value.StrokeLineJoin = LineJoinBevel
			case "Round":
				value.StrokeLineJoin = LineJoinRound
			default:
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: invalid StrokeLineJoin %q", ErrInvalid, doc.attrString(a)))
			}
		case flatNameSnapsToDevicePixels:
			flag, err := parseVisualBool("SnapsToDevicePixels", doc.attrView(a))
			if err != nil {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: invalid boolean SnapsToDevicePixels %q", ErrInvalid, doc.attrString(a)))
			}
			value.SnapsToDevicePixels = p.allocBool(flag)
		case flatNameStrokeDashArray:
			dashes, err := p.parseStrokeDashArray(doc.attrView(a))
			if err != nil {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: invalid StrokeDashArray", ErrInvalid))
			}
			value.StrokeDashArray = dashes
		case flatNameAutomationPropertiesName:
			value.AutomationName = doc.attrString(a)
		case flatNameAutomationPropertiesHelpText:
			value.AutomationHelpText = doc.attrString(a)
		default:
			return nil, wrapPartError(part, "Path", fmt.Errorf("%w: unexpected attribute {%s}%s on Path", ErrInvalid, doc.nsString(a.spaceID), doc.nameString(a.localID)))
		}
	}
	rtChild, clipChild, maskChild, fillChild, strokeChild, dataChild := int32(-1), int32(-1), int32(-1), int32(-1), int32(-1), int32(-1)
	last := -1
	for c := node.firstChild; c >= 0; c = doc.nodes[c].nextSib {
		cn := &doc.nodes[c]
		if cn.spaceID != nsID {
			return nil, wrapPartError(part, "Path", fmt.Errorf("%w: visual child namespace %s", ErrInvalid, doc.nsString(cn.spaceID)))
		}
		switch cn.localID {
		case flatNamePathRenderTransform:
			if 0 <= last {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: unexpected or out-of-order child Path.RenderTransform", ErrInvalid))
			}
			if hasRT {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: attribute and element both specify RenderTransform", ErrInvalid))
			}
			last = 0
			rtChild = c
		case flatNamePathClip:
			if 1 <= last {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: unexpected or out-of-order child Path.Clip", ErrInvalid))
			}
			if hasClip {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: attribute and element both specify Clip", ErrInvalid))
			}
			last = 1
			clipChild = c
		case flatNamePathOpacityMask:
			if 2 <= last {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: unexpected or out-of-order child Path.OpacityMask", ErrInvalid))
			}
			if hasMask {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: attribute and element both specify OpacityMask", ErrInvalid))
			}
			last = 2
			maskChild = c
		case flatNamePathFill:
			if 3 <= last {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: unexpected or out-of-order child Path.Fill", ErrInvalid))
			}
			if hasFill {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: attribute and element both specify Fill", ErrInvalid))
			}
			last = 3
			fillChild = c
		case flatNamePathStroke:
			if 4 <= last {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: unexpected or out-of-order child Path.Stroke", ErrInvalid))
			}
			if hasStroke {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: attribute and element both specify Stroke", ErrInvalid))
			}
			last = 4
			strokeChild = c
		case flatNamePathData:
			if 5 <= last {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: unexpected or out-of-order child Path.Data", ErrInvalid))
			}
			if hasData {
				return nil, wrapPartError(part, "Path", fmt.Errorf("%w: attribute and element both specify Data", ErrInvalid))
			}
			last = 5
			dataChild = c
		default:
			return nil, wrapPartError(part, "Path", fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, doc.nameString(cn.localID)))
		}
	}
	var err error
	value.RenderTransform, err = p.parseFlatMatrixProp(doc, "Path", rtChild, "RenderTransform", rtAttr, hasRT, p.flatScope, depth)
	if err != nil {
		return nil, err
	}
	value.Clip, err = p.parseFlatGeometryProp(doc, "Path", clipChild, "Clip", clipAttr, hasClip, p.flatScope, depth)
	if err != nil {
		return nil, err
	}
	value.OpacityMask, err = p.parseFlatBrushProp(doc, "Path", maskChild, "OpacityMask", maskAttr, hasMask, p.flatScope, depth)
	if err != nil {
		return nil, err
	}
	value.Data, err = p.parseFlatGeometryProp(doc, "Path", dataChild, "Data", dataAttr, hasData, p.flatScope, depth)
	if err != nil {
		return nil, err
	}
	value.Fill, err = p.parseFlatBrushProp(doc, "Path", fillChild, "Fill", fillAttr, hasFill, p.flatScope, depth)
	if err != nil {
		return nil, err
	}
	value.Stroke, err = p.parseFlatBrushProp(doc, "Path", strokeChild, "Stroke", strokeAttr, hasStroke, p.flatScope, depth)
	if err != nil {
		return nil, err
	}
	return value, nil
}

// parseFlatGlyphs 从无指针扁平节点单遍校验属性与子元素顺序并构建Glyphs元素，零拷贝解析字号、坐标与Indices
// 入参: doc 扁平文档, nodeIdx Glyphs节点索引, nsID 页面命名空间编号, keyNSID 资源键命名空间编号, depth 当前节点深度
// 返回: *Glyphs 字形序列元素, error 校验或解析错误
func (p *sceneParser) parseFlatGlyphs(doc *flatXMLDoc, nodeIdx int32, nsID, keyNSID uint16, depth int) (*Glyphs, error) {
	part := p.resources.PagePart
	node := &doc.nodes[nodeIdx]
	value := p.allocGlyphs()
	value.Part = part
	var rtAttr, clipAttr, maskAttr, fillAttr, indicesAttr, caretAttr flatXMLAttr
	var hasRT, hasClip, hasMask, hasFill, hasIndices, hasCaretStops bool
	var hasFontURI, hasEmSize, hasOriginX, hasOriginY bool
	attrEnd := node.firstAttr + node.attrCount
	for i := node.firstAttr; i < attrEnd; i++ {
		a := doc.attrs[i]
		if a.flags&flatAttrIsXMLNS != 0 {
			continue
		}
		if a.spaceID == keyNSID && a.localID == flatNameKey {
			return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: Key must occur exactly on a dictionary definition", ErrInvalid))
		}
		if a.spaceID == flatNSXML && a.localID == flatNameLang {
			v := doc.attrView(a)
			if v != "" && !fixedLanguageTag(v) {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: invalid xml:lang on Glyphs", ErrInvalid))
			}
			lang := internFlatAttrConst(bytes.Trim(doc.attrBytes(a), " \t\r\n"))
			value.Language = &lang
			continue
		}
		if a.spaceID != flatNSEmpty {
			return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: unexpected attribute {%s}%s on Glyphs", ErrInvalid, doc.nsString(a.spaceID), doc.nameString(a.localID)))
		}
		switch a.localID {
		case flatNameRenderTransform:
			rtAttr, hasRT = a, true
		case flatNameClip:
			clipAttr, hasClip = a, true
		case flatNameOpacity:
			n, err := xmlNumber(doc.attrView(a))
			if err != nil || n < 0 || n > 1 {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: invalid Opacity %q", ErrInvalid, doc.attrString(a)))
			}
			value.Opacity = n
		case flatNameOpacityMask:
			maskAttr, hasMask = a, true
		case flatNameName:
			if p.checkNames {
				name, err := p.checkElementNameFlat(part, "Glyphs", doc.attrBytes(a))
				if err != nil {
					return nil, err
				}
				value.Name = name
			} else {
				value.Name = doc.attrString(a)
			}
		case flatNameFixedPageNavigateUri:
			if strings.HasPrefix(strings.TrimLeft(doc.attrView(a), " \t\r\n"), "{StaticResource") {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: resource reference on unsupported property FixedPage.NavigateUri", ErrInvalid))
			}
			nav := doc.attrString(a)
			value.NavigateURI = &nav
		case flatNameFontUri:
			parsedFont, err := p.resolveFontURICachedFlat(part, doc.attrBytes(a))
			if err != nil {
				return nil, wrapPartError(part, "Glyphs", err)
			}
			value.FontURI = parsedFont.fontURI
			value.FontPart = parsedFont.fontPart
			value.CollectionIndex, value.HasCollectionIndex = parsedFont.collectionIndex, parsedFont.hasCollectionIndex
			hasFontURI = true
			if p.fastCollectDeps {
				p.recordDepResolved(parsedFont.fontPart, requiredFont, part, "Glyphs", "FontUri")
			}
		case flatNameFontRenderingEmSize:
			n, err := xmlNumber(doc.attrView(a))
			if err != nil || n < 0 {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: missing or invalid FontRenderingEmSize", ErrInvalid))
			}
			value.FontRenderingEmSize = n
			hasEmSize = true
		case flatNameOriginX:
			n, err := xmlNumber(doc.attrView(a))
			if err != nil {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: missing or invalid OriginX", ErrInvalid))
			}
			value.Origin.X = n
			hasOriginX = true
		case flatNameOriginY:
			n, err := xmlNumber(doc.attrView(a))
			if err != nil {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: missing or invalid OriginY", ErrInvalid))
			}
			value.Origin.Y = n
			hasOriginY = true
		case flatNameFill:
			fillAttr, hasFill = a, true
		case flatNameBidiLevel:
			level, err := strconv.ParseInt(strings.Trim(doc.attrView(a), " \t\r\n"), 10, 8)
			if err != nil || level < 0 || level > 61 {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: invalid BidiLevel %q", ErrInvalid, doc.attrString(a)))
			}
			value.BidiLevel = int(level)
		case flatNameIsSideways:
			flag, err := parseVisualBool("IsSideways", doc.attrView(a))
			if err != nil {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: invalid boolean IsSideways %q", ErrInvalid, doc.attrString(a)))
			}
			value.IsSideways = flag
		case flatNameStyleSimulations:
			switch doc.attrView(a) {
			case "None":
				value.StyleSimulations = StyleSimulationNone
			case "ItalicSimulation":
				value.StyleSimulations = StyleSimulationItalic
			case "BoldSimulation":
				value.StyleSimulations = StyleSimulationBold
			case "BoldItalicSimulation":
				value.StyleSimulations = StyleSimulationBoldItalic
			default:
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: invalid StyleSimulations %q", ErrInvalid, doc.attrString(a)))
			}
		case flatNameUnicodeString:
			rawBytes := doc.attrBytes(a)
			if err := validateUnicodeString(bytesViewString(rawBytes), p.format); err != nil {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("UnicodeString: %w", err))
			}
			if len(rawBytes) >= 2 && rawBytes[0] == '{' && rawBytes[1] == '}' {
				rawBytes = rawBytes[2:]
			}
			value.Text = p.internFlatText(rawBytes)
		case flatNameDeviceFontName:
			rawBytes := doc.attrBytes(a)
			if strings.HasPrefix(strings.TrimLeft(bytesViewString(rawBytes), " \t\r\n"), "{StaticResource") {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: resource reference on unsupported property DeviceFontName", ErrInvalid))
			}
			if err := validateUnicodeString(bytesViewString(rawBytes), p.format); err != nil {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("DeviceFontName: %w", err))
			}
			if len(rawBytes) >= 2 && rawBytes[0] == '{' && rawBytes[1] == '}' {
				rawBytes = rawBytes[2:]
			}
			value.DeviceFontName = p.internFlatText(rawBytes)
		case flatNameIndices:
			indicesAttr, hasIndices = a, true
		case flatNameCaretStops:
			caretAttr, hasCaretStops = a, true
		default:
			return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: unexpected attribute {%s}%s on Glyphs", ErrInvalid, doc.nsString(a.spaceID), doc.nameString(a.localID)))
		}
	}
	rtChild, clipChild, maskChild, fillChild := int32(-1), int32(-1), int32(-1), int32(-1)
	last := -1
	for c := node.firstChild; c >= 0; c = doc.nodes[c].nextSib {
		cn := &doc.nodes[c]
		if cn.spaceID != nsID {
			return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: visual child namespace %s", ErrInvalid, doc.nsString(cn.spaceID)))
		}
		switch cn.localID {
		case flatNameGlyphsRenderTransform:
			if 0 <= last {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: unexpected or out-of-order child Glyphs.RenderTransform", ErrInvalid))
			}
			if hasRT {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: attribute and element both specify RenderTransform", ErrInvalid))
			}
			last = 0
			rtChild = c
		case flatNameGlyphsClip:
			if 1 <= last {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: unexpected or out-of-order child Glyphs.Clip", ErrInvalid))
			}
			if hasClip {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: attribute and element both specify Clip", ErrInvalid))
			}
			last = 1
			clipChild = c
		case flatNameGlyphsOpacityMask:
			if 2 <= last {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: unexpected or out-of-order child Glyphs.OpacityMask", ErrInvalid))
			}
			if hasMask {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: attribute and element both specify OpacityMask", ErrInvalid))
			}
			last = 2
			maskChild = c
		case flatNameGlyphsFill:
			if 3 <= last {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: unexpected or out-of-order child Glyphs.Fill", ErrInvalid))
			}
			if hasFill {
				return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: attribute and element both specify Fill", ErrInvalid))
			}
			last = 3
			fillChild = c
		default:
			return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, doc.nameString(cn.localID)))
		}
	}
	if !hasEmSize {
		return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: missing or invalid FontRenderingEmSize", ErrInvalid))
	}
	if !hasOriginX {
		return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: missing or invalid OriginX", ErrInvalid))
	}
	if !hasOriginY {
		return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: missing or invalid OriginY", ErrInvalid))
	}
	if !hasFontURI {
		return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: missing FontUri", ErrInvalid))
	}
	if value.IsSideways && value.BidiLevel%2 != 0 {
		return nil, wrapPartError(part, "Glyphs", fmt.Errorf("%w: sideways Glyphs cannot use an odd BidiLevel", ErrInvalid))
	}
	var err error
	if hasIndices && indicesAttr.valLen > 0 {
		value.Indices, err = p.parseGlyphIndices(doc.attrView(indicesAttr))
		if err != nil {
			return nil, wrapPartError(part, "Glyphs", fmt.Errorf("Indices: %w", err))
		}
	}
	glyphCount, err := validateGlyphIndicesUnescaped(value.Indices, value.Text)
	if err != nil {
		return nil, wrapPartError(part, "Glyphs", err)
	}
	value.glyphCount = glyphCount
	if hasCaretStops {
		if _, _, err := validateCaretStopsCount(doc.attrView(caretAttr), value.Text); err != nil {
			return nil, wrapPartError(part, "Glyphs", err)
		}
		value.CaretStops = string(bytes.Trim(doc.attrBytes(caretAttr), " \t\r\n"))
	}
	value.RenderTransform, err = p.parseFlatMatrixProp(doc, "Glyphs", rtChild, "RenderTransform", rtAttr, hasRT, p.flatScope, depth)
	if err != nil {
		return nil, err
	}
	value.Clip, err = p.parseFlatGeometryProp(doc, "Glyphs", clipChild, "Clip", clipAttr, hasClip, p.flatScope, depth)
	if err != nil {
		return nil, err
	}
	value.OpacityMask, err = p.parseFlatBrushProp(doc, "Glyphs", maskChild, "OpacityMask", maskAttr, hasMask, p.flatScope, depth)
	if err != nil {
		return nil, err
	}
	value.Fill, err = p.parseFlatBrushProp(doc, "Glyphs", fillChild, "Fill", fillAttr, hasFill, p.flatScope, depth)
	if err != nil {
		return nil, err
	}
	value.validated = true
	return value, nil
}

// parseDefinitions 按依赖顺序解析资源图中的全部几何、变换、画刷与视觉定义
// 入参: ctx 可选取消Context，nil跳过取消检查
// 返回: error 取消或资源解析错误
func (p *sceneParser) parseDefinitions(ctx context.Context) error {
	return p.parseDefinitionsSlice(ctx, p.resources.Definitions)
}

// parseDefinitionsSlice 按依赖顺序解析指定定义切片中的几何、变换、画刷与视觉定义
// 入参: ctx 可选取消Context，nil跳过取消检查, defs 待解析定义列表
// 返回: error 取消或资源解析错误
func (p *sceneParser) parseDefinitionsSlice(ctx context.Context, defs []*resourceDefinition) error {
	prev := p.context
	prevDef := p.inDefinition
	p.context = ctx
	p.inDefinition = true
	defer func() {
		p.context = prev
		p.inDefinition = prevDef
	}()
	for _, definition := range defs {
		if err := checkContext(ctx); err != nil {
			return err
		}
		switch resourceKind(definition.Kind) {
		case "geometry":
			if _, err := p.geometry(definition.Element, true); err != nil {
				return err
			}
		case "matrix":
			if _, err := p.matrix(definition.Element, true); err != nil {
				return err
			}
		case "brush":
			if _, err := p.brush(definition.Element, true); err != nil {
				return err
			}
		case "visual":
			if _, err := p.elementValue(definition.Element); err != nil {
				return err
			}
		}
	}
	return nil
}

// parse 按依赖顺序解析资源定义，再读取页面绘制元素
// 入参: root 页面根元素
// 返回: []Element 绘制元素, error 错误信息
func (p *sceneParser) parse(root *xmlElement) ([]Element, error) {
	return p.parseContext(p.context, root)
}

// parseContext 在取消Context保护下按依赖顺序解析资源定义、页面资源字典与绘制元素
// 入参: ctx 可选取消Context，nil跳过取消检查, root 页面根元素
// 返回: []Element 绘制元素, error 取消或解析错误
func (p *sceneParser) parseContext(ctx context.Context, root *xmlElement) ([]Element, error) {
	prev := p.context
	p.context = ctx
	defer func() { p.context = prev }()
	if len(root.Children) > p.arenaHint {
		p.arenaHint = len(root.Children)
	}
	if err := p.parseDefinitions(ctx); err != nil {
		return nil, err
	}
	var elements []Element
	if p.arena != nil && len(root.Children) > 0 {
		elements = p.arena.allocElems(len(root.Children))[:0]
	} else {
		elements = make([]Element, 0, len(root.Children))
	}
	for _, child := range root.Children {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		if child.Name.Local == "FixedPage.Resources" {
			dict, err := p.parseDictionary(ctx, child)
			if err != nil {
				return nil, err
			}
			p.pageResources = dict
			continue
		}
		value, err := p.elementValue(child)
		if err != nil {
			return nil, err
		}
		elements = append(elements, value)
	}
	if len(elements) == 0 {
		elements = nil
	}
	return elements, checkContext(ctx)
}

// parseDictionary 将FixedPage.Resources或Canvas.Resources容器转换为公开的ResourceDictionary副本
// 入参: ctx 可选取消Context, container 资源容器属性元素
// 返回: *ResourceDictionary 独立资源字典，无字典子节点时返回nil, error 取消或解析错误
func (p *sceneParser) parseDictionary(ctx context.Context, container *xmlElement) (*ResourceDictionary, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if container == nil || len(container.Children) == 0 || container.Children[0] == nil {
		return nil, nil
	}
	dictNode := container.Children[0]
	if source, ok := dictNode.attribute("Source"); ok {
		basePart := p.resources.partOf(dictNode)
		if basePart == "" {
			basePart = p.resources.PagePart
		}
		target := strings.Trim(source, " \t\r\n")
		if basePart != "" {
			resolved, err := resolvePart(basePart, target)
			if err != nil {
				return nil, p.elementError(dictNode, err)
			}
			target = resolved
		}
		return &ResourceDictionary{Source: target}, nil
	}
	keyNS := p.keySpace
	entries := make([]ResourceEntry, 0, len(dictNode.Children))
	for _, child := range dictNode.Children {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		key, _ := child.attributeNS(keyNS, "Key")
		var val any
		switch resourceKind(child.Name.Local) {
		case "geometry":
			g, err := p.geometry(child, true)
			if err != nil {
				return nil, err
			}
			val = cloneSceneGeometry(g)
		case "matrix":
			m, err := p.matrix(child, true)
			if err != nil {
				return nil, err
			}
			val = &m
		case "brush":
			b, err := p.brush(child, true)
			if err != nil {
				return nil, err
			}
			copied := cloneSceneBrush(b)
			copied.ResourceKey = ""
			val = copied
		case "visual":
			el, err := p.elementValue(child)
			if err != nil {
				return nil, err
			}
			val = el
		}
		entries = append(entries, ResourceEntry{Key: key, Value: val})
	}
	return &ResourceDictionary{Entries: entries}, nil
}

// elementValue 将绘制节点单遍校验并转换为保留局部属性的类型化元素，消除属性映射与重复解析
// 入参: node 绘制节点
// 返回: Element 绘制元素, error 错误信息
func (p *sceneParser) elementValue(node *xmlElement) (Element, error) {
	if err := checkContext(p.context); err != nil {
		return nil, err
	}
	if value := p.elements[node]; value != nil {
		return value, nil
	}
	if err := p.budget.resource(node); err != nil {
		return nil, p.elementError(node, err)
	}
	var result Element
	var err error
	switch node.Name.Local {
	case "Canvas":
		result, err = p.parseCanvasElement(node)
	case "Path":
		result, err = p.parsePathElement(node)
	case "Glyphs":
		result, err = p.parseGlyphElement(node)
	default:
		return nil, p.elementError(node, fmt.Errorf("%w: unknown visual element %s", ErrInvalid, node.Name.Local))
	}
	if err != nil {
		return nil, err
	}
	if !p.skipPageElementCache || p.inDefinition {
		if p.elements == nil {
			p.elements = make(map[*xmlElement]Element)
		}
		p.elements[node] = result
	}
	return result, nil
}

// parseCanvasElement 单遍校验属性与子元素顺序并构建Canvas元素
// 入参: node Canvas元素节点
// 返回: *Canvas 画布元素, error 校验或子元素解析错误
func (p *sceneParser) parseCanvasElement(node *xmlElement) (*Canvas, error) {
	ns := p.ns
	keySpace := p.keySpace
	value := p.allocCanvas()
	value.ElementProperties = ElementProperties{Part: p.resources.partOf(node), Opacity: 1}
	if !p.skipSourceLink {
		value.ElementProperties.source = node
	}
	var renderTransformText, clipText, opacityMaskText string
	var hasRenderTransform, hasClip, hasOpacityMask bool
	for _, attr := range node.Attr {
		if visualIgnoreAttr(attr, keySpace) {
			continue
		}
		if attr.Name.Space == xmlNamespace && attr.Name.Local == "lang" {
			if attr.Value != "" && !fixedLanguageTag(attr.Value) {
				return nil, p.elementError(node, fmt.Errorf("%w: invalid xml:lang on Canvas", ErrInvalid))
			}
			lang := strings.Trim(attr.Value, " \t\r\n")
			value.Language = &lang
			continue
		}
		if attr.Name.Space != "" {
			return nil, p.elementError(node, fmt.Errorf("%w: unexpected attribute {%s}%s on Canvas", ErrInvalid, attr.Name.Space, attr.Name.Local))
		}
		switch attr.Name.Local {
		case "RenderTransform":
			renderTransformText, hasRenderTransform = attr.Value, true
		case "Clip":
			clipText, hasClip = attr.Value, true
		case "Opacity":
			n, err := xmlNumber(attr.Value)
			if err != nil || n < 0 || n > 1 {
				return nil, p.elementError(node, fmt.Errorf("%w: invalid Opacity %q", ErrInvalid, attr.Value))
			}
			value.Opacity = n
		case "OpacityMask":
			opacityMaskText, hasOpacityMask = attr.Value, true
		case "Name":
			if p.checkNames {
				name, err := p.checkElementName(node, attr.Value)
				if err != nil {
					return nil, err
				}
				value.Name = name
			} else {
				value.Name = attr.Value
			}
		case "FixedPage.NavigateUri":
			nav := attr.Value
			value.NavigateURI = &nav
		case "RenderOptions.EdgeMode":
			if EdgeMode(attr.Value) != EdgeModeAliased {
				return nil, p.elementError(node, fmt.Errorf("%w: invalid EdgeMode %q", ErrInvalid, attr.Value))
			}
			value.EdgeMode = EdgeMode(attr.Value)
		case "AutomationProperties.Name":
			value.AutomationName = attr.Value
		case "AutomationProperties.HelpText":
			value.AutomationHelpText = attr.Value
		default:
			return nil, p.elementError(node, fmt.Errorf("%w: unexpected attribute {%s}%s on Canvas", ErrInvalid, attr.Name.Space, attr.Name.Local))
		}
	}
	var resourcesChild, renderTransformChild, clipChild, opacityMaskChild *xmlElement
	last := -1
	visualCount := 0
	for _, child := range node.Children {
		if child.Name.Space != ns {
			return nil, p.elementError(node, fmt.Errorf("%w: visual child namespace %s", ErrInvalid, child.Name.Space))
		}
		switch child.Name.Local {
		case "Path", "Glyphs", "Canvas":
			last = 4
			visualCount++
		case "Canvas.Resources":
			if 0 <= last {
				return nil, p.elementError(node, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local))
			}
			last = 0
			resourcesChild = child
		case "Canvas.RenderTransform":
			if 1 <= last {
				return nil, p.elementError(node, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local))
			}
			if hasRenderTransform {
				return nil, p.elementError(node, fmt.Errorf("%w: attribute and element both specify RenderTransform", ErrInvalid))
			}
			last = 1
			renderTransformChild = child
		case "Canvas.Clip":
			if 2 <= last {
				return nil, p.elementError(node, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local))
			}
			if hasClip {
				return nil, p.elementError(node, fmt.Errorf("%w: attribute and element both specify Clip", ErrInvalid))
			}
			last = 2
			clipChild = child
		case "Canvas.OpacityMask":
			if 3 <= last {
				return nil, p.elementError(node, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local))
			}
			if hasOpacityMask {
				return nil, p.elementError(node, fmt.Errorf("%w: attribute and element both specify OpacityMask", ErrInvalid))
			}
			last = 3
			opacityMaskChild = child
		default:
			return nil, p.elementError(node, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local))
		}
	}
	var err error
	value.RenderTransform, value.RenderTransformResource, err = p.matrixPropertyKeyValue(node, renderTransformChild, "RenderTransform", renderTransformText, hasRenderTransform)
	if err != nil {
		return nil, err
	}
	value.Clip, err = p.geometryPropertyValue(node, clipChild, "Clip", clipText, hasClip)
	if err != nil {
		return nil, err
	}
	value.OpacityMask, err = p.brushPropertyValue(node, opacityMaskChild, "OpacityMask", opacityMaskText, hasOpacityMask)
	if err != nil {
		return nil, err
	}
	if resourcesChild != nil {
		dict, err := p.parseDictionary(p.context, resourcesChild)
		if err != nil {
			return nil, err
		}
		value.Resources = dict
	}
	if visualCount > 0 {
		if p.arena != nil {
			value.Elements = p.arena.allocElems(visualCount)[:0]
		} else {
			value.Elements = make([]Element, 0, visualCount)
		}
		for _, child := range node.Children {
			switch child.Name.Local {
			case "Path", "Glyphs", "Canvas":
				element, err := p.elementValue(child)
				if err != nil {
					return nil, err
				}
				value.Elements = append(value.Elements, element)
			}
		}
	}
	return value, nil
}

// parsePathElement 单遍校验属性与子元素顺序并构建Path元素，避免二次解析描边与虚线数组
// 入参: node Path元素节点
// 返回: *Path 路径元素, error 校验或属性解析错误
func (p *sceneParser) parsePathElement(node *xmlElement) (*Path, error) {
	ns := p.ns
	keySpace := p.keySpace
	value := p.allocPath()
	value.Part = p.resources.partOf(node)
	if !p.skipSourceLink {
		value.source = node
	}
	var renderTransformText, clipText, opacityMaskText, fillText, strokeText, dataText string
	var hasRenderTransform, hasClip, hasOpacityMask, hasFill, hasStroke, hasData bool
	for _, attr := range node.Attr {
		if visualIgnoreAttr(attr, keySpace) {
			continue
		}
		if attr.Name.Space == xmlNamespace && attr.Name.Local == "lang" {
			if attr.Value != "" && !fixedLanguageTag(attr.Value) {
				return nil, p.elementError(node, fmt.Errorf("%w: invalid xml:lang on Path", ErrInvalid))
			}
			lang := strings.Trim(attr.Value, " \t\r\n")
			value.Language = &lang
			continue
		}
		if attr.Name.Space != "" {
			return nil, p.elementError(node, fmt.Errorf("%w: unexpected attribute {%s}%s on Path", ErrInvalid, attr.Name.Space, attr.Name.Local))
		}
		switch attr.Name.Local {
		case "RenderTransform":
			renderTransformText, hasRenderTransform = attr.Value, true
		case "Clip":
			clipText, hasClip = attr.Value, true
		case "Opacity":
			n, err := xmlNumber(attr.Value)
			if err != nil || n < 0 || n > 1 {
				return nil, p.elementError(node, fmt.Errorf("%w: invalid Opacity %q", ErrInvalid, attr.Value))
			}
			value.Opacity = n
		case "OpacityMask":
			opacityMaskText, hasOpacityMask = attr.Value, true
		case "Name":
			if p.checkNames {
				name, err := p.checkElementName(node, attr.Value)
				if err != nil {
					return nil, err
				}
				value.Name = name
			} else {
				value.Name = attr.Value
			}
		case "FixedPage.NavigateUri":
			nav := attr.Value
			value.NavigateURI = &nav
		case "Data":
			dataText, hasData = attr.Value, true
		case "Fill":
			fillText, hasFill = attr.Value, true
		case "Stroke":
			strokeText, hasStroke = attr.Value, true
		case "StrokeThickness":
			n, err := xmlNumber(attr.Value)
			if err != nil || n < 0 {
				return nil, p.elementError(node, fmt.Errorf("%w: invalid StrokeThickness %q", ErrInvalid, attr.Value))
			}
			value.StrokeThickness = n
		case "StrokeMiterLimit":
			n, err := xmlNumber(attr.Value)
			if err != nil || n < 1 {
				return nil, p.elementError(node, fmt.Errorf("%w: invalid StrokeMiterLimit %q", ErrInvalid, attr.Value))
			}
			value.StrokeMiterLimit = n
		case "StrokeDashOffset":
			n, err := xmlNumber(attr.Value)
			if err != nil {
				return nil, p.elementError(node, fmt.Errorf("%w: invalid StrokeDashOffset %q", ErrInvalid, attr.Value))
			}
			value.StrokeDashOffset = n
		case "StrokeDashCap":
			if !strokeOutlineCapValid(LineCap(attr.Value)) {
				return nil, p.elementError(node, fmt.Errorf("%w: invalid StrokeDashCap %q", ErrInvalid, attr.Value))
			}
			value.StrokeDashCap = LineCap(attr.Value)
		case "StrokeStartLineCap":
			if !strokeOutlineCapValid(LineCap(attr.Value)) {
				return nil, p.elementError(node, fmt.Errorf("%w: invalid StrokeStartLineCap %q", ErrInvalid, attr.Value))
			}
			value.StrokeStartLineCap = LineCap(attr.Value)
		case "StrokeEndLineCap":
			if !strokeOutlineCapValid(LineCap(attr.Value)) {
				return nil, p.elementError(node, fmt.Errorf("%w: invalid StrokeEndLineCap %q", ErrInvalid, attr.Value))
			}
			value.StrokeEndLineCap = LineCap(attr.Value)
		case "StrokeLineJoin":
			join := LineJoin(attr.Value)
			if join != LineJoinMiter && join != LineJoinBevel && join != LineJoinRound {
				return nil, p.elementError(node, fmt.Errorf("%w: invalid StrokeLineJoin %q", ErrInvalid, attr.Value))
			}
			value.StrokeLineJoin = join
		case "SnapsToDevicePixels":
			flag, err := parseVisualBool("SnapsToDevicePixels", attr.Value)
			if err != nil {
				return nil, p.elementError(node, err)
			}
			value.SnapsToDevicePixels = p.allocBool(flag)
		case "StrokeDashArray":
			dashes, err := p.parseStrokeDashArray(attr.Value)
			if err != nil {
				return nil, p.elementError(node, err)
			}
			value.StrokeDashArray = dashes
		case "AutomationProperties.Name":
			value.AutomationName = attr.Value
		case "AutomationProperties.HelpText":
			value.AutomationHelpText = attr.Value
		default:
			return nil, p.elementError(node, fmt.Errorf("%w: unexpected attribute {%s}%s on Path", ErrInvalid, attr.Name.Space, attr.Name.Local))
		}
	}
	var renderTransformChild, clipChild, opacityMaskChild, fillChild, strokeChild, dataChild *xmlElement
	last := -1
	for _, child := range node.Children {
		if child.Name.Space != ns {
			return nil, p.elementError(node, fmt.Errorf("%w: visual child namespace %s", ErrInvalid, child.Name.Space))
		}
		switch child.Name.Local {
		case "Path.RenderTransform":
			if 0 <= last {
				return nil, p.elementError(node, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local))
			}
			if hasRenderTransform {
				return nil, p.elementError(node, fmt.Errorf("%w: attribute and element both specify RenderTransform", ErrInvalid))
			}
			last = 0
			renderTransformChild = child
		case "Path.Clip":
			if 1 <= last {
				return nil, p.elementError(node, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local))
			}
			if hasClip {
				return nil, p.elementError(node, fmt.Errorf("%w: attribute and element both specify Clip", ErrInvalid))
			}
			last = 1
			clipChild = child
		case "Path.OpacityMask":
			if 2 <= last {
				return nil, p.elementError(node, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local))
			}
			if hasOpacityMask {
				return nil, p.elementError(node, fmt.Errorf("%w: attribute and element both specify OpacityMask", ErrInvalid))
			}
			last = 2
			opacityMaskChild = child
		case "Path.Fill":
			if 3 <= last {
				return nil, p.elementError(node, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local))
			}
			if hasFill {
				return nil, p.elementError(node, fmt.Errorf("%w: attribute and element both specify Fill", ErrInvalid))
			}
			last = 3
			fillChild = child
		case "Path.Stroke":
			if 4 <= last {
				return nil, p.elementError(node, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local))
			}
			if hasStroke {
				return nil, p.elementError(node, fmt.Errorf("%w: attribute and element both specify Stroke", ErrInvalid))
			}
			last = 4
			strokeChild = child
		case "Path.Data":
			if 5 <= last {
				return nil, p.elementError(node, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local))
			}
			if hasData {
				return nil, p.elementError(node, fmt.Errorf("%w: attribute and element both specify Data", ErrInvalid))
			}
			last = 5
			dataChild = child
		default:
			return nil, p.elementError(node, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local))
		}
	}
	var err error
	value.RenderTransform, value.RenderTransformResource, err = p.matrixPropertyKeyValue(node, renderTransformChild, "RenderTransform", renderTransformText, hasRenderTransform)
	if err != nil {
		return nil, err
	}
	value.Clip, err = p.geometryPropertyValue(node, clipChild, "Clip", clipText, hasClip)
	if err != nil {
		return nil, err
	}
	value.OpacityMask, err = p.brushPropertyValue(node, opacityMaskChild, "OpacityMask", opacityMaskText, hasOpacityMask)
	if err != nil {
		return nil, err
	}
	value.Data, err = p.geometryPropertyValue(node, dataChild, "Data", dataText, hasData)
	if err != nil {
		return nil, err
	}
	value.Fill, err = p.brushPropertyValue(node, fillChild, "Fill", fillText, hasFill)
	if err != nil {
		return nil, err
	}
	value.Stroke, err = p.brushPropertyValue(node, strokeChild, "Stroke", strokeText, hasStroke)
	if err != nil {
		return nil, err
	}
	return value, nil
}

// parseGlyphElement 单遍校验属性与子元素顺序并构建Glyphs元素，消除FontUri与Indices二次解析
// 入参: node Glyphs元素节点
// 返回: *Glyphs 字形序列元素, error 校验或属性解析错误
func (p *sceneParser) parseGlyphElement(node *xmlElement) (*Glyphs, error) {
	ns := p.ns
	keySpace := p.keySpace
	value := p.allocGlyphs()
	value.Part = p.resources.partOf(node)
	if !p.skipSourceLink {
		value.source = node
	}
	var renderTransformText, clipText, opacityMaskText, fillText string
	var rawUnicode, rawIndices, rawCaretStops string
	var hasRenderTransform, hasClip, hasOpacityMask, hasFill bool
	var hasFontURI, hasEmSize, hasOriginX, hasOriginY, hasCaretStops bool
	for _, attr := range node.Attr {
		if visualIgnoreAttr(attr, keySpace) {
			continue
		}
		if attr.Name.Space == xmlNamespace && attr.Name.Local == "lang" {
			if attr.Value != "" && !fixedLanguageTag(attr.Value) {
				return nil, p.elementError(node, fmt.Errorf("%w: invalid xml:lang on Glyphs", ErrInvalid))
			}
			lang := strings.Trim(attr.Value, " \t\r\n")
			value.Language = &lang
			continue
		}
		if attr.Name.Space != "" {
			return nil, p.elementError(node, fmt.Errorf("%w: unexpected attribute {%s}%s on Glyphs", ErrInvalid, attr.Name.Space, attr.Name.Local))
		}
		switch attr.Name.Local {
		case "RenderTransform":
			renderTransformText, hasRenderTransform = attr.Value, true
		case "Clip":
			clipText, hasClip = attr.Value, true
		case "Opacity":
			n, err := xmlNumber(attr.Value)
			if err != nil || n < 0 || n > 1 {
				return nil, p.elementError(node, fmt.Errorf("%w: invalid Opacity %q", ErrInvalid, attr.Value))
			}
			value.Opacity = n
		case "OpacityMask":
			opacityMaskText, hasOpacityMask = attr.Value, true
		case "Name":
			if p.checkNames {
				name, err := p.checkElementName(node, attr.Value)
				if err != nil {
					return nil, err
				}
				value.Name = name
			} else {
				value.Name = attr.Value
			}
		case "FixedPage.NavigateUri":
			nav := attr.Value
			value.NavigateURI = &nav
		case "FontUri":
			value.FontURI = attr.Value
			parsedFont, err := p.resolveFontURICached(value.Part, attr.Value)
			if err != nil {
				return nil, p.elementError(node, err)
			}
			value.FontPart = parsedFont.fontPart
			value.CollectionIndex, value.HasCollectionIndex = parsedFont.collectionIndex, parsedFont.hasCollectionIndex
			hasFontURI = true
			if p.fastCollectDeps {
				p.recordDepResolved(parsedFont.fontPart, requiredFont, value.Part, "Glyphs", "FontUri")
			}
		case "FontRenderingEmSize":
			n, err := xmlNumber(attr.Value)
			if err != nil || n < 0 {
				return nil, p.elementError(node, fmt.Errorf("%w: missing or invalid FontRenderingEmSize", ErrInvalid))
			}
			value.FontRenderingEmSize = n
			hasEmSize = true
		case "OriginX":
			n, err := xmlNumber(attr.Value)
			if err != nil {
				return nil, p.elementError(node, fmt.Errorf("%w: missing or invalid OriginX", ErrInvalid))
			}
			value.Origin.X = n
			hasOriginX = true
		case "OriginY":
			n, err := xmlNumber(attr.Value)
			if err != nil {
				return nil, p.elementError(node, fmt.Errorf("%w: missing or invalid OriginY", ErrInvalid))
			}
			value.Origin.Y = n
			hasOriginY = true
		case "Fill":
			fillText, hasFill = attr.Value, true
		case "BidiLevel":
			level, err := strconv.ParseInt(strings.Trim(attr.Value, " \t\r\n"), 10, 8)
			if err != nil || level < 0 || level > 61 {
				return nil, p.elementError(node, fmt.Errorf("%w: invalid BidiLevel %q", ErrInvalid, attr.Value))
			}
			value.BidiLevel = int(level)
		case "IsSideways":
			flag, err := parseVisualBool("IsSideways", attr.Value)
			if err != nil {
				return nil, p.elementError(node, err)
			}
			value.IsSideways = flag
		case "StyleSimulations":
			sim := StyleSimulation(attr.Value)
			switch sim {
			case StyleSimulationNone, StyleSimulationItalic, StyleSimulationBold, StyleSimulationBoldItalic:
			default:
				return nil, p.elementError(node, fmt.Errorf("%w: invalid StyleSimulations %q", ErrInvalid, attr.Value))
			}
			value.StyleSimulations = sim
		case "UnicodeString":
			if err := validateUnicodeString(attr.Value, p.format); err != nil {
				return nil, p.elementError(node, fmt.Errorf("UnicodeString: %w", err))
			}
			rawUnicode = attr.Value
			value.Text = strings.TrimPrefix(attr.Value, "{}")
		case "DeviceFontName":
			if err := validateUnicodeString(attr.Value, p.format); err != nil {
				return nil, p.elementError(node, fmt.Errorf("DeviceFontName: %w", err))
			}
			value.DeviceFontName = strings.TrimPrefix(attr.Value, "{}")
		case "Indices":
			rawIndices = attr.Value
		case "CaretStops":
			rawCaretStops = attr.Value
			hasCaretStops = true
		default:
			return nil, p.elementError(node, fmt.Errorf("%w: unexpected attribute {%s}%s on Glyphs", ErrInvalid, attr.Name.Space, attr.Name.Local))
		}
	}
	var renderTransformChild, clipChild, opacityMaskChild, fillChild *xmlElement
	last := -1
	for _, child := range node.Children {
		if child.Name.Space != ns {
			return nil, p.elementError(node, fmt.Errorf("%w: visual child namespace %s", ErrInvalid, child.Name.Space))
		}
		switch child.Name.Local {
		case "Glyphs.RenderTransform":
			if 0 <= last {
				return nil, p.elementError(node, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local))
			}
			if hasRenderTransform {
				return nil, p.elementError(node, fmt.Errorf("%w: attribute and element both specify RenderTransform", ErrInvalid))
			}
			last = 0
			renderTransformChild = child
		case "Glyphs.Clip":
			if 1 <= last {
				return nil, p.elementError(node, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local))
			}
			if hasClip {
				return nil, p.elementError(node, fmt.Errorf("%w: attribute and element both specify Clip", ErrInvalid))
			}
			last = 1
			clipChild = child
		case "Glyphs.OpacityMask":
			if 2 <= last {
				return nil, p.elementError(node, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local))
			}
			if hasOpacityMask {
				return nil, p.elementError(node, fmt.Errorf("%w: attribute and element both specify OpacityMask", ErrInvalid))
			}
			last = 2
			opacityMaskChild = child
		case "Glyphs.Fill":
			if 3 <= last {
				return nil, p.elementError(node, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local))
			}
			if hasFill {
				return nil, p.elementError(node, fmt.Errorf("%w: attribute and element both specify Fill", ErrInvalid))
			}
			last = 3
			fillChild = child
		default:
			return nil, p.elementError(node, fmt.Errorf("%w: unexpected or out-of-order child %s", ErrInvalid, child.Name.Local))
		}
	}
	if !hasEmSize {
		return nil, p.elementError(node, fmt.Errorf("%w: missing or invalid FontRenderingEmSize", ErrInvalid))
	}
	if !hasOriginX {
		return nil, p.elementError(node, fmt.Errorf("%w: missing or invalid OriginX", ErrInvalid))
	}
	if !hasOriginY {
		return nil, p.elementError(node, fmt.Errorf("%w: missing or invalid OriginY", ErrInvalid))
	}
	if !hasFontURI {
		return nil, p.elementError(node, fmt.Errorf("%w: missing FontUri", ErrInvalid))
	}
	if value.IsSideways && value.BidiLevel%2 != 0 {
		return nil, p.elementError(node, fmt.Errorf("%w: sideways Glyphs cannot use an odd BidiLevel", ErrInvalid))
	}
	var err error
	if rawIndices != "" {
		value.Indices, err = p.parseGlyphIndices(rawIndices)
		if err != nil {
			return nil, p.elementError(node, fmt.Errorf("Indices: %w", err))
		}
	}
	glyphCount, err := validateGlyphIndicesUnescaped(value.Indices, value.Text)
	if err != nil {
		return nil, p.elementError(node, err)
	}
	value.glyphCount = glyphCount
	if hasCaretStops {
		if _, err := ParseCaretStops(rawCaretStops, rawUnicode); err != nil {
			return nil, p.elementError(node, err)
		}
		value.CaretStops = strings.Trim(rawCaretStops, " \t\r\n")
	}
	value.RenderTransform, value.RenderTransformResource, err = p.matrixPropertyKeyValue(node, renderTransformChild, "RenderTransform", renderTransformText, hasRenderTransform)
	if err != nil {
		return nil, err
	}
	value.Clip, err = p.geometryPropertyValue(node, clipChild, "Clip", clipText, hasClip)
	if err != nil {
		return nil, err
	}
	value.OpacityMask, err = p.brushPropertyValue(node, opacityMaskChild, "OpacityMask", opacityMaskText, hasOpacityMask)
	if err != nil {
		return nil, err
	}
	value.Fill, err = p.brushPropertyValue(node, fillChild, "Fill", fillText, hasFill)
	if err != nil {
		return nil, err
	}
	value.validated = true
	return value, nil
}

// glyphValue 读取已校验字形序列并确定嵌入字体的包内位置
// 入参: node 字形节点, properties 公共局部属性
// 返回: *Glyphs 字形序列, error 错误信息
func (p *sceneParser) glyphValue(node *xmlElement, properties ElementProperties) (*Glyphs, error) {
	value := p.allocGlyphs()
	value.ElementProperties = properties
	value.FontURI, _ = node.attribute("FontUri")
	parsedFont, err := p.resolveFontURICached(value.Part, value.FontURI)
	if err != nil {
		return nil, p.elementError(node, err)
	}
	value.FontPart = parsedFont.fontPart
	value.CollectionIndex, value.HasCollectionIndex = parsedFont.collectionIndex, parsedFont.hasCollectionIndex
	if text, ok := node.attribute("FontRenderingEmSize"); ok {
		value.FontRenderingEmSize, _ = xmlNumber(text)
	}
	if text, ok := node.attribute("OriginX"); ok {
		value.Origin.X, _ = xmlNumber(text)
	}
	if text, ok := node.attribute("OriginY"); ok {
		value.Origin.Y, _ = xmlNumber(text)
	}
	if text, ok := node.attribute("BidiLevel"); ok {
		value.BidiLevel, _ = strconv.Atoi(strings.Trim(text, " \t\r\n"))
	}
	if text, ok := node.attribute("IsSideways"); ok {
		value.IsSideways = strings.Trim(text, " \t\r\n") == "true"
	}
	if text, ok := node.attribute("StyleSimulations"); ok {
		value.StyleSimulations = StyleSimulation(text)
	}
	if text, ok := node.attribute("UnicodeString"); ok {
		value.Text = strings.TrimPrefix(text, "{}")
	}
	if text, ok := node.attribute("DeviceFontName"); ok {
		value.DeviceFontName = strings.TrimPrefix(text, "{}")
	}
	if text, ok := node.attribute("Indices"); ok {
		value.Indices, _ = p.parseGlyphIndices(text)
	}
	if text, ok := node.attribute("CaretStops"); ok {
		value.CaretStops = strings.Trim(text, " \t\r\n")
	}
	inline, err := p.property(node, "Fill")
	if err != nil {
		return nil, err
	}
	if inline != nil {
		value.Fill, err = p.brush(inline, false)
		return value, err
	}
	fillText, hasFill := node.attribute("Fill")
	value.Fill, err = p.brushPropertyValue(node, nil, "Fill", fillText, hasFill)
	return value, err
}

// propertyChild 校验已定位的单值属性元素并返回其唯一子节点
// 入参: node 属性所属元素, child 已定位的属性元素节点, name 属性名称
// 返回: *xmlElement 内联属性值节点, error 结构或属性错误
func (p *sceneParser) propertyChild(node, child *xmlElement, name string) (*xmlElement, error) {
	if child == nil {
		return nil, nil
	}
	if len(child.Children) != 1 {
		return nil, p.elementError(node, fmt.Errorf("%w: invalid or repeated %s property", ErrInvalid, name))
	}
	if err := geometryXMLNoAttributes(child, formatNamespace(p.format), child.Name.Local); err != nil {
		return nil, p.elementError(child, err)
	}
	return child.Children[0], nil
}

// brushPropertyValue 按已定位的属性元素或属性值解析画刷，避免重复扫描属性与子元素列表
// 入参: node 属性所属节点, child 已定位的属性元素节点, name 属性名, text 属性值, present 是否存在该属性
// 返回: *Brush 画刷，未指定时为nil, error 错误信息
func (p *sceneParser) brushPropertyValue(node, child *xmlElement, name, text string, present bool) (*Brush, error) {
	if child != nil {
		inline, err := p.propertyChild(node, child, name)
		if err != nil {
			return nil, err
		}
		return p.brush(inline, false)
	}
	if !present {
		return nil, nil
	}
	if name != "OpacityMask" && len(text) > 0 && text[0] == '#' {
		part := p.resources.partOf(node)
		if p.shareSolid {
			if cached := p.solidBrushes[sceneSolidBrushKey{part: part, text: text}]; cached != nil {
				return cached, nil
			}
		}
		if len(text) == 7 || len(text) == 9 {
			if v, ok := parseColorHexUint32(text[1:]); ok {
				if p.ns != xpsNamespace && p.ns != openXPSNamespace {
					return nil, p.elementError(node, fmt.Errorf("%w: invalid color namespace", ErrInvalid))
				}
				comps := p.allocRGBComponents()
				comps[0] = float64(v>>16&255) / 255
				comps[1] = float64(v>>8&255) / 255
				comps[2] = float64(v&255) / 255
				alpha := 1.0
				if len(text) == 9 {
					alpha = float64(v>>24) / 255
				}
				brush := p.allocSolidBrush()
				brush.Part = part
				brush.Color = Color{Space: ColorSRGB, Alpha: alpha, Components: comps, Raw: text}
				if p.shareSolid {
					if p.solidBrushes == nil {
						p.solidBrushes = make(map[sceneSolidBrushKey]*Brush, 8)
					}
					p.solidBrushes[sceneSolidBrushKey{part: part, text: text}] = brush
				}
				return brush, nil
			}
		}
	}
	key, reference, err := parseResourceReference(text)
	if err != nil {
		return nil, p.elementError(node, err)
	}
	if reference {
		definition := p.resources.bindingOf(node, name)
		if definition == nil {
			if p.allowUnresolved {
				return nil, nil
			}
			return nil, p.elementError(node, fmt.Errorf("%w: unresolved brush %q", ErrInvalid, key))
		}
		if definition.Key != key || resourceKind(definition.Kind) != "brush" {
			return nil, p.elementError(node, fmt.Errorf("%w: unresolved brush %q", ErrInvalid, key))
		}
		resolved, err := p.brush(definition.Element, true)
		if err != nil {
			return nil, err
		}
		if resolved.ResourceKey == "" || resolved.ResourceKey == key {
			resolved.ResourceKey = key
			return resolved, nil
		}
		refKey := sceneBrushRefKey{element: definition.Element, key: key}
		if cached := p.brushRefs[refKey]; cached != nil {
			return cached, nil
		}
		cloned := cloneSceneBrush(resolved)
		cloned.ResourceKey = key
		if p.brushRefs == nil {
			p.brushRefs = make(map[sceneBrushRefKey]*Brush, 4)
		}
		p.brushRefs[refKey] = cloned
		return cloned, nil
	}
	if name == "OpacityMask" {
		return nil, p.elementError(node, fmt.Errorf("%w: OpacityMask requires a brush", ErrInvalid))
	}
	part := p.resources.partOf(node)
	if p.shareSolid {
		if cached := p.solidBrushes[sceneSolidBrushKey{part: part, text: text}]; cached != nil {
			return cached, nil
		}
	}
	color, err := parseBrushColor(text, p.ns)
	if err != nil {
		return nil, p.elementError(node, err)
	}
	if p.fastCollectDeps && color.Space == ColorContext {
		if err := p.recordDepURI(part, color.ProfileURI, requiredProfile, node.Name.Local, name); err != nil {
			return nil, err
		}
	}
	brush := p.allocSolidBrush()
	brush.Part = part
	brush.Color = color
	if p.shareSolid {
		if p.solidBrushes == nil {
			p.solidBrushes = make(map[sceneSolidBrushKey]*Brush, 8)
		}
		p.solidBrushes[sceneSolidBrushKey{part: part, text: text}] = brush
	}
	return brush, nil
}

// geometryPropertyValue 按已定位的属性元素或属性值解析几何，避免重复扫描属性与子元素列表
// 入参: node 属性所属元素, child 已定位的属性元素节点, name 属性名称, text 属性值, present 是否存在该属性
// 返回: *Geometry 几何数据，未指定时为nil, error 错误信息
func (p *sceneParser) geometryPropertyValue(node, child *xmlElement, name, text string, present bool) (*Geometry, error) {
	if child != nil {
		inline, err := p.propertyChild(node, child, name)
		if err != nil {
			return nil, err
		}
		return p.geometry(inline, false)
	}
	if !present {
		return nil, nil
	}
	key, reference, err := parseResourceReference(text)
	if err != nil {
		return nil, p.elementError(node, err)
	}
	if reference {
		definition, err := p.binding(node, name, key, "PathGeometry")
		if err != nil {
			return nil, err
		}
		if definition == nil {
			return nil, nil
		}
		return p.geometry(definition.Element, true)
	}
	if err := p.budget.charge(1, 0); err != nil {
		return nil, p.elementError(node, err)
	}
	value, err := p.parseGeometry(text)
	if err != nil {
		return nil, p.elementError(node, err)
	}
	return value, nil
}

// matrixPropertyKeyValue 按已定位的属性元素或属性值解析矩阵与静态资源键，避免重复扫描属性与子元素列表
// 入参: node 属性所属元素, child 已定位的属性元素节点, name 属性名称, text 属性值, present 是否存在该属性
// 返回: *Matrix 仿射矩阵，未指定时为nil, string 静态资源键, error 错误信息
func (p *sceneParser) matrixPropertyKeyValue(node, child *xmlElement, name, text string, present bool) (*Matrix, string, error) {
	if child != nil {
		inline, err := p.propertyChild(node, child, name)
		if err != nil {
			return nil, "", err
		}
		value, err := p.matrix(inline, false)
		if err != nil {
			return nil, "", err
		}
		return p.allocMatrix(value), "", nil
	}
	if !present {
		return nil, "", nil
	}
	key, reference, err := parseResourceReference(text)
	if err != nil {
		return nil, "", p.elementError(node, err)
	}
	var value Matrix
	if reference {
		definition, err := p.binding(node, name, key, "MatrixTransform")
		if err != nil {
			return nil, "", err
		}
		if definition == nil {
			return nil, key, nil
		}
		value, err = p.matrix(definition.Element, true)
		if err != nil {
			return nil, "", p.elementError(node, err)
		}
		return p.allocMatrix(value), key, nil
	}
	value, err = ParseMatrix(text)
	if err != nil {
		return nil, "", p.elementError(node, err)
	}
	return p.allocMatrix(value), "", nil
}

// brush 解析画刷并在原定义作用域中绑定视觉内容
// 入参: node 画刷节点, resource 是否为字典定义
// 返回: *Brush 类型化画刷, error 错误信息
func (p *sceneParser) brush(node *xmlElement, resource bool) (*Brush, error) {
	if value := p.brushes[node]; value != nil {
		return value, nil
	}
	if err := p.budget.resource(node); err != nil {
		return nil, p.elementError(node, err)
	}
	var transformResource string
	value, err := parseBrushElement(node, func(key string) (Matrix, error) {
		transformResource = key
		definition, err := p.binding(node, "Transform", key, "MatrixTransform")
		if err != nil {
			return Matrix{}, err
		}
		if definition == nil {
			return IdentityMatrix(), nil
		}
		return p.matrix(definition.Element, true)
	}, resource)
	if err != nil {
		return nil, p.elementError(node, err)
	}
	value.Part = p.resources.partOf(node)
	value.TransformResource = transformResource
	if p.fastCollectDeps {
		switch value.Kind {
		case BrushSolidColor:
			if value.Color.Space == ColorContext {
				if err := p.recordDepURI(value.Part, value.Color.ProfileURI, requiredProfile, node.Name.Local, "Color"); err != nil {
					return nil, err
				}
			}
		case BrushLinearGradient, BrushRadialGradient:
			for _, stop := range value.Stops {
				if stop.Color.Space == ColorContext {
					if err := p.recordDepURI(value.Part, stop.Color.ProfileURI, requiredProfile, "GradientStop", "Color"); err != nil {
						return nil, err
					}
				}
			}
		case BrushImage:
			if err := p.recordDepURI(value.Part, value.ImageSource, requiredImage, "ImageBrush", "ImageSource"); err != nil {
				return nil, err
			}
			if value.ImageProfileURI != "" {
				if err := p.recordDepURI(value.Part, value.ImageProfileURI, requiredProfile, "ImageBrush", "ImageSource"); err != nil {
					return nil, err
				}
			}
		}
	}
	if value.VisualReference != "" {
		definition := p.resources.bindingOf(node, "Visual")
		if definition == nil {
			if !p.allowUnresolved {
				return nil, p.elementError(node, fmt.Errorf("%w: unresolved visual resource", ErrInvalid))
			}
		} else if definition.Key != value.VisualReference || resourceKind(definition.Kind) != "visual" {
			return nil, p.elementError(node, fmt.Errorf("%w: unresolved visual resource", ErrInvalid))
		} else {
			value.Visual, err = p.elementValue(definition.Element)
		}
	} else if value.visualElement != nil {
		value.Visual, err = p.elementValue(value.visualElement)
		if p.skipSourceLink {
			value.visualElement = nil
		}
	}
	if err != nil {
		return nil, err
	}
	if resource {
		if p.brushes == nil {
			p.brushes = make(map[*xmlElement]*Brush, 8)
		}
		p.brushes[node] = value
	}
	return value, nil
}

// geometry 解析内联或资源几何并复用同一页面中的已解析定义
// 入参: node 几何元素, resource 是否为字典中的定义
// 返回: *Geometry 几何数据, error 错误信息
func (p *sceneParser) geometry(node *xmlElement, resource bool) (*Geometry, error) {
	if value := p.geometries[node]; value != nil {
		return value, nil
	}
	if err := p.budget.charge(1, 0); err != nil {
		return nil, p.elementError(node, err)
	}
	value, err := parseGeometryElementLimited(node, func(key string) (Matrix, error) {
		definition, err := p.binding(node, "Transform", key, "MatrixTransform")
		if err != nil {
			return Matrix{}, err
		}
		if definition == nil {
			return IdentityMatrix(), nil
		}
		return p.matrix(definition.Element, true)
	}, resource, p.budget.charge, p.budget.shared(node))
	if err != nil {
		return nil, p.elementError(node, err)
	}
	if resource {
		if p.geometries == nil {
			p.geometries = make(map[*xmlElement]*Geometry, 8)
		}
		p.geometries[node] = value
	}
	p.budget.remember(node, value)
	return value, nil
}

// matrix 读取内联或字典中的矩阵定义
// 入参: node 矩阵元素, resource 是否为字典中的定义
// 返回: Matrix 仿射矩阵, error 错误信息
func (p *sceneParser) matrix(node *xmlElement, resource bool) (Matrix, error) {
	if value, ok := p.matrices[node]; ok {
		return value, nil
	}
	if err := p.budget.charge(1, 0); err != nil {
		return Matrix{}, p.elementError(node, err)
	}
	text, err := geometryXMLMatrixAttr(node, p.ns, resource)
	if err != nil {
		return Matrix{}, p.elementError(node, err)
	}
	if len(node.Children) != 0 {
		return Matrix{}, p.elementError(node, fmt.Errorf("%w: MatrixTransform cannot contain children", ErrInvalid))
	}
	value, err := ParseMatrix(text)
	if err != nil {
		return Matrix{}, p.elementError(node, err)
	}
	if resource {
		if p.matrices == nil {
			p.matrices = make(map[*xmlElement]Matrix, 8)
		}
		p.matrices[node] = value
	}
	return value, nil
}

// geometryProperty 读取几何属性的缩写、资源引用或内联元素
// 入参: node 属性所属元素, name 属性名称
// 返回: *Geometry 几何数据，未指定时为nil, error 错误信息
func (p *sceneParser) geometryProperty(node *xmlElement, name string) (*Geometry, error) {
	inline, err := p.property(node, name)
	if err != nil {
		return nil, err
	}
	if inline != nil {
		return p.geometry(inline, false)
	}
	text, present := node.attribute(name)
	return p.geometryPropertyValue(node, nil, name, text, present)
}

// property 读取单值属性元素并拒绝重复的属性表示
// 入参: node 属性所属元素, name 属性名称
// 返回: *xmlElement 内联属性值，未指定时为nil, error 错误信息
func (p *sceneParser) property(node *xmlElement, name string) (*xmlElement, error) {
	var value *xmlElement
	_, attribute := node.attribute(name)
	for _, child := range node.Children {
		if child.Name.Local != node.Name.Local+"."+name {
			continue
		}
		if value != nil || attribute || len(child.Children) != 1 {
			return nil, p.elementError(node, fmt.Errorf("%w: invalid or repeated %s property", ErrInvalid, name))
		}
		if err := geometryXMLNoAttributes(child, formatNamespace(p.format), child.Name.Local); err != nil {
			return nil, p.elementError(child, err)
		}
		value = child.Children[0]
	}
	return value, nil
}

// binding 取得定义时已解析的资源引用，不在最终字典上重新查找
// 入参: node 属性所属元素, property 属性名称, key 资源键, kind 预期资源类型
// 返回: *resourceDefinition 已绑定定义, error 错误信息
func (p *sceneParser) binding(node *xmlElement, property, key, kind string) (*resourceDefinition, error) {
	definition := p.resources.bindingOf(node, property)
	if definition == nil {
		if p.allowUnresolved {
			return nil, nil
		}
		return nil, p.elementError(node, fmt.Errorf("%w: unresolved %s resource %q", ErrInvalid, property, key))
	}
	if definition.Key != key || definition.Kind != kind {
		return nil, p.elementError(node, fmt.Errorf("%w: unresolved %s resource %q", ErrInvalid, property, key))
	}
	return definition, nil
}

// elementError 为绘制数据错误补充元素所属部件
// 入参: node 出错元素, err 原始错误
// 返回: error 带部件位置的错误信息
func (p *sceneParser) elementError(node *xmlElement, err error) error {
	if node == nil {
		return err
	}
	return wrapPartError(p.resources.partOf(node), node.Name.Local, err)
}

// renderPreparedPrintColor 将已完成准备的打印色彩节点树按图块合成到sRGB设备缓冲并转换为NRGBA图像
// 入参: nodes 已准备场景节点树, bounds 目标设备整数像素范围
// 返回: *image.NRGBA 非预乘sRGB输出图像, error 合成、预算或转换错误
func (r *sceneRenderer) renderPreparedPrintColor(nodes []*sceneNode, bounds image.Rectangle) (*image.NRGBA, error) {
	if r.options.device == nil {
		return nil, fmt.Errorf("%w: print color device target", ErrUnsupported)
	}
	if err := r.options.device.allocate(bounds); err != nil {
		return nil, err
	}
	if bounds.Empty() {
		return image.NewNRGBA(image.Rectangle{}), nil
	}
	var background printNativeColor
	if r.options.background.a != 0 {
		space := ColorScRGB
		if r.options.space == renderSRGB {
			space = ColorSRGB
		}
		background = printNativeColor{
			value: [iccMaxChannels]float64{r.options.background.r / r.options.background.a, r.options.background.g / r.options.background.a, r.options.background.b / r.options.background.a},
			alpha: r.options.background.a,
			space: &printWorkingSpace{space: space, channels: 3},
		}
	}
	if err := runPreparedTiles(r, nodes, bounds, 4, r.acquirePrintSurface, r.releasePrintSurface, func(surface *printSurfaceBuffer, tile image.Rectangle, worker *sceneWorkerState) error {
		return r.printColorTile(nodes, surface, background, tile, worker)
	}); err != nil {
		return nil, err
	}
	return deviceImageToNRGBA(r.options.device.result), nil
}

// renderPrepared 将已完成准备的场景节点树按图块光栅化并降采样到目标范围，支持单核与多核并发执行
// 入参: nodes 已准备场景节点树, bounds 目标设备整数像素范围
// 返回: *image.NRGBA 渲染图像，设备模式下为nil, error 光栅化、颜色转换、预算或取消错误
func (r *sceneRenderer) renderPrepared(nodes []*sceneNode, bounds image.Rectangle) (*image.NRGBA, error) {
	options := r.options
	var output *image.NRGBA
	if options.device != nil {
		if err := options.device.allocate(bounds); err != nil {
			return nil, err
		}
	} else {
		output = image.NewNRGBA(bounds)
	}
	if bounds.Empty() {
		return output, nil
	}
	if err := runPreparedTiles(r, nodes, bounds, 1, r.acquireSurface, r.releaseSurface, func(surface *renderSurface, tile image.Rectangle, worker *sceneWorkerState) error {
		return r.tile(nodes, surface, output, tile, worker)
	}); err != nil {
		return nil, err
	}
	return output, nil
}

// charge 检查取消并从本次调用的共享工作预算中扣除操作数量，标准空Context免除Err方法调用
// 入参: count 待执行的操作数量
// 返回: error 取消或预算不足错误
func (r *sceneRenderer) charge(count uint64) error {
	if contextHasCancel(r.options.context) {
		if err := r.options.context.Err(); err != nil {
			if r.concurrent {
				r.cancelled.Store(true)
			}
			return err
		}
	}
	if r.concurrent {
		if r.cancelled.Load() {
			return context.Canceled
		}
		if count == 0 {
			return nil
		}
		if r.workAtomicMode {
			return r.consumeWorkAtomic(count)
		}
		r.budgetMu.Lock()
		if count > r.work {
			r.budgetMu.Unlock()
			return fmt.Errorf("%w: scene work budget", ErrLimit)
		}
		r.work -= count
		r.budgetMu.Unlock()
		return nil
	}
	if count > r.work {
		return fmt.Errorf("%w: scene work budget", ErrLimit)
	}
	r.work -= count
	return nil
}

// consumeWorkAtomic 无锁原子扣减共享工作预算
// 入参: count 待扣减工作量
// 返回: error 预算不足错误
func (r *sceneRenderer) consumeWorkAtomic(count uint64) error {
	for {
		cur := r.workAtomic.Load()
		if count > cur {
			return fmt.Errorf("%w: scene work budget", ErrLimit)
		}
		if r.workAtomic.CompareAndSwap(cur, cur-count) {
			return nil
		}
	}
}

// chargeWorker 使用工作Goroutine本地64K批量预支预算，消除高频原子加载、CAS争用与标准空Context检查
// 入参: worker 工作Goroutine状态, count 待扣减工作量
// 返回: error 取消或预算不足错误
func (r *sceneRenderer) chargeWorker(worker *sceneWorkerState, count uint64) error {
	if worker == nil || !r.concurrent || !r.workAtomicMode {
		return r.charge(count)
	}
	if contextHasCancel(r.options.context) {
		if err := r.options.context.Err(); err != nil {
			r.cancelled.Store(true)
			return err
		}
	}
	worker.ctxTick++
	if worker.ctxTick&63 == 0 && r.cancelled.Load() {
		return context.Canceled
	}
	if worker.workLocal >= count {
		worker.workLocal -= count
		return nil
	}
	if r.cancelled.Load() {
		return context.Canceled
	}
	need := count - worker.workLocal
	for {
		cur := r.workAtomic.Load()
		if need > cur {
			return fmt.Errorf("%w: scene work budget", ErrLimit)
		}
		take := min(cur, max(need, uint64(65536)))
		if capShare := cur / (r.workerCount * 2); capShare > need && capShare < take {
			take = capShare
		} else if capShare <= need {
			take = need
		}
		if r.workAtomic.CompareAndSwap(cur, cur-take) {
			worker.workLocal = take - need
			return nil
		}
	}
}

// prepare 按声明顺序准备绘制元素，复用资源按各自使用位置解析状态
// 入参: elements 元素列表, transform 祖先有效变换, aliased 继承的边缘模式, depth 当前深度
// 返回: []*sceneNode 独立绘制节点, error 准备错误
func (r *sceneRenderer) prepare(elements []Element, transform Matrix, aliased bool, depth int) ([]*sceneNode, error) {
	if err := r.charge(0); err != nil {
		return nil, err
	}
	if depth > sceneMaxDepth || len(elements) > r.elements {
		return nil, fmt.Errorf("%w: scene depth or element count", ErrLimit)
	}
	r.elements -= len(elements)
	nodes := make([]*sceneNode, 0, len(elements))
	for _, element := range elements {
		if err := r.charge(0); err != nil {
			return nil, err
		}
		if r.active[element] {
			return nil, fmt.Errorf("%w: cyclic visual tree", ErrInvalid)
		}
		r.active[element] = true
		node, err := r.node(element, transform, aliased, depth)
		delete(r.active, element)
		if err != nil {
			return nil, err
		}
		nodes = append(nodes, node)
	}
	return nodes, nil
}

// node 准备单个元素的变换、画刷、几何及隔离分组
// 入参: element 源元素, transform 祖先有效变换, aliased 继承的边缘模式, depth 当前深度
// 返回: *sceneNode 绘制节点, error 带部件位置的准备错误
func (r *sceneRenderer) node(element Element, transform Matrix, aliased bool, depth int) (result *sceneNode, err error) {
	previous := r.printRuntime
	if canvas, ok := element.(*Canvas); ok {
		if plan, present := r.options.printPlan[canvas]; present {
			r.printRuntime = r.printContext[canvas]
			if r.printRuntime == nil {
				r.printRuntime, err = newPrintColorRuntime(plan, r.options.printOptions, r.options.printProfiles, r)
			}
			if err != nil {
				return nil, err
			}
		}
	}
	defer func() { r.printRuntime = previous }()
	var properties *ElementProperties
	kind := ""
	switch value := element.(type) {
	case *Canvas:
		if value != nil {
			properties, kind = &value.ElementProperties, "Canvas"
		}
	case *Path:
		if value != nil {
			properties, kind = &value.ElementProperties, "Path"
		}
	case *Glyphs:
		if value != nil {
			properties, kind = &value.ElementProperties, "Glyphs"
		}
	}
	if properties == nil {
		return nil, fmt.Errorf("%w: missing scene element", ErrInvalid)
	}
	defer func() {
		if err != nil {
			err = wrapPartError(properties.Part, kind, err)
		}
	}()
	if !finite1(properties.Opacity) || properties.Opacity < 0 || properties.Opacity > 1 {
		return nil, fmt.Errorf("%w: element opacity", ErrInvalid)
	}
	if properties.RenderTransform != nil {
		if !geometryFillMatrixFinite(*properties.RenderTransform) {
			return nil, fmt.Errorf("%w: element transform", ErrInvalid)
		}
		transform = strokePathCompose(transform, *properties.RenderTransform)
		if !geometryFillMatrixFinite(transform) {
			return nil, fmt.Errorf("%w: element transform range", ErrLimit)
		}
	}
	if canvas, ok := element.(*Canvas); ok {
		switch canvas.EdgeMode {
		case "":
		case EdgeModeAliased:
			aliased = true
		default:
			return nil, fmt.Errorf("%w: canvas edge mode", ErrInvalid)
		}
	}
	clipAliased := aliased
	if canvas, ok := element.(*Canvas); ok {
		if override, present := r.options.clipAliased[canvas]; present {
			clipAliased = override
		}
	}
	n := &sceneNode{part: properties.Part, kind: kind, opacity: properties.Opacity, aliased: clipAliased, color: r.printRuntime}
	if canvas, ok := element.(*Canvas); ok {
		n.negative = r.options.negative[canvas]
	}
	if geometryMatrixSingular(transform) || properties.Opacity == 0 {
		n.opacity = 0
		return n, nil
	}
	if properties.Clip != nil {
		region, err := r.fill(properties.Clip, transform, clipAliased)
		if err != nil {
			return nil, err
		}
		n.clip = &region
	}
	if properties.OpacityMask != nil {
		n.mask, err = r.brushMode(properties.OpacityMask, transform, aliased, depth, true)
		if err != nil {
			return nil, err
		}
		n.nativeMask = r.nativeSample
		n.maskCached = r.brushMeta.sampleCached
		n.maskGradient = r.brushMeta.gradient
		n.maskImage = r.brushMeta.image
	}
	switch value := element.(type) {
	case *Canvas:
		n.children, err = r.prepare(value.Elements, transform, aliased, depth+1)
	case *Path:
		if value.Fill != nil {
			region, e := r.fill(value.Data, transform, aliased)
			if e != nil {
				return nil, e
			}
			sample, e := r.brush(value.Fill, transform, aliased, depth)
			if e != nil {
				return nil, e
			}
			meta := r.brushMeta
			n.paints = append(n.paints, scenePaint{regions: []rasterRegion{region}, sample: sample, sampleCached: meta.sampleCached, aliased: aliased, native: r.nativeSample, solid: meta.solid, solidColor: meta.solidColor, gradient: meta.gradient, image: meta.image, visualTile: meta.visualTile})
		}
		if value.Stroke != nil {
			if err := r.geometryWork(value.Data); err != nil {
				return nil, err
			}
			edges, e := pathStrokeEdgesContext(r.options.context, value, transform, r.options.tolerance, r.edges, 0)
			if e != nil {
				return nil, e
			}
			r.edges -= len(edges)
			region, e := r.region(edges, GeometryNonZero, aliased)
			if e != nil {
				return nil, e
			}
			sample, e := r.brush(value.Stroke, transform, aliased, depth)
			if e != nil {
				return nil, e
			}
			meta := r.brushMeta
			n.paints = append(n.paints, scenePaint{regions: []rasterRegion{region}, sample: sample, sampleCached: meta.sampleCached, aliased: aliased, native: r.nativeSample, solid: meta.solid, solidColor: meta.solidColor, gradient: meta.gradient, image: meta.image, visualTile: meta.visualTile})
		}
	case *Glyphs:
		n.paints, err = r.glyphPaint(value, transform, aliased, depth)
	}
	if err != nil {
		return nil, err
	}
	for i := range n.paints {
		p := &n.paints[i]
		var paintBounds image.Rectangle
		if len(p.regions) > 1 {
			p.regionBounds = make([]image.Rectangle, len(p.regions))
		}
		if len(p.regions) == 1 {
			p.axisRect = extractAxisAlignedRect(p.regions[0])
		}
		var indices []*rasterRegionYIndex
		for j, region := range p.regions {
			rb := r.regionBounds(region, p.aliased)
			if p.regionBounds != nil {
				p.regionBounds[j] = rb
			}
			paintBounds = paintBounds.Union(rb)
			if !p.axisRect.valid && len(region.edges) >= 64 {
				if idx := buildRasterRegionYIndex(region); idx != nil {
					if indices == nil {
						indices = make([]*rasterRegionYIndex, len(p.regions))
					}
					indices[j] = idx
				}
			}
		}
		p.regionIndices = indices
		p.bounds = paintBounds
		n.bounds = n.bounds.Union(paintBounds)
	}
	for _, child := range n.children {
		n.bounds = n.bounds.Union(child.bounds)
	}
	if n.clip != nil {
		n.clipRect = extractAxisAlignedRect(*n.clip)
		if !n.clipRect.valid && len(n.clip.edges) >= 64 {
			n.clipIndex = buildRasterRegionYIndex(*n.clip)
		}
		n.bounds = n.bounds.Intersect(r.regionBounds(*n.clip, n.aliased))
	}
	return n, nil
}

// regionBounds 计算区域在输出像素空间的保守范围，仅用于图块剔除
// 入参: region 已准备的区域, aliased 边集是否使用输出像素坐标
// 返回: image.Rectangle 向外取整并限制到可寻址坐标的范围
func (r *sceneRenderer) regionBounds(region rasterRegion, aliased bool) image.Rectangle {
	if len(region.edges) == 0 {
		return image.Rectangle{}
	}
	lo, hi := region.edges[0].start, region.edges[0].start
	for _, edge := range region.edges {
		lo.X, lo.Y = min(lo.X, edge.start.X, edge.end.X), min(lo.Y, edge.start.Y, edge.end.Y)
		hi.X, hi.Y = max(hi.X, edge.start.X, edge.end.X), max(hi.Y, edge.start.Y, edge.end.Y)
	}
	scale := 1.0
	if !aliased {
		scale = float64(r.options.samples)
	}
	bound := func(value float64) int { return int(max(float64(-1<<30), min(float64(1<<30), value))) }
	return image.Rect(bound(math.Floor(lo.X/scale)), bound(math.Floor(lo.Y/scale)), bound(math.Ceil(hi.X/scale)), bound(math.Ceil(hi.Y/scale)))
}

// geometryWork 将输入几何规模计入共享准备预算，包括不产生可见边的线段
// 入参: geometry 输入几何
// 返回: error 缺失几何或预算不足错误
func (r *sceneRenderer) geometryWork(geometry *Geometry) error {
	if geometry == nil {
		return fmt.Errorf("%w: missing scene geometry", ErrInvalid)
	}
	if err := r.charge(uint64(len(geometry.Figures))); err != nil {
		return err
	}
	for _, figure := range geometry.Figures {
		if err := r.charge(uint64(len(figure.Segments))); err != nil {
			return err
		}
	}
	return nil
}

// fill 将填充或裁剪几何转换为独立采样区域
// 入参: geometry 输入几何, transform 有效设备变换, aliased 是否按输出像素中心判断归属
// 返回: rasterRegion 采样空间区域, error 几何或资源错误
func (r *sceneRenderer) fill(geometry *Geometry, transform Matrix, aliased bool) (rasterRegion, error) {
	if err := r.geometryWork(geometry); err != nil {
		return rasterRegion{}, err
	}
	edges, err := geometryFillEdges(geometry, transform, r.options.tolerance, r.edges)
	if err != nil {
		return rasterRegion{}, err
	}
	r.edges -= len(edges)
	return r.region(edges, geometry.FillRule, aliased)
}

// region 将独立边集转换到子像素空间，标称描边宽度已在输出设备空间确定
// 入参: edges 本次调用独占的设备边集, rule 填充规则, aliased 是否保留输出像素坐标
// 返回: rasterRegion 采样区域, error 坐标范围错误
func (r *sceneRenderer) region(edges []geometryEdge, rule GeometryFillRule, aliased bool) (rasterRegion, error) {
	if !aliased {
		scale := float64(r.options.samples)
		for i := range edges {
			edges[i].start.X *= scale
			edges[i].start.Y *= scale
			edges[i].end.X *= scale
			edges[i].end.Y *= scale
			if !finite4(edges[i].start.X, edges[i].start.Y, edges[i].end.X, edges[i].end.Y) {
				return rasterRegion{}, fmt.Errorf("%w: scene sampling coordinates", ErrLimit)
			}
		}
	}
	return rasterRegion{edges, rule}, nil
}

// brush 创建使用输出设备坐标的画刷采样器，保留渐变插值空间与合成空间的区别
// 入参: brush 输入画刷, transform 所属元素的有效设备变换, aliased 继承的边缘模式, depth 当前元素深度
// 返回: sceneSample 颜色采样器, error 画刷或能力错误
func (r *sceneRenderer) brush(brush *Brush, transform Matrix, aliased bool, depth int) (sceneSample, error) {
	return r.brushMode(brush, transform, aliased, depth, false)
}

// brushMode 按是否用于透明度掩模创建画刷采样器，透明度掩模图像画刷仅读取透明度通道
// 入参: brush 输入画刷, transform 所属元素的有效设备变换, aliased 继承的边缘模式, depth 当前元素深度, maskOnly 是否仅需透明度掩模
// 返回: sceneSample 颜色采样器, error 画刷或能力错误
func (r *sceneRenderer) brushMode(brush *Brush, transform Matrix, aliased bool, depth int, maskOnly bool) (sceneSample, error) {
	r.nativeSample = nil
	r.brushMeta = sceneBrushMeta{}
	effectiveMask := maskOnly || r.maskOnly
	if r.printRuntime != nil {
		native, err := r.printRuntime.brush(brush, transform, aliased, depth, effectiveMask)
		if err != nil {
			return nil, err
		}
		r.nativeSample = native
		if brush != nil && brush.Kind == BrushVisual {
			r.hasFiltered = true
		}
		return r.printRuntime.previewSample(native), nil
	}
	if brush == nil || !finite1(brush.Opacity) || brush.Opacity < 0 || brush.Opacity > 1 {
		return nil, fmt.Errorf("%w: scene brush", ErrInvalid)
	}
	if err := r.charge(1 + uint64(len(brush.Stops))); err != nil {
		return nil, err
	}
	space := r.options.space
	switch brush.Kind {
	case BrushSolidColor:
		color, err := r.color(brush.Part, brush.Color)
		if err != nil {
			return nil, err
		}
		c, err := renderColorFromColor(color, space)
		if err != nil {
			return nil, err
		}
		c, err = renderColorModulate(c, brush.Opacity, 1)
		if err != nil {
			return nil, err
		}
		r.brushMeta = sceneBrushMeta{solid: true, solidColor: c}
		return func(Point, Point) (renderColor, error) { return c, nil }, nil
	case BrushLinearGradient, BrushRadialGradient:
		brush, err := r.gradientBrush(brush)
		if err != nil {
			return nil, err
		}
		sampler, err := newGradientSampler(brush, transform)
		if err != nil {
			return nil, err
		}
		r.brushMeta = sceneBrushMeta{gradient: sampler}
		return func(point, _ Point) (renderColor, error) {
			return sampler.sampleRenderColor(point, space)
		}, nil
	case BrushImage:
		if r.options.image == nil {
			return nil, fmt.Errorf("%w: scene image source is unavailable", ErrUnsupported)
		}
		data, err := r.options.image(brush)
		if err != nil {
			return nil, err
		}
		sourceIntent := IntentDefault
		if r.options.device != nil {
			sourceIntent = r.options.device.sourceIntent
		}
		sampler, err := newImageSampler(brush, data, transform, space, effectiveMask, sourceIntent, r.options.hdrPeakNits)
		if err != nil {
			return nil, err
		}
		if !effectiveMask && sampler.hdrNominalPeak > 0 {
			r.recordHDRPeakNits(sampler.hdrNominalPeak)
		}
		sampler.ctx = normalizeContext(r.options.context)
		sampler.filterMaxWork, sampler.filterMaxCache = deriveImageFilterLimits(r.options)
		sampler.charge = r.charge
		sampler.reserve = r.reservePixels
		sampler.release = r.releaseLive
		if sampler.filterX || sampler.filterY {
			r.hasFiltered = true
		}
		r.registerCleanup(sampler.releaseFilter)
		cached := func(point, center Point, cache *imageSampleCache) (renderColor, error) {
			return sampler.sampleAtCached(point, center, cache, r.concurrent)
		}
		r.brushMeta = sceneBrushMeta{image: sampler, sampleCached: cached}
		return func(point, center Point) (renderColor, error) {
			if !r.concurrent {
				return sampler.sampleAt(point, center)
			}
			return sampler.sampleAtPooled(point, center)
		}, nil
	case BrushVisual:
		sample, err := r.visualBrush(brush, transform, aliased, depth, effectiveMask)
		if err != nil {
			return nil, err
		}
		cached := r.brushMeta.sampleCached
		tiled := r.brushMeta.visualTile
		r.hasFiltered = true
		r.brushMeta = sceneBrushMeta{visualTile: tiled, sampleCached: cached}
		return sample, nil
	default:
		return nil, fmt.Errorf("%w: scene brush kind %d", ErrUnsupported, brush.Kind)
	}
}

// recordHDRPeakNits 并发安全地记录当前页面实际走HDR PQ或HLG路径的最大标称峰值亮度
// 入参: peak 本图像源的标称峰值亮度（cd/m²）
func (r *sceneRenderer) recordHDRPeakNits(peak float64) {
	if !(peak > 0) || !finite1(peak) {
		return
	}
	for {
		curBits := r.sceneHDRPeakNits.Load()
		if peak <= math.Float64frombits(curBits) {
			return
		}
		if r.sceneHDRPeakNits.CompareAndSwap(curBits, math.Float64bits(peak)) {
			return
		}
	}
}

// acquireSurface 在严格扣除存活像素预算后从对象池租用图块表面
// 入参: bounds 子像素范围
// 返回: *renderSurface 可复用透明表面, error 预算或参数错误
func (r *sceneRenderer) acquireSurface(bounds image.Rectangle) (*renderSurface, error) {
	count, err := validateRenderSurface(bounds, r.options.space, r.options.pixels)
	if err != nil {
		return nil, err
	}
	if err := r.reservePixels(count); err != nil {
		return nil, err
	}
	surface := allocRenderSurfaceRaw(bounds, r.options.space, count)
	surface.reserved = count
	return surface, nil
}

// releaseSurface 归还图块表面到对象池并按原始预留容量精确释放存活像素预算
// 入参: surface 待释放的表面
func (r *sceneRenderer) releaseSurface(surface *renderSurface) {
	count := surface.reserved
	surface.reserved = 0
	releaseRenderSurface(surface)
	r.releaseLive(count)
}

// releaseLive 线程安全地归还已释放的存活像素预算
// 入参: count 已释放的像素数
func (r *sceneRenderer) releaseLive(count int) {
	if count == 0 {
		return
	}
	if r.concurrent {
		r.budgetMu.Lock()
		r.live -= count
		r.budgetMu.Unlock()
		return
	}
	r.live -= count
}

// registerCleanup 线程安全地登记单次绘制结束时执行的资源与存活像素预算清理回调
// 入参: fn 清理回调
func (r *sceneRenderer) registerCleanup(fn func()) {
	if r.concurrent {
		r.budgetMu.Lock()
		r.cleanups = append(r.cleanups, fn)
		r.budgetMu.Unlock()
		return
	}
	r.cleanups = append(r.cleanups, fn)
}

// cleanup 逆序执行已登记的过滤缓存清理回调并归还全部临时存活像素预算
func (r *sceneRenderer) cleanup() {
	for i := len(r.cleanups) - 1; i >= 0; i-- {
		r.cleanups[i]()
	}
	r.cleanups = nil
	if r.boldScratch != nil {
		releaseBoldScratch(r.boldScratch)
		r.boldScratch = nil
	}
	for i, sc := range r.boldWorkers {
		releaseBoldScratch(sc)
		r.boldWorkers[i] = nil
	}
	r.boldWorkers = nil
}

// reservePixels 线程安全地扣减同时存活的像素预算，与隔离表面及预乘缓存共用限额
// 入参: count 待保留的像素数
// 返回: error 像素容量不足错误
func (r *sceneRenderer) reservePixels(count int) error {
	if r.concurrent {
		r.budgetMu.Lock()
		if count < 0 || count > r.options.pixels-r.live {
			r.budgetMu.Unlock()
			return fmt.Errorf("%w: scene live pixel budget", ErrLimit)
		}
		r.live += count
		r.budgetMu.Unlock()
		return nil
	}
	if count < 0 || count > r.options.pixels-r.live {
		return fmt.Errorf("%w: scene live pixel budget", ErrLimit)
	}
	r.live += count
	return nil
}

// acquireIsolatedSurface 在严格检查存活像素预算后按嵌套深度复用工作Goroutine的隔离表面
// 入参: bounds 子像素范围, depth 当前隔离嵌套深度, worker 工作Goroutine独占状态
// 返回: *renderSurface 已清零的隔离表面, error 预算或参数错误
func (r *sceneRenderer) acquireIsolatedSurface(bounds image.Rectangle, depth int, worker *sceneWorkerState) (*renderSurface, error) {
	count, err := validateRenderSurface(bounds, r.options.space, r.options.pixels)
	if err != nil {
		return nil, err
	}
	if err := r.reservePixels(count); err != nil {
		return nil, err
	}
	for len(worker.isolated) <= depth {
		worker.isolated = append(worker.isolated, nil)
	}
	surface := worker.isolated[depth]
	if surface != nil && cap(surface.pixels) >= count {
		surface.bounds = bounds
		surface.space = r.options.space
		surface.pixels = surface.pixels[:count]
		surface.reserved = count
		surface.resetUniform(renderColor{}, r.options.samples)
		return surface, nil
	}
	if surface != nil {
		releaseRenderSurface(surface)
		worker.isolated[depth] = nil
	}
	surface = allocRenderSurfaceRaw(bounds, r.options.space, count)
	surface.reserved = count
	surface.resetUniform(renderColor{}, r.options.samples)
	worker.isolated[depth] = surface
	return surface, nil
}

// tile 绘制独立图块并在预乘空间降采样，图块边缘不改变全局采样坐标
// 入参: nodes 已准备的根节点, surface 本次绘制复用的图块表面, output 输出图像, bounds 输出像素范围, worker 工作Goroutine独占状态
// 返回: error 绘制或颜色转换错误
func (r *sceneRenderer) tile(nodes []*sceneNode, surface *renderSurface, output *image.NRGBA, bounds image.Rectangle, worker *sceneWorkerState) error {
	samples := r.options.samples
	fullSubBounds := image.Rect(bounds.Min.X*samples, bounds.Min.Y*samples, bounds.Max.X*samples, bounds.Max.Y*samples)
	subClip := fullSubBounds
	if r.options.pageSubClip != nil {
		subClip = subClip.Intersect(*r.options.pageSubClip)
	}
	var contentBounds image.Rectangle
	if !subClip.Empty() {
		for _, node := range nodes {
			if node.opacity != 0 {
				if inter := node.bounds.Intersect(bounds); !inter.Empty() {
					contentBounds = contentBounds.Union(inter)
				}
			}
		}
	}
	hasContent := !contentBounds.Empty()
	width := bounds.Dx()
	tilePixels := uint64(width) * uint64(bounds.Dy())
	if !hasContent {
		surface.bounds = fullSubBounds
		surface.pixels = surface.pixels[:surface.bounds.Dx()*surface.bounds.Dy()]
		surface.lazy = false
		surface.pixelMode = false
		surface.compactU8 = false
		if err := r.chargeWorker(worker, tilePixels); err != nil {
			return err
		}
		if r.options.outputColor == PrintColorGrayscale || r.options.outputColor == PrintColorMonochrome {
			if err := r.chargeWorker(worker, tilePixels); err != nil {
				return err
			}
		}
		bg := r.options.background
		if r.options.device != nil {
			hi, lo := bits.Mul64(tilePixels, r.options.device.pixelWork)
			if hi != 0 {
				return fmt.Errorf("%w: scene work budget", ErrLimit)
			}
			if err := r.chargeWorker(worker, lo); err != nil {
				return err
			}
			for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
				for x := bounds.Min.X; x < bounds.Max.X; x++ {
					if err := r.options.device.pixel(x, y, bg, r.options.space, r.options.outputColor); err != nil {
						return err
					}
				}
			}
			return nil
		}
		if bg == (renderColor{}) {
			return nil
		}
		scRGBTonePeak := r.options.hdrPeakNits
		if scRGBTonePeak == 0 {
			scRGBTonePeak = math.Float64frombits(r.sceneHDRPeakNits.Load())
		}
		outColor, err := r.resolveOutputColor(bg, scRGBTonePeak)
		if err != nil {
			return err
		}
		if outColor.A == 0 {
			return nil
		}
		firstOff := (bounds.Min.Y-output.Rect.Min.Y)*output.Stride + (bounds.Min.X-output.Rect.Min.X)*4
		firstRow := output.Pix[firstOff : firstOff+width*4]
		for col := range width {
			dstOff := col * 4
			firstRow[dstOff] = outColor.R
			firstRow[dstOff+1] = outColor.G
			firstRow[dstOff+2] = outColor.B
			firstRow[dstOff+3] = outColor.A
		}
		for y := bounds.Min.Y + 1; y < bounds.Max.Y; y++ {
			outOff := (y-output.Rect.Min.Y)*output.Stride + (bounds.Min.X-output.Rect.Min.X)*4
			copy(output.Pix[outOff:outOff+width*4], firstRow)
		}
		return nil
	}
	renderBounds := bounds
	if r.options.device == nil && contentBounds != bounds {
		renderBounds = contentBounds
		if bg := r.options.background; bg != (renderColor{}) {
			scRGBTonePeak := r.options.hdrPeakNits
			if scRGBTonePeak == 0 {
				scRGBTonePeak = math.Float64frombits(r.sceneHDRPeakNits.Load())
			}
			outColor, err := r.resolveOutputColor(bg, scRGBTonePeak)
			if err != nil {
				return err
			}
			if outColor.A != 0 {
				firstOff := (bounds.Min.Y-output.Rect.Min.Y)*output.Stride + (bounds.Min.X-output.Rect.Min.X)*4
				firstRow := output.Pix[firstOff : firstOff+width*4]
				for col := range width {
					dstOff := col * 4
					firstRow[dstOff] = outColor.R
					firstRow[dstOff+1] = outColor.G
					firstRow[dstOff+2] = outColor.B
					firstRow[dstOff+3] = outColor.A
				}
				for y := bounds.Min.Y + 1; y < bounds.Max.Y; y++ {
					outOff := (y-output.Rect.Min.Y)*output.Stride + (bounds.Min.X-output.Rect.Min.X)*4
					copy(output.Pix[outOff:outOff+width*4], firstRow)
				}
			}
		}
	}
	surface.bounds = image.Rect(renderBounds.Min.X*samples, renderBounds.Min.Y*samples, renderBounds.Max.X*samples, renderBounds.Max.Y*samples)
	surface.pixels = surface.pixels[:surface.bounds.Dx()*surface.bounds.Dy()]
	subClip = subClip.Intersect(surface.bounds)
	surface.resetUniform(r.options.background, samples)
	if surface.pixelMode {
		var suffixStack [64]image.Rectangle
		var suffix []image.Rectangle
		if len(nodes) <= len(suffixStack) {
			suffix = suffixStack[:len(nodes)]
		} else {
			suffix = make([]image.Rectangle, len(nodes))
		}
		var acc image.Rectangle
		for i := len(nodes) - 1; i >= 0; i-- {
			suffix[i] = acc
			if nodes[i].opacity != 0 {
				if inter := nodes[i].bounds.Intersect(renderBounds); !inter.Empty() {
					acc = acc.Union(inter)
				}
			}
		}
		for i, node := range nodes {
			surface.hasAfterBounds = true
			surface.afterBounds = suffix[i]
			if err := r.draw(node, surface, renderBounds, subClip, nil, 0, 0, worker); err != nil {
				return err
			}
		}
		surface.hasAfterBounds = false
		surface.afterBounds = image.Rectangle{}
	} else {
		for _, node := range nodes {
			if err := r.draw(node, surface, renderBounds, subClip, nil, 0, 0, worker); err != nil {
				return err
			}
		}
	}
	blankPixels := tilePixels - uint64(renderBounds.Dx())*uint64(renderBounds.Dy())
	if err := r.chargeWorker(worker, uint64(len(surface.pixels))+blankPixels); err != nil {
		return err
	}
	if r.options.outputColor == PrintColorGrayscale || r.options.outputColor == PrintColorMonochrome {
		if err := r.chargeWorker(worker, tilePixels); err != nil {
			return err
		}
	}
	renderWidth := renderBounds.Dx()
	surfStride := surface.bounds.Dx()
	var rowColorsBuf [sceneTileSize]renderColor
	rowColors := rowColorsBuf[:]
	if renderWidth > len(rowColors) {
		rowColors = make([]renderColor, renderWidth)
	}
	if r.options.device != nil {
		hi, lo := bits.Mul64(tilePixels, r.options.device.pixelWork)
		if hi != 0 {
			return fmt.Errorf("%w: scene work budget", ErrLimit)
		}
		if err := r.chargeWorker(worker, lo); err != nil {
			return err
		}
		for y := renderBounds.Min.Y; y < renderBounds.Max.Y; y++ {
			cy := y - renderBounds.Min.Y
			if surface.lazy && surface.dirtyRows&(uint32(1)<<uint(cy)) == 0 {
				for col := range renderWidth {
					if err := r.options.device.pixel(renderBounds.Min.X+col, y, surface.uniform, r.options.space, r.options.outputColor); err != nil {
						return err
					}
				}
				continue
			}
			rowBase := cy * samples * surfStride
			if surface.pixelMode {
				coarseRow := surface.coarse[cy*surface.coarseW : cy*surface.coarseW+renderWidth]
				sm := surface.subMask[cy]
				if sm == 0 {
					for col := range renderWidth {
						if err := r.options.device.pixel(renderBounds.Min.X+col, y, coarseRow[col], r.options.space, r.options.outputColor); err != nil {
							return err
						}
					}
					continue
				}
				for col := range renderWidth {
					var c renderColor
					if sm&(uint32(1)<<uint(col)) == 0 {
						c = coarseRow[col]
					} else if surface.compactU8 {
						c = downsampleCellU8ToRenderColor(surface.cellU8Slice(col, cy), samples)
					} else {
						switch samples {
						case 2:
							downsample2x2Row(rowColors[col:col+1], surface.pixels[rowBase+col*2:], surfStride, 1)
						case 4:
							downsample4x4Row(rowColors[col:col+1], surface.pixels[rowBase+col*4:], surfStride, 1)
						default:
							downsample8x8Row(rowColors[col:col+1], surface.pixels[rowBase+col*8:], surfStride, 1)
						}
						c = rowColors[col]
					}
					if err := r.options.device.pixel(renderBounds.Min.X+col, y, c, r.options.space, r.options.outputColor); err != nil {
						return err
					}
				}
				continue
			}
			switch samples {
			case 1:
				for col := range renderWidth {
					if err := r.options.device.pixel(renderBounds.Min.X+col, y, surface.pixels[rowBase+col], r.options.space, r.options.outputColor); err != nil {
						return err
					}
				}
			case 2:
				downsample2x2Row(rowColors[:renderWidth], surface.pixels[rowBase:], surfStride, renderWidth)
				for col := range renderWidth {
					if err := r.options.device.pixel(renderBounds.Min.X+col, y, rowColors[col], r.options.space, r.options.outputColor); err != nil {
						return err
					}
				}
			case 4:
				downsample4x4Row(rowColors[:renderWidth], surface.pixels[rowBase:], surfStride, renderWidth)
				for col := range renderWidth {
					if err := r.options.device.pixel(renderBounds.Min.X+col, y, rowColors[col], r.options.space, r.options.outputColor); err != nil {
						return err
					}
				}
			case 8:
				downsample8x8Row(rowColors[:renderWidth], surface.pixels[rowBase:], surfStride, renderWidth)
				for col := range renderWidth {
					if err := r.options.device.pixel(renderBounds.Min.X+col, y, rowColors[col], r.options.space, r.options.outputColor); err != nil {
						return err
					}
				}
			default:
				factor := 1 / float64(samples*samples)
				for col := range renderWidth {
					colBase := col * samples
					var c renderColor
					for j := range samples {
						row := surface.pixels[rowBase+j*surfStride+colBase : rowBase+j*surfStride+colBase+samples]
						for _, p := range row {
							c.r += p.r * factor
							c.g += p.g * factor
							c.b += p.b * factor
							c.a += p.a * factor
						}
					}
					if err := r.options.device.pixel(renderBounds.Min.X+col, y, c, r.options.space, r.options.outputColor); err != nil {
						return err
					}
				}
			}
		}
		return nil
	}
	fastSRGB := r.options.space == renderSRGB && r.options.outputColor != PrintColorGrayscale && r.options.outputColor != PrintColorMonochrome
	scRGBTonePeak := r.options.hdrPeakNits
	if scRGBTonePeak == 0 {
		scRGBTonePeak = math.Float64frombits(r.sceneHDRPeakNits.Load())
	}
	if surface.lazy && surface.dirtyRows == 0 {
		outColor, skip, err := r.resolveTileOutputColor(surface.uniform, fastSRGB, scRGBTonePeak)
		if err != nil {
			return err
		}
		if skip {
			return nil
		}
		firstOff := (renderBounds.Min.Y-output.Rect.Min.Y)*output.Stride + (renderBounds.Min.X-output.Rect.Min.X)*4
		firstRow := output.Pix[firstOff : firstOff+renderWidth*4]
		for col := range renderWidth {
			dstOff := col * 4
			firstRow[dstOff] = outColor.R
			firstRow[dstOff+1] = outColor.G
			firstRow[dstOff+2] = outColor.B
			firstRow[dstOff+3] = outColor.A
		}
		for y := renderBounds.Min.Y + 1; y < renderBounds.Max.Y; y++ {
			outOff := (y-output.Rect.Min.Y)*output.Stride + (renderBounds.Min.X-output.Rect.Min.X)*4
			copy(output.Pix[outOff:outOff+renderWidth*4], firstRow)
		}
		return nil
	}
	pixels := surface.pixels
	var lastC renderColor
	var lastOut color.NRGBA
	hasLast := false
	var cleanRowBuf [sceneTileSize * 4]byte
	var cleanRow []byte
	var cleanOut color.NRGBA
	cleanReady := false
	cleanSkip := false
	for y := renderBounds.Min.Y; y < renderBounds.Max.Y; y++ {
		cy := y - renderBounds.Min.Y
		outOff := (y-output.Rect.Min.Y)*output.Stride + (renderBounds.Min.X-output.Rect.Min.X)*4
		outRow := output.Pix[outOff : outOff+renderWidth*4]
		if surface.lazy && surface.dirtyRows&(uint32(1)<<uint(cy)) == 0 {
			if !cleanReady {
				var err error
				cleanOut, cleanSkip, err = r.resolveTileOutputColor(surface.uniform, fastSRGB, scRGBTonePeak)
				if err != nil {
					return err
				}
				if !cleanSkip && renderWidth <= sceneTileSize {
					cleanRow = cleanRowBuf[:renderWidth*4]
					for col := range renderWidth {
						dstOff := col * 4
						cleanRow[dstOff] = cleanOut.R
						cleanRow[dstOff+1] = cleanOut.G
						cleanRow[dstOff+2] = cleanOut.B
						cleanRow[dstOff+3] = cleanOut.A
					}
				}
				cleanReady = true
			}
			if cleanSkip {
				continue
			}
			if cleanRow != nil {
				copy(outRow, cleanRow)
			} else {
				for col := range renderWidth {
					dstOff := col * 4
					outRow[dstOff] = cleanOut.R
					outRow[dstOff+1] = cleanOut.G
					outRow[dstOff+2] = cleanOut.B
					outRow[dstOff+3] = cleanOut.A
				}
			}
			continue
		}
		rowBase := cy * samples * surfStride
		var srcColors []renderColor
		if surface.pixelMode {
			coarseRow := surface.coarse[cy*surface.coarseW : cy*surface.coarseW+renderWidth]
			sm := surface.subMask[cy]
			if sm == 0 {
				srcColors = coarseRow
			} else if surface.compactU8 && fastSRGB && samples == 8 {
				for col := range renderWidth {
					if sm&(uint32(1)<<uint(col)) != 0 {
						outColor, skip := downsample8x8CellU8ToNRGBA(surface.cellU8Slice(col, cy))
						if skip {
							continue
						}
						dstOff := col * 4
						outRow[dstOff] = outColor.R
						outRow[dstOff+1] = outColor.G
						outRow[dstOff+2] = outColor.B
						outRow[dstOff+3] = outColor.A
						continue
					}
					c := coarseRow[col]
					if c == (renderColor{}) {
						continue
					}
					var outColor color.NRGBA
					if hasLast && c == lastC {
						outColor = lastOut
					} else {
						var skip bool
						var err error
						outColor, skip, err = r.resolveTileOutputColor(c, true, scRGBTonePeak)
						if err != nil {
							return err
						}
						if skip {
							continue
						}
						lastC = c
						lastOut = outColor
						hasLast = true
					}
					dstOff := col * 4
					outRow[dstOff] = outColor.R
					outRow[dstOff+1] = outColor.G
					outRow[dstOff+2] = outColor.B
					outRow[dstOff+3] = outColor.A
				}
				continue
			} else {
				for col := range renderWidth {
					if sm&(uint32(1)<<uint(col)) == 0 {
						rowColors[col] = coarseRow[col]
						continue
					}
					if surface.compactU8 {
						rowColors[col] = downsampleCellU8ToRenderColor(surface.cellU8Slice(col, cy), samples)
						continue
					}
					switch samples {
					case 2:
						downsample2x2Row(rowColors[col:col+1], pixels[rowBase+col*2:], surfStride, 1)
					case 4:
						downsample4x4Row(rowColors[col:col+1], pixels[rowBase+col*4:], surfStride, 1)
					default:
						downsample8x8Row(rowColors[col:col+1], pixels[rowBase+col*8:], surfStride, 1)
					}
				}
				srcColors = rowColors[:renderWidth]
			}
		} else {
			switch samples {
			case 1:
				srcColors = pixels[rowBase : rowBase+renderWidth]
			case 2:
				downsample2x2Row(rowColors[:renderWidth], pixels[rowBase:], surfStride, renderWidth)
				srcColors = rowColors[:renderWidth]
			case 4:
				downsample4x4Row(rowColors[:renderWidth], pixels[rowBase:], surfStride, renderWidth)
				srcColors = rowColors[:renderWidth]
			case 8:
				downsample8x8Row(rowColors[:renderWidth], pixels[rowBase:], surfStride, renderWidth)
				srcColors = rowColors[:renderWidth]
			default:
				factor := 1 / float64(samples*samples)
				for col := range renderWidth {
					colBase := col * samples
					var c renderColor
					for j := range samples {
						row := pixels[rowBase+j*surfStride+colBase : rowBase+j*surfStride+colBase+samples]
						for _, p := range row {
							c.r += p.r * factor
							c.g += p.g * factor
							c.b += p.b * factor
							c.a += p.a * factor
						}
					}
					rowColors[col] = c
				}
				srcColors = rowColors[:renderWidth]
			}
		}
		for col, c := range srcColors {
			if c == (renderColor{}) {
				continue
			}
			var outColor color.NRGBA
			if hasLast && c == lastC {
				outColor = lastOut
			} else {
				if fastSRGB {
					if err := c.validate(); err != nil {
						return err
					}
					alpha := uint8(math.Floor(c.a*255 + 0.5))
					if alpha == 0 {
						continue
					}
					rv, gv, bv := c.r, c.g, c.b
					if c.a != 1 {
						if rv <= 0 {
							rv = 0
						} else if rv >= c.a {
							rv = 1
						} else {
							rv /= c.a
						}
						if gv <= 0 {
							gv = 0
						} else if gv >= c.a {
							gv = 1
						} else {
							gv /= c.a
						}
						if bv <= 0 {
							bv = 0
						} else if bv >= c.a {
							bv = 1
						} else {
							bv /= c.a
						}
					}
					outColor = color.NRGBA{
						R: uint8(math.Floor(colorClamp(rv)*255 + 0.5)),
						G: uint8(math.Floor(colorClamp(gv)*255 + 0.5)),
						B: uint8(math.Floor(colorClamp(bv)*255 + 0.5)),
						A: alpha,
					}
				} else {
					var err error
					outColor, err = r.resolveOutputColor(c, scRGBTonePeak)
					if err != nil {
						return err
					}
				}
				lastC = c
				lastOut = outColor
				hasLast = true
			}
			dstOff := col * 4
			outRow[dstOff] = outColor.R
			outRow[dstOff+1] = outColor.G
			outRow[dstOff+2] = outColor.B
			outRow[dstOff+3] = outColor.A
		}
	}
	return nil
}

// resolveTileOutputColor 将预乘图块像素按当前输出模式转换为NRGBA并指示是否跳过透明写入
// 入参: c 预乘像素颜色, fastSRGB 是否处于sRGB直接输出路径, scRGBTonePeak HDR色调映射峰值亮度
// 返回: color.NRGBA 八位非预乘颜色, bool 是否跳过写入, error 数值或转换错误
func (r *sceneRenderer) resolveTileOutputColor(c renderColor, fastSRGB bool, scRGBTonePeak float64) (color.NRGBA, bool, error) {
	if c == (renderColor{}) {
		return color.NRGBA{}, true, nil
	}
	if fastSRGB {
		if err := c.validate(); err != nil {
			return color.NRGBA{}, false, err
		}
		alpha := uint8(math.Floor(c.a*255 + 0.5))
		if alpha == 0 {
			return color.NRGBA{}, true, nil
		}
		rv, gv, bv := c.r, c.g, c.b
		if c.a != 1 {
			if rv <= 0 {
				rv = 0
			} else if rv >= c.a {
				rv = 1
			} else {
				rv /= c.a
			}
			if gv <= 0 {
				gv = 0
			} else if gv >= c.a {
				gv = 1
			} else {
				gv /= c.a
			}
			if bv <= 0 {
				bv = 0
			} else if bv >= c.a {
				bv = 1
			} else {
				bv /= c.a
			}
		}
		return color.NRGBA{
			R: uint8(math.Floor(colorClamp(rv)*255 + 0.5)),
			G: uint8(math.Floor(colorClamp(gv)*255 + 0.5)),
			B: uint8(math.Floor(colorClamp(bv)*255 + 0.5)),
			A: alpha,
		}, false, nil
	}
	outColor, err := r.resolveOutputColor(c, scRGBTonePeak)
	if err != nil {
		return color.NRGBA{}, false, err
	}
	return outColor, false, nil
}

// resolveOutputColor 按合成色彩空间、HDR色调映射与打印灰度黑白模式将预乘像素转换为NRGBA
// 入参: c 预乘像素颜色, scRGBTonePeak HDR色调映射峰值亮度
// 返回: color.NRGBA 八位非预乘颜色, error 数值或转换错误
func (r *sceneRenderer) resolveOutputColor(c renderColor, scRGBTonePeak float64) (color.NRGBA, error) {
	var outColor color.NRGBA
	var err error
	if r.options.space == renderScRGB && scRGBTonePeak > 0 {
		outColor, err = renderColorToNRGBAToneMapped(c, scRGBTonePeak)
	} else {
		outColor, err = renderColorToNRGBA(c, r.options.space)
	}
	if err != nil {
		return color.NRGBA{}, err
	}
	if r.options.outputColor == PrintColorGrayscale || r.options.outputColor == PrintColorMonochrome {
		outColor, err = renderPrintOutputColor(outColor, r.options.outputColor)
		if err != nil {
			return color.NRGBA{}, err
		}
	}
	return outColor, nil
}

// draw 先完成节点内部绘制，再施加节点裁剪、透明度掩模及整体透明度；纯裁剪节点就地裁剪求交而不分配离屏表面
// 入参: node 绘制节点, target 背景表面, bounds 输出像素范围, subClip 有效子像素半开裁剪范围, clipMask 父级非矩形裁剪掩模, isoDepth 当前隔离嵌套深度, clipDepth 当前非矩形裁剪嵌套深度, worker 工作Goroutine独占状态
// 返回: error 带部件位置的绘制错误
func (r *sceneRenderer) draw(node *sceneNode, target *renderSurface, bounds, subClip image.Rectangle, clipMask *image.Alpha, isoDepth, clipDepth int, worker *sceneWorkerState) (err error) {
	defer func() {
		if err != nil {
			err = wrapPartError(node.part, node.kind, err)
		}
	}()
	if err := r.chargeWorker(worker, 1); err != nil {
		return err
	}
	nodeTile := node.bounds.Intersect(bounds)
	if node.opacity == 0 || nodeTile.Empty() || subClip.Empty() {
		return nil
	}
	samples := r.options.samples
	isolated := node.opacity != 1 || node.mask != nil || node.negative
	surface := target
	nextDepth := isoDepth
	nextClipDepth := clipDepth
	drawBounds := bounds
	childClip := subClip
	childClipMask := clipMask
	if !isolated && node.clip != nil {
		if node.clipRect.valid {
			rectClip := axisAlignedRectSubClip(node.clipRect, node.aliased, samples, subClip)
			if rectClip.Empty() {
				return nil
			}
			childClip = rectClip
		} else {
			clipSub := image.Rect(nodeTile.Min.X*samples, nodeTile.Min.Y*samples, nodeTile.Max.X*samples, nodeTile.Max.Y*samples).Intersect(subClip)
			if clipSub.Empty() {
				return nil
			}
			minY, maxY := float64(clipSub.Min.Y), float64(clipSub.Max.Y)
			if node.aliased {
				minY, maxY = float64(nodeTile.Min.Y), float64(nodeTile.Max.Y)
			}
			clipCost, clipSpan := sceneRegionEdgeCostAndSpan(*node.clip, node.clipIndex, minY, maxY)
			if err := r.chargeWorker(worker, uint64(clipSub.Dx())*uint64(clipSub.Dy())+clipCost); err != nil {
				return err
			}
			for len(worker.clipStack) <= clipDepth {
				worker.clipStack = append(worker.clipStack, &image.Alpha{})
			}
			var clipIndices []*rasterRegionYIndex
			var clipSpans []rasterRegionYSpan
			if node.clipIndex != nil {
				clipIndices = []*rasterRegionYIndex{node.clipIndex}
				clipSpans = []rasterRegionYSpan{clipSpan}
			}
			localMask, err := r.coverageScratchIndexed([]rasterRegion{*node.clip}, clipIndices, clipSpans, node.aliased, clipSub, worker.clipStack[clipDepth], worker)
			if err != nil {
				return err
			}
			if clipMask != nil {
				sceneIntersectAlphaMask(localMask, clipMask)
			}
			childClip = clipSub
			childClipMask = localMask
			nextClipDepth = clipDepth + 1
		}
	}
	if isolated {
		isoBounds := image.Rect(nodeTile.Min.X*samples, nodeTile.Min.Y*samples, nodeTile.Max.X*samples, nodeTile.Max.Y*samples).Intersect(subClip)
		if isoBounds.Empty() {
			return nil
		}
		surface, err = r.acquireIsolatedSurface(isoBounds, isoDepth, worker)
		if err != nil {
			return err
		}
		defer func() {
			count := surface.reserved
			surface.reserved = 0
			r.releaseLive(count)
		}()
		nextDepth = isoDepth + 1
		drawBounds = nodeTile
		childClip = isoBounds
		childClipMask = nil
	}
	scale := float64(samples)
	trackAfter := !isolated && surface.hasAfterBounds
	savedAfter := surface.afterBounds
	childrenUnion := savedAfter
	if trackAfter {
		for _, child := range node.children {
			if child.opacity != 0 {
				if inter := child.bounds.Intersect(drawBounds); !inter.Empty() {
					childrenUnion = childrenUnion.Union(inter)
				}
			}
		}
	}
	for i := range node.paints {
		if trackAfter {
			after := childrenUnion
			for j := i + 1; j < len(node.paints); j++ {
				if inter := node.paints[j].bounds.Intersect(drawBounds); !inter.Empty() {
					after = after.Union(inter)
				}
			}
			surface.afterBounds = after
		}
		paint := &node.paints[i]
		paintTile := paint.bounds.Intersect(drawBounds)
		if paintTile.Empty() {
			continue
		}
		subBounds := image.Rect(paintTile.Min.X*samples, paintTile.Min.Y*samples, paintTile.Max.X*samples, paintTile.Max.Y*samples).Intersect(childClip)
		if subBounds.Empty() {
			continue
		}
		if paint.axisRect.valid {
			fillRect := axisAlignedRectSubClip(paint.axisRect, paint.aliased, samples, subBounds)
			if fillRect.Empty() {
				continue
			}
			minY, maxY := float64(subBounds.Min.Y), float64(subBounds.Max.Y)
			if paint.aliased {
				minY, maxY = float64(paintTile.Min.Y), float64(paintTile.Max.Y)
			}
			var edgeCost uint64
			if !paint.axisRect.empty && paint.axisRect.yLo < maxY && paint.axisRect.yHi > minY {
				edgeCost = 2
			}
			if err := r.chargeWorker(worker, uint64(subBounds.Dx())*uint64(subBounds.Dy())+edgeCost); err != nil {
				return err
			}
			if childClipMask == nil {
				switch {
				case paint.solid:
					err = surface.fillRectSolid(fillRect, paint.solidColor)
				case paint.gradient != nil:
					err = surface.fillRectGradient(fillRect, scale, paint.gradient)
				case paint.image != nil:
					err = surface.fillRectImage(fillRect, scale, paint.image, &worker.imageCache, r.concurrent)
				case paint.visualTile != nil:
					err = surface.fillRectVisualTile(fillRect, scale, paint.visualTile)
				case paint.sampleCached != nil:
					err = surface.fillRectSampleCached(fillRect, scale, paint.sampleCached, &worker.imageCache)
				default:
					err = surface.fillRectSample(fillRect, scale, paint.sample)
				}
			} else {
				maskedRect := fillRect.Intersect(childClipMask.Rect)
				if maskedRect.Empty() {
					continue
				}
				mOff := (maskedRect.Min.Y-childClipMask.Rect.Min.Y)*childClipMask.Stride + (maskedRect.Min.X - childClipMask.Rect.Min.X)
				subMask := &image.Alpha{Pix: childClipMask.Pix[mOff:], Stride: childClipMask.Stride, Rect: maskedRect}
				switch {
				case paint.solid:
					err = surface.paintBinarySolid(subMask, paint.solidColor)
				case paint.gradient != nil:
					err = surface.paintBinaryGradient(subMask, scale, paint.gradient)
				case paint.image != nil:
					err = surface.paintBinaryImage(subMask, scale, paint.image, &worker.imageCache, r.concurrent)
				case paint.visualTile != nil:
					err = surface.paintBinaryVisualTile(subMask, scale, paint.visualTile)
				case paint.sampleCached != nil:
					err = surface.paintBinarySampleCached(subMask, scale, paint.sampleCached, &worker.imageCache)
				default:
					err = surface.paintBinarySample(subMask, scale, paint.sample)
				}
			}
			if err != nil {
				return err
			}
			continue
		}
		regions := paint.regions
		indices := paint.regionIndices
		if len(paint.regionBounds) == len(paint.regions) {
			filtered := worker.regions[:0]
			var filteredIdx []*rasterRegionYIndex
			hasIdx := len(indices) == len(paint.regions)
			if hasIdx {
				filteredIdx = worker.regionIndices[:0]
			}
			for j, rb := range paint.regionBounds {
				if rb.Overlaps(paintTile) {
					filtered = append(filtered, paint.regions[j])
					if hasIdx {
						filteredIdx = append(filteredIdx, indices[j])
					}
				}
			}
			worker.regions = filtered
			if hasIdx {
				worker.regionIndices = filteredIdx
			}
			if len(filtered) == 0 {
				continue
			}
			regions = filtered
			indices = filteredIdx
		}
		minY, maxY := float64(subBounds.Min.Y), float64(subBounds.Max.Y)
		if paint.aliased {
			minY, maxY = float64(paintTile.Min.Y), float64(paintTile.Max.Y)
		}
		var spans []rasterRegionYSpan
		if len(indices) > 0 {
			if cap(worker.regionSpans) < len(regions) {
				worker.regionSpans = make([]rasterRegionYSpan, len(regions))
			} else {
				worker.regionSpans = worker.regionSpans[:len(regions)]
			}
			spans = worker.regionSpans
		}
		var edgeCost uint64
		for j, region := range regions {
			var idx *rasterRegionYIndex
			if j < len(indices) {
				idx = indices[j]
			}
			c, sp := sceneRegionEdgeCostAndSpan(region, idx, minY, maxY)
			edgeCost += c
			if spans != nil {
				spans[j] = sp
			}
		}
		if err := r.chargeWorker(worker, uint64(subBounds.Dx())*uint64(subBounds.Dy())+edgeCost); err != nil {
			return err
		}
		mask, err := r.coverageScratchIndexed(regions, indices, spans, paint.aliased, subBounds, &worker.mask, worker)
		if err != nil {
			return err
		}
		if childClipMask != nil {
			sceneIntersectAlphaMask(mask, childClipMask)
		}
		switch {
		case paint.solid:
			err = surface.paintBinarySolid(mask, paint.solidColor)
		case paint.gradient != nil:
			err = surface.paintBinaryGradient(mask, scale, paint.gradient)
		case paint.image != nil:
			err = surface.paintBinaryImage(mask, scale, paint.image, &worker.imageCache, r.concurrent)
		case paint.visualTile != nil:
			err = surface.paintBinaryVisualTile(mask, scale, paint.visualTile)
		case paint.sampleCached != nil:
			err = surface.paintBinarySampleCached(mask, scale, paint.sampleCached, &worker.imageCache)
		default:
			err = surface.paintBinarySample(mask, scale, paint.sample)
		}
		if err != nil {
			return err
		}
	}
	for ci, child := range node.children {
		if trackAfter {
			after := savedAfter
			for cj := ci + 1; cj < len(node.children); cj++ {
				if node.children[cj].opacity != 0 {
					if inter := node.children[cj].bounds.Intersect(drawBounds); !inter.Empty() {
						after = after.Union(inter)
					}
				}
			}
			surface.afterBounds = after
		}
		if err := r.draw(child, surface, drawBounds, childClip, childClipMask, nextDepth, nextClipDepth, worker); err != nil {
			return err
		}
	}
	if trackAfter {
		surface.afterBounds = savedAfter
	}
	if node.negative {
		if err := r.negative(surface); err != nil {
			return err
		}
	}
	if !isolated {
		return nil
	}
	return r.composite(node, surface, target, drawBounds, clipMask, worker)
}

// coverageScratchIndexed 使用可选预建Y轴区间索引与预查边界生成统一采样空间的二值掩模并复用工作Goroutine缓冲
// 入参: regions 取并集的绘制区域, indices 与regions对齐的可选Y轴区间索引切片, spans 与regions对齐的可选预查区间切片, aliased 是否使用输出像素中心, bounds 子像素裁剪范围, dst 输出掩模缓冲, worker 工作Goroutine独占状态
// 返回: *image.Alpha 仅含零和满覆盖的掩模, error 光栅化错误
func (r *sceneRenderer) coverageScratchIndexed(regions []rasterRegion, indices []*rasterRegionYIndex, spans []rasterRegionYSpan, aliased bool, bounds image.Rectangle, dst *image.Alpha, worker *sceneWorkerState) (*image.Alpha, error) {
	samples := r.options.samples
	coarse := bounds
	if aliased {
		coarse = image.Rect(renderFloorDiv(bounds.Min.X, samples), renderFloorDiv(bounds.Min.Y, samples), renderCeilDiv(bounds.Max.X, samples), renderCeilDiv(bounds.Max.Y, samples))
	}
	scratch := &worker.raster
	coarseDst := dst
	if aliased && samples != 1 {
		coarseDst = &worker.coarse
	}
	partDst := &worker.part
	maxPixels := max(uint64(rasterMaxPixels), uint64(max(0, r.options.pixels)))
	maxEdges := max(rasterMaxEdges, r.options.edges)
	maxWork := max(uint64(rasterMaxWork), r.options.work)
	var mask *image.Alpha
	for first := 0; first < len(regions) || mask == nil; first += rasterMaxRegions {
		last := min(first+rasterMaxRegions, len(regions))
		target := partDst
		if mask == nil {
			target = coarseDst
		}
		var subIdx []*rasterRegionYIndex
		if first < len(indices) {
			subIdx = indices[first:min(last, len(indices))]
		}
		var subSpans []rasterRegionYSpan
		if first < len(spans) {
			subSpans = spans[first:min(last, len(spans))]
		}
		part, err := rasterRegionsCoverageBudgetIndexed(regions[first:last], subIdx, subSpans, coarse, true, 1, maxPixels, maxEdges, maxWork, target, scratch)
		if err != nil {
			return nil, err
		}
		if mask == nil {
			mask = part
		} else {
			for i, value := range part.Pix {
				mask.Pix[i] |= value
			}
		}
	}
	if !aliased || samples == 1 {
		return mask, nil
	}
	count := bounds.Dx() * bounds.Dy()
	if cap(dst.Pix) < count {
		dst.Pix = make([]byte, count)
	} else {
		dst.Pix = dst.Pix[:count]
	}
	dst.Stride = bounds.Dx()
	dst.Rect = bounds
	full := dst
	cw, ch := coarse.Dx(), coarse.Dy()
	fullStride := full.Stride
	for cy := range ch {
		gy := coarse.Min.Y + cy
		yStart := max(bounds.Min.Y, gy*samples)
		yEnd := min(bounds.Max.Y, (gy+1)*samples)
		if yStart >= yEnd {
			continue
		}
		srcRow := mask.Pix[cy*mask.Stride : cy*mask.Stride+cw]
		firstRowOff := (yStart - bounds.Min.Y) * fullStride
		firstRow := full.Pix[firstRowOff : firstRowOff+fullStride]
		for cx, value := range srcRow {
			gx := coarse.Min.X + cx
			xStart := max(bounds.Min.X, gx*samples) - bounds.Min.X
			xEnd := min(bounds.Max.X, (gx+1)*samples) - bounds.Min.X
			for x := xStart; x < xEnd; x++ {
				firstRow[x] = value
			}
		}
		for y := yStart + 1; y < yEnd; y++ {
			dstOff := (y - bounds.Min.Y) * fullStride
			copy(full.Pix[dstOff:dstOff+fullStride], firstRow)
		}
	}
	return full, nil
}

// composite 在统一采样位置施加裁剪及画刷掩模，不量化中间透明度
// 入参: node 隔离节点, source 内部绘制完成的表面, target 背景表面, bounds 当前图块输出像素范围, parentClip 来自父级纯裁剪节点的非矩形裁剪掩模, worker 工作Goroutine独占状态
// 返回: error 裁剪、采样或合成错误
func (r *sceneRenderer) composite(node *sceneNode, source, target *renderSurface, bounds image.Rectangle, parentClip *image.Alpha, worker *sceneWorkerState) error {
	samples := r.options.samples
	compTile := node.bounds.Intersect(bounds)
	if compTile.Empty() {
		return nil
	}
	subBounds := image.Rect(compTile.Min.X*samples, compTile.Min.Y*samples, compTile.Max.X*samples, compTile.Max.Y*samples).Intersect(source.bounds).Intersect(target.bounds)
	if parentClip != nil {
		subBounds = subBounds.Intersect(parentClip.Rect)
	}
	if subBounds.Empty() {
		return nil
	}
	cost := uint64(subBounds.Dx()) * uint64(subBounds.Dy())
	var clipSpan rasterRegionYSpan
	if node.clip != nil {
		minY, maxY := float64(subBounds.Min.Y), float64(subBounds.Max.Y)
		if node.aliased {
			minY, maxY = float64(compTile.Min.Y), float64(compTile.Max.Y)
		}
		if node.clipRect.valid {
			if !node.clipRect.empty && node.clipRect.yLo < maxY && node.clipRect.yHi > minY {
				cost += 2
			}
		} else {
			var clipCost uint64
			clipCost, clipSpan = sceneRegionEdgeCostAndSpan(*node.clip, node.clipIndex, minY, maxY)
			cost += clipCost
		}
	}
	if err := r.chargeWorker(worker, cost); err != nil {
		return err
	}
	var clip *image.Alpha
	if node.clip != nil {
		if node.clipRect.valid {
			subBounds = axisAlignedRectSubClip(node.clipRect, node.aliased, samples, subBounds)
			if subBounds.Empty() {
				return nil
			}
			clip = parentClip
		} else {
			var clipIndices []*rasterRegionYIndex
			var clipSpans []rasterRegionYSpan
			if node.clipIndex != nil {
				clipIndices = []*rasterRegionYIndex{node.clipIndex}
				clipSpans = []rasterRegionYSpan{clipSpan}
			}
			var err error
			clip, err = r.coverageScratchIndexed([]rasterRegion{*node.clip}, clipIndices, clipSpans, node.aliased, subBounds, &worker.clip, worker)
			if err != nil {
				return err
			}
			if parentClip != nil {
				sceneIntersectAlphaMask(clip, parentClip)
			}
		}
	} else if parentClip != nil {
		clip = parentClip
	}
	if node.mask == nil && r.options.space == renderSRGB && source.pixelMode && target.pixelMode && source.rowShift == target.rowShift {
		return r.compositePixelMode(source, target, subBounds, clip, node.opacity)
	}
	sourceLazyZero := false
	if source.lazy && source.dirtyRows == 0 {
		if source.uniform.a == 0 {
			return nil
		}
		if node.mask == nil && r.options.space == renderSRGB && clip == nil {
			if node.opacity == 0 {
				return nil
			}
			fg := source.uniform
			if node.opacity < 1 {
				sa := fg.a * node.opacity
				if sa == 0 {
					return nil
				}
				fg = renderColor{fg.r * node.opacity, fg.g * node.opacity, fg.b * node.opacity, sa}
			}
			return target.fillRectSolid(subBounds, fg)
		}
		source.materializeRows(subBounds.Min.Y, subBounds.Max.Y)
		target.materializeRows(subBounds.Min.Y, subBounds.Max.Y)
	} else {
		if source.pixelMode {
			source.leavePixelMode()
		}
		if target.pixelMode {
			target.leavePixelMode()
		}
		if source.lazy {
			if source.uniform == (renderColor{}) {
				sourceLazyZero = true
			} else {
				source.materializeRows(subBounds.Min.Y, subBounds.Max.Y)
				target.materializeRows(subBounds.Min.Y, subBounds.Max.Y)
			}
		} else if target.lazy {
			target.materializeRows(subBounds.Min.Y, subBounds.Max.Y)
		}
	}
	width := subBounds.Dx()
	srcStride := source.bounds.Dx()
	srcColOff := subBounds.Min.X - source.bounds.Min.X
	dstStride := target.bounds.Dx()
	dstColOff := subBounds.Min.X - target.bounds.Min.X
	scale := float64(samples)
	if node.mask == nil && r.options.space == renderSRGB {
		if node.opacity == 0 {
			return nil
		}
		for y := subBounds.Min.Y; y < subBounds.Max.Y; y++ {
			if sourceLazyZero && source.dirtyRows&(uint32(1)<<(uint(y-source.bounds.Min.Y)>>source.rowShift)) == 0 {
				continue
			}
			var clipRow []byte
			if clip != nil {
				cOff := (y-clip.Rect.Min.Y)*clip.Stride + (subBounds.Min.X - clip.Rect.Min.X)
				clipRow = clip.Pix[cOff : cOff+width]
				if sourceLazyZero && !maskRowNonZero(clipRow) {
					continue
				}
			}
			if target.lazy {
				target.materializeRow(y)
			}
			sOff := (y-source.bounds.Min.Y)*srcStride + srcColOff
			tOff := (y-target.bounds.Min.Y)*dstStride + dstColOff
			srcRow := source.pixels[sOff : sOff+width]
			dstRow := target.pixels[tOff : tOff+width]
			if node.opacity == 1 {
				if clipRow != nil {
					sourceOverRowMaskSRGB(dstRow, srcRow, clipRow)
				} else {
					sourceOverRowSRGB(dstRow, srcRow)
				}
			} else if clipRow != nil {
				sourceOverRowOpacityMaskSRGB(dstRow, srcRow, clipRow, node.opacity)
			} else {
				sourceOverRowOpacitySRGB(dstRow, srcRow, node.opacity)
			}
		}
		return nil
	}
	if node.maskImage != nil {
		worker.imageCache.valid = false
	}
	for y := subBounds.Min.Y; y < subBounds.Max.Y; y++ {
		if sourceLazyZero && source.dirtyRows&(uint32(1)<<(uint(y-source.bounds.Min.Y)>>source.rowShift)) == 0 {
			continue
		}
		var clipRow []byte
		if clip != nil {
			cOff := (y-clip.Rect.Min.Y)*clip.Stride + (subBounds.Min.X - clip.Rect.Min.X)
			clipRow = clip.Pix[cOff : cOff+width]
			if sourceLazyZero && !maskRowNonZero(clipRow) {
				continue
			}
		}
		if target.lazy {
			target.materializeRow(y)
		}
		sOff := (y-source.bounds.Min.Y)*srcStride + srcColOff
		tOff := (y-target.bounds.Min.Y)*dstStride + dstColOff
		srcRow := source.pixels[sOff : sOff+width]
		dstRow := target.pixels[tOff : tOff+width]
		py := (float64(y) + 0.5) / scale
		cy := math.Floor(py) + 0.5
		for col := range width {
			src := srcRow[col]
			if src.a == 0 || clipRow != nil && clipRow[col] == 0 {
				continue
			}
			alpha := 1.0
			if node.mask != nil {
				px := (float64(subBounds.Min.X+col) + 0.5) / scale
				point := Point{px, py}
				var c renderColor
				var err error
				switch {
				case node.maskGradient != nil:
					c, err = node.maskGradient.sampleRenderColor(point, r.options.space)
				case node.maskImage != nil:
					c, err = node.maskImage.sampleAtCached(point, Point{math.Floor(px) + 0.5, cy}, &worker.imageCache, r.concurrent)
				case node.maskCached != nil:
					c, err = node.maskCached(point, Point{math.Floor(px) + 0.5, cy}, &worker.imageCache)
				default:
					c, err = node.mask(point, Point{math.Floor(px) + 0.5, cy})
				}
				if err != nil {
					return err
				}
				alpha = c.a
			}
			c, err := renderColorModulate(src, node.opacity, alpha)
			if err != nil {
				return err
			}
			c, err = renderSourceOver(c, dstRow[col])
			if err != nil {
				return err
			}
			dstRow[col] = c
		}
	}
	return nil
}

// compositePixelMode 在sRGB空间无画刷掩模隔离层合成时保留源与目标表面的pixelMode，均匀粗像素免64x展开且仅局部展开边界像素
// 入参: source 源隔离表面, target 目标背景表面, subBounds 子像素合成范围, clip 可选二值裁剪掩模, opacity 隔离层不透明度
// 返回: error 合成错误
func (r *sceneRenderer) compositePixelMode(source, target *renderSurface, subBounds image.Rectangle, clip *image.Alpha, opacity float64) error {
	if opacity == 0 {
		return nil
	}
	if source.dirtyRows == 0 {
		if source.uniform.a == 0 {
			return nil
		}
		fg := source.uniform
		if opacity < 1 {
			sa := fg.a * opacity
			if sa == 0 {
				return nil
			}
			fg = renderColor{fg.r * opacity, fg.g * opacity, fg.b * opacity, sa}
		}
		if clip == nil {
			return target.fillRectSolid(subBounds, fg)
		}
		samples := 1 << target.rowShift
		shift := target.rowShift
		var fgPack uint32
		fgIsU8 := false
		if target.compactU8 {
			fgPack, fgIsU8 = exactU8RenderColor(fg)
		}
		cy0 := (subBounds.Min.Y - target.bounds.Min.Y) >> shift
		cy1 := ((subBounds.Max.Y - 1 - target.bounds.Min.Y) >> shift) + 1
		cx0 := (subBounds.Min.X - target.bounds.Min.X) >> shift
		cx1 := ((subBounds.Max.X - 1 - target.bounds.Min.X) >> shift) + 1
		for cy := cy0; cy < cy1; cy++ {
			gy0 := target.bounds.Min.Y + (cy << shift)
			for cx := cx0; cx < cx1; cx++ {
				gx0 := target.bounds.Min.X + (cx << shift)
				bm := maskCellBitMask(clip, gx0, gy0, subBounds, samples)
				if bm == 0 {
					continue
				}
				if err := target.paintCellBitMask(cx, cy, bm, fg, fgIsU8, fgPack); err != nil {
					return err
				}
			}
		}
		return nil
	}
	samples := 1 << target.rowShift
	shift := target.rowShift
	var fullCellMask uint64
	if samples == 8 {
		fullCellMask = ^uint64(0)
	} else {
		fullCellMask = (uint64(1) << uint(samples*samples)) - 1
	}
	cy0 := (subBounds.Min.Y - target.bounds.Min.Y) >> shift
	cy1 := ((subBounds.Max.Y - 1 - target.bounds.Min.Y) >> shift) + 1
	cx0 := (subBounds.Min.X - target.bounds.Min.X) >> shift
	cx1 := ((subBounds.Max.X - 1 - target.bounds.Min.X) >> shift) + 1
	colCount := cx1 - cx0
	if colCount <= 0 || cy0 >= cy1 {
		return nil
	}
	srcUniformZero := source.uniform.a == 0
	srcStride := source.bounds.Dx()
	dstStride := target.bounds.Dx()
	rowDeltaY := target.coarseMinY - source.coarseMinY
	colDeltaX := target.coarseMinX - source.coarseMinX
	for cy := cy0; cy < cy1; cy++ {
		sy := cy + rowDeltaY
		srcRowDirty := source.dirtyRows&(uint32(1)<<uint(sy)) != 0
		if !srcRowDirty && srcUniformZero {
			continue
		}
		gy0 := target.bounds.Min.Y + (cy << shift)
		var rectYMask uint8
		if clip == nil {
			rectYMask = rectAxisMask(max(subBounds.Min.Y, gy0)-gy0, min(subBounds.Max.Y, gy0+samples)-gy0)
		}
		var srcSubMask uint32
		if srcRowDirty {
			srcSubMask = source.subMask[sy]
		}
		var needSubCols uint32
		for col := range colCount {
			cx := cx0 + col
			gx0 := target.bounds.Min.X + (cx << shift)
			var bm uint64
			if clip != nil {
				bm = maskCellBitMask(clip, gx0, gy0, subBounds, samples)
			} else {
				bm = axisProductBitMask(rectAxisMask(max(subBounds.Min.X, gx0)-gx0, min(subBounds.Max.X, gx0+samples)-gx0), rectYMask, samples)
			}
			if bm == 0 {
				continue
			}
			sx := cx + colDeltaX
			if srcSubMask&(uint32(1)<<uint(sx)) != 0 {
				needSubCols |= uint32(1) << uint(col)
				continue
			}
			sc := source.uniform
			if srcRowDirty {
				sc = source.coarse[sy*source.coarseW+sx]
			}
			if sc.a == 0 {
				continue
			}
			fg := sc
			if opacity < 1 {
				sa := sc.a * opacity
				if sa == 0 {
					continue
				}
				fg = renderColor{sc.r * opacity, sc.g * opacity, sc.b * opacity, sa}
			}
			var fgPack uint32
			fgIsU8 := false
			if target.compactU8 && bm != fullCellMask {
				fgPack, fgIsU8 = exactU8RenderColor(fg)
			}
			if err := target.paintCellBitMask(cx, cy, bm, fg, fgIsU8, fgPack); err != nil {
				return err
			}
		}
		if needSubCols == 0 {
			continue
		}
		if source.compactU8 {
			source.promoteToFloat64()
		}
		if target.compactU8 {
			target.promoteToFloat64()
		}
		target.ensureCoarseRow(cy)
		expCols := needSubCols
		for expCols != 0 {
			col := bits.TrailingZeros32(expCols)
			expCols &= expCols - 1
			cx := cx0 + col
			if target.subMask[cy]&(uint32(1)<<uint(cx)) == 0 {
				target.expandCellF64(cx, cy)
			}
		}
		syStart := max(subBounds.Min.Y, gy0)
		syEnd := min(subBounds.Max.Y, gy0+samples)
		for needSubCols != 0 {
			cStart := bits.TrailingZeros32(needSubCols)
			shifted := needSubCols >> uint(cStart)
			cRun := bits.TrailingZeros32(^shifted)
			needSubCols &^= uint32((uint64(1)<<uint(cRun) - 1) << uint(cStart))
			subX0 := max(subBounds.Min.X, target.bounds.Min.X+((cx0+cStart)<<shift))
			subX1 := min(subBounds.Max.X, target.bounds.Min.X+((cx0+cStart+cRun)<<shift))
			spanW := subX1 - subX0
			if spanW <= 0 {
				continue
			}
			srcXOff := subX0 - source.bounds.Min.X
			dstXOff := subX0 - target.bounds.Min.X
			for y := syStart; y < syEnd; y++ {
				sOff := (y-source.bounds.Min.Y)*srcStride + srcXOff
				tOff := (y-target.bounds.Min.Y)*dstStride + dstXOff
				srcRow := source.pixels[sOff : sOff+spanW]
				dstRow := target.pixels[tOff : tOff+spanW]
				if clip != nil {
					cOff := (y-clip.Rect.Min.Y)*clip.Stride + (subX0 - clip.Rect.Min.X)
					clipRow := clip.Pix[cOff : cOff+spanW]
					if opacity == 1 {
						sourceOverRowMaskSRGB(dstRow, srcRow, clipRow)
					} else {
						sourceOverRowOpacityMaskSRGB(dstRow, srcRow, clipRow, opacity)
					}
				} else if opacity == 1 {
					sourceOverRowSRGB(dstRow, srcRow)
				} else {
					sourceOverRowOpacitySRGB(dstRow, srcRow, opacity)
				}
			}
		}
	}
	return nil
}

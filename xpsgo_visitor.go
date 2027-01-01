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
	"context"
	"errors"
	"fmt"
	"math"
	"slices"
	"sort"
	"strconv"
	"strings"
	"unicode/utf8"
)

// defaultWalkMaxBrushDepth 等常量定义场景遍历器默认深度、分辨率与预算上限
const (
	defaultWalkMaxBrushDepth = 8
	defaultWalkFallbackDPI   = 96.0
	defaultWalkMaxElements   = 1 << 20
	defaultWalkMaxGlyphs     = 1 << 20
	defaultWalkMaxFonts      = 256
	defaultWalkMaxFontBytes  = 64 << 20
)

// WalkGroupCanvas 等常量表示场景遍历器进入或离开的隔离组类别
const (
	// WalkGroupCanvas 表示由Canvas节点开启的隔离渲染组
	WalkGroupCanvas WalkGroupKind = iota
	// WalkGroupVisualBrush 表示展开非平铺VisualBrush内容时开启的隔离渲染组
	WalkGroupVisualBrush
	// WalkGroupVisualBrushTile 表示展开平铺VisualBrush单瓦片内容时开启的隔离渲染组
	WalkGroupVisualBrushTile
)

// FallbackNone 等位掩码常量表示场景遍历事件触发光栅化回退或特殊矢量合成的原因
const (
	// FallbackNone 表示无光栅化回退或特殊合成标记
	FallbackNone FallbackReason = 0
	// FallbackOpacityMask 表示元素或祖先存在OpacityMask透明度蒙版
	FallbackOpacityMask FallbackReason = 1 << (iota - 1)
	// FallbackVisualBrush 表示存在未矢量展开的VisualBrush
	FallbackVisualBrush
	// FallbackVisualBrushTile 表示存在平铺模式的VisualBrush
	FallbackVisualBrushTile
	// FallbackImageTile 表示ImageBrush启用了平铺模式
	FallbackImageTile
	// FallbackImageViewbox 表示ImageBrush仅裁剪源图像局部Viewbox区域或物理尺寸不可用
	FallbackImageViewbox
	// FallbackBitmapFont 表示字形使用了纯位图字体或字体轮廓不可用
	FallbackBitmapFont
	// FallbackMissingWatermarkFont 表示拼版水印缺少可用字体配置或物化失败
	FallbackMissingWatermarkFont
	// FallbackPrintGrayscale 表示打印纸面使用灰度或黑白单色输出模式
	FallbackPrintGrayscale
	// FallbackPrintNegative 表示打印放置使用反相负片输出
	FallbackPrintNegative
	// FallbackTranslucentFillStroke 表示路径同时含填充与描边且局部不透明度小于一
	FallbackTranslucentFillStroke
	// FallbackGlyphOutline 表示字形矢量轮廓提取或粗体轮廓扩张失败
	FallbackGlyphOutline
)

// ErrSkipGroup 指示SceneVisitor.EnterGroup跳过当前隔离组的后代遍历及对应LeaveGroup回调并继续同级后续元素
var ErrSkipGroup = errors.New("skip group")

// WalkGroupKind 表示场景遍历器进入或离开的隔离组类别
type WalkGroupKind uint8

// FallbackReason 表示场景遍历事件触发光栅化回退或特殊矢量合成的位掩码原因
type FallbackReason uint32

// WalkOptions 设置场景遍历器的画刷展开深度、平铺瓦片展开、字形轮廓解析、不可见元数据保留、根变换、水印、签名验证、回退分辨率及资源上限
// MaxBrushDepth默认8、RenderFallbackDPI默认96（负值返回ErrInvalid），Limits零值字段沿用阅读器上限
// Transform可左乘PrintSheet.BackFlipTransform()用于背面遍历；Watermark省略时含水印放置标记FallbackMissingWatermarkFont与NeedsRasterFallback
type WalkOptions struct {
	MaxBrushDepth          int
	ExpandVisualBrush      bool
	ExpandTiledVisualBrush bool
	ResolveGlyphOutlines   bool
	IncludeInvisible       bool
	RenderFallbackDPI      float64
	Transform              *Matrix
	Watermark              *PrintWatermarkOptions
	Signatures             *PrintSignatureOptions
	Limits                 Limits
}

// WalkClip 保存单层裁切路径几何、生效时的累计仿射变换矩阵及定义时的锯齿边缘模式
type WalkClip struct {
	Geometry *Geometry
	Matrix   Matrix
	Aliased  bool
}

// WalkState 保存当前遍历节点累计的规范化图形与文档状态，Index、DocumentIndex与PageIndex为零基页号（辅助页均为-1）
// PlacementIndex在WalkPrintSide中为零基放置序号，普通单页遍历固定为-1；IsWatermark标记当前节点属于物化水印子树
// PageWidth、PageHeight、PageContentBox与PageBleedBox保存当前源页面96DPI尺寸与盒子元数据
// Opacity为扁平累计不透明度，EdgeMode自祖先Canvas向下继承，按EnterGroup/LeaveGroup构建隔离组应使用LocalOpacity避免双重乘算
// PrintColor、PrintColorPlan、Negative与SignaturePolicy在WalkPrintSide中透传自当前纸面与放置，普通单页遍历保持零值
// Clip切片、Geometry指针、OpacityMask指针、PrintColorPlan指针及底层数据均为只读零拷贝视图，仅在当前回调返回前有效，不得修改且回调返回后不得保留任何指针或切片引用（如需跨回调保留请自行深拷贝）
type WalkState struct {
	PagePart        string
	PageWidth       float64
	PageHeight      float64
	PageContentBox  Rect
	PageBleedBox    Rect
	Index           int
	DocumentIndex   int
	PageIndex       int
	PlacementIndex  int
	Matrix          Matrix
	Clip            []WalkClip
	Opacity         float64
	OpacityMask     *Brush
	EdgeMode        EdgeMode
	Language        string
	NavigateURI     string
	Name            string
	PrintColor      PrintColor
	PrintColorPlan  *PrintColorPlan
	Negative        bool
	IsWatermark     bool
	SignaturePolicy PrintSignaturePolicy
	clipTail        *walkClipNode
}

// WalkPlacementEvent 保存拼版纸面进入或离开单个源页放置时的序号、放置描述、初始状态及放置级回退原因
// State内所有指针、切片及底层数据均为只读零拷贝视图，仅在当前回调返回前有效，不得修改且回调返回后不得保留任何指针或切片引用（如需跨回调保留请自行深拷贝）
type WalkPlacementEvent struct {
	PlacementIndex      int
	Placement           PrintPlacement
	State               WalkState
	NeedsRasterFallback bool
	FallbackReasons     FallbackReason
}

// WalkPathEvent 保存规范化后的路径绘制事件及精细化回退原因位掩码
// State.Opacity为扁平累计不透明度，LocalOpacity为当前路径自身不透明度，供配合隔离组回调使用
// Data、Fill、Stroke、StrokeDashArray、SnapsToDevicePixels、Element返回值及State内所有指针、切片与底层数据均为只读零拷贝视图，仅在当前回调返回前有效，不得修改且回调返回后不得保留任何指针或切片引用（如需跨回调保留请自行深拷贝）
type WalkPathEvent struct {
	State               WalkState
	LocalOpacity        float64
	Data                *Geometry
	Fill                *Brush
	Stroke              *Brush
	StrokeThickness     float64
	StrokeDashArray     []float64
	StrokeDashOffset    float64
	StrokeDashCap       LineCap
	StrokeStartLineCap  LineCap
	StrokeEndLineCap    LineCap
	StrokeLineJoin      LineJoin
	StrokeMiterLimit    float64
	SnapsToDevicePixels *bool
	AutomationName      string
	AutomationHelpText  string
	NeedsRasterFallback bool
	FallbackReasons     FallbackReason
	FallbackDPI         float64
	element             *Path
}

// WalkGlyphsEvent 保存规范化字形序列、定位结果与按需提取的矢量轮廓，State.Opacity为累计不透明度，LocalOpacity为自身不透明度
// FontURI为包根绝对URI（含可选#CollectionIndex），Outlines按Glyphs顺序保存字体设计单位轮廓（含粗体扩张）及最终Transform
// Fill、Indices、Glyphs、Outlines及其元素、Element返回值与State内所有指针、切片及底层数据均为只读零拷贝视图，仅在当前回调返回前有效，不得修改且回调返回后不得保留任何指针或切片引用（如需跨回调保留请自行深拷贝）
type WalkGlyphsEvent struct {
	State               WalkState
	LocalOpacity        float64
	FontURI             string
	FontPart            string
	CollectionIndex     uint32
	HasCollectionIndex  bool
	FontSize            float64
	Origin              Point
	Text                string
	Indices             []GlyphCluster
	BidiLevel           int
	IsSideways          bool
	StyleSimulations    StyleSimulation
	CaretStops          string
	DeviceFontName      string
	Fill                *Brush
	Glyphs              []GlyphPosition
	Outlines            []*Geometry
	NeedsRasterFallback bool
	FallbackReasons     FallbackReason
	FallbackDPI         float64
	ascender            float64
	descender           float64
	unitsPerEm          float64
	element             *Glyphs
}

// WalkImageEvent 保存ImageBrush驱动的图像绘制事件；默认及拆分派发场景下State.Opacity已计入Brush.Opacity，LocalOpacity为宿主路径与Brush.Opacity局部乘积，Element()已清除Stroke并将有效ImageBrush.Opacity归一为1
// 若未注册Path回调且宿主路径同时含Stroke而触发整路径回退，则State.Opacity与LocalOpacity保持宿主路径不透明度，Element()保留完整Fill、Stroke与原始ImageBrush.Opacity
// ImageTransform已包含State.Matrix并将96DPI源图像映射至页面或纸面坐标，ImageExtent为源图像96DPI物理尺寸，Bounds与ClipPath保持元素局部坐标
// Brush、ClipPath、Element返回值及State内所有指针、切片与底层数据均为只读零拷贝视图，仅在当前回调返回前有效，不得修改且回调返回后不得保留任何指针或切片引用（如需跨回调保留请自行深拷贝）
type WalkImageEvent struct {
	State               WalkState
	LocalOpacity        float64
	ImagePart           string
	ImageProfilePart    string
	ImageExtent         Point
	Brush               *Brush
	ImageTransform      Matrix
	Bounds              Rect
	ClipPath            *Geometry
	TileMode            TileMode
	NeedsRasterFallback bool
	FallbackReasons     FallbackReason
	FallbackDPI         float64
	element             *Path
}

// WalkGroupEvent 保存进入或离开Canvas与VisualBrush隔离组时的图形状态信息
// State.Opacity为扁平累计不透明度，LocalOpacity为本层隔离组不透明度，HostData与HostMatrix在VisualBrush组中提供宿主轮廓与变换
// Brush、HostData、Element返回值及State内所有指针、切片与底层数据均为只读零拷贝视图，仅在当前回调返回前有效，不得修改且回调返回后不得保留任何指针或切片引用（如需跨回调保留请自行深拷贝）
type WalkGroupEvent struct {
	State               WalkState
	Kind                WalkGroupKind
	Brush               *Brush
	HostData            *Geometry
	HostMatrix          Matrix
	LocalOpacity        float64
	EdgeMode            EdgeMode
	AutomationName      string
	AutomationHelpText  string
	NeedsRasterFallback bool
	FallbackReasons     FallbackReason
	FallbackDPI         float64
	element             *Canvas
}

// SceneVisitor 定义按绘制顺序接收页面与拼版场景事件的可选回调集合
// 各回调交付的所有事件指针、切片及底层数据仅在当前回调返回前只读有效，不得修改且不得在回调返回后保留任何指针或切片引用（如需跨回调保留请自行深拷贝）
type SceneVisitor struct {
	EnterPlacement func(WalkPlacementEvent) error
	LeavePlacement func(WalkPlacementEvent) error
	EnterGroup     func(ctx context.Context, event WalkGroupEvent) error
	LeaveGroup     func(ctx context.Context, event WalkGroupEvent) error
	Path           func(ctx context.Context, event WalkPathEvent) error
	Glyphs         func(ctx context.Context, event WalkGlyphsEvent) error
	Image          func(ctx context.Context, event WalkImageEvent) error
	Diagnostic     func(diag Diagnostic)
}

// walkConfiguration 保存归一化后的场景遍历参数
type walkConfiguration struct {
	maxBrushDepth          int
	expandVisualBrush      bool
	expandTiledVisualBrush bool
	resolveGlyphOutlines   bool
	includeInvisible       bool
	fallbackDPI            float64
	rootTransform          Matrix
	watermark              *PrintWatermarkOptions
	signatures             *PrintSignatureOptions
	limits                 Limits
}

// walkImageExtent 缓存源图像在96DPI物理坐标系下的完整宽高，用于识别局部Viewbox裁剪
type walkImageExtent struct {
	width  float64
	height float64
	ok     bool
}

// walkClipNode 为不可变持久化裁切栈链表节点，零拷贝共享祖先前缀并按需缓存只读切片视图
type walkClipNode struct {
	parent  *walkClipNode
	clip    WalkClip
	depth   int
	cached  []WalkClip
	slabGen uint32
	slabEnd int
}

// sceneWalker 保存单次场景遍历的私有缓存、递归保护状态及资源预算
type sceneWalker struct {
	reader              *Reader
	visitor             *SceneVisitor
	config              walkConfiguration
	forceRasterFallback bool
	inheritedReasons    FallbackReason
	remainingElements   int
	remainingGlyphs     int
	remainingFontBytes  int64
	remainingBoldEdges  int
	remainingBoldWork   uint64
	remainingBoldExact  int
	maxFonts            int
	maxDepth            int
	activeElements      map[Element]bool
	activeBrushes       map[*Brush]bool
	fontData            map[string][]byte
	fontFaces           map[fontCacheKey]*fontSource
	rawFontFaces        map[fontCacheKey]*fontSource
	fontURIs            map[fontCacheKey]string
	imageExtents        map[string]walkImageExtent
	rawImageExtents     map[string]walkImageExtent
	glyphPosArena       []GlyphPosition
	clipNodeArena       []walkClipNode
	clipSlab            []WalkClip
	clipSlabGen         uint32
	warnCollect         func(Diagnostic)
	warnFlush           func()
	ownedPage           bool
}

// DefaultWalkOptions 返回场景遍历器的默认配置，采用八层画刷上限、九十六DPI回退分辨率及默认资源上限
// 返回: WalkOptions 场景遍历选项
func DefaultWalkOptions() WalkOptions {
	return WalkOptions{
		MaxBrushDepth:     defaultWalkMaxBrushDepth,
		RenderFallbackDPI: defaultWalkFallbackDPI,
		Limits:            DefaultLimits(),
	}
}

// walkResourceBudgets 依据调用方Limits派生遍历与水印物化预算，零值回退默认且不压低调用方显式配置的更高上限
// 入参: limits 归一化资源上限
// 返回: int 元素上限, int 字形上限, int 最大字体面数, int64 字体总字节上限
func walkResourceBudgets(limits Limits) (int, int, int, int64) {
	elements := defaultWalkMaxElements
	if limits.MaxXMLNodes > 0 {
		elements = limits.MaxXMLNodes
	}
	glyphs := defaultWalkMaxGlyphs
	if limits.MaxXMLNodes > glyphs {
		glyphs = limits.MaxXMLNodes
	}
	fonts := defaultWalkMaxFonts
	if limits.MaxPartCount > 0 {
		fonts = limits.MaxPartCount
	}
	fontBytes := int64(defaultWalkMaxFontBytes)
	if limits.MaxPackageBytes > 0 {
		fontBytes = limits.MaxPackageBytes
	}
	return elements, glyphs, fonts, fontBytes
}

// newSceneWalker 创建单次遍历独占的场景遍历器状态
// 入参: r 阅读器实例, visitor 事件回调集合, config 归一化配置
// 返回: *sceneWalker 遍历器实例
func newSceneWalker(r *Reader, visitor *SceneVisitor, config walkConfiguration) *sceneWalker {
	if visitor == nil {
		visitor = &SceneVisitor{}
	}
	elements, glyphs, maxFonts, fontBudget := walkResourceBudgets(config.limits)
	boldDefaults := defaultSceneRenderOptions()
	boldEdges := max(boldDefaults.edges, elements)
	maxDepth := config.limits.MaxXMLDepth
	if maxDepth <= 0 {
		maxDepth = DefaultLimits().MaxXMLDepth
	}
	var warn func(Diagnostic)
	if r != nil {
		warn = r.warning
	}
	warnCollect, warnFlush := newWarningBuffer(warn)
	return &sceneWalker{
		reader:             r,
		visitor:            visitor,
		config:             config,
		remainingElements:  elements,
		remainingGlyphs:    glyphs,
		remainingFontBytes: fontBudget,
		remainingBoldEdges: boldEdges,
		remainingBoldWork:  boldDefaults.work,
		remainingBoldExact: rasterMaxExact,
		maxFonts:           maxFonts,
		maxDepth:           maxDepth,
		warnCollect:        warnCollect,
		warnFlush:          warnFlush,
	}
}

// pathHasInvisibleMetadata 判断路径元素是否携带超链接、名称或无障碍属性元数据
// 入参: path 路径元素, inheritedURI 当前有效超链接URI
// 返回: bool 是否需要作为不可见逻辑热区或无障碍元素保留
func pathHasInvisibleMetadata(path *Path, inheritedURI string) bool {
	return inheritedURI != "" || path.Name != "" || path.AutomationName != "" || path.AutomationHelpText != ""
}

// walkBrushFallbackReasons 计算画刷自身引入的回退原因位掩码
// 入参: brush 待分析画刷
// 返回: FallbackReason 画刷对应的回退位掩码
func walkBrushFallbackReasons(brush *Brush) FallbackReason {
	if brush == nil {
		return FallbackNone
	}
	switch brush.Kind {
	case BrushVisual:
		if brush.TileMode != TileNone {
			return FallbackVisualBrushTile
		}
		return FallbackVisualBrush
	case BrushImage:
		if brush.TileMode != TileNone {
			return FallbackImageTile
		}
		return FallbackNone
	default:
		return FallbackNone
	}
}

// walkPlaceOneGlyph 无闭包单步计算字形编号、排版位置、Kahan累计进位与页面坐标定位
// 入参: source 字体源, metrics 字体度量, yMax 竖排顶部回调, needsYMax 是否需查顶部, entry 字形条目, r 首码点, start 文本UTF-16起始位置, end 文本UTF-16结束位置, clusterIndex 簇号, runOrigin 起始原点, direction 行进方向, scale 设计单位缩放因子, metricScale 百分之一em缩放因子, baseA 基础矩阵A分量, baseB 基础矩阵B分量, baseC 基础矩阵C分量, baseD 基础矩阵D分量, rtl 是否从右向左, sideways 是否竖排侧置, bold 是否粗体模拟, transform 累计页面变换, total Kahan累计步进, compensation Kahan补偿值, usedCmap 是否触发cmap查询指针
// 返回: GlyphPosition 页面坐标定位, float64 更新total, float64 更新compensation, error 定位/字体错误, error 页面数值范围错误
func walkPlaceOneGlyph(source *fontSource, metrics *fontMetrics, yMax func(uint16) (float64, error), needsYMax bool, entry GlyphIndex, r rune, start, end, clusterIndex int, runOrigin Point, direction, scale, metricScale, baseA, baseB, baseC, baseD float64, rtl, sideways, bold bool, transform Matrix, total, compensation float64, usedCmap *bool) (GlyphPosition, float64, float64, error, error) {
	gid := entry.Index
	if !entry.HasIndex {
		*usedCmap = true
		var err error
		gid, err = source.glyphIndex(r)
		if err != nil {
			return GlyphPosition{}, 0, 0, fmt.Errorf("glyph lookup: %w", err), nil
		}
	}
	if gid >= metrics.numGlyphs {
		return GlyphPosition{}, 0, 0, fmt.Errorf("%w: glyph index %d exceeds font glyph count", ErrInvalid, gid), nil
	}
	nominal := Point{X: runOrigin.X + direction*total, Y: runOrigin.Y}
	origin := nominal
	if entry.HasUOffset {
		origin.X += direction * entry.UOffset * metricScale
	}
	if entry.HasVOffset {
		origin.Y -= entry.VOffset * metricScale
	}
	var anchor Point
	var verticalOriginX, verticalOriginY float64
	if sideways {
		var top float64
		if needsYMax {
			if yMax == nil {
				return GlyphPosition{}, 0, 0, fmt.Errorf("%w: sideways glyph bounds are unavailable", ErrUnsupported), nil
			}
			var err error
			top, err = yMax(gid)
			if err != nil {
				return GlyphPosition{}, 0, 0, fmt.Errorf("glyph bounds: %w", err), nil
			}
		}
		var err error
		anchor, err = metrics.verticalOrigin(gid, top)
		if err != nil {
			return GlyphPosition{}, 0, 0, err, nil
		}
		verticalOriginX, verticalOriginY = anchor.X*scale, anchor.Y*scale
	} else if rtl {
		width, _, err := metrics.horizontal(gid)
		if err != nil {
			return GlyphPosition{}, 0, 0, err, nil
		}
		anchor.X = float64(width)
	}
	var advance float64
	if entry.HasAdvanceWidth {
		advance = entry.AdvanceWidth * metricScale
	} else {
		var rawAdv uint16
		var err error
		if sideways {
			rawAdv, err = metrics.verticalAdvance(gid)
		} else {
			rawAdv, _, err = metrics.horizontal(gid)
		}
		if err != nil {
			return GlyphPosition{}, 0, 0, err, nil
		}
		advance = float64(rawAdv) * scale
		if bold {
			advance += 2 * metricScale
		}
	}
	m := Matrix{A: baseA, B: baseB, C: baseC, D: baseD}
	m.E = origin.X - (m.A*anchor.X + m.C*anchor.Y)
	m.F = origin.Y - (m.B*anchor.X + m.D*anchor.Y)
	if !(finite6(advance, verticalOriginX, verticalOriginY, m.A, m.B, m.C) && finite3(m.D, m.E, m.F)) {
		return GlyphPosition{}, 0, 0, fmt.Errorf("%w: glyph transform or advance overflow", ErrInvalid), nil
	}
	adjusted := advance - compensation
	nextTotal := total + adjusted
	nextComp := (nextTotal - total) - adjusted
	endX := runOrigin.X + direction*nextTotal
	if !finite6(nextTotal, nextComp, endX, nominal.X, origin.X, origin.Y) {
		return GlyphPosition{}, 0, 0, fmt.Errorf("%w: glyph run position overflow", ErrInvalid), nil
	}
	signedAdvance := advance
	if rtl {
		signedAdvance = -advance
	}
	pageNominal, err := geometryFillPoint(transform, nominal)
	if err != nil {
		return GlyphPosition{}, 0, 0, nil, err
	}
	pageOrigin, err := geometryFillPoint(transform, origin)
	if err != nil {
		return GlyphPosition{}, 0, 0, nil, err
	}
	vOrigin := 0.0
	if sideways {
		vOrigin = m.E - origin.X
	}
	pos := GlyphPosition{
		Index:           gid,
		Cluster:         clusterIndex,
		TextStart:       start,
		TextEnd:         end,
		ExplicitIndex:   entry.HasIndex,
		ExplicitAdvance: entry.HasAdvanceWidth,
		Nominal:         pageNominal,
		Origin:          pageOrigin,
		LocalOrigin:     origin,
		VerticalOrigin:  vOrigin,
		Advance:         Point{X: transform.A * signedAdvance, Y: transform.B * signedAdvance},
		Transform:       strokePathCompose(transform, m),
	}
	if !(finite6(pos.Nominal.X, pos.Nominal.Y, pos.Origin.X, pos.Origin.Y, pos.LocalOrigin.X, pos.LocalOrigin.Y) && finite3(pos.VerticalOrigin, pos.Advance.X, pos.Advance.Y)) || !geometryFillMatrixFinite(pos.Transform) {
		return GlyphPosition{}, 0, 0, nil, fmt.Errorf("%w: content glyph position range", ErrLimit)
	}
	return pos, nextTotal, nextComp, nil, nil
}

// walkContextError 优先返回取消或超时错误，确保Context中止不会被PartError包装
// 入参: ctx 取消Context, err 下层返回的错误
// 返回: error 取消或超时错误，未中止时为nil
func walkContextError(ctx context.Context, err error) error {
	if cerr := checkContext(ctx); cerr != nil {
		return cerr
	}
	if errors.Is(err, context.Canceled) {
		return context.Canceled
	}
	if errors.Is(err, context.DeadlineExceeded) {
		return context.DeadlineExceeded
	}
	return nil
}

// walkGeometryBounds 计算包含可选Geometry.Transform的路径轴对齐外包矩形
// 入参: g 路径几何，nil返回零矩形
// 返回: Rect 外包矩形, error 几何坐标范围错误
func walkGeometryBounds(g *Geometry) (Rect, error) {
	if g == nil {
		return Rect{}, nil
	}
	m := IdentityMatrix()
	if g.Transform != nil {
		if !geometryFillMatrixFinite(*g.Transform) {
			return Rect{}, fmt.Errorf("%w: non-finite geometry transform", ErrInvalid)
		}
		m = *g.Transform
	}
	bounds, _, err := transformedGeometryBounds(g, m)
	return bounds, err
}

// cloneBoolPtr 复制可选布尔指针，避免事件修改影响源元素
// 入参: value 源指针
// 返回: *bool 独立指针副本
func cloneBoolPtr(value *bool) *bool {
	if value == nil {
		return nil
	}
	copied := *value
	return &copied
}

// cloneGlyphClusters 深拷贝字形簇列表及其子字形切片
// 入参: source 源字形簇列表
// 返回: []GlyphCluster 独立副本
func cloneGlyphClusters(source []GlyphCluster) []GlyphCluster {
	if len(source) == 0 {
		return nil
	}
	result := make([]GlyphCluster, len(source))
	for i, cluster := range source {
		cluster.Glyphs = slices.Clone(cluster.Glyphs)
		result[i] = cluster
	}
	return result
}

// String 返回隔离组类别的可读名称
// 返回: string 类别名称
func (k WalkGroupKind) String() string {
	switch k {
	case WalkGroupCanvas:
		return "canvas"
	case WalkGroupVisualBrush:
		return "visual-brush"
	case WalkGroupVisualBrushTile:
		return "visual-brush-tile"
	default:
		return fmt.Sprintf("WalkGroupKind(%d)", k)
	}
}

// String 返回回退原因位掩码的可读名称列表
// 返回: string 以竖线分隔的原因名称
func (r FallbackReason) String() string {
	if r == FallbackNone {
		return "none"
	}
	flags := []struct {
		bit  FallbackReason
		name string
	}{
		{FallbackOpacityMask, "opacity-mask"},
		{FallbackVisualBrush, "visual-brush"},
		{FallbackVisualBrushTile, "visual-brush-tile"},
		{FallbackImageTile, "image-tile"},
		{FallbackImageViewbox, "image-viewbox"},
		{FallbackBitmapFont, "bitmap-font"},
		{FallbackMissingWatermarkFont, "missing-watermark-font"},
		{FallbackPrintGrayscale, "print-grayscale"},
		{FallbackPrintNegative, "print-negative"},
		{FallbackTranslucentFillStroke, "translucent-fill-stroke"},
		{FallbackGlyphOutline, "glyph-outline"},
	}
	var names []string
	known := FallbackNone
	for _, flag := range flags {
		if r&flag.bit != 0 {
			names = append(names, flag.name)
			known |= flag.bit
		}
	}
	if unknown := r &^ known; unknown != 0 {
		names = append(names, fmt.Sprintf("0x%x", uint32(unknown)))
	}
	return strings.Join(names, "|")
}

// Element 返回当前隔离组对应的只读*Canvas元素，非WalkGroupCanvas组别返回nil，仅在当前回调返回前有效且不得保留引用
// 返回: Element 只读*Canvas元素或nil
func (e WalkGroupEvent) Element() Element {
	if e.Kind != WalkGroupCanvas || e.element == nil {
		return nil
	}
	return e.element
}

// Element 返回当前路径事件对应的规范化只读*Path元素，拆分派发场景已清除未归属的Fill或Stroke，仅在当前回调返回前有效且不得保留引用
// 返回: Element 规范化只读*Path元素或nil
func (e WalkPathEvent) Element() Element {
	if e.element == nil {
		return nil
	}
	return e.element
}

// Bounds 计算路径几何及完整描边样式在页面或纸面坐标系下的精确轴对齐外包矩形
// 返回: Rect 页面或纸面坐标系中的路径外包矩形, bool 是否存在非空有效外包矩形
func (e WalkPathEvent) Bounds() (Rect, bool) {
	if e.Data == nil || len(e.Data.Figures) == 0 {
		return Rect{}, false
	}
	local := e.State.Matrix
	if local == (Matrix{}) {
		local = IdentityMatrix()
	}
	if !geometryFillMatrixFinite(local) {
		return Rect{}, false
	}
	path := &Path{
		Data:               e.Data,
		Fill:               e.Fill,
		Stroke:             e.Stroke,
		StrokeThickness:    e.StrokeThickness,
		StrokeDashArray:    e.StrokeDashArray,
		StrokeDashOffset:   e.StrokeDashOffset,
		StrokeDashCap:      e.StrokeDashCap,
		StrokeStartLineCap: e.StrokeStartLineCap,
		StrokeEndLineCap:   e.StrokeEndLineCap,
		StrokeLineJoin:     e.StrokeLineJoin,
		StrokeMiterLimit:   e.StrokeMiterLimit,
	}
	box, ok, err := pathElementBounds(path, local)
	if err != nil || !ok {
		return Rect{}, false
	}
	return box, true
}

// Element 返回当前图像事件对应的规范化只读*Path元素，可直接传给RenderElementMapped进行光栅回退，仅在当前回调返回前有效且不得保留引用
// 拆分派发场景已清除重复Stroke并将有效ImageBrush.Opacity归一为1，避免与State.Opacity二次相乘
// 返回: Element 规范化只读*Path元素或nil
func (e WalkImageEvent) Element() Element {
	if e.element == nil {
		return nil
	}
	return e.element
}

// Element 返回当前字形事件对应的只读*Glyphs元素，仅在当前回调返回前有效且不得保留引用
// 返回: Element 只读*Glyphs元素或nil
func (e WalkGlyphsEvent) Element() Element {
	if e.element == nil {
		return nil
	}
	return e.element
}

// FontMetrics 返回已解析字体的设计单位每em数、上升部与下降部度量，未加载字体或字体不可用时返回零值
// 返回: float64 每em设计单位数, float64 上升部设计度量, float64 下降部设计度量
func (e WalkGlyphsEvent) FontMetrics() (unitsPerEm, ascender, descender float64) {
	return e.unitsPerEm, e.ascender, e.descender
}

// Bounds 按字形定位、步进向量与字体升降部计算页面空间轴对齐外包矩形
// 空字形列表或无效字号返回零矩形
// 返回: Rect 页面或纸面坐标系中的文字外包矩形
func (e WalkGlyphsEvent) Bounds() Rect {
	if len(e.Glyphs) == 0 || !finite1(e.FontSize) || e.FontSize <= 0 {
		return Rect{}
	}
	em := e.unitsPerEm
	asc, desc := e.ascender, e.descender
	if !finite3(em, asc, desc) || em <= 0 || (asc == 0 && desc == 0) {
		em, asc, desc = 1000, 850, -150
	}
	fallbackMatrix := e.State.Matrix
	if !geometryFillMatrixFinite(fallbackMatrix) || geometryMatrixSingular(fallbackMatrix) {
		fallbackMatrix = IdentityMatrix()
	}
	have := false
	var minX, minY, maxX, maxY float64
	for _, g := range e.Glyphs {
		if !finite4(g.Origin.X, g.Origin.Y, g.Advance.X, g.Advance.Y) {
			continue
		}
		base0 := g.Origin
		base1 := Point{X: g.Origin.X + g.Advance.X, Y: g.Origin.Y + g.Advance.Y}
		hasTransform := geometryFillMatrixFinite(g.Transform) && !geometryMatrixSingular(g.Transform)
		var v0, v1 Point
		if !e.IsSideways {
			if hasTransform {
				v0 = Point{X: g.Transform.C * asc, Y: g.Transform.D * asc}
				v1 = Point{X: g.Transform.C * desc, Y: g.Transform.D * desc}
			} else {
				scale := e.FontSize / em
				v0 = Point{X: -fallbackMatrix.C * asc * scale, Y: -fallbackMatrix.D * asc * scale}
				v1 = Point{X: -fallbackMatrix.C * desc * scale, Y: -fallbackMatrix.D * desc * scale}
			}
		} else {
			if hasTransform {
				half := em / 2
				v0 = Point{X: g.Transform.A * half, Y: g.Transform.B * half}
				v1 = Point{X: -v0.X, Y: -v0.Y}
			} else {
				half := e.FontSize / 2
				v0 = Point{X: -fallbackMatrix.C * half, Y: -fallbackMatrix.D * half}
				v1 = Point{X: -v0.X, Y: -v0.Y}
			}
		}
		corners := [4]Point{
			{X: base0.X + v0.X, Y: base0.Y + v0.Y},
			{X: base1.X + v0.X, Y: base1.Y + v0.Y},
			{X: base0.X + v1.X, Y: base0.Y + v1.Y},
			{X: base1.X + v1.X, Y: base1.Y + v1.Y},
		}
		for _, pt := range corners {
			if !finite2(pt.X, pt.Y) {
				continue
			}
			if !have {
				minX, minY, maxX, maxY, have = pt.X, pt.Y, pt.X, pt.Y, true
			} else {
				minX, minY = min(minX, pt.X), min(minY, pt.Y)
				maxX, maxY = max(maxX, pt.X), max(maxY, pt.Y)
			}
		}
	}
	if !have {
		return Rect{}
	}
	width, height := maxX-minX, maxY-minY
	if !finite2(width, height) {
		return Rect{}
	}
	return Rect{X: minX, Y: minY, Width: width, Height: height}
}

// Walk 按严格绘制顺序遍历指定页面的矢量、文字与图像场景
// 调用回调期间不持有阅读器读锁，允许回调安全调用Font、Image或ResolveLink等只读方法
// 回调交付的所有事件指针、切片及底层数据仅在当前回调返回前只读有效，不得修改且不得在回调返回后保留任何指针或切片引用（如需跨回调保留请自行深拷贝）
// 入参: ctx 取消Context，nil采用Background, pageIndex 从零开始的全局页号, visitor 事件回调集合, options 遍历选项，nil采用默认值
// 返回: error 页面读取、参数、资源上限、取消或回调返回的错误
func (r *Reader) Walk(ctx context.Context, pageIndex int, visitor *SceneVisitor, options *WalkOptions) error {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return err
	}
	config, err := r.walkConfig(options)
	if err != nil {
		return err
	}
	arena := acquireSceneArena()
	defer releaseSceneArena(arena)
	page, docIndex, localIndex, err := r.loadScenePageByIndex(ctx, pageIndex, config.limits, arena)
	if err != nil {
		return err
	}
	return r.walkPageModelWithOwnership(ctx, page, pageIndex, docIndex, localIndex, visitor, config, true)
}

// WalkPart 按页面部件URI遍历固定页面场景，支持未列入主索引的辅助页面
// 回调交付的所有事件指针、切片及底层数据仅在当前回调返回前只读有效，不得修改且不得在回调返回后保留任何指针或切片引用（如需跨回调保留请自行深拷贝）
// 入参: ctx 取消Context，nil采用Background, part 页面部件包根URI, visitor 事件回调集合, options 遍历选项，nil采用默认值
// 返回: error 页面读取、参数、资源上限、取消或回调返回的错误
func (r *Reader) WalkPart(ctx context.Context, part string, visitor *SceneVisitor, options *WalkOptions) error {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return err
	}
	config, err := r.walkConfig(options)
	if err != nil {
		return err
	}
	arena := acquireSceneArena()
	defer releaseSceneArena(arena)
	page, globalIndex, docIndex, localIndex, err := r.loadScenePageByPart(ctx, part, config.limits, arena)
	if err != nil {
		return err
	}
	return r.walkPageModelWithOwnership(ctx, page, globalIndex, docIndex, localIndex, visitor, config, true)
}

// ResolveGlyphsOutlines 按需解析单行字形事件的矢量轮廓列表，与WalkOptions.ResolveGlyphOutlines返回顺序和变换完全一致，并共享Reader字体与轮廓缓存
// 入参: ctx 取消Context，nil采用Background, event Walk回调交付的字形绘制事件
// 返回: []*Geometry 按event.Glyphs顺序排列的只读轮廓视图切片（含对应Transform）, error 参数、字体、纯位图无矢量轮廓、限额、关闭或取消错误
func (r *Reader) ResolveGlyphsOutlines(ctx context.Context, event WalkGlyphsEvent) ([]*Geometry, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	_, release, err := r.readAcquire()
	if err != nil {
		return nil, err
	}
	release()
	maxPartBytes := r.limits.MaxPartBytes
	if len(event.Glyphs) == 0 {
		return nil, nil
	}
	fontPart := event.FontPart
	collectionIndex := event.CollectionIndex
	if fontPart == "" {
		if event.FontURI == "" {
			return nil, wrapPartError(event.State.PagePart, "Glyphs", fmt.Errorf("%w: missing font URI", ErrInvalid))
		}
		partURI, idx, hasIdx, err := ParseFontURI(strings.Trim(event.FontURI, " \t\r\n"))
		if err != nil {
			return nil, wrapPartError(event.State.PagePart, "Glyphs", err)
		}
		basePart := event.State.PagePart
		if basePart == "" {
			basePart = "/"
		}
		resolved, err := resolvePart(basePart, partURI)
		if err != nil {
			return nil, wrapPartError(event.State.PagePart, "Glyphs", err)
		}
		fontPart = resolved
		if hasIdx {
			collectionIndex = idx
		}
	}
	source, _, err := r.loadCachedFontSource(ctx, fontPart, collectionIndex, maxPartBytes)
	if err != nil {
		if cerr := walkContextError(ctx, err); cerr != nil {
			return nil, cerr
		}
		return nil, err
	}
	if fontIsBitmapOnly(source.face) {
		return nil, wrapPartError(fontPart, "Glyphs", fmt.Errorf("%w: bitmap-only font has no scalable outline", ErrUnsupported))
	}
	bold := event.StyleSimulations == StyleSimulationBold || event.StyleSimulations == StyleSimulationBoldItalic
	boldRadius := float64(source.metrics.unitsPerEm) / 100
	boldTolerance := max(0.25, float64(source.metrics.unitsPerEm)/256)
	boldDefaults := defaultSceneRenderOptions()
	edges := boldDefaults.edges
	work := boldDefaults.work
	exact := rasterMaxExact
	outlines := make([]*Geometry, len(event.Glyphs))
	for i, pos := range event.Glyphs {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		cachedOutline, outlineErr := source.glyphOutlineCached(pos.Index)
		if outlineErr != nil {
			return nil, wrapPartError(fontPart, "Glyphs", outlineErr)
		}
		if bold && len(cachedOutline.Figures) > 0 {
			expanded, boldErr := source.glyphBoldOutlineCached(ctx, pos.Index, boldRadius, boldTolerance, &edges, &work, &exact, false)
			if boldErr != nil {
				if cerr := walkContextError(ctx, boldErr); cerr != nil {
					return nil, cerr
				}
				return nil, wrapPartError(fontPart, "Glyphs", boldErr)
			}
			cachedOutline = expanded
		}
		out := *cachedOutline
		transform := pos.Transform
		out.Transform = &transform
		outlines[i] = &out
	}
	return outlines, nil
}

// WalkPrintSide 按拼版纸面放置顺序遍历物理纸面场景并注入每页变换与裁切，同纸面重复源页仅解析一次
// 回调期间不持有阅读器读锁，可通过WalkOptions.Transform左乘PrintSheet.BackFlipTransform()完成背面翻转遍历
// 回调交付的所有事件指针、切片及底层数据仅在当前回调返回前只读有效，不得修改且不得在回调返回后保留任何指针或切片引用（如需跨回调保留请自行深拷贝）
// 入参: ctx 取消Context，nil采用Background, side 拼版纸面模型, visitor 事件回调集合, options 遍历选项，nil采用默认值
// 返回: error 纸面布局、页面读取、资源上限、取消或回调返回的错误
func (r *Reader) WalkPrintSide(ctx context.Context, side *PrintSide, visitor *SceneVisitor, options *WalkOptions) error {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return err
	}
	config, err := r.walkConfig(options)
	if err != nil {
		return err
	}
	if side == nil {
		return fmt.Errorf("%w: nil print side", ErrInvalid)
	}
	if !finite2(side.Width, side.Height) || side.Width <= 0 || side.Height <= 0 {
		return fmt.Errorf("%w: print side dimensions", ErrInvalid)
	}
	if !printBoxWithin(side.MediaClip, Rect{Width: side.Width, Height: side.Height}) {
		return fmt.Errorf("%w: print side media clip", ErrInvalid)
	}
	if err := validatePrintColor(side.Color); err != nil {
		return err
	}
	if err := r.checkWalkPrintSideSignatures(ctx, config.limits, side.SignaturePolicy, config.signatures); err != nil {
		return err
	}
	sideClip, err := printSideGutterClip(side.MediaClip, side.Gutter)
	if err != nil {
		return err
	}
	walker := newSceneWalker(r, visitor, config)
	walker.ownedPage = true
	sideReasons := FallbackNone
	if side.Color.Mode == PrintColorGrayscale || side.Color.Mode == PrintColorMonochrome {
		sideReasons |= FallbackPrintGrayscale
		walker.reportDiagnostic(Diagnostic{Element: "PrintColor", Message: "print side uses grayscale or monochrome output color mode"})
	}
	pageCache := make(map[string]*Page)
	var pageArenas []*sceneArena
	defer func() {
		for _, a := range pageArenas {
			releaseSceneArena(a)
		}
	}()
	for placementIndex, placement := range side.Pages {
		if err := checkContext(ctx); err != nil {
			return err
		}
		if !geometryFillMatrixFinite(placement.Transform) || !finite6(placement.PageClip.X, placement.PageClip.Y, placement.PageClip.Width, placement.PageClip.Height, placement.PageClip.X+placement.PageClip.Width, placement.PageClip.Y+placement.PageClip.Height) || placement.PageClip.Width < 0 || placement.PageClip.Height < 0 || !printBoxWithin(placement.MediaClip, Rect{Width: side.Width, Height: side.Height}) {
			return fmt.Errorf("%w: print placement", ErrInvalid)
		}
		mapped := printTransformBox(placement.PageClip, placement.Transform)
		if !finite6(mapped.X, mapped.Y, mapped.Width, mapped.Height, mapped.X+mapped.Width, mapped.Y+mapped.Height) {
			return fmt.Errorf("%w: print placement transform range", ErrInvalid)
		}
		effectiveMatrix := strokePathCompose(config.rootTransform, placement.Transform)
		if !geometryFillMatrixFinite(effectiveMatrix) {
			return fmt.Errorf("%w: print placement transform range", ErrLimit)
		}
		part, globalIndex, docIndex, localIndex, err := r.resolveWalkPlacement(placement)
		if err != nil {
			return err
		}
		key := strings.ToLower(part)
		page, cached := pageCache[key]
		if !cached {
			arena := acquireSceneArena()
			page, _, _, _, err = r.loadScenePageByPart(ctx, part, config.limits, arena)
			if err != nil {
				releaseSceneArena(arena)
				return err
			}
			pageArenas = append(pageArenas, arena)
			pageCache[key] = page
		}
		placementReasons := sideReasons
		placementForceRaster := false
		var watermarkCanvas *Canvas
		var watermarkLayer PrintWatermarkLayer
		if placement.Watermark != nil {
			if config.watermark != nil && (config.watermark.FontURI != "" || len(config.watermark.FontData) > 0) {
				watermarkCanvas, watermarkLayer, err = r.materializeWalkWatermarkCanvas(ctx, page.Part, placement.Watermark, config.watermark, config.limits, walker.warnCollect)
				if err != nil {
					if cerr := walkContextError(ctx, err); cerr != nil {
						return cerr
					}
					if errors.Is(err, ErrClosed) || errors.Is(err, ErrLimit) {
						return err
					}
					walker.reportDiagnostic(Diagnostic{Part: page.Part, Element: "PrintWatermark", Message: err.Error()})
					placementReasons |= FallbackMissingWatermarkFont
					placementForceRaster = true
				}
			} else {
				walker.reportDiagnostic(Diagnostic{Part: page.Part, Element: "PrintWatermark", Message: "print placement watermark requires raster fallback or explicit WalkOptions.Watermark"})
				placementReasons |= FallbackMissingWatermarkFont
				placementForceRaster = true
			}
		}
		if placement.Negative {
			walker.reportDiagnostic(Diagnostic{Part: page.Part, Element: "PrintNegative", Message: "print placement uses negative color transform"})
			placementReasons |= FallbackPrintNegative
		}
		clipTail := walker.printPlacementClipNode(sideClip, placement, config.rootTransform, effectiveMatrix)
		initial := WalkState{
			PagePart:        page.Part,
			PageWidth:       page.Width,
			PageHeight:      page.Height,
			PageContentBox:  page.ContentBox,
			PageBleedBox:    page.BleedBox,
			Index:           globalIndex,
			DocumentIndex:   docIndex,
			PageIndex:       localIndex,
			PlacementIndex:  placementIndex,
			Matrix:          effectiveMatrix,
			Opacity:         1,
			Language:        page.Language,
			PrintColor:      side.Color,
			PrintColorPlan:  clonePrintColorPlan(placement.Color),
			Negative:        placement.Negative,
			SignaturePolicy: side.SignaturePolicy,
			clipTail:        clipTail,
		}
		if walker.visitor.EnterPlacement != nil {
			walker.warnFlush()
			if err := walker.visitor.EnterPlacement(WalkPlacementEvent{PlacementIndex: placementIndex, Placement: clonePrintPlacement(placement), State: walker.materializeState(initial), NeedsRasterFallback: placementForceRaster, FallbackReasons: placementReasons}); err != nil {
				return err
			}
		}
		walker.inheritedReasons = placementReasons
		walker.forceRasterFallback = placementForceRaster
		for _, diag := range page.Diagnostics {
			walker.reportDiagnostic(diag)
		}
		err = nil
		if watermarkCanvas != nil && watermarkLayer == PrintWatermarkUnderlay {
			wmState := initial
			wmState.IsWatermark = true
			err = walker.walkElements(ctx, []Element{watermarkCanvas}, wmState, 0, 0)
		}
		if err == nil {
			err = walker.walkElements(ctx, page.Elements, initial, 0, 0)
		}
		if err == nil && watermarkCanvas != nil && watermarkLayer == PrintWatermarkOverlay {
			wmState := initial
			wmState.IsWatermark = true
			err = walker.walkElements(ctx, []Element{watermarkCanvas}, wmState, 0, 0)
		}
		walker.inheritedReasons = FallbackNone
		walker.forceRasterFallback = false
		if err != nil {
			return err
		}
		if walker.visitor.LeavePlacement != nil {
			walker.warnFlush()
			if err := walker.visitor.LeavePlacement(WalkPlacementEvent{PlacementIndex: placementIndex, Placement: clonePrintPlacement(placement), State: walker.materializeState(initial), NeedsRasterFallback: placementForceRaster, FallbackReasons: placementReasons}); err != nil {
				return err
			}
		}
	}
	walker.warnFlush()
	return nil
}

// walkPageModel 在不持有阅读器读锁的条件下遍历已加载的只读页面场景树，供随机及流式页面视图共用
// 入参: ctx 取消Context, page 已加载只读页面, globalIndex 全局零基页号, docIndex 文档序号, localIndex 文档内局部页号, visitor 事件回调集合, config 归一化遍历配置
// 返回: error 遍历、资源上限、取消或回调错误
func (r *Reader) walkPageModel(ctx context.Context, page *Page, globalIndex, docIndex, localIndex int, visitor *SceneVisitor, config walkConfiguration) error {
	return r.walkPageModelWithOwnership(ctx, page, globalIndex, docIndex, localIndex, visitor, config, false)
}

// walkPageModelWithOwnership 按页面所有权模式遍历页面场景树，独占页面省去字形簇切片深拷贝
// 入参: ctx 取消Context, page 已加载页面, globalIndex 全局零基页号, docIndex 文档序号, localIndex 文档内局部页号, visitor 事件回调集合, config 归一化遍历配置, ownedPage 页面是否为本次遍历独占且不暴露给外部修改
// 返回: error 遍历、资源上限、取消或回调错误
func (r *Reader) walkPageModelWithOwnership(ctx context.Context, page *Page, globalIndex, docIndex, localIndex int, visitor *SceneVisitor, config walkConfiguration, ownedPage bool) error {
	walker := newSceneWalker(r, visitor, config)
	walker.ownedPage = ownedPage
	initial := WalkState{
		PagePart:       page.Part,
		PageWidth:      page.Width,
		PageHeight:     page.Height,
		PageContentBox: page.ContentBox,
		PageBleedBox:   page.BleedBox,
		Index:          globalIndex,
		DocumentIndex:  docIndex,
		PageIndex:      localIndex,
		PlacementIndex: -1,
		Matrix:         config.rootTransform,
		Opacity:        1,
		Language:       page.Language,
		clipTail:       walker.pageRootClipNode(page, config.rootTransform),
	}
	if err := walker.walkPageElements(ctx, page.Diagnostics, page.Elements, initial); err != nil {
		return err
	}
	walker.warnFlush()
	return nil
}

// checkWalkPrintSideSignatures 在无锁只读视图或短暂读锁保护下按纸面最低签名策略验证文档签名，回调阶段不持锁
// 入参: ctx 取消Context, limits 本次遍历的资源上限, minimum 纸面要求的最低签名策略, options 可选签名验证参数
// 返回: error 策略非法、签名拒绝、读取或取消错误
func (r *Reader) checkWalkPrintSideSignatures(ctx context.Context, limits Limits, minimum PrintSignaturePolicy, options *PrintSignatureOptions) error {
	pkg, release, err := r.readAcquire()
	if err != nil {
		return err
	}
	defer release()
	return r.scopedWalkReaderWithPkg(pkg, limits).printSideSignatures(ctx, minimum, options)
}

// walkConfig 合并并校验遍历选项与阅读器默认资源上限
// 入参: options 可选遍历参数
// 返回: walkConfiguration 归一化配置, error 非法参数错误
func (r *Reader) walkConfig(options *WalkOptions) (walkConfiguration, error) {
	_, release, err := r.readAcquire()
	if err != nil {
		return walkConfiguration{}, err
	}
	release()
	baseLimits := r.limits
	config := walkConfiguration{
		maxBrushDepth: defaultWalkMaxBrushDepth,
		fallbackDPI:   defaultWalkFallbackDPI,
		rootTransform: IdentityMatrix(),
		limits:        baseLimits,
	}
	if options != nil {
		if options.MaxBrushDepth < 0 {
			return walkConfiguration{}, fmt.Errorf("%w: invalid max brush depth", ErrInvalid)
		}
		if options.MaxBrushDepth > 0 {
			config.maxBrushDepth = options.MaxBrushDepth
		}
		config.expandVisualBrush = options.ExpandVisualBrush
		config.expandTiledVisualBrush = options.ExpandTiledVisualBrush
		config.resolveGlyphOutlines = options.ResolveGlyphOutlines
		config.includeInvisible = options.IncludeInvisible
		if options.RenderFallbackDPI != 0 {
			if !finite1(options.RenderFallbackDPI) || options.RenderFallbackDPI < 0 {
				return walkConfiguration{}, fmt.Errorf("%w: invalid render fallback DPI", ErrInvalid)
			}
			config.fallbackDPI = options.RenderFallbackDPI
		}
		if options.Transform != nil {
			if !geometryFillMatrixFinite(*options.Transform) {
				return walkConfiguration{}, fmt.Errorf("%w: invalid walk transform", ErrInvalid)
			}
			config.rootTransform = *options.Transform
		}
		if options.Watermark != nil {
			copied := *options.Watermark
			if options.Watermark.FontData != nil {
				copied.FontData = slices.Clone(options.Watermark.FontData)
			}
			config.watermark = &copied
		}
		if options.Signatures != nil {
			copied := *options.Signatures
			config.signatures = &copied
		}
		if options.Limits != (Limits{}) {
			config.limits = mergeLimits(baseLimits, options.Limits)
		}
	}
	if err := validateLimits(config.limits); err != nil {
		return walkConfiguration{}, err
	}
	return config, nil
}

// loadScenePageByIndex 在无锁只读视图或读锁保护下按全局页号加载独立页面及其所属文档与文档内页序号
// 入参: ctx 取消Context, index 全局零基页号, limits 有效资源上限, arena 可选页级池化场景Arena
// 返回: *Page 独立页面, int 文档序号, int 文档内局部页号, error 读取或状态错误
func (r *Reader) loadScenePageByIndex(ctx context.Context, index int, limits Limits, arena *sceneArena) (*Page, int, int, error) {
	pkg, release, err := r.readAcquire()
	if err != nil {
		return nil, -1, -1, err
	}
	defer release()
	scoped := r.scopedWalkReaderWithPkg(pkg, limits)
	page, err := scoped.readPageForWalkArena(ctx, index, "", arena)
	if err != nil {
		return nil, -1, -1, err
	}
	_, docIndex, localIndex := r.pageLocation(index)
	return page, docIndex, localIndex, nil
}

// loadScenePageByPart 在无锁只读视图或读锁保护下按部件URI加载独立页面及其主索引位置
// 入参: ctx 取消Context, part 页面部件URI, limits 有效资源上限, arena 可选页级池化场景Arena
// 返回: *Page 独立页面, int 全局页号, int 文档序号, int 文档内局部页号, error 读取或状态错误
func (r *Reader) loadScenePageByPart(ctx context.Context, part string, limits Limits, arena *sceneArena) (*Page, int, int, int, error) {
	pkg, release, err := r.readAcquire()
	if err != nil {
		return nil, -1, -1, -1, err
	}
	defer release()
	scoped := r.scopedWalkReaderWithPkg(pkg, limits)
	page, err := scoped.readPageForWalkArena(ctx, -1, part, arena)
	if err != nil {
		return nil, -1, -1, -1, err
	}
	globalIndex, docIndex, localIndex := r.walkLocationForPart(page.Part)
	return page, globalIndex, docIndex, localIndex, nil
}

// materializeWalkWatermarkCanvas 在无锁只读视图或短暂读锁下将拼版放置水印物化为独立Canvas后立即释放锁
// 入参: ctx 取消Context, part 页面部件URI, watermark 水印描述, options 水印字体配置, limits 资源上限, warning 非标准恢复警告回调
// 返回: *Canvas 独立水印画布, PrintWatermarkLayer 叠放层级, error 水印、字体、预算、关闭或取消错误
func (r *Reader) materializeWalkWatermarkCanvas(ctx context.Context, part string, watermark *PrintWatermark, options *PrintWatermarkOptions, limits Limits, warning func(Diagnostic)) (*Canvas, PrintWatermarkLayer, error) {
	pkg, release, err := r.readAcquire()
	if err != nil {
		return nil, PrintWatermarkLayerUnknown, err
	}
	defer release()
	elements, glyphs, fonts, fontBytes := walkResourceBudgets(limits)
	settings := defaultSceneRenderOptions()
	settings.context = ctx
	settings.elements = elements
	settings.glyphs = glyphs
	settings.fonts = fonts
	settings.fontBytes = fontBytes
	settings.edges = max(settings.edges, elements)
	scoped := r.scopedWalkReaderWithPkg(pkg, limits)
	scoped.warning = warning
	view, flush := scoped.bufferedWarningView()
	renderer := newPrintWatermarkRenderer(view, options, settings)
	canvas, layer, err := renderer.watermarkCanvas(part, watermark)
	if err != nil {
		return nil, PrintWatermarkLayerUnknown, err
	}
	flush()
	return canvas, layer, nil
}

// resolveWalkPlacement 在无锁只读视图或读锁保护下解析纸面放置指向的页面部件及全局、文档、局部页码索引
// 入参: placement 纸面页面放置
// 返回: string 规范化页面URI, int 全局页号, int 文档序号, int 文档内局部页号, error 状态或索引错误
func (r *Reader) resolveWalkPlacement(placement PrintPlacement) (string, int, int, int, error) {
	_, release, err := r.readAcquire()
	if err != nil {
		return "", -1, -1, -1, err
	}
	defer release()
	part, err := r.printPlacementPart(placement)
	if err != nil {
		return "", -1, -1, -1, err
	}
	if placement.Part != "" {
		if placement.DocumentIndex < -1 || placement.DocumentIndex >= len(r.documents) {
			return "", -1, -1, -1, fmt.Errorf("%w: print placement document index", ErrInvalid)
		}
		globalIndex, docIndex, localIndex := r.walkLocationForPart(part)
		if globalIndex >= 0 {
			if placement.DocumentIndex != -1 && placement.DocumentIndex != docIndex {
				return "", -1, -1, -1, fmt.Errorf("%w: print placement document index", ErrInvalid)
			}
			return part, globalIndex, docIndex, localIndex, nil
		}
		if placement.DocumentIndex != -1 {
			return "", -1, -1, -1, fmt.Errorf("%w: auxiliary print placement document index", ErrInvalid)
		}
		return part, -1, -1, -1, nil
	}
	_, docIndex, localIndex := r.pageLocation(placement.Page)
	return part, placement.Page, docIndex, localIndex, nil
}

// scopedWalkReaderWithPkg 基于指定有效包视图构造使用独立资源上限的私有阅读器视图，避免访问可变r.pkg字段
// 入参: basePkg 已验证有效包视图, limits 本次遍历的资源上限
// 返回: *Reader 临时只读阅读器视图
func (r *Reader) scopedWalkReaderWithPkg(basePkg *packageReader, limits Limits) *Reader {
	pkg := *basePkg
	pkg.limits = limits
	view := &Reader{
		pkg:              &pkg,
		format:           r.format,
		limits:           limits,
		warning:          r.warning,
		sequence:         r.sequence,
		documents:        r.documents,
		pages:            r.pages,
		namedLinkPage:    r.namedLinkPage,
		docNamedLinkPage: r.docNamedLinkPage,
		pageIndexByPart:  r.pageIndexByPart,
		docRangeByPart:   r.docRangeByPart,
		fixedXML:         r.fixedXML,
		fontCache:        r.fontCache,
		imageCache:       r.imageCache,
		colorCache:       r.colorCache,
		dictCache:        r.dictCache,
		linkCache:        r.linkCache,
		imageExtentCache: r.imageExtentCache,
	}
	view.pkgPtr.Store(&pkg)
	return view
}

// walkLocationForPart 按OPC等价部件名查找页面在主索引中的全局页号、文档序号与文档内局部页号
// 入参: part 页面部件URI
// 返回: int 全局页号, int 文档序号, int 文档内局部页号，辅助页面返回-1, -1, -1
func (r *Reader) walkLocationForPart(part string) (int, int, int) {
	if r.pageIndexByPart != nil {
		if globalIndex, ok := r.pageIndexByPart[strings.ToLower(part)]; ok {
			_, docIndex, localIndex := r.pageLocation(globalIndex)
			return globalIndex, docIndex, localIndex
		}
		return -1, -1, -1
	}
	offset := 0
	for docIndex, doc := range r.documents {
		for localIndex, ref := range doc.Pages {
			if strings.EqualFold(ref.Part, part) {
				return offset + localIndex, docIndex, localIndex
			}
		}
		offset += len(doc.Pages)
	}
	return -1, -1, -1
}

// readWalkImageInfo 在无锁只读视图或短暂读锁下读取图像头信息，随后立即释放锁
// 入参: ctx 取消Context, part 规范化图像部件URI, limits 本次遍历的资源上限, warning 非标准恢复警告回调
// 返回: *ImageInfo 图像头信息, error 读取、关闭、预算或取消错误
func (r *Reader) readWalkImageInfo(ctx context.Context, part string, limits Limits, warning func(Diagnostic)) (*ImageInfo, error) {
	pkg, release, err := r.readAcquire()
	if err != nil {
		return nil, err
	}
	defer release()
	scoped := r.scopedWalkReaderWithPkg(pkg, limits)
	scoped.warning = warning
	return scoped.ImageInfo(ctx, part)
}

// walkPageElements 转发页面诊断并按声明顺序遍历给定根元素切片
// 入参: ctx 取消Context, diagnostics 页面诊断列表, elements 根元素列表, initial 页面根状态
// 返回: error 遍历、资源、取消或回调错误
func (w *sceneWalker) walkPageElements(ctx context.Context, diagnostics []Diagnostic, elements []Element, initial WalkState) error {
	for _, diag := range diagnostics {
		w.reportDiagnostic(diag)
	}
	return w.walkElements(ctx, elements, initial, 0, 0)
}

// walkElements 按Z-order依次遍历同级元素列表
// 入参: ctx 取消Context, elements 元素列表, state 父级累计状态, depth 元素嵌套深度, brushDepth 视觉画刷递归深度
// 返回: error 遍历、资源、取消或回调错误
func (w *sceneWalker) walkElements(ctx context.Context, elements []Element, state WalkState, depth, brushDepth int) error {
	for _, element := range elements {
		if err := w.walkElement(ctx, element, state, depth, brushDepth); err != nil {
			return err
		}
	}
	return nil
}

// walkElement 维护节点递归保护、更新局部图形状态并按元素类型分发事件
// 入参: ctx 取消Context, element 当前元素, parent 父级累计状态, depth 元素深度, brushDepth 视觉画刷深度
// 返回: error 遍历、资源、取消或回调错误
func (w *sceneWalker) walkElement(ctx context.Context, element Element, parent WalkState, depth, brushDepth int) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	if depth >= w.maxDepth {
		return fmt.Errorf("%w: scene walk depth exceeded", ErrLimit)
	}
	if w.remainingElements <= 0 {
		return fmt.Errorf("%w: scene walk element budget exceeded", ErrLimit)
	}
	w.remainingElements--
	props := contentProperties(element)
	if props == nil {
		return fmt.Errorf("%w: nil or unknown scene element", ErrInvalid)
	}
	trackCycle := false
	switch node := element.(type) {
	case *Canvas:
		trackCycle = true
		switch node.EdgeMode {
		case "":
		case EdgeModeAliased:
			parent.EdgeMode = EdgeModeAliased
		default:
			return wrapPartError(parent.PagePart, "Canvas", fmt.Errorf("%w: canvas edge mode", ErrInvalid))
		}
	case *Path:
		trackCycle = node.Fill != nil && node.Fill.Kind == BrushVisual
	}
	if trackCycle {
		if w.activeElements[element] {
			return fmt.Errorf("%w: cyclic visual tree", ErrInvalid)
		}
		if w.activeElements == nil {
			w.activeElements = make(map[Element]bool, 8)
		}
		w.activeElements[element] = true
	}
	state, err := w.applyElementState(parent, props)
	if err != nil {
		if trackCycle {
			delete(w.activeElements, element)
		}
		return wrapPartError(parent.PagePart, "", err)
	}
	if geometryMatrixSingular(state.Matrix) {
		if trackCycle {
			delete(w.activeElements, element)
		}
		return nil
	}
	if props.Opacity == 0 || state.Opacity == 0 {
		if !w.config.includeInvisible || !w.elementHasInvisibleMetadata(element, state.NavigateURI, depth) {
			if trackCycle {
				delete(w.activeElements, element)
			}
			return nil
		}
	}
	switch node := element.(type) {
	case *Canvas:
		err = w.walkCanvas(ctx, node, state, depth, brushDepth)
	case *Path:
		err = w.walkPath(ctx, node, state, depth, brushDepth)
	case *Glyphs:
		err = w.walkGlyphs(ctx, node, state)
	default:
		err = fmt.Errorf("%w: unknown scene element", ErrInvalid)
	}
	if trackCycle {
		delete(w.activeElements, element)
	}
	return err
}

// elementHasInvisibleMetadata 判断透明元素及其子树是否携带超链接、命名锚点、无障碍属性或隐藏文本元数据
// 入参: element 待检元素, inheritedURI 继承的超链接URI, depth 当前嵌套深度
// 返回: bool 是否需要保留遍历以供调用方提取热区、无障碍节点或OCR隐藏文字层
func (w *sceneWalker) elementHasInvisibleMetadata(element Element, inheritedURI string, depth int) bool {
	if inheritedURI != "" {
		return true
	}
	visited := make(map[Element]bool)
	var scan func(el Element, d int) bool
	scan = func(el Element, d int) bool {
		if el == nil || d >= w.maxDepth || visited[el] {
			return false
		}
		visited[el] = true
		props := contentProperties(el)
		if props == nil {
			return false
		}
		if props.Name != "" || props.NavigateURI != nil && *props.NavigateURI != "" {
			return true
		}
		switch typed := el.(type) {
		case *Canvas:
			if typed.AutomationName != "" || typed.AutomationHelpText != "" {
				return true
			}
			for _, child := range typed.Elements {
				if scan(child, d+1) {
					return true
				}
			}
		case *Path:
			if typed.AutomationName != "" || typed.AutomationHelpText != "" {
				return true
			}
		case *Glyphs:
			if typed.Text != "" || len(typed.Indices) > 0 {
				return true
			}
		}
		return false
	}
	return scan(element, depth)
}

// walkCanvas 发出Canvas进入与离开组事件并按声明顺序遍历子元素
// 入参: ctx 取消Context, canvas 画布元素, state 当前有效状态, depth 当前深度, brushDepth 画刷深度
// 返回: error 遍历或回调错误
func (w *sceneWalker) walkCanvas(ctx context.Context, canvas *Canvas, state WalkState, depth, brushDepth int) error {
	reasons := w.inheritedReasons
	needsRaster := w.forceRasterFallback
	if state.OpacityMask != nil {
		reasons |= FallbackOpacityMask
		needsRaster = true
	}
	var groupEvent WalkGroupEvent
	if w.visitor.EnterGroup != nil || w.visitor.LeaveGroup != nil {
		groupEvent = WalkGroupEvent{
			State:               w.materializeState(state),
			Kind:                WalkGroupCanvas,
			LocalOpacity:        canvas.Opacity,
			EdgeMode:            state.EdgeMode,
			AutomationName:      canvas.AutomationName,
			AutomationHelpText:  canvas.AutomationHelpText,
			NeedsRasterFallback: needsRaster,
			FallbackReasons:     reasons,
			FallbackDPI:         w.config.fallbackDPI,
			element:             canvas,
		}
	}
	if w.visitor.EnterGroup != nil {
		w.warnFlush()
		if err := w.visitor.EnterGroup(ctx, groupEvent); err != nil {
			if errors.Is(err, ErrSkipGroup) {
				return nil
			}
			return err
		}
	}
	prevReasons, prevForce := w.inheritedReasons, w.forceRasterFallback
	if state.OpacityMask != nil {
		w.inheritedReasons |= FallbackOpacityMask
		w.forceRasterFallback = true
	}
	childState := state
	childState.OpacityMask = nil
	childState.Name = ""
	err := w.walkElements(ctx, canvas.Elements, childState, depth+1, brushDepth)
	w.inheritedReasons, w.forceRasterFallback = prevReasons, prevForce
	if err != nil {
		return err
	}
	if w.visitor.LeaveGroup != nil {
		w.warnFlush()
		groupEvent.State = w.materializeState(state)
		if err := w.visitor.LeaveGroup(ctx, groupEvent); err != nil {
			return err
		}
	}
	return nil
}

// pathFallbackReasons 汇总路径节点在当前状态与有效填充描边下的完整回退原因位掩码
// 入参: path 路径元素, state 当前有效状态, fill 生效填充画刷, stroke 生效描边画刷
// 返回: FallbackReason 合并后的回退位掩码
func (w *sceneWalker) pathFallbackReasons(path *Path, state WalkState, fill, stroke *Brush) FallbackReason {
	reasons := w.inheritedReasons
	if state.OpacityMask != nil {
		reasons |= FallbackOpacityMask
	}
	if path.Fill != nil && path.Stroke != nil && path.Opacity < 1 {
		reasons |= FallbackTranslucentFillStroke
	}
	reasons |= walkBrushFallbackReasons(fill)
	reasons |= walkBrushFallbackReasons(stroke)
	return reasons
}

// imageBrushViewboxFallback 检查图像画刷是否裁剪了源图像局部Viewbox区域或源物理尺寸不可用
// 入参: ctx 取消Context, brush 待检测画刷, state 当前状态
// 返回: FallbackReason FallbackImageViewbox或FallbackNone, error 取消或阅读器已关闭错误
func (w *sceneWalker) imageBrushViewboxFallback(ctx context.Context, brush *Brush, state WalkState) (FallbackReason, error) {
	if brush == nil || brush.Kind != BrushImage {
		return FallbackNone, nil
	}
	if !(finite6(brush.Viewbox.X, brush.Viewbox.Y, brush.Viewbox.Width, brush.Viewbox.Height, brush.Viewport.X, brush.Viewport.Y) && finite2(brush.Viewport.Width, brush.Viewport.Height)) || brush.Viewbox.Width <= 0 || brush.Viewbox.Height <= 0 || brush.Viewport.Width <= 0 || brush.Viewport.Height <= 0 {
		return FallbackImageViewbox, nil
	}
	basePart := brush.Part
	if basePart == "" {
		basePart = state.PagePart
	}
	if basePart == "" {
		basePart = "/"
	}
	imagePart, err := resolvePart(basePart, brush.ImageSource)
	if err != nil || imagePart == "" {
		return FallbackImageViewbox, nil
	}
	extent, err := w.imagePhysicalExtent(ctx, imagePart)
	if err != nil {
		return FallbackNone, err
	}
	if brush.Viewbox.X != 0 || brush.Viewbox.Y != 0 || !extent.ok || math.Abs(brush.Viewbox.Width-extent.width) > 1e-6*max(1, extent.width) || math.Abs(brush.Viewbox.Height-extent.height) > 1e-6*max(1, extent.height) {
		return FallbackImageViewbox, nil
	}
	return FallbackNone, nil
}

// pathFallbackReasonsWithImage 汇总路径及关联图像画刷Viewbox的完整回退原因位掩码
// 入参: ctx 取消Context, path 路径元素, state 当前有效状态, fill 生效填充画刷, stroke 生效描边画刷
// 返回: FallbackReason 合并后的回退位掩码, error 取消或阅读器已关闭错误
func (w *sceneWalker) pathFallbackReasonsWithImage(ctx context.Context, path *Path, state WalkState, fill, stroke *Brush) (FallbackReason, error) {
	reasons := w.pathFallbackReasons(path, state, fill, stroke)
	for _, b := range [2]*Brush{fill, stroke} {
		extra, err := w.imageBrushViewboxFallback(ctx, b, state)
		if err != nil {
			return FallbackNone, err
		}
		reasons |= extra
	}
	return reasons, nil
}

// walkPath 分发Path关联的图像、可展开VisualBrush、平铺VisualBrush单瓦片以及常规矢量路径事件
// 入参: ctx 取消Context, path 路径元素, state 当前有效状态, depth 元素深度, brushDepth 画刷深度
// 返回: error 遍历或回调错误
func (w *sceneWalker) walkPath(ctx context.Context, path *Path, state WalkState, depth, brushDepth int) error {
	invisibleMeta := w.config.includeInvisible && pathHasInvisibleMetadata(path, state.NavigateURI)
	if path.Fill == nil && path.Stroke == nil {
		if !invisibleMeta {
			return nil
		}
		if path.Data == nil {
			return wrapPartError(state.PagePart, "Path", fmt.Errorf("%w: missing scene geometry", ErrInvalid))
		}
		if len(path.Data.Figures) == 0 {
			return nil
		}
		reasons := w.pathFallbackReasons(path, state, nil, nil)
		return w.emitPathEvent(ctx, path, state, nil, nil, false, reasons)
	}
	if path.Data == nil {
		return wrapPartError(state.PagePart, "Path", fmt.Errorf("%w: missing scene geometry", ErrInvalid))
	}
	if len(path.Data.Figures) == 0 {
		return nil
	}
	if state.Opacity == 0 {
		reasons, err := w.pathFallbackReasonsWithImage(ctx, path, state, path.Fill, path.Stroke)
		if err != nil {
			return err
		}
		return w.emitPathEvent(ctx, path, state, path.Fill, path.Stroke, false, reasons)
	}
	if path.Fill != nil && path.Fill.Kind == BrushImage && w.visitor.Image != nil {
		if path.Stroke != nil && (path.Opacity < 1 || state.OpacityMask != nil) {
			reasons, err := w.pathFallbackReasonsWithImage(ctx, path, state, path.Fill, path.Stroke)
			if err != nil {
				return err
			}
			if w.visitor.Path != nil {
				return w.emitPathEvent(ctx, path, state, path.Fill, path.Stroke, true, reasons)
			}
			return w.emitImageBrush(ctx, path, state, true, reasons)
		}
		if err := w.emitImageBrush(ctx, path, state, false, FallbackNone); err != nil {
			return err
		}
		if path.Stroke == nil {
			return nil
		}
		strokeNeeds := state.OpacityMask != nil || path.Stroke.Kind == BrushVisual || path.Stroke.Kind == BrushImage
		strokeReasons, err := w.pathFallbackReasonsWithImage(ctx, path, state, nil, path.Stroke)
		if err != nil {
			return err
		}
		return w.emitPathEvent(ctx, path, state, nil, path.Stroke, strokeNeeds, strokeReasons)
	}
	if path.Fill != nil && path.Fill.Kind == BrushVisual && path.Fill.TileMode == TileNone && w.config.expandVisualBrush {
		expanded, extraReasons, err := w.expandVisualBrush(ctx, path, path.Fill, state, depth, brushDepth, false)
		if err != nil {
			return err
		}
		if expanded {
			if path.Stroke == nil {
				return nil
			}
			strokeNeeds := path.Stroke.Kind == BrushVisual || path.Stroke.Kind == BrushImage
			strokeReasons, err := w.pathFallbackReasonsWithImage(ctx, path, state, nil, path.Stroke)
			if err != nil {
				return err
			}
			return w.emitPathEvent(ctx, path, state, nil, path.Stroke, strokeNeeds, strokeReasons)
		}
		reasons, err := w.pathFallbackReasonsWithImage(ctx, path, state, path.Fill, path.Stroke)
		if err != nil {
			return err
		}
		return w.emitPathEvent(ctx, path, state, path.Fill, path.Stroke, true, reasons|extraReasons)
	}
	if path.Fill != nil && path.Fill.Kind == BrushVisual && path.Fill.TileMode != TileNone && w.config.expandTiledVisualBrush {
		expanded, extraReasons, err := w.expandVisualBrush(ctx, path, path.Fill, state, depth, brushDepth, true)
		if err != nil {
			return err
		}
		if expanded {
			if path.Stroke == nil {
				return nil
			}
			strokeNeeds := state.OpacityMask != nil || path.Stroke.Kind == BrushVisual || path.Stroke.Kind == BrushImage
			strokeReasons, err := w.pathFallbackReasonsWithImage(ctx, path, state, nil, path.Stroke)
			if err != nil {
				return err
			}
			return w.emitPathEvent(ctx, path, state, nil, path.Stroke, strokeNeeds, strokeReasons)
		}
		reasons, err := w.pathFallbackReasonsWithImage(ctx, path, state, path.Fill, path.Stroke)
		if err != nil {
			return err
		}
		return w.emitPathEvent(ctx, path, state, path.Fill, path.Stroke, true, reasons|extraReasons)
	}
	reasons, err := w.pathFallbackReasonsWithImage(ctx, path, state, path.Fill, path.Stroke)
	if err != nil {
		return err
	}
	needsFallback := state.OpacityMask != nil || (path.Fill != nil && (path.Fill.Kind == BrushVisual || path.Fill.Kind == BrushImage)) || (path.Stroke != nil && (path.Stroke.Kind == BrushVisual || path.Stroke.Kind == BrushImage))
	return w.emitPathEvent(ctx, path, state, path.Fill, path.Stroke, needsFallback, reasons)
}

// emitImageBrush 解析ImageBrush部件引用、放置变换、源物理尺寸与宿主几何外包矩形并附带回退原因触发Image回调
// 入参: ctx 取消Context, path 宿主路径, state 当前有效状态, forceFallback 是否强制标记光栅回退, extraReasons 额外回退原因位掩码
// 返回: error 回调或边界错误
func (w *sceneWalker) emitImageBrush(ctx context.Context, path *Path, state WalkState, forceFallback bool, extraReasons FallbackReason) error {
	keepStroke := forceFallback && path.Stroke != nil && w.visitor.Path == nil
	brush := path.Fill
	basePart := brush.Part
	if basePart == "" {
		basePart = state.PagePart
	}
	if basePart == "" {
		basePart = "/"
	}
	reasons := w.inheritedReasons | extraReasons
	if state.OpacityMask != nil {
		reasons |= FallbackOpacityMask
	}
	brushFallback := false
	resolvedImage := true
	imagePart, err := resolvePart(basePart, brush.ImageSource)
	if err != nil {
		w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "ImageBrush", Attribute: "ImageSource", Message: err.Error()})
		imagePart = brush.ImageSource
		brushFallback = true
		resolvedImage = false
	}
	profilePart := ""
	if brush.ImageProfileURI != "" {
		resolved, profErr := resolvePart(basePart, brush.ImageProfileURI)
		if profErr != nil {
			w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "ImageBrush", Attribute: "ImageProfileUri", Message: profErr.Error()})
			profilePart = brush.ImageProfileURI
			brushFallback = true
		} else {
			profilePart = resolved
		}
	}
	bounds, err := walkGeometryBounds(path.Data)
	if err != nil {
		w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "Path", Attribute: "Data", Message: err.Error()})
		brushFallback = true
	}
	brushOpacity := 1.0
	validOpacity := finite1(brush.Opacity) && brush.Opacity >= 0 && brush.Opacity <= 1
	if !validOpacity {
		w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "ImageBrush", Attribute: "Opacity", Message: "image brush opacity out of range"})
		brushFallback = true
	} else {
		brushOpacity = brush.Opacity
	}
	if !keepStroke && colorClamp(state.Opacity*brushOpacity) == 0 && !w.config.includeInvisible {
		return nil
	}
	var extent walkImageExtent
	if resolvedImage && imagePart != "" {
		extent, err = w.imagePhysicalExtent(ctx, imagePart)
		if err != nil {
			return err
		}
	}
	var imageExtent Point
	if extent.ok {
		imageExtent = Point{X: extent.width, Y: extent.height}
	}
	imageTransform := state.Matrix
	brushMatrix := state.Matrix
	viewportClip := false
	if brush.TileMode > TileFlipXY {
		w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "ImageBrush", Message: "invalid image brush tile mode"})
		brushFallback = true
	} else {
		if brush.TileMode != TileNone {
			brushFallback = true
			reasons |= FallbackImageTile
		}
		transformOK := true
		if brush.Transform != nil {
			if !geometryFillMatrixFinite(*brush.Transform) {
				w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "ImageBrush", Attribute: "Transform", Message: "non-finite image brush transform"})
				brushFallback = true
				transformOK = false
			} else {
				brushMatrix = strokePathCompose(brushMatrix, *brush.Transform)
				if !geometryFillMatrixFinite(brushMatrix) {
					w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "ImageBrush", Attribute: "Transform", Message: "image brush transform overflow"})
					brushFallback = true
					transformOK = false
				}
			}
		}
		if transformOK && geometryMatrixSingular(brushMatrix) {
			if brush.TileMode == TileNone && !keepStroke && !(w.config.includeInvisible && pathHasInvisibleMetadata(path, state.NavigateURI)) {
				return nil
			}
			w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "ImageBrush", Attribute: "Transform", Message: "singular image brush transform"})
			brushFallback = true
			transformOK = false
		}
		if !(finite6(brush.Viewbox.X, brush.Viewbox.Y, brush.Viewbox.Width, brush.Viewbox.Height, brush.Viewport.X, brush.Viewport.Y) && finite2(brush.Viewport.Width, brush.Viewport.Height)) || brush.Viewbox.Width <= 0 || brush.Viewbox.Height <= 0 || brush.Viewport.Width <= 0 || brush.Viewport.Height <= 0 {
			w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "ImageBrush", Attribute: "Viewbox", Message: "degenerate image brush viewbox or viewport"})
			brushFallback = true
			reasons |= FallbackImageViewbox
		} else {
			if transformOK {
				sx := brush.Viewport.Width / brush.Viewbox.Width
				sy := brush.Viewport.Height / brush.Viewbox.Height
				mapping := Matrix{A: sx, D: sy, E: brush.Viewport.X - brush.Viewbox.X*sx, F: brush.Viewport.Y - brush.Viewbox.Y*sy}
				composed := strokePathCompose(brushMatrix, mapping)
				if !geometryFillMatrixFinite(composed) || geometryMatrixSingular(composed) {
					w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "ImageBrush", Attribute: "Transform", Message: "image brush transform overflow"})
					brushFallback = true
				} else {
					imageTransform = composed
					viewportClip = brush.TileMode == TileNone
				}
			}
			if brush.Viewbox.X != 0 || brush.Viewbox.Y != 0 || !extent.ok || math.Abs(brush.Viewbox.Width-extent.width) > 1e-6*max(1, extent.width) || math.Abs(brush.Viewbox.Height-extent.height) > 1e-6*max(1, extent.height) {
				brushFallback = true
				reasons |= FallbackImageViewbox
			}
		}
	}
	imgState := state
	if viewportClip && !keepStroke {
		tail := state.clipTail
		if tail == nil && len(state.Clip) > 0 {
			for _, existing := range state.Clip {
				tail = w.pushClip(tail, existing)
			}
		}
		imgState.clipTail = w.pushClip(tail, WalkClip{Geometry: renderBoxGeometry(brush.Viewport), Matrix: brushMatrix, Aliased: state.EdgeMode == EdgeModeAliased})
		imgState.Clip = nil
	}
	imgState = w.materializeState(imgState)
	localOpacity := path.Opacity
	if !keepStroke {
		imgState.Opacity = colorClamp(state.Opacity * brushOpacity)
		localOpacity = colorClamp(path.Opacity * brushOpacity)
	}
	normPath := *path
	if !keepStroke {
		normPath.Stroke = nil
		if validOpacity && brush.Opacity != 1 {
			normFill := *brush
			normFill.Opacity = 1
			normPath.Fill = &normFill
		}
	}
	event := WalkImageEvent{
		State:               imgState,
		LocalOpacity:        localOpacity,
		ImagePart:           imagePart,
		ImageProfilePart:    profilePart,
		ImageExtent:         imageExtent,
		Brush:               brush,
		ImageTransform:      imageTransform,
		Bounds:              bounds,
		ClipPath:            path.Data,
		TileMode:            brush.TileMode,
		NeedsRasterFallback: w.forceRasterFallback || forceFallback || brushFallback || state.OpacityMask != nil,
		FallbackReasons:     reasons,
		FallbackDPI:         w.config.fallbackDPI,
		element:             &normPath,
	}
	w.warnFlush()
	return w.visitor.Image(ctx, event)
}

// imagePhysicalExtent 经轻量图像头读取并缓存图像部件在96DPI物理单位下的完整尺寸，避免解压图像像素
// 入参: ctx 取消Context, imagePart 规范化图像部件URI
// 返回: walkImageExtent 图像物理宽高及可用标志, error 取消或阅读器已关闭错误
func (w *sceneWalker) imagePhysicalExtent(ctx context.Context, imagePart string) (walkImageExtent, error) {
	if w.reader == nil {
		return walkImageExtent{}, nil
	}
	if cached, ok := w.rawImageExtents[imagePart]; ok {
		return cached, nil
	}
	key := strings.ToLower(imagePart)
	if cached, ok := w.imageExtents[key]; ok {
		if w.rawImageExtents == nil {
			w.rawImageExtents = make(map[string]walkImageExtent, 4)
		}
		w.rawImageExtents[imagePart] = cached
		return cached, nil
	}
	useShared := w.reader.imageExtentCache != nil && w.reader.warning == nil && w.config.limits.MaxPartBytes >= w.reader.limits.MaxPartBytes
	if useShared {
		if cached, ok := w.reader.imageExtentCache.get(key); ok {
			w.storeImageExtent(imagePart, key, cached)
			return cached, nil
		}
	}
	info, err := w.reader.readWalkImageInfo(ctx, imagePart, w.config.limits, w.warnCollect)
	if err != nil {
		if cerr := walkContextError(ctx, err); cerr != nil {
			return walkImageExtent{}, cerr
		}
		if errors.Is(err, ErrClosed) || errors.Is(err, ErrLimit) {
			return walkImageExtent{}, err
		}
		w.storeImageExtent(imagePart, key, walkImageExtent{})
		if useShared {
			w.reader.imageExtentCache.set(key, walkImageExtent{})
		}
		return walkImageExtent{}, nil
	}
	if info == nil || info.Width <= 0 || info.Height <= 0 || !finite2(info.DPIX, info.DPIY) || info.DPIX <= 0 || info.DPIY <= 0 {
		w.storeImageExtent(imagePart, key, walkImageExtent{})
		if useShared {
			w.reader.imageExtentCache.set(key, walkImageExtent{})
		}
		return walkImageExtent{}, nil
	}
	extent := walkImageExtent{width: float64(info.Width) * 96 / info.DPIX, height: float64(info.Height) * 96 / info.DPIY, ok: true}
	w.storeImageExtent(imagePart, key, extent)
	if useShared {
		w.reader.imageExtentCache.set(key, extent)
	}
	return extent, nil
}

// storeImageExtent 将图像物理尺寸写入遍历器私有原始键与小写键双层本地缓存
// 入参: rawPart 原始部件名, lowerKey 小写键, extent 图像物理尺寸
func (w *sceneWalker) storeImageExtent(rawPart, lowerKey string, extent walkImageExtent) {
	if w.imageExtents == nil {
		w.imageExtents = make(map[string]walkImageExtent, 4)
	}
	if w.rawImageExtents == nil {
		w.rawImageExtents = make(map[string]walkImageExtent, 4)
	}
	w.imageExtents[lowerKey] = extent
	w.rawImageExtents[rawPart] = extent
}

// emitPathEvent 构造WalkPathEvent并调用Path回调，Data、Fill与Stroke作为只读零拷贝视图透传
// 入参: ctx 取消Context, path 路径元素, state 当前有效状态, fill 生效填充画刷, stroke 生效描边画刷, needsFallback 是否建议局部光栅化回退, reasons 精细化回退原因位掩码
// 返回: error 回调错误
func (w *sceneWalker) emitPathEvent(ctx context.Context, path *Path, state WalkState, fill, stroke *Brush, needsFallback bool, reasons FallbackReason) error {
	if w.visitor.Path == nil {
		return nil
	}
	elem := path
	if fill != path.Fill || stroke != path.Stroke {
		norm := *path
		norm.Fill = fill
		norm.Stroke = stroke
		elem = &norm
	}
	event := WalkPathEvent{
		State:               w.materializeState(state),
		LocalOpacity:        path.Opacity,
		Data:                path.Data,
		Fill:                fill,
		Stroke:              stroke,
		StrokeThickness:     path.StrokeThickness,
		StrokeDashArray:     slices.Clone(path.StrokeDashArray),
		StrokeDashOffset:    path.StrokeDashOffset,
		StrokeDashCap:       path.StrokeDashCap,
		StrokeStartLineCap:  path.StrokeStartLineCap,
		StrokeEndLineCap:    path.StrokeEndLineCap,
		StrokeLineJoin:      path.StrokeLineJoin,
		StrokeMiterLimit:    path.StrokeMiterLimit,
		SnapsToDevicePixels: cloneBoolPtr(path.SnapsToDevicePixels),
		AutomationName:      path.AutomationName,
		AutomationHelpText:  path.AutomationHelpText,
		NeedsRasterFallback: w.forceRasterFallback || needsFallback,
		FallbackReasons:     reasons,
		FallbackDPI:         w.config.fallbackDPI,
		element:             elem,
	}
	w.warnFlush()
	return w.visitor.Path(ctx, event)
}

// expandVisualBrush 统一校验非平铺与平铺VisualBrush约束、剪枝零透明度并展开内部矢量子树
// 入参: ctx 取消Context, path 宿主路径, brush 视觉画刷, state 宿主状态, depth 元素深度, brushDepth 画刷深度, tiled 是否按平铺单瓦片模式展开
// 返回: bool 是否成功完成矢量展开或剪枝, FallbackReason 失败时的附加回退原因, error 取消、资源上限或回调错误
func (w *sceneWalker) expandVisualBrush(ctx context.Context, path *Path, brush *Brush, state WalkState, depth, brushDepth int, tiled bool) (bool, FallbackReason, error) {
	baseReason := FallbackVisualBrush
	if tiled {
		baseReason = FallbackVisualBrushTile
	}
	if brush.Visual == nil {
		w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "VisualBrush", Attribute: "Visual", Message: "visual brush has no visual content"})
		return false, baseReason, nil
	}
	if brush.TileMode > TileFlipXY {
		w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "VisualBrush", Attribute: "TileMode", Message: "invalid visual brush tile mode"})
		return false, baseReason, nil
	}
	if state.OpacityMask != nil {
		w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "VisualBrush", Attribute: "OpacityMask", Message: "visual brush host opacity mask requires raster fallback"})
		return false, FallbackOpacityMask | baseReason, nil
	}
	if path.Stroke != nil && path.Opacity < 1 {
		w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "VisualBrush", Attribute: "Opacity", Message: "translucent stroked visual brush host requires raster fallback"})
		return false, FallbackTranslucentFillStroke | baseReason, nil
	}
	if brushDepth >= w.config.maxBrushDepth {
		w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "VisualBrush", Message: fmt.Sprintf("visual brush recursion depth exceeds limit %d", w.config.maxBrushDepth)})
		return false, FallbackVisualBrush | baseReason, nil
	}
	if w.activeBrushes[brush] || w.activeElements[brush.Visual] {
		w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "VisualBrush", Message: "cyclic visual brush reference detected"})
		return false, FallbackVisualBrush | baseReason, nil
	}
	brushMatrix := state.Matrix
	if brush.Transform != nil {
		if !geometryFillMatrixFinite(*brush.Transform) {
			w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "VisualBrush", Attribute: "Transform", Message: "non-finite visual brush transform"})
			return false, baseReason, nil
		}
		brushMatrix = strokePathCompose(brushMatrix, *brush.Transform)
	}
	if !geometryFillMatrixFinite(brushMatrix) {
		w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "VisualBrush", Attribute: "Transform", Message: "visual brush transform overflow"})
		return false, baseReason, nil
	}
	if geometryMatrixSingular(brushMatrix) {
		if tiled {
			w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "VisualBrush", Attribute: "Transform", Message: "singular tiled visual brush transform"})
			return false, baseReason, nil
		}
		if w.config.includeInvisible && pathHasInvisibleMetadata(path, state.NavigateURI) && path.Stroke == nil {
			return false, FallbackNone, nil
		}
		return true, FallbackNone, nil
	}
	if !(finite6(brush.Viewbox.X, brush.Viewbox.Y, brush.Viewbox.Width, brush.Viewbox.Height, brush.Viewport.X, brush.Viewport.Y) && finite2(brush.Viewport.Width, brush.Viewport.Height)) || brush.Viewbox.Width <= 0 || brush.Viewbox.Height <= 0 || brush.Viewport.Width <= 0 || brush.Viewport.Height <= 0 {
		w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "VisualBrush", Attribute: "Viewbox", Message: "degenerate visual brush viewbox or viewport"})
		return false, baseReason, nil
	}
	sx := brush.Viewport.Width / brush.Viewbox.Width
	sy := brush.Viewport.Height / brush.Viewbox.Height
	var walkMatrix Matrix
	if tiled {
		walkMatrix = Matrix{A: sx, D: sy, E: -brush.Viewbox.X * sx, F: -brush.Viewbox.Y * sy}
	} else {
		mapping := Matrix{A: sx, D: sy, E: brush.Viewport.X - brush.Viewbox.X*sx, F: brush.Viewport.Y - brush.Viewbox.Y*sy}
		walkMatrix = strokePathCompose(brushMatrix, mapping)
	}
	if !geometryFillMatrixFinite(walkMatrix) || geometryMatrixSingular(walkMatrix) || !finite1(brush.Opacity) || brush.Opacity < 0 || brush.Opacity > 1 {
		w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "VisualBrush", Message: "visual brush mapping or opacity out of range"})
		return false, baseReason, nil
	}
	effectiveOpacity := colorClamp(state.Opacity * brush.Opacity)
	if effectiveOpacity == 0 {
		if w.config.includeInvisible && pathHasInvisibleMetadata(path, state.NavigateURI) && path.Stroke == nil {
			return false, FallbackNone, nil
		}
		return true, FallbackNone, nil
	}
	clipAliased := state.EdgeMode == EdgeModeAliased
	groupClipTail := state.clipTail
	if groupClipTail == nil && len(state.Clip) > 0 {
		for _, existing := range state.Clip {
			groupClipTail = w.pushClip(groupClipTail, existing)
		}
	}
	if path.Data != nil {
		groupClipTail = w.pushClip(groupClipTail, WalkClip{Geometry: path.Data, Matrix: state.Matrix, Aliased: clipAliased})
	}
	groupState := state
	groupState.clipTail = groupClipTail
	groupState.Clip = nil
	groupState.Opacity = effectiveOpacity
	groupState.OpacityMask = nil
	groupState.NavigateURI = ""
	groupState.Name = ""
	kind := WalkGroupVisualBrush
	var walkState WalkState
	if tiled {
		kind = WalkGroupVisualBrushTile
		groupState.Matrix = brushMatrix
		walkState = state
		walkState.Matrix = walkMatrix
		walkState.clipTail = w.pushClip(nil, WalkClip{Geometry: renderBoxGeometry(Rect{Width: brush.Viewport.Width, Height: brush.Viewport.Height}), Matrix: IdentityMatrix(), Aliased: clipAliased})
		walkState.Clip = nil
		walkState.Opacity = 1
		walkState.OpacityMask = nil
		walkState.NavigateURI = ""
		walkState.Name = ""
	} else {
		groupState.clipTail = w.pushClip(groupState.clipTail, WalkClip{Geometry: renderBoxGeometry(brush.Viewport), Matrix: brushMatrix, Aliased: clipAliased})
		groupState.Matrix = walkMatrix
		walkState = groupState
	}
	var groupEvent WalkGroupEvent
	if w.visitor.EnterGroup != nil || w.visitor.LeaveGroup != nil {
		groupEvent = WalkGroupEvent{
			State:               w.materializeState(groupState),
			Kind:                kind,
			Brush:               brush,
			HostData:            path.Data,
			HostMatrix:          state.Matrix,
			LocalOpacity:        colorClamp(path.Opacity * brush.Opacity),
			EdgeMode:            state.EdgeMode,
			NeedsRasterFallback: w.forceRasterFallback,
			FallbackReasons:     w.inheritedReasons,
			FallbackDPI:         w.config.fallbackDPI,
		}
	}
	if w.activeBrushes == nil {
		w.activeBrushes = make(map[*Brush]bool, 4)
	}
	w.activeBrushes[brush] = true
	defer delete(w.activeBrushes, brush)
	if w.visitor.EnterGroup != nil {
		w.warnFlush()
		if err := w.visitor.EnterGroup(ctx, groupEvent); err != nil {
			if errors.Is(err, ErrSkipGroup) {
				return true, FallbackNone, nil
			}
			return false, FallbackNone, err
		}
	}
	if err := w.walkElement(ctx, brush.Visual, walkState, depth+1, brushDepth+1); err != nil {
		return false, FallbackNone, err
	}
	if w.visitor.LeaveGroup != nil {
		w.warnFlush()
		groupEvent.State = w.materializeState(groupState)
		if err := w.visitor.LeaveGroup(ctx, groupEvent); err != nil {
			return false, FallbackNone, err
		}
	}
	return true, FallbackNone, nil
}

// walkGlyphs 解析规范化字体URI、字形定位与按需轮廓几何并触发Glyphs回调
// 入参: ctx 取消Context, glyphs 字形元素, state 当前有效状态
// 返回: error 资源上限、取消或回调错误
func (w *sceneWalker) walkGlyphs(ctx context.Context, glyphs *Glyphs, state WalkState) error {
	if w.visitor.Glyphs == nil {
		return nil
	}
	if !w.config.includeInvisible && (glyphs.FontRenderingEmSize == 0 || glyphs.Fill == nil) {
		return nil
	}
	fontPart := glyphs.FontPart
	collectionIndex := glyphs.CollectionIndex
	hasCollectionIndex := glyphs.HasCollectionIndex
	invalidFontURI := false
	if fontPart == "" {
		if glyphs.FontURI == "" {
			w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "Glyphs", Attribute: "FontUri", Message: "missing font URI"})
			invalidFontURI = true
		} else {
			partURI, idx, hasIdx, err := ParseFontURI(strings.Trim(glyphs.FontURI, " \t\r\n"))
			if err != nil {
				w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "Glyphs", Attribute: "FontUri", Message: err.Error()})
				invalidFontURI = true
			} else {
				basePart := glyphs.Part
				if basePart == "" {
					basePart = state.PagePart
				}
				if basePart == "" {
					basePart = "/"
				}
				resolved, resErr := resolvePart(basePart, partURI)
				if resErr != nil {
					w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "Glyphs", Attribute: "FontUri", Message: resErr.Error()})
					invalidFontURI = true
				} else {
					fontPart = resolved
					if hasIdx {
						collectionIndex = idx
						hasCollectionIndex = true
					}
				}
			}
		}
	}
	fontURI := fontPart
	if fontPart != "" && hasCollectionIndex {
		fontURI = w.cachedFontURI(fontPart, collectionIndex)
	} else if fontURI == "" {
		fontURI = glyphs.FontURI
	}
	reasons := w.inheritedReasons
	if state.OpacityMask != nil {
		reasons |= FallbackOpacityMask
	}
	if glyphs.Fill != nil {
		reasons |= walkBrushFallbackReasons(glyphs.Fill)
		extra, err := w.imageBrushViewboxFallback(ctx, glyphs.Fill, state)
		if err != nil {
			return err
		}
		reasons |= extra
	}
	indices := glyphs.Indices
	if !w.ownedPage {
		indices = cloneGlyphClusters(glyphs.Indices)
	}
	event := WalkGlyphsEvent{
		State:               w.materializeState(state),
		LocalOpacity:        glyphs.Opacity,
		FontURI:             fontURI,
		FontPart:            fontPart,
		CollectionIndex:     collectionIndex,
		HasCollectionIndex:  hasCollectionIndex,
		FontSize:            glyphs.FontRenderingEmSize,
		Origin:              glyphs.Origin,
		Text:                glyphs.Text,
		Indices:             indices,
		BidiLevel:           glyphs.BidiLevel,
		IsSideways:          glyphs.IsSideways,
		StyleSimulations:    glyphs.StyleSimulations,
		CaretStops:          glyphs.CaretStops,
		DeviceFontName:      glyphs.DeviceFontName,
		Fill:                glyphs.Fill,
		NeedsRasterFallback: w.forceRasterFallback || invalidFontURI || state.OpacityMask != nil || (glyphs.Fill != nil && (glyphs.Fill.Kind == BrushVisual || glyphs.Fill.Kind == BrushImage)),
		FallbackReasons:     reasons,
		FallbackDPI:         w.config.fallbackDPI,
		element:             glyphs,
	}
	if fontPart != "" {
		if err := w.populateGlyphPositions(ctx, glyphs, fontPart, collectionIndex, state, &event); err != nil {
			return err
		}
	}
	w.warnFlush()
	return w.visitor.Glyphs(ctx, event)
}

// cachedFontURI 缓存带集合索引的规范化字体URI，避免每条Glyphs重复格式化字符串
// 入参: fontPart 规范化字体部件URI, collectionIndex 字体集合索引
// 返回: string 带#索引后缀的字体URI
func (w *sceneWalker) cachedFontURI(fontPart string, collectionIndex uint32) string {
	key := fontCacheKey{part: fontPart, index: collectionIndex}
	if cached, ok := w.fontURIs[key]; ok {
		return cached
	}
	uri := fontPart + "#" + strconv.FormatUint(uint64(collectionIndex), 10)
	if w.fontURIs == nil {
		w.fontURIs = make(map[fontCacheKey]string, 4)
	}
	w.fontURIs[key] = uri
	return uri
}

// allocGlyphPositions 从页内分块Arena切出容量封顶的GlyphPosition切片，兼顾低分配与防跨事件覆写
// 入参: n 所需字形位置数量
// 返回: []GlyphPosition 容量等于长度的独立切片, int 失败回滚点
func (w *sceneWalker) allocGlyphPositions(n int) ([]GlyphPosition, int) {
	if cap(w.glyphPosArena)-len(w.glyphPosArena) < n {
		slabCap := 512
		if n > slabCap {
			slabCap = n
		}
		w.glyphPosArena = make([]GlyphPosition, 0, slabCap)
	}
	start := len(w.glyphPosArena)
	end := start + n
	w.glyphPosArena = w.glyphPosArena[:end]
	return w.glyphPosArena[start:end:end], start
}

// populateGlyphPositions 单遍无闭包计算字形定位与按需矢量轮廓，非致命字体问题通过诊断上报并标记回退
// 入参: ctx 取消Context, glyphs 字形元素, fontPart 规范化字体部件URI, collectionIndex 字体集合索引, state 当前有效状态, event 待填充事件
// 返回: error 取消、关闭或资源上限错误
func (w *sceneWalker) populateGlyphPositions(ctx context.Context, glyphs *Glyphs, fontPart string, collectionIndex uint32, state WalkState, event *WalkGlyphsEvent) error {
	count, err := glyphRunCountFast(glyphs, w.remainingGlyphs, w.ownedPage)
	if err != nil {
		if errors.Is(err, ErrLimit) {
			return wrapPartError(state.PagePart, "Glyphs", err)
		}
		w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "Glyphs", Message: err.Error()})
		event.NeedsRasterFallback = true
		return nil
	}
	source, err := w.loadFont(ctx, fontPart, collectionIndex)
	if err != nil {
		if cerr := walkContextError(ctx, err); cerr != nil {
			return cerr
		}
		if errors.Is(err, ErrClosed) || errors.Is(err, ErrLimit) {
			return err
		}
		w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "Glyphs", Attribute: "FontUri", Message: err.Error()})
		event.NeedsRasterFallback = true
		return nil
	}
	metrics := source.metrics
	event.unitsPerEm = float64(metrics.unitsPerEm)
	event.ascender = float64(metrics.hhea.ascender)
	event.descender = float64(metrics.hhea.descender)
	if event.ascender == 0 && event.descender == 0 && metrics.os2 != nil {
		event.ascender = float64(metrics.os2.typoAscender)
		event.descender = float64(metrics.os2.typoDescender)
	}
	bitmapOnly := fontIsBitmapOnly(source.face)
	yMax := source.glyphYMax
	if bitmapOnly {
		event.NeedsRasterFallback = true
		event.FallbackReasons |= FallbackBitmapFont
		if glyphs.IsSideways {
			bitmapYMax, bitmapErr := w.bitmapGlyphYMax(ctx, source, glyphs, state.Matrix)
			if bitmapErr != nil {
				if cerr := walkContextError(ctx, bitmapErr); cerr != nil {
					return cerr
				}
				if errors.Is(bitmapErr, ErrLimit) {
					return wrapPartError(state.PagePart, "Glyphs", bitmapErr)
				}
				w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "Glyphs", Message: bitmapErr.Error()})
				return nil
			}
			yMax = bitmapYMax
		}
	}
	if metrics == nil || metrics.unitsPerEm < 16 || metrics.unitsPerEm > 16384 || metrics.numGlyphs == 0 {
		w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "Glyphs", Message: fmt.Errorf("%w: invalid glyph run font metrics", ErrInvalid).Error()})
		event.NeedsRasterFallback = true
		return nil
	}
	rtl, sideways := glyphs.BidiLevel&1 != 0, glyphs.IsSideways
	var bold, italic bool
	switch glyphs.StyleSimulations {
	case "", "None":
	case "BoldSimulation":
		bold = true
	case "ItalicSimulation":
		italic = true
	case "BoldItalicSimulation":
		bold, italic = true, true
	default:
		w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "Glyphs", Message: fmt.Errorf("%w: unknown glyph style simulation", ErrInvalid).Error()})
		event.NeedsRasterFallback = true
		return nil
	}
	boldRadius := 0.0
	if bold {
		boldRadius = float64(metrics.unitsPerEm) / 100
	}
	scale, metricScale := glyphs.FontRenderingEmSize/float64(metrics.unitsPerEm), glyphs.FontRenderingEmSize/100
	direction := 1.0
	if rtl {
		direction = -1
	}
	shear := 0.0
	if italic {
		shear = math.Tan(math.Pi / 9)
	}
	baseA, baseB, baseC, baseD := scale, 0.0, scale*shear, -scale
	if sideways {
		baseA, baseB, baseC, baseD = scale*shear, -scale, -scale, 0.0
	}
	hasCancel := ctx != nil && ctx.Done() != nil
	if hasCancel {
		if err := checkContext(ctx); err != nil {
			return err
		}
	}
	positions, arenaStart := w.allocGlyphPositions(count)
	usedCmap := false
	total, compensation := 0.0, 0.0
	text := glyphs.Text
	hasText := text != ""
	units, clusterIndex, posIdx := 0, 0, 0
	transform := state.Matrix
	needsYMax := sideways && metrics.needsGlyphYMax()
	for _, cluster := range glyphs.Indices {
		start, end := -1, -1
		var first rune
		if hasText {
			start = units
			if cluster.CodeUnitCount == 1 && text[0] < utf8.RuneSelf {
				first = rune(text[0])
				units++
				text = text[1:]
			} else {
				first, _ = utf8.DecodeRuneInString(text)
				for remaining := cluster.CodeUnitCount; remaining > 0; {
					if text[0] < utf8.RuneSelf {
						remaining--
						units++
						text = text[1:]
						continue
					}
					r, size := utf8.DecodeRuneInString(text)
					width := 1
					if r > 0xffff {
						width = 2
					}
					remaining -= width
					units += width
					text = text[size:]
				}
			}
			end = units
		}
		for _, entry := range cluster.Glyphs {
			if hasCancel && posIdx&255 == 0 {
				if err := checkContext(ctx); err != nil {
					w.glyphPosArena = w.glyphPosArena[:arenaStart]
					return err
				}
			}
			pos, nextTotal, nextComp, posErr, rangeErr := walkPlaceOneGlyph(source, metrics, yMax, needsYMax, entry, first, start, end, clusterIndex, glyphs.Origin, direction, scale, metricScale, baseA, baseB, baseC, baseD, rtl, sideways, bold, transform, total, compensation, &usedCmap)
			if posErr != nil {
				w.glyphPosArena = w.glyphPosArena[:arenaStart]
				if cerr := walkContextError(ctx, posErr); cerr != nil {
					return cerr
				}
				if errors.Is(posErr, ErrLimit) {
					return posErr
				}
				w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "Glyphs", Message: posErr.Error()})
				event.NeedsRasterFallback = true
				return nil
			}
			if rangeErr != nil {
				w.glyphPosArena = w.glyphPosArena[:arenaStart]
				return wrapPartError(state.PagePart, "Glyphs", rangeErr)
			}
			total, compensation = nextTotal, nextComp
			positions[posIdx] = pos
			posIdx++
		}
		clusterIndex++
	}
	for len(text) > 0 {
		var r rune
		if text[0] < utf8.RuneSelf {
			r = rune(text[0])
			text = text[1:]
		} else {
			var size int
			r, size = utf8.DecodeRuneInString(text)
			text = text[size:]
		}
		if hasCancel && posIdx&255 == 0 {
			if err := checkContext(ctx); err != nil {
				w.glyphPosArena = w.glyphPosArena[:arenaStart]
				return err
			}
		}
		pos, nextTotal, nextComp, posErr, rangeErr := walkPlaceOneGlyph(source, metrics, yMax, needsYMax, GlyphIndex{}, r, units, units+1, clusterIndex, glyphs.Origin, direction, scale, metricScale, baseA, baseB, baseC, baseD, rtl, sideways, bold, transform, total, compensation, &usedCmap)
		if posErr != nil {
			w.glyphPosArena = w.glyphPosArena[:arenaStart]
			if cerr := walkContextError(ctx, posErr); cerr != nil {
				return cerr
			}
			if errors.Is(posErr, ErrLimit) {
				return posErr
			}
			w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "Glyphs", Message: posErr.Error()})
			event.NeedsRasterFallback = true
			return nil
		}
		if rangeErr != nil {
			w.glyphPosArena = w.glyphPosArena[:arenaStart]
			return wrapPartError(state.PagePart, "Glyphs", rangeErr)
		}
		total, compensation = nextTotal, nextComp
		positions[posIdx] = pos
		posIdx++
		units++
		clusterIndex++
	}
	if usedCmap {
		source.replayCmapWarnings(w.warnCollect)
	}
	w.remainingGlyphs -= posIdx
	if w.config.resolveGlyphOutlines {
		outlines := make([]*Geometry, posIdx)
		if bitmapOnly {
			w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "Glyphs", Message: "bitmap-only font has no scalable outline"})
		} else {
			for i := range positions {
				if hasCancel && i&255 == 0 {
					if err := checkContext(ctx); err != nil {
						return err
					}
				}
				gid := positions[i].Index
				cachedOutline, outlineErr := source.glyphOutlineCached(gid)
				if outlineErr != nil {
					w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "Glyphs", Message: outlineErr.Error()})
					event.NeedsRasterFallback = true
					event.FallbackReasons |= FallbackGlyphOutline
					continue
				}
				if bold && len(cachedOutline.Figures) > 0 {
					expanded, boldErr := w.walkBoldOutlineCached(ctx, source, gid, boldRadius)
					if boldErr != nil {
						if cerr := walkContextError(ctx, boldErr); cerr != nil {
							return cerr
						}
						if errors.Is(boldErr, ErrLimit) {
							return wrapPartError(state.PagePart, "Glyphs", boldErr)
						}
						w.reportDiagnostic(Diagnostic{Part: state.PagePart, Element: "Glyphs", Message: boldErr.Error()})
						event.NeedsRasterFallback = true
						event.FallbackReasons |= FallbackGlyphOutline
						continue
					}
					cachedOutline = expanded
				}
				out := *cachedOutline
				t := positions[i].Transform
				out.Transform = &t
				outlines[i] = &out
			}
		}
		event.Outlines = outlines
	}
	event.Glyphs = positions
	return nil
}

// bitmapGlyphYMax 为竖排纯位图字体提供基于EBLC/EBDT位图度量的顶部高度查询回调
// 入参: ctx 取消Context, source 已加载纯位图字体, glyphs 字形元素, transform 当前有效变换
// 返回: func(uint16) (float64, error) 字形顶部高度回调, error 取消、预算或位图索引错误
func (w *sceneWalker) bitmapGlyphYMax(ctx context.Context, source *fontSource, glyphs *Glyphs, transform Matrix) (func(uint16) (float64, error), error) {
	charge := func(amount uint64) error {
		if err := checkContext(ctx); err != nil {
			return err
		}
		if amount > w.remainingBoldWork {
			return fmt.Errorf("%w: scene walk bitmap work budget", ErrLimit)
		}
		w.remainingBoldWork -= amount
		return nil
	}
	if err := charge(uint64(source.face.tables["EBLC"].length) + uint64(source.face.tables["EBSC"].length) + 1); err != nil {
		return nil, err
	}
	x, y := fastHypot(transform.A, transform.B), fastHypot(transform.C, transform.D)
	if glyphs.IsSideways {
		x, y = y, x
	}
	x, y = x*glyphs.FontRenderingEmSize, y*glyphs.FontRenderingEmSize
	var strike *fontBitmapStrike
	scaleY := 1.0
	var ppemY uint8
	hasTarget := finite2(x, y) && x > 0 && y > 0
	if hasTarget {
		px, py := math.Round(x), math.Round(y)
		if px >= 1 && py >= 1 && px <= 255 && py <= 255 && math.Abs(x-px) <= 1e-9 && math.Abs(y-py) <= 1e-9 {
			selection, present, err := source.selectBitmapStrikeWithWork(uint16(px), uint16(py), true, charge)
			if err != nil {
				return nil, err
			}
			if present {
				strike = &source.bitmaps.strikes[selection.strike]
				scaleY = selection.scaleY
				ppemY = selection.ppemY
			}
		}
	}
	if strike == nil {
		if err := source.loadBitmaps(charge); err != nil {
			return nil, err
		}
		if source.bitmaps == nil || len(source.bitmaps.strikes) == 0 {
			return nil, fmt.Errorf("%w: no matching bitmap strike", ErrUnsupported)
		}
		if err := charge(uint64(len(source.bitmaps.strikes))); err != nil {
			return nil, err
		}
		bestDist := math.Inf(1)
		for _, matchDirection := range []bool{true, false} {
			for i := range source.bitmaps.strikes {
				candidate := &source.bitmaps.strikes[i]
				if candidate.ppemX == 0 || candidate.ppemY == 0 {
					continue
				}
				if matchDirection && candidate.flags&fontBitmapFlagVertical == 0 {
					continue
				}
				dist := 0.0
				if hasTarget {
					dist = fastHypot(float64(candidate.ppemX)-x, float64(candidate.ppemY)-y)
				}
				if strike == nil || dist < bestDist {
					strike = candidate
					ppemY = candidate.ppemY
					bestDist = dist
				}
			}
			if strike != nil {
				break
			}
		}
	}
	if strike == nil || ppemY == 0 {
		return nil, fmt.Errorf("%w: no matching bitmap strike", ErrUnsupported)
	}
	selection := fontBitmapSelection{scaleY: scaleY, ppemY: ppemY}
	return func(gid uint16) (float64, error) {
		if err := checkContext(ctx); err != nil {
			return 0, err
		}
		i := sort.Search(len(strike.entries), func(i int) bool { return strike.entries[i].gid >= gid })
		if i == len(strike.entries) || strike.entries[i].gid != gid {
			return 0, fmt.Errorf("%w: selected bitmap glyph %d is absent", ErrUnsupported, gid)
		}
		entry := strike.entries[i]
		if !entry.fixed && entry.start == entry.end {
			return 0, nil
		}
		metrics, _, err := strike.imageMetrics(entry, source.bitmaps.data[entry.start:entry.end])
		if err != nil {
			return 0, err
		}
		if metrics.width == 0 || metrics.height == 0 {
			return 0, nil
		}
		return source.bitmapGlyphTop(metrics, selection)
	}, nil
}

// loadFont 优先命中Reader跨页共享只读字体缓存，再维护本次遍历的独立预算计数
// 入参: ctx 取消Context, fontPart 字体部件URI, collectionIndex 字体集合索引
// 返回: *fontSource 只读字体源, error 读取、解析、预算、取消或关闭错误
func (w *sceneWalker) loadFont(ctx context.Context, fontPart string, collectionIndex uint32) (*fontSource, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	rawKey := fontCacheKey{part: fontPart, index: collectionIndex}
	if source := w.rawFontFaces[rawKey]; source != nil {
		return source, nil
	}
	part, err := opcPartName(fontPart)
	if err != nil {
		return nil, err
	}
	key := fontCacheKey{part: strings.ToLower(part), index: collectionIndex}
	if source := w.fontFaces[key]; source != nil {
		if w.rawFontFaces == nil {
			w.rawFontFaces = make(map[fontCacheKey]*fontSource, 4)
		}
		w.rawFontFaces[rawKey] = source
		return source, nil
	}
	if len(w.fontFaces) >= w.maxFonts {
		return nil, fmt.Errorf("%w: font face budget", ErrLimit)
	}
	_, charged := w.fontData[key.part]
	limit := int64(-1)
	if !charged {
		limit = min(w.remainingFontBytes, w.config.limits.MaxPartBytes)
	}
	source, _, err := w.reader.loadCachedFontSource(ctx, part, key.index, limit)
	if err != nil {
		return nil, err
	}
	if !charged {
		w.remainingFontBytes -= int64(len(source.face.data))
		if w.fontData == nil {
			w.fontData = make(map[string][]byte, 4)
		}
		w.fontData[key.part] = source.face.data
	}
	if w.fontFaces == nil {
		w.fontFaces = make(map[fontCacheKey]*fontSource, 4)
	}
	if w.rawFontFaces == nil {
		w.rawFontFaces = make(map[fontCacheKey]*fontSource, 4)
	}
	w.fontFaces[key] = source
	w.rawFontFaces[rawKey] = source
	return source, nil
}

// reportDiagnostic 在调用方注册了Diagnostic回调时上报非致命诊断
// 入参: diag 诊断记录
func (w *sceneWalker) reportDiagnostic(diag Diagnostic) {
	if w.visitor.Diagnostic != nil {
		w.warnFlush()
		w.visitor.Diagnostic(diag)
	}
}

// walkBoldOutlineCached 复用fontSource有界粗体轮廓缓存在设计单位空间生成加粗矢量轮廓，未命中时扣减单次遍历预算
// 入参: ctx 取消Context, source 只读字体源, gid 字形编号, radius 设计单位扩张半径
// 返回: *Geometry 只读非零填充加粗轮廓, error 几何、数值、预算或取消错误
func (w *sceneWalker) walkBoldOutlineCached(ctx context.Context, source *fontSource, gid uint16, radius float64) (*Geometry, error) {
	tolerance := max(0.25, float64(source.metrics.unitsPerEm)/256)
	return source.glyphBoldOutlineCached(ctx, gid, radius, tolerance, &w.remainingBoldEdges, &w.remainingBoldWork, &w.remainingBoldExact, false)
}

// clone 返回共享只读裁切切片的状态快照，若尚存持久化链表则物化为容量截断切片
// 返回: WalkState 状态快照
func (s WalkState) clone() WalkState {
	if s.clipTail != nil {
		if s.clipTail.cached != nil {
			s.Clip = s.clipTail.cached
		} else {
			clips := make([]WalkClip, s.clipTail.depth)
			for cur := s.clipTail; cur != nil; cur = cur.parent {
				if cur.cached != nil {
					copy(clips[:cur.depth], cur.cached)
					break
				}
				clips[cur.depth-1] = cur.clip
			}
			s.Clip = clips[:len(clips):len(clips)]
		}
		s.clipTail = nil
		return s
	}
	if len(s.Clip) > 0 && cap(s.Clip) > len(s.Clip) {
		s.Clip = s.Clip[:len(s.Clip):len(s.Clip)]
	}
	return s
}

// pushClip 向不可变持久化裁切栈追加单层裁切节点，零拷贝共享全部祖先前缀
// 入参: parent 父级裁切链表尾节点, item 新增裁切项
// 返回: *walkClipNode 新链表尾节点
func (w *sceneWalker) pushClip(parent *walkClipNode, item WalkClip) *walkClipNode {
	if len(w.clipNodeArena) == cap(w.clipNodeArena) {
		nextCap := min(max(cap(w.clipNodeArena)*2, 64), 512)
		w.clipNodeArena = make([]walkClipNode, 0, nextCap)
	}
	idx := len(w.clipNodeArena)
	w.clipNodeArena = w.clipNodeArena[:idx+1]
	depth := 1
	if parent != nil {
		depth = parent.depth + 1
	}
	node := &w.clipNodeArena[idx]
	*node = walkClipNode{parent: parent, clip: item, depth: depth}
	return node
}

// materializeClips 将不可变持久化裁切链表惰性物化为容量截断的只读切片，顺序深嵌套以只追加Slab摊还O(1)零覆写共享前缀
// 入参: tail 裁切链表尾节点
// 返回: []WalkClip 容量等于长度的只读裁切切片
func (w *sceneWalker) materializeClips(tail *walkClipNode) []WalkClip {
	if tail == nil {
		return nil
	}
	if tail.cached != nil {
		return tail.cached
	}
	if parent := tail.parent; parent != nil && parent.cached != nil && parent.slabGen == w.clipSlabGen && parent.slabEnd == len(w.clipSlab) && len(w.clipSlab) < cap(w.clipSlab) {
		w.clipSlab = append(w.clipSlab, tail.clip)
		end := len(w.clipSlab)
		start := end - tail.depth
		tail.cached = w.clipSlab[start:end:end]
		tail.slabGen = w.clipSlabGen
		tail.slabEnd = end
		return tail.cached
	}
	if cap(w.clipSlab)-len(w.clipSlab) < tail.depth {
		newCap := max(cap(w.clipSlab)*2, tail.depth*2, 64)
		w.clipSlab = make([]WalkClip, 0, newCap)
		w.clipSlabGen++
	}
	start := len(w.clipSlab)
	end := start + tail.depth
	w.clipSlab = w.clipSlab[:end]
	dst := w.clipSlab[start:end:end]
	for cur := tail; cur != nil; cur = cur.parent {
		if cur.cached != nil {
			copy(dst[:cur.depth], cur.cached)
			break
		}
		dst[cur.depth-1] = cur.clip
		cur.cached = dst[:cur.depth:cur.depth]
		cur.slabGen = w.clipSlabGen
		cur.slabEnd = start + cur.depth
	}
	return tail.cached
}

// materializeState 物化交付回调使用的只读WalkState，清除内部链表指针并截断裁切切片容量
// 入参: state 内部累计状态
// 返回: WalkState 可安全交付回调的只读状态视图
func (w *sceneWalker) materializeState(state WalkState) WalkState {
	if state.clipTail != nil {
		state.Clip = w.materializeClips(state.clipTail)
		state.clipTail = nil
	} else if len(state.Clip) > 0 && cap(state.Clip) > len(state.Clip) {
		state.Clip = state.Clip[:len(state.Clip):len(state.Clip)]
	}
	return state
}

// applyElementState 将当前元素的局部变换、裁切、不透明度、蒙版、语言和超链接合并到父状态
// 入参: parent 父级累计状态, props 当前元素局部属性
// 返回: WalkState 当前元素有效状态, error 数值范围或非法属性错误
func (w *sceneWalker) applyElementState(parent WalkState, props *ElementProperties) (WalkState, error) {
	if !finite1(props.Opacity) || props.Opacity < 0 || props.Opacity > 1 {
		return WalkState{}, fmt.Errorf("%w: element opacity", ErrInvalid)
	}
	state := parent
	state.Name = props.Name
	state.OpacityMask = props.OpacityMask
	state.Opacity = colorClamp(parent.Opacity * props.Opacity)
	if props.Language != nil {
		state.Language = *props.Language
	}
	if props.NavigateURI != nil {
		state.NavigateURI = *props.NavigateURI
	}
	if props.RenderTransform != nil {
		if !geometryFillMatrixFinite(*props.RenderTransform) {
			return WalkState{}, fmt.Errorf("%w: element transform", ErrInvalid)
		}
		state.Matrix = strokePathCompose(parent.Matrix, *props.RenderTransform)
		if !geometryFillMatrixFinite(state.Matrix) {
			return WalkState{}, fmt.Errorf("%w: element transform range", ErrLimit)
		}
	}
	if props.Clip != nil {
		tail := parent.clipTail
		if tail == nil && len(parent.Clip) > 0 {
			for _, existing := range parent.Clip {
				tail = w.pushClip(tail, existing)
			}
		}
		state.clipTail = w.pushClip(tail, WalkClip{Geometry: props.Clip, Matrix: state.Matrix, Aliased: state.EdgeMode == EdgeModeAliased})
		state.Clip = nil
	}
	return state, nil
}

// pageRootClipNode 在页面宽高为正时构造初始页面边界裁切链表节点
// 入参: page 已加载页面, rootTransform 遍历根变换
// 返回: *walkClipNode 页面根裁切节点
func (w *sceneWalker) pageRootClipNode(page *Page, rootTransform Matrix) *walkClipNode {
	if !finite2(page.Width, page.Height) || page.Width <= 0 || page.Height <= 0 {
		return nil
	}
	return w.pushClip(nil, WalkClip{Geometry: renderBoxGeometry(Rect{Width: page.Width, Height: page.Height}), Matrix: rootTransform})
}

// printPlacementClipNode 构造拼版放置生效的纸面留白裁切、放置介质裁切及逻辑页裁切链表
// 入参: sideClip 纸面可打印及留白裁切几何, placement 单个逻辑页放置, rootTransform 纸面根变换, effectiveMatrix 逻辑页累计变换
// 返回: *walkClipNode 按生效顺序链接的裁切尾节点
func (w *sceneWalker) printPlacementClipNode(sideClip *Geometry, placement PrintPlacement, rootTransform, effectiveMatrix Matrix) *walkClipNode {
	var tail *walkClipNode
	if sideClip != nil {
		tail = w.pushClip(tail, WalkClip{Geometry: sideClip, Matrix: rootTransform})
	}
	if placement.MediaClip != (Rect{}) {
		tail = w.pushClip(tail, WalkClip{Geometry: renderBoxGeometry(placement.MediaClip), Matrix: rootTransform})
	}
	return w.pushClip(tail, WalkClip{Geometry: renderBoxGeometry(placement.PageClip), Matrix: effectiveMatrix})
}

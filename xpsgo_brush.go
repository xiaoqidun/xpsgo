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
	"math"
	"math/big"
	"math/bits"
	"slices"
	"sort"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/xiaoqidun/jxrgo"
)

// BrushUnknown 等常量表示画刷种类枚举
const (
	// BrushUnknown 表示未知画刷种类
	BrushUnknown BrushKind = iota
	// BrushSolidColor 表示纯色画刷
	BrushSolidColor
	// BrushLinearGradient 表示线性渐变画刷
	BrushLinearGradient
	// BrushRadialGradient 表示径向渐变画刷
	BrushRadialGradient
	// BrushImage 表示图像画刷
	BrushImage
	// BrushVisual 表示视觉画刷
	BrushVisual
)

// ColorInterpolationSRGB 等常量表示渐变画刷的颜色插值空间枚举
const (
	// ColorInterpolationSRGB 表示在sRGB空间执行线性插值
	ColorInterpolationSRGB ColorInterpolationMode = iota
	// ColorInterpolationScRGB 表示在scRGB线性空间执行插值
	ColorInterpolationScRGB
)

// SpreadPad 等常量表示渐变画刷在范围外的扩展方式枚举
const (
	// SpreadPad 表示渐变范围外延伸边缘颜色
	SpreadPad SpreadMethod = iota
	// SpreadReflect 表示渐变范围外镜像反射重复
	SpreadReflect
	// SpreadRepeat 表示渐变范围外直接周期重复
	SpreadRepeat
)

// TileNone 等常量表示图像与视觉画刷的平铺方式枚举
const (
	// TileNone 表示不平铺画刷内容
	TileNone TileMode = iota
	// TileRepeat 表示按视口直接重复平铺
	TileRepeat
	// TileFlipX 表示沿水平方向交替翻转平铺
	TileFlipX
	// TileFlipY 表示沿垂直方向交替翻转平铺
	TileFlipY
	// TileFlipXY 表示同时沿水平与垂直方向交替翻转平铺
	TileFlipXY
)

// gradientStopBucketCount 等常量定义渐变色标索引分桶数与scRGB自适应重采样默认参数
const (
	gradientStopBucketCount         = 64
	defaultGradientResampleMaxError = 0.002
	defaultGradientResampleMaxStops = 64
)

// imageBrushFilterMaxWork 与同组常量限制图像画刷滤波采样工作量及颜色缓存上限
const (
	imageBrushFilterMaxWork  = 1 << 26
	imageBrushFilterMaxCache = 1 << 20
)

// visualBrushFilterSamples 与同组常量限制视觉画刷平均积分点数及条带均值缓存
const (
	visualBrushFilterSamples    = 64
	visualBrushFilterCache      = 8
	visualBrushFilterShards     = 16
	visualBrushFilterShardSlots = 4
)

// 预光栅化单瓦片只读查找表的最大尺寸与单元数上限
const (
	visualTileMaxDim   = 1024
	visualTileMaxCells = 1 << 18
)

// imageDirectNone 等常量标识图像采样器零开销整行双线性插值的直接源像素格式
const (
	imageDirectNone uint8 = iota
	imageDirectNRGBA
	imageDirectRGBA
	imageDirectGray
)

// brushAttrOpacity 等位掩码定义画刷节点零Map属性解析标记
const (
	brushAttrOpacity uint32 = 1 << iota
	brushAttrColor
	brushAttrTransform
	brushAttrColorInterpolationMode
	brushAttrSpreadMethod
	brushAttrMappingMode
	brushAttrStartPoint
	brushAttrEndPoint
	brushAttrCenter
	brushAttrGradientOrigin
	brushAttrRadiusX
	brushAttrRadiusY
	brushAttrViewbox
	brushAttrViewport
	brushAttrViewboxUnits
	brushAttrViewportUnits
	brushAttrTileMode
	brushAttrImageSource
	brushAttrVisual
	brushAttrKey
	brushAttrDefaultXMLNS
	brushAllowSolid          = brushAttrOpacity | brushAttrColor
	brushAllowLinearGradient = brushAttrOpacity | brushAttrTransform | brushAttrColorInterpolationMode | brushAttrSpreadMethod | brushAttrMappingMode | brushAttrStartPoint | brushAttrEndPoint
	brushAllowRadialGradient = brushAttrOpacity | brushAttrTransform | brushAttrColorInterpolationMode | brushAttrSpreadMethod | brushAttrMappingMode | brushAttrCenter | brushAttrGradientOrigin | brushAttrRadiusX | brushAttrRadiusY
	brushAllowImage          = brushAttrOpacity | brushAttrTransform | brushAttrViewbox | brushAttrViewport | brushAttrViewboxUnits | brushAttrViewportUnits | brushAttrTileMode | brushAttrImageSource
	brushAllowVisual         = brushAttrOpacity | brushAttrTransform | brushAttrViewbox | brushAttrViewport | brushAttrViewboxUnits | brushAttrViewportUnits | brushAttrTileMode | brushAttrVisual
)

// stopAttrColor 等位掩码定义GradientStop节点零Map属性解析标记
const (
	stopAttrColor uint32 = 1 << iota
	stopAttrOffset
	stopAttrDefaultXMLNS
)

// imageByteToUnit 缓存八位无符号字节到零至一浮点值的查找表
var imageByteToUnit = makeImageByteToUnit()

// BrushKind 表示固定布局画刷种类
type BrushKind uint8

// ColorInterpolationMode 表示渐变的颜色插值空间，不作用于alpha
type ColorInterpolationMode uint8

// SpreadMethod 表示初始渐变范围外的延展方式
type SpreadMethod uint8

// TileMode 表示图像及视觉画刷的平铺和交替翻转方式
type TileMode uint8

// GradientStop 保存声明顺序中的渐变停靠点，不排序或裁剪偏移
type GradientStop struct {
	Offset float64
	Color  Color
}

// Brush 保存画刷参数、未预乘颜色、静态资源键引用及图片或视觉内容引用
// Transform为nil时采用单位矩阵，坐标均使用绝对单位，ImageSource与ImageProfileURI相对于定义部件
// ResourceKey非空时在写侧编码为StaticResource引用，TransformResource与VisualReference分别表示变换与视觉静态资源键
type Brush struct {
	Kind                   BrushKind
	ColorInterpolationMode ColorInterpolationMode
	SpreadMethod           SpreadMethod
	TileMode               TileMode
	Part                   string
	ResourceKey            string
	Opacity                float64
	Transform              *Matrix
	TransformResource      string
	Color                  Color
	Stops                  []GradientStop
	StartPoint             Point
	EndPoint               Point
	Center                 Point
	GradientOrigin         Point
	RadiusX                float64
	RadiusY                float64
	Viewbox                Rect
	Viewport               Rect
	ImageSource            string
	ImageProfileURI        string
	Visual                 Element
	VisualReference        string
	visualElement          *xmlElement
}

// BrushTilePattern 保存图像或视觉平铺画刷的单瓦片尺寸、规范超级瓦片周期、象限局部矩阵及页面映射矩阵
type BrushTilePattern struct {
	TileWidth     float64
	TileHeight    float64
	StepX         float64
	StepY         float64
	TileMode      TileMode
	Cells         []Matrix
	PatternToPage Matrix
	ViewboxToTile Matrix
}

// ResolvedGradientStop 保存规范化排序与边界裁剪后的渐变停靠点偏移及解析颜色
type ResolvedGradientStop struct {
	Offset float64
	Color  ResolvedColor
}

// GradientResolveOptions 设置渐变规范化解算的颜色缓存、渲染意图、scRGB自适应细分及停靠点上限
type GradientResolveOptions struct {
	ColorResolver *ColorResolver
	Intent        RenderingIntent
	ResampleScRGB bool
	MaxColorError float64
	MaxStops      int
}

// ResolvedGradient 保存规范化渐变停靠点、变换后几何、径向椭圆分解、页面映射矩阵及后置打印色彩变换标记
type ResolvedGradient struct {
	Kind                   BrushKind
	SpreadMethod           SpreadMethod
	ColorInterpolationMode ColorInterpolationMode
	Opacity                float64
	Stops                  []ResolvedGradientStop
	StartPoint             Point
	EndPoint               Point
	Center                 Point
	Focus                  Point
	Radius                 float64
	RadiusX                float64
	RadiusY                float64
	Degenerate             bool
	ShadingToPage          Matrix
	FocusOutsideEllipse    bool
	Constant               bool
	ConstantColor          ResolvedColor
	Negative               bool
	PrintColor             PrintColorMode
	PostProcessColor       bool
}

// resolvedGradientEntry 保存规范化渐变处理过程中的偏移、插值空间分量及关联解析颜色
type resolvedGradientEntry struct {
	offset   float64
	values   [4]float64
	resolved ResolvedColor
}

// gradientSampleStop 保存已转换到插值空间的非预乘颜色及透明度
type gradientSampleStop struct {
	offset float64
	values [4]float64
}

// gradientSampler 保存独立且只读的渐变采样状态
type gradientSampler struct {
	kind       BrushKind
	space      ColorSpace
	spread     SpreadMethod
	opacity    float64
	inverse    Matrix
	stops      []gradientSampleStop
	start      Point
	end        Point
	origin     Point
	center     Point
	radius     Point
	constant   bool
	average    [4]float64
	singular   bool
	forward    Matrix
	linFast    bool
	linScale   float64
	linX       float64
	linY       float64
	linDenom   float64
	linStepOK  bool
	linTX      float64
	linTY      float64
	radFast    bool
	radDX      float64
	radDY      float64
	radA       float64
	radStepOK  bool
	radQXx     float64
	radQXy     float64
	radQX0     float64
	radQYx     float64
	radQYy     float64
	radQY0     float64
	unitStops  bool
	useBuckets bool
	bucketLo   [gradientStopBucketCount]uint16
	bucketHi   [gradientStopBucketCount]uint16
}

// imageSampleCache 保存单个工作Goroutine独占的像素中心颜色、JPEG XR滑动行缓存及并发批量工作预算
type imageSampleCache struct {
	sampler   *imageSampler
	point     Point
	color     renderColor
	valid     bool
	jxr       jxrRowCache
	workLocal uint64
	ctxTick   uint32
}

// imageSampler 保存图像画刷的设备逆变换、物理坐标、色彩编码及颜色采样状态
type imageSampler struct {
	image          *rasterImage
	ctx            context.Context
	inverse        Matrix
	viewbox        Rect
	viewport       Rect
	tile           TileMode
	opacity        float64
	space          renderColorSpace
	alphaOnly      bool
	filterX        bool
	filterY        bool
	filterMaxWork  uint64
	filterMaxCache int
	charge         func(uint64) error
	reserve        func(int) error
	release        func(int)
	reserved       int
	filter         *imageBrushFilter
	filterErr      error
	filterReady    atomic.Bool
	filterWork     atomic.Uint64
	lastPoint      Point
	lastColor      renderColor
	lastValid      bool
	jxr            jxrRowCache
	jxrMode        jxrSampleMode
	jxrKey         jxrLinearKey
	cicp           *imageCICPTransform
	toneMapPeak    float64
	hdrNominalPeak float64
	cachePool      sync.Pool
	convert        func([iccMaxChannels]float64, float64, bool) (renderColor, error)
	grayLUTOnce    sync.Once
	grayLUTReady   bool
	grayLUT        [256]renderColor
	bounds         image.Rectangle
	dx             int
	dy             int
	dxF            float64
	dyF            float64
	dpiScaleX      float64
	dpiScaleY      float64
	axisAligned    bool
	flipX          bool
	flipY          bool
	directKind     uint8
	nrgbaSrc       *image.NRGBA
	rgbaSrc        *image.RGBA
	graySrc        *image.Gray
	mu             sync.Mutex
}

// imageBrushFilter 保存已转入合成空间的常量或单轴均值，不持有源像素的可变副本
type imageBrushFilter struct {
	values []renderColor
	first  int
}

// imageBrushFilterAxis 保存源像素积分区间或零长度轴的像素中心插值范围
type imageBrushFilterAxis struct {
	first, last        int
	start, end, length float64
	average            bool
}

// visualSampler 保存使用位置独立的视觉场景和图块映射，不修改共享的源元素
type visualSampler struct {
	renderer  *sceneRenderer
	node      *sceneNode
	transform Matrix
	inverse   Matrix
	viewport  Rect
	tile      TileMode
	opacity   float64
}

// visualTileSampler 保存预光栅化单瓦片只读子像素缓冲，支持平铺VisualBrush零锁O(1)采样
type visualTileSampler struct {
	renderer *sceneRenderer
	inverse  Matrix
	viewport Rect
	tile     TileMode
	tileW    int
	tileH    int
	cells    []renderColor
	rowEmpty []bool
	reserved int
}

// visualBrushFilter 在独立参考坐标中平均细小图块，保留未缩小方向的覆盖及设备字体尺寸
type visualBrushFilter struct {
	renderer   *sceneRenderer
	node       *sceneNode
	inverse    Matrix
	viewport   Rect
	width      float64
	height     float64
	filterX    bool
	filterY    bool
	pointX     bool
	pointY     bool
	tile       TileMode
	opacity    float64
	constReady atomic.Bool
	constColor renderColor
	shards     [visualBrushFilterShards]visualBrushFilterShard
	reserved   atomic.Int64
	cleanOnce  sync.Once
	read       sceneSample
	constMu    sync.Mutex
}

// visualBrushFilterShard 保存单分片条带均值缓存及细粒度读写锁，消除多核视觉滤波单锁争用
type visualBrushFilterShard struct {
	mu    sync.RWMutex
	cache []visualBrushFilterValue
	next  int
}

// brushParsedAttrs 在栈上保存画刷元素经零Map位掩码解析出的属性文本与存在标记
type brushParsedAttrs struct {
	mask                   uint32
	opacity                string
	color                  string
	transform              string
	colorInterpolationMode string
	spreadMethod           string
	mappingMode            string
	startPoint             string
	endPoint               string
	center                 string
	gradientOrigin         string
	radiusX                string
	radiusY                string
	viewbox                string
	viewport               string
	viewboxUnits           string
	viewportUnits          string
	tileMode               string
	imageSource            string
	visual                 string
}

// visualBrushFilterValue 保存未平均轴的位置及条带颜色，每项按两个预乘像素计入存活预算
type visualBrushFilterValue struct {
	point  float64
	center float64
	color  renderColor
	valid  bool
}

// ResolveBrushTilePattern 计算图像或视觉平铺画刷的单瓦片尺寸、超级瓦片周期、象限局部矩阵及页面映射矩阵
// 入参: brush 图像或视觉画刷, stateMatrix 宿主元素累计页面变换矩阵
// 返回: *BrushTilePattern 规范平铺几何参数, error 画刷种类、矩形或矩阵错误
func ResolveBrushTilePattern(brush *Brush, stateMatrix Matrix) (*BrushTilePattern, error) {
	if brush == nil || brush.Kind != BrushImage && brush.Kind != BrushVisual || brush.TileMode > TileFlipXY {
		return nil, fmt.Errorf("%w: tile pattern requires image or visual brush", ErrInvalid)
	}
	if stateMatrix == (Matrix{}) {
		stateMatrix = IdentityMatrix()
	}
	if !geometryFillMatrixFinite(stateMatrix) {
		return nil, fmt.Errorf("%w: non-finite tile pattern state matrix", ErrInvalid)
	}
	if !(finite6(brush.Viewbox.X, brush.Viewbox.Y, brush.Viewbox.Width, brush.Viewbox.Height, brush.Viewbox.X+brush.Viewbox.Width, brush.Viewbox.Y+brush.Viewbox.Height) && finite6(brush.Viewport.X, brush.Viewport.Y, brush.Viewport.Width, brush.Viewport.Height, brush.Viewport.X+brush.Viewport.Width, brush.Viewport.Y+brush.Viewport.Height)) || brush.Viewbox.Width <= 0 || brush.Viewbox.Height <= 0 || brush.Viewport.Width <= 0 || brush.Viewport.Height <= 0 {
		return nil, fmt.Errorf("%w: invalid brush viewbox or viewport", ErrInvalid)
	}
	brushMatrix := stateMatrix
	if brush.Transform != nil {
		if !geometryFillMatrixFinite(*brush.Transform) {
			return nil, fmt.Errorf("%w: non-finite brush transform", ErrInvalid)
		}
		brushMatrix = strokePathCompose(brushMatrix, *brush.Transform)
		if !geometryFillMatrixFinite(brushMatrix) {
			return nil, fmt.Errorf("%w: brush pattern transform overflow", ErrLimit)
		}
	}
	patternToPage := strokePathCompose(brushMatrix, Matrix{A: 1, D: 1, E: brush.Viewport.X, F: brush.Viewport.Y})
	if !geometryFillMatrixFinite(patternToPage) {
		return nil, fmt.Errorf("%w: brush pattern origin overflow", ErrLimit)
	}
	sx := brush.Viewport.Width / brush.Viewbox.Width
	sy := brush.Viewport.Height / brush.Viewbox.Height
	viewboxToTile := Matrix{A: sx, D: sy, E: -brush.Viewbox.X * sx, F: -brush.Viewbox.Y * sy}
	if !geometryFillMatrixFinite(viewboxToTile) {
		return nil, fmt.Errorf("%w: brush viewbox mapping overflow", ErrLimit)
	}
	if _, err := geometryFillPoint(viewboxToTile, Point{X: brush.Viewbox.X + brush.Viewbox.Width, Y: brush.Viewbox.Y + brush.Viewbox.Height}); err != nil {
		return nil, fmt.Errorf("%w: brush viewbox mapping overflow", ErrLimit)
	}
	w, h := brush.Viewport.Width, brush.Viewport.Height
	stepX, stepY := w, h
	var cells []Matrix
	switch brush.TileMode {
	case TileNone, TileRepeat:
		cells = []Matrix{IdentityMatrix()}
	case TileFlipX:
		stepX = 2 * w
		cells = []Matrix{
			IdentityMatrix(),
			{A: -1, D: 1, E: 2 * w, F: 0},
		}
	case TileFlipY:
		stepY = 2 * h
		cells = []Matrix{
			IdentityMatrix(),
			{A: 1, D: -1, E: 0, F: 2 * h},
		}
	case TileFlipXY:
		stepX = 2 * w
		stepY = 2 * h
		cells = []Matrix{
			IdentityMatrix(),
			{A: -1, D: 1, E: 2 * w, F: 0},
			{A: 1, D: -1, E: 0, F: 2 * h},
			{A: -1, D: -1, E: 2 * w, F: 2 * h},
		}
	}
	if !finite2(stepX, stepY) {
		return nil, fmt.Errorf("%w: brush super tile period overflow", ErrLimit)
	}
	for _, corner := range [6]Point{{X: w, Y: 0}, {X: 0, Y: h}, {X: w, Y: h}, {X: stepX, Y: 0}, {X: 0, Y: stepY}, {X: stepX, Y: stepY}} {
		if _, err := geometryFillPoint(patternToPage, corner); err != nil {
			return nil, fmt.Errorf("%w: brush pattern tile corner overflow", ErrLimit)
		}
	}
	return &BrushTilePattern{
		TileWidth:     w,
		TileHeight:    h,
		StepX:         stepX,
		StepY:         stepY,
		TileMode:      brush.TileMode,
		Cells:         cells,
		PatternToPage: patternToPage,
		ViewboxToTile: viewboxToTile,
	}, nil
}

// ResolveGradientStops 按XPS标准规范化渐变停靠点、完成色彩解析、按需重采样scRGB线性渐变并输出径向椭圆分解几何
// 停靠点保留打印后处理前的源色彩并在结果中记录Negative与PrintColor后置标记，供SampleOffset或渲染后端在插值后应用负片与灰度黑白转换
// 入参: ctx 取消Context，nil采用Background, r 可选阅读器用于解析ContextColor, brush 线性或径向渐变画刷, basePart 相对资源解析基准部件, state 当前图形与打印色彩状态, options 可选解算参数
// 返回: *ResolvedGradient 规范化渐变模型, error 参数、色彩、几何、数值或取消错误
func ResolveGradientStops(ctx context.Context, r *Reader, brush *Brush, basePart string, state WalkState, options *GradientResolveOptions) (*ResolvedGradient, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if brush == nil || brush.Kind != BrushLinearGradient && brush.Kind != BrushRadialGradient {
		return nil, fmt.Errorf("%w: expected gradient brush", ErrInvalid)
	}
	if brush.ColorInterpolationMode > ColorInterpolationScRGB || brush.SpreadMethod > SpreadRepeat || !finite1(brush.Opacity) || brush.Opacity < 0 || brush.Opacity > 1 || len(brush.Stops) < 2 {
		return nil, fmt.Errorf("%w: invalid gradient attributes or stops", ErrInvalid)
	}
	if err := validatePrintColor(state.PrintColor); err != nil {
		return nil, err
	}
	var cfg GradientResolveOptions
	if options != nil {
		cfg = *options
	}
	if cfg.Intent > IntentAbsoluteColorimetric || !finite1(cfg.MaxColorError) || cfg.MaxColorError < 0 || cfg.MaxStops < 0 {
		return nil, fmt.Errorf("%w: invalid gradient resolve options", ErrInvalid)
	}
	stateMatrix := state.Matrix
	if stateMatrix == (Matrix{}) {
		stateMatrix = IdentityMatrix()
	}
	if !geometryFillMatrixFinite(stateMatrix) {
		return nil, fmt.Errorf("%w: non-finite gradient state matrix", ErrInvalid)
	}
	totalMatrix := stateMatrix
	if brush.Transform != nil {
		if !geometryFillMatrixFinite(*brush.Transform) {
			return nil, fmt.Errorf("%w: non-finite gradient brush transform", ErrInvalid)
		}
		totalMatrix = strokePathCompose(totalMatrix, *brush.Transform)
		if !geometryFillMatrixFinite(totalMatrix) {
			return nil, fmt.Errorf("%w: gradient transform composition overflow", ErrLimit)
		}
	}
	effectivePart := brush.Part
	if effectivePart == "" {
		effectivePart = basePart
	}
	if effectivePart == "" {
		effectivePart = state.PagePart
	}
	if effectivePart == "" {
		effectivePart = "/"
	}
	intent := cfg.Intent
	if intent == IntentDefault && state.PrintColorPlan != nil {
		intent = state.PrintColorPlan.Intent
	}
	colorOpts := ColorResolveOptions{
		Intent: intent,
	}
	isScRGB := brush.ColorInterpolationMode == ColorInterpolationScRGB
	entries := make([]resolvedGradientEntry, len(brush.Stops))
	for i, stop := range brush.Stops {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		if !finite1(stop.Offset) {
			return nil, fmt.Errorf("%w: non-finite gradient stop offset", ErrInvalid)
		}
		resolved, err := resolveGradientStopColor(ctx, r, cfg.ColorResolver, effectivePart, stop.Color, colorOpts)
		if err != nil {
			return nil, fmt.Errorf("gradient stop %d: %w", i, err)
		}
		entries[i] = resolvedGradientEntry{offset: stop.Offset, values: gradientValuesFromResolved(resolved, isScRGB), resolved: resolved}
	}
	entries = normalizeGradientStops(
		entries,
		func(entry resolvedGradientEntry) float64 { return entry.offset },
		func(entry resolvedGradientEntry, offset float64) resolvedGradientEntry {
			entry.offset = offset
			entry.resolved = cloneResolvedColor(entry.resolved)
			return entry
		},
		func(lo, hi resolvedGradientEntry, offset, t float64) resolvedGradientEntry {
			vals := gradientBlend(lo.values, hi.values, t)
			return resolvedGradientEntry{
				offset:   offset,
				values:   vals,
				resolved: blendResolvedGradientColor(lo.resolved, hi.resolved, vals, t, isScRGB),
			}
		},
	)
	if isScRGB && (cfg.ResampleScRGB || cfg.MaxColorError > 0) {
		maxErr := cfg.MaxColorError
		if maxErr == 0 {
			maxErr = defaultGradientResampleMaxError
		}
		maxStops := cfg.MaxStops
		if maxStops == 0 {
			maxStops = defaultGradientResampleMaxStops
		}
		var err error
		entries, err = resampleScRGBGradientEntries(ctx, entries, maxErr, maxStops)
		if err != nil {
			return nil, err
		}
	}
	stops := make([]ResolvedGradientStop, len(entries))
	for i, entry := range entries {
		stops[i] = ResolvedGradientStop{Offset: entry.offset, Color: entry.resolved}
	}
	postProcess := state.Negative || state.PrintColor.Mode == PrintColorGrayscale || state.PrintColor.Mode == PrintColorMonochrome
	result := &ResolvedGradient{
		Kind:                   brush.Kind,
		SpreadMethod:           brush.SpreadMethod,
		ColorInterpolationMode: brush.ColorInterpolationMode,
		Opacity:                brush.Opacity,
		Stops:                  stops,
		ShadingToPage:          totalMatrix,
		Negative:               state.Negative,
		PrintColor:             state.PrintColor.Mode,
		PostProcessColor:       postProcess,
	}
	if brush.Kind == BrushLinearGradient {
		if !finite4(brush.StartPoint.X, brush.StartPoint.Y, brush.EndPoint.X, brush.EndPoint.Y) {
			return nil, fmt.Errorf("%w: non-finite linear gradient points", ErrInvalid)
		}
		start, err := geometryFillPoint(totalMatrix, brush.StartPoint)
		if err != nil {
			return nil, err
		}
		end, err := geometryFillPoint(totalMatrix, brush.EndPoint)
		if err != nil {
			return nil, err
		}
		result.StartPoint, result.EndPoint = start, end
		result.ShadingToPage = IdentityMatrix()
		if start == end {
			sampleStops := make([]gradientSampleStop, len(entries))
			for i, entry := range entries {
				sampleStops[i] = gradientSampleStop{offset: entry.offset, values: entry.values}
			}
			result.Constant = true
			result.ConstantColor = resolvedColorFromGradientValues(gradientAverage(sampleStops), isScRGB)
		}
		return result, nil
	}
	if !finite6(brush.Center.X, brush.Center.Y, brush.GradientOrigin.X, brush.GradientOrigin.Y, brush.RadiusX, brush.RadiusY) || brush.RadiusX < 0 || brush.RadiusY < 0 {
		return nil, fmt.Errorf("%w: invalid radial gradient geometry", ErrInvalid)
	}
	if brush.RadiusX > 0 && brush.RadiusY > 0 {
		fx := (brush.GradientOrigin.X - brush.Center.X) / brush.RadiusX
		fy := (brush.GradientOrigin.Y - brush.Center.Y) / brush.RadiusY
		if !finite2(fx, fy) {
			return nil, fmt.Errorf("%w: radial gradient focus overflow", ErrLimit)
		}
		ellipseToBrush := Matrix{A: brush.RadiusX, D: brush.RadiusY, E: brush.Center.X, F: brush.Center.Y}
		shadingToPage := strokePathCompose(totalMatrix, ellipseToBrush)
		if !geometryFillMatrixFinite(shadingToPage) {
			return nil, fmt.Errorf("%w: radial gradient transform overflow", ErrLimit)
		}
		result.Center = Point{X: 0, Y: 0}
		result.Focus = Point{X: fx, Y: fy}
		result.Radius = 1
		result.RadiusX = 1
		result.RadiusY = 1
		result.ShadingToPage = shadingToPage
		result.FocusOutsideEllipse = fastHypot(fx, fy) > 1
		return result, nil
	}
	result.Center = brush.Center
	result.Focus = brush.GradientOrigin
	result.Radius = 0
	result.RadiusX = brush.RadiusX
	result.RadiusY = brush.RadiusY
	result.Degenerate = true
	if brush.RadiusX == 0 && brush.RadiusY == 0 {
		result.FocusOutsideEllipse = brush.GradientOrigin != brush.Center
	} else if brush.RadiusX == 0 {
		result.FocusOutsideEllipse = brush.GradientOrigin.X != brush.Center.X || math.Abs(brush.GradientOrigin.Y-brush.Center.Y) > brush.RadiusY
	} else {
		result.FocusOutsideEllipse = brush.GradientOrigin.Y != brush.Center.Y || math.Abs(brush.GradientOrigin.X-brush.Center.X) > brush.RadiusX
	}
	return result, nil
}

// parseBrushElement 解析画刷元素属性、变换与停靠点，不加载外部资源或展开视觉子树
// 入参: node 画刷节点, resolveMatrix 矩阵资源解析回调, resource 是否为资源字典直接成员
// 返回: *Brush 画刷参数, error 结构或属性错误
func parseBrushElement(node *xmlElement, resolveMatrix func(string) (Matrix, error), resource bool) (*Brush, error) {
	if node == nil || node.Name.Space != xpsNamespace && node.Name.Space != openXPSNamespace {
		return nil, fmt.Errorf("%w: invalid brush namespace", ErrInvalid)
	}
	ns, name := node.Name.Space, node.Name.Local
	b := &Brush{Opacity: 1}
	var allowedMask uint32
	switch name {
	case "SolidColorBrush":
		b.Kind = BrushSolidColor
		allowedMask = brushAllowSolid
	case "LinearGradientBrush":
		b.Kind = BrushLinearGradient
		allowedMask = brushAllowLinearGradient
	case "RadialGradientBrush":
		b.Kind = BrushRadialGradient
		allowedMask = brushAllowRadialGradient
	case "ImageBrush":
		b.Kind = BrushImage
		allowedMask = brushAllowImage
	case "VisualBrush":
		b.Kind = BrushVisual
		allowedMask = brushAllowVisual
	default:
		return nil, fmt.Errorf("%w: unknown brush %q", ErrInvalid, name)
	}
	if !xmlWhitespace(node.Text) {
		return nil, fmt.Errorf("%w: unexpected text in %s", ErrInvalid, name)
	}
	keyNS := ns + "/resourcedictionary-key"
	var a brushParsedAttrs
	for i, attr := range node.Attr {
		if attr.Name.Space == xmlnsNamespace {
			if geometryXMLHasDuplicateXMLNS(node.Attr, i, attr.Name) {
				return nil, fmt.Errorf("%w: duplicate attribute %s", ErrInvalid, attr.Name.Local)
			}
			continue
		}
		if attr.Name.Space == "" && attr.Name.Local == "xmlns" {
			if a.mask&brushAttrDefaultXMLNS != 0 {
				return nil, fmt.Errorf("%w: duplicate attribute xmlns", ErrInvalid)
			}
			a.mask |= brushAttrDefaultXMLNS
			continue
		}
		if resource && attr.Name.Space == keyNS && attr.Name.Local == "Key" {
			if a.mask&brushAttrKey != 0 {
				return nil, fmt.Errorf("%w: duplicate attribute Key", ErrInvalid)
			}
			if !fixedNamePattern(attr.Value) {
				return nil, fmt.Errorf("%w: invalid resource key %q", ErrInvalid, attr.Value)
			}
			a.mask |= brushAttrKey
			continue
		}
		if attr.Name.Space != "" {
			return nil, fmt.Errorf("%w: unexpected attribute {%s}%s on %s", ErrInvalid, attr.Name.Space, attr.Name.Local, name)
		}
		var bit uint32
		var dst *string
		switch attr.Name.Local {
		case "Opacity":
			bit, dst = brushAttrOpacity, &a.opacity
		case "Color":
			bit, dst = brushAttrColor, &a.color
		case "Transform":
			bit, dst = brushAttrTransform, &a.transform
		case "ColorInterpolationMode":
			bit, dst = brushAttrColorInterpolationMode, &a.colorInterpolationMode
		case "SpreadMethod":
			bit, dst = brushAttrSpreadMethod, &a.spreadMethod
		case "MappingMode":
			bit, dst = brushAttrMappingMode, &a.mappingMode
		case "StartPoint":
			bit, dst = brushAttrStartPoint, &a.startPoint
		case "EndPoint":
			bit, dst = brushAttrEndPoint, &a.endPoint
		case "Center":
			bit, dst = brushAttrCenter, &a.center
		case "GradientOrigin":
			bit, dst = brushAttrGradientOrigin, &a.gradientOrigin
		case "RadiusX":
			bit, dst = brushAttrRadiusX, &a.radiusX
		case "RadiusY":
			bit, dst = brushAttrRadiusY, &a.radiusY
		case "Viewbox":
			bit, dst = brushAttrViewbox, &a.viewbox
		case "Viewport":
			bit, dst = brushAttrViewport, &a.viewport
		case "ViewboxUnits":
			bit, dst = brushAttrViewboxUnits, &a.viewboxUnits
		case "ViewportUnits":
			bit, dst = brushAttrViewportUnits, &a.viewportUnits
		case "TileMode":
			bit, dst = brushAttrTileMode, &a.tileMode
		case "ImageSource":
			bit, dst = brushAttrImageSource, &a.imageSource
		case "Visual":
			bit, dst = brushAttrVisual, &a.visual
		default:
			return nil, fmt.Errorf("%w: unexpected attribute {}%s on %s", ErrInvalid, attr.Name.Local, name)
		}
		if bit&allowedMask == 0 {
			return nil, fmt.Errorf("%w: unexpected attribute {}%s on %s", ErrInvalid, attr.Name.Local, name)
		}
		if a.mask&bit != 0 {
			return nil, fmt.Errorf("%w: duplicate attribute %s", ErrInvalid, attr.Name.Local)
		}
		a.mask |= bit
		*dst = attr.Value
	}
	if resource && a.mask&brushAttrKey == 0 {
		return nil, fmt.Errorf("%w: dictionary geometry requires a resource key", ErrInvalid)
	}
	var err error
	if a.mask&brushAttrOpacity != 0 {
		b.Opacity, err = xmlNumber(a.opacity)
		if err != nil || !finite1(b.Opacity) || b.Opacity < 0 || b.Opacity > 1 {
			return nil, fmt.Errorf("%w: invalid brush Opacity %q", ErrInvalid, a.opacity)
		}
	}
	if b.Kind == BrushSolidColor {
		if len(node.Children) != 0 {
			return nil, fmt.Errorf("%w: SolidColorBrush cannot contain children", ErrInvalid)
		}
		if a.mask&brushAttrColor == 0 {
			return nil, fmt.Errorf("%w: missing Color", ErrInvalid)
		}
		b.Color, err = parseBrushColor(a.color, ns)
		if err != nil {
			return nil, err
		}
		return b, nil
	}
	transformAttribute := a.mask&brushAttrTransform != 0
	hasTransform := transformAttribute
	hasVisual := a.mask&brushAttrVisual != 0
	if hasVisual {
		key, reference, err := parseResourceReference(a.visual)
		if err != nil {
			return nil, err
		}
		if !reference {
			return nil, fmt.Errorf("%w: Visual requires a static resource reference", ErrInvalid)
		}
		b.VisualReference = key
	}
	hasStops := false
	for i, child := range node.Children {
		if child == nil || child.Name.Space != ns {
			return nil, fmt.Errorf("%w: invalid brush child namespace", ErrInvalid)
		}
		switch child.Name.Local {
		case name + ".Transform":
			if i != 0 || hasTransform {
				return nil, fmt.Errorf("%w: brush Transform must occur once before content", ErrInvalid)
			}
			m, err := brushTransformElement(child, ns)
			if err != nil {
				return nil, err
			}
			b.Transform = &m
			hasTransform = true
		case name + ".GradientStops":
			if b.Kind != BrushLinearGradient && b.Kind != BrushRadialGradient || hasStops {
				return nil, fmt.Errorf("%w: unexpected or duplicate GradientStops", ErrInvalid)
			}
			b.Stops, err = brushGradientStops(child, ns)
			if err != nil {
				return nil, err
			}
			hasStops = true
		case "VisualBrush.Visual":
			if b.Kind != BrushVisual || hasVisual {
				return nil, fmt.Errorf("%w: unexpected or duplicate brush Visual", ErrInvalid)
			}
			if err := geometryXMLNoAttributes(child, ns, "VisualBrush.Visual"); err != nil {
				return nil, err
			}
			if len(child.Children) != 1 || child.Children[0] == nil {
				return nil, fmt.Errorf("%w: VisualBrush.Visual requires one visual", ErrInvalid)
			}
			v := child.Children[0]
			if v.Name.Space != ns || v.Name.Local != "Canvas" && v.Name.Local != "Path" && v.Name.Local != "Glyphs" {
				return nil, fmt.Errorf("%w: invalid VisualBrush visual element", ErrInvalid)
			}
			b.visualElement = v
			hasVisual = true
		default:
			return nil, fmt.Errorf("%w: unexpected brush child %q", ErrInvalid, child.Name.Local)
		}
	}
	if transformAttribute {
		m, err := geometryXMLTransform(a.transform, resolveMatrix)
		if err != nil {
			return nil, err
		}
		b.Transform = &m
	}
	if b.Kind == BrushLinearGradient || b.Kind == BrushRadialGradient {
		if !hasStops {
			return nil, fmt.Errorf("%w: gradient brush requires GradientStops", ErrInvalid)
		}
		if err := brushGradientAttributes(b, &a); err != nil {
			return nil, err
		}
	} else {
		if err := brushTileAttributes(b, &a); err != nil {
			return nil, err
		}
		if b.Kind == BrushImage {
			if a.mask&brushAttrImageSource == 0 {
				return nil, fmt.Errorf("%w: missing ImageSource", ErrInvalid)
			}
			b.ImageSource, b.ImageProfileURI, err = parseBrushImageSource(a.imageSource)
			if err != nil {
				return nil, err
			}
		}
	}
	return b, nil
}

// brushTransformElement 解析画刷的内联MatrixTransform属性元素
// 入参: node Transform属性元素, ns 命名空间
// 返回: Matrix 局部变换, error 结构或矩阵错误
func brushTransformElement(node *xmlElement, ns string) (Matrix, error) {
	if err := geometryXMLNoAttributes(node, ns, node.Name.Local); err != nil {
		return Matrix{}, err
	}
	if len(node.Children) != 1 {
		return Matrix{}, fmt.Errorf("%w: brush Transform requires one MatrixTransform", ErrInvalid)
	}
	matrix := node.Children[0]
	text, err := geometryXMLMatrixAttr(matrix, ns, false)
	if err != nil {
		return Matrix{}, err
	}
	if len(matrix.Children) != 0 {
		return Matrix{}, fmt.Errorf("%w: MatrixTransform cannot contain children", ErrInvalid)
	}
	return ParseMatrix(text)
}

// brushGradientStops 解析至少两个停靠点，保留原始顺序、重复偏移及范围外偏移
// 入参: node 停靠点容器, ns 命名空间
// 返回: []GradientStop 停靠点, error 结构或颜色错误
func brushGradientStops(node *xmlElement, ns string) ([]GradientStop, error) {
	if err := geometryXMLNoAttributes(node, ns, node.Name.Local); err != nil {
		return nil, err
	}
	if len(node.Children) < 2 {
		return nil, fmt.Errorf("%w: gradient requires at least two stops", ErrInvalid)
	}
	stops := make([]GradientStop, 0, len(node.Children))
	for _, child := range node.Children {
		if child.Name != (xml.Name{Space: ns, Local: "GradientStop"}) {
			return nil, fmt.Errorf("%w: expected {%s}GradientStop", ErrInvalid, ns)
		}
		if !xmlWhitespace(child.Text) {
			return nil, fmt.Errorf("%w: unexpected text in GradientStop", ErrInvalid)
		}
		var mask uint32
		var colorText, offsetText string
		for i, attr := range child.Attr {
			if attr.Name.Space == xmlnsNamespace {
				if geometryXMLHasDuplicateXMLNS(child.Attr, i, attr.Name) {
					return nil, fmt.Errorf("%w: duplicate attribute %s", ErrInvalid, attr.Name.Local)
				}
				continue
			}
			if attr.Name.Space == "" && attr.Name.Local == "xmlns" {
				if mask&stopAttrDefaultXMLNS != 0 {
					return nil, fmt.Errorf("%w: duplicate attribute xmlns", ErrInvalid)
				}
				mask |= stopAttrDefaultXMLNS
				continue
			}
			if attr.Name.Space != "" {
				return nil, fmt.Errorf("%w: unexpected attribute {%s}%s on GradientStop", ErrInvalid, attr.Name.Space, attr.Name.Local)
			}
			switch attr.Name.Local {
			case "Color":
				if mask&stopAttrColor != 0 {
					return nil, fmt.Errorf("%w: duplicate attribute Color", ErrInvalid)
				}
				mask |= stopAttrColor
				colorText = attr.Value
			case "Offset":
				if mask&stopAttrOffset != 0 {
					return nil, fmt.Errorf("%w: duplicate attribute Offset", ErrInvalid)
				}
				mask |= stopAttrOffset
				offsetText = attr.Value
			default:
				return nil, fmt.Errorf("%w: unexpected attribute {}%s on GradientStop", ErrInvalid, attr.Name.Local)
			}
		}
		if len(child.Children) != 0 {
			return nil, fmt.Errorf("%w: GradientStop cannot contain children", ErrInvalid)
		}
		if mask&stopAttrColor == 0 {
			return nil, fmt.Errorf("%w: missing Color", ErrInvalid)
		}
		color, err := parseBrushColor(colorText, ns)
		if err != nil {
			return nil, err
		}
		if mask&stopAttrOffset == 0 {
			return nil, fmt.Errorf("%w: missing Offset", ErrInvalid)
		}
		offset, err := xmlNumber(offsetText)
		if err != nil || !finite1(offset) {
			return nil, fmt.Errorf("%w: invalid gradient Offset %q", ErrInvalid, offsetText)
		}
		stops = append(stops, GradientStop{Offset: offset, Color: color})
	}
	return stops, nil
}

// brushGradientAttributes 校验渐变画刷的必需坐标及可选模式
// 入参: b 待填充画刷, a 已校验的栈上属性结构
// 返回: error 属性错误
func brushGradientAttributes(b *Brush, a *brushParsedAttrs) error {
	if a.mask&brushAttrMappingMode == 0 || a.mappingMode != "Absolute" {
		return fmt.Errorf("%w: MappingMode must be explicitly Absolute", ErrInvalid)
	}
	if a.mask&brushAttrColorInterpolationMode != 0 {
		switch a.colorInterpolationMode {
		case "SRgbLinearInterpolation":
		case "ScRgbLinearInterpolation":
			b.ColorInterpolationMode = ColorInterpolationScRGB
		default:
			return fmt.Errorf("%w: invalid ColorInterpolationMode %q", ErrInvalid, a.colorInterpolationMode)
		}
	}
	if a.mask&brushAttrSpreadMethod != 0 {
		switch a.spreadMethod {
		case "Pad":
		case "Reflect":
			b.SpreadMethod = SpreadReflect
		case "Repeat":
			b.SpreadMethod = SpreadRepeat
		default:
			return fmt.Errorf("%w: invalid SpreadMethod %q", ErrInvalid, a.spreadMethod)
		}
	}
	if b.Kind == BrushRadialGradient {
		if a.mask&brushAttrRadiusX == 0 {
			return fmt.Errorf("%w: missing RadiusX", ErrInvalid)
		}
		var err error
		b.RadiusX, err = xmlNumber(a.radiusX)
		if err != nil || !finite1(b.RadiusX) || b.RadiusX < 0 {
			return fmt.Errorf("%w: invalid RadiusX %q", ErrInvalid, a.radiusX)
		}
		if a.mask&brushAttrRadiusY == 0 {
			return fmt.Errorf("%w: missing RadiusY", ErrInvalid)
		}
		b.RadiusY, err = xmlNumber(a.radiusY)
		if err != nil || !finite1(b.RadiusY) || b.RadiusY < 0 {
			return fmt.Errorf("%w: invalid RadiusY %q", ErrInvalid, a.radiusY)
		}
		if a.mask&brushAttrCenter == 0 {
			return fmt.Errorf("%w: missing Center", ErrInvalid)
		}
		pts, err := geometryXMLPoints(a.center, true, false)
		if err != nil {
			return err
		}
		b.Center = pts[0]
		if a.mask&brushAttrGradientOrigin == 0 {
			return fmt.Errorf("%w: missing GradientOrigin", ErrInvalid)
		}
		pts, err = geometryXMLPoints(a.gradientOrigin, true, false)
		if err != nil {
			return err
		}
		b.GradientOrigin = pts[0]
		return nil
	}
	if a.mask&brushAttrStartPoint == 0 {
		return fmt.Errorf("%w: missing StartPoint", ErrInvalid)
	}
	pts, err := geometryXMLPoints(a.startPoint, true, false)
	if err != nil {
		return err
	}
	b.StartPoint = pts[0]
	if a.mask&brushAttrEndPoint == 0 {
		return fmt.Errorf("%w: missing EndPoint", ErrInvalid)
	}
	pts, err = geometryXMLPoints(a.endPoint, true, false)
	if err != nil {
		return err
	}
	b.EndPoint = pts[0]
	return nil
}

// brushTileAttributes 校验图像和视觉画刷的矩形、单位与平铺模式
// 入参: b 待填充画刷, a 已校验的栈上属性结构
// 返回: error 属性错误
func brushTileAttributes(b *Brush, a *brushParsedAttrs) error {
	if a.mask&brushAttrViewboxUnits == 0 || a.viewboxUnits != "Absolute" || a.mask&brushAttrViewportUnits == 0 || a.viewportUnits != "Absolute" {
		return fmt.Errorf("%w: ViewboxUnits and ViewportUnits must be explicitly Absolute", ErrInvalid)
	}
	if a.mask&brushAttrViewbox == 0 {
		return fmt.Errorf("%w: missing Viewbox", ErrInvalid)
	}
	var err error
	b.Viewbox, err = brushViewbox(a.viewbox)
	if err != nil {
		return fmt.Errorf("Viewbox: %w", err)
	}
	if a.mask&brushAttrViewport == 0 {
		return fmt.Errorf("%w: missing Viewport", ErrInvalid)
	}
	b.Viewport, err = brushViewbox(a.viewport)
	if err != nil {
		return fmt.Errorf("Viewport: %w", err)
	}
	if a.mask&brushAttrTileMode != 0 {
		switch a.tileMode {
		case "None":
		case "Tile":
			b.TileMode = TileRepeat
		case "FlipX":
			b.TileMode = TileFlipX
		case "FlipY":
			b.TileMode = TileFlipY
		case "FlipXY":
			b.TileMode = TileFlipXY
		default:
			return fmt.Errorf("%w: invalid TileMode %q", ErrInvalid, a.tileMode)
		}
	}
	return nil
}

// brushViewbox 解析ST_ViewBox，允许零宽高但禁止尺寸的负号
// 入参: text 四个逗号分隔的实数
// 返回: Rect 矩形, error 词法错误
func brushViewbox(text string) (Rect, error) {
	p := geometryScanner{text: text}
	p.space()
	var v [4]float64
	for i := range v {
		if i != 0 {
			p.separator(',')
		}
		if i >= 2 && p.peek() == '-' {
			p.fail("ST_ViewBox dimensions cannot have a negative sign")
		}
		v[i] = p.number()
	}
	p.space()
	if p.pos != len(text) {
		p.fail("unexpected trailing Viewbox data")
	}
	if p.err != nil {
		return Rect{}, p.err
	}
	return Rect{X: v[0], Y: v[1], Width: v[2], Height: v[3]}, nil
}

// parseBrushImageSource 解析图片引用或ColorConvertedBitmap表达式，保留定义部件相对URI
// 入参: text ImageSource属性原文
// 返回: string 图片引用, string 可选ICC引用, error 引用词法错误
func parseBrushImageSource(text string) (string, string, error) {
	trimmed := strings.TrimLeft(text, " \t\r\n")
	if !strings.HasPrefix(trimmed, "{") {
		value := collapseXMLSpaces(text)
		if err := brushPartReference(value); err != nil {
			return "", "", err
		}
		return value, "", nil
	}
	const prefix = "{ColorConvertedBitmap"
	if !strings.HasPrefix(trimmed, prefix) || len(trimmed) == len(prefix) || !xmlSpace(trimmed[len(prefix)]) {
		return "", "", fmt.Errorf("%w: invalid ColorConvertedBitmap expression", ErrInvalid)
	}
	body, suffix, ok := strings.Cut(trimmed[len(prefix):], "}")
	if !ok || !xmlWhitespace(suffix) || body == "" || xmlSpace(body[len(body)-1]) {
		return "", "", fmt.Errorf("%w: invalid ColorConvertedBitmap terminator", ErrInvalid)
	}
	first, second, ok := splitTwoXMLTokens(body)
	if !ok {
		return "", "", fmt.Errorf("%w: ColorConvertedBitmap requires image and profile references", ErrInvalid)
	}
	if err := brushPartReference(first); err != nil {
		return "", "", err
	}
	if err := brushPartReference(second); err != nil {
		return "", "", err
	}
	return first, second, nil
}

// collapseXMLSpaces 按XML空白规则折叠连续空白为单个空格，无空白时零分配直接返回原文
// 入参: text 原始字符串
// 返回: string 折叠空白后的字符串
func collapseXMLSpaces(text string) string {
	hasSpace := false
	for i := range len(text) {
		if xmlSpace(text[i]) {
			hasSpace = true
			break
		}
	}
	if !hasSpace {
		return text
	}
	var b strings.Builder
	b.Grow(len(text))
	inSpace := true
	for i := range len(text) {
		c := text[i]
		if xmlSpace(c) {
			inSpace = true
			continue
		}
		if inSpace && b.Len() > 0 {
			b.WriteByte(' ')
		}
		inSpace = false
		b.WriteByte(c)
	}
	return b.String()
}

// splitTwoXMLTokens 零分配切分由XML空白分隔的恰好两个词元
// 入参: body 原始文本
// 返回: string 第一个词元, string 第二个词元, bool 是否恰好包含两个非空词元
func splitTwoXMLTokens(body string) (string, string, bool) {
	n := len(body)
	i := 0
	for i < n && xmlSpace(body[i]) {
		i++
	}
	if i == n {
		return "", "", false
	}
	s1 := i
	for i < n && !xmlSpace(body[i]) {
		i++
	}
	e1 := i
	for i < n && xmlSpace(body[i]) {
		i++
	}
	if i == n {
		return "", "", false
	}
	s2 := i
	for i < n && !xmlSpace(body[i]) {
		i++
	}
	e2 := i
	for i < n && xmlSpace(body[i]) {
		i++
	}
	if i != n {
		return "", "", false
	}
	return body[s1:e1], body[s2:e2], true
}

// brushTileFilter 识别设备空间内不足一个像素的图块轴，不受抗锯齿采样倍率影响
// 入参: viewport 初始图块, transform 画刷到设备的变换
// 返回: bool 是否平均横轴, bool 是否平均纵轴, error 数值范围错误
func brushTileFilter(viewport Rect, transform Matrix) (bool, bool, error) {
	x := fastHypot(transform.A, transform.B) * viewport.Width
	y := fastHypot(transform.C, transform.D) * viewport.Height
	if !finite2(x, y) || x < 0 || y < 0 {
		return false, false, fmt.Errorf("%w: brush tile device extent", ErrLimit)
	}
	return x < 1, y < 1, nil
}

// newGradientSampler 预处理渐变画刷并构造独立采样器，重合线性轴取归一化区间预乘均色
// 入参: brush 已解析的渐变画刷, transform 元素及祖先的有效设备变换
// 返回: *gradientSampler 独立采样器, error 输入、能力或数值范围错误
func newGradientSampler(brush *Brush, transform Matrix) (*gradientSampler, error) {
	if brush == nil || brush.Kind != BrushLinearGradient && brush.Kind != BrushRadialGradient {
		return nil, fmt.Errorf("%w: expected gradient brush", ErrInvalid)
	}
	if brush.ColorInterpolationMode > ColorInterpolationScRGB || brush.SpreadMethod > SpreadRepeat || !finite1(brush.Opacity) || brush.Opacity < 0 || brush.Opacity > 1 || len(brush.Stops) < 2 {
		return nil, fmt.Errorf("%w: invalid gradient attributes or stops", ErrInvalid)
	}
	if !geometryFillMatrixFinite(transform) {
		return nil, fmt.Errorf("%w: non-finite gradient device transform", ErrInvalid)
	}
	if brush.Transform != nil {
		m := *brush.Transform
		if !geometryFillMatrixFinite(m) {
			return nil, fmt.Errorf("%w: non-finite gradient brush transform", ErrInvalid)
		}
		transform = transform.Mul(m)
		if !geometryFillMatrixFinite(transform) {
			return nil, fmt.Errorf("%w: gradient transform composition overflow", ErrLimit)
		}
	}
	s := &gradientSampler{kind: brush.Kind, space: ColorSRGB, spread: brush.SpreadMethod, opacity: brush.Opacity, inverse: IdentityMatrix(), start: brush.StartPoint, end: brush.EndPoint, origin: brush.GradientOrigin, center: brush.Center, radius: Point{brush.RadiusX, brush.RadiusY}}
	if brush.ColorInterpolationMode == ColorInterpolationScRGB {
		s.space = ColorScRGB
	}
	if s.kind == BrushLinearGradient {
		if !finite4(s.start.X, s.start.Y, s.end.X, s.end.Y) {
			return nil, fmt.Errorf("%w: non-finite linear gradient", ErrInvalid)
		}
		inverse, err := transform.Inverse()
		if err != nil {
			s.singular = true
			s.start, s.end = transform.Transform(s.start), transform.Transform(s.end)
			if !finite4(s.start.X, s.start.Y, s.end.X, s.end.Y) {
				return nil, fmt.Errorf("%w: transformed gradient endpoint overflow", ErrLimit)
			}
		} else {
			s.inverse = inverse
		}
		if s.start == s.end {
			s.constant = true
		} else {
			dx, dy := s.end.X-s.start.X, s.end.Y-s.start.Y
			scale := max(math.Abs(dx), math.Abs(dy))
			if scale > 0 && finite3(dx, dy, scale) {
				x, y := dx/scale, dy/scale
				denom := x*x + y*y
				if denom > 0 && finite3(x, y, denom) {
					s.linFast, s.linScale, s.linX, s.linY, s.linDenom = true, scale, x, y, denom
					if sd := scale * denom; !math.IsInf(sd, 0) && !math.IsNaN(sd) && sd != 0 {
						kx := x / sd
						ky := y / sd
						inv := s.inverse
						if s.singular {
							inv = IdentityMatrix()
						}
						tx := inv.A*kx + inv.B*ky
						ty := inv.C*kx + inv.D*ky
						if finite4(kx, ky, tx, ty) {
							s.linStepOK, s.linTX, s.linTY = true, tx, ty
						}
					}
				}
			}
		}
	} else if !finite6(s.origin.X, s.origin.Y, s.center.X, s.center.Y, s.radius.X, s.radius.Y) || s.radius.X < 0 || s.radius.Y < 0 {
		return nil, fmt.Errorf("%w: invalid radial gradient", ErrInvalid)
	}
	if s.kind == BrushRadialGradient {
		inverse, err := transform.Inverse()
		if errors.Is(err, ErrInvalid) {
			s.singular, s.forward = true, transform
		} else if err != nil {
			return nil, err
		} else {
			s.inverse = inverse
		}
		if !s.singular && s.radius.X != 0 && s.radius.Y != 0 {
			dx, dy := (s.center.X-s.origin.X)/s.radius.X, (s.center.Y-s.origin.Y)/s.radius.Y
			a := dx*dx + dy*dy - 1
			if finite3(dx, dy, a) && math.Abs(a) >= 1e-12 {
				s.radFast, s.radDX, s.radDY, s.radA = true, dx, dy, a
				inv := s.inverse
				qxx, qxy, qx0 := inv.A/s.radius.X, inv.C/s.radius.X, (inv.E-s.origin.X)/s.radius.X
				qyx, qyy, qy0 := inv.B/s.radius.Y, inv.D/s.radius.Y, (inv.F-s.origin.Y)/s.radius.Y
				if finite6(qxx, qxy, qx0, qyx, qyy, qy0) {
					s.radStepOK = true
					s.radQXx, s.radQXy, s.radQX0 = qxx, qxy, qx0
					s.radQYx, s.radQYy, s.radQY0 = qyx, qyy, qy0
				}
			}
		}
	}
	s.stops = make([]gradientSampleStop, len(brush.Stops))
	for i, stop := range brush.Stops {
		if !finite1(stop.Offset) {
			return nil, fmt.Errorf("%w: non-finite gradient stop", ErrInvalid)
		}
		values, err := gradientColorValues(stop.Color, s.space)
		if err != nil {
			return nil, fmt.Errorf("gradient stop %d: %w", i, err)
		}
		s.stops[i] = gradientSampleStop{stop.Offset, values}
	}
	s.stops = normalizeGradientStops(
		s.stops,
		func(stop gradientSampleStop) float64 { return stop.offset },
		func(stop gradientSampleStop, offset float64) gradientSampleStop {
			stop.offset = offset
			return stop
		},
		func(lo, hi gradientSampleStop, offset, t float64) gradientSampleStop {
			return gradientSampleStop{offset: offset, values: gradientBlend(lo.values, hi.values, t)}
		},
	)
	if len(s.stops) == 2 && s.stops[0].offset == 0 && s.stops[1].offset == 1 {
		s.unitStops = true
	} else if len(s.stops) > 4 && len(s.stops) < 65535 {
		s.buildStopBuckets()
	}
	if s.constant {
		s.average = gradientAverage(s.stops)
	}
	return s, nil
}

// gradientAverage 精确积分单位区间内的预乘渐变颜色，再还原非预乘分量，避免透明停靠点染色和中间溢出
// 入参: stops 已排序、补齐零与一端点的停靠点
// 返回: [4]float64 单位区间均色及平均透明度
func gradientAverage(stops []gradientSampleStop) [4]float64 {
	var sums [4]big.Rat
	for i := 1; i < len(stops); i++ {
		lo, hi := stops[i-1], stops[i]
		if lo.offset < 0 || hi.offset > 1 || lo.offset == hi.offset {
			continue
		}
		width := gradientDifference(hi.offset, lo.offset)
		a, b := new(big.Rat).SetFloat64(lo.values[3]), new(big.Rat).SetFloat64(hi.values[3])
		alpha := new(big.Rat).Mul(width, new(big.Rat).Add(a, b))
		sums[3].Add(&sums[3], alpha.Quo(alpha, big.NewRat(2, 1)))
		left := new(big.Rat).Add(new(big.Rat).Mul(a, big.NewRat(2, 1)), b)
		right := new(big.Rat).Add(a, new(big.Rat).Mul(b, big.NewRat(2, 1)))
		weight := new(big.Rat).Quo(width, big.NewRat(6, 1))
		for channel := range 3 {
			l := new(big.Rat).Mul(new(big.Rat).SetFloat64(lo.values[channel]), left)
			r := new(big.Rat).Mul(new(big.Rat).SetFloat64(hi.values[channel]), right)
			sums[channel].Add(&sums[channel], l.Mul(l.Add(l, r), weight))
		}
	}
	var values [4]float64
	if sums[3].Sign() == 0 {
		return values
	}
	values[3], _ = sums[3].Float64()
	for channel := range 3 {
		values[channel], _ = new(big.Rat).Quo(&sums[channel], &sums[3]).Float64()
	}
	return values
}

// gradientColorValues 转换非预乘RGB分量，向sRGB转换时裁剪色域，scRGB保留扩展分量
// 入参: color 源颜色, space 插值空间
// 返回: [4]float64 RGB及alpha, error 颜色数据或未实现ICC转换错误
func gradientColorValues(color Color, space ColorSpace) ([4]float64, error) {
	if !finite1(color.Alpha) || color.Alpha < 0 || color.Alpha > 1 {
		return [4]float64{}, fmt.Errorf("%w: invalid gradient alpha", ErrInvalid)
	}
	alpha := color.Alpha
	color.Alpha = 1
	target := renderSRGB
	if space == ColorScRGB {
		target = renderScRGB
	}
	converted, err := renderColorFromColor(color, target)
	if err != nil {
		return [4]float64{}, err
	}
	return [4]float64{converted.r, converted.g, converted.b, alpha}, nil
}

// normalizeGradientStops 对渐变停靠点执行稳定排序、重合偏移折叠及零与一端点裁剪补齐
// 入参: stops 源停靠点切片, getOffset 读取停靠点偏移, withOffset 克隆停靠点并替换偏移, interpolate 线性插值构造边界停靠点
// 返回: []T 规范化至单位区间的停靠点切片
func normalizeGradientStops[T any](stops []T, getOffset func(T) float64, withOffset func(T, float64) T, interpolate func(T, T, float64, float64) T) []T {
	sort.SliceStable(stops, func(i, j int) bool { return getOffset(stops[i]) < getOffset(stops[j]) })
	folded := stops[:0]
	for i := 0; i < len(stops); {
		j := i + 1
		for j < len(stops) && getOffset(stops[j]) == getOffset(stops[i]) {
			j++
		}
		folded = append(folded, stops[i])
		if j-i > 1 {
			folded = append(folded, stops[j-1])
		}
		i = j
	}
	folded = clipGradientStopBoundary(folded, 0, getOffset, withOffset, interpolate)
	return clipGradientStopBoundary(folded, 1, getOffset, withOffset, interpolate)
}

// clipGradientStopBoundary 补齐或保留指定渐变端点并裁剪该侧单位区间外的停靠点
// 入参: stops 已排序并折叠重合点的停靠点序列, offset 端点偏移零或一, getOffset 读取停靠点偏移, withOffset 克隆停靠点并替换偏移, interpolate 区间线性插值回调
// 返回: []T 裁剪并补齐端点后的停靠点序列
func clipGradientStopBoundary[T any](stops []T, offset float64, getOffset func(T) float64, withOffset func(T, float64) T, interpolate func(T, T, float64, float64) T) []T {
	i := sort.Search(len(stops), func(i int) bool { return getOffset(stops[i]) >= offset })
	if i < len(stops) && getOffset(stops[i]) == offset {
		if offset == 0 {
			return stops[i:]
		}
		j := i
		for j+1 < len(stops) && getOffset(stops[j+1]) == offset {
			j++
		}
		return stops[:j+1]
	}
	var edge T
	switch {
	case i == 0:
		edge = withOffset(stops[0], offset)
	case i == len(stops):
		edge = withOffset(stops[i-1], offset)
	default:
		lo, hi := stops[i-1], stops[i]
		edge = interpolate(lo, hi, offset, gradientFraction(offset, getOffset(lo), getOffset(hi)))
	}
	if offset == 0 {
		out := make([]T, 0, len(stops)-i+1)
		out = append(out, edge)
		return append(out, stops[i:]...)
	}
	out := make([]T, 0, i+1)
	out = append(out, stops[:i]...)
	return append(out, edge)
}

// gradientFraction 计算有序区间内的比例，避免相反符号端点相减溢出
// 入参: value 区间内数值, lo 左端点, hi 右端点
// 返回: float64 单位区间比例
func gradientFraction(value, lo, hi float64) float64 {
	span := hi - lo
	if math.IsInf(span, 0) {
		return (value/2 - lo/2) / (hi/2 - lo/2)
	}
	return (value - lo) / span
}

// gradientLerp 对单分量执行溢出安全的线性插值
// 入参: lo 左端值, hi 右端值, t 单位区间比例
// 返回: float64 插值结果
func gradientLerp(lo, hi, t float64) float64 {
	if t <= 0 {
		return lo
	}
	if t >= 1 {
		return hi
	}
	if math.Signbit(lo) != math.Signbit(hi) {
		return (1-t)*lo + t*hi
	}
	return lo + t*(hi-lo)
}

// gradientBlend 分别线性插值非预乘颜色和alpha，避免有限扩展分量相减溢出
// 入参: lo 左端颜色, hi 右端颜色, t 单位区间比例
// 返回: [4]float64 插值颜色及alpha
func gradientBlend(lo, hi [4]float64, t float64) [4]float64 {
	if t <= 0 {
		return lo
	}
	if t >= 1 {
		return hi
	}
	var result [4]float64
	for i := range result {
		result[i] = gradientLerp(lo[i], hi[i], t)
	}
	return result
}

// gradientLinearParameter 计算采样点在设备渐变轴上的正交投影，极端量级使用精确有理数
// 入参: p 设备采样点, start 设备轴起点, end 设备轴终点
// 返回: float64 渐变参数, error 参数超出有限范围错误
func gradientLinearParameter(p, start, end Point) (float64, error) {
	dx, dy, qx, qy := end.X-start.X, end.Y-start.Y, p.X-start.X, p.Y-start.Y
	scale := max(math.Abs(dx), math.Abs(dy))
	if scale > 0 && finite4(dx, dy, qx, qy) && finite1(scale) {
		x, y := dx/scale, dy/scale
		t := (qx/scale*x + qy/scale*y) / (x*x + y*y)
		if finite1(t) {
			return t, nil
		}
	}
	x, y := gradientDifference(end.X, start.X), gradientDifference(end.Y, start.Y)
	qxExact, qyExact := gradientDifference(p.X, start.X), gradientDifference(p.Y, start.Y)
	n := new(big.Rat).Add(new(big.Rat).Mul(qxExact, x), new(big.Rat).Mul(qyExact, y))
	d := new(big.Rat).Add(new(big.Rat).Mul(x, x), new(big.Rat).Mul(y, y))
	t, _ := new(big.Rat).Quo(n, d).Float64()
	if !finite1(t) {
		return 0, fmt.Errorf("%w: linear gradient parameter overflow", ErrLimit)
	}
	return t, nil
}

// gradientDifference 对有限浮点输入精确相减，避免中间溢出
// 入参: a 被减数, b 减数
// 返回: *big.Rat 精确差值
func gradientDifference(a, b float64) *big.Rat {
	return new(big.Rat).Sub(new(big.Rat).SetFloat64(a), new(big.Rat).SetFloat64(b))
}

// gradientRadialRoot 求解包含条件a*t²-2*b*t+c不大于零的最小非负根
// 入参: a 二次系数, b 一次系数的负二分之一, c 非负常数项
// 返回: float64 最小参数, bool 是否存在包含区间, error 参数超出有限范围错误
func gradientRadialRoot(a, b, c *big.Rat) (float64, bool, error) {
	if c.Sign() == 0 {
		return 0, true, nil
	}
	if a.Sign() >= 0 && b.Sign() <= 0 {
		return 0, false, nil
	}
	disc := new(big.Rat).Sub(new(big.Rat).Mul(b, b), new(big.Rat).Mul(a, c))
	if disc.Sign() < 0 {
		return 0, false, nil
	}
	bf := new(big.Float).SetPrec(256).SetRat(b)
	root := new(big.Float).SetPrec(256).Sqrt(new(big.Float).SetPrec(256).SetRat(disc))
	var value *big.Float
	if b.Sign() < 0 {
		n := new(big.Float).SetPrec(256).Sub(root, bf)
		value = n.Quo(n, new(big.Float).SetPrec(256).SetRat(new(big.Rat).Neg(a)))
	} else {
		n := new(big.Float).SetPrec(256).SetRat(c)
		value = n.Quo(n, new(big.Float).SetPrec(256).Add(bf, root))
	}
	t, _ := value.Float64()
	return gradientRadialResult(t)
}

// gradientRadialResult 检查有限非负椭圆参数
// 入参: t 待检查参数
// 返回: float64 参数, bool 是否有效, error 数值范围错误
func gradientRadialResult(t float64) (float64, bool, error) {
	if !finite1(t) || t < 0 {
		return 0, false, fmt.Errorf("%w: radial gradient parameter overflow", ErrLimit)
	}
	return t, true, nil
}

// resolveGradientStopColor 解析单个渐变停靠点颜色，优先使用ColorResolver缓存，无阅读器时纯内存解析sRGB与scRGB
// 入参: ctx 取消Context, r 可选阅读器, resolver 可选颜色解析器, basePart 基准部件URI, value 源颜色, opts 色彩解析参数
// 返回: ResolvedColor 解析后颜色, error 参数、配置、能力或取消错误
func resolveGradientStopColor(ctx context.Context, r *Reader, resolver *ColorResolver, basePart string, value Color, opts ColorResolveOptions) (ResolvedColor, error) {
	if resolver != nil {
		return resolver.ResolveColor(ctx, basePart, value, &opts)
	}
	if r != nil {
		return r.ResolveColor(ctx, basePart, value, &opts)
	}
	return resolveLocalColor(value, opts)
}

// gradientValuesFromResolved 将已解析颜色转换为渐变插值空间内的非预乘四分量
// 入参: col 已解析颜色, isScRGB 是否处于线性scRGB插值空间
// 返回: [4]float64 插值空间RGB与alpha分量
func gradientValuesFromResolved(col ResolvedColor, isScRGB bool) [4]float64 {
	if isScRGB {
		return [4]float64{col.Linear[0], col.Linear[1], col.Linear[2], col.Alpha}
	}
	return [4]float64{
		renderLinearToSRGB(colorClamp(col.Linear[0])),
		renderLinearToSRGB(colorClamp(col.Linear[1])),
		renderLinearToSRGB(colorClamp(col.Linear[2])),
		col.Alpha,
	}
}

// cloneResolvedColor 深拷贝已解析颜色中的切片元数据，避免停靠点之间共享可变底层数组
// 入参: col 源解析颜色
// 返回: ResolvedColor 独立副本
func cloneResolvedColor(col ResolvedColor) ResolvedColor {
	col.Components = slices.Clone(col.Components)
	col.DeviceComponents = slices.Clone(col.DeviceComponents)
	if len(col.SpotColors) > 0 {
		spots := make([]ResolvedSpotColor, len(col.SpotColors))
		for i, spot := range col.SpotColors {
			spot.FullDevice = slices.Clone(spot.FullDevice)
			spot.Device = slices.Clone(spot.Device)
			spots[i] = spot
		}
		col.SpotColors = spots
	}
	return col
}

// blendResolvedGradientColor 在构造插值渐变停靠点时同步保留同色域ICC配置、设备分量与CMYK元数据
// 入参: lo 左端解析颜色, hi 右端解析颜色, values 插值空间已混合的四分量, t 单位区间比例, isScRGB 是否处于线性scRGB空间
// 返回: ResolvedColor 保留兼容色彩空间元数据的插值结果
func blendResolvedGradientColor(lo, hi ResolvedColor, values [4]float64, t float64, isScRGB bool) ResolvedColor {
	col := resolvedColorFromGradientValues(values, isScRGB)
	sameContext := lo.Space == ColorContext && hi.Space == ColorContext &&
		lo.ProfilePart != "" && lo.ProfilePart == hi.ProfilePart &&
		lo.ProfileSpace == hi.ProfileSpace &&
		len(lo.Components) > 0 && len(lo.Components) == len(hi.Components) &&
		lo.SpotName == "" && hi.SpotName == "" && len(lo.SpotColors) == 0 && len(hi.SpotColors) == 0
	if sameContext {
		col.Space = ColorContext
		col.ColorSpace = lo.ColorSpace
		col.ProfilePart = lo.ProfilePart
		col.ProfileSpace = lo.ProfileSpace
		comps := make([]float64, len(lo.Components))
		for i := range comps {
			comps[i] = colorClamp(gradientLerp(lo.Components[i], hi.Components[i], t))
		}
		col.Components = comps
		if len(lo.DeviceComponents) == len(lo.Components) && len(hi.DeviceComponents) == len(hi.Components) {
			dev := make([]float64, len(lo.DeviceComponents))
			for i := range dev {
				dev[i] = colorClamp(gradientLerp(lo.DeviceComponents[i], hi.DeviceComponents[i], t))
			}
			col.DeviceComponents = dev
		}
	}
	if lo.HasCMYK && hi.HasCMYK && lo.ProfilePart == hi.ProfilePart {
		col.HasCMYK = true
		for i := range 4 {
			col.CMYK[i] = colorClamp(gradientLerp(lo.CMYK[i], hi.CMYK[i], t))
		}
	}
	return col
}

// resampleScRGBGradientEntries 在scRGB线性光区间按最大sRGB偏差贪心插入中点，使分段sRGB线性插值逼近真实线性渐变
// 入参: ctx 取消Context, entries 单位区间已规范化停靠点, maxErr 允许的最大归一化sRGB偏差, maxStops 总停靠点数量上限
// 返回: []resolvedGradientEntry 细分后的停靠点切片, error 取消错误
func resampleScRGBGradientEntries(ctx context.Context, entries []resolvedGradientEntry, maxErr float64, maxStops int) ([]resolvedGradientEntry, error) {
	if len(entries) < 2 || len(entries) >= maxStops {
		return entries, nil
	}
	out := slices.Clone(entries)
	for len(out) < maxStops {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		bestIdx := -1
		bestErr := maxErr
		var bestMid [4]float64
		for i := 0; i < len(out)-1; i++ {
			lo, hi := out[i], out[i+1]
			if hi.offset-lo.offset <= 1e-6 {
				continue
			}
			midVals := gradientBlend(lo.values, hi.values, 0.5)
			diff := 0.0
			for c := range 3 {
				sLo := renderLinearToSRGB(colorClamp(lo.values[c]))
				sHi := renderLinearToSRGB(colorClamp(hi.values[c]))
				sMidTrue := renderLinearToSRGB(colorClamp(midVals[c]))
				sMidApprox := 0.5 * (sLo + sHi)
				if d := math.Abs(sMidTrue - sMidApprox); d > diff {
					diff = d
				}
			}
			if diff > bestErr {
				bestErr = diff
				bestIdx = i
				bestMid = midVals
			}
		}
		if bestIdx < 0 {
			break
		}
		midOffset := 0.5 * (out[bestIdx].offset + out[bestIdx+1].offset)
		inserted := resolvedGradientEntry{
			offset:   midOffset,
			values:   bestMid,
			resolved: blendResolvedGradientColor(out[bestIdx].resolved, out[bestIdx+1].resolved, bestMid, 0.5, true),
		}
		out = slices.Insert(out, bestIdx+1, inserted)
	}
	return out, nil
}

// resolvedColorFromGradientValues 将插值空间内的非预乘RGB与透明度构造为完整的ResolvedColor
// 入参: values 非预乘RGB与alpha分量, isScRGB 分量是否处于线性scRGB空间
// 返回: ResolvedColor 规范化解析颜色
func resolvedColorFromGradientValues(values [4]float64, isScRGB bool) ResolvedColor {
	alpha := colorClamp(values[3])
	var linear, srgb [3]float64
	space := ColorSRGB
	colorSpace := "sRGB"
	if isScRGB {
		space = ColorScRGB
		colorSpace = "scRGB"
		linear = [3]float64{values[0], values[1], values[2]}
		for i := range 3 {
			srgb[i] = renderLinearToSRGB(colorClamp(linear[i]))
		}
	} else {
		for i := range 3 {
			srgb[i] = colorClamp(values[i])
			linear[i] = renderSRGBToLinear(srgb[i])
		}
	}
	luminance := colorClamp(0.2126*linear[0] + 0.7152*linear[1] + 0.0722*linear[2])
	return ResolvedColor{
		Space:      space,
		ColorSpace: colorSpace,
		Components: []float64{values[0], values[1], values[2]},
		Alpha:      alpha,
		Linear:     linear,
		Gray:       renderLinearToSRGB(luminance),
		SRGB: color.NRGBA{
			R: colorQuantize8(srgb[0]),
			G: colorQuantize8(srgb[1]),
			B: colorQuantize8(srgb[2]),
			A: colorQuantize8(alpha),
		},
		SRGB16: color.NRGBA64{
			R: colorQuantize16(srgb[0]),
			G: colorQuantize16(srgb[1]),
			B: colorQuantize16(srgb[2]),
			A: colorQuantize16(alpha),
		},
	}
}

// makeImageByteToUnit 预计算八位无符号通道经十六位扩展后的归一化浮点查找表
// 返回: [256]float64 逐比特等价于uint16(v)*257/65535的查找表
func makeImageByteToUnit() [256]float64 {
	var table [256]float64
	for i := range table {
		table[i] = float64(uint16(i)*257) / 65535
	}
	return table
}

// deriveImageFilterLimits 依据场景绘制配置派生图像画刷均值滤波的工作量与缓存槽位上限，零值回退至默认保底值
// 入参: options 场景绘制资源配置
// 返回: uint64 滤波最大工作量, int 滤波最大缓存槽位数
func deriveImageFilterLimits(options sceneRenderOptions) (uint64, int) {
	maxWork := uint64(imageBrushFilterMaxWork)
	if options.work > 0 {
		maxWork = options.work
	}
	maxCache := imageBrushFilterMaxCache
	if options.pixels > 0 {
		maxCache = options.pixels
	}
	return maxWork, maxCache
}

// newImageSampler 按渲染意图与HDR峰值亮度构建图像画刷采样器，统一处理JXR三模式、PNG CICP、gAMA/cHRM与色调映射
// 入参: brush 图像画刷, source 图像资源, transform 所属元素的设备变换, space 合成空间, alphaOnly 是否仅读取透明度, jxrIntent 显式源渲染意图, hdrPeakNits 可选HDR参考峰值亮度
// 返回: *imageSampler 本次绘制独占的采样器, error 属性、能力或数值错误
func newImageSampler(brush *Brush, source *rasterImage, transform Matrix, space renderColorSpace, alphaOnly bool, jxrIntent RenderingIntent, hdrPeakNits float64) (*imageSampler, error) {
	if brush == nil || brush.Kind != BrushImage || source == nil || source.bounds().Empty() || !finite2(source.dpi.X, source.dpi.Y) || source.dpi.X <= 0 || source.dpi.Y <= 0 {
		return nil, fmt.Errorf("%w: image brush source", ErrInvalid)
	}
	if !finite1(brush.Opacity) || brush.Opacity < 0 || brush.Opacity > 1 || brush.TileMode > TileFlipXY || !geometryFillMatrixFinite(transform) {
		return nil, fmt.Errorf("%w: image brush attributes", ErrInvalid)
	}
	if space != renderSRGB && space != renderScRGB {
		return nil, fmt.Errorf("%w: image blend space", ErrUnsupported)
	}
	var cicpTransform *imageCICPTransform
	var jxrMode jxrSampleMode
	var jxrKey jxrLinearKey
	var toneMapPeak float64
	var hdrNominalPeak float64
	channels := imageColorChannels(source)
	if source.jxr == nil && brush.ImageProfileURI == "" && !source.associatedProfile && source.selectedProfile == nil && imageCICPUsable(source.cicp) {
		if source.transform != nil {
			view := *source
			view.transform = nil
			source = &view
		}
		effectivePeak := hdrPeakNits
		if effectivePeak == 0 && source.cicp.transfer == 16 && finite1(source.hdrPeakNits) && source.hdrPeakNits > 0 {
			effectivePeak = source.hdrPeakNits
		}
		var err error
		cicpTransform, err = prepareImageCICP(source.cicp, channels, imageSourceBitDepth(source), effectivePeak)
		if err != nil {
			return nil, err
		}
		if cicpTransform != nil {
			if cicpTransform.hdr {
				toneMapPeak = cicpTransform.peakNits
				if !alphaOnly {
					if cicpTransform.transfer == 16 {
						if hdrPeakNits == 0 && finite1(source.hdrPeakNits) && source.hdrPeakNits > 0 {
							hdrNominalPeak = source.hdrPeakNits
						} else {
							hdrNominalPeak = 10000
						}
					} else {
						hdrNominalPeak = 1000
					}
				}
			} else if hdrPeakNits > 0 && source.linear {
				toneMapPeak = hdrPeakNits
			}
		}
	} else {
		var err error
		source, err = standaloneImageColor(source)
		if err != nil {
			return nil, err
		}
		if source.jxr != nil {
			effectiveProfile := source.selectedProfile
			if source.transform != nil {
				effectiveProfile = source.transform.profile
			}
			isExternal := effectiveProfile != nil && (brush.ImageProfileURI != "" || source.associatedProfile || len(source.jxr.info.ICCProfile) == 0 || !bytes.Equal(effectiveProfile.data, source.jxr.info.ICCProfile))
			if !source.jxr.ycc {
				if effectiveProfile != nil {
					jxrMode = jxrSampleNative
				} else if source.jxr.info.ColorEncoding != nil {
					jxrMode = jxrSampleLinear
					jxrKey = jxrLinearKey{applyCICP: true, intent: jxrIntentFromRender(jxrIntent), hdrPeakNits: hdrPeakNits}
				} else {
					jxrMode = jxrSampleNative
				}
			} else if effectiveProfile != nil && (isExternal || source.selectedProfile != nil || effectiveProfile.class == "nmcl") {
				if effectiveProfile.space == "YCbr" {
					jxrMode = jxrSampleNative
				} else {
					jxrMode = jxrSampleRGB
				}
			} else {
				hasEmbeddedICC := len(source.profile) > 0 && len(source.jxr.info.ICCProfile) > 0
				hasCICP := source.jxr.info.ColorEncoding != nil
				if !hasEmbeddedICC && !hasCICP && source.jxr.info.ColorHint == jxrgo.ColorHintUnspecified {
					jxrMode = jxrSampleRGB
				} else {
					jxrMode = jxrSampleLinear
					intent := jxrIntentFromRender(jxrIntent)
					if jxrIntent == IntentDefault && source.transform != nil {
						intent = jxrIntentFromICC(source.transform.intent)
					}
					jxrKey = jxrLinearKey{
						applyCICP:   hasCICP,
						applyICC:    hasEmbeddedICC,
						intent:      intent,
						hdrPeakNits: hdrPeakNits,
					}
				}
			}
			if jxrMode == jxrSampleLinear && !jxrKey.applyICC && jxrKey.applyCICP && source.cicp != nil && (source.cicp.transfer == 16 || source.cicp.transfer == 18) {
				if hdrPeakNits > 0 {
					toneMapPeak = hdrPeakNits
				} else if source.cicp.transfer == 16 {
					toneMapPeak = 10000
				} else {
					toneMapPeak = 1000
				}
				if !alphaOnly {
					if source.cicp.transfer == 16 {
						hdrNominalPeak = 10000
					} else {
						hdrNominalPeak = 1000
					}
				}
			} else if hdrPeakNits > 0 && source.linear {
				toneMapPeak = hdrPeakNits
			}
		} else if hdrPeakNits > 0 && source.linear {
			toneMapPeak = hdrPeakNits
		}
	}
	if !alphaOnly && source.transform == nil && source.selectedProfile == nil && cicpTransform == nil && (channels == 2 || channels > 4 || channels == 4 && source.multiChannel) {
		return nil, fmt.Errorf("%w: default device image color conversion", ErrUnsupported)
	}
	for _, box := range []Rect{brush.Viewbox, brush.Viewport} {
		if !finite6(box.X, box.Y, box.Width, box.Height, box.X+box.Width, box.Y+box.Height) || box.Width < 0 || box.Height < 0 {
			return nil, fmt.Errorf("%w: image brush rectangle", ErrInvalid)
		}
	}
	if brush.Transform != nil {
		if !geometryFillMatrixFinite(*brush.Transform) {
			return nil, fmt.Errorf("%w: image brush transform", ErrInvalid)
		}
		transform = strokePathCompose(transform, *brush.Transform)
	}
	if !geometryFillMatrixFinite(transform) {
		return nil, fmt.Errorf("%w: image brush transform range", ErrLimit)
	}
	collapsed := geometryMatrixSingular(transform)
	if collapsed {
		transform = IdentityMatrix()
	}
	filterX, filterY, err := brushTileFilter(brush.Viewport, transform)
	if err != nil {
		return nil, err
	}
	inverse, err := transform.Inverse()
	if err != nil {
		return nil, err
	}
	sampler := &imageSampler{
		image:          source,
		ctx:            context.Background(),
		inverse:        inverse,
		viewbox:        brush.Viewbox,
		viewport:       brush.Viewport,
		tile:           brush.TileMode,
		opacity:        brush.Opacity,
		space:          space,
		alphaOnly:      alphaOnly,
		filterX:        filterX,
		filterY:        filterY,
		jxrMode:        jxrMode,
		jxrKey:         jxrKey,
		cicp:           cicpTransform,
		toneMapPeak:    toneMapPeak,
		hdrNominalPeak: hdrNominalPeak,
	}
	if collapsed {
		sampler.filterX, sampler.filterY = true, true
		if sampler.tile == TileNone {
			sampler.viewport = Rect{}
		}
	}
	bounds := source.bounds()
	sampler.bounds = bounds
	sampler.dx = bounds.Dx()
	sampler.dy = bounds.Dy()
	sampler.dxF = float64(sampler.dx)
	sampler.dyF = float64(sampler.dy)
	sampler.dpiScaleX = source.dpi.X / 96
	sampler.dpiScaleY = source.dpi.Y / 96
	sampler.axisAligned = inverse.B == 0 && inverse.C == 0
	sampler.flipX = brush.TileMode == TileFlipX || brush.TileMode == TileFlipXY
	sampler.flipY = brush.TileMode == TileFlipY || brush.TileMode == TileFlipXY
	if (source.jxr == nil || source.jxr.direct != nil) && source.native == nil && space == renderSRGB && source.transform == nil && cicpTransform == nil && toneMapPeak == 0 && !source.linear && !alphaOnly {
		switch src := source.pixels.(type) {
		case *image.NRGBA:
			if src.Rect == bounds {
				sampler.directKind = imageDirectNRGBA
				sampler.nrgbaSrc = src
			}
		case *image.RGBA:
			if src.Rect == bounds {
				sampler.directKind = imageDirectRGBA
				sampler.rgbaSrc = src
			}
		case *image.Gray:
			if src.Rect == bounds {
				sampler.directKind = imageDirectGray
				sampler.graySrc = src
			}
		}
	}
	return sampler, nil
}

// imageSourceBitDepth 返回非JXR图像源编码的单通道位深，浮点图像返回零
// 入参: source 源图像
// 返回: int 编码位深（0或8至16）
func imageSourceBitDepth(source *rasterImage) int {
	if source.native != nil {
		if source.native.floating != nil {
			return 0
		}
		if source.bitDepth >= 8 && source.bitDepth <= 16 {
			return source.bitDepth
		}
		return 16
	}
	if source.bitDepth > 0 {
		if source.bitDepth <= 8 {
			return 8
		}
		if source.bitDepth <= 16 {
			return source.bitDepth
		}
	}
	switch source.pixels.(type) {
	case *image.NRGBA64, *image.RGBA64, *image.Gray16:
		return 16
	default:
		return 8
	}
}

// imageTileFraction 计算任意正负图块位置的局部比例，翻转周期为两个图块
// 入参: value 图块坐标, flip 是否交替镜像
// 返回: float64 局部比例
func imageTileFraction(value float64, flip bool) float64 {
	if !flip {
		return value - math.Floor(value)
	}
	value = math.Mod(value, 2)
	if value < 0 {
		value += 2
	}
	if value > 1 {
		value = 2 - value
	}
	return value
}

// jxrHasExtendedFormat 判断JPEG XR图像是否包含定点、浮点或RGBE等扩展范围颜色通道
// 入参: source JPEG XR图像视图
// 返回: bool 是否含非无符号扩展范围颜色通道
func jxrHasExtendedFormat(source *jxrImage) bool {
	if source == nil || source.direct != nil {
		return false
	}
	for i := range source.channels {
		if source.components[i].Info().Format != jxrgo.SampleUnsigned {
			return true
		}
	}
	return false
}

// imageUseExtendedTRC 判断当前图像采样送入ICC矩阵或灰阶TRC时是否启用无裁剪扩展外推
// 入参: source 图像资源, mode JPEG XR采样模式
// 返回: bool 是否启用TRC扩展范围外推
func imageUseExtendedTRC(source *rasterImage, mode jxrSampleMode) bool {
	if source.linear || source.native != nil && source.native.floating != nil {
		return true
	}
	return source.jxr != nil && (mode == jxrSampleRGB || jxrHasExtendedFormat(source.jxr))
}

// imageRejectClampedLUT 判断扩展范围样本送入非浮点整数ICC查找表时是否应拒绝静默裁剪
// 入参: source 图像资源, input 送入ICC转换的源分量切片
// 返回: bool 是否需要浮点DToB或矩阵TRC避免整数LUT静默截断
func imageRejectClampedLUT(source *rasterImage, input []float64) bool {
	hasExtendedType := source.native != nil && source.native.floating != nil || jxrHasExtendedFormat(source.jxr)
	if source.linear {
		if hasExtendedType {
			return true
		}
		for _, value := range input {
			if value < 0 || value > 1 {
				return true
			}
		}
		return false
	}
	if !hasExtendedType {
		return false
	}
	for _, value := range input {
		if value < 0 || value > 1 {
			return true
		}
	}
	return false
}

// imageRGBToRenderColor 将非预乘RGB分量转换至目标合成空间，并在HDR输出至sRGB时执行BT.2446方法A色调映射
// 入参: r/g/b 源RGB分量, alpha 透明度, srcSpace 源色彩空间, target 目标合成空间, toneMapPeak HDR峰值亮度，零值不启用色调映射
// 返回: renderColor 预乘颜色, error 非法数值或色彩空间错误
func imageRGBToRenderColor(r, g, b, alpha float64, srcSpace ColorSpace, target renderColorSpace, toneMapPeak float64) (renderColor, error) {
	if target != renderSRGB && target != renderScRGB {
		return renderColor{}, fmt.Errorf("%w: compositor color space", ErrUnsupported)
	}
	if !finite4(alpha, r, g, b) {
		return renderColor{}, fmt.Errorf("%w: non-finite color component", ErrInvalid)
	}
	if srcSpace == ColorSRGB {
		if r < 0 || r > 1 || g < 0 || g > 1 || b < 0 || b > 1 {
			return renderColor{}, fmt.Errorf("%w: sRGB component outside unit range", ErrInvalid)
		}
		if target == renderScRGB {
			r = renderSRGBToLinear(r)
			g = renderSRGBToLinear(g)
			b = renderSRGBToLinear(b)
		}
	} else if target == renderSRGB {
		if toneMapPeak > 0 {
			mapped := renderBT2446MethodA([3]float64{r, g, b}, toneMapPeak)
			r, g, b = mapped[0], mapped[1], mapped[2]
		}
		r = renderLinearToSRGB(colorClamp(r))
		g = renderLinearToSRGB(colorClamp(g))
		b = renderLinearToSRGB(colorClamp(b))
	}
	a := colorClamp(alpha)
	if a == 0 {
		return renderColor{}, nil
	}
	return renderColor{r * a, g * a, b * a, a}, nil
}

// imagePixel 读取非预乘16位颜色，索引色板与常见非预乘格式直接读取源条目避免预乘往返失真
// 入参: source 源图像, x 横坐标, y 纵坐标
// 返回: color.NRGBA64 非预乘颜色
func imagePixel(source image.Image, x, y int) color.NRGBA64 {
	switch value := source.(type) {
	case *image.NRGBA:
		c := value.NRGBAAt(x, y)
		return color.NRGBA64{uint16(c.R) * 257, uint16(c.G) * 257, uint16(c.B) * 257, uint16(c.A) * 257}
	case *image.NRGBA64:
		return value.NRGBA64At(x, y)
	case *image.Paletted:
		if !image.Pt(x, y).In(value.Rect) || len(value.Palette) == 0 {
			return color.NRGBA64{}
		}
		index := int(value.ColorIndexAt(x, y))
		if index >= len(value.Palette) {
			return color.NRGBA64{}
		}
		return imageStraightColor(value.Palette[index])
	case *image.RGBA:
		c := value.RGBA64At(x, y)
		return imageStraightPixel(c)
	case *image.RGBA64:
		return imageStraightPixel(value.RGBA64At(x, y))
	case *image.Gray:
		gray := uint16(value.GrayAt(x, y).Y) * 257
		return color.NRGBA64{gray, gray, gray, 65535}
	case *image.Gray16:
		gray := value.Gray16At(x, y).Y
		return color.NRGBA64{gray, gray, gray, 65535}
	case *image.YCbCr:
		c := value.YCbCrAt(x, y)
		r, g, b, a := c.RGBA()
		return color.NRGBA64{uint16(r), uint16(g), uint16(b), uint16(a)}
	case *image.NYCbCrA:
		c := value.NYCbCrAAt(x, y)
		r, g, b, _ := c.YCbCr.RGBA()
		return color.NRGBA64{uint16(r), uint16(g), uint16(b), uint16(c.A) * 257}
	default:
		return imageStraightColor(source.At(x, y))
	}
}

// imageStraightColor 直接保留非预乘颜色值，避免调色板等非预乘条目经RGBA预乘量化失真
// 入参: value 源颜色接口值
// 返回: color.NRGBA64 非预乘16位颜色
func imageStraightColor(value color.Color) color.NRGBA64 {
	if value == nil {
		return color.NRGBA64{}
	}
	switch c := value.(type) {
	case color.NRGBA:
		return color.NRGBA64{uint16(c.R) * 257, uint16(c.G) * 257, uint16(c.B) * 257, uint16(c.A) * 257}
	case color.NRGBA64:
		return c
	case color.RGBA:
		return imageStraightPixel(color.RGBA64{uint16(c.R) * 257, uint16(c.G) * 257, uint16(c.B) * 257, uint16(c.A) * 257})
	case color.RGBA64:
		return imageStraightPixel(c)
	case color.Gray:
		gray := uint16(c.Y) * 257
		return color.NRGBA64{gray, gray, gray, 65535}
	case color.Gray16:
		return color.NRGBA64{c.Y, c.Y, c.Y, 65535}
	default:
		r, g, b, a := value.RGBA()
		return imageStraightPixel(color.RGBA64{uint16(r), uint16(g), uint16(b), uint16(a)})
	}
}

// imageStraightPixel 将标准图像的预乘16位像素还原为非预乘值
// 入参: value 预乘颜色
// 返回: color.NRGBA64 非预乘颜色
func imageStraightPixel(value color.RGBA64) color.NRGBA64 {
	if value.A == 0 {
		return color.NRGBA64{}
	}
	a := uint32(value.A)
	return color.NRGBA64{uint16(uint32(value.R) * 65535 / a), uint16(uint32(value.G) * 65535 / a), uint16(uint32(value.B) * 65535 / a), value.A}
}

// imageTileCoordinate 计算单轴图块相位，已平均轴不再计算重复图块的相位
// 入参: value 画刷位置, origin 图块起点, size 图块长度, filtered 是否平均, clip 是否裁剪, tile 平铺方式, flip 是否镜像
// 返回: float64 局部比例, bool 是否可见, error 未平均轴的数值或相位错误
func imageTileCoordinate(value, origin, size float64, filtered, clip bool, tile TileMode, flip bool) (float64, bool, error) {
	if filtered {
		if tile == TileNone && (size == 0 || clip && (value < origin || value >= origin+size)) {
			return 0, false, nil
		}
		return 0, true, nil
	}
	u := (value - origin) / size
	if !finite1(u) {
		return 0, false, fmt.Errorf("%w: image tile coordinates", ErrLimit)
	}
	if tile == TileNone {
		if clip && (u < 0 || u >= 1) {
			return 0, false, nil
		}
		return colorClamp(u), true, nil
	}
	if math.Abs(u) >= 1<<52 {
		return 0, false, fmt.Errorf("%w: image tile phase precision", ErrLimit)
	}
	return imageTileFraction(u, flip), true, nil
}

// newImageBrushFilterAxis 将物理viewbox换算为源像素范围，超出源图像的部分仍保留在平均分母内
// 入参: origin 物理起点, size 物理长度, scale 每物理单位的像素数, count 源轴像素数, average 是否积分
// 返回: imageBrushFilterAxis 半开像素范围, error 源坐标溢出错误
func newImageBrushFilterAxis(origin, size, scale float64, count int, average bool) (imageBrushFilterAxis, error) {
	if count <= 0 || uint64(count) > 1<<52 {
		return imageBrushFilterAxis{}, fmt.Errorf("%w: image brush filter source precision", ErrLimit)
	}
	start, length := origin*scale, size*scale
	end := start + length
	if !finite3(start, length, end) {
		return imageBrushFilterAxis{}, fmt.Errorf("%w: image brush filter source range", ErrLimit)
	}
	a := imageBrushFilterAxis{start: start, end: end, length: length, average: average}
	if average && length > 0 {
		left, right := max(0, start), min(float64(count), end)
		if left < right {
			a.first, a.last = int(math.Floor(left)), int(math.Ceil(right))
		} else if start == end && start >= 0 && start < float64(count) {
			a.first = int(math.Floor(start))
			a.last = a.first + 1
		}
	} else {
		if length == 0 && (start < 0 || start >= float64(count)) || end < 0 || start >= float64(count) {
			return a, nil
		}
		a.first = int(math.Floor(max(0, min(float64(count-1), start-0.5))))
		a.last = min(count, int(math.Floor(max(0, min(float64(count-1), end-0.5))))+2)
	}
	return a, nil
}

// scenePixelCenter 取得全局设备像素中心，负坐标采用相同的半开像素区间
// 入参: point 当前设备位置
// 返回: Point 所属像素中心
func scenePixelCenter(point Point) Point {
	return Point{math.Floor(point.X) + 0.5, math.Floor(point.Y) + 0.5}
}

// buildVisualRegionIndices 递归为视觉画刷子树内的裁剪与填充区域建立Y轴区间加速索引
// 入参: node 已准备的视觉节点
func buildVisualRegionIndices(node *sceneNode) {
	if node == nil {
		return
	}
	if node.clip != nil && node.clipIndex == nil && len(node.clip.edges) >= 64 {
		node.clipIndex = buildRasterRegionYIndex(*node.clip)
	}
	for i := range node.paints {
		p := &node.paints[i]
		if len(p.regions) > 0 && p.regionIndices == nil {
			var indices []*rasterRegionYIndex
			for j, region := range p.regions {
				if len(region.edges) >= 64 {
					if indices == nil {
						indices = make([]*rasterRegionYIndex, len(p.regions))
					}
					indices[j] = buildRasterRegionYIndex(region)
				}
			}
			p.regionIndices = indices
		}
	}
	for _, child := range node.children {
		buildVisualRegionIndices(child)
	}
}

// visualNodeUsesCenter 判断视觉子树是否存在依赖设备像素中心相位(center)的图像、嵌套视觉或锯齿节点
// 入参: node 视觉子树根节点
// 返回: bool 是否依赖像素中心相位
func visualNodeUsesCenter(node *sceneNode) bool {
	if node == nil {
		return false
	}
	if node.aliased || node.maskImage != nil || (node.mask != nil && node.maskGradient == nil) {
		return true
	}
	for i := range node.paints {
		p := &node.paints[i]
		if p.aliased || p.image != nil || (!p.solid && p.gradient == nil) {
			return true
		}
	}
	for _, child := range node.children {
		if visualNodeUsesCenter(child) {
			return true
		}
	}
	return false
}

// visualFilterAxis 仅在未平均方向计算平铺相位，单图块的覆盖范围保持不变
// 入参: point 覆盖坐标, center 像素中心, start 图块起点, extent 图块长度, filtered 是否平均, tile 平铺模式, flip 是否翻转
// 返回: float64 局部覆盖坐标, float64 局部像素中心, bool 是否可见, error 数值错误
func visualFilterAxis(point, center, start, extent float64, filtered bool, tile TileMode, flip bool) (float64, float64, bool, error) {
	if filtered && tile != TileNone {
		return 0.5, 0.5, true, nil
	}
	if !finite2(point, center) {
		return 0, 0, false, fmt.Errorf("%w: visual filter coordinates", ErrLimit)
	}
	if tile == TileNone && (extent == 0 || point < start || point >= start+extent) {
		return 0, 0, false, nil
	}
	if filtered {
		return 0.5, 0.5, true, nil
	}
	u, c := (point-start)/extent, (center-start)/extent
	if !finite2(u, c) {
		return 0, 0, false, fmt.Errorf("%w: visual filter phase", ErrLimit)
	}
	if tile != TileNone {
		if math.Abs(u) >= 1<<52 {
			return 0, 0, false, fmt.Errorf("%w: visual filter phase precision", ErrLimit)
		}
		index := math.Floor(u)
		u, c = u-index, c-index
		if flip && math.Mod(index, 2) != 0 {
			u, c = 1-u, 1-c
		}
	}
	return u, c, true, nil
}

// visualFilterPosition 在各分层内交错布置积分点，降低规则细纹与固定采样网格的相位混叠
// 入参: index 分层序号, extent 参考轴长度
// 返回: float64 当前积分坐标
func visualFilterPosition(index int, extent float64) float64 {
	offset := float64(bits.Reverse64(uint64(index))>>58) + 0.5
	return (float64(index) + offset/visualBrushFilterSamples) * (extent / visualBrushFilterSamples)
}

// brushTileViewport 校验画刷属性并确定单瓦片物理范围，渐变画刷在缺省Viewport时结合Transform计算精确采样域
// 入参: brush 源画刷
// 返回: Rect 物理采样范围矩形, error 画刷参数或不支持种类错误
func brushTileViewport(brush *Brush) (Rect, error) {
	switch brush.Kind {
	case BrushVisual:
		if brush.Visual == nil || brush.TileMode > TileFlipXY {
			return Rect{}, fmt.Errorf("%w: visual brush tile source", ErrInvalid)
		}
		if brush.Transform != nil && !geometryFillMatrixFinite(*brush.Transform) {
			return Rect{}, fmt.Errorf("%w: visual brush tile transform", ErrInvalid)
		}
		for _, box := range []Rect{brush.Viewbox, brush.Viewport} {
			if !finite6(box.X, box.Y, box.Width, box.Height, box.X+box.Width, box.Y+box.Height) || box.Width < 0 || box.Height < 0 {
				return Rect{}, fmt.Errorf("%w: visual brush tile rectangle", ErrInvalid)
			}
		}
		return brush.Viewport, nil
	case BrushImage:
		if brush.ImageSource == "" || brush.TileMode > TileFlipXY {
			return Rect{}, fmt.Errorf("%w: image brush tile source", ErrInvalid)
		}
		if brush.Transform != nil && !geometryFillMatrixFinite(*brush.Transform) {
			return Rect{}, fmt.Errorf("%w: image brush tile transform", ErrInvalid)
		}
		for _, box := range []Rect{brush.Viewbox, brush.Viewport} {
			if !finite6(box.X, box.Y, box.Width, box.Height, box.X+box.Width, box.Y+box.Height) || box.Width < 0 || box.Height < 0 {
				return Rect{}, fmt.Errorf("%w: image brush tile rectangle", ErrInvalid)
			}
		}
		return brush.Viewport, nil
	case BrushLinearGradient:
		if err := validateBrushTileGradient(brush); err != nil {
			return Rect{}, err
		}
		if !finite4(brush.StartPoint.X, brush.StartPoint.Y, brush.EndPoint.X, brush.EndPoint.Y) {
			return Rect{}, fmt.Errorf("%w: linear gradient brush points", ErrInvalid)
		}
		if brush.Transform != nil && !geometryFillMatrixFinite(*brush.Transform) {
			return Rect{}, fmt.Errorf("%w: linear gradient brush transform", ErrInvalid)
		}
		if brush.Viewport != (Rect{}) {
			if !finite6(brush.Viewport.X, brush.Viewport.Y, brush.Viewport.Width, brush.Viewport.Height, brush.Viewport.X+brush.Viewport.Width, brush.Viewport.Y+brush.Viewport.Height) || brush.Viewport.Width < 0 || brush.Viewport.Height < 0 {
				return Rect{}, fmt.Errorf("%w: gradient brush viewport", ErrInvalid)
			}
			return brush.Viewport, nil
		}
		start, end := brush.StartPoint, brush.EndPoint
		if brush.Transform != nil {
			var err error
			start, err = geometryFillPoint(*brush.Transform, start)
			if err != nil {
				return Rect{}, err
			}
			end, err = geometryFillPoint(*brush.Transform, end)
			if err != nil {
				return Rect{}, err
			}
		}
		minX, maxX := min(start.X, end.X), max(start.X, end.X)
		minY, maxY := min(start.Y, end.Y), max(start.Y, end.Y)
		w, h := maxX-minX, maxY-minY
		if !finite2(w, h) {
			return Rect{}, fmt.Errorf("%w: linear gradient viewport range", ErrLimit)
		}
		if w == 0 {
			w = 1
		}
		if h == 0 {
			h = 1
		}
		return Rect{X: minX, Y: minY, Width: w, Height: h}, nil
	case BrushRadialGradient:
		if err := validateBrushTileGradient(brush); err != nil {
			return Rect{}, err
		}
		if !finite6(brush.Center.X, brush.Center.Y, brush.GradientOrigin.X, brush.GradientOrigin.Y, brush.RadiusX, brush.RadiusY) || brush.RadiusX < 0 || brush.RadiusY < 0 {
			return Rect{}, fmt.Errorf("%w: radial gradient brush geometry", ErrInvalid)
		}
		if brush.Transform != nil && !geometryFillMatrixFinite(*brush.Transform) {
			return Rect{}, fmt.Errorf("%w: radial gradient brush transform", ErrInvalid)
		}
		if brush.Viewport != (Rect{}) {
			if !finite6(brush.Viewport.X, brush.Viewport.Y, brush.Viewport.Width, brush.Viewport.Height, brush.Viewport.X+brush.Viewport.Width, brush.Viewport.Y+brush.Viewport.Height) || brush.Viewport.Width < 0 || brush.Viewport.Height < 0 {
				return Rect{}, fmt.Errorf("%w: gradient brush viewport", ErrInvalid)
			}
			return brush.Viewport, nil
		}
		center, origin := brush.Center, brush.GradientOrigin
		rx, ry := brush.RadiusX, brush.RadiusY
		if brush.Transform != nil {
			m := *brush.Transform
			var err error
			center, err = geometryFillPoint(m, center)
			if err != nil {
				return Rect{}, err
			}
			origin, err = geometryFillPoint(m, origin)
			if err != nil {
				return Rect{}, err
			}
			rx = fastHypot(m.A*brush.RadiusX, m.C*brush.RadiusY)
			ry = fastHypot(m.B*brush.RadiusX, m.D*brush.RadiusY)
			if !finite2(rx, ry) {
				return Rect{}, fmt.Errorf("%w: radial gradient viewport range", ErrLimit)
			}
		}
		minX := min(center.X-rx, origin.X)
		maxX := max(center.X+rx, origin.X)
		minY := min(center.Y-ry, origin.Y)
		maxY := max(center.Y+ry, origin.Y)
		w, h := maxX-minX, maxY-minY
		if !finite2(w, h) {
			return Rect{}, fmt.Errorf("%w: radial gradient viewport range", ErrLimit)
		}
		if w == 0 {
			w = 1
		}
		if h == 0 {
			h = 1
		}
		return Rect{X: minX, Y: minY, Width: w, Height: h}, nil
	case BrushSolidColor:
		if err := validateBrushTileColor(brush.Color); err != nil {
			return Rect{}, err
		}
		if brush.Viewport != (Rect{}) {
			if !finite6(brush.Viewport.X, brush.Viewport.Y, brush.Viewport.Width, brush.Viewport.Height, brush.Viewport.X+brush.Viewport.Width, brush.Viewport.Y+brush.Viewport.Height) || brush.Viewport.Width < 0 || brush.Viewport.Height < 0 {
				return Rect{}, fmt.Errorf("%w: solid brush viewport", ErrInvalid)
			}
			return brush.Viewport, nil
		}
		return Rect{Width: 1, Height: 1}, nil
	default:
		return Rect{}, fmt.Errorf("%w: unsupported brush tile kind %d", ErrUnsupported, brush.Kind)
	}
}

// validateBrushTileGradient 校验渐变画刷的插值模式、延展方式与停靠点基础合法性，防止零透明度提前返回跳过错误校验
// 入参: brush 线性或径向渐变画刷
// 返回: error 渐变属性或停靠点错误
func validateBrushTileGradient(brush *Brush) error {
	if brush.ColorInterpolationMode > ColorInterpolationScRGB || brush.SpreadMethod > SpreadRepeat || len(brush.Stops) < 2 {
		return fmt.Errorf("%w: invalid gradient attributes or stops", ErrInvalid)
	}
	for i, stop := range brush.Stops {
		if !finite1(stop.Offset) {
			return fmt.Errorf("%w: gradient stop %d offset", ErrInvalid, i)
		}
		if err := validateBrushTileColor(stop.Color); err != nil {
			return fmt.Errorf("gradient stop %d: %w", i, err)
		}
	}
	return nil
}

// validateBrushTileColor 校验单瓦片画刷中纯色或渐变停靠点颜色的色彩空间、透明度与分量有限性
// 入参: value 待校验颜色
// 返回: error 颜色格式、空间或分量范围错误
func validateBrushTileColor(value Color) error {
	if !finite1(value.Alpha) || value.Alpha < 0 || value.Alpha > 1 {
		return fmt.Errorf("%w: invalid brush color alpha", ErrInvalid)
	}
	for _, component := range value.Components {
		if !finite1(component) {
			return fmt.Errorf("%w: non-finite brush color component", ErrInvalid)
		}
	}
	switch value.Space {
	case ColorSRGB:
		if len(value.Components) != 3 {
			return fmt.Errorf("%w: sRGB color requires three components", ErrInvalid)
		}
		for _, component := range value.Components {
			if component < 0 || component > 1 {
				return fmt.Errorf("%w: sRGB component outside unit range", ErrInvalid)
			}
		}
		return nil
	case ColorScRGB:
		if len(value.Components) != 3 {
			return fmt.Errorf("%w: scRGB color requires three components", ErrInvalid)
		}
		return nil
	case ColorContext:
		if strings.Trim(value.ProfileURI, " \t\r\n") == "" || len(value.Components) == 0 || len(value.Components) > iccMaxChannels {
			return fmt.Errorf("%w: invalid ContextColor profile or components", ErrInvalid)
		}
		return nil
	default:
		return fmt.Errorf("%w: unknown brush color space", ErrInvalid)
	}
}

// String 返回画刷种类的名称
// 返回: string 画刷种类名称
func (k BrushKind) String() string {
	switch k {
	case BrushUnknown:
		return "Unknown"
	case BrushSolidColor:
		return "SolidColor"
	case BrushLinearGradient:
		return "LinearGradient"
	case BrushRadialGradient:
		return "RadialGradient"
	case BrushImage:
		return "Image"
	case BrushVisual:
		return "Visual"
	default:
		return fmt.Sprintf("BrushKind(%d)", k)
	}
}

// String 返回渐变颜色插值模式的名称
// 返回: string 颜色插值模式名称
func (m ColorInterpolationMode) String() string {
	switch m {
	case ColorInterpolationSRGB:
		return "SRgbLinearInterpolation"
	case ColorInterpolationScRGB:
		return "ScRgbLinearInterpolation"
	default:
		return fmt.Sprintf("ColorInterpolationMode(%d)", m)
	}
}

// String 返回渐变延展方式的名称
// 返回: string 渐变延展方式名称
func (m SpreadMethod) String() string {
	switch m {
	case SpreadPad:
		return "Pad"
	case SpreadReflect:
		return "Reflect"
	case SpreadRepeat:
		return "Repeat"
	default:
		return fmt.Sprintf("SpreadMethod(%d)", m)
	}
}

// String 返回画刷平铺模式的名称
// 返回: string 平铺模式名称
func (m TileMode) String() string {
	switch m {
	case TileNone:
		return "None"
	case TileRepeat:
		return "Tile"
	case TileFlipX:
		return "FlipX"
	case TileFlipY:
		return "FlipY"
	case TileFlipXY:
		return "FlipXY"
	default:
		return fmt.Sprintf("TileMode(%d)", m)
	}
}

// SampleOffset 按渐变的延展方式与插值空间在指定偏移处插值，再按需后置应用负片与打印灰度或黑白转换
// 入参: offset 渐变轴或椭圆参数偏移
// 返回: ResolvedColor 插值并完成可选后置色彩处理的颜色, error 参数或算术范围错误
func (g *ResolvedGradient) SampleOffset(offset float64) (ResolvedColor, error) {
	if g == nil || len(g.Stops) == 0 || !finite1(offset) {
		return ResolvedColor{}, fmt.Errorf("%w: invalid resolved gradient sample", ErrInvalid)
	}
	var col ResolvedColor
	if g.Constant {
		col = cloneResolvedColor(g.ConstantColor)
	} else {
		t := offset
		switch g.SpreadMethod {
		case SpreadRepeat:
			t -= math.Floor(t)
		case SpreadReflect:
			t = math.Mod(t, 2)
			if t < 0 {
				t += 2
			}
			if t > 1 {
				t = 2 - t
			}
		}
		if t < 0 {
			col = cloneResolvedColor(g.Stops[0].Color)
		} else if t > 1 {
			col = cloneResolvedColor(g.Stops[len(g.Stops)-1].Color)
		} else {
			i := sort.Search(len(g.Stops), func(i int) bool { return g.Stops[i].Offset > t })
			if i == 0 {
				col = cloneResolvedColor(g.Stops[0].Color)
			} else if i == len(g.Stops) {
				col = cloneResolvedColor(g.Stops[i-1].Color)
			} else {
				lo, hi := g.Stops[i-1], g.Stops[i]
				if lo.Offset == t {
					col = cloneResolvedColor(lo.Color)
				} else {
					isScRGB := g.ColorInterpolationMode == ColorInterpolationScRGB
					frac := gradientFraction(t, lo.Offset, hi.Offset)
					vals := gradientBlend(gradientValuesFromResolved(lo.Color, isScRGB), gradientValuesFromResolved(hi.Color, isScRGB), frac)
					col = blendResolvedGradientColor(lo.Color, hi.Color, vals, frac, isScRGB)
				}
			}
		}
	}
	if g.PostProcessColor {
		col.HasCMYK = false
		col.CMYK = [4]float64{}
		col.SpotName = ""
		col.SpotColors = nil
		col.DeviceComponents = nil
		col.ProfilePart = ""
		col.ProfileSpace = ""
		if err := finalizeResolvedColor(&col, col.Linear, ColorResolveOptions{Negative: g.Negative, PrintColor: g.PrintColor}); err != nil {
			return ResolvedColor{}, err
		}
		if g.ColorInterpolationMode == ColorInterpolationScRGB {
			col.Space = ColorScRGB
			col.ColorSpace = "scRGB"
			col.Components = []float64{col.Linear[0], col.Linear[1], col.Linear[2]}
		} else {
			col.Space = ColorSRGB
			col.ColorSpace = "sRGB"
			col.Components = []float64{
				renderLinearToSRGB(colorClamp(col.Linear[0])),
				renderLinearToSRGB(colorClamp(col.Linear[1])),
				renderLinearToSRGB(colorClamp(col.Linear[2])),
			}
		}
	}
	return col, nil
}

// RenderBrushTile 隔离光栅化VisualBrush、ImageBrush或渐变画刷的单个Viewport瓦片到透明背景画布
// 综合options.DPI（默认96）、options.Transform与平铺画刷Transform的两轴线性尺度确定像素分辨率，渐变画刷保留Transform
// 入参: ctx 取消Context，nil采用Background, brush 待光栅化画刷, options 绘制参数，nil采用96DPI透明默认配置
// 返回: *image.NRGBA 透明背景单瓦片图像, Rect 瓦片物理范围矩形, error 参数、画刷、资源、预算或取消错误
func (r *Reader) RenderBrushTile(ctx context.Context, brush *Brush, options *RenderOptions) (*image.NRGBA, Rect, error) {
	return r.RenderBrushTileWithState(ctx, brush, "", WalkState{Opacity: 1, Matrix: IdentityMatrix()}, options)
}

// RenderBrushTileWithState 在指定图形与打印色彩状态下隔离光栅化单个画刷瓦片到透明背景画布
// 综合options.DPI、options.Transform、state.Matrix与平铺画刷Transform两轴线性尺度计算像素尺寸，并透传PrintColor、PrintColorPlan与Negative
// 入参: ctx 取消Context，nil采用Background, brush 待光栅化画刷, basePart 相对资源解析基准部件，空值回退brush.Part与state.PagePart, state 图形与打印色彩状态, options 绘制参数，nil采用96DPI透明默认配置
// 返回: *image.NRGBA 透明背景单瓦片图像, Rect 瓦片物理范围矩形, error 参数、画刷、资源、预算或取消错误
func (r *Reader) RenderBrushTileWithState(ctx context.Context, brush *Brush, basePart string, state WalkState, options *RenderOptions) (*image.NRGBA, Rect, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, Rect{}, err
	}
	if err := r.readLock(); err != nil {
		return nil, Rect{}, err
	}
	defer r.mu.RUnlock()
	if brush == nil || !finite1(brush.Opacity) || brush.Opacity < 0 || brush.Opacity > 1 {
		return nil, Rect{}, fmt.Errorf("%w: brush tile source", ErrInvalid)
	}
	if state.EdgeMode != "" && state.EdgeMode != EdgeModeAliased {
		return nil, Rect{}, fmt.Errorf("%w: brush tile edge mode", ErrInvalid)
	}
	if err := validatePrintColor(state.PrintColor); err != nil {
		return nil, Rect{}, err
	}
	effectivePart := brush.Part
	if effectivePart == "" {
		effectivePart = basePart
	}
	if effectivePart == "" {
		effectivePart = state.PagePart
	}
	if effectivePart != "" {
		var err error
		effectivePart, err = opcPartName(effectivePart)
		if err != nil {
			return nil, Rect{}, err
		}
	}
	configuration := RenderOptions{}
	if options != nil {
		configuration = *options
	}
	configuration.Background = color.Transparent
	settings, _, err := configuration.settings(ctx)
	if err != nil {
		return nil, Rect{}, err
	}
	settings.outputColor = state.PrintColor.Mode
	viewport, err := brushTileViewport(brush)
	if err != nil {
		return nil, Rect{}, err
	}
	scaleMatrix := IdentityMatrix()
	if configuration.Transform != nil {
		if geometryMatrixSingular(*configuration.Transform) {
			return nil, Rect{}, fmt.Errorf("%w: singular brush tile render transform", ErrInvalid)
		}
		scaleMatrix = strokePathCompose(scaleMatrix, *configuration.Transform)
	}
	if state.Matrix != (Matrix{}) {
		if !geometryFillMatrixFinite(state.Matrix) {
			return nil, Rect{}, fmt.Errorf("%w: brush tile state matrix", ErrInvalid)
		}
		scaleMatrix = strokePathCompose(scaleMatrix, state.Matrix)
	}
	isTileBrush := brush.Kind == BrushVisual || brush.Kind == BrushImage
	if isTileBrush && brush.Transform != nil {
		scaleMatrix = strokePathCompose(scaleMatrix, *brush.Transform)
	}
	if !geometryFillMatrixFinite(scaleMatrix) {
		return nil, Rect{}, fmt.Errorf("%w: brush tile scale range", ErrLimit)
	}
	axisX := fastHypot(scaleMatrix.A, scaleMatrix.B)
	axisY := fastHypot(scaleMatrix.C, scaleMatrix.D)
	if !finite2(axisX, axisY) {
		return nil, Rect{}, fmt.Errorf("%w: brush tile scale range", ErrLimit)
	}
	if viewport.Width == 0 || viewport.Height == 0 || brush.Opacity == 0 || axisX == 0 || axisY == 0 || geometryMatrixSingular(scaleMatrix) {
		return image.NewNRGBA(image.Rectangle{}), viewport, nil
	}
	dpi := configuration.DPI
	if dpi == 0 {
		dpi = 96
	}
	scale := dpi / 96
	rawW, rawH := viewport.Width*scale*axisX, viewport.Height*scale*axisY
	if !finite2(rawW, rawH) || rawW > float64(rasterMaxDimension) || rawH > float64(rasterMaxDimension) {
		return nil, Rect{}, fmt.Errorf("%w: brush tile pixel dimensions", ErrLimit)
	}
	pixelW := max(1, int(math.Ceil(rawW)))
	pixelH := max(1, int(math.Ceil(rawH)))
	sx := float64(pixelW) / viewport.Width
	sy := float64(pixelH) / viewport.Height
	tileTransform := Matrix{A: sx, D: sy, E: -viewport.X * sx, F: -viewport.Y * sy}
	if !geometryFillMatrixFinite(tileTransform) || geometryMatrixSingular(tileTransform) {
		return nil, Rect{}, fmt.Errorf("%w: brush tile mapping range", ErrLimit)
	}
	tileBrush := *brush
	tileBrush.Part = effectivePart
	if isTileBrush {
		tileBrush.Transform = nil
		tileBrush.TileMode = TileNone
	}
	var root Element = &Path{
		ElementProperties: ElementProperties{Part: effectivePart, Opacity: 1},
		Data:              renderBoxGeometry(viewport),
		Fill:              &tileBrush,
	}
	if state.EdgeMode == EdgeModeAliased {
		root = &Canvas{ElementProperties: ElementProperties{Part: effectivePart, Opacity: 1}, EdgeMode: EdgeModeAliased, Elements: []Element{root}}
	}
	if state.Negative {
		negCanvas := &Canvas{ElementProperties: ElementProperties{Part: effectivePart, Opacity: 1}, Elements: []Element{root}}
		settings.negative = map[*Canvas]bool{negCanvas: true}
		root = negCanvas
	}
	view, flush := r.bufferedWarningView()
	var output *image.NRGBA
	bounds := image.Rect(0, 0, pixelW, pixelH)
	if state.PrintColorPlan != nil {
		planCanvas := &Canvas{ElementProperties: ElementProperties{Part: effectivePart, Opacity: 1}, Elements: []Element{root}}
		if err := attachPrintColorPlanPreview(ctx, &settings, configuration, planCanvas, state.PrintColorPlan); err != nil {
			return nil, Rect{}, err
		}
		output, err = view.renderLoadedElementsPrintPreview([]Element{planCanvas}, tileTransform, bounds, settings)
	} else {
		output, err = view.renderLoadedElements([]Element{root}, tileTransform, bounds, settings)
	}
	if err != nil {
		return nil, Rect{}, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, Rect{}, err
	}
	flush()
	return output, viewport, nil
}

// buildStopBuckets 为单位区间停靠点预构建精确索引桶，保持与二分搜索逐比特一致的查找结果
func (s *gradientSampler) buildStopBuckets() {
	n := len(s.stops)
	for b := range gradientStopBucketCount {
		loEdge := float64(b) / gradientStopBucketCount
		hiEdge := float64(b+1) / gradientStopBucketCount
		lo := 0
		hi := n
		for lo < hi {
			mid := int(uint(lo+hi) >> 1)
			if s.stops[mid].offset >= loEdge {
				hi = mid
			} else {
				lo = mid + 1
			}
		}
		s.bucketLo[b] = uint16(lo)
		hi = n
		for lo < hi {
			mid := int(uint(lo+hi) >> 1)
			if s.stops[mid].offset > hiEdge {
				hi = mid
			} else {
				lo = mid + 1
			}
		}
		s.bucketHi[b] = uint16(lo)
	}
	s.useBuckets = true
}

// sampleValues 在设备空间零分配求值并返回插值空间内的非预乘RGB及停靠点alpha
// 入参: point 与构造时有效设备变换对应的设备采样点
// 返回: [4]float64 非预乘RGB及停靠点alpha, error 非有限输入或计算范围错误
func (s *gradientSampler) sampleValues(point Point) ([4]float64, error) {
	if s == nil || !finite2(point.X, point.Y) {
		return [4]float64{}, fmt.Errorf("%w: invalid gradient sample", ErrInvalid)
	}
	if s.constant {
		return s.average, nil
	}
	var t float64
	var err error
	if s.kind == BrushLinearGradient {
		samplePoint := point
		if !s.singular {
			samplePoint = s.inverse.Transform(point)
			if !finite2(samplePoint.X, samplePoint.Y) {
				return [4]float64{}, fmt.Errorf("%w: gradient inverse coordinate overflow", ErrLimit)
			}
		}
		resolved := false
		if s.linFast {
			qx, qy := samplePoint.X-s.start.X, samplePoint.Y-s.start.Y
			if finite2(qx, qy) {
				if cand := (qx/s.linScale*s.linX + qy/s.linScale*s.linY) / s.linDenom; finite1(cand) {
					t, resolved = cand, true
				}
			}
		}
		if !resolved {
			t, err = gradientLinearParameter(samplePoint, s.start, s.end)
		}
	} else {
		var inside bool
		if s.singular {
			t, inside, err = s.radialSingularParameter(point)
		} else {
			p := s.inverse.Transform(point)
			if !finite2(p.X, p.Y) {
				return [4]float64{}, fmt.Errorf("%w: gradient inverse coordinate overflow", ErrLimit)
			}
			t, inside, err = s.radialParameter(p)
		}
		if err == nil && (!inside || s.spread == SpreadPad && t > 1) {
			if s.spread == SpreadReflect {
				return s.at(0), nil
			}
			return s.at(1), nil
		}
	}
	if err != nil {
		return [4]float64{}, err
	}
	switch s.spread {
	case SpreadRepeat:
		t -= math.Floor(t)
	case SpreadReflect:
		t = math.Mod(t, 2)
		if t < 0 {
			t += 2
		}
		if t > 1 {
			t = 2 - t
		}
	}
	return s.at(t), nil
}

// sample 在设备空间取点，线性渐变向设备轴投影，径向渐变按变换后的椭圆族求值
// 入参: point 与构造时有效设备变换对应的设备采样点
// 返回: Color RGB及已乘画刷Opacity的alpha, error 非有限输入或计算范围错误
func (s *gradientSampler) sample(point Point) (Color, error) {
	values, err := s.sampleValues(point)
	if err != nil {
		return Color{}, err
	}
	return s.color(values), nil
}

// sampleRenderColor 在设备空间零分配求值并直接转换为目标合成空间的预乘颜色
// 入参: point 与构造时有效设备变换对应的设备采样点, target 目标合成空间
// 返回: renderColor 预乘颜色, error 非有限输入、计算范围或色彩空间错误
func (s *gradientSampler) sampleRenderColor(point Point, target renderColorSpace) (renderColor, error) {
	values, err := s.sampleValues(point)
	if err != nil {
		return renderColor{}, err
	}
	return imageRGBToRenderColor(values[0], values[1], values[2], values[3]*s.opacity, s.space, target, 0)
}

// at 根据已排序停靠点求值，重合停靠点采用右连续规则，Pad外部保留首末颜色
// 入参: t 已应用延展规则的偏移
// 返回: [4]float64 非预乘RGB及alpha
func (s *gradientSampler) at(t float64) [4]float64 {
	if t < 0 {
		return s.stops[0].values
	}
	if t > 1 {
		return s.stops[len(s.stops)-1].values
	}
	if s.unitStops {
		if t == 0 {
			return s.stops[0].values
		}
		if t == 1 {
			return s.stops[1].values
		}
		return gradientBlend(s.stops[0].values, s.stops[1].values, t)
	}
	lo, hi := 0, len(s.stops)
	if s.useBuckets {
		bucket := int(t * gradientStopBucketCount)
		if bucket >= gradientStopBucketCount {
			bucket = gradientStopBucketCount - 1
		}
		lo, hi = int(s.bucketLo[bucket]), int(s.bucketHi[bucket])
	}
	i := lo
	if hi-lo <= 8 {
		for i < hi && s.stops[i].offset <= t {
			i++
		}
	} else {
		for lo < hi {
			mid := int(uint(lo+hi) >> 1)
			if s.stops[mid].offset > t {
				hi = mid
			} else {
				lo = mid + 1
			}
		}
		i = lo
	}
	if i == 0 {
		return s.stops[0].values
	}
	if i == len(s.stops) {
		return s.stops[i-1].values
	}
	low, high := s.stops[i-1], s.stops[i]
	return gradientBlend(low.values, high.values, gradientFraction(t, low.offset, high.offset))
}

// linearFastT 在常规线性渐变快速参数化下求设备采样点的轴向参数
// 入参: point 设备采样点
// 返回: float64 轴向参数t, bool 是否成功在有限范围内求得
func (s *gradientSampler) linearFastT(point Point) (float64, bool) {
	sp := point
	if !s.singular {
		sp = s.inverse.Transform(point)
		if !finite2(sp.X, sp.Y) {
			return 0, false
		}
	}
	qx, qy := sp.X-s.start.X, sp.Y-s.start.Y
	if !finite2(qx, qy) {
		return 0, false
	}
	cand := (qx/s.linScale*s.linX + qy/s.linScale*s.linY) / s.linDenom
	if !finite1(cand) {
		return 0, false
	}
	return cand, true
}

// linearRowParams 提取扫描行常数步进dt/dx并校验行首尾与仿射外推一致
// 入参: x0 起始子像素横坐标, width 扫描行子像素宽度, py 当前行设备纵坐标, scale 子像素缩放倍率
// 返回: float64 行首参数tStart, float64 子像素步进dtDx, bool 是否可安全启用常数步进
func (s *gradientSampler) linearRowParams(x0, width int, py, scale float64) (float64, float64, bool) {
	if s.kind != BrushLinearGradient || s.constant || !s.linFast || !s.linStepOK || width <= 0 {
		return 0, 0, false
	}
	dtDx := s.linTX / scale
	if !finite1(dtDx) {
		return 0, 0, false
	}
	t0, ok0 := s.linearFastT(Point{(float64(x0) + 0.5) / scale, py})
	if !ok0 {
		return 0, 0, false
	}
	if width > 1 {
		t1, ok1 := s.linearFastT(Point{(float64(x0+width-1) + 0.5) / scale, py})
		if !ok1 {
			return 0, 0, false
		}
		est := t0 + float64(float64(width-1)*dtDx)
		tol := 1e-12 * max(1, max(math.Abs(t0), math.Abs(t1)))
		if !finite1(est) || math.Abs(est-t1) > tol {
			return 0, 0, false
		}
	}
	return t0, dtDx, true
}

// radialRowParams 提取径向渐变扫描行归一化坐标常数步进参数并校验行首尾与精确逆变换一致
// 入参: x0 起始子像素横坐标, width 扫描行子像素宽度, py 当前行设备纵坐标, scale 子像素缩放倍率
// 返回: radialRowParams 扫描行求根参数, bool 是否可安全启用批量向量求根
func (s *gradientSampler) radialRowParams(x0, width int, py, scale float64) (radialRowParams, bool) {
	if s.kind != BrushRadialGradient || s.constant || !s.radFast || !s.radStepOK || width <= 0 {
		return radialRowParams{}, false
	}
	dqx, dqy := s.radQXx/scale, s.radQYx/scale
	if !finite2(dqx, dqy) {
		return radialRowParams{}, false
	}
	p0 := s.inverse.Transform(Point{(float64(x0) + 0.5) / scale, py})
	if !finite2(p0.X, p0.Y) {
		return radialRowParams{}, false
	}
	qx0, qy0 := (p0.X-s.origin.X)/s.radius.X, (p0.Y-s.origin.Y)/s.radius.Y
	if !finite2(qx0, qy0) {
		return radialRowParams{}, false
	}
	if width > 1 {
		p1 := s.inverse.Transform(Point{(float64(x0+width-1) + 0.5) / scale, py})
		if !finite2(p1.X, p1.Y) {
			return radialRowParams{}, false
		}
		qx1, qy1 := (p1.X-s.origin.X)/s.radius.X, (p1.Y-s.origin.Y)/s.radius.Y
		if !finite2(qx1, qy1) {
			return radialRowParams{}, false
		}
		fw := float64(width - 1)
		estX := qx0 + float64(fw*dqx)
		estY := qy0 + float64(fw*dqy)
		tolX := 1e-12 * max(1, max(math.Abs(qx0), math.Abs(qx1)))
		tolY := 1e-12 * max(1, max(math.Abs(qy0), math.Abs(qy1)))
		if !finite2(estX, estY) || math.Abs(estX-qx1) > tolX || math.Abs(estY-qy1) > tolY {
			return radialRowParams{}, false
		}
	}
	return radialRowParams{qx0: qx0, qy0: qy0, dqx: dqx, dqy: dqy, dx: s.radDX, dy: s.radDY, a: s.radA}, true
}

// findStopSegment 在单位区间内定位满足lo.offset<=t<hi.offset的停靠点区间，保持与at相同的右连续查找语义
// 入参: t 落在[0,1)内的有效渐变参数
// 返回: gradientSampleStop 左端点, gradientSampleStop 右端点, bool 是否定位到非零宽度区间
func (s *gradientSampler) findStopSegment(t float64) (gradientSampleStop, gradientSampleStop, bool) {
	if s.unitStops {
		return s.stops[0], s.stops[1], true
	}
	lo, hi := 0, len(s.stops)
	if s.useBuckets {
		bucket := int(t * gradientStopBucketCount)
		if bucket >= gradientStopBucketCount {
			bucket = gradientStopBucketCount - 1
		}
		lo, hi = int(s.bucketLo[bucket]), int(s.bucketHi[bucket])
	}
	i := lo
	if hi-lo <= 8 {
		for i < hi && s.stops[i].offset <= t {
			i++
		}
	} else {
		for lo < hi {
			mid := int(uint(lo+hi) >> 1)
			if s.stops[mid].offset > t {
				hi = mid
			} else {
				lo = mid + 1
			}
		}
		i = lo
	}
	if i == 0 || i == len(s.stops) {
		return gradientSampleStop{}, gradientSampleStop{}, false
	}
	return s.stops[i-1], s.stops[i], s.stops[i].offset > s.stops[i-1].offset
}

// applySpread 对线性渐变参数应用延展规则
// 入参: t 原始渐变参数
// 返回: float64 应用延展后的参数
func (s *gradientSampler) applySpread(t float64) float64 {
	switch s.spread {
	case SpreadRepeat:
		return t - math.Floor(t)
	case SpreadReflect:
		t = math.Mod(t, 2)
		if t < 0 {
			t += 2
		}
		if t > 1 {
			t = 2 - t
		}
		return t
	default:
		return t
	}
}

// color 创建不与采样器共享分量切片的输出颜色
// 入参: values 非预乘RGB及停靠点alpha
// 返回: Color 插值空间颜色，不带原词法或ICC引用
func (s *gradientSampler) color(values [4]float64) Color {
	return Color{Space: s.space, Alpha: values[3] * s.opacity, Components: []float64{values[0], values[1], values[2]}}
}

// radialParameter 求包含采样点的最小非负插值椭圆，不将外部原点移入椭圆
// 入参: p 画刷局部采样点
// 返回: float64 椭圆参数, bool 是否位于插值椭圆并集, error 数值范围错误
func (s *gradientSampler) radialParameter(p Point) (float64, bool, error) {
	if p == s.origin {
		return 0, true, nil
	}
	if !s.radFast {
		return s.radialExact(p)
	}
	dx, dy, a := s.radDX, s.radDY, s.radA
	qx, qy := (p.X-s.origin.X)/s.radius.X, (p.Y-s.origin.Y)/s.radius.Y
	b, c := qx*dx+qy*dy, qx*qx+qy*qy
	disc := b*b - a*c
	if !finite3(b, c, disc) || c < 1e-200 || math.Abs(disc) <= 1e-12*(b*b+math.Abs(a*c)) {
		return s.radialExact(p)
	}
	if disc < 0 || a > 0 && b <= 0 {
		return 0, false, nil
	}
	root := math.Sqrt(disc)
	t := c / (b + root)
	if b < 0 {
		t = (root - b) / -a
	}
	if !finite1(t) {
		return s.radialExact(p)
	}
	return t, true, nil
}

// radialSingularParameter 在设备空间求退化椭圆族的最小包含参数，不对不可逆矩阵求逆
// 入参: p 有限设备采样点
// 返回: float64 椭圆参数, bool 是否位于退化椭圆族内, error 参数超出有限范围错误
func (s *gradientSampler) radialSingularParameter(p Point) (float64, bool, error) {
	m := s.forward
	if m.A == 0 && m.C == 0 {
		if p.X != m.E {
			return 0, false, nil
		}
		if m.B == 0 && m.D == 0 {
			return 0, p.Y == m.F, nil
		}
	} else if m.B == 0 && m.D == 0 && p.Y != m.F {
		return 0, false, nil
	}
	x, y := gradientDifference(p.X, m.E), gradientDifference(p.Y, m.F)
	u, v := m.A, m.B
	if u == 0 && v == 0 {
		u, v = m.C, m.D
	}
	cross := new(big.Rat).Sub(new(big.Rat).Mul(x, new(big.Rat).SetFloat64(v)), new(big.Rat).Mul(y, new(big.Rat).SetFloat64(u)))
	if cross.Sign() != 0 {
		return 0, false, nil
	}
	a, b, coordinate := m.A, m.C, x
	if u == 0 {
		a, b, coordinate = m.B, m.D, y
	}
	aa, bb := new(big.Rat).SetFloat64(a), new(big.Rat).SetFloat64(b)
	d := new(big.Rat).Add(new(big.Rat).Mul(aa, gradientDifference(s.center.X, s.origin.X)), new(big.Rat).Mul(bb, gradientDifference(s.center.Y, s.origin.Y)))
	origin := new(big.Rat).Add(new(big.Rat).Mul(aa, new(big.Rat).SetFloat64(s.origin.X)), new(big.Rat).Mul(bb, new(big.Rat).SetFloat64(s.origin.Y)))
	q := new(big.Rat).Sub(coordinate, origin)
	rx := new(big.Rat).Mul(aa, new(big.Rat).SetFloat64(s.radius.X))
	ry := new(big.Rat).Mul(bb, new(big.Rat).SetFloat64(s.radius.Y))
	radius := new(big.Rat).Add(new(big.Rat).Mul(rx, rx), new(big.Rat).Mul(ry, ry))
	quadratic := new(big.Rat).Sub(new(big.Rat).Mul(d, d), radius)
	return gradientRadialRoot(quadratic, new(big.Rat).Mul(q, d), new(big.Rat).Mul(q, q))
}

// radialExact 精确建立二次不等式并求最小根，兼容零半径、切线和极端量级
// 入参: p 画刷局部采样点
// 返回: float64 椭圆参数, bool 是否存在包含点的椭圆, error 参数超出有限范围错误
func (s *gradientSampler) radialExact(p Point) (float64, bool, error) {
	d := [2]*big.Rat{gradientDifference(s.center.X, s.origin.X), gradientDifference(s.center.Y, s.origin.Y)}
	q := [2]*big.Rat{gradientDifference(p.X, s.origin.X), gradientDifference(p.Y, s.origin.Y)}
	r := [2]float64{s.radius.X, s.radius.Y}
	var fixed *big.Rat
	for i := range 2 {
		if r[i] != 0 {
			continue
		}
		if d[i].Sign() == 0 {
			if q[i].Sign() != 0 {
				return 0, false, nil
			}
			continue
		}
		t := new(big.Rat).Quo(q[i], d[i])
		if t.Sign() < 0 || fixed != nil && fixed.Cmp(t) != 0 {
			return 0, false, nil
		}
		fixed = t
	}
	if fixed != nil {
		for i := range 2 {
			if r[i] == 0 {
				continue
			}
			residual := new(big.Rat).Sub(q[i], new(big.Rat).Mul(fixed, d[i]))
			width := new(big.Rat).Mul(fixed, new(big.Rat).SetFloat64(r[i]))
			if new(big.Rat).Abs(residual).Cmp(width) > 0 {
				return 0, false, nil
			}
		}
		t, _ := fixed.Float64()
		return gradientRadialResult(t)
	}
	a, b, c := big.NewRat(-1, 1), new(big.Rat), new(big.Rat)
	for i := range 2 {
		if r[i] == 0 {
			continue
		}
		radius := new(big.Rat).SetFloat64(r[i])
		di, qi := new(big.Rat).Quo(d[i], radius), new(big.Rat).Quo(q[i], radius)
		a.Add(a, new(big.Rat).Mul(di, di))
		b.Add(b, new(big.Rat).Mul(qi, di))
		c.Add(c, new(big.Rat).Mul(qi, qi))
	}
	return gradientRadialRoot(a, b, c)
}

// coordinate 将设备位置映射到源图像像素坐标，平铺位置直接计算以避免累计取整误差
// 入参: point 设备位置, clip 是否裁去单图块外部
// 返回: Point 源像素坐标, bool 是否位于图块内, error 坐标范围错误
func (s *imageSampler) coordinate(point Point, clip bool) (Point, bool, error) {
	if !finite2(point.X, point.Y) {
		return Point{}, false, fmt.Errorf("%w: image device coordinates", ErrLimit)
	}
	p := s.inverse.Transform(point)
	u, visible, err := imageTileCoordinate(p.X, s.viewport.X, s.viewport.Width, s.filterX, clip, s.tile, s.tile == TileFlipX || s.tile == TileFlipXY)
	if err != nil || !visible {
		return Point{}, false, err
	}
	v, visible, err := imageTileCoordinate(p.Y, s.viewport.Y, s.viewport.Height, s.filterY, clip, s.tile, s.tile == TileFlipY || s.tile == TileFlipXY)
	if err != nil || !visible {
		return Point{}, false, err
	}
	p = Point{(s.viewbox.X + u*s.viewbox.Width) * (s.image.dpi.X / 96), (s.viewbox.Y + v*s.viewbox.Height) * (s.image.dpi.Y / 96)}
	if !finite2(p.X, p.Y) {
		return Point{}, false, fmt.Errorf("%w: image source coordinates", ErrLimit)
	}
	return p, true, nil
}

// sampleAt 分别判断当前覆盖位置和指定像素中心的颜色，供嵌套视觉图块保持设备采样相位
// 入参: point 当前设备位置, center 映射后的原设备像素中心
// 返回: renderColor 预乘颜色, error 采样或数值错误
func (s *imageSampler) sampleAt(point, center Point) (renderColor, error) {
	return s.sampleAtWith(point, center, &s.lastPoint, &s.lastColor, &s.lastValid, &s.jxr, false)
}

// sampleAtCached 使用工作Goroutine独占缓存执行并发安全采样，常规未平均路径零锁运行
// 入参: point 当前设备位置, center 映射后的原设备像素中心, cache 独占单点及行缓存, concurrent 是否处于多核并发阶段
// 返回: renderColor 预乘颜色, error 采样或数值错误
func (s *imageSampler) sampleAtCached(point, center Point, cache *imageSampleCache, concurrent bool) (renderColor, error) {
	if cache == nil {
		if concurrent {
			return s.sampleAtPooled(point, center)
		}
		return s.sampleAt(point, center)
	}
	if cache.sampler != s {
		cache.valid = false
		cache.sampler = s
	}
	return s.sampleAtWith(point, center, &cache.point, &cache.color, &cache.valid, &cache.jxr, concurrent)
}

// sampleAtPooled 在并发闭包未透传工作缓存时从采样器对象池复用单点及JPEG XR行缓存
// 入参: point 当前设备位置, center 映射后的原设备像素中心
// 返回: renderColor 预乘颜色, error 采样或数值错误
func (s *imageSampler) sampleAtPooled(point, center Point) (renderColor, error) {
	var cache *imageSampleCache
	if pooled, ok := s.cachePool.Get().(*imageSampleCache); ok && pooled != nil {
		cache = pooled
	} else {
		cache = &imageSampleCache{}
	}
	c, err := s.sampleAtCached(point, center, cache, true)
	s.cachePool.Put(cache)
	return c, err
}

// sampleAtWith 执行图像画刷覆盖判断、单点缓存查找及透明度调制
// 入参: point 当前设备位置, center 映射后的原设备像素中心, lastPoint 缓存坐标指针, lastColor 缓存颜色指针, lastValid 缓存有效标志指针, jxr 可选JPEG XR行缓存, concurrent 是否处于多核并发阶段
// 返回: renderColor 预乘颜色, error 采样或数值错误
func (s *imageSampler) sampleAtWith(point, center Point, lastPoint *Point, lastColor *renderColor, lastValid *bool, jxr *jxrRowCache, concurrent bool) (renderColor, error) {
	if !finite4(point.X, point.Y, center.X, center.Y) {
		return renderColor{}, fmt.Errorf("%w: image device coordinates", ErrLimit)
	}
	filtered := s.filterX || s.filterY
	if filtered {
		if err := s.imageFilterCharge(1); err != nil {
			return renderColor{}, err
		}
	}
	p, visible, err := s.coordinate(point, true)
	if err != nil || !visible {
		return renderColor{}, err
	}
	bounds := s.image.bounds()
	if !s.filterX && (p.X < 0 || p.X >= float64(bounds.Dx())) || !s.filterY && (p.Y < 0 || p.Y >= float64(bounds.Dy())) {
		return renderColor{}, nil
	}
	if center != point {
		p, _, err = s.coordinate(center, false)
		if err != nil {
			return renderColor{}, err
		}
	}
	c := *lastColor
	if !*lastValid || p != *lastPoint {
		if filtered {
			c, err = s.filteredColor(p)
		} else {
			c, err = s.bilinearWithCache(p, jxr)
		}
		if err != nil {
			return renderColor{}, err
		}
		*lastPoint, *lastColor, *lastValid = p, c, true
	}
	if s.space == renderSRGB && s.opacity == 1 && (c.a > 0 || c == (renderColor{})) {
		return c, nil
	}
	return renderColorModulate(c, s.opacity, 1)
}

// axisVisMask 计算轴对齐单轴单个输出像素内各子像素的可见性位掩模，全可见或全不可见区间仅检测两端点
// 入参: outCoord 输出像素坐标, samples 线性采样倍率, scale 子像素缩放倍率, a 逆变换线性项, e 逆变换平移项, origin 视口起点, size 视口长度, vbOrigin 视图框起点, vbSize 视图框长度, dpiScale 物理DPI缩放因子, maxPix 源图像轴像素上限, flip 是否交替镜像
// 返回: uint8 低samples位可见性掩模, error 坐标或相位溢出错误
func (s *imageSampler) axisVisMask(outCoord, samples int, scale, a, e, origin, size, vbOrigin, vbSize, dpiScale, maxPix float64, flip bool) (uint8, error) {
	fullMask := uint8((1 << uint(samples)) - 1)
	sub0 := (float64(outCoord*samples) + 0.5) / scale
	sub1 := (float64(outCoord*samples+samples-1) + 0.5) / scale
	u0 := (a*sub0 + e - origin) / size
	u1 := (a*sub1 + e - origin) / size
	if !finite2(u0, u1) {
		return 0, fmt.Errorf("%w: image tile coordinates", ErrLimit)
	}
	if s.tile == TileNone {
		if u0 < 0 && u1 < 0 || u0 >= 1 && u1 >= 1 {
			return 0, nil
		}
		if u0 >= 0 && u0 < 1 && u1 >= 0 && u1 < 1 {
			src0 := (vbOrigin + u0*vbSize) * dpiScale
			src1 := (vbOrigin + u1*vbSize) * dpiScale
			if !finite2(src0, src1) {
				return 0, fmt.Errorf("%w: image source coordinates", ErrLimit)
			}
			if src0 >= 0 && src0 < maxPix && src1 >= 0 && src1 < maxPix {
				return fullMask, nil
			}
			if src0 < 0 && src1 < 0 || src0 >= maxPix && src1 >= maxPix {
				return 0, nil
			}
		}
		var mask uint8
		for k := range samples {
			p := (float64(outCoord*samples+k) + 0.5) / scale
			u := (a*p + e - origin) / size
			if !finite1(u) {
				return 0, fmt.Errorf("%w: image tile coordinates", ErrLimit)
			}
			if u < 0 || u >= 1 {
				continue
			}
			src := (vbOrigin + u*vbSize) * dpiScale
			if !finite1(src) {
				return 0, fmt.Errorf("%w: image source coordinates", ErrLimit)
			}
			if src >= 0 && src < maxPix {
				mask |= 1 << uint(k)
			}
		}
		return mask, nil
	}
	if math.Abs(u0) >= 1<<52 || math.Abs(u1) >= 1<<52 {
		return 0, fmt.Errorf("%w: image tile phase precision", ErrLimit)
	}
	if vbOrigin >= 0 && vbSize >= 0 {
		lo := vbOrigin * dpiScale
		hi := (vbOrigin + vbSize) * dpiScale
		if finite2(lo, hi) && lo >= 0 && hi < maxPix {
			return fullMask, nil
		}
	}
	var mask uint8
	for k := range samples {
		p := (float64(outCoord*samples+k) + 0.5) / scale
		u := (a*p + e - origin) / size
		if !finite1(u) {
			return 0, fmt.Errorf("%w: image tile coordinates", ErrLimit)
		}
		if math.Abs(u) >= 1<<52 {
			return 0, fmt.Errorf("%w: image tile phase precision", ErrLimit)
		}
		frac := imageTileFraction(u, flip)
		src := (vbOrigin + frac*vbSize) * dpiScale
		if !finite1(src) {
			return 0, fmt.Errorf("%w: image source coordinates", ErrLimit)
		}
		if src >= 0 && src < maxPix {
			mask |= 1 << uint(k)
		}
	}
	return mask, nil
}

// axisVisMaskFiltered 计算轴对齐单轴在开启或关闭滤波时的子像素可见性位掩模
// 入参: outCoord 输出像素坐标, samples 线性采样倍率, scale 子像素缩放倍率, a 逆变换线性项, e 逆变换平移项, origin 视口起点, size 视口长度, vbOrigin 视图框起点, vbSize 视图框长度, dpiScale 物理DPI缩放因子, maxPix 源图像轴像素上限, filtered 该轴是否启用均值滤波, flip 是否交替镜像
// 返回: uint8 低samples位可见性掩模, error 坐标或相位溢出错误
func (s *imageSampler) axisVisMaskFiltered(outCoord, samples int, scale, a, e, origin, size, vbOrigin, vbSize, dpiScale, maxPix float64, filtered, flip bool) (uint8, error) {
	if !filtered {
		return s.axisVisMask(outCoord, samples, scale, a, e, origin, size, vbOrigin, vbSize, dpiScale, maxPix, flip)
	}
	fullMask := uint8((1 << uint(samples)) - 1)
	if s.tile != TileNone {
		if !finite1(vbOrigin * dpiScale) {
			return 0, fmt.Errorf("%w: image source coordinates", ErrLimit)
		}
		return fullMask, nil
	}
	if size == 0 {
		return 0, nil
	}
	sub0 := (float64(outCoord*samples) + 0.5) / scale
	sub1 := (float64(outCoord*samples+samples-1) + 0.5) / scale
	v0 := a*sub0 + e
	v1 := a*sub1 + e
	hi := origin + size
	if finite2(v0, v1) {
		if v0 >= origin && v0 < hi && v1 >= origin && v1 < hi {
			if !finite1(vbOrigin * dpiScale) {
				return 0, fmt.Errorf("%w: image source coordinates", ErrLimit)
			}
			return fullMask, nil
		}
		if (v0 < origin && v1 < origin) || (v0 >= hi && v1 >= hi) {
			return 0, nil
		}
	}
	var mask uint8
	for k := range samples {
		p := (float64(outCoord*samples+k) + 0.5) / scale
		v := a*p + e
		if v >= origin && v < hi {
			mask |= 1 << uint(k)
		}
	}
	if mask != 0 && !finite1(vbOrigin*dpiScale) {
		return 0, fmt.Errorf("%w: image source coordinates", ErrLimit)
	}
	return mask, nil
}

// filteredModulatedColor 读取滤波缓存均值并施加画刷不透明度调制
// 入参: srcPoint 像素中心映射后的源图像坐标
// 返回: renderColor 已调制的预乘颜色, error 缓存构建或颜色错误
func (s *imageSampler) filteredModulatedColor(srcPoint Point) (renderColor, error) {
	c, err := s.filteredColor(srcPoint)
	if err != nil {
		return renderColor{}, err
	}
	if s.space == renderSRGB && s.opacity == 1 && (c.a > 0 || c == (renderColor{})) {
		return c, nil
	}
	return renderColorModulate(c, s.opacity, 1)
}

// sampleFilteredOutputPixelRotated 对旋转或错切滤波图像的单个输出像素判定掩模内可见子像素并仅采样一次中心颜色
// 入参: outX 输出像素横坐标, outY 输出像素纵坐标, samples 线性采样倍率, scale 子像素缩放倍率, cellMask 当前输出像素的覆盖子像素位图
// 返回: renderColor 输出像素中心滤波颜色, uint64 覆盖与可见子像素交集位图, error 坐标、相位或颜色错误
func (s *imageSampler) sampleFilteredOutputPixelRotated(outX, outY, samples int, scale float64, cellMask uint64) (renderColor, uint64, error) {
	if cellMask == 0 {
		return renderColor{}, 0, nil
	}
	var fullMask uint64
	if samples == 8 {
		fullMask = ^uint64(0)
	} else {
		fullMask = (uint64(1) << uint(samples*samples)) - 1
	}
	var bm uint64
	fastResolved := false
	if cellMask == fullMask && s.tile == TileNone {
		if (!s.filterX || s.viewport.Width != 0) && (!s.filterY || s.viewport.Height != 0) {
			px0 := (float64(outX*samples) + 0.5) / scale
			px1 := (float64(outX*samples+samples-1) + 0.5) / scale
			py0 := (float64(outY*samples) + 0.5) / scale
			py1 := (float64(outY*samples+samples-1) + 0.5) / scale
			corners := [4]Point{{px0, py0}, {px1, py0}, {px0, py1}, {px1, py1}}
			allIn := true
			allXLo, allXHi, allYLo, allYHi := true, true, true, true
			allInVP := true
			allSrcXLo, allSrcXHi, allSrcYLo, allSrcYHi := true, true, true, true
			vx0, vx1 := s.viewport.X, s.viewport.X+s.viewport.Width
			vy0, vy1 := s.viewport.Y, s.viewport.Y+s.viewport.Height
			cornersOK := true
			for _, pt := range corners {
				tp := s.inverse.Transform(pt)
				if !finite2(tp.X, tp.Y) {
					cornersOK = false
					break
				}
				if tp.X >= vx0 {
					allXLo = false
				}
				if tp.X < vx1 {
					allXHi = false
				}
				if tp.Y >= vy0 {
					allYLo = false
				}
				if tp.Y < vy1 {
					allYHi = false
				}
				inX := tp.X >= vx0 && tp.X < vx1
				inY := tp.Y >= vy0 && tp.Y < vy1
				if !inX || !inY {
					allIn = false
					allInVP = false
					continue
				}
				var srcX, srcY float64
				if s.filterX {
					srcX = s.viewbox.X * s.dpiScaleX
				} else {
					u := (tp.X - s.viewport.X) / s.viewport.Width
					if !finite1(u) {
						cornersOK = false
						break
					}
					srcX = (s.viewbox.X + u*s.viewbox.Width) * s.dpiScaleX
				}
				if s.filterY {
					srcY = s.viewbox.Y * s.dpiScaleY
				} else {
					v := (tp.Y - s.viewport.Y) / s.viewport.Height
					if !finite1(v) {
						cornersOK = false
						break
					}
					srcY = (s.viewbox.Y + v*s.viewbox.Height) * s.dpiScaleY
				}
				if !finite2(srcX, srcY) {
					cornersOK = false
					break
				}
				if !s.filterX {
					if srcX >= 0 {
						allSrcXLo = false
					}
					if srcX < s.dxF {
						allSrcXHi = false
					}
					if srcX < 0 || srcX >= s.dxF {
						allIn = false
					}
				}
				if !s.filterY {
					if srcY >= 0 {
						allSrcYLo = false
					}
					if srcY < s.dyF {
						allSrcYHi = false
					}
					if srcY < 0 || srcY >= s.dyF {
						allIn = false
					}
				}
			}
			if cornersOK {
				if allIn {
					bm = fullMask
					fastResolved = true
				} else if allXLo || allXHi || allYLo || allYHi || allInVP && ((!s.filterX && (allSrcXLo || allSrcXHi)) || (!s.filterY && (allSrcYLo || allSrcYHi))) {
					return renderColor{}, 0, nil
				}
			}
		} else {
			return renderColor{}, 0, nil
		}
	}
	if !fastResolved {
		shift := uint(bits.TrailingZeros(uint(samples)))
		subMask := samples - 1
		m := cellMask
		for m != 0 {
			idx := bits.TrailingZeros64(m)
			m &= m - 1
			sx := idx & subMask
			sy := idx >> shift
			px := (float64(outX*samples+sx) + 0.5) / scale
			py := (float64(outY*samples+sy) + 0.5) / scale
			p, visible, err := s.coordinate(Point{px, py}, true)
			if err != nil {
				return renderColor{}, 0, err
			}
			if visible && (s.filterX || p.X >= 0 && p.X < s.dxF) && (s.filterY || p.Y >= 0 && p.Y < s.dyF) {
				bm |= uint64(1) << uint(idx)
			}
		}
	}
	if bm == 0 {
		return renderColor{}, 0, nil
	}
	center := Point{float64(outX) + 0.5, float64(outY) + 0.5}
	pCenter, _, err := s.coordinate(center, false)
	if err != nil {
		return renderColor{}, 0, err
	}
	fg, err := s.filteredModulatedColor(pCenter)
	if err != nil {
		return renderColor{}, 0, err
	}
	return fg, bm, nil
}

// directRowPixel 从直接源像素行切片读取单个像素的预乘sRGB颜色，逐比特等价于pixelColorWithCache
// 入参: row 源像素行切片, x 源行内列索引
// 返回: renderColor 预乘sRGB颜色
func (s *imageSampler) directRowPixel(row []byte, x int) renderColor {
	switch s.directKind {
	case imageDirectNRGBA:
		i := x * 4
		a := row[i+3]
		if a == 0 {
			return renderColor{}
		}
		if a == 255 {
			return renderColor{imageByteToUnit[row[i]], imageByteToUnit[row[i+1]], imageByteToUnit[row[i+2]], 1}
		}
		av := imageByteToUnit[a]
		return renderColor{imageByteToUnit[row[i]] * av, imageByteToUnit[row[i+1]] * av, imageByteToUnit[row[i+2]] * av, av}
	case imageDirectRGBA:
		i := x * 4
		a := row[i+3]
		if a == 0 {
			return renderColor{}
		}
		if a == 255 {
			return renderColor{imageByteToUnit[row[i]], imageByteToUnit[row[i+1]], imageByteToUnit[row[i+2]], 1}
		}
		av := imageByteToUnit[a]
		a16 := uint32(a) * 257
		r := float64(uint16(uint32(row[i])*257*65535/a16)) / 65535
		g := float64(uint16(uint32(row[i+1])*257*65535/a16)) / 65535
		b := float64(uint16(uint32(row[i+2])*257*65535/a16)) / 65535
		return renderColor{r * av, g * av, b * av, av}
	default:
		v := imageByteToUnit[row[x]]
		return renderColor{v, v, v, 1}
	}
}

// bilinearDirectRow 在已定位的两条源像素行上执行双线性插值，严格保持与bilinearWithCache相同的浮点求值顺序
// 入参: row0 上源行字节切片, row1 下源行字节切片, srcCX 源横坐标, ty 纵向插值权重, wy0 上行权重(1-ty), wy1 下行权重(ty)
// 返回: renderColor 插值后的预乘sRGB颜色
func (s *imageSampler) bilinearDirectRow(row0, row1 []byte, srcCX, ty, wy0, wy1 float64) renderColor {
	x := max(0, min(s.dxF-1, srcCX-0.5))
	x0 := int(math.Floor(x))
	tx := x - float64(x0)
	if tx == 0 && ty == 0 {
		c := s.directRowPixel(row0, x0)
		c.a = colorClamp(c.a)
		return c
	}
	x1 := min(x0+1, s.dx-1)
	if ty == 0 {
		c0 := s.directRowPixel(row0, x0)
		c1 := s.directRowPixel(row0, x1)
		w0 := 1 - tx
		return renderColor{c0.r*w0 + c1.r*tx, c0.g*w0 + c1.g*tx, c0.b*w0 + c1.b*tx, colorClamp(c0.a*w0 + c1.a*tx)}
	}
	if tx == 0 {
		c0 := s.directRowPixel(row0, x0)
		c1 := s.directRowPixel(row1, x0)
		return renderColor{c0.r*wy0 + c1.r*ty, c0.g*wy0 + c1.g*ty, c0.b*wy0 + c1.b*ty, colorClamp(c0.a*wy0 + c1.a*ty)}
	}
	wx0, wx1 := 1-tx, tx
	c00 := s.directRowPixel(row0, x0)
	c10 := s.directRowPixel(row0, x1)
	c01 := s.directRowPixel(row1, x0)
	c11 := s.directRowPixel(row1, x1)
	w00, w10, w01, w11 := wx0*wy0, wx1*wy0, wx0*wy1, wx1*wy1
	return renderColor{
		((c00.r*w00 + c10.r*w10) + c01.r*w01) + c11.r*w11,
		((c00.g*w00 + c10.g*w10) + c01.g*w01) + c11.g*w11,
		((c00.b*w00 + c10.b*w10) + c01.b*w01) + c11.b*w11,
		colorClamp(((c00.a*w00 + c10.a*w10) + c01.a*w01) + c11.a*w11),
	}
}

// sampleCenterRowAxisAligned 对轴对齐无过滤图像整行连续采样输出像素中心颜色及各列子像素可见性掩模
// 入参: outY 输出像素纵坐标, outX0 起始输出像素横坐标, outX1 结束输出像素横坐标, samples 线性采样倍率, scale 子像素缩放倍率, activeCols 相对outX0需采样的输出列位图, colors 长度不小于列数的输出颜色切片, xMasks 长度不小于列数的输出列可见性掩模切片, jxr 工作Goroutine独占JPEG XR行缓存
// 返回: uint8 当前输出行纵轴子像素可见性掩模, bool 整行是否存在任意可见像素, error 坐标、相位或颜色错误
func (s *imageSampler) sampleCenterRowAxisAligned(outY, outX0, outX1, samples int, scale float64, activeCols uint32, colors []renderColor, xMasks []uint8, jxr *jxrRowCache) (uint8, bool, error) {
	colCount := outX1 - outX0
	if colCount <= 0 || activeCols == 0 {
		return 0, false, nil
	}
	if colCount > 32 || len(colors) < colCount || len(xMasks) < colCount {
		return 0, false, fmt.Errorf("%w: image row block width", ErrInvalid)
	}
	firstCol := bits.TrailingZeros32(activeCols)
	lastCol := 31 - bits.LeadingZeros32(activeCols)
	if lastCol >= colCount {
		lastCol = colCount - 1
	}
	pxLo := (float64((outX0+firstCol)*samples) + 0.5) / scale
	pxHi := (float64((outX0+lastCol+1)*samples-1) + 0.5) / scale
	uLo := (s.inverse.A*pxLo + s.inverse.E - s.viewport.X) / s.viewport.Width
	uHi := (s.inverse.A*pxHi + s.inverse.E - s.viewport.X) / s.viewport.Width
	if !finite2(uLo, uHi) {
		return 0, false, fmt.Errorf("%w: image tile coordinates", ErrLimit)
	}
	if s.tile != TileNone && (math.Abs(uLo) >= 1<<52 || math.Abs(uHi) >= 1<<52) {
		return 0, false, fmt.Errorf("%w: image tile phase precision", ErrLimit)
	}
	yMask, err := s.axisVisMask(outY, samples, scale, s.inverse.D, s.inverse.F, s.viewport.Y, s.viewport.Height, s.viewbox.Y, s.viewbox.Height, s.dpiScaleY, s.dyF, s.flipY)
	if err != nil || yMask == 0 {
		return 0, false, err
	}
	cy := float64(outY) + 0.5
	vCenter, _, err := imageTileCoordinate(s.inverse.D*cy+s.inverse.F, s.viewport.Y, s.viewport.Height, false, false, s.tile, s.flipY)
	if err != nil {
		return 0, false, err
	}
	srcCY := (s.viewbox.Y + vCenter*s.viewbox.Height) * s.dpiScaleY
	if !finite1(srcCY) {
		return 0, false, fmt.Errorf("%w: image source coordinates", ErrLimit)
	}
	var row0, row1 []byte
	var ty, wy0, wy1 float64
	useDirect := s.directKind != imageDirectNone && s.convert == nil
	if useDirect {
		sy := max(0, min(s.dyF-1, srcCY-0.5))
		y0 := int(math.Floor(sy))
		ty = sy - float64(y0)
		y1 := min(y0+1, s.dy-1)
		wy0, wy1 = 1-ty, ty
		switch s.directKind {
		case imageDirectNRGBA:
			row0 = s.nrgbaSrc.Pix[y0*s.nrgbaSrc.Stride : y0*s.nrgbaSrc.Stride+s.dx*4]
			row1 = s.nrgbaSrc.Pix[y1*s.nrgbaSrc.Stride : y1*s.nrgbaSrc.Stride+s.dx*4]
		case imageDirectRGBA:
			row0 = s.rgbaSrc.Pix[y0*s.rgbaSrc.Stride : y0*s.rgbaSrc.Stride+s.dx*4]
			row1 = s.rgbaSrc.Pix[y1*s.rgbaSrc.Stride : y1*s.rgbaSrc.Stride+s.dx*4]
		case imageDirectGray:
			row0 = s.graySrc.Pix[y0*s.graySrc.Stride : y0*s.graySrc.Stride+s.dx]
			row1 = s.graySrc.Pix[y1*s.graySrc.Stride : y1*s.graySrc.Stride+s.dx]
		}
	}
	noModulate := s.space == renderSRGB && s.opacity == 1
	anyVis := false
	if useDirect && s.directKind == imageDirectNRGBA {
		var srcCXs [32]float64
		var validMask uint32
		for col := range colCount {
			if activeCols&(uint32(1)<<uint(col)) == 0 {
				xMasks[col] = 0
				continue
			}
			outX := outX0 + col
			xm, err := s.axisVisMask(outX, samples, scale, s.inverse.A, s.inverse.E, s.viewport.X, s.viewport.Width, s.viewbox.X, s.viewbox.Width, s.dpiScaleX, s.dxF, s.flipX)
			if err != nil {
				return 0, false, err
			}
			xMasks[col] = xm
			if xm == 0 {
				continue
			}
			anyVis = true
			cx := float64(outX) + 0.5
			uCenter, _, err := imageTileCoordinate(s.inverse.A*cx+s.inverse.E, s.viewport.X, s.viewport.Width, false, false, s.tile, s.flipX)
			if err != nil {
				return 0, false, err
			}
			srcCX := (s.viewbox.X + uCenter*s.viewbox.Width) * s.dpiScaleX
			if !finite1(srcCX) {
				return 0, false, fmt.Errorf("%w: image source coordinates", ErrLimit)
			}
			srcCXs[col] = srcCX
			validMask |= uint32(1) << uint(col)
		}
		if validMask != 0 {
			bilinearNRGBARowSRGB(colors, row0, row1, srcCXs[:colCount], validMask, s.dx, ty, wy0, wy1)
			if !noModulate {
				rem := validMask
				for rem != 0 {
					col := bits.TrailingZeros32(rem)
					rem &= rem - 1
					c, err := renderColorModulate(colors[col], s.opacity, 1)
					if err != nil {
						return 0, false, err
					}
					colors[col] = c
				}
			}
		}
		return yMask, anyVis, nil
	}
	for col := range colCount {
		if activeCols&(uint32(1)<<uint(col)) == 0 {
			xMasks[col] = 0
			continue
		}
		outX := outX0 + col
		xm, err := s.axisVisMask(outX, samples, scale, s.inverse.A, s.inverse.E, s.viewport.X, s.viewport.Width, s.viewbox.X, s.viewbox.Width, s.dpiScaleX, s.dxF, s.flipX)
		if err != nil {
			return 0, false, err
		}
		xMasks[col] = xm
		if xm == 0 {
			continue
		}
		anyVis = true
		cx := float64(outX) + 0.5
		uCenter, _, err := imageTileCoordinate(s.inverse.A*cx+s.inverse.E, s.viewport.X, s.viewport.Width, false, false, s.tile, s.flipX)
		if err != nil {
			return 0, false, err
		}
		srcCX := (s.viewbox.X + uCenter*s.viewbox.Width) * s.dpiScaleX
		if !finite1(srcCX) {
			return 0, false, fmt.Errorf("%w: image source coordinates", ErrLimit)
		}
		var c renderColor
		if useDirect {
			c = s.bilinearDirectRow(row0, row1, srcCX, ty, wy0, wy1)
		} else {
			c, err = s.bilinearWithCache(Point{srcCX, srcCY}, jxr)
			if err != nil {
				return 0, false, err
			}
		}
		if !(noModulate && (c.a > 0 || c == (renderColor{}))) {
			c, err = renderColorModulate(c, s.opacity, 1)
			if err != nil {
				return 0, false, err
			}
		}
		colors[col] = c
	}
	return yMask, anyVis, nil
}

// sampleOutputPixelRotated 对旋转或错切无过滤图像的单个输出像素判定子像素可见性并共享一次中心双线性采样
// 入参: outX 输出像素横坐标, outY 输出像素纵坐标, samples 线性采样倍率(2/4/8), scale 子像素缩放倍率, jxr 工作Goroutine独占JPEG XR行缓存
// 返回: renderColor 输出像素中心颜色, uint64 按sy*samples+sx排布的子像素可见性位图, bool 是否全部子像素可见, bool 是否存在任意可见子像素, error 坐标、相位或颜色错误
func (s *imageSampler) sampleOutputPixelRotated(outX, outY, samples int, scale float64, jxr *jxrRowCache) (renderColor, uint64, bool, bool, error) {
	allVis := false
	anyVis := false
	var visMask uint64
	if s.tile == TileNone {
		px0 := (float64(outX*samples) + 0.5) / scale
		px1 := (float64(outX*samples+samples-1) + 0.5) / scale
		py0 := (float64(outY*samples) + 0.5) / scale
		py1 := (float64(outY*samples+samples-1) + 0.5) / scale
		corners := [4]Point{{px0, py0}, {px1, py0}, {px0, py1}, {px1, py1}}
		allIn := true
		allULo, allUHi, allVLo, allVHi := true, true, true, true
		allInUV := true
		allXLo, allXHi, allYLo, allYHi := true, true, true, true
		for _, pt := range corners {
			tp := s.inverse.Transform(pt)
			u := (tp.X - s.viewport.X) / s.viewport.Width
			v := (tp.Y - s.viewport.Y) / s.viewport.Height
			if !finite2(u, v) {
				return renderColor{}, 0, false, false, fmt.Errorf("%w: image tile coordinates", ErrLimit)
			}
			if u >= 0 {
				allULo = false
			}
			if u < 1 {
				allUHi = false
			}
			if v >= 0 {
				allVLo = false
			}
			if v < 1 {
				allVHi = false
			}
			if u < 0 || u >= 1 || v < 0 || v >= 1 {
				allIn = false
				allInUV = false
				continue
			}
			srcX := (s.viewbox.X + u*s.viewbox.Width) * s.dpiScaleX
			srcY := (s.viewbox.Y + v*s.viewbox.Height) * s.dpiScaleY
			if !finite2(srcX, srcY) {
				return renderColor{}, 0, false, false, fmt.Errorf("%w: image source coordinates", ErrLimit)
			}
			if srcX >= 0 {
				allXLo = false
			}
			if srcX < s.dxF {
				allXHi = false
			}
			if srcY >= 0 {
				allYLo = false
			}
			if srcY < s.dyF {
				allYHi = false
			}
			if srcX < 0 || srcX >= s.dxF || srcY < 0 || srcY >= s.dyF {
				allIn = false
			}
		}
		if allIn {
			allVis = true
			anyVis = true
		} else if allULo || allUHi || allVLo || allVHi || allInUV && (allXLo || allXHi || allYLo || allYHi) {
			return renderColor{}, 0, false, false, nil
		}
	}
	if !allVis {
		for sy := range samples {
			py := (float64(outY*samples+sy) + 0.5) / scale
			for sx := range samples {
				px := (float64(outX*samples+sx) + 0.5) / scale
				p, visible, err := s.coordinate(Point{px, py}, true)
				if err != nil {
					return renderColor{}, 0, false, false, err
				}
				if visible && p.X >= 0 && p.X < s.dxF && p.Y >= 0 && p.Y < s.dyF {
					visMask |= 1 << uint(sy*samples+sx)
				}
			}
		}
		if visMask == 0 {
			return renderColor{}, 0, false, false, nil
		}
		anyVis = true
		if samples == 8 && visMask == ^uint64(0) || samples < 8 && visMask == (uint64(1)<<uint(samples*samples))-1 {
			allVis = true
		}
	}
	center := Point{float64(outX) + 0.5, float64(outY) + 0.5}
	pCenter, _, err := s.coordinate(center, false)
	if err != nil {
		return renderColor{}, 0, false, false, err
	}
	c, err := s.bilinearWithCache(pCenter, jxr)
	if err != nil {
		return renderColor{}, 0, false, false, err
	}
	if !(s.space == renderSRGB && s.opacity == 1 && (c.a > 0 || c == (renderColor{}))) {
		c, err = renderColorModulate(c, s.opacity, 1)
		if err != nil {
			return renderColor{}, 0, false, false, err
		}
	}
	return c, visMask, allVis, anyVis, nil
}

// bilinearWithCache 对源像素中心作预乘双线性插值，JPEG XR源可复用工作Goroutine滑动行缓存
// 入参: point 已换算物理分辨率的源像素坐标, jxrCache 可选JPEG XR两行滑动缓存
// 返回: renderColor 插值颜色, error 颜色转换错误
func (s *imageSampler) bilinearWithCache(point Point, jxrCache *jxrRowCache) (renderColor, error) {
	bounds := s.image.bounds()
	dx, dy := bounds.Dx(), bounds.Dy()
	x := max(0, min(float64(dx-1), point.X-0.5))
	y := max(0, min(float64(dy-1), point.Y-0.5))
	x0, y0 := int(math.Floor(x)), int(math.Floor(y))
	tx, ty := x-float64(x0), y-float64(y0)
	if tx == 0 && ty == 0 {
		c, err := s.pixelColorWithCache(bounds.Min.X+x0, bounds.Min.Y+y0, jxrCache)
		if err != nil {
			return renderColor{}, err
		}
		c.a = colorClamp(c.a)
		return c, nil
	}
	x1, y1 := min(x0+1, dx-1), min(y0+1, dy-1)
	if ty == 0 {
		c0, err := s.pixelColorWithCache(bounds.Min.X+x0, bounds.Min.Y+y0, jxrCache)
		if err != nil {
			return renderColor{}, err
		}
		c1, err := s.pixelColorWithCache(bounds.Min.X+x1, bounds.Min.Y+y0, jxrCache)
		if err != nil {
			return renderColor{}, err
		}
		w0 := 1 - tx
		return renderColor{c0.r*w0 + c1.r*tx, c0.g*w0 + c1.g*tx, c0.b*w0 + c1.b*tx, colorClamp(c0.a*w0 + c1.a*tx)}, nil
	}
	if tx == 0 {
		c0, err := s.pixelColorWithCache(bounds.Min.X+x0, bounds.Min.Y+y0, jxrCache)
		if err != nil {
			return renderColor{}, err
		}
		c1, err := s.pixelColorWithCache(bounds.Min.X+x0, bounds.Min.Y+y1, jxrCache)
		if err != nil {
			return renderColor{}, err
		}
		w0 := 1 - ty
		return renderColor{c0.r*w0 + c1.r*ty, c0.g*w0 + c1.g*ty, c0.b*w0 + c1.b*ty, colorClamp(c0.a*w0 + c1.a*ty)}, nil
	}
	wx0, wx1 := 1-tx, tx
	wy0, wy1 := 1-ty, ty
	c00, err := s.pixelColorWithCache(bounds.Min.X+x0, bounds.Min.Y+y0, jxrCache)
	if err != nil {
		return renderColor{}, err
	}
	c10, err := s.pixelColorWithCache(bounds.Min.X+x1, bounds.Min.Y+y0, jxrCache)
	if err != nil {
		return renderColor{}, err
	}
	c01, err := s.pixelColorWithCache(bounds.Min.X+x0, bounds.Min.Y+y1, jxrCache)
	if err != nil {
		return renderColor{}, err
	}
	c11, err := s.pixelColorWithCache(bounds.Min.X+x1, bounds.Min.Y+y1, jxrCache)
	if err != nil {
		return renderColor{}, err
	}
	w00, w10, w01, w11 := wx0*wy0, wx1*wy0, wx0*wy1, wx1*wy1
	var result renderColor
	result.r = ((c00.r*w00 + c10.r*w10) + c01.r*w01) + c11.r*w11
	result.g = ((c00.g*w00 + c10.g*w10) + c01.g*w01) + c11.g*w11
	result.b = ((c00.b*w00 + c10.b*w10) + c01.b*w01) + c11.b*w11
	result.a = colorClamp(((c00.a*w00 + c10.a*w10) + c01.a*w01) + c11.a*w11)
	return result, nil
}

// sampleSourceComponents 读取源像素原生分量并完成JXR、CICP、PNG gAMA/cHRM及无ICC sYCC前置预处理
// 入参: x 源横坐标, y 源纵坐标, jxrCache 可选JPEG XR滑动行缓存
// 返回: [iccMaxChannels]float64 分量数组, float64 有限透明度, int 有效通道数, bool 分量是否已线性化为scRGB, bool 是否已由JXR线性读取器完成色彩转换, error 读取或非有限错误
func (s *imageSampler) sampleSourceComponents(x, y int, jxrCache *jxrRowCache) ([iccMaxChannels]float64, float64, int, bool, bool, error) {
	var components [iccMaxChannels]float64
	alpha, channels, jxrLinear, colorLinear := 1.0, imageColorChannels(s.image), false, false
	if source := s.image.jxr; source != nil {
		ctx := s.context()
		var err error
		if jxrCache != nil && source.direct == nil {
			alpha, err = jxrCache.sample(ctx, source, x, y, components[:], s.jxrMode, s.jxrKey)
		} else {
			switch s.jxrMode {
			case jxrSampleLinear:
				alpha, err = source.sampleLinear(ctx, x, y, components[:], s.jxrKey)
			case jxrSampleRGB:
				alpha, err = source.sampleRGB(ctx, x, y, components[:])
			default:
				alpha, err = source.sample(ctx, x, y, components[:])
			}
		}
		if err != nil {
			return components, 0, 0, false, false, err
		}
		if s.jxrMode == jxrSampleLinear {
			jxrLinear = true
			channels = 3
		} else if s.jxrMode == jxrSampleRGB {
			channels = 3
		}
	} else if source := s.image.native; source != nil {
		if source.channels < 1 || source.channels > len(components) {
			return components, 0, 0, false, false, fmt.Errorf("%w: image source channels", ErrUnsupported)
		}
		stride := source.channels
		if source.alpha {
			stride++
		}
		at := ((y-source.bounds.Min.Y)*source.bounds.Dx() + x - source.bounds.Min.X) * stride
		if source.floating != nil {
			copy(components[:], source.floating[at:at+source.channels])
			if source.alpha {
				alpha = source.floating[at+source.channels]
			}
		} else {
			for axis := range source.channels {
				components[axis] = float64(source.values[at+axis]) / 65535
			}
			if source.alpha {
				alpha = float64(source.values[at+source.channels]) / 65535
			}
		}
	} else if source, ok := s.image.pixels.(*image.CMYK); ok {
		value := source.CMYKAt(x, y)
		components[0], components[1], components[2], components[3] = float64(value.C)/255, float64(value.M)/255, float64(value.Y)/255, float64(value.K)/255
	} else {
		value := imagePixel(s.image.pixels, x, y)
		components[0], components[1], components[2] = float64(value.R)/65535, float64(value.G)/65535, float64(value.B)/65535
		alpha = float64(value.A) / 65535
	}
	if !finite1(alpha) {
		return components, 0, 0, false, false, fmt.Errorf("%w: non-finite raster alpha interpretation", ErrUnsupported)
	}
	if alpha == 0 {
		return components, 0, channels, false, jxrLinear, nil
	}
	if s.alphaOnly && s.convert == nil {
		return components, colorClamp(alpha), channels, false, jxrLinear, nil
	}
	if s.image.native != nil && s.image.native.floating != nil || s.image.jxr != nil && s.image.linear {
		for i := range channels {
			if !finite1(components[i]) {
				return components, 0, 0, false, false, fmt.Errorf("%w: non-finite raster color interpretation", ErrUnsupported)
			}
		}
	}
	if !jxrLinear && s.image.transform == nil && s.image.selectedProfile == nil {
		if s.cicp != nil {
			rgb := s.cicp.toLinearSRGB(components[0], components[1], components[2], channels == 1)
			components[0], components[1], components[2] = rgb[0], rgb[1], rgb[2]
			colorLinear = true
			channels = 3
		} else if s.image.jxr != nil && s.jxrMode == jxrSampleRGB {
			components[0] = renderSignedSRGBToLinear(components[0])
			components[1] = renderSignedSRGBToLinear(components[1])
			components[2] = renderSignedSRGBToLinear(components[2])
			colorLinear = true
			channels = 3
		}
	}
	if channels == 1 && s.image.transform == nil && s.image.selectedProfile == nil {
		components[1], components[2] = components[0], components[0]
	}
	return components, alpha, channels, s.image.linear || jxrLinear || colorLinear, jxrLinear, nil
}

// initGrayLUT 为带固定ICC或CICP变换的八位灰度图像惰性构建256项合成空间只读查找表
func (s *imageSampler) initGrayLUT() {
	s.grayLUTOnce.Do(func() {
		var lut [256]renderColor
		for v := range 256 {
			var comps [iccMaxChannels]float64
			comps[0] = imageByteToUnit[v]
			if s.image.transform != nil {
				if !imageProfileCompatible(s.image, s.image.transform) {
					return
				}
				input := comps[:s.image.transform.inputChannels()]
				if len(input) == 3 {
					input[1], input[2] = input[0], input[0]
				}
				if s.image.transform.pipeline != nil && !s.image.transform.pipeline.floating && imageRejectClampedLUT(s.image, input) {
					return
				}
				rgb, err := s.image.transform.linearRGB(input, imageUseExtendedTRC(s.image, s.jxrMode))
				if err != nil {
					return
				}
				c, err := imageRGBToRenderColor(rgb[0], rgb[1], rgb[2], 1, ColorScRGB, s.space, s.toneMapPeak)
				if err != nil {
					return
				}
				lut[v] = c
				continue
			}
			rgb := s.cicp.toLinearSRGB(comps[0], comps[0], comps[0], true)
			c, err := imageRGBToRenderColor(rgb[0], rgb[1], rgb[2], 1, ColorScRGB, s.space, s.toneMapPeak)
			if err != nil {
				return
			}
			lut[v] = c
		}
		s.grayLUT = lut
		s.grayLUTReady = true
	})
}

// pixelColorWithCache 在原生通道上执行颜色转换并预乘透明度，支持JPEG XR滑动行缓存、CICP、gAMA/cHRM与常见格式零分配快路径
// 入参: x 源横坐标, y 源纵坐标, jxrCache 可选JPEG XR滑动行缓存
// 返回: renderColor 合成空间颜色, error 颜色或通道错误
func (s *imageSampler) pixelColorWithCache(x, y int, jxrCache *jxrRowCache) (renderColor, error) {
	if (s.image.jxr == nil || s.image.jxr.direct != nil) && s.image.native == nil && s.convert == nil && (s.space == renderSRGB || s.space == renderScRGB) {
		if s.image.transform == nil && s.cicp == nil && s.toneMapPeak == 0 && !s.image.linear {
			switch src := s.image.pixels.(type) {
			case *image.NRGBA:
				if x < src.Rect.Min.X || x >= src.Rect.Max.X || y < src.Rect.Min.Y || y >= src.Rect.Max.Y {
					return renderColor{}, nil
				}
				i := (y-src.Rect.Min.Y)*src.Stride + (x-src.Rect.Min.X)*4
				a := src.Pix[i+3]
				if a == 0 {
					return renderColor{}, nil
				}
				if s.alphaOnly {
					return renderColor{a: imageByteToUnit[a]}, nil
				}
				if s.space == renderScRGB {
					av := imageByteToUnit[a]
					return renderColor{srgbByteToLinear[src.Pix[i]] * av, srgbByteToLinear[src.Pix[i+1]] * av, srgbByteToLinear[src.Pix[i+2]] * av, av}, nil
				}
				r, g, b, av := imageByteToUnit[src.Pix[i]], imageByteToUnit[src.Pix[i+1]], imageByteToUnit[src.Pix[i+2]], imageByteToUnit[a]
				return renderColor{r * av, g * av, b * av, av}, nil
			case *image.NRGBA64:
				if x < src.Rect.Min.X || x >= src.Rect.Max.X || y < src.Rect.Min.Y || y >= src.Rect.Max.Y {
					return renderColor{}, nil
				}
				i := (y-src.Rect.Min.Y)*src.Stride + (x-src.Rect.Min.X)*8
				a := binary.BigEndian.Uint16(src.Pix[i+6:])
				if a == 0 {
					return renderColor{}, nil
				}
				av := float64(a) / 65535
				if s.alphaOnly {
					return renderColor{a: av}, nil
				}
				r := float64(binary.BigEndian.Uint16(src.Pix[i:])) / 65535
				g := float64(binary.BigEndian.Uint16(src.Pix[i+2:])) / 65535
				b := float64(binary.BigEndian.Uint16(src.Pix[i+4:])) / 65535
				if s.space == renderScRGB {
					r = renderSRGBToLinear(r)
					g = renderSRGBToLinear(g)
					b = renderSRGBToLinear(b)
				}
				return renderColor{r * av, g * av, b * av, av}, nil
			case *image.RGBA:
				if x < src.Rect.Min.X || x >= src.Rect.Max.X || y < src.Rect.Min.Y || y >= src.Rect.Max.Y {
					return renderColor{}, nil
				}
				i := (y-src.Rect.Min.Y)*src.Stride + (x-src.Rect.Min.X)*4
				a := src.Pix[i+3]
				if a == 0 {
					return renderColor{}, nil
				}
				if s.alphaOnly {
					return renderColor{a: imageByteToUnit[a]}, nil
				}
				if a == 255 {
					if s.space == renderScRGB {
						return renderColor{srgbByteToLinear[src.Pix[i]], srgbByteToLinear[src.Pix[i+1]], srgbByteToLinear[src.Pix[i+2]], 1}, nil
					}
					return renderColor{imageByteToUnit[src.Pix[i]], imageByteToUnit[src.Pix[i+1]], imageByteToUnit[src.Pix[i+2]], 1}, nil
				}
				av := imageByteToUnit[a]
				a16 := uint32(a) * 257
				r := float64(uint16(uint32(src.Pix[i])*257*65535/a16)) / 65535
				g := float64(uint16(uint32(src.Pix[i+1])*257*65535/a16)) / 65535
				b := float64(uint16(uint32(src.Pix[i+2])*257*65535/a16)) / 65535
				if s.space == renderScRGB {
					r = renderSRGBToLinear(r)
					g = renderSRGBToLinear(g)
					b = renderSRGBToLinear(b)
				}
				return renderColor{r * av, g * av, b * av, av}, nil
			case *image.Gray:
				if x < src.Rect.Min.X || x >= src.Rect.Max.X || y < src.Rect.Min.Y || y >= src.Rect.Max.Y {
					return renderColor{a: 1}, nil
				}
				if s.alphaOnly {
					return renderColor{a: 1}, nil
				}
				px := src.Pix[(y-src.Rect.Min.Y)*src.Stride+(x-src.Rect.Min.X)]
				if s.space == renderScRGB {
					v := srgbByteToLinear[px]
					return renderColor{v, v, v, 1}, nil
				}
				v := imageByteToUnit[px]
				return renderColor{v, v, v, 1}, nil
			case *image.Gray16:
				if x < src.Rect.Min.X || x >= src.Rect.Max.X || y < src.Rect.Min.Y || y >= src.Rect.Max.Y {
					return renderColor{a: 1}, nil
				}
				if s.alphaOnly {
					return renderColor{a: 1}, nil
				}
				i := (y-src.Rect.Min.Y)*src.Stride + (x-src.Rect.Min.X)*2
				v := float64(binary.BigEndian.Uint16(src.Pix[i:])) / 65535
				if s.space == renderScRGB {
					v = renderSRGBToLinear(v)
				}
				return renderColor{v, v, v, 1}, nil
			case *image.YCbCr:
				if x < src.Rect.Min.X || x >= src.Rect.Max.X || y < src.Rect.Min.Y || y >= src.Rect.Max.Y {
					return renderColor{a: 1}, nil
				}
				if s.alphaOnly {
					return renderColor{a: 1}, nil
				}
				yi := src.YOffset(x, y)
				ci := src.COffset(x, y)
				rr, gg, bb := color.YCbCrToRGB(src.Y[yi], src.Cb[ci], src.Cr[ci])
				if s.space == renderScRGB {
					return renderColor{srgbByteToLinear[rr], srgbByteToLinear[gg], srgbByteToLinear[bb], 1}, nil
				}
				return renderColor{imageByteToUnit[rr], imageByteToUnit[gg], imageByteToUnit[bb], 1}, nil
			}
		} else if !s.alphaOnly && !s.image.linear {
			if src, ok := s.image.pixels.(*image.Gray); ok && (s.cicp != nil || s.image.transform != nil) {
				if x >= src.Rect.Min.X && x < src.Rect.Max.X && y >= src.Rect.Min.Y && y < src.Rect.Max.Y {
					s.initGrayLUT()
					if s.grayLUTReady {
						return s.grayLUT[src.Pix[(y-src.Rect.Min.Y)*src.Stride+(x-src.Rect.Min.X)]], nil
					}
				}
			} else if s.image.transform != nil && s.cicp == nil && s.image.transform.isMatrixTRC() && imageProfileCompatible(s.image, s.image.transform) && !imageUseExtendedTRC(s.image, s.jxrMode) {
				switch src := s.image.pixels.(type) {
				case *image.NRGBA:
					if x < src.Rect.Min.X || x >= src.Rect.Max.X || y < src.Rect.Min.Y || y >= src.Rect.Max.Y {
						return renderColor{}, nil
					}
					i := (y-src.Rect.Min.Y)*src.Stride + (x-src.Rect.Min.X)*4
					a := src.Pix[i+3]
					if a == 0 {
						return renderColor{}, nil
					}
					if rgb, ok, err := s.image.transform.linearRGB8(src.Pix[i], src.Pix[i+1], src.Pix[i+2]); err != nil {
						return renderColor{}, err
					} else if ok {
						return imageRGBToRenderColor(rgb[0], rgb[1], rgb[2], imageByteToUnit[a], ColorScRGB, s.space, s.toneMapPeak)
					}
				case *image.RGBA:
					if x < src.Rect.Min.X || x >= src.Rect.Max.X || y < src.Rect.Min.Y || y >= src.Rect.Max.Y {
						return renderColor{}, nil
					}
					i := (y-src.Rect.Min.Y)*src.Stride + (x-src.Rect.Min.X)*4
					a := src.Pix[i+3]
					if a == 0 {
						return renderColor{}, nil
					}
					if a == 255 {
						if rgb, ok, err := s.image.transform.linearRGB8(src.Pix[i], src.Pix[i+1], src.Pix[i+2]); err != nil {
							return renderColor{}, err
						} else if ok {
							return imageRGBToRenderColor(rgb[0], rgb[1], rgb[2], 1, ColorScRGB, s.space, s.toneMapPeak)
						}
					}
				case *image.YCbCr:
					if x < src.Rect.Min.X || x >= src.Rect.Max.X || y < src.Rect.Min.Y || y >= src.Rect.Max.Y {
						return renderColor{a: 1}, nil
					}
					yi := src.YOffset(x, y)
					ci := src.COffset(x, y)
					rr, gg, bb := color.YCbCrToRGB(src.Y[yi], src.Cb[ci], src.Cr[ci])
					if rgb, ok, err := s.image.transform.linearRGB8(rr, gg, bb); err != nil {
						return renderColor{}, err
					} else if ok {
						return imageRGBToRenderColor(rgb[0], rgb[1], rgb[2], 1, ColorScRGB, s.space, s.toneMapPeak)
					}
				}
			}
		}
	}
	components, alpha, channels, linear, jxrLinear, err := s.sampleSourceComponents(x, y, jxrCache)
	if err != nil {
		return renderColor{}, err
	}
	if alpha == 0 {
		return renderColor{}, nil
	}
	if s.alphaOnly && s.convert == nil {
		return renderColor{a: alpha}, nil
	}
	if s.image.transform != nil && !jxrLinear {
		if channels < 1 || channels > len(components) {
			return renderColor{}, fmt.Errorf("%w: image source channels", ErrUnsupported)
		}
		if s.convert != nil {
			return s.convert(components, alpha, s.image.linear)
		}
		if !imageProfileCompatible(s.image, s.image.transform) {
			return renderColor{}, fmt.Errorf("%w: image profile channels", ErrInvalid)
		}
		input := components[:s.image.transform.inputChannels()]
		if s.image.transform.pipeline != nil && !s.image.transform.pipeline.floating && imageRejectClampedLUT(s.image, input) {
			return renderColor{}, fmt.Errorf("%w: extended-range image requires floating-point ICC DToB or matrix-TRC transform", ErrUnsupported)
		}
		rgb, err := s.image.transform.linearRGB(input, imageUseExtendedTRC(s.image, s.jxrMode))
		if err != nil {
			return renderColor{}, err
		}
		return imageRGBToRenderColor(rgb[0], rgb[1], rgb[2], alpha, ColorScRGB, s.space, s.toneMapPeak)
	}
	if s.convert != nil {
		if channels < 1 || channels > len(components) {
			return renderColor{}, fmt.Errorf("%w: image source channels", ErrUnsupported)
		}
		return s.convert(components, alpha, linear)
	}
	if channels == 4 && !s.image.multiChannel {
		c, m, yv, k := colorClamp(components[0]), colorClamp(components[1]), colorClamp(components[2]), colorClamp(components[3])
		components[0], components[1], components[2] = (1-c)*(1-k), (1-m)*(1-k), (1-yv)*(1-k)
	} else if channels != 1 && channels != 3 {
		return renderColor{}, fmt.Errorf("%w: default device image color conversion", ErrUnsupported)
	}
	space := ColorSRGB
	if linear {
		space = ColorScRGB
	}
	return imageRGBToRenderColor(components[0], components[1], components[2], alpha, space, s.space, s.toneMapPeak)
}

// context 返回图像采样器绑定的非空取消Context
// 返回: context.Context 取消Context
func (s *imageSampler) context() context.Context {
	if s.ctx != nil {
		return s.ctx
	}
	return context.Background()
}

// effectiveFilterMaxWork 返回图像画刷均值滤波生效的工作量上限，零值回退至默认保底上限
// 返回: uint64 滤波最大工作量
func (s *imageSampler) effectiveFilterMaxWork() uint64 {
	if s.filterMaxWork > 0 {
		return s.filterMaxWork
	}
	return imageBrushFilterMaxWork
}

// effectiveFilterMaxCache 返回图像画刷均值滤波生效的单轴缓存槽位上限，零值回退至默认保底上限
// 返回: int 滤波最大缓存槽位数
func (s *imageSampler) effectiveFilterMaxCache() int {
	if s.filterMaxCache > 0 {
		return s.filterMaxCache
	}
	return imageBrushFilterMaxCache
}

// imageFilterCharge 在分配及积分前扣除共享工作量，并按生效上限限制采样器累计滤波工作量
// 入参: amount 本次工作量，零值仅检查取消状态
// 返回: error 共享预算、取消或滤波工作上限错误
func (s *imageSampler) imageFilterCharge(amount uint64) error {
	maxWork := s.effectiveFilterMaxWork()
	if amount > 0 {
		for {
			cur := s.filterWork.Load()
			if cur > maxWork || amount > maxWork-cur {
				return fmt.Errorf("%w: image brush filter work", ErrLimit)
			}
			if s.filterWork.CompareAndSwap(cur, cur+amount) {
				break
			}
		}
	}
	if s.charge != nil {
		if err := s.charge(amount); err != nil {
			return err
		}
	}
	return nil
}

// prepareImageFilter 延迟构建小图块面积加权均值缓存，零尺寸视口轴保留点或线采样
// 返回: error 颜色、数值、资源或取消错误
func (s *imageSampler) prepareImageFilter() error {
	if s.filterReady.Load() {
		return s.filterErr
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.filterReady.Load() {
		return s.filterErr
	}
	value, err := s.buildImageFilter()
	if err != nil {
		s.filterErr = err
		s.filterReady.Store(true)
		return err
	}
	s.filter = value
	s.filterReady.Store(true)
	return nil
}

// buildImageFilter 在完整预算通过后积分源像素，单轴仅缓存未平均方向的行或列
// 返回: *imageBrushFilter 完整私有缓存, error 转换、预算或取消错误
func (s *imageSampler) buildImageFilter() (*imageBrushFilter, error) {
	bounds := s.image.bounds()
	x, err := newImageBrushFilterAxis(s.viewbox.X, s.viewbox.Width, s.image.dpi.X/96, bounds.Dx(), s.filterX)
	if err != nil {
		return nil, err
	}
	y, err := newImageBrushFilterAxis(s.viewbox.Y, s.viewbox.Height, s.image.dpi.Y/96, bounds.Dy(), s.filterY)
	if err != nil {
		return nil, err
	}
	nx, ny := uint64(x.last-x.first), uint64(y.last-y.first)
	first, count := 0, 1
	if !s.filterX {
		first, count = x.first, int(nx)
	} else if !s.filterY {
		first, count = y.first, int(ny)
	}
	if nx == 0 || ny == 0 {
		first, count = 0, 1
	}
	maxWork := s.effectiveFilterMaxWork()
	maxCache := s.effectiveFilterMaxCache()
	if count > maxCache || ny != 0 && nx > maxWork/ny {
		return nil, fmt.Errorf("%w: image brush filter cache", ErrLimit)
	}
	if err := s.imageFilterCharge(nx*ny + uint64(count)*4); err != nil {
		return nil, err
	}
	committed := false
	if s.reserve != nil {
		if err := s.reserve(count); err != nil {
			return nil, err
		}
		s.reserved += count
		defer func() {
			if !committed && s.release != nil {
				s.reserved -= count
				s.release(count)
			}
		}()
	}
	values := make([]renderColor, count)
	if nx == 0 || ny == 0 {
		committed = true
		return &imageBrushFilter{values: values}, nil
	}
	var rows jxrRowCache
	var visited uint64
	for py := y.first; py < y.last; py++ {
		wy := y.weight(py)
		for px := x.first; px < x.last; px++ {
			if visited%256 == 0 {
				if err := s.imageFilterCharge(0); err != nil {
					return nil, err
				}
			}
			visited++
			weight := x.weight(px) * wy
			if weight == 0 {
				continue
			}
			c, err := s.pixelColorWithCache(bounds.Min.X+px, bounds.Min.Y+py, &rows)
			if err != nil {
				return nil, err
			}
			index := 0
			if !s.filterX {
				index = px - first
			} else if !s.filterY {
				index = py - first
			}
			v := &values[index]
			v.r += c.r * weight
			v.g += c.g * weight
			v.b += c.b * weight
			v.a += c.a * weight
		}
	}
	if err := s.imageFilterCharge(0); err != nil {
		return nil, err
	}
	committed = true
	return &imageBrushFilter{values: values, first: first}, nil
}

// releaseFilter 释放图像画刷过滤与行缓存并归还存活像素预算
func (s *imageSampler) releaseFilter() {
	s.filter = nil
	s.filterReady.Store(false)
	s.jxr.source = nil
	s.jxr.valid = [2]bool{}
	if s.reserved != 0 && s.release != nil {
		count := s.reserved
		s.reserved = 0
		s.release(count)
	}
}

// filteredColor 读取缓存均值，未平均轴保持原设备像素中心的线性插值
// 入参: point 像素中心对应的源像素位置
// 返回: renderColor 预乘颜色, error 缓存生成错误
func (s *imageSampler) filteredColor(point Point) (renderColor, error) {
	if err := s.prepareImageFilter(); err != nil {
		return renderColor{}, err
	}
	f := s.filter
	if s.filterX && s.filterY {
		c := f.values[0]
		c.a = colorClamp(c.a)
		return c, nil
	}
	position, count := point.X, s.image.bounds().Dx()
	if s.filterX {
		position, count = point.Y, s.image.bounds().Dy()
	}
	p := max(0, min(float64(count-1), position-0.5))
	index := int(math.Floor(p))
	t := p - float64(index)
	i, j := max(0, min(len(f.values)-1, index-f.first)), max(0, min(len(f.values)-1, index+1-f.first))
	a, b := f.values[i], f.values[j]
	return renderColor{a.r*(1-t) + b.r*t, a.g*(1-t) + b.g*t, a.b*(1-t) + b.b*t, colorClamp(a.a*(1-t) + b.a*t)}, nil
}

// weight 返回实际源像素覆盖权重，零viewbox轴沿像素中心作线性点采样
// 入参: index 源轴像素索引
// 返回: float64 包含透明越界分母的归一化权重
func (a imageBrushFilterAxis) weight(index int) float64 {
	if !a.average {
		return 1
	}
	if a.length > 0 {
		if a.start >= float64(index) && a.start < float64(index+1) {
			return min(a.length, float64(index+1)-a.start) / a.length
		}
		return max(0, min(float64(index+1), a.end)-max(float64(index), a.start)) / a.length
	}
	t := min(float64(a.last-1), max(0, a.start-0.5)) - float64(a.first)
	if index == a.first {
		return 1 - min(1, t)
	}
	return min(1, t)
}

// visualBrush 在使用位置准备视觉内容并向子树透传透明度掩模状态，图块映射先于视觉自身的变换
// 入参: brush 视觉画刷, transform 所属元素的设备变换, aliased 继承的边缘模式, depth 当前元素深度, maskOnly 是否仅用作透明度掩模
// 返回: sceneSample 视觉采样器, error 结构、数值或资源错误
func (r *sceneRenderer) visualBrush(brush *Brush, transform Matrix, aliased bool, depth int, maskOnly bool) (sceneSample, error) {
	previousMask := r.maskOnly
	r.maskOnly = previousMask || maskOnly
	defer func() { r.maskOnly = previousMask }()
	if brush.Visual == nil || brush.TileMode > TileFlipXY {
		return nil, fmt.Errorf("%w: visual brush source or attributes", ErrInvalid)
	}
	for _, box := range []Rect{brush.Viewbox, brush.Viewport} {
		if !finite6(box.X, box.Y, box.Width, box.Height, box.X+box.Width, box.Y+box.Height) || box.Width < 0 || box.Height < 0 {
			return nil, fmt.Errorf("%w: visual brush rectangle", ErrInvalid)
		}
	}
	if brush.Transform != nil {
		if !geometryFillMatrixFinite(*brush.Transform) {
			return nil, fmt.Errorf("%w: visual brush transform", ErrInvalid)
		}
		transform = strokePathCompose(transform, *brush.Transform)
	}
	if !geometryFillMatrixFinite(transform) {
		return nil, fmt.Errorf("%w: visual brush transform range", ErrLimit)
	}
	if geometryMatrixSingular(transform) {
		if brush.TileMode == TileNone {
			return func(Point, Point) (renderColor, error) { return renderColor{}, nil }, nil
		}
		return r.filteredVisualBrush(brush, transform, aliased, depth, true, true)
	}
	filterX, filterY, err := brushTileFilter(brush.Viewport, transform)
	if err != nil {
		return nil, err
	}
	filterX = filterX || brush.Viewbox.Width == 0
	filterY = filterY || brush.Viewbox.Height == 0
	if filterX || filterY {
		return r.filteredVisualBrush(brush, transform, aliased, depth, filterX, filterY)
	}
	inverse, err := transform.Inverse()
	if err != nil {
		return nil, err
	}
	limit := float64((1 << 30) / r.options.samples)
	for _, corner := range []Point{{brush.Viewport.X, brush.Viewport.Y}, {brush.Viewport.X + brush.Viewport.Width, brush.Viewport.Y}, {brush.Viewport.X, brush.Viewport.Y + brush.Viewport.Height}, {brush.Viewport.X + brush.Viewport.Width, brush.Viewport.Y + brush.Viewport.Height}} {
		point := transform.Transform(corner)
		if !finite2(point.X, point.Y) || math.Abs(point.X) > limit || math.Abs(point.Y) > limit {
			return nil, fmt.Errorf("%w: visual base tile coordinates", ErrLimit)
		}
	}
	sx, sy := brush.Viewport.Width/brush.Viewbox.Width, brush.Viewport.Height/brush.Viewbox.Height
	if sx == 0 || sy == 0 {
		return nil, fmt.Errorf("%w: visual tile scale underflow", ErrLimit)
	}
	mapping := Matrix{A: sx, D: sy, E: brush.Viewport.X - brush.Viewbox.X*sx, F: brush.Viewport.Y - brush.Viewbox.Y*sy}
	effective := strokePathCompose(transform, mapping)
	if !geometryFillMatrixFinite(effective) {
		return nil, fmt.Errorf("%w: visual tile mapping range", ErrLimit)
	}
	if geometryMatrixSingular(effective) {
		return nil, fmt.Errorf("%w: visual tile mapping precision", ErrLimit)
	}
	nodes, err := r.prepare([]Element{brush.Visual}, effective, aliased, depth+1)
	if err != nil {
		return nil, err
	}
	buildVisualRegionIndices(nodes[0])
	s := &visualSampler{renderer: r, node: nodes[0], transform: transform, inverse: inverse, viewport: brush.Viewport, tile: brush.TileMode, opacity: brush.Opacity}
	if r.printRuntime != nil {
		r.nativeSample = func(point, center Point) (printNativeColor, error) {
			p, c, visible, err := s.coordinate(point, center)
			if err != nil || !visible {
				return printNativeColor{}, err
			}
			value, err := r.samplePrintColorNode(s.node, p, c)
			value.alpha *= s.opacity
			return value, err
		}
		r.brushMeta.sampleCached = s.sampleCached
		return s.sample, nil
	}
	if brush.TileMode != TileNone {
		if tiled, ok, tileErr := r.tryPreRasterVisualTile(s); tileErr != nil {
			return nil, tileErr
		} else if ok {
			r.brushMeta.visualTile = tiled
			r.brushMeta.sampleCached = tiled.sampleCached
			return tiled.sample, nil
		}
	}
	r.brushMeta.sampleCached = s.sampleCached
	return s.sample, nil
}

// tryPreRasterVisualTile 对轴对齐、整数对齐且尺寸有界的平铺VisualBrush预光栅化单瓦片只读查找表，精确对齐时使用独立扫描线光栅化
// 入参: s 已准备完成的常规视觉采样器
// 返回: *visualTileSampler 无锁单瓦片采样器, bool 是否成功启用预光栅化, error 取消或非预算绘制错误
func (r *sceneRenderer) tryPreRasterVisualTile(s *visualSampler) (*visualTileSampler, bool, error) {
	m := s.transform
	if m.B != 0 || m.C != 0 || s.viewport.Width <= 0 || s.viewport.Height <= 0 {
		return nil, false, nil
	}
	samples := max(1, r.options.samples)
	fs := float64(samples)
	subW := math.Abs(m.A) * s.viewport.Width * fs
	subH := math.Abs(m.D) * s.viewport.Height * fs
	if !finite2(subW, subH) || subW < 1 || subH < 1 || subW > visualTileMaxDim || subH > visualTileMaxDim {
		return nil, false, nil
	}
	tileW, tileH := int(math.Round(subW)), int(math.Round(subH))
	if tileW < 1 || tileH < 1 || tileW*tileH > visualTileMaxCells {
		return nil, false, nil
	}
	if math.Abs(subW-float64(tileW)) > 1e-9 || math.Abs(subH-float64(tileH)) > 1e-9 {
		return nil, false, nil
	}
	originSubX := (m.A*s.viewport.X + m.E) * fs
	originSubY := (m.D*s.viewport.Y + m.F) * fs
	if !finite2(originSubX, originSubY) || math.Abs(originSubX-math.Round(originSubX)) > 1e-9 || math.Abs(originSubY-math.Round(originSubY)) > 1e-9 {
		return nil, false, nil
	}
	if visualNodeUsesCenter(s.node) {
		pixW := math.Abs(m.A) * s.viewport.Width
		pixH := math.Abs(m.D) * s.viewport.Height
		ox := m.A*s.viewport.X + m.E
		oy := m.D*s.viewport.Y + m.F
		if math.Abs(pixW-math.Round(pixW)) > 1e-9 || math.Abs(pixH-math.Round(pixH)) > 1e-9 || math.Abs(ox-math.Round(ox)) > 1e-9 || math.Abs(oy-math.Round(oy)) > 1e-9 {
			return nil, false, nil
		}
	}
	total := tileW * tileH
	if uint64(total)*16+4096 >= r.work || total*2 > r.options.pixels-r.live {
		return nil, false, nil
	}
	if err := r.reservePixels(total); err != nil {
		return nil, false, nil
	}
	cells := make([]renderColor, total)
	rowEmpty := make([]bool, tileH)
	exactSubOriginX := int(math.Round(originSubX))
	exactSubOriginY := int(math.Round(originSubY))
	if m.A > 0 && m.D > 0 && subW == float64(tileW) && subH == float64(tileH) && originSubX == float64(exactSubOriginX) && originSubY == float64(exactSubOriginY) && !s.node.negative {
		tileSubBounds := image.Rect(exactSubOriginX, exactSubOriginY, exactSubOriginX+tileW, exactSubOriginY+tileH)
		tileOutBounds := image.Rect(renderFloorDiv(tileSubBounds.Min.X, samples), renderFloorDiv(tileSubBounds.Min.Y, samples), renderCeilDiv(tileSubBounds.Max.X, samples), renderCeilDiv(tileSubBounds.Max.Y, samples))
		tileSurface := &renderSurface{bounds: tileSubBounds, space: r.options.space, pixels: cells}
		worker := acquireSceneWorker()
		drawErr := r.draw(s.node, tileSurface, tileOutBounds, tileSubBounds, nil, 0, 0, worker)
		releaseSceneWorker(worker)
		if drawErr != nil {
			r.releaseLive(total)
			if errors.Is(drawErr, context.Canceled) || errors.Is(drawErr, context.DeadlineExceeded) {
				return nil, false, drawErr
			}
			return nil, false, nil
		}
		if tileSurface.pixelMode {
			tileSurface.leavePixelMode()
		}
		if tileSurface.lazy {
			tileSurface.materializeAll()
		}
		for ty := range tileH {
			row := cells[ty*tileW : (ty+1)*tileW]
			empty := true
			if s.opacity == 1 {
				for tx := range row {
					if row[tx].a != 0 {
						empty = false
						break
					}
				}
			} else {
				for tx, col := range row {
					if col.a == 0 {
						continue
					}
					mod, err := renderColorModulate(col, s.opacity, 1)
					if err != nil {
						r.releaseLive(total)
						return nil, false, err
					}
					row[tx] = mod
					if mod.a != 0 {
						empty = false
					}
				}
			}
			rowEmpty[ty] = empty
		}
		ts := &visualTileSampler{
			renderer: r,
			inverse:  s.inverse,
			viewport: s.viewport,
			tile:     s.tile,
			tileW:    tileW,
			tileH:    tileH,
			cells:    cells,
			rowEmpty: rowEmpty,
			reserved: total,
		}
		r.registerCleanup(ts.release)
		return ts, true, nil
	}
	invW := 1.0 / float64(tileW)
	invH := 1.0 / float64(tileH)
	for ty := range tileH {
		v := (float64(ty) + 0.5) * invH
		vy := s.viewport.Y + v*s.viewport.Height
		empty := true
		for tx := range tileW {
			u := (float64(tx) + 0.5) * invW
			vx := s.viewport.X + u*s.viewport.Width
			p := m.Transform(Point{vx, vy})
			c := scenePixelCenter(p)
			col, err := r.sampleNode(s.node, p, c, nil)
			if err != nil {
				r.releaseLive(total)
				if errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
					return nil, false, err
				}
				return nil, false, nil
			}
			col, err = renderColorModulate(col, s.opacity, 1)
			if err != nil {
				r.releaseLive(total)
				return nil, false, err
			}
			if col.a != 0 {
				empty = false
			}
			cells[ty*tileW+tx] = col
		}
		rowEmpty[ty] = empty
	}
	ts := &visualTileSampler{
		renderer: r,
		inverse:  s.inverse,
		viewport: s.viewport,
		tile:     s.tile,
		tileW:    tileW,
		tileH:    tileH,
		cells:    cells,
		rowEmpty: rowEmpty,
		reserved: total,
	}
	r.registerCleanup(ts.release)
	return ts, true, nil
}

// chargeSample 在并发模式下从工作缓存以64K批次预支渲染预算，非并发模式直接精确扣减
// 入参: cache 可选工作Goroutine独占缓存, count 待扣减工作量
// 返回: error 取消或预算不足错误
func (r *sceneRenderer) chargeSample(cache *imageSampleCache, count uint64) error {
	if cache == nil || !r.concurrent || !r.workAtomicMode {
		return r.charge(count)
	}
	if contextHasCancel(r.options.context) {
		if err := r.options.context.Err(); err != nil {
			r.cancelled.Store(true)
			return err
		}
	}
	cache.ctxTick++
	if cache.ctxTick&63 == 0 && r.cancelled.Load() {
		return context.Canceled
	}
	if cache.workLocal >= count {
		cache.workLocal -= count
		return nil
	}
	if r.cancelled.Load() {
		return context.Canceled
	}
	need := count - cache.workLocal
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
			cache.workLocal = take - need
			return nil
		}
	}
}

// sampleNode 在单个位置完成视觉节点的内部合成，再应用节点裁剪、掩模及透明度，消除逐像素defer开销
// 入参: node 已准备节点, point 基准图块位置, center 映射后的设备像素中心, cache 可选工作Goroutine图像缓存
// 返回: renderColor 节点隔离颜色, error 带部件位置的绘制错误
func (r *sceneRenderer) sampleNode(node *sceneNode, point, center Point, cache *imageSampleCache) (renderColor, error) {
	result, err := r.sampleNodeCore(node, point, center, cache)
	if err != nil {
		return renderColor{}, wrapPartError(node.part, node.kind, err)
	}
	return result, nil
}

// sampleNodeCore 无defer执行单个视觉节点的裁剪、填充与子树隔离合成
// 入参: node 已准备节点, point 基准图块位置, center 映射后的设备像素中心, cache 可选工作Goroutine图像缓存
// 返回: renderColor 节点隔离颜色, error 原始绘制或预算错误
func (r *sceneRenderer) sampleNodeCore(node *sceneNode, point, center Point, cache *imageSampleCache) (renderColor, error) {
	if err := r.chargeSample(cache, 1); err != nil {
		return renderColor{}, err
	}
	if node.opacity == 0 {
		return renderColor{}, nil
	}
	if point.X < float64(node.bounds.Min.X) && center.X < float64(node.bounds.Min.X) || point.X >= float64(node.bounds.Max.X) && center.X >= float64(node.bounds.Max.X) || point.Y < float64(node.bounds.Min.Y) && center.Y < float64(node.bounds.Min.Y) || point.Y >= float64(node.bounds.Max.Y) && center.Y >= float64(node.bounds.Max.Y) {
		return renderColor{}, nil
	}
	if node.clip != nil {
		inside, err := r.regionContainsIndexed(*node.clip, node.clipIndex, point, center, node.aliased, cache)
		if err != nil {
			return renderColor{}, err
		}
		if !inside {
			return renderColor{}, nil
		}
	}
	var result renderColor
	for i := range node.paints {
		paint := &node.paints[i]
		inside := false
		for j, region := range paint.regions {
			var idx *rasterRegionYIndex
			if j < len(paint.regionIndices) {
				idx = paint.regionIndices[j]
			}
			var err error
			inside, err = r.regionContainsIndexed(region, idx, point, center, paint.aliased, cache)
			if err != nil {
				return renderColor{}, err
			}
			if inside {
				break
			}
		}
		if !inside {
			continue
		}
		var col renderColor
		var err error
		switch {
		case paint.solid:
			col = paint.solidColor
		case paint.gradient != nil:
			col, err = paint.gradient.sampleRenderColor(point, r.options.space)
		case paint.image != nil && cache != nil:
			col, err = paint.image.sampleAtCached(point, center, cache, r.concurrent)
		case paint.sampleCached != nil && cache != nil:
			col, err = paint.sampleCached(point, center, cache)
		default:
			col, err = paint.sample(point, center)
		}
		if err != nil {
			return renderColor{}, err
		}
		result, err = renderSourceOver(col, result)
		if err != nil {
			return renderColor{}, err
		}
	}
	for _, child := range node.children {
		col, err := r.sampleNode(child, point, center, cache)
		if err != nil {
			return renderColor{}, err
		}
		result, err = renderSourceOver(col, result)
		if err != nil {
			return renderColor{}, err
		}
	}
	alpha := 1.0
	if node.mask != nil {
		var col renderColor
		var err error
		switch {
		case node.maskGradient != nil:
			col, err = node.maskGradient.sampleRenderColor(point, r.options.space)
		case node.maskImage != nil && cache != nil:
			col, err = node.maskImage.sampleAtCached(point, center, cache, r.concurrent)
		case node.maskCached != nil && cache != nil:
			col, err = node.maskCached(point, center, cache)
		default:
			col, err = node.mask(point, center)
		}
		if err != nil {
			return renderColor{}, err
		}
		alpha = col.a
	}
	return renderColorModulate(result, node.opacity, alpha)
}

// regionContainsIndexed 使用可选Y轴排序区间索引与无锁原子精确预算执行快速射线包含判定
// 入参: region 独立填充区域, idx 可选Y轴区间索引, point 当前位置, center 设备像素中心, aliased 是否采用像素中心, cache 可选工作缓存
// 返回: bool 是否命中区域, error 精确计算或资源错误
func (r *sceneRenderer) regionContainsIndexed(region rasterRegion, idx *rasterRegionYIndex, point, center Point, aliased bool, cache *imageSampleCache) (bool, error) {
	if err := r.chargeSample(cache, 1+uint64(len(region.edges))); err != nil {
		return false, err
	}
	if aliased {
		point = center
	} else {
		scale := float64(r.options.samples)
		point = Point{point.X * scale, point.Y * scale}
	}
	if !finite2(point.X, point.Y) {
		return false, fmt.Errorf("%w: visual sample coordinates", ErrLimit)
	}
	useAtomic := r.concurrent && r.exactAtomicMode
	if idx != nil {
		if point.Y < idx.minY || point.Y >= idx.maxY || point.X < idx.minX {
			return false, nil
		}
		edges := idx.edges
		hi := sort.Search(len(edges), func(i int) bool { return edges[i].a.Y > point.Y })
		winding := 0
		for i := hi - 1; i >= 0; i-- {
			if idx.prefixMaxY[i] <= point.Y {
				break
			}
			e := edges[i]
			if point.Y >= e.b.Y || point.X < e.minX {
				continue
			}
			var right bool
			var err error
			if point.X >= e.maxX {
				right = true
			} else if useAtomic {
				right, err = rasterAtOrRightAtomic(e.a, e.b, point, &r.exactAtomic)
			} else {
				right, err = rasterAtOrRight(e.a, e.b, point, &r.exact)
			}
			if err != nil {
				return false, err
			}
			if !right {
				continue
			}
			if region.rule == GeometryEvenOdd {
				winding ^= 1
			} else {
				winding += e.direction
			}
		}
		return winding != 0, nil
	}
	winding := 0
	for _, edge := range region.edges {
		a, b, direction := edge.start, edge.end, 1
		if a.Y == b.Y {
			continue
		}
		if a.Y > b.Y {
			a, b, direction = b, a, -1
		}
		if point.Y < a.Y || point.Y >= b.Y {
			continue
		}
		var right bool
		var err error
		if useAtomic {
			right, err = rasterAtOrRightAtomic(a, b, point, &r.exactAtomic)
		} else {
			right, err = rasterAtOrRight(a, b, point, &r.exact)
		}
		if err != nil {
			return false, err
		}
		if !right {
			continue
		}
		if region.rule == GeometryEvenOdd {
			winding ^= 1
		} else {
			winding += direction
		}
	}
	return winding != 0, nil
}

// filteredVisualBrush 构建微小图块视觉画刷的参考场景采样器，在固定参考坐标中计算均值
// 入参: brush 视觉画刷, transform 设备变换, aliased 继承边缘模式, depth 元素深度, filterX 横轴平均, filterY 纵轴平均
// 返回: sceneSample 预乘颜色采样器, error 结构、资源或数值错误
func (r *sceneRenderer) filteredVisualBrush(brush *Brush, transform Matrix, aliased bool, depth int, filterX, filterY bool) (sceneSample, error) {
	collapsed := geometryMatrixSingular(transform)
	inverse := IdentityMatrix()
	var err error
	if !collapsed {
		inverse, err = transform.Inverse()
		if err != nil {
			return nil, err
		}
	}
	w, h := float64(visualBrushFilterSamples), float64(visualBrushFilterSamples)
	if !collapsed {
		w = math.Max(w, fastHypot(transform.A, transform.B)*brush.Viewport.Width)
		h = math.Max(h, fastHypot(transform.C, transform.D)*brush.Viewport.Height)
	}
	width, height := brush.Viewbox.Width, brush.Viewbox.Height
	if width == 0 {
		width = 1
	}
	if height == 0 {
		height = 1
	}
	sx, sy := w/width, h/height
	reference := Matrix{A: sx, D: sy, E: -brush.Viewbox.X * sx, F: -brush.Viewbox.Y * sy}
	if !geometryFillMatrixFinite(reference) || geometryMatrixSingular(reference) {
		return nil, fmt.Errorf("%w: visual filter reference transform", ErrLimit)
	}
	back := Matrix{A: brush.Viewport.Width / w, D: brush.Viewport.Height / h, E: brush.Viewport.X, F: brush.Viewport.Y}
	if brush.Viewbox.Width == 0 {
		back.A = 1 / w
	}
	if brush.Viewbox.Height == 0 {
		back.D = 1 / h
	}
	density := strokePathCompose(transform, back)
	if collapsed {
		density, err = reference.Inverse()
		if err != nil {
			return nil, err
		}
	}
	previous := r.options.bitmapDensity
	if previous != nil {
		density = strokePathCompose(*previous, density)
	}
	r.options.bitmapDensity = &density
	nodes, err := r.prepare([]Element{brush.Visual}, reference, aliased, depth+1)
	r.options.bitmapDensity = previous
	if err != nil {
		return nil, err
	}
	buildVisualRegionIndices(nodes[0])
	s := &visualBrushFilter{renderer: r, node: nodes[0], inverse: inverse, viewport: brush.Viewport, width: w, height: h, filterX: filterX, filterY: filterY, pointX: brush.Viewbox.Width == 0, pointY: brush.Viewbox.Height == 0, tile: brush.TileMode, opacity: brush.Opacity}
	if r.printRuntime != nil {
		r.nativeSample = r.printRuntime.filteredVisual(s)
	}
	r.brushMeta.sampleCached = s.sampleCached
	return s.sample, nil
}

// release 释放预光栅化单瓦片只读缓冲并归还存活像素预算
func (s *visualTileSampler) release() {
	s.cells = nil
	s.rowEmpty = nil
	if s.reserved != 0 {
		count := s.reserved
		s.reserved = 0
		s.renderer.releaseLive(count)
	}
}

// sample 执行无锁预光栅化单瓦片采样
// 入参: point 当前设备子像素位置, center 设备像素中心
// 返回: renderColor 预乘合成颜色, error 数值或取消错误
func (s *visualTileSampler) sample(point, center Point) (renderColor, error) {
	return s.sampleCached(point, center, nil)
}

// sampleCached 在完全无锁状态下按平铺相位O(1)查询预光栅化单瓦片颜色
// 入参: point 当前设备子像素位置, center 设备像素中心, cache 可选工作缓存
// 返回: renderColor 预乘合成颜色, error 数值或取消错误
func (s *visualTileSampler) sampleCached(point, center Point, cache *imageSampleCache) (renderColor, error) {
	if s.renderer.concurrent {
		if s.renderer.cancelled.Load() {
			return renderColor{}, context.Canceled
		}
	} else if s.renderer.options.context != nil {
		if err := s.renderer.options.context.Err(); err != nil {
			return renderColor{}, err
		}
	}
	if !finite4(point.X, point.Y, center.X, center.Y) {
		return renderColor{}, fmt.Errorf("%w: visual tile coordinates", ErrLimit)
	}
	p := s.inverse.Transform(point)
	u := (p.X - s.viewport.X) / s.viewport.Width
	v := (p.Y - s.viewport.Y) / s.viewport.Height
	if !finite2(u, v) {
		return renderColor{}, fmt.Errorf("%w: visual tile coordinates", ErrLimit)
	}
	if math.Abs(u) >= 1<<52 || math.Abs(v) >= 1<<52 {
		return renderColor{}, fmt.Errorf("%w: visual tile phase precision", ErrLimit)
	}
	col, row := math.Floor(u), math.Floor(v)
	u -= col
	v -= row
	if (s.tile == TileFlipX || s.tile == TileFlipXY) && math.Mod(col, 2) != 0 {
		u = 1 - u
	}
	if (s.tile == TileFlipY || s.tile == TileFlipXY) && math.Mod(row, 2) != 0 {
		v = 1 - v
	}
	tx := int(math.Floor(u * float64(s.tileW)))
	if tx < 0 {
		tx = 0
	} else if tx >= s.tileW {
		tx = s.tileW - 1
	}
	ty := int(math.Floor(v * float64(s.tileH)))
	if ty < 0 {
		ty = 0
	} else if ty >= s.tileH {
		ty = s.tileH - 1
	}
	return s.cells[ty*s.tileW+tx], nil
}

// sample 按当前图块映射视觉和像素中心，内部合成完成后只施加一次画刷透明度
// 入参: point 当前覆盖位置, center 原设备像素中心
// 返回: renderColor 隔离合成后的预乘颜色, error 采样或资源错误
func (s *visualSampler) sample(point, center Point) (renderColor, error) {
	return s.sampleCached(point, center, nil)
}

// sampleCached 使用调用方提供的图像采样缓存映射并合成视觉图块
// 入参: point 当前覆盖位置, center 原设备像素中心, cache 可选工作Goroutine图像缓存
// 返回: renderColor 隔离合成后的预乘颜色, error 采样或资源错误
func (s *visualSampler) sampleCached(point, center Point, cache *imageSampleCache) (renderColor, error) {
	p, c, visible, err := s.coordinate(point, center)
	if err != nil || !visible {
		return renderColor{}, err
	}
	color, err := s.renderer.sampleNode(s.node, p, c, cache)
	if err != nil {
		return renderColor{}, err
	}
	return renderColorModulate(color, s.opacity, 1)
}

// coordinate 将位置和像素中心映射到同一个基准图块，翻转在画刷变换之前进行
// 入参: point 当前覆盖位置, center 原设备像素中心
// 返回: Point 基准图块位置, Point 同图块像素中心, bool 是否可见, error 数值错误
func (s *visualSampler) coordinate(point, center Point) (Point, Point, bool, error) {
	same := point == center
	p := s.inverse.Transform(point)
	c := p
	if !same {
		c = s.inverse.Transform(center)
	}
	u, v := (p.X-s.viewport.X)/s.viewport.Width, (p.Y-s.viewport.Y)/s.viewport.Height
	x, y := u, v
	if !same {
		x, y = (c.X-s.viewport.X)/s.viewport.Width, (c.Y-s.viewport.Y)/s.viewport.Height
	}
	if !finite4(u, v, x, y) {
		return Point{}, Point{}, false, fmt.Errorf("%w: visual tile coordinates", ErrLimit)
	}
	if s.tile == TileNone {
		if u < 0 || u >= 1 || v < 0 || v >= 1 {
			return Point{}, Point{}, false, nil
		}
	} else {
		if math.Abs(u) >= 1<<52 || math.Abs(v) >= 1<<52 {
			return Point{}, Point{}, false, fmt.Errorf("%w: visual tile phase precision", ErrLimit)
		}
		column, row := math.Floor(u), math.Floor(v)
		u, v, x, y = u-column, v-row, x-column, y-row
		if (s.tile == TileFlipX || s.tile == TileFlipXY) && math.Mod(column, 2) != 0 {
			u, x = 1-u, 1-x
		}
		if (s.tile == TileFlipY || s.tile == TileFlipXY) && math.Mod(row, 2) != 0 {
			v, y = 1-v, 1-y
		}
	}
	p = s.transform.Transform(Point{s.viewport.X + u*s.viewport.Width, s.viewport.Y + v*s.viewport.Height})
	if same {
		c = p
	} else {
		c = s.transform.Transform(Point{s.viewport.X + x*s.viewport.Width, s.viewport.Y + y*s.viewport.Height})
	}
	if !finite4(p.X, p.Y, c.X, c.Y) {
		return Point{}, Point{}, false, fmt.Errorf("%w: visual tile mapped coordinates", ErrLimit)
	}
	return p, c, true, nil
}

// sample 对缩小方向作有界分层积分，在预乘合成后施加一次画刷透明度
// 入参: point 当前覆盖位置, center 设备像素中心
// 返回: renderColor 平均预乘颜色, error 绘制、预算或取消错误
func (s *visualBrushFilter) sample(point, center Point) (renderColor, error) {
	return s.sampleCached(point, center, nil)
}

// sampleCached 使用调用方图像采样缓存对缩小方向作有界分层积分
// 入参: point 当前覆盖位置, center 设备像素中心, cache 可选工作Goroutine图像缓存
// 返回: renderColor 平均预乘颜色, error 绘制、预算或取消错误
func (s *visualBrushFilter) sampleCached(point, center Point, cache *imageSampleCache) (renderColor, error) {
	if err := s.renderer.chargeSample(cache, 0); err != nil {
		return renderColor{}, err
	}
	if !finite4(point.X, point.Y, center.X, center.Y) {
		return renderColor{}, fmt.Errorf("%w: visual filter device coordinates", ErrLimit)
	}
	if s.filterX && s.filterY && s.tile != TileNone && s.constReady.Load() {
		return s.constColor, nil
	}
	p, c := s.inverse.Transform(point), s.inverse.Transform(center)
	u, x, visible, err := visualFilterAxis(p.X, c.X, s.viewport.X, s.viewport.Width, s.filterX, s.tile, s.tile == TileFlipX || s.tile == TileFlipXY)
	if err != nil || !visible {
		return renderColor{}, err
	}
	v, y, visible, err := visualFilterAxis(p.Y, c.Y, s.viewport.Y, s.viewport.Height, s.filterY, s.tile, s.tile == TileFlipY || s.tile == TileFlipXY)
	if err != nil || !visible {
		return renderColor{}, err
	}
	p, c = Point{u * s.width, v * s.height}, Point{x * s.width, y * s.height}
	if s.pointX {
		p.X, c.X = 0, 0
	}
	if s.pointY {
		p.Y, c.Y = 0, 0
	}
	if !finite4(p.X, p.Y, c.X, c.Y) {
		return renderColor{}, fmt.Errorf("%w: visual filter mapped coordinates", ErrLimit)
	}
	isConstant := s.filterX && s.filterY
	if isConstant {
		if s.constReady.Load() {
			return s.constColor, nil
		}
		s.constMu.Lock()
		if s.constReady.Load() {
			val := s.constColor
			s.constMu.Unlock()
			return val, nil
		}
		res, err := s.integrate(p, c, cache)
		if err == nil {
			s.constColor = res
			s.constReady.Store(true)
		}
		s.constMu.Unlock()
		return res, err
	}
	position, midpoint := p.Y, c.Y
	if !s.filterX {
		position, midpoint = p.X, c.X
	}
	if err := s.renderer.chargeSample(cache, 1); err != nil {
		return renderColor{}, err
	}
	shard := &s.shards[0]
	slots := visualBrushFilterCache
	if s.renderer.concurrent {
		hash := math.Float64bits(position)*0x9e3779b97f4a7c15 ^ math.Float64bits(midpoint)*0xbf58476d1ce4e5b9
		shard = &s.shards[(hash>>48)&(visualBrushFilterShards-1)]
		slots = visualBrushFilterShardSlots
		shard.mu.RLock()
	}
	for _, value := range shard.cache {
		if value.valid && value.point == position && value.center == midpoint {
			if s.renderer.concurrent {
				shard.mu.RUnlock()
			}
			return value.color, nil
		}
	}
	if s.renderer.concurrent {
		shard.mu.RUnlock()
	}
	res, err := s.integrate(p, c, cache)
	if err != nil {
		return renderColor{}, err
	}
	if s.renderer.concurrent {
		shard.mu.Lock()
	}
	if shard.cache == nil {
		reserveCount := slots * 2
		if err := s.renderer.reservePixels(reserveCount); err != nil {
			if s.renderer.concurrent {
				shard.mu.Unlock()
			}
			return renderColor{}, err
		}
		s.reserved.Add(int64(reserveCount))
		s.cleanOnce.Do(func() {
			s.renderer.registerCleanup(s.releaseFilter)
		})
		shard.cache = make([]visualBrushFilterValue, slots)
	}
	shard.cache[shard.next] = visualBrushFilterValue{point: position, center: midpoint, color: res, valid: true}
	shard.next = (shard.next + 1) % len(shard.cache)
	if s.renderer.concurrent {
		shard.mu.Unlock()
	}
	return res, nil
}

// integrate 在参考坐标系下对缩小方向执行有界分层均值积分并施加一次画刷透明度
// 入参: p 基准参考位置, c 基准像素中心, cache 可选工作缓存
// 返回: renderColor 平均预乘颜色, error 绘制、预算或取消错误
func (s *visualBrushFilter) integrate(p, c Point, cache *imageSampleCache) (renderColor, error) {
	nx, ny := 1, 1
	if s.filterX && !s.pointX {
		nx = visualBrushFilterSamples
	}
	if s.filterY && !s.pointY {
		ny = visualBrushFilterSamples
	}
	if err := s.renderer.chargeSample(cache, uint64(nx*ny)); err != nil {
		return renderColor{}, err
	}
	var result renderColor
	weight := 1 / float64(nx*ny)
	for j := range ny {
		for i := range nx {
			q, d := p, c
			if s.filterX && !s.pointX {
				q.X = visualFilterPosition(i, s.width)
				d.X = q.X
			}
			if s.filterY && !s.pointY {
				q.Y = visualFilterPosition(j, s.height)
				d.Y = q.Y
			}
			var col renderColor
			var err error
			if s.read != nil {
				col, err = s.read(q, d)
			} else {
				col, err = s.renderer.sampleNode(s.node, q, d, cache)
			}
			if err != nil {
				return renderColor{}, err
			}
			result.r += col.r * weight
			result.g += col.g * weight
			result.b += col.b * weight
			result.a += col.a * weight
		}
	}
	if err := s.renderer.chargeSample(cache, 0); err != nil {
		return renderColor{}, err
	}
	return renderColorModulate(result, s.opacity, 1)
}

// releaseFilter 释放视觉画刷全部分片条带均值缓存并归还存活像素预算
func (s *visualBrushFilter) releaseFilter() {
	for i := range s.shards {
		s.shards[i].cache = nil
		s.shards[i].next = 0
	}
	if count := int(s.reserved.Swap(0)); count != 0 {
		s.renderer.releaseLive(count)
	}
}

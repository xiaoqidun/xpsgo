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
	"cmp"
	"context"
	"crypto/sha256"
	"encoding/binary"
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
)

// IntentDefault 等常量表示页面渲染使用的ICC渲染意图枚举
const (
	// IntentDefault 表示采用当前入口默认的ICC渲染意图
	IntentDefault RenderingIntent = iota
	// IntentPerceptual 表示感知渲染意图
	IntentPerceptual
	// IntentRelativeColorimetric 表示相对色度渲染意图
	IntentRelativeColorimetric
	// IntentSaturation 表示饱和度渲染意图
	IntentSaturation
	// IntentAbsoluteColorimetric 表示绝对色度渲染意图
	IntentAbsoluteColorimetric
)

// renderSurfacePoolMax 定义标准渲染表面复用池的单缓冲区像素上限
const (
	renderSurfacePoolMax   = 32 * 8 * 32 * 8
	renderSurfaceU8PoolMax = renderSurfacePoolMax * 4
)

// rasterMaxDimension 等常量规定扫描线光栅化的尺寸、边数、工作量、数值容差与平台可寻址不限上限
const (
	// rasterMaxDimension 限制光栅化单边最大像素尺寸
	rasterMaxDimension = 1 << 20
	// rasterMaxPixels 限制默认光栅化最大像素总数（对齐DefaultImageOptions默认134.2MP）
	rasterMaxPixels = 1 << 27
	// rasterMaxEdges 限制默认几何展开最大边数
	rasterMaxEdges = 1 << 20
	// rasterMaxWork 限制默认光栅化最大扫描线工作预算
	rasterMaxWork = 1 << 27
	// rasterMaxExact 限制精确几何交点求解最大步数
	rasterMaxExact = 1 << 16
	// rasterMaxRegions 限制默认裁剪区域最大数量
	rasterMaxRegions = 1 << 10
	// rasterAtOrRightEps 定义扫描线坐标右边界判定浮点容差
	rasterAtOrRightEps = 0x1p-49
	// renderUnlimitedInt 表示负值放开后的平台可寻址最大整数上限
	renderUnlimitedInt = int(^uint(0) >> 1)
	// renderUnlimitedEdges 表示负值放开后的安全边数上限（避免四倍边界换算溢出）
	renderUnlimitedEdges = renderUnlimitedInt / 4
	// renderUnlimitedBytes 表示负值放开后的平台单切片可寻址最大字节预算
	renderUnlimitedBytes = int64(^uint(0)>>1) - 1
)

// renderSurfacePool 复用隔离合成与图块光栅化所需的渲染表面及其子像素缓冲
var renderSurfacePool sync.Pool

// boldScratchPool 复用粗体轮廓提取与扩张所需的扁平工作缓冲，消除跨字形与跨页大块堆分配
var boldScratchPool sync.Pool

// rasterFullMaskRow 保存用于快速填充的满覆盖率掩模行模板
var rasterFullMaskRow = makeRasterFullMaskRow()

// RenderLimits 规定单次绘制的资源上限，零值字段采用DefaultRenderLimits默认值，有符号字段负值表示不限制（仅保留平台切片可寻址防溢出检查）
// MaxPixels累计输出与活动隔离表面像素，MaxImagePixels按RGBA64容量计入原生图像存储，MaxWork累计节点、边与像素操作
// 设备输出另将目标ICC及转换权重计入预算，输出分量缓冲另受DeviceColorTarget.MaxBytes约束
type RenderLimits struct {
	MaxPixels       int
	MaxElements     int
	MaxEdges        int
	MaxWork         uint64
	MaxGlyphs       int
	MaxFonts        int
	MaxFontBytes    int64
	MaxImages       int
	MaxImagePixels  uint64
	MaxImageBytes   int64
	MaxProfiles     int
	MaxProfileBytes int64
}

// RenderOptions 设置页面绘制参数，零值字段采用DefaultRenderOptions默认值，不修改页面内容
// DPI默认96（先应用Transform再按DPI缩放），Region为nil取变换后整像素范围，Background为nil默认白色（color.Transparent输出透明底）
// ColorSpace预览默认ColorSRGB、设备默认ColorScRGB，Samples可选1/2/4/8（默认8），Tolerance默认0.025像素，Workers零值自动按核数选择
// HDRPeakNits设置HDR色调映射与HLG参考峰值亮度（单位cd/m²），零值时PQ按10000、HLG按1000自动色调映射且不影响普通SDR像素；非零值时仅对HDR及线性扩展图像或scRGB输出按该峰值执行BT.2446色调映射
type RenderOptions struct {
	DPI         float64
	Transform   *Matrix
	Region      *image.Rectangle
	Background  color.Color
	ColorSpace  ColorSpace
	Samples     int
	Tolerance   float64
	Workers     int
	HDRPeakNits float64
	Limits      RenderLimits
}

// RenderingIntent 指定ICC转换意图，零值表示使用当前入口约定的缺省策略
type RenderingIntent uint8

// DeviceColorTarget 指定设备输出目标ICC及源渲染意图，Profile调用期间不得修改且读取量计入MaxProfileBytes
// Intent默认相对色度作用于最终合成颜色，SourceIntent缺省沿用源策略，打印设备入口另按PrintColorPlan与Override仲裁
// MaxBytes限制输出分量缓冲区大小，零值默认64MiB
type DeviceColorTarget struct {
	Profile      []byte
	Intent       RenderingIntent
	SourceIntent RenderingIntent
	MaxBytes     int64
}

// DeviceImage 保存目标ICC编码的非预乘十六位分量图像，不实现image.Image
// 每像素依次存储Channels个设备分量与一个线性alpha，Stride以uint16计，Rect保留设备坐标，全透明像素各项为零
// Space为四字节ICC色彩空间标识，Profile为目标ICC独立副本，Diagnostics记录打印颜色执行诊断
type DeviceImage struct {
	Pix         []uint16
	Stride      int
	Rect        image.Rectangle
	Channels    int
	Space       string
	Profile     []byte
	Diagnostics []Diagnostic
}

// deviceRenderState 保存本次绘制的目标转换及输出，不跨调用共享可变状态
type deviceRenderState struct {
	target           *iccTargetTransform
	sourceIntent     RenderingIntent
	explicitIntent   RenderingIntent
	maxBytes         int64
	prepareWork      uint64
	pixelWork        uint64
	result           *DeviceImage
	printTarget      [4]atomic.Pointer[iccTargetTransform]
	printTargetMu    sync.Mutex
	diagnostics      []Diagnostic
	printProfileHash [32]byte
	diagMu           sync.Mutex
}

// renderSurface 保存统一工作空间中的预乘像素，用于图块及隔离合成，不承担页面遍历
type renderSurface struct {
	bounds         image.Rectangle
	space          renderColorSpace
	pixels         []renderColor
	reserved       int
	minY           int
	lazy           bool
	rowShift       uint8
	dirtyRows      uint32
	uniform        renderColor
	pixelMode      bool
	compactU8      bool
	coarseMinX     int
	coarseMinY     int
	coarseW        int
	coarseH        int
	coarse         []renderColor
	coarseBuf      [256]renderColor
	subMask        [32]uint32
	pixU8          []byte
	hasAfterBounds bool
	afterBounds    image.Rectangle
}

// sceneColorCache 复用单次绘制的配置文件和渲染意图转换，并优先接入Reader跨页共享只读色彩缓存
type sceneColorCache struct {
	mu              sync.Mutex
	pkg             *packageReader
	shared          *readerColorCache
	sharedKeys      map[string]string
	profiles        map[string]*iccProfile
	profileErrors   map[string]error
	transforms      map[string][4]*iccTransform
	transformErrors map[string][4]error
	bytes           int64
	maxProfiles     int
	sourceIntent    RenderingIntent
}

// sceneBitmapGlyph 保存位图字形的设备空间逆变换、源覆盖与重采样度量
type sceneBitmapGlyph struct {
	mask    *image.Alpha
	inverse Matrix
	width   int
	height  int
	radiusX float64
	radiusY float64
	bounds  image.Rectangle
}

// sceneBitmapNode 保存平衡包围盒树节点，叶节点以负子节点标识单个字形
type sceneBitmapNode struct {
	bounds image.Rectangle
	left   int
	right  int
	glyph  int
}

// sceneBitmapIndex 保存仅与字形数量成比例的空间索引，不按设备面积或图块数量分配
type sceneBitmapIndex struct {
	glyphs []sceneBitmapGlyph
	nodes  []sceneBitmapNode
}

// boldEdgeY 标识斜边与扫描带纵坐标的唯一交点键，用于统一近似与精确交点坐标
type boldEdgeY struct {
	line geometryEdge
	y    float64
}

// boldContourKey 标识单次绘制内相同字形轮廓与展开容差的设计空间去共边缓存键
type boldContourKey struct {
	geometry  *Geometry
	tolerance uint64
}

// boldContourEntry 缓存设计空间去共边闭合轮廓及对应预算度量
type boldContourEntry struct {
	contours   [][]Point
	srcEdges   int
	phase1Work uint64
}

// boldLineEvent 保存斜边扁平扫描事件，通过紧凑edgeID消除按边分桶与32字节键复制
type boldLineEvent struct {
	value  float64
	x      float64
	edgeID int32
	delta  int32
}

// boldHorizEvent 保存水平边扁平扫描事件，通过紧凑edgeID消除按纵坐标分桶小切片分配
type boldHorizEvent struct {
	y      float64
	value  float64
	edgeID int32
	delta  int32
}

// boldCancelItem 保存边抵消排序项及原始索引
type boldCancelItem struct {
	edge    geometryEdge
	origIdx int32
	dir     int8
}

// boldScratch 保存粗体轮廓展开跨字形复用的扁平工作缓冲，避免高频小对象分配
type boldScratch struct {
	prepared    []rasterEdge
	edgeTable   []geometryEdge
	vertices    []float64
	active      []rasterEdge
	band        []rasterBandEdge
	lineEvents  []boldLineEvent
	lineBuckets []boldLineEvent
	lineCounts  []int
	lineOffsets []int
	horizEvents []boldHorizEvent
	directed    []geometryEdge
	nodePoints  []Point
	nodeRanges  [][2]int
	fillEdges   []geometryEdge
	roundBuf    []Point
	cancelItems []boldCancelItem
	cancelKeep  []int8
}

// rasterRegion 保存设备空间闭合边集及其独立填充规则
type rasterRegion struct {
	edges []geometryEdge
	rule  GeometryFillRule
}

// rasterEdge 保存按纵坐标递增排列的端点、有效扫描范围及原始方向
type rasterEdge struct {
	start, end  Point
	first, last int
	direction   int
	region      int
}

// rasterAliasedCrossing 保存像素中心扫描线的整数列交点及方向
type rasterAliasedCrossing struct {
	col       int
	direction int
	region    int
}

// rasterScratch 保存单工作Goroutine独占的可复用扫描线缓冲，减少重复堆分配
type rasterScratch struct {
	prepared    []rasterEdge
	preparedBuf []rasterEdge
	active      []rasterEdge
	aliased     []rasterAliasedCrossing
	band        []rasterBandEdge
	divisions   []float64
	difference  []float64
	winding     []int
}

// rasterAreaBoundary 保存横向线性边界的精确积分参数，端点按横坐标排序
type rasterAreaBoundary struct {
	low   big.Rat
	high  big.Rat
	width big.Rat
}

// rasterAreaInterval 保存包含精确结果的向外舍入区间，不用于修改几何拓扑
type rasterAreaInterval struct {
	low  float64
	high float64
}

// rasterBandEdge 保存扫描带两端的交点及原始有向边
type rasterBandEdge struct {
	edge rasterEdge
	lo   float64
	hi   float64
}

// rasterBandPosition 保留交叉事件的精确纵坐标，普通顶点直接使用原始浮点值
type rasterBandPosition struct {
	value float64
	exact *big.Rat
}

// rasterRegionYEdge 保存按纵坐标升序排列的非水平边及水平范围，供视觉画刷快速区间射线判定使用
type rasterRegionYEdge struct {
	a, b      Point
	minX      float64
	maxX      float64
	direction int
}

// rasterRegionYIndex 保存单个填充区域的Y轴排序边表与前缀最大上界，加速VisualBrush逐点包含检测
type rasterRegionYIndex struct {
	minX       float64
	minY       float64
	maxY       float64
	edges      []rasterRegionYEdge
	prefixMaxY []float64
}

// rasterRegionYSpan 缓存单个填充区域在当前图块Y区间内的预二分索引切片边界，避免预算计费与扫描重复二分
type rasterRegionYSpan struct {
	start int
	end   int
	valid bool
}

// DefaultRenderLimits 返回默认的单次绘制资源上限
// 返回: RenderLimits 资源上限
func DefaultRenderLimits() RenderLimits {
	o := defaultSceneRenderOptions()
	return RenderLimits{MaxPixels: o.pixels, MaxElements: o.elements, MaxEdges: o.edges, MaxWork: o.work, MaxGlyphs: o.glyphs, MaxFonts: o.fonts, MaxFontBytes: o.fontBytes, MaxImages: o.images, MaxImagePixels: o.imagePixels, MaxImageBytes: o.imageBytes, MaxProfiles: o.profiles, MaxProfileBytes: o.profileBytes}
}

// DefaultRenderOptions 返回九十六DPI、白色背景及八倍线性采样的默认绘制参数
// 返回: RenderOptions 绘制参数
func DefaultRenderOptions() RenderOptions {
	o := defaultSceneRenderOptions()
	return RenderOptions{DPI: 96, Background: color.White, ColorSpace: ColorSRGB, Samples: o.samples, Tolerance: o.tolerance, Limits: DefaultRenderLimits()}
}

// renderPageBounds 取页面四角经有效变换后的最小整像素范围，转换为整数前检查设备坐标上限
// 入参: page 页面尺寸, transform 有效变换, samples 线性采样数
// 返回: image.Rectangle 保留设备原点的整像素范围, error 数值或坐标容量错误
func renderPageBounds(page *Page, transform Matrix, samples int) (image.Rectangle, error) {
	minimum, maximum := Point{math.Inf(1), math.Inf(1)}, Point{math.Inf(-1), math.Inf(-1)}
	for _, corner := range []Point{{}, {page.Width, 0}, {page.Width, page.Height}, {0, page.Height}} {
		point := transform.Transform(corner)
		if !finite2(point.X, point.Y) {
			return image.Rectangle{}, fmt.Errorf("%w: render page bounds", ErrLimit)
		}
		minimum.X, minimum.Y = min(minimum.X, point.X), min(minimum.Y, point.Y)
		maximum.X, maximum.Y = max(maximum.X, point.X), max(maximum.Y, point.Y)
	}
	x0, y0, x1, y1 := math.Floor(minimum.X), math.Floor(minimum.Y), math.Ceil(maximum.X), math.Ceil(maximum.Y)
	limit := float64((1 << 30) / samples)
	if x0 < -limit || y0 < -limit || x1 > limit || y1 > limit {
		return image.Rectangle{}, fmt.Errorf("%w: render device bounds", ErrLimit)
	}
	return image.Rect(int(x0), int(y0), int(x1), int(y1)), nil
}

// deviceRenderConfiguration 复制绘制配置并为设备输出选择缺省线性合成空间
// 入参: options 可选绘制参数
// 返回: RenderOptions 本次调用独占的参数
func deviceRenderConfiguration(options *RenderOptions) RenderOptions {
	var result RenderOptions
	if options != nil {
		result = *options
	}
	if result.ColorSpace == ColorUnknown {
		result.ColorSpace = ColorScRGB
	}
	return result
}

// newDeviceRenderStateMode 在打印原生输出时延后准备未使用的目标转换方向
// 入参: ctx 取消Context, options 目标配置, render 绘制预算, lazy 是否按实际使用准备目标表
// 返回: *deviceRenderState 私有状态, error 配置、profile或预算错误
func newDeviceRenderStateMode(ctx context.Context, options *DeviceColorTarget, render RenderOptions, lazy bool) (*deviceRenderState, error) {
	settings, _, err := render.settings(ctx)
	if err != nil {
		return nil, err
	}
	if err := checkContext(settings.context); err != nil {
		return nil, err
	}
	if options == nil || len(options.Profile) == 0 || options.Intent > IntentAbsoluteColorimetric || options.SourceIntent > IntentAbsoluteColorimetric || options.MaxBytes < 0 {
		return nil, fmt.Errorf("%w: device color target", ErrInvalid)
	}
	if settings.profiles < 1 || int64(len(options.Profile)) > settings.profileBytes {
		return nil, fmt.Errorf("%w: device target profile budget", ErrLimit)
	}
	if uint64(len(options.Profile)) > settings.work {
		return nil, fmt.Errorf("%w: device target preparation work", ErrLimit)
	}
	data := append([]byte(nil), options.Profile...)
	profile, err := parseICCProfile(data)
	if err != nil {
		return nil, err
	}
	if len(profile.data) != len(data) {
		return nil, fmt.Errorf("%w: trailing target ICC data", ErrInvalid)
	}
	intent := uint32(1)
	if options.Intent != IntentDefault {
		intent = uint32(options.Intent - 1)
	}
	target, err := newICCTarget(profile, intent)
	if err != nil {
		return nil, err
	}
	if !lazy {
		target, err = prepareICCTargetDirection(target, settings.context)
		if err != nil {
			return nil, err
		}
	}
	limit := options.MaxBytes
	if limit == 0 {
		limit = 64 << 20
	}
	work := uint64(8 + profile.channels*4)
	if !lazy {
		work = iccTargetWork(target)
	}
	return &deviceRenderState{target: target, sourceIntent: options.SourceIntent, explicitIntent: options.Intent, maxBytes: limit, prepareWork: uint64(len(data)), pixelWork: work, printProfileHash: sha256.Sum256(data)}, nil
}

// iccTargetWork 预计算每像素转换权重，纳入网格角点、曲线和逆采样表查找上界
// 入参: target 已准备的目标转换
// 返回: uint64 有界工作量权重
func iccTargetWork(target *iccTargetTransform) uint64 {
	work := uint64(32 + target.profile.channels*8)
	if target.pipeline != nil {
		for _, stage := range target.pipeline.stages {
			switch stage.kind {
			case iccStageCLUT:
				work += uint64((1 << len(stage.grid)) * stage.outputs * 2)
			case iccStageMatrix:
				work += 24
			case iccStageFloatMatrix:
				work += uint64(stage.inputs*stage.outputs+stage.outputs) * 2
			case iccStageCurves:
				work += uint64(len(stage.curves) * 4)
			case iccStageSegmentedCurves:
				work += uint64(len(stage.segCurves) * 8)
			}
		}
	} else {
		for _, prepared := range target.inverse[:target.profile.channels] {
			curve := prepared.curve
			if curve.kind == iccCurveSampled {
				for count := len(curve.values) / curve.precision; count > 0; count /= 2 {
					work += 4
				}
			}
		}
	}
	return work
}

// validateRenderSurface 校验隔离表面的工作空间、坐标范围与像素预算
// 入参: bounds 像素坐标范围, space 合成空间, maxPixels 本次允许的像素数
// 返回: int 表面像素总数, error 参数或资源限制错误
func validateRenderSurface(bounds image.Rectangle, space renderColorSpace, maxPixels int) (int, error) {
	if space != renderSRGB && space != renderScRGB {
		return 0, fmt.Errorf("%w: surface color space", ErrUnsupported)
	}
	if maxPixels < 0 || bounds.Min.X > bounds.Max.X || bounds.Min.Y > bounds.Max.Y {
		return 0, fmt.Errorf("%w: surface bounds or pixel budget", ErrInvalid)
	}
	if bounds.Min.X < -(1<<30) || bounds.Min.Y < -(1<<30) || bounds.Max.X > 1<<30 || bounds.Max.Y > 1<<30 {
		return 0, fmt.Errorf("%w: surface coordinate range", ErrLimit)
	}
	width, height := uint64(int64(bounds.Max.X)-int64(bounds.Min.X)), uint64(int64(bounds.Max.Y)-int64(bounds.Min.Y))
	if width > rasterMaxDimension || height > rasterMaxDimension {
		return 0, fmt.Errorf("%w: surface dimensions", ErrLimit)
	}
	count := width * height
	if count > uint64(maxPixels) || count > uint64(^uint(0)>>1)/32 {
		return 0, fmt.Errorf("%w: surface pixel budget", ErrLimit)
	}
	return int(count), nil
}

// allocRenderSurfaceRaw 按已校验尺寸从对象池或堆分配未预清零渲染表面，调用方须以resetUniform初始化后再读写
// 入参: bounds 像素坐标范围, space 合成空间, count 已校验的表面像素总数
// 返回: *renderSurface 独立渲染表面
func allocRenderSurfaceRaw(bounds image.Rectangle, space renderColorSpace, count int) *renderSurface {
	if count > 0 && count <= renderSurfacePoolMax {
		if pooled, ok := renderSurfacePool.Get().(*renderSurface); ok && pooled != nil && cap(pooled.pixels) >= count {
			pooled.bounds = bounds
			pooled.space = space
			pooled.pixels = pooled.pixels[:count]
			pooled.reserved = 0
			pooled.lazy = false
			pooled.dirtyRows = 0
			pooled.pixelMode = false
			pooled.compactU8 = false
			pooled.hasAfterBounds = false
			pooled.afterBounds = image.Rectangle{}
			return pooled
		}
	}
	return &renderSurface{bounds: bounds, space: space, pixels: make([]renderColor, count)}
}

// releaseRenderSurface 将常规尺寸图块表面及其关联缓冲归还有界对象池，超大缓冲交由GC回收
// 入参: s 不再使用的临时渲染表面
func releaseRenderSurface(s *renderSurface) {
	if s == nil || s.pixels == nil {
		return
	}
	canPool := cap(s.pixels) > 0 && cap(s.pixels) <= renderSurfacePoolMax
	if cap(s.pixU8) > renderSurfaceU8PoolMax {
		s.pixU8 = nil
	}
	if cap(s.coarse) > len(s.coarseBuf) {
		s.coarse = nil
	}
	s.reserved = 0
	s.lazy = false
	s.dirtyRows = 0
	s.pixelMode = false
	s.compactU8 = false
	s.hasAfterBounds = false
	s.afterBounds = image.Rectangle{}
	s.coarse = nil
	s.subMask = [32]uint32{}
	if canPool {
		s.pixels = s.pixels[:cap(s.pixels)]
		renderSurfacePool.Put(s)
		return
	}
	s.pixels = nil
	s.pixU8 = nil
}

// exactU8RenderColor 判断预乘颜色是否可由八位全不透明sRGB或全透明像素无损精确表示
// 入参: c 预乘颜色
// 返回: uint32 小端打包的RGBA字节, bool 是否可无损表示
func exactU8RenderColor(c renderColor) (uint32, bool) {
	if c == (renderColor{}) {
		return 0, true
	}
	if c.a != 1 || c.r < 0 || c.r > 1 || c.g < 0 || c.g > 1 || c.b < 0 || c.b > 1 {
		return 0, false
	}
	r8 := uint8(c.r*255 + 0.5)
	g8 := uint8(c.g*255 + 0.5)
	b8 := uint8(c.b*255 + 0.5)
	if imageByteToUnit[r8] != c.r || imageByteToUnit[g8] != c.g || imageByteToUnit[b8] != c.b {
		return 0, false
	}
	return uint32(r8) | uint32(g8)<<8 | uint32(b8)<<16 | 0xFF000000, true
}

// unpackU8RenderColor 将紧凑八位子像素字节还原为逐比特等价的预乘颜色
// 入参: r 红色字节, g 绿色字节, b 蓝色字节, a 透明度字节(0或255)
// 返回: renderColor 预乘颜色
func unpackU8RenderColor(r, g, b, a uint8) renderColor {
	if a == 0 {
		return renderColor{}
	}
	return renderColor{imageByteToUnit[r], imageByteToUnit[g], imageByteToUnit[b], 1}
}

// downsampleCellU8ToRenderColor 按与向量降采样内核一致的二叉树顺序将紧凑八位子像素块降采样为预乘颜色
// 入参: cell 块连续排布的RGBA子像素字节切片, samples 线性采样倍率(2/4/8)
// 返回: renderColor 降采样后的预乘颜色
func downsampleCellU8ToRenderColor(cell []byte, samples int) renderColor {
	switch samples {
	case 2:
		_ = cell[15]
		p0 := unpackU8RenderColor(cell[0], cell[1], cell[2], cell[3])
		p1 := unpackU8RenderColor(cell[4], cell[5], cell[6], cell[7])
		p2 := unpackU8RenderColor(cell[8], cell[9], cell[10], cell[11])
		p3 := unpackU8RenderColor(cell[12], cell[13], cell[14], cell[15])
		if p0 == p1 && p0 == p2 && p0 == p3 {
			return p0
		}
		return renderColorScale(renderColorAdd(renderColorAdd(p0, p1), renderColorAdd(p2, p3)), 0.25)
	case 4:
		_ = cell[63]
		var rs [4]renderColor
		for j := range 4 {
			off := j * 16
			c0 := unpackU8RenderColor(cell[off], cell[off+1], cell[off+2], cell[off+3])
			c1 := unpackU8RenderColor(cell[off+4], cell[off+5], cell[off+6], cell[off+7])
			c2 := unpackU8RenderColor(cell[off+8], cell[off+9], cell[off+10], cell[off+11])
			c3 := unpackU8RenderColor(cell[off+12], cell[off+13], cell[off+14], cell[off+15])
			rs[j] = renderColorAdd(renderColorAdd(c0, c1), renderColorAdd(c2, c3))
		}
		return renderColorScale(renderColorAdd(renderColorAdd(rs[0], rs[1]), renderColorAdd(rs[2], rs[3])), 0.0625)
	default:
		_ = cell[255]
		var rs [8]renderColor
		for j := range 8 {
			off := j * 32
			c0 := unpackU8RenderColor(cell[off], cell[off+1], cell[off+2], cell[off+3])
			c1 := unpackU8RenderColor(cell[off+4], cell[off+5], cell[off+6], cell[off+7])
			c2 := unpackU8RenderColor(cell[off+8], cell[off+9], cell[off+10], cell[off+11])
			c3 := unpackU8RenderColor(cell[off+12], cell[off+13], cell[off+14], cell[off+15])
			c4 := unpackU8RenderColor(cell[off+16], cell[off+17], cell[off+18], cell[off+19])
			c5 := unpackU8RenderColor(cell[off+20], cell[off+21], cell[off+22], cell[off+23])
			c6 := unpackU8RenderColor(cell[off+24], cell[off+25], cell[off+26], cell[off+27])
			c7 := unpackU8RenderColor(cell[off+28], cell[off+29], cell[off+30], cell[off+31])
			lo := renderColorAdd(renderColorAdd(c0, c1), renderColorAdd(c2, c3))
			hi := renderColorAdd(renderColorAdd(c4, c5), renderColorAdd(c6, c7))
			rs[j] = renderColorAdd(lo, hi)
		}
		top := renderColorAdd(renderColorAdd(rs[0], rs[1]), renderColorAdd(rs[2], rs[3]))
		bot := renderColorAdd(renderColorAdd(rs[4], rs[5]), renderColorAdd(rs[6], rs[7]))
		return renderColorScale(renderColorAdd(top, bot), 0.015625)
	}
}

// downsample8x8CellU8ToNRGBA 对8x8紧凑八位子像素块执行整数累加快速降采样，对半整数边界与透明混合回退至精确树形求值确保逐比特等价
// 入参: cell 长度不小于256字节的8x8块连续子像素切片
// 返回: color.NRGBA 八位非预乘颜色, bool 是否全透明跳过写入
func downsample8x8CellU8ToNRGBA(cell []byte) (color.NRGBA, bool) {
	_ = cell[255]
	var sumR, sumG, sumB, sumA uint32
	for i := 0; i < 256; i += 4 {
		sumR += uint32(cell[i])
		sumG += uint32(cell[i+1])
		sumB += uint32(cell[i+2])
		sumA += uint32(cell[i+3])
	}
	if sumA == 0 {
		return color.NRGBA{}, true
	}
	if sumA == 64*255 && sumR&63 != 32 && sumG&63 != 32 && sumB&63 != 32 {
		return color.NRGBA{
			R: uint8((sumR + 32) >> 6),
			G: uint8((sumG + 32) >> 6),
			B: uint8((sumB + 32) >> 6),
			A: 255,
		}, false
	}
	c := downsampleCellU8ToRenderColor(cell, 8)
	if c == (renderColor{}) {
		return color.NRGBA{}, true
	}
	alpha := uint8(math.Floor(c.a*255 + 0.5))
	if alpha == 0 {
		return color.NRGBA{}, true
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
	}, false
}

// maskRowNonZero 以字长步进快速判断二值覆盖掩模行是否包含任意非零像素
// 入参: row 二值掩模行切片
// 返回: bool 是否存在非零覆盖
func maskRowNonZero(row []byte) bool {
	i := 0
	for ; i+8 <= len(row); i += 8 {
		if binary.LittleEndian.Uint64(row[i:]) != 0 {
			return true
		}
	}
	for ; i < len(row); i++ {
		if row[i] != 0 {
			return true
		}
	}
	return false
}

// rectAxisMask 返回半开子像素区间[lo,hi)对应的低位可见掩模
// 入参: lo 起始子像素偏移, hi 结束子像素偏移
// 返回: uint8 对应子像素位掩模
func rectAxisMask(lo, hi int) uint8 {
	return uint8(((1 << uint(hi-lo)) - 1) << uint(lo))
}

// axisProductBitMask 将单像素X与Y子像素掩模外积为按sy*samples+sx排布的64位覆盖位图
// 入参: xMask X轴子像素掩模, yMask Y轴子像素掩模, samples 线性采样倍率(2/4/8)
// 返回: uint64 64位子像素覆盖位图
func axisProductBitMask(xMask, yMask uint8, samples int) uint64 {
	if xMask == 0 || yMask == 0 {
		return 0
	}
	if samples == 8 && xMask == 0xFF && yMask == 0xFF {
		return ^uint64(0)
	}
	var out uint64
	m := yMask
	for m != 0 {
		sy := bits.TrailingZeros8(m)
		m &= m - 1
		out |= uint64(xMask) << uint(sy*samples)
	}
	return out
}

// maskCellBitMask 读取二值覆盖掩模在单个输出像素子区间内的64位覆盖位图
// 入参: mask 二值覆盖掩模, gx0 输出像素子像素起点X, gy0 输出像素子像素起点Y, bounds 有效子像素裁剪范围, samples 线性采样倍率(2/4/8)
// 返回: uint64 按sy*samples+sx排布的覆盖位图
func maskCellBitMask(mask *image.Alpha, gx0, gy0 int, bounds image.Rectangle, samples int) uint64 {
	if samples == 8 && gx0 >= bounds.Min.X && gx0+8 <= bounds.Max.X && gy0 >= bounds.Min.Y && gy0+8 <= bounds.Max.Y {
		mBase := (gy0-mask.Rect.Min.Y)*mask.Stride + (gx0 - mask.Rect.Min.X)
		ms := mask.Stride
		w0 := binary.LittleEndian.Uint64(mask.Pix[mBase:])
		w1 := binary.LittleEndian.Uint64(mask.Pix[mBase+ms:])
		w2 := binary.LittleEndian.Uint64(mask.Pix[mBase+ms*2:])
		w3 := binary.LittleEndian.Uint64(mask.Pix[mBase+ms*3:])
		w4 := binary.LittleEndian.Uint64(mask.Pix[mBase+ms*4:])
		w5 := binary.LittleEndian.Uint64(mask.Pix[mBase+ms*5:])
		w6 := binary.LittleEndian.Uint64(mask.Pix[mBase+ms*6:])
		w7 := binary.LittleEndian.Uint64(mask.Pix[mBase+ms*7:])
		if w0|w1|w2|w3|w4|w5|w6|w7 == 0 {
			return 0
		}
		if w0&w1&w2&w3&w4&w5&w6&w7 == ^uint64(0) {
			return ^uint64(0)
		}
		return (((w0 & 0x0101010101010101) * 0x0102040810204080) >> 56) |
			((((w1 & 0x0101010101010101) * 0x0102040810204080) >> 56) << 8) |
			((((w2 & 0x0101010101010101) * 0x0102040810204080) >> 56) << 16) |
			((((w3 & 0x0101010101010101) * 0x0102040810204080) >> 56) << 24) |
			((((w4 & 0x0101010101010101) * 0x0102040810204080) >> 56) << 32) |
			((((w5 & 0x0101010101010101) * 0x0102040810204080) >> 56) << 40) |
			((((w6 & 0x0101010101010101) * 0x0102040810204080) >> 56) << 48) |
			((((w7 & 0x0101010101010101) * 0x0102040810204080) >> 56) << 56)
	}
	subX0 := max(bounds.Min.X, gx0) - gx0
	subX1 := min(bounds.Max.X, gx0+samples) - gx0
	subY0 := max(bounds.Min.Y, gy0) - gy0
	subY1 := min(bounds.Max.Y, gy0+samples) - gy0
	var out uint64
	for sy := subY0; sy < subY1; sy++ {
		rowOff := (gy0+sy-mask.Rect.Min.Y)*mask.Stride + (gx0 - mask.Rect.Min.X)
		rowBase := uint(sy * samples)
		for sx := subX0; sx < subX1; sx++ {
			if mask.Pix[rowOff+sx] != 0 {
				out |= 1 << (rowBase + uint(sx))
			}
		}
	}
	return out
}

// colorProfileUnusable 仅分类完整ICC数据的解析或转换错误，不用于包读取及引用错误
// 入参: err ICC解析或转换错误
// 返回: bool 是否为不可用配置文件，预算和取消始终不可回退
func colorProfileUnusable(err error) bool {
	return !errors.Is(err, ErrLimit) && !errors.Is(err, context.Canceled) && !errors.Is(err, context.DeadlineExceeded) && (errors.Is(err, ErrInvalid) || errors.Is(err, ErrUnsupported))
}

// acquireBoldScratch 从复用池借用粗体展开扁平工作缓冲
// 返回: *boldScratch 可复用工作缓冲
func acquireBoldScratch() *boldScratch {
	if pooled, ok := boldScratchPool.Get().(*boldScratch); ok && pooled != nil {
		return pooled
	}
	return &boldScratch{}
}

// releaseBoldScratch 重置并归还粗体展开扁平工作缓冲，超大缓冲交由GC回收
// 入参: sc 待归还工作缓冲
func releaseBoldScratch(sc *boldScratch) {
	if sc == nil {
		return
	}
	const maxCap = 1 << 18
	if cap(sc.prepared) > maxCap {
		sc.prepared = nil
	} else {
		sc.prepared = sc.prepared[:0]
	}
	if cap(sc.edgeTable) > maxCap {
		sc.edgeTable = nil
	} else {
		sc.edgeTable = sc.edgeTable[:0]
	}
	if cap(sc.vertices) > maxCap {
		sc.vertices = nil
	} else {
		sc.vertices = sc.vertices[:0]
	}
	if cap(sc.active) > maxCap {
		sc.active = nil
	} else {
		sc.active = sc.active[:0]
	}
	if cap(sc.band) > maxCap {
		sc.band = nil
	} else {
		sc.band = sc.band[:0]
	}
	if cap(sc.lineEvents) > maxCap {
		sc.lineEvents = nil
	} else {
		sc.lineEvents = sc.lineEvents[:0]
	}
	if cap(sc.lineBuckets) > maxCap {
		sc.lineBuckets = nil
	} else {
		sc.lineBuckets = sc.lineBuckets[:0]
	}
	if cap(sc.lineCounts) > maxCap {
		sc.lineCounts = nil
	} else {
		sc.lineCounts = sc.lineCounts[:0]
	}
	if cap(sc.lineOffsets) > maxCap {
		sc.lineOffsets = nil
	} else {
		sc.lineOffsets = sc.lineOffsets[:0]
	}
	if cap(sc.horizEvents) > maxCap {
		sc.horizEvents = nil
	} else {
		sc.horizEvents = sc.horizEvents[:0]
	}
	if cap(sc.directed) > maxCap {
		sc.directed = nil
	} else {
		sc.directed = sc.directed[:0]
	}
	if cap(sc.nodePoints) > maxCap {
		sc.nodePoints = nil
	} else {
		sc.nodePoints = sc.nodePoints[:0]
	}
	if cap(sc.nodeRanges) > maxCap {
		sc.nodeRanges = nil
	} else {
		sc.nodeRanges = sc.nodeRanges[:0]
	}
	if cap(sc.fillEdges) > maxCap {
		sc.fillEdges = nil
	} else {
		sc.fillEdges = sc.fillEdges[:0]
	}
	if cap(sc.roundBuf) > 1024 {
		sc.roundBuf = nil
	} else {
		sc.roundBuf = sc.roundBuf[:0]
	}
	if cap(sc.cancelItems) > maxCap {
		sc.cancelItems = nil
	} else {
		sc.cancelItems = sc.cancelItems[:0]
	}
	if cap(sc.cancelKeep) > maxCap {
		sc.cancelKeep = nil
	} else {
		sc.cancelKeep = sc.cancelKeep[:0]
	}
	boldScratchPool.Put(sc)
}

// boldComputeContours 在设计空间执行无内部共边闭合轮廓提取，不修改共享渲染器状态以支持多核并发
// 入参: ctx 取消Context, geometry 字形几何, tolerance 设计空间展开容差, maxEdges 源边数预算上限, maxWork 工作预算上限, maxExact 精确算术预算上限, sc 独占工作缓冲
// 返回: boldContourEntry 提取结果与预算消耗, int 消耗精确算术次数, error 几何、数值、取消或预算错误
func boldComputeContours(ctx context.Context, geometry *Geometry, tolerance float64, maxEdges int, maxWork uint64, maxExact int, sc *boldScratch) (boldContourEntry, int, error) {
	var usedWork uint64
	charge := func(count uint64) error {
		if ctx != nil {
			if err := ctx.Err(); err != nil {
				return err
			}
		}
		if count > maxWork-usedWork {
			return fmt.Errorf("%w: scene work budget", ErrLimit)
		}
		usedWork += count
		return nil
	}
	edges, err := geometryFillEdges(geometry, IdentityMatrix(), tolerance, maxEdges)
	if err != nil {
		return boldContourEntry{}, 0, err
	}
	if len(edges) > rasterMaxEdges {
		return boldContourEntry{}, 0, fmt.Errorf("%w: bold source edge count", ErrLimit)
	}
	if err := charge(uint64(len(edges)) * 4); err != nil {
		return boldContourEntry{}, 0, err
	}
	prepared := sc.prepared[:0]
	vertices := sc.vertices[:0]
	for _, edge := range edges {
		a, b, direction := edge.start, edge.end, 1
		if a.Y == b.Y {
			continue
		}
		if a.Y > b.Y {
			a, b, direction = b, a, -1
		}
		prepared = append(prepared, rasterEdge{start: a, end: b, direction: direction})
		vertices = append(vertices, a.Y, b.Y)
	}
	slices.SortFunc(prepared, func(a, b rasterEdge) int {
		if c := cmp.Compare(a.start.Y, b.start.Y); c != 0 {
			return c
		}
		if c := cmp.Compare(a.start.X, b.start.X); c != 0 {
			return c
		}
		if c := cmp.Compare(a.end.Y, b.end.Y); c != 0 {
			return c
		}
		return cmp.Compare(a.end.X, b.end.X)
	})
	edgeTable := sc.edgeTable[:0]
	for i := range prepared {
		cur := geometryEdge{prepared[i].start, prepared[i].end}
		if len(edgeTable) == 0 || edgeTable[len(edgeTable)-1] != cur {
			edgeTable = append(edgeTable, cur)
		}
		prepared[i].first = len(edgeTable) - 1
	}
	slices.Sort(vertices)
	vertices = slices.Compact(vertices)
	active := sc.active[:0]
	if cap(sc.band) < len(prepared) {
		sc.band = make([]rasterBandEdge, 0, max(64, len(prepared)))
	}
	band := sc.band[:0]
	lineEvents := sc.lineEvents[:0]
	horizEvents := sc.horizEvents[:0]
	var exactPos map[float64]rasterBandPosition
	regions := []rasterRegion{{rule: geometry.FillRule}}
	winding := []int{0}
	work, charged := uint64(0), uint64(0)
	eventCount := 0
	exactRem := maxExact
	emit := func(lower, upper rasterBandPosition, left, right rasterBandEdge) error {
		if err := charge(work - charged); err != nil {
			return err
		}
		charged = work
		if left.lo == right.lo && left.hi == right.hi {
			return nil
		}
		lo, hi := lower.value, upper.value
		if lower.exact != nil {
			lo, _ = lower.exact.Float64()
		}
		if upper.exact != nil {
			hi, _ = upper.exact.Float64()
		}
		if !finite2(lo, hi) || hi <= lo || left.lo > right.lo || left.hi > right.hi {
			return fmt.Errorf("%w: bold span numerical range", ErrLimit)
		}
		if lo == 0 {
			lo = 0
		}
		if hi == 0 {
			hi = 0
		}
		left.lo, left.hi = boldCanonicalZero(left.lo), boldCanonicalZero(left.hi)
		right.lo, right.hi = boldCanonicalZero(right.lo), boldCanonicalZero(right.hi)
		if lower.exact != nil {
			if exactPos == nil {
				exactPos = make(map[float64]rasterBandPosition)
			}
			exactPos[lo] = lower
		}
		if upper.exact != nil {
			if exactPos == nil {
				exactPos = make(map[float64]rasterBandPosition)
			}
			exactPos[hi] = upper
		}
		if eventCount > rasterMaxEdges-4 {
			return fmt.Errorf("%w: bold boundary edge budget", ErrLimit)
		}
		eventCount += 4
		leftID := int32(left.edge.first)
		rightID := int32(right.edge.first)
		horizEvents = append(horizEvents,
			boldHorizEvent{y: lo, value: left.lo, edgeID: leftID, delta: 1},
			boldHorizEvent{y: lo, value: right.lo, edgeID: rightID, delta: -1},
			boldHorizEvent{y: hi, value: left.hi, edgeID: leftID, delta: -1},
			boldHorizEvent{y: hi, value: right.hi, edgeID: rightID, delta: 1},
		)
		lineEvents = append(lineEvents,
			boldLineEvent{value: lo, x: left.lo, edgeID: leftID, delta: -1},
			boldLineEvent{value: hi, x: left.hi, edgeID: leftID, delta: 1},
			boldLineEvent{value: lo, x: right.lo, edgeID: rightID, delta: 1},
			boldLineEvent{value: hi, x: right.hi, edgeID: rightID, delta: -1},
		)
		return nil
	}
	next := 0
	for i := 1; i < len(vertices); i++ {
		if err := charge(uint64(len(prepared))); err != nil {
			return boldContourEntry{}, 0, err
		}
		lo, hi := vertices[i-1], vertices[i]
		retained := active[:0]
		for _, edge := range active {
			if edge.end.Y >= hi {
				retained = append(retained, edge)
			}
		}
		active = retained
		for next < len(prepared) && prepared[next].start.Y <= lo {
			if prepared[next].end.Y >= hi {
				active = append(active, prepared[next])
			}
			next++
		}
		if len(active) == 0 {
			continue
		}
		if err := rasterBandSpans(active, band, lo, hi, regions, 1, winding, &work, rasterMaxWork, &exactRem, emit); err != nil {
			return boldContourEntry{}, 0, err
		}
		if err := charge(work - charged); err != nil {
			return boldContourEntry{}, 0, err
		}
		charged = work
	}
	sc.prepared = prepared[:0]
	sc.edgeTable = edgeTable
	sc.vertices = vertices[:0]
	sc.active = active[:0]
	sc.band = band[:0]
	sc.lineEvents = lineEvents
	sc.horizEvents = horizEvents
	contours, err := boldFlatContours(sc, exactPos, &exactRem, charge)
	sc.edgeTable = sc.edgeTable[:0]
	sc.lineEvents = sc.lineEvents[:0]
	sc.horizEvents = sc.horizEvents[:0]
	if err != nil {
		return boldContourEntry{}, 0, err
	}
	return boldContourEntry{contours: contours, srcEdges: len(edges), phase1Work: usedWork}, maxExact - exactRem, nil
}

// boldExpandContours 按给定设备变换与半宽将闭合轮廓向外扩张并抵消重合反向边，不修改共享渲染器状态
// 入参: ctx 取消Context, contours 设计空间闭合轮廓, radius 设计空间扩张半径, transform 有效设备变换, tolerance 输出容差, samples 线性采样倍率, aliased 是否保留输出像素坐标, maxWork 工作预算上限, sc 独占工作缓冲
// 返回: rasterRegion 独立粗体区域, uint64 消耗工作量, error 数值、取消或预算错误
func boldExpandContours(ctx context.Context, contours [][]Point, radius float64, transform Matrix, tolerance float64, samples int, aliased bool, maxWork uint64, sc *boldScratch) (rasterRegion, uint64, error) {
	var usedWork uint64
	charge := func(count uint64) error {
		if ctx != nil {
			if err := ctx.Err(); err != nil {
				return err
			}
		}
		if count > maxWork-usedWork {
			return fmt.Errorf("%w: scene work budget", ErrLimit)
		}
		usedWork += count
		return nil
	}
	builder := strokeOutlineBuilder{
		fill:      geometryFillBuilder{edges: sc.fillEdges[:0], tolerance: tolerance / 2, maxEdges: rasterMaxEdges},
		transform: transform,
		radius:    radius,
		roundBuf:  sc.roundBuf[:0],
	}
	for _, points := range contours {
		before := len(builder.fill.edges)
		if err := builder.boldOutline(points); err != nil {
			return rasterRegion{}, 0, err
		}
		if err := charge(uint64(len(builder.fill.edges) - before)); err != nil {
			return rasterRegion{}, 0, err
		}
	}
	sc.roundBuf = builder.roundBuf[:0]
	expanded, err := boldCancelEdgesScratch(builder.fill.edges, charge, sc)
	if err != nil {
		sc.fillEdges = builder.fill.edges[:0]
		return rasterRegion{}, 0, err
	}
	owned := make([]geometryEdge, len(expanded))
	copy(owned, expanded)
	sc.fillEdges = builder.fill.edges[:0]
	if !aliased {
		scale := float64(samples)
		for i := range owned {
			owned[i].start.X *= scale
			owned[i].start.Y *= scale
			owned[i].end.X *= scale
			owned[i].end.Y *= scale
			if !finite4(owned[i].start.X, owned[i].start.Y, owned[i].end.X, owned[i].end.Y) {
				return rasterRegion{}, 0, fmt.Errorf("%w: scene sampling coordinates", ErrLimit)
			}
		}
	}
	return rasterRegion{edges: owned, rule: GeometryNonZero}, usedWork, nil
}

// cmpGeometryEdge 比较两条几何边的字典序，用于扁平事件排序与边抵消分组
// 入参: a 左边, b 右边
// 返回: int 比较结果(-1, 0, 1)
func cmpGeometryEdge(a, b geometryEdge) int {
	if c := cmp.Compare(a.start.X, b.start.X); c != 0 {
		return c
	}
	if c := cmp.Compare(a.start.Y, b.start.Y); c != 0 {
		return c
	}
	if c := cmp.Compare(a.end.X, b.end.X); c != 0 {
		return c
	}
	return cmp.Compare(a.end.Y, b.end.Y)
}

// cmpPoint 比较两个二维点的字典序，用于有向边起点排序与二分查找
// 入参: a 左点, b 右点
// 返回: int 比较结果(-1, 0, 1)
func cmpPoint(a, b Point) int {
	if c := cmp.Compare(a.X, b.X); c != 0 {
		return c
	}
	return cmp.Compare(a.Y, b.Y)
}

// boldFindPointNode 在升序点表中二分查找目标顶点索引
// 入参: nodes 升序去重顶点表, p 目标顶点
// 返回: int 命中索引，未命中为-1
func boldFindPointNode(nodes []Point, p Point) int {
	lo, hi := 0, len(nodes)
	for lo < hi {
		mid := int(uint(lo+hi) >> 1)
		c := cmpPoint(nodes[mid], p)
		if c == 0 {
			return mid
		}
		if c < 0 {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return -1
}

// boldFlatContours 以O(N)边号计数分桶与紧凑邻接区间替代嵌套哈希表，提取消除内部共边后的闭合粗体轮廓
// 入参: sc 复用的扁平工作缓冲, exactPos 含精确有理数纵坐标的映射表, exact 剩余精确计算次数, charge 工作量及取消检查函数
// 返回: [][]Point 闭合轮廓列表, error 边界、预算或取消错误
func boldFlatContours(sc *boldScratch, exactPos map[float64]rasterBandPosition, exact *int, charge func(uint64) error) ([][]Point, error) {
	lineEvents := sc.lineEvents
	horizEvents := sc.horizEvents
	edgeTable := sc.edgeTable
	numEdges := len(edgeTable)
	directed := sc.directed[:0]
	var conflictX map[boldEdgeY]float64
	if len(lineEvents) > 0 && numEdges > 0 {
		if cap(sc.lineCounts) < numEdges {
			sc.lineCounts = make([]int, numEdges)
		} else {
			sc.lineCounts = sc.lineCounts[:numEdges]
			clear(sc.lineCounts)
		}
		counts := sc.lineCounts
		for i := range lineEvents {
			counts[lineEvents[i].edgeID]++
		}
		if cap(sc.lineOffsets) < numEdges+1 {
			sc.lineOffsets = make([]int, numEdges+1)
		} else {
			sc.lineOffsets = sc.lineOffsets[:numEdges+1]
		}
		offsets := sc.lineOffsets
		total := 0
		for i := range numEdges {
			offsets[i] = total
			total += counts[i]
		}
		offsets[numEdges] = total
		if cap(sc.lineBuckets) < total {
			sc.lineBuckets = make([]boldLineEvent, total)
		} else {
			sc.lineBuckets = sc.lineBuckets[:total]
		}
		buckets := sc.lineBuckets
		for i := range numEdges {
			counts[i] = offsets[i]
		}
		for i := range lineEvents {
			ev := lineEvents[i]
			pos := counts[ev.edgeID]
			buckets[pos] = ev
			counts[ev.edgeID] = pos + 1
		}
		for edgeID := range numEdges {
			gStart, gEnd := offsets[edgeID], offsets[edgeID+1]
			groupLen := gEnd - gStart
			if groupLen == 0 {
				continue
			}
			if err := charge(uint64(groupLen) * uint64(1+bits.Len(uint(groupLen)))); err != nil {
				return nil, err
			}
			group := buckets[gStart:gEnd]
			ordered := true
			for k := 1; k < len(group); k++ {
				if group[k].value < group[k-1].value {
					ordered = false
					break
				}
			}
			if !ordered {
				if len(group) <= 16 {
					for k := 1; k < len(group); k++ {
						item := group[k]
						m := k - 1
						for m >= 0 && group[m].value > item.value {
							group[m+1] = group[m]
							m--
						}
						group[m+1] = item
					}
				} else {
					slices.SortFunc(group, func(a, b boldLineEvent) int { return cmp.Compare(a.value, b.value) })
				}
			}
			line := edgeTable[edgeID]
			winding := int32(0)
			var start Point
			for i := 0; i < len(group); {
				val := group[i].value
				x := group[i].x
				before := winding
				j := i
				conflict := false
				for j < len(group) && group[j].value == val {
					if group[j].x != x {
						conflict = true
					}
					winding += group[j].delta
					j++
				}
				if conflict {
					pos := rasterBandPosition{value: val}
					if p, ok := exactPos[val]; ok {
						pos = p
					}
					exactX, err := rasterBandExactFloat(rasterEdge{start: line.start, end: line.end}, pos, exact)
					if err != nil {
						return nil, err
					}
					x = boldCanonicalZero(exactX)
					if conflictX == nil {
						conflictX = make(map[boldEdgeY]float64)
					}
					conflictX[boldEdgeY{line: line, y: val}] = x
				}
				point := Point{X: x, Y: val}
				if winding != before {
					if before != 0 {
						a, c := start, point
						if before < 0 {
							a, c = c, a
						}
						directed = append(directed, geometryEdge{start: a, end: c})
					}
					start = point
				}
				i = j
			}
			if winding != 0 {
				return nil, fmt.Errorf("%w: open bold boundary interval", ErrInvalid)
			}
		}
	}
	if len(conflictX) != 0 {
		for i := range horizEvents {
			key := boldEdgeY{line: edgeTable[horizEvents[i].edgeID], y: horizEvents[i].y}
			if cx, hit := conflictX[key]; hit {
				horizEvents[i].value = cx
			}
		}
	}
	slices.SortFunc(horizEvents, func(a, b boldHorizEvent) int {
		if c := cmp.Compare(a.y, b.y); c != 0 {
			return c
		}
		return cmp.Compare(a.value, b.value)
	})
	for gStart := 0; gStart < len(horizEvents); {
		y := horizEvents[gStart].y
		gEnd := gStart + 1
		for gEnd < len(horizEvents) && horizEvents[gEnd].y == y {
			gEnd++
		}
		groupLen := gEnd - gStart
		if err := charge(uint64(groupLen) * uint64(1+bits.Len(uint(groupLen)))); err != nil {
			return nil, err
		}
		winding := int32(0)
		var start Point
		for i := gStart; i < gEnd; {
			val := horizEvents[i].value
			before := winding
			for i < gEnd && horizEvents[i].value == val {
				winding += horizEvents[i].delta
				i++
			}
			point := Point{X: val, Y: y}
			if winding != before {
				if before != 0 {
					a, c := start, point
					if before < 0 {
						a, c = c, a
					}
					directed = append(directed, geometryEdge{start: a, end: c})
				}
				start = point
			}
		}
		if winding != 0 {
			return nil, fmt.Errorf("%w: open bold boundary interval", ErrInvalid)
		}
		gStart = gEnd
	}
	if len(directed) == 0 {
		sc.directed = directed[:0]
		return nil, nil
	}
	slices.SortFunc(directed, func(a, b geometryEdge) int { return cmpPoint(a.start, b.start) })
	nodePoints := sc.nodePoints[:0]
	nodeRanges := sc.nodeRanges[:0]
	for i := 0; i < len(directed); {
		p := directed[i].start
		j := i + 1
		for j < len(directed) && directed[j].start == p {
			j++
		}
		nodePoints = append(nodePoints, p)
		nodeRanges = append(nodeRanges, [2]int{i, j})
		i = j
	}
	var contours [][]Point
	for nodeIdx := range nodePoints {
		start := nodePoints[nodeIdx]
		for nodeRanges[nodeIdx][1] > nodeRanges[nodeIdx][0] {
			if err := charge(1); err != nil {
				return nil, err
			}
			endIdx := nodeRanges[nodeIdx][1] - 1
			nodeRanges[nodeIdx][1] = endIdx
			previous, current := start, directed[endIdx].end
			points := []Point{start}
			for current != start {
				points = append(points, current)
				curNode := boldFindPointNode(nodePoints, current)
				if curNode < 0 {
					if err := charge(1); err != nil {
						return nil, err
					}
					return nil, fmt.Errorf("%w: open bold boundary", ErrInvalid)
				}
				rng := nodeRanges[curNode]
				candCount := rng[1] - rng[0]
				if err := charge(uint64(candCount + 1)); err != nil {
					return nil, err
				}
				if candCount == 0 {
					return nil, fmt.Errorf("%w: open bold boundary", ErrInvalid)
				}
				chosenIdx := rng[0]
				if candCount > 1 {
					angle := math.Inf(-1)
					incoming := strokeOutlineDirection(previous, current)
					for k := rng[0]; k < rng[1]; k++ {
						direction := strokeOutlineDirection(current, directed[k].end)
						turn := math.Atan2(incoming.X*direction.Y-incoming.Y*direction.X, incoming.X*direction.X+incoming.Y*direction.Y)
						if turn > angle {
							chosenIdx, angle = k, turn
						}
					}
				}
				following := directed[chosenIdx].end
				lastIdx := rng[1] - 1
				directed[chosenIdx] = directed[lastIdx]
				nodeRanges[curNode][1] = lastIdx
				previous, current = current, following
			}
			if len(points) >= 3 {
				contours = append(contours, points)
			}
		}
	}
	sc.directed = directed[:0]
	sc.nodePoints = nodePoints[:0]
	sc.nodeRanges = nodeRanges[:0]
	return contours, nil
}

// boldCancelEdgesScratch 使用扁平排序与可选工作缓冲抵消完全重合的反向边，消除大哈希表分配与哈希开销
// 入参: edges 有限有向边, charge 工作量及取消检查函数, sc 可选复用工作缓冲
// 返回: []geometryEdge 复用原缓冲区的边, error 预算或取消错误
func boldCancelEdgesScratch(edges []geometryEdge, charge func(uint64) error, sc *boldScratch) ([]geometryEdge, error) {
	if err := charge(uint64(len(edges)) * 2); err != nil {
		return nil, err
	}
	n := len(edges)
	if n == 0 {
		return edges[:0], nil
	}
	var items []boldCancelItem
	if sc != nil && cap(sc.cancelItems) >= n {
		items = sc.cancelItems[:n]
	} else {
		items = make([]boldCancelItem, n)
	}
	for i, edge := range edges {
		if i&1023 == 0 {
			if err := charge(0); err != nil {
				return nil, err
			}
		}
		dir := int8(1)
		if edge.start.X > edge.end.X || edge.start.X == edge.end.X && edge.start.Y > edge.end.Y {
			edge.start, edge.end, dir = edge.end, edge.start, -1
		}
		items[i] = boldCancelItem{edge: edge, origIdx: int32(i), dir: dir}
	}
	slices.SortFunc(items, func(a, b boldCancelItem) int {
		if c := cmpGeometryEdge(a.edge, b.edge); c != 0 {
			return c
		}
		return cmp.Compare(a.origIdx, b.origIdx)
	})
	var keep []int8
	if sc != nil && cap(sc.cancelKeep) >= n {
		keep = sc.cancelKeep[:n]
		clear(keep)
	} else {
		keep = make([]int8, n)
	}
	for i := 0; i < n; {
		e := items[i].edge
		net := int(items[i].dir)
		j := i + 1
		for j < n && items[j].edge == e {
			net += int(items[j].dir)
			j++
		}
		if net > 0 {
			for k := range net {
				keep[items[i+k].origIdx] = 1
			}
		} else if net < 0 {
			for k := range -net {
				keep[items[i+k].origIdx] = -1
			}
		}
		i = j
	}
	if sc != nil {
		sc.cancelItems = items[:0]
		sc.cancelKeep = keep[:0]
	}
	result := edges[:0]
	for i, edge := range edges {
		if i&1023 == 0 {
			if err := charge(0); err != nil {
				return nil, err
			}
		}
		k := keep[i]
		if k == 0 {
			continue
		}
		if edge.start.X > edge.end.X || edge.start.X == edge.end.X && edge.start.Y > edge.end.Y {
			edge.start, edge.end = edge.end, edge.start
		}
		if k < 0 {
			edge.start, edge.end = edge.end, edge.start
		}
		result = append(result, edge)
	}
	return result, nil
}

// boldCanonicalZero 将负零规范为正零，避免浮点符号差异影响端点匹配
// 入参: v 有限浮点数
// 返回: float64 规范化后的浮点数
func boldCanonicalZero(v float64) float64 {
	if v == 0 {
		return 0
	}
	return v
}

// makeRasterFullMaskRow 预构建全满覆盖字节块，用于快速填充整段二值掩模
// 返回: [256]byte 全为255的常量填充块
func makeRasterFullMaskRow() [256]byte {
	var row [256]byte
	for i := range row {
		row[i] = 255
	}
	return row
}

// rasterFillOnes 将目标掩模切片全部置为满覆盖255
// 入参: dst 待填充的连续字节区间
func rasterFillOnes(dst []byte) {
	if len(dst) <= 16 {
		for i := range dst {
			dst[i] = 255
		}
		return
	}
	for offset := 0; offset < len(dst); offset += len(rasterFullMaskRow) {
		copy(dst[offset:], rasterFullMaskRow[:])
	}
}

// rasterRegionIndexBounds 以内联无闭包二分查找计算Y轴排序索引在半开区间[minY,maxY)上的候选边范围
// 入参: idx Y轴区间索引, minY 下界, maxY 上界
// 返回: int 起始索引, int 结束索引
func rasterRegionIndexBounds(idx *rasterRegionYIndex, minY, maxY float64) (int, int) {
	if idx == nil || idx.maxY <= minY || idx.minY >= maxY {
		return 0, 0
	}
	edges := idx.edges
	prefix := idx.prefixMaxY
	n := len(edges)
	lo, hi := 0, n
	for lo < hi {
		mid := int(uint(lo+hi) >> 1)
		if prefix[mid] <= minY {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	start := lo
	lo, hi = start, n
	for lo < hi {
		mid := int(uint(lo+hi) >> 1)
		if edges[mid].a.Y < maxY {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return start, lo
}

// rasterRegionsCoverageBudgetIndexed 利用可选预建Y轴区间索引与预查边界执行区域扫描，消除图块重复全边Y过滤与二分查找
// 入参: regions 非空独立区域列表, indices 与regions对齐的可选Y轴区间索引切片, spans 与regions对齐的可选预查区间切片, bounds 输出像素范围, aliased 是否禁用抗锯齿, required 所需命中区域数, maxPixels 最大像素预算, maxEdges 最大边数预算, maxWork 最大扫描工作量, dst 可选复用输出掩模, scratch 可选复用工作区
// 返回: *image.Alpha 覆盖率图像, error 参数、闭合性或资源限制错误，失败时不返回部分图像
func rasterRegionsCoverageBudgetIndexed(regions []rasterRegion, indices []*rasterRegionYIndex, spans []rasterRegionYSpan, bounds image.Rectangle, aliased bool, required int, maxPixels uint64, maxEdges int, maxWork uint64, dst *image.Alpha, scratch *rasterScratch) (*image.Alpha, error) {
	if len(regions) == 0 || bounds.Min.X > bounds.Max.X || bounds.Min.Y > bounds.Max.Y || maxEdges < 0 {
		return nil, fmt.Errorf("%w: raster regions or bounds", ErrInvalid)
	}
	if len(regions) > rasterMaxRegions {
		return nil, fmt.Errorf("%w: raster region count", ErrLimit)
	}
	edgeCount := 0
	for _, region := range regions {
		if region.rule != GeometryEvenOdd && region.rule != GeometryNonZero {
			return nil, fmt.Errorf("%w: raster fill rule", ErrInvalid)
		}
		if len(region.edges) > maxEdges-edgeCount {
			return nil, fmt.Errorf("%w: raster edge count", ErrLimit)
		}
		edgeCount += len(region.edges)
	}
	if bounds.Min.X < -(1<<30) || bounds.Min.Y < -(1<<30) || bounds.Max.X > 1<<30 || bounds.Max.Y > 1<<30 {
		return nil, fmt.Errorf("%w: raster coordinate range", ErrLimit)
	}
	width64, height64 := int64(bounds.Max.X)-int64(bounds.Min.X), int64(bounds.Max.Y)-int64(bounds.Min.Y)
	if width64 > rasterMaxDimension || height64 > rasterMaxDimension || width64 > 0 && (uint64(height64) > maxPixels/uint64(width64) || uint64(height64) > uint64(^uint(0)>>1)/uint64(width64)) {
		return nil, fmt.Errorf("%w: raster dimensions", ErrLimit)
	}
	width, height := int(width64), int(height64)
	rows := height
	var prepared []rasterEdge
	if scratch != nil {
		prepared = scratch.prepared[:0]
	} else {
		prepared = make([]rasterEdge, 0, min(edgeCount, 64))
	}
	empty := false
	sorted := true
	prevFirst := -1
	minFirst := rows
	maxFirst := -1
	minYFloat, maxYFloat := float64(bounds.Min.Y), float64(bounds.Max.Y)
	for index, region := range regions {
		before := len(prepared)
		var idx *rasterRegionYIndex
		if index < len(indices) {
			idx = indices[index]
		}
		if idx != nil {
			var start, end int
			if index < len(spans) && spans[index].valid {
				start, end = spans[index].start, spans[index].end
			} else {
				start, end = rasterRegionIndexBounds(idx, minYFloat, maxYFloat)
			}
			if start < end {
				edges := idx.edges
				for i := start; i < end; i++ {
					e := edges[i]
					if e.b.Y <= minYFloat {
						continue
					}
					lo := max(e.a.Y, minYFloat)
					hi := min(e.b.Y, maxYFloat)
					var first, last int
					if aliased {
						first = rasterFirstSample(lo, bounds.Min.Y, rows)
						last = rasterFirstSample(hi, bounds.Min.Y, rows)
					} else {
						lower := math.Nextafter(lo-minYFloat, math.Inf(-1))
						upper := math.Nextafter(hi-minYFloat, math.Inf(1))
						first = max(0, int(math.Floor(lower)))
						last = min(rows, int(math.Ceil(upper)))
					}
					if first < last {
						if first < prevFirst {
							sorted = false
						}
						prevFirst = first
						if first < minFirst {
							minFirst = first
						}
						if first > maxFirst {
							maxFirst = first
						}
						prepared = append(prepared, rasterEdge{e.a, e.b, first, last, e.direction, index})
					}
				}
			}
			empty = empty || len(prepared) == before
			continue
		}
		for _, edge := range region.edges {
			a, b, direction := edge.start, edge.end, 1
			if !finite4(a.X, a.Y, b.X, b.Y) {
				return nil, fmt.Errorf("%w: non-finite raster edge", ErrInvalid)
			}
			if a.Y == b.Y {
				continue
			}
			if a.Y > b.Y {
				a, b, direction = b, a, -1
			}
			lo := max(a.Y, minYFloat)
			hi := min(b.Y, maxYFloat)
			if lo >= hi {
				continue
			}
			first, last := 0, 0
			if aliased {
				first = rasterFirstSample(lo, bounds.Min.Y, rows)
				last = rasterFirstSample(hi, bounds.Min.Y, rows)
			} else {
				lower := math.Nextafter(lo-minYFloat, math.Inf(-1))
				upper := math.Nextafter(hi-minYFloat, math.Inf(1))
				first = max(0, int(math.Floor(lower)))
				last = min(rows, int(math.Ceil(upper)))
			}
			if first < last {
				if first < prevFirst {
					sorted = false
				}
				prevFirst = first
				if first < minFirst {
					minFirst = first
				}
				if first > maxFirst {
					maxFirst = first
				}
				prepared = append(prepared, rasterEdge{a, b, first, last, direction, index})
			}
		}
		empty = empty || len(prepared) == before
	}
	if scratch != nil {
		scratch.prepared = prepared[:0]
	}
	pixelCount := width * height
	var mask *image.Alpha
	if dst != nil {
		if cap(dst.Pix) < pixelCount {
			dst.Pix = make([]byte, pixelCount)
		} else {
			dst.Pix = dst.Pix[:pixelCount]
			clear(dst.Pix)
		}
		dst.Stride = width
		dst.Rect = bounds
		mask = dst
	} else {
		mask = image.NewAlpha(bounds)
	}
	if width == 0 || height == 0 || len(prepared) == 0 || empty && required == len(regions) {
		return mask, nil
	}
	if !sorted {
		if len(prepared) <= 16 {
			for i := 1; i < len(prepared); i++ {
				item := prepared[i]
				j := i - 1
				for j >= 0 && prepared[j].first > item.first {
					prepared[j+1] = prepared[j]
					j--
				}
				prepared[j+1] = item
			}
		} else if span := maxFirst - minFirst + 1; span > 1 && span <= 512 {
			var counts [512]int
			for _, e := range prepared {
				counts[e.first-minFirst]++
			}
			total := 0
			for i := range span {
				c := counts[i]
				counts[i] = total
				total += c
			}
			var stackBuf [64]rasterEdge
			if len(prepared) <= len(stackBuf) {
				dstEdges := stackBuf[:len(prepared)]
				for _, e := range prepared {
					idx := e.first - minFirst
					pos := counts[idx]
					dstEdges[pos] = e
					counts[idx] = pos + 1
				}
				copy(prepared, dstEdges)
			} else {
				var dstEdges []rasterEdge
				if scratch != nil && cap(scratch.preparedBuf) >= len(prepared) {
					dstEdges = scratch.preparedBuf[:len(prepared)]
				} else {
					dstEdges = make([]rasterEdge, len(prepared))
				}
				for _, e := range prepared {
					idx := e.first - minFirst
					pos := counts[idx]
					dstEdges[pos] = e
					counts[idx] = pos + 1
				}
				if scratch != nil {
					scratch.preparedBuf = prepared[:0]
					scratch.prepared = dstEdges[:0]
				}
				prepared = dstEdges
			}
		} else {
			slices.SortFunc(prepared, func(a, b rasterEdge) int { return cmp.Compare(a.first, b.first) })
		}
	}
	var active []rasterEdge
	if scratch != nil && cap(scratch.active) >= len(prepared) {
		active = scratch.active[:0]
	} else {
		active = make([]rasterEdge, 0, len(prepared))
	}
	var winding []int
	if scratch != nil && cap(scratch.winding) >= len(regions) {
		winding = scratch.winding[:len(regions)]
	} else {
		winding = make([]int, len(regions))
	}
	work, next, exact := uint64(width)*uint64(height), 0, rasterMaxExact
	if aliased {
		var aliasedCrossings []rasterAliasedCrossing
		if scratch != nil && cap(scratch.aliased) >= len(prepared) {
			aliasedCrossings = scratch.aliased[:0]
		} else {
			aliasedCrossings = make([]rasterAliasedCrossing, 0, len(prepared))
		}
		work += uint64(edgeCount) * uint64(2+2*bits.Len(uint(rows)))
		widthBits := bits.Len(uint(width))
		for row := 0; row < rows; row++ {
			retained := active[:0]
			for _, edge := range active {
				if edge.last > row {
					retained = append(retained, edge)
				}
			}
			active = retained
			for next < len(prepared) && prepared[next].first <= row {
				active = append(active, prepared[next])
				next++
			}
			if len(active) == 0 {
				jump := rows
				if next < len(prepared) {
					jump = min(rows, prepared[next].first)
				}
				skip := uint64(jump - row)
				work += skip * uint64(len(regions)) * 2
				if work > maxWork {
					return nil, fmt.Errorf("%w: raster scan work", ErrLimit)
				}
				row = jump - 1
				continue
			}
			cost := 3 + bits.Len(uint(len(active))) + widthBits
			work += (uint64(len(active))*uint64(cost) + uint64(len(regions))) * 2
			if work > maxWork {
				return nil, fmt.Errorf("%w: raster scan work", ErrLimit)
			}
			y := float64(bounds.Min.Y+row) + 0.5
			offset := row * mask.Stride
			if err := rasterAliasedRow(active, aliasedCrossings[:0], mask.Pix[offset:offset+width], bounds.Min.X, width, y, regions, required, winding, &exact); err != nil {
				return nil, err
			}
		}
		if scratch != nil {
			scratch.active = active[:0]
			scratch.aliased = aliasedCrossings[:0]
			scratch.winding = winding
		}
		return mask, nil
	}
	var band []rasterBandEdge
	if scratch != nil && cap(scratch.band) >= len(prepared) {
		band = scratch.band[:0]
	} else {
		band = make([]rasterBandEdge, 0, len(prepared))
	}
	var divisions []float64
	if scratch != nil && cap(scratch.divisions) >= 2*len(prepared)+2 {
		divisions = scratch.divisions[:0]
	} else {
		divisions = make([]float64, 0, 2*len(prepared)+2)
	}
	var difference []float64
	if scratch != nil && cap(scratch.difference) >= width+1 {
		difference = scratch.difference[:width+1]
		clear(difference)
	} else {
		difference = make([]float64, width+1)
	}
	work += uint64(edgeCount) * 3
	for row := 0; row < rows; row++ {
		retained := active[:0]
		for _, edge := range active {
			if edge.last > row {
				retained = append(retained, edge)
			}
		}
		active = retained
		for next < len(prepared) && prepared[next].first <= row {
			active = append(active, prepared[next])
			next++
		}
		if len(active) == 0 {
			jump := rows
			if next < len(prepared) {
				jump = min(rows, prepared[next].first)
			}
			skip := uint64(jump - row)
			work += skip * uint64(len(regions)) * 2
			if work > maxWork {
				return nil, fmt.Errorf("%w: raster scan work", ErrLimit)
			}
			row = jump - 1
			continue
		}
		lo := float64(bounds.Min.Y + row)
		hi := float64(bounds.Min.Y + row + 1)
		divisions = append(divisions[:0], lo, hi)
		for _, edge := range active {
			if edge.start.Y > lo && edge.start.Y < hi {
				divisions = append(divisions, edge.start.Y)
			}
			if edge.end.Y > lo && edge.end.Y < hi {
				divisions = append(divisions, edge.end.Y)
			}
		}
		if len(divisions) > 2 {
			slices.Sort(divisions)
			divisions = slices.Compact(divisions)
		}
		cost := 3 + bits.Len(uint(len(active)))
		work += (uint64(len(active))*uint64(cost) + uint64(len(regions))) * uint64(len(divisions))
		if work > maxWork {
			return nil, fmt.Errorf("%w: raster scan work", ErrLimit)
		}
		for i := 1; i < len(divisions); i++ {
			if err := rasterBandSpans(active, band, divisions[i-1], divisions[i], regions, required, winding, &work, maxWork, &exact, func(lower, upper rasterBandPosition, left, right rasterBandEdge) error {
				return rasterAreaSpan(difference, bounds.Min.X, left.lo, left.hi, right.lo, right.hi, upper.distance(lower), &work, maxWork)
			}); err != nil {
				return nil, err
			}
		}
		coverage := 0.0
		rowPix := mask.Pix[row*mask.Stride : row*mask.Stride+width]
		for x := range width {
			coverage += difference[x]
			rowPix[x] = uint8(math.Floor(min(1, max(0, coverage))*255 + 0.5))
		}
		clear(difference)
	}
	if scratch != nil {
		scratch.active = active[:0]
		scratch.band = band[:0]
		scratch.divisions = divisions[:0]
		scratch.difference = difference
		scratch.winding = winding
	}
	return mask, nil
}

// rasterFirstSample 在设备空间查找不小于端点的首个像素中心，避免相对原点换算丢失半像素边界
// 入参: y 端点纵坐标, origin 输出起始行, rows 输出行数
// 返回: int 首个符合条件的行下标，没有时为rows
func rasterFirstSample(y float64, origin, rows int) int {
	if rows <= 0 || float64(origin)+0.5 >= y {
		return 0
	}
	if float64(origin+rows-1)+0.5 < y {
		return rows
	}
	idx := int(math.Ceil(y - 0.5 - float64(origin)))
	idx = max(0, min(rows, idx))
	for idx > 0 && float64(origin+idx-1)+0.5 >= y {
		idx--
	}
	for idx < rows && float64(origin+idx)+0.5 < y {
		idx++
	}
	return idx
}

// rasterAliasedEdgeCol 求单条非水平边在扫描行上首个满足像素中心归属右侧的列下标，结果与二分搜索等价
// 入参: edge 纵向递增边, origin 行起点横坐标, width 行宽, y 扫描纵坐标, exact 剩余精确计算次数
// 返回: int 列下标[0, width], error 精确计算预算不足错误
func rasterAliasedEdgeCol(edge rasterEdge, origin, width int, y float64, exact *int) (int, error) {
	if edge.start.X == edge.end.X {
		return rasterFirstSample(edge.start.X, origin, width), nil
	}
	if width <= 0 {
		return 0, nil
	}
	firstCenter := float64(origin) + 0.5
	if firstCenter >= max(edge.start.X, edge.end.X) {
		return 0, nil
	}
	lastCenter := float64(origin+width-1) + 0.5
	if lastCenter < min(edge.start.X, edge.end.X) {
		return width, nil
	}
	ax, ay := edge.start.X, edge.start.Y
	dx, dy := edge.end.X-ax, edge.end.Y-ay
	lo, hi := 0, width
	if dy > 0 && finite2(dx, dy) {
		left := dx * (y - ay)
		xEst := ax + left/dy
		if finite2(left, xEst) {
			absLeft := math.Abs(left)
			cand := int(math.Ceil(xEst - 0.5 - float64(origin)))
			if cand >= 0 && cand <= width {
				pxCand := float64(origin+cand) + 0.5
				rightCand := (pxCand - ax) * dy
				diffCand := left - rightCand
				errCand := (absLeft+math.Abs(rightCand))*rasterAtOrRightEps + 16*math.SmallestNonzeroFloat64
				rightPrev := (pxCand - 1 - ax) * dy
				diffPrev := left - rightPrev
				errPrev := (absLeft+math.Abs(rightPrev))*rasterAtOrRightEps + 16*math.SmallestNonzeroFloat64
				if (cand == width || finite3(rightCand, diffCand, errCand) && diffCand < -errCand) &&
					(cand == 0 || finite3(rightPrev, diffPrev, errPrev) && diffPrev > errPrev) {
					return cand, nil
				}
				atCand := true
				if cand < width {
					if finite3(rightCand, diffCand, errCand) && math.Abs(diffCand) > errCand {
						atCand = diffCand < 0
					} else {
						var err error
						atCand, err = rasterAtOrRight(edge.start, edge.end, Point{pxCand, y}, exact)
						if err != nil {
							return 0, err
						}
					}
				}
				if atCand {
					if cand == 0 {
						return 0, nil
					}
					var prev bool
					if finite3(rightPrev, diffPrev, errPrev) && math.Abs(diffPrev) > errPrev {
						prev = diffPrev < 0
					} else {
						var err error
						prev, err = rasterAtOrRight(edge.start, edge.end, Point{pxCand - 1, y}, exact)
						if err != nil {
							return 0, err
						}
					}
					if !prev {
						return cand, nil
					}
					hi = cand - 1
				} else {
					if cand+1 == width {
						return width, nil
					}
					pxNext := pxCand + 1
					rightNext := (pxNext - ax) * dy
					diffNext := left - rightNext
					errNext := (absLeft+math.Abs(rightNext))*rasterAtOrRightEps + 16*math.SmallestNonzeroFloat64
					var next bool
					if finite3(rightNext, diffNext, errNext) && math.Abs(diffNext) > errNext {
						next = diffNext < 0
					} else {
						var err error
						next, err = rasterAtOrRight(edge.start, edge.end, Point{pxNext, y}, exact)
						if err != nil {
							return 0, err
						}
					}
					if next {
						return cand + 1, nil
					}
					lo = cand + 2
				}
			} else if cand < 0 {
				right0 := (firstCenter - ax) * dy
				diff0 := left - right0
				err0 := (absLeft+math.Abs(right0))*rasterAtOrRightEps + 16*math.SmallestNonzeroFloat64
				if finite3(right0, diff0, err0) && diff0 < -err0 {
					return 0, nil
				}
			} else {
				rightLast := (lastCenter - ax) * dy
				diffLast := left - rightLast
				errLast := (absLeft+math.Abs(rightLast))*rasterAtOrRightEps + 16*math.SmallestNonzeroFloat64
				if finite3(rightLast, diffLast, errLast) && diffLast > errLast {
					return width, nil
				}
			}
		}
	}
	for lo < hi {
		mid := lo + (hi-lo)/2
		right, err := rasterAtOrRight(edge.start, edge.end, Point{float64(origin+mid) + 0.5, y}, exact)
		if err != nil {
			return 0, err
		}
		if right {
			hi = mid
		} else {
			lo = mid + 1
		}
	}
	return lo, nil
}

// rasterAliasedRow 按像素中心归属直接填充二值覆盖行，避免经由差分数组与浮点量化往返
// 入参: active 当前扫描行候选边, crossings 可复用整数交点缓冲, rowPix 目标行字节切片, origin 行起点横坐标, width 行宽, y 扫描纵坐标, regions 独立区域, required 所需命中区域数, winding 区域绕数缓冲, exact 剩余精确计算次数
// 返回: error 资源上限或边集不闭合错误
func rasterAliasedRow(active []rasterEdge, crossings []rasterAliasedCrossing, rowPix []byte, origin, width int, y float64, regions []rasterRegion, required int, winding []int, exact *int) error {
	for _, edge := range active {
		if y < edge.start.Y || y >= edge.end.Y {
			continue
		}
		col, err := rasterAliasedEdgeCol(edge, origin, width, y, exact)
		if err != nil {
			return err
		}
		crossings = append(crossings, rasterAliasedCrossing{col, edge.direction, edge.region})
	}
	n := len(crossings)
	if n == 0 {
		return nil
	}
	if n == 2 {
		if crossings[0].col > crossings[1].col {
			crossings[0], crossings[1] = crossings[1], crossings[0]
		}
	} else if n <= 16 {
		for i := 1; i < n; i++ {
			item := crossings[i]
			j := i - 1
			for j >= 0 && crossings[j].col > item.col {
				crossings[j+1] = crossings[j]
				j--
			}
			crossings[j+1] = item
		}
	} else {
		slices.SortFunc(crossings, func(a, b rasterAliasedCrossing) int { return cmp.Compare(a.col, b.col) })
	}
	if len(regions) == 1 {
		evenOdd := regions[0].rule == GeometryEvenOdd
		w, previous := 0, 0
		for i := 0; i < n; {
			col := crossings[i].col
			if w != 0 && previous < col {
				rasterFillOnes(rowPix[previous:col])
			}
			for i < n && crossings[i].col == col {
				if evenOdd {
					w ^= 1
				} else {
					w += crossings[i].direction
				}
				i++
			}
			previous = col
		}
		if w != 0 {
			return fmt.Errorf("%w: raster edges are not closed", ErrInvalid)
		}
		return nil
	}
	clear(winding)
	covered, previous := 0, 0
	for i := 0; i < n; {
		col := crossings[i].col
		if covered >= required && previous < col {
			rasterFillOnes(rowPix[previous:col])
		}
		for i < n && crossings[i].col == col {
			crossing := crossings[i]
			before := winding[crossing.region] != 0
			if regions[crossing.region].rule == GeometryEvenOdd {
				winding[crossing.region] ^= 1
			} else {
				winding[crossing.region] += crossing.direction
			}
			after := winding[crossing.region] != 0
			if before != after {
				if after {
					covered++
				} else {
					covered--
				}
			}
			i++
		}
		previous = col
	}
	if covered != 0 {
		return fmt.Errorf("%w: raster edges are not closed", ErrInvalid)
	}
	return nil
}

// rasterIntersection 以向外舍入区间求扫描交点横坐标，区间过宽时回退精确有理数
// 入参: a 下纵坐标端点, b 上纵坐标端点, y 位于半开纵区间的扫描位置, exact 剩余精确计算次数
// 返回: float64 交点横坐标, error 精确计算预算不足错误
func rasterIntersection(a, b Point, y float64, exact *int) (float64, error) {
	if a.X == b.X || y == a.Y {
		return a.X, nil
	}
	negative, positive := math.Inf(-1), math.Inf(1)
	n, d, dx := y-a.Y, b.Y-a.Y, b.X-a.X
	dlo, dhi := math.Nextafter(d, negative), math.Nextafter(d, positive)
	if finite4(n, d, dx, dlo) && finite1(dhi) && dlo > 0 {
		tlo := max(0, math.Nextafter(max(0, math.Nextafter(n, negative))/dhi, negative))
		thi := min(1, math.Nextafter(math.Nextafter(n, positive)/dlo, positive))
		dxlo, dxhi := math.Nextafter(dx, negative), math.Nextafter(dx, positive)
		p0, p1, p2, p3 := tlo*dxlo, tlo*dxhi, thi*dxlo, thi*dxhi
		lo := math.Nextafter(a.X+math.Nextafter(min(p0, p1, p2, p3), negative), negative)
		hi := math.Nextafter(a.X+math.Nextafter(max(p0, p1, p2, p3), positive), positive)
		spacing := max(math.Abs(math.Nextafter(lo, positive)-lo), math.Abs(math.Nextafter(hi, positive)-hi))
		if finite3(lo, hi, spacing) && hi-lo <= max(1e-9, 16*spacing) {
			return lo + (hi-lo)/2, nil
		}
	}
	x, err := rasterExactIntersection(a, b, y, exact)
	if err != nil {
		return 0, err
	}
	result, _ := x.Float64()
	return result, nil
}

// rasterExactIntersection 以精确有理数计算非水平边在给定纵坐标处的横坐标
// 入参: a 下纵坐标端点, b 上纵坐标端点, y 位于闭区间的纵坐标, exact 剩余精确计算次数
// 返回: *big.Rat 精确交点横坐标, error 精确计算预算不足错误
func rasterExactIntersection(a, b Point, y float64, exact *int) (*big.Rat, error) {
	if err := rasterExactCharge(exact); err != nil {
		return nil, err
	}
	return rasterRationalIntersection(a, b, new(big.Rat).SetFloat64(y)), nil
}

// rasterRationalIntersection 在调用方已计入预算后计算精确纵坐标处的直线交点
// 入参: a 下纵坐标端点, b 上纵坐标端点, y 精确纵坐标
// 返回: *big.Rat 精确交点横坐标
func rasterRationalIntersection(a, b Point, y *big.Rat) *big.Rat {
	ax, ay := new(big.Rat).SetFloat64(a.X), new(big.Rat).SetFloat64(a.Y)
	x := new(big.Rat).Sub(new(big.Rat).SetFloat64(b.X), ax)
	x.Mul(x, new(big.Rat).Sub(y, ay))
	x.Quo(x, new(big.Rat).Sub(new(big.Rat).SetFloat64(b.Y), ay))
	x.Add(x, ax)
	return x
}

// rasterAtOrRight 判断像素中心是否位于纵向递增边的右侧或边上，近共线及溢出时使用精确有理数
// 入参: a 下纵坐标端点, b 上纵坐标端点, p 待测像素中心, exact 剩余精确计算次数
// 返回: bool 是否位于边上或右侧, error 精确计算预算不足错误
func rasterAtOrRight(a, b, p Point, exact *int) (bool, error) {
	if p.X >= max(a.X, b.X) {
		return true, nil
	}
	if p.X < min(a.X, b.X) {
		return false, nil
	}
	left, right := (b.X-a.X)*(p.Y-a.Y), (p.X-a.X)*(b.Y-a.Y)
	errorBound := (math.Abs(left)+math.Abs(right))*rasterAtOrRightEps + 16*math.SmallestNonzeroFloat64
	difference := left - right
	if finite4(left, right, errorBound, difference) && math.Abs(difference) > errorBound {
		return difference < 0, nil
	}
	if err := rasterExactCharge(exact); err != nil {
		return false, err
	}
	ax, ay := new(big.Rat).SetFloat64(a.X), new(big.Rat).SetFloat64(a.Y)
	bx, by := new(big.Rat).SetFloat64(b.X), new(big.Rat).SetFloat64(b.Y)
	px, py := new(big.Rat).SetFloat64(p.X), new(big.Rat).SetFloat64(p.Y)
	l := new(big.Rat).Mul(new(big.Rat).Sub(bx, ax), new(big.Rat).Sub(py, ay))
	r := new(big.Rat).Mul(new(big.Rat).Sub(px, ax), new(big.Rat).Sub(by, ay))
	return l.Cmp(r) <= 0, nil
}

// buildRasterRegionYIndex 为视觉画刷内部填充区域构建按minY升序排列及前缀maxY加速索引
// 入参: region 待索引填充区域
// 返回: *rasterRegionYIndex 只读Y轴区间索引，无有效非水平边时返回nil
func buildRasterRegionYIndex(region rasterRegion) *rasterRegionYIndex {
	if len(region.edges) == 0 {
		return nil
	}
	edges := make([]rasterRegionYEdge, 0, len(region.edges))
	minX, minY, maxY := math.Inf(1), math.Inf(1), math.Inf(-1)
	for _, edge := range region.edges {
		a, b, dir := edge.start, edge.end, 1
		if !finite4(a.X, a.Y, b.X, b.Y) {
			return nil
		}
		if a.Y == b.Y {
			continue
		}
		if a.Y > b.Y {
			a, b, dir = b, a, -1
		}
		loX, hiX := min(a.X, b.X), max(a.X, b.X)
		edges = append(edges, rasterRegionYEdge{a: a, b: b, minX: loX, maxX: hiX, direction: dir})
		if loX < minX {
			minX = loX
		}
		if a.Y < minY {
			minY = a.Y
		}
		if b.Y > maxY {
			maxY = b.Y
		}
	}
	if len(edges) == 0 {
		return nil
	}
	slices.SortFunc(edges, func(u, v rasterRegionYEdge) int {
		return cmp.Compare(u.a.Y, v.a.Y)
	})
	prefixMaxY := make([]float64, len(edges))
	curMax := edges[0].b.Y
	for i := range edges {
		if edges[i].b.Y > curMax {
			curMax = edges[i].b.Y
		}
		prefixMaxY[i] = curMax
	}
	return &rasterRegionYIndex{
		minX:       minX,
		minY:       minY,
		maxY:       maxY,
		edges:      edges,
		prefixMaxY: prefixMaxY,
	}
}

// rasterAtOrRightAtomic 在并发射线判定中执行浮点快速滤网并在临界不确定区间以无锁原子方式扣减精确算术预算
// 入参: a 下纵坐标端点, b 上纵坐标端点, p 待测像素位置, exact 原子共享精确计算预算
// 返回: bool 是否位于边上或右侧, error 精确计算预算不足错误
func rasterAtOrRightAtomic(a, b, p Point, exact *atomic.Int64) (bool, error) {
	if p.X >= max(a.X, b.X) {
		return true, nil
	}
	if p.X < min(a.X, b.X) {
		return false, nil
	}
	left, right := (b.X-a.X)*(p.Y-a.Y), (p.X-a.X)*(b.Y-a.Y)
	errorBound := (math.Abs(left)+math.Abs(right))*rasterAtOrRightEps + 16*math.SmallestNonzeroFloat64
	difference := left - right
	if finite4(left, right, errorBound, difference) && math.Abs(difference) > errorBound {
		return difference < 0, nil
	}
	for {
		cur := exact.Load()
		if cur <= 0 {
			return false, fmt.Errorf("%w: raster exact arithmetic work", ErrLimit)
		}
		if exact.CompareAndSwap(cur, cur-1) {
			break
		}
	}
	ax, ay := new(big.Rat).SetFloat64(a.X), new(big.Rat).SetFloat64(a.Y)
	bx, by := new(big.Rat).SetFloat64(b.X), new(big.Rat).SetFloat64(b.Y)
	px, py := new(big.Rat).SetFloat64(p.X), new(big.Rat).SetFloat64(p.Y)
	l := new(big.Rat).Mul(new(big.Rat).Sub(bx, ax), new(big.Rat).Sub(py, ay))
	r := new(big.Rat).Mul(new(big.Rat).Sub(px, ax), new(big.Rat).Sub(by, ay))
	return l.Cmp(r) <= 0, nil
}

// rasterExactCharge 在分配高精度数值前扣减共享预算
// 入参: remaining 剩余精确计算次数
// 返回: error 预算耗尽错误
func rasterExactCharge(remaining *int) error {
	if *remaining <= 0 {
		return fmt.Errorf("%w: raster exact arithmetic work", ErrLimit)
	}
	*remaining--
	return nil
}

// rasterAreaSpan 在指定扫描工作上限内将非交叉梯形与单位像素的精确相交面积累加到差分行
// 入参: difference 带末尾哨兵的差分行, origin 行起点, left0 上端左边界, left1 下端左边界, right0 上端右边界, right1 下端右边界, height 正且不超过1的扫描带高度, work 累计工作量, maxWork 扫描工作预算上限
// 返回: error 参数、数值表示或工作预算错误
func rasterAreaSpan(difference []float64, origin int, left0, left1, right0, right1, height float64, work *uint64, maxWork uint64) error {
	if work == nil {
		return fmt.Errorf("%w: nil raster area work counter", ErrInvalid)
	}
	if err := rasterSweepCharge(work, 16, maxWork); err != nil {
		return err
	}
	if len(difference) == 0 || !(finite4(left0, left1, right0, right1) && finite1(height)) || height <= 0 || height > 1 || left0 > right0 || left1 > right1 {
		return fmt.Errorf("%w: raster area span parameters", ErrInvalid)
	}
	width := len(difference) - 1
	if width > rasterMaxDimension || origin < -(1<<30) || origin > 1<<30 || int64(origin)+int64(width) > 1<<30 {
		return fmt.Errorf("%w: raster area row range", ErrLimit)
	}
	if width == 0 || left0 == right0 && left1 == right1 {
		return nil
	}
	low, high := float64(origin), float64(origin+width)
	leftMin, leftMax := min(left0, left1), max(left0, left1)
	rightMin, rightMax := min(right0, right1), max(right0, right1)
	if leftMin >= high || rightMax <= low {
		return nil
	}
	leftStart := int(math.Floor(max(low, min(high, leftMin))) - low)
	leftEnd := int(math.Ceil(max(low, min(high, leftMax))) - low)
	rightStart := int(math.Floor(max(low, min(high, rightMin))) - low)
	rightEnd := int(math.Ceil(max(low, min(high, rightMax))) - low)
	if leftEnd < rightStart {
		if err := rasterSweepCharge(work, 2, maxWork); err != nil {
			return err
		}
		if err := rasterAreaAdd(difference, leftEnd, rightStart, height); err != nil {
			return err
		}
	}
	if rightStart <= leftEnd {
		leftEnd, rightStart = max(leftEnd, rightEnd), rightEnd
	}
	var left, right rasterAreaBoundary
	var bandHeight, a, l, r big.Rat
	ready := false
	intervals := [2][2]int{{leftStart, leftEnd}, {rightStart, rightEnd}}
	for _, interval := range intervals {
		for i := interval[0]; i < interval[1]; i++ {
			if err := rasterSweepCharge(work, 8, maxWork); err != nil {
				return err
			}
			x := float64(origin + i)
			area := 0.0
			if rasterAreaLinear(leftMin, leftMax, x) && rasterAreaLinear(rightMin, rightMax, x) {
				w0 := max(x, min(x+1, right0)) - max(x, min(x+1, left0))
				w1 := max(x, min(x+1, right1)) - max(x, min(x+1, left1))
				sum := w0 + w1
				if sum >= 0x1p-500 && height >= 0x1p-500 {
					area = (sum * height) * 0.5
				} else if sum != 0 {
					m, e := math.Frexp(sum)
					h, he := math.Frexp(height)
					area = math.Ldexp(m*h, e+he-1)
				}
			} else {
				if err := rasterSweepCharge(work, 32, maxWork); err != nil {
					return err
				}
				var accepted bool
				area, accepted = rasterAreaFast(leftMin, leftMax, rightMin, rightMax, x, height)
				if accepted {
					if err := rasterAreaAdd(difference, i, i+1, area); err != nil {
						return err
					}
					continue
				}
				if err := rasterSweepCharge(work, 128, maxWork); err != nil {
					return err
				}
				if !ready {
					if err := rasterSweepCharge(work, 32, maxWork); err != nil {
						return err
					}
					left.init(leftMin, leftMax)
					right.init(rightMin, rightMax)
					bandHeight.SetFloat64(height)
					ready = true
				}
				left.integral(&l, int64(origin+i))
				right.integral(&r, int64(origin+i))
				a.Sub(&r, &l)
				a.Mul(&a, &bandHeight)
				area, _ = a.Float64()
			}
			if !finite1(area) || area < 0 || area > height {
				return fmt.Errorf("%w: raster area numerical range", ErrLimit)
			}
			if err := rasterAreaAdd(difference, i, i+1, area); err != nil {
				return err
			}
		}
	}
	return nil
}

// rasterAreaLinear 判断截断到像素范围的边界在整个扫描带内是否为单个线性函数
// 入参: low 横坐标最小值, high 横坐标最大值, x 像素左边界
// 返回: bool 是否无需分段积分
func rasterAreaLinear(low, high, x float64) bool {
	return high <= x || low >= x+1 || low >= x && high <= x+1
}

// rasterAreaFast 在严格正面积且绝对与相对误差均满足容差界时执行浮点解析积分
// 入参: leftMin 左边界最小值, leftMax 左边界最大值, rightMin 右边界最小值, rightMax 右边界最大值, x 像素左边界, height 带高度
// 返回: float64 面积近似值, bool 是否满足误差界
func rasterAreaFast(leftMin, leftMax, rightMin, rightMax, x, height float64) (float64, bool) {
	left := rasterAreaFloatIntegral(leftMin, leftMax, x)
	right := rasterAreaFloatIntegral(rightMin, rightMax, x)
	area := right.sub(left).mul(rasterAreaInterval{height, height})
	if !finite2(area.low, area.high) || area.low <= 0 {
		return 0, false
	}
	area.high = min(area.high, height)
	if area.high < area.low {
		return 0, false
	}
	width := math.Nextafter(area.high-area.low, math.Inf(1))
	relative := math.Nextafter(area.low*0x1p-30, math.Inf(-1))
	if width < 0 || width > 0x1p-46 || width > relative {
		return 0, false
	}
	return area.low + (area.high-area.low)/2, true
}

// rasterAreaFloatIntegral 用向外舍入区间包围截断线性边界的解析积分
// 入参: low 边界最小横坐标, high 边界最大横坐标, x 像素左边界
// 返回: rasterAreaInterval 积分区间，非有限区间由调用者回退精确运算
func rasterAreaFloatIntegral(low, high, x float64) rasterAreaInterval {
	if high <= x {
		return rasterAreaInterval{}
	}
	if low >= x+1 {
		return rasterAreaInterval{1, 1}
	}
	start := rasterAreaInterval{x, x}
	if low == high {
		return (rasterAreaInterval{low, low}).sub(start)
	}
	lo, hi := max(low, x), min(high, x+1)
	a, b := rasterAreaInterval{lo, lo}, rasterAreaInterval{hi, hi}
	numerator := b.sub(a).mul(a.sub(start).add(b.sub(start))).mul(rasterAreaInterval{0.5, 0.5})
	upper, lower := rasterAreaInterval{high, high}, rasterAreaInterval{low, low}
	if high > x+1 {
		numerator = numerator.add(upper.sub(rasterAreaInterval{x + 1, x + 1}))
	}
	return numerator.quo(upper.sub(lower))
}

// rasterAreaAdd 更新差分区间两端，仅读取待改元素，不扫描整行
// 入参: difference 差分行, start 起始索引, end 结束索引, area 单位像素覆盖面积
// 返回: error 原值非法或累加溢出错误
func rasterAreaAdd(difference []float64, start, end int, area float64) error {
	if area == 0 || start == end {
		return nil
	}
	if !finite2(difference[start], difference[end]) {
		return fmt.Errorf("%w: non-finite raster difference entry", ErrInvalid)
	}
	a, b := difference[start]+area, difference[end]-area
	if !finite2(a, b) {
		return fmt.Errorf("%w: raster difference accumulation overflow", ErrLimit)
	}
	difference[start], difference[end] = a, b
	return nil
}

// rasterBandSpans 在指定扫描工作上限内按精确交叉事件划分扫描带，输出满足填充规则的非交叉梯形
// 入参: active 候选边, band 可复用缓冲区, lo 起始纵坐标, hi 结束纵坐标, regions 独立区域, required 所需命中区域数, winding 绕数缓冲区, work 累计工作量, maxWork 扫描工作预算上限, exact 精确计算预算, emit 梯形接收函数
// 返回: error 边集、数值、预算或接收函数错误
func rasterBandSpans(active []rasterEdge, band []rasterBandEdge, lo, hi float64, regions []rasterRegion, required int, winding []int, work *uint64, maxWork uint64, exact *int, emit func(rasterBandPosition, rasterBandPosition, rasterBandEdge, rasterBandEdge) error) error {
	lower, upper := rasterBandPosition{value: lo}, rasterBandPosition{value: hi}
	for lower.compare(upper) < 0 {
		cost := uint64(len(active))*uint64(6+bits.Len(uint(len(active)))) + uint64(len(regions))
		if err := rasterSweepCharge(work, cost, maxWork); err != nil {
			return err
		}
		band = band[:0]
		for _, edge := range active {
			if edge.start.Y >= hi || edge.end.Y <= lo {
				continue
			}
			if edge.start.X == edge.end.X {
				band = append(band, rasterBandEdge{edge, edge.start.X, edge.start.X})
				continue
			}
			x0, err := rasterBandIntersection(edge, lower, exact)
			if err != nil {
				return err
			}
			x1, err := rasterBandIntersection(edge, upper, exact)
			if err != nil {
				return err
			}
			band = append(band, rasterBandEdge{edge, x0, x1})
		}
		if len(band) == 2 {
			order, err := rasterBandCompare(band[0], band[1], lower, upper, exact)
			if err != nil {
				return err
			}
			if order > 0 {
				band[0], band[1] = band[1], band[0]
			}
		} else if len(band) > 2 && len(band) <= 32 {
			for i := 1; i < len(band); i++ {
				item := band[i]
				j := i - 1
				for j >= 0 {
					order, err := rasterBandCompare(band[j], item, lower, upper, exact)
					if err != nil {
						return err
					}
					if order <= 0 {
						break
					}
					band[j+1] = band[j]
					j--
				}
				band[j+1] = item
			}
		} else if len(band) > 32 {
			bandSorted := true
			for i := 1; i < len(band); i++ {
				order, err := rasterBandCompare(band[i-1], band[i], lower, upper, exact)
				if err != nil {
					return err
				}
				if order > 0 {
					bandSorted = false
					break
				}
			}
			if !bandSorted {
				var sortErr error
				slices.SortFunc(band, func(a, b rasterBandEdge) int {
					if sortErr != nil {
						return cmp.Compare(a.lo, b.lo)
					}
					order, err := rasterBandCompare(a, b, lower, upper, exact)
					sortErr = err
					return order
				})
				if sortErr != nil {
					return sortErr
				}
			}
		}
		next := upper
		for i := 1; i < len(band); i++ {
			a, b := band[i-1], band[i]
			order, err := rasterBandCompareAt(a.edge, b.edge, upper, a.hi, b.hi, exact)
			if err != nil {
				return err
			}
			if order <= 0 {
				continue
			}
			y, err := rasterCrossingY(a.edge, b.edge, exact)
			if err != nil {
				return err
			}
			if y != nil {
				position := rasterBandPosition{exact: y}
				if position.compare(lower) > 0 && position.compare(next) < 0 {
					next = position
				}
			}
		}
		if next.exact != nil {
			for i := range band {
				x, err := rasterBandIntersection(band[i].edge, next, exact)
				if err != nil {
					return err
				}
				band[i].hi = x
			}
		}
		height := next.distance(lower)
		clear(winding)
		covered := 0
		for i, edge := range band {
			if covered >= required && i != 0 && height > 0 {
				left, right := band[i-1], edge
				if left.lo > right.lo || left.hi > right.hi {
					var err error
					left.lo, err = rasterBandExactFloat(left.edge, lower, exact)
					if err != nil {
						return err
					}
					right.lo, err = rasterBandExactFloat(right.edge, lower, exact)
					if err != nil {
						return err
					}
					left.hi, err = rasterBandExactFloat(left.edge, next, exact)
					if err != nil {
						return err
					}
					right.hi, err = rasterBandExactFloat(right.edge, next, exact)
					if err != nil {
						return err
					}
				}
				if err := emit(lower, next, left, right); err != nil {
					return err
				}
			}
			index := edge.edge.region
			before := winding[index] != 0
			if regions[index].rule == GeometryEvenOdd {
				winding[index] ^= 1
			} else {
				winding[index] += edge.edge.direction
			}
			after := winding[index] != 0
			if before != after {
				if after {
					covered++
				} else {
					covered--
				}
			}
		}
		if covered != 0 {
			return fmt.Errorf("%w: raster edges are not closed", ErrInvalid)
		}
		lower = next
	}
	return nil
}

// rasterBandIntersection 求扫描带端点与边的交点，保留边端点的原始坐标
// 入参: edge 纵向递增边, y 扫描带端点, exact 剩余精确计算次数
// 返回: float64 交点横坐标, error 精确计算预算不足错误
func rasterBandIntersection(edge rasterEdge, y rasterBandPosition, exact *int) (float64, error) {
	if edge.start.X == edge.end.X {
		return edge.start.X, nil
	}
	if y.exact != nil {
		return rasterBandExactFloat(edge, y, exact)
	}
	if y.value == edge.end.Y {
		return edge.end.X, nil
	}
	return rasterIntersection(edge.start, edge.end, y.value, exact)
}

// rasterBandExactFloat 在精确扫描带纵坐标处计算交点，最后才舍入横坐标
// 入参: edge 纵向递增边, position 扫描带纵坐标, exact 剩余精确计算次数
// 返回: float64 交点横坐标, error 精确计算预算不足错误
func rasterBandExactFloat(edge rasterEdge, position rasterBandPosition, exact *int) (float64, error) {
	if err := rasterExactCharge(exact); err != nil {
		return 0, err
	}
	x, _ := rasterRationalIntersection(edge.start, edge.end, position.rational()).Float64()
	return x, nil
}

// rasterBandCompareAt 比较两条边在指定纵坐标处的横坐标，近重合时改用精确运算
// 入参: a 第一条边, b 第二条边, position 指定纵坐标, ax 第一条边的近似横坐标, bx 第二条边的近似横坐标, exact 剩余精确计算次数
// 返回: int 横坐标比较结果, error 精确计算预算不足错误
func rasterBandCompareAt(a, b rasterEdge, position rasterBandPosition, ax, bx float64, exact *int) (int, error) {
	if a.start == b.start && a.end == b.end {
		return 0, nil
	}
	av := a.start.X == a.end.X || position.exact == nil && (position.value == a.start.Y || position.value == a.end.Y)
	bv := b.start.X == b.end.X || position.exact == nil && (position.value == b.start.Y || position.value == b.end.Y)
	if av && bv {
		return cmp.Compare(ax, bx), nil
	}
	spacing := max(math.Abs(math.Nextafter(ax, math.Inf(1))-ax), math.Abs(math.Nextafter(bx, math.Inf(1))-bx))
	if math.Abs(ax-bx) > max(2e-9, 64*spacing) {
		return cmp.Compare(ax, bx), nil
	}
	if err := rasterExactCharge(exact); err != nil {
		return 0, err
	}
	x := rasterRationalIntersection(a.start, a.end, position.rational())
	if err := rasterExactCharge(exact); err != nil {
		return 0, err
	}
	y := rasterRationalIntersection(b.start, b.end, position.rational())
	return x.Cmp(y), nil
}

// rasterBandCompare 比较扫描带起点处的边顺序，近重合时用原始端点精确判定并以终点顺序消除歧义
// 入参: a 第一条扫描带边, b 第二条扫描带边, lo 扫描带起点, hi 扫描带终点, exact 剩余精确计算次数
// 返回: int 从左到右的比较结果, error 精确计算预算不足错误
func rasterBandCompare(a, b rasterBandEdge, lo, hi rasterBandPosition, exact *int) (int, error) {
	if a.edge.start == b.edge.start && a.edge.end == b.edge.end {
		return 0, nil
	}
	order, err := rasterBandCompareAt(a.edge, b.edge, lo, a.lo, b.lo, exact)
	if err != nil || order != 0 {
		return order, err
	}
	order, err = rasterBandCompareAt(a.edge, b.edge, hi, a.hi, b.hi, exact)
	if err != nil || order != 0 {
		return order, err
	}
	if order := cmp.Compare(a.edge.start.X, b.edge.start.X); order != 0 {
		return order, nil
	}
	if order := cmp.Compare(a.edge.start.Y, b.edge.start.Y); order != 0 {
		return order, nil
	}
	if order := cmp.Compare(a.edge.end.X, b.edge.end.X); order != 0 {
		return order, nil
	}
	return cmp.Compare(a.edge.end.Y, b.edge.end.Y), nil
}

// rasterCrossingY 用原始端点精确求两条非水平直线的交叉纵坐标，避免大坐标下斜率相减失真
// 入参: a 第一条纵向递增边, b 第二条纵向递增边, exact 剩余精确计算次数
// 返回: *big.Rat 精确交叉纵坐标，平行时为nil, error 精确计算预算不足错误
func rasterCrossingY(a, b rasterEdge, exact *int) (*big.Rat, error) {
	if err := rasterExactCharge(exact); err != nil {
		return nil, err
	}
	ax, ay := new(big.Rat).SetFloat64(a.start.X), new(big.Rat).SetFloat64(a.start.Y)
	bx, by := new(big.Rat).SetFloat64(b.start.X), new(big.Rat).SetFloat64(b.start.Y)
	ad := new(big.Rat).Sub(new(big.Rat).SetFloat64(a.end.Y), ay)
	bd := new(big.Rat).Sub(new(big.Rat).SetFloat64(b.end.Y), by)
	as := new(big.Rat).Quo(new(big.Rat).Sub(new(big.Rat).SetFloat64(a.end.X), ax), ad)
	bs := new(big.Rat).Quo(new(big.Rat).Sub(new(big.Rat).SetFloat64(b.end.X), bx), bd)
	denominator := new(big.Rat).Sub(as, bs)
	if denominator.Sign() == 0 {
		return nil, nil
	}
	numerator := new(big.Rat).Sub(bx, ax)
	numerator.Add(numerator, new(big.Rat).Mul(as, ay))
	numerator.Sub(numerator, new(big.Rat).Mul(bs, by))
	return numerator.Quo(numerator, denominator), nil
}

// rasterSweepCharge 在执行扫描带或面积积分前按指定上限检查并累计计算量
// 入参: work 已使用计算量, cost 待执行计算量, maxWork 扫描工作预算上限
// 返回: error 计算量超过预算上限错误
func rasterSweepCharge(work *uint64, cost, maxWork uint64) error {
	if *work > maxWork || cost > maxWork-*work {
		return fmt.Errorf("%w: raster scan work", ErrLimit)
	}
	*work += cost
	return nil
}

// linearGradientSRGBToRender 将sRGB渐变插值空间非预乘分量与画刷不透明度转为预乘工作颜色
// 入参: vals 非预乘RGBA分量, opacity 画刷不透明度
// 返回: renderColor 预乘sRGB颜色
func linearGradientSRGBToRender(vals [4]float64, opacity float64) renderColor {
	a := colorClamp(vals[3] * opacity)
	if a == 0 {
		return renderColor{}
	}
	if a == 1 {
		return renderColor{vals[0], vals[1], vals[2], 1}
	}
	return renderColor{vals[0] * a, vals[1] * a, vals[2] * a, a}
}

// linearGradientCellSegment 判断单个输出像素覆盖的全部子像素参数区间是否严格落入同一线性渐变停靠点区间
// 入参: sampler 线性渐变采样器, tCenter 像素中心参数, halfSpan 像素四角相对中心的最大参数半跨距
// 返回: gradientSampleStop 左端点, gradientSampleStop 右端点, float64 映射后的像素中心参数, bool 是否严格落入单一停靠点区间
func linearGradientCellSegment(sampler *gradientSampler, tCenter, halfSpan float64) (gradientSampleStop, gradientSampleStop, float64, bool) {
	eps := 1e-12 * max(1, math.Abs(tCenter))
	tMin := tCenter - halfSpan - eps
	tMax := tCenter + halfSpan + eps
	var fMin, fMax, fCenter float64
	switch sampler.spread {
	case SpreadPad:
		if tMin <= 0 || tMax >= 1 {
			return gradientSampleStop{}, gradientSampleStop{}, 0, false
		}
		fMin, fMax, fCenter = tMin, tMax, tCenter
	case SpreadRepeat:
		if math.Abs(tCenter) >= 1<<52 || math.Floor(tMin) != math.Floor(tMax) {
			return gradientSampleStop{}, gradientSampleStop{}, 0, false
		}
		period := math.Floor(tCenter)
		fMin, fMax, fCenter = tMin-period, tMax-period, tCenter-period
		if fMin <= 0 || fMax >= 1 {
			return gradientSampleStop{}, gradientSampleStop{}, 0, false
		}
	case SpreadReflect:
		if math.Abs(tCenter) >= 1<<52 || math.Floor(tMin) != math.Floor(tMax) {
			return gradientSampleStop{}, gradientSampleStop{}, 0, false
		}
		period := math.Floor(tCenter)
		if int64(period)&1 == 0 {
			fMin, fMax, fCenter = tMin-period, tMax-period, tCenter-period
		} else {
			fMin, fMax, fCenter = 1-(tMax-period), 1-(tMin-period), 1-(tCenter-period)
		}
		if fMin <= 0 || fMax >= 1 {
			return gradientSampleStop{}, gradientSampleStop{}, 0, false
		}
	default:
		return gradientSampleStop{}, gradientSampleStop{}, 0, false
	}
	lo, hi, ok := sampler.findStopSegment(fCenter)
	if !ok || fMin <= lo.offset || fMax >= hi.offset {
		return gradientSampleStop{}, gradientSampleStop{}, 0, false
	}
	return lo, hi, fCenter, true
}

// paintLinearGradientSolidSpan 将一段恒定sRGB颜色按有无掩模分发至SIMD实色行核
// 入参: dst 目标像素片段, mask 可选二值掩模片段, fg 预乘sRGB颜色
func paintLinearGradientSolidSpan(dst []renderColor, mask []byte, fg renderColor) {
	if fg.a == 0 || len(dst) == 0 {
		return
	}
	if mask == nil {
		if fg.a == 1 {
			fillRenderColor(dst, fg)
		} else {
			blendSolidRowSRGB(dst, fg, 1-fg.a)
		}
		return
	}
	if fg.a == 1 {
		paintBinarySolidRowOpaque(dst, mask, fg)
	} else {
		paintBinarySolidRowBlendSRGB(dst, mask, fg, 1-fg.a)
	}
}

// paintLinearGradientRowSRGB 按常数步进dt/dx将单条sRGB线性渐变扫描行切分为单调段并分发至AVX2/NEON/purego向量核
// 入参: dstRow 目标像素行, maskRow 可选二值掩模行, sampler 线性渐变采样器, tStart 行首渐变参数, dtDx 子像素步进
func paintLinearGradientRowSRGB(dstRow []renderColor, maskRow []byte, sampler *gradientSampler, tStart, dtDx float64) {
	width := len(dstRow)
	if width == 0 {
		return
	}
	if dtDx == 0 {
		fg := linearGradientSRGBToRender(sampler.at(sampler.applySpread(tStart)), sampler.opacity)
		paintLinearGradientSolidSpan(dstRow, maskRow, fg)
		return
	}
	stops := sampler.stops
	lastStop := stops[len(stops)-1]
	spread := sampler.spread
	opacity := sampler.opacity
	for col := 0; col < width; {
		if maskRow != nil {
			for col+8 <= width && binary.LittleEndian.Uint64(maskRow[col:]) == 0 {
				col += 8
			}
			for col < width && maskRow[col] == 0 {
				col++
			}
			if col >= width {
				break
			}
		}
		tCur := tStart + float64(float64(col)*dtDx)
		remCols := width - col
		if spread == SpreadPad {
			if tCur <= 0 {
				run := remCols
				if dtDx > 0 {
					steps := math.Floor(-tCur/dtDx) + 1
					if steps < float64(run) {
						run = max(1, int(steps))
					}
					for run > 1 && tStart+float64(float64(col+run-1)*dtDx) > 0 {
						run--
					}
				}
				fg := linearGradientSRGBToRender(stops[0].values, opacity)
				if maskRow == nil {
					paintLinearGradientSolidSpan(dstRow[col:col+run], nil, fg)
				} else {
					paintLinearGradientSolidSpan(dstRow[col:col+run], maskRow[col:col+run], fg)
				}
				col += run
				continue
			}
			if tCur >= 1 {
				run := remCols
				if dtDx < 0 {
					steps := math.Floor((tCur-1)/(-dtDx)) + 1
					if steps < float64(run) {
						run = max(1, int(steps))
					}
					for run > 1 && tStart+float64(float64(col+run-1)*dtDx) < 1 {
						run--
					}
				}
				fg := linearGradientSRGBToRender(lastStop.values, opacity)
				if maskRow == nil {
					paintLinearGradientSolidSpan(dstRow[col:col+run], nil, fg)
				} else {
					paintLinearGradientSolidSpan(dstRow[col:col+run], maskRow[col:col+run], fg)
				}
				col += run
				continue
			}
			lo, hi, ok := sampler.findStopSegment(tCur)
			if ok {
				run := remCols
				if dtDx > 0 {
					steps := math.Floor((hi.offset-tCur)/dtDx) + 1
					if steps < float64(run) {
						run = max(1, int(steps))
					}
					for run > 1 && tStart+float64(float64(col+run-1)*dtDx) >= hi.offset {
						run--
					}
				} else {
					steps := math.Floor((tCur-lo.offset)/(-dtDx)) + 1
					if steps < float64(run) {
						run = max(1, int(steps))
					}
					for run > 1 && tStart+float64(float64(col+run-1)*dtDx) < lo.offset {
						run--
					}
				}
				if lo.values == hi.values {
					fg := linearGradientSRGBToRender(lo.values, opacity)
					if maskRow == nil {
						paintLinearGradientSolidSpan(dstRow[col:col+run], nil, fg)
					} else {
						paintLinearGradientSolidSpan(dstRow[col:col+run], maskRow[col:col+run], fg)
					}
					col += run
					continue
				}
				if run >= 2 {
					span := hi.offset - lo.offset
					u0 := (tCur - lo.offset) / span
					du := dtDx / span
					diff := [4]float64{hi.values[0] - lo.values[0], hi.values[1] - lo.values[1], hi.values[2] - lo.values[2], hi.values[3] - lo.values[3]}
					if maskRow == nil {
						linearGradientSpanSRGB(dstRow[col:col+run], lo.values, diff, u0, du, opacity)
					} else {
						linearGradientSpanMaskSRGB(dstRow[col:col+run], maskRow[col:col+run], lo.values, diff, u0, du, opacity)
					}
					col += run
					continue
				}
			}
		} else if math.Abs(tCur) < 1<<52 {
			period := math.Floor(tCur)
			odd := spread == SpreadReflect && int64(period)&1 != 0
			tEff := tCur - period
			dtEff := dtDx
			if odd {
				tEff = 1 - tEff
				dtEff = -dtDx
			}
			if tEff >= 0 && tEff < 1 {
				lo, hi, ok := sampler.findStopSegment(tEff)
				if ok {
					run := remCols
					if dtDx > 0 {
						pSteps := math.Floor((period+1-tCur)/dtDx) + 1
						if pSteps < float64(run) {
							run = max(1, int(pSteps))
						}
					} else {
						pSteps := math.Floor((tCur-period)/(-dtDx)) + 1
						if pSteps < float64(run) {
							run = max(1, int(pSteps))
						}
					}
					if dtEff > 0 {
						sSteps := math.Floor((hi.offset-tEff)/dtEff) + 1
						if sSteps < float64(run) {
							run = max(1, int(sSteps))
						}
					} else {
						sSteps := math.Floor((tEff-lo.offset)/(-dtEff)) + 1
						if sSteps < float64(run) {
							run = max(1, int(sSteps))
						}
					}
					for run > 1 {
						tEnd := tStart + float64(float64(col+run-1)*dtDx)
						if math.Floor(tEnd) != period {
							run--
							continue
						}
						eEnd := tEnd - period
						if odd {
							eEnd = 1 - eEnd
						}
						if eEnd < lo.offset || eEnd >= hi.offset {
							run--
							continue
						}
						break
					}
					if lo.values == hi.values && run >= 2 {
						fg := linearGradientSRGBToRender(lo.values, opacity)
						if maskRow == nil {
							paintLinearGradientSolidSpan(dstRow[col:col+run], nil, fg)
						} else {
							paintLinearGradientSolidSpan(dstRow[col:col+run], maskRow[col:col+run], fg)
						}
						col += run
						continue
					}
					if run >= 2 {
						span := hi.offset - lo.offset
						u0 := (tEff - lo.offset) / span
						du := dtEff / span
						diff := [4]float64{hi.values[0] - lo.values[0], hi.values[1] - lo.values[1], hi.values[2] - lo.values[2], hi.values[3] - lo.values[3]}
						if maskRow == nil {
							linearGradientSpanSRGB(dstRow[col:col+run], lo.values, diff, u0, du, opacity)
						} else {
							linearGradientSpanMaskSRGB(dstRow[col:col+run], maskRow[col:col+run], lo.values, diff, u0, du, opacity)
						}
						col += run
						continue
					}
				}
			}
		}
		fg := linearGradientSRGBToRender(sampler.at(sampler.applySpread(tCur)), opacity)
		if fg.a != 0 {
			if fg.a == 1 {
				dstRow[col] = fg
			} else {
				rem := 1 - fg.a
				d := dstRow[col]
				dstRow[col] = renderColor{fg.r + float64(d.r*rem), fg.g + float64(d.g*rem), fg.b + float64(d.b*rem), fg.a + float64(d.a*rem)}
			}
		}
		col++
	}
}

// paintRadialGradientRow 使用AVX2/NEON批量求根核采样并源叠合成单条径向渐变扫描行，奇异边缘精确回退radialExact
// 入参: dstRow 目标像素行, maskRow 可选二值掩模行, sampler 径向渐变采样器, subX0 行首子像素横坐标, py 当前行设备纵坐标, scale 子像素缩放倍率, target 目标色彩空间, padZeroFG 零端颜色, padOneFG 末段颜色, outsideFG 椭圆族外部颜色
// 返回: error 采样或扩展空间算术溢出错误
func paintRadialGradientRow(dstRow []renderColor, maskRow []byte, sampler *gradientSampler, subX0 int, py, scale float64, target renderColorSpace, padZeroFG, padOneFG, outsideFG renderColor) error {
	width := len(dstRow)
	if width == 0 {
		return nil
	}
	isSRGB := target == renderSRGB
	fastSRGB := isSRGB && sampler.space == ColorSRGB
	spread := sampler.spread
	opacity := sampler.opacity
	var tBuf [256]float64
	var stBuf [256]uint8
	for off := 0; off < width; off += len(tBuf) {
		n := min(len(tBuf), width-off)
		var mChunk []byte
		if maskRow != nil {
			mChunk = maskRow[off : off+n]
			if !maskRowNonZero(mChunk) {
				continue
			}
		}
		dChunk := dstRow[off : off+n]
		rp, ok := sampler.radialRowParams(subX0+off, n, py, scale)
		if !ok {
			for k := range n {
				if mChunk != nil && mChunk[k] == 0 {
					continue
				}
				px := (float64(subX0+off+k) + 0.5) / scale
				fg, err := sampler.sampleRenderColor(Point{px, py}, target)
				if err != nil {
					return err
				}
				if fg.a == 0 {
					continue
				}
				rem := 1 - fg.a
				d := dChunk[k]
				r := fg.r + float64(d.r*rem)
				g := fg.g + float64(d.g*rem)
				b := fg.b + float64(d.b*rem)
				a := fg.a + float64(d.a*rem)
				if !isSRGB && !finite4(r, g, b, a) {
					return fmt.Errorf("%w: compositor arithmetic overflow", ErrLimit)
				}
				dChunk[k] = renderColor{r, g, b, a}
			}
			continue
		}
		radialGradientRootsRow(tBuf[:n], stBuf[:n], &rp, n)
		for k := range n {
			if mChunk != nil && mChunk[k] == 0 {
				continue
			}
			var fg renderColor
			var err error
			switch stBuf[k] {
			case 0:
				fg = outsideFG
			case 1:
				t := tBuf[k]
				if spread == SpreadPad && t > 1 {
					fg = padOneFG
				} else {
					switch spread {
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
					vals := sampler.at(t)
					if fastSRGB {
						fg = linearGradientSRGBToRender(vals, opacity)
					} else {
						fg, err = imageRGBToRenderColor(vals[0], vals[1], vals[2], vals[3]*opacity, sampler.space, target, 0)
						if err != nil {
							return err
						}
					}
				}
			default:
				px := (float64(subX0+off+k) + 0.5) / scale
				fg, err = sampler.sampleRenderColor(Point{px, py}, target)
				if err != nil {
					return err
				}
			}
			if fg.a == 0 {
				continue
			}
			if isSRGB && fg.a == 1 {
				dChunk[k] = fg
				continue
			}
			rem := 1 - fg.a
			d := dChunk[k]
			r := fg.r + float64(d.r*rem)
			g := fg.g + float64(d.g*rem)
			b := fg.b + float64(d.b*rem)
			a := fg.a + float64(d.a*rem)
			if !isSRGB && !finite4(r, g, b, a) {
				return fmt.Errorf("%w: compositor arithmetic overflow", ErrLimit)
			}
			dChunk[k] = renderColor{r, g, b, a}
		}
	}
	return nil
}

// String 返回ICC渲染意图的名称
// 返回: string 渲染意图名称
func (i RenderingIntent) String() string {
	switch i {
	case IntentDefault:
		return "Default"
	case IntentPerceptual:
		return "Perceptual"
	case IntentRelativeColorimetric:
		return "RelativeColorimetric"
	case IntentSaturation:
		return "Saturation"
	case IntentAbsoluteColorimetric:
		return "AbsoluteColorimetric"
	default:
		return fmt.Sprintf("RenderingIntent(%d)", i)
	}
}

// Render 绘制指定页面，支持并发调用；关闭阅读器会等待绘制结束
// 错误或取消时不返回部分图像，Context在绘制步骤检查取消且不承诺中断底层ReaderAt正在进行的读取
// 入参: ctx 取消Context，nil采用Background, pageIndex 从零开始的页面序号, options 绘制参数，nil表示默认配置
// 返回: *image.NRGBA 独立页面图像，Bounds保留设备坐标, error 读取、参数、绘制或取消错误
func (r *Reader) Render(ctx context.Context, pageIndex int, options *RenderOptions) (*image.NRGBA, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	view, flush := r.bufferedWarningView()
	img, err := view.renderSelectedPage(ctx, options, pageIndex, "", nil)
	if err != nil {
		return nil, err
	}
	flush()
	return img, nil
}

// RenderPart 按包内部件URI绘制固定页面（含主索引外辅助页），并发安全并沿用Render的参数与预算
// 错误或取消时不返回部分图像，Context在绘制步骤检查取消且不中断底层ReaderAt读取
// 入参: ctx 取消Context，nil采用Background, part 页面部件的包根URI，不含查询或片段, options 绘制参数，nil采用默认值
// 返回: *image.NRGBA 独立页面图像，Bounds保留设备坐标, error 状态、URI、读取、绘制或取消错误
func (r *Reader) RenderPart(ctx context.Context, part string, options *RenderOptions) (*image.NRGBA, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	view, flush := r.bufferedWarningView()
	img, err := view.renderSelectedPage(ctx, options, -1, part, nil)
	if err != nil {
		return nil, err
	}
	flush()
	return img, nil
}

// RenderDevice 按显式目标ICC绘制页面，不经过八位sRGB预览或提交打印作业
// ColorSpace未指定时采用scRGB合成以保留扩展色域，显式sRGB仍采用现有sRGB合成策略
// 入参: ctx 取消Context，nil采用Background, pageIndex 从零开始的页面序号, device 必需的目标配置, options 绘制参数
// 返回: *DeviceImage 独立设备分量，失败为nil, error 参数、资源、转换或取消错误
func (r *Reader) RenderDevice(ctx context.Context, pageIndex int, device *DeviceColorTarget, options *RenderOptions) (*DeviceImage, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	configuration := deviceRenderConfiguration(options)
	state, err := newDeviceRenderStateMode(ctx, device, configuration, false)
	if err != nil {
		return nil, err
	}
	view, flush := r.bufferedWarningView()
	_, err = view.renderSelectedPage(ctx, &configuration, pageIndex, "", state)
	result, err := state.output(err)
	if err != nil {
		return nil, err
	}
	flush()
	return result, nil
}

// RenderPartDevice 按包内部件URI绘制辅助页面，与RenderDevice共用目标编码及预算
// 入参: ctx 取消Context，nil采用Background, part 页面包根URI, device 必需的目标配置, options 绘制参数
// 返回: *DeviceImage 独立设备分量，失败为nil, error 状态、资源、转换或取消错误
func (r *Reader) RenderPartDevice(ctx context.Context, part string, device *DeviceColorTarget, options *RenderOptions) (*DeviceImage, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	configuration := deviceRenderConfiguration(options)
	state, err := newDeviceRenderStateMode(ctx, device, configuration, false)
	if err != nil {
		return nil, err
	}
	view, flush := r.bufferedWarningView()
	_, err = view.renderSelectedPage(ctx, &configuration, -1, part, state)
	result, err := state.output(err)
	if err != nil {
		return nil, err
	}
	flush()
	return result, nil
}

// renderSelectedPage 在分配像素前验证页面头和输出范围，优先借用无指针扁平XML表与页级sceneArena共用绘制流程
// 入参: ctx 取消Context, options 公开绘制参数, pageIndex 全局零基页号（负值按part加载）, part 可选页面部件URI, device 可选设备输出状态
// 返回: *image.NRGBA 独立图像，失败为nil, error 参数、读取、预算、绘制或取消错误
func (r *Reader) renderSelectedPage(ctx context.Context, options *RenderOptions, pageIndex int, part string, device *deviceRenderState) (*image.NRGBA, error) {
	if r.closed {
		return nil, ErrClosed
	}
	configuration := RenderOptions{}
	if options != nil {
		configuration = *options
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	settings, transform, err := configuration.settings(ctx)
	if err != nil {
		return nil, err
	}
	if device != nil {
		if err := device.apply(&settings); err != nil {
			return nil, err
		}
	}
	page, doc, err := r.readPageHeaderFlatOrXML(settings.context, pageIndex, part)
	if err != nil {
		return nil, err
	}
	defer func() {
		releaseFlatXMLDoc(doc)
	}()
	var bounds image.Rectangle
	if configuration.Region != nil {
		bounds = *configuration.Region
	} else {
		bounds, err = renderPageBounds(page, transform, settings.samples)
		if err != nil {
			return nil, err
		}
	}
	if _, err := validateSceneOutput(bounds, transform, settings); err != nil {
		return nil, err
	}
	if configuration.Limits.MaxWork == 0 {
		settings.work = defaultScaledSceneWork(bounds, settings.samples, settings.work)
	}
	sceneArena := acquireSceneArena()
	defer releaseSceneArena(sceneArena)
	if doc != nil {
		page, err = r.completeFlatPageScene(settings.context, page, doc, true, true, sceneArena)
		releaseFlatXMLDoc(doc)
		doc = nil
	} else {
		page, err = r.readPageSceneContentModeWithArena(page, false, true, true, nil, sceneArena, settings.context)
	}
	if err != nil {
		return nil, err
	}
	result, err := r.renderLoadedPage(page, transform, bounds, settings)
	if err != nil {
		return nil, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return result, nil
}

// settings 规范化公开绘制参数并建立页面到设备的变换，不分配像素表面
// 入参: ctx 取消Context
// 返回: sceneRenderOptions 内部绘制参数, Matrix 有效变换, error 参数或数值范围错误
func (o RenderOptions) settings(ctx context.Context) (sceneRenderOptions, Matrix, error) {
	settings := defaultSceneRenderOptions()
	settings.context = normalizeContext(ctx)
	dpi := o.DPI
	if dpi == 0 {
		dpi = 96
	}
	if !finite3(dpi, o.Tolerance, o.HDRPeakNits) || dpi < 0 || o.Tolerance < 0 || o.HDRPeakNits < 0 || o.Workers < 0 || o.Samples != 0 && o.Samples != 1 && o.Samples != 2 && o.Samples != 4 && o.Samples != 8 {
		return settings, Matrix{}, fmt.Errorf("%w: render resolution or sampling", ErrInvalid)
	}
	settings.workers = o.Workers
	settings.hdrPeakNits = o.HDRPeakNits
	if o.Samples != 0 {
		settings.samples = o.Samples
	}
	if o.Tolerance != 0 {
		settings.tolerance = o.Tolerance
	}
	switch o.ColorSpace {
	case ColorUnknown, ColorSRGB:
	case ColorScRGB:
		settings.space = renderScRGB
	default:
		return settings, Matrix{}, fmt.Errorf("%w: render blend color space", ErrInvalid)
	}
	o.Limits.apply(&settings)
	bg := o.Background
	if bg == nil {
		bg = color.White
	}
	pixel := color.NRGBA64Model.Convert(bg).(color.NRGBA64)
	if pixel.A != 0 {
		background := Color{Space: ColorSRGB, Alpha: float64(pixel.A) / 65535, Components: []float64{float64(pixel.R) / 65535, float64(pixel.G) / 65535, float64(pixel.B) / 65535}}
		value, err := renderColorFromColor(background, settings.space)
		if err != nil {
			return settings, Matrix{}, err
		}
		settings.background = value
	}
	transform := Matrix{A: dpi / 96, D: dpi / 96}
	if transform.A == 0 {
		return settings, Matrix{}, fmt.Errorf("%w: render resolution precision", ErrLimit)
	}
	if o.Transform != nil {
		if !geometryFillMatrixFinite(*o.Transform) {
			return settings, Matrix{}, fmt.Errorf("%w: render transform", ErrInvalid)
		}
		transform = transform.Mul(*o.Transform)
	}
	if !geometryFillMatrixFinite(transform) {
		return settings, Matrix{}, fmt.Errorf("%w: render transform range", ErrLimit)
	}
	return settings, transform, nil
}

// apply 将公开资源上限应用到独立绘制配置，零值保留默认值，有符号负值映射为平台可寻址不限上限
// 入参: options 内部绘制配置
func (limits RenderLimits) apply(options *sceneRenderOptions) {
	for _, field := range []struct {
		value     int
		to        *int
		unlimited int
	}{
		{limits.MaxPixels, &options.pixels, renderUnlimitedInt},
		{limits.MaxElements, &options.elements, renderUnlimitedInt},
		{limits.MaxEdges, &options.edges, renderUnlimitedEdges},
		{limits.MaxGlyphs, &options.glyphs, renderUnlimitedInt},
		{limits.MaxFonts, &options.fonts, renderUnlimitedInt},
		{limits.MaxImages, &options.images, renderUnlimitedInt},
		{limits.MaxProfiles, &options.profiles, renderUnlimitedInt},
	} {
		if field.value < 0 {
			*field.to = field.unlimited
		} else if field.value != 0 {
			*field.to = field.value
		}
	}
	for _, field := range []struct {
		value int64
		to    *int64
	}{
		{limits.MaxFontBytes, &options.fontBytes},
		{limits.MaxImageBytes, &options.imageBytes},
		{limits.MaxProfileBytes, &options.profileBytes},
	} {
		if field.value < 0 {
			*field.to = renderUnlimitedBytes
		} else if field.value != 0 {
			*field.to = field.value
		}
	}
	if limits.MaxWork != 0 {
		options.work = limits.MaxWork
	}
	if limits.MaxImagePixels != 0 {
		options.imagePixels = limits.MaxImagePixels
	}
}

// printDiagnostic 在单次设备输出中按元素及内容去重有限种颜色政策诊断
// 入参: element 标准元素或执行阶段, message 固定政策说明
func (s *deviceRenderState) printDiagnostic(element, message string) {
	s.diagMu.Lock()
	defer s.diagMu.Unlock()
	for _, value := range s.diagnostics {
		if value.Element == element && value.Message == message {
			return
		}
	}
	s.diagnostics = append(s.diagnostics, Diagnostic{Element: element, Message: message})
}

// apply 将目标ICC占用计入共享profile预算，源资源仍使用同一绘制缓存及剩余额度
// 入参: settings 本次绘制设置
// 返回: error profile预算或取消错误
func (s *deviceRenderState) apply(settings *sceneRenderOptions) error {
	if err := checkContext(settings.context); err != nil {
		return err
	}
	if settings.profiles < 1 || int64(len(s.target.profile.data)) > settings.profileBytes {
		return fmt.Errorf("%w: device target profile budget", ErrLimit)
	}
	settings.profiles--
	settings.profileBytes -= int64(len(s.target.profile.data))
	if s.prepareWork > settings.work {
		return fmt.Errorf("%w: device target preparation work", ErrLimit)
	}
	settings.work -= s.prepareWork
	settings.device = s
	return nil
}

// allocate 检查设备缓冲区字节数及整数容量后建立独立输出
// 入参: bounds 已通过场景输出检查的设备范围
// 返回: error 输出字节预算错误
func (s *deviceRenderState) allocate(bounds image.Rectangle) error {
	if err := s.validateBounds(bounds); err != nil {
		return err
	}
	channels := s.target.profile.channels
	count := uint64(bounds.Dx()) * uint64(bounds.Dy())
	stride := uint64(bounds.Dx()) * uint64(channels+1)
	words := count * uint64(channels+1)
	s.result = &DeviceImage{Pix: make([]uint16, int(words)), Stride: int(stride), Rect: bounds, Channels: channels, Space: s.target.profile.space, Profile: s.target.profile.data}
	return nil
}

// validateBounds 在场景资源加载前检查目标分量容量，不分配缓冲区
// 入参: bounds 已通过尺寸及像素数检查的设备范围
// 返回: error 输出字节或整数容量错误
func (s *deviceRenderState) validateBounds(bounds image.Rectangle) error {
	channels := uint64(s.target.profile.channels + 1)
	count := uint64(bounds.Dx()) * uint64(bounds.Dy())
	if count > uint64(s.maxBytes)/2/channels || count > uint64(^uint(0)>>1)/2/channels || uint64(bounds.Dx()) > uint64(^uint(0)>>1)/channels {
		return fmt.Errorf("%w: device output byte budget", ErrLimit)
	}
	return nil
}

// pixel 将降采样后的高精度合成值直接连接至目标ICC，alpha不进入ICC管线
// 入参: x/y 设备坐标, c 预乘工作颜色, space 合成空间, mode 打印颜色策略
// 返回: error 非法颜色、数值或目标变换错误
func (s *deviceRenderState) pixel(x, y int, c renderColor, space renderColorSpace, mode PrintColorMode) error {
	if err := c.validate(); err != nil {
		return err
	}
	offset := (y-s.result.Rect.Min.Y)*s.result.Stride + (x-s.result.Rect.Min.X)*(s.result.Channels+1)
	alpha := uint16(math.Floor(c.a*65535 + 0.5))
	if alpha == 0 {
		return nil
	}
	linear := [3]float64{c.r / c.a, c.g / c.a, c.b / c.a}
	if space == renderSRGB {
		for axis := range 3 {
			linear[axis] = renderSRGBToLinear(colorClamp(linear[axis]))
		}
	}
	if mode == PrintColorGrayscale || mode == PrintColorMonochrome {
		luminance := colorClamp(0.2126*linear[0] + 0.7152*linear[1] + 0.0722*linear[2])
		if mode == PrintColorMonochrome {
			if luminance < 0.5 {
				luminance = 0
			} else {
				luminance = 1
			}
		}
		linear = [3]float64{luminance, luminance, luminance}
	}
	value, err := s.target.fromXYZ(iccMatrixColor(iccPCSFromLinearRGB, linear))
	if err != nil {
		return err
	}
	for channel, sample := range value[:s.result.Channels] {
		if !finite1(sample) {
			return fmt.Errorf("%w: device output sample", ErrLimit)
		}
		s.result.Pix[offset+channel] = uint16(math.Floor(colorClamp(sample)*65535 + 0.5))
	}
	s.result.Pix[offset+s.result.Channels] = alpha
	return nil
}

// output 只在完整绘制成功时交付设备图像，失败不暴露部分分量
// 入参: err 共享绘制流程返回的错误
// 返回: *DeviceImage 完整结果, error 绘制或内部状态错误
func (s *deviceRenderState) output(err error) (*DeviceImage, error) {
	if err != nil {
		return nil, err
	}
	if s.result == nil {
		return nil, fmt.Errorf("%w: missing device output", ErrInvalid)
	}
	s.diagMu.Lock()
	s.result.Diagnostics = append([]Diagnostic(nil), s.diagnostics...)
	s.diagMu.Unlock()
	return s.result, nil
}

// resetUniform 将渲染表面重置为纯色惰性基态，在对齐超采样图块上启用像素级均匀缓冲与紧凑八位子像素快路径
// 入参: c 初始纯色, samples 线性采样倍率
func (s *renderSurface) resetUniform(c renderColor, samples int) {
	h := s.bounds.Dy()
	w := s.bounds.Dx()
	s.pixelMode = false
	s.compactU8 = false
	s.hasAfterBounds = false
	s.afterBounds = image.Rectangle{}
	if h <= 0 || w <= 0 {
		s.lazy = false
		s.dirtyRows = 0
		return
	}
	if samples == 1 || samples == 2 || samples == 4 || samples == 8 {
		shift := uint8(bits.TrailingZeros(uint(samples)))
		if (h+(1<<shift)-1)>>shift <= 32 {
			s.minY = s.bounds.Min.Y
			s.lazy = true
			s.rowShift = shift
			s.dirtyRows = 0
			s.uniform = c
			mask := samples - 1
			if samples > 1 && s.bounds.Min.X&mask == 0 && s.bounds.Min.Y&mask == 0 && s.bounds.Max.X&mask == 0 && s.bounds.Max.Y&mask == 0 {
				cw := w >> shift
				ch := h >> shift
				if cw <= 32 && ch <= 32 {
					s.pixelMode = true
					s.coarseMinX = s.bounds.Min.X >> shift
					s.coarseMinY = s.bounds.Min.Y >> shift
					s.coarseW = cw
					s.coarseH = ch
					need := cw * ch
					if need <= len(s.coarseBuf) {
						s.coarse = s.coarseBuf[:need]
					} else if cap(s.coarse) >= need {
						s.coarse = s.coarse[:need]
					} else {
						s.coarse = make([]renderColor, need)
					}
					clear(s.subMask[:ch])
					if s.space == renderSRGB {
						_, s.compactU8 = exactU8RenderColor(c)
					}
				}
			}
			return
		}
	}
	s.lazy = false
	s.dirtyRows = 0
	if c != (renderColor{}) {
		fillRenderColor(s.pixels, c)
	} else {
		clear(s.pixels)
	}
}

// ensureCoarseRow 确保像素级均匀模式下指定输出行的粗像素行已初始化
// 入参: cy 相对表面起点的输出像素行索引
func (s *renderSurface) ensureCoarseRow(cy int) {
	bit := uint32(1) << uint(cy)
	if s.dirtyRows&bit != 0 {
		return
	}
	row := s.coarse[cy*s.coarseW : (cy+1)*s.coarseW]
	if s.uniform == (renderColor{}) {
		clear(row)
	} else {
		fillRenderColor(row, s.uniform)
	}
	s.subMask[cy] = 0
	s.dirtyRows |= bit
}

// ensurePixU8 按需分配块连续紧凑八位子像素缓冲，随渲染表面一起复用
func (s *renderSurface) ensurePixU8() {
	need := len(s.pixels) * 4
	if cap(s.pixU8) >= need {
		s.pixU8 = s.pixU8[:need]
		return
	}
	s.pixU8 = make([]byte, need)
}

// cellU8Slice 返回指定输出像素在紧凑八位子像素缓冲中的连续字节块
// 入参: cx 相对输出像素列索引, cy 相对输出像素行索引
// 返回: []byte 长度为samples*samples*4的连续子像素切片
func (s *renderSurface) cellU8Slice(cx, cy int) []byte {
	cellBytes := 4 << (s.rowShift * 2)
	off := (cy*s.coarseW + cx) * cellBytes
	return s.pixU8[off : off+cellBytes]
}

// expandCellU8With 将单个均匀输出像素按给定打包八位颜色展开到紧凑子像素缓冲并置subMask
// 入参: cx 相对输出像素列索引, cy 相对输出像素行索引, pack 小端打包的RGBA字节
func (s *renderSurface) expandCellU8With(cx, cy int, pack uint32) {
	s.ensurePixU8()
	cell := s.cellU8Slice(cx, cy)
	if pack == 0 {
		clear(cell)
	} else {
		pair := uint64(pack) | uint64(pack)<<32
		for i := 0; i < len(cell); i += 8 {
			binary.LittleEndian.PutUint64(cell[i:], pair)
		}
	}
	s.subMask[cy] |= uint32(1) << uint(cx)
}

// expandCellF64 将单个均匀输出像素展开到双精度子像素缓冲并置subMask
// 入参: cx 相对输出像素列索引, cy 相对输出像素行索引
func (s *renderSurface) expandCellF64(cx, cy int) {
	c := s.coarse[cy*s.coarseW+cx]
	samples := 1 << s.rowShift
	stride := s.bounds.Dx()
	baseY := cy << s.rowShift
	baseX := cx << s.rowShift
	isZero := c == (renderColor{})
	for sy := range samples {
		row := s.pixels[(baseY+sy)*stride+baseX : (baseY+sy)*stride+baseX+samples]
		if isZero {
			clear(row)
		} else {
			for sx := range samples {
				row[sx] = c
			}
		}
	}
	s.subMask[cy] |= uint32(1) << uint(cx)
}

// promoteToFloat64 将紧凑八位子像素缓冲中的全部脏格无损提升至双精度子像素缓冲，保持像素级均匀模式不变
func (s *renderSurface) promoteToFloat64() {
	if !s.compactU8 {
		return
	}
	samples := 1 << s.rowShift
	stride := s.bounds.Dx()
	dirty := s.dirtyRows
	for dirty != 0 {
		cy := bits.TrailingZeros32(dirty)
		dirty &^= uint32(1) << uint(cy)
		sm := s.subMask[cy]
		for sm != 0 {
			cx := bits.TrailingZeros32(sm)
			sm &^= uint32(1) << uint(cx)
			cell := s.cellU8Slice(cx, cy)
			baseY := cy << s.rowShift
			baseX := cx << s.rowShift
			for sy := range samples {
				dstRow := s.pixels[(baseY+sy)*stride+baseX : (baseY+sy)*stride+baseX+samples]
				cOff := (sy << s.rowShift) * 4
				for sx := range samples {
					o := cOff + sx*4
					dstRow[sx] = unpackU8RenderColor(cell[o], cell[o+1], cell[o+2], cell[o+3])
				}
			}
		}
	}
	s.compactU8 = false
}

// leavePixelMode 将像素级均匀表面中的已脏行无损展开至双精度像素缓冲并退回行块惰性模式
func (s *renderSurface) leavePixelMode() {
	if !s.pixelMode {
		return
	}
	if s.dirtyRows == 0 {
		s.pixelMode = false
		s.compactU8 = false
		return
	}
	if s.compactU8 {
		s.promoteToFloat64()
	}
	samples := 1 << s.rowShift
	stride := s.bounds.Dx()
	dirty := s.dirtyRows
	for dirty != 0 {
		cy := bits.TrailingZeros32(dirty)
		dirty &^= uint32(1) << uint(cy)
		sm := s.subMask[cy]
		baseY := cy << s.rowShift
		rowBase := cy * s.coarseW
		for cx := range s.coarseW {
			if sm&(uint32(1)<<uint(cx)) != 0 {
				continue
			}
			c := s.coarse[rowBase+cx]
			baseX := cx << s.rowShift
			isZero := c == (renderColor{})
			for sy := range samples {
				dstRow := s.pixels[(baseY+sy)*stride+baseX : (baseY+sy)*stride+baseX+samples]
				if isZero {
					clear(dstRow)
				} else {
					for sx := range samples {
						dstRow[sx] = c
					}
				}
			}
		}
	}
	s.pixelMode = false
	s.compactU8 = false
}

// paintCellBitMask 在像素级均匀模式下按64位子像素覆盖位图向单个输出像素写入或源叠合成颜色，满格跳过64倍子像素展开
// 入参: cx 相对输出像素列索引, cy 相对输出像素行索引, bitMask 按sy*samples+sx排布的覆盖位图, fg 已校验预乘前景色, fgIsU8 前景色是否可精确八位表示, fgPack 前景色小端打包字节
// 返回: error 扩展空间算术溢出错误
func (s *renderSurface) paintCellBitMask(cx, cy int, bitMask uint64, fg renderColor, fgIsU8 bool, fgPack uint32) error {
	if bitMask == 0 || fg.a == 0 {
		return nil
	}
	samples := 1 << s.rowShift
	var fullMask uint64
	if samples == 8 {
		fullMask = ^uint64(0)
	} else {
		fullMask = (uint64(1) << uint(samples*samples)) - 1
	}
	s.ensureCoarseRow(cy)
	cBit := uint32(1) << uint(cx)
	cIdx := cy*s.coarseW + cx
	isSRGB := s.space == renderSRGB
	if bitMask == fullMask {
		if fg.a == 1 && (isSRGB || !math.Signbit(fg.r) && !math.Signbit(fg.g) && !math.Signbit(fg.b)) {
			s.coarse[cIdx] = fg
			s.subMask[cy] &^= cBit
			return nil
		}
		if s.subMask[cy]&cBit == 0 {
			rem := 1 - fg.a
			d := s.coarse[cIdx]
			r := fg.r + float64(d.r*rem)
			g := fg.g + float64(d.g*rem)
			b := fg.b + float64(d.b*rem)
			a := fg.a + float64(d.a*rem)
			if !isSRGB && !finite4(r, g, b, a) {
				return fmt.Errorf("%w: compositor arithmetic overflow", ErrLimit)
			}
			s.coarse[cIdx] = renderColor{r, g, b, a}
			return nil
		}
	}
	if s.compactU8 && fgIsU8 {
		if s.subMask[cy]&cBit == 0 {
			if basePack, ok := exactU8RenderColor(s.coarse[cIdx]); ok {
				s.expandCellU8With(cx, cy, basePack)
			} else {
				s.promoteToFloat64()
			}
		}
		if s.compactU8 {
			cell := s.cellU8Slice(cx, cy)
			m := bitMask
			for m != 0 {
				idx := bits.TrailingZeros64(m)
				m &= m - 1
				binary.LittleEndian.PutUint32(cell[idx*4:], fgPack)
			}
			return nil
		}
	}
	if s.compactU8 {
		s.promoteToFloat64()
	}
	if s.subMask[cy]&cBit == 0 {
		s.expandCellF64(cx, cy)
	}
	stride := s.bounds.Dx()
	baseY := cy << s.rowShift
	baseX := cx << s.rowShift
	shift := s.rowShift
	subMask := samples - 1
	if fg.a == 1 && (isSRGB || !math.Signbit(fg.r) && !math.Signbit(fg.g) && !math.Signbit(fg.b)) {
		m := bitMask
		for m != 0 {
			idx := bits.TrailingZeros64(m)
			m &= m - 1
			s.pixels[(baseY+(idx>>shift))*stride+baseX+(idx&subMask)] = fg
		}
		return nil
	}
	rem := 1 - fg.a
	m := bitMask
	for m != 0 {
		idx := bits.TrailingZeros64(m)
		m &= m - 1
		off := (baseY+(idx>>shift))*stride + baseX + (idx & subMask)
		d := s.pixels[off]
		r := fg.r + float64(d.r*rem)
		g := fg.g + float64(d.g*rem)
		b := fg.b + float64(d.b*rem)
		a := fg.a + float64(d.a*rem)
		if !isSRGB && !finite4(r, g, b, a) {
			return fmt.Errorf("%w: compositor arithmetic overflow", ErrLimit)
		}
		s.pixels[off] = renderColor{r, g, b, a}
	}
	return nil
}

// materializeBlock 将指定输出行块从纯色基态物化到像素缓冲并置脏位
// 入参: b 相对表面起点的输出行块索引
func (s *renderSurface) materializeBlock(b int) {
	if s.pixelMode {
		s.leavePixelMode()
	}
	bit := uint32(1) << uint(b)
	if !s.lazy || s.dirtyRows&bit != 0 {
		return
	}
	stride := s.bounds.Dx()
	y0 := b << s.rowShift
	y1 := min(y0+(1<<s.rowShift), s.bounds.Dy())
	seg := s.pixels[y0*stride : y1*stride]
	if s.uniform == (renderColor{}) {
		clear(seg)
	} else {
		fillRenderColor(seg, s.uniform)
	}
	s.dirtyRows |= bit
}

// materializeRow 确保指定子像素纵坐标所属行块已物化，调用方须确认表面处于惰性模式
// 入参: y 全局子像素纵坐标
func (s *renderSurface) materializeRow(y int) {
	if s.pixelMode {
		s.leavePixelMode()
	}
	if b := (y - s.minY) >> s.rowShift; s.dirtyRows>>b&1 == 0 {
		s.materializeBlock(b)
	}
}

// materializeRows 将半开子像素纵坐标区间覆盖的未物化行块批量合并填充到像素缓冲
// 入参: minY 起始子像素纵坐标, maxY 结束子像素纵坐标
func (s *renderSurface) materializeRows(minY, maxY int) {
	if s.pixelMode {
		s.leavePixelMode()
	}
	if !s.lazy || minY >= maxY {
		return
	}
	b0 := uint(minY-s.bounds.Min.Y) >> s.rowShift
	b1 := uint(maxY-1-s.bounds.Min.Y) >> s.rowShift
	mask := uint32((uint64(1)<<(b1-b0+1) - 1) << b0)
	missing := mask &^ s.dirtyRows
	if missing == 0 {
		return
	}
	stride := s.bounds.Dx()
	height := s.bounds.Dy()
	isZero := s.uniform == (renderColor{})
	for missing != 0 {
		bStart := uint(bits.TrailingZeros32(missing))
		shifted := missing >> bStart
		runLen := uint(bits.TrailingZeros32(^shifted))
		y0 := int(bStart) << s.rowShift
		y1 := min(int(bStart+runLen)<<s.rowShift, height)
		seg := s.pixels[y0*stride : y1*stride]
		if isZero {
			clear(seg)
		} else {
			fillRenderColor(seg, s.uniform)
		}
		missing &^= uint32((uint64(1)<<runLen - 1) << bStart)
	}
	s.dirtyRows |= mask
}

// materializeAll 将整个惰性表面的未物化行块全部物化到像素缓冲
func (s *renderSurface) materializeAll() {
	s.materializeRows(s.bounds.Min.Y, s.bounds.Max.Y)
}

// paintBinarySolid 以二值覆盖掩模快速合成已校验纯色画刷，逐比特保持source-over公式
// 入参: mask 仅含零与满覆盖的二值掩模, fg 已校验的预乘纯色
// 返回: error 扩展空间溢出错误
func (s *renderSurface) paintBinarySolid(mask *image.Alpha, fg renderColor) error {
	if fg.a == 0 {
		return nil
	}
	bounds := s.bounds.Intersect(mask.Bounds())
	width := bounds.Dx()
	if width <= 0 || bounds.Dy() <= 0 {
		return nil
	}
	if s.pixelMode {
		samples := 1 << s.rowShift
		shift := s.rowShift
		var fgPack uint32
		fgIsU8 := false
		if s.compactU8 {
			fgPack, fgIsU8 = exactU8RenderColor(fg)
		}
		cy0 := (bounds.Min.Y - s.bounds.Min.Y) >> shift
		cy1 := ((bounds.Max.Y - 1 - s.bounds.Min.Y) >> shift) + 1
		cx0 := (bounds.Min.X - s.bounds.Min.X) >> shift
		cx1 := ((bounds.Max.X - 1 - s.bounds.Min.X) >> shift) + 1
		for cy := cy0; cy < cy1; cy++ {
			gy0 := s.bounds.Min.Y + (cy << shift)
			for cx := cx0; cx < cx1; cx++ {
				gx0 := s.bounds.Min.X + (cx << shift)
				bm := maskCellBitMask(mask, gx0, gy0, bounds, samples)
				if bm == 0 {
					continue
				}
				if err := s.paintCellBitMask(cx, cy, bm, fg, fgIsU8, fgPack); err != nil {
					return err
				}
			}
		}
		return nil
	}
	surfStride := s.bounds.Dx()
	surfColOff := bounds.Min.X - s.bounds.Min.X
	maskColOff := bounds.Min.X - mask.Rect.Min.X
	rem := 1 - fg.a
	if s.space == renderSRGB {
		if fg.a == 1 {
			for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
				mOff := (y-mask.Rect.Min.Y)*mask.Stride + maskColOff
				maskRow := mask.Pix[mOff : mOff+width]
				if s.lazy {
					if !maskRowNonZero(maskRow) {
						continue
					}
					s.materializeRow(y)
				}
				sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
				paintBinarySolidRowOpaque(s.pixels[sOff:sOff+width], maskRow, fg)
			}
			return nil
		}
		for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
			mOff := (y-mask.Rect.Min.Y)*mask.Stride + maskColOff
			maskRow := mask.Pix[mOff : mOff+width]
			if s.lazy {
				if !maskRowNonZero(maskRow) {
					continue
				}
				s.materializeRow(y)
			}
			sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
			paintBinarySolidRowBlendSRGB(s.pixels[sOff:sOff+width], maskRow, fg, rem)
		}
		return nil
	}
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		mOff := (y-mask.Rect.Min.Y)*mask.Stride + maskColOff
		maskRow := mask.Pix[mOff : mOff+width]
		if s.lazy {
			if !maskRowNonZero(maskRow) {
				continue
			}
			s.materializeRow(y)
		}
		sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
		if !paintBinarySolidRowBlendScRGB(s.pixels[sOff:sOff+width], maskRow, fg, rem) {
			return fmt.Errorf("%w: compositor arithmetic overflow", ErrLimit)
		}
	}
	return nil
}

// paintLinearGradientPixelMode 在pixelMode下对全覆盖安全内部像素免去64x子像素展开，并对边界与重叠像素局部按需展开后以向量核合成
// 入参: bounds 子像素有效绘制范围, mask 可选二值掩模(nil表示轴对齐整矩形), scale 子像素缩放倍率, sampler 线性渐变采样器
// 返回: bool 是否已由pixelMode路径接管完成, error 采样或合成溢出错误
func (s *renderSurface) paintLinearGradientPixelMode(bounds image.Rectangle, mask *image.Alpha, scale float64, sampler *gradientSampler) (bool, error) {
	if sampler.kind != BrushLinearGradient || sampler.constant || !sampler.linFast || !sampler.linStepOK {
		return false, nil
	}
	sameSpace := sampler.space == ColorSRGB && s.space == renderSRGB || sampler.space == ColorScRGB && s.space == renderScRGB
	if !sameSpace {
		return false, nil
	}
	samples := 1 << s.rowShift
	shift := s.rowShift
	subStepX := sampler.linTX / scale
	subStepY := sampler.linTY / scale
	if !finite2(subStepX, subStepY) {
		return false, nil
	}
	cy0 := (bounds.Min.Y - s.bounds.Min.Y) >> shift
	cy1 := ((bounds.Max.Y - 1 - s.bounds.Min.Y) >> shift) + 1
	cx0 := (bounds.Min.X - s.bounds.Min.X) >> shift
	cx1 := ((bounds.Max.X - 1 - s.bounds.Min.X) >> shift) + 1
	colCount := cx1 - cx0
	if colCount <= 0 || cy0 >= cy1 {
		return true, nil
	}
	c00X, c00Y := float64(s.coarseMinX+cx0)+0.5, float64(s.coarseMinY+cy0)+0.5
	c11X, c11Y := float64(s.coarseMinX+cx1-1)+0.5, float64(s.coarseMinY+cy1-1)+0.5
	t00, ok00 := sampler.linearFastT(Point{c00X, c00Y})
	t10, ok10 := sampler.linearFastT(Point{c11X, c00Y})
	t01, ok01 := sampler.linearFastT(Point{c00X, c11Y})
	t11, ok11 := sampler.linearFastT(Point{c11X, c11Y})
	if !ok00 || !ok10 || !ok01 || !ok11 {
		return false, nil
	}
	dx := float64(cx1 - 1 - cx0)
	dy := float64(cy1 - 1 - cy0)
	est10 := t00 + float64(dx*sampler.linTX)
	est01 := t00 + float64(dy*sampler.linTY)
	est11 := t00 + float64(dx*sampler.linTX) + float64(dy*sampler.linTY)
	tol10 := 1e-12 * max(1, max(math.Abs(t00), math.Abs(t10)))
	tol01 := 1e-12 * max(1, max(math.Abs(t00), math.Abs(t01)))
	tol11 := 1e-12 * max(1, max(math.Abs(t00), math.Abs(t11)))
	if !finite1(est10) || math.Abs(est10-t10) > tol10 || !finite1(est01) || math.Abs(est01-t01) > tol01 || !finite1(est11) || math.Abs(est11-t11) > tol11 {
		return false, nil
	}
	var fullCellMask uint64
	if samples == 8 {
		fullCellMask = ^uint64(0)
	} else {
		fullCellMask = (uint64(1) << uint(samples*samples)) - 1
	}
	halfSpan := 0.5 * float64(samples-1) * (math.Abs(subStepX) + math.Abs(subStepY))
	varScale := float64(samples*samples-1) / 12.0 * (subStepX*subStepX + subStepY*subStepY)
	isSRGB := s.space == renderSRGB
	surfStride := s.bounds.Dx()
	opacity := sampler.opacity
	stops := sampler.stops
	lastStop := stops[len(stops)-1]
	padZeroFG, err := imageRGBToRenderColor(stops[0].values[0], stops[0].values[1], stops[0].values[2], stops[0].values[3]*opacity, sampler.space, s.space, 0)
	if err != nil {
		return true, err
	}
	padOneFG, err := imageRGBToRenderColor(lastStop.values[0], lastStop.values[1], lastStop.values[2], lastStop.values[3]*opacity, sampler.space, s.space, 0)
	if err != nil {
		return true, err
	}
	var cellMasks [32]uint64
	for cy := cy0; cy < cy1; cy++ {
		gy0 := s.bounds.Min.Y + (cy << shift)
		outY := s.coarseMinY + cy
		var activeCols uint32
		if mask != nil {
			for col := range colCount {
				gx0 := s.bounds.Min.X + ((cx0 + col) << shift)
				bm := maskCellBitMask(mask, gx0, gy0, bounds, samples)
				cellMasks[col] = bm
				if bm != 0 {
					activeCols |= uint32(1) << uint(col)
				}
			}
		} else {
			sy0 := max(bounds.Min.Y, gy0) - gy0
			sy1 := min(bounds.Max.Y, gy0+samples) - gy0
			rectYMask := rectAxisMask(sy0, sy1)
			for col := range colCount {
				gx0 := s.bounds.Min.X + ((cx0 + col) << shift)
				sx0 := max(bounds.Min.X, gx0) - gx0
				sx1 := min(bounds.Max.X, gx0+samples) - gx0
				bm := axisProductBitMask(rectAxisMask(sx0, sx1), rectYMask, samples)
				cellMasks[col] = bm
				if bm != 0 {
					activeCols |= uint32(1) << uint(col)
				}
			}
		}
		if activeCols == 0 {
			continue
		}
		tRowCenter, okRow := sampler.linearFastT(Point{float64(s.coarseMinX+cx0) + 0.5, float64(outY) + 0.5})
		var needSubCols uint32
		if !okRow {
			needSubCols = activeCols
		} else {
			remCols := activeCols
			for remCols != 0 {
				col := bits.TrailingZeros32(remCols)
				remCols &= remCols - 1
				cx := cx0 + col
				bm := cellMasks[col]
				tCenter := tRowCenter + float64(float64(col)*sampler.linTX)
				if !finite1(tCenter) {
					needSubCols |= uint32(1) << uint(col)
					continue
				}
				eps := 1e-12 * max(1, math.Abs(tCenter))
				if halfSpan == 0 {
					vals := sampler.at(sampler.applySpread(tCenter))
					fg, err := imageRGBToRenderColor(vals[0], vals[1], vals[2], vals[3]*opacity, sampler.space, s.space, 0)
					if err != nil {
						return true, err
					}
					var fgPack uint32
					fgIsU8 := false
					if s.compactU8 && bm != fullCellMask {
						fgPack, fgIsU8 = exactU8RenderColor(fg)
					}
					if err := s.paintCellBitMask(cx, cy, bm, fg, fgIsU8, fgPack); err != nil {
						return true, err
					}
					continue
				}
				if sampler.spread == SpreadPad {
					if tCenter+halfSpan+eps <= 0 {
						var fgPack uint32
						fgIsU8 := false
						if s.compactU8 && bm != fullCellMask {
							fgPack, fgIsU8 = exactU8RenderColor(padZeroFG)
						}
						if err := s.paintCellBitMask(cx, cy, bm, padZeroFG, fgIsU8, fgPack); err != nil {
							return true, err
						}
						continue
					}
					if tCenter-halfSpan-eps >= 1 {
						var fgPack uint32
						fgIsU8 := false
						if s.compactU8 && bm != fullCellMask {
							fgPack, fgIsU8 = exactU8RenderColor(padOneFG)
						}
						if err := s.paintCellBitMask(cx, cy, bm, padOneFG, fgIsU8, fgPack); err != nil {
							return true, err
						}
						continue
					}
				}
				outX := s.coarseMinX + cx
				if bm == fullCellMask && s.hasAfterBounds && !image.Pt(outX, outY).In(s.afterBounds) {
					if lo, hi, tEffC, segOK := linearGradientCellSegment(sampler, tCenter, halfSpan); segOK {
						dr, dg, db, daRaw := hi.values[0]-lo.values[0], hi.values[1]-lo.values[1], hi.values[2]-lo.values[2], hi.values[3]-lo.values[3]
						if finite4(dr, dg, db, daRaw) {
							span := hi.offset - lo.offset
							uC := (tEffC - lo.offset) / span
							rC := lo.values[0] + float64(dr*uC)
							gC := lo.values[1] + float64(dg*uC)
							bC := lo.values[2] + float64(db*uC)
							aC := (lo.values[3] + float64(daRaw*uC)) * opacity
							cBit := uint32(1) << uint(cx)
							cIdx := cy*s.coarseW + cx
							opaqueSeg := lo.values[3] == 1 && hi.values[3] == 1 && opacity == 1 && (isSRGB || !math.Signbit(rC) && !math.Signbit(gC) && !math.Signbit(bC))
							if opaqueSeg {
								s.ensureCoarseRow(cy)
								s.coarse[cIdx] = renderColor{rC, gC, bC, 1}
								s.subMask[cy] &^= cBit
								continue
							}
							if s.dirtyRows&(uint32(1)<<uint(cy)) == 0 || s.subMask[cy]&cBit == 0 {
								s.ensureCoarseRow(cy)
								if aC <= 0 && lo.values[3] == 0 && hi.values[3] == 0 {
									continue
								}
								varU := varScale / (span * span)
								da := daRaw * opacity
								pr := rC*aC + dr*da*varU
								pg := gC*aC + dg*da*varU
								pb := bC*aC + db*da*varU
								rem := 1 - aC
								d := s.coarse[cIdx]
								r := pr + float64(d.r*rem)
								g := pg + float64(d.g*rem)
								b := pb + float64(d.b*rem)
								a := aC + float64(d.a*rem)
								if !isSRGB && !finite4(r, g, b, a) {
									return true, fmt.Errorf("%w: compositor arithmetic overflow", ErrLimit)
								}
								s.coarse[cIdx] = renderColor{r, g, b, a}
								continue
							}
						}
					}
				}
				needSubCols |= uint32(1) << uint(col)
			}
		}
		if needSubCols == 0 {
			continue
		}
		if s.compactU8 {
			s.promoteToFloat64()
		}
		s.ensureCoarseRow(cy)
		expCols := needSubCols
		for expCols != 0 {
			col := bits.TrailingZeros32(expCols)
			expCols &= expCols - 1
			cx := cx0 + col
			if s.subMask[cy]&(uint32(1)<<uint(cx)) == 0 {
				s.expandCellF64(cx, cy)
			}
		}
		syStart := max(bounds.Min.Y, gy0)
		syEnd := min(bounds.Max.Y, gy0+samples)
		for needSubCols != 0 {
			cStart := bits.TrailingZeros32(needSubCols)
			shifted := needSubCols >> uint(cStart)
			cRun := bits.TrailingZeros32(^shifted)
			needSubCols &^= uint32((uint64(1)<<uint(cRun) - 1) << uint(cStart))
			subX0 := max(bounds.Min.X, s.bounds.Min.X+((cx0+cStart)<<shift))
			subX1 := min(bounds.Max.X, s.bounds.Min.X+((cx0+cStart+cRun)<<shift))
			spanW := subX1 - subX0
			if spanW <= 0 {
				continue
			}
			surfXOff := subX0 - s.bounds.Min.X
			for y := syStart; y < syEnd; y++ {
				py := (float64(y) + 0.5) / scale
				sOff := (y-s.bounds.Min.Y)*surfStride + surfXOff
				dstRow := s.pixels[sOff : sOff+spanW]
				var maskRow []byte
				if mask != nil {
					mOff := (y-mask.Rect.Min.Y)*mask.Stride + (subX0 - mask.Rect.Min.X)
					maskRow = mask.Pix[mOff : mOff+spanW]
					if !maskRowNonZero(maskRow) {
						continue
					}
				}
				if okRow && isSRGB {
					if tStart, dtDx, ok := sampler.linearRowParams(subX0, spanW, py, scale); ok {
						paintLinearGradientRowSRGB(dstRow, maskRow, sampler, tStart, dtDx)
						continue
					}
				}
				for k := range spanW {
					if maskRow != nil && maskRow[k] == 0 {
						continue
					}
					px := (float64(subX0+k) + 0.5) / scale
					fg, err := sampler.sampleRenderColor(Point{px, py}, s.space)
					if err != nil {
						return true, err
					}
					if fg.a == 0 {
						continue
					}
					rem := 1 - fg.a
					d := dstRow[k]
					r := fg.r + float64(d.r*rem)
					g := fg.g + float64(d.g*rem)
					b := fg.b + float64(d.b*rem)
					a := fg.a + float64(d.a*rem)
					if !isSRGB && !finite4(r, g, b, a) {
						return true, fmt.Errorf("%w: compositor arithmetic overflow", ErrLimit)
					}
					dstRow[k] = renderColor{r, g, b, a}
				}
			}
		}
	}
	return true, nil
}

// paintRadialGradientPixelMode 在pixelMode下对径向渐变均匀外围与锥外粗像素免去64x展开，过渡区按需局部展开并以向量核批量求根合成
// 入参: bounds 子像素有效绘制范围, mask 可选二值掩模(nil表示轴对齐整矩形), scale 子像素缩放倍率, sampler 径向渐变采样器
// 返回: bool 是否已由pixelMode路径接管完成, error 采样或合成溢出错误
func (s *renderSurface) paintRadialGradientPixelMode(bounds image.Rectangle, mask *image.Alpha, scale float64, sampler *gradientSampler) (bool, error) {
	if sampler.kind != BrushRadialGradient || sampler.constant || !sampler.radFast || !sampler.radStepOK {
		return false, nil
	}
	samples := 1 << s.rowShift
	shift := s.rowShift
	cy0 := (bounds.Min.Y - s.bounds.Min.Y) >> shift
	cy1 := ((bounds.Max.Y - 1 - s.bounds.Min.Y) >> shift) + 1
	cx0 := (bounds.Min.X - s.bounds.Min.X) >> shift
	cx1 := ((bounds.Max.X - 1 - s.bounds.Min.X) >> shift) + 1
	colCount := cx1 - cx0
	if colCount <= 0 || cy0 >= cy1 {
		return true, nil
	}
	checkCorner := func(devX, devY float64) bool {
		p := sampler.inverse.Transform(Point{devX, devY})
		if !finite2(p.X, p.Y) {
			return false
		}
		qx, qy := (p.X-sampler.origin.X)/sampler.radius.X, (p.Y-sampler.origin.Y)/sampler.radius.Y
		ex := sampler.radQXx*devX + sampler.radQXy*devY + sampler.radQX0
		ey := sampler.radQYx*devX + sampler.radQYy*devY + sampler.radQY0
		if !finite4(qx, qy, ex, ey) {
			return false
		}
		return math.Abs(ex-qx) <= 1e-12*max(1, math.Abs(qx)) && math.Abs(ey-qy) <= 1e-12*max(1, math.Abs(qy))
	}
	c00X, c00Y := float64(s.coarseMinX+cx0)+0.5, float64(s.coarseMinY+cy0)+0.5
	c11X, c11Y := float64(s.coarseMinX+cx1-1)+0.5, float64(s.coarseMinY+cy1-1)+0.5
	if !checkCorner(c00X, c00Y) || !checkCorner(c11X, c00Y) || !checkCorner(c00X, c11Y) || !checkCorner(c11X, c11Y) {
		return false, nil
	}
	halfSub := 0.5 * float64(samples-1) / scale
	hqx := halfSub * (math.Abs(sampler.radQXx) + math.Abs(sampler.radQXy))
	hqy := halfSub * (math.Abs(sampler.radQYx) + math.Abs(sampler.radQYy))
	rCell := math.Hypot(hqx, hqy)
	if !finite1(rCell) {
		return false, nil
	}
	var fullCellMask uint64
	if samples == 8 {
		fullCellMask = ^uint64(0)
	} else {
		fullCellMask = (uint64(1) << uint(samples*samples)) - 1
	}
	stops := sampler.stops
	opacity := sampler.opacity
	padZeroFG, err := imageRGBToRenderColor(stops[0].values[0], stops[0].values[1], stops[0].values[2], stops[0].values[3]*opacity, sampler.space, s.space, 0)
	if err != nil {
		return true, err
	}
	lastStop := stops[len(stops)-1]
	padOneFG, err := imageRGBToRenderColor(lastStop.values[0], lastStop.values[1], lastStop.values[2], lastStop.values[3]*opacity, sampler.space, s.space, 0)
	if err != nil {
		return true, err
	}
	outsideFG := padOneFG
	if sampler.spread == SpreadReflect {
		outsideFG = padZeroFG
	}
	var padZeroPack, padOnePack, outsidePack uint32
	var padZeroU8, padOneU8, outsideU8 bool
	if s.compactU8 {
		padZeroPack, padZeroU8 = exactU8RenderColor(padZeroFG)
		padOnePack, padOneU8 = exactU8RenderColor(padOneFG)
		outsidePack, outsideU8 = exactU8RenderColor(outsideFG)
	}
	dx, dy, radA := sampler.radDX, sampler.radDY, sampler.radA
	dNorm := math.Hypot(dx, dy)
	t0 := stops[0].offset
	t1 := lastStop.offset
	surfStride := s.bounds.Dx()
	var cellMasks [32]uint64
	for cy := cy0; cy < cy1; cy++ {
		gy0 := s.bounds.Min.Y + (cy << shift)
		outY := s.coarseMinY + cy
		var activeCols uint32
		if mask != nil {
			for col := range colCount {
				gx0 := s.bounds.Min.X + ((cx0 + col) << shift)
				bm := maskCellBitMask(mask, gx0, gy0, bounds, samples)
				cellMasks[col] = bm
				if bm != 0 {
					activeCols |= uint32(1) << uint(col)
				}
			}
		} else {
			sy0 := max(bounds.Min.Y, gy0) - gy0
			sy1 := min(bounds.Max.Y, gy0+samples) - gy0
			rectYMask := rectAxisMask(sy0, sy1)
			for col := range colCount {
				gx0 := s.bounds.Min.X + ((cx0 + col) << shift)
				sx0 := max(bounds.Min.X, gx0) - gx0
				sx1 := min(bounds.Max.X, gx0+samples) - gx0
				bm := axisProductBitMask(rectAxisMask(sx0, sx1), rectYMask, samples)
				cellMasks[col] = bm
				if bm != 0 {
					activeCols |= uint32(1) << uint(col)
				}
			}
		}
		if activeCols == 0 {
			continue
		}
		devY := float64(outY) + 0.5
		rowQXBase := sampler.radQXx*(float64(s.coarseMinX+cx0)+0.5) + sampler.radQXy*devY + sampler.radQX0
		rowQYBase := sampler.radQYx*(float64(s.coarseMinX+cx0)+0.5) + sampler.radQYy*devY + sampler.radQY0
		var needSubCols uint32
		remCols := activeCols
		for remCols != 0 {
			col := bits.TrailingZeros32(remCols)
			remCols &= remCols - 1
			cx := cx0 + col
			bm := cellMasks[col]
			qxc := rowQXBase + float64(float64(col)*sampler.radQXx)
			qyc := rowQYBase + float64(float64(col)*sampler.radQYx)
			if !finite2(qxc, qyc) {
				needSubCols |= uint32(1) << uint(col)
				continue
			}
			if radA < 0 && sampler.spread == SpreadPad {
				if t1 > 0 {
					dist1 := math.Hypot(qxc-t1*dx, qyc-t1*dy)
					if dist1-rCell > t1+1e-9*max(1, dist1+t1+rCell) {
						if err := s.paintCellBitMask(cx, cy, bm, padOneFG, s.compactU8 && bm != fullCellMask && padOneU8, padOnePack); err != nil {
							return true, err
						}
						continue
					}
				}
				if t0 > 0 {
					dist0 := math.Hypot(qxc-t0*dx, qyc-t0*dy)
					if dist0+rCell < t0-1e-9*max(1, t0+rCell) {
						if err := s.paintCellBitMask(cx, cy, bm, padZeroFG, s.compactU8 && bm != fullCellMask && padZeroU8, padZeroPack); err != nil {
							return true, err
						}
						continue
					}
				}
			} else if radA > 0 {
				qNorm := math.Hypot(qxc, qyc)
				dot := qxc*dx + qyc*dy
				cross := math.Abs(qxc*dy - qyc*dx)
				if dot+rCell*dNorm < -1e-9*max(1, (qNorm+rCell)*dNorm) || cross-rCell*dNorm > qNorm+rCell+1e-9*max(1, qNorm+rCell*dNorm) {
					if err := s.paintCellBitMask(cx, cy, bm, outsideFG, s.compactU8 && bm != fullCellMask && outsideU8, outsidePack); err != nil {
						return true, err
					}
					continue
				}
			}
			needSubCols |= uint32(1) << uint(col)
		}
		if needSubCols == 0 {
			continue
		}
		if s.compactU8 {
			s.promoteToFloat64()
		}
		s.ensureCoarseRow(cy)
		expCols := needSubCols
		for expCols != 0 {
			col := bits.TrailingZeros32(expCols)
			expCols &= expCols - 1
			cx := cx0 + col
			if s.subMask[cy]&(uint32(1)<<uint(cx)) == 0 {
				s.expandCellF64(cx, cy)
			}
		}
		syStart := max(bounds.Min.Y, gy0)
		syEnd := min(bounds.Max.Y, gy0+samples)
		for needSubCols != 0 {
			cStart := bits.TrailingZeros32(needSubCols)
			shifted := needSubCols >> uint(cStart)
			cRun := bits.TrailingZeros32(^shifted)
			needSubCols &^= uint32((uint64(1)<<uint(cRun) - 1) << uint(cStart))
			subX0 := max(bounds.Min.X, s.bounds.Min.X+((cx0+cStart)<<shift))
			subX1 := min(bounds.Max.X, s.bounds.Min.X+((cx0+cStart+cRun)<<shift))
			spanW := subX1 - subX0
			if spanW <= 0 {
				continue
			}
			surfXOff := subX0 - s.bounds.Min.X
			for y := syStart; y < syEnd; y++ {
				py := (float64(y) + 0.5) / scale
				sOff := (y-s.bounds.Min.Y)*surfStride + surfXOff
				dstRow := s.pixels[sOff : sOff+spanW]
				var maskRow []byte
				if mask != nil {
					mOff := (y-mask.Rect.Min.Y)*mask.Stride + (subX0 - mask.Rect.Min.X)
					maskRow = mask.Pix[mOff : mOff+spanW]
					if !maskRowNonZero(maskRow) {
						continue
					}
				}
				if err := paintRadialGradientRow(dstRow, maskRow, sampler, subX0, py, scale, s.space, padZeroFG, padOneFG, outsideFG); err != nil {
					return true, err
				}
			}
		}
	}
	return true, nil
}

// paintBinaryGradient 以二值覆盖掩模零分配采样并合成渐变画刷
// 入参: mask 二值覆盖掩模, scale 子像素缩放倍率, sampler 只读渐变采样器
// 返回: error 采样或合成错误
func (s *renderSurface) paintBinaryGradient(mask *image.Alpha, scale float64, sampler *gradientSampler) error {
	bounds := s.bounds.Intersect(mask.Bounds())
	width := bounds.Dx()
	if width <= 0 || bounds.Dy() <= 0 {
		return nil
	}
	if sampler.constant {
		fg, err := sampler.sampleRenderColor(Point{}, s.space)
		if err != nil {
			return err
		}
		return s.paintBinarySolid(mask, fg)
	}
	if s.pixelMode {
		var handled bool
		var err error
		if sampler.kind == BrushLinearGradient {
			handled, err = s.paintLinearGradientPixelMode(bounds, mask, scale, sampler)
		} else {
			handled, err = s.paintRadialGradientPixelMode(bounds, mask, scale, sampler)
		}
		if handled || err != nil {
			return err
		}
		s.leavePixelMode()
	}
	surfStride := s.bounds.Dx()
	surfColOff := bounds.Min.X - s.bounds.Min.X
	maskColOff := bounds.Min.X - mask.Rect.Min.X
	isSRGB := s.space == renderSRGB
	fastLinearSRGB := isSRGB && sampler.space == ColorSRGB && sampler.kind == BrushLinearGradient && sampler.linFast && sampler.linStepOK
	fastRadial := sampler.kind == BrushRadialGradient && sampler.radFast && sampler.radStepOK
	var padZeroFG, padOneFG, outsideFG renderColor
	if fastRadial {
		stops := sampler.stops
		var err error
		padZeroFG, err = imageRGBToRenderColor(stops[0].values[0], stops[0].values[1], stops[0].values[2], stops[0].values[3]*sampler.opacity, sampler.space, s.space, 0)
		if err != nil {
			return err
		}
		lastStop := stops[len(stops)-1]
		padOneFG, err = imageRGBToRenderColor(lastStop.values[0], lastStop.values[1], lastStop.values[2], lastStop.values[3]*sampler.opacity, sampler.space, s.space, 0)
		if err != nil {
			return err
		}
		outsideFG = padOneFG
		if sampler.spread == SpreadReflect {
			outsideFG = padZeroFG
		}
	}
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		mOff := (y-mask.Rect.Min.Y)*mask.Stride + maskColOff
		maskRow := mask.Pix[mOff : mOff+width]
		if s.lazy {
			if !maskRowNonZero(maskRow) {
				continue
			}
			s.materializeRow(y)
		}
		py := (float64(y) + 0.5) / scale
		sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
		dstRow := s.pixels[sOff : sOff+width]
		if fastLinearSRGB {
			if tStart, dtDx, ok := sampler.linearRowParams(bounds.Min.X, width, py, scale); ok {
				paintLinearGradientRowSRGB(dstRow, maskRow, sampler, tStart, dtDx)
				continue
			}
		}
		if fastRadial {
			if err := paintRadialGradientRow(dstRow, maskRow, sampler, bounds.Min.X, py, scale, s.space, padZeroFG, padOneFG, outsideFG); err != nil {
				return err
			}
			continue
		}
		for col, alpha := range maskRow {
			if alpha == 0 {
				continue
			}
			px := (float64(bounds.Min.X+col) + 0.5) / scale
			fg, err := sampler.sampleRenderColor(Point{px, py}, s.space)
			if err != nil {
				return err
			}
			if fg.a == 0 {
				continue
			}
			rem := 1 - fg.a
			d := dstRow[col]
			r := fg.r + float64(d.r*rem)
			g := fg.g + float64(d.g*rem)
			b := fg.b + float64(d.b*rem)
			a := fg.a + float64(d.a*rem)
			if !isSRGB && !finite4(r, g, b, a) {
				return fmt.Errorf("%w: compositor arithmetic overflow", ErrLimit)
			}
			dstRow[col] = renderColor{r, g, b, a}
		}
	}
	return nil
}

// paintFilteredImagePixelMode 在pixelMode下对启用imageBrushFilter的缩小图像画刷按每个输出像素至多采样一次中心颜色并经paintCellBitMask复用
// 入参: bounds 子像素有效绘制范围, mask 可选二值掩模(nil表示轴对齐整矩形), scale 子像素缩放倍率, sampler 滤波图像采样器
// 返回: error 坐标、预算或合成错误
func (s *renderSurface) paintFilteredImagePixelMode(bounds image.Rectangle, mask *image.Alpha, scale float64, sampler *imageSampler) error {
	samples := 1 << s.rowShift
	shift := s.rowShift
	cy0 := (bounds.Min.Y - s.bounds.Min.Y) >> shift
	cy1 := ((bounds.Max.Y - 1 - s.bounds.Min.Y) >> shift) + 1
	cx0 := (bounds.Min.X - s.bounds.Min.X) >> shift
	cx1 := ((bounds.Max.X - 1 - s.bounds.Min.X) >> shift) + 1
	colCount := cx1 - cx0
	if colCount <= 0 || cy0 >= cy1 {
		return nil
	}
	var fullCellMask uint64
	if samples == 8 {
		fullCellMask = ^uint64(0)
	} else {
		fullCellMask = (uint64(1) << uint(samples*samples)) - 1
	}
	fullAxisMask := uint8((1 << uint(samples)) - 1)
	var cellMasks [32]uint64
	if sampler.filterX && sampler.filterY && sampler.tile != TileNone {
		srcConst := Point{sampler.viewbox.X * sampler.dpiScaleX, sampler.viewbox.Y * sampler.dpiScaleY}
		constReady := false
		var constFG renderColor
		var constPack uint32
		constIsU8 := false
		fullRowX := mask == nil && bounds.Min.X == s.bounds.Min.X && bounds.Max.X == s.bounds.Max.X
		for cy := cy0; cy < cy1; cy++ {
			gy0 := s.bounds.Min.Y + (cy << shift)
			var activeCols uint32
			var rowWork uint64
			if mask != nil {
				for col := range colCount {
					gx0 := s.bounds.Min.X + ((cx0 + col) << shift)
					bm := maskCellBitMask(mask, gx0, gy0, bounds, samples)
					cellMasks[col] = bm
					if bm != 0 {
						activeCols |= uint32(1) << uint(col)
						rowWork += uint64(bits.OnesCount64(bm))
					}
				}
			} else {
				sy0 := max(bounds.Min.Y, gy0) - gy0
				sy1 := min(bounds.Max.Y, gy0+samples) - gy0
				rectYMask := rectAxisMask(sy0, sy1)
				rowWork = uint64(sy1-sy0) * uint64(bounds.Dx())
				activeCols = uint32((uint64(1) << uint(colCount)) - 1)
				for col := range colCount {
					gx0 := s.bounds.Min.X + ((cx0 + col) << shift)
					sx0 := max(bounds.Min.X, gx0) - gx0
					sx1 := min(bounds.Max.X, gx0+samples) - gx0
					cellMasks[col] = axisProductBitMask(rectAxisMask(sx0, sx1), rectYMask, samples)
				}
			}
			if rowWork == 0 {
				continue
			}
			if err := sampler.imageFilterCharge(rowWork); err != nil {
				return err
			}
			if !constReady {
				if !finite2(srcConst.X, srcConst.Y) {
					return fmt.Errorf("%w: image source coordinates", ErrLimit)
				}
				var err error
				constFG, err = sampler.filteredModulatedColor(srcConst)
				if err != nil {
					return err
				}
				if s.compactU8 {
					constPack, constIsU8 = exactU8RenderColor(constFG)
				}
				constReady = true
			}
			if constFG.a == 0 {
				continue
			}
			if fullRowX && max(bounds.Min.Y, gy0) == gy0 && min(bounds.Max.Y, gy0+samples) == gy0+samples && constFG.a == 1 && (s.space == renderSRGB || !math.Signbit(constFG.r) && !math.Signbit(constFG.g) && !math.Signbit(constFG.b)) {
				fillRenderColor(s.coarse[cy*s.coarseW:(cy+1)*s.coarseW], constFG)
				s.subMask[cy] = 0
				s.dirtyRows |= uint32(1) << uint(cy)
				continue
			}
			remCols := activeCols
			for remCols != 0 {
				col := bits.TrailingZeros32(remCols)
				remCols &= remCols - 1
				if err := s.paintCellBitMask(cx0+col, cy, cellMasks[col], constFG, constIsU8, constPack); err != nil {
					return err
				}
			}
		}
		return nil
	}
	if sampler.axisAligned {
		for cy := cy0; cy < cy1; cy++ {
			gy0 := s.bounds.Min.Y + (cy << shift)
			var activeCols uint32
			var rowWork uint64
			var rectYMask uint8
			if mask != nil {
				rectYMask = fullAxisMask
				for col := range colCount {
					gx0 := s.bounds.Min.X + ((cx0 + col) << shift)
					bm := maskCellBitMask(mask, gx0, gy0, bounds, samples)
					cellMasks[col] = bm
					if bm != 0 {
						activeCols |= uint32(1) << uint(col)
						rowWork += uint64(bits.OnesCount64(bm))
					}
				}
			} else {
				sy0 := max(bounds.Min.Y, gy0) - gy0
				sy1 := min(bounds.Max.Y, gy0+samples) - gy0
				rectYMask = rectAxisMask(sy0, sy1)
				rowWork = uint64(sy1-sy0) * uint64(bounds.Dx())
				activeCols = uint32((uint64(1) << uint(colCount)) - 1)
				for col := range colCount {
					gx0 := s.bounds.Min.X + ((cx0 + col) << shift)
					sx0 := max(bounds.Min.X, gx0) - gx0
					sx1 := min(bounds.Max.X, gx0+samples) - gx0
					cellMasks[col] = axisProductBitMask(rectAxisMask(sx0, sx1), rectYMask, samples)
				}
			}
			if rowWork == 0 {
				continue
			}
			if err := sampler.imageFilterCharge(rowWork); err != nil {
				return err
			}
			outY := s.coarseMinY + cy
			yMask, err := sampler.axisVisMaskFiltered(outY, samples, scale, sampler.inverse.D, sampler.inverse.F, sampler.viewport.Y, sampler.viewport.Height, sampler.viewbox.Y, sampler.viewbox.Height, sampler.dpiScaleY, sampler.dyF, sampler.filterY, sampler.flipY)
			if err != nil {
				return err
			}
			effY := yMask & rectYMask
			if effY == 0 {
				continue
			}
			rowCYReady := false
			var srcCY float64
			rowColorReady := false
			var rowColor renderColor
			var rowPack uint32
			rowIsU8 := false
			remCols := activeCols
			for remCols != 0 {
				col := bits.TrailingZeros32(remCols)
				remCols &= remCols - 1
				outX := s.coarseMinX + cx0 + col
				xm, err := sampler.axisVisMaskFiltered(outX, samples, scale, sampler.inverse.A, sampler.inverse.E, sampler.viewport.X, sampler.viewport.Width, sampler.viewbox.X, sampler.viewbox.Width, sampler.dpiScaleX, sampler.dxF, sampler.filterX, sampler.flipX)
				if err != nil {
					return err
				}
				if xm == 0 {
					continue
				}
				bm := cellMasks[col] & axisProductBitMask(xm, effY, samples)
				if bm == 0 {
					continue
				}
				if !rowCYReady {
					if sampler.filterY {
						srcCY = sampler.viewbox.Y * sampler.dpiScaleY
					} else {
						cyCenter := float64(outY) + 0.5
						vCenter, _, err := imageTileCoordinate(sampler.inverse.D*cyCenter+sampler.inverse.F, sampler.viewport.Y, sampler.viewport.Height, false, false, sampler.tile, sampler.flipY)
						if err != nil {
							return err
						}
						srcCY = (sampler.viewbox.Y + vCenter*sampler.viewbox.Height) * sampler.dpiScaleY
					}
					if !finite1(srcCY) {
						return fmt.Errorf("%w: image source coordinates", ErrLimit)
					}
					rowCYReady = true
				}
				var fg renderColor
				var fgPack uint32
				fgIsU8 := false
				if sampler.filterX {
					if !rowColorReady {
						srcCX := sampler.viewbox.X * sampler.dpiScaleX
						if !finite1(srcCX) {
							return fmt.Errorf("%w: image source coordinates", ErrLimit)
						}
						rowColor, err = sampler.filteredModulatedColor(Point{srcCX, srcCY})
						if err != nil {
							return err
						}
						if s.compactU8 {
							rowPack, rowIsU8 = exactU8RenderColor(rowColor)
						}
						rowColorReady = true
					}
					fg, fgPack, fgIsU8 = rowColor, rowPack, rowIsU8
				} else {
					cxCenter := float64(outX) + 0.5
					uCenter, _, err := imageTileCoordinate(sampler.inverse.A*cxCenter+sampler.inverse.E, sampler.viewport.X, sampler.viewport.Width, false, false, sampler.tile, sampler.flipX)
					if err != nil {
						return err
					}
					srcCX := (sampler.viewbox.X + uCenter*sampler.viewbox.Width) * sampler.dpiScaleX
					if !finite1(srcCX) {
						return fmt.Errorf("%w: image source coordinates", ErrLimit)
					}
					fg, err = sampler.filteredModulatedColor(Point{srcCX, srcCY})
					if err != nil {
						return err
					}
					if s.compactU8 && bm != fullCellMask {
						fgPack, fgIsU8 = exactU8RenderColor(fg)
					}
				}
				if fg.a == 0 {
					continue
				}
				if err := s.paintCellBitMask(cx0+col, cy, bm, fg, fgIsU8, fgPack); err != nil {
					return err
				}
			}
		}
		return nil
	}
	for cy := cy0; cy < cy1; cy++ {
		gy0 := s.bounds.Min.Y + (cy << shift)
		var activeCols uint32
		var rowWork uint64
		if mask != nil {
			for col := range colCount {
				gx0 := s.bounds.Min.X + ((cx0 + col) << shift)
				bm := maskCellBitMask(mask, gx0, gy0, bounds, samples)
				cellMasks[col] = bm
				if bm != 0 {
					activeCols |= uint32(1) << uint(col)
					rowWork += uint64(bits.OnesCount64(bm))
				}
			}
		} else {
			sy0 := max(bounds.Min.Y, gy0) - gy0
			sy1 := min(bounds.Max.Y, gy0+samples) - gy0
			rectYMask := rectAxisMask(sy0, sy1)
			rowWork = uint64(sy1-sy0) * uint64(bounds.Dx())
			activeCols = uint32((uint64(1) << uint(colCount)) - 1)
			for col := range colCount {
				gx0 := s.bounds.Min.X + ((cx0 + col) << shift)
				sx0 := max(bounds.Min.X, gx0) - gx0
				sx1 := min(bounds.Max.X, gx0+samples) - gx0
				cellMasks[col] = axisProductBitMask(rectAxisMask(sx0, sx1), rectYMask, samples)
			}
		}
		if rowWork == 0 {
			continue
		}
		if err := sampler.imageFilterCharge(rowWork); err != nil {
			return err
		}
		outY := s.coarseMinY + cy
		remCols := activeCols
		for remCols != 0 {
			col := bits.TrailingZeros32(remCols)
			remCols &= remCols - 1
			fg, bm, err := sampler.sampleFilteredOutputPixelRotated(s.coarseMinX+cx0+col, outY, samples, scale, cellMasks[col])
			if err != nil {
				return err
			}
			if bm == 0 || fg.a == 0 {
				continue
			}
			var fgPack uint32
			fgIsU8 := false
			if s.compactU8 && bm != fullCellMask {
				fgPack, fgIsU8 = exactU8RenderColor(fg)
			}
			if err := s.paintCellBitMask(cx0+col, cy, bm, fg, fgIsU8, fgPack); err != nil {
				return err
			}
		}
	}
	return nil
}

// paintBinaryImage 以二值覆盖掩模与独占缓存采样并合成图像画刷，支持多核并发零竞争运行
// 入参: mask 二值覆盖掩模, scale 子像素缩放倍率, sampler 图像画刷采样器, cache 工作Goroutine独占缓存, concurrent 是否并发阶段
// 返回: error 采样或合成错误
func (s *renderSurface) paintBinaryImage(mask *image.Alpha, scale float64, sampler *imageSampler, cache *imageSampleCache, concurrent bool) error {
	bounds := s.bounds.Intersect(mask.Bounds())
	width := bounds.Dx()
	if width <= 0 || bounds.Dy() <= 0 {
		return nil
	}
	if s.pixelMode && (sampler.filterX || sampler.filterY) {
		cache.valid = false
		return s.paintFilteredImagePixelMode(bounds, mask, scale, sampler)
	}
	if s.pixelMode && !sampler.filterX && !sampler.filterY && sampler.convert == nil {
		cache.valid = false
		samples := 1 << s.rowShift
		shift := s.rowShift
		cy0 := (bounds.Min.Y - s.bounds.Min.Y) >> shift
		cy1 := ((bounds.Max.Y - 1 - s.bounds.Min.Y) >> shift) + 1
		cx0 := (bounds.Min.X - s.bounds.Min.X) >> shift
		cx1 := ((bounds.Max.X - 1 - s.bounds.Min.X) >> shift) + 1
		colCount := cx1 - cx0
		var cellMasks [32]uint64
		var rowColors [32]renderColor
		var xMasks [32]uint8
		var fullCellMask uint64
		if samples == 8 {
			fullCellMask = ^uint64(0)
		} else {
			fullCellMask = (uint64(1) << uint(samples*samples)) - 1
		}
		for cy := cy0; cy < cy1; cy++ {
			gy0 := s.bounds.Min.Y + (cy << shift)
			var activeCols uint32
			for col := range colCount {
				gx0 := s.bounds.Min.X + ((cx0 + col) << shift)
				bm := maskCellBitMask(mask, gx0, gy0, bounds, samples)
				cellMasks[col] = bm
				if bm != 0 {
					activeCols |= uint32(1) << uint(col)
				}
			}
			if activeCols == 0 {
				continue
			}
			if sampler.axisAligned {
				yMask, anyVis, err := sampler.sampleCenterRowAxisAligned(s.coarseMinY+cy, s.coarseMinX+cx0, s.coarseMinX+cx1, samples, scale, activeCols, rowColors[:colCount], xMasks[:colCount], &cache.jxr)
				if err != nil {
					return err
				}
				if !anyVis || yMask == 0 {
					continue
				}
				remCols := activeCols
				for remCols != 0 {
					col := bits.TrailingZeros32(remCols)
					remCols &= remCols - 1
					xm := xMasks[col]
					if xm == 0 {
						continue
					}
					fg := rowColors[col]
					if fg.a == 0 {
						continue
					}
					bm := cellMasks[col] & axisProductBitMask(xm, yMask, samples)
					if bm == 0 {
						continue
					}
					var fgPack uint32
					fgIsU8 := false
					if s.compactU8 && bm != fullCellMask {
						fgPack, fgIsU8 = exactU8RenderColor(fg)
					}
					if err := s.paintCellBitMask(cx0+col, cy, bm, fg, fgIsU8, fgPack); err != nil {
						return err
					}
				}
				continue
			}
			remCols := activeCols
			for remCols != 0 {
				col := bits.TrailingZeros32(remCols)
				remCols &= remCols - 1
				fg, visMask, allVis, anyVis, err := sampler.sampleOutputPixelRotated(s.coarseMinX+cx0+col, s.coarseMinY+cy, samples, scale, &cache.jxr)
				if err != nil {
					return err
				}
				if !anyVis || fg.a == 0 {
					continue
				}
				bm := cellMasks[col]
				if !allVis {
					bm &= visMask
				}
				if bm == 0 {
					continue
				}
				var fgPack uint32
				fgIsU8 := false
				if s.compactU8 && bm != fullCellMask {
					fgPack, fgIsU8 = exactU8RenderColor(fg)
				}
				if err := s.paintCellBitMask(cx0+col, cy, bm, fg, fgIsU8, fgPack); err != nil {
					return err
				}
			}
		}
		return nil
	}
	if s.pixelMode {
		s.leavePixelMode()
	}
	cache.valid = false
	surfStride := s.bounds.Dx()
	surfColOff := bounds.Min.X - s.bounds.Min.X
	maskColOff := bounds.Min.X - mask.Rect.Min.X
	isSRGB := s.space == renderSRGB
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		mOff := (y-mask.Rect.Min.Y)*mask.Stride + maskColOff
		maskRow := mask.Pix[mOff : mOff+width]
		if s.lazy {
			if !maskRowNonZero(maskRow) {
				continue
			}
			s.materializeRow(y)
		}
		py := (float64(y) + 0.5) / scale
		cy := math.Floor(py) + 0.5
		sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
		dstRow := s.pixels[sOff : sOff+width]
		for col, alpha := range maskRow {
			if alpha == 0 {
				continue
			}
			px := (float64(bounds.Min.X+col) + 0.5) / scale
			fg, err := sampler.sampleAtCached(Point{px, py}, Point{math.Floor(px) + 0.5, cy}, cache, concurrent)
			if err != nil {
				return err
			}
			if fg.a == 0 {
				continue
			}
			rem := 1 - fg.a
			d := dstRow[col]
			r := fg.r + float64(d.r*rem)
			g := fg.g + float64(d.g*rem)
			b := fg.b + float64(d.b*rem)
			a := fg.a + float64(d.a*rem)
			if !isSRGB && !finite4(r, g, b, a) {
				return fmt.Errorf("%w: compositor arithmetic overflow", ErrLimit)
			}
			dstRow[col] = renderColor{r, g, b, a}
		}
	}
	return nil
}

// paintBinarySample 以二值覆盖掩模无锁采样通用画刷并合成
// 入参: mask 二值覆盖掩模, scale 子像素缩放倍率, sample 颜色采样器
// 返回: error 采样或合成错误
func (s *renderSurface) paintBinarySample(mask *image.Alpha, scale float64, sample sceneSample) error {
	bounds := s.bounds.Intersect(mask.Bounds())
	width := bounds.Dx()
	if width <= 0 || bounds.Dy() <= 0 {
		return nil
	}
	if s.pixelMode {
		s.leavePixelMode()
	}
	surfStride := s.bounds.Dx()
	surfColOff := bounds.Min.X - s.bounds.Min.X
	maskColOff := bounds.Min.X - mask.Rect.Min.X
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		mOff := (y-mask.Rect.Min.Y)*mask.Stride + maskColOff
		maskRow := mask.Pix[mOff : mOff+width]
		if s.lazy {
			if !maskRowNonZero(maskRow) {
				continue
			}
			s.materializeRow(y)
		}
		py := (float64(y) + 0.5) / scale
		cy := math.Floor(py) + 0.5
		sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
		dstRow := s.pixels[sOff : sOff+width]
		for col, alpha := range maskRow {
			if alpha == 0 {
				continue
			}
			px := (float64(bounds.Min.X+col) + 0.5) / scale
			fg, err := sample(Point{px, py}, Point{math.Floor(px) + 0.5, cy})
			if err != nil {
				return err
			}
			if err := fg.validate(); err != nil {
				return err
			}
			if fg.a == 0 {
				continue
			}
			pixel, err := renderSourceOver(fg, dstRow[col])
			if err != nil {
				return err
			}
			dstRow[col] = pixel
		}
	}
	return nil
}

// paintBinarySampleCached 以二值覆盖掩模和工作Goroutine独占缓存无锁采样通用画刷并合成
// 入参: mask 二值覆盖掩模, scale 子像素缩放倍率, sample 带缓存的颜色采样器, cache 工作Goroutine独占缓存
// 返回: error 采样或合成错误
func (s *renderSurface) paintBinarySampleCached(mask *image.Alpha, scale float64, sample sceneSampleCached, cache *imageSampleCache) error {
	bounds := s.bounds.Intersect(mask.Bounds())
	width := bounds.Dx()
	if width <= 0 || bounds.Dy() <= 0 {
		return nil
	}
	if s.pixelMode {
		s.leavePixelMode()
	}
	surfStride := s.bounds.Dx()
	surfColOff := bounds.Min.X - s.bounds.Min.X
	maskColOff := bounds.Min.X - mask.Rect.Min.X
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		mOff := (y-mask.Rect.Min.Y)*mask.Stride + maskColOff
		maskRow := mask.Pix[mOff : mOff+width]
		if s.lazy {
			if !maskRowNonZero(maskRow) {
				continue
			}
			s.materializeRow(y)
		}
		py := (float64(y) + 0.5) / scale
		cy := math.Floor(py) + 0.5
		sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
		dstRow := s.pixels[sOff : sOff+width]
		for col, alpha := range maskRow {
			if alpha == 0 {
				continue
			}
			px := (float64(bounds.Min.X+col) + 0.5) / scale
			fg, err := sample(Point{px, py}, Point{math.Floor(px) + 0.5, cy}, cache)
			if err != nil {
				return err
			}
			if err := fg.validate(); err != nil {
				return err
			}
			if fg.a == 0 {
				continue
			}
			pixel, err := renderSourceOver(fg, dstRow[col])
			if err != nil {
				return err
			}
			dstRow[col] = pixel
		}
	}
	return nil
}

// fillRectSolid 对轴对齐子像素矩形无掩模直接填充或源叠合成已校验纯色画刷
// 入参: rect 子像素填充范围, fg 已校验的预乘纯色
// 返回: error 扩展空间溢出错误
func (s *renderSurface) fillRectSolid(rect image.Rectangle, fg renderColor) error {
	if fg.a == 0 {
		return nil
	}
	bounds := s.bounds.Intersect(rect)
	width := bounds.Dx()
	if width <= 0 || bounds.Dy() <= 0 {
		return nil
	}
	if s.lazy && bounds == s.bounds {
		if fg.a == 1 && (s.space == renderSRGB || !math.Signbit(fg.r) && !math.Signbit(fg.g) && !math.Signbit(fg.b)) {
			s.uniform = fg
			s.dirtyRows = 0
			if s.pixelMode && s.space == renderSRGB {
				_, s.compactU8 = exactU8RenderColor(fg)
			}
			return nil
		}
		if s.dirtyRows == 0 {
			rem := 1 - fg.a
			d := s.uniform
			r := fg.r + float64(d.r*rem)
			g := fg.g + float64(d.g*rem)
			b := fg.b + float64(d.b*rem)
			a := fg.a + float64(d.a*rem)
			if s.space != renderSRGB && !finite4(r, g, b, a) {
				return fmt.Errorf("%w: compositor arithmetic overflow", ErrLimit)
			}
			s.uniform = renderColor{r, g, b, a}
			if s.pixelMode && s.space == renderSRGB {
				_, s.compactU8 = exactU8RenderColor(s.uniform)
			}
			return nil
		}
	}
	if s.pixelMode {
		samples := 1 << s.rowShift
		shift := s.rowShift
		var fgPack uint32
		fgIsU8 := false
		if s.compactU8 {
			fgPack, fgIsU8 = exactU8RenderColor(fg)
		}
		cy0 := (bounds.Min.Y - s.bounds.Min.Y) >> shift
		cy1 := ((bounds.Max.Y - 1 - s.bounds.Min.Y) >> shift) + 1
		cx0 := (bounds.Min.X - s.bounds.Min.X) >> shift
		cx1 := ((bounds.Max.X - 1 - s.bounds.Min.X) >> shift) + 1
		fullRowX := bounds.Min.X == s.bounds.Min.X && bounds.Max.X == s.bounds.Max.X
		opaqueOverwrite := fg.a == 1 && (s.space == renderSRGB || !math.Signbit(fg.r) && !math.Signbit(fg.g) && !math.Signbit(fg.b))
		for cy := cy0; cy < cy1; cy++ {
			gy0 := s.bounds.Min.Y + (cy << shift)
			sy0 := max(bounds.Min.Y, gy0) - gy0
			sy1 := min(bounds.Max.Y, gy0+samples) - gy0
			if sy0 == 0 && sy1 == samples && fullRowX && opaqueOverwrite {
				fillRenderColor(s.coarse[cy*s.coarseW:(cy+1)*s.coarseW], fg)
				s.subMask[cy] = 0
				s.dirtyRows |= uint32(1) << uint(cy)
				continue
			}
			yMask := rectAxisMask(sy0, sy1)
			for cx := cx0; cx < cx1; cx++ {
				gx0 := s.bounds.Min.X + (cx << shift)
				sx0 := max(bounds.Min.X, gx0) - gx0
				sx1 := min(bounds.Max.X, gx0+samples) - gx0
				bm := axisProductBitMask(rectAxisMask(sx0, sx1), yMask, samples)
				if err := s.paintCellBitMask(cx, cy, bm, fg, fgIsU8, fgPack); err != nil {
					return err
				}
			}
		}
		return nil
	}
	surfStride := s.bounds.Dx()
	if s.lazy && fg.a == 1 && s.space == renderSRGB && bounds.Min.X == s.bounds.Min.X && bounds.Max.X == s.bounds.Max.X {
		blockH := 1 << s.rowShift
		relY0 := bounds.Min.Y - s.bounds.Min.Y
		relY1 := bounds.Max.Y - s.bounds.Min.Y
		if relY0&(blockH-1) != 0 {
			s.materializeRow(bounds.Min.Y)
		}
		if relY1 < s.bounds.Dy() && relY1&(blockH-1) != 0 {
			s.materializeRow(bounds.Max.Y - 1)
		}
		b0 := uint(relY0) >> s.rowShift
		b1 := uint(relY1-1) >> s.rowShift
		s.dirtyRows |= uint32((uint64(1)<<(b1-b0+1) - 1) << b0)
		fillRenderColor(s.pixels[relY0*surfStride:relY1*surfStride], fg)
		return nil
	}
	if s.lazy {
		s.materializeRows(bounds.Min.Y, bounds.Max.Y)
	}
	surfColOff := bounds.Min.X - s.bounds.Min.X
	rem := 1 - fg.a
	if s.space == renderSRGB {
		if fg.a == 1 {
			for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
				sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
				fillRenderColor(s.pixels[sOff:sOff+width], fg)
			}
			return nil
		}
		for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
			sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
			blendSolidRowSRGB(s.pixels[sOff:sOff+width], fg, rem)
		}
		return nil
	}
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
		if !blendSolidRowScRGB(s.pixels[sOff:sOff+width], fg, rem) {
			return fmt.Errorf("%w: compositor arithmetic overflow", ErrLimit)
		}
	}
	return nil
}

// fillRectGradient 对轴对齐子像素矩形无掩模采样并合成渐变画刷
// 入参: rect 子像素填充范围, scale 子像素缩放倍率, sampler 只读渐变采样器
// 返回: error 采样或合成错误
func (s *renderSurface) fillRectGradient(rect image.Rectangle, scale float64, sampler *gradientSampler) error {
	bounds := s.bounds.Intersect(rect)
	width := bounds.Dx()
	if width <= 0 || bounds.Dy() <= 0 {
		return nil
	}
	if sampler.constant {
		fg, err := sampler.sampleRenderColor(Point{}, s.space)
		if err != nil {
			return err
		}
		return s.fillRectSolid(rect, fg)
	}
	if s.pixelMode {
		var handled bool
		var err error
		if sampler.kind == BrushLinearGradient {
			handled, err = s.paintLinearGradientPixelMode(bounds, nil, scale, sampler)
		} else {
			handled, err = s.paintRadialGradientPixelMode(bounds, nil, scale, sampler)
		}
		if handled || err != nil {
			return err
		}
		s.leavePixelMode()
	}
	if s.lazy {
		s.materializeRows(bounds.Min.Y, bounds.Max.Y)
	}
	surfStride := s.bounds.Dx()
	surfColOff := bounds.Min.X - s.bounds.Min.X
	isSRGB := s.space == renderSRGB
	fastLinearSRGB := isSRGB && sampler.space == ColorSRGB && sampler.kind == BrushLinearGradient && sampler.linFast && sampler.linStepOK
	fastRadial := sampler.kind == BrushRadialGradient && sampler.radFast && sampler.radStepOK
	var padZeroFG, padOneFG, outsideFG renderColor
	if fastRadial {
		stops := sampler.stops
		var err error
		padZeroFG, err = imageRGBToRenderColor(stops[0].values[0], stops[0].values[1], stops[0].values[2], stops[0].values[3]*sampler.opacity, sampler.space, s.space, 0)
		if err != nil {
			return err
		}
		lastStop := stops[len(stops)-1]
		padOneFG, err = imageRGBToRenderColor(lastStop.values[0], lastStop.values[1], lastStop.values[2], lastStop.values[3]*sampler.opacity, sampler.space, s.space, 0)
		if err != nil {
			return err
		}
		outsideFG = padOneFG
		if sampler.spread == SpreadReflect {
			outsideFG = padZeroFG
		}
	}
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		py := (float64(y) + 0.5) / scale
		sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
		dstRow := s.pixels[sOff : sOff+width]
		if fastLinearSRGB {
			if tStart, dtDx, ok := sampler.linearRowParams(bounds.Min.X, width, py, scale); ok {
				paintLinearGradientRowSRGB(dstRow, nil, sampler, tStart, dtDx)
				continue
			}
		}
		if fastRadial {
			if err := paintRadialGradientRow(dstRow, nil, sampler, bounds.Min.X, py, scale, s.space, padZeroFG, padOneFG, outsideFG); err != nil {
				return err
			}
			continue
		}
		for col := range width {
			px := (float64(bounds.Min.X+col) + 0.5) / scale
			fg, err := sampler.sampleRenderColor(Point{px, py}, s.space)
			if err != nil {
				return err
			}
			if fg.a == 0 {
				continue
			}
			rem := 1 - fg.a
			d := dstRow[col]
			r := fg.r + float64(d.r*rem)
			g := fg.g + float64(d.g*rem)
			b := fg.b + float64(d.b*rem)
			a := fg.a + float64(d.a*rem)
			if !isSRGB && !finite4(r, g, b, a) {
				return fmt.Errorf("%w: compositor arithmetic overflow", ErrLimit)
			}
			dstRow[col] = renderColor{r, g, b, a}
		}
	}
	return nil
}

// fillRectImage 对轴对齐子像素矩形无掩模采样并合成图像画刷
// 入参: rect 子像素填充范围, scale 子像素缩放倍率, sampler 图像画刷采样器, cache 工作Goroutine独占缓存, concurrent 是否并发阶段
// 返回: error 采样或合成错误
func (s *renderSurface) fillRectImage(rect image.Rectangle, scale float64, sampler *imageSampler, cache *imageSampleCache, concurrent bool) error {
	bounds := s.bounds.Intersect(rect)
	width := bounds.Dx()
	if width <= 0 || bounds.Dy() <= 0 {
		return nil
	}
	if s.pixelMode && (sampler.filterX || sampler.filterY) {
		cache.valid = false
		return s.paintFilteredImagePixelMode(bounds, nil, scale, sampler)
	}
	if s.pixelMode && !sampler.filterX && !sampler.filterY && sampler.convert == nil {
		cache.valid = false
		samples := 1 << s.rowShift
		shift := s.rowShift
		cy0 := (bounds.Min.Y - s.bounds.Min.Y) >> shift
		cy1 := ((bounds.Max.Y - 1 - s.bounds.Min.Y) >> shift) + 1
		cx0 := (bounds.Min.X - s.bounds.Min.X) >> shift
		cx1 := ((bounds.Max.X - 1 - s.bounds.Min.X) >> shift) + 1
		colCount := cx1 - cx0
		var fullCellMask uint64
		if samples == 8 {
			fullCellMask = ^uint64(0)
		} else {
			fullCellMask = (uint64(1) << uint(samples*samples)) - 1
		}
		if sampler.axisAligned {
			var rowColors [32]renderColor
			var xMasks [32]uint8
			activeCols := uint32((uint64(1) << uint(colCount)) - 1)
			fullAxisMask := uint8((1 << uint(samples)) - 1)
			fullRowX := bounds.Min.X == s.bounds.Min.X+(cx0<<shift) && bounds.Max.X == s.bounds.Min.X+(cx1<<shift)
			for cy := cy0; cy < cy1; cy++ {
				gy0 := s.bounds.Min.Y + (cy << shift)
				sy0 := max(bounds.Min.Y, gy0) - gy0
				sy1 := min(bounds.Max.Y, gy0+samples) - gy0
				rectYMask := rectAxisMask(sy0, sy1)
				yMask, anyVis, err := sampler.sampleCenterRowAxisAligned(s.coarseMinY+cy, s.coarseMinX+cx0, s.coarseMinX+cx1, samples, scale, activeCols, rowColors[:colCount], xMasks[:colCount], &cache.jxr)
				if err != nil {
					return err
				}
				if !anyVis {
					continue
				}
				effY := yMask & rectYMask
				if effY == 0 {
					continue
				}
				if effY == fullAxisMask && fullRowX {
					for col := range colCount {
						xm := xMasks[col]
						if xm == 0 {
							continue
						}
						fg := rowColors[col]
						if fg.a == 0 {
							continue
						}
						cx := cx0 + col
						if xm == fullAxisMask && fg.a == 1 && (s.space == renderSRGB || !math.Signbit(fg.r) && !math.Signbit(fg.g) && !math.Signbit(fg.b)) {
							s.ensureCoarseRow(cy)
							s.coarse[cy*s.coarseW+cx] = fg
							s.subMask[cy] &^= uint32(1) << uint(cx)
							continue
						}
						bm := axisProductBitMask(xm, effY, samples)
						var fgPack uint32
						fgIsU8 := false
						if s.compactU8 && bm != fullCellMask {
							fgPack, fgIsU8 = exactU8RenderColor(fg)
						}
						if err := s.paintCellBitMask(cx, cy, bm, fg, fgIsU8, fgPack); err != nil {
							return err
						}
					}
					continue
				}
				for col := range colCount {
					xm := xMasks[col]
					if xm == 0 {
						continue
					}
					fg := rowColors[col]
					if fg.a == 0 {
						continue
					}
					cx := cx0 + col
					gx0 := s.bounds.Min.X + (cx << shift)
					sx0 := max(bounds.Min.X, gx0) - gx0
					sx1 := min(bounds.Max.X, gx0+samples) - gx0
					effX := xm & rectAxisMask(sx0, sx1)
					if effX == 0 {
						continue
					}
					bm := axisProductBitMask(effX, effY, samples)
					var fgPack uint32
					fgIsU8 := false
					if s.compactU8 && bm != fullCellMask {
						fgPack, fgIsU8 = exactU8RenderColor(fg)
					}
					if err := s.paintCellBitMask(cx, cy, bm, fg, fgIsU8, fgPack); err != nil {
						return err
					}
				}
			}
			return nil
		}
		for cy := cy0; cy < cy1; cy++ {
			gy0 := s.bounds.Min.Y + (cy << shift)
			sy0 := max(bounds.Min.Y, gy0) - gy0
			sy1 := min(bounds.Max.Y, gy0+samples) - gy0
			rectYMask := rectAxisMask(sy0, sy1)
			for cx := cx0; cx < cx1; cx++ {
				fg, visMask, allVis, anyVis, err := sampler.sampleOutputPixelRotated(s.coarseMinX+cx, s.coarseMinY+cy, samples, scale, &cache.jxr)
				if err != nil {
					return err
				}
				if !anyVis || fg.a == 0 {
					continue
				}
				gx0 := s.bounds.Min.X + (cx << shift)
				sx0 := max(bounds.Min.X, gx0) - gx0
				sx1 := min(bounds.Max.X, gx0+samples) - gx0
				bm := axisProductBitMask(rectAxisMask(sx0, sx1), rectYMask, samples)
				if !allVis {
					bm &= visMask
				}
				if bm == 0 {
					continue
				}
				var fgPack uint32
				fgIsU8 := false
				if s.compactU8 && bm != fullCellMask {
					fgPack, fgIsU8 = exactU8RenderColor(fg)
				}
				if err := s.paintCellBitMask(cx, cy, bm, fg, fgIsU8, fgPack); err != nil {
					return err
				}
			}
		}
		return nil
	}
	if s.pixelMode {
		s.leavePixelMode()
	}
	if s.lazy {
		s.materializeRows(bounds.Min.Y, bounds.Max.Y)
	}
	cache.valid = false
	surfStride := s.bounds.Dx()
	surfColOff := bounds.Min.X - s.bounds.Min.X
	isSRGB := s.space == renderSRGB
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		py := (float64(y) + 0.5) / scale
		cy := math.Floor(py) + 0.5
		sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
		dstRow := s.pixels[sOff : sOff+width]
		for col := range width {
			px := (float64(bounds.Min.X+col) + 0.5) / scale
			fg, err := sampler.sampleAtCached(Point{px, py}, Point{math.Floor(px) + 0.5, cy}, cache, concurrent)
			if err != nil {
				return err
			}
			if fg.a == 0 {
				continue
			}
			rem := 1 - fg.a
			d := dstRow[col]
			r := fg.r + float64(d.r*rem)
			g := fg.g + float64(d.g*rem)
			b := fg.b + float64(d.b*rem)
			a := fg.a + float64(d.a*rem)
			if !isSRGB && !finite4(r, g, b, a) {
				return fmt.Errorf("%w: compositor arithmetic overflow", ErrLimit)
			}
			dstRow[col] = renderColor{r, g, b, a}
		}
	}
	return nil
}

// fillRectSample 对轴对齐子像素矩形无掩模无锁采样通用画刷并合成
// 入参: rect 子像素填充范围, scale 子像素缩放倍率, sample 颜色采样器
// 返回: error 采样或合成错误
func (s *renderSurface) fillRectSample(rect image.Rectangle, scale float64, sample sceneSample) error {
	bounds := s.bounds.Intersect(rect)
	width := bounds.Dx()
	if width <= 0 || bounds.Dy() <= 0 {
		return nil
	}
	if s.pixelMode {
		s.leavePixelMode()
	}
	if s.lazy {
		s.materializeRows(bounds.Min.Y, bounds.Max.Y)
	}
	surfStride := s.bounds.Dx()
	surfColOff := bounds.Min.X - s.bounds.Min.X
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		py := (float64(y) + 0.5) / scale
		cy := math.Floor(py) + 0.5
		sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
		dstRow := s.pixels[sOff : sOff+width]
		for col := range width {
			px := (float64(bounds.Min.X+col) + 0.5) / scale
			fg, err := sample(Point{px, py}, Point{math.Floor(px) + 0.5, cy})
			if err != nil {
				return err
			}
			if err := fg.validate(); err != nil {
				return err
			}
			if fg.a == 0 {
				continue
			}
			pixel, err := renderSourceOver(fg, dstRow[col])
			if err != nil {
				return err
			}
			dstRow[col] = pixel
		}
	}
	return nil
}

// fillRectSampleCached 对轴对齐子像素矩形无掩模并使用独占缓存无锁采样通用画刷并合成
// 入参: rect 子像素填充范围, scale 子像素缩放倍率, sample 带缓存的颜色采样器, cache 工作Goroutine独占缓存
// 返回: error 采样或合成错误
func (s *renderSurface) fillRectSampleCached(rect image.Rectangle, scale float64, sample sceneSampleCached, cache *imageSampleCache) error {
	bounds := s.bounds.Intersect(rect)
	width := bounds.Dx()
	if width <= 0 || bounds.Dy() <= 0 {
		return nil
	}
	if s.pixelMode {
		s.leavePixelMode()
	}
	if s.lazy {
		s.materializeRows(bounds.Min.Y, bounds.Max.Y)
	}
	surfStride := s.bounds.Dx()
	surfColOff := bounds.Min.X - s.bounds.Min.X
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		py := (float64(y) + 0.5) / scale
		cy := math.Floor(py) + 0.5
		sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
		dstRow := s.pixels[sOff : sOff+width]
		for col := range width {
			px := (float64(bounds.Min.X+col) + 0.5) / scale
			fg, err := sample(Point{px, py}, Point{math.Floor(px) + 0.5, cy}, cache)
			if err != nil {
				return err
			}
			if err := fg.validate(); err != nil {
				return err
			}
			if fg.a == 0 {
				continue
			}
			pixel, err := renderSourceOver(fg, dstRow[col])
			if err != nil {
				return err
			}
			dstRow[col] = pixel
		}
	}
	return nil
}

// fillRectVisualTile 对轴对齐子像素矩形直接合成无锁预光栅化单瓦片视觉画刷，轴对齐逆变换按列预计算瓦片横坐标
// 入参: rect 子像素填充范围, scale 子像素缩放倍率, sampler 预光栅化单瓦片视觉采样器
// 返回: error 坐标、取消或合成溢出错误
func (s *renderSurface) fillRectVisualTile(rect image.Rectangle, scale float64, sampler *visualTileSampler) error {
	bounds := s.bounds.Intersect(rect)
	width := bounds.Dx()
	if width <= 0 || bounds.Dy() <= 0 {
		return nil
	}
	if s.pixelMode {
		s.leavePixelMode()
	}
	inv := sampler.inverse
	surfStride := s.bounds.Dx()
	surfColOff := bounds.Min.X - s.bounds.Min.X
	isSRGB := s.space == renderSRGB
	if inv.B == 0 && inv.C == 0 {
		var txStack [256]int
		txMap := txStack[:]
		if width > len(txMap) {
			txMap = make([]int, width)
		}
		flipX := sampler.tile == TileFlipX || sampler.tile == TileFlipXY
		flipY := sampler.tile == TileFlipY || sampler.tile == TileFlipXY
		tileW, tileH := sampler.tileW, sampler.tileH
		tileWF, tileHF := float64(tileW), float64(tileH)
		vx, vw := sampler.viewport.X, sampler.viewport.Width
		vy, vh := sampler.viewport.Y, sampler.viewport.Height
		hasRowEmpty := len(sampler.rowEmpty) == tileH
		for col := range width {
			px := (float64(bounds.Min.X+col) + 0.5) / scale
			u := (inv.A*px + inv.E - vx) / vw
			if !finite1(u) {
				return fmt.Errorf("%w: visual tile coordinates", ErrLimit)
			}
			if math.Abs(u) >= 1<<52 {
				return fmt.Errorf("%w: visual tile phase precision", ErrLimit)
			}
			c := math.Floor(u)
			u -= c
			if flipX && int64(c)&1 != 0 {
				u = 1 - u
			}
			tx := int(math.Floor(u * tileWF))
			if tx < 0 {
				tx = 0
			} else if tx >= tileW {
				tx = tileW - 1
			}
			txMap[col] = tx
		}
		var srcStack [256]renderColor
		srcBuf := srcStack[:]
		if width > len(srcBuf) {
			srcBuf = make([]renderColor, width)
		}
		if s.lazy && isSRGB {
			b0 := uint(bounds.Min.Y-s.bounds.Min.Y) >> s.rowShift
			b1 := uint(bounds.Max.Y-1-s.bounds.Min.Y) >> s.rowShift
			surfH := s.bounds.Dy()
			d := s.uniform
			dZero := d == (renderColor{})
			var tyBuf [8]int
			for b := b0; b <= b1; b++ {
				by0 := s.bounds.Min.Y + int(b)<<s.rowShift
				by1 := s.bounds.Min.Y + min(int(b+1)<<s.rowShift, surfH)
				ry0 := max(bounds.Min.Y, by0)
				ry1 := min(bounds.Max.Y, by1)
				anyNonEmpty := false
				for y := ry0; y < ry1; y++ {
					if sampler.renderer.concurrent {
						if sampler.renderer.cancelled.Load() {
							return context.Canceled
						}
					} else if sampler.renderer.options.context != nil {
						if err := sampler.renderer.options.context.Err(); err != nil {
							return err
						}
					}
					py := (float64(y) + 0.5) / scale
					v := (inv.D*py + inv.F - vy) / vh
					if !finite1(v) {
						return fmt.Errorf("%w: visual tile coordinates", ErrLimit)
					}
					if math.Abs(v) >= 1<<52 {
						return fmt.Errorf("%w: visual tile phase precision", ErrLimit)
					}
					rowIdx := math.Floor(v)
					v -= rowIdx
					if flipY && int64(rowIdx)&1 != 0 {
						v = 1 - v
					}
					ty := int(math.Floor(v * tileHF))
					if ty < 0 {
						ty = 0
					} else if ty >= tileH {
						ty = tileH - 1
					}
					tyBuf[y-ry0] = ty
					if !hasRowEmpty || !sampler.rowEmpty[ty] {
						anyNonEmpty = true
					}
				}
				if !anyNonEmpty {
					continue
				}
				bit := uint32(1) << b
				if s.dirtyRows&bit == 0 && width == surfStride && ry0 == by0 && ry1 == by1 {
					prevTy := -1
					var prevRow []renderColor
					for y := ry0; y < ry1; y++ {
						ty := tyBuf[y-ry0]
						sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
						dstRow := s.pixels[sOff : sOff+width]
						if hasRowEmpty && sampler.rowEmpty[ty] {
							if dZero {
								clear(dstRow)
							} else {
								fillRenderColor(dstRow, d)
							}
							continue
						}
						if ty == prevTy {
							copy(dstRow, prevRow)
							continue
						}
						cellRow := sampler.cells[ty*tileW : (ty+1)*tileW]
						if dZero {
							for col := range width {
								fg := cellRow[txMap[col]]
								if fg.a == 0 {
									dstRow[col] = d
								} else {
									dstRow[col] = fg
								}
							}
						} else {
							var lastFg, lastRes renderColor
							hasLast := false
							for col := range width {
								fg := cellRow[txMap[col]]
								if fg.a == 0 {
									dstRow[col] = d
									continue
								}
								if fg.a == 1 {
									dstRow[col] = fg
									continue
								}
								if hasLast && fg == lastFg {
									dstRow[col] = lastRes
									continue
								}
								rem := 1 - fg.a
								res := renderColor{fg.r + float64(d.r*rem), fg.g + float64(d.g*rem), fg.b + float64(d.b*rem), fg.a + float64(d.a*rem)}
								lastFg = fg
								lastRes = res
								hasLast = true
								dstRow[col] = res
							}
						}
						prevTy = ty
						prevRow = dstRow
					}
					s.dirtyRows |= bit
					continue
				}
				if s.dirtyRows&bit == 0 {
					s.materializeBlock(int(b))
				}
				for y := ry0; y < ry1; y++ {
					ty := tyBuf[y-ry0]
					if hasRowEmpty && sampler.rowEmpty[ty] {
						continue
					}
					cellRow := sampler.cells[ty*tileW : (ty+1)*tileW]
					sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
					dstRow := s.pixels[sOff : sOff+width]
					for col := range width {
						srcBuf[col] = cellRow[txMap[col]]
					}
					sourceOverRowSRGB(dstRow, srcBuf[:width])
				}
			}
			return nil
		}
		for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
			if sampler.renderer.concurrent {
				if sampler.renderer.cancelled.Load() {
					return context.Canceled
				}
			} else if sampler.renderer.options.context != nil {
				if err := sampler.renderer.options.context.Err(); err != nil {
					return err
				}
			}
			py := (float64(y) + 0.5) / scale
			v := (inv.D*py + inv.F - vy) / vh
			if !finite1(v) {
				return fmt.Errorf("%w: visual tile coordinates", ErrLimit)
			}
			if math.Abs(v) >= 1<<52 {
				return fmt.Errorf("%w: visual tile phase precision", ErrLimit)
			}
			rowIdx := math.Floor(v)
			v -= rowIdx
			if flipY && int64(rowIdx)&1 != 0 {
				v = 1 - v
			}
			ty := int(math.Floor(v * tileHF))
			if ty < 0 {
				ty = 0
			} else if ty >= tileH {
				ty = tileH - 1
			}
			if hasRowEmpty && sampler.rowEmpty[ty] {
				continue
			}
			if s.lazy {
				s.materializeRow(y)
			}
			cellRow := sampler.cells[ty*tileW : (ty+1)*tileW]
			sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
			dstRow := s.pixels[sOff : sOff+width]
			if isSRGB {
				for col := range width {
					srcBuf[col] = cellRow[txMap[col]]
				}
				sourceOverRowSRGB(dstRow, srcBuf[:width])
				continue
			}
			for col := range width {
				fg := cellRow[txMap[col]]
				if fg.a == 0 {
					continue
				}
				if fg.a == 1 {
					dstRow[col] = fg
					continue
				}
				rem := 1 - fg.a
				d := dstRow[col]
				r := fg.r + float64(d.r*rem)
				g := fg.g + float64(d.g*rem)
				b := fg.b + float64(d.b*rem)
				a := fg.a + float64(d.a*rem)
				if !finite4(r, g, b, a) {
					return fmt.Errorf("%w: compositor arithmetic overflow", ErrLimit)
				}
				dstRow[col] = renderColor{r, g, b, a}
			}
		}
		return nil
	}
	if s.lazy {
		s.materializeRows(bounds.Min.Y, bounds.Max.Y)
	}
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		py := (float64(y) + 0.5) / scale
		cy := math.Floor(py) + 0.5
		sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
		dstRow := s.pixels[sOff : sOff+width]
		for col := range width {
			px := (float64(bounds.Min.X+col) + 0.5) / scale
			fg, err := sampler.sampleCached(Point{px, py}, Point{math.Floor(px) + 0.5, cy}, nil)
			if err != nil {
				return err
			}
			if fg.a == 0 {
				continue
			}
			rem := 1 - fg.a
			d := dstRow[col]
			r := fg.r + float64(d.r*rem)
			g := fg.g + float64(d.g*rem)
			b := fg.b + float64(d.b*rem)
			a := fg.a + float64(d.a*rem)
			if !isSRGB && !finite4(r, g, b, a) {
				return fmt.Errorf("%w: compositor arithmetic overflow", ErrLimit)
			}
			dstRow[col] = renderColor{r, g, b, a}
		}
	}
	return nil
}

// paintBinaryVisualTile 以二值覆盖掩模直接合成无锁预光栅化单瓦片视觉画刷，消除重复颜色校验与闭包开销
// 入参: mask 二值覆盖掩模, scale 子像素缩放倍率, sampler 预光栅化单瓦片视觉采样器
// 返回: error 坐标、取消或合成溢出错误
func (s *renderSurface) paintBinaryVisualTile(mask *image.Alpha, scale float64, sampler *visualTileSampler) error {
	bounds := s.bounds.Intersect(mask.Bounds())
	width := bounds.Dx()
	if width <= 0 || bounds.Dy() <= 0 {
		return nil
	}
	if s.pixelMode {
		s.leavePixelMode()
	}
	inv := sampler.inverse
	surfStride := s.bounds.Dx()
	surfColOff := bounds.Min.X - s.bounds.Min.X
	maskColOff := bounds.Min.X - mask.Rect.Min.X
	isSRGB := s.space == renderSRGB
	if inv.B == 0 && inv.C == 0 {
		var txStack [256]int
		txMap := txStack[:]
		if width > len(txMap) {
			txMap = make([]int, width)
		}
		flipX := sampler.tile == TileFlipX || sampler.tile == TileFlipXY
		flipY := sampler.tile == TileFlipY || sampler.tile == TileFlipXY
		tileW, tileH := sampler.tileW, sampler.tileH
		tileWF, tileHF := float64(tileW), float64(tileH)
		vx, vw := sampler.viewport.X, sampler.viewport.Width
		vy, vh := sampler.viewport.Y, sampler.viewport.Height
		hasRowEmpty := len(sampler.rowEmpty) == tileH
		for col := range width {
			px := (float64(bounds.Min.X+col) + 0.5) / scale
			u := (inv.A*px + inv.E - vx) / vw
			if !finite1(u) {
				return fmt.Errorf("%w: visual tile coordinates", ErrLimit)
			}
			if math.Abs(u) >= 1<<52 {
				return fmt.Errorf("%w: visual tile phase precision", ErrLimit)
			}
			c := math.Floor(u)
			u -= c
			if flipX && int64(c)&1 != 0 {
				u = 1 - u
			}
			tx := int(math.Floor(u * tileWF))
			if tx < 0 {
				tx = 0
			} else if tx >= tileW {
				tx = tileW - 1
			}
			txMap[col] = tx
		}
		for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
			if sampler.renderer.concurrent {
				if sampler.renderer.cancelled.Load() {
					return context.Canceled
				}
			} else if sampler.renderer.options.context != nil {
				if err := sampler.renderer.options.context.Err(); err != nil {
					return err
				}
			}
			py := (float64(y) + 0.5) / scale
			v := (inv.D*py + inv.F - vy) / vh
			if !finite1(v) {
				return fmt.Errorf("%w: visual tile coordinates", ErrLimit)
			}
			if math.Abs(v) >= 1<<52 {
				return fmt.Errorf("%w: visual tile phase precision", ErrLimit)
			}
			rowIdx := math.Floor(v)
			v -= rowIdx
			if flipY && int64(rowIdx)&1 != 0 {
				v = 1 - v
			}
			ty := int(math.Floor(v * tileHF))
			if ty < 0 {
				ty = 0
			} else if ty >= tileH {
				ty = tileH - 1
			}
			if hasRowEmpty && sampler.rowEmpty[ty] {
				continue
			}
			mOff := (y-mask.Rect.Min.Y)*mask.Stride + maskColOff
			maskRow := mask.Pix[mOff : mOff+width]
			if s.lazy {
				if !maskRowNonZero(maskRow) {
					continue
				}
				s.materializeRow(y)
			}
			cellRow := sampler.cells[ty*tileW : (ty+1)*tileW]
			sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
			dstRow := s.pixels[sOff : sOff+width]
			for col, alpha := range maskRow {
				if alpha == 0 {
					continue
				}
				fg := cellRow[txMap[col]]
				if fg.a == 0 {
					continue
				}
				if fg.a == 1 {
					dstRow[col] = fg
					continue
				}
				rem := 1 - fg.a
				d := dstRow[col]
				r := fg.r + float64(d.r*rem)
				g := fg.g + float64(d.g*rem)
				b := fg.b + float64(d.b*rem)
				a := fg.a + float64(d.a*rem)
				if !isSRGB && !finite4(r, g, b, a) {
					return fmt.Errorf("%w: compositor arithmetic overflow", ErrLimit)
				}
				dstRow[col] = renderColor{r, g, b, a}
			}
		}
		return nil
	}
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		mOff := (y-mask.Rect.Min.Y)*mask.Stride + maskColOff
		maskRow := mask.Pix[mOff : mOff+width]
		if s.lazy {
			if !maskRowNonZero(maskRow) {
				continue
			}
			s.materializeRow(y)
		}
		py := (float64(y) + 0.5) / scale
		cy := math.Floor(py) + 0.5
		sOff := (y-s.bounds.Min.Y)*surfStride + surfColOff
		dstRow := s.pixels[sOff : sOff+width]
		for col, alpha := range maskRow {
			if alpha == 0 {
				continue
			}
			px := (float64(bounds.Min.X+col) + 0.5) / scale
			fg, err := sampler.sampleCached(Point{px, py}, Point{math.Floor(px) + 0.5, cy}, nil)
			if err != nil {
				return err
			}
			if fg.a == 0 {
				continue
			}
			rem := 1 - fg.a
			d := dstRow[col]
			r := fg.r + float64(d.r*rem)
			g := fg.g + float64(d.g*rem)
			b := fg.b + float64(d.b*rem)
			a := fg.a + float64(d.a*rem)
			if !isSRGB && !finite4(r, g, b, a) {
				return fmt.Errorf("%w: compositor arithmetic overflow", ErrLimit)
			}
			dstRow[col] = renderColor{r, g, b, a}
		}
	}
	return nil
}

// profile 按定义部件解析ICC引用，在解压前检查内容类型和字节预算
// 入参: part 定义部件, uri 配置文件引用
// 返回: *iccProfile 只读配置文件, error 引用、封装或资源错误
func (c *sceneColorCache) profile(part, uri string) (result *iccProfile, err error) {
	result, _, err = c.profileUsability(part, uri, nil)
	return result, err
}

// cacheProfile 将已读ICC字节计入预算并缓存解析结果，失败也占用配置文件名额
// 入参: key 已规范化缓存键, data 已通过字节预算检查的完整ICC
// 返回: *iccProfile 只读配置文件, error 原始ICC解析错误
func (c *sceneColorCache) cacheProfile(key string, data []byte) (*iccProfile, error) {
	c.bytes -= int64(len(data))
	profile, err := parseICCProfile(data)
	if err != nil {
		if c.profileErrors == nil {
			c.profileErrors = make(map[string]error)
		}
		c.profileErrors[key] = err
		return nil, err
	}
	c.profiles[key] = profile
	return profile, nil
}

// profileUsability 共用关联ICC的引用、预算、缓存和读取路径，仅对ICC解析失败标记不可用
// 入参: part 定义部件, uri 配置文件引用, ctx 可选取消Context
// 返回: *iccProfile 只读配置文件, bool 是否为ICC内容不可用, error 引用、读取或解析错误
func (c *sceneColorCache) profileUsability(part, uri string, ctx context.Context) (result *iccProfile, unusable bool, err error) {
	if err := checkContext(ctx); err != nil {
		return nil, false, err
	}
	part, err = resolvePart(part, uri)
	if err != nil {
		return nil, false, err
	}
	return c.profileResolved(part, ctx)
}

// profileResolved 按已规范化部件名称读取并缓存ICC，供配置查询与转换查找复用
// 入参: part 已解析的规范化部件名, ctx 可选取消Context
// 返回: *iccProfile 只读配置文件, bool 是否为ICC内容不可用, error 读取或解析错误
func (c *sceneColorCache) profileResolved(part string, ctx context.Context) (result *iccProfile, unusable bool, err error) {
	c.mu.Lock()
	defer c.mu.Unlock()
	defer func() {
		if err != nil {
			err = wrapPartError(part, "", err)
		}
	}()
	key := strings.ToLower(part)
	if value := c.profiles[key]; value != nil {
		return value, false, nil
	}
	if err := c.profileErrors[key]; err != nil {
		return nil, colorProfileUnusable(err), err
	}
	if len(c.profiles)+len(c.profileErrors) >= c.maxProfiles {
		return nil, false, fmt.Errorf("%w: render color profile count", ErrLimit)
	}
	if c.shared != nil && c.pkg != nil && c.pkg.beforeRead == nil && c.pkg.open == nil && c.pkg.cache == nil {
		entry, loadErr := c.shared.loadPart(ctx, c.pkg, part, c.bytes)
		if loadErr != nil {
			return nil, false, loadErr
		}
		c.bytes -= entry.rawBytes
		if entry.profileErr != nil {
			if c.profileErrors == nil {
				c.profileErrors = make(map[string]error)
			}
			c.profileErrors[key] = entry.profileErr
			return nil, entry.unusable, entry.profileErr
		}
		c.profiles[key] = entry.profile
		return entry.profile, false, nil
	}
	size, err := c.pkg.partSize(key)
	if err != nil {
		return nil, false, err
	}
	if c.bytes < 0 || size > uint64(c.bytes) {
		return nil, false, fmt.Errorf("%w: render color profile byte budget", ErrLimit)
	}
	media, err := c.pkg.contentType(part)
	if err != nil {
		return nil, false, err
	}
	if !requiredResourceMedia(requiredProfile, media) {
		return nil, false, fmt.Errorf("%w: color profile content type %q", ErrInvalid, media)
	}
	data, err := c.pkg.readPart(part)
	if err != nil {
		return nil, false, err
	}
	if err := checkContext(ctx); err != nil {
		c.bytes -= int64(len(data))
		return nil, false, err
	}
	profile, err := c.cacheProfile(key, data)
	if err != nil {
		return nil, colorProfileUnusable(err), err
	}
	return profile, false, nil
}

// cachedProfileData 按缓存键读取或计费缓存嵌入ICC数据，在互斥锁保护下完成查询与写入
// 入参: key 规范化缓存键, data 完整ICC字节, charge 扣费回调
// 返回: *iccProfile 只读配置文件, error 预算、取消或解析错误
func (c *sceneColorCache) cachedProfileData(key string, data []byte, charge func(uint64) error) (*iccProfile, error) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if p := c.profiles[key]; p != nil {
		return p, nil
	}
	if charge != nil {
		if err := charge(uint64(len(data))); err != nil {
			return nil, err
		}
	}
	if len(c.profiles)+len(c.profileErrors) >= c.maxProfiles || int64(len(data)) > c.bytes {
		return nil, fmt.Errorf("%w: print ICC budget", ErrLimit)
	}
	return c.cacheProfile(key, data)
}

// hasCachedProfile 判断规范化缓存键对应的配置文件是否已加载，供扣费判定使用
// 入参: key 小写部件缓存键
// 返回: bool 是否已缓存
func (c *sceneColorCache) hasCachedProfile(key string) bool {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.profiles[key] != nil
}

// transform 选择并缓存指定意图的源转换，部件身份按OPC规则忽略大小写
// 入参: part 定义部件, uri 配置文件引用, intent ICC渲染意图
// 返回: *iccTransform 只读转换, error 配置文件、能力或意图错误
func (c *sceneColorCache) transform(part, uri string, intent uint32) (*iccTransform, error) {
	part, err := resolvePart(part, uri)
	if err != nil {
		return nil, err
	}
	profile, _, err := c.profileResolved(part, nil)
	if err != nil {
		return nil, err
	}
	value, err := c.profileTransform(strings.ToLower(part), profile, intent)
	if err != nil {
		return nil, wrapPartError(part, "", err)
	}
	return value, nil
}

// profileTransform 缓存各渲染意图的转换或确定性失败，避免关联和内嵌配置文件被重复解析
// 入参: key 配置文件缓存键, profile 只读配置文件, intent ICC渲染意图
// 返回: *iccTransform 只读转换, error 配置文件、能力或意图错误
func (c *sceneColorCache) profileTransform(key string, profile *iccProfile, intent uint32) (*iccTransform, error) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.sourceIntent != IntentDefault {
		intent = uint32(c.sourceIntent - 1)
	}
	if intent > 3 {
		return nil, fmt.Errorf("%w: render color intent", ErrInvalid)
	}
	values := c.transforms[key]
	if values[intent] != nil {
		return values[intent], nil
	}
	if err := c.transformErrors[key][intent]; err != nil {
		return nil, err
	}
	var value *iccTransform
	var err error
	if c.shared != nil {
		sharedKey := key
		if mapped, ok := c.sharedKeys[key]; ok {
			sharedKey = mapped
		}
		value, err = c.shared.transform(sharedKey, profile, intent)
	} else {
		value, err = prepareICCTransform(profile, intent)
	}
	if err != nil {
		if c.transformErrors == nil {
			c.transformErrors = make(map[string][4]error)
		}
		failures := c.transformErrors[key]
		failures[intent] = err
		c.transformErrors[key] = failures
		return nil, err
	}
	values[intent] = value
	c.transforms[key] = values
	return value, nil
}

// vector 将ContextColor按矢量内容的缺省相对色度意图转换为非预乘scRGB
// 入参: part 颜色定义部件, value 非预乘源颜色
// 返回: Color 线性RGB颜色, error 配置文件、通道或数值错误
func (c *sceneColorCache) vector(part string, value Color) (Color, error) {
	if value.Space != ColorContext {
		return value, nil
	}
	if !finite1(value.Alpha) || value.Alpha < 0 || value.Alpha > 1 {
		return Color{}, fmt.Errorf("%w: context color alpha", ErrInvalid)
	}
	transform, err := c.transform(part, value.ProfileURI, 1)
	if err != nil {
		return Color{}, err
	}
	input := value.Components
	var scaled [iccMaxChannels]float64
	if transform.pipeline != nil && transform.pipeline.inputPrecision != 0 {
		if len(input) != transform.profile.channels || len(input) > len(scaled) {
			return Color{}, fmt.Errorf("%w: context color channel count", ErrInvalid)
		}
		scale := 255.0
		if transform.pipeline.inputPrecision == 2 {
			scale = 65535
		}
		for i, component := range input {
			if !finite1(component) {
				return Color{}, fmt.Errorf("%w: context color value", ErrInvalid)
			}
			scaled[i] = math.Floor(colorClamp(component)*scale+0.5) / scale
		}
		input = scaled[:len(input)]
	}
	rgb, err := transform.linearRGB(input, false)
	if err != nil {
		return Color{}, err
	}
	return Color{Space: ColorScRGB, Alpha: value.Alpha, Components: []float64{rgb[0], rgb[1], rgb[2]}}, nil
}

// color 保持普通RGB颜色不变，仅对配置文件颜色调用本次绘制的转换器
// 入参: part 颜色定义部件, value 源颜色
// 返回: Color 可供合成的RGB颜色, error 颜色转换或能力错误
func (r *sceneRenderer) color(part string, value Color) (Color, error) {
	if value.Space != ColorContext {
		return value, nil
	}
	if r.options.color == nil {
		return Color{}, fmt.Errorf("%w: scene color source is unavailable", ErrUnsupported)
	}
	return r.options.color(part, value)
}

// gradientBrush 仅在存在配置文件颜色时复制停靠点，保留共享画刷和源颜色
// 入参: brush 源渐变画刷
// 返回: *Brush 转换后的独立画刷或原画刷, error 颜色转换错误
func (r *sceneRenderer) gradientBrush(brush *Brush) (*Brush, error) {
	var converted *Brush
	for i, stop := range brush.Stops {
		if stop.Color.Space != ColorContext {
			continue
		}
		if converted == nil {
			value := *brush
			value.Stops = append([]GradientStop(nil), brush.Stops...)
			converted = &value
		}
		color, err := r.color(brush.Part, stop.Color)
		if err != nil {
			return nil, fmt.Errorf("gradient stop %d: %w", i, err)
		}
		converted.Stops[i].Color = color
	}
	if converted != nil {
		return converted, nil
	}
	return brush, nil
}

// glyphPaint 定位字形并按独立填充规则合并为单次文字绘制，遵循ECMA-388不改变粗体基线原点
// 入参: glyphs 字形元素, transform 有效设备变换, aliased 是否按输出像素中心判断归属, depth 当前元素深度
// 返回: []scenePaint 字形并集及画刷, error 字体、几何或能力错误
func (r *sceneRenderer) glyphPaint(glyphs *Glyphs, transform Matrix, aliased bool, depth int) ([]scenePaint, error) {
	if glyphs.Fill == nil || glyphs.FontRenderingEmSize == 0 {
		return nil, nil
	}
	count, err := glyphRunCount(glyphs, r.glyphs)
	if err != nil {
		return nil, err
	}
	if err := r.charge(uint64(count)); err != nil {
		return nil, err
	}
	if r.options.font == nil {
		return nil, fmt.Errorf("%w: scene font source is unavailable", ErrUnsupported)
	}
	source, err := r.options.font(glyphs)
	if err != nil {
		return nil, err
	}
	if source == nil || source.metrics == nil || source.face == nil {
		return nil, fmt.Errorf("%w: missing scene font", ErrInvalid)
	}
	selection, bitmap, err := r.glyphBitmapStrike(source, glyphs, transform)
	if err != nil {
		return nil, err
	}
	if bitmap {
		return r.glyphBitmapPaint(source, glyphs, selection, transform, aliased, depth, count)
	}
	run, err := resolveGlyphRunWithStep(glyphs, source.metrics, source.glyphIndex, source.glyphYMax, r.glyphs, func() error { return r.charge(1) })
	if err != nil {
		return nil, err
	}
	r.glyphs -= count
	sample, err := r.brush(glyphs.Fill, transform, aliased, depth)
	if err != nil {
		return nil, err
	}
	meta := r.brushMeta
	paint := scenePaint{sample: sample, sampleCached: meta.sampleCached, aliased: aliased, native: r.nativeSample, solid: meta.solid, solidColor: meta.solidColor, gradient: meta.gradient, image: meta.image, visualTile: meta.visualTile}
	if run.bold && len(run.glyphs) >= 2 && resolveXPSWorkers(r.options.workers, len(run.glyphs)) > 1 {
		regions, err := r.boldGlyphRunParallel(source, run.glyphs, run.boldRadius, transform, aliased)
		if err != nil {
			return nil, err
		}
		if len(regions) == 0 {
			return nil, nil
		}
		paint.regions = regions
		return []scenePaint{paint}, nil
	}
	scale := 1.0
	if !aliased {
		scale = float64(r.options.samples)
	}
	tolBits := flatFloatBits(r.options.tolerance)
	var boldRadiusBits uint64
	if run.bold {
		boldRadiusBits = flatFloatBits(run.boldRadius)
	}
	var edgeSlab []geometryEdge
	for _, glyph := range run.glyphs {
		if err := r.charge(0); err != nil {
			return nil, err
		}
		geometry, err := source.glyphOutlineCached(glyph.gid)
		if err != nil {
			return nil, err
		}
		local := glyph.matrix
		matrix := strokePathCompose(transform, local)
		if !geometryFillMatrixFinite(matrix) {
			return nil, fmt.Errorf("%w: scene glyph transform range", ErrLimit)
		}
		var region rasterRegion
		canCache := geometry.Transform == nil && math.Abs(matrix.E) <= 1e7 && math.Abs(matrix.F) <= 1e7
		if canCache {
			tx, ty := matrix.E*scale, matrix.F*scale
			if !finite2(tx, ty) {
				return nil, fmt.Errorf("%w: scene sampling coordinates", ErrLimit)
			}
			cacheKey := glyphFlatEdgeKey{
				gid:        glyph.gid,
				styleSim:   glyphs.StyleSimulations,
				samples:    uint8(r.options.samples),
				aliased:    aliased,
				a:          flatFloatBits(matrix.A),
				b:          flatFloatBits(matrix.B),
				c:          flatFloatBits(matrix.C),
				d:          flatFloatBits(matrix.D),
				tol:        tolBits,
				boldRadius: boldRadiusBits,
			}
			cached, hit := source.flatEdgeCache.get(cacheKey)
			if !hit {
				lin := Matrix{A: matrix.A, B: matrix.B, C: matrix.C, D: matrix.D}
				workBefore := r.work
				if run.bold {
					region, err = r.bold(geometry, run.boldRadius, lin, aliased)
				} else {
					region, err = r.fill(geometry, lin, aliased)
				}
				if err != nil {
					return nil, err
				}
				var usedWork uint64
				if workBefore >= r.work {
					usedWork = workBefore - r.work
				}
				var baseEdges []geometryEdge
				if len(region.edges) > 0 {
					baseEdges = make([]geometryEdge, len(region.edges))
					copy(baseEdges, region.edges)
				}
				cached = cachedFlatGlyphEdges{edges: baseEdges, rule: region.rule, work: usedWork}
				source.flatEdgeCache.put(cacheKey, cached)
				if len(region.edges) > 0 && (tx != 0 || ty != 0) {
					for i := range region.edges {
						e := &region.edges[i]
						e.start.X += tx
						e.start.Y += ty
						e.end.X += tx
						e.end.Y += ty
						if !finite4(e.start.X, e.start.Y, e.end.X, e.end.Y) {
							return nil, fmt.Errorf("%w: scene sampling coordinates", ErrLimit)
						}
					}
				}
			} else {
				if run.bold {
					if err := r.charge(cached.work); err != nil {
						return nil, err
					}
					if len(cached.edges) > r.edges {
						return nil, fmt.Errorf("%w: bold output edge budget", ErrLimit)
					}
				} else {
					if err := r.geometryWork(geometry); err != nil {
						return nil, err
					}
					if len(cached.edges) > r.edges {
						return nil, fmt.Errorf("%w: fill edge budget exceeded", ErrLimit)
					}
				}
				r.edges -= len(cached.edges)
				nEdges := len(cached.edges)
				if nEdges > 0 {
					if cap(edgeSlab)-len(edgeSlab) < nEdges {
						edgeSlab = make([]geometryEdge, 0, max(nEdges*4, 512))
					}
					baseOff := len(edgeSlab)
					dst := edgeSlab[baseOff : baseOff+nEdges]
					edgeSlab = edgeSlab[:baseOff+nEdges]
					for i, e := range cached.edges {
						dst[i] = geometryEdge{
							start: Point{e.start.X + tx, e.start.Y + ty},
							end:   Point{e.end.X + tx, e.end.Y + ty},
						}
					}
					region = rasterRegion{edges: dst[:nEdges:nEdges], rule: cached.rule}
				} else {
					region = rasterRegion{rule: cached.rule}
				}
			}
		} else {
			if run.bold {
				region, err = r.bold(geometry, run.boldRadius, matrix, aliased)
			} else {
				region, err = r.fill(geometry, matrix, aliased)
			}
			if err != nil {
				return nil, err
			}
		}
		if len(region.edges) != 0 {
			paint.regions = append(paint.regions, region)
		}
	}
	if len(paint.regions) == 0 {
		return nil, nil
	}
	return []scenePaint{paint}, nil
}

// glyphBitmapStrike 为纯位图字体优先选择精确或EBSC代用strike，无匹配时按欧氏距离选取最近strike
// 入参: source 已加载字体, glyphs 字形元素, transform 元素到设备的有效变换
// 返回: fontBitmapSelection 选中的strike与比例, bool 是否使用位图, error 尺寸、字体、预算或取消错误
func (r *sceneRenderer) glyphBitmapStrike(source *fontSource, glyphs *Glyphs, transform Matrix) (fontBitmapSelection, bool, error) {
	if !fontIsBitmapOnly(source.face) {
		return fontBitmapSelection{}, false, nil
	}
	if r.options.bitmapDensity != nil {
		transform = strokePathCompose(*r.options.bitmapDensity, transform)
	}
	x, y := fastHypot(transform.A, transform.B), fastHypot(transform.C, transform.D)
	if glyphs.IsSideways {
		x, y = y, x
	}
	x, y = x*glyphs.FontRenderingEmSize, y*glyphs.FontRenderingEmSize
	if !finite2(x, y) || x <= 0 || y <= 0 {
		return fontBitmapSelection{}, false, fmt.Errorf("%w: bitmap glyph requires positive finite device ppem", ErrUnsupported)
	}
	if err := r.charge(uint64(source.face.tables["EBLC"].length) + uint64(source.face.tables["EBSC"].length) + 1); err != nil {
		return fontBitmapSelection{}, false, err
	}
	selection, present, err := source.selectBitmapStrikeNearest(x, y, glyphs.IsSideways, r.charge)
	if err != nil {
		return fontBitmapSelection{}, false, err
	}
	if !present {
		return fontBitmapSelection{}, false, fmt.Errorf("%w: no matching page bitmap strike", ErrUnsupported)
	}
	return selection, true, nil
}

// glyphBitmapPaint 解码位图字形并合并覆盖索引，按单次覆盖结果采样画刷
// 入参: source 字体, glyphs 字形元素, selection 所选strike, transform 设备变换, aliased 像素中心模式, depth 元素深度, count 字形数量
// 返回: []scenePaint 单次覆盖绘制或空白结果, error 定位、解码、画刷、预算或取消错误
func (r *sceneRenderer) glyphBitmapPaint(source *fontSource, glyphs *Glyphs, selection fontBitmapSelection, transform Matrix, aliased bool, depth, count int) ([]scenePaint, error) {
	capacity := min(fontBitmapMaxPixels, max(0, r.options.pixels-r.live), int(min(r.work/2, uint64(^uint(0)>>1))))
	components := min(fontBitmapMaxComponents, int(min(r.work/2, uint64(^uint(0)>>1))))
	decoder := fontBitmapDecode{font: source.bitmaps, strike: &source.bitmaps.strikes[selection.strike], path: make(map[uint16]bool), cache: make(map[uint16]fontBitmapDecoded), components: components, pixels: capacity}
	bitmapLive := 0
	committed := false
	defer func() {
		if !committed && bitmapLive != 0 {
			r.releaseLive(bitmapLive)
		}
	}()
	decode := func(gid uint16) (fontBitmapDecoded, error) {
		if err := r.charge(0); err != nil {
			return fontBitmapDecoded{}, err
		}
		allowance := int(min(r.work/2, uint64(^uint(0)>>1)))
		decoder.components = min(decoder.components, allowance)
		decoder.pixels = min(decoder.pixels, allowance, max(0, r.options.pixels-r.live))
		beforeComponents, beforePixels := decoder.components, decoder.pixels
		decoded, present, err := decoder.decode(gid)
		consumed := beforePixels - decoder.pixels
		r.live += consumed
		bitmapLive += consumed
		if charged := r.charge(uint64(beforeComponents-decoder.components) + uint64(consumed)); charged != nil {
			return fontBitmapDecoded{}, charged
		}
		if err != nil {
			return fontBitmapDecoded{}, err
		}
		if !present {
			return fontBitmapDecoded{}, fmt.Errorf("%w: selected page bitmap glyph %d is absent", ErrUnsupported, gid)
		}
		return decoded, nil
	}
	yMax := func(gid uint16) (float64, error) {
		decoded, err := decode(gid)
		if err != nil {
			return 0, err
		}
		if decoded.mask == nil || decoded.mask.Rect.Empty() || decoded.metrics.width == 0 || decoded.metrics.height == 0 {
			return 0, nil
		}
		if decoded.metrics.hasVertical {
			return 0, nil
		}
		if !decoded.metrics.hasHorizontal {
			return 0, fmt.Errorf("%w: bitmap glyph has no positioning metrics", ErrUnsupported)
		}
		return math.Round(float64(decoded.metrics.horizontal.bearingY)*selection.scaleY) * float64(source.metrics.unitsPerEm) / float64(selection.ppemY), nil
	}
	run, err := resolveGlyphRunWithStep(glyphs, source.metrics, source.glyphIndex, yMax, r.glyphs, func() error { return r.charge(1) })
	if err != nil {
		return nil, err
	}
	r.glyphs -= count
	brush, err := r.brush(glyphs.Fill, transform, aliased, depth)
	if err != nil {
		return nil, err
	}
	brushMeta := r.brushMeta
	paint := scenePaint{aliased: aliased}
	native := r.nativeSample
	var bitmaps []sceneBitmapGlyph
	for _, glyph := range run.glyphs {
		decoded, err := decode(glyph.gid)
		if err != nil {
			return nil, err
		}
		metrics := decoded.metrics
		if decoded.mask == nil || decoded.mask.Rect.Empty() || metrics.width == 0 || metrics.height == 0 {
			continue
		}
		axis := metrics.horizontal
		local := glyph.matrix
		vertical := run.sideways && metrics.hasVertical
		if vertical {
			axis = metrics.vertical
			local.E, local.F = glyph.origin.X, glyph.origin.Y
		} else if !metrics.hasHorizontal {
			return nil, fmt.Errorf("%w: bitmap glyph has no horizontal bearing", ErrUnsupported)
		}
		width := int(math.Round(float64(metrics.width) * selection.scaleX))
		height := int(math.Round(float64(metrics.height) * selection.scaleY))
		if width == 0 || height == 0 {
			continue
		}
		unitsX := float64(source.metrics.unitsPerEm) / float64(selection.ppemX)
		unitsY := float64(source.metrics.unitsPerEm) / float64(selection.ppemY)
		bearingY := math.Round(float64(axis.bearingY) * selection.scaleY)
		if vertical {
			bearingY = -bearingY
		}
		pixels := Matrix{A: unitsX, D: -unitsY, E: math.Round(float64(axis.bearingX)*selection.scaleX) * unitsX, F: bearingY * unitsY}
		matrix := strokePathCompose(transform, strokePathCompose(local, pixels))
		if !geometryFillMatrixFinite(matrix) {
			return nil, fmt.Errorf("%w: page bitmap transform range", ErrLimit)
		}
		inverse, err := matrix.Inverse()
		if err != nil {
			return nil, err
		}
		bitmap := sceneBitmapGlyph{mask: decoded.mask, inverse: inverse, width: width, height: height}
		if run.bold {
			bitmap.radiusX, bitmap.radiusY = float64(selection.ppemX)/100, float64(selection.ppemY)/100
		}
		box := Rect{X: -bitmap.radiusX, Y: -bitmap.radiusY, Width: float64(width) + 2*bitmap.radiusX, Height: float64(height) + 2*bitmap.radiusY}
		region, err := r.fill(renderBoxGeometry(box), matrix, aliased)
		if err != nil {
			return nil, err
		}
		bitmap.bounds = r.regionBounds(region, aliased)
		paint.regions = append(paint.regions, region)
		bitmaps = append(bitmaps, bitmap)
	}
	if len(bitmaps) == 0 {
		return nil, nil
	}
	if len(bitmaps) > int(^uint(0)>>1)/2 {
		return nil, fmt.Errorf("%w: bitmap index node count", ErrLimit)
	}
	levels := uint64(bits.Len(uint(len(bitmaps))) + 1)
	if uint64(len(bitmaps)) > r.work/(levels*(levels+1)) {
		return nil, fmt.Errorf("%w: bitmap index build work", ErrLimit)
	}
	if err := r.charge(2 * uint64(len(bitmaps))); err != nil {
		return nil, err
	}
	index := sceneBitmapIndex{glyphs: bitmaps, nodes: make([]sceneBitmapNode, 0, 2*len(bitmaps)-1)}
	if _, err := index.build(r, 0, len(bitmaps)); err != nil {
		return nil, err
	}
	paint.sample = func(point, center Point) (renderColor, error) {
		position := point
		if aliased {
			position = center
		}
		alpha, err := index.coverage(r, 0, position)
		if err != nil {
			return renderColor{}, err
		}
		if alpha == 0 {
			return renderColor{}, nil
		}
		color, err := brush(point, center)
		if err != nil {
			return renderColor{}, err
		}
		return renderColorModulate(color, 1, float64(alpha)/255)
	}
	if brushMeta.sampleCached != nil {
		brushCached := brushMeta.sampleCached
		paint.sampleCached = func(point, center Point, cache *imageSampleCache) (renderColor, error) {
			position := point
			if aliased {
				position = center
			}
			alpha, err := index.coverage(r, 0, position)
			if err != nil {
				return renderColor{}, err
			}
			if alpha == 0 {
				return renderColor{}, nil
			}
			color, err := brushCached(point, center, cache)
			if err != nil {
				return renderColor{}, err
			}
			return renderColorModulate(color, 1, float64(alpha)/255)
		}
	}
	if native != nil {
		paint.native = func(point, center Point) (printNativeColor, error) {
			position := point
			if aliased {
				position = center
			}
			alpha, err := index.coverage(r, 0, position)
			if err != nil || alpha == 0 {
				return printNativeColor{}, err
			}
			value, err := native(point, center)
			value.alpha *= float64(alpha) / 255
			return value, err
		}
	}
	committed = true
	if bitmapLive != 0 {
		reserved := bitmapLive
		r.registerCleanup(func() { r.releaseLive(reserved) })
	}
	return []scenePaint{paint}, nil
}

// boldGlyphRunParallel 在单次字形串含多个粗体模拟字形时确定性并发执行设计空间去共边与外扩抵消，严格保持原顺序与预算语义
// 入参: source 已加载字体, glyphs 已定位字形序列, radius 设计单位扩张半径, transform 有效设备变换, aliased 是否保留输出像素坐标
// 返回: []rasterRegion 非空粗体区域列表, error 几何、数值、取消或预算错误
func (r *sceneRenderer) boldGlyphRunParallel(source *fontSource, glyphs []positionedGlyph, radius float64, transform Matrix, aliased bool) ([]rasterRegion, error) {
	if !finite1(radius) || radius <= 0 {
		return nil, fmt.Errorf("%w: bold geometry parameters", ErrInvalid)
	}
	type boldGlyphTask struct {
		geometry  *Geometry
		matrix    Matrix
		tolerance float64
		key       boldContourKey
		contours  [][]Point
		region    rasterRegion
		workUsed  uint64
		err       error
	}
	type contourJob struct {
		geometry  *Geometry
		tolerance float64
		key       boldContourKey
		entry     boldContourEntry
		exactUsed int
		err       error
	}
	tasks := make([]boldGlyphTask, len(glyphs))
	var jobs []contourJob
	seenMissing := make(map[boldContourKey]int)
	for i, glyph := range glyphs {
		if err := r.charge(0); err != nil {
			return nil, err
		}
		geometry, err := source.glyphOutlineCached(glyph.gid)
		if err != nil {
			return nil, err
		}
		matrix := strokePathCompose(transform, glyph.matrix)
		if !geometryFillMatrixFinite(matrix) {
			return nil, fmt.Errorf("%w: scene glyph transform range", ErrLimit)
		}
		if err := r.geometryWork(geometry); err != nil {
			return nil, err
		}
		scale := fastHypot(fastHypot(matrix.A, matrix.B), fastHypot(matrix.C, matrix.D))
		if !finite1(scale) || scale == 0 {
			return nil, fmt.Errorf("%w: bold geometry scale", ErrLimit)
		}
		tol := r.options.tolerance / scale / 2
		if !finite1(tol) || tol <= 0 {
			return nil, fmt.Errorf("%w: bold geometry tolerance", ErrLimit)
		}
		key := boldContourKey{geometry: geometry, tolerance: math.Float64bits(tol)}
		tasks[i] = boldGlyphTask{geometry: geometry, matrix: matrix, tolerance: tol, key: key}
		if _, cached := r.boldContours[key]; !cached {
			if _, queued := seenMissing[key]; !queued {
				seenMissing[key] = len(jobs)
				jobs = append(jobs, contourJob{geometry: geometry, tolerance: tol, key: key})
			}
		}
	}
	maxWorkers := min(resolveXPSWorkers(r.options.workers, len(tasks)), 8)
	for len(r.boldWorkers) < maxWorkers {
		r.boldWorkers = append(r.boldWorkers, acquireBoldScratch())
	}
	if len(jobs) > 0 {
		workers := min(maxWorkers, len(jobs))
		maxEdges, maxWork, maxExact := r.edges, r.work, r.exact
		_ = runXPSWorkerSlots(r.options.context, workers, len(jobs), func(runCtx context.Context, slot, idx int) error {
			entry, exactUsed, err := boldComputeContours(runCtx, jobs[idx].geometry, jobs[idx].tolerance, maxEdges, maxWork, maxExact, r.boldWorkers[slot])
			jobs[idx].entry = entry
			jobs[idx].exactUsed = exactUsed
			jobs[idx].err = err
			return nil
		})
		if r.boldContours == nil {
			r.boldContours = make(map[boldContourKey]boldContourEntry, len(jobs))
		}
		for i := range jobs {
			if jobs[i].err != nil {
				return nil, jobs[i].err
			}
			r.boldContours[jobs[i].key] = jobs[i].entry
		}
		jobExact := make([]int, len(jobs))
		for i := range jobs {
			jobExact[i] = jobs[i].exactUsed
		}
		for i := range tasks {
			entry := r.boldContours[tasks[i].key]
			if entry.srcEdges > r.edges {
				return nil, fmt.Errorf("%w: geometry edge budget", ErrLimit)
			}
			if idx, ok := seenMissing[tasks[i].key]; ok && jobExact[idx] > 0 {
				if jobExact[idx] > r.exact {
					return nil, fmt.Errorf("%w: raster exact arithmetic work", ErrLimit)
				}
				r.exact -= jobExact[idx]
				jobExact[idx] = 0
			}
			if err := r.charge(entry.phase1Work); err != nil {
				return nil, err
			}
			tasks[i].contours = entry.contours
		}
	} else {
		for i := range tasks {
			entry := r.boldContours[tasks[i].key]
			if entry.srcEdges > r.edges {
				return nil, fmt.Errorf("%w: geometry edge budget", ErrLimit)
			}
			if err := r.charge(entry.phase1Work); err != nil {
				return nil, err
			}
			tasks[i].contours = entry.contours
		}
	}
	workers := min(maxWorkers, len(tasks))
	maxWork := r.work
	tol := r.options.tolerance
	samples := r.options.samples
	_ = runXPSWorkerSlots(r.options.context, workers, len(tasks), func(runCtx context.Context, slot, idx int) error {
		region, used, err := boldExpandContours(runCtx, tasks[idx].contours, radius, tasks[idx].matrix, tol, samples, aliased, maxWork, r.boldWorkers[slot])
		tasks[idx].region = region
		tasks[idx].workUsed = used
		tasks[idx].err = err
		return nil
	})
	regions := make([]rasterRegion, 0, len(tasks))
	for i := range tasks {
		if tasks[i].err != nil {
			return nil, tasks[i].err
		}
		if err := r.charge(tasks[i].workUsed); err != nil {
			return nil, err
		}
		if len(tasks[i].region.edges) > r.edges {
			return nil, fmt.Errorf("%w: bold output edge budget", ErrLimit)
		}
		r.edges -= len(tasks[i].region.edges)
		if len(tasks[i].region.edges) != 0 {
			regions = append(regions, tasks[i].region)
		}
	}
	return regions, nil
}

// bold 消除原填充区域内部共边后向外扩张粗体边界并应用斜体与设备变换
// 入参: geometry 字体设计单位轮廓, radius 设计单位扩张半径, transform 有效设备变换, aliased 是否保留设备像素坐标
// 返回: rasterRegion 独立粗体区域, error 几何、数值或资源错误
func (r *sceneRenderer) bold(geometry *Geometry, radius float64, transform Matrix, aliased bool) (rasterRegion, error) {
	if !finite1(radius) || radius <= 0 || !geometryFillMatrixFinite(transform) {
		return rasterRegion{}, fmt.Errorf("%w: bold geometry parameters", ErrInvalid)
	}
	if err := r.geometryWork(geometry); err != nil {
		return rasterRegion{}, err
	}
	scale := fastHypot(fastHypot(transform.A, transform.B), fastHypot(transform.C, transform.D))
	if !finite1(scale) || scale == 0 {
		return rasterRegion{}, fmt.Errorf("%w: bold geometry scale", ErrLimit)
	}
	tolerance := r.options.tolerance / scale / 2
	if !finite1(tolerance) || tolerance <= 0 {
		return rasterRegion{}, fmt.Errorf("%w: bold geometry tolerance", ErrLimit)
	}
	if r.boldScratch == nil {
		r.boldScratch = acquireBoldScratch()
	}
	sc := r.boldScratch
	key := boldContourKey{geometry: geometry, tolerance: math.Float64bits(tolerance)}
	var contours [][]Point
	if entry, ok := r.boldContours[key]; ok {
		if entry.srcEdges > r.edges {
			return rasterRegion{}, fmt.Errorf("%w: geometry edge budget", ErrLimit)
		}
		if err := r.charge(entry.phase1Work); err != nil {
			return rasterRegion{}, err
		}
		contours = entry.contours
	} else {
		entry, exactUsed, err := boldComputeContours(r.options.context, geometry, tolerance, r.edges, r.work, r.exact, sc)
		if err != nil {
			return rasterRegion{}, err
		}
		r.exact -= exactUsed
		if err := r.charge(entry.phase1Work); err != nil {
			return rasterRegion{}, err
		}
		if r.boldContours == nil {
			r.boldContours = make(map[boldContourKey]boldContourEntry, 16)
		}
		r.boldContours[key] = entry
		contours = entry.contours
	}
	region, usedWork, err := boldExpandContours(r.options.context, contours, radius, transform, r.options.tolerance, r.options.samples, aliased, r.work, sc)
	if err != nil {
		return rasterRegion{}, err
	}
	if err := r.charge(usedWork); err != nil {
		return rasterRegion{}, err
	}
	if len(region.edges) > r.edges {
		return rasterRegion{}, fmt.Errorf("%w: bold output edge budget", ErrLimit)
	}
	r.edges -= len(region.edges)
	return region, nil
}

// build 按当前最长轴的中位数建立平衡树，排序和包围盒工作在执行前预留预算
// 入参: r 当前绘制器, start 字形起始位置, end 字形结束位置，不包含该位置
// 返回: int 当前节点位置, error 工作预算或取消错误
func (s *sceneBitmapIndex) build(r *sceneRenderer, start, end int) (int, error) {
	count := end - start
	if err := r.charge(uint64(count) * uint64(1+2*bits.Len(uint(count)))); err != nil {
		return 0, err
	}
	bounds := s.glyphs[start].bounds
	for i := start + 1; i < end; i++ {
		bounds = bounds.Union(s.glyphs[i].bounds)
	}
	node := len(s.nodes)
	s.nodes = append(s.nodes, sceneBitmapNode{bounds: bounds, left: -1, right: -1, glyph: start})
	if count == 1 {
		return node, nil
	}
	glyphs := s.glyphs[start:end]
	sort.Slice(glyphs, func(i, j int) bool {
		a, b := glyphs[i].bounds, glyphs[j].bounds
		if bounds.Dx() >= bounds.Dy() {
			return int64(a.Min.X)+int64(a.Max.X) < int64(b.Min.X)+int64(b.Max.X)
		}
		return int64(a.Min.Y)+int64(a.Max.Y) < int64(b.Min.Y)+int64(b.Max.Y)
	})
	middle := start + count/2
	left, err := s.build(r, start, middle)
	if err != nil {
		return 0, err
	}
	right, err := s.build(r, middle, end)
	if err != nil {
		return 0, err
	}
	s.nodes[node].left, s.nodes[node].right = left, right
	return node, nil
}

// coverage 查询命中当前包围盒的候选字形并合并覆盖，完全不透明时提前结束
// 入参: r 当前绘制器, node 索引节点位置, point 已选定采样模式的设备位置
// 返回: uint8 候选覆盖的最大等级, error 工作预算或取消错误
func (s *sceneBitmapIndex) coverage(r *sceneRenderer, node int, point Point) (uint8, error) {
	if err := r.charge(1); err != nil {
		return 0, err
	}
	n := s.nodes[node]
	if point.X < float64(n.bounds.Min.X) || point.Y < float64(n.bounds.Min.Y) || point.X >= float64(n.bounds.Max.X) || point.Y >= float64(n.bounds.Max.Y) {
		return 0, nil
	}
	if n.left < 0 {
		return s.glyphs[n.glyph].coverage(r, point)
	}
	left, err := s.coverage(r, n.left, point)
	if err != nil || left == 255 {
		return left, err
	}
	right, err := s.coverage(r, n.right, point)
	return max(left, right), err
}

// coverage 在设备采样点查询位图字形覆盖等级，粗体模式下按设计空间半径扩张采样
// 入参: r 当前场景绘制器, point 设备空间覆盖采样位置
// 返回: uint8 当前覆盖等级, error 变换、工作预算或取消错误
func (b sceneBitmapGlyph) coverage(r *sceneRenderer, point Point) (uint8, error) {
	if err := r.charge(1); err != nil {
		return 0, err
	}
	p := b.inverse.Transform(point)
	if !finite2(p.X, p.Y) {
		return 0, fmt.Errorf("%w: bitmap sample coordinates", ErrLimit)
	}
	if p.X < -b.radiusX || p.Y < -b.radiusY || p.X >= float64(b.width)+b.radiusX || p.Y >= float64(b.height)+b.radiusY {
		return 0, nil
	}
	if b.radiusX == 0 {
		x, y := int(math.Floor(p.X)), int(math.Floor(p.Y))
		return b.mask.AlphaAt((2*x+1)*b.mask.Rect.Dx()/(2*b.width), (2*y+1)*b.mask.Rect.Dy()/(2*b.height)).A, nil
	}
	alpha := uint8(0)
	for y := max(0, int(math.Floor(p.Y-b.radiusY))); y < min(b.height, int(math.Ceil(p.Y+b.radiusY))); y++ {
		for x := max(0, int(math.Floor(p.X-b.radiusX))); x < min(b.width, int(math.Ceil(p.X+b.radiusX))); x++ {
			if err := r.charge(1); err != nil {
				return 0, err
			}
			dx := max(float64(x)-p.X, 0, p.X-float64(x+1)) / b.radiusX
			dy := max(float64(y)-p.Y, 0, p.Y-float64(y+1)) / b.radiusY
			if dx*dx+dy*dy <= 1 {
				alpha = max(alpha, b.mask.AlphaAt((2*x+1)*b.mask.Rect.Dx()/(2*b.width), (2*y+1)*b.mask.Rect.Dy()/(2*b.height)).A)
			}
		}
	}
	return alpha, nil
}

// boldOutline 沿闭合填充轮廓向外生成半笔宽条带与凸角圆弧并加入粗体区域
// 入参: points 实心区域位于左侧的闭合轮廓，不重复首点
// 返回: error 坐标、圆弧或预算错误
func (b *strokeOutlineBuilder) boldOutline(points []Point) error {
	if len(points) < 3 {
		return fmt.Errorf("%w: bold boundary contour", ErrInvalid)
	}
	previous := strokeOutlineDirection(points[len(points)-1], points[0])
	firstCenter, err := b.outlinePoint(points[0], Point{}, 1)
	if err != nil {
		return err
	}
	center := firstCenter
	for i, p := range points {
		nextIdx := i + 1
		var q, end Point
		if nextIdx < len(points) {
			q = points[nextIdx]
			end, err = b.outlinePoint(q, Point{}, 1)
			if err != nil {
				return err
			}
		} else {
			q = points[0]
			end = firstCenter
		}
		direction := strokeOutlineDirection(p, q)
		normal := Point{direction.Y, -direction.X}
		outer, err := b.outlinePoint(p, normal, b.radius)
		if err != nil {
			return err
		}
		outerEnd, err := b.outlinePoint(q, normal, b.radius)
		if err != nil {
			return err
		}
		if err := b.fill.edge(center, end); err != nil {
			return err
		}
		poly := [4]Point{center, outer, outerEnd, end}
		if err := b.devicePolygon(poly[:]); err != nil {
			return err
		}
		if strokeOutlineTriangleSign([3]Point{{}, previous, direction}) > 0 {
			if err := b.round(p, Point{previous.Y, -previous.X}, normal); err != nil {
				return err
			}
		}
		previous = direction
		center = end
	}
	return nil
}

// add 包围两个区间的和
// 入参: other 加数区间
// 返回: rasterAreaInterval 向外舍入的结果
func (v rasterAreaInterval) add(other rasterAreaInterval) rasterAreaInterval {
	return rasterAreaInterval{math.Nextafter(v.low+other.low, math.Inf(-1)), math.Nextafter(v.high+other.high, math.Inf(1))}
}

// sub 包围两个区间的差
// 入参: other 减数区间
// 返回: rasterAreaInterval 向外舍入的结果
func (v rasterAreaInterval) sub(other rasterAreaInterval) rasterAreaInterval {
	return rasterAreaInterval{math.Nextafter(v.low-other.high, math.Inf(-1)), math.Nextafter(v.high-other.low, math.Inf(1))}
}

// mul 包围已知非负量的乘积，区间与非负域相交不丢失精确结果
// 入参: other 已知非负乘数的区间
// 返回: rasterAreaInterval 向外舍入的结果
func (v rasterAreaInterval) mul(other rasterAreaInterval) rasterAreaInterval {
	return rasterAreaInterval{max(0, math.Nextafter(max(0, v.low)*max(0, other.low), math.Inf(-1))), math.Nextafter(v.high*other.high, math.Inf(1))}
}

// quo 包围已知非负分子的商，无法证明除数严格为正时标记为不可用区间
// 入参: other 正除数的区间
// 返回: rasterAreaInterval 向外舍入的结果，非法除数区间返回非有限值
func (v rasterAreaInterval) quo(other rasterAreaInterval) rasterAreaInterval {
	if other.low <= 0 || !finite2(other.low, other.high) {
		return rasterAreaInterval{math.NaN(), math.NaN()}
	}
	return rasterAreaInterval{max(0, math.Nextafter(max(0, v.low)/other.high, math.Inf(-1))), math.Nextafter(v.high/other.low, math.Inf(1))}
}

// init 以浮点输入的精确有理数值初始化边界，允许端点差超过浮点上限
// 入参: low 横坐标最小值, high 横坐标最大值
func (b *rasterAreaBoundary) init(low, high float64) {
	b.low.SetFloat64(low)
	b.high.SetFloat64(high)
	b.width.Sub(&b.high, &b.low)
}

// integral 精确计算整个单位参数带内clamp(edge(t)-x,0,1)的积分
// 入参: result 结果接收值, x 像素左边界
func (b *rasterAreaBoundary) integral(result *big.Rat, x int64) {
	var start, end, low, high, value, term big.Rat
	start.SetInt64(x)
	end.SetInt64(x + 1)
	result.SetInt64(0)
	if b.high.Cmp(&start) <= 0 {
		return
	}
	if b.low.Cmp(&end) >= 0 {
		result.SetInt64(1)
		return
	}
	if b.width.Sign() == 0 {
		result.Sub(&b.low, &start)
		return
	}
	low.Set(&b.low)
	if low.Cmp(&start) < 0 {
		low.Set(&start)
	}
	high.Set(&b.high)
	if high.Cmp(&end) > 0 {
		high.Set(&end)
	}
	if high.Cmp(&low) > 0 {
		value.Sub(&high, &low)
		term.Sub(&low, &start)
		high.Sub(&high, &start)
		term.Add(&term, &high)
		value.Mul(&value, &term)
		term.SetInt64(2)
		result.Quo(&value, &term)
	}
	if b.high.Cmp(&end) > 0 {
		value.Sub(&b.high, &end)
		result.Add(result, &value)
	}
	result.Quo(result, &b.width)
}

// rational 返回纵坐标的只读精确值，普通顶点按需转换
// 返回: *big.Rat 不可由调用方修改的纵坐标
func (p rasterBandPosition) rational() *big.Rat {
	if p.exact != nil {
		return p.exact
	}
	return new(big.Rat).SetFloat64(p.value)
}

// compare 精确比较扫描带纵坐标，不把交叉事件舍入到邻近顶点
// 入参: other 待比较纵坐标
// 返回: int 比较结果
func (p rasterBandPosition) compare(other rasterBandPosition) int {
	if p.exact == nil && other.exact == nil {
		return cmp.Compare(p.value, other.value)
	}
	return p.rational().Cmp(other.rational())
}

// distance 将两个精确纵坐标的差舍入为面积积分所需的高度
// 入参: lower 扫描带起点
// 返回: float64 非负扫描带高度
func (p rasterBandPosition) distance(lower rasterBandPosition) float64 {
	if p.exact == nil && lower.exact == nil {
		return p.value - lower.value
	}
	value, _ := new(big.Rat).Sub(p.rational(), lower.rational()).Float64()
	return value
}

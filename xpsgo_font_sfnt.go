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
	"encoding/binary"
	"errors"
	"fmt"
	"image"
	"math"
	"math/bits"
	"slices"
	"sort"
	"sync"
	"sync/atomic"
	"unicode/utf16"
	"unicode/utf8"
)

// trueTypeMaxDepth 等常量限制TrueType字形解析资源上限
const (
	trueTypeMaxDepth      = 64
	trueTypeMaxPoints     = 1 << 18
	trueTypeMaxContours   = 1 << 16
	trueTypeMaxComponents = 4096
)

// fontBitmapMaxStrikes 等常量限制字体位图解析资源上限
const (
	fontBitmapMaxStrikes    = 256
	fontBitmapMaxSubtables  = 65536
	fontBitmapMaxRecords    = 1 << 20
	fontBitmapMaxDepth      = 64
	fontBitmapMaxComponents = 65536
	fontBitmapMaxPixels     = 16 << 20
)

// fontBitmapMaxScaleRecords 限制位图缩放记录的解析数量上限
const fontBitmapMaxScaleRecords = 65536

// fontBitmapFlagHorizontal和fontBitmapFlagVertical表示EBLC BitmapSizeTable的横竖排标志
const (
	fontBitmapFlagHorizontal = 0x01
	fontBitmapFlagVertical   = 0x02
)

// fontGlyphRunesLimit 限制单次GlyphRunes反向查询返回的最大Unicode码点数量，防止Format 13单组展开内存放大
const fontGlyphRunesLimit = 1024

// fontOutlineCacheMaxEntries 等常量定义单字体源轮廓、粗体轮廓与平坦化边集缓存的有界条目、字节上限与分片配置
const (
	fontOutlineCacheMaxEntries     = 4096
	fontOutlineCacheMaxBytes       = 8 << 20
	fontBoldOutlineCacheMaxEntries = 2048
	fontBoldOutlineCacheMaxBytes   = 8 << 20
	fontFlatEdgeCacheMaxEntries    = 8192
	fontFlatEdgeCacheMaxBytes      = 16 << 20
	fontOutlineCacheShards         = 16
	fontOutlineFastSlots           = 512
)

// cffFontDict 保存字体字典、私有参数及显式矩阵，缺省矩阵由坐标转换层解释
type cffFontDict struct {
	dict    cffDict
	private cffPrivate
	matrix  *Matrix
}

// cffFont 保存字体集中一个字体的字形程序及字典选择关系，不将CFF字体序号作为TTC索引
type cffFont struct {
	set            *cffSet
	top            cffFontDict
	charstrings    [][]byte
	charset        *cffCharset
	fontDict       []cffFontDict
	fdSelect       []uint8
	cid            bool
	charstringType float64
	paintType      float64
}

// cffFontParser 在字体字典间共享解析预算及相同私有字典的只读结果
type cffFontParser struct {
	set     *cffSet
	entries int
	subrs   int
	private map[[2]uint32]cffPrivate
}

// boldOutlineCacheKey 以字形编号、扩张半径、容差及边排序模式唯一标识粗体轮廓缓存条目
type boldOutlineCacheKey struct {
	gid           uint16
	radiusBits    uint64
	toleranceBits uint64
	sorted        bool
}

// cachedBoldResult 保存单个字形粗体扩张的只读结果或确定性几何错误
type cachedBoldResult struct {
	geom *Geometry
	err  error
}

// fontOutlineShard 保存轮廓缓存单个哈希分片的读写锁与有界淘汰状态
type fontOutlineShard struct {
	mu    sync.RWMutex
	items map[uint16]*Geometry
	order []uint16
	sizes map[uint16]int64
	bytes int64
}

// fontOutlineCache 保存单字体源的16分片并发安全有界只读字形轮廓缓存及低GID无锁快路径
type fontOutlineCache struct {
	fast   [fontOutlineFastSlots]atomic.Pointer[Geometry]
	shards [fontOutlineCacheShards]fontOutlineShard
}

// fontBoldOutlineShard 保存粗体轮廓缓存单个哈希分片的读写锁与有界淘汰状态
type fontBoldOutlineShard struct {
	mu    sync.RWMutex
	items map[boldOutlineCacheKey]cachedBoldResult
	order []boldOutlineCacheKey
	sizes map[boldOutlineCacheKey]int64
	bytes int64
}

// fontBoldOutlineCache 保存单字体源的16分片并发安全有界只读粗体轮廓缓存
type fontBoldOutlineCache struct {
	shards [fontOutlineCacheShards]fontBoldOutlineShard
}

// glyphFlatEdgeKey 以字形编号、样式模拟、采样倍率、2x2线性变换、容差与粗体半径唯一标识8x平坦化相对边集缓存键
type glyphFlatEdgeKey struct {
	gid        uint16
	styleSim   StyleSimulation
	samples    uint8
	aliased    bool
	a          uint64
	b          uint64
	c          uint64
	d          uint64
	tol        uint64
	boldRadius uint64
}

// cachedFlatGlyphEdges 保存零平移采样空间平坦化相对边集及预算核算元数据，调用方平移复用不得修改原切片
type cachedFlatGlyphEdges struct {
	edges []geometryEdge
	rule  GeometryFillRule
	work  uint64
}

// fontFlatEdgeShard 保存平坦化相对边集缓存单个哈希分片的读写锁与有界淘汰状态
type fontFlatEdgeShard struct {
	mu    sync.RWMutex
	items map[glyphFlatEdgeKey]cachedFlatGlyphEdges
	order []glyphFlatEdgeKey
	bytes int64
}

// fontFlatEdgeCache 保存单字体源的16分片并发安全有界只读字形平坦化相对边集缓存
type fontFlatEdgeCache struct {
	shards [fontOutlineCacheShards]fontFlatEdgeShard
}

// fontSource 持有共享的只读字体数据，字符映射、轮廓、粗体轮廓、平坦化边集和位图索引分别按需解析与缓存
type fontSource struct {
	face             *fontFace
	metrics          *fontMetrics
	part             string
	warning          func(Diagnostic)
	lenientCmap      bool
	deferCmapWarn    bool
	cmapOnce         sync.Once
	cmapReady        atomic.Bool
	cmapWarnOnce     sync.Once
	cmapDiags        []Diagnostic
	cmap             *fontCmap
	cmapErr          error
	outlineOnce      sync.Once
	trueType         *trueTypeFont
	cff              *cffFont
	outlineErr       error
	outlineCache     fontOutlineCache
	boldOutlineCache fontBoldOutlineCache
	flatEdgeCache    fontFlatEdgeCache
	bitmapMutex      sync.Mutex
	bitmapLoaded     bool
	bitmaps          *fontBitmaps
	bitmapErr        error
	bitmapScale      fontSourceBitmapScale
}

// fontSourceBitmapScale 保存单个字体访问器独立的EBSC惰性加载状态
type fontSourceBitmapScale struct {
	mutex  sync.Mutex
	loaded bool
	scales *fontBitmapScales
	err    error
}

// trueTypeFont 保存只读TrueType轮廓表及已经校验的字形位置
type trueTypeFont struct {
	face      *fontFace
	glyf      []byte
	locations []uint32
	numGlyphs uint16
}

// trueTypeGlyph 保存未hint的闭合轮廓、glyf头部声明边界及最终度量来源
type trueTypeGlyph struct {
	geometry             Geometry
	bounds               Rect
	metricsGlyph         uint16
	metricsBounds        Rect
	metricsTransform     Matrix
	metricsPositionKnown bool
	points               []trueTypePoint
	endPoints            []int
	components           []trueTypeComponent
	instructions         []byte
}

// trueTypePoint 保存原始编号对应的控制点，不包含隐含中点
type trueTypePoint struct {
	point   Point
	onCurve bool
}

// trueTypeComponent 保存直接组件的原始参数、标志及设计单位定位矩阵
type trueTypeComponent struct {
	flags     uint16
	glyph     uint16
	argument1 int
	argument2 int
	transform Matrix
}

// trueTypeBudget 限制单次字形展开的累计工作量及活动引用路径
type trueTypeBudget struct {
	metrics    *fontMetrics
	points     int
	contours   int
	components int
	path       []uint16
	context    context.Context
	work       int
	workLimit  int
}

// trueTypeCursor 以错误状态记录字形数据的有界读取位置
type trueTypeCursor struct {
	data []byte
	pos  int
	err  error
}

// fontBitmapAxisMetrics 保存未经缩放或轴交换的原始字形轴度量
type fontBitmapAxisMetrics struct {
	bearingX int8
	bearingY int8
	advance  uint8
}

// fontBitmapMetrics 保存位图字形声明的像素尺寸及实际提供的横竖度量
type fontBitmapMetrics struct {
	width         uint8
	height        uint8
	horizontal    fontBitmapAxisMetrics
	vertical      fontBitmapAxisMetrics
	hasHorizontal bool
	hasVertical   bool
}

// fontBitmapLineMetrics 保存位图strike的核心行度量字段
type fontBitmapLineMetrics struct {
	ascender  int8
	descender int8
}

// fontBitmapEntry 保存已验证的数据区间及索引提供的固定度量
type fontBitmapEntry struct {
	gid         uint16
	imageFormat uint16
	start       uint64
	end         uint64
	fixed       bool
	metrics     fontBitmapMetrics
}

// fontBitmapStrike 保存原序strike的元数据及按字形编号排序的只读目录
type fontBitmapStrike struct {
	ppemX    uint8
	ppemY    uint8
	bitDepth uint8
	flags    uint8
	entries  []fontBitmapEntry
}

// fontBitmaps 保存独立于glyf的只读嵌入位图索引
type fontBitmaps struct {
	data    []byte
	strikes []fontBitmapStrike
}

// fontBitmapDecoded 保存单次解码内可复用的完成结果，不向其他请求共享像素
type fontBitmapDecoded struct {
	mask    *image.Alpha
	metrics fontBitmapMetrics
}

// fontBitmapDecode 保存单次组件展开的路径、缓存及总工作量预算
type fontBitmapDecode struct {
	font       *fontBitmaps
	strike     *fontBitmapStrike
	path       map[uint16]bool
	cache      map[uint16]fontBitmapDecoded
	components int
	pixels     int
}

// fontBitmapScale 保存EBSC表的位图缩放原始记录及目标行度量
type fontBitmapScale struct {
	horizontal      fontBitmapLineMetrics
	vertical        fontBitmapLineMetrics
	ppemX           uint8
	ppemY           uint8
	substitutePpemX uint8
	substitutePpemY uint8
}

// fontBitmapScaleTarget 保存首条记录位置及相同目标下的内容冲突状态
type fontBitmapScaleTarget struct {
	record    int
	ambiguous bool
}

// fontBitmapScales 保存原序EBSC记录及只读目标尺寸索引
type fontBitmapScales struct {
	records []fontBitmapScale
	targets map[[2]uint8]fontBitmapScaleTarget
}

// fontBitmapSelection 保存选中的源strike位置、请求尺寸及双轴缩放比例
type fontBitmapSelection struct {
	strike int
	ppemX  uint8
	ppemY  uint8
	scaleX float64
	scaleY float64
}

// fontBitmapRunRect 保存合并后的非零位图像素矩形在源像素坐标系下的半开边界
type fontBitmapRunRect struct {
	x0 int
	y0 int
	x1 int
	y1 int
}

// parseCFFFont 连接指定字体的字符集、编码、字典及Type2执行Context，保留绘制参数而不执行绘制
// 入参: set 已解析的字体集, index 字体集中的零基序号
// 返回: *cffFont 字体程序, error 结构、能力或资源限制错误
func parseCFFFont(set *cffSet, index int) (*cffFont, error) {
	return parseCFFFontWithOptions(set, index, false)
}

// parseCFFFontWithOptions 解析CFF字体，在OpenType宿主模式下按ISO/IEC 14496-22忽略非CID字体的Encoding表
// 入参: set 已解析的字体集, index 字体集中的零基序号, tolerateEncoding 是否按OpenType宿主模式忽略非CID字体Encoding表
// 返回: *cffFont 字体程序, error 结构、能力或资源限制错误
func parseCFFFontWithOptions(set *cffSet, index int, tolerateEncoding bool) (*cffFont, error) {
	if set == nil || index < 0 || index >= len(set.top) || index >= len(set.names) {
		return nil, fmt.Errorf("%w: CFF font index", ErrInvalid)
	}
	if len(set.names[index]) == 0 || set.names[index][0] == 0 {
		return nil, fmt.Errorf("%w: CFF font is unnamed or deleted", ErrInvalid)
	}
	dict := set.top[index]
	encodings := 0
	for _, entry := range dict {
		if entry.operator == 16 {
			encodings++
		}
	}
	if _, present := dict.value(0x0c14); present {
		return nil, fmt.Errorf("%w: CFF SyntheticBase", ErrUnsupported)
	}
	font := &cffFont{set: set, charstringType: 2}
	for _, item := range []struct {
		operator uint16
		target   *float64
	}{{0x0c06, &font.charstringType}, {0x0c05, &font.paintType}, {0x0c08, nil}} {
		if operands, present := dict.value(item.operator); present {
			if len(operands) != 1 || !finite1(operands[0].value) {
				return nil, fmt.Errorf("%w: CFF font parameter %d", ErrInvalid, item.operator)
			}
			if item.target != nil {
				*item.target = operands[0].value
			}
		}
	}
	if operands, present := dict.value(0x0c1e); present {
		if dict[0].operator != 0x0c1e || len(operands) != 3 {
			return nil, fmt.Errorf("%w: CFF ROS order or operands", ErrInvalid)
		}
		for i := range 2 {
			sid, err := cffInteger(operands[i:i+1], 0, 64999)
			if err != nil || sid >= 391+int64(len(set.strings)) {
				return nil, fmt.Errorf("%w: CFF ROS string reference", ErrInvalid)
			}
		}
		font.cid = true
	}
	if !font.cid && encodings > 1 && !tolerateEncoding {
		return nil, fmt.Errorf("%w: repeated CFF Encoding operator", ErrInvalid)
	}
	parser := cffFontParser{set: set, entries: cffMaxDictEntries, subrs: 1 << 20, private: make(map[[2]uint32]cffPrivate)}
	var err error
	font.top, err = parser.fontDict(dict, !font.cid)
	if err != nil {
		return nil, err
	}
	offset, err := cffRequiredOffset(dict, 17)
	if err != nil {
		return nil, err
	}
	font.charstrings, _, err = parseCFFIndex(set.data, offset)
	if err != nil {
		return nil, err
	}
	if len(font.charstrings) == 0 {
		return nil, fmt.Errorf("%w: CFF CharStrings lacks notdef", ErrInvalid)
	}
	offset, err = cffOptionalOffset(dict, 15)
	if err != nil {
		return nil, err
	}
	font.charset, err = parseCFFCharset(set.data, offset, len(font.charstrings), len(set.strings), font.cid)
	if err != nil {
		return nil, err
	}
	if !font.cid {
		if !tolerateEncoding {
			offset, err = cffOptionalOffset(dict, 16)
			if err == nil {
				_, err = parseCFFEncoding(set.data, offset, font.charset)
			}
			if err != nil {
				return nil, err
			}
		}
		return font, nil
	}
	if _, present := dict.value(16); present {
		return nil, fmt.Errorf("%w: CID CFF must not declare Encoding", ErrInvalid)
	}
	offset, err = cffRequiredOffset(dict, 0x0c24)
	if err != nil {
		return nil, err
	}
	dictionaries, _, err := parseCFFIndex(set.data, offset)
	if err != nil {
		return nil, err
	}
	if len(dictionaries) == 0 {
		return nil, fmt.Errorf("%w: empty CFF FDArray", ErrInvalid)
	}
	font.fontDict = make([]cffFontDict, len(dictionaries))
	for i, data := range dictionaries {
		fd, err := parseCFFDictLimit(data, parser.entries)
		if err != nil {
			return nil, fmt.Errorf("CFF Font DICT %d: %w", i, err)
		}
		parser.entries -= len(fd)
		font.fontDict[i], err = parser.fontDict(fd, true)
		if err != nil {
			return nil, fmt.Errorf("CFF Font DICT %d: %w", i, err)
		}
	}
	offset, err = cffRequiredOffset(dict, 0x0c25)
	if err != nil {
		return nil, err
	}
	font.fdSelect, err = parseCFFFDSelect(set.data, offset, len(font.charstrings), len(font.fontDict))
	if err != nil {
		return nil, err
	}
	return font, nil
}

// cffRequiredOffset 读取必需的非负整数偏移，保留零值与缺失之间的区别
// 入参: dict 字典, operator 偏移操作符
// 返回: uint32 偏移, error 缺失或类型错误
func cffRequiredOffset(dict cffDict, operator uint16) (uint32, error) {
	operands, present := dict.value(operator)
	if !present {
		return 0, fmt.Errorf("%w: missing CFF operator %d", ErrInvalid, operator)
	}
	value, err := cffInteger(operands, 0, math.MaxUint32)
	return uint32(value), err
}

// cffOptionalOffset 读取缺省为零的字符集或编码偏移
// 入参: dict 字典, operator 偏移操作符
// 返回: uint32 偏移或预定义编号, error 类型错误
func cffOptionalOffset(dict cffDict, operator uint16) (uint32, error) {
	if _, present := dict.value(operator); !present {
		return 0, nil
	}
	return cffRequiredOffset(dict, operator)
}

// cffTranslateGlyph 平移新解码轮廓的起点、端点和曲线控制点，不修改字体程序
// 入参: geometry 独立字形轮廓, offset 平移量
// 返回: error 坐标超出有限范围错误
func cffTranslateGlyph(geometry *Geometry, offset Point) error {
	for i := range geometry.Figures {
		figure := &geometry.Figures[i]
		figure.StartPoint.X += offset.X
		figure.StartPoint.Y += offset.Y
		if !finite2(figure.StartPoint.X, figure.StartPoint.Y) {
			return fmt.Errorf("%w: CFF component translation overflow", ErrLimit)
		}
		for j := range figure.Segments {
			segment := &figure.Segments[j]
			points := []*Point{&segment.Point}
			if segment.Kind == GeometryCubic {
				points = append(points, &segment.Control1, &segment.Control2)
			}
			for _, point := range points {
				point.X += offset.X
				point.Y += offset.Y
				if !finite2(point.X, point.Y) {
					return fmt.Errorf("%w: CFF component translation overflow", ErrLimit)
				}
			}
		}
	}
	return nil
}

// newFontSource 解析共用字体度量，不因尚未使用的字符映射或轮廓表而阻止显式字形定位
// 入参: face 已校验封装范围的字体面，使用期间不得修改其数据
// 返回: *fontSource 字体访问器, error 度量表错误
func newFontSource(face *fontFace) (*fontSource, error) {
	return newFontSourceWithWarning(face, "", nil)
}

// newFontSourceWithWarning 解析共用字体度量并绑定非标准cmap恢复警告回调
// 入参: face 已校验封装范围的字体面，使用期间不得修改其数据, part 所属字体部件URI, warning 非标准恢复警告回调
// 返回: *fontSource 字体访问器, error 度量表错误
func newFontSourceWithWarning(face *fontFace, part string, warning func(Diagnostic)) (*fontSource, error) {
	metrics, err := parseFontMetrics(face)
	if err != nil {
		return nil, err
	}
	return &fontSource{face: face, metrics: metrics, part: part, warning: warning, lenientCmap: warning != nil}, nil
}

// geometryMemBytes 估算单个字形轮廓几何占用的堆字节数，用于有界缓存淘汰计费
// 入参: g 待估算的只读几何指针
// 返回: int64 估算字节数
func geometryMemBytes(g *Geometry) int64 {
	if g == nil {
		return 64
	}
	total := int64(64) + int64(len(g.Figures))*48
	for i := range g.Figures {
		total += int64(len(g.Figures[i].Segments)) * 80
	}
	return total
}

// cloneGeometryValue 深拷贝几何结构及全部子路径切片，避免调用方修改污染共享只读缓存
// 入参: src 源只读几何
// 返回: Geometry 独立可修改副本
func cloneGeometryValue(src Geometry) Geometry {
	out := src
	if src.Transform != nil {
		m := *src.Transform
		out.Transform = &m
	}
	if len(src.Figures) != 0 {
		out.Figures = make([]GeometryFigure, len(src.Figures))
		for i, fig := range src.Figures {
			if len(fig.Segments) != 0 {
				fig.Segments = slices.Clone(fig.Segments)
			}
			out.Figures[i] = fig
		}
	}
	return out
}

// flatFloatBits 将浮点数值转换为消除负零歧义的IEEE-754位模式，用于字形平坦化缓存键比对
// 入参: v 有限浮点数
// 返回: uint64 规范位模式
func flatFloatBits(v float64) uint64 {
	if v == 0 {
		return 0
	}
	return math.Float64bits(v)
}

// fontBitmapMaskToGeometry 将位图掩码中覆盖值不小于128的像素按水平行程及垂直相同区间合并导出为闭合矢量几何
// 入参: mask 位图覆盖掩码, designX 源像素横坐标到设计单位映射, designY 源像素纵坐标到设计单位映射
// 返回: *Geometry 设计单位闭合矢量几何，全空掩码返回空Geometry, error 坐标溢出错误
func fontBitmapMaskToGeometry(mask *image.Alpha, designX, designY func(int) float64) (*Geometry, error) {
	if mask == nil || mask.Rect.Empty() {
		return &Geometry{}, nil
	}
	active := make(map[[2]int]int)
	var rects []fontBitmapRunRect
	for y := mask.Rect.Min.Y; y < mask.Rect.Max.Y; y++ {
		current := make(map[[2]int]bool)
		for x := mask.Rect.Min.X; x < mask.Rect.Max.X; {
			if mask.AlphaAt(x, y).A < 128 {
				x++
				continue
			}
			end := x + 1
			for end < mask.Rect.Max.X && mask.AlphaAt(end, y).A >= 128 {
				end++
			}
			span := [2]int{x, end}
			current[span] = true
			if _, exists := active[span]; !exists {
				active[span] = y
			}
			x = end
		}
		for span, yStart := range active {
			if !current[span] {
				rects = append(rects, fontBitmapRunRect{x0: span[0], y0: yStart, x1: span[1], y1: y})
				delete(active, span)
			}
		}
	}
	for span, yStart := range active {
		rects = append(rects, fontBitmapRunRect{x0: span[0], y0: yStart, x1: span[1], y1: mask.Rect.Max.Y})
	}
	if len(rects) == 0 {
		return &Geometry{}, nil
	}
	slices.SortFunc(rects, func(a, b fontBitmapRunRect) int {
		if c := cmp.Compare(a.y0, b.y0); c != 0 {
			return c
		}
		if c := cmp.Compare(a.x0, b.x0); c != 0 {
			return c
		}
		if c := cmp.Compare(a.y1, b.y1); c != 0 {
			return c
		}
		return cmp.Compare(a.x1, b.x1)
	})
	figures := make([]GeometryFigure, 0, len(rects))
	for _, rect := range rects {
		x0, x1 := designX(rect.x0), designX(rect.x1)
		yTop, yBot := designY(rect.y0), designY(rect.y1)
		if !finite4(x0, x1, yTop, yBot) {
			return nil, fmt.Errorf("%w: bitmap outline coordinate overflow", ErrLimit)
		}
		if yBot > yTop {
			yBot, yTop = yTop, yBot
		}
		figures = append(figures, GeometryFigure{
			StartPoint: Point{X: x0, Y: yBot},
			IsFilled:   true,
			IsClosed:   true,
			Segments: []GeometrySegment{
				{Kind: GeometryLine, Point: Point{X: x1, Y: yBot}, IsStroked: true},
				{Kind: GeometryLine, Point: Point{X: x1, Y: yTop}, IsStroked: true},
				{Kind: GeometryLine, Point: Point{X: x0, Y: yTop}, IsStroked: true},
			},
		})
	}
	return &Geometry{FillRule: GeometryNonZero, Figures: figures}, nil
}

// fontTransformOutline 原地变换新解码字体轮廓的端点及有效控制点，不对度量表再施加字体矩阵
// 入参: geometry 独立的字体轮廓, matrix 设计单位变换
// 返回: error 非字体曲线类型或非有限坐标错误
func fontTransformOutline(geometry *Geometry, matrix Matrix) error {
	for i := range geometry.Figures {
		figure := &geometry.Figures[i]
		figure.StartPoint = matrix.Transform(figure.StartPoint)
		if !finite2(figure.StartPoint.X, figure.StartPoint.Y) {
			return fmt.Errorf("%w: transformed font contour overflow", ErrLimit)
		}
		for j := range figure.Segments {
			segment := &figure.Segments[j]
			points := [3]*Point{&segment.Point, &segment.Control1, &segment.Control2}
			count := 1
			switch segment.Kind {
			case GeometryQuadratic:
				count = 2
			case GeometryCubic:
				count = 3
			case GeometryLine:
			default:
				return fmt.Errorf("%w: invalid font outline segment", ErrInvalid)
			}
			for _, point := range points[:count] {
				*point = matrix.Transform(*point)
				if !finite2(point.X, point.Y) {
					return fmt.Errorf("%w: transformed font curve overflow", ErrLimit)
				}
			}
		}
	}
	return nil
}

// fontBitmapRetry 判断初始化是否因当前请求预算或取消而失败，不将该状态缓存为字体缺陷
// 入参: err 初始化错误
// 返回: bool 是否应允许后续请求重试
func fontBitmapRetry(err error) bool {
	return errors.Is(err, ErrLimit) || errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded)
}

// parseTrueType 解析TrueType的head、maxp、loca及glyf索引，不执行字体指令
// 入参: face 字体面，其底层数据在使用期间不得修改
// 返回: *trueTypeFont 只读轮廓访问器, error 缺表、版本或索引范围错误
func parseTrueType(face *fontFace) (*trueTypeFont, error) {
	if face == nil || face.cff {
		return nil, fmt.Errorf("%w: TrueType outlines require a TrueType face", ErrInvalid)
	}
	head, err := fontMetricsTable(face, "head", 54)
	if err != nil {
		return nil, err
	}
	if binary.BigEndian.Uint32(head)>>16 != 1 {
		return nil, fmt.Errorf("%w: TrueType head version", ErrUnsupported)
	}
	if binary.BigEndian.Uint16(head[52:]) != 0 {
		return nil, fmt.Errorf("%w: TrueType glyphDataFormat", ErrUnsupported)
	}
	format := binary.BigEndian.Uint16(head[50:])
	if format > 1 {
		return nil, fmt.Errorf("%w: TrueType indexToLocFormat", ErrInvalid)
	}
	maxp, err := fontMetricsTable(face, "maxp", 32)
	if err != nil {
		return nil, err
	}
	if binary.BigEndian.Uint32(maxp)>>16 != 1 {
		return nil, fmt.Errorf("%w: TrueType maxp version", ErrUnsupported)
	}
	count := binary.BigEndian.Uint16(maxp[4:])
	if count == 0 {
		return nil, fmt.Errorf("%w: TrueType font has no glyphs", ErrInvalid)
	}
	loca, err := fontMetricsTable(face, "loca", (int(count)+1)*(2+2*int(format)))
	if err != nil {
		return nil, err
	}
	glyf, err := face.table("glyf")
	if err != nil {
		return nil, err
	}
	f := &trueTypeFont{face: face, glyf: glyf, numGlyphs: count, locations: make([]uint32, int(count)+1)}
	for i := range f.locations {
		var offset uint32
		if format == 0 {
			offset = uint32(binary.BigEndian.Uint16(loca[2*i:])) * 2
		} else {
			offset = binary.BigEndian.Uint32(loca[4*i:])
		}
		if uint64(offset) > uint64(len(glyf)) || i > 0 && offset < f.locations[i-1] {
			return nil, fmt.Errorf("%w: invalid loca offset at index %d", ErrInvalid, i)
		}
		f.locations[i] = offset
	}
	return f, nil
}

// trueTypeGeometry 将原始控制点转换为闭合NonZero二次路径，保留轮廓方向
// 入参: points 已定位的控制点, ends 各轮廓末点编号
// 返回: Geometry y向上的设计单位几何
func trueTypeGeometry(points []trueTypePoint, ends []int) Geometry {
	geometry, _ := trueTypeGeometryWithStep(points, ends, nil)
	return geometry
}

// trueTypeGeometryWithStep 在追加子路径和语义段前检查预算，不预先分配完整轮廓
// 入参: points 已解码控制点, ends 轮廓结束索引, step 构建检查，子路径传零、线段传一，nil不附加检查
// 返回: Geometry 完整几何，失败为零值, error 预算或取消错误
func trueTypeGeometryWithStep(points []trueTypePoint, ends []int, step func(int) error) (Geometry, error) {
	g := Geometry{FillRule: GeometryNonZero}
	begin := 0
	for _, end := range ends {
		if step != nil {
			if err := step(0); err != nil {
				return Geometry{}, err
			}
		}
		contour := points[begin : end+1]
		begin = end + 1
		first, last := contour[0], contour[len(contour)-1]
		figure := GeometryFigure{IsClosed: true, IsFilled: true}
		switch {
		case first.onCurve:
			figure.StartPoint = first.point
			contour = contour[1:]
		case last.onCurve:
			figure.StartPoint = last.point
			contour = contour[:len(contour)-1]
		default:
			figure.StartPoint = Point{X: (first.point.X + last.point.X) / 2, Y: (first.point.Y + last.point.Y) / 2}
		}
		for i := 0; i < len(contour); i++ {
			if step != nil {
				if err := step(1); err != nil {
					return Geometry{}, err
				}
			}
			p := contour[i]
			segment := GeometrySegment{Kind: GeometryLine, Point: p.point, IsStroked: true}
			if !p.onCurve {
				segment.Kind, segment.Control1 = GeometryQuadratic, p.point
				segment.Point = figure.StartPoint
				if i+1 < len(contour) {
					next := contour[i+1]
					if next.onCurve {
						segment.Point = next.point
						i++
					} else {
						segment.Point = Point{X: (p.point.X + next.point.X) / 2, Y: (p.point.Y + next.point.Y) / 2}
					}
				}
			}
			figure.Segments = append(figure.Segments, segment)
		}
		g.Figures = append(g.Figures, figure)
	}
	return g, nil
}

// fontBitmapWork 预留位图目录工作量，amount为零时仅检查取消
// 入参: charge 可选工作量回调, amount 预留工作量
// 返回: error 预算或取消错误
func fontBitmapWork(charge func(uint64) error, amount uint64) error {
	if charge != nil {
		return charge(amount)
	}
	return nil
}

// parseFontBitmapsWithWork 在目录和连续索引展开前预留工作量，不按压缩表长度估计记录数量
// 入参: face 只读字体面, numGlyphs 字形数量, charge 可选预算及取消回调
// 返回: *fontBitmaps 完整位图目录或nil, error 结构、能力、预算或取消错误
func parseFontBitmapsWithWork(face *fontFace, numGlyphs uint32, charge func(uint64) error) (*fontBitmaps, error) {
	if err := fontBitmapWork(charge, 0); err != nil {
		return nil, err
	}
	if face == nil {
		return nil, fmt.Errorf("%w: missing bitmap font face", ErrInvalid)
	}
	_, hasLocation := face.tables["EBLC"]
	_, hasData := face.tables["EBDT"]
	if !hasLocation && !hasData {
		return nil, nil
	}
	if hasLocation != hasData || numGlyphs == 0 || numGlyphs > 65536 {
		return nil, fmt.Errorf("%w: bitmap table pair or glyph count", ErrInvalid)
	}
	location, err := face.table("EBLC")
	if err != nil {
		return nil, err
	}
	data, err := face.table("EBDT")
	if err != nil {
		return nil, err
	}
	if len(location) < 8 || len(data) < 4 {
		return nil, fmt.Errorf("%w: truncated bitmap header", ErrInvalid)
	}
	if binary.BigEndian.Uint32(location) != 0x00020000 || binary.BigEndian.Uint32(data) != 0x00020000 {
		return nil, fmt.Errorf("%w: bitmap table version", ErrUnsupported)
	}
	count := uint64(binary.BigEndian.Uint32(location[4:]))
	if count > fontBitmapMaxStrikes {
		return nil, fmt.Errorf("%w: bitmap strike count", ErrLimit)
	}
	headerEnd := 8 + count*48
	if headerEnd > uint64(len(location)) {
		return nil, fmt.Errorf("%w: truncated bitmap strikes", ErrInvalid)
	}
	if err := fontBitmapWork(charge, count); err != nil {
		return nil, err
	}
	b := &fontBitmaps{data: data, strikes: make([]fontBitmapStrike, int(count))}
	remaining, subtables := fontBitmapMaxRecords, fontBitmapMaxSubtables
	for i := range b.strikes {
		if err := fontBitmapWork(charge, 0); err != nil {
			return nil, err
		}
		raw := location[8+i*48 : 8+(i+1)*48]
		s := &b.strikes[i]
		s.ppemX, s.ppemY, s.bitDepth, s.flags = raw[44], raw[45], raw[46], raw[47]
		startGlyph, endGlyph := binary.BigEndian.Uint16(raw[40:]), binary.BigEndian.Uint16(raw[42:])
		if startGlyph > endGlyph || uint32(endGlyph) >= numGlyphs || s.ppemX == 0 || s.ppemY == 0 || s.flags&0xfc != 0 || binary.BigEndian.Uint32(raw[12:]) != 0 {
			return nil, fmt.Errorf("%w: bitmap strike %d metadata", ErrInvalid, i)
		}
		if s.bitDepth != 1 && s.bitDepth != 2 && s.bitDepth != 4 && s.bitDepth != 8 {
			return nil, fmt.Errorf("%w: bitmap bit depth %d", ErrUnsupported, s.bitDepth)
		}
		base, size := uint64(binary.BigEndian.Uint32(raw)), uint64(binary.BigEndian.Uint32(raw[4:]))
		n := uint64(binary.BigEndian.Uint32(raw[8:]))
		if n > uint64(subtables) {
			return nil, fmt.Errorf("%w: bitmap subtable count", ErrLimit)
		}
		subtables -= int(n)
		if base < headerEnd || base%4 != 0 || base+size > uint64(len(location)) || n*8 > size {
			return nil, fmt.Errorf("%w: bitmap strike %d index range", ErrInvalid, i)
		}
		area := location[base : base+size]
		if err := fontBitmapWork(charge, n); err != nil {
			return nil, err
		}
		for j := uint64(0); j < n; j++ {
			if err := fontBitmapWork(charge, 0); err != nil {
				return nil, err
			}
			record := area[j*8 : j*8+8]
			first, last := binary.BigEndian.Uint16(record), binary.BigEndian.Uint16(record[2:])
			offset := uint64(binary.BigEndian.Uint32(record[4:]))
			if first > last || first < startGlyph || last > endGlyph || offset < n*8 || offset%4 != 0 || offset+8 > size {
				return nil, fmt.Errorf("%w: bitmap strike %d subtable range", ErrInvalid, i)
			}
			if err := s.parseIndex(area[offset:], first, last, uint64(len(data)), &remaining, charge); err != nil {
				return nil, fmt.Errorf("bitmap strike %d subtable %d: %w", i, j, err)
			}
		}
		if err := fontBitmapWork(charge, uint64(len(s.entries))*uint64(1+bits.Len(uint(len(s.entries))))); err != nil {
			return nil, err
		}
		sort.Slice(s.entries, func(a, c int) bool { return s.entries[a].gid < s.entries[c].gid })
		for j := 1; j < len(s.entries); j++ {
			if err := fontBitmapWork(charge, 0); err != nil {
				return nil, err
			}
			if s.entries[j-1].gid == s.entries[j].gid {
				return nil, fmt.Errorf("%w: duplicate bitmap glyph %d", ErrInvalid, s.entries[j].gid)
			}
		}
	}
	if err := fontBitmapWork(charge, 0); err != nil {
		return nil, err
	}
	return b, nil
}

// parseBitmapLineMetrics 读取已验证长度的十二字节行度量核心字段并跳过保留字节
// 入参: data 行度量记录
// 返回: fontBitmapLineMetrics 核心行度量
func parseBitmapLineMetrics(data []byte) fontBitmapLineMetrics {
	return fontBitmapLineMetrics{ascender: int8(data[0]), descender: int8(data[1])}
}

// parseBitmapBigMetrics 读取已验证长度的八字节横竖字形度量
// 入参: data 大度量记录
// 返回: fontBitmapMetrics 同时含横竖轴的原始度量
func parseBitmapBigMetrics(data []byte) fontBitmapMetrics {
	return fontBitmapMetrics{
		height: data[0], width: data[1], hasHorizontal: true, hasVertical: true,
		horizontal: fontBitmapAxisMetrics{int8(data[2]), int8(data[3]), data[4]},
		vertical:   fontBitmapAxisMetrics{int8(data[5]), int8(data[6]), data[7]},
	}
}

// decodeBitmapPixels 以最高有效位优先解码灰度，并按位深线性映射到Alpha覆盖值
// 入参: dst 已分配掩码, data 图像字节, depth 位深, byteAligned 是否逐行字节对齐
// 返回: error 图像截断错误
func decodeBitmapPixels(dst *image.Alpha, data []byte, depth uint8, byteAligned bool) error {
	w, h := dst.Rect.Dx(), dst.Rect.Dy()
	rowBits := w * int(depth)
	if byteAligned {
		rowBits = (rowBits + 7) &^ 7
	}
	if (rowBits*h+7)/8 > len(data) {
		return fmt.Errorf("%w: truncated bitmap pixels", ErrInvalid)
	}
	maximum := uint8((1 << depth) - 1)
	for y := 0; y < h; y++ {
		for x := 0; x < w; x++ {
			bit := y*rowBits + x*int(depth)
			value := (data[bit/8] >> uint(8-int(depth)-bit%8)) & maximum
			dst.Pix[y*dst.Stride+x] = uint8(uint16(value) * 255 / uint16(maximum))
		}
	}
	return nil
}

// parseFontBitmapScalesWithWork 在缩放目录分配前预留工作量，并在记录之间检查取消
// 入参: face 只读字体面, charge 可选预算及取消回调
// 返回: *fontBitmapScales 完整缩放目录或nil, error 结构、能力、预算或取消错误
func parseFontBitmapScalesWithWork(face *fontFace, charge func(uint64) error) (*fontBitmapScales, error) {
	if err := fontBitmapWork(charge, 0); err != nil {
		return nil, err
	}
	if face == nil {
		return nil, fmt.Errorf("%w: missing bitmap scale font face", ErrInvalid)
	}
	if _, ok := face.tables["EBSC"]; !ok {
		return nil, nil
	}
	data, err := face.table("EBSC")
	if err != nil {
		return nil, err
	}
	if len(data) < 8 {
		return nil, fmt.Errorf("%w: truncated EBSC header", ErrInvalid)
	}
	if binary.BigEndian.Uint32(data) != 0x00020000 {
		return nil, fmt.Errorf("%w: EBSC version", ErrUnsupported)
	}
	count := uint64(binary.BigEndian.Uint32(data[4:]))
	if count > fontBitmapMaxScaleRecords {
		return nil, fmt.Errorf("%w: EBSC record count", ErrLimit)
	}
	if 8+count*28 > uint64(len(data)) {
		return nil, fmt.Errorf("%w: truncated EBSC records", ErrInvalid)
	}
	if err := fontBitmapWork(charge, count); err != nil {
		return nil, err
	}
	s := &fontBitmapScales{
		records: make([]fontBitmapScale, int(count)),
		targets: make(map[[2]uint8]fontBitmapScaleTarget, int(count)),
	}
	for i := range s.records {
		if err := fontBitmapWork(charge, 0); err != nil {
			return nil, err
		}
		raw := data[8+i*28 : 8+(i+1)*28]
		r := fontBitmapScale{
			horizontal: parseBitmapLineMetrics(raw[:12]), vertical: parseBitmapLineMetrics(raw[12:24]),
			ppemX: raw[24], ppemY: raw[25], substitutePpemX: raw[26], substitutePpemY: raw[27],
		}
		if r.ppemX == 0 || r.ppemY == 0 || r.substitutePpemX == 0 || r.substitutePpemY == 0 {
			return nil, fmt.Errorf("%w: EBSC record %d zero ppem", ErrInvalid, i)
		}
		s.records[i] = r
		key := [2]uint8{r.ppemX, r.ppemY}
		if target, ok := s.targets[key]; ok {
			target.ambiguous = target.ambiguous || r != s.records[target.record]
			s.targets[key] = target
		} else {
			s.targets[key] = fontBitmapScaleTarget{record: i}
		}
	}
	return s, nil
}

// fontDict 解析显式FontMatrix并按需连接必需的Private字典，复用相同范围的解析结果
// 入参: dict 字体字典, private 是否要求私有字典
// 返回: cffFontDict 字体字典配置, error 参数、范围或累计资源错误
func (p *cffFontParser) fontDict(dict cffDict, private bool) (cffFontDict, error) {
	result := cffFontDict{dict: dict}
	if operands, present := dict.value(0x0c07); present {
		if len(operands) != 6 {
			return result, fmt.Errorf("%w: CFF FontMatrix operand count", ErrInvalid)
		}
		var v [6]float64
		for i := range v {
			v[i] = operands[i].value
		}
		if !finite6(v[0], v[1], v[2], v[3], v[4], v[5]) {
			return result, fmt.Errorf("%w: non-finite CFF FontMatrix", ErrInvalid)
		}
		result.matrix = &Matrix{v[0], v[1], v[2], v[3], v[4], v[5]}
	}
	if !private {
		return result, nil
	}
	operands, present := dict.value(18)
	if !present || len(operands) != 2 {
		return result, fmt.Errorf("%w: missing or invalid CFF Private range", ErrInvalid)
	}
	var key [2]uint32
	for i := range key {
		value, err := cffInteger(operands[i:i+1], 0, math.MaxUint32)
		if err != nil {
			return result, err
		}
		key[i] = uint32(value)
	}
	if cached, present := p.private[key]; present {
		result.private = cached
		return result, nil
	}
	parsed, err := parseCFFPrivate(p.set.data, key[1], key[0])
	if err != nil {
		return result, err
	}
	if len(parsed.dict) > p.entries || len(parsed.localSubr) > p.subrs {
		return result, fmt.Errorf("%w: CFF font dictionary expansion", ErrLimit)
	}
	p.entries -= len(parsed.dict)
	p.subrs -= len(parsed.localSubr)
	p.private[key] = parsed
	result.private = parsed
	return result, nil
}

// rawGlyph 执行单个Type2程序，按FDSelect选择局部子程序，不展开组合字符或应用矩阵
// 入参: gid 字形索引
// 返回: *type2Glyph 原始字形, error 索引、能力或程序错误
func (f *cffFont) rawGlyph(gid uint16) (*type2Glyph, error) {
	if int(gid) >= len(f.charstrings) {
		return nil, fmt.Errorf("%w: CFF glyph index %d", ErrInvalid, gid)
	}
	if f.charstringType != 2 {
		return nil, fmt.Errorf("%w: CFF CharstringType %g", ErrUnsupported, f.charstringType)
	}
	private := f.top.private
	if f.cid {
		private = f.fontDict[f.fdSelect[gid]].private
	}
	return parseType2(f.charstrings[gid], type2Context{
		globalSubr: f.set.globalSubr, localSubr: private.localSubr,
		defaultWidth: private.defaultWidth, nominalWidth: private.nominalWidth,
		randomSeed: private.randomSeed,
	})
}

// glyph 展开Type2的非嵌套组合字符，结果保留charstring坐标与宽度，未应用字体矩阵或绘制样式
// 入参: gid 字形索引
// 返回: *type2Glyph 独立可修改的完整原始轮廓, error 字形、字符引用或组合结构错误
func (f *cffFont) glyph(gid uint16) (*type2Glyph, error) {
	glyph, err := f.rawGlyph(gid)
	if err != nil || glyph.seac == nil {
		return glyph, err
	}
	if f.cid {
		return nil, fmt.Errorf("%w: CID CFF cannot use named seac components", ErrInvalid)
	}
	for i, code := range []byte{glyph.seac.base, glyph.seac.accent} {
		sid := cffStandardSID(code)
		component, present := f.charset.glyph(sid)
		if sid == 0 || !present {
			return nil, fmt.Errorf("%w: missing CFF seac component %d", ErrInvalid, code)
		}
		part, err := f.rawGlyph(component)
		if err != nil {
			return nil, err
		}
		if part.seac != nil {
			return nil, fmt.Errorf("%w: nested CFF seac", ErrInvalid)
		}
		if i == 1 {
			if err := cffTranslateGlyph(&part.geometry, glyph.seac.offset); err != nil {
				return nil, err
			}
		}
		glyph.geometry.Figures = append(glyph.geometry.Figures, part.geometry.Figures...)
	}
	glyph.seac = nil
	return glyph, nil
}

// designMatrix 计算CFF字形坐标到SFNT设计单位的变换矩阵，CID字体按先FD后Top组合
// 入参: gid 字形编号, unitsPerEm SFNT每em设计单位数
// 返回: Matrix 字形到设计单位的变换, error 索引或溢出错误
func (f *cffFont) designMatrix(gid uint16, unitsPerEm uint16) (Matrix, error) {
	if int(gid) >= len(f.charstrings) || unitsPerEm < 16 || unitsPerEm > 16384 {
		return Matrix{}, fmt.Errorf("%w: CFF design matrix glyph or unitsPerEm", ErrInvalid)
	}
	var matrix Matrix
	if f.top.matrix != nil {
		matrix = *f.top.matrix
	} else {
		matrix = Matrix{A: 0.001, D: 0.001}
	}
	if f.cid {
		fd := f.fontDict[f.fdSelect[gid]].matrix
		if fd != nil {
			if f.top.matrix == nil {
				matrix = *fd
			} else {
				matrix = matrix.Mul(*fd)
			}
		}
	}
	u := float64(unitsPerEm)
	matrix = (Matrix{A: u, D: u}).Mul(matrix)
	if !finite6(matrix.A, matrix.B, matrix.C, matrix.D, matrix.E, matrix.F) {
		return Matrix{}, fmt.Errorf("%w: CFF design matrix overflow", ErrLimit)
	}
	return matrix, nil
}

// loadCmap 初始化选定字符映射，结果及错误由一次性初始化机制保护
func (f *fontSource) loadCmap() {
	data, err := f.face.table("cmap")
	if err == nil {
		var collect func(Diagnostic)
		if f.lenientCmap || f.warning != nil {
			collect = func(d Diagnostic) {
				f.cmapDiags = append(f.cmapDiags, d)
			}
		}
		f.cmap, err = parseFontCmapWithWarning(data, uint32(f.metrics.numGlyphs), f.part, collect)
	}
	f.cmapErr = err
	f.cmapReady.Store(true)
}

// flushCmapWarnings 在确认本次操作成功后单次幂等触发已暂存的cmap非标准警告
func (f *fontSource) flushCmapWarnings() {
	if f.warning != nil && f.cmapReady.Load() && len(f.cmapDiags) != 0 {
		f.cmapWarnOnce.Do(func() {
			for _, d := range f.cmapDiags {
				f.warning(d)
			}
		})
	}
}

// replayCmapWarnings 在cmap已安全发布后将已暂存的非标准cmap诊断回放给当前调用方
// 入参: emit 当前调用方的警告回调
func (f *fontSource) replayCmapWarnings(emit func(Diagnostic)) {
	if emit != nil && f.cmapReady.Load() && len(f.cmapDiags) != 0 {
		for _, d := range f.cmapDiags {
			emit(d)
		}
	}
}

// glyphIndex 将Unicode字符映射到当前字体的字形，不回退到其他字体或低优先级编码表
// 入参: char Unicode字符
// 返回: uint16 字形编号，缺字返回零, error 映射表或编码转换错误
func (f *fontSource) glyphIndex(char rune) (uint16, error) {
	f.cmapOnce.Do(f.loadCmap)
	if f.cmapErr != nil {
		return 0, f.cmapErr
	}
	if !f.deferCmapWarn {
		f.flushCmapWarnings()
	}
	return f.cmap.unicodeGlyph(char)
}

// variationGlyphIndex 按Format 14变体序列子表查询Unicode字符与变体选择符对应的字形编号
// 入参: char 基础Unicode字符, selector 变体选择符Unicode字符
// 返回: uint16 命中的字形编号, bool 是否命中Format 14 UVS记录, error 映射表或查表错误
func (f *fontSource) variationGlyphIndex(char, selector rune) (uint16, bool, error) {
	f.cmapOnce.Do(f.loadCmap)
	if f.cmapErr != nil {
		return 0, false, f.cmapErr
	}
	if !f.deferCmapWarn {
		f.flushCmapWarnings()
	}
	return f.cmap.unicodeVariationGlyph(char, selector)
}

// glyphRunes 按需扫描源字体cmap中映射到指定非零字形编号的升序去重Unicode码点并受条目上限约束
// 入参: gid 字形编号
// 返回: []rune 升序去重Unicode码点切片，无映射或无cmap时返回nil
func (f *fontSource) glyphRunes(gid uint16) []rune {
	if f == nil || f.metrics == nil || gid == 0 || gid >= f.metrics.numGlyphs {
		return nil
	}
	f.cmapOnce.Do(f.loadCmap)
	if f.cmapErr != nil || f.cmap == nil {
		return nil
	}
	if !f.deferCmapWarn {
		f.flushCmapWarnings()
	}
	return f.cmap.runesForGlyph(gid, fontGlyphRunesLimit)
}

// loadBitmaps 初始化嵌入位图目录，只缓存完整结果及确定性错误
// 入参: charge 可选预算及取消回调
// 返回: error 目录解析、预算或取消错误
func (f *fontSource) loadBitmaps(charge func(uint64) error) error {
	if err := fontBitmapWork(charge, 0); err != nil {
		return err
	}
	f.bitmapMutex.Lock()
	if f.bitmapLoaded {
		err := f.bitmapErr
		f.bitmapMutex.Unlock()
		return err
	}
	f.bitmapMutex.Unlock()
	value, err := parseFontBitmapsWithWork(f.face, uint32(f.metrics.numGlyphs), charge)
	if fontBitmapRetry(err) {
		return err
	}
	if canceled := fontBitmapWork(charge, 0); canceled != nil {
		return canceled
	}
	f.bitmapMutex.Lock()
	if !f.bitmapLoaded {
		f.bitmaps, f.bitmapErr, f.bitmapLoaded = value, err, true
	}
	err = f.bitmapErr
	f.bitmapMutex.Unlock()
	return err
}

// loadOutline 初始化轮廓访问器并检查CFF与SFNT的字形数量，不选择未知字体集中的任意字体
func (f *fontSource) loadOutline() {
	if !f.face.cff {
		_, hasGlyf := f.face.tables["glyf"]
		_, hasLoca := f.face.tables["loca"]
		if !hasGlyf && !hasLoca {
			_, hasEBLC := f.face.tables["EBLC"]
			_, hasEBDT := f.face.tables["EBDT"]
			if hasEBLC || hasEBDT {
				f.outlineErr = fmt.Errorf("%w: bitmap-only font has no scalable outline", ErrUnsupported)
				return
			}
			_, hasCBDT := f.face.tables["CBDT"]
			_, hasCBLC := f.face.tables["CBLC"]
			if hasCBDT || hasCBLC {
				f.outlineErr = fmt.Errorf("%w: CBDT/CBLC bitmap font has no scalable outline", ErrUnsupported)
				return
			}
			if _, hasSbix := f.face.tables["sbix"]; hasSbix {
				f.outlineErr = fmt.Errorf("%w: sbix bitmap font has no scalable outline", ErrUnsupported)
				return
			}
			if _, hasCFF2 := f.face.tables["CFF2"]; hasCFF2 {
				f.outlineErr = fmt.Errorf("%w: CFF2 font outline", ErrUnsupported)
				return
			}
		}
		f.trueType, f.outlineErr = parseTrueType(f.face)
		return
	}
	if _, hasCFF := f.face.tables["CFF "]; !hasCFF {
		if _, hasCFF2 := f.face.tables["CFF2"]; hasCFF2 {
			f.outlineErr = fmt.Errorf("%w: CFF2 font outline", ErrUnsupported)
			return
		}
	}
	data, err := f.face.table("CFF ")
	if err != nil {
		f.outlineErr = err
		return
	}
	set, err := parseCFFSet(data)
	if err != nil {
		f.outlineErr = err
		return
	}
	if len(set.top) != 1 {
		f.outlineErr = fmt.Errorf("%w: selecting a font from a multi-font CFF table", ErrUnsupported)
		return
	}
	f.cff, err = parseCFFFontWithOptions(set, 0, true)
	if err == nil && len(f.cff.charstrings) != int(f.metrics.numGlyphs) {
		err = fmt.Errorf("%w: CFF CharStrings count does not match maxp", ErrInvalid)
	}
	f.outlineErr = err
}

// trueTypeOriginShift 计算TrueType简单或复合字形按hmtx左侧留白及USE_MY_METRICS归一化水平原点的X轴平移量
// 入参: glyph 已解析的TrueType字形
// 返回: float64 归一化水平原点平移量, error 度量或非有限坐标错误
func (f *fontSource) trueTypeOriginShift(glyph *trueTypeGlyph) (float64, error) {
	_, bearing, err := f.metrics.horizontal(glyph.metricsGlyph)
	if err != nil {
		return 0, err
	}
	origin := Point{X: glyph.metricsBounds.X - float64(bearing)}
	if !glyph.metricsPositionKnown {
		origin = glyph.metricsTransform.Transform(origin)
	}
	if !finite1(origin.X) {
		return 0, fmt.Errorf("%w: non-finite composite metrics origin", ErrLimit)
	}
	return -origin.X, nil
}

// glyphOutlineCached 返回以水平字符原点为基准的只读共享设计单位轮廓，调用方不得修改返回的Geometry及其切片
// 入参: gid 当前物理字体面的字形编号
// 返回: *Geometry 不可变未hint的非零填充轮廓, error 轮廓、矩阵或尚未支持的绘制方式错误
func (f *fontSource) glyphOutlineCached(gid uint16) (*Geometry, error) {
	if gid >= f.metrics.numGlyphs {
		return nil, fmt.Errorf("%w: font glyph index %d", ErrInvalid, gid)
	}
	f.outlineOnce.Do(f.loadOutline)
	if f.outlineErr != nil {
		return nil, f.outlineErr
	}
	if cached, ok := f.outlineCache.get(gid); ok {
		return cached, nil
	}
	var geom Geometry
	if f.trueType != nil {
		glyph, err := f.trueType.glyphOutline(gid)
		if err != nil {
			return nil, err
		}
		x, err := f.trueTypeOriginShift(glyph)
		if err != nil {
			return nil, err
		}
		if x != 0 {
			if err := fontTransformOutline(&glyph.geometry, Matrix{A: 1, D: 1, E: x}); err != nil {
				return nil, err
			}
		}
		geom = glyph.geometry
	} else {
		if f.cff.paintType != 0 {
			return nil, fmt.Errorf("%w: CFF PaintType %g outline painting", ErrUnsupported, f.cff.paintType)
		}
		glyph, err := f.cff.glyph(gid)
		if err != nil {
			return nil, err
		}
		matrix, err := f.cff.designMatrix(gid, f.metrics.unitsPerEm)
		if err != nil {
			return nil, err
		}
		if err := fontTransformOutline(&glyph.geometry, matrix); err != nil {
			return nil, err
		}
		geom = glyph.geometry
	}
	out := &geom
	f.outlineCache.put(gid, out)
	return out, nil
}

// glyphOutline 返回以水平字符原点为基准的独立设计单位轮廓，纵轴向上且不应用页面变换或样式模拟
// 入参: gid 当前物理字体面的字形编号
// 返回: Geometry 未hint的非零填充轮廓独立副本, error 轮廓、矩阵或尚未支持的绘制方式错误
func (f *fontSource) glyphOutline(gid uint16) (Geometry, error) {
	cached, err := f.glyphOutlineCached(gid)
	if err != nil {
		return Geometry{}, err
	}
	return cloneGeometryValue(*cached), nil
}

// glyphBoldOutlineCached 按字形编号、扩张半径与容差缓存粗体向量扩张结果，返回不可变只读几何指针
// 入参: ctx 取消Context, gid 字形编号, radius 正的设计单位扩张半径, tolerance 扁平化容差, edges 剩余边数预算指针, work 剩余工作量预算指针, exact 剩余精确计算预算指针, sorted 是否按边序排序后再闭合
// 返回: *Geometry 不可变加粗轮廓, error 字形、轮廓、数值、预算或取消错误
func (f *fontSource) glyphBoldOutlineCached(ctx context.Context, gid uint16, radius, tolerance float64, edges *int, work *uint64, exact *int, sorted bool) (*Geometry, error) {
	outline, err := f.glyphOutlineCached(gid)
	if err != nil {
		return nil, err
	}
	if len(outline.Figures) == 0 {
		return outline, nil
	}
	key := boldOutlineCacheKey{gid: gid, radiusBits: math.Float64bits(radius), toleranceBits: math.Float64bits(tolerance), sorted: sorted}
	if cached, ok := f.boldOutlineCache.get(key); ok {
		return cached.geom, cached.err
	}
	options := defaultSceneRenderOptions()
	options.context = ctx
	options.tolerance = tolerance
	renderer := sceneRenderer{options: options, edges: options.edges, work: options.work, exact: rasterMaxExact}
	if edges != nil {
		renderer.edges = *edges
	}
	if work != nil {
		renderer.work = *work
	}
	if exact != nil {
		renderer.exact = *exact
	}
	region, err := renderer.bold(outline, radius, IdentityMatrix(), true)
	if edges != nil {
		*edges = max(0, renderer.edges)
	}
	if work != nil {
		*work = renderer.work
	}
	if exact != nil {
		*exact = max(0, renderer.exact)
	}
	if err != nil {
		if !fontBitmapRetry(err) && ctx.Err() == nil {
			f.boldOutlineCache.put(key, cachedBoldResult{err: err})
		}
		return nil, err
	}
	if sorted {
		slices.SortFunc(region.edges, func(a, b geometryEdge) int {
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
		})
	}
	geom, err := edgesToClosedGeometryContext(ctx, region.edges, false)
	if err != nil {
		if !fontBitmapRetry(err) && ctx.Err() == nil {
			f.boldOutlineCache.put(key, cachedBoldResult{err: err})
		}
		return nil, err
	}
	f.boldOutlineCache.put(key, cachedBoldResult{geom: geom})
	return geom, nil
}

// glyphBoldOutline 对指定字形的设计单位轮廓执行粗体向量扩张并返回非零填充闭合几何
// 入参: gid 字形编号, radius 正的设计单位扩张半径
// 返回: Geometry 独立加粗矢量轮廓, error 字形、轮廓、数值或预算错误
func (f *fontSource) glyphBoldOutline(gid uint16, radius float64) (Geometry, error) {
	tolerance := min(max(0.25, float64(f.metrics.unitsPerEm)/256), max(0.25, radius/2))
	cached, err := f.glyphBoldOutlineCached(context.Background(), gid, radius, tolerance, nil, nil, nil, true)
	if err != nil {
		return Geometry{}, err
	}
	return cloneGeometryValue(*cached), nil
}

// glyphBitmapOutline 按请求尺寸与书写方向解码指定位图字形，并将非零像素行程导出为UnitsPerEm设计单位闭合几何
// 入参: gid 字形编号, ppem 请求像素字号，0表示最大默认strike, vertical 是否采用竖排方向
// 返回: *Geometry 设计单位闭合矢量几何，空字形返回空Geometry, error 索引、缺位图表、度量或解码错误
func (f *fontSource) glyphBitmapOutline(gid uint16, ppem uint16, vertical bool) (*Geometry, error) {
	if gid >= f.metrics.numGlyphs {
		return nil, fmt.Errorf("%w: font glyph index %d", ErrInvalid, gid)
	}
	selection, err := f.selectBitmapOutlineStrike(ppem, vertical)
	if err != nil {
		return nil, err
	}
	decoder := fontBitmapDecode{
		font:       f.bitmaps,
		strike:     &f.bitmaps.strikes[selection.strike],
		path:       make(map[uint16]bool),
		cache:      make(map[uint16]fontBitmapDecoded),
		components: fontBitmapMaxComponents,
		pixels:     fontBitmapMaxPixels,
	}
	decoded, present, err := decoder.decode(gid)
	if err != nil {
		return nil, err
	}
	if !present || decoded.mask == nil || decoded.mask.Rect.Empty() || decoded.metrics.width == 0 || decoded.metrics.height == 0 {
		return &Geometry{}, nil
	}
	metrics := decoded.metrics
	axis := metrics.horizontal
	useVertical := vertical && metrics.hasVertical
	if useVertical {
		axis = metrics.vertical
	} else if !metrics.hasHorizontal {
		return nil, fmt.Errorf("%w: bitmap glyph has no horizontal bearing", ErrUnsupported)
	}
	unitsX := float64(f.metrics.unitsPerEm) / float64(selection.ppemX)
	unitsY := float64(f.metrics.unitsPerEm) / float64(selection.ppemY)
	bearingX := math.Round(float64(axis.bearingX) * selection.scaleX)
	bearingY := math.Round(float64(axis.bearingY) * selection.scaleY)
	var originOffset Point
	if useVertical {
		bearingY = -bearingY
		var top float64
		if f.metrics.needsGlyphYMax() {
			yMax, yErr := f.glyphYMax(gid)
			if yErr == nil {
				top = yMax
			} else if errors.Is(yErr, ErrUnsupported) {
				top, yErr = f.bitmapGlyphTop(metrics, selection)
				if yErr != nil {
					return nil, yErr
				}
			} else {
				return nil, yErr
			}
		}
		vOrigin, vErr := f.metrics.verticalOrigin(gid, top)
		if vErr != nil {
			return nil, vErr
		}
		originOffset = vOrigin
	}
	designX := func(px int) float64 {
		return originOffset.X + (bearingX+float64(px)*selection.scaleX)*unitsX
	}
	designY := func(py int) float64 {
		return originOffset.Y + (bearingY-float64(py)*selection.scaleY)*unitsY
	}
	return fontBitmapMaskToGeometry(decoded.mask, designX, designY)
}

// bitmapGlyphTop 根据位图字形度量与选中strike换算设计单位顶部纵坐标，供纯位图竖排原点计算复用
// 入参: metrics 位图字形原始度量, selection 已选中的位图strike与缩放参数
// 返回: float64 设计单位顶部纵坐标, error 缺少定位度量错误
func (f *fontSource) bitmapGlyphTop(metrics fontBitmapMetrics, selection fontBitmapSelection) (float64, error) {
	unitsY := float64(f.metrics.unitsPerEm) / float64(selection.ppemY)
	if metrics.hasHorizontal {
		return math.Round(float64(metrics.horizontal.bearingY)*selection.scaleY) * unitsY, nil
	}
	if metrics.hasVertical {
		ascender := float64(f.metrics.hhea.ascender)
		if f.metrics.os2 != nil && (f.metrics.os2.typoAscender != 0 || f.metrics.os2.typoDescender != 0) {
			ascender = float64(f.metrics.os2.typoAscender)
		}
		return ascender - math.Round(float64(metrics.vertical.bearingY)*selection.scaleY)*unitsY, nil
	}
	return 0, fmt.Errorf("%w: bitmap glyph has no positioning metrics", ErrUnsupported)
}

// bitmapGlyphYMax 在纯位图字体中按竖排优先strike读取指定字形的设计单位顶部纵坐标
// 入参: gid 字形编号
// 返回: float64 设计单位顶部纵坐标，空或缺失字形返回零, error strike、度量或位图解码错误
func (f *fontSource) bitmapGlyphYMax(gid uint16) (float64, error) {
	selection, err := f.selectBitmapOutlineStrike(0, true)
	if err != nil {
		return 0, err
	}
	decoder := fontBitmapDecode{
		font:       f.bitmaps,
		strike:     &f.bitmaps.strikes[selection.strike],
		path:       make(map[uint16]bool),
		cache:      make(map[uint16]fontBitmapDecoded),
		components: fontBitmapMaxComponents,
		pixels:     fontBitmapMaxPixels,
	}
	decoded, present, err := decoder.decode(gid)
	if err != nil || !present || decoded.mask == nil || decoded.mask.Rect.Empty() || decoded.metrics.width == 0 || decoded.metrics.height == 0 {
		return 0, err
	}
	return f.bitmapGlyphTop(decoded.metrics, selection)
}

// selectBitmapOutlineStrike 按ppem与方向选择最佳位图strike，ppem为0选最大分辨率，否则精确优先、最近回退
// 入参: ppem 请求像素字号，0表示最大默认strike, vertical 是否竖排方向
// 返回: fontBitmapSelection 选中的strike与缩放信息, error 缺位图表或strike选择错误
func (f *fontSource) selectBitmapOutlineStrike(ppem uint16, vertical bool) (fontBitmapSelection, error) {
	selection, present, err := f.selectBitmapStrikeNearest(float64(ppem), float64(ppem), vertical, nil)
	if err != nil {
		return fontBitmapSelection{}, err
	}
	if !present {
		if f.bitmaps == nil || len(f.bitmaps.strikes) == 0 {
			return fontBitmapSelection{}, fmt.Errorf("%w: font has no embedded bitmaps", ErrUnsupported)
		}
		return fontBitmapSelection{}, fmt.Errorf("%w: no matching bitmap strike", ErrUnsupported)
	}
	return selection, nil
}

// selectBitmapStrikeNearest 优先匹配精确或EBSC代用strike，未命中时按方向优先原则选择欧氏距离最近或最大分辨率的可用strike
// 当targetX与targetY均为零时选择最大面积strike；正有限目标若近似整数且在1至255范围内优先尝试精确及EBSC代用匹配
// 入参: targetX 目标横轴像素字号, targetY 目标纵轴像素字号, vertical 是否竖排方向, charge 可选预算及取消回调
// 返回: fontBitmapSelection 选中的strike与缩放信息, bool 是否找到可用strike, error 参数、目录、预算或取消错误
func (f *fontSource) selectBitmapStrikeNearest(targetX, targetY float64, vertical bool, charge func(uint64) error) (fontBitmapSelection, bool, error) {
	if f == nil || f.metrics == nil || !finite2(targetX, targetY) || targetX < 0 || targetY < 0 || (targetX == 0) != (targetY == 0) {
		return fontBitmapSelection{}, false, fmt.Errorf("%w: bitmap source or target ppem", ErrInvalid)
	}
	if targetX > 0 {
		px, py := math.Round(targetX), math.Round(targetY)
		if px >= 1 && py >= 1 && px <= 255 && py <= 255 && math.Abs(targetX-px) <= 1e-9 && math.Abs(targetY-py) <= 1e-9 {
			selection, present, err := f.selectBitmapStrikeWithWork(uint16(px), uint16(py), vertical, charge)
			if err != nil || present {
				return selection, present, err
			}
		}
	}
	if err := f.loadBitmaps(charge); err != nil {
		return fontBitmapSelection{}, false, err
	}
	if f.bitmaps == nil || len(f.bitmaps.strikes) == 0 {
		return fontBitmapSelection{}, false, nil
	}
	if err := fontBitmapWork(charge, uint64(len(f.bitmaps.strikes))); err != nil {
		return fontBitmapSelection{}, false, err
	}
	wantFlag := uint8(fontBitmapFlagHorizontal)
	if vertical {
		wantFlag = fontBitmapFlagVertical
	}
	best := -1
	bestDist := math.Inf(1)
	bestArea, bestEdge := -1, -1
	for _, matchDirection := range []bool{true, false} {
		for i, candidate := range f.bitmaps.strikes {
			if candidate.ppemX == 0 || candidate.ppemY == 0 {
				continue
			}
			if matchDirection && candidate.flags&wantFlag == 0 {
				continue
			}
			if targetX == 0 {
				area := int(candidate.ppemX) * int(candidate.ppemY)
				edge := max(int(candidate.ppemX), int(candidate.ppemY))
				if best < 0 || area > bestArea || area == bestArea && edge > bestEdge {
					best, bestArea, bestEdge = i, area, edge
				}
				continue
			}
			dist := fastHypot(float64(candidate.ppemX)-targetX, float64(candidate.ppemY)-targetY)
			if best < 0 || dist < bestDist {
				best, bestDist = i, dist
			}
		}
		if best >= 0 {
			break
		}
	}
	if best < 0 {
		return fontBitmapSelection{}, false, nil
	}
	strike := f.bitmaps.strikes[best]
	return fontBitmapSelection{strike: best, ppemX: strike.ppemX, ppemY: strike.ppemY, scaleX: 1, scaleY: 1}, true, nil
}

// glyphDesignBox 读取字形在设计单位坐标系（Y轴向上）下的墨迹边界框，空字形返回false
// 入参: gid 字形编号
// 返回: Rect 设计单位墨迹边界框, bool 字形是否包含非空轮廓, error 轮廓或范围错误
func (f *fontSource) glyphDesignBox(gid uint16) (Rect, bool, error) {
	if gid >= f.metrics.numGlyphs {
		return Rect{}, false, fmt.Errorf("%w: font glyph index %d", ErrInvalid, gid)
	}
	f.outlineOnce.Do(f.loadOutline)
	if f.outlineErr != nil {
		return Rect{}, false, f.outlineErr
	}
	if f.trueType != nil {
		start, end := f.trueType.locations[gid], f.trueType.locations[int(gid)+1]
		if start == end {
			return Rect{}, false, nil
		}
		if end-start < 10 {
			return Rect{}, false, fmt.Errorf("%w: truncated TrueType glyph header", ErrInvalid)
		}
		contours := int16(binary.BigEndian.Uint16(f.trueType.glyf[start:]))
		xMin := float64(int16(binary.BigEndian.Uint16(f.trueType.glyf[start+2:])))
		yMin := float64(int16(binary.BigEndian.Uint16(f.trueType.glyf[start+4:])))
		xMax := float64(int16(binary.BigEndian.Uint16(f.trueType.glyf[start+6:])))
		yMax := float64(int16(binary.BigEndian.Uint16(f.trueType.glyf[start+8:])))
		if xMin > xMax || yMin > yMax {
			return Rect{}, false, fmt.Errorf("%w: invalid TrueType glyph bounds", ErrInvalid)
		}
		if contours < 0 {
			glyph, err := f.trueType.load(gid, &trueTypeBudget{})
			if err != nil {
				return Rect{}, false, err
			}
			if len(glyph.endPoints) == 0 {
				return Rect{}, false, nil
			}
			shiftX, err := f.trueTypeOriginShift(glyph)
			if err != nil {
				return Rect{}, false, err
			}
			x := glyph.bounds.X + shiftX
			if !finite1(x) {
				return Rect{}, false, fmt.Errorf("%w: non-finite composite glyph bounds", ErrLimit)
			}
			return Rect{X: x, Y: glyph.bounds.Y, Width: glyph.bounds.Width, Height: glyph.bounds.Height}, true, nil
		}
		if contours == 0 {
			return Rect{}, false, nil
		}
		_, bearing, err := f.metrics.horizontal(gid)
		if err != nil {
			return Rect{}, false, err
		}
		return Rect{X: float64(bearing), Y: yMin, Width: xMax - xMin, Height: yMax - yMin}, true, nil
	}
	cached, err := f.glyphOutlineCached(gid)
	if err != nil {
		return Rect{}, false, err
	}
	allNonEmpty := true
	nonEmptyCount := 0
	for i := range cached.Figures {
		if len(cached.Figures[i].Segments) == 0 {
			allNonEmpty = false
		} else {
			nonEmptyCount++
		}
	}
	if nonEmptyCount == 0 {
		return Rect{}, false, nil
	}
	target := cached
	if !allNonEmpty {
		filtered := make([]GeometryFigure, 0, nonEmptyCount)
		for _, figure := range cached.Figures {
			if len(figure.Segments) != 0 {
				filtered = append(filtered, figure)
			}
		}
		copyGeom := Geometry{FillRule: cached.FillRule, Figures: filtered}
		target = &copyGeom
	}
	bounds, err := target.Bounds()
	if err != nil {
		return Rect{}, false, err
	}
	return bounds, true, nil
}

// glyphYMax 读取TrueType声明上边界或计算CFF曲线的实际设计单位上边界
// 入参: gid 字形编号
// 返回: float64 纵轴向上的最大坐标，空字形返回零, error 轮廓或范围错误
func (f *fontSource) glyphYMax(gid uint16) (float64, error) {
	box, ok, err := f.glyphDesignBox(gid)
	if err != nil || !ok {
		return 0, err
	}
	return box.Y + box.Height, nil
}

// selectBitmapStrikeWithWork 按书写方向标志在索引和缩放目录初始化时执行预算及取消检查
// 入参: ppemX 横轴请求尺寸, ppemY 竖轴请求尺寸, vertical 是否竖排方向, charge 可选预算及取消回调
// 返回: fontBitmapSelection 原始选择结果, bool 是否匹配, error 请求、目录、预算或取消错误
func (f *fontSource) selectBitmapStrikeWithWork(ppemX, ppemY uint16, vertical bool, charge func(uint64) error) (fontBitmapSelection, bool, error) {
	if f == nil || f.metrics == nil || ppemX == 0 || ppemY == 0 {
		return fontBitmapSelection{}, false, fmt.Errorf("%w: bitmap source or request size", ErrInvalid)
	}
	if ppemX > 255 || ppemY > 255 {
		return fontBitmapSelection{}, false, nil
	}
	if err := f.loadBitmaps(charge); err != nil {
		return fontBitmapSelection{}, false, err
	}
	var work uint64
	if f.bitmaps != nil {
		work = uint64(len(f.bitmaps.strikes))
	}
	if err := fontBitmapWork(charge, work); err != nil {
		return fontBitmapSelection{}, false, err
	}
	selection, present, err := f.bitmaps.selectStrike(nil, ppemX, ppemY, vertical)
	if err != nil || present {
		return selection, present, err
	}
	scales, err := f.bitmapScale.load(f.face, charge)
	if err != nil {
		return fontBitmapSelection{}, false, err
	}
	if err := fontBitmapWork(charge, work*2); err != nil {
		return fontBitmapSelection{}, false, err
	}
	return f.bitmaps.selectStrike(scales, ppemX, ppemY, vertical)
}

// runesForGlyph 针对单个目标字形按需扫描选中的cmap子表并返回有界升序去重Unicode码点列表
// 入参: target 目标非零字形编号, limit 返回码点条数上限
// 返回: []rune 升序去重Unicode码点列表，无匹配时返回nil
func (c *fontCmap) runesForGlyph(target uint16, limit int) []rune {
	if c == nil || len(c.data) < 2 || c.numGlyphs == 0 || target == 0 || uint32(target) >= c.numGlyphs || limit <= 0 {
		return nil
	}
	var result []rune
	collectLimit := limit
	if c.platform == 3 && c.encoding == 0 {
		collectLimit = limit * 2
	}
	add := func(r rune) bool {
		if !utf8.ValidRune(r) {
			return true
		}
		result = append(result, r)
		return len(result) < collectLimit
	}
	switch {
	case c.platform == 3 && c.encoding >= 2 && c.encoding <= 5:
		done := false
		for r := rune(0); r < 0x80 && !done; r++ {
			if c.lookup(uint32(r)) == target && !add(r) {
				done = true
			}
		}
		for _, rg := range fontCmapLegacyTables[c.encoding-2].load() {
			if done {
				break
			}
			for u := uint32(rg.first); u <= uint32(rg.last); u++ {
				if c.lookup(uint32(rg.code)+(u-uint32(rg.first))) == target && !add(rune(u)) {
					done = true
					break
				}
			}
		}
	case c.platform == 1 && c.encoding == 0:
		for code := uint32(0); code < 256; code++ {
			if c.lookup(code) != target {
				continue
			}
			r := rune(code)
			if code >= 0x80 {
				r = fontCmapMacRoman[code-0x80]
			}
			if !add(r) {
				break
			}
		}
	case c.platform == 0 || c.platform == 3 && (c.encoding == 0 || c.encoding == 1 || c.encoding == 10):
		symbol := c.platform == 3 && c.encoding == 0
		emit := func(code uint32) bool {
			if c.format == 8 && !symbol {
				if code <= 0xffff {
					if !c.is32(0) && !c.is32(code) {
						return add(rune(code))
					}
					return true
				}
				if c.is32(code >> 16) {
					r := utf16.DecodeRune(rune(code>>16), rune(code&0xffff))
					if r != utf8.RuneError && r > 0xffff {
						return add(r)
					}
				}
				return true
			}
			if code <= utf8.MaxRune {
				if !add(rune(code)) {
					return false
				}
			}
			if symbol && code >= 0xf020 && code <= 0xf0ff && c.lookup(code-0xf000) == 0 {
				if !add(rune(code - 0xf000)) {
					return false
				}
			}
			return true
		}
		c.walkMappingsForGlyph(target, emit, c.format == 8 && !symbol)
	}
	if len(result) == 0 {
		return nil
	}
	slices.Sort(result)
	result = slices.Compact(result)
	if len(result) > limit {
		result = result[:limit]
	}
	return result
}

// walkMappingsForGlyph 按子表原生结构定向扫描映射到目标字形编号的编码，避免Format 13全范围展开
// 入参: target 目标非零字形编号, emit 编码回调返回false时终止扫描, utf16Pairs 是否解析Format 8代理对
func (c *fontCmap) walkMappingsForGlyph(target uint16, emit func(uint32) bool, utf16Pairs bool) {
	d := c.data
	switch c.format {
	case 0:
		for code := uint32(0); code < 256; code++ {
			if uint16(d[6+code]) == target && !emit(code) {
				return
			}
		}
	case 2:
		for hi := uint32(0); hi < 256; hi++ {
			key := uint32(binary.BigEndian.Uint16(d[6+2*hi:]))
			if key == 0 {
				if c.lookup(hi) == target && !emit(hi) {
					return
				}
				continue
			}
			pos := 518 + key
			first := uint32(binary.BigEndian.Uint16(d[pos:]))
			count := uint32(binary.BigEndian.Uint16(d[pos+2:]))
			delta := binary.BigEndian.Uint16(d[pos+4:])
			offset := uint32(binary.BigEndian.Uint16(d[pos+6:]))
			for i := uint32(0); i < count; i++ {
				gid := binary.BigEndian.Uint16(d[pos+6+offset+2*i:])
				if gid != 0 {
					gid += delta
					if gid == target && !emit((hi<<8)|(first+i)) {
						return
					}
				}
			}
		}
	case 4:
		for i := uint32(0); i < c.count; i++ {
			end := uint32(binary.BigEndian.Uint16(d[14+2*i:]))
			start := uint32(binary.BigEndian.Uint16(d[16+2*c.count+2*i:]))
			delta := binary.BigEndian.Uint16(d[16+4*c.count+2*i:])
			word := 16 + 6*c.count + 2*i
			offset := uint32(binary.BigEndian.Uint16(d[word:]))
			if offset == 0 {
				code := uint32(target - delta)
				if code >= start && code <= end && !emit(code) {
					return
				}
				continue
			}
			for code := start; code <= end; code++ {
				gid := binary.BigEndian.Uint16(d[word+offset+2*(code-start):])
				if gid != 0 {
					gid += delta
					if gid == target && !emit(code) {
						return
					}
				}
			}
		}
	case 6, 10:
		var start uint32
		if c.format == 6 {
			start = uint32(binary.BigEndian.Uint16(d[6:]))
		} else {
			start = binary.BigEndian.Uint32(d[12:])
		}
		for i := uint32(0); i < c.count; i++ {
			code := uint64(start) + uint64(i)
			if code > utf8.MaxRune {
				break
			}
			if binary.BigEndian.Uint16(d[uint64(c.arrayOffset)+2*uint64(i):]) == target && !emit(uint32(code)) {
				return
			}
		}
	case 8, 12, 13:
		target32 := uint32(target)
		for i := uint32(0); i < c.count; i++ {
			pos := uint64(c.arrayOffset) + 12*uint64(i)
			start := binary.BigEndian.Uint32(d[pos:])
			end := binary.BigEndian.Uint32(d[pos+4:])
			base := binary.BigEndian.Uint32(d[pos+8:])
			if c.format == 13 {
				if base != target32 {
					continue
				}
				if start > utf8.MaxRune {
					break
				}
				last := min(end, uint32(utf8.MaxRune))
				for code := start; code <= last; code++ {
					if code >= 0xd800 && code <= 0xdfff {
						code = 0xdfff
						continue
					}
					if !emit(code) {
						return
					}
				}
				continue
			}
			if target32 < base || uint64(target32)-uint64(base) > uint64(end)-uint64(start) {
				continue
			}
			code := start + (target32 - base)
			if c.format == 8 && utf16Pairs {
				if code <= 0xffff || (code >= 0xd800dc00 && code <= 0xdbffdfff && c.is32(code>>16)) {
					if !emit(code) {
						return
					}
				}
				continue
			}
			if code <= utf8.MaxRune && !(code >= 0xd800 && code <= 0xdfff) && !emit(code) {
				return
			}
		}
	}
}

// get 从有界轮廓缓存读取只读字形几何指针，低GID优先命中无锁原子快路径
// 入参: gid 字形编号
// 返回: *Geometry 只读几何指针, bool 是否命中
func (c *fontOutlineCache) get(gid uint16) (*Geometry, bool) {
	if int(gid) < fontOutlineFastSlots {
		if geom := c.fast[gid].Load(); geom != nil {
			return geom, true
		}
	}
	shard := &c.shards[gid&(fontOutlineCacheShards-1)]
	shard.mu.RLock()
	geom, ok := shard.items[gid]
	shard.mu.RUnlock()
	return geom, ok
}

// put 将不可变字形几何写入分片有界缓存，超出分片条目或字节上限时按先入先出淘汰旧项
// 入参: gid 字形编号, geom 不可变几何指针
func (c *fontOutlineCache) put(gid uint16, geom *Geometry) {
	const shardMaxEntries = fontOutlineCacheMaxEntries / fontOutlineCacheShards
	const shardMaxBytes = fontOutlineCacheMaxBytes / fontOutlineCacheShards
	cost := geometryMemBytes(geom)
	if cost > shardMaxBytes {
		return
	}
	shard := &c.shards[gid&(fontOutlineCacheShards-1)]
	shard.mu.Lock()
	defer shard.mu.Unlock()
	if _, exists := shard.items[gid]; exists {
		return
	}
	if shard.items == nil {
		shard.items = make(map[uint16]*Geometry, 16)
		shard.sizes = make(map[uint16]int64, 16)
	}
	for len(shard.order) > 0 && (len(shard.items) >= shardMaxEntries || shard.bytes+cost > shardMaxBytes) {
		evict := shard.order[0]
		shard.order = shard.order[1:]
		delete(shard.items, evict)
		shard.bytes -= shard.sizes[evict]
		delete(shard.sizes, evict)
		if int(evict) < fontOutlineFastSlots {
			c.fast[evict].Store(nil)
		}
	}
	shard.items[gid] = geom
	shard.sizes[gid] = cost
	shard.order = append(shard.order, gid)
	shard.bytes += cost
	if int(gid) < fontOutlineFastSlots && geom != nil {
		c.fast[gid].Store(geom)
	}
}

// get 从16分片有界粗体轮廓缓存读取只读加粗结果或确定性错误
// 入参: key 粗体轮廓缓存键
// 返回: cachedBoldResult 缓存结果, bool 是否命中
func (c *fontBoldOutlineCache) get(key boldOutlineCacheKey) (cachedBoldResult, bool) {
	shard := &c.shards[key.gid&(fontOutlineCacheShards-1)]
	shard.mu.RLock()
	res, ok := shard.items[key]
	shard.mu.RUnlock()
	return res, ok
}

// put 将粗体扩张结果或确定性错误写入16分片有界缓存，超出分片条目或字节上限时按先入先出淘汰旧项
// 入参: key 粗体轮廓缓存键, res 只读结果或确定性错误
func (c *fontBoldOutlineCache) put(key boldOutlineCacheKey, res cachedBoldResult) {
	const shardMaxEntries = fontBoldOutlineCacheMaxEntries / fontOutlineCacheShards
	const shardMaxBytes = fontBoldOutlineCacheMaxBytes / fontOutlineCacheShards
	cost := geometryMemBytes(res.geom)
	if cost > shardMaxBytes {
		return
	}
	shard := &c.shards[key.gid&(fontOutlineCacheShards-1)]
	shard.mu.Lock()
	defer shard.mu.Unlock()
	if _, exists := shard.items[key]; exists {
		return
	}
	if shard.items == nil {
		shard.items = make(map[boldOutlineCacheKey]cachedBoldResult, 8)
		shard.sizes = make(map[boldOutlineCacheKey]int64, 8)
	}
	for len(shard.order) > 0 && (len(shard.items) >= shardMaxEntries || shard.bytes+cost > shardMaxBytes) {
		evict := shard.order[0]
		shard.order = shard.order[1:]
		delete(shard.items, evict)
		shard.bytes -= shard.sizes[evict]
		delete(shard.sizes, evict)
	}
	shard.items[key] = res
	shard.sizes[key] = cost
	shard.order = append(shard.order, key)
	shard.bytes += cost
}

// get 从16分片有界字形平坦化边集缓存读取零平移相对边集
// 入参: key 平坦化边集缓存键
// 返回: cachedFlatGlyphEdges 相对边集结果, bool 是否命中
func (c *fontFlatEdgeCache) get(key glyphFlatEdgeKey) (cachedFlatGlyphEdges, bool) {
	shard := &c.shards[key.gid&(fontOutlineCacheShards-1)]
	shard.mu.RLock()
	res, ok := shard.items[key]
	shard.mu.RUnlock()
	return res, ok
}

// put 将零平移字形平坦化相对边集写入16分片有界缓存，超限时按先入先出淘汰旧项
// 入参: key 平坦化边集缓存键, res 只读相对边集结果
func (c *fontFlatEdgeCache) put(key glyphFlatEdgeKey, res cachedFlatGlyphEdges) {
	const shardMaxEntries = fontFlatEdgeCacheMaxEntries / fontOutlineCacheShards
	const shardMaxBytes = fontFlatEdgeCacheMaxBytes / fontOutlineCacheShards
	cost := int64(len(res.edges))*32 + 128
	if cost > shardMaxBytes {
		return
	}
	shard := &c.shards[key.gid&(fontOutlineCacheShards-1)]
	shard.mu.Lock()
	defer shard.mu.Unlock()
	if _, exists := shard.items[key]; exists {
		return
	}
	if shard.items == nil {
		shard.items = make(map[glyphFlatEdgeKey]cachedFlatGlyphEdges, 16)
	}
	for len(shard.order) > 0 && (len(shard.items) >= shardMaxEntries || shard.bytes+cost > shardMaxBytes) {
		evict := shard.order[0]
		shard.order = shard.order[1:]
		if ev, ok := shard.items[evict]; ok {
			shard.bytes -= int64(len(ev.edges))*32 + 128
			delete(shard.items, evict)
		}
	}
	shard.items[key] = res
	shard.order = append(shard.order, key)
	shard.bytes += cost
}

// load 有界初始化EBSC，完整结果和确定性错误由互斥锁保护
// 入参: face 只读字体面, charge 可选预算及取消回调
// 返回: *fontBitmapScales 缩放目录或nil, error 目录、预算或取消错误
func (s *fontSourceBitmapScale) load(face *fontFace, charge func(uint64) error) (*fontBitmapScales, error) {
	if err := fontBitmapWork(charge, 0); err != nil {
		return nil, err
	}
	s.mutex.Lock()
	if s.loaded {
		value, err := s.scales, s.err
		s.mutex.Unlock()
		return value, err
	}
	s.mutex.Unlock()
	value, err := parseFontBitmapScalesWithWork(face, charge)
	if fontBitmapRetry(err) {
		return nil, err
	}
	if canceled := fontBitmapWork(charge, 0); canceled != nil {
		return nil, canceled
	}
	s.mutex.Lock()
	if !s.loaded {
		s.scales, s.err, s.loaded = value, err, true
	}
	value, err = s.scales, s.err
	s.mutex.Unlock()
	return value, err
}

// glyph 展开TrueType简单或复合字形，返回独立设计单位轮廓、原始声明边界及独立指令副本
// 入参: gid 字形索引
// 返回: *trueTypeGlyph y向上的NonZero轮廓, error 结构错误或资源上限错误
func (f *trueTypeFont) glyph(gid uint16) (*trueTypeGlyph, error) {
	g, err := f.glyphOutline(gid)
	if err != nil {
		return nil, err
	}
	g.instructions = append([]byte(nil), g.instructions...)
	return g, nil
}

// glyphOutline 仅抽取TrueType简单或复合字形的设计单位轮廓与边界，跳过hinting指令切片克隆
// 入参: gid 字形索引
// 返回: *trueTypeGlyph y向上的NonZero轮廓, error 结构错误或资源上限错误
func (f *trueTypeFont) glyphOutline(gid uint16) (*trueTypeGlyph, error) {
	if f == nil || gid >= f.numGlyphs {
		return nil, fmt.Errorf("%w: TrueType glyph index %d", ErrInvalid, gid)
	}
	g, err := f.load(gid, &trueTypeBudget{})
	if err != nil {
		return nil, err
	}
	g.geometry = trueTypeGeometry(g.points, g.endPoints)
	return g, nil
}

// load 递归读取字形并保留控制点编号，所有展开过程共享资源预算
// 入参: gid 字形索引, budget 本次调用的资源预算
// 返回: *trueTypeGlyph 尚未转换几何的字形, error 结构或资源错误
func (f *trueTypeFont) load(gid uint16, budget *trueTypeBudget) (*trueTypeGlyph, error) {
	if err := budget.charge(1); err != nil {
		return nil, err
	}
	if gid >= f.numGlyphs {
		return nil, fmt.Errorf("%w: component glyph index %d", ErrInvalid, gid)
	}
	for _, ancestor := range budget.path {
		if ancestor == gid {
			return nil, fmt.Errorf("%w: cyclic TrueType component %d", ErrInvalid, gid)
		}
	}
	if len(budget.path) > trueTypeMaxDepth {
		return nil, fmt.Errorf("%w: TrueType component depth exceeds %d", ErrLimit, trueTypeMaxDepth)
	}
	budget.path = append(budget.path, gid)
	defer func() { budget.path = budget.path[:len(budget.path)-1] }()
	start, end := f.locations[int(gid)], f.locations[int(gid)+1]
	g := &trueTypeGlyph{metricsGlyph: gid, metricsTransform: IdentityMatrix(), metricsPositionKnown: true}
	if start == end {
		return g, nil
	}
	r := &trueTypeCursor{data: f.glyf[start:end]}
	contours := int(int16(r.word()))
	xMin, yMin := int16(r.word()), int16(r.word())
	xMax, yMax := int16(r.word()), int16(r.word())
	if r.err != nil {
		return nil, r.err
	}
	if xMin > xMax || yMin > yMax {
		return nil, fmt.Errorf("%w: inverted glyf bounds for glyph %d", ErrInvalid, gid)
	}
	g.bounds = Rect{X: float64(xMin), Y: float64(yMin), Width: float64(int32(xMax) - int32(xMin)), Height: float64(int32(yMax) - int32(yMin))}
	g.metricsBounds = g.bounds
	var err error
	if contours >= 0 {
		err = g.readSimple(r, contours, budget)
	} else {
		err = f.readComposite(g, r, budget)
	}
	if err != nil {
		return nil, fmt.Errorf("TrueType glyph %d: %w", gid, err)
	}
	return g, nil
}

// readComposite 展开组件、应用线性变换并按偏移或原始编号控制点定位
// 入参: g 正在构造的父字形, r 字形数据读取器, budget 资源预算
// 返回: error 结构或资源错误
func (f *trueTypeFont) readComposite(g *trueTypeGlyph, r *trueTypeCursor, budget *trueTypeBudget) error {
	hasInstructions := false
	for {
		component := trueTypeComponent{flags: r.word(), glyph: r.word(), transform: IdentityMatrix()}
		flags := component.flags
		if flags&1 != 0 {
			component.argument1, component.argument2 = int(r.word()), int(r.word())
			if flags&2 != 0 {
				component.argument1, component.argument2 = int(int16(component.argument1)), int(int16(component.argument2))
			}
		} else {
			component.argument1, component.argument2 = int(r.byte()), int(r.byte())
			if flags&2 != 0 {
				component.argument1, component.argument2 = int(int8(component.argument1)), int(int8(component.argument2))
			}
		}
		transformFlags := flags & (8 | 64 | 128)
		if transformFlags != 0 && transformFlags&(transformFlags-1) != 0 {
			return fmt.Errorf("%w: conflicting component transform flags", ErrInvalid)
		}
		m := &component.transform
		switch transformFlags {
		case 8:
			m.A = float64(int16(r.word())) / 16384
			m.D = m.A
		case 64:
			m.A, m.D = float64(int16(r.word()))/16384, float64(int16(r.word()))/16384
		case 128:
			m.A, m.B = float64(int16(r.word()))/16384, float64(int16(r.word()))/16384
			m.C, m.D = float64(int16(r.word()))/16384, float64(int16(r.word()))/16384
		}
		if r.err != nil {
			return r.err
		}
		budget.components++
		if err := budget.charge(1); err != nil {
			return err
		}
		if budget.components > trueTypeMaxComponents {
			return fmt.Errorf("%w: TrueType component expansion exceeds %d", ErrLimit, trueTypeMaxComponents)
		}
		child, err := f.load(component.glyph, budget)
		if err != nil {
			return err
		}
		if flags&2 != 0 {
			offset := Point{X: float64(component.argument1), Y: float64(component.argument2)}
			if flags&0x1800 == 0x0800 {
				offset = m.Transform(offset)
			}
			m.E, m.F = offset.X, offset.Y
		} else {
			if len(g.components) == 0 {
				return fmt.Errorf("%w: first component requires XY placement", ErrInvalid)
			}
			if component.argument1 >= len(g.points)+4 || component.argument2 >= len(child.points)+4 {
				return fmt.Errorf("%w: component attachment point out of range", ErrInvalid)
			}
			parentPoint, err := f.attachmentPoint(g, component.argument1, budget)
			if err != nil {
				return err
			}
			childPoint, err := f.attachmentPoint(child, component.argument2, budget)
			if err != nil {
				return err
			}
			childPoint = m.Transform(childPoint)
			m.E, m.F = parentPoint.X-childPoint.X, parentPoint.Y-childPoint.Y
		}
		if err := budget.reserve(len(child.points), len(child.endPoints)); err != nil {
			return err
		}
		base := len(g.points)
		for _, point := range child.points {
			point.point = m.Transform(point.point)
			if !finite2(point.point.X, point.point.Y) {
				return fmt.Errorf("%w: non-finite composite point", ErrLimit)
			}
			g.points = append(g.points, point)
		}
		for _, end := range child.endPoints {
			g.endPoints = append(g.endPoints, base+end)
		}
		if flags&0x200 != 0 {
			g.metricsGlyph = child.metricsGlyph
			g.metricsBounds = child.metricsBounds
			g.metricsTransform = m.Mul(child.metricsTransform)
			if !finite6(g.metricsTransform.A, g.metricsTransform.B, g.metricsTransform.C, g.metricsTransform.D, g.metricsTransform.E, g.metricsTransform.F) {
				return fmt.Errorf("%w: non-finite composite metrics transform", ErrLimit)
			}
			g.metricsPositionKnown = child.metricsPositionKnown && *m == IdentityMatrix()
		}
		g.components = append(g.components, component)
		hasInstructions = hasInstructions || flags&0x100 != 0
		if flags&0x20 == 0 {
			break
		}
	}
	if hasInstructions {
		length := int(r.word())
		g.instructions = r.take(length)
	}
	return r.err
}

// attachmentPoint 返回原始控制点编号对应的轮廓点或未hint的水平phantom附着点
// 入参: g 当前字形或部分构造的父字形, index 点号, budget 本次调用的度量解析缓存
// 返回: Point 设计单位附着点, error 结构错误或尚未支持的phantom定位
func (f *trueTypeFont) attachmentPoint(g *trueTypeGlyph, index int, budget *trueTypeBudget) (Point, error) {
	if index < 0 || index >= len(g.points)+4 {
		return Point{}, fmt.Errorf("%w: component attachment point out of range", ErrInvalid)
	}
	if index < len(g.points) {
		return g.points[index].point, nil
	}
	phantom := index - len(g.points)
	if phantom >= 2 {
		return Point{}, fmt.Errorf("%w: vertical phantom attachment position is not established", ErrUnsupported)
	}
	if !g.metricsPositionKnown {
		return Point{}, fmt.Errorf("%w: phantom attachment after transformed USE_MY_METRICS", ErrUnsupported)
	}
	if budget.metrics == nil {
		h, data, err := parseFontMetricAxis(f.face, "hhea", "hmtx", f.numGlyphs)
		if err != nil {
			return Point{}, err
		}
		budget.metrics = &fontMetrics{numGlyphs: f.numGlyphs, hhea: h, hmtx: data}
	}
	advance, bearing, err := budget.metrics.horizontal(g.metricsGlyph)
	if err != nil {
		return Point{}, err
	}
	p := Point{X: g.metricsBounds.X - float64(bearing)}
	if phantom == 1 {
		p.X += float64(advance)
	}
	return p, nil
}

// readSimple 解码轮廓端点、重复标志及先横后竖的坐标差分
// 入参: r 字形数据读取器, contours 轮廓数, budget 资源预算
// 返回: error 结构或资源错误
func (g *trueTypeGlyph) readSimple(r *trueTypeCursor, contours int, budget *trueTypeBudget) error {
	if contours == 0 && r.pos == len(r.data) {
		return nil
	}
	endData := r.take(2 * contours)
	if r.err != nil {
		return r.err
	}
	count := 0
	for i := 0; i < contours; i++ {
		end := int(binary.BigEndian.Uint16(endData[2*i:]))
		if end < count {
			return fmt.Errorf("%w: non-increasing contour endpoints", ErrInvalid)
		}
		count = end + 1
	}
	length := int(r.word())
	g.instructions = r.take(length)
	if r.err != nil {
		return r.err
	}
	if err := budget.reserve(count, contours); err != nil {
		return err
	}
	g.endPoints = make([]int, contours)
	for i := range g.endPoints {
		g.endPoints[i] = int(binary.BigEndian.Uint16(endData[2*i:]))
	}
	flags := make([]byte, count)
	for i := 0; i < count; {
		flag := r.byte()
		repeat := 1
		if flag&8 != 0 {
			repeat += int(r.byte())
		}
		if r.err != nil {
			return r.err
		}
		if repeat > count-i {
			return fmt.Errorf("%w: repeated flags exceed point count", ErrInvalid)
		}
		for j := 0; j < repeat; j++ {
			flags[i+j] = flag
		}
		i += repeat
	}
	g.points = make([]trueTypePoint, count)
	for axis := 0; axis < 2; axis++ {
		var coordinate int64
		short, same := byte(2<<axis), byte(16<<axis)
		for i, flag := range flags {
			var delta int64
			if flag&short != 0 {
				delta = int64(r.byte())
				if flag&same == 0 {
					delta = -delta
				}
			} else if flag&same == 0 {
				delta = int64(int16(r.word()))
			}
			if r.err != nil {
				return r.err
			}
			coordinate += delta
			if axis == 0 {
				g.points[i].point.X = float64(coordinate)
			} else {
				g.points[i].point.Y = float64(coordinate)
			}
			g.points[i].onCurve = flag&1 != 0
		}
	}
	return nil
}

// reserve 在分配及复制控制点之前扣除累计展开预算
// 入参: points 新增点处理数, contours 新增轮廓处理数
// 返回: error 实现资源上限错误
func (b *trueTypeBudget) reserve(points, contours int) error {
	if points > trueTypeMaxPoints-b.points || contours > trueTypeMaxContours-b.contours {
		return fmt.Errorf("%w: TrueType point or contour expansion budget", ErrLimit)
	}
	if err := b.charge(points + contours); err != nil {
		return err
	}
	b.points += points
	b.contours += contours
	return nil
}

// charge 在分配或展开字形数据前检查取消及可选累计工作上限，不改变原有单字形安全限制
// 入参: count 本步骤的工作单元数量
// 返回: error 取消、数量或累计预算错误
func (b *trueTypeBudget) charge(count int) error {
	if err := checkContext(b.context); err != nil {
		return err
	}
	if count < 0 {
		return fmt.Errorf("%w: negative TrueType work", ErrInvalid)
	}
	if b.workLimit != 0 {
		if count > b.workLimit-b.work {
			return fmt.Errorf("%w: TrueType cumulative glyph work", ErrLimit)
		}
		b.work += count
	}
	return nil
}

// take 返回指定长度的字形数据片段，截断时记录结构错误
// 入参: count 需要的字节数
// 返回: []byte 只读片段，错误时为nil
func (r *trueTypeCursor) take(count int) []byte {
	if r.err != nil {
		return nil
	}
	if count < 0 || count > len(r.data)-r.pos {
		r.err = fmt.Errorf("%w: truncated glyf data at byte %d", ErrInvalid, r.pos)
		return nil
	}
	data := r.data[r.pos : r.pos+count]
	r.pos += count
	return data
}

// word 读取大端无符号字，不越过当前字形边界
// 返回: uint16 数据或错误状态下的零值
func (r *trueTypeCursor) word() uint16 {
	data := r.take(2)
	if data == nil {
		return 0
	}
	return binary.BigEndian.Uint16(data)
}

// byte 读取单字节，不越过当前字形边界
// 返回: byte 数据或错误状态下的零值
func (r *trueTypeCursor) byte() byte {
	data := r.take(1)
	if data == nil {
		return 0
	}
	return data[0]
}

// parseIndex 将EBLC索引子表展开为有界位图字形记录
// 入参: data 当前strike范围内的子表数据, first 最小编号, last 最大编号, dataSize EBDT长度, remaining 剩余解析记录预算, charge 可选预算及取消回调
// 返回: error 索引结构或资源上限错误
func (s *fontBitmapStrike) parseIndex(data []byte, first, last uint16, dataSize uint64, remaining *int, charge func(uint64) error) error {
	format, imageFormat := binary.BigEndian.Uint16(data), binary.BigEndian.Uint16(data[2:])
	base := uint64(binary.BigEndian.Uint32(data[4:]))
	n := uint64(last) - uint64(first) + 1
	var stride, pos, imageSize uint64
	var fixed bool
	var metrics fontBitmapMetrics
	switch format {
	case 1:
		stride, pos = 4, 8
	case 3:
		stride, pos = 2, 8
	case 4:
		if len(data) < 12 {
			return fmt.Errorf("%w: truncated bitmap sparse index", ErrInvalid)
		}
		n, stride, pos = uint64(binary.BigEndian.Uint32(data[8:])), 4, 12
	case 2, 5:
		if len(data) < 20 {
			return fmt.Errorf("%w: truncated bitmap fixed metrics", ErrInvalid)
		}
		imageSize, fixed = uint64(binary.BigEndian.Uint32(data[8:])), true
		metrics = parseBitmapBigMetrics(data[12:20])
		pos = 20
		if format == 5 {
			if len(data) < 24 {
				return fmt.Errorf("%w: truncated bitmap fixed sparse index", ErrInvalid)
			}
			n, stride, pos = uint64(binary.BigEndian.Uint32(data[20:])), 2, 24
		}
	default:
		return fmt.Errorf("%w: bitmap index format %d", ErrUnsupported, format)
	}
	if n > uint64(*remaining) {
		return fmt.Errorf("%w: bitmap index record budget", ErrLimit)
	}
	*remaining -= int(n)
	required := pos + n*stride
	if !fixed {
		required += stride
	}
	if required > uint64(len(data)) || base < 4 || base > dataSize {
		return fmt.Errorf("%w: bitmap index or image base range", ErrInvalid)
	}
	if imageFormat == 5 && !fixed {
		return fmt.Errorf("%w: bitmap format 5 requires fixed metrics", ErrInvalid)
	}
	if err := fontBitmapWork(charge, n); err != nil {
		return err
	}
	var previous uint16
	for i := uint64(0); i < n; i++ {
		if err := fontBitmapWork(charge, 0); err != nil {
			return err
		}
		gid := uint16(uint64(first) + i)
		start, end := i*imageSize, (i+1)*imageSize
		switch format {
		case 1:
			start, end = uint64(binary.BigEndian.Uint32(data[pos+i*4:])), uint64(binary.BigEndian.Uint32(data[pos+(i+1)*4:]))
		case 3:
			start, end = uint64(binary.BigEndian.Uint16(data[pos+i*2:])), uint64(binary.BigEndian.Uint16(data[pos+(i+1)*2:]))
		case 4:
			gid = binary.BigEndian.Uint16(data[pos+i*4:])
			start, end = uint64(binary.BigEndian.Uint16(data[pos+i*4+2:])), uint64(binary.BigEndian.Uint16(data[pos+(i+1)*4+2:]))
		case 5:
			gid = binary.BigEndian.Uint16(data[pos+i*2:])
		}
		if gid < first || gid > last || i != 0 && gid <= previous || start > end || base+end > dataSize {
			return fmt.Errorf("%w: bitmap glyph %d index range or order", ErrInvalid, gid)
		}
		previous = gid
		s.entries = append(s.entries, fontBitmapEntry{gid: gid, imageFormat: imageFormat, start: base + start, end: base + end, fixed: fixed, metrics: metrics})
	}
	return nil
}

// imageMetrics 读取位图字形图像格式的原始度量及后续数据偏移
// 入参: entry 已验证索引项, data 对应EBDT区间
// 返回: fontBitmapMetrics 原始度量, int 后续数据偏移, error 截断或能力错误
func (s *fontBitmapStrike) imageMetrics(entry fontBitmapEntry, data []byte) (fontBitmapMetrics, int, error) {
	if !entry.fixed && len(data) == 0 {
		return fontBitmapMetrics{}, 0, nil
	}
	switch entry.imageFormat {
	case 1, 2, 8:
		skip := 5
		if entry.imageFormat == 8 {
			skip = 6
		}
		if len(data) < skip {
			return fontBitmapMetrics{}, 0, fmt.Errorf("%w: truncated bitmap small metrics", ErrInvalid)
		}
		m := fontBitmapMetrics{height: data[0], width: data[1]}
		axis := fontBitmapAxisMetrics{int8(data[2]), int8(data[3]), data[4]}
		switch s.flags & 3 {
		case 1:
			m.horizontal, m.hasHorizontal = axis, true
		case 2:
			m.vertical, m.hasVertical = axis, true
		default:
			return fontBitmapMetrics{}, 0, fmt.Errorf("%w: ambiguous bitmap small-metrics direction", ErrUnsupported)
		}
		return m, skip, nil
	case 5:
		if !entry.fixed {
			return fontBitmapMetrics{}, 0, fmt.Errorf("%w: missing bitmap fixed metrics", ErrInvalid)
		}
		return entry.metrics, 0, nil
	case 6, 7, 9:
		if len(data) < 8 {
			return fontBitmapMetrics{}, 0, fmt.Errorf("%w: truncated bitmap big metrics", ErrInvalid)
		}
		return parseBitmapBigMetrics(data), 8, nil
	default:
		return fontBitmapMetrics{}, 0, fmt.Errorf("%w: bitmap image format %d", ErrUnsupported, entry.imageFormat)
	}
}

// decode 展开单个字形，缓存仅包含已完成结果，循环路径不会因缓存而隐藏
// 入参: gid 字形编号
// 返回: fontBitmapDecoded 位图及度量, bool 是否存在, error 解码或资源错误
func (d *fontBitmapDecode) decode(gid uint16) (fontBitmapDecoded, bool, error) {
	if d.components == 0 || len(d.path) >= fontBitmapMaxDepth {
		return fontBitmapDecoded{}, false, fmt.Errorf("%w: bitmap component work or depth", ErrLimit)
	}
	d.components--
	if d.path[gid] {
		return fontBitmapDecoded{}, false, fmt.Errorf("%w: cyclic bitmap component %d", ErrInvalid, gid)
	}
	if cached, ok := d.cache[gid]; ok {
		return cached, true, nil
	}
	i := sort.Search(len(d.strike.entries), func(i int) bool { return d.strike.entries[i].gid >= gid })
	if i == len(d.strike.entries) || d.strike.entries[i].gid != gid {
		return fontBitmapDecoded{}, false, nil
	}
	entry := d.strike.entries[i]
	data := d.font.data[entry.start:entry.end]
	if !entry.fixed && len(data) == 0 {
		result := fontBitmapDecoded{mask: image.NewAlpha(image.Rectangle{})}
		d.cache[gid] = result
		return result, true, nil
	}
	metrics, skip, err := d.strike.imageMetrics(entry, data)
	if err != nil {
		return fontBitmapDecoded{}, true, err
	}
	w, h := int(metrics.width), int(metrics.height)
	if w*h > d.pixels {
		return fontBitmapDecoded{}, true, fmt.Errorf("%w: bitmap pixel expansion", ErrLimit)
	}
	d.pixels -= w * h
	result := fontBitmapDecoded{mask: image.NewAlpha(image.Rect(0, 0, w, h)), metrics: metrics}
	d.path[gid] = true
	defer delete(d.path, gid)
	switch entry.imageFormat {
	case 1, 2, 5, 6, 7:
		err = decodeBitmapPixels(result.mask, data[skip:], d.strike.bitDepth, entry.imageFormat == 1 || entry.imageFormat == 6)
	case 8, 9:
		if len(data)-skip < 2 {
			err = fmt.Errorf("%w: truncated bitmap component count", ErrInvalid)
			break
		}
		n := int(binary.BigEndian.Uint16(data[skip:]))
		skip += 2
		if n > (len(data)-skip)/4 {
			err = fmt.Errorf("%w: truncated bitmap components", ErrInvalid)
			break
		}
		if n > d.components {
			err = fmt.Errorf("%w: bitmap component expansion", ErrLimit)
			break
		}
		for j := 0; j < n; j++ {
			raw := data[skip+j*4 : skip+j*4+4]
			child, present, childErr := d.decode(binary.BigEndian.Uint16(raw))
			if childErr != nil {
				err = childErr
				break
			}
			if !present {
				err = fmt.Errorf("%w: missing bitmap component %d", ErrInvalid, binary.BigEndian.Uint16(raw))
				break
			}
			err = d.place(result.mask, child.mask, int(int8(raw[2])), int(int8(raw[3])))
			if err != nil {
				break
			}
		}
	}
	if err != nil {
		return fontBitmapDecoded{}, true, err
	}
	d.cache[gid] = result
	return result, true, nil
}

// place 按组件左上角偏移写入主字形掩码并裁剪越界像素，拒绝未定义的部分灰度重叠
// 入参: dst 主字形掩码, src 组件掩码, x 水平偏移, y 向下为正的竖向偏移
// 返回: error 像素工作量或灰度重叠能力错误
func (d *fontBitmapDecode) place(dst, src *image.Alpha, x, y int) error {
	r := src.Rect.Add(image.Pt(x, y)).Intersect(dst.Rect)
	if r.Dx()*r.Dy() > d.pixels {
		return fmt.Errorf("%w: bitmap component pixel work", ErrLimit)
	}
	d.pixels -= r.Dx() * r.Dy()
	for row := r.Min.Y; row < r.Max.Y; row++ {
		for col := r.Min.X; col < r.Max.X; col++ {
			a := &dst.Pix[row*dst.Stride+col]
			b := src.Pix[(row-y)*src.Stride+col-x]
			if *a != 0 && b != 0 && *a != 255 && b != 255 {
				return fmt.Errorf("%w: overlapping grayscale bitmap components", ErrUnsupported)
			}
			*a = max(*a, b)
		}
	}
	return nil
}

// findStrike 按双轴ppem与方向标志查找原序EBLC位置，无方向匹配时回退至不限标志查找
// 入参: x 横轴尺寸, y 竖轴尺寸, flag 期望的方向标志
// 返回: int 首个匹配位置或负一, int 匹配数量
func (b *fontBitmaps) findStrike(x, y, flag uint8) (int, int) {
	if b == nil {
		return -1, 0
	}
	flagIndex, flagCount := -1, 0
	anyIndex, anyCount := -1, 0
	for i, s := range b.strikes {
		if s.ppemX == x && s.ppemY == y {
			if anyCount == 0 {
				anyIndex = i
			}
			anyCount++
			if s.flags&flag != 0 {
				if flagCount == 0 {
					flagIndex = i
				}
				flagCount++
			}
		}
	}
	if flagCount > 0 {
		return flagIndex, flagCount
	}
	return anyIndex, anyCount
}

// selectStrike 按方向标志与精确EBLC优先、精确目标EBSC次之的顺序选择位图strike
// 入参: scales 已解析的EBSC或nil, ppemX 正横轴请求尺寸, ppemY 正竖轴请求尺寸, vertical 是否竖排方向
// 返回: fontBitmapSelection 选择结果, bool 是否存在匹配, error 请求、引用或选择能力错误
func (b *fontBitmaps) selectStrike(scales *fontBitmapScales, ppemX, ppemY uint16, vertical bool) (fontBitmapSelection, bool, error) {
	if ppemX == 0 || ppemY == 0 {
		return fontBitmapSelection{}, false, fmt.Errorf("%w: bitmap request requires positive ppem", ErrInvalid)
	}
	if ppemX > 255 || ppemY > 255 {
		return fontBitmapSelection{}, false, nil
	}
	x, y := uint8(ppemX), uint8(ppemY)
	flag := uint8(fontBitmapFlagHorizontal)
	if vertical {
		flag = fontBitmapFlagVertical
	}
	index, count := b.findStrike(x, y, flag)
	if count == 0 {
		if scales == nil {
			return fontBitmapSelection{}, false, nil
		}
		target, ok := scales.targets[[2]uint8{x, y}]
		if !ok {
			return fontBitmapSelection{}, false, nil
		}
		if target.ambiguous {
			return fontBitmapSelection{}, false, fmt.Errorf("%w: conflicting EBSC target %dx%d", ErrUnsupported, x, y)
		}
		record := target.record
		r := scales.records[record]
		index, count = b.findStrike(r.substitutePpemX, r.substitutePpemY, flag)
		if count == 0 {
			return fontBitmapSelection{}, false, fmt.Errorf("%w: EBSC record %d source strike %dx%d is missing", ErrInvalid, record, r.substitutePpemX, r.substitutePpemY)
		}
	}
	if count > 1 {
		return fontBitmapSelection{}, false, fmt.Errorf("%w: bitmap request %dx%d matches %d source strikes", ErrUnsupported, x, y, count)
	}
	source := b.strikes[index]
	selection := fontBitmapSelection{
		strike: index, ppemX: x, ppemY: y,
		scaleX: float64(x) / float64(source.ppemX), scaleY: float64(y) / float64(source.ppemY),
	}
	return selection, true, nil
}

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
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"slices"
	"sort"
)

// strokeDashMaxPattern 等常量限制描边虚线展开上限及公开描边轮廓默认参数
const (
	strokeDashMaxPattern          = 4096
	strokeDashMaxWork             = 1 << 20
	defaultStrokeOutlineTolerance = 0.25
	defaultStrokeOutlineMaxEdges  = 200000
)

// errStrokePathRefine 表示当前弧长界不足以确定虚线端点，需要进一步细分
var errStrokePathRefine = fmt.Errorf("%w: stroke dash endpoint requires refinement", ErrLimit)

// StrokeOutlineOptions 设置描边转闭合轮廓几何时的逼近容限、边数预算与标称细线宽，零值采用默认配置
type StrokeOutlineOptions struct {
	Tolerance    float64
	MaxEdges     int
	NominalWidth float64
}

// strokeDashSpan 表示中心线距离域中的闭合虚线区间，包括零长区间
type strokeDashSpan struct {
	start float64
	end   float64
}

// strokeDashRun 保存一种虚线在距离域内的周期索引范围
type strokeDashRun struct {
	start *big.Rat
	end   *big.Rat
	first *big.Int
	count int
}

// strokeDashExactSpan 保存尚未舍入的虚线区间
type strokeDashExactSpan struct {
	start                    *big.Rat
	end                      *big.Rat
	startClipped, endClipped bool
}

// strokeDashBounds 保存虚线真实端点的舍入范围，标记是否在连续段边界截断
type strokeDashBounds struct {
	start, end               strokeDistanceRange
	startClipped, endClipped bool
}

// strokeDistanceRange 保存真实弧长或虚线距离的闭区间
type strokeDistanceRange struct {
	lower float64
	upper float64
}

// strokeOutlineStyle 保存已解析的折线描边样式，枚举值与Path属性一致
type strokeOutlineStyle struct {
	thickness float64
	startCap  LineCap
	endCap    LineCap
	join      LineJoin
	miter     float64
}

// strokeOutlineBuilder 在描边空间构造同向凸块，并在扩展后变换到设备空间
type strokeOutlineBuilder struct {
	fill      geometryFillBuilder
	transform Matrix
	radius    float64
	roundBuf  []Point
}

// strokeRoundNumber 扩展区间端点查询，用于圆弧的切线三角形与共享截面误差证书
type strokeRoundNumber[T any] interface {
	strokeMiterNumber[T]
	atLeast(float64) bool
	upperAbs() float64
	near(float64, float64) bool
}

// strokeRoundBuilder 保存圆弧二分的数值区间及独立预算，成功前不写入公共边缓冲
type strokeRoundBuilder[T strokeRoundNumber[T]] struct {
	number    T
	source    *strokeOutlineBuilder
	center    Point
	points    []Point
	splits    int
	maxPoints int
	maxSplits int
}

// strokeMiterNumber 统一常规浮点与高精度区间的尖角公式，避免两条数值路径改变裁切语义
type strokeMiterNumber[T any] interface {
	constant(float64) T
	add(T) T
	sub(T) T
	mul(T) T
	quo(T) T
	square() T
	sqrt() T
	minimum(T) T
	coordinate(float64) (float64, bool)
}

// strokeMiterInterval 保存包含精确实数结果的浮点闭区间
type strokeMiterInterval struct {
	low, high float64
}

// strokeMiterWide 保存固定精度向外舍入区间，空端点表示本次精度不足
type strokeMiterWide struct {
	low, high *big.Float
	precision uint
}

// strokePathRun 保存相邻描边段及原始连接点，不把未描边断口当作新子路径端点
type strokePathRun struct {
	points       []Point
	joins        []bool
	directions   []strokePathDirection
	distance     []float64
	lengthErrors []float64
	lengthBounds []strokeDistanceRange
	start        bool
	end          bool
}

// strokePathDirection 保存原始顶点两侧的正向切线，零值表示使用细分弦方向
type strokePathDirection struct {
	incoming Point
	outgoing Point
}

// strokePathPiece 保存已完成虚线切分的中心线、端帽及原始连接点
type strokePathPiece struct {
	points      []Point
	joins       []bool
	directions  []strokePathDirection
	startDir    Point
	endDir      Point
	startCap    LineCap
	endCap      LineCap
	closed      bool
	figureStart bool
	figureEnd   bool
	positive    bool
}

// strokeDashFloatRun 保存浮点快路径下单个虚线段的精确起始区间与周期范围
type strokeDashFloatRun struct {
	start float64
	end   float64
	first int64
	count int
}

// strokeDashFloatSpan 保存浮点快路径下精确无舍入误差的单个虚线区间及截断状态
type strokeDashFloatSpan struct {
	start        float64
	end          float64
	startClipped bool
	endClipped   bool
}

// strokeCancelEdge 保存用于排序抵消反向共享边的规范化无向端点、方向符号与原始序号
type strokeCancelEdge struct {
	a   Point
	b   Point
	dir int8
	seq int
}

// strokeOutEdge 保存出边起点及在filtered切片中的边下标
type strokeOutEdge struct {
	start Point
	idx   int
}

// strokeOutNode 保存压缩邻接表中单个唯一起点对应的出边游标范围
type strokeOutNode struct {
	pt   Point
	next int
	end  int
}

// strokeCurve 保存描边空间中心线、正向端点单位切线及逐顶点累计弧长误差上界
type strokeCurve struct {
	points                   []Point
	lengthErrors             []float64
	startTangent, endTangent Point
	lengthError              float64
}

// strokeCurveBuilder 保存单段细分状态及调用者指定的误差和资源预算
type strokeCurveBuilder struct {
	result                     strokeCurve
	origin, last               Point
	device                     Matrix
	tolerance, lengthTolerance float64
	deviceNorm, originError    float64
	arcVectorError             float64
	maxPoints, splits          int
	angularTolerance, slope    float64
	angleSource                [4]strokeCurveExact
	angleInput                 [4]Point
	angleMatrix                Matrix
	arcStartZero, arcEndZero   bool
	skipLength                 bool
}

// strokeCurveExact 保存角度证书使用的精确二维控制点
type strokeCurveExact [2]*big.Rat

// StrokeOutline 将路径描边展开为非零绕数规则的闭合多边形填充几何，用于无损导出复杂端帽、虚线、局部不描边段与非均匀缩放描边
// options为nil或零值字段采用默认容限0.25与边数上限200000，NominalWidth大于零时在StrokeThickness为零时按该标称细线宽展开轮廓
// 入参: ctx 用于取消操作的Context, path 路径元素, transform 有效仿射变换矩阵, options 可选展开容限、边数预算与标称细线宽
// 返回: *Geometry 非零规则闭合填充几何, error 参数、样式、数值、预算或取消错误
func StrokeOutline(ctx context.Context, path *Path, transform Matrix, options *StrokeOutlineOptions) (*Geometry, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if path == nil || path.Data == nil || !geometryFillMatrixFinite(transform) {
		return nil, fmt.Errorf("%w: stroke outline parameters", ErrInvalid)
	}
	tolerance := defaultStrokeOutlineTolerance
	maxEdges := defaultStrokeOutlineMaxEdges
	nominalWidth := 0.0
	if options != nil {
		if options.Tolerance != 0 {
			if !finite1(options.Tolerance) || options.Tolerance < 0 {
				return nil, fmt.Errorf("%w: stroke outline tolerance", ErrInvalid)
			}
			tolerance = options.Tolerance
		}
		if options.MaxEdges < 0 {
			return nil, fmt.Errorf("%w: stroke outline max edges", ErrInvalid)
		}
		if options.MaxEdges > 0 {
			maxEdges = options.MaxEdges
		}
		if options.NominalWidth != 0 {
			if !finite1(options.NominalWidth) || options.NominalWidth < 0 {
				return nil, fmt.Errorf("%w: stroke outline nominal width", ErrInvalid)
			}
			nominalWidth = options.NominalWidth
		}
	}
	normalized := *path
	if normalized.Stroke == nil {
		normalized.Stroke = &Brush{Kind: BrushSolidColor, Opacity: 1}
	}
	normalizePathStrokeDefaults(&normalized)
	edges, err := pathStrokeEdgesContext(ctx, &normalized, transform, tolerance, maxEdges, nominalWidth)
	if err != nil {
		return nil, err
	}
	return edgesToClosedGeometryContext(ctx, edges, true)
}

// strokeFloatExactAdd 执行带TwoSum精确误差检测的浮点加法，无舍入损失时返回精确和与true
// 入参: a, b 有限浮点操作数
// 返回: float64 浮点结果, bool 是否数学完全精确无舍入
func strokeFloatExactAdd(a, b float64) (float64, bool) {
	s := a + b
	if !finite1(s) {
		return 0, false
	}
	bb := s - a
	if (a-(s-bb))+(b-bb) != 0 {
		return 0, false
	}
	return s, true
}

// strokeFloatExactMul 执行基于FMA误差检测的浮点乘法，无舍入损失时返回精确积与true
// 入参: a, b 有限浮点操作数
// 返回: float64 浮点结果, bool 是否数学完全精确无舍入
func strokeFloatExactMul(a, b float64) (float64, bool) {
	p := a * b
	if !finite1(p) || math.FMA(a, b, -p) != 0 {
		return 0, false
	}
	return p, true
}

// tryStrokeDashSpansFloat 使用严格误差界限与无舍入检测的float64快速滤网展开虚线区间，仅在临界不确定时回退有理数路径
// 入参: length 连续段弧长, thickness 描边厚度, pattern 已校验非负虚线数组, offset 序列偏移, maxSpans 区间上限, bounds 可选端点范围输出
// 返回: []strokeDashSpan 闭合虚线区间, bool 是否由快速滤网精确判定（false表示需回退big.Rat）, error 确定性预算或精度错误
func tryStrokeDashSpansFloat(length, thickness float64, pattern []float64, offset float64, maxSpans int, bounds *[]strokeDashBounds) ([]strokeDashSpan, bool, error) {
	period := 0.0
	for _, value := range pattern {
		var ok bool
		period, ok = strokeFloatExactAdd(period, value)
		if !ok {
			return nil, false, nil
		}
	}
	if period == 0 {
		if maxSpans == 0 {
			return nil, true, fmt.Errorf("%w: stroke dash span budget", ErrLimit)
		}
		if bounds != nil {
			*bounds = []strokeDashBounds{{start: strokeDistanceRange{0, 0}, end: strokeDistanceRange{length, length}, startClipped: true, endClipped: true}}
		}
		return []strokeDashSpan{{0, length}}, true, nil
	}
	if thickness == 0 {
		return nil, true, fmt.Errorf("%w: zero-thickness dash requires a device stroke policy", ErrUnsupported)
	}
	c := strokeMiterInterval{}.constant
	periodI := c(period)
	extentI := c(length).quo(c(thickness))
	if !finite2(extentI.low, extentI.high) {
		return nil, false, nil
	}
	cyclesI := c(offset).quo(periodI)
	if !finite2(cyclesI.low, cyclesI.high) {
		return nil, false, nil
	}
	cLo, cHi := math.Floor(cyclesI.low), math.Floor(cyclesI.high)
	if cLo != cHi || math.Abs(cLo) > 1<<50 {
		return nil, false, nil
	}
	cyclesMul, ok := strokeFloatExactMul(cLo, period)
	if !ok {
		return nil, false, nil
	}
	phase, ok := strokeFloatExactAdd(offset, -cyclesMul)
	if !ok || phase < 0 || phase >= period {
		return nil, false, nil
	}
	var runs []strokeDashFloatRun
	total := 0
	prefix := 0.0
	for i := 0; i < len(pattern); i += 2 {
		start, ok := strokeFloatExactAdd(prefix, -phase)
		if !ok {
			return nil, false, nil
		}
		end, ok := strokeFloatExactAdd(start, pattern[i])
		if !ok {
			return nil, false, nil
		}
		firstI := c(-end).quo(periodI)
		lastI := extentI.sub(c(start)).quo(periodI)
		if !finite4(firstI.low, firstI.high, lastI.low, lastI.high) {
			return nil, false, nil
		}
		fLo, fHi := math.Ceil(firstI.low), math.Ceil(firstI.high)
		lLo, lHi := math.Floor(lastI.low), math.Floor(lastI.high)
		if fLo != fHi || lLo != lHi || math.Abs(fLo) > 1<<50 || math.Abs(lLo) > 1<<50 {
			return nil, false, nil
		}
		first, last := int64(fLo), int64(lLo)
		if last >= first {
			count := last - first + 1
			if count > int64(maxSpans-total) {
				return nil, true, fmt.Errorf("%w: stroke dash span budget", ErrLimit)
			}
			n := int(count)
			total += n
			if total > (strokeDashMaxWork-2*len(pattern))/(2+bits.Len(uint(total))) {
				return nil, true, fmt.Errorf("%w: stroke dash work budget", ErrLimit)
			}
			runs = append(runs, strokeDashFloatRun{start: start, end: end, first: first, count: n})
		}
		prefix, ok = strokeFloatExactAdd(prefix, pattern[i])
		if !ok {
			return nil, false, nil
		}
		prefix, ok = strokeFloatExactAdd(prefix, pattern[i+1])
		if !ok {
			return nil, false, nil
		}
	}
	if total == 0 {
		return nil, true, nil
	}
	exact := make([]strokeDashFloatSpan, 0, total)
	for _, run := range runs {
		shift, ok := strokeFloatExactMul(float64(run.first), period)
		if !ok {
			return nil, false, nil
		}
		curStart, ok := strokeFloatExactAdd(run.start, shift)
		if !ok {
			return nil, false, nil
		}
		curEnd, ok := strokeFloatExactAdd(run.end, shift)
		if !ok {
			return nil, false, nil
		}
		for range run.count {
			aRaw, bRaw := curStart, curEnd
			startClipped := aRaw < 0
			var endClipped bool
			if bRaw > extentI.high {
				endClipped = true
			} else if bRaw < extentI.low || bRaw == extentI.low && extentI.low == extentI.high {
				endClipped = false
			} else {
				return nil, false, nil
			}
			var aDist, bDist float64
			if startClipped {
				aDist = 0
			} else {
				aDist, ok = strokeFloatExactMul(aRaw, thickness)
				if !ok {
					return nil, false, nil
				}
				if aRaw > 0 && aDist == 0 || aRaw < extentI.low && aDist == length {
					return nil, false, nil
				}
				if aRaw > extentI.low && aRaw < extentI.high {
					return nil, false, nil
				}
			}
			if endClipped {
				bDist = length
			} else {
				bDist, ok = strokeFloatExactMul(bRaw, thickness)
				if !ok {
					return nil, false, nil
				}
				if bRaw > 0 && bDist == 0 || bRaw < extentI.low && bDist == length {
					return nil, false, nil
				}
			}
			exact = append(exact, strokeDashFloatSpan{start: aDist, end: bDist, startClipped: startClipped, endClipped: endClipped})
			curStart, ok = strokeFloatExactAdd(curStart, period)
			if !ok {
				return nil, false, nil
			}
			curEnd, ok = strokeFloatExactAdd(curEnd, period)
			if !ok {
				return nil, false, nil
			}
		}
	}
	slices.SortFunc(exact, func(a, b strokeDashFloatSpan) int {
		if a.start < b.start {
			return -1
		}
		if a.start > b.start {
			return 1
		}
		if a.end < b.end {
			return -1
		}
		if a.end > b.end {
			return 1
		}
		return 0
	})
	spans := make([]strokeDashSpan, total)
	var outputBounds []strokeDashBounds
	if bounds != nil {
		outputBounds = make([]strokeDashBounds, total)
	}
	for i, span := range exact {
		spans[i] = strokeDashSpan{start: span.start, end: span.end}
		if bounds != nil {
			outputBounds[i] = strokeDashBounds{
				start:        strokeDistanceRange{span.start, span.start},
				end:          strokeDistanceRange{span.end, span.end},
				startClipped: span.startClipped,
				endClipped:   span.endClipped,
			}
		}
	}
	if bounds != nil {
		*bounds = outputBounds
	}
	return spans, true, nil
}

// strokeDashSpansWithBounds 用自适应浮点滤网与精确有理数回退展开连续段上的虚线区间，可选返回舍入端点范围
// 入参: length 连续段近似弧长, thickness 描边厚度, pattern 虚线数组, offset 序列偏移, maxSpans 区间上限, bounds 可选端点范围输出
// 返回: []strokeDashSpan 闭合虚线区间, error 参数或资源及精度错误
func strokeDashSpansWithBounds(length, thickness float64, pattern []float64, offset float64, maxSpans int, bounds *[]strokeDashBounds) ([]strokeDashSpan, error) {
	if bounds != nil {
		*bounds = nil
	}
	if !finite3(length, thickness, offset) || length < 0 || thickness < 0 || len(pattern)%2 != 0 || maxSpans < 0 {
		return nil, fmt.Errorf("%w: invalid stroke dash parameters", ErrInvalid)
	}
	if len(pattern) > strokeDashMaxPattern {
		return nil, fmt.Errorf("%w: stroke dash pattern size", ErrLimit)
	}
	for _, value := range pattern {
		if !finite1(value) || value < 0 {
			return nil, fmt.Errorf("%w: invalid stroke dash entry", ErrInvalid)
		}
	}
	if fast, ok, err := tryStrokeDashSpansFloat(length, thickness, pattern, offset, maxSpans, bounds); ok {
		return fast, err
	}
	period := new(big.Rat)
	var tmp big.Rat
	for _, value := range pattern {
		period.Add(period, tmp.SetFloat64(value))
	}
	if period.Sign() == 0 {
		if maxSpans == 0 {
			return nil, fmt.Errorf("%w: stroke dash span budget", ErrLimit)
		}
		if bounds != nil {
			*bounds = []strokeDashBounds{{start: strokeDistanceRange{0, 0}, end: strokeDistanceRange{length, length}, startClipped: true, endClipped: true}}
		}
		return []strokeDashSpan{{0, length}}, nil
	}
	if thickness == 0 {
		return nil, fmt.Errorf("%w: zero-thickness dash requires a device stroke policy", ErrUnsupported)
	}
	width := new(big.Rat).SetFloat64(thickness)
	distance := new(big.Rat).SetFloat64(length)
	extent := new(big.Rat).Quo(distance, width)
	phase := new(big.Rat).SetFloat64(offset)
	cycles := strokeDashInteger(tmp.Quo(phase, period), false)
	phase.Sub(phase, tmp.Mul(tmp.SetInt(cycles), period))
	prefix := new(big.Rat)
	var runs []strokeDashRun
	total := 0
	for i := 0; i < len(pattern); i += 2 {
		start := new(big.Rat).Sub(prefix, phase)
		end := new(big.Rat).Add(start, tmp.SetFloat64(pattern[i]))
		first := strokeDashInteger(tmp.Quo(tmp.Neg(end), period), true)
		last := strokeDashInteger(tmp.Quo(tmp.Sub(extent, start), period), false)
		count := new(big.Int).Sub(last, first)
		count.Add(count, big.NewInt(1))
		if count.Sign() > 0 {
			if count.Cmp(big.NewInt(int64(maxSpans-total))) > 0 {
				return nil, fmt.Errorf("%w: stroke dash span budget", ErrLimit)
			}
			n := int(count.Int64())
			total += n
			if total > (strokeDashMaxWork-2*len(pattern))/(2+bits.Len(uint(total))) {
				return nil, fmt.Errorf("%w: stroke dash work budget", ErrLimit)
			}
			runs = append(runs, strokeDashRun{start, end, first, n})
		}
		prefix.Add(prefix, tmp.SetFloat64(pattern[i]))
		prefix.Add(prefix, tmp.SetFloat64(pattern[i+1]))
	}
	if total == 0 {
		return nil, nil
	}
	exact := make([]strokeDashExactSpan, 0, total)
	var shift, curStart, curEnd big.Rat
	for _, run := range runs {
		shift.Mul(tmp.SetInt(run.first), period)
		curStart.Add(run.start, &shift)
		curEnd.Add(run.end, &shift)
		for i := 0; i < run.count; i++ {
			a, b := new(big.Rat).Set(&curStart), new(big.Rat).Set(&curEnd)
			startClipped, endClipped := a.Sign() < 0, b.Cmp(extent) > 0
			if a.Sign() < 0 {
				a.SetInt64(0)
			}
			if b.Cmp(extent) > 0 {
				b.Set(extent)
			}
			exact = append(exact, strokeDashExactSpan{a.Mul(a, width), b.Mul(b, width), startClipped, endClipped})
			curStart.Add(&curStart, period)
			curEnd.Add(&curEnd, period)
		}
	}
	sort.Slice(exact, func(i, j int) bool {
		if order := exact[i].start.Cmp(exact[j].start); order != 0 {
			return order < 0
		}
		return exact[i].end.Cmp(exact[j].end) < 0
	})
	spans := make([]strokeDashSpan, total)
	var outputBounds []strokeDashBounds
	if bounds != nil {
		outputBounds = make([]strokeDashBounds, total)
	}
	for i, span := range exact {
		a, err := strokeDashCoordinate(span.start, distance, length)
		if err != nil {
			return nil, err
		}
		b, err := strokeDashCoordinate(span.end, distance, length)
		if err != nil {
			return nil, err
		}
		if span.start.Cmp(span.end) < 0 && a >= b {
			return nil, fmt.Errorf("%w: stroke dash length lost to rounding", ErrLimit)
		}
		if i > 0 && exact[i-1].end.Cmp(span.start) < 0 && spans[i-1].end >= a {
			return nil, fmt.Errorf("%w: stroke dash gap lost to rounding", ErrLimit)
		}
		spans[i] = strokeDashSpan{a, b}
		if bounds != nil {
			outputBounds[i] = strokeDashBounds{start: strokeDashDistanceRange(span.start), end: strokeDashDistanceRange(span.end), startClipped: span.startClipped, endClipped: span.endClipped}
		}
	}
	if bounds != nil {
		*bounds = outputBounds
	}
	return spans, nil
}

// strokeDashDistanceRange 将精确非负距离转换为最窄的浮点包围区间
// 入参: value 精确距离
// 返回: strokeDistanceRange 距离上下界，精确可表示时两者相等
func strokeDashDistanceRange(value *big.Rat) strokeDistanceRange {
	v, exact := value.Float64()
	if exact {
		return strokeDistanceRange{v, v}
	}
	if new(big.Rat).SetFloat64(v).Cmp(value) < 0 {
		return strokeDistanceRange{v, math.Nextafter(v, math.Inf(1))}
	}
	return strokeDistanceRange{math.Nextafter(v, math.Inf(-1)), v}
}

// strokeDashInteger 对精确有理数向指定方向取整
// 入参: value 待取整数值, ceiling 是否向正无穷取整
// 返回: *big.Int 整数结果
func strokeDashInteger(value *big.Rat, ceiling bool) *big.Int {
	q, r := new(big.Int), new(big.Int)
	q.QuoRem(value.Num(), value.Denom(), r)
	if r.Sign() != 0 {
		if ceiling && value.Sign() > 0 {
			q.Add(q, big.NewInt(1))
		} else if !ceiling && value.Sign() < 0 {
			q.Sub(q, big.NewInt(1))
		}
	}
	return q
}

// strokeDashCoordinate 舍入距离坐标并拒绝舍入造成的伪端点接触
// 入参: value 精确距离, extent 精确总弧长, length 总弧长浮点值
// 返回: float64 舍入距离, error 端点精度限制错误
func strokeDashCoordinate(value, extent *big.Rat, length float64) (float64, error) {
	f, _ := value.Float64()
	if !finite1(f) || value.Sign() > 0 && f == 0 || value.Cmp(extent) < 0 && f == length {
		return 0, fmt.Errorf("%w: stroke dash endpoint contact lost to rounding", ErrLimit)
	}
	return f, nil
}

// strokeDistanceBounds 用绝对误差构造非负距离范围，精确距离不额外扩张
// 入参: value 距离近似值, errorBound 非负绝对误差
// 返回: strokeDistanceRange 向外舍入的距离范围
func strokeDistanceBounds(value, errorBound float64) strokeDistanceRange {
	if errorBound == 0 {
		return strokeDistanceRange{value, value}
	}
	return strokeDistanceRange{max(0, math.Nextafter(value-errorBound, math.Inf(-1))), math.Nextafter(value+errorBound, math.Inf(1))}
}

// strokePathChordLength 计算输出弦长及舍入余量，轴向与可证精确平方根保留零误差
// 入参: a 弦起点, b 弦终点
// 返回: float64 弦长, float64 绝对误差余量, error 长度超出表示范围错误
func strokePathChordLength(a, b Point) (float64, float64, error) {
	x, y := b.X-a.X, b.Y-a.Y
	length := fastHypot(x, y)
	if !finite3(x, y, length) {
		return 0, 0, fmt.Errorf("%w: stroke chord length range", ErrLimit)
	}
	errorBound := strokeCurveUp(strokeCurveSumError(b.X, -a.X, x) + strokeCurveSumError(b.Y, -a.Y, y))
	if x == 0 || y == 0 {
		return length, errorBound, nil
	}
	xx, yy := x*x, y*y
	square := xx + yy
	scaled := math.Abs(x) >= 0x1p-450 && math.Abs(y) >= 0x1p-450 && math.Abs(x) <= 0x1p450 && math.Abs(y) <= 0x1p450
	exact := errorBound == 0 && scaled && finite1(square) && math.FMA(x, x, -xx) == 0 && math.FMA(y, y, -yy) == 0 && strokeCurveSumError(xx, yy, square) == 0 && math.FMA(length, length, -square) == 0
	if !exact {
		errorBound = strokeCurveUp(errorBound + strokeCurveRound(length))
	}
	return length, errorBound, nil
}

// strokePathMeasure 计算输出弦长前缀，并合并曲线展开、长度计算及求和误差
// 入参: run 含逐顶点曲线误差的描边连续段
// 返回: error 累计距离或误差超出表示范围错误
func strokePathMeasure(run *strokePathRun) error {
	run.distance = make([]float64, len(run.points))
	run.lengthBounds = make([]strokeDistanceRange, len(run.points))
	arithmetic := 0.0
	for i := 1; i < len(run.points); i++ {
		length, rounding, err := strokePathChordLength(run.points[i-1], run.points[i])
		if err != nil {
			return err
		}
		previous := run.distance[i-1]
		next := previous + length
		if !finite1(next) || length > 0 && next <= previous {
			return fmt.Errorf("%w: stroke centerline length precision", ErrLimit)
		}
		arithmetic = strokeCurveUp(strokeCurveUp(arithmetic+rounding) + strokeCurveSumError(previous, length, next))
		errorBound := arithmetic
		if len(run.lengthErrors) != 0 {
			errorBound = strokeCurveUp(errorBound + run.lengthErrors[i])
		}
		bounds := strokeDistanceBounds(next, errorBound)
		bounds.lower = max(bounds.lower, run.lengthBounds[i-1].lower)
		bounds.upper = max(bounds.upper, run.lengthBounds[i-1].upper)
		if !finite2(bounds.lower, bounds.upper) {
			return fmt.Errorf("%w: stroke length interval range", ErrLimit)
		}
		run.distance[i], run.lengthBounds[i] = next, bounds
	}
	return nil
}

// strokePathDashSpans 在真实总长范围内检查虚线接触关系，并验证内部端点的位置与方向
// 入参: run 含累计距离界的连续段, path 虚线样式, angle 允许的切线角误差, tolerance 弧长定位误差, maxSpans 片段数量上限, work 剩余定位工作量
// 返回: []strokeDashSpan 可在近似折线上截取的区间, error 精度或资源限制错误
func strokePathDashSpans(run strokePathRun, path *Path, angle, tolerance float64, maxSpans int, work *int) ([]strokeDashSpan, error) {
	cost := 2*len(path.StrokeDashArray) + 2
	if cost > *work {
		return nil, fmt.Errorf("%w: stroke dash localization work budget", ErrLimit)
	}
	*work -= cost
	last := len(run.distance) - 1
	length, extent := run.distance[last], run.lengthBounds[last]
	var bounds []strokeDashBounds
	cost = 16*bits.Len(uint(len(run.points))) + 8
	spans, err := strokeDashSpansWithBounds(extent.upper, path.StrokeThickness, path.StrokeDashArray, path.StrokeDashOffset, min(maxSpans, *work/cost), &bounds)
	if err != nil {
		return nil, err
	}
	*work -= cost * len(spans)
	for i, bound := range bounds {
		for j, endpoint := range []strokeDistanceRange{bound.start, bound.end} {
			clipped := j == 0 && bound.startClipped || j == 1 && bound.endClipped
			if !clipped && extent.lower != extent.upper && endpoint.lower <= extent.upper && endpoint.upper >= extent.lower {
				return nil, errStrokePathRefine
			}
			if clipped || endpoint.upper == 0 || endpoint.lower == length && endpoint.upper == length && extent.lower == extent.upper {
				continue
			}
			distance := spans[i].start
			if j == 1 {
				distance = spans[i].end
			}
			if err := strokePathDashEndpoint(run, endpoint, distance, j == 0, angle, tolerance, work); err != nil {
				return nil, err
			}
		}
		if bound.endClipped {
			spans[i].end = length
		}
	}
	return spans, nil
}

// strokePathDashEndpoint 联合检查距离范围内的候选弦方向，拒绝未确定的原始连接归属
// 入参: run 描边连续段, target 真实虚线距离范围, distance 输出折线距离, outgoing 是否采用出射侧, angle 总切线角预算, tolerance 距离定位预算, work 剩余候选弦检查次数
// 返回: error 需要继续细分或距离表示范围错误
func strokePathDashEndpoint(run strokePathRun, target strokeDistanceRange, distance float64, outgoing bool, angle, tolerance float64, work *int) error {
	n := len(run.points)
	first := sort.Search(n, func(i int) bool {
		if outgoing {
			return run.lengthBounds[i].upper > target.lower
		}
		return run.lengthBounds[i].upper >= target.lower
	})
	point, direction := strokePathPosition(run, distance, outgoing)
	if err := strokePathPositionCheck(run, distance, outgoing, point, tolerance/2); err != nil {
		return err
	}
	limit := 2 * math.Sin(angle/4) * (1 - 0x1p-45)
	rounding := max(distance-target.lower, target.upper-distance)
	found := false
	for i := max(1, first); i < n; i++ {
		if *work == 0 {
			return fmt.Errorf("%w: stroke dash candidate work budget", ErrLimit)
		}
		*work--
		left, right := run.lengthBounds[i-1], run.lengthBounds[i]
		if left.lower > target.upper || !outgoing && left.lower == target.upper {
			break
		}
		if run.points[i-1] == run.points[i] {
			if left != right {
				return errStrokePathRefine
			}
			continue
		}
		found = true
		for _, j := range []int{i - 1, i} {
			b, d := run.lengthBounds[j], run.distance[j]
			errorBound := strokeCurveUp(max(d-b.lower, b.upper-d) + rounding)
			if errorBound > tolerance/2 {
				return errStrokePathRefine
			}
			if run.joins[j] && b.lower <= target.upper && b.upper >= target.lower && (b.lower != b.upper || target.lower != target.upper) {
				return errStrokePathRefine
			}
		}
		candidate := strokeOutlineDirection(run.points[i-1], run.points[i])
		difference := fastHypot(candidate.X-direction.X, candidate.Y-direction.Y)
		if difference != 0 && strokeCurveUp(difference+0x1p-45) > limit {
			return errStrokePathRefine
		}
	}
	if !found {
		return errStrokePathRefine
	}
	return nil
}

// strokePathPositionCheck 检查切分点相对精确线性插值的舍入误差，不能表示时不继续细分
// 入参: run 描边连续段, distance 输出距离, outgoing 单侧方向选择, point 待验证坐标, tolerance 局部位置误差预算
// 返回: error 插值坐标无法满足误差预算的错误
func strokePathPositionCheck(run strokePathRun, distance float64, outgoing bool, point Point, tolerance float64) error {
	if !finite2(point.X, point.Y) {
		return fmt.Errorf("%w: stroke dash interpolation range", ErrLimit)
	}
	i := strokePathPositionIndex(run, distance, outgoing)
	d0, d1 := run.distance[i-1], run.distance[i]
	if distance == d0 || distance == d1 {
		return nil
	}
	c := strokeMiterInterval{}.constant
	fraction := c(distance).sub(c(d0)).quo(c(d1).sub(c(d0)))
	for _, values := range [][3]float64{{run.points[i-1].X, run.points[i].X, point.X}, {run.points[i-1].Y, run.points[i].Y, point.Y}} {
		a, b, value := values[0], values[1], values[2]
		interval := c(a).mul(c(1).sub(fraction)).add(c(b).mul(fraction))
		bound := strokeCurveUp(max(value-interval.low, interval.high-value))
		if finite1(bound) && bound <= tolerance/2 {
			continue
		}
		ratio := new(big.Rat).Sub(new(big.Rat).SetFloat64(distance), new(big.Rat).SetFloat64(d0))
		denominator := new(big.Rat).Sub(new(big.Rat).SetFloat64(d1), new(big.Rat).SetFloat64(d0))
		ratio.Quo(ratio, denominator)
		exact := new(big.Rat).Sub(new(big.Rat).SetFloat64(b), new(big.Rat).SetFloat64(a))
		exact.Mul(exact, ratio).Add(exact, new(big.Rat).SetFloat64(a))
		exact.Sub(exact, new(big.Rat).SetFloat64(value)).Abs(exact)
		if exact.Cmp(new(big.Rat).SetFloat64(tolerance/2)) > 0 {
			return fmt.Errorf("%w: stroke dash interpolation precision", ErrLimit)
		}
	}
	return nil
}

// strokeOutlineCapValid 检查描边端帽枚举，不隐式填入默认样式
// 入参: cap 端帽属性值
// 返回: bool 是否为支持的端帽
func strokeOutlineCapValid(cap LineCap) bool {
	return cap == LineCapFlat || cap == LineCapSquare || cap == LineCapRound || cap == LineCapTriangle
}

// strokeOutlineDirection 计算不同有限端点之间的单位方向，避免差值及长度溢出
// 入参: p 起点, q 终点
// 返回: Point 单位方向
func strokeOutlineDirection(p, q Point) Point {
	x, y := q.X-p.X, q.Y-p.Y
	if !finite2(x, y) {
		x, y = geometryHalfDifference(q.X, p.X), geometryHalfDifference(q.Y, p.Y)
	}
	scale := max(math.Abs(x), math.Abs(y))
	x, y = x/scale, y/scale
	norm := fastHypot(x, y)
	return Point{x / norm, y / norm}
}

// strokeOutlineTriangleSign 判定有限设备坐标三角形的绕向，近共线或溢出时精确计算
// 入参: points 三角形顶点
// 返回: int 正向为1，反向为负1，共线为0
func strokeOutlineTriangleSign(points [3]Point) int {
	a, b, c := points[0], points[1], points[2]
	dx1, dy1 := b.X-a.X, b.Y-a.Y
	dx2, dy2 := c.X-a.X, c.Y-a.Y
	if dx1 == 0 && dy1 == 0 || dx2 == 0 && dy2 == 0 || dx1 == 0 && dx2 == 0 || dy1 == 0 && dy2 == 0 {
		return 0
	}
	if dx1 == 0 || dy2 == 0 {
		if (dy1 > 0) == (dx2 > 0) {
			return -1
		}
		return 1
	}
	if dy1 == 0 || dx2 == 0 {
		if (dx1 > 0) == (dy2 > 0) {
			return 1
		}
		return -1
	}
	if b == c || a == (Point{}) && b.X == -c.X && b.Y == -c.Y {
		return 0
	}
	x, y := dx1*dy2, dy1*dx2
	bound := (math.Abs(x)+math.Abs(y))*8*(math.Nextafter(1, 2)-1) + 16*math.SmallestNonzeroFloat64
	if finite4(x, y, bound, x-y) && math.Abs(x-y) > bound {
		if x > y {
			return 1
		}
		return -1
	}
	ax, ay := new(big.Rat).SetFloat64(a.X), new(big.Rat).SetFloat64(a.Y)
	bx, by := new(big.Rat).SetFloat64(b.X), new(big.Rat).SetFloat64(b.Y)
	cx, cy := new(big.Rat).SetFloat64(c.X), new(big.Rat).SetFloat64(c.Y)
	left := new(big.Rat).Mul(new(big.Rat).Sub(bx, ax), new(big.Rat).Sub(cy, ay))
	right := new(big.Rat).Mul(new(big.Rat).Sub(by, ay), new(big.Rat).Sub(cx, ax))
	return left.Cmp(right)
}

// strokeRoundNormalize 以区间平方根归一化非零方向
// 入参: vector 非零方向区间
// 返回: [2]T 单位方向区间
func strokeRoundNormalize[T strokeRoundNumber[T]](vector [2]T) [2]T {
	norm := vector[0].square().add(vector[1].square()).sqrt()
	return [2]T{vector[0].quo(norm), vector[1].quo(norm)}
}

// strokeRoundPoints 生成带端点一致性与设备误差证书的圆弧折线，半周先沿正向垂线分为两段
// 入参: number 区间原型, source 描边构造器, center 圆心, from 起始方向, to 终止方向, first 共享起点, last 共享终点, opposite 是否完全反向
// 返回: []Point 圆弧点列, int 二分次数, bool 是否通过数值证书, error 资源预算错误
func strokeRoundPoints[T strokeRoundNumber[T]](number T, source *strokeOutlineBuilder, center, from, to, first, last Point, opposite bool) ([]Point, int, bool, error) {
	f := number.constant
	u := strokeRoundNormalize([2]T{f(from.X), f(from.Y)})
	v := strokeRoundNormalize([2]T{f(to.X), f(to.Y)})
	b := strokeRoundBuilder[T]{number: number, source: source, center: center, points: source.roundBuf[:0], maxPoints: source.fill.maxEdges - len(source.fill.edges) - 1, maxSplits: source.fill.maxEdges - source.fill.splits}
	for _, entry := range []struct {
		vector [2]T
		point  Point
	}{{u, first}, {v, last}} {
		device := b.device(entry.vector, false)
		if !device[0].near(entry.point.X, source.fill.tolerance/8) || !device[1].near(entry.point.Y, source.fill.tolerance/8) {
			return nil, 0, false, nil
		}
	}
	if b.maxPoints < 2 || b.maxSplits < 0 {
		return nil, 0, false, fmt.Errorf("%w: stroke round edge budget exceeded", ErrLimit)
	}
	b.points = append(b.points, first)
	var ok bool
	var err error
	if opposite {
		middle := [2]T{f(0).sub(u[1]), u[0]}
		approximate := Point{-from.Y, from.X}
		point, precise := b.point(middle, approximate)
		if !precise {
			if cap(b.points) <= 1024 {
				source.roundBuf = b.points[:0]
			}
			return nil, 0, false, nil
		}
		if b.maxSplits == 0 {
			if cap(b.points) <= 1024 {
				source.roundBuf = b.points[:0]
			}
			return nil, 0, false, fmt.Errorf("%w: stroke round subdivision budget exceeded", ErrLimit)
		}
		b.splits = 1
		ok, err = b.arc(u, middle, from, approximate, point, 1)
		if ok && err == nil {
			ok, err = b.arc(middle, v, approximate, to, last, 1)
		}
	} else {
		ok, err = b.arc(u, v, from, to, last, 0)
	}
	if cap(b.points) <= 1024 {
		source.roundBuf = b.points[:0]
	}
	if !ok || err != nil {
		return nil, 0, ok, err
	}
	return b.points, b.splits, true, nil
}

// strokeMiterCoordinates 由精确浮点射线方向归一化后计算裁切尖角，并在最终设备空间认证误差
// 入参: number 数值区间原型, center 连接点, incoming 入射方向, outgoing 出射方向, radius 半宽, limit 尖角限制, transform 设备矩阵, tolerance 坐标轴误差, turn 精确转向符号
// 返回: [5]Point 同一尖角的顶点, bool 是否获得全部坐标的误差证书
func strokeMiterCoordinates[T strokeMiterNumber[T]](number T, center, incoming, outgoing Point, radius, limit float64, transform Matrix, tolerance float64, turn int) ([5]Point, bool) {
	z, one, half := number.constant(0), number.constant(1), number.constant(0.5)
	ux, uy := number.constant(incoming.X), number.constant(incoming.Y)
	vx, vy := number.constant(outgoing.X), number.constant(outgoing.Y)
	un, vn := ux.square().add(uy.square()).sqrt(), vx.square().add(vy.square()).sqrt()
	ux, uy, vx, vy = ux.quo(un), uy.quo(un), vx.quo(vn), vy.quo(vn)
	h := number.constant(radius)
	side := one
	if turn < 0 {
		side = number.constant(-1)
	}
	ax, ay := uy.mul(side).mul(h), z.sub(ux).mul(side).mul(h)
	cx, cy := vy.mul(side).mul(h), z.sub(vx).mul(side).mul(h)
	var length T
	if turn == 0 {
		length = h.mul(number.constant(limit))
	} else {
		cosine := ux.add(vx).square().add(uy.add(vy).square()).sqrt().mul(half)
		sine := ux.sub(vx).square().add(uy.sub(vy).square()).sqrt().mul(half)
		clipped := number.constant(limit).sub(one).quo(sine).add(sine.quo(one.add(cosine))).mul(h)
		length = h.mul(sine).quo(cosine).minimum(clipped)
	}
	local := [5][2]T{{z, z}, {ax, ay}, {ax.add(ux.mul(length)), ay.add(uy.mul(length))}, {cx.sub(vx.mul(length)), cy.sub(vy.mul(length))}, {cx, cy}}
	var result [5]Point
	for i, p := range local {
		x, y := number.constant(center.X).add(p[0]), number.constant(center.Y).add(p[1])
		dx := x.mul(number.constant(transform.A)).add(y.mul(number.constant(transform.C))).add(number.constant(transform.E))
		dy := x.mul(number.constant(transform.B)).add(y.mul(number.constant(transform.D))).add(number.constant(transform.F))
		var okX, okY bool
		result[i].X, okX = dx.coordinate(tolerance)
		result[i].Y, okY = dy.coordinate(tolerance)
		if !okX || !okY {
			return [5]Point{}, false
		}
	}
	return result, true
}

// pathStrokeEdgesContext 在支持取消检查与可选标称细线宽的条件下生成闭合非零规则描边边集
// 入参: ctx 取消Context, path 路径元素, transform 有效仿射变换矩阵, tolerance 逼近容限, maxEdges 边数上限, nominalWidth 零宽细线标称宽度（零值保持标准默认一单位）
// 返回: []geometryEdge 闭合有向边集, error 参数、样式、数值、预算或取消错误
func pathStrokeEdgesContext(ctx context.Context, path *Path, transform Matrix, tolerance float64, maxEdges int, nominalWidth float64) ([]geometryEdge, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if path == nil || path.Data == nil || !geometryFillMatrixFinite(transform) || !finite2(tolerance, nominalWidth) || tolerance <= 0 || maxEdges < 0 || nominalWidth < 0 {
		return nil, fmt.Errorf("%w: stroke path parameters", ErrInvalid)
	}
	if maxEdges > int(^uint(0)>>1)/4 {
		return nil, fmt.Errorf("%w: stroke max edges", ErrLimit)
	}
	style := strokeOutlineStyle{path.StrokeThickness, path.StrokeStartLineCap, path.StrokeEndLineCap, path.StrokeLineJoin, path.StrokeMiterLimit}
	if !finite3(style.thickness, style.miter, path.StrokeDashOffset) || style.thickness < 0 || style.miter < 1 || !strokeOutlineCapValid(style.startCap) || !strokeOutlineCapValid(style.endCap) || !strokeOutlineCapValid(path.StrokeDashCap) || style.join != LineJoinMiter && style.join != LineJoinBevel && style.join != LineJoinRound {
		return nil, fmt.Errorf("%w: stroke path style", ErrInvalid)
	}
	dashed, dashNominal, err := strokePathDashMode(path.StrokeDashArray, path.StrokeDashOffset)
	if err != nil {
		return nil, err
	}
	nominal := dashNominal || style.thickness == 0 && nominalWidth > 0
	effectiveNominalWidth := 1.0
	if nominalWidth > 0 {
		effectiveNominalWidth = nominalWidth
	}
	nominalRadius := effectiveNominalWidth / 2
	if nominal && nominalRadius == 0 {
		return nil, fmt.Errorf("%w: stroke nominal radius underflow", ErrLimit)
	}
	geometry := IdentityMatrix()
	if path.Data.Transform != nil {
		geometry = *path.Data.Transform
	}
	if !geometryFillMatrixFinite(geometry) {
		return nil, fmt.Errorf("%w: stroke geometry transform", ErrInvalid)
	}
	segments, segmentLimit := 0, max(rasterMaxEdges, maxEdges)
	for _, figure := range path.Data.Figures {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		if !finite2(figure.StartPoint.X, figure.StartPoint.Y) {
			return nil, fmt.Errorf("%w: stroke figure start", ErrInvalid)
		}
		if segments >= segmentLimit || len(figure.Segments) > segmentLimit-1-segments {
			return nil, fmt.Errorf("%w: stroke segment budget", ErrLimit)
		}
		segments += len(figure.Segments) + 1
		for idx, segment := range figure.Segments {
			if idx&255 == 0 {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
			}
			if err := geometryFillValidateSegment(segment); err != nil {
				return nil, err
			}
		}
	}
	if path.Stroke == nil || geometryMatrixSingular(transform) {
		return nil, nil
	}
	transform.E = geometryLinearCombination(transform.E, transform.A, geometry.E, transform.C, geometry.F)
	transform.F = geometryLinearCombination(transform.F, transform.B, geometry.E, transform.D, geometry.F)
	geometry.E, geometry.F = 0, 0
	if !geometryFillMatrixFinite(transform) {
		return nil, fmt.Errorf("%w: stroke translation composition", ErrLimit)
	}
	if style.thickness == 0 && !nominal {
		return nil, nil
	}
	scale := fastHypot(fastHypot(transform.A, transform.B), fastHypot(transform.C, transform.D))
	if !finite1(scale) {
		return nil, fmt.Errorf("%w: stroke metric tolerance", ErrLimit)
	}
	lengthTolerance := 1.0
	if dashed {
		lengthTolerance = tolerance / max(1, scale) / float64(max(1, segments)) / 8
		if lengthTolerance == 0 {
			return nil, fmt.Errorf("%w: stroke metric tolerance", ErrLimit)
		}
	}
	builder := strokeOutlineBuilder{fill: geometryFillBuilder{tolerance: tolerance / 4, maxEdges: maxEdges}, transform: transform, radius: style.thickness / 2}
	if builder.radius == 0 && !nominal {
		return nil, fmt.Errorf("%w: stroke radius underflow", ErrLimit)
	}
	curveGeometry, curveDevice := geometry, transform
	planningPath := *path
	deviceSpace := nominal && style.thickness == 0
	if deviceSpace {
		geometrySingular := geometryMatrixSingular(geometry)
		geometryZero := geometry.A == 0 && geometry.B == 0 && geometry.C == 0 && geometry.D == 0
		curveGeometry = strokePathCompose(transform, geometry)
		curveDevice = IdentityMatrix()
		planningPath.StrokeThickness = effectiveNominalWidth
		if dashed {
			lengthTolerance = tolerance / float64(max(1, segments)) / 8
			if lengthTolerance == 0 {
				return nil, fmt.Errorf("%w: stroke metric tolerance", ErrLimit)
			}
		}
		if !geometryFillMatrixFinite(curveGeometry) || !geometrySingular && geometryMatrixSingular(curveGeometry) || !geometryZero && curveGeometry.A == 0 && curveGeometry.B == 0 && curveGeometry.C == 0 && curveGeometry.D == 0 {
			return nil, fmt.Errorf("%w: nominal stroke transform precision", ErrLimit)
		}
	}
	var angularTolerance float64
	if dashed {
		angularTolerance, err = strokePathAngleBudgetWidth(builder.radius, transform, tolerance, nominal, deviceSpace, nominalRadius)
	} else {
		angularTolerance, err = strokePathSolidAngleBudgetWidth(builder.radius, transform, tolerance, nominal, deviceSpace, nominalRadius)
	}
	if err != nil {
		return nil, err
	}
	remaining := maxEdges
	dashWork := max(strokeDashMaxWork, maxEdges)
	metric := curveDevice
	curveAngle := angularTolerance
	if dashed {
		norm := strokeCurveUp(fastHypot(fastHypot(metric.A, metric.B), fastHypot(metric.C, metric.D)) * (1 + 0x1p-45))
		if !finite1(norm) {
			return nil, fmt.Errorf("%w: stroke dash metric range", ErrLimit)
		}
		metric = Matrix{A: norm, D: norm}
		curveAngle /= 2
	}
	for _, figure := range path.Data.Figures {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		var pieces []strokePathPiece
		if !dashed {
			pieces, err = strokePathSolidPiecesContext(ctx, figure, curveGeometry, metric, tolerance/2, curveAngle, &planningPath, &remaining)
		} else {
			precision := lengthTolerance
			for attempt := 0; ; attempt++ {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
				runs, runErr := strokePathRunsContext(ctx, figure, curveGeometry, metric, tolerance/4, precision, curveAngle, &remaining)
				if runErr != nil {
					return nil, runErr
				}
				pieces, err = strokePathPiecesContext(ctx, runs, figure.IsClosed, &planningPath, true, angularTolerance, lengthTolerance*float64(max(1, segments)), maxEdges-len(builder.fill.edges), &dashWork)
				if err != errStrokePathRefine || attempt == 11 {
					break
				}
				precision /= 4
				if precision == 0 {
					return nil, errStrokePathRefine
				}
			}
		}
		if err != nil {
			return nil, err
		}
		for _, piece := range pieces {
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
			if builder.radius != 0 {
				if err := builder.pathPieceContext(ctx, piece, style); err != nil {
					return nil, err
				}
			}
			if nominal {
				devicePiece := piece
				if !deviceSpace {
					devicePiece, err = strokePathDevicePiece(piece, transform)
					if err != nil {
						return nil, err
					}
				}
				firstEdge := len(builder.fill.edges)
				hairline := strokeOutlineBuilder{fill: builder.fill, transform: IdentityMatrix(), radius: nominalRadius}
				if err := hairline.pathPieceContext(ctx, devicePiece, style); err != nil {
					return nil, err
				}
				if geometryMatrixOrientation(transform) < 0 {
					for i := firstEdge; i < len(hairline.fill.edges); i++ {
						hairline.fill.edges[i].start, hairline.fill.edges[i].end = hairline.fill.edges[i].end, hairline.fill.edges[i].start
					}
				}
				builder.fill = hairline.fill
			}
		}
	}
	return builder.fill.edges, nil
}

// strokePathAngleBudgetWidth 按笔画半宽、标称细线半宽与设备误差容限分配局部切线角度预算
// 入参: radius 描边半宽, transform 有效设备变换, tolerance 设备误差预算, nominal 是否有标称轮廓, deviceSpace 是否已在设备空间展开, nominalRadius 标称细线半宽
// 返回: float64 正的弧度上限, error 角度或变换精度超出表示范围错误
func strokePathAngleBudgetWidth(radius float64, transform Matrix, tolerance float64, nominal, deviceSpace bool, nominalRadius float64) (float64, error) {
	angle := math.Pi / 8
	if deviceSpace {
		angle = strokePathRadiusAngle(tolerance, nominalRadius, 1)
	} else {
		scale := fastHypot(fastHypot(transform.A, transform.B), fastHypot(transform.C, transform.D))
		if radius > 0 {
			angle = strokePathRadiusAngle(tolerance, radius, scale)
		}
		if nominal {
			linear := transform
			linear.E, linear.F = 0, 0
			inverse, err := linear.Inverse()
			if err != nil {
				return 0, fmt.Errorf("%w: nominal stroke direction conditioning", ErrLimit)
			}
			inverseScale := fastHypot(fastHypot(inverse.A, inverse.B), fastHypot(inverse.C, inverse.D))
			condition := scale * inverseScale
			if !finite1(condition) || condition == 0 {
				return 0, fmt.Errorf("%w: nominal stroke direction range", ErrLimit)
			}
			angle = min(angle, strokePathRadiusAngle(tolerance, nominalRadius*2, condition))
			angle = min(angle, 2*math.Asin(math.Sin(math.Pi/16)/condition/2))
		}
	}
	if angle <= 0 || !finite1(angle) {
		return 0, fmt.Errorf("%w: stroke angular precision", ErrLimit)
	}
	return angle, nil
}

// strokePathRadiusAngle 按半宽与设备放大率分配法向角度，指数拆分避免中间乘除溢出
// 入参: tolerance 正的设备误差预算, radius 正的描边半宽, scale 正的设备放大率上界
// 返回: float64 弧度上限，无法表示时为零
func strokePathRadiusAngle(tolerance, radius, scale float64) float64 {
	t, et := math.Frexp(tolerance)
	r, er := math.Frexp(radius)
	s, es := math.Frexp(scale)
	ratio := math.Ldexp(t/r/s, et-er-es-4)
	return 2 * math.Asin(min(math.Sin(math.Pi/16), ratio))
}

// strokePathSolidAngleBudgetWidth 按二阶法向矢高容限为实线描边分配切线角度预算
// 入参: radius 描边半宽, transform 有效设备变换, tolerance 设备误差预算, nominal 是否有标称轮廓, deviceSpace 是否已在设备空间展开, nominalRadius 标称细线半宽
// 返回: float64 正的弧度上限, error 角度或变换精度超出表示范围错误
func strokePathSolidAngleBudgetWidth(radius float64, transform Matrix, tolerance float64, nominal, deviceSpace bool, nominalRadius float64) (float64, error) {
	angle := math.Pi / 8
	if deviceSpace {
		angle = strokePathSolidRadiusAngle(tolerance, nominalRadius, 1)
	} else {
		scale := fastHypot(fastHypot(transform.A, transform.B), fastHypot(transform.C, transform.D))
		if radius > 0 {
			angle = strokePathSolidRadiusAngle(tolerance, radius, scale)
		}
		if nominal {
			linear := transform
			linear.E, linear.F = 0, 0
			inverse, err := linear.Inverse()
			if err != nil {
				return 0, fmt.Errorf("%w: nominal stroke direction conditioning", ErrLimit)
			}
			inverseScale := fastHypot(fastHypot(inverse.A, inverse.B), fastHypot(inverse.C, inverse.D))
			condition := scale * inverseScale
			if !finite1(condition) || condition == 0 {
				return 0, fmt.Errorf("%w: nominal stroke direction range", ErrLimit)
			}
			angle = min(angle, strokePathSolidRadiusAngle(tolerance, nominalRadius*2, condition))
			angle = min(angle, 2*math.Asin(math.Sin(math.Pi/16)/condition/2))
		}
	}
	if angle <= 0 || !finite1(angle) {
		return 0, fmt.Errorf("%w: stroke angular precision", ErrLimit)
	}
	return angle, nil
}

// strokePathSolidRadiusAngle 按偏移曲线二阶矢高公式计算实线切线转角容限，指数拆分防极值溢出
// 入参: tolerance 正的设备误差预算, radius 正的描边半宽, scale 正的设备放大率上界
// 返回: float64 弧度上限，无法表示时为零
func strokePathSolidRadiusAngle(tolerance, radius, scale float64) float64 {
	t, et := math.Frexp(tolerance)
	r, er := math.Frexp(radius)
	s, es := math.Frexp(scale)
	ratio := math.Ldexp(t/r/s, et-er-es-3)
	if ratio <= 0 {
		return 0
	}
	return 4 * math.Asin(min(math.Sin(math.Pi/32), math.Sqrt(ratio)))
}

// strokePathSolidPiecesContext 按屏幕像素平坦度与二阶角度容限直接展开实线描边片段，跳过弧长与虚线切分
// 入参: ctx 取消Context, figure 原始子路径, geometry 几何变换, device 设备误差度量变换, tolerance 设备展开误差, angularTolerance 切线角度上限, path 原始描边样式, remaining 剩余中心线点数
// 返回: []strokePathPiece 实线描边片段, error 展开、数值限制或取消错误
func strokePathSolidPiecesContext(ctx context.Context, figure GeometryFigure, geometry, device Matrix, tolerance, angularTolerance float64, path *Path, remaining *int) ([]strokePathPiece, error) {
	var pieces []strokePathPiece
	var piece strokePathPiece
	flush := func() {
		if len(piece.points) == 0 {
			return
		}
		piece.positive = false
		for i := 1; i < len(piece.points); i++ {
			if piece.points[i] != piece.points[i-1] {
				piece.positive = true
				break
			}
		}
		piece.startDir, piece.endDir = Point{1, 0}, Point{1, 0}
		if piece.positive {
			for i := 1; i < len(piece.points); i++ {
				if piece.points[i] != piece.points[i-1] {
					piece.startDir = strokeOutlineDirection(piece.points[i-1], piece.points[i])
					if piece.directions[i-1].outgoing != (Point{}) {
						piece.startDir = piece.directions[i-1].outgoing
					}
					break
				}
			}
			for i := len(piece.points) - 1; i >= 1; i-- {
				if piece.points[i] != piece.points[i-1] {
					piece.endDir = strokeOutlineDirection(piece.points[i-1], piece.points[i])
					if piece.directions[i].incoming != (Point{}) {
						piece.endDir = piece.directions[i].incoming
					}
					break
				}
			}
		}
		piece.startCap, piece.endCap = LineCapFlat, LineCapFlat
		if !figure.IsClosed && piece.figureStart {
			piece.startCap = path.StrokeStartLineCap
		}
		if !figure.IsClosed && piece.figureEnd {
			piece.endCap = path.StrokeEndLineCap
		}
		pieces = append(pieces, piece)
		piece = strokePathPiece{}
	}
	current := figure.StartPoint
	count := len(figure.Segments)
	if figure.IsClosed {
		count++
	}
	if count == 0 {
		if *remaining < 2 {
			return nil, fmt.Errorf("%w: stroke centerline budget", ErrLimit)
		}
		point, err := geometryFillPoint(geometry, current)
		if err != nil {
			return nil, err
		}
		*remaining -= 2
		startCap, endCap := LineCapFlat, LineCapFlat
		if !figure.IsClosed {
			startCap, endCap = path.StrokeStartLineCap, path.StrokeEndLineCap
		}
		single := strokePathPiece{
			points:      []Point{point, point},
			joins:       []bool{false, false},
			directions:  make([]strokePathDirection, 2),
			startDir:    Point{1, 0},
			endDir:      Point{1, 0},
			startCap:    startCap,
			endCap:      endCap,
			closed:      figure.IsClosed,
			figureStart: true,
			figureEnd:   true,
		}
		return []strokePathPiece{single}, nil
	}
	for i := range count {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		segment := GeometrySegment{Kind: GeometryLine, Point: figure.StartPoint, IsStroked: true}
		if i < len(figure.Segments) {
			segment = figure.Segments[i]
		}
		if !segment.IsStroked {
			flush()
			current = segment.Point
			continue
		}
		curve, err := strokeFlattenSegmentSolid(current, segment, geometry, device, tolerance, angularTolerance, *remaining)
		if err != nil {
			return nil, err
		}
		*remaining -= len(curve.points)
		if len(piece.points) == 0 {
			piece.points = append(piece.points, curve.points[0])
			piece.joins = append(piece.joins, false)
			piece.directions = append(piece.directions, strokePathDirection{})
			piece.figureStart = i == 0
		} else {
			piece.joins[len(piece.joins)-1] = true
		}
		piece.directions[len(piece.directions)-1].outgoing = curve.startTangent
		piece.points = append(piece.points, curve.points[1:]...)
		piece.joins = append(piece.joins, make([]bool, len(curve.points)-1)...)
		piece.directions = append(piece.directions, make([]strokePathDirection, len(curve.points)-1)...)
		piece.directions[len(piece.directions)-1].incoming = curve.endTangent
		piece.figureEnd = i == count-1
		current = segment.Point
	}
	flush()
	if figure.IsClosed && len(pieces) > 0 && pieces[0].figureStart && pieces[len(pieces)-1].figureEnd {
		pieces = strokePathClosePieces(pieces, 1)
	}
	return pieces, nil
}

// geometryMatrixSingular 精确区分奇异矩阵，不因逆矩阵超出浮点范围而误判
// 入参: m 系数均为有限值的仿射矩阵
// 返回: bool 线性部分是否不可逆
func geometryMatrixSingular(m Matrix) bool {
	return geometryMatrixOrientation(m) == 0
}

// geometryMatrixOrientation 精确判定线性变换的方向，乘积溢出或接近相消时使用有理数
// 入参: m 系数均为有限值的仿射矩阵
// 返回: int 保向为1，反向为负1，奇异为0
func geometryMatrixOrientation(m Matrix) int {
	p, q := m.A*m.D, m.B*m.C
	bound := (math.Abs(p) + math.Abs(q)) * 8 * (math.Nextafter(1, 2) - 1)
	if finite3(p, q, bound) && math.Abs(p-q) > bound {
		if p > q {
			return 1
		}
		return -1
	}
	a, b := new(big.Rat).SetFloat64(m.A), new(big.Rat).SetFloat64(m.B)
	c, d := new(big.Rat).SetFloat64(m.C), new(big.Rat).SetFloat64(m.D)
	return new(big.Rat).Mul(a, d).Cmp(new(big.Rat).Mul(b, c))
}

// strokePathCompose 组合中心线变换，使用稳定线性组合避免中间乘积溢出
// 入参: outer 后应用的变换, inner 先应用的变换
// 返回: Matrix 组合变换，结果仍由调用方检查有限性及精度
func strokePathCompose(outer, inner Matrix) Matrix {
	return Matrix{
		A: geometryLinearCombination(0, outer.A, inner.A, outer.C, inner.B),
		B: geometryLinearCombination(0, outer.B, inner.A, outer.D, inner.B),
		C: geometryLinearCombination(0, outer.A, inner.C, outer.C, inner.D),
		D: geometryLinearCombination(0, outer.B, inner.C, outer.D, inner.D),
		E: geometryLinearCombination(outer.E, outer.A, inner.E, outer.C, inner.F),
		F: geometryLinearCombination(outer.F, outer.B, inner.E, outer.D, inner.F),
	}
}

// strokePathDevicePiece 将已完成虚线切分的片段转换为设备坐标，不改变原始虚线相位
// 入参: piece 描边空间片段, transform 有效设备变换
// 返回: strokePathPiece 独立设备中心线, error 坐标或方向表示范围错误
func strokePathDevicePiece(piece strokePathPiece, transform Matrix) (strokePathPiece, error) {
	result := piece
	result.points = make([]Point, len(piece.points))
	result.directions = make([]strokePathDirection, len(piece.directions))
	for i, point := range piece.points {
		value, err := geometryFillPoint(transform, point)
		if err != nil {
			return strokePathPiece{}, err
		}
		result.points[i] = value
	}
	for i, direction := range piece.directions {
		var err error
		result.directions[i].incoming, err = strokePathDeviceDirection(direction.incoming, transform)
		if err != nil {
			return strokePathPiece{}, err
		}
		result.directions[i].outgoing, err = strokePathDeviceDirection(direction.outgoing, transform)
		if err != nil {
			return strokePathPiece{}, err
		}
	}
	for _, entry := range []struct {
		source Point
		target *Point
	}{{piece.startDir, &result.startDir}, {piece.endDir, &result.endDir}} {
		value, err := strokePathDeviceDirection(entry.source, transform)
		if err != nil {
			return strokePathPiece{}, err
		}
		*entry.target = value
	}
	return result, nil
}

// strokePathDeviceDirection 将非零单位切线转换为设备方向，保留表示未指定切线的零值
// 入参: direction 描边空间方向, transform 有效设备变换
// 返回: Point 设备空间单位方向, error 切线超出表示范围错误
func strokePathDeviceDirection(direction Point, transform Matrix) (Point, error) {
	if direction == (Point{}) {
		return Point{}, nil
	}
	x := geometryLinearCombination(0, transform.A, direction.X, transform.C, direction.Y)
	y := geometryLinearCombination(0, transform.B, direction.X, transform.D, direction.Y)
	if !finite2(x, y) || x == 0 && y == 0 {
		return Point{}, fmt.Errorf("%w: nominal stroke tangent precision", ErrLimit)
	}
	return strokeOutlineDirection(Point{}, Point{x, y}), nil
}

// strokePathDashMode 在相位归一化前精确判定虚线间隙与标称线宽模式
// 入参: pattern 原始虚线数组, offset 原始偏移
// 返回: bool 是否存在非零间隙, bool 是否使用标称线宽约定, error 数组或资源限制错误
func strokePathDashMode(pattern []float64, offset float64) (bool, bool, error) {
	if len(pattern)%2 != 0 || !finite1(offset) {
		return false, false, fmt.Errorf("%w: stroke dash mode", ErrInvalid)
	}
	if len(pattern) > strokeDashMaxPattern {
		return false, false, fmt.Errorf("%w: stroke dash pattern size", ErrLimit)
	}
	period := new(big.Rat)
	dashed := false
	for i, value := range pattern {
		if !finite1(value) || value < 0 {
			return false, false, fmt.Errorf("%w: stroke dash entry", ErrInvalid)
		}
		period.Add(period, new(big.Rat).SetFloat64(value))
		dashed = dashed || i%2 != 0 && value > 0
	}
	nominal := len(pattern) != 0 && new(big.Rat).SetFloat64(offset).Cmp(period.Neg(period)) < 0
	return dashed, nominal, nil
}

// strokePathRunsContext 在支持取消检查的条件下展开原始段并在未描边段处分组
// 入参: ctx 取消Context, figure 原始子路径, geometry 几何变换, device 设备误差度量变换, tolerance 设备展开误差, lengthTolerance 单段弧长误差, angularTolerance 切线角度上限, remaining 剩余中心线点数
// 返回: []strokePathRun 按原始顺序排列的描边连续段, error 展开、数值限制或取消错误
func strokePathRunsContext(ctx context.Context, figure GeometryFigure, geometry, device Matrix, tolerance, lengthTolerance, angularTolerance float64, remaining *int) ([]strokePathRun, error) {
	var runs []strokePathRun
	var run strokePathRun
	current := figure.StartPoint
	count := len(figure.Segments)
	if figure.IsClosed {
		count++
	}
	if count == 0 {
		if *remaining < 2 {
			return nil, fmt.Errorf("%w: stroke centerline budget", ErrLimit)
		}
		point, err := geometryFillPoint(geometry, current)
		if err != nil {
			return nil, err
		}
		*remaining -= 2
		return []strokePathRun{{points: []Point{point, point}, joins: []bool{false, false}, distance: []float64{0, 0}, lengthBounds: make([]strokeDistanceRange, 2), start: true, end: true}}, nil
	}
	for i := range count {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		segment := GeometrySegment{Kind: GeometryLine, Point: figure.StartPoint, IsStroked: true}
		if i < len(figure.Segments) {
			segment = figure.Segments[i]
		}
		if !segment.IsStroked {
			if len(run.points) != 0 {
				runs = append(runs, run)
				run = strokePathRun{}
			}
			current = segment.Point
			continue
		}
		curve, err := strokeFlattenSegmentAngle(current, segment, geometry, device, tolerance, lengthTolerance, angularTolerance, *remaining)
		if err != nil {
			return nil, err
		}
		*remaining -= len(curve.points)
		if len(run.points) == 0 {
			run.points = append(run.points, curve.points[0])
			run.joins = append(run.joins, false)
			run.directions = append(run.directions, strokePathDirection{})
			run.lengthErrors = append(run.lengthErrors, 0)
			run.start = i == 0
		} else {
			run.joins[len(run.joins)-1] = true
		}
		prefixError := run.lengthErrors[len(run.lengthErrors)-1]
		for j := 1; j < len(curve.points); j++ {
			run.lengthErrors = append(run.lengthErrors, strokeCurveUp(prefixError+curve.lengthErrors[j]))
		}
		run.directions[len(run.directions)-1].outgoing = curve.startTangent
		run.points = append(run.points, curve.points[1:]...)
		run.joins = append(run.joins, make([]bool, len(curve.points)-1)...)
		run.directions = append(run.directions, make([]strokePathDirection, len(curve.points)-1)...)
		run.directions[len(run.directions)-1].incoming = curve.endTangent
		run.end = i == count-1
		current = segment.Point
	}
	if len(run.points) != 0 {
		runs = append(runs, run)
	}
	for i := range runs {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		if err := strokePathMeasure(&runs[i]); err != nil {
			return nil, err
		}
	}
	return runs, nil
}

// strokePathPiecesContext 在支持取消检查的条件下按连续段独立重启虚线相位并切分片段
// 入参: ctx 取消Context, runs 有弧长定位的描边连续段, closed 原始子路径是否闭合, path 原始描边样式, dashed 是否需要虚线切分, angle 切线角预算, tolerance 弧长定位预算, maxPieces 非负片段数量上限, work 剩余虚线定位工作量
// 返回: []strokePathPiece 描边片段, error 虚线、资源限制或取消错误
func strokePathPiecesContext(ctx context.Context, runs []strokePathRun, closed bool, path *Path, dashed bool, angle, tolerance float64, maxPieces int, work *int) ([]strokePathPiece, error) {
	var pieces []strokePathPiece
	firstRunEnd := 0
	remaining := maxPieces
	for i, run := range runs {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		length := run.distance[len(run.distance)-1]
		spans := []strokeDashSpan{{0, length}}
		if dashed {
			var err error
			spans, err = strokePathDashSpans(run, path, angle, tolerance, maxPieces-len(pieces), work)
			if err != nil {
				return nil, err
			}
		}
		if len(spans) > maxPieces-len(pieces) {
			return nil, fmt.Errorf("%w: stroke piece budget", ErrLimit)
		}
		for spanIdx, span := range spans {
			if spanIdx&63 == 0 {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
			}
			piece, err := strokePathSlice(run, span, remaining)
			if err != nil {
				return nil, err
			}
			remaining -= len(piece.points)
			piece.figureStart = span.start == 0 && run.start
			piece.figureEnd = span.end == length && run.end
			piece.positive = span.end > span.start
			piece.startCap, piece.endCap = LineCapFlat, LineCapFlat
			if dashed {
				piece.startCap, piece.endCap = path.StrokeDashCap, path.StrokeDashCap
			}
			if !closed && span.start == 0 && run.start {
				piece.startCap = path.StrokeStartLineCap
			}
			if !closed && span.end == length && run.end {
				piece.endCap = path.StrokeEndLineCap
			}
			pieces = append(pieces, piece)
		}
		if i == 0 {
			firstRunEnd = len(pieces)
		}
	}
	if closed && len(pieces) > 0 && firstRunEnd > 0 && runs[0].start && runs[len(runs)-1].end {
		pieces = strokePathClosePieces(pieces, firstRunEnd)
	}
	return pieces, nil
}

// strokePathClosePieces 按连续描边邻域连接闭合缝，独立零长虚线仍保留端帽
// 入参: pieces 已切分的描边片段, firstRunEnd 首个连续段的片段结束索引
// 返回: []strokePathPiece 完成闭合连接后的片段
func strokePathClosePieces(pieces []strokePathPiece, firstRunEnd int) []strokePathPiece {
	if len(pieces) == 1 && pieces[0].figureStart && pieces[0].figureEnd {
		pieces[0].closed = true
		pieces[0].startCap, pieces[0].endCap = LineCapFlat, LineCapFlat
		return pieces
	}
	firstIndex, lastIndex := -1, -1
	for i := 0; i < firstRunEnd; i++ {
		if pieces[i].figureStart && pieces[i].positive {
			firstIndex = i
			break
		}
	}
	for i := len(pieces) - 1; i >= 0; i-- {
		if pieces[i].figureEnd && pieces[i].positive {
			lastIndex = i
			break
		}
	}
	if firstIndex < 0 || lastIndex < 0 {
		return pieces
	}
	first, last := &pieces[firstIndex], &pieces[lastIndex]
	if firstIndex == lastIndex {
		first.closed = true
		first.startCap, first.endCap = LineCapFlat, LineCapFlat
		return pieces
	}
	last.joins[len(last.joins)-1] = true
	last.directions[len(last.directions)-1].outgoing = first.directions[0].outgoing
	last.points = append(last.points, first.points[1:]...)
	last.joins = append(last.joins, first.joins[1:]...)
	last.directions = append(last.directions, first.directions[1:]...)
	last.endDir, last.endCap = first.endDir, first.endCap
	last.figureStart, last.figureEnd = false, false
	copy(pieces[firstIndex:], pieces[firstIndex+1:])
	pieces[len(pieces)-1] = strokePathPiece{}
	return pieces[:len(pieces)-1]
}

// strokePathSlice 用累计距离截取折线，原始连接点及零长度段保留在片段内
// 入参: run 描边连续段, span 已限制到连续段距离范围的闭区间, maxPoints 片段点数上限
// 返回: strokePathPiece 独立的中心线片段, error 点数超出预算错误
func strokePathSlice(run strokePathRun, span strokeDashSpan, maxPoints int) (strokePathPiece, error) {
	n := len(run.points)
	begin := sort.Search(n, func(i int) bool { return run.distance[i] > span.start })
	finish := sort.Search(n, func(i int) bool { return run.distance[i] >= span.end })
	if span.start == 0 {
		begin = 1
	}
	if span.end == run.distance[n-1] {
		finish = n - 1
	}
	begin, finish = max(1, begin), min(n-1, finish)
	count := max(0, finish-begin) + 2
	if count > maxPoints {
		return strokePathPiece{}, fmt.Errorf("%w: stroke piece point budget", ErrLimit)
	}
	start, startDir := strokePathPosition(run, span.start, true)
	end, endDir := strokePathPosition(run, span.end, false)
	piece := strokePathPiece{points: make([]Point, 1, count), joins: make([]bool, 1, count), directions: make([]strokePathDirection, 1, count), startDir: startDir, endDir: endDir}
	piece.points[0] = start
	piece.directions[0].outgoing = startDir
	for i := begin; i < finish; i++ {
		piece.points = append(piece.points, run.points[i])
		piece.joins = append(piece.joins, run.joins[i])
		direction := strokePathDirection{}
		if len(run.directions) != 0 {
			direction = run.directions[i]
		}
		piece.directions = append(piece.directions, direction)
	}
	piece.points = append(piece.points, end)
	piece.joins = append(piece.joins, false)
	piece.directions = append(piece.directions, strokePathDirection{incoming: endDir})
	return piece, nil
}

// strokePathPosition 在累计距离中定位坐标和单侧方向，完全退化时采用正横轴
// 入参: run 描边连续段, distance 距离坐标, outgoing 是否选择出射侧
// 返回: Point 中心线坐标, Point 正向单位方向
func strokePathPosition(run strokePathRun, distance float64, outgoing bool) (Point, Point) {
	i := strokePathPositionIndex(run, distance, outgoing)
	a, b := run.points[i-1], run.points[i]
	if a == b {
		return a, Point{1, 0}
	}
	fraction := (distance - run.distance[i-1]) / (run.distance[i] - run.distance[i-1])
	point := Point{geometryLinearCombination(0, a.X, 1-fraction, b.X, fraction), geometryLinearCombination(0, a.Y, 1-fraction, b.Y, fraction)}
	if distance == run.distance[i-1] {
		point = a
	} else if distance == run.distance[i] {
		point = b
	}
	direction := strokeOutlineDirection(a, b)
	if len(run.directions) != 0 {
		if distance == run.distance[i-1] && run.directions[i-1].outgoing != (Point{}) {
			direction = run.directions[i-1].outgoing
		} else if distance == run.distance[i] && run.directions[i].incoming != (Point{}) {
			direction = run.directions[i].incoming
		}
	}
	return point, direction
}

// strokePathPositionIndex 通过累计距离二分定位单侧弦，跳过任意数量的连续零长段
// 入参: run 至少含两个顶点的连续段, distance 段内距离, outgoing 是否采用出射侧
// 返回: int 弦终点索引，完全退化时为1
func strokePathPositionIndex(run strokePathRun, distance float64, outgoing bool) int {
	n := len(run.distance)
	i := sort.Search(n, func(i int) bool {
		if outgoing {
			return run.distance[i] > distance
		}
		return run.distance[i] >= distance
	})
	if i == 0 {
		i = sort.Search(n, func(i int) bool { return run.distance[i] > run.distance[0] })
	}
	if i == n {
		i = sort.Search(n, func(i int) bool { return run.distance[i] >= run.distance[n-1] })
	}
	return max(1, i)
}

// normalizePathStrokeDefaults 为未显式指定的路径描边端帽、连接样式与斜接上限补齐ECMA-388默认值
// 入参: path 待补齐默认描边属性的路径
func normalizePathStrokeDefaults(path *Path) {
	if path.StrokeStartLineCap == "" {
		path.StrokeStartLineCap = LineCapFlat
	}
	if path.StrokeEndLineCap == "" {
		path.StrokeEndLineCap = LineCapFlat
	}
	if path.StrokeDashCap == "" {
		path.StrokeDashCap = LineCapFlat
	}
	if path.StrokeLineJoin == "" {
		path.StrokeLineJoin = LineJoinMiter
	}
	if path.StrokeMiterLimit == 0 {
		path.StrokeMiterLimit = 10
	}
}

// strokePointCompare 按字典序比较两个二维有限点坐标，供排序切片去重与邻接表二分查找使用
// 入参: a, b 待比较二维点
// 返回: int 小于返回-1，相等返回0，大于返回1
func strokePointCompare(a, b Point) int {
	if a.X < b.X {
		return -1
	}
	if a.X > b.X {
		return 1
	}
	if a.Y < b.Y {
		return -1
	}
	if a.Y > b.Y {
		return 1
	}
	return 0
}

// strokeFindOutNode 在按坐标排序的压缩邻接节点数组中二分定位指定起点
// 入参: nodes 有序顶点切片, pt 待查起点
// 返回: int 节点下标，未命中返回-1
func strokeFindOutNode(nodes []strokeOutNode, pt Point) int {
	lo, hi := 0, len(nodes)-1
	for lo <= hi {
		mid := int(uint(lo+hi) >> 1)
		cmp := strokePointCompare(nodes[mid].pt, pt)
		if cmp == 0 {
			return mid
		}
		if cmp < 0 {
			lo = mid + 1
		} else {
			hi = mid - 1
		}
	}
	return -1
}

// edgesToClosedGeometryContext 使用排序切片抵消反向共享边与压缩排序邻接表拼接闭合几何，消除大map分配
// 入参: ctx 可选取消Context, edges 输入有向边切片, cancelReverse 是否检查有限性并抵消反向共享边
// 返回: *Geometry 非零规则闭合几何, error 非有限坐标或取消错误
func edgesToClosedGeometryContext(ctx context.Context, edges []geometryEdge, cancelReverse bool) (*Geometry, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	result := &Geometry{FillRule: GeometryNonZero}
	if len(edges) == 0 {
		return result, nil
	}
	filtered := edges
	if cancelReverse {
		canon := make([]strokeCancelEdge, 0, len(edges))
		for i, edge := range edges {
			if i&255 == 0 {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
			}
			if !finite4(edge.start.X, edge.start.Y, edge.end.X, edge.end.Y) {
				return nil, fmt.Errorf("%w: non-finite stroke outline edge", ErrLimit)
			}
			if edge.start == edge.end {
				continue
			}
			if strokePointCompare(edge.start, edge.end) < 0 {
				canon = append(canon, strokeCancelEdge{a: edge.start, b: edge.end, dir: 1, seq: i})
			} else {
				canon = append(canon, strokeCancelEdge{a: edge.end, b: edge.start, dir: -1, seq: i})
			}
		}
		if len(canon) == 0 {
			return result, nil
		}
		slices.SortFunc(canon, func(x, y strokeCancelEdge) int {
			if cmp := strokePointCompare(x.a, y.a); cmp != 0 {
				return cmp
			}
			if cmp := strokePointCompare(x.b, y.b); cmp != 0 {
				return cmp
			}
			return x.seq - y.seq
		})
		keepSeq := make([]int, 0, len(canon))
		for i := 0; i < len(canon); {
			if i&255 == 0 {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
			}
			j := i + 1
			net := int(canon[i].dir)
			for j < len(canon) && canon[j].a == canon[i].a && canon[j].b == canon[i].b {
				net += int(canon[j].dir)
				j++
			}
			if net != 0 {
				wantDir := int8(1)
				need := net
				if net < 0 {
					wantDir = -1
					need = -net
				}
				for k := i; k < j && need > 0; k++ {
					if canon[k].dir == wantDir {
						keepSeq = append(keepSeq, canon[k].seq)
						need--
					}
				}
			}
			i = j
		}
		if len(keepSeq) == 0 {
			return result, nil
		}
		slices.Sort(keepSeq)
		filtered = make([]geometryEdge, len(keepSeq))
		for i, seq := range keepSeq {
			filtered[i] = edges[seq]
		}
	}
	outEdges := make([]strokeOutEdge, 0, len(filtered))
	used := make([]bool, len(filtered))
	for i, edge := range filtered {
		if i&255 == 0 {
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
		}
		if edge.start == edge.end {
			used[i] = true
			continue
		}
		outEdges = append(outEdges, strokeOutEdge{start: edge.start, idx: i})
	}
	if len(outEdges) == 0 {
		return result, nil
	}
	slices.SortFunc(outEdges, func(a, b strokeOutEdge) int {
		if cmp := strokePointCompare(a.start, b.start); cmp != 0 {
			return cmp
		}
		return a.idx - b.idx
	})
	nodes := make([]strokeOutNode, 0, len(outEdges))
	adj := make([]int, len(outEdges))
	for i := 0; i < len(outEdges); {
		j := i
		pt := outEdges[i].start
		for j < len(outEdges) && outEdges[j].start == pt {
			adj[j] = outEdges[j].idx
			j++
		}
		nodes = append(nodes, strokeOutNode{pt: pt, next: i, end: j})
		i = j
	}
	for i, edge := range filtered {
		if i&255 == 0 {
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
		}
		if used[i] {
			continue
		}
		used[i] = true
		start := edge.start
		current := edge.end
		segments := []GeometrySegment{{Kind: GeometryLine, Point: current, IsStroked: true}}
		steps := 0
		for current != start {
			steps++
			if steps&255 == 0 {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
			}
			nodeIdx := strokeFindOutNode(nodes, current)
			nextIdx := -1
			if nodeIdx >= 0 {
				node := &nodes[nodeIdx]
				for node.next < node.end {
					candidate := adj[node.next]
					node.next++
					if !used[candidate] {
						nextIdx = candidate
						break
					}
				}
			}
			if nextIdx < 0 {
				break
			}
			used[nextIdx] = true
			current = filtered[nextIdx].end
			if current != start {
				segments = append(segments, GeometrySegment{Kind: GeometryLine, Point: current, IsStroked: true})
			}
		}
		if current == start && len(segments) >= 2 {
			result.Figures = append(result.Figures, GeometryFigure{
				StartPoint: start,
				IsFilled:   true,
				IsClosed:   true,
				Segments:   segments,
			})
		}
	}
	return result, nil
}

// strokeFlattenSegmentAngle 以独立位置、长度和描边空间切线角度约束展开原始段，pi禁用角度检查
// 入参: start 原始起点, segment 原始段, geometryTransform 几何变换, deviceTransform 设备变换, tolerance 设备位置容差, lengthTolerance 长度容差, angularTolerance 弧度角容差, maxPoints 点数及细分预算
// 返回: strokeCurve 中心线及原始端点切线, error 非法输入或无法证明误差界的资源及精度错误
func strokeFlattenSegmentAngle(start Point, segment GeometrySegment, geometryTransform, deviceTransform Matrix, tolerance, lengthTolerance, angularTolerance float64, maxPoints int) (strokeCurve, error) {
	return strokeFlattenSegmentMode(start, segment, geometryTransform, deviceTransform, tolerance, lengthTolerance, angularTolerance, maxPoints, false)
}

// strokeFlattenSegmentSolid 以设备平坦度和切线角度约束展开实线原始段，跳过虚线专用弧长约束
// 入参: start 原始起点, segment 原始段, geometryTransform 几何变换, deviceTransform 设备变换, tolerance 设备位置容差, angularTolerance 弧度角容差, maxPoints 点数及细分预算
// 返回: strokeCurve 中心线及原始端点切线, error 非法输入或资源及精度错误
func strokeFlattenSegmentSolid(start Point, segment GeometrySegment, geometryTransform, deviceTransform Matrix, tolerance, angularTolerance float64, maxPoints int) (strokeCurve, error) {
	return strokeFlattenSegmentMode(start, segment, geometryTransform, deviceTransform, tolerance, 1, angularTolerance, maxPoints, true)
}

// strokeFlattenSegmentMode 按是否跳过弧长误差约束展开原始段
// 入参: start 原始起点, segment 原始段, geometryTransform 几何变换, deviceTransform 设备变换, tolerance 设备位置容差, lengthTolerance 长度容差, angularTolerance 弧度角容差, maxPoints 点数及细分预算, skipLength 是否跳过弧长误差约束
// 返回: strokeCurve 中心线及原始端点切线, error 非法输入或无法证明误差界的资源及精度错误
func strokeFlattenSegmentMode(start Point, segment GeometrySegment, geometryTransform, deviceTransform Matrix, tolerance, lengthTolerance, angularTolerance float64, maxPoints int, skipLength bool) (strokeCurve, error) {
	if !(finite4(start.X, start.Y, tolerance, lengthTolerance) && finite1(angularTolerance)) || tolerance <= 0 || !skipLength && lengthTolerance <= 0 || angularTolerance <= 0 || angularTolerance > math.Pi || maxPoints < 0 || !geometryFillMatrixFinite(geometryTransform) || !geometryFillMatrixFinite(deviceTransform) {
		return strokeCurve{}, fmt.Errorf("%w: invalid stroke flattening parameters", ErrInvalid)
	}
	if err := geometryFillValidateSegment(segment); err != nil {
		return strokeCurve{}, err
	}
	if maxPoints < 2 {
		return strokeCurve{}, fmt.Errorf("%w: stroke point budget exceeded", ErrLimit)
	}
	first, firstError, err := strokeCurveAffine(geometryTransform, start, Point{}, false)
	if err != nil {
		return strokeCurve{}, err
	}
	last, _, err := strokeCurveAffine(geometryTransform, segment.Point, Point{}, false)
	if err != nil {
		return strokeCurve{}, err
	}
	deviceTransform.E, deviceTransform.F = 0, 0
	norm := fastHypot(deviceTransform.A, deviceTransform.B) + fastHypot(deviceTransform.C, deviceTransform.D)
	if deviceTransform.B == 0 && deviceTransform.C == 0 {
		norm = max(math.Abs(deviceTransform.A), math.Abs(deviceTransform.D))
	}
	b := strokeCurveBuilder{origin: first, last: last, device: deviceTransform, deviceNorm: norm, originError: firstError, tolerance: tolerance, lengthTolerance: lengthTolerance, maxPoints: maxPoints, angularTolerance: angularTolerance, skipLength: skipLength}
	if angularTolerance < math.Pi {
		b.slope = max(0, math.Nextafter(math.Tan(min(angularTolerance, math.Pi/2))*(1-0x1p-45), 0))
	}
	b.result.points = make([]Point, 1, 2)
	b.result.lengthErrors = make([]float64, 1, 2)
	b.result.points[0] = first
	var p [4]Point
	var radius [4]float64
	n := 2
	local := [4]Point{start, segment.Point}
	if segment.Kind == GeometryQuadratic {
		n, local = 3, [4]Point{start, segment.Control1, segment.Point}
	} else if segment.Kind == GeometryCubic {
		n, local = 4, [4]Point{start, segment.Control1, segment.Control2, segment.Point}
	}
	for i := 1; i < n; i++ {
		p[i], radius[i], err = strokeCurveAffine(geometryTransform, local[i], start, true)
		if err != nil {
			return strokeCurve{}, err
		}
	}
	if segment.Kind == GeometryArc && start != segment.Point && segment.RadiusX != 0 && segment.RadiusY != 0 {
		err = b.arc(start, segment, geometryTransform)
	} else {
		if angularTolerance < math.Pi {
			b.angleInput, b.angleMatrix = local, geometryTransform
		}
		for i := 1; i < n; i++ {
			b.result.startTangent, err = strokeCurveTangent(geometryTransform, local[0], local[i])
			if err != nil {
				return strokeCurve{}, err
			}
			if b.result.startTangent != (Point{}) {
				break
			}
		}
		for i := n - 2; i >= 0; i-- {
			b.result.endTangent, err = strokeCurveTangent(geometryTransform, local[i], local[n-1])
			if err != nil {
				return strokeCurve{}, err
			}
			if b.result.endTangent != (Point{}) {
				break
			}
		}
		if n == 2 {
			_, rounding, e := b.output(p[1], true)
			bound := strokeCurveUp(rounding + radius[1])
			margin := (bound + firstError) * norm
			if norm == 0 || bound+firstError == 0 {
				margin = 0
			}
			if e != nil || !finite3(fastHypot(p[1].X, p[1].Y), bound, margin) || !skipLength && bound > lengthTolerance || margin > tolerance {
				return strokeCurve{}, fmt.Errorf("%w: stroke line precision or length range exhausted", ErrLimit)
			}
			if !b.bezierAngle(p, radius, n, first, last, 0, 1) {
				return strokeCurve{}, fmt.Errorf("%w: stroke line angular precision exhausted", ErrLimit)
			}
			err = b.appendPoint(last, bound)
		} else {
			err = b.bezierStart(p, radius, n)
		}
	}
	if err != nil {
		return strokeCurve{}, err
	}
	if !skipLength && (!finite1(b.result.lengthError) || b.result.lengthError > lengthTolerance) {
		return strokeCurve{}, fmt.Errorf("%w: stroke length precision exhausted", ErrLimit)
	}
	return b.result, nil
}

// strokeCurveAffine 以补偿残差计算常规仿射值，极端量级初始化才使用精确有理数
// 入参: m 仿射矩阵, p 目标点, base 差向量起点, vector 是否仅计算线性差向量
// 返回: Point 舍入结果, float64 舍入误差半径上界, error 表示范围错误
func strokeCurveAffine(m Matrix, p, base Point, vector bool) (Point, float64, error) {
	if m.A == 1 && m.B == 0 && m.C == 0 && m.D == 1 && (vector || m.E == 0 && m.F == 0) {
		if !vector {
			return p, 0, nil
		}
		q := Point{p.X - base.X, p.Y - base.Y}
		if finite2(q.X, q.Y) {
			e := fastHypot(strokeCurveSumError(p.X, -base.X, q.X), strokeCurveSumError(p.Y, -base.Y, q.Y))
			if finite1(e) {
				return q, strokeCurveUp(e), nil
			}
		}
	}
	ordinary := true
	for _, value := range [...]float64{m.A, m.B, m.C, m.D, m.E, m.F, p.X, p.Y, base.X, base.Y} {
		if value != 0 && (math.Abs(value) < 0x1p-400 || math.Abs(value) > 0x1p400) {
			ordinary = false
			break
		}
	}
	if ordinary {
		x, y, ex, ey := p.X, p.Y, 0.0, 0.0
		if vector {
			x, y = p.X-base.X, p.Y-base.Y
			ex, ey = strokeCurveSumError(p.X, -base.X, x), strokeCurveSumError(p.Y, -base.Y, y)
			m.E, m.F = 0, 0
		}
		vx, rx := strokeCurveAffineAxis(m.A, m.C, m.E, x, y, ex, ey)
		vy, ry := strokeCurveAffineAxis(m.B, m.D, m.F, x, y, ex, ey)
		return Point{vx, vy}, strokeCurveUp(fastHypot(rx, ry)), nil
	}
	return strokeCurveAffineExact(m, p, base, vector)
}

// strokeCurveAffineExact 用有理数处理极端量级和切线消减，不用于常规细分循环
// 入参: m 仿射矩阵, p 目标点, base 差向量起点, vector 是否计算线性差向量
// 返回: Point 舍入结果, float64 舍入误差半径, error 表示范围错误
func strokeCurveAffineExact(m Matrix, p, base Point, vector bool) (Point, float64, error) {
	var out Point
	var errors [2]float64
	for axis := 0; axis < 2; axis++ {
		a, c, e := m.A, m.C, m.E
		if axis == 1 {
			a, c, e = m.B, m.D, m.F
		}
		x, y := new(big.Rat).SetFloat64(p.X), new(big.Rat).SetFloat64(p.Y)
		if vector {
			x.Sub(x, new(big.Rat).SetFloat64(base.X))
			y.Sub(y, new(big.Rat).SetFloat64(base.Y))
			e = 0
		}
		x.Mul(x, new(big.Rat).SetFloat64(a))
		y.Mul(y, new(big.Rat).SetFloat64(c))
		x.Add(x, y).Add(x, new(big.Rat).SetFloat64(e))
		v, exact := x.Float64()
		if !finite1(v) {
			return Point{}, 0, fmt.Errorf("%w: stroke coordinate overflow", ErrLimit)
		}
		if !exact {
			x.Sub(x, new(big.Rat).SetFloat64(v)).Abs(x)
			errors[axis], _ = x.Float64()
			errors[axis] = math.Nextafter(errors[axis], math.Inf(1))
		}
		if axis == 0 {
			out.X = v
		} else {
			out.Y = v
		}
	}
	return out, strokeCurveUp(fastHypot(errors[0], errors[1])), nil
}

// strokeCurveTangent 从未平移的原始控制差求方向，消减区间改用精确运算
// 入参: m 几何矩阵, start 控制差起点, end 控制差终点
// 返回: Point 单位方向，精确零差返回零, error 非零方向无法表示的错误
func strokeCurveTangent(m Matrix, start, end Point) (Point, error) {
	v, radius, err := strokeCurveAffine(m, end, start, true)
	if err != nil {
		return Point{}, err
	}
	if radius > 0 && fastHypot(v.X, v.Y) <= 16*radius {
		v, radius, err = strokeCurveAffineExact(m, end, start, true)
		if err != nil {
			return Point{}, err
		}
	}
	if v == (Point{}) {
		if radius != 0 {
			return Point{}, fmt.Errorf("%w: stroke tangent underflow", ErrLimit)
		}
		return Point{}, nil
	}
	return strokeOutlineDirection(Point{}, v), nil
}

// strokeCurveAffineAxis 通过TwoSum和FMA残差给出常规量级仿射运算的舍入半径
// 入参: a 横向系数, c 纵向系数, e 平移, x 横坐标, y 纵坐标, ex 横坐标误差, ey 纵坐标误差
// 返回: float64 舍入坐标, float64 误差上界
func strokeCurveAffineAxis(a, c, e, x, y, ex, ey float64) (float64, float64) {
	u, v := a*x, c*y
	s := u + v
	value := s + e
	bound := strokeCurveUp(math.Abs(math.FMA(a, x, -u)) + math.Abs(math.FMA(c, y, -v)))
	bound = strokeCurveUp(bound + strokeCurveSumError(u, v, s))
	bound = strokeCurveUp(bound + strokeCurveSumError(s, e, value))
	bound = strokeCurveUp(bound + strokeCurveUp(math.Abs(a)*ex))
	bound = strokeCurveUp(bound + strokeCurveUp(math.Abs(c)*ey))
	return value, bound
}

// fastHypot 在安全浮点范围内直接通过硬件开方计算欧氏范数，仅在超大、极小或零值边界回退math.Hypot
// 入参: x 第一直角边, y 第二直角边
// 返回: float64 欧氏范数，NaN与Inf语义与math.Hypot一致
func fastHypot(x, y float64) float64 {
	if s := x*x + y*y; s >= 0x1p-900 && s < 0x1p1000 {
		return math.Sqrt(s)
	}
	return math.Hypot(x, y)
}

// strokeCurveUp 通过IEEE-754位操作向外扩展浮点上界，精确零不引入虚构误差且与math.Nextafter向正无穷方向逐比特等价
// 入参: value 输入数值
// 返回: float64 向上舍入的上界
func strokeCurveUp(value float64) float64 {
	bits := math.Float64bits(value)
	if bits < 0x7FF0000000000000 {
		if bits == 0 {
			return 0
		}
		return math.Float64frombits(bits + 1)
	}
	if bits <= 0x7FFFFFFFFFFFFFFF {
		return value
	}
	if bits == 0x8000000000000000 {
		return 0
	}
	if bits > 0xFFF0000000000000 {
		return value
	}
	return math.Float64frombits(bits - 1)
}

// strokeCurveRound 给出有限计算量的保守浮点舍入余量
// 入参: scale 计算尺度
// 返回: float64 舍入余量
func strokeCurveRound(scale float64) float64 {
	if scale == 0 {
		return 0
	}
	return max(math.SmallestNonzeroFloat64, math.Abs(scale)*0x1p-47)
}

// strokeCurveSumError 计算有限加法的舍入残差
// 入参: a 第一加数, b 第二加数, sum 已舍入和
// 返回: float64 绝对舍入误差
func strokeCurveSumError(a, b, sum float64) float64 {
	v := sum - a
	return math.Abs((a - (sum - v)) + (b - v))
}

// strokeCurveExactControls 精确变换原始控制差，供零导数及角度边界证书使用
// 入参: source 原始控制点, n 点数, m 几何变换
// 返回: [4]strokeCurveExact 相对首点的精确控制点
func strokeCurveExactControls(source [4]Point, n int, m Matrix) [4]strokeCurveExact {
	var out [4]strokeCurveExact
	for i := 0; i < n; i++ {
		dx := new(big.Rat).Sub(new(big.Rat).SetFloat64(source[i].X), new(big.Rat).SetFloat64(source[0].X))
		dy := new(big.Rat).Sub(new(big.Rat).SetFloat64(source[i].Y), new(big.Rat).SetFloat64(source[0].Y))
		for axis := 0; axis < 2; axis++ {
			a, c := m.A, m.C
			if axis == 1 {
				a, c = m.B, m.D
			}
			out[i][axis] = new(big.Rat).Add(new(big.Rat).Mul(dx, new(big.Rat).SetFloat64(a)), new(big.Rat).Mul(dy, new(big.Rat).SetFloat64(c)))
		}
	}
	return out
}

// strokeCurveExactLerp 对精确二维值进行仿射插值
// 入参: a 首值, b 末值, t 参数
// 返回: strokeCurveExact 插值结果
func strokeCurveExactLerp(a, b strokeCurveExact, t *big.Rat) strokeCurveExact {
	var out strokeCurveExact
	for axis := range out {
		out[axis] = new(big.Rat).Sub(b[axis], a[axis])
		out[axis].Mul(out[axis], t).Add(out[axis], a[axis])
	}
	return out
}

// strokeCurveExactSplit 按精确参数分割Bezier，保留非二进制尖点的位置和零导数
// 入参: p 控制点, n 点数, t 分割参数
// 返回: [4]strokeCurveExact 左段, [4]strokeCurveExact 右段
func strokeCurveExactSplit(p [4]strokeCurveExact, n int, t *big.Rat) ([4]strokeCurveExact, [4]strokeCurveExact) {
	var left, right [4]strokeCurveExact
	left[0], right[n-1] = p[0], p[n-1]
	for level := 1; level < n; level++ {
		for i := 0; i < n-level; i++ {
			p[i] = strokeCurveExactLerp(p[i], p[i+1], t)
		}
		left[level], right[n-level-1] = p[0], p[n-level-1]
	}
	return left, right
}

// strokeCurveExactFloat 将精确控制点转换为有限浮点及外扩误差半径
// 入参: value 精确二维值
// 返回: Point 近似值, float64 舍入半径, error 数值范围错误
func strokeCurveExactFloat(value strokeCurveExact) (Point, float64, error) {
	var p, e [2]float64
	for axis := range p {
		v, exact := value[axis].Float64()
		if !finite1(v) {
			return Point{}, 0, fmt.Errorf("%w: stroke angular control overflow", ErrLimit)
		}
		p[axis] = v
		if !exact {
			r := new(big.Rat).Sub(value[axis], new(big.Rat).SetFloat64(v))
			r.Abs(r)
			e[axis], _ = r.Float64()
			e[axis] = math.Nextafter(e[axis], math.Inf(1))
		}
	}
	return Point{p[0], p[1]}, strokeCurveUp(fastHypot(e[0], e[1])), nil
}

// strokeCurveExactCone 检查非负组合的导数向量是否位于实际输出弦的凸角锥中
// 入参: vector 精确导数向量, start 输出起点, end 输出终点, slope 保守角锥斜率
// 返回: bool 该向量是否获得证书，精确零向量不约束方向
func strokeCurveExactCone(vector strokeCurveExact, start, end Point, slope float64) bool {
	if vector[0].Sign() == 0 && vector[1].Sign() == 0 {
		return true
	}
	x := new(big.Rat).Sub(new(big.Rat).SetFloat64(end.X), new(big.Rat).SetFloat64(start.X))
	y := new(big.Rat).Sub(new(big.Rat).SetFloat64(end.Y), new(big.Rat).SetFloat64(start.Y))
	dot := new(big.Rat).Add(new(big.Rat).Mul(x, vector[0]), new(big.Rat).Mul(y, vector[1]))
	if dot.Sign() <= 0 {
		return false
	}
	cross := new(big.Rat).Sub(new(big.Rat).Mul(x, vector[1]), new(big.Rat).Mul(y, vector[0]))
	cross.Abs(cross)
	return cross.Cmp(dot.Mul(dot, new(big.Rat).SetFloat64(slope))) <= 0
}

// strokeCurveCone 检查带误差圆盘的导数控制向量，边界不确定时交给精确证书
// 入参: vector 导数向量, radius 误差半径, start 输出起点, end 输出终点, slope 角锥斜率
// 返回: int 正值表示已证明，负值表示证书不成立，零表示需要精确判定
func strokeCurveCone(vector Point, radius float64, start, end Point, slope float64) int {
	if vector == (Point{}) && radius == 0 {
		return 1
	}
	x, y := end.X-start.X, end.Y-start.Y
	scale, vscale := max(math.Abs(x), math.Abs(y)), max(math.Abs(vector.X), math.Abs(vector.Y))
	if !finite3(scale, vscale, radius) || scale == 0 || vscale == 0 {
		return 0
	}
	e := (strokeCurveSumError(end.X, -start.X, x) + strokeCurveSumError(end.Y, -start.Y, y)) / scale
	x, y = x/scale, y/scale
	u, v := vector.X/vscale, vector.Y/vscale
	margin := strokeCurveUp(2*(radius/vscale+e) + 0x1p-45)
	dot, cross := math.FMA(x, u, y*v), math.FMA(x, v, -y*u)
	if dot-margin > 0 && math.Abs(cross)+margin <= slope*(dot-margin) {
		return 1
	}
	if dot+margin < 0 || math.Abs(cross)-margin > slope*max(0, dot+margin) {
		return -1
	}
	return 0
}

// strokeCurveDerivativePolynomial 将精确Bezier导数转换为降序幂系数，省略公共正次数因子
// 入参: p 精确控制点, n 点数, axis 坐标轴
// 返回: [3]*big.Rat 二次、一次及常数系数
func strokeCurveDerivativePolynomial(p [4]strokeCurveExact, n, axis int) [3]*big.Rat {
	a, b := new(big.Rat), new(big.Rat)
	c := new(big.Rat).Sub(p[1][axis], p[0][axis])
	if n > 2 {
		d := new(big.Rat).Sub(p[2][axis], p[1][axis])
		b.Sub(d, c)
		if n > 3 {
			e := new(big.Rat).Sub(p[3][axis], p[2][axis])
			a.Sub(e, d).Sub(a, b)
			b.Mul(b, big.NewRat(2, 1))
		}
	}
	return [3]*big.Rat{a, b, c}
}

// strokeCurvePolynomialValue 精确计算二次多项式
// 入参: p 降序系数, t 参数
// 返回: *big.Rat 多项式值
func strokeCurvePolynomialValue(p [3]*big.Rat, t *big.Rat) *big.Rat {
	v := new(big.Rat).Mul(p[0], t)
	return v.Add(v, p[1]).Mul(v, t).Add(v, p[2])
}

// strokeCurveRegularBezier 通过单坐标导数控制区间严格同号排除内部零导数，避免常规曲线预先构造有理数
// 入参: p 浮点控制点, radius 舍入半径, n 点数
// 返回: bool 是否已证明至少一个导数分量始终非零
func strokeCurveRegularBezier(p [4]Point, radius [4]float64, n int) bool {
	for axis := 0; axis < 2; axis++ {
		positive, negative := true, true
		for i := 0; i < n-1; i++ {
			a, c := p[i].X, p[i+1].X
			if axis == 1 {
				a, c = p[i].Y, p[i+1].Y
			}
			d := c - a
			if !finite1(d) {
				positive, negative = false, false
				break
			}
			e := strokeCurveUp(strokeCurveSumError(c, -a, d) + radius[i] + radius[i+1])
			positive = positive && d > e
			negative = negative && d < -e
		}
		if positive || negative {
			return true
		}
	}
	return false
}

// strokeCurveRootIntervals 以有理数及定向平方根隔离二次多项式的内部简单实根
// 入参: p 降序精确系数
// 返回: [][2]*big.Rat 有序根区间, error 无法隔离端点附近根的精度错误
func strokeCurveRootIntervals(p [3]*big.Rat) ([][2]*big.Rat, error) {
	var roots [][2]*big.Rat
	if p[0].Sign() == 0 {
		if p[1].Sign() != 0 {
			r := new(big.Rat).Neg(new(big.Rat).Quo(p[2], p[1]))
			roots = append(roots, [2]*big.Rat{r, r})
		}
	} else {
		discriminant := new(big.Rat).Sub(new(big.Rat).Mul(p[1], p[1]), new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(p[0], p[2])))
		if discriminant.Sign() > 0 {
			lower := new(big.Float).SetPrec(256).SetMode(big.ToNegativeInf).SetRat(discriminant)
			upper := new(big.Float).SetPrec(256).SetMode(big.ToPositiveInf).SetRat(discriminant)
			lower.Sqrt(lower)
			upper.Sqrt(upper)
			lo, _ := lower.Rat(nil)
			hi, _ := upper.Rat(nil)
			denominator := new(big.Rat).Mul(big.NewRat(2, 1), p[0])
			for _, sign := range []int64{-1, 1} {
				a := new(big.Rat).Mul(big.NewRat(sign, 1), lo)
				c := new(big.Rat).Mul(big.NewRat(sign, 1), hi)
				a.Sub(a, p[1]).Quo(a, denominator)
				c.Sub(c, p[1]).Quo(c, denominator)
				if a.Cmp(c) > 0 {
					a, c = c, a
				}
				roots = append(roots, [2]*big.Rat{a, c})
			}
			if roots[0][0].Cmp(roots[1][0]) > 0 {
				roots[0], roots[1] = roots[1], roots[0]
			}
		}
	}
	inside := roots[:0]
	for _, root := range roots {
		if root[1].Sign() <= 0 || root[0].Cmp(big.NewRat(1, 1)) >= 0 {
			continue
		}
		if root[0].Sign() <= 0 || root[1].Cmp(big.NewRat(1, 1)) >= 0 {
			return nil, fmt.Errorf("%w: stroke stationary root isolation exhausted", ErrLimit)
		}
		inside = append(inside, root)
	}
	return inside, nil
}

// strokeCurveArcSquaredChord 精确计算接近直径时的归一化半弦平方，保留小圆心偏移
// 入参: start 原始起点, end 原始终点, rx 横半径, ry 纵半径, sin 旋转正弦, cos 旋转余弦
// 返回: *big.Rat 归一化半弦平方
func strokeCurveArcSquaredChord(start, end Point, rx, ry, sin, cos float64) *big.Rat {
	dx := new(big.Rat).Sub(new(big.Rat).SetFloat64(start.X), new(big.Rat).SetFloat64(end.X))
	dy := new(big.Rat).Sub(new(big.Rat).SetFloat64(start.Y), new(big.Rat).SetFloat64(end.Y))
	dx.Quo(dx, big.NewRat(2, 1))
	dy.Quo(dy, big.NewRat(2, 1))
	x := new(big.Rat).Add(new(big.Rat).Mul(dx, new(big.Rat).SetFloat64(cos)), new(big.Rat).Mul(dy, new(big.Rat).SetFloat64(sin)))
	y := new(big.Rat).Add(new(big.Rat).Mul(dx, new(big.Rat).SetFloat64(-sin)), new(big.Rat).Mul(dy, new(big.Rat).SetFloat64(cos)))
	x.Quo(x, new(big.Rat).SetFloat64(rx))
	y.Quo(y, new(big.Rat).SetFloat64(ry))
	x.Mul(x, x)
	y.Mul(y, y)
	return x.Add(x, y)
}

// strokeCurveArcPreciseDirection 在端点导数接近消减极限时区分代数零与微小非零切线
// 入参: x 半弦横坐标, y 半弦纵坐标, rx 横半径, ry 纵半径, sin 旋转正弦, cos 旋转余弦, chordExponent 半弦二进制缩放指数, m 几何线性变换, large 大弧标志, clockwise 顺时针标志, end 终点标志
// 返回: Point 正向单位切线，精确零导数返回零, error 切线方向无法可靠表示的错误
func strokeCurveArcPreciseDirection(x, y, rx, ry, sin, cos float64, chordExponent int, m Matrix, large, clockwise, end bool) (Point, error) {
	rat := func(v float64) *big.Rat { return new(big.Rat).SetFloat64(v) }
	mul := func(a, b *big.Rat) *big.Rat { return new(big.Rat).Mul(a, b) }
	add := func(a, b *big.Rat) *big.Rat { return new(big.Rat).Add(a, b) }
	xr, yr, rxx, ryy := rat(x), rat(y), rat(rx), rat(ry)
	if chordExponent != 0 {
		shift := new(big.Int).Lsh(big.NewInt(1), uint(max(chordExponent, -chordExponent)))
		factor := new(big.Rat).SetInt(shift)
		if chordExponent < 0 {
			factor.Inv(factor)
		}
		xr.Mul(xr, factor)
		yr.Mul(yr, factor)
	}
	x2, y2, rx2, ry2 := mul(xr, xr), mul(yr, yr), mul(rxx, rxx), mul(ryy, ryy)
	denominator := add(mul(rx2, y2), mul(ry2, x2))
	if denominator.Sign() == 0 {
		return Point{}, fmt.Errorf("%w: stroke arc tangent normalization exhausted", ErrLimit)
	}
	radical := new(big.Rat).Quo(mul(rx2, ry2), denominator)
	radical.Sub(radical, rat(1))
	if radical.Sign() < 0 {
		radical.SetInt64(0)
	}
	ux := new(big.Rat).Neg(new(big.Rat).Quo(mul(rxx, yr), ryy))
	uy := new(big.Rat).Quo(mul(ryy, xr), rxx)
	if end {
		ux.Neg(ux)
		uy.Neg(uy)
	}
	vx, vy := new(big.Rat).Neg(xr), new(big.Rat).Neg(yr)
	if large == clockwise {
		vx.Neg(vx)
		vy.Neg(vy)
	}
	rotation := func(a, b float64) (*big.Rat, *big.Rat) {
		return add(mul(rat(a), rat(cos)), mul(rat(b), rat(sin))), add(mul(rat(-a), rat(sin)), mul(rat(b), rat(cos)))
	}
	var values [2]*big.Float
	for axis := range values {
		a, c := m.A, m.C
		if axis == 1 {
			a, c = m.B, m.D
		}
		l, r := rotation(a, c)
		u, v := add(mul(l, ux), mul(r, uy)), add(mul(l, vx), mul(r, vy))
		values[axis] = new(big.Float).SetPrec(256)
		if (u.Sign() == 0 && (v.Sign() == 0 || radical.Sign() == 0)) || (u.Sign()*v.Sign() < 0 && mul(u, u).Cmp(mul(radical, mul(v, v))) == 0) {
			continue
		}
		f := new(big.Float).SetPrec(256).SetRat(radical)
		f.Sqrt(f).Mul(f, new(big.Float).SetPrec(256).SetRat(v))
		fu := new(big.Float).SetPrec(256).SetRat(u)
		values[axis].Add(fu, f)
		magnitude := new(big.Float).SetPrec(256).Add(new(big.Float).Abs(fu), new(big.Float).Abs(f))
		threshold := new(big.Float).SetPrec(256).SetMantExp(magnitude, -200)
		if new(big.Float).Abs(values[axis]).Cmp(threshold) <= 0 {
			return Point{}, fmt.Errorf("%w: stroke arc tangent precision exhausted", ErrLimit)
		}
	}
	scale := new(big.Float).Abs(values[0])
	if other := new(big.Float).Abs(values[1]); other.Cmp(scale) > 0 {
		scale = other
	}
	if scale.Sign() == 0 {
		return Point{}, nil
	}
	dx, _ := new(big.Float).SetPrec(256).Quo(values[0], scale).Float64()
	dy, _ := new(big.Float).SetPrec(256).Quo(values[1], scale).Float64()
	norm := fastHypot(dx, dy)
	if !clockwise {
		norm = -norm
	}
	return Point{dx / norm, dy / norm}, nil
}

// strokeCurveArcTangent 按正向参数求单位切线，零一阶导数时取单侧二阶导数
// 入参: p 径向量, q 切向量, angle 参数角, span 有向总角, end 是否为终点
// 返回: Point 单位切线，完全退化时为零
func strokeCurveArcTangent(p, q Point, angle, span float64, end bool) Point {
	s, c := math.Sincos(angle)
	sign := math.Copysign(1, span)
	v := Point{geometryLinearCombination(0, -s, p.X, c, q.X), geometryLinearCombination(0, -s, p.Y, c, q.Y)}
	if v == (Point{}) {
		sign = 1
		if end {
			sign = -1
		}
		v = Point{geometryLinearCombination(0, -c, p.X, -s, q.X), geometryLinearCombination(0, -c, p.Y, -s, q.Y)}
	}
	if v == (Point{}) || !finite2(v.X, v.Y) {
		return Point{}
	}
	v = strokeOutlineDirection(Point{}, v)
	return Point{sign * v.X, sign * v.Y}
}

// polygon 将局部凸多边形统一为正向绕序，再应用设备变换并添加闭合边
// 入参: center 局部锚点, points 缩放前的相对顶点，允许重复及共线顶点, scale 非负局部缩放
// 返回: error 数值表示或边数预算错误
func (b *strokeOutlineBuilder) polygon(center Point, points []Point, scale float64) error {
	for _, p := range points {
		if !finite2(p.X, p.Y) {
			return fmt.Errorf("%w: stroke outline coordinate overflow", ErrLimit)
		}
	}
	sign := 0
	for i := 1; i+1 < len(points); i++ {
		if points[i] == points[0] || points[i+1] == points[0] {
			continue
		}
		sign = strokeOutlineTriangleSign([3]Point{points[0], points[i], points[i+1]})
		if sign != 0 {
			break
		}
	}
	if sign == 0 {
		return nil
	}
	first, err := b.outlinePoint(center, points[0], scale)
	if err != nil {
		return err
	}
	previous := first
	for j := 1; j < len(points); j++ {
		i := j
		if sign < 0 {
			i = len(points) - j
		}
		next, err := b.outlinePoint(center, points[i], scale)
		if err != nil {
			return err
		}
		if err := b.fill.edge(previous, next); err != nil {
			return err
		}
		previous = next
	}
	return b.fill.edge(previous, first)
}

// round 添加正向参数角不大于半周的圆扇区，圆弧在设备空间受误差及细分预算约束
// 入参: center 局部圆心, from 单位起始半径, to 单位终止半径
// 返回: error 数值表示或预算错误
func (b *strokeOutlineBuilder) round(center, from, to Point) error {
	if !(finite6(center.X, center.Y, from.X, from.Y, to.X, to.Y) && finite1(b.radius)) || from == (Point{}) || to == (Point{}) || b.radius < 0 {
		return fmt.Errorf("%w: stroke round parameters", ErrInvalid)
	}
	turn := 0
	if from != to && from != (Point{-to.X, -to.Y}) {
		turn = strokeOutlineTriangleSign([3]Point{{}, from, to})
	}
	if turn < 0 {
		return fmt.Errorf("%w: stroke round exceeds half turn", ErrInvalid)
	}
	if turn == 0 && (from.X != 0 && math.Signbit(from.X) == math.Signbit(to.X) || from.X == 0 && math.Signbit(from.Y) == math.Signbit(to.Y)) {
		return nil
	}
	c, err := b.outlinePoint(center, Point{}, 1)
	if err != nil {
		return err
	}
	first, err := b.outlinePoint(center, from, b.radius)
	if err != nil {
		return err
	}
	last, err := b.outlinePoint(center, to, b.radius)
	if err != nil {
		return err
	}
	points, splits, ok, err := strokeRoundPoints(strokeMiterInterval{}, b, center, from, to, first, last, turn == 0)
	for precision := uint(128); !ok && err == nil && precision <= 4096; precision *= 2 {
		points, splits, ok, err = strokeRoundPoints(strokeMiterWide{precision: precision}, b, center, from, to, first, last, turn == 0)
	}
	if err != nil {
		return err
	}
	if !ok {
		return fmt.Errorf("%w: stroke round coordinate precision exceeds tolerance", ErrLimit)
	}
	b.fill.splits += splits
	previous := c
	for _, point := range points {
		if err := b.fill.edge(previous, point); err != nil {
			return err
		}
		previous = point
	}
	return b.fill.edge(previous, c)
}

// cap 构造半方形、半圆或等高三角形描边端帽
// 入参: p 端点, outward 向路径外侧的单位切向, cap 端帽枚举
// 返回: error 数值表示或预算错误
func (b *strokeOutlineBuilder) cap(p, outward Point, cap LineCap) error {
	n := Point{outward.Y, -outward.X}
	switch cap {
	case LineCapFlat:
		return nil
	case LineCapRound:
		return b.round(p, n, Point{-n.X, -n.Y})
	case LineCapSquare, LineCapTriangle:
		var vertices [4]Point
		right, err := b.outlinePoint(p, n, b.radius)
		if err != nil {
			return err
		}
		left, err := b.outlinePoint(p, Point{-n.X, -n.Y}, b.radius)
		if err != nil {
			return err
		}
		vertices[0] = right
		if cap == LineCapTriangle {
			vertices[1], err = b.outlinePoint(p, outward, b.radius)
			vertices[2] = left
			if err != nil {
				return err
			}
			return b.devicePolygon(vertices[:3])
		}
		vertices[1], err = b.outlineCombination(p, n, outward, b.radius)
		if err != nil {
			return err
		}
		vertices[2], err = b.outlineCombination(p, Point{-n.X, -n.Y}, outward, b.radius)
		if err != nil {
			return err
		}
		vertices[3] = left
		return b.devicePolygon(vertices[:])
	}
	return fmt.Errorf("%w: stroke cap", ErrInvalid)
}

// join 补齐路径外角连接，Miter超限时在角平分线法向平面裁剪
// 入参: p 连接点, incoming 入射单位方向, outgoing 出射单位方向, join 连接枚举, limit 有效尖角限制
// 返回: error 数值表示或预算错误
func (b *strokeOutlineBuilder) join(p, incoming, outgoing Point, join LineJoin, limit float64) error {
	if join == LineJoinMiter {
		return b.miter(p, incoming, outgoing, limit)
	}
	cross := strokeOutlineTriangleSign([3]Point{{}, incoming, outgoing})
	dot := incoming.X*outgoing.X + incoming.Y*outgoing.Y
	if cross == 0 && dot >= 0 {
		return nil
	}
	n1, n2 := Point{incoming.Y, -incoming.X}, Point{outgoing.Y, -outgoing.X}
	if cross < 0 {
		n1, n2 = Point{-n1.X, -n1.Y}, Point{-n2.X, -n2.Y}
	}
	if join == LineJoinRound {
		if cross < 0 {
			n1, n2 = n2, n1
		}
		return b.round(p, n1, n2)
	}
	if join == LineJoinBevel {
		return b.polygon(p, []Point{{}, n1, n2}, b.radius)
	}
	return fmt.Errorf("%w: stroke join", ErrInvalid)
}

// outlinePoint 在设备空间检查缩放偏移与锚点的总舍入误差，极端抵消时直接计算精确仿射式
// 入参: center 描边空间锚点, offset 未缩放偏移, scale 偏移比例
// 返回: Point 设备坐标, error 无法满足坐标误差预算的错误
func (b *strokeOutlineBuilder) outlinePoint(center, offset Point, scale float64) (Point, error) {
	return b.outlineCombination(center, offset, Point{}, scale)
}

// outlineCombination 保留两个方向分量之和与半宽乘积的完整仿射表达式，避免端帽角点预舍入
// 入参: center 描边空间锚点, offset 第一偏移, extra 第二偏移, scale 公共比例
// 返回: Point 设备坐标, error 表示范围或数值精度错误
func (b *strokeOutlineBuilder) outlineCombination(center, offset, extra Point, scale float64) (Point, error) {
	m := b.transform
	var result Point
	combined := Point{offset.X + extra.X, offset.Y + extra.Y}
	sx, sy := combined.X*scale, combined.Y*scale
	underflow := scale != 0 && (combined.X != 0 && math.Abs(sx) < 0x1p-1022 || combined.Y != 0 && math.Abs(sy) < 0x1p-1022)
	tolQuarter := b.fill.tolerance / 4
	absScale := math.Abs(scale)
	absX := math.Abs(center.X) + (math.Abs(offset.X)+math.Abs(extra.X))*absScale
	absY := math.Abs(center.Y) + (math.Abs(offset.Y)+math.Abs(extra.Y))*absScale
	fastReady := !underflow && finite4(sx, sy, absX, absY) && absX <= 0x1p900 && absY <= 0x1p900
	intervalInit := false
	var x, y strokeMiterInterval
	for axis := 0; axis < 2; axis++ {
		a, c, e := m.A, m.C, m.E
		if axis == 1 {
			a, c, e = m.B, m.D, m.F
		}
		anchor := geometryLinearCombination(e, a, center.X, c, center.Y)
		value := math.NaN()
		if finite3(anchor, sx, sy) {
			value = geometryLinearCombination(anchor, a, sx, c, sy)
		}
		accepted := false
		if fastReady && finite1(value) {
			mag := math.Abs(e) + math.Abs(a)*absX + math.Abs(c)*absY
			if finite1(mag) && mag <= 0x1p900 && mag*0x1p-46+0x1p-900 <= tolQuarter {
				accepted = true
			}
		}
		if !accepted {
			if !intervalInit {
				constant := strokeMiterInterval{}.constant
				x = constant(center.X).add(constant(offset.X).add(constant(extra.X)).mul(constant(scale)))
				y = constant(center.Y).add(constant(offset.Y).add(constant(extra.Y)).mul(constant(scale)))
				intervalInit = true
			}
			constant := strokeMiterInterval{}.constant
			interval := x.mul(constant(a)).add(y.mul(constant(c))).add(constant(e))
			bound := math.Nextafter(max(value-interval.low, interval.high-value), math.Inf(1))
			if underflow || !finite2(value, bound) || bound > tolQuarter {
				xo := new(big.Rat).Add(new(big.Rat).SetFloat64(offset.X), new(big.Rat).SetFloat64(extra.X))
				yo := new(big.Rat).Add(new(big.Rat).SetFloat64(offset.Y), new(big.Rat).SetFloat64(extra.Y))
				xr := new(big.Rat).Add(new(big.Rat).SetFloat64(center.X), xo.Mul(xo, new(big.Rat).SetFloat64(scale)))
				yr := new(big.Rat).Add(new(big.Rat).SetFloat64(center.Y), yo.Mul(yo, new(big.Rat).SetFloat64(scale)))
				xr.Mul(xr, new(big.Rat).SetFloat64(a))
				yr.Mul(yr, new(big.Rat).SetFloat64(c))
				xr.Add(xr, yr).Add(xr, new(big.Rat).SetFloat64(e))
				value, _ = xr.Float64()
				if !finite1(value) {
					return Point{}, fmt.Errorf("%w: stroke outline coordinate overflow", ErrLimit)
				}
				xr.Sub(xr, new(big.Rat).SetFloat64(value)).Abs(xr)
				if xr.Cmp(new(big.Rat).SetFloat64(tolQuarter)) > 0 {
					return Point{}, fmt.Errorf("%w: stroke outline coordinate precision exceeds tolerance", ErrLimit)
				}
			}
		}
		if axis == 0 {
			result.X = value
		} else {
			result.Y = value
		}
	}
	return result, nil
}

// devicePolygon 将已验证的设备多边形顶点按变换绕向加入统一覆盖，不再次变换坐标
// 入参: points 设备空间凸多边形顶点
// 返回: error 边数预算错误
func (b *strokeOutlineBuilder) devicePolygon(points []Point) error {
	orientation := geometryMatrixOrientation(b.transform)
	sign := 0
	for i := 1; i+1 < len(points) && sign == 0; i++ {
		sign = strokeOutlineTriangleSign([3]Point{points[0], points[i], points[i+1]})
	}
	if sign == 0 || orientation == 0 {
		return nil
	}
	previous := points[0]
	for j := 1; j < len(points); j++ {
		i := j
		if sign != orientation {
			i = len(points) - j
		}
		if err := b.fill.edge(previous, points[i]); err != nil {
			return err
		}
		previous = points[i]
	}
	return b.fill.edge(previous, points[0])
}

// atLeast 检查浮点区间下界是否达到指定阈值
// 入参: value 阈值
// 返回: bool 是否可以证明不小于阈值
func (v strokeMiterInterval) atLeast(value float64) bool {
	return v.low >= value
}

// upperAbs 提取浮点区间绝对值的可靠上界
// 返回: float64 绝对值上界，无效区间返回正无穷
func (v strokeMiterInterval) upperAbs() float64 {
	if math.IsNaN(v.low) || math.IsNaN(v.high) {
		return math.Inf(1)
	}
	return max(math.Abs(v.low), math.Abs(v.high))
}

// near 检查共享截面坐标相对完整浮点区间的误差
// 入参: value 既有设备坐标, tolerance 坐标轴误差预算
// 返回: bool 是否获得误差证书
func (v strokeMiterInterval) near(value, tolerance float64) bool {
	bound := math.Nextafter(max(value-v.low, v.high-value), math.Inf(1))
	return finite4(v.low, v.high, value, bound) && bound <= tolerance
}

// atLeast 检查高精度区间下界是否达到指定阈值
// 入参: value 阈值
// 返回: bool 是否可以证明不小于阈值
func (v strokeMiterWide) atLeast(value float64) bool {
	return v.low != nil && v.low.Cmp(new(big.Float).SetFloat64(value)) >= 0
}

// upperAbs 向上舍入高精度区间绝对值上界
// 返回: float64 绝对值上界，无效或超范围区间返回正无穷
func (v strokeMiterWide) upperAbs() float64 {
	if v.low == nil {
		return math.Inf(1)
	}
	lo, hi := new(big.Float).Abs(v.low), new(big.Float).Abs(v.high)
	if lo.Cmp(hi) > 0 {
		hi = lo
	}
	value, accuracy := hi.Float64()
	if accuracy == big.Below {
		value = math.Nextafter(value, math.Inf(1))
	}
	return value
}

// near 检查共享截面坐标相对完整高精度区间的误差
// 入参: value 既有设备坐标, tolerance 坐标轴误差预算
// 返回: bool 是否获得误差证书
func (v strokeMiterWide) near(value, tolerance float64) bool {
	if v.low == nil || !finite1(value) {
		return false
	}
	x := new(big.Float).SetFloat64(value)
	e0 := v.operation(x, new(big.Float).Neg(v.low), big.ToPositiveInf, '+')
	e1 := v.operation(v.high, new(big.Float).Neg(x), big.ToPositiveInf, '+')
	budget := new(big.Float).SetFloat64(tolerance)
	return e0.Cmp(budget) <= 0 && e1.Cmp(budget) <= 0
}

// device 在完整设备仿射表达式末端计算圆上点或相对位移
// 入参: vector 单位方向或相对方向区间, relative 是否忽略锚点和平移
// 返回: [2]T 设备坐标或位移区间
func (b *strokeRoundBuilder[T]) device(vector [2]T, relative bool) [2]T {
	f := b.number.constant
	m := b.source.transform
	x, y := vector[0].mul(f(b.source.radius)), vector[1].mul(f(b.source.radius))
	if !relative {
		x, y = x.add(f(b.center.X)), y.add(f(b.center.Y))
	}
	x, y = x.mul(f(m.A)).add(y.mul(f(m.C))), x.mul(f(m.B)).add(y.mul(f(m.D)))
	if !relative {
		x, y = x.add(f(m.E)), y.add(f(m.F))
	}
	return [2]T{x, y}
}

// point 优先沿主体截面的仿射路径生成圆上点，不满足证书时采用区间中心候选
// 入参: vector 精确单位方向区间, approximate 常规浮点单位方向候选
// 返回: Point 设备坐标, bool 是否通过完整区间证书
func (b *strokeRoundBuilder[T]) point(vector [2]T, approximate Point) (Point, bool) {
	device := b.device(vector, false)
	tolerance := b.source.fill.tolerance / 8
	if finite2(approximate.X, approximate.Y) {
		candidate, err := b.source.outlinePoint(b.center, approximate, b.source.radius)
		if err == nil && device[0].near(candidate.X, tolerance) && device[1].near(candidate.Y, tolerance) {
			return candidate, true
		}
	}
	x, okX := device[0].coordinate(tolerance)
	y, okY := device[1].coordinate(tolerance)
	return Point{x, y}, okX && okY
}

// arc 用圆弧切线三角形到弦的设备距离上界决定是否接受叶片
// 入参: u 单位起始方向, v 单位终止方向, approximateU 起始浮点候选, approximateV 终止浮点候选, last 共享终点坐标, depth 当前二分深度
// 返回: bool 是否通过数值证书, error 深度或细分预算错误
func (b *strokeRoundBuilder[T]) arc(u, v [2]T, approximateU, approximateV, last Point, depth int) (bool, error) {
	f := b.number.constant
	sum := [2]T{u[0].add(v[0]), u[1].add(v[1])}
	squared := sum[0].square().add(sum[1].square())
	if squared.atLeast(1) {
		difference := u[0].sub(v[0]).square().add(u[1].sub(v[1]).square())
		factor := difference.quo(squared.mul(f(2)))
		delta := b.device([2]T{sum[0].mul(factor), sum[1].mul(factor)}, true)
		for _, component := range delta {
			uncertainty := component.sub(component).upperAbs()
			if !finite1(uncertainty) || uncertainty > max(b.source.fill.tolerance/32, component.upperAbs()*0x1p-32) {
				return false, nil
			}
		}
		bound := math.Nextafter(fastHypot(delta[0].upperAbs(), delta[1].upperAbs()), math.Inf(1))
		if bound <= b.source.fill.tolerance/2 {
			if len(b.points) >= b.maxPoints {
				return false, fmt.Errorf("%w: stroke round edge budget exceeded", ErrLimit)
			}
			b.points = append(b.points, last)
			return true, nil
		}
	}
	if depth >= 64 {
		return false, nil
	}
	middle := strokeRoundNormalize(sum)
	approximate := strokeOutlineDirection(Point{}, Point{approximateU.X + approximateV.X, approximateU.Y + approximateV.Y})
	point, ok := b.point(middle, approximate)
	if !ok {
		return false, nil
	}
	if b.splits >= b.maxSplits {
		return false, fmt.Errorf("%w: stroke round subdivision budget exceeded", ErrLimit)
	}
	b.splits++
	if ok, err := b.arc(u, middle, approximateU, approximate, point, depth+1); !ok || err != nil {
		return ok, err
	}
	return b.arc(middle, v, approximate, approximateV, last, depth+1)
}

// constant 构造精确浮点常量区间
// 入参: value 有限常量
// 返回: strokeMiterInterval 单点区间
func (v strokeMiterInterval) constant(value float64) strokeMiterInterval {
	return strokeMiterInterval{value, value}
}

// add 向外舍入区间加法
// 入参: w 加数
// 返回: strokeMiterInterval 结果区间
func (v strokeMiterInterval) add(w strokeMiterInterval) strokeMiterInterval {
	return strokeMiterInterval{math.Nextafter(v.low+w.low, math.Inf(-1)), math.Nextafter(v.high+w.high, math.Inf(1))}
}

// sub 向外舍入区间减法
// 入参: w 减数
// 返回: strokeMiterInterval 结果区间
func (v strokeMiterInterval) sub(w strokeMiterInterval) strokeMiterInterval {
	return v.add(strokeMiterInterval{-w.high, -w.low})
}

// mul 向外舍入带符号区间乘法
// 入参: w 乘数
// 返回: strokeMiterInterval 结果区间
func (v strokeMiterInterval) mul(w strokeMiterInterval) strokeMiterInterval {
	a, b, c, d := v.low*w.low, v.low*w.high, v.high*w.low, v.high*w.high
	return strokeMiterInterval{math.Nextafter(min(a, b, c, d), math.Inf(-1)), math.Nextafter(max(a, b, c, d), math.Inf(1))}
}

// quo 向外舍入正除数区间除法，包含零的除数留给高精度路径
// 入参: w 正除数
// 返回: strokeMiterInterval 结果区间
func (v strokeMiterInterval) quo(w strokeMiterInterval) strokeMiterInterval {
	if w.low <= 0 {
		return strokeMiterInterval{math.NaN(), math.NaN()}
	}
	a, b, c, d := v.low/w.low, v.low/w.high, v.high/w.low, v.high/w.high
	return strokeMiterInterval{math.Nextafter(min(a, b, c, d), math.Inf(-1)), math.Nextafter(max(a, b, c, d), math.Inf(1))}
}

// square 保留平方的非负范围，避免重复变量依赖产生负下界
// 返回: strokeMiterInterval 平方区间
func (v strokeMiterInterval) square() strokeMiterInterval {
	a, b := v.low*v.low, v.high*v.high
	lo := min(a, b)
	if v.low <= 0 && v.high >= 0 {
		lo = 0
	}
	return strokeMiterInterval{max(0, math.Nextafter(lo, math.Inf(-1))), math.Nextafter(max(a, b), math.Inf(1))}
}

// sqrt 向外舍入非负区间平方根
// 返回: strokeMiterInterval 平方根区间
func (v strokeMiterInterval) sqrt() strokeMiterInterval {
	return strokeMiterInterval{max(0, math.Nextafter(math.Sqrt(max(0, v.low)), math.Inf(-1))), math.Nextafter(math.Sqrt(v.high), math.Inf(1))}
}

// minimum 包围两种尖角延伸长度的较小值，临界处不猜测裁切分支
// 入参: w 另一长度区间
// 返回: strokeMiterInterval 最小值区间
func (v strokeMiterInterval) minimum(w strokeMiterInterval) strokeMiterInterval {
	return strokeMiterInterval{min(v.low, w.low), min(v.high, w.high)}
}

// coordinate 仅在整个设备坐标区间满足绝对误差时接受舍入值
// 入参: tolerance 坐标轴误差预算
// 返回: float64 坐标, bool 是否获得有限误差证书
func (v strokeMiterInterval) coordinate(tolerance float64) (float64, bool) {
	value := v.low/2 + v.high/2
	errorBound := math.Nextafter(max(value-v.low, v.high-value), math.Inf(1))
	return value, finite4(v.low, v.high, value, errorBound) && v.low <= v.high && errorBound <= tolerance
}

// constant 在当前精度构造精确的二进制浮点常量
// 入参: value 有限常量
// 返回: strokeMiterWide 单点区间
func (v strokeMiterWide) constant(value float64) strokeMiterWide {
	x := new(big.Float).SetPrec(v.precision).SetFloat64(value)
	return strokeMiterWide{x, x, v.precision}
}

// operation 对端点执行指定舍入方向的基本运算
// 入参: x 左值, y 右值, mode 舍入方向, operator 运算符
// 返回: *big.Float 运算结果
func (v strokeMiterWide) operation(x, y *big.Float, mode big.RoundingMode, operator byte) *big.Float {
	z := new(big.Float).SetPrec(v.precision).SetMode(mode)
	switch operator {
	case '+':
		return z.Add(x, y)
	case '*':
		return z.Mul(x, y)
	case '/':
		return z.Quo(x, y)
	default:
		return z.Sqrt(x)
	}
}

// add 计算向外舍入的高精度区间和
// 入参: w 加数
// 返回: strokeMiterWide 结果区间
func (v strokeMiterWide) add(w strokeMiterWide) strokeMiterWide {
	if v.low == nil || w.low == nil {
		return strokeMiterWide{precision: v.precision}
	}
	return strokeMiterWide{v.operation(v.low, w.low, big.ToNegativeInf, '+'), v.operation(v.high, w.high, big.ToPositiveInf, '+'), v.precision}
}

// sub 计算向外舍入的高精度区间差
// 入参: w 减数
// 返回: strokeMiterWide 结果区间
func (v strokeMiterWide) sub(w strokeMiterWide) strokeMiterWide {
	if w.low == nil {
		return strokeMiterWide{precision: v.precision}
	}
	return v.add(strokeMiterWide{new(big.Float).Neg(w.high), new(big.Float).Neg(w.low), v.precision})
}

// binary 计算乘除端点组合的向外舍入包围
// 入参: w 右区间, operator 乘法或除法
// 返回: strokeMiterWide 结果区间
func (v strokeMiterWide) binary(w strokeMiterWide, operator byte) strokeMiterWide {
	if v.low == nil || w.low == nil || operator == '/' && w.low.Sign() <= 0 {
		return strokeMiterWide{precision: v.precision}
	}
	var low, high *big.Float
	for _, x := range [2]*big.Float{v.low, v.high} {
		for _, y := range [2]*big.Float{w.low, w.high} {
			a, b := v.operation(x, y, big.ToNegativeInf, operator), v.operation(x, y, big.ToPositiveInf, operator)
			if low == nil || a.Cmp(low) < 0 {
				low = a
			}
			if high == nil || b.Cmp(high) > 0 {
				high = b
			}
		}
	}
	return strokeMiterWide{low, high, v.precision}
}

// mul 计算高精度区间积
// 入参: w 乘数
// 返回: strokeMiterWide 结果区间
func (v strokeMiterWide) mul(w strokeMiterWide) strokeMiterWide {
	return v.binary(w, '*')
}

// quo 计算正除数的高精度区间商
// 入参: w 除数
// 返回: strokeMiterWide 结果区间
func (v strokeMiterWide) quo(w strokeMiterWide) strokeMiterWide {
	return v.binary(w, '/')
}

// square 计算非负高精度平方区间
// 返回: strokeMiterWide 平方区间
func (v strokeMiterWide) square() strokeMiterWide {
	w := v.mul(v)
	if w.low != nil && w.low.Sign() < 0 {
		w.low = new(big.Float).SetPrec(v.precision)
	}
	return w
}

// sqrt 计算向外舍入的高精度平方根区间
// 返回: strokeMiterWide 平方根区间
func (v strokeMiterWide) sqrt() strokeMiterWide {
	if v.low == nil {
		return v
	}
	return strokeMiterWide{v.operation(v.low, nil, big.ToNegativeInf, 's'), v.operation(v.high, nil, big.ToPositiveInf, 's'), v.precision}
}

// minimum 包围高精度区间的最小值，避免裁切阈值附近的不稳定分支
// 入参: w 另一长度区间
// 返回: strokeMiterWide 最小值区间
func (v strokeMiterWide) minimum(w strokeMiterWide) strokeMiterWide {
	if v.low == nil || w.low == nil {
		return strokeMiterWide{precision: v.precision}
	}
	lo, hi := v.low, v.high
	if w.low.Cmp(lo) < 0 {
		lo = w.low
	}
	if w.high.Cmp(hi) < 0 {
		hi = w.high
	}
	return strokeMiterWide{lo, hi, v.precision}
}

// coordinate 验证最终float64坐标相对高精度区间两端的最大误差
// 入参: tolerance 坐标轴误差预算
// 返回: float64 坐标, bool 是否满足有限表示及绝对误差
func (v strokeMiterWide) coordinate(tolerance float64) (float64, bool) {
	if v.low == nil {
		return 0, false
	}
	mid := new(big.Float).SetPrec(v.precision).Add(v.low, v.high)
	mid.Quo(mid, new(big.Float).SetInt64(2))
	value, _ := mid.Float64()
	if !finite1(value) {
		return 0, false
	}
	x := new(big.Float).SetFloat64(value)
	e0 := v.operation(x, new(big.Float).Neg(v.low), big.ToPositiveInf, '+')
	e1 := v.operation(v.high, new(big.Float).Neg(x), big.ToPositiveInf, '+')
	budget := new(big.Float).SetFloat64(tolerance)
	return value, e0.Cmp(budget) <= 0 && e1.Cmp(budget) <= 0
}

// miter 以浮点区间作为常规路径，必要时有限次提升精度，裁切及设备舍入均不得静默超差
// 入参: p 连接点, incoming 入射方向, outgoing 出射方向, limit 有效尖角限制
// 返回: error 无法证明设备误差或边数预算不足的错误
func (b *strokeOutlineBuilder) miter(p, incoming, outgoing Point, limit float64) error {
	if !(finite6(p.X, p.Y, incoming.X, incoming.Y, outgoing.X, outgoing.Y) && finite2(limit, b.radius)) || incoming == (Point{}) || outgoing == (Point{}) || limit < 1 || b.radius < 0 {
		return fmt.Errorf("%w: stroke miter parameters", ErrInvalid)
	}
	turn := strokeOutlineTriangleSign([3]Point{{}, incoming, outgoing})
	if turn == 0 && (incoming.X != 0 && math.Signbit(incoming.X) == math.Signbit(outgoing.X) || incoming.X == 0 && math.Signbit(incoming.Y) == math.Signbit(outgoing.Y)) {
		return nil
	}
	tolerance := b.fill.tolerance / 4
	points, ok := strokeMiterCoordinates(strokeMiterInterval{}, p, incoming, outgoing, b.radius, limit, b.transform, tolerance, turn)
	for precision := uint(128); !ok && precision <= 4096; precision *= 2 {
		points, ok = strokeMiterCoordinates(strokeMiterWide{precision: precision}, p, incoming, outgoing, b.radius, limit, b.transform, tolerance, turn)
	}
	if !ok {
		return fmt.Errorf("%w: stroke miter coordinate precision exceeds tolerance", ErrLimit)
	}
	return b.devicePolygon(points[:])
}

// pathPieceContext 在支持取消检查的条件下扩展描边片段的连续轮廓带、连接与端帽
// 入参: ctx 取消Context, piece 中心线片段及端帽, style 原始描边参数
// 返回: error 数值、资源限制或取消错误
func (b *strokeOutlineBuilder) pathPieceContext(ctx context.Context, piece strokePathPiece, style strokeOutlineStyle) error {
	type strokePieceSegment struct {
		p, q             Point
		startDir, endDir Point
		joinPrev         bool
		gapPrev          bool
		explicitStart    bool
		explicitEnd      bool
	}
	segs := make([]strokePieceSegment, 0, max(0, len(piece.points)-1))
	first, previous := -1, -1
	for i := 1; i < len(piece.points); i++ {
		if i&63 == 0 {
			if err := checkContext(ctx); err != nil {
				return err
			}
		}
		p, q := piece.points[i-1], piece.points[i]
		if p == q {
			continue
		}
		direction := strokeOutlineDirection(p, q)
		startDirection, endDirection := direction, direction
		explicitStart, explicitEnd := false, false
		if len(piece.directions) != 0 {
			if piece.directions[i-1].outgoing != (Point{}) {
				startDirection, explicitStart = piece.directions[i-1].outgoing, true
			}
			if piece.directions[i].incoming != (Point{}) {
				endDirection, explicitEnd = piece.directions[i].incoming, true
			}
		}
		if first < 0 {
			first = i
		}
		segs = append(segs, strokePieceSegment{
			p: p, q: q, startDir: startDirection, endDir: endDirection,
			joinPrev: previous >= 0 && piece.joins[i-1], gapPrev: previous >= 0 && i-previous > 1,
			explicitStart: explicitStart, explicitEnd: explicitEnd,
		})
		previous = i
	}
	if len(segs) == 0 {
		if piece.closed {
			if err := b.round(piece.points[0], Point{1, 0}, Point{-1, 0}); err != nil {
				return err
			}
			return b.round(piece.points[0], Point{-1, 0}, Point{1, 0})
		}
		if err := b.cap(piece.points[0], Point{-piece.startDir.X, -piece.startDir.Y}, piece.startCap); err != nil {
			return err
		}
		return b.cap(piece.points[len(piece.points)-1], piece.endDir, piece.endCap)
	}
	firstDirection, lastDirection := segs[0].startDir, segs[len(segs)-1].endDir
	reversals := make([]bool, len(segs))
	for k := 1; k < len(segs); k++ {
		if segs[k].joinPrev || segs[k].gapPrev {
			continue
		}
		dot := segs[k-1].endDir.X*segs[k].startDir.X + segs[k-1].endDir.Y*segs[k].startDir.Y
		if math.Abs(dot) < 0.5 {
			return fmt.Errorf("%w: stroke subdivision direction continuity", ErrLimit)
		}
		if dot < 0 {
			reversals[k] = true
			continue
		}
		if !segs[k-1].explicitEnd && !segs[k].explicitStart && segs[k-1].endDir != segs[k].startDir {
			bisect := strokeOutlineDirection(Point{}, Point{segs[k-1].endDir.X + segs[k].startDir.X, segs[k-1].endDir.Y + segs[k].startDir.Y})
			segs[k-1].endDir, segs[k].startDir = bisect, bisect
		}
	}
	orientation := geometryMatrixOrientation(b.transform)
	var ribbonLeft, ribbonRight []Point
	flushRibbon := func() error {
		n := len(ribbonLeft)
		if n < 2 {
			ribbonLeft, ribbonRight = ribbonLeft[:0], ribbonRight[:0]
			return nil
		}
		if err := b.fill.edge(ribbonLeft[0], ribbonRight[0]); err != nil {
			return err
		}
		for i := 1; i < n; i++ {
			if err := b.fill.edge(ribbonRight[i-1], ribbonRight[i]); err != nil {
				return err
			}
		}
		if err := b.fill.edge(ribbonRight[n-1], ribbonLeft[n-1]); err != nil {
			return err
		}
		for i := n - 1; i >= 1; i-- {
			if err := b.fill.edge(ribbonLeft[i], ribbonLeft[i-1]); err != nil {
				return err
			}
		}
		ribbonLeft, ribbonRight = ribbonLeft[:0], ribbonRight[:0]
		return nil
	}
	emitFolded := func(vertices [4]Point) error {
		for _, triangle := range [][3]Point{{vertices[0], vertices[1], vertices[2]}, {vertices[0], vertices[2], vertices[3]}} {
			sign := strokeOutlineTriangleSign(triangle)
			if sign == 0 || orientation == 0 {
				continue
			}
			if sign != orientation {
				triangle[1], triangle[2] = triangle[2], triangle[1]
			}
			for i, point := range triangle {
				if err := b.fill.edge(point, triangle[(i+1)%3]); err != nil {
					return err
				}
			}
		}
		return nil
	}
	for k, seg := range segs {
		if k&63 == 0 {
			if err := checkContext(ctx); err != nil {
				return err
			}
		}
		if k > 0 {
			prev := segs[k-1]
			if seg.joinPrev || seg.gapPrev || reversals[k] || prev.endDir != seg.startDir {
				if err := flushRibbon(); err != nil {
					return err
				}
				if !reversals[k] {
					join, limit := LineJoinRound, style.miter
					if seg.joinPrev || seg.gapPrev {
						join = style.join
					}
					if seg.gapPrev {
						limit = 1
					}
					if err := b.join(seg.p, prev.endDir, seg.startDir, join, limit); err != nil {
						return err
					}
				}
			}
		}
		var startL, startR Point
		var err error
		if len(ribbonLeft) > 0 {
			startL, startR = ribbonLeft[len(ribbonLeft)-1], ribbonRight[len(ribbonRight)-1]
		} else {
			nStart := Point{-seg.startDir.Y, seg.startDir.X}
			startL, err = b.outlinePoint(seg.p, nStart, b.radius)
			if err != nil {
				return err
			}
			startR, err = b.outlinePoint(seg.p, Point{-nStart.X, -nStart.Y}, b.radius)
			if err != nil {
				return err
			}
		}
		nEnd := Point{-seg.endDir.Y, seg.endDir.X}
		endL, err := b.outlinePoint(seg.q, nEnd, b.radius)
		if err != nil {
			return err
		}
		endR, err := b.outlinePoint(seg.q, Point{-nEnd.X, -nEnd.Y}, b.radius)
		if err != nil {
			return err
		}
		convex := orientation != 0
		if convex {
			s0 := strokeOutlineTriangleSign([3]Point{startL, startR, endR})
			s1 := strokeOutlineTriangleSign([3]Point{startR, endR, endL})
			s2 := strokeOutlineTriangleSign([3]Point{endR, endL, startL})
			s3 := strokeOutlineTriangleSign([3]Point{endL, startL, startR})
			convex = (s0 == 0 || s0 == orientation) && (s1 == 0 || s1 == orientation) && (s2 == 0 || s2 == orientation) && (s3 == 0 || s3 == orientation)
		}
		if convex {
			if len(ribbonLeft) == 0 {
				ribbonLeft = append(ribbonLeft, startL)
				ribbonRight = append(ribbonRight, startR)
			}
			ribbonLeft = append(ribbonLeft, endL)
			ribbonRight = append(ribbonRight, endR)
		} else {
			if err := flushRibbon(); err != nil {
				return err
			}
			if err := emitFolded([4]Point{startL, startR, endR, endL}); err != nil {
				return err
			}
		}
	}
	if err := flushRibbon(); err != nil {
		return err
	}
	if piece.closed {
		limit := style.miter
		if first > 1 || previous < len(piece.points)-1 {
			limit = 1
		}
		return b.join(piece.points[0], lastDirection, firstDirection, style.join, limit)
	}
	if err := b.cap(piece.points[0], Point{-piece.startDir.X, -piece.startDir.Y}, piece.startCap); err != nil {
		return err
	}
	return b.cap(piece.points[len(piece.points)-1], piece.endDir, piece.endCap)
}

// output 将相对点还原为描边坐标，并检查输出舍入和末点贴合误差
// 入参: p 相对点, final 是否使用原始终点
// 返回: Point 输出点, float64 位置误差半径, error 坐标溢出错误
func (b *strokeCurveBuilder) output(p Point, final bool) (Point, float64, error) {
	q := Point{b.origin.X + p.X, b.origin.Y + p.Y}
	if !finite2(q.X, q.Y) {
		return Point{}, 0, fmt.Errorf("%w: stroke output coordinate overflow", ErrLimit)
	}
	e := fastHypot(strokeCurveSumError(b.origin.X, p.X, q.X), strokeCurveSumError(b.origin.Y, p.Y, q.Y))
	if final {
		e += fastHypot(q.X-b.last.X, q.Y-b.last.Y)
		q = b.last
	}
	return q, strokeCurveUp(e), nil
}

// split 检查深度、输出点数及累计二分工作预算
// 入参: depth 当前深度
// 返回: error 资源预算错误
func (b *strokeCurveBuilder) split(depth int) error {
	if depth >= 64 || b.splits >= b.maxPoints-2 {
		return fmt.Errorf("%w: stroke subdivision budget exceeded", ErrLimit)
	}
	b.splits++
	return nil
}

// appendPoint 同步追加端点与外舍入的累计误差，源参数连续叶的局部误差按三角不等式累加
// 入参: p 输出点, bound 当前真实叶弧长与相邻输出点精确弦长之差的绝对上界
// 返回: error 输出预算错误
func (b *strokeCurveBuilder) appendPoint(p Point, bound float64) error {
	if len(b.result.points) >= b.maxPoints {
		return fmt.Errorf("%w: stroke point budget exceeded", ErrLimit)
	}
	b.result.points = append(b.result.points, p)
	b.result.lengthError = strokeCurveUp(b.result.lengthError + bound)
	b.result.lengthErrors = append(b.result.lengthErrors, b.result.lengthError)
	return nil
}

// bezier 由控制多边形长度和同参数弦偏差双重约束二分曲线，保留共线回折
// 入参: p 相对控制点, radius 控制点舍入半径, n 控制点数量, depth 深度, budget 局部长度容差, lo 起始参数, hi 终止参数, final 是否包含原始末点
// 返回: error 精度或资源预算错误
func (b *strokeCurveBuilder) bezier(p [4]Point, radius [4]float64, n, depth int, budget, lo, hi float64, final bool) error {
	end, endError, err := b.output(p[n-1], final)
	if err != nil {
		return err
	}
	first, firstError, err := b.output(p[0], false)
	if err != nil {
		return err
	}
	previous := b.result.points[len(b.result.points)-1]
	firstError += fastHypot(first.X-previous.X, first.Y-previous.Y)
	bound := 0.0
	if !b.skipLength {
		polygon := 0.0
		for i := 1; i < n; i++ {
			d := fastHypot(p[i].X-p[i-1].X, p[i].Y-p[i-1].Y)
			polygon = strokeCurveUp(polygon + d + radius[i] + radius[i-1] + strokeCurveRound(d))
		}
		chord := fastHypot(p[n-1].X-p[0].X, p[n-1].Y-p[0].Y)
		bound = strokeCurveUp(max(0, polygon-chord) + strokeCurveRound(chord) + firstError + endError + radius[0] + radius[n-1])
	}
	flat := true
	positionError := max(firstError, endError) + b.originError
	for i := 1; i < n-1; i++ {
		t := float64(i) / float64(n-1)
		line := Point{geometryLinearCombination(0, 1-t, p[0].X, t, p[n-1].X), geometryLinearCombination(0, 1-t, p[0].Y, t, p[n-1].Y)}
		delta := Point{p[i].X - line.X, p[i].Y - line.Y}
		if !finite2(delta.X, delta.Y) {
			flat = false
			continue
		}
		device, e := geometryFillPoint(b.device, delta)
		if e != nil {
			flat = false
			continue
		}
		localError := positionError + radius[i] + max(radius[0], radius[n-1]) + strokeCurveRound(max(math.Abs(line.X), math.Abs(line.Y), math.Abs(p[i].X), math.Abs(p[i].Y)))
		margin := localError * b.deviceNorm
		if localError == 0 {
			margin = 0
		}
		if !(fastHypot(device.X, device.Y)+margin <= b.tolerance) {
			flat = false
		}
	}
	if flat && (b.skipLength || finite1(bound) && bound <= budget/2) && b.bezierAngle(p, radius, n, previous, end, lo, hi) {
		return b.appendPoint(end, bound)
	}
	if err := b.split(depth); err != nil {
		return err
	}
	w, r, left, right, le, re := p, radius, [4]Point{}, [4]Point{}, [4]float64{}, [4]float64{}
	left[0], right[n-1], le[0], re[n-1] = p[0], p[n-1], radius[0], radius[n-1]
	for level := 1; level < n; level++ {
		for i := 0; i < n-level; i++ {
			q := Point{geometryHalfDifference(w[i].X, -w[i+1].X), geometryHalfDifference(w[i].Y, -w[i+1].Y)}
			average := geometryHalfDifference(r[i], -r[i+1])
			if average == 0 && (r[i] != 0 || r[i+1] != 0) {
				average = math.SmallestNonzeroFloat64
			}
			r[i] = strokeCurveUp(strokeCurveUp(average) + strokeCurveRound(max(math.Abs(q.X), math.Abs(q.Y))))
			w[i] = q
		}
		left[level], right[n-level-1] = w[0], w[n-level-1]
		le[level], re[n-level-1] = r[0], r[n-level-1]
	}
	mid := (lo + hi) / 2
	if b.angularTolerance < math.Pi && (mid == lo || mid == hi) {
		return fmt.Errorf("%w: stroke angular parameter precision exhausted", ErrLimit)
	}
	if err := b.bezier(left, le, n, depth+1, budget/2, lo, mid, false); err != nil {
		return err
	}
	return b.bezier(right, re, n, depth+1, budget/2, mid, hi, final)
}

// bezierAngle 以导数Bernstein控制锥约束叶内所有非零切线，不使用参数采样替代证书
// 入参: p 近似控制点, radius 控制误差, n 点数, start 输出起点, end 输出终点, lo 参数下界, hi 参数上界
// 返回: bool 是否证明整叶满足角度约束
func (b *strokeCurveBuilder) bezierAngle(p [4]Point, radius [4]float64, n int, start, end Point, lo, hi float64) bool {
	if b.angularTolerance == math.Pi {
		return true
	}
	uncertain := false
	for i := 0; i < n-1; i++ {
		v, e, err := strokeCurveAffine(IdentityMatrix(), p[i+1], p[i], true)
		if err != nil {
			uncertain = true
			continue
		}
		verdict := strokeCurveCone(v, strokeCurveUp(e+radius[i]+radius[i+1]), start, end, b.slope)
		if verdict < 0 {
			return false
		}
		uncertain = uncertain || verdict == 0
	}
	if !uncertain {
		return true
	}
	if b.angleSource[0][0] == nil {
		b.angleSource = strokeCurveExactControls(b.angleInput, n, b.angleMatrix)
	}
	var derivative [4]strokeCurveExact
	for i := 0; i < n-1; i++ {
		for axis := 0; axis < 2; axis++ {
			derivative[i][axis] = new(big.Rat).Sub(b.angleSource[i+1][axis], b.angleSource[i][axis])
		}
	}
	if lo != 0 {
		_, derivative = strokeCurveExactSplit(derivative, n-1, new(big.Rat).SetFloat64(lo))
	}
	if hi != 1 {
		t := new(big.Rat).Sub(new(big.Rat).SetFloat64(hi), new(big.Rat).SetFloat64(lo))
		t.Quo(t, new(big.Rat).Sub(big.NewRat(1, 1), new(big.Rat).SetFloat64(lo)))
		derivative, _ = strokeCurveExactSplit(derivative, n-1, t)
	}
	for i := 0; i < n-1; i++ {
		if !strokeCurveExactCone(derivative[i], start, end, b.slope) {
			return false
		}
	}
	return true
}

// bezierStart 显式隔离共线回折及公共零导数尖点，使可处理零导数不触发无限二分
// 入参: p 浮点控制点, radius 舍入半径, n 点数
// 返回: error 精度或预算错误
func (b *strokeCurveBuilder) bezierStart(p [4]Point, radius [4]float64, n int) error {
	if b.angularTolerance == math.Pi || strokeCurveRegularBezier(p, radius, n) {
		return b.bezier(p, radius, n, 0, b.lengthTolerance, 0, 1, true)
	}
	b.angleSource = strokeCurveExactControls(b.angleInput, n, b.angleMatrix)
	collinear, axis := true, 0
	var direction strokeCurveExact
	for i := 1; i < n; i++ {
		x, y := b.angleSource[i][0], b.angleSource[i][1]
		if x.Sign() == 0 && y.Sign() == 0 {
			continue
		}
		if direction[0] == nil {
			direction = b.angleSource[i]
			if x.Sign() == 0 {
				axis = 1
			}
		} else if new(big.Rat).Mul(x, direction[1]).Cmp(new(big.Rat).Mul(y, direction[0])) != 0 {
			collinear = false
			break
		}
	}
	if collinear {
		return b.collinearBezier(n, axis)
	}
	x, y := strokeCurveDerivativePolynomial(b.angleSource, n, 0), strokeCurveDerivativePolynomial(b.angleSource, n, 1)
	var linear, constant *big.Rat
	if x[0].Sign() == 0 {
		linear, constant = x[1], x[2]
	} else if y[0].Sign() == 0 {
		linear, constant = y[1], y[2]
	} else {
		linear = new(big.Rat).Sub(new(big.Rat).Mul(x[1], y[0]), new(big.Rat).Mul(y[1], x[0]))
		constant = new(big.Rat).Sub(new(big.Rat).Mul(x[2], y[0]), new(big.Rat).Mul(y[2], x[0]))
	}
	if linear.Sign() != 0 {
		root := new(big.Rat).Neg(new(big.Rat).Quo(constant, linear))
		if root.Sign() > 0 && root.Cmp(big.NewRat(1, 1)) < 0 && strokeCurvePolynomialValue(x, root).Sign() == 0 && strokeCurvePolynomialValue(y, root).Sign() == 0 {
			if err := b.split(0); err != nil {
				return err
			}
			left, right := strokeCurveExactSplit(b.angleSource, n, root)
			for i, source := range [][4]strokeCurveExact{left, right} {
				b.angleSource = source
				for j := 0; j < n; j++ {
					var err error
					p[j], radius[j], err = strokeCurveExactFloat(source[j])
					if err != nil {
						return err
					}
				}
				if err := b.bezier(p, radius, n, 1, b.lengthTolerance/2, 0, 1, i == 1); err != nil {
					return err
				}
			}
			return nil
		}
	}
	return b.bezier(p, radius, n, 0, b.lengthTolerance, 0, 1, true)
}

// collinearBezier 对精确共线曲线按真实驻点划分单调区间，零导数不添加虚构角度
// 入参: n 控制点数, axis 非常量坐标轴
// 返回: error 误差、点数或根隔离错误
func (b *strokeCurveBuilder) collinearBezier(n, axis int) error {
	polynomial := strokeCurveDerivativePolynomial(b.angleSource, n, axis)
	roots, err := strokeCurveRootIntervals(polynomial)
	if err != nil {
		return err
	}
	zero, one := big.NewRat(0, 1), big.NewRat(1, 1)
	roots = append(roots, [2]*big.Rat{one, one})
	previousParameter, previousError := zero, 0.0
	lipschitz := new(big.Rat)
	for i := 1; i < n; i++ {
		x := new(big.Rat).Sub(b.angleSource[i][0], b.angleSource[i-1][0])
		y := new(big.Rat).Sub(b.angleSource[i][1], b.angleSource[i-1][1])
		x.Abs(x).Add(x, y.Abs(y))
		if x.Cmp(lipschitz) > 0 {
			lipschitz.Set(x)
		}
	}
	lipschitz.Mul(lipschitz, big.NewRat(int64(n-1), 1))
	for i, interval := range roots {
		if previousParameter.Cmp(interval[0]) >= 0 {
			return fmt.Errorf("%w: stroke stationary roots overlap", ErrLimit)
		}
		if i < len(roots)-1 {
			if err := b.split(0); err != nil {
				return err
			}
		}
		sample := new(big.Rat).Quo(new(big.Rat).Add(previousParameter, interval[0]), big.NewRat(2, 1))
		var direction strokeCurveExact
		for axis := range direction {
			direction[axis] = strokeCurvePolynomialValue(strokeCurveDerivativePolynomial(b.angleSource, n, axis), sample)
		}
		middle := new(big.Rat).Quo(new(big.Rat).Add(interval[0], interval[1]), big.NewRat(2, 1))
		left, _ := strokeCurveExactSplit(b.angleSource, n, middle)
		local, rounding, err := strokeCurveExactFloat(left[n-1])
		if err != nil {
			return err
		}
		uncertainty := new(big.Rat).Sub(interval[1], interval[0])
		uncertainty.Mul(uncertainty, lipschitz).Quo(uncertainty, big.NewRat(2, 1))
		parameterError, exact := uncertainty.Float64()
		if !exact {
			parameterError = math.Nextafter(parameterError, math.Inf(1))
		}
		end, outputError, err := b.output(local, i == len(roots)-1)
		if err != nil {
			return err
		}
		errorRadius := strokeCurveUp(rounding + parameterError + outputError)
		position := (errorRadius + b.originError) * b.deviceNorm
		if errorRadius+b.originError == 0 || b.deviceNorm == 0 {
			position = 0
		}
		if !finite2(position, errorRadius) || position > b.tolerance || !strokeCurveExactCone(direction, b.result.points[len(b.result.points)-1], end, b.slope) {
			return fmt.Errorf("%w: stroke collinear angular or output precision exhausted", ErrLimit)
		}
		if err := b.appendPoint(end, strokeCurveUp(previousError+errorRadius)); err != nil {
			return err
		}
		previousParameter, previousError = interval[1], errorRadius
	}
	return nil
}

// arc 将端点弧参数转换为相对起点的椭圆参数，复用几何模块的半差及半径修正算法
// 入参: start 原始起点, s 弧参数, m 几何变换
// 返回: error 参数表示或细分错误
func (b *strokeCurveBuilder) arc(start Point, s GeometrySegment, m Matrix) error {
	if m.A == 0 && m.B == 0 && m.C == 0 && m.D == 0 {
		return b.appendPoint(b.last, 0)
	}
	if max(math.Abs(start.X), math.Abs(start.Y), math.Abs(s.Point.X), math.Abs(s.Point.Y), s.RadiusX, s.RadiusY) < 0x1p-500 {
		start = Point{math.Ldexp(start.X, 512), math.Ldexp(start.Y, 512)}
		s.Point = Point{math.Ldexp(s.Point.X, 512), math.Ldexp(s.Point.Y, 512)}
		s.RadiusX, s.RadiusY = math.Ldexp(s.RadiusX, 512), math.Ldexp(s.RadiusY, 512)
		for _, coefficient := range []*float64{&m.A, &m.B, &m.C, &m.D} {
			scaled := math.Ldexp(*coefficient, -512)
			if scaled == 0 && *coefficient != 0 {
				return fmt.Errorf("%w: stroke arc transform underflow", ErrLimit)
			}
			*coefficient = scaled
		}
	}
	rx, ry := s.RadiusX, s.RadiusY
	sin, cos := geometryArcRotation(s.RotationAngle)
	dx, dy := geometryHalfDifference(start.X, s.Point.X), geometryHalfDifference(start.Y, s.Point.Y)
	chordExponent := 0
	if dx == 0 && dy == 0 {
		dx, dy = math.Ldexp(start.X-s.Point.X, 512)/2, math.Ldexp(start.Y-s.Point.Y, 512)/2
		chordExponent = -512
	}
	x, y := geometryLinearCombination(0, cos, dx, sin, dy), geometryLinearCombination(0, -sin, dx, cos, dy)
	if !finite2(x, y) {
		return fmt.Errorf("%w: stroke arc chord overflow", ErrLimit)
	}
	u, v, norm, exponent := geometryArcRatios(x, rx, y, ry)
	if !finite3(u, v, norm) || norm <= 0 {
		return fmt.Errorf("%w: stroke arc normalization precision exhausted", ErrLimit)
	}
	exponent += chordExponent
	h := math.Ldexp(norm, exponent)
	root := -1.0
	if h >= 1-1e-7 && h <= 1+1e-7 && chordExponent == 0 {
		squared := strokeCurveArcSquaredChord(start, s.Point, rx, ry, sin, cos)
		if squared.Cmp(big.NewRat(1, 1)) <= 0 {
			value, _ := squared.Float64()
			h = math.Sqrt(value)
			squared.Sub(big.NewRat(1, 1), squared)
			value, _ = squared.Float64()
			root = math.Sqrt(value)
		} else {
			h, root = max(1, h), 0
		}
	}
	if h > 1 {
		mx, ex := math.Frexp(rx)
		my, ey := math.Frexp(ry)
		rx, ry = math.Ldexp(mx*norm, ex+exponent), math.Ldexp(my*norm, ey+exponent)
		h = 1
	}
	if !finite2(rx, ry) || h == 0 {
		return fmt.Errorf("%w: stroke arc radius or angle range exhausted", ErrLimit)
	}
	k := math.Sqrt((1 - h) * (1 + h))
	if root >= 0 {
		k = root
	}
	span := 2 * math.Atan2(h, k)
	if s.IsLargeArc == s.SweepClockwise {
		k = -k
	}
	nx, ny := math.FMA(h, u, -k*v), math.FMA(h, v, k*u)
	m.E, m.F = 0, 0
	a, ae, err := strokeCurveAffine(m, Point{rx * cos, rx * sin}, Point{}, true)
	if err != nil {
		return err
	}
	d, de, err := strokeCurveAffine(m, Point{-ry * sin, ry * cos}, Point{}, true)
	if err != nil {
		return err
	}
	if (a == (Point{}) && ae != 0) || (d == (Point{}) && de != 0) {
		return fmt.Errorf("%w: stroke arc basis underflow", ErrLimit)
	}
	p, pe, err := strokeCurveAffine(Matrix{A: a.X, B: a.Y, C: d.X, D: d.Y}, Point{nx, ny}, Point{}, true)
	if err != nil {
		return err
	}
	q, qe, err := strokeCurveAffine(Matrix{A: a.X, B: a.Y, C: d.X, D: d.Y}, Point{-ny, nx}, Point{}, true)
	if err != nil {
		return err
	}
	b.arcVectorError = strokeCurveUp(pe + qe + 2*(ae+de))
	if s.IsLargeArc {
		span = 2*math.Pi - span
	}
	if !s.SweepClockwise {
		span = -span
	}
	b.result.startTangent = strokeCurveArcTangent(p, q, 0, span, false)
	ex, ey := math.FMA(-h, u, -k*v), math.FMA(-h, v, k*u)
	endRadial, err := geometryFillPoint(Matrix{A: a.X, B: a.Y, C: d.X, D: d.Y}, Point{ex, ey})
	if err != nil {
		return err
	}
	endDerivative, err := geometryFillPoint(Matrix{A: a.X, B: a.Y, C: d.X, D: d.Y}, Point{-ey, ex})
	if err != nil {
		return err
	}
	b.result.endTangent = strokeCurveArcTangent(endRadial, endDerivative, 0, span, true)
	for _, end := range []bool{false, true} {
		radial, derivative := p, q
		if end {
			radial, derivative = endRadial, endDerivative
		}
		if fastHypot(derivative.X, derivative.Y) <= strokeCurveRound(max(math.Abs(a.X), math.Abs(a.Y), math.Abs(d.X), math.Abs(d.Y))) {
			direction, e := strokeCurveArcPreciseDirection(x, y, rx, ry, sin, cos, chordExponent, m, s.IsLargeArc, s.SweepClockwise, end)
			if e != nil {
				return e
			}
			if direction == (Point{}) {
				if end {
					b.arcEndZero = true
				} else {
					b.arcStartZero = true
				}
				direction = strokeCurveArcTangent(radial, Point{}, 0, span, end)
			}
			if end {
				b.result.endTangent = direction
			} else {
				b.result.startTangent = direction
			}
		}
	}
	if b.angularTolerance < math.Pi && geometryMatrixSingular(m) {
		return b.collinearArc(p, q, span, m)
	}
	return b.arcInterval(p, q, 0, span, 0, b.lengthTolerance, true)
}

// collinearArc 在秩一投影下按解析驻点分割单调区间，避免非二进制弧回折无限二分
// 入参: p 径向量, q 切向量, span 有向参数角, m 秩一几何矩阵
// 返回: error 根归属、输出精度或预算错误
func (b *strokeCurveBuilder) collinearArc(p, q Point, span float64, m Matrix) error {
	direction := Point{m.A, m.B}
	if direction == (Point{}) {
		direction = Point{m.C, m.D}
	}
	axis := 0
	if math.Abs(direction.Y) > math.Abs(direction.X) {
		axis = 1
	}
	a, c, component := p.X, q.X, direction.X
	if axis == 1 {
		a, c, component = p.Y, q.Y, direction.Y
	}
	amplitude := fastHypot(a, c)
	uncertainty := strokeCurveUp(4*b.arcVectorError + 8*strokeCurveRound(max(math.Abs(a), math.Abs(c))))
	if !finite2(amplitude, uncertainty) || amplitude <= uncertainty {
		return fmt.Errorf("%w: stroke projected arc amplitude precision exhausted", ErrLimit)
	}
	phase := math.Atan2(c, a)
	guard := strokeCurveUp(8*uncertainty/amplitude + 0x1p-44)
	var cuts []float64
	for k := -3; k <= 3; k++ {
		angle := phase + float64(k)*math.Pi
		if math.Abs(angle) <= guard {
			if b.arcStartZero {
				continue
			}
			return fmt.Errorf("%w: stroke projected arc start root unresolved", ErrLimit)
		}
		if math.Abs(angle-span) <= guard {
			if b.arcEndZero {
				continue
			}
			return fmt.Errorf("%w: stroke projected arc end root unresolved", ErrLimit)
		}
		if angle/span > 0 && angle/span < 1 {
			cuts = append(cuts, angle)
		}
	}
	sort.Slice(cuts, func(i, j int) bool { return cuts[i]/span < cuts[j]/span })
	cuts = append(cuts, span)
	previousAngle, previousError := 0.0, 0.0
	for i, angle := range cuts {
		final := i == len(cuts)-1
		if !final {
			if err := b.split(0); err != nil {
				return err
			}
		}
		mid := (previousAngle + angle) / 2
		velocity := geometryLinearCombination(0, -a, math.Sin(mid), c, math.Cos(mid)) * math.Copysign(1, span)
		if math.Abs(velocity) <= uncertainty {
			return fmt.Errorf("%w: stroke projected arc direction unresolved", ErrLimit)
		}
		sign := math.Copysign(1, velocity) * math.Copysign(1, component)
		v := strokeCurveExact{new(big.Rat).SetFloat64(sign * direction.X), new(big.Rat).SetFloat64(sign * direction.Y)}
		var scalar *big.Rat
		if final {
			s := math.Sin(angle / 2)
			value := geometryLinearCombination(0, -2*s*s, a, math.Sin(angle), c)
			if !finite1(value) {
				return fmt.Errorf("%w: stroke projected arc endpoint overflow", ErrLimit)
			}
			scalar = new(big.Rat).SetFloat64(value)
		} else {
			sign := math.Copysign(1, math.Cos(angle-phase))
			scalar = new(big.Rat).Sub(new(big.Rat).SetFloat64(sign*amplitude), new(big.Rat).SetFloat64(a))
		}
		var exact strokeCurveExact
		for j, coefficient := range []float64{direction.X, direction.Y} {
			exact[j] = new(big.Rat).Quo(new(big.Rat).Mul(scalar, new(big.Rat).SetFloat64(coefficient)), new(big.Rat).SetFloat64(component))
		}
		local, rounding, err := strokeCurveExactFloat(exact)
		if err != nil {
			return err
		}
		end, outputError, err := b.output(local, final)
		if err != nil {
			return err
		}
		errorRadius := strokeCurveUp(rounding + outputError + 2*uncertainty)
		position := (errorRadius + b.originError) * b.deviceNorm
		if b.deviceNorm == 0 {
			position = 0
		}
		if !finite2(position, errorRadius) || position > b.tolerance || !strokeCurveExactCone(v, b.result.points[len(b.result.points)-1], end, b.slope) {
			return fmt.Errorf("%w: stroke projected arc angular or output precision exhausted", ErrLimit)
		}
		if err := b.appendPoint(end, strokeCurveUp(previousError+errorRadius)); err != nil {
			return err
		}
		previousAngle, previousError = angle, errorRadius
	}
	return nil
}

// arcAngle 以短弧导数的正弦插值区间证书检查所有切线，零端点需已有精确判定
// 入参: v0 首导数, v1 末导数, scale 计算尺度, lo 起始角, hi 终止角, start 输出起点, end 输出终点, final 是否为原始末点
// 返回: bool 是否证明整个参数区间位于凸角锥
func (b *strokeCurveBuilder) arcAngle(v0, v1 Point, scale, lo, hi float64, start, end Point, final bool) bool {
	if b.angularTolerance == math.Pi {
		return true
	}
	sign := math.Copysign(1, hi-lo)
	radius := strokeCurveUp(b.arcVectorError + 4*strokeCurveRound(scale))
	for i, v := range []Point{v0, v1} {
		if i == 0 && lo == 0 && b.arcStartZero || i == 1 && final && b.arcEndZero {
			continue
		}
		v = Point{sign * v.X, sign * v.Y}
		if strokeCurveCone(v, radius, start, end, b.slope) != 1 {
			return false
		}
	}
	return true
}

// arcInterval 由椭圆切线三角形长度上界及设备空间二阶导数界展开短弧
// 入参: p 径向量, q 切向量, lo 起始角, hi 终止角, depth 深度, budget 局部长度容差, final 是否包含原始末点
// 返回: error 精度或资源预算错误
func (b *strokeCurveBuilder) arcInterval(p, q Point, lo, hi float64, depth int, budget float64, final bool) error {
	step := hi - lo
	if math.Abs(step) <= math.Pi/2 {
		first, err := geometryFillArcPoint(Point{}, p, q, lo)
		if err != nil {
			return err
		}
		last, err := geometryFillArcPoint(Point{}, p, q, hi)
		if err != nil {
			return err
		}
		end, endError, err := b.output(last, final)
		if err != nil {
			return err
		}
		begin, beginError, err := b.output(first, false)
		if err != nil {
			return err
		}
		previous := b.result.points[len(b.result.points)-1]
		beginError += fastHypot(begin.X-previous.X, begin.Y-previous.Y)
		s0, c0 := math.Sincos(lo)
		s1, c1 := math.Sincos(hi)
		v0 := Point{geometryLinearCombination(0, -s0, p.X, c0, q.X), geometryLinearCombination(0, -s0, p.Y, c0, q.Y)}
		v1 := Point{geometryLinearCombination(0, -s1, p.X, c1, q.X), geometryLinearCombination(0, -s1, p.Y, c1, q.Y)}
		scale := max(math.Abs(p.X), math.Abs(p.Y), math.Abs(q.X), math.Abs(q.Y))
		evaluation := (strokeCurveRound(scale) + b.arcVectorError) * min(4, max(math.Abs(lo), math.Abs(hi)))
		bound := 0.0
		if !b.skipLength {
			upper := math.Abs(math.Tan(step/2)) * (fastHypot(v0.X, v0.Y) + fastHypot(v1.X, v1.Y))
			chord := fastHypot(last.X-first.X, last.Y-first.Y)
			bound = strokeCurveUp(max(0, upper-chord) + strokeCurveRound(upper+chord) + 2*evaluation + beginError + endError + b.arcVectorError*math.Abs(step))
		}
		dp, ep := geometryFillPoint(b.device, p)
		dq, eq := geometryFillPoint(b.device, q)
		if ep == nil && eq == nil {
			deviceScale := max(math.Abs(dp.X), math.Abs(dp.Y), math.Abs(dq.X), math.Abs(dq.Y))
			position := math.Sqrt2 * geometryProductSquare(deviceScale, step/2)
			margin := (evaluation + max(beginError, endError) + b.originError) * b.deviceNorm
			if b.deviceNorm == 0 {
				margin = 0
			}
			if (b.skipLength || finite1(bound) && bound <= budget/2) && finite2(position, margin) && position+margin <= b.tolerance && b.arcAngle(v0, v1, scale, lo, hi, previous, end, final) {
				return b.appendPoint(end, bound)
			}
		}
	}
	if err := b.split(depth); err != nil {
		return err
	}
	mid := (lo + hi) / 2
	if mid == lo || mid == hi {
		return fmt.Errorf("%w: stroke arc subdivision precision exhausted", ErrLimit)
	}
	if err := b.arcInterval(p, q, lo, mid, depth+1, budget/2, false); err != nil {
		return err
	}
	return b.arcInterval(p, q, mid, hi, depth+1, budget/2, final)
}

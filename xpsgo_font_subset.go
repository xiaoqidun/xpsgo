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
	"crypto/sha256"
	"encoding/binary"
	"encoding/xml"
	"errors"
	"fmt"
	"maps"
	"math"
	"math/bits"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"unicode/utf8"
)

// FontSubsetOptions 设置集合字体面索引、输入输出字节上限、字形解析工作上限、紧凑重映射与合成cmap配置
// MaxWork累计TrueType轮廓展开、CFF程序执行及替换程序字节，零值采用1048576个工作单元
type FontSubsetOptions struct {
	CollectionIndex  uint32
	MaxBytes         int64
	MaxWork          int
	AllowMissingCmap bool
	CompactGIDs      bool
	SynthesizeCmap   map[rune]uint16
	warning          func(Diagnostic)
	part             string
}

// subsetCFFPrivate 保存重定位后的私有字典与局部子程序索引
type subsetCFFPrivate struct {
	size int
	data []byte
}

// cffProgRef 标识CFF字形程序或子程序用于静态调用点去重与重写
type cffProgRef struct {
	kind    uint8
	privKey [2]uint32
	index   int
}

// cffType2CallSite 记录Type2字节流中单个静态子程序调用字面量区间及目标信息
type cffType2CallSite struct {
	start    int
	end      int
	isGlobal bool
	privKey  [2]uint32
	target   int
}

// cffCompactPlan 保存CFF紧凑裁剪后的字形程序、字符集、字典选择、子程序与字符串表规划
type cffCompactPlan struct {
	programs        [][]byte
	charsetValues   []uint16
	fdSelect        []uint8
	usedFDs         []int
	strings         [][]byte
	globalSubr      [][]byte
	localSubrs      map[[2]uint32][][]byte
	topSIDPatches   map[uint16][]int64
	fdSIDPatches    map[int]map[uint16][]int64
	pruneEmptySubrs bool
}

// cffSubrTraceState 保存Type2子程序可达性、固定标记与静态调用点收集状态，供单遍子集化与紧凑规划共用
type cffSubrTraceState struct {
	usedGlobal   []bool
	usedLocal    map[[2]uint32][]bool
	globalPinned bool
	localPinned  map[[2]uint32]bool
	randomUsed   bool
	sites        map[cffProgRef][]cffType2CallSite
	refs         []cffProgRef
	progs        [][]byte
	refToTag     map[cffProgRef]uint64
}

// cffBoundsAcc 在无几何树分配的前提下流式累计二维包围盒，包含三次贝塞尔精确极值计算
type cffBoundsAcc struct {
	minX float64
	minY float64
	maxX float64
	maxY float64
	have bool
}

// cffSubsetGlyphInfo 保存单遍轻量Type2解释器产出的精确包围盒与可选seac组合信息，不构造任何Geometry节点
type cffSubsetGlyphInfo struct {
	hasOutline   bool
	rawBox       cffBoundsAcc
	fdBox        cffBoundsAcc
	hasFDBox     bool
	designBox    cffBoundsAcc
	hasDesignBox bool
	designMatrix Matrix
	fdMatrix     Matrix
	hasFDMatrix  bool
	seac         *type2Seac
}

// cffSubsetInterpreter 在单遍Type2执行中同步完成语法校验、精确包围盒累计与可选子程序调用点追踪
type cffSubsetInterpreter struct {
	ctx          context.Context
	remaining    int
	work         *int
	defaultWidth float64
	nominalWidth float64
	point        Point
	figStart     Point
	hasFigure    bool
	figHasSeg    bool
	hasOutline   bool
	rawBox       cffBoundsAcc
	trackFD      bool
	fdMatrix     Matrix
	fdBox        cffBoundsAcc
	trackDesign  bool
	designMatrix Matrix
	designBox    cffBoundsAcc
	seac         *type2Seac
	trace        *cffSubrTraceState
	privKey      [2]uint32
	localSubr    [][]byte
	engine       cffType2Engine
}

// fontSubsetFaceKey 区分原始字体目录、保留编号与必需隐式码点映射，重复字体面复用已重定位的候选目录
type fontSubsetFaceKey struct {
	directory string
	glyphs    string
	runes     string
}

// fontCollectionTableKey 用表标识及摘要查找共享候选，共享前仍比较完整字节
type fontCollectionTableKey struct {
	tag    [4]byte
	digest [32]byte
	length uint32
}

// fontCollectionBuilder 逐面构造TTC1.0并共享相同表，仅持有输出数据和目录索引
type fontCollectionBuilder struct {
	data    []byte
	tables  map[fontCollectionTableKey][]uint32
	maximum int64
	count   uint32
	context context.Context
}

// subsetFontAxis 累计有轮廓字形的侧承和最大延伸量，不改变各字形的步进
type subsetFontAxis struct {
	leading  int
	trailing int
	extent   int
	present  bool
}

// subsetFontProfile 累计裁剪后全局边界和字形存储需求，保留原编号以记录组件深度
type subsetFontProfile struct {
	bounds       [4]int
	present      bool
	horizontal   subsetFontAxis
	vertical     subsetFontAxis
	simple       [2]int
	composite    [2]int
	instructions int
	elements     int
	children     map[uint16][]uint16
}

// DefaultFontSubsetOptions 返回默认字体裁剪选项
// 返回: FontSubsetOptions 默认单字体裁剪配置
func DefaultFontSubsetOptions() FontSubsetOptions {
	return FontSubsetOptions{MaxBytes: DefaultLimits().MaxPartBytes, MaxWork: 1 << 20}
}

// SubsetFont 裁剪已解混淆的TrueType或CFF1字体，保留.notdef、复合依赖与排版度量并返回独立SFNT
// 集合输入仅输出指定字体面并移除失效的DSIG，受嵌入或子集化限制时返回ErrRestricted
// 入参: ctx 取消Context，nil采用Background, data 原始字体数据，调用期间不得修改, glyphs 保留的原字形编号, options 资源上限参数
// 返回: []byte 独立字体数据，失败为nil, error 封装、许可、能力、字形、资源或取消错误
func SubsetFont(ctx context.Context, data []byte, glyphs []uint16, options *FontSubsetOptions) ([]byte, error) {
	return subsetFont(normalizeContext(ctx), data, glyphs, options, nil)
}

// SubsetFontMapped 裁剪已解混淆的TrueType或CFF1字体并返回旧GID到新GID的映射表
// 启用CompactGIDs时将保留字形按升序紧凑重编号为0至N-1并重写轮廓、度量与cmap表，否则返回恒等映射
// 入参: ctx 取消Context，nil采用Background, data 原始字体数据，调用期间不得修改, collectionIndex 集合字体面索引, glyphIDs 保留的原字形编号, options 裁剪选项
// 返回: []byte 独立字体数据, map[uint16]uint16 旧GID到新GID映射表, error 封装、许可、能力、字形、资源或取消错误
func SubsetFontMapped(ctx context.Context, data []byte, collectionIndex int, glyphIDs []uint16, options FontSubsetOptions) (encoded []byte, gidMap map[uint16]uint16, err error) {
	if collectionIndex < 0 || uint64(collectionIndex) > math.MaxUint32 {
		return nil, nil, fmt.Errorf("%w: negative or overflowing collection index", ErrInvalid)
	}
	options.CollectionIndex = uint32(collectionIndex)
	return subsetFontMapped(normalizeContext(ctx), data, glyphIDs, &options, nil)
}

// SubsetFonts 汇总包内字体使用并裁剪资源，默认保持GID不变；启用CompactGIDs时按升序紧凑重编号并同步重写所有引用页面与资源字典的Glyphs.Indices
// 不绕过字体许可且不自动重签，失败不修改包；不支持或X3D关联字体原样保留并以ErrUnsupported记入结果
// 入参: ctx 取消Context，nil采用Background, options 字节、累计工作及CompactGIDs参数，nil采用默认值
// 返回: []ResourceOptimization 按部件名排列的资源结果，失败为nil, error 使用汇总、字体、预算或取消错误
func (p *Package) SubsetFonts(ctx context.Context, options *OptimizationOptions) ([]ResourceOptimization, error) {
	ctx = normalizeContext(ctx)
	if err := p.lock(); err != nil {
		return nil, err
	}
	defer p.mu.Unlock()
	configuration := OptimizationOptions{MaxBytes: p.limits.MaxPartBytes, MaxWork: 1 << 20}
	if options != nil {
		if options.MaxBytes != 0 {
			configuration.MaxBytes = options.MaxBytes
		}
		if options.MaxWork != 0 {
			configuration.MaxWork = options.MaxWork
		}
		configuration.CompactGIDs = options.CompactGIDs
	}
	return p.subsetFontsLocked(ctx, FontSubsetOptions{MaxBytes: configuration.MaxBytes, MaxWork: configuration.MaxWork, CompactGIDs: configuration.CompactGIDs})
}

// SubsetFontsWithOptions 按FontSubsetOptions裁剪包内字体资源，支持CompactGIDs紧凑重编号并同步重写引用页面与字典中的Glyphs.Indices
// 入参: ctx 取消Context，nil采用Background, options 字体子集化选项，nil采用默认值
// 返回: []ResourceOptimization 按部件名排列的资源结果，失败为nil, error 使用汇总、字体、预算或取消错误
func (p *Package) SubsetFontsWithOptions(ctx context.Context, options *FontSubsetOptions) ([]ResourceOptimization, error) {
	ctx = normalizeContext(ctx)
	if err := p.lock(); err != nil {
		return nil, err
	}
	defer p.mu.Unlock()
	cfg := FontSubsetOptions{MaxBytes: p.limits.MaxPartBytes, MaxWork: 1 << 20}
	if options != nil {
		cfg = *options
		if cfg.MaxBytes == 0 {
			cfg.MaxBytes = p.limits.MaxPartBytes
		}
		if cfg.MaxWork == 0 {
			cfg.MaxWork = 1 << 20
		}
	}
	return p.subsetFontsLocked(ctx, cfg)
}

// newCFFSubrTraceState 初始化面向单字体紧凑规划的轻量化子程序追踪状态
// 入参: globalCount 全局子程序数量
// 返回: *cffSubrTraceState 追踪状态实例
func newCFFSubrTraceState(globalCount int) *cffSubrTraceState {
	var usedGlobal []bool
	if globalCount > 0 {
		usedGlobal = make([]bool, globalCount)
	}
	return &cffSubrTraceState{
		usedGlobal:  usedGlobal,
		usedLocal:   make(map[[2]uint32][]bool, 2),
		localPinned: make(map[[2]uint32]bool, 2),
		sites:       make(map[cffProgRef][]cffType2CallSite, 16),
		refs:        make([]cffProgRef, 0, 16),
		progs:       make([][]byte, 0, 16),
		refToTag:    make(map[cffProgRef]uint64, 16),
	}
}

// addPoint 将单个有限二维点并入包围盒
// 入参: p 二维点坐标
// 返回: error 非有限坐标错误
func (b *cffBoundsAcc) addPoint(p Point) error {
	if !finite2(p.X, p.Y) {
		return fmt.Errorf("%w: computed coordinate exceeds finite float64 range", ErrLimit)
	}
	if !b.have {
		b.minX, b.minY, b.maxX, b.maxY, b.have = p.X, p.Y, p.X, p.Y, true
		return nil
	}
	if p.X < b.minX {
		b.minX = p.X
	} else if p.X > b.maxX {
		b.maxX = p.X
	}
	if p.Y < b.minY {
		b.minY = p.Y
	} else if p.Y > b.maxY {
		b.maxY = p.Y
	}
	return nil
}

// addCubic 将三次贝塞尔曲线的精确轴向边界并入包围盒，控制点均在当前盒内时跳过求根
// 入参: p0 起点, c1 第一控制点, c2 第二控制点, p1 终点
// 返回: error 非有限坐标错误
func (b *cffBoundsAcc) addCubic(p0, c1, c2, p1 Point) error {
	if !finite4(c1.X, c1.Y, c2.X, c2.Y) {
		return fmt.Errorf("%w: computed coordinate exceeds finite float64 range", ErrLimit)
	}
	if err := b.addPoint(p0); err != nil {
		return err
	}
	if err := b.addPoint(p1); err != nil {
		return err
	}
	needX := c1.X < b.minX || c1.X > b.maxX || c2.X < b.minX || c2.X > b.maxX
	needY := c1.Y < b.minY || c1.Y > b.maxY || c2.Y < b.minY || c2.Y > b.maxY
	if !needX && !needY {
		return nil
	}
	ctrl := [4]Point{p0, c1, c2, p1}
	controls := ctrl[:]
	if needX {
		roots, count := geometryExtremaArray(controls, false)
		for i := range count {
			t := roots[i]
			if t > 0 && t < 1 {
				if err := b.addPoint(geometryBezier(controls, t)); err != nil {
					return err
				}
			}
		}
	}
	if needY {
		roots, count := geometryExtremaArray(controls, true)
		for i := range count {
			t := roots[i]
			if t > 0 && t < 1 {
				if err := b.addPoint(geometryBezier(controls, t)); err != nil {
					return err
				}
			}
		}
	}
	return nil
}

// mergeTranslated 将另一包围盒平移指定偏移后并入当前包围盒
// 入参: other 源包围盒, dx 横向偏移, dy 纵向偏移
// 返回: error 非有限坐标错误
func (b *cffBoundsAcc) mergeTranslated(other cffBoundsAcc, dx, dy float64) error {
	if !other.have {
		return nil
	}
	if err := b.addPoint(Point{other.minX + dx, other.minY + dy}); err != nil {
		return err
	}
	return b.addPoint(Point{other.maxX + dx, other.maxY + dy})
}

// transformAxisAligned 在无旋转斜切的轴对齐仿射矩阵下直接映射包围盒
// 入参: m 轴对齐仿射矩阵（B与C为零）
// 返回: cffBoundsAcc 变换后包围盒, error 非有限坐标错误
func (b cffBoundsAcc) transformAxisAligned(m Matrix) (cffBoundsAcc, error) {
	if !b.have {
		return cffBoundsAcc{}, nil
	}
	var out cffBoundsAcc
	if err := out.addPoint(Point{m.A*b.minX + m.E, m.D*b.minY + m.F}); err != nil {
		return cffBoundsAcc{}, err
	}
	if err := out.addPoint(Point{m.A*b.maxX + m.E, m.D*b.maxY + m.F}); err != nil {
		return cffBoundsAcc{}, err
	}
	return out, nil
}

// rect 将累计包围盒转为与Geometry.Bounds逐位一致的标准矩形
// 返回: Rect 精确包围矩形, error 尺寸溢出错误
func (b cffBoundsAcc) rect() (Rect, error) {
	if !b.have {
		return Rect{}, nil
	}
	r := Rect{X: b.minX, Y: b.minY, Width: b.maxX - b.minX, Height: b.maxY - b.minY}
	if r.X+r.Width < b.maxX {
		r.Width = math.Nextafter(r.Width, math.Inf(1))
	}
	if r.Y+r.Height < b.maxY {
		r.Height = math.Nextafter(r.Height, math.Inf(1))
	}
	if !finite2(r.Width, r.Height) {
		return Rect{}, fmt.Errorf("%w: bounds exceed finite float64 range", ErrLimit)
	}
	return r, nil
}

// subsetFontConfig 规范化字体裁剪预算参数并结合累计剩余工作上限约束单次上限
// 入参: options 单字体选项, remaining 可选累计剩余工作量
// 返回: FontSubsetOptions 规范化配置, error 参数或累计工作预算错误
func subsetFontConfig(options *FontSubsetOptions, remaining *int) (FontSubsetOptions, error) {
	configuration := DefaultFontSubsetOptions()
	if options != nil {
		configuration.CollectionIndex = options.CollectionIndex
		configuration.AllowMissingCmap = options.AllowMissingCmap
		configuration.CompactGIDs = options.CompactGIDs
		configuration.SynthesizeCmap = options.SynthesizeCmap
		configuration.warning = options.warning
		configuration.part = options.part
		if options.MaxBytes != 0 {
			configuration.MaxBytes = options.MaxBytes
		}
		if options.MaxWork != 0 {
			configuration.MaxWork = options.MaxWork
		}
	}
	if configuration.MaxBytes < 1 || configuration.MaxWork < 1 {
		return configuration, fmt.Errorf("%w: font subset limits", ErrInvalid)
	}
	if remaining != nil {
		if *remaining < 1 {
			return configuration, fmt.Errorf("%w: font subset cumulative work budget", ErrLimit)
		}
		configuration.MaxWork = min(configuration.MaxWork, *remaining)
	}
	return configuration, nil
}

// subsetFont 共用单字体裁剪入口，可将执行工作计入包级累计预算
// 入参: ctx 已规范化取消Context, data 字体数据, glyphs 保留编号, options 单字体选项, remaining 可选累计剩余工作量
// 返回: []byte 独立字体数据, error 字体、资源或取消错误
func subsetFont(ctx context.Context, data []byte, glyphs []uint16, options *FontSubsetOptions, remaining *int) ([]byte, error) {
	encoded, _, err := subsetFontMapped(ctx, data, glyphs, options, remaining)
	return encoded, err
}

// subsetFontMapped 共用单字体裁剪入口，可将执行工作计入包级累计预算并返回旧GID到新GID映射
// 入参: ctx 已规范化取消Context, data 字体数据, glyphs 保留编号, options 单字体选项, remaining 可选累计剩余工作量
// 返回: []byte 独立字体数据, map[uint16]uint16 旧GID到新GID映射表, error 字体、资源或取消错误
func subsetFontMapped(ctx context.Context, data []byte, glyphs []uint16, options *FontSubsetOptions, remaining *int) ([]byte, map[uint16]uint16, error) {
	configuration, err := subsetFontConfig(options, remaining)
	if err != nil {
		return nil, nil, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, nil, err
	}
	if int64(len(data)) > configuration.MaxBytes || len(glyphs) > configuration.MaxWork {
		return nil, nil, fmt.Errorf("%w: font subset input budget", ErrLimit)
	}
	face, err := parseFontFace(data, configuration.CollectionIndex)
	if err != nil {
		return nil, nil, err
	}
	if issues := face.validateDirectory(); len(issues) != 0 {
		return nil, nil, fmt.Errorf("%w: font subset directory %s: %s", ErrInvalid, issues[0].table, issues[0].message)
	}
	return subsetFontFace(ctx, face, glyphs, nil, configuration, remaining)
}

// subsetFontFace 对已完成目录与校验和验证的字体面执行权限检查、元数据校验与轮廓子集化
// 入参: ctx 已规范化取消Context, face 已校验字体面, glyphs 保留编号, requiredRunes 可选页面隐式查表使用的码点到旧GID映射, configuration 已规范化选项, remaining 累计工作预算
// 返回: []byte 独立字体数据, map[uint16]uint16 旧GID到新GID映射表, error 字体、许可、预算或取消错误
func subsetFontFace(ctx context.Context, face *fontFace, glyphs []uint16, requiredRunes map[rune]uint16, configuration FontSubsetOptions, remaining *int) ([]byte, map[uint16]uint16, error) {
	if err := checkContext(ctx); err != nil {
		return nil, nil, err
	}
	var os2 *fontOS2Metrics
	if _, hasOS2 := face.tables["OS/2"]; hasOS2 || !fontIsBitmapOnly(face) && !configuration.AllowMissingCmap {
		var err error
		os2, err = parseFontOS2Metrics(face)
		if err != nil {
			return nil, nil, err
		}
		rights, err := fontEmbeddingRights(os2)
		if err != nil {
			return nil, nil, err
		}
		if rights&0x302 != 0 {
			return nil, nil, fmt.Errorf("%w: font embedding or subsetting restriction", ErrRestricted)
		}
	}
	if fontIsBitmapOnly(face) {
		return nil, nil, fmt.Errorf("%w: bitmap-only font subsetting", ErrUnsupported)
	}
	for _, tag := range []string{"fvar", "COLR", "SVG "} {
		if _, present := face.tables[tag]; present {
			return nil, nil, fmt.Errorf("%w: font subset dependencies in %s", ErrUnsupported, tag)
		}
	}
	fontMetrics, err := validateFontSubsetMetrics(face, os2, configuration.AllowMissingCmap)
	if err != nil {
		return nil, nil, err
	}
	if face.cff {
		return subsetCFFFont(ctx, face, fontMetrics, glyphs, requiredRunes, configuration, remaining)
	}
	if _, present := face.tables["gvar"]; present {
		return nil, nil, fmt.Errorf("%w: variable TrueType font subsetting", ErrUnsupported)
	}
	font, err := parseTrueType(face)
	if err != nil {
		return nil, nil, err
	}
	needed := make([]bool, int(font.numGlyphs))
	queue := make([]uint16, 0, min(int(font.numGlyphs), len(glyphs)+1))
	needed[0] = true
	queue = append(queue, 0)
	for _, gid := range glyphs {
		if gid >= font.numGlyphs {
			return nil, nil, fmt.Errorf("%w: subset glyph index %d", ErrInvalid, gid)
		}
		if !needed[gid] {
			needed[gid] = true
			queue = append(queue, gid)
		}
	}
	budget := &trueTypeBudget{context: ctx, workLimit: configuration.MaxWork}
	if remaining != nil {
		defer func() { *remaining -= budget.work }()
	}
	profile := subsetFontProfile{}
	for index := 0; index < len(queue); index++ {
		if err := checkContext(ctx); err != nil {
			return nil, nil, err
		}
		gid := queue[index]
		start, end := font.locations[gid], font.locations[int(gid)+1]
		if start == end {
			if err := budget.charge(1); err != nil {
				return nil, nil, err
			}
			continue
		}
		raw := font.glyf[start:end]
		if len(raw) >= 10 && int16(binary.BigEndian.Uint16(raw)) >= 0 {
			box, points, contours, instrLen, err := inspectTrueTypeSimpleGlyphHeader(raw, gid, budget)
			if err != nil {
				return nil, nil, err
			}
			budget.points, budget.contours, budget.components = 0, 0, 0
			if err := profile.addSimple(gid, box, points, contours, instrLen, fontMetrics); err != nil {
				return nil, nil, err
			}
			continue
		}
		glyph, err := font.load(gid, budget)
		if err != nil {
			return nil, nil, err
		}
		budget.points, budget.contours, budget.components = 0, 0, 0
		if err := profile.add(gid, glyph, fontMetrics, true); err != nil {
			return nil, nil, err
		}
		for _, component := range glyph.components {
			if !needed[component.glyph] {
				needed[component.glyph] = true
				queue = append(queue, component.glyph)
			}
		}
	}
	oldToNew, newToOld := buildSubsetGIDMap(needed, configuration.CompactGIDs)
	var offsets []uint32
	var glyf []byte
	if configuration.CompactGIDs {
		offsets = make([]uint32, len(newToOld)+1)
		for newGID, oldGID := range newToOld {
			if err := checkContext(ctx); err != nil {
				return nil, nil, err
			}
			offsets[newGID] = uint32(len(glyf))
			start, end := font.locations[oldGID], font.locations[int(oldGID)+1]
			if start == end {
				continue
			}
			length := uint64(end-start) + uint64((int(end-start))&1)
			if uint64(len(glyf))+length > uint64(configuration.MaxBytes) || uint64(len(glyf))+length > math.MaxUint32 {
				return nil, nil, fmt.Errorf("%w: subset glyph byte budget", ErrLimit)
			}
			raw := bytes.Clone(font.glyf[start:end])
			if len(raw) >= 10 && int16(binary.BigEndian.Uint16(raw)) < 0 {
				if err := rewriteCompositeGlyphIDs(raw, oldToNew); err != nil {
					return nil, nil, err
				}
			}
			glyf = append(glyf, raw...)
			if len(glyf)&1 != 0 {
				glyf = append(glyf, 0)
			}
		}
		offsets[len(newToOld)] = uint32(len(glyf))
	} else {
		offsets = make([]uint32, int(font.numGlyphs)+1)
		for index := 0; index <= int(font.numGlyphs); index++ {
			if err := checkContext(ctx); err != nil {
				return nil, nil, err
			}
			offsets[index] = uint32(len(glyf))
			if index == int(font.numGlyphs) || !needed[index] {
				continue
			}
			start, end := font.locations[index], font.locations[index+1]
			length := uint64(end-start) + uint64((int(end-start))&1)
			if uint64(len(glyf))+length > uint64(configuration.MaxBytes) || uint64(len(glyf))+length > math.MaxUint32 {
				return nil, nil, fmt.Errorf("%w: subset glyph byte budget", ErrLimit)
			}
			glyf = append(glyf, font.glyf[start:end]...)
			if len(glyf)&1 != 0 {
				glyf = append(glyf, 0)
			}
		}
	}
	short := true
	for _, offset := range offsets {
		if offset&1 != 0 || offset > 131070 {
			short = false
			break
		}
	}
	stride := 4
	if short {
		stride = 2
	}
	if uint64(len(offsets))*uint64(stride) > uint64(configuration.MaxBytes) {
		return nil, nil, fmt.Errorf("%w: subset loca byte budget", ErrLimit)
	}
	loca := make([]byte, len(offsets)*stride)
	for index, offset := range offsets {
		if short {
			binary.BigEndian.PutUint16(loca[index*stride:], uint16(offset/2))
		} else {
			binary.BigEndian.PutUint32(loca[index*stride:], offset)
		}
	}
	if len(glyf) == 0 {
		if configuration.MaxBytes < 2 {
			return nil, nil, fmt.Errorf("%w: subset glyph byte budget", ErrLimit)
		}
		glyf = []byte{0, 0}
	}
	tables := map[string][]byte{"glyf": glyf, "loca": loca}
	if err := profile.apply(face, fontMetrics, tables, configuration.CompactGIDs, ctx); err != nil {
		return nil, nil, err
	}
	if configuration.CompactGIDs {
		if err := applyCompactSubsetTables(face, fontMetrics, newToOld, oldToNew, tables); err != nil {
			return nil, nil, err
		}
	}
	if err := applySubsetCmapAndOS2(face, uint32(font.numGlyphs), oldToNew, newToOld, requiredRunes, configuration, tables); err != nil {
		return nil, nil, err
	}
	if short {
		binary.BigEndian.PutUint16(tables["head"][50:], 0)
	} else {
		binary.BigEndian.PutUint16(tables["head"][50:], 1)
	}
	encoded, err := encodeSubsetFont(ctx, face, tables, slices.Contains(needed, false), configuration.CompactGIDs, configuration)
	if err != nil {
		return nil, nil, err
	}
	return encoded, oldToNew, nil
}

// encodeSubsetFont 重建独立SFNT目录及四字节表填充，剔除失效签名及与被置空或重排字形不一致的衍生表
// 入参: ctx 取消Context, face 原字体面, replacements 替换或新增的字体表, pruned 是否置空了未用轮廓字形, compact 是否启用紧凑GID重编号, options 字节上限
// 返回: []byte 独立字体数据, error 表、字节、目录或取消错误
func encodeSubsetFont(ctx context.Context, face *fontFace, replacements map[string][]byte, pruned, compact bool, options FontSubsetOptions) ([]byte, error) {
	tagSet := make(map[string]bool, len(face.tables)+len(replacements))
	for tag := range face.tables {
		tagSet[tag] = true
	}
	for tag := range replacements {
		tagSet[tag] = true
	}
	tags := slices.Sorted(maps.Keys(tagSet))
	tags = slices.DeleteFunc(tags, func(tag string) bool {
		if tag == "DSIG" {
			return true
		}
		if _, replaced := replacements[tag]; replaced {
			return false
		}
		if compact {
			switch tag {
			case "kern", "GPOS", "GSUB", "GDEF", "JSTF", "BASE", "VORG", "MATH",
				"morx", "mort", "kerx", "ankr", "lcar", "opbd", "prop", "feat", "trak", "Zapf", "bsln", "just",
				"COLR", "CPAL", "SVG ", "gvar", "HVAR", "VVAR", "MVAR", "cvar", "fvar", "avar", "STAT",
				"hdmx", "LTSH", "VDMX", "EBLC", "EBDT", "EBSC", "CBDT", "CBLC", "sbix", "bloc", "bdat", "bhed":
				return true
			}
		}
		if !pruned {
			return false
		}
		switch tag {
		case "COLR", "CPAL", "SVG ", "gvar", "HVAR", "VVAR", "MVAR", "cvar", "fvar", "avar", "STAT", "bsln", "just",
			"hdmx", "LTSH", "VDMX", "EBLC", "EBDT", "EBSC", "CBDT", "CBLC", "sbix", "bloc", "bdat":
			return true
		}
		return false
	})
	return assembleSFNT(ctx, face, tags, replacements, options.MaxBytes, 54)
}

// subsetCFFFont 裁剪CFF1字体子集表，支持原GID保号或紧凑重编号与合成cmap
// 入参: ctx 已规范化取消Context, face 原SFNT字体面, metrics 已校验字体度量, glyphs 保留字形编号, requiredRunes 可选页面隐式查表使用的码点到旧GID映射, options 资源上限与重映射配置, work 可选包级剩余工作量
// 返回: []byte 独立SFNT, map[uint16]uint16 旧GID到新GID映射表, error 字形、结构、矩阵、预算或取消错误
func subsetCFFFont(ctx context.Context, face *fontFace, metrics *fontMetrics, glyphs []uint16, requiredRunes map[rune]uint16, options FontSubsetOptions, work *int) ([]byte, map[uint16]uint16, error) {
	data, err := face.table("CFF ")
	if err != nil {
		if _, exists := face.tables["CFF2"]; exists {
			return nil, nil, fmt.Errorf("%w: CFF2 font subsetting", ErrUnsupported)
		}
		return nil, nil, err
	}
	set, err := parseCFFSet(data)
	if err != nil {
		return nil, nil, err
	}
	if len(set.names) != 1 {
		return nil, nil, fmt.Errorf("%w: OpenType CFF FontSet count", ErrInvalid)
	}
	font, err := parseCFFFont(set, 0)
	if err != nil {
		return nil, nil, err
	}
	if font.charstringType != 2 || font.paintType != 0 {
		return nil, nil, fmt.Errorf("%w: subset CFF outline representation", ErrUnsupported)
	}
	if len(font.charstrings) != int(metrics.numGlyphs) {
		return nil, nil, fmt.Errorf("%w: subset CFF and maxp glyph count", ErrInvalid)
	}
	needed := make([]bool, len(font.charstrings))
	needed[0] = true
	queue := []uint16{0}
	for _, gid := range glyphs {
		if int(gid) >= len(needed) {
			return nil, nil, fmt.Errorf("%w: subset CFF glyph index", ErrInvalid)
		}
		if !needed[gid] {
			needed[gid] = true
			queue = append(queue, gid)
		}
	}
	remaining := options.MaxWork
	if work != nil {
		defer func() { *work -= options.MaxWork - remaining }()
	}
	var traceState *cffSubrTraceState
	if options.CompactGIDs {
		traceState = newCFFSubrTraceState(len(font.set.globalSubr))
	}
	selected := make(map[uint16]cffSubsetGlyphInfo, len(queue))
	for index := 0; index < len(queue); index++ {
		gid := queue[index]
		info, err := analyzeSubsetCFFGlyph(ctx, font, gid, metrics.unitsPerEm, &remaining, traceState)
		if err != nil {
			return nil, nil, err
		}
		selected[gid] = info
		if info.seac != nil {
			if font.cid {
				return nil, nil, fmt.Errorf("%w: CID subset CFF seac", ErrInvalid)
			}
			for _, code := range []byte{info.seac.base, info.seac.accent} {
				sid := cffStandardSID(code)
				component, present := font.charset.glyph(sid)
				if sid == 0 || !present {
					return nil, nil, fmt.Errorf("%w: missing subset CFF seac component", ErrInvalid)
				}
				if !needed[component] {
					needed[component] = true
					queue = append(queue, component)
				}
			}
		}
	}
	oldToNew, newToOld := buildSubsetGIDMap(needed, options.CompactGIDs)
	var programs [][]byte
	var charsetValues []uint16
	var fdSelect []uint8
	if options.CompactGIDs {
		programs = make([][]byte, len(newToOld))
		charsetValues = make([]uint16, len(newToOld))
		if font.cid {
			fdSelect = make([]uint8, len(newToOld))
		}
		for newGID, oldGID := range newToOld {
			if err := checkContext(ctx); err != nil {
				return nil, nil, err
			}
			programs[newGID] = font.charstrings[oldGID]
			charsetValues[newGID] = font.charset.values[oldGID]
			if font.cid {
				fdSelect[newGID] = font.fdSelect[oldGID]
			}
		}
	} else {
		programs = make([][]byte, len(font.charstrings))
		charsetValues = font.charset.values
		fdSelect = font.fdSelect
		for index, original := range font.charstrings {
			if err := checkContext(ctx); err != nil {
				return nil, nil, err
			}
			if needed[index] {
				programs[index] = original
				continue
			}
			if remaining == 0 {
				return nil, nil, fmt.Errorf("%w: CFF subset replacement work", ErrLimit)
			}
			width, _, err := metrics.horizontal(uint16(index))
			if err != nil {
				return nil, nil, err
			}
			charWidth, hasWidth := subsetCFFEmptyWidth(font, uint16(index), width, metrics.unitsPerEm)
			programs[index] = subsetCFFEmptyGlyph(charWidth, hasWidth, subsetCFFGlyphPrivate(font, uint16(index)))
			if len(programs[index]) > remaining {
				return nil, nil, fmt.Errorf("%w: CFF subset replacement work", ErrLimit)
			}
			remaining -= len(programs[index])
		}
	}
	profile := subsetFontProfile{}
	var cffBounds [4]float64
	hasCFFBounds := false
	for _, gid := range queue {
		info := selected[gid]
		rawBox := info.rawBox
		fdBox := info.fdBox
		designBox := info.designBox
		hasOutline := info.hasOutline
		if seac := info.seac; seac != nil {
			for idx, code := range []byte{seac.base, seac.accent} {
				component, _ := font.charset.glyph(cffStandardSID(code))
				child := selected[component]
				if child.seac != nil {
					return nil, nil, fmt.Errorf("%w: nested subset CFF seac", ErrInvalid)
				}
				if !child.hasOutline {
					continue
				}
				hasOutline = true
				dx, dy := 0.0, 0.0
				if idx == 1 {
					dx, dy = seac.offset.X, seac.offset.Y
				}
				if err := rawBox.mergeTranslated(child.rawBox, dx, dy); err != nil {
					return nil, nil, err
				}
				if info.hasDesignBox {
					m := info.designMatrix
					if err := designBox.mergeTranslated(child.designBox, m.A*dx+m.C*dy, m.B*dx+m.D*dy); err != nil {
						return nil, nil, err
					}
				}
			}
		}
		if hasOutline {
			var fb cffBoundsAcc
			if info.hasFDMatrix {
				if info.hasFDBox {
					fb = fdBox
				} else {
					var err error
					fb, err = rawBox.transformAxisAligned(info.fdMatrix)
					if err != nil {
						return nil, nil, err
					}
				}
			} else {
				fb = rawBox
			}
			cb, err := fb.rect()
			if err != nil {
				return nil, nil, err
			}
			box := [4]float64{cb.X, cb.Y, cb.X + cb.Width, cb.Y + cb.Height}
			if !finite4(box[0], box[1], box[2], box[3]) {
				return nil, nil, fmt.Errorf("%w: subset CFF FontBBox range", ErrLimit)
			}
			if !hasCFFBounds {
				cffBounds, hasCFFBounds = box, true
			} else {
				cffBounds[0], cffBounds[1] = min(cffBounds[0], box[0]), min(cffBounds[1], box[1])
				cffBounds[2], cffBounds[3] = max(cffBounds[2], box[2]), max(cffBounds[3], box[3])
			}
		}
		var db cffBoundsAcc
		if hasOutline {
			if info.hasDesignBox {
				db = designBox
			} else {
				var err error
				db, err = rawBox.transformAxisAligned(info.designMatrix)
				if err != nil {
					return nil, nil, err
				}
			}
		}
		bounds, err := db.rect()
		if err != nil {
			return nil, nil, err
		}
		xMin, yMin := math.Floor(bounds.X), math.Floor(bounds.Y)
		xMax, yMax := math.Ceil(bounds.X+bounds.Width), math.Ceil(bounds.Y+bounds.Height)
		if xMin < -32768 || yMin < -32768 || xMax > 32767 || yMax > 32767 {
			return nil, nil, fmt.Errorf("%w: subset CFF bounds outside FWORD", ErrInvalid)
		}
		bounds = Rect{X: xMin, Y: yMin, Width: xMax - xMin, Height: yMax - yMin}
		if err := profile.addBounds(gid, bounds, hasOutline, metrics); err != nil {
			return nil, nil, err
		}
	}
	var encoded []byte
	if options.CompactGIDs {
		plan, err := assembleSubsetCFFCompactPlan(font, programs, charsetValues, fdSelect, newToOld, traceState)
		if err != nil {
			return nil, nil, err
		}
		encoded, err = encodeSubsetCFFTableWithPlan(ctx, font, plan, cffBounds[:], true, options)
		if err != nil {
			return nil, nil, err
		}
	} else {
		encoded, err = encodeSubsetCFFTable(ctx, font, programs, charsetValues, fdSelect, cffBounds[:], false, options)
		if err != nil {
			return nil, nil, err
		}
	}
	tables := map[string][]byte{"CFF ": encoded}
	if err := profile.apply(face, metrics, tables, options.CompactGIDs, ctx); err != nil {
		return nil, nil, err
	}
	if options.CompactGIDs {
		if err := applyCompactSubsetTables(face, metrics, newToOld, oldToNew, tables); err != nil {
			return nil, nil, err
		}
	}
	if err := applySubsetCmapAndOS2(face, uint32(len(font.charstrings)), oldToNew, newToOld, requiredRunes, options, tables); err != nil {
		return nil, nil, err
	}
	out, err := encodeSubsetFont(ctx, face, tables, slices.Contains(needed, false), options.CompactGIDs, options)
	if err != nil {
		return nil, nil, err
	}
	return out, oldToNew, nil
}

// inspectTrueTypeSimpleGlyphHeader 直接解析TrueType简单字形10字节包围盒头、轮廓端点表、指令长度并单遍校验flags与X/Y坐标完整性，免解全部轮廓点坐标
// 入参: raw 单个简单字形glyf切片, gid 字形编号, budget 预算控制器
// 返回: Rect 字形设计单位包围盒, int 总点数, int 轮廓数, int 指令字节数, error 结构或预算错误
func inspectTrueTypeSimpleGlyphHeader(raw []byte, gid uint16, budget *trueTypeBudget) (Rect, int, int, int, error) {
	if err := budget.charge(1); err != nil {
		return Rect{}, 0, 0, 0, err
	}
	if len(raw) < 10 {
		return Rect{}, 0, 0, 0, fmt.Errorf("TrueType glyph %d: %w: truncated TrueType glyph", gid, ErrInvalid)
	}
	contours := int(int16(binary.BigEndian.Uint16(raw[0:2])))
	xMin := int16(binary.BigEndian.Uint16(raw[2:4]))
	yMin := int16(binary.BigEndian.Uint16(raw[4:6]))
	xMax := int16(binary.BigEndian.Uint16(raw[6:8]))
	yMax := int16(binary.BigEndian.Uint16(raw[8:10]))
	if xMin > xMax || yMin > yMax {
		return Rect{}, 0, 0, 0, fmt.Errorf("%w: inverted glyf bounds for glyph %d", ErrInvalid, gid)
	}
	box := Rect{X: float64(xMin), Y: float64(yMin), Width: float64(int32(xMax) - int32(xMin)), Height: float64(int32(yMax) - int32(yMin))}
	if contours == 0 && len(raw) == 10 {
		return box, 0, 0, 0, nil
	}
	endPos := 10 + 2*contours
	if endPos+2 > len(raw) {
		return Rect{}, 0, 0, 0, fmt.Errorf("TrueType glyph %d: %w: truncated TrueType glyph", gid, ErrInvalid)
	}
	points := 0
	for i := range contours {
		endPt := int(binary.BigEndian.Uint16(raw[10+2*i:]))
		if endPt < points {
			return Rect{}, 0, 0, 0, fmt.Errorf("TrueType glyph %d: %w: non-increasing contour endpoints", gid, ErrInvalid)
		}
		points = endPt + 1
	}
	instrLen := int(binary.BigEndian.Uint16(raw[endPos : endPos+2]))
	pos := endPos + 2 + instrLen
	if pos > len(raw) {
		return Rect{}, 0, 0, 0, fmt.Errorf("TrueType glyph %d: %w: truncated TrueType glyph", gid, ErrInvalid)
	}
	if err := budget.reserve(points, contours); err != nil {
		return Rect{}, 0, 0, 0, fmt.Errorf("TrueType glyph %d: %w", gid, err)
	}
	var xBytes, yBytes int64
	for i := 0; i < points; {
		if pos >= len(raw) {
			return Rect{}, 0, 0, 0, fmt.Errorf("TrueType glyph %d: %w: truncated TrueType glyph", gid, ErrInvalid)
		}
		flag := raw[pos]
		pos++
		repeat := 1
		if flag&8 != 0 {
			if pos >= len(raw) {
				return Rect{}, 0, 0, 0, fmt.Errorf("TrueType glyph %d: %w: truncated TrueType glyph", gid, ErrInvalid)
			}
			repeat += int(raw[pos])
			pos++
		}
		if repeat > points-i {
			return Rect{}, 0, 0, 0, fmt.Errorf("TrueType glyph %d: %w: repeated flags exceed point count", gid, ErrInvalid)
		}
		if flag&2 != 0 {
			xBytes += int64(repeat)
		} else if flag&16 == 0 {
			xBytes += int64(repeat) * 2
		}
		if flag&4 != 0 {
			yBytes += int64(repeat)
		} else if flag&32 == 0 {
			yBytes += int64(repeat) * 2
		}
		i += repeat
	}
	if xBytes+yBytes > int64(len(raw)-pos) {
		return Rect{}, 0, 0, 0, fmt.Errorf("TrueType glyph %d: %w: truncated TrueType glyph", gid, ErrInvalid)
	}
	return box, points, contours, instrLen, nil
}

// analyzeSubsetCFFGlyph 在单遍轻量Type2解释器中同步完成字形校验、精确包围盒累计与可选子程序调用点追踪
// 入参: ctx 取消Context, font 原CFF字体, gid 原GID, unitsPerEm 每em设计单位数, remaining 共享操作预算, trace 可选子程序追踪状态
// 返回: cffSubsetGlyphInfo 精确包围盒与seac结果, error 程序、矩阵、预算或取消错误
func analyzeSubsetCFFGlyph(ctx context.Context, font *cffFont, gid uint16, unitsPerEm uint16, remaining *int, trace *cffSubrTraceState) (cffSubsetGlyphInfo, error) {
	fd := font.top
	if font.cid {
		fd = font.fontDict[font.fdSelect[gid]]
	}
	private := fd.private
	if !finite2(private.defaultWidth, private.nominalWidth) {
		return cffSubsetGlyphInfo{}, fmt.Errorf("%w: invalid Type2 context", ErrInvalid)
	}
	if len(font.set.globalSubr) > 65536 || len(private.localSubr) > 65536 {
		return cffSubsetGlyphInfo{}, fmt.Errorf("%w: Type2 subroutine count", ErrLimit)
	}
	designMatrix, err := font.designMatrix(gid, unitsPerEm)
	if err != nil {
		return cffSubsetGlyphInfo{}, err
	}
	var fdMatrix Matrix
	hasFDMatrix := false
	if font.cid && fd.matrix != nil {
		fdMatrix = *fd.matrix
		if font.top.matrix == nil {
			fdMatrix = (Matrix{A: 1000, D: 1000}).Mul(fdMatrix)
		}
		if !finite6(fdMatrix.A, fdMatrix.B, fdMatrix.C, fdMatrix.D, fdMatrix.E, fdMatrix.F) {
			return cffSubsetGlyphInfo{}, fmt.Errorf("%w: subset CFF FontBBox matrix", ErrLimit)
		}
		hasFDMatrix = true
	}
	var privKey [2]uint32
	if trace != nil {
		privKey, err = cffPrivateKey(fd)
		if err != nil {
			return cffSubsetGlyphInfo{}, err
		}
		trace.refs = trace.refs[:0]
		trace.progs = trace.progs[:0]
		clear(trace.refToTag)
		rootRef := cffProgRef{kind: 0, index: int(gid)}
		trace.refs = append(trace.refs, rootRef)
		trace.progs = append(trace.progs, font.charstrings[gid])
		trace.refToTag[rootRef] = 0
	}
	seed := uint32(0x6d2b79f5)
	if private.randomSeed != 0 {
		seed = uint32(private.randomSeed)
	}
	interp := cffSubsetInterpreter{
		ctx:          ctx,
		remaining:    1 << 20,
		work:         remaining,
		defaultWidth: private.defaultWidth,
		nominalWidth: private.nominalWidth,
		trackFD:      hasFDMatrix && (fdMatrix.B != 0 || fdMatrix.C != 0),
		fdMatrix:     fdMatrix,
		trackDesign:  designMatrix.B != 0 || designMatrix.C != 0,
		designMatrix: designMatrix,
		trace:        trace,
		privKey:      privKey,
		localSubr:    private.localSubr,
	}
	cb := cffType2Callbacks{
		spend:     interp.spend,
		onWidth:   interp.setWidth,
		onPath:    interp.path,
		onFlex:    interp.flex,
		onEndChar: interp.endChar,
	}
	if trace != nil {
		cb.onCallSubr = interp.onCallSubr
	}
	interp.engine = cffType2Engine{
		globalSubr:  font.set.globalSubr,
		localSubr:   private.localSubr,
		randomState: seed,
		strictHints: true,
		callbacks:   cb,
	}
	ended, err := interp.engine.execute(font.charstrings[gid], 0, 0)
	if err != nil {
		return cffSubsetGlyphInfo{}, err
	}
	if !ended {
		return cffSubsetGlyphInfo{}, fmt.Errorf("%w: Type2 missing endchar", ErrInvalid)
	}
	if trace != nil && interp.engine.randomUsed {
		trace.randomUsed = true
	}
	return cffSubsetGlyphInfo{
		hasOutline:   interp.hasOutline,
		rawBox:       interp.rawBox,
		fdBox:        interp.fdBox,
		hasFDBox:     interp.trackFD,
		designBox:    interp.designBox,
		hasDesignBox: interp.trackDesign,
		designMatrix: designMatrix,
		fdMatrix:     fdMatrix,
		hasFDMatrix:  hasFDMatrix,
		seac:         interp.seac,
	}, nil
}

// spend 扣减单字形与跨字形共享操作预算并检查Context取消信号
// 入参: count 操作数
// 返回: error 取消或预算错误
func (p *cffSubsetInterpreter) spend(count int) error {
	if err := checkContext(p.ctx); err != nil {
		return err
	}
	if count > p.remaining {
		return fmt.Errorf("%w: Type2 operation budget", ErrLimit)
	}
	if p.work != nil {
		if count > *p.work {
			return fmt.Errorf("%w: Type2 cumulative operation budget", ErrLimit)
		}
		*p.work -= count
	}
	p.remaining -= count
	return nil
}

// setWidth 校验Type2宽度有限性
// 入参: delta 相对nominalWidthX的增量
// 返回: error 非有限宽度错误
func (p *cffSubsetInterpreter) setWidth(delta float64) error {
	if !finite1(p.nominalWidth + delta) {
		return fmt.Errorf("%w: non-finite Type2 width", ErrInvalid)
	}
	return nil
}

// onCallSubr 在单遍执行期间同步记录可达子程序索引与静态调用字面量区间
// 入参: isGlobal 是否全局子程序, idx 子程序索引, meta 操作数字面量元数据
// 返回: uint64 被调子程序追踪标签, error 固定返回nil
func (p *cffSubsetInterpreter) onCallSubr(isGlobal bool, idx int, meta cffType2OperandMeta) (uint64, error) {
	t := p.trace
	callOp := byte(10)
	childRef := cffProgRef{kind: 2, privKey: p.privKey, index: idx}
	var childCode []byte
	if isGlobal {
		callOp = 29
		childRef = cffProgRef{kind: 1, index: idx}
		childCode = p.engine.globalSubr[idx]
		t.usedGlobal[idx] = true
	} else {
		childCode = p.localSubr[idx]
		flags := t.usedLocal[p.privKey]
		if flags == nil {
			flags = make([]bool, len(p.localSubr))
			t.usedLocal[p.privKey] = flags
		}
		flags[idx] = true
	}
	static := false
	if meta.literal {
		raw := t.progs[meta.tag]
		if meta.end < len(raw) && raw[meta.start] != 255 && raw[meta.end] == callOp {
			static = true
		}
	}
	if static {
		ref := t.refs[meta.tag]
		t.sites[ref] = append(t.sites[ref], cffType2CallSite{
			start:    meta.start,
			end:      meta.end,
			isGlobal: isGlobal,
			privKey:  p.privKey,
			target:   idx,
		})
	} else if isGlobal {
		t.globalPinned = true
	} else {
		t.localPinned[p.privKey] = true
	}
	if tag, exists := t.refToTag[childRef]; exists {
		return tag, nil
	}
	tag := uint64(len(t.refs))
	t.refs = append(t.refs, childRef)
	t.progs = append(t.progs, childCode)
	t.refToTag[childRef] = tag
	return tag, nil
}

// endChar 校验endchar参数并记录可选seac组合字形引用
// 入参: a 清栈后操作数
// 返回: error 参数数量或seac码点错误
func (p *cffSubsetInterpreter) endChar(a []float64) error {
	if len(a) != 0 && len(a) != 4 {
		return type2Arguments(14)
	}
	if len(a) == 4 {
		if !type2Integer(a[2], 0, 255) || !type2Integer(a[3], 0, 255) {
			return fmt.Errorf("%w: Type2 seac character code", ErrInvalid)
		}
		p.seac = &type2Seac{offset: Point{a[0], a[1]}, base: uint8(a[2]), accent: uint8(a[3])}
	}
	return nil
}

// move 推进子路径起点，空子路径在真正发射线段或曲线前不计入轮廓包围盒
// 入参: dx 横向增量, dy 纵向增量
// 返回: error 非有限坐标错误
func (p *cffSubsetInterpreter) move(dx, dy float64) error {
	p.point.X += dx
	p.point.Y += dy
	if !finite2(p.point.X, p.point.Y) {
		return fmt.Errorf("%w: non-finite Type2 point", ErrInvalid)
	}
	p.figStart = p.point
	p.hasFigure = true
	p.figHasSeg = false
	return nil
}

// line 按相对增量推进直线并流式更新全部所需包围盒
// 入参: dx 横向增量, dy 纵向增量
// 返回: error 路径或坐标错误
func (p *cffSubsetInterpreter) line(dx, dy float64) error {
	if !p.hasFigure {
		return fmt.Errorf("%w: Type2 line before moveto", ErrInvalid)
	}
	p.point.X += dx
	p.point.Y += dy
	if !finite2(p.point.X, p.point.Y) {
		return fmt.Errorf("%w: non-finite Type2 line", ErrInvalid)
	}
	p.hasOutline = true
	if !p.figHasSeg {
		p.figHasSeg = true
		if err := p.rawBox.addPoint(p.figStart); err != nil {
			return err
		}
		if p.trackFD {
			if err := p.fdBox.addPoint(p.fdMatrix.Transform(p.figStart)); err != nil {
				return err
			}
		}
		if p.trackDesign {
			if err := p.designBox.addPoint(p.designMatrix.Transform(p.figStart)); err != nil {
				return err
			}
		}
	}
	if err := p.rawBox.addPoint(p.point); err != nil {
		return err
	}
	if p.trackFD {
		if err := p.fdBox.addPoint(p.fdMatrix.Transform(p.point)); err != nil {
			return err
		}
	}
	if p.trackDesign {
		if err := p.designBox.addPoint(p.designMatrix.Transform(p.point)); err != nil {
			return err
		}
	}
	return nil
}

// curve 按相对增量推进三次贝塞尔曲线并流式更新精确极值包围盒
// 入参: dx1,dy1,dx2,dy2,dx3,dy3 连续相对增量
// 返回: error 路径或坐标错误
func (p *cffSubsetInterpreter) curve(dx1, dy1, dx2, dy2, dx3, dy3 float64) error {
	if !p.hasFigure {
		return fmt.Errorf("%w: Type2 curve before moveto", ErrInvalid)
	}
	p0 := p.point
	c1 := Point{p0.X + dx1, p0.Y + dy1}
	c2 := Point{c1.X + dx2, c1.Y + dy2}
	p1 := Point{c2.X + dx3, c2.Y + dy3}
	p.point = p1
	if !finite6(c1.X, c1.Y, c2.X, c2.Y, p1.X, p1.Y) {
		return fmt.Errorf("%w: non-finite Type2 curve", ErrInvalid)
	}
	p.hasOutline = true
	p.figHasSeg = true
	if err := p.rawBox.addCubic(p0, c1, c2, p1); err != nil {
		return err
	}
	if p.trackFD {
		m := p.fdMatrix
		if err := p.fdBox.addCubic(m.Transform(p0), m.Transform(c1), m.Transform(c2), m.Transform(p1)); err != nil {
			return err
		}
	}
	if p.trackDesign {
		m := p.designMatrix
		if err := p.designBox.addCubic(m.Transform(p0), m.Transform(c1), m.Transform(c2), m.Transform(p1)); err != nil {
			return err
		}
	}
	return nil
}

// path 执行全部单字节Type2路径命令
// 入参: op 路径操作符, a 操作数列表
// 返回: error 参数或坐标错误
func (p *cffSubsetInterpreter) path(op byte, a []float64) error {
	if op != 4 && op != 21 && op != 22 && !p.hasFigure {
		return type2Arguments(op)
	}
	n := len(a)
	switch op {
	case 4, 22:
		if n != 1 {
			return type2Arguments(op)
		}
		if op == 4 {
			return p.move(0, a[0])
		}
		return p.move(a[0], 0)
	case 21:
		if n != 2 {
			return type2Arguments(op)
		}
		return p.move(a[0], a[1])
	case 5:
		if n < 2 || n%2 != 0 {
			return type2Arguments(op)
		}
		for i := 0; i < n; i += 2 {
			if err := p.line(a[i], a[i+1]); err != nil {
				return err
			}
		}
	case 6, 7:
		if n == 0 {
			return type2Arguments(op)
		}
		for i, value := range a {
			dx, dy := value, 0.0
			if (i%2 == 0) == (op == 7) {
				dx, dy = 0, value
			}
			if err := p.line(dx, dy); err != nil {
				return err
			}
		}
	case 8, 24:
		curves := n
		if op == 24 {
			curves -= 2
		}
		if curves < 6 || curves%6 != 0 {
			return type2Arguments(op)
		}
		for i := 0; i < curves; i += 6 {
			if err := p.curve(a[i], a[i+1], a[i+2], a[i+3], a[i+4], a[i+5]); err != nil {
				return err
			}
		}
		if op == 24 {
			return p.line(a[n-2], a[n-1])
		}
	case 25:
		if n < 8 || (n-6)%2 != 0 {
			return type2Arguments(op)
		}
		for i := 0; i < n-6; i += 2 {
			if err := p.line(a[i], a[i+1]); err != nil {
				return err
			}
		}
		return p.curve(a[n-6], a[n-5], a[n-4], a[n-3], a[n-2], a[n-1])
	case 26, 27, 30, 31:
		if n < 4 || n%4 > 1 {
			return type2Arguments(op)
		}
		odd := 0.0
		if (op == 26 || op == 27) && n%4 == 1 {
			odd, a = a[0], a[1:]
		}
		horizontal := op == 27 || op == 31
		for len(a) >= 4 {
			var dx1, dy1, dx3, dy3 float64
			if op == 26 || op == 27 {
				dx1, dy1, dx3, dy3 = odd, a[0], 0, a[3]
				if horizontal {
					dx1, dy1, dx3, dy3 = a[0], odd, a[3], 0
				}
				odd = 0
			} else {
				if horizontal {
					dx1, dy3 = a[0], a[3]
					if len(a) == 5 {
						dx3 = a[4]
					}
				} else {
					dy1, dx3 = a[0], a[3]
					if len(a) == 5 {
						dy3 = a[4]
					}
				}
				horizontal = !horizontal
			}
			if err := p.curve(dx1, dy1, a[1], a[2], dx3, dy3); err != nil {
				return err
			}
			a = a[4:]
		}
	}
	return nil
}

// flex 将四种Type2 flex命令展开为两条三次贝塞尔曲线直接累计包围盒
// 入参: op 转义操作符, a flex操作数列表
// 返回: error 参数或坐标错误
func (p *cffSubsetInterpreter) flex(op byte, a []float64) error {
	var d [12]float64
	switch op {
	case 34:
		if len(a) != 7 {
			return type2Arguments(op)
		}
		d = [12]float64{a[0], 0, a[1], a[2], a[3], 0, a[4], 0, a[5], -a[2], a[6], 0}
	case 35:
		if len(a) != 13 {
			return type2Arguments(op)
		}
		copy(d[:], a[:12])
	case 36:
		if len(a) != 9 {
			return type2Arguments(op)
		}
		d = [12]float64{a[0], a[1], a[2], a[3], a[4], 0, a[5], 0, a[6], a[7], a[8], -(a[1] + a[3] + a[7])}
	case 37:
		if len(a) != 11 {
			return type2Arguments(op)
		}
		copy(d[:10], a[:10])
		dx, dy := a[0]+a[2]+a[4]+a[6]+a[8], a[1]+a[3]+a[5]+a[7]+a[9]
		if math.Abs(dx) > math.Abs(dy) {
			d[10], d[11] = a[10], -dy
		} else {
			d[10], d[11] = -dx, a[10]
		}
	}
	if err := p.curve(d[0], d[1], d[2], d[3], d[4], d[5]); err != nil {
		return err
	}
	return p.curve(d[6], d[7], d[8], d[9], d[10], d[11])
}

// subsetCFFGlyphPrivate 按原FDSelect选择宽度及局部子程序，不把FD索引改写为字体集合索引
// 入参: font 原CFF字体, gid 已验证的原GID
// 返回: cffPrivate 字形私有字典
func subsetCFFGlyphPrivate(font *cffFont, gid uint16) cffPrivate {
	if font.cid {
		return font.fontDict[font.fdSelect[gid]].private
	}
	return font.top.private
}

// subsetCFFEmptyWidth 按字体矩阵将hmtx水平步进宽换算为CFF字形空间宽度
// 入参: font 原CFF字体, gid 字形编号, advance hmtx水平步进宽, unitsPerEm SFNT每em设计单位数
// 返回: float64 字形空间宽度, bool 是否可逆换算
func subsetCFFEmptyWidth(font *cffFont, gid, advance, unitsPerEm uint16) (float64, bool) {
	if font.top.matrix == nil && (!font.cid || font.fontDict[font.fdSelect[gid]].matrix == nil) {
		if unitsPerEm == 1000 {
			return float64(advance), true
		}
		width := float64(advance) * 1000 / float64(unitsPerEm)
		return width, finite1(width)
	}
	matrix, err := font.designMatrix(gid, unitsPerEm)
	if err != nil || matrix.A == 0 || matrix.B != 0 {
		return 0, false
	}
	width := float64(advance) / matrix.A
	return width, finite1(width)
}

// subsetCFFEmptyGlyph 生成无轮廓Type2程序，无法简洁表达宽度时省略宽度以依赖hmtx
// 入参: width 字形空间宽度, hasWidth 是否具备有效换算宽度, private 原私有字典的宽度参数
// 返回: []byte 空字形程序
func subsetCFFEmptyGlyph(width float64, hasWidth bool, private cffPrivate) []byte {
	if !hasWidth || width == private.defaultWidth {
		return []byte{14}
	}
	delta := width - private.nominalWidth
	if !finite1(delta) || delta+private.nominalWidth != width {
		return []byte{14}
	}
	if delta == math.Trunc(delta) && delta >= -32768 && delta <= 32767 {
		return append(subsetType2Integer(int(delta)), 14)
	}
	fixed := delta * 65536
	if fixed == math.Trunc(fixed) && fixed >= math.MinInt32 && fixed <= math.MaxInt32 {
		return append(binary.BigEndian.AppendUint32([]byte{255}, uint32(int32(fixed))), 14)
	}
	return []byte{14}
}

// subsetType2Integer 编码已限定为有符号十六位的Type2整数
// 入参: value 范围已验证的整数
// 返回: []byte Type2操作数
func subsetType2Integer(value int) []byte {
	switch {
	case value >= -107 && value <= 107:
		return []byte{byte(value + 139)}
	case value >= 108 && value <= 1131:
		value -= 108
		return []byte{byte(value/256 + 247), byte(value)}
	case value <= -108 && value >= -1131:
		value = -value - 108
		return []byte{byte(value/256 + 251), byte(value)}
	default:
		return binary.BigEndian.AppendUint16([]byte{28}, uint16(int16(value)))
	}
}

// encodeSubsetCFFIndex 编码CFF1索引，按最大偏移选择宽度，不改写对象内容或编号
// 入参: objects 对象字节, maximum 输出字节上限
// 返回: []byte 索引数据, error 数量、偏移或字节预算错误
func encodeSubsetCFFIndex(objects [][]byte, maximum int64) ([]byte, error) {
	if len(objects) > 65535 {
		return nil, fmt.Errorf("%w: subset CFF INDEX count", ErrLimit)
	}
	if len(objects) == 0 {
		if maximum < 2 {
			return nil, fmt.Errorf("%w: subset CFF INDEX budget", ErrLimit)
		}
		return []byte{0, 0}, nil
	}
	length := uint64(1)
	for _, object := range objects {
		length += uint64(len(object))
		if length > math.MaxUint32 {
			return nil, fmt.Errorf("%w: subset CFF INDEX offset", ErrLimit)
		}
	}
	width := 1
	for width < 4 && length >= uint64(1)<<uint(width*8) {
		width++
	}
	total := uint64(3+(len(objects)+1)*width) + length - 1
	if maximum < 0 || total > uint64(maximum) || total > uint64(int(^uint(0)>>1)) {
		return nil, fmt.Errorf("%w: subset CFF INDEX byte budget", ErrLimit)
	}
	data := make([]byte, int(total))
	binary.BigEndian.PutUint16(data, uint16(len(objects)))
	data[2] = byte(width)
	position, offset := 3+(len(objects)+1)*width, uint32(1)
	for index := 0; index <= len(objects); index++ {
		for byteIndex := 0; byteIndex < width; byteIndex++ {
			data[3+index*width+byteIndex] = byte(offset >> uint(8*(width-byteIndex-1)))
		}
		if index < len(objects) {
			copy(data[position:], objects[index])
			position += len(objects[index])
			offset += uint32(len(objects[index]))
		}
	}
	return data, nil
}

// patchSubsetCFFDictReal 按固定宽度整数及浮点数替换指定CFF字典条目并保持其余条目原字节不变
// 入参: original 原字典, values 替换或补入的固定宽度整数条目, reals 替换或补入的浮点或紧凑整数条目, maximum 输出字节上限
// 返回: []byte 字典数据, error 原字典、数值范围或字节预算错误
func patchSubsetCFFDictReal(original []byte, values map[uint16][]int64, reals map[uint16][]float64, maximum int64) ([]byte, error) {
	if _, err := parseCFFDict(original); err != nil {
		return nil, err
	}
	var output []byte
	seen := make(map[uint16]bool)
	start := 0
	for position := 0; position < len(original); {
		code := original[position]
		if code > 21 {
			_, next, err := cffNumber(original, position)
			if err != nil {
				return nil, err
			}
			position = next
			continue
		}
		operator := uint16(code)
		position++
		if code == 12 {
			operator = 0x0c00 | uint16(original[position])
			position++
		}
		entry := original[start:position]
		if operands, replace := values[operator]; replace {
			seen[operator] = true
			if operands == nil {
				start = position
				continue
			}
			var err error
			entry, err = subsetCFFEntry(operator, operands)
			if err != nil {
				return nil, err
			}
		} else if operands, replace := reals[operator]; replace {
			var err error
			entry, err = subsetCFFFloatEntry(operator, operands)
			if err != nil {
				return nil, err
			}
			seen[operator] = true
		}
		if int64(len(entry)) > maximum-int64(len(output)) {
			return nil, fmt.Errorf("%w: subset CFF DICT budget", ErrLimit)
		}
		output = append(output, entry...)
		start = position
	}
	var missing []uint16
	for operator, operands := range values {
		if !seen[operator] && operands != nil {
			missing = append(missing, operator)
		}
	}
	for operator := range reals {
		if !seen[operator] {
			missing = append(missing, operator)
		}
	}
	slices.Sort(missing)
	for _, operator := range missing {
		var entry []byte
		var err error
		if operands, ok := values[operator]; ok {
			entry, err = subsetCFFEntry(operator, operands)
		} else {
			entry, err = subsetCFFFloatEntry(operator, reals[operator])
		}
		if err != nil {
			return nil, err
		}
		if int64(len(entry)) > maximum-int64(len(output)) {
			return nil, fmt.Errorf("%w: subset CFF DICT budget", ErrLimit)
		}
		output = append(output, entry...)
	}
	return output, nil
}

// subsetCFFEntry 编码一个固定宽度整数字典条目，不把DICT整数编码用于Type2字形
// 入参: operator 字典操作符, values 有符号整数操作数
// 返回: []byte 字典条目, error 操作数范围错误
func subsetCFFEntry(operator uint16, values []int64) ([]byte, error) {
	var data []byte
	for _, value := range values {
		if value < math.MinInt32 || value > math.MaxInt32 {
			return nil, fmt.Errorf("%w: subset CFF DICT integer range", ErrLimit)
		}
		data = append(data, 29)
		data = binary.BigEndian.AppendUint32(data, uint32(int32(value)))
	}
	if operator > 255 {
		data = append(data, byte(operator>>8))
	}
	return append(data, byte(operator)), nil
}

// subsetCFFFloatEntry 编码支持紧凑整数及标准CFF Real浮点操作数的字典条目
// 入参: operator 字典操作符, values 有限浮点操作数
// 返回: []byte 字典条目, error 非有限值或编码超限错误
func subsetCFFFloatEntry(operator uint16, values []float64) ([]byte, error) {
	var data []byte
	for _, value := range values {
		encoded, err := subsetCFFNumberOperand(value)
		if err != nil {
			return nil, err
		}
		data = append(data, encoded...)
	}
	if operator > 255 {
		data = append(data, byte(operator>>8))
	}
	return append(data, byte(operator)), nil
}

// subsetCFFNumberOperand 按Adobe TN #5176编码单个CFF DICT数值，精确int32整数紧凑写出，其余用byte 30实数编码
// 入参: value 有限浮点数值
// 返回: []byte 操作数字节, error 非有限值或长度超限错误
func subsetCFFNumberOperand(value float64) ([]byte, error) {
	if !finite1(value) {
		return nil, fmt.Errorf("%w: subset CFF DICT non-finite number", ErrInvalid)
	}
	if value == 0 {
		return []byte{139}, nil
	}
	if math.Trunc(value) == value && value >= math.MinInt32 && value <= math.MaxInt32 {
		n := int64(value)
		switch {
		case n >= -107 && n <= 107:
			return []byte{byte(n + 139)}, nil
		case n >= 108 && n <= 1131:
			v := n - 108
			return []byte{byte(247 + v/256), byte(v % 256)}, nil
		case n >= -1131 && n <= -108:
			v := -n - 108
			return []byte{byte(251 + v/256), byte(v % 256)}, nil
		case n >= -32768 && n <= 32767:
			return []byte{28, byte(n >> 8), byte(n)}, nil
		default:
			return binary.BigEndian.AppendUint32([]byte{29}, uint32(int32(n))), nil
		}
	}
	text := strconv.FormatFloat(value, 'g', -1, 64)
	var nibbles []byte
	for i := 0; i < len(text); i++ {
		switch text[i] {
		case '0', '1', '2', '3', '4', '5', '6', '7', '8', '9':
			nibbles = append(nibbles, text[i]-'0')
		case '.':
			nibbles = append(nibbles, 10)
		case '-':
			nibbles = append(nibbles, 14)
		case 'e', 'E':
			if i+1 < len(text) && text[i+1] == '-' {
				nibbles = append(nibbles, 12)
				i++
			} else {
				nibbles = append(nibbles, 11)
				if i+1 < len(text) && text[i+1] == '+' {
					i++
				}
			}
		default:
			return nil, fmt.Errorf("%w: subset CFF DICT real syntax", ErrInvalid)
		}
	}
	nibbles = append(nibbles, 15)
	if len(nibbles)%2 != 0 {
		nibbles = append(nibbles, 15)
	}
	if len(nibbles)/2 >= cffMaxRealBytes {
		return nil, fmt.Errorf("%w: subset CFF DICT real length", ErrLimit)
	}
	data := make([]byte, 1+len(nibbles)/2)
	data[0] = 30
	for i := 0; i < len(nibbles); i += 2 {
		data[1+i/2] = nibbles[i]<<4 | nibbles[i+1]
	}
	return data, nil
}

// encodeSubsetCFFTable 重建CFF1表，支持自定义字符集、FDSelect、FontBBox更新与紧凑模式标准编码重置
// 入参: ctx 取消Context, font 原CFF字体, programs 新字形程序, charsetValues GID到SID或CID映射, fdSelect CID字体字典选择数组, fontBBox 可选四元组FontBBox, resetEncoding 紧凑模式下是否重置自定义编码, options 字节上限
// 返回: []byte 独立CFF表, error 字典、布局、范围或取消错误
func encodeSubsetCFFTable(ctx context.Context, font *cffFont, programs [][]byte, charsetValues []uint16, fdSelect []uint8, fontBBox []float64, resetEncoding bool, options FontSubsetOptions) ([]byte, error) {
	plan := cffCompactPlan{
		programs:      programs,
		charsetValues: charsetValues,
		fdSelect:      fdSelect,
		strings:       font.set.strings,
		globalSubr:    font.set.globalSubr,
	}
	if font.cid {
		plan.usedFDs = make([]int, len(font.fontDict))
		for i := range font.fontDict {
			plan.usedFDs[i] = i
		}
	}
	return encodeSubsetCFFTableWithPlan(ctx, font, plan, fontBBox, resetEncoding, options)
}

// encodeSubsetCFFTableWithPlan 按裁剪规划重建CFF1表，支持子程序、FDArray与Strings表同步重定位
// 入参: ctx 取消Context, font 原CFF字体, plan 裁剪与重映射规划, fontBBox 可选四元组FontBBox, resetEncoding 紧凑模式下是否重置自定义编码, options 字节上限
// 返回: []byte 独立CFF表, error 字典、布局、范围或取消错误
func encodeSubsetCFFTableWithPlan(ctx context.Context, font *cffFont, plan cffCompactPlan, fontBBox []float64, resetEncoding bool, options FontSubsetOptions) ([]byte, error) {
	maximum := min(options.MaxBytes, int64(math.MaxInt32))
	set := font.set
	_, afterName, err := parseCFFIndex(set.data, uint32(set.data[2]))
	if err != nil {
		return nil, err
	}
	topObjects, _, err := parseCFFIndex(set.data, afterName)
	if err != nil || len(topObjects) != 1 {
		return nil, fmt.Errorf("%w: OpenType CFF must have one Top DICT", ErrInvalid)
	}
	privateFonts := []cffFontDict{font.top}
	var dictionaries [][]byte
	if font.cid {
		offset, err := cffRequiredOffset(font.top.dict, 0x0c24)
		if err != nil {
			return nil, err
		}
		allDicts, _, err := parseCFFIndex(set.data, offset)
		if err != nil {
			return nil, err
		}
		privateFonts = make([]cffFontDict, len(plan.usedFDs))
		dictionaries = make([][]byte, len(plan.usedFDs))
		for newIdx, oldIdx := range plan.usedFDs {
			if oldIdx < 0 || oldIdx >= len(font.fontDict) || oldIdx >= len(allDicts) {
				return nil, fmt.Errorf("%w: subset CFF FDArray index out of range", ErrInvalid)
			}
			privateFonts[newIdx] = font.fontDict[oldIdx]
			dictionaries[newIdx] = allDicts[oldIdx]
		}
	}
	privates := make([]subsetCFFPrivate, len(privateFonts))
	privateKeys := make([][2]uint32, len(privateFonts))
	privateCache := make(map[[2]uint32]subsetCFFPrivate)
	privateBytes := int64(0)
	for index, fd := range privateFonts {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		key, err := cffPrivateKey(fd)
		if err != nil {
			return nil, err
		}
		privateKeys[index] = key
		if cached, present := privateCache[key]; present {
			privates[index] = cached
			continue
		}
		localSubr := fd.private.localSubr
		if plan.localSubrs != nil {
			if pruned, ok := plan.localSubrs[key]; ok {
				localSubr = pruned
			}
		}
		privates[index], err = buildSubsetCFFPrivate(set.data, fd, localSubr, plan.pruneEmptySubrs, maximum-privateBytes)
		if err != nil {
			return nil, err
		}
		privateBytes += int64(len(privates[index].data))
		privateCache[key] = privates[index]
	}
	encoding, customEncoding, err := subsetCFFEncoding(font)
	if err != nil {
		return nil, err
	}
	values := map[uint16][]int64{15: {0}, 17: {0}}
	for op, operands := range plan.topSIDPatches {
		values[op] = operands
	}
	var reals map[uint16][]float64
	if len(fontBBox) == 4 {
		reals = map[uint16][]float64{5: fontBBox}
	}
	if font.cid {
		values[0x0c24], values[0x0c25] = []int64{0}, []int64{0}
	} else {
		values[18] = []int64{int64(privates[0].size), 0}
		if resetEncoding {
			customEncoding = false
			if _, hasEnc := font.top.dict.value(16); hasEnc {
				values[16] = []int64{0}
			}
		} else if customEncoding {
			values[16] = []int64{0}
		}
	}
	top, err := patchSubsetCFFDictReal(topObjects[0], values, reals, maximum)
	if err != nil {
		return nil, err
	}
	coreObjects := [][][]byte{set.names, {top}, plan.strings, plan.globalSubr}
	output := bytes.Clone(set.data[:set.data[2]])
	output[3] = 4
	put := func(data []byte) (int64, error) {
		if err := checkContext(ctx); err != nil {
			return 0, err
		}
		if int64(len(data)) > maximum-int64(len(output)) {
			return 0, fmt.Errorf("%w: subset CFF table byte budget", ErrLimit)
		}
		position := int64(len(output))
		output = append(output, data...)
		return position, nil
	}
	var topPosition, topLength int
	for index, objects := range coreObjects {
		data, err := encodeSubsetCFFIndex(objects, maximum)
		if err != nil {
			return nil, err
		}
		position, err := put(data)
		if err != nil {
			return nil, err
		}
		if index == 1 {
			topPosition, topLength = int(position), len(data)
		}
	}
	var charset []byte
	if font.cid {
		charset = encodeSubsetCFFCharsetFormat2(plan.charsetValues)
	} else {
		charset = make([]byte, 1, 1+2*max(0, len(plan.charsetValues)-1))
		for _, value := range plan.charsetValues[1:] {
			charset = binary.BigEndian.AppendUint16(charset, value)
		}
	}
	position, err := put(charset)
	if err != nil {
		return nil, err
	}
	values[15][0] = position
	if customEncoding {
		position, err := put(encoding)
		if err != nil {
			return nil, err
		}
		values[16][0] = position
	}
	chars, err := encodeSubsetCFFIndex(plan.programs, maximum)
	if err != nil {
		return nil, err
	}
	position, err = put(chars)
	if err != nil {
		return nil, err
	}
	values[17][0] = position
	var fdPosition, fdLength int
	if font.cid {
		position, err := put(encodeSubsetCFFFDSelectFormat3(plan.fdSelect))
		if err != nil {
			return nil, err
		}
		values[0x0c25][0] = position
		for index, dictionary := range dictionaries {
			fdValues := map[uint16][]int64{18: {int64(privates[index].size), 0}}
			if plan.fdSIDPatches != nil {
				for op, operands := range plan.fdSIDPatches[plan.usedFDs[index]] {
					fdValues[op] = operands
				}
			}
			dictionaries[index], err = patchSubsetCFFDictReal(dictionary, fdValues, nil, maximum)
			if err != nil {
				return nil, err
			}
		}
		data, err := encodeSubsetCFFIndex(dictionaries, maximum)
		if err != nil {
			return nil, err
		}
		position, err = put(data)
		if err != nil {
			return nil, err
		}
		values[0x0c24][0] = position
		fdPosition, fdLength = int(position), len(data)
	}
	privatePositions := make(map[[2]uint32]int64)
	for index, private := range privates {
		position, present := privatePositions[privateKeys[index]]
		if !present {
			var err error
			position, err = put(private.data)
			if err != nil {
				return nil, err
			}
			privatePositions[privateKeys[index]] = position
		}
		if font.cid {
			dictionaries[index], err = patchSubsetCFFDictReal(dictionaries[index], map[uint16][]int64{18: {int64(private.size), position}}, nil, maximum)
			if err != nil {
				return nil, err
			}
		} else {
			values[18][1] = position
		}
	}
	if font.cid {
		data, err := encodeSubsetCFFIndex(dictionaries, maximum)
		if err != nil {
			return nil, err
		}
		if len(data) != fdLength {
			return nil, fmt.Errorf("%w: unstable subset CFF FDArray layout", ErrInvalid)
		}
		copy(output[fdPosition:fdPosition+fdLength], data)
	}
	top, err = patchSubsetCFFDictReal(topObjects[0], values, reals, maximum)
	if err != nil {
		return nil, err
	}
	data, err := encodeSubsetCFFIndex([][]byte{top}, maximum)
	if err != nil {
		return nil, err
	}
	if len(data) != topLength {
		return nil, fmt.Errorf("%w: unstable subset CFF Top DICT layout", ErrInvalid)
	}
	copy(output[topPosition:topPosition+topLength], data)
	return output, checkContext(ctx)
}

// buildSubsetCFFCompactPlan 针对紧凑子集执行Type2子程序可达性追踪与重编号、CID FDArray裁剪及自定义Strings裁剪
// 入参: ctx 取消Context, font 原CFF字体, programs 保留字形程序列表, charsetValues 保留字形字符集映射, fdSelect 保留字形原FDSelect索引, remaining 可选工作预算参考
// 返回: cffCompactPlan 紧凑裁剪规划, error 解析、范围、预算或取消错误
func buildSubsetCFFCompactPlan(ctx context.Context, font *cffFont, programs [][]byte, charsetValues []uint16, fdSelect []uint8, remaining *int) (cffCompactPlan, error) {
	traceBudget := 1 << 20
	if remaining != nil {
		if *remaining <= 0 {
			return cffCompactPlan{}, fmt.Errorf("%w: Type2 trace operation budget", ErrLimit)
		}
		traceBudget = min(traceBudget, *remaining)
	}
	initialBudget := traceBudget
	defer func() {
		if remaining != nil {
			spent := initialBudget - traceBudget
			if spent > 0 {
				*remaining = max(0, *remaining-spent)
			}
		}
	}()
	trace := newCFFSubrTraceState(len(font.set.globalSubr))
	for gid, prog := range programs {
		if err := checkContext(ctx); err != nil {
			return cffCompactPlan{}, err
		}
		fd := font.top
		if font.cid {
			fd = font.fontDict[fdSelect[gid]]
		}
		key, err := cffPrivateKey(fd)
		if err != nil {
			return cffCompactPlan{}, err
		}
		trace.refs = trace.refs[:0]
		trace.progs = trace.progs[:0]
		clear(trace.refToTag)
		rootRef := cffProgRef{kind: 0, index: gid}
		trace.refs = append(trace.refs, rootRef)
		trace.progs = append(trace.progs, prog)
		trace.refToTag[rootRef] = 0
		seed := uint32(0x6d2b79f5)
		if fd.private.randomSeed != 0 {
			seed = uint32(fd.private.randomSeed)
		}
		interp := cffSubsetInterpreter{
			ctx:       ctx,
			remaining: 1 << 20,
			work:      &traceBudget,
			trace:     trace,
			privKey:   key,
			localSubr: fd.private.localSubr,
		}
		interp.engine = cffType2Engine{
			globalSubr:  font.set.globalSubr,
			localSubr:   fd.private.localSubr,
			randomState: seed,
			strictHints: true,
			callbacks: cffType2Callbacks{
				spend:      interp.spend,
				onCallSubr: interp.onCallSubr,
			},
		}
		if _, err := interp.engine.execute(prog, 0, 0); err != nil {
			return cffCompactPlan{}, err
		}
		if interp.engine.randomUsed {
			trace.randomUsed = true
		}
	}
	return assembleSubsetCFFCompactPlan(font, programs, charsetValues, fdSelect, nil, trace)
}

// assembleSubsetCFFCompactPlan 基于单遍收集完成的子程序追踪状态构建紧凑重编号规划、重写静态调用点并裁剪自定义Strings
// 入参: font 原CFF字体, programs 保留字形程序列表, charsetValues 保留字符集映射, fdSelect 保留FDSelect数组, rootOldGIDs 可选新到旧GID映射（nil表示按programs下标索引）, trace 已收集子程序追踪状态
// 返回: cffCompactPlan 紧凑裁剪规划, error 私有字典或重编号错误
func assembleSubsetCFFCompactPlan(font *cffFont, programs [][]byte, charsetValues []uint16, fdSelect []uint8, rootOldGIDs []uint16, trace *cffSubrTraceState) (cffCompactPlan, error) {
	plan := cffCompactPlan{
		programs:        slices.Clone(programs),
		charsetValues:   slices.Clone(charsetValues),
		fdSelect:        slices.Clone(fdSelect),
		pruneEmptySubrs: true,
	}
	activePrivates := make(map[[2]uint32]cffPrivate, 2)
	if font.cid {
		usedFDSet := make(map[int]bool, len(fdSelect))
		for _, fd := range fdSelect {
			usedFDSet[int(fd)] = true
		}
		plan.usedFDs = slices.Sorted(maps.Keys(usedFDSet))
		oldToNewFD := make(map[int]uint8, len(plan.usedFDs))
		for newIdx, oldIdx := range plan.usedFDs {
			oldToNewFD[oldIdx] = uint8(newIdx)
			key, err := cffPrivateKey(font.fontDict[oldIdx])
			if err != nil {
				return plan, err
			}
			activePrivates[key] = font.fontDict[oldIdx].private
		}
		for i, oldFD := range fdSelect {
			plan.fdSelect[i] = oldToNewFD[int(oldFD)]
		}
	} else {
		key, err := cffPrivateKey(font.top)
		if err != nil {
			return plan, err
		}
		activePrivates[key] = font.top.private
	}
	if trace.randomUsed {
		plan.globalSubr = font.set.globalSubr
		plan.localSubrs = make(map[[2]uint32][][]byte, len(activePrivates))
		for key, priv := range activePrivates {
			plan.localSubrs[key] = priv.localSubr
		}
		pruneSubsetCFFStrings(font, &plan)
		return plan, nil
	}
	globalPinned := trace.globalPinned
	localPinned := trace.localPinned
	dedupSites := make(map[cffProgRef][]cffType2CallSite, len(trace.sites))
	for ref, list := range trace.sites {
		if len(list) == 0 {
			continue
		}
		slices.SortFunc(list, func(a, b cffType2CallSite) int {
			return a.start - b.start
		})
		unique := list[:0]
		for i := 0; i < len(list); {
			first := list[i]
			j := i + 1
			for j < len(list) && list[j].start == first.start {
				other := list[j]
				if first.isGlobal != other.isGlobal || first.target != other.target {
					if first.isGlobal || other.isGlobal {
						globalPinned = true
					}
					if !first.isGlobal {
						localPinned[first.privKey] = true
					}
					if !other.isGlobal {
						localPinned[other.privKey] = true
					}
				} else if !first.isGlobal && first.privKey != other.privKey {
					localPinned[first.privKey] = true
					localPinned[other.privKey] = true
				}
				j++
			}
			unique = append(unique, first)
			i = j
		}
		dedupSites[ref] = unique
	}
	buildSubrMap := func(orig [][]byte, used []bool, pinned bool) ([]int, []int, int) {
		if len(orig) == 0 {
			return nil, nil, 107
		}
		mapping := make([]int, len(orig))
		for i := range mapping {
			mapping[i] = -1
		}
		if pinned {
			order := make([]int, len(orig))
			for i := range orig {
				mapping[i] = i
				order[i] = i
			}
			return mapping, order, cffType2SubrBias(len(orig))
		}
		order := make([]int, 0, len(orig))
		for i := range orig {
			if i < len(used) && used[i] {
				mapping[i] = len(order)
				order = append(order, i)
			}
		}
		return mapping, order, cffType2SubrBias(len(order))
	}
	globalMap, globalOrder, newGlobalBias := buildSubrMap(font.set.globalSubr, trace.usedGlobal, globalPinned)
	localMaps := make(map[[2]uint32][]int, len(activePrivates))
	localOrders := make(map[[2]uint32][]int, len(activePrivates))
	localBiases := make(map[[2]uint32]int, len(activePrivates))
	for key, priv := range activePrivates {
		lm, lo, lb := buildSubrMap(priv.localSubr, trace.usedLocal[key], localPinned[key])
		localMaps[key], localOrders[key], localBiases[key] = lm, lo, lb
	}
	rewriteProg := func(raw []byte, ref cffProgRef) ([]byte, bool) {
		list := dedupSites[ref]
		if len(list) == 0 {
			return raw, true
		}
		var out []byte
		cursor := 0
		changed := false
		for _, site := range list {
			if site.start < cursor || site.end > len(raw) {
				return raw, false
			}
			var encoded []byte
			if site.isGlobal {
				if globalPinned {
					continue
				}
				if site.target < 0 || site.target >= len(globalMap) || globalMap[site.target] < 0 {
					return raw, false
				}
				encoded = subsetType2Integer(globalMap[site.target] - newGlobalBias)
			} else {
				if localPinned[site.privKey] {
					continue
				}
				lm := localMaps[site.privKey]
				if site.target < 0 || site.target >= len(lm) || lm[site.target] < 0 {
					return raw, false
				}
				encoded = subsetType2Integer(lm[site.target] - localBiases[site.privKey])
			}
			out = append(out, raw[cursor:site.start]...)
			out = append(out, encoded...)
			cursor = site.end
			changed = true
		}
		if !changed {
			return raw, true
		}
		out = append(out, raw[cursor:]...)
		if len(out) > 65535 {
			return raw, false
		}
		return out, true
	}
	assembleSubrs := func() bool {
		rewrittenProgs := make([][]byte, len(programs))
		for gid, prog := range programs {
			refIdx := gid
			if rootOldGIDs != nil {
				refIdx = int(rootOldGIDs[gid])
			}
			rewritten, ok := rewriteProg(prog, cffProgRef{kind: 0, index: refIdx})
			if !ok {
				return false
			}
			rewrittenProgs[gid] = rewritten
		}
		var newGlobals [][]byte
		if len(globalOrder) > 0 {
			newGlobals = make([][]byte, len(globalOrder))
			for newIdx, oldIdx := range globalOrder {
				if globalPinned && (oldIdx >= len(trace.usedGlobal) || !trace.usedGlobal[oldIdx]) {
					newGlobals[newIdx] = []byte{11}
					continue
				}
				rewritten, ok := rewriteProg(font.set.globalSubr[oldIdx], cffProgRef{kind: 1, index: oldIdx})
				if !ok {
					return false
				}
				newGlobals[newIdx] = rewritten
			}
		}
		newLocals := make(map[[2]uint32][][]byte, len(activePrivates))
		for key, priv := range activePrivates {
			order := localOrders[key]
			if len(order) == 0 {
				newLocals[key] = nil
				continue
			}
			usedFlags := trace.usedLocal[key]
			subrs := make([][]byte, len(order))
			for newIdx, oldIdx := range order {
				if localPinned[key] && (oldIdx >= len(usedFlags) || !usedFlags[oldIdx]) {
					subrs[newIdx] = []byte{11}
					continue
				}
				rewritten, ok := rewriteProg(priv.localSubr[oldIdx], cffProgRef{kind: 2, privKey: key, index: oldIdx})
				if !ok {
					return false
				}
				subrs[newIdx] = rewritten
			}
			newLocals[key] = subrs
		}
		plan.programs = rewrittenProgs
		plan.globalSubr = newGlobals
		plan.localSubrs = newLocals
		return true
	}
	if !assembleSubrs() {
		globalPinned = true
		for key := range activePrivates {
			localPinned[key] = true
		}
		globalMap, globalOrder, newGlobalBias = buildSubrMap(font.set.globalSubr, trace.usedGlobal, true)
		for key, priv := range activePrivates {
			lm, lo, lb := buildSubrMap(priv.localSubr, trace.usedLocal[key], true)
			localMaps[key], localOrders[key], localBiases[key] = lm, lo, lb
		}
		assembleSubrs()
	}
	pruneSubsetCFFStrings(font, &plan)
	return plan, nil
}

// pruneSubsetCFFStrings 裁剪CFF自定义String INDEX中未被Top DICT、保留FDArray与字符集引用的字符串并生成SID重映射补丁
// 入参: font 原CFF字体, plan 裁剪规划指针
func pruneSubsetCFFStrings(font *cffFont, plan *cffCompactPlan) {
	if len(font.set.strings) == 0 {
		return
	}
	maxSID := uint16(min(64999, 390+len(font.set.strings)))
	usedSIDs := make(map[uint16]bool)
	cffCollectDictSIDs(font.top.dict, usedSIDs, maxSID)
	if font.cid {
		for _, oldFD := range plan.usedFDs {
			cffCollectDictSIDs(font.fontDict[oldFD].dict, usedSIDs, maxSID)
		}
	} else {
		for _, sid := range plan.charsetValues[1:] {
			if sid >= 391 && sid <= maxSID {
				usedSIDs[sid] = true
			}
		}
	}
	if len(usedSIDs) == len(font.set.strings) {
		plan.strings = font.set.strings
		return
	}
	sortedSIDs := slices.Sorted(maps.Keys(usedSIDs))
	sidMap := make(map[uint16]uint16, len(sortedSIDs))
	newStrings := make([][]byte, len(sortedSIDs))
	for i, oldSID := range sortedSIDs {
		sidMap[oldSID] = uint16(391 + i)
		newStrings[i] = font.set.strings[int(oldSID-391)]
	}
	plan.strings = newStrings
	plan.topSIDPatches = cffBuildDictSIDPatches(font.top.dict, sidMap)
	if font.cid {
		plan.fdSIDPatches = make(map[int]map[uint16][]int64, len(plan.usedFDs))
		for _, oldFD := range plan.usedFDs {
			if patches := cffBuildDictSIDPatches(font.fontDict[oldFD].dict, sidMap); len(patches) > 0 {
				plan.fdSIDPatches[oldFD] = patches
			}
		}
	} else {
		for i := 1; i < len(plan.charsetValues); i++ {
			if mapped, ok := sidMap[plan.charsetValues[i]]; ok {
				plan.charsetValues[i] = mapped
			}
		}
	}
}

// cffCollectDictSIDs 收集CFF字典中所有引用自定义String INDEX的字符串标识
// 入参: dict 已解析CFF字典, used 收集结果集合, maxSID 允许的最大合法SID
func cffCollectDictSIDs(dict cffDict, used map[uint16]bool, maxSID uint16) {
	record := func(op cffOperand) {
		if op.real || !finite1(op.value) || math.Trunc(op.value) != op.value || op.value < 391 || op.value > float64(maxSID) {
			return
		}
		used[uint16(op.value)] = true
	}
	for _, entry := range dict {
		switch entry.operator {
		case 0, 1, 2, 3, 4, 0x0c00, 0x0c15, 0x0c16, 0x0c26:
			if len(entry.operands) == 1 {
				record(entry.operands[0])
			}
		case 0x0c1e:
			if len(entry.operands) == 3 {
				record(entry.operands[0])
				record(entry.operands[1])
			}
		}
	}
}

// cffBuildDictSIDPatches 按旧新自定义SID映射构造需要更新的CFF字典操作符补丁
// 入参: dict 已解析CFF字典, sidMap 旧SID到新SID映射表
// 返回: map[uint16][]int64 需替换的字典操作符与整数字面量列表
func cffBuildDictSIDPatches(dict cffDict, sidMap map[uint16]uint16) map[uint16][]int64 {
	var patches map[uint16][]int64
	remap := func(op cffOperand) (int64, bool) {
		if op.real || !finite1(op.value) || math.Trunc(op.value) != op.value || op.value < 0 || op.value > 65535 {
			return 0, false
		}
		v := uint16(op.value)
		if mapped, ok := sidMap[v]; ok {
			return int64(mapped), mapped != v
		}
		return int64(v), false
	}
	for _, entry := range dict {
		switch entry.operator {
		case 0, 1, 2, 3, 4, 0x0c00, 0x0c15, 0x0c16, 0x0c26:
			if len(entry.operands) == 1 {
				if v, changed := remap(entry.operands[0]); changed {
					if patches == nil {
						patches = make(map[uint16][]int64)
					}
					patches[entry.operator] = []int64{v}
				}
			}
		case 0x0c1e:
			if len(entry.operands) == 3 {
				r, rChanged := remap(entry.operands[0])
				o, oChanged := remap(entry.operands[1])
				if rChanged || oChanged {
					sup, err := cffInteger(entry.operands[2:3], math.MinInt32, math.MaxInt32)
					if err == nil {
						if patches == nil {
							patches = make(map[uint16][]int64)
						}
						patches[entry.operator] = []int64{r, o, sup}
					}
				}
			}
		}
	}
	return patches
}

// cffPrivateKey 提取字体字典Private条目的尺寸与偏移组合键用于共享私有字典去重
// 入参: fd CFF字体字典
// 返回: [2]uint32 私有字典尺寸与偏移键, error 缺失或范围错误
func cffPrivateKey(fd cffFontDict) ([2]uint32, error) {
	var key [2]uint32
	values, present := fd.dict.value(18)
	if !present || len(values) != 2 {
		return key, fmt.Errorf("%w: subset CFF Private range", ErrInvalid)
	}
	for field := range key {
		value, err := cffInteger(values[field:field+1], 0, math.MaxInt32)
		if err != nil {
			return key, err
		}
		key[field] = uint32(value)
	}
	return key, nil
}

// encodeSubsetCFFCharsetFormat2 按连续区间编码紧凑的CFF Format 2字符集表
// 入参: values 包含隐式.notdef在内的GID到CID或SID映射
// 返回: []byte Format 2字符集字节
func encodeSubsetCFFCharsetFormat2(values []uint16) []byte {
	out := []byte{2}
	for i := 1; i < len(values); {
		first := values[i]
		nLeft := 0
		for i+1+nLeft < len(values) && nLeft < 65535 && uint32(values[i+1+nLeft]) == uint32(first)+uint32(nLeft)+1 {
			nLeft++
		}
		out = binary.BigEndian.AppendUint16(out, first)
		out = binary.BigEndian.AppendUint16(out, uint16(nLeft))
		i += nLeft + 1
	}
	return out
}

// encodeSubsetCFFFDSelectFormat3 按连续相同字典索引编码紧凑的CFF Format 3选择表
// 入参: fdSelect 按GID排列的字体字典索引
// 返回: []byte Format 3选择表字节
func encodeSubsetCFFFDSelectFormat3(fdSelect []uint8) []byte {
	out := []byte{3, 0, 0}
	ranges := 0
	for gid := 0; gid < len(fdSelect); {
		fd := fdSelect[gid]
		start := gid
		for gid < len(fdSelect) && fdSelect[gid] == fd {
			gid++
		}
		out = binary.BigEndian.AppendUint16(out, uint16(start))
		out = append(out, fd)
		ranges++
	}
	binary.BigEndian.PutUint16(out[1:], uint16(ranges))
	return binary.BigEndian.AppendUint16(out, uint16(len(fdSelect)))
}

// buildSubsetCFFPrivate 重建局部Subrs相对偏移，支持裁剪后的子程序列表及空子程序操作符移除
// 入参: source 原CFF表, fd 原字体字典, localSubr 目标局部子程序列表, pruneEmptySubrs 无局部子程序时是否移除Subrs操作符, maximum 字节上限
// 返回: subsetCFFPrivate 私有字典及子程序, error 范围或字节预算错误
func buildSubsetCFFPrivate(source []byte, fd cffFontDict, localSubr [][]byte, pruneEmptySubrs bool, maximum int64) (subsetCFFPrivate, error) {
	values, present := fd.dict.value(18)
	if !present || len(values) != 2 {
		return subsetCFFPrivate{}, fmt.Errorf("%w: subset CFF Private range", ErrInvalid)
	}
	size, err := cffInteger(values[:1], 0, math.MaxInt32)
	if err != nil {
		return subsetCFFPrivate{}, err
	}
	offset, err := cffInteger(values[1:], 0, math.MaxInt32)
	if err != nil || offset+size > int64(len(source)) {
		return subsetCFFPrivate{}, fmt.Errorf("%w: subset CFF Private bounds", ErrInvalid)
	}
	original := source[offset : offset+size]
	if int64(len(original)) > maximum {
		return subsetCFFPrivate{}, fmt.Errorf("%w: subset CFF Private byte budget", ErrLimit)
	}
	_, hasSubrsOp := fd.private.dict.value(19)
	if pruneEmptySubrs && len(localSubr) == 0 {
		if !hasSubrsOp {
			return subsetCFFPrivate{size: len(original), data: original}, nil
		}
		dict, err := patchSubsetCFFDictReal(original, map[uint16][]int64{19: nil}, nil, maximum)
		if err != nil {
			return subsetCFFPrivate{}, err
		}
		return subsetCFFPrivate{size: len(dict), data: dict}, nil
	}
	if !hasSubrsOp && len(localSubr) == 0 {
		return subsetCFFPrivate{size: len(original), data: original}, nil
	}
	dict, err := patchSubsetCFFDictReal(original, map[uint16][]int64{19: {0}}, nil, maximum)
	if err != nil {
		return subsetCFFPrivate{}, err
	}
	dict, err = patchSubsetCFFDictReal(original, map[uint16][]int64{19: {int64(len(dict))}}, nil, maximum)
	if err != nil {
		return subsetCFFPrivate{}, err
	}
	subrs, err := encodeSubsetCFFIndex(localSubr, maximum-int64(len(dict)))
	if err != nil {
		return subsetCFFPrivate{}, err
	}
	return subsetCFFPrivate{size: len(dict), data: append(dict, subrs...)}, nil
}

// subsetCFFEncoding 保留预定义编码编号或已验证的显式编码数据，不重排主映射及补充映射
// 入参: font 原CFF字体
// 返回: []byte 显式编码数据, bool 是否需要重定位, error 编码或映射错误
func subsetCFFEncoding(font *cffFont) ([]byte, bool, error) {
	if font.cid {
		return nil, false, nil
	}
	offset, err := cffOptionalOffset(font.top.dict, 16)
	if err != nil || offset <= 1 {
		return nil, false, err
	}
	_, data, err := parseCFFEncodingRecord(font.set.data, offset, font.charset)
	return data, true, err
}

// subsetFontResourceFaceWithRunes 复用已解析首字体面裁剪单字体或集合资源，并强制保留页面隐式查表使用的码点映射
// 入参: ctx 已规范化取消Context, firstFace 已解析的零号字体面, usage 各字体面使用编号, implicitRunes 各字体面隐式查表使用的码点到旧GID映射, options 字节上限与紧凑重映射参数, work 包级剩余工作预算
// 返回: []byte 独立字体资源, map[uint32]map[uint16]uint16 各字体面的旧GID到新GID映射, error 字体、集合、预算或取消错误
func subsetFontResourceFaceWithRunes(ctx context.Context, firstFace *fontFace, usage map[uint32][]uint16, implicitRunes map[uint32]map[rune]uint16, options FontSubsetOptions, work *int) ([]byte, map[uint32]map[uint16]uint16, error) {
	data := firstFace.data
	if !firstFace.collection {
		configuration, err := subsetFontConfig(&options, work)
		if err != nil {
			return nil, nil, err
		}
		if err := checkContext(ctx); err != nil {
			return nil, nil, err
		}
		glyphs := usage[0]
		if int64(len(data)) > configuration.MaxBytes || len(glyphs) > configuration.MaxWork {
			return nil, nil, fmt.Errorf("%w: font subset input budget", ErrLimit)
		}
		if issues := firstFace.validateDirectory(); len(issues) != 0 {
			return nil, nil, fmt.Errorf("%w: font subset directory %s: %s", ErrInvalid, issues[0].table, issues[0].message)
		}
		encoded, gidMap, err := subsetFontFace(ctx, firstFace, glyphs, implicitRunes[0], configuration, work)
		if err != nil {
			return nil, nil, err
		}
		return encoded, map[uint32]map[uint16]uint16{0: gidMap}, nil
	}
	if int64(len(data)) > options.MaxBytes {
		return nil, nil, fmt.Errorf("%w: collection subset input byte budget", ErrLimit)
	}
	if err := checkContext(ctx); err != nil {
		return nil, nil, err
	}
	count := binary.BigEndian.Uint32(data[8:])
	builder, err := newFontCollectionBuilder(count, options.MaxBytes, ctx)
	if err != nil {
		return nil, nil, err
	}
	checksums := newFontChecksums(data, 3*uint64(len(data)))
	type cachedCollectionFace struct {
		header []byte
		gidMap map[uint16]uint16
	}
	cached := make(map[fontSubsetFaceKey]cachedCollectionFace)
	gidMaps := make(map[uint32]map[uint16]uint16, count)
	remaining := options.MaxWork
	if work == nil {
		work = &remaining
	}
	for index := uint32(0); index < count; index++ {
		if err := checkContext(ctx); err != nil {
			return nil, nil, err
		}
		face := firstFace
		if index != 0 {
			face, err = parseFontFace(data, index)
			if err != nil {
				return nil, nil, err
			}
		}
		if issues := face.validateDirectoryChecksums(checksums); len(issues) != 0 {
			return nil, nil, fmt.Errorf("%w: collection source face %d %s: %s", ErrInvalid, index, issues[0].table, issues[0].message)
		}
		glyphs := usage[index]
		charge := 1 + len(face.tables) + len(glyphs)
		if charge > *work {
			return nil, nil, fmt.Errorf("%w: collection subset directory budget", ErrLimit)
		}
		*work -= charge
		glyphs = slices.Clone(glyphs)
		slices.Sort(glyphs)
		glyphs = slices.Compact(glyphs)
		if len(glyphs) != 0 && glyphs[0] == 0 {
			glyphs = glyphs[1:]
		}
		encodedGlyphs := make([]byte, 2*len(glyphs))
		for i, gid := range glyphs {
			binary.BigEndian.PutUint16(encodedGlyphs[i*2:], gid)
		}
		faceRunes := implicitRunes[index]
		var encodedRunes []byte
		if len(faceRunes) != 0 {
			sortedRunes := slices.Sorted(maps.Keys(faceRunes))
			encodedRunes = make([]byte, 6*len(sortedRunes))
			for i, r := range sortedRunes {
				binary.BigEndian.PutUint32(encodedRunes[i*6:], uint32(r))
				binary.BigEndian.PutUint16(encodedRunes[i*6+4:], faceRunes[r])
			}
		}
		key := fontSubsetFaceKey{directory: string(data[face.offset : uint64(face.offset)+uint64(12+len(face.tables)*16)]), glyphs: string(encodedGlyphs), runes: string(encodedRunes)}
		if entry, present := cached[key]; present {
			if err := builder.directory(index, entry.header); err != nil {
				return nil, nil, err
			}
			gidMaps[index] = entry.gidMap
			continue
		}
		options.CollectionIndex = index
		configuration, err := subsetFontConfig(&options, work)
		if err != nil {
			return nil, nil, err
		}
		if int64(len(data)) > configuration.MaxBytes || len(glyphs) > configuration.MaxWork {
			return nil, nil, fmt.Errorf("%w: font subset input budget", ErrLimit)
		}
		font, gidMap, err := subsetFontFace(ctx, face, glyphs, faceRunes, configuration, work)
		if err != nil {
			return nil, nil, err
		}
		header, err := builder.face(index, font)
		if err != nil {
			return nil, nil, err
		}
		cached[key] = cachedCollectionFace{header: header, gidMap: gidMap}
		gidMaps[index] = gidMap
	}
	if err := checkContext(ctx); err != nil {
		return nil, nil, err
	}
	return builder.data, gidMaps, nil
}

// newFontCollectionBuilder 在字节和地址上限内建立集合头，不复制字体数据
// 入参: count 字体面数量, maximum 字节上限, ctx 取消Context
// 返回: *fontCollectionBuilder 集合构造器, error 数量、预算或取消错误
func newFontCollectionBuilder(count uint32, maximum int64, ctx context.Context) (*fontCollectionBuilder, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if count == 0 {
		return nil, fmt.Errorf("%w: empty font collection", ErrInvalid)
	}
	maximum = min(maximum, int64(math.MaxUint32), int64(int(^uint(0)>>1)))
	header := uint64(12) + uint64(count)*4
	if maximum < 0 || header > uint64(maximum) {
		return nil, fmt.Errorf("%w: collection header byte budget", ErrLimit)
	}
	b := &fontCollectionBuilder{data: make([]byte, int(header)), tables: make(map[fontCollectionTableKey][]uint32), maximum: maximum, count: count, context: ctx}
	copy(b.data, "ttcf")
	binary.BigEndian.PutUint32(b.data[4:], 0x10000)
	binary.BigEndian.PutUint32(b.data[8:], count)
	return b, nil
}

// put 写入一个四字节对齐的数据块，预算不足时不扩张缓冲
// 入参: data 数据块
// 返回: uint32 集合内地址, error 字节预算或取消错误
func (b *fontCollectionBuilder) put(data []byte) (uint32, error) {
	if err := checkContext(b.context); err != nil {
		return 0, err
	}
	size := (uint64(len(data)) + 3) &^ uint64(3)
	if size > uint64(b.maximum-int64(len(b.data))) {
		return 0, fmt.Errorf("%w: collection table byte budget", ErrLimit)
	}
	position := uint32(len(b.data))
	b.data = append(b.data, data...)
	for padding := size - uint64(len(data)); padding != 0; padding-- {
		b.data = append(b.data, 0)
	}
	return position, nil
}

// table 写入或复用内容完全相同的表，head的校验调整值按集合规则归零
// 入参: tag 表标识, data 原表数据
// 返回: uint32 表地址, uint32 表校验和, error 结构、预算或取消错误
func (b *fontCollectionBuilder) table(tag string, data []byte) (uint32, uint32, error) {
	if err := checkContext(b.context); err != nil {
		return 0, 0, err
	}
	if uint64(len(data)) > math.MaxUint32 || int64(len(data)) > b.maximum {
		return 0, 0, fmt.Errorf("%w: collection table size", ErrLimit)
	}
	if tag == "head" {
		if len(data) < 54 {
			return 0, 0, fmt.Errorf("%w: collection head table", ErrInvalid)
		}
		data = bytes.Clone(data)
		clear(data[8:12])
	}
	key := fontCollectionTableKey{digest: sha256.Sum256(data), length: uint32(len(data))}
	copy(key.tag[:], tag)
	for _, offset := range b.tables[key] {
		if bytes.Equal(data, b.data[uint64(offset):uint64(offset)+uint64(len(data))]) {
			return offset, fontChecksum(data), nil
		}
	}
	position, err := b.put(data)
	if err != nil {
		return 0, 0, err
	}
	b.tables[key] = append(b.tables[key], position)
	return position, fontChecksum(data), nil
}

// directory 写入已重定位的独立目录副本，供相同字体面和字形集合复用
// 入参: index 原字体面序号, header 已重定位的目录
// 返回: error 序号、预算或取消错误
func (b *fontCollectionBuilder) directory(index uint32, header []byte) error {
	if index >= b.count {
		return fmt.Errorf("%w: collection directory index", ErrInvalid)
	}
	position, err := b.put(header)
	if err != nil {
		return err
	}
	binary.BigEndian.PutUint32(b.data[12+index*4:], position)
	return nil
}

// face 校验独立SFNT并重定位全部表记录，不保留修改后失效的字体签名
// 入参: index 原字体面序号, font 已裁剪的独立字体
// 返回: []byte 可复用的重定位目录, error 字体、序号、预算或取消错误
func (b *fontCollectionBuilder) face(index uint32, font []byte) ([]byte, error) {
	if err := checkContext(b.context); err != nil {
		return nil, err
	}
	face, err := parseFontFace(font, 0)
	if err != nil {
		return nil, err
	}
	if face.collection || index >= b.count {
		return nil, fmt.Errorf("%w: collection source or face index", ErrInvalid)
	}
	if issues := face.validateDirectory(); len(issues) != 0 {
		return nil, fmt.Errorf("%w: collection source %s: %s", ErrInvalid, issues[0].table, issues[0].message)
	}
	if _, present := face.tables["DSIG"]; present {
		return nil, fmt.Errorf("%w: collection source retains font signature", ErrInvalid)
	}
	headerLength := 12 + 16*len(face.tables)
	position, err := b.put(font[:headerLength])
	if err != nil {
		return nil, err
	}
	binary.BigEndian.PutUint32(b.data[12+index*4:], position)
	for record := 12; record < headerLength; record += 16 {
		tag := string(font[record : record+4])
		data, err := face.table(tag)
		if err != nil {
			return nil, err
		}
		offset, checksum, err := b.table(tag, data)
		if err != nil {
			return nil, err
		}
		binary.BigEndian.PutUint32(b.data[int(position)+record+4:], checksum)
		binary.BigEndian.PutUint32(b.data[int(position)+record+8:], offset)
	}
	return bytes.Clone(b.data[int(position) : int(position)+headerLength]), nil
}

// addSimple 直接根据TrueType简单字形头部与轮廓统计更新全局字形信息，无需展开轮廓点
// 入参: gid 原字形编号, box 字形设计单位包围盒, points 轮廓点数, contours 轮廓数, instrLen 指令长度, metrics 原度量
// 返回: error 度量读取错误
func (p *subsetFontProfile) addSimple(gid uint16, box Rect, points, contours, instrLen int, metrics *fontMetrics) error {
	p.simple[0], p.simple[1] = max(p.simple[0], points), max(p.simple[1], contours)
	p.instructions = max(p.instructions, instrLen)
	return p.addBounds(gid, box, contours != 0, metrics)
}

// add 按保留轮廓及原度量更新全局字形信息，不用未保留字形扩大边界
// 入参: gid 原字形编号, glyph 已验证的展开字形, metrics 原度量, composite 是否为复合记录
// 返回: error 度量读取错误
func (p *subsetFontProfile) add(gid uint16, glyph *trueTypeGlyph, metrics *fontMetrics, composite bool) error {
	points, contours := len(glyph.points), len(glyph.endPoints)
	maximum := &p.simple
	if composite {
		maximum = &p.composite
	}
	maximum[0], maximum[1] = max(maximum[0], points), max(maximum[1], contours)
	p.instructions = max(p.instructions, len(glyph.instructions))
	p.elements = max(p.elements, len(glyph.components))
	if p.children == nil {
		p.children = make(map[uint16][]uint16)
	}
	for _, component := range glyph.components {
		p.children[gid] = append(p.children[gid], component.glyph)
	}
	return p.addBounds(gid, glyph.bounds, contours != 0, metrics)
}

// addBounds 汇总有轮廓字形的设计单位边界及横竖度量，用于两类轮廓共享的全局统计
// 入参: gid 原字形编号, box 字形设计单位边界, nonempty 是否有轮廓, metrics 原度量
// 返回: error 度量读取错误
func (p *subsetFontProfile) addBounds(gid uint16, box Rect, nonempty bool, metrics *fontMetrics) error {
	if !nonempty {
		return nil
	}
	bounds := [4]int{int(box.X), int(box.Y), int(box.X + box.Width), int(box.Y + box.Height)}
	if !p.present {
		p.bounds, p.present = bounds, true
	} else {
		p.bounds[0], p.bounds[1] = min(p.bounds[0], bounds[0]), min(p.bounds[1], bounds[1])
		p.bounds[2], p.bounds[3] = max(p.bounds[2], bounds[2]), max(p.bounds[3], bounds[3])
	}
	advance, bearing, err := metrics.horizontal(gid)
	if err != nil {
		return err
	}
	p.horizontal.add(int(advance), int(bearing), int(box.Width))
	if metrics.vhea != nil {
		advance, bearing, err := metrics.vertical(gid)
		if err != nil {
			return err
		}
		p.vertical.add(int(advance), int(bearing), int(box.Height))
	}
	return nil
}

// add 累计非空轮廓的前后侧承及延伸量
// 入参: advance 步进, bearing 前侧承, span 轮廓跨度
func (a *subsetFontAxis) add(advance, bearing, span int) {
	trailing, extent := advance-bearing-span, bearing+span
	if !a.present {
		a.leading, a.trailing, a.extent, a.present = bearing, trailing, extent, true
		return
	}
	a.leading, a.trailing, a.extent = min(a.leading, bearing), min(a.trailing, trailing), max(a.extent, extent)
}

// apply 写入裁剪后的全局边界、轮廓需求和度量极值，紧凑重编号模式下跳过将被重建覆盖的hhea与vhea最大步进扫描
// 入参: face 原字体面, metrics 保留的字形度量, tables 替换表集合, compact 是否启用紧凑GID重编号, ctx 取消Context
// 返回: error 表读取或字段范围错误
func (p *subsetFontProfile) apply(face *fontFace, metrics *fontMetrics, tables map[string][]byte, compact bool, ctx context.Context) error {
	for _, tag := range []string{"head", "maxp", "hhea", "vhea"} {
		if tag == "vhea" {
			if _, present := face.tables[tag]; !present {
				continue
			}
		}
		data, err := face.table(tag)
		if err != nil {
			return err
		}
		tables[tag] = bytes.Clone(data)
	}
	if !compact {
		for _, axis := range []struct {
			tag     string
			data    []byte
			records uint16
		}{{"hhea", metrics.hmtx, metrics.hhea.longMetrics}, {"vhea", metrics.vmtx, 0}} {
			table := tables[axis.tag]
			if table == nil {
				continue
			}
			if axis.tag == "vhea" {
				axis.records = metrics.vhea.longMetrics
			}
			var maximum uint16
			for index := 0; index < int(axis.records); index++ {
				if err := checkContext(ctx); err != nil {
					return err
				}
				maximum = max(maximum, binary.BigEndian.Uint16(axis.data[index*4:]))
			}
			binary.BigEndian.PutUint16(table[10:], maximum)
		}
	}
	for index, value := range p.bounds {
		binary.BigEndian.PutUint16(tables["head"][36+index*2:], uint16(int16(value)))
	}
	depths := make(map[uint16]int)
	var depth func(uint16) int
	depth = func(gid uint16) int {
		if value, present := depths[gid]; present {
			return value
		}
		maximum := 0
		for _, child := range p.children[gid] {
			maximum = max(maximum, 1+depth(child))
		}
		depths[gid] = maximum
		return maximum
	}
	maximumDepth := 0
	for gid := range p.children {
		maximumDepth = max(maximumDepth, depth(gid))
	}
	for _, field := range []struct{ offset, value int }{{6, p.simple[0]}, {8, p.simple[1]}, {10, p.composite[0]}, {12, p.composite[1]}, {26, p.instructions}, {28, p.elements}, {30, maximumDepth}} {
		if face.cff {
			break
		}
		if field.value > 65535 {
			return fmt.Errorf("%w: subset maxp field", ErrLimit)
		}
		binary.BigEndian.PutUint16(tables["maxp"][field.offset:], uint16(field.value))
	}
	if err := p.horizontal.apply(tables["hhea"]); err != nil {
		return err
	}
	if table := tables["vhea"]; table != nil {
		return p.vertical.apply(table)
	}
	return nil
}

// apply 写入有符号侧承和延伸字段，拒绝溢出而不截断或钳位字体度量
// 入参: table 已验证的hhea或vhea副本
// 返回: error 字段不能由FWORD表示
func (a *subsetFontAxis) apply(table []byte) error {
	for index, value := range []int{a.leading, a.trailing, a.extent} {
		if value < -32768 || value > 32767 {
			return fmt.Errorf("%w: subset metric extent outside FWORD", ErrInvalid)
		}
		binary.BigEndian.PutUint16(table[12+index*2:], uint16(int16(value)))
	}
	return nil
}

// subsetFontsLocked 在持有包写锁时执行包级字体裁剪，并在启用CompactGIDs时同步重映射所有引用页面的Glyphs.Indices
// 入参: ctx 已规范化取消Context, options 字体裁剪配置
// 返回: []ResourceOptimization 优化结果列表, error 裁剪、重写或校验错误
func (p *Package) subsetFontsLocked(ctx context.Context, options FontSubsetOptions) ([]ResourceOptimization, error) {
	result, _, err := p.subsetFontsWithReader(ctx, nil, options, false)
	return result, err
}

// subsetFontsWithReader 在持有包写锁时复用可选已校验只读快照执行包级字体裁剪，支持保留更新后的只读快照供写出路径复用
// 调用方传入非nil的reader时，若返回的快照不同于传入指针，调用方仍负责关闭原reader；内部新建的reader仅在keepReader为true且成功时交由调用方关闭
// 入参: ctx 已规范化取消Context, reader 可选已校验只读快照，nil时内部按需构造, options 字体裁剪配置, keepReader 是否返回裁剪后可直接用于写出的只读快照
// 返回: []ResourceOptimization 优化结果列表, *Reader 裁剪后可直接复用的只读快照，仅keepReader为true时返回, error 裁剪、重写或校验错误
func (p *Package) subsetFontsWithReader(ctx context.Context, reader *Reader, options FontSubsetOptions, keepReader bool) ([]ResourceOptimization, *Reader, error) {
	if options.MaxBytes < 1 || options.MaxWork < 1 {
		return nil, nil, fmt.Errorf("%w: package font optimization limits", ErrInvalid)
	}
	if options.warning == nil {
		options.warning = p.warning
	}
	collect, flush := newWarningBuffer(options.warning)
	ownedReader := reader == nil
	if ownedReader {
		var err error
		snap := p.snapshot()
		snap.warning = collect
		reader, err = snap.reader(ctx)
		if err != nil {
			return nil, nil, err
		}
	}
	closeOwned := func() {
		if ownedReader && reader != nil {
			reader.Close()
			reader = nil
		}
	}
	restoreReaderWarning := func(view *Reader) {
		if view != nil {
			view.warning = p.warning
			if view.pkg != nil {
				view.pkg.warning = p.warning
			}
		}
	}
	budget := resourceMergeBudget{bytes: reader.limits.MaxPackageBytes, work: reader.limits.MaxXMLNodes, seen: make(map[string]bool), context: ctx}
	models, err := reader.hasResourceModels(&budget)
	if err != nil {
		closeOwned()
		return nil, nil, err
	}
	if models {
		if _, err := reader.resourceReferenceGraph(&budget); err != nil {
			closeOwned()
			return nil, nil, err
		}
		if err := budget.charge(len(p.parts)); err != nil {
			closeOwned()
			return nil, nil, err
		}
		var result []ResourceOptimization
		for _, key := range slices.Sorted(maps.Keys(p.parts)) {
			if err := budget.charge(1); err != nil {
				closeOwned()
				return nil, nil, err
			}
			part := p.parts[key]
			if requiredResourceMedia(requiredFont, part.media) {
				size := int64(len(part.data))
				result = append(result, ResourceOptimization{Part: part.name, OriginalBytes: size, Bytes: size, Err: fmt.Errorf("%w: font usage depends on opaque X3D content", ErrUnsupported)})
			}
		}
		if err := checkContext(ctx); err != nil {
			closeOwned()
			return nil, nil, err
		}
		if keepReader {
			if ownedReader {
				restoreReaderWarning(reader)
			}
			flush()
			return result, reader, nil
		}
		closeOwned()
		flush()
		return result, nil, nil
	}
	usageOpts := OptimizationOptions{MaxBytes: min(options.MaxBytes, reader.limits.MaxPackageBytes), MaxWork: min(options.MaxWork, reader.limits.MaxXMLNodes)}
	usagePkg := *reader.pkg
	usagePkg.warning = collect
	usageReader := &Reader{pkg: &usagePkg, format: reader.format, limits: reader.limits, warning: collect, sequence: reader.sequence, documents: reader.documents, pages: reader.pages, fixedXML: reader.fixedXML}
	usage, implicitRunes, err := collectFontUsage(ctx, usageReader, &usageOpts, options.CompactGIDs)
	if err != nil {
		closeOwned()
		return nil, nil, err
	}
	groups := make(map[string]map[uint32][]uint16)
	for _, font := range usage {
		key := strings.ToLower(font.Part)
		if groups[key] == nil {
			groups[key] = make(map[uint32][]uint16)
		}
		groups[key][font.CollectionIndex] = font.Glyphs
	}
	pending := make(map[string]packagePart)
	remaps := make(map[string]map[uint32]map[uint16]uint16)
	sortedKeys := slices.Sorted(maps.Keys(groups))
	result := make([]ResourceOptimization, len(sortedKeys))
	type fontSubsetJob struct {
		idx   int
		key   string
		part  packagePart
		face  *fontFace
		usage map[uint32][]uint16
		runes map[uint32]map[rune]uint16
	}
	type fontSubsetOut struct {
		encoded []byte
		gidMaps map[uint32]map[uint16]uint16
		spent   int
		flush   func()
		err     error
	}
	jobs := make([]fontSubsetJob, 0, len(sortedKeys))
	for i, key := range sortedKeys {
		if err := checkContext(ctx); err != nil {
			closeOwned()
			return nil, nil, err
		}
		part := p.parts[key]
		result[i] = ResourceOptimization{Part: part.name, OriginalBytes: int64(len(part.data)), Bytes: int64(len(part.data))}
		if err := p.editable(part.name); err != nil {
			result[i].Err = err
			continue
		}
		face, err := reader.pkg.readFontFaceLimitContext(ctx, part.name, 0, options.MaxBytes)
		if err != nil {
			closeOwned()
			return nil, nil, err
		}
		jobs = append(jobs, fontSubsetJob{idx: i, key: key, part: part, face: face, usage: groups[key], runes: implicitRunes[key]})
	}
	outs := make([]fontSubsetOut, len(jobs))
	workers := min(len(jobs), runtime.GOMAXPROCS(0))
	if len(jobs) > 1 && workers > 1 && options.MaxWork >= DefaultFontSubsetOptions().MaxWork {
		runCtx, cancel := context.WithCancel(ctx)
		defer cancel()
		jobCh := make(chan int, len(jobs))
		for i := range jobs {
			jobCh <- i
		}
		close(jobCh)
		var wg sync.WaitGroup
		wg.Add(workers)
		for range workers {
			go func() {
				defer wg.Done()
				for ji := range jobCh {
					job := jobs[ji]
					partCollect, partFlush := newWarningBuffer(collect)
					localRem := options.MaxWork
					faceOpts := FontSubsetOptions{MaxBytes: options.MaxBytes, MaxWork: options.MaxWork, AllowMissingCmap: options.AllowMissingCmap, CompactGIDs: options.CompactGIDs, warning: partCollect, part: job.part.name}
					encoded, gidMaps, err := subsetFontResourceFaceWithRunes(runCtx, job.face, job.usage, job.runes, faceOpts, &localRem)
					outs[ji] = fontSubsetOut{encoded: encoded, gidMaps: gidMaps, spent: options.MaxWork - localRem, flush: partFlush, err: err}
					if err != nil && !errors.Is(err, ErrUnsupported) && !errors.Is(err, ErrRestricted) {
						cancel()
					}
				}
			}()
		}
		wg.Wait()
		var firstFatal error
		var firstRoot error
		for ji, job := range jobs {
			err := outs[ji].err
			if err == nil || errors.Is(err, ErrUnsupported) || errors.Is(err, ErrRestricted) {
				continue
			}
			partErr := &PartError{Part: job.part.name, Err: err}
			if firstFatal == nil {
				firstFatal = partErr
			}
			if ctx.Err() == nil && !errors.Is(err, context.Canceled) {
				firstRoot = partErr
				break
			}
		}
		if firstRoot != nil {
			closeOwned()
			return nil, nil, firstRoot
		}
		if firstFatal != nil {
			closeOwned()
			return nil, nil, firstFatal
		}
	} else {
		remaining := options.MaxWork
		for ji, job := range jobs {
			if err := checkContext(ctx); err != nil {
				closeOwned()
				return nil, nil, err
			}
			partCollect, partFlush := newWarningBuffer(collect)
			before := remaining
			faceOpts := FontSubsetOptions{MaxBytes: options.MaxBytes, MaxWork: options.MaxWork, AllowMissingCmap: options.AllowMissingCmap, CompactGIDs: options.CompactGIDs, warning: partCollect, part: job.part.name}
			encoded, gidMaps, err := subsetFontResourceFaceWithRunes(ctx, job.face, job.usage, job.runes, faceOpts, &remaining)
			outs[ji] = fontSubsetOut{encoded: encoded, gidMaps: gidMaps, spent: before - remaining, flush: partFlush, err: err}
			if err != nil && !errors.Is(err, ErrUnsupported) && !errors.Is(err, ErrRestricted) {
				closeOwned()
				return nil, nil, &PartError{Part: job.part.name, Err: err}
			}
		}
	}
	totalRemaining := options.MaxWork
	for ji, job := range jobs {
		out := outs[ji]
		entry := &result[job.idx]
		if out.err != nil {
			if !errors.Is(out.err, ErrUnsupported) && !errors.Is(out.err, ErrRestricted) {
				closeOwned()
				return nil, nil, &PartError{Part: job.part.name, Err: out.err}
			}
			entry.Err = out.err
			continue
		}
		totalRemaining -= out.spent
		if totalRemaining < 0 {
			closeOwned()
			return nil, nil, &PartError{Part: job.part.name, Err: fmt.Errorf("%w: cumulative font subsetting work", ErrLimit)}
		}
		encoded := out.encoded
		if int64(len(encoded)) < entry.OriginalBytes {
			if matchStandardContentType(p.format, job.part.media, "application/vnd.ms-package.obfuscated-opentype") {
				var obfErr error
				encoded, obfErr = ObfuscateFont(job.part.name, encoded)
				if obfErr != nil {
					closeOwned()
					return nil, nil, obfErr
				}
			}
			if out.flush != nil {
				out.flush()
			}
			entry.Bytes, entry.Changed = int64(len(encoded)), true
			pending[job.key] = packagePart{name: job.part.name, media: job.part.media, data: encoded}
			if options.CompactGIDs && fontSubsetHasNonIdentityRemap(out.gidMaps) {
				remaps[job.key] = out.gidMaps
			}
		}
	}
	if err := checkContext(ctx); err != nil {
		closeOwned()
		return nil, nil, err
	}
	if len(remaps) == 0 {
		if len(pending) == 0 {
			if keepReader {
				if ownedReader {
					restoreReaderWarning(reader)
				}
				flush()
				return result, reader, nil
			}
			closeOwned()
			flush()
			return result, nil, nil
		}
		closeOwned()
		q := p.storyCopy()
		q.warning = collect
		for key, value := range pending {
			q.total -= int64(len(q.parts[key].data)) - int64(len(value.data))
			q.parts[key], q.dirty[key] = value, true
		}
		if keepReader {
			nextReader, err := q.reader(ctx)
			if err != nil {
				return nil, nil, err
			}
			p.commitStory(q)
			restoreReaderWarning(nextReader)
			flush()
			return result, nextReader, nil
		}
		p.commitStory(q)
		flush()
		return result, nil, nil
	}
	closeOwned()
	q := p.storyCopy()
	q.warning = collect
	for key, value := range pending {
		q.total -= int64(len(q.parts[key].data)) - int64(len(value.data))
		q.parts[key], q.dirty[key] = value, true
	}
	for _, key := range slices.Sorted(maps.Keys(q.parts)) {
		if err := checkContext(ctx); err != nil {
			return nil, nil, err
		}
		part := q.parts[key]
		if !matchStandardContentType(q.format, part.media, fixedContentType("fixedpage")) && !matchStandardContentType(q.format, part.media, resourceDictionaryContentType) {
			continue
		}
		rewritten, changed, err := rewriteSubsetFontGlyphIndices(part.name, part.data, q.format, q.limits, remaps, q.warning != nil, ctx)
		if err != nil {
			return nil, nil, &PartError{Part: part.name, Err: err}
		}
		if !changed {
			continue
		}
		if err := q.editable(part.name); err != nil {
			return nil, nil, err
		}
		if int64(len(rewritten)) > q.limits.MaxPartBytes {
			return nil, nil, &PartError{Part: part.name, Err: fmt.Errorf("%w: rewritten glyph indices exceed part budget", ErrLimit)}
		}
		nextTotal := q.total - int64(len(part.data)) + int64(len(rewritten))
		if nextTotal > q.limits.MaxPackageBytes {
			return nil, nil, fmt.Errorf("%w: rewritten glyph indices exceed package budget", ErrLimit)
		}
		q.total = nextTotal
		q.parts[key] = packagePart{name: part.name, media: part.media, data: rewritten}
		q.dirty[key] = true
	}
	verified, err := q.reader(ctx)
	if err != nil {
		return nil, nil, err
	}
	p.commitStory(q)
	if keepReader {
		restoreReaderWarning(verified)
		flush()
		return result, verified, nil
	}
	verified.Close()
	flush()
	return result, nil, nil
}

// fontSubsetHasNonIdentityRemap 判断字体各面的GID映射是否存在实际变化
// 入参: gidMaps 字体面索引到旧新GID映射表的集合
// 返回: bool 是否至少有一个字形编号发生改变
func fontSubsetHasNonIdentityRemap(gidMaps map[uint32]map[uint16]uint16) bool {
	for _, faceMap := range gidMaps {
		for oldGID, newGID := range faceMap {
			if oldGID != newGID {
				return true
			}
		}
	}
	return false
}

// rewriteSubsetFontGlyphIndices 重写FixedPage或ResourceDictionary中引用紧凑重映射字体的Glyphs.Indices属性
// 入参: partName 当前标记部件URI, original 原始XML字节, format 文档方言, limits 资源上限, remaps 字体部件及面索引对应的旧新GID映射, relaxStructure 是否容忍跨方言结构命名空间, ctx 取消Context
// 返回: []byte 重写后XML字节, bool 是否发生修改, error XML、解析或映射缺失错误
func rewriteSubsetFontGlyphIndices(partName string, original []byte, format Format, limits Limits, remaps map[string]map[uint32]map[uint16]uint16, relaxStructure bool, ctx context.Context) ([]byte, bool, error) {
	namespace := formatNamespace(format)
	tracker := newResourceMarkupIgnoreTracker(format, format == FormatOpenXPS, ctx).withRelaxStructure(relaxStructure)
	filter := func(token xml.Token, node *xmlElement) (bool, error) {
		skip, _, err := tracker.visit(token, node)
		return skip, err
	}
	encoder := pageEncoder{format: format, ns: namespace, part: partName, limits: limits, ctx: ctx}
	stepFn := encoder.getStepFn()
	var clustersBuf []GlyphCluster
	var glyphsBuf []GlyphIndex
	var outBuf []byte
	return rewriteXMLAttributes(original, limits, ctx, nil, filter, func(node *xmlElement, attr xml.Attr) (string, bool, error) {
		if node.Name != (xml.Name{Space: namespace, Local: "Glyphs"}) || attr.Name != (xml.Name{Local: "Indices"}) {
			return attr.Value, false, nil
		}
		fontAttr, ok := node.attribute("FontUri")
		if !ok {
			return attr.Value, false, nil
		}
		uri, faceIndex, _, err := ParseFontURI(strings.Trim(fontAttr, " \t\r\n"))
		if err != nil {
			return "", false, err
		}
		fontPart, err := resolvePart(partName, uri)
		if err != nil {
			return "", false, err
		}
		faceMaps, present := remaps[strings.ToLower(fontPart)]
		if !present {
			return attr.Value, false, nil
		}
		gidMap, present := faceMaps[faceIndex]
		if !present {
			return attr.Value, false, nil
		}
		clustersBuf = clustersBuf[:0]
		glyphsBuf = glyphsBuf[:0]
		clusters, err := parseGlyphIndicesInto(attr.Value, &clustersBuf, &glyphsBuf)
		if err != nil {
			return "", false, err
		}
		modified := false
		for ci := range clusters {
			for gi := range clusters[ci].Glyphs {
				entry := &clusters[ci].Glyphs[gi]
				if !entry.HasIndex {
					continue
				}
				newGID, ok := gidMap[entry.Index]
				if !ok {
					return "", false, fmt.Errorf("%w: missing remapped glyph %d for %s", ErrInvalid, entry.Index, fontPart)
				}
				if newGID != entry.Index {
					entry.Index = newGID
					modified = true
				}
			}
		}
		if !modified {
			return attr.Value, false, nil
		}
		encoder.work, encoder.bytes = 0, 0
		needCap := len(attr.Value) + 16
		if cap(outBuf) < needCap {
			outBuf = make([]byte, 0, max(needCap, cap(outBuf)*2))
		}
		outBuf, err = appendGlyphIndices(outBuf[:0], clusters, 1, stepFn, limits.MaxPartBytes)
		if err != nil {
			return "", false, err
		}
		return string(outBuf), true, nil
	})
}

// buildSubsetGIDMap 按保留字形集合生成旧GID到新GID映射表及按新GID排序的旧GID切片
// 入参: needed 源字体各GID保留标记, compact 是否启用紧凑升序重编号
// 返回: map[uint16]uint16 旧GID到新GID映射表, []uint16 新GID到旧GID反查表
func buildSubsetGIDMap(needed []bool, compact bool) (map[uint16]uint16, []uint16) {
	oldToNew := make(map[uint16]uint16)
	var newToOld []uint16
	for oldGID, keep := range needed {
		if !keep {
			continue
		}
		if compact {
			newGID := uint16(len(newToOld))
			oldToNew[uint16(oldGID)] = newGID
			newToOld = append(newToOld, uint16(oldGID))
		} else {
			oldToNew[uint16(oldGID)] = uint16(oldGID)
			newToOld = append(newToOld, uint16(oldGID))
		}
	}
	return oldToNew, newToOld
}

// rewriteCompositeGlyphIDs 按紧凑重映射表原地替换TrueType复合字形记录中的所有组件GID
// 入参: raw 单个复合字形的glyf字节副本, oldToNew 旧GID到新GID映射表
// 返回: error 复合记录截断或组件缺失错误
func rewriteCompositeGlyphIDs(raw []byte, oldToNew map[uint16]uint16) error {
	for pos := 10; ; {
		if pos+4 > len(raw) {
			return fmt.Errorf("%w: truncated composite glyph during GID remap", ErrInvalid)
		}
		flags := binary.BigEndian.Uint16(raw[pos:])
		oldGID := binary.BigEndian.Uint16(raw[pos+2:])
		newGID, ok := oldToNew[oldGID]
		if !ok {
			return fmt.Errorf("%w: missing remapped composite component %d", ErrInvalid, oldGID)
		}
		binary.BigEndian.PutUint16(raw[pos+2:], newGID)
		pos += 4
		if flags&0x0001 != 0 {
			pos += 4
		} else {
			pos += 2
		}
		switch {
		case flags&0x0008 != 0:
			pos += 2
		case flags&0x0040 != 0:
			pos += 4
		case flags&0x0080 != 0:
			pos += 8
		}
		if pos > len(raw) {
			return fmt.Errorf("%w: truncated composite glyph transform during GID remap", ErrInvalid)
		}
		if flags&0x0020 == 0 {
			break
		}
	}
	return nil
}

// applyCompactSubsetTables 按紧凑GID顺序重建hmtx、vmtx、maxp、post与可选VORG并同步hhea和vhea记录数与最大步进
// 入参: face 原字体面, metrics 原字体度量, newToOld 新GID到旧GID表, oldToNew 旧GID到新GID表, tables 替换表集合
// 返回: error 度量读取或表数据错误
func applyCompactSubsetTables(face *fontFace, metrics *fontMetrics, newToOld []uint16, oldToNew map[uint16]uint16, tables map[string][]byte) error {
	count := len(newToOld)
	if count == 0 || count > 65535 {
		return fmt.Errorf("%w: compact subset glyph count", ErrLimit)
	}
	hmtx := make([]byte, count*4)
	var maxHAdv uint16
	for newGID, oldGID := range newToOld {
		adv, lsb, err := metrics.horizontal(oldGID)
		if err != nil {
			return err
		}
		binary.BigEndian.PutUint16(hmtx[newGID*4:], adv)
		binary.BigEndian.PutUint16(hmtx[newGID*4+2:], uint16(lsb))
		maxHAdv = max(maxHAdv, adv)
	}
	tables["hmtx"] = hmtx
	binary.BigEndian.PutUint16(tables["hhea"][10:], maxHAdv)
	binary.BigEndian.PutUint16(tables["hhea"][34:], uint16(count))
	binary.BigEndian.PutUint16(tables["maxp"][4:], uint16(count))
	if metrics.vhea != nil && tables["vhea"] != nil {
		vmtx := make([]byte, count*4)
		var maxVAdv uint16
		for newGID, oldGID := range newToOld {
			adv, tsb, err := metrics.vertical(oldGID)
			if err != nil {
				return err
			}
			binary.BigEndian.PutUint16(vmtx[newGID*4:], adv)
			binary.BigEndian.PutUint16(vmtx[newGID*4+2:], uint16(tsb))
			maxVAdv = max(maxVAdv, adv)
		}
		tables["vmtx"] = vmtx
		binary.BigEndian.PutUint16(tables["vhea"][10:], maxVAdv)
		binary.BigEndian.PutUint16(tables["vhea"][34:], uint16(count))
	}
	if _, hasPost := face.tables["post"]; hasPost {
		postData, err := face.table("post")
		if err != nil {
			return err
		}
		if len(postData) >= 32 && binary.BigEndian.Uint32(postData) != 0x00030000 {
			post3 := bytes.Clone(postData[:32])
			binary.BigEndian.PutUint32(post3, 0x00030000)
			tables["post"] = post3
		}
	}
	if len(metrics.vorg) >= 8 {
		type vorgEntry struct {
			gid uint16
			y   uint16
		}
		origCount := int(binary.BigEndian.Uint16(metrics.vorg[6:]))
		var entries []vorgEntry
		for i := range origCount {
			oldGID := binary.BigEndian.Uint16(metrics.vorg[8+4*i:])
			if newGID, ok := oldToNew[oldGID]; ok {
				entries = append(entries, vorgEntry{gid: newGID, y: binary.BigEndian.Uint16(metrics.vorg[10+4*i:])})
			}
		}
		slices.SortFunc(entries, func(a, b vorgEntry) int {
			if a.gid < b.gid {
				return -1
			}
			if a.gid > b.gid {
				return 1
			}
			return 0
		})
		vorg := make([]byte, 8+4*len(entries))
		copy(vorg[:6], metrics.vorg[:6])
		binary.BigEndian.PutUint16(vorg[6:], uint16(len(entries)))
		for i, entry := range entries {
			binary.BigEndian.PutUint16(vorg[8+4*i:], entry.gid)
			binary.BigEndian.PutUint16(vorg[10+4*i:], entry.y)
		}
		tables["VORG"] = vorg
	}
	return nil
}

// applySubsetCmapAndOS2 按配置构建子集cmap表，并在cmap重写且存在OS/2表时同步usFirstCharIndex与usLastCharIndex
// 入参: face 原字体面, numGlyphs 原字形总数, oldToNew 旧GID到新GID映射表, newToOld 按新GID升序排列的原GID列表, requiredRunes 可选页面隐式查表使用的码点到旧GID映射, options 子集配置, tables 待写入的替换表集合
// 返回: error 映射越界、表解析或编码错误
func applySubsetCmapAndOS2(face *fontFace, numGlyphs uint32, oldToNew map[uint16]uint16, newToOld []uint16, requiredRunes map[rune]uint16, options FontSubsetOptions, tables map[string][]byte) error {
	cmapTable, mapping, err := buildSubsetCmapTable(face, numGlyphs, oldToNew, newToOld, requiredRunes, options)
	if err != nil || cmapTable == nil {
		return err
	}
	tables["cmap"] = cmapTable
	if _, hasOS2 := face.tables["OS/2"]; !hasOS2 {
		return nil
	}
	os2Data, err := face.table("OS/2")
	if err != nil {
		return err
	}
	if len(os2Data) < 68 {
		return nil
	}
	var firstCode, lastCode uint16
	hasCode := false
	for r, gid := range mapping {
		if gid == 0 || !utf8.ValidRune(r) {
			continue
		}
		code := uint16(0xffff)
		if r <= 0xffff {
			code = uint16(r)
		}
		if !hasCode {
			firstCode, lastCode, hasCode = code, code, true
		} else {
			firstCode = min(firstCode, code)
			lastCode = max(lastCode, code)
		}
	}
	updated := bytes.Clone(os2Data)
	binary.BigEndian.PutUint16(updated[64:], firstCode)
	binary.BigEndian.PutUint16(updated[66:], lastCode)
	if len(updated) >= 86 && binary.BigEndian.Uint16(updated[:2]) >= 1 {
		codePage1 := binary.BigEndian.Uint32(updated[78:82])
		if codePage1&(1<<31) != 0 {
			binary.BigEndian.PutUint32(updated[78:82], codePage1&^(uint32(1)<<31))
		}
	}
	tables["OS/2"] = updated
	return nil
}

// buildSubsetCmapTable 按SynthesizeCmap或CompactGIDs生成标准OpenType Format 4与Format 12 cmap表，优先并入页面隐式码点并按newToOld确定性有序构建
// 入参: face 原字体面, numGlyphs 原字形总数, oldToNew 旧GID到新GID映射表, newToOld 按新GID升序排列的原GID列表, requiredRunes 可选页面隐式查表使用的码点到旧GID映射, options 子集配置
// 返回: []byte 新cmap表字节，无需重写时为nil, map[rune]uint16 写入新cmap的有效码点到新GID映射, error 映射越界或解析错误
func buildSubsetCmapTable(face *fontFace, numGlyphs uint32, oldToNew map[uint16]uint16, newToOld []uint16, requiredRunes map[rune]uint16, options FontSubsetOptions) ([]byte, map[rune]uint16, error) {
	if len(options.SynthesizeCmap) > 0 {
		mapping := make(map[rune]uint16, len(options.SynthesizeCmap))
		for _, r := range slices.Sorted(maps.Keys(options.SynthesizeCmap)) {
			oldGID := options.SynthesizeCmap[r]
			if !utf8.ValidRune(r) || uint32(oldGID) >= numGlyphs {
				return nil, nil, fmt.Errorf("%w: invalid SynthesizeCmap rune %U or glyph %d", ErrInvalid, r, oldGID)
			}
			if oldGID == 0 {
				continue
			}
			newGID, ok := oldToNew[oldGID]
			if !ok {
				continue
			}
			if newGID != 0 {
				mapping[r] = newGID
			}
		}
		encoded, err := encodeOpenTypeCmap(mapping)
		return encoded, mapping, err
	}
	if !options.CompactGIDs {
		return nil, nil, nil
	}
	_, hasCmap := face.tables["cmap"]
	if !hasCmap && len(requiredRunes) == 0 {
		return nil, nil, nil
	}
	mapping := make(map[rune]uint16, len(newToOld)+len(requiredRunes))
	for _, r := range slices.Sorted(maps.Keys(requiredRunes)) {
		oldGID := requiredRunes[r]
		if !utf8.ValidRune(r) || oldGID == 0 {
			continue
		}
		if newGID, ok := oldToNew[oldGID]; ok && newGID != 0 {
			mapping[r] = newGID
		}
	}
	if hasCmap {
		cmapData, err := face.table("cmap")
		if err != nil {
			return nil, nil, err
		}
		parsed, err := parseFontCmapWithWarning(cmapData, numGlyphs, options.part, options.warning)
		if err != nil {
			return nil, nil, err
		}
		for newGID, oldGID := range newToOld {
			if oldGID == 0 || newGID == 0 {
				continue
			}
			for _, r := range parsed.runesForGlyph(oldGID, fontGlyphRunesLimit) {
				if _, exists := mapping[r]; !exists {
					mapping[r] = uint16(newGID)
				}
			}
		}
	}
	encoded, err := encodeOpenTypeCmap(mapping)
	return encoded, mapping, err
}

// encodeOpenTypeCmap 合成标准OpenType cmap表，BMP优先使用Format 4，含U+FFFF、增补平面码点或超限时写出Format 12
// 入参: mapping Unicode标量到非零字形编号映射
// 返回: []byte 符合OpenType规范的完整cmap表字节, error 超出格式限制错误
func encodeOpenTypeCmap(mapping map[rune]uint16) ([]byte, error) {
	type pair struct {
		code uint32
		gid  uint16
	}
	var all []pair
	var bmp []pair
	needsFormat12 := false
	for r, gid := range mapping {
		if gid == 0 || !utf8.ValidRune(r) {
			continue
		}
		code := uint32(r)
		all = append(all, pair{code: code, gid: gid})
		if code <= 0xfffe {
			bmp = append(bmp, pair{code: code, gid: gid})
		} else {
			needsFormat12 = true
		}
	}
	slices.SortFunc(all, func(a, b pair) int {
		if a.code < b.code {
			return -1
		}
		if a.code > b.code {
			return 1
		}
		return 0
	})
	slices.SortFunc(bmp, func(a, b pair) int {
		if a.code < b.code {
			return -1
		}
		if a.code > b.code {
			return 1
		}
		return 0
	})
	type format4Seg struct {
		start uint16
		end   uint16
		delta uint16
		gids  []uint16
	}
	buildFormat4 := func(mergeGap uint32) []byte {
		var segs []format4Seg
		for i := 0; i < len(bmp); {
			startCode := bmp[i].code
			startGID := bmp[i].gid
			endIdx := i
			if mergeGap == 0 {
				for endIdx+1 < len(bmp) && bmp[endIdx+1].code == bmp[endIdx].code+1 && uint32(bmp[endIdx+1].gid) == uint32(bmp[endIdx].gid)+1 {
					endIdx++
				}
				segs = append(segs, format4Seg{start: uint16(startCode), end: uint16(bmp[endIdx].code), delta: startGID - uint16(startCode)})
			} else {
				for endIdx+1 < len(bmp) && bmp[endIdx+1].code-bmp[endIdx].code <= mergeGap {
					endIdx++
				}
				endCode := bmp[endIdx].code
				gids := make([]uint16, endCode-startCode+1)
				for j := i; j <= endIdx; j++ {
					gids[bmp[j].code-startCode] = bmp[j].gid
				}
				segs = append(segs, format4Seg{start: uint16(startCode), end: uint16(endCode), gids: gids})
			}
			i = endIdx + 1
		}
		segs = append(segs, format4Seg{start: 0xffff, end: 0xffff, delta: 1})
		segCount := len(segs)
		arrayLen := 0
		for _, seg := range segs {
			arrayLen += len(seg.gids)
		}
		totalLen := 16 + 8*segCount + 2*arrayLen
		if totalLen > 65535 {
			return nil
		}
		segCountX2 := uint16(segCount * 2)
		entrySelector := uint16(bits.Len(uint(segCount)) - 1)
		searchRange := uint16(2 << entrySelector)
		rangeShift := segCountX2 - searchRange
		out := make([]byte, totalLen)
		binary.BigEndian.PutUint16(out[0:], 4)
		binary.BigEndian.PutUint16(out[2:], uint16(totalLen))
		binary.BigEndian.PutUint16(out[6:], segCountX2)
		binary.BigEndian.PutUint16(out[8:], searchRange)
		binary.BigEndian.PutUint16(out[10:], entrySelector)
		binary.BigEndian.PutUint16(out[12:], rangeShift)
		arrayPos := 16 + 8*segCount
		for idx, seg := range segs {
			binary.BigEndian.PutUint16(out[14+2*idx:], seg.end)
			binary.BigEndian.PutUint16(out[16+2*segCount+2*idx:], seg.start)
			binary.BigEndian.PutUint16(out[16+4*segCount+2*idx:], seg.delta)
			wordPos := 16 + 6*segCount + 2*idx
			if len(seg.gids) > 0 {
				binary.BigEndian.PutUint16(out[wordPos:], uint16(arrayPos-wordPos))
				for _, gid := range seg.gids {
					binary.BigEndian.PutUint16(out[arrayPos:], gid)
					arrayPos += 2
				}
			}
		}
		return out
	}
	sub4 := buildFormat4(0)
	if sub4 == nil {
		sub4 = buildFormat4(8)
	}
	if sub4 == nil {
		sub4 = buildFormat4(65535)
	}
	if sub4 != nil && !needsFormat12 {
		headerLen := uint32(4 + 2*8)
		out := make([]byte, int(headerLen)+len(sub4))
		binary.BigEndian.PutUint16(out[2:], 2)
		binary.BigEndian.PutUint16(out[4:], 0)
		binary.BigEndian.PutUint16(out[6:], 3)
		binary.BigEndian.PutUint32(out[8:], headerLen)
		binary.BigEndian.PutUint16(out[12:], 3)
		binary.BigEndian.PutUint16(out[14:], 1)
		binary.BigEndian.PutUint32(out[16:], headerLen)
		copy(out[headerLen:], sub4)
		return out, nil
	}
	type format12Group struct {
		start uint32
		end   uint32
		gid   uint32
	}
	var groups []format12Group
	for i := 0; i < len(all); {
		j := i
		for j+1 < len(all) && all[j+1].code == all[j].code+1 && uint32(all[j+1].gid) == uint32(all[j].gid)+1 {
			j++
		}
		groups = append(groups, format12Group{start: all[i].code, end: all[j].code, gid: uint32(all[i].gid)})
		i = j + 1
	}
	sub12Len := uint64(16) + 12*uint64(len(groups))
	if sub12Len > math.MaxUint32 {
		return nil, fmt.Errorf("%w: encoded cmap format 12 exceeds uint32 range", ErrLimit)
	}
	sub12 := make([]byte, int(sub12Len))
	binary.BigEndian.PutUint16(sub12[0:], 12)
	binary.BigEndian.PutUint32(sub12[4:], uint32(sub12Len))
	binary.BigEndian.PutUint32(sub12[12:], uint32(len(groups)))
	for i, group := range groups {
		pos := 16 + 12*i
		binary.BigEndian.PutUint32(sub12[pos:], group.start)
		binary.BigEndian.PutUint32(sub12[pos+4:], group.end)
		binary.BigEndian.PutUint32(sub12[pos+8:], group.gid)
	}
	if sub4 == nil {
		headerLen := uint32(4 + 2*8)
		if uint64(headerLen)+sub12Len > math.MaxUint32 {
			return nil, fmt.Errorf("%w: encoded cmap exceeds uint32 range", ErrLimit)
		}
		out := make([]byte, int(headerLen)+len(sub12))
		binary.BigEndian.PutUint16(out[2:], 2)
		records := [2][3]uint32{{0, 4, headerLen}, {3, 10, headerLen}}
		for i, rec := range records {
			pos := 4 + 8*i
			binary.BigEndian.PutUint16(out[pos:], uint16(rec[0]))
			binary.BigEndian.PutUint16(out[pos+2:], uint16(rec[1]))
			binary.BigEndian.PutUint32(out[pos+4:], rec[2])
		}
		copy(out[headerLen:], sub12)
		return out, nil
	}
	headerLen := uint32(4 + 4*8)
	off4 := headerLen
	off12 := uint64(off4) + uint64((len(sub4)+3)&^3)
	if off12+sub12Len > math.MaxUint32 {
		return nil, fmt.Errorf("%w: encoded cmap exceeds uint32 range", ErrLimit)
	}
	out := make([]byte, int(off12)+len(sub12))
	binary.BigEndian.PutUint16(out[2:], 4)
	records := [4][3]uint32{{0, 3, off4}, {0, 4, uint32(off12)}, {3, 1, off4}, {3, 10, uint32(off12)}}
	for i, rec := range records {
		pos := 4 + 8*i
		binary.BigEndian.PutUint16(out[pos:], uint16(rec[0]))
		binary.BigEndian.PutUint16(out[pos+2:], uint16(rec[1]))
		binary.BigEndian.PutUint32(out[pos+4:], rec[2])
	}
	copy(out[off4:], sub4)
	copy(out[int(off12):], sub12)
	return out, nil
}

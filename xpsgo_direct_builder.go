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
	"bytes"
	"context"
	"fmt"
	"image/color"
	"math"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"
)

// DirectBrushNone 等常量表示流式直写画刷类别枚举
const (
	// DirectBrushNone 表示未指定画刷
	DirectBrushNone DirectBrushKind = iota
	// DirectBrushSolid8 表示8位非预乘sRGB纯色画刷，免去[]float64与*Brush堆分配
	DirectBrushSolid8
	// DirectBrushColor 表示通用色彩模型实色画刷，支持sRGB、scRGB与ContextColor
	DirectBrushColor
	// DirectBrushImage 表示图像画刷
	DirectBrushImage
	// DirectBrushLinearGradient 表示线性渐变画刷
	DirectBrushLinearGradient
	// DirectBrushRadialGradient 表示径向渐变画刷
	DirectBrushRadialGradient
	// DirectBrushModel 表示直接透传完整*Brush模型，支持VisualBrush与StaticResource
	DirectBrushModel
)

// DirectBrushKind 表示流式直写画刷类别
type DirectBrushKind uint8

// DirectBrush 以值类型描述流式直写画刷，减少高频Path与Glyphs的堆对象分配
// Opacity取值范围为[0,1]，推荐使用SolidDirectBrush等构造函数以自动设置不透明度为1
type DirectBrush struct {
	Kind            DirectBrushKind
	Opacity         float64
	Transform       *Matrix
	Solid           color.NRGBA
	Color           Color
	ImageSource     string
	ImageProfileURI string
	Viewbox         Rect
	Viewport        Rect
	TileMode        TileMode
	StartPoint      Point
	EndPoint        Point
	Center          Point
	GradientOrigin  Point
	RadiusX         float64
	RadiusY         float64
	SpreadMethod    SpreadMethod
	ColorSpace      ColorInterpolationMode
	Stops           []GradientStop
	Model           *Brush
}

// DirectPageOptions 设置流式直写页面构建器的可选页面名称、内容框、出血框、链接目标与资源字典
type DirectPageOptions struct {
	Name          string
	ContentBox    Rect
	HasContentBox bool
	BleedBox      Rect
	HasBleedBox   bool
	LinkTargets   []string
	Resources     *ResourceDictionary
}

// DirectCanvasOptions 设置PushCanvas流式开启画布的局部属性与可选资源字典
// Opacity为nil时默认不透明1.0，为非nil指针时按指定值写入
type DirectCanvasOptions struct {
	Name                    string
	Language                *string
	NavigateURI             *string
	Opacity                 *float64
	RenderTransform         *Matrix
	RenderTransformResource string
	Clip                    *Geometry
	OpacityMask             *Brush
	EdgeMode                EdgeMode
	AutomationName          string
	AutomationHelpText      string
	Resources               *ResourceDictionary
}

// DirectPathOptions 设置WritePathDirect流式直写路径的填充、描边、裁切、变换与链接属性
// Opacity为nil时默认不透明1.0，StrokeThickness语义与Path模型字段一致
type DirectPathOptions struct {
	Name                    string
	Language                *string
	NavigateURI             *string
	Opacity                 *float64
	RenderTransform         *Matrix
	RenderTransformResource string
	Clip                    *Geometry
	OpacityMask             *Brush
	Fill                    DirectBrush
	Stroke                  DirectBrush
	StrokeThickness         float64
	StrokeDashArray         []float64
	StrokeDashOffset        float64
	StrokeDashCap           LineCap
	StrokeStartLineCap      LineCap
	StrokeEndLineCap        LineCap
	StrokeLineJoin          LineJoin
	StrokeMiterLimit        float64
	SnapsToDevicePixels     *bool
	AutomationName          string
	AutomationHelpText      string
}

// DirectGlyphsOptions 设置WriteGlyphsDirect流式直写字形序列的排版、填充、裁切、变换与默认步进省略属性
// Opacity为nil时默认不透明1.0；OmitDefaultAdvanceWidth启用且Tracking为零时省略与字体默认步进等价的AdvanceWidth
type DirectGlyphsOptions struct {
	BidiLevel               int
	IsSideways              bool
	StyleSimulations        StyleSimulation
	Fill                    DirectBrush
	CaretStops              string
	DeviceFontName          string
	Name                    string
	Language                *string
	NavigateURI             *string
	Opacity                 *float64
	RenderTransform         *Matrix
	RenderTransformResource string
	Clip                    *Geometry
	OpacityMask             *Brush
	Tracking                float64
	OmitDefaultAdvanceWidth bool
	RejectMissingGlyphs     bool
}

// directFontRef 缓存同页内已解析的字体URI规范部件路径、相对路径及集合索引
type directFontRef struct {
	targetPart string
	partKey    string
	relFont    string
	index      uint32
	hasIndex   bool
}

// DirectPageBuilder 提供免中间Page/Element堆树的单遍流式FixedPage XML直写构建器
// 支持并发构页、增量记录依赖/锚点/延迟字体GID位图，并直接产出供StreamWriter.AddPreparedPage落盘的*PreparedPage
type DirectPageBuilder struct {
	writer          *StreamWriter
	enc             *directPageEncoder
	buf             *bytes.Buffer
	pageMeta        Page
	encodedPart     string
	scopes          []*directResourceScope
	fontRefs        map[string]directFontRef
	deferredGIDs    []preparedFontFaceGIDs
	deferredIndex   map[fontCacheKey]int
	deferredMeta    map[string]*streamDeferredFontMeta
	deferredChecked map[string]bool
	unresolved      []encodedGlyphUsage
	finished        bool
	closed          bool
	err             error
}

// SolidDirectBrush 构造不透明8位sRGB纯色流式画刷
// 入参: c 8位非预乘RGBA颜色
// 返回: DirectBrush 纯色流式画刷值
func SolidDirectBrush(c color.NRGBA) DirectBrush {
	return DirectBrush{Kind: DirectBrushSolid8, Opacity: 1, Solid: c}
}

// TransparentDirectBrush 构造全透明8位sRGB流式画刷，常用于不可见链接热区
// 返回: DirectBrush 全透明纯色流式画刷值
func TransparentDirectBrush() DirectBrush {
	return DirectBrush{Kind: DirectBrushSolid8, Opacity: 1}
}

// ColorDirectBrush 构造不透明通用色彩模型流式画刷
// 入参: c 任意支持色彩空间的Color模型
// 返回: DirectBrush 通用实色流式画刷值
func ColorDirectBrush(c Color) DirectBrush {
	return DirectBrush{Kind: DirectBrushColor, Opacity: 1, Color: c}
}

// ImageDirectBrush 构造不透明非平铺图像流式画刷
// 入参: imageSource 图像部件URI, viewbox 源图像区域, viewport 目标绘制视口区域
// 返回: DirectBrush 图像流式画刷值
func ImageDirectBrush(imageSource string, viewbox, viewport Rect) DirectBrush {
	return DirectBrush{Kind: DirectBrushImage, Opacity: 1, ImageSource: imageSource, Viewbox: viewbox, Viewport: viewport, TileMode: TileNone}
}

// LinearGradientDirectBrush 构造不透明线性渐变流式画刷
// 入参: start 渐变起点, end 渐变终点, stops 渐变停靠点切片
// 返回: DirectBrush 线性渐变流式画刷值
func LinearGradientDirectBrush(start, end Point, stops []GradientStop) DirectBrush {
	return DirectBrush{Kind: DirectBrushLinearGradient, Opacity: 1, StartPoint: start, EndPoint: end, Stops: stops}
}

// RadialGradientDirectBrush 构造不透明径向渐变流式画刷
// 入参: center 渐变椭圆中心, origin 渐变焦点, rx 水平半径, ry 垂直半径, stops 渐变停靠点切片
// 返回: DirectBrush 径向渐变流式画刷值
func RadialGradientDirectBrush(center, origin Point, rx, ry float64, stops []GradientStop) DirectBrush {
	return DirectBrush{Kind: DirectBrushRadialGradient, Opacity: 1, Center: center, GradientOrigin: origin, RadiusX: rx, RadiusY: ry, Stops: stops}
}

// ModelDirectBrush 将已有*Brush模型包装为流式画刷值，nil时返回空画刷
// 入参: brush 已有画刷模型指针
// 返回: DirectBrush 流式画刷值
func ModelDirectBrush(brush *Brush) DirectBrush {
	if brush == nil {
		return DirectBrush{}
	}
	return DirectBrush{Kind: DirectBrushModel, Opacity: 1, Model: brush}
}

// NewDirectPageBuilder 创建独立流式直写页面构建器，可产出FixedPage XML字节或预备页面
// 入参: format 文档方言，FormatUnknown默认OpenXPS, part 目标页面部件URI，空字符串默认/Documents/1/Pages/1.fpage, width 页面96DPI宽度, height 页面96DPI高度, lang 页面xml:lang语言标签, options 可选页面级元数据, encodeOpts 可选编码选项
// 返回: *DirectPageBuilder 流式直写页面构建器, error 参数、部件名、方言或预算错误
func NewDirectPageBuilder(format Format, part string, width, height float64, lang string, options *DirectPageOptions, encodeOpts *EncodeOptions) (*DirectPageBuilder, error) {
	if part == "" {
		part = "/Documents/1/Pages/1.fpage"
	}
	return newDirectPageBuilder(nil, format, part, width, height, lang, options, encodeOpts)
}

// newDirectPageBuilder 初始化池化直写编码器并立即写出FixedPage起始标签与可选根资源字典
// 入参: writer 可选关联StreamWriter, format 文档方言, part 目标页面部件URI, width/height 页面尺寸, lang 语言标签, options 页面元数据, encodeOpts 编码选项
// 返回: *DirectPageBuilder 构建器实例, error 参数或预算错误
func newDirectPageBuilder(writer *StreamWriter, format Format, part string, width, height float64, lang string, options *DirectPageOptions, encodeOpts *EncodeOptions) (*DirectPageBuilder, error) {
	cfg := EncodeOptions{Format: format, Limits: DefaultLimits()}
	if encodeOpts != nil {
		if encodeOpts.Format != FormatUnknown {
			cfg.Format = encodeOpts.Format
		}
		cfg.Limits = mergeLimits(cfg.Limits, encodeOpts.Limits)
		cfg.Compact = encodeOpts.Compact
	}
	if cfg.Format == FormatUnknown {
		cfg.Format = FormatOpenXPS
	}
	if err := validateLimits(cfg.Limits); err != nil {
		return nil, err
	}
	ns := formatNamespace(cfg.Format)
	if ns == "" {
		return nil, fmt.Errorf("%w: invalid page format", ErrInvalid)
	}
	canonicalPart, err := opcPartName(part)
	if err != nil {
		return nil, err
	}
	if !finite2(width, height) || width < 1 || height < 1 || !fixedLanguageTag(lang) {
		return nil, fmt.Errorf("%w: page dimensions or language", ErrInvalid)
	}
	buf := acquireEncodeBuffer()
	d := acquireDirectPageEncoder()
	d.format = cfg.Format
	d.ns = ns
	d.part = canonicalPart
	d.limits = cfg.Limits
	d.compact = cfg.Compact
	d.ctx = context.Background()
	d.buf = buf
	d.collectMeta = true
	d.remoteCount = 0
	d.inVisualBrush = 0
	d.inResourceDict = 0
	d.dictOnlyNameCount = 0
	d.vbNamedCount = 0
	d.inRemoteDict = false
	d.work = 0
	d.removedBytes = 0
	d.rootNSInsertPos = 0
	d.rootWroteKeyNS = false
	d.pendingRootKeyNSLen = 0
	d.hasResourceKeys = false
	if options != nil && options.Resources != nil && options.Resources.Source == "" && len(options.Resources.Entries) != 0 {
		d.hasResourceKeys = true
		d.rootWroteKeyNS = true
	}
	pb := &DirectPageBuilder{
		writer:      writer,
		enc:         d,
		buf:         buf,
		encodedPart: canonicalPart,
		pageMeta: Page{
			Format:   cfg.Format,
			Part:     canonicalPart,
			Width:    width,
			Height:   height,
			Language: lang,
		},
		scopes: make([]*directResourceScope, 1, 8),
	}
	if options != nil {
		pb.pageMeta.Name = options.Name
		pb.pageMeta.ContentBox = options.ContentBox
		pb.pageMeta.HasContentBox = options.HasContentBox
		pb.pageMeta.BleedBox = options.BleedBox
		pb.pageMeta.HasBleedBox = options.HasBleedBox
		if len(options.LinkTargets) != 0 {
			targets := make([]string, 0, len(options.LinkTargets))
			for _, target := range options.LinkTargets {
				trimmed := strings.Trim(target, " \t\r\n")
				if !fixedNamePattern(trimmed) || !xmlNCName(trimmed) {
					pb.Close()
					return nil, fmt.Errorf("%w: invalid LinkTarget %q", ErrInvalid, target)
				}
				if !slices.Contains(targets, trimmed) {
					targets = append(targets, trimmed)
				}
			}
			pb.pageMeta.LinkTargets = targets
		}
	}
	if err := pb.writePageHeader(options); err != nil {
		pb.Close()
		return nil, err
	}
	return pb, nil
}

// validateCaretStopsByUTF16Units 根据已统计的UTF-16码元总数校验CaretStops十六进制位串合法性
// 入参: text CaretStops属性值, utf16Units 去转义文本的UTF-16码元总数
// 返回: error 词法、长度或尾位填充错误
func validateCaretStopsByUTF16Units(text string, utf16Units int) error {
	if utf16Units == int(^uint(0)>>1) {
		return fmt.Errorf("%w: caret position count exceeds int range", ErrLimit)
	}
	count := utf16Units + 1
	trimmed := strings.Trim(text, " \t\r\n")
	if trimmed == "" {
		return fmt.Errorf("%w: CaretStops cannot be blank", ErrInvalid)
	}
	digits := count / 4
	if count%4 != 0 {
		digits++
	}
	if len(trimmed) > digits {
		return fmt.Errorf("%w: CaretStops exceeds UnicodeString UTF-16 length plus one", ErrInvalid)
	}
	for i := range len(trimmed) {
		n, ok := caretHexDigit(trimmed[i])
		if !ok {
			return fmt.Errorf("%w: CaretStops contains a non-hexadecimal byte at %d", ErrInvalid, i)
		}
		if i == digits-1 && count%4 != 0 && n&byte((1<<uint(4-count%4))-1) != 0 {
			return fmt.Errorf("%w: CaretStops has nonzero trailing padding bits", ErrInvalid)
		}
	}
	return nil
}

// mergeDirectDeferredGIDLists 合并直写阶段与WriteElement阶段采集的两组延迟字体GID位图切片
// 入参: primary 直写阶段采集位图, extra WriteElement阶段采集位图
// 返回: []preparedFontFaceGIDs 合并后的位图列表
func mergeDirectDeferredGIDLists(primary, extra []preparedFontFaceGIDs) []preparedFontFaceGIDs {
	if len(extra) == 0 {
		return primary
	}
	if len(primary) == 0 {
		return extra
	}
	indexByKey := make(map[fontCacheKey]int, len(primary)+len(extra))
	for i := range primary {
		indexByKey[fontCacheKey{part: primary[i].partKey, index: primary[i].faceIndex}] = i
	}
	out := primary
	for _, item := range extra {
		key := fontCacheKey{part: item.partKey, index: item.faceIndex}
		idx, ok := indexByKey[key]
		if !ok {
			indexByKey[key] = len(out)
			out = append(out, item)
			continue
		}
		if item.missingCmap {
			out[idx].missingCmap = true
		}
		if len(out[idx].words) < len(item.words) {
			next := make([]uint64, len(item.words))
			copy(next, out[idx].words)
			out[idx].words = next
		}
		for i, w := range item.words {
			out[idx].words[i] |= w
		}
	}
	return out
}

// NewDirectPageBuilder 创建绑定当前StreamWriter方言、资源上限、压缩策略与延迟字体视图的流式直写页面构建器
// 入参: part 目标固定页面部件URI（须为非空合法OPC部件名，如/Documents/1/Pages/1.fpage）, width 页面96DPI宽度, height 页面96DPI高度, lang 页面xml:lang语言标签, options 可选页面级元数据，nil采用默认值
// 返回: *DirectPageBuilder 流式直写页面构建器, error 参数、部件名、方言或预算错误
func (w *StreamWriter) NewDirectPageBuilder(part string, width, height float64, lang string, options *DirectPageOptions) (*DirectPageBuilder, error) {
	if w == nil || w.archive == nil {
		return nil, fmt.Errorf("%w: nil stream writer", ErrInvalid)
	}
	if part == "" {
		return nil, fmt.Errorf("%w: direct page builder requires explicit page part", ErrInvalid)
	}
	return newDirectPageBuilder(w, w.format, part, width, height, lang, options, &EncodeOptions{
		Format:  w.format,
		Limits:  w.limits,
		Compact: w.compact,
	})
}

// writePageHeader 校验并直写FixedPage起始标签与可选根资源字典
// 入参: options 页面元数据选项
// 返回: error 属性、资源字典或预算错误
func (b *DirectPageBuilder) writePageHeader(options *DirectPageOptions) error {
	d := b.enc
	if err := d.step(1); err != nil {
		return err
	}
	d.buf.WriteString("<FixedPage")
	if err := d.writeAttrRaw("xmlns", d.ns); err != nil {
		return err
	}
	if d.hasResourceKeys {
		if err := d.writeAttrRaw("xmlns:r", d.ns+"/resourcedictionary-key"); err != nil {
			return err
		}
	} else {
		d.rootNSInsertPos = d.buf.Len()
	}
	d.scratch = appendNumber(d.scratch[:0], b.pageMeta.Width)
	if err := d.writeAttrRawBytes("Width", d.scratch); err != nil {
		return err
	}
	d.scratch = appendNumber(d.scratch[:0], b.pageMeta.Height)
	if err := d.writeAttrRawBytes("Height", d.scratch); err != nil {
		return err
	}
	if err := d.writeAttrString("xml:lang", b.pageMeta.Language); err != nil {
		return err
	}
	if b.pageMeta.Name != "" {
		if err := d.writeNameAttr(b.pageMeta.Name, "FixedPage"); err != nil {
			return err
		}
	}
	if b.pageMeta.HasContentBox || b.pageMeta.ContentBox != (Rect{}) && b.pageMeta.ContentBox != (Rect{Width: b.pageMeta.Width, Height: b.pageMeta.Height}) {
		box := b.pageMeta.ContentBox
		if !finite4(box.X, box.Y, box.Width, box.Height) || box.Width < 0 || box.Height < 0 || box.X < 0 || box.Y < 0 || box.X >= b.pageMeta.Width || box.Y >= b.pageMeta.Height || box.Width > b.pageMeta.Width-box.X || box.Height > b.pageMeta.Height-box.Y {
			return fmt.Errorf("%w: invalid page ContentBox", ErrInvalid)
		}
		d.scratch = appendRect(d.scratch[:0], box)
		if err := d.writeAttrRawBytes("ContentBox", d.scratch); err != nil {
			return err
		}
	}
	if b.pageMeta.HasBleedBox || b.pageMeta.BleedBox != (Rect{}) && b.pageMeta.BleedBox != (Rect{Width: b.pageMeta.Width, Height: b.pageMeta.Height}) {
		box := b.pageMeta.BleedBox
		if !finite4(box.X, box.Y, box.Width, box.Height) || box.Width < 0 || box.Height < 0 || box.X > 0 || box.Y > 0 || box.Width < b.pageMeta.Width-box.X || box.Height < b.pageMeta.Height-box.Y {
			return fmt.Errorf("%w: invalid page BleedBox", ErrInvalid)
		}
		d.scratch = appendRect(d.scratch[:0], box)
		if err := d.writeAttrRawBytes("BleedBox", d.scratch); err != nil {
			return err
		}
	}
	d.buf.WriteByte('>')
	if err := d.checkBudget(); err != nil {
		return err
	}
	if options != nil && options.Resources != nil {
		if err := d.step(2); err != nil {
			return err
		}
		d.buf.WriteString("<FixedPage.Resources>")
		if err := d.checkBudget(); err != nil {
			return err
		}
		scope, err := d.writeResourceDictionary(options.Resources, 3, nil)
		if err != nil {
			return err
		}
		d.buf.WriteString("</FixedPage.Resources>")
		if err := d.checkBudget(); err != nil {
			return err
		}
		b.scopes[0] = scope
	}
	return nil
}

// AddLinkTarget 向页面追加去重后的显式LinkTarget锚点名称，供FixedDocument页面索引导出
// 入参: name 页面或页内命名元素的锚点名称
// 返回: error 构建器状态或锚点名格式错误
func (b *DirectPageBuilder) AddLinkTarget(name string) error {
	if err := b.checkWritable(); err != nil {
		return err
	}
	trimmed := strings.Trim(name, " \t\r\n")
	if !fixedNamePattern(trimmed) || !xmlNCName(trimmed) {
		return b.fail(fmt.Errorf("%w: invalid LinkTarget %q", ErrInvalid, name))
	}
	if !slices.Contains(b.pageMeta.LinkTargets, trimmed) {
		b.pageMeta.LinkTargets = append(b.pageMeta.LinkTargets, trimmed)
	}
	return nil
}

// PushCanvas 流式开启新的Canvas容器节点并将其作用域压栈，必须与PopCanvas成对调用
// 入参: opts 画布属性选项，nil采用默认不透明空画布
// 返回: error 属性、深度、预算或构建器状态错误
func (b *DirectPageBuilder) PushCanvas(opts *DirectCanvasOptions) error {
	if err := b.checkWritable(); err != nil {
		return err
	}
	d := b.enc
	depth := b.currentDepth()
	scope := b.currentScope()
	if err := d.step(depth); err != nil {
		return b.fail(err)
	}
	d.buf.WriteString("<Canvas")
	var o DirectCanvasOptions
	if opts != nil {
		o = *opts
	}
	opacity := 1.0
	if o.Opacity != nil {
		opacity = *o.Opacity
	}
	clipElem, clipAllowAbbrev, opacityMaskElem, err := b.writeDirectCommonAttrs("Canvas", opacity, o.Name, o.Language, o.NavigateURI, o.RenderTransform, o.RenderTransformResource, o.Clip, o.OpacityMask, depth, scope)
	if err != nil {
		return b.fail(err)
	}
	if o.EdgeMode != "" && o.EdgeMode != EdgeModeAliased {
		return b.fail(fmt.Errorf("%w: invalid EdgeMode %q", ErrInvalid, o.EdgeMode))
	}
	if o.EdgeMode != "" {
		if err := d.writeAttrRaw("RenderOptions.EdgeMode", string(o.EdgeMode)); err != nil {
			return b.fail(err)
		}
	}
	if o.AutomationName != "" {
		if err := d.writeAttrString("AutomationProperties.Name", o.AutomationName); err != nil {
			return b.fail(err)
		}
	}
	if o.AutomationHelpText != "" {
		if err := d.writeAttrString("AutomationProperties.HelpText", o.AutomationHelpText); err != nil {
			return b.fail(err)
		}
	}
	d.buf.WriteByte('>')
	if err := d.checkBudget(); err != nil {
		return b.fail(err)
	}
	childScope := scope
	if o.Resources != nil {
		if err := d.step(depth + 1); err != nil {
			return b.fail(err)
		}
		d.buf.WriteString("<Canvas.Resources>")
		if err := d.checkBudget(); err != nil {
			return b.fail(err)
		}
		childScope, err = d.writeResourceDictionary(o.Resources, depth+2, scope)
		if err != nil {
			return b.fail(err)
		}
		d.buf.WriteString("</Canvas.Resources>")
		if err := d.checkBudget(); err != nil {
			return b.fail(err)
		}
	}
	if clipElem {
		if err := d.writeGeometryPropElement("Canvas.Clip", o.Clip, depth+1, clipAllowAbbrev, childScope); err != nil {
			return b.fail(err)
		}
	}
	if opacityMaskElem {
		if err := d.writeBrushPropElement("Canvas.OpacityMask", o.OpacityMask, depth+1, childScope); err != nil {
			return b.fail(err)
		}
	}
	b.scopes = append(b.scopes, childScope)
	return nil
}

// PopCanvas 闭合最近一次PushCanvas开启的Canvas容器节点并恢复外层资源作用域
// 返回: error 无匹配Canvas栈帧、预算或构建器状态错误
func (b *DirectPageBuilder) PopCanvas() error {
	if err := b.checkWritable(); err != nil {
		return err
	}
	if len(b.scopes) <= 1 {
		return b.fail(fmt.Errorf("%w: PopCanvas without matching PushCanvas", ErrInvalid))
	}
	b.scopes = b.scopes[:len(b.scopes)-1]
	b.enc.buf.WriteString("</Canvas>")
	if err := b.enc.checkBudget(); err != nil {
		return b.fail(err)
	}
	return nil
}

// WritePathDirect 免中间*Path与*Brush堆对象单遍校验并流式直写Path元素
// 入参: data 路径几何模型（支持GeometryBuilder.View零拷贝只读视图，nil时省略Data）, opts 路径绘制属性，nil采用默认空路径
// 返回: error 几何、画刷、属性、预算或构建器状态错误
func (b *DirectPageBuilder) WritePathDirect(data *Geometry, opts *DirectPathOptions) error {
	if err := b.checkWritable(); err != nil {
		return err
	}
	d := b.enc
	depth := b.currentDepth()
	scope := b.currentScope()
	if err := d.step(depth); err != nil {
		return b.fail(err)
	}
	d.buf.WriteString("<Path")
	var o DirectPathOptions
	if opts != nil {
		o = *opts
	}
	opacity := 1.0
	if o.Opacity != nil {
		opacity = *o.Opacity
	}
	clipElem, clipAllowAbbrev, opacityMaskElem, err := b.writeDirectCommonAttrs("Path", opacity, o.Name, o.Language, o.NavigateURI, o.RenderTransform, o.RenderTransformResource, o.Clip, o.OpacityMask, depth, scope)
	if err != nil {
		return b.fail(err)
	}
	if !finite1(o.StrokeThickness) || o.StrokeThickness < 0 {
		return b.fail(fmt.Errorf("%w: invalid StrokeThickness", ErrInvalid))
	}
	hasStroke := o.Stroke.isPresent()
	if hasStroke && o.StrokeThickness != 1 || !hasStroke && o.StrokeThickness != 0 && o.StrokeThickness != 1 {
		d.scratch = appendNumber(d.scratch[:0], o.StrokeThickness)
		if err := d.writeAttrRawBytes("StrokeThickness", d.scratch); err != nil {
			return b.fail(err)
		}
	}
	if o.StrokeMiterLimit != 0 {
		if !finite1(o.StrokeMiterLimit) || o.StrokeMiterLimit < 1 {
			return b.fail(fmt.Errorf("%w: invalid StrokeMiterLimit", ErrInvalid))
		}
		if o.StrokeMiterLimit != 10 {
			d.scratch = appendNumber(d.scratch[:0], o.StrokeMiterLimit)
			if err := d.writeAttrRawBytes("StrokeMiterLimit", d.scratch); err != nil {
				return b.fail(err)
			}
		}
	}
	if !finite1(o.StrokeDashOffset) {
		return b.fail(fmt.Errorf("%w: invalid StrokeDashOffset", ErrInvalid))
	}
	if o.StrokeDashOffset != 0 {
		d.scratch = appendNumber(d.scratch[:0], o.StrokeDashOffset)
		if err := d.writeAttrRawBytes("StrokeDashOffset", d.scratch); err != nil {
			return b.fail(err)
		}
	}
	if o.StrokeDashCap != "" && !strokeOutlineCapValid(o.StrokeDashCap) {
		return b.fail(fmt.Errorf("%w: invalid StrokeDashCap %q", ErrInvalid, o.StrokeDashCap))
	}
	if o.StrokeStartLineCap != "" && !strokeOutlineCapValid(o.StrokeStartLineCap) {
		return b.fail(fmt.Errorf("%w: invalid StrokeStartLineCap %q", ErrInvalid, o.StrokeStartLineCap))
	}
	if o.StrokeEndLineCap != "" && !strokeOutlineCapValid(o.StrokeEndLineCap) {
		return b.fail(fmt.Errorf("%w: invalid StrokeEndLineCap %q", ErrInvalid, o.StrokeEndLineCap))
	}
	if o.StrokeLineJoin != "" && o.StrokeLineJoin != LineJoinMiter && o.StrokeLineJoin != LineJoinBevel && o.StrokeLineJoin != LineJoinRound {
		return b.fail(fmt.Errorf("%w: invalid StrokeLineJoin %q", ErrInvalid, o.StrokeLineJoin))
	}
	if o.StrokeDashCap != "" && o.StrokeDashCap != LineCapFlat {
		if err := d.writeAttrRaw("StrokeDashCap", string(o.StrokeDashCap)); err != nil {
			return b.fail(err)
		}
	}
	if o.StrokeStartLineCap != "" && o.StrokeStartLineCap != LineCapFlat {
		if err := d.writeAttrRaw("StrokeStartLineCap", string(o.StrokeStartLineCap)); err != nil {
			return b.fail(err)
		}
	}
	if o.StrokeEndLineCap != "" && o.StrokeEndLineCap != LineCapFlat {
		if err := d.writeAttrRaw("StrokeEndLineCap", string(o.StrokeEndLineCap)); err != nil {
			return b.fail(err)
		}
	}
	if o.StrokeLineJoin != "" && o.StrokeLineJoin != LineJoinMiter {
		if err := d.writeAttrRaw("StrokeLineJoin", string(o.StrokeLineJoin)); err != nil {
			return b.fail(err)
		}
	}
	if o.AutomationName != "" {
		if err := d.writeAttrString("AutomationProperties.Name", o.AutomationName); err != nil {
			return b.fail(err)
		}
	}
	if o.AutomationHelpText != "" {
		if err := d.writeAttrString("AutomationProperties.HelpText", o.AutomationHelpText); err != nil {
			return b.fail(err)
		}
	}
	if o.SnapsToDevicePixels != nil {
		val := "false"
		if *o.SnapsToDevicePixels {
			val = "true"
		}
		if err := d.writeAttrRaw("SnapsToDevicePixels", val); err != nil {
			return b.fail(err)
		}
	}
	if len(o.StrokeDashArray) != 0 {
		if len(o.StrokeDashArray) < 2 || len(o.StrokeDashArray)%2 != 0 {
			return b.fail(fmt.Errorf("%w: StrokeDashArray requires a nonempty even number of values", ErrInvalid))
		}
		if len(o.StrokeDashArray) > d.limits.MaxXMLNodes-d.work {
			return b.fail(fmt.Errorf("%w: dash encoding complexity", ErrLimit))
		}
		d.scratch = d.scratch[:0]
		for i, item := range o.StrokeDashArray {
			if err := d.step(depth); err != nil {
				return b.fail(err)
			}
			if !finite1(item) || item < 0 {
				return b.fail(fmt.Errorf("%w: invalid dash length", ErrInvalid))
			}
			if i != 0 {
				d.scratch = append(d.scratch, ' ')
			}
			d.scratch = appendNumber(d.scratch, item)
			if int64(len(d.scratch)) > d.limits.MaxPartBytes-int64(d.buf.Len()) {
				return b.fail(fmt.Errorf("%w: page encoding byte budget", ErrLimit))
			}
		}
		if err := d.writeAttrRawBytes("StrokeDashArray", d.scratch); err != nil {
			return b.fail(err)
		}
	}
	fillElem, err := b.writeDirectBrushAttr("Fill", "Path", &o.Fill, scope)
	if err != nil {
		return b.fail(err)
	}
	strokeElem, err := b.writeDirectBrushAttr("Stroke", "Path", &o.Stroke, scope)
	if err != nil {
		return b.fail(err)
	}
	dataElem, dataAllowAbbrev, err := d.writeGeometryAttr("Data", "Path", data, depth, scope)
	if err != nil {
		return b.fail(err)
	}
	d.buf.WriteByte('>')
	if err := d.checkBudget(); err != nil {
		return b.fail(err)
	}
	if clipElem {
		if err := d.writeGeometryPropElement("Path.Clip", o.Clip, depth+1, clipAllowAbbrev, scope); err != nil {
			return b.fail(err)
		}
	}
	if opacityMaskElem {
		if err := d.writeBrushPropElement("Path.OpacityMask", o.OpacityMask, depth+1, scope); err != nil {
			return b.fail(err)
		}
	}
	if fillElem {
		if err := b.writeDirectBrushPropElement("Path.Fill", &o.Fill, depth+1, scope); err != nil {
			return b.fail(err)
		}
	}
	if strokeElem {
		if err := b.writeDirectBrushPropElement("Path.Stroke", &o.Stroke, depth+1, scope); err != nil {
			return b.fail(err)
		}
	}
	if dataElem {
		if err := d.writeGeometryPropElement("Path.Data", data, depth+1, dataAllowAbbrev, scope); err != nil {
			return b.fail(err)
		}
	}
	d.buf.WriteString("</Path>")
	if err := d.checkBudget(); err != nil {
		return b.fail(err)
	}
	return nil
}

// WritePath 将已有*Path绘制模型流式直写至当前页面位置
// 入参: path 路径模型
// 返回: error 校验、预算或构建器状态错误
func (b *DirectPageBuilder) WritePath(path *Path) error {
	return b.WriteElement(path)
}

// WriteGlyphsDirect 免中间*Glyphs与[]GlyphCluster堆树单遍校验、直写Glyphs元素并同步采集延迟字体GID位图
// 入参: fontURI 字体部件URI（可含#index集合索引）, font 可选已解析字体资源（用于步进省略、越界校验与无索引查表）, emSize 96DPI字号, origin 基线起点, clusters 复合字形簇切片, opts 可选字形属性，nil采用默认值
// 返回: error 参数、字体、簇结构、预算或构建器状态错误
func (b *DirectPageBuilder) WriteGlyphsDirect(fontURI string, font *FontResource, emSize float64, origin Point, clusters []GlyphBuildCluster, opts *DirectGlyphsOptions) error {
	if err := b.checkWritable(); err != nil {
		return err
	}
	if len(clusters) == 0 {
		return b.fail(fmt.Errorf("%w: glyphs builder requires non-empty clusters", ErrInvalid))
	}
	if !finite3(emSize, origin.X, origin.Y) || emSize < 0 {
		return b.fail(fmt.Errorf("%w: invalid glyphs font size or origin", ErrInvalid))
	}
	var o DirectGlyphsOptions
	if opts != nil {
		o = *opts
	}
	if o.BidiLevel < 0 || o.BidiLevel > 61 || o.IsSideways && o.BidiLevel%2 != 0 {
		return b.fail(fmt.Errorf("%w: invalid glyphs BidiLevel or IsSideways", ErrInvalid))
	}
	if !finite1(o.Tracking) {
		return b.fail(fmt.Errorf("%w: invalid glyphs tracking", ErrInvalid))
	}
	switch o.StyleSimulations {
	case "", StyleSimulationNone, StyleSimulationItalic, StyleSimulationBold, StyleSimulationBoldItalic:
	default:
		return b.fail(fmt.Errorf("%w: invalid StyleSimulations %q", ErrInvalid, o.StyleSimulations))
	}
	fontRef, err := b.resolveFontRef(fontURI)
	if err != nil {
		return b.fail(err)
	}
	deviceFontNeedsEscape, err := validateGlyphTextForWrite(o.DeviceFontName, b.enc.format)
	if err != nil {
		return b.fail(fmt.Errorf("DeviceFontName: %w", err))
	}
	hasAnyText := false
	hasEmptyText := false
	firstByte := byte(0)
	isXPS := b.enc.format == FormatXPS
	totalUTF16Units := 0
	for i := range clusters {
		if len(clusters[i].Glyphs) == 0 {
			return b.fail(fmt.Errorf("%w: empty glyph list in cluster", ErrInvalid))
		}
		text := clusters[i].Text
		if text == "" {
			hasEmptyText = true
			continue
		}
		if !hasAnyText {
			hasAnyText = true
			firstByte = text[0]
		}
		needsEscape := firstByte == '{'
		for j := 0; j < len(text); {
			c := text[j]
			if c < utf8.RuneSelf {
				if c < 0x20 && c != '\t' && c != '\n' && c != '\r' {
					return b.fail(fmt.Errorf("UnicodeString: %w: invalid XML text", ErrInvalid))
				}
				if isXPS && (c == '\r' || c == '\n') && (needsEscape || totalUTF16Units > 0) {
					return b.fail(fmt.Errorf("UnicodeString: %w: XPS UnicodeString cannot contain line breaks after its initial character", ErrInvalid))
				}
				totalUTF16Units++
				j++
				continue
			}
			r, size := utf8.DecodeRuneInString(text[j:])
			if r == utf8.RuneError && size == 1 {
				return b.fail(fmt.Errorf("%w: invalid UTF-8 in cluster text", ErrInvalid))
			}
			if r == 0xfffe || r == 0xffff {
				return b.fail(fmt.Errorf("UnicodeString: %w: invalid XML text", ErrInvalid))
			}
			totalUTF16Units++
			if r > 0xffff {
				totalUTF16Units++
			}
			j += size
		}
	}
	if hasAnyText && hasEmptyText {
		return b.fail(fmt.Errorf("%w: mixed empty and non-empty cluster text", ErrInvalid))
	}
	if o.CaretStops != "" {
		if err := validateCaretStopsByUTF16Units(o.CaretStops, totalUTF16Units); err != nil {
			return b.fail(err)
		}
	}
	d := b.enc
	depth := b.currentDepth()
	scope := b.currentScope()
	if err := d.step(depth); err != nil {
		return b.fail(err)
	}
	d.addDep(fontRef.targetPart, requiredFont, fontRef.index, true)
	d.buf.WriteString("<Glyphs")
	opacity := 1.0
	if o.Opacity != nil {
		opacity = *o.Opacity
	}
	clipElem, clipAllowAbbrev, opacityMaskElem, err := b.writeDirectCommonAttrs("Glyphs", opacity, o.Name, o.Language, o.NavigateURI, o.RenderTransform, o.RenderTransformResource, o.Clip, o.OpacityMask, depth, scope)
	if err != nil {
		return b.fail(err)
	}
	if fontRef.hasIndex {
		if !xmlTextValid(fontRef.relFont) {
			return b.fail(fmt.Errorf("%w: invalid XML text in FontUri", ErrInvalid))
		}
		d.scratch = append(d.scratch[:0], fontRef.relFont...)
		d.scratch = append(d.scratch, '#')
		d.scratch = strconv.AppendUint(d.scratch, uint64(fontRef.index), 10)
		d.buf.WriteString(` FontUri="`)
		writeXMLEscapedBytes(d.buf, d.scratch, true)
		d.buf.WriteByte('"')
		if err := d.checkBudget(); err != nil {
			return b.fail(err)
		}
	} else if err := d.writeAttrString("FontUri", fontRef.relFont); err != nil {
		return b.fail(err)
	}
	d.scratch = appendNumber(d.scratch[:0], emSize)
	if err := d.writeAttrRawBytes("FontRenderingEmSize", d.scratch); err != nil {
		return b.fail(err)
	}
	d.scratch = appendNumber(d.scratch[:0], origin.X)
	if err := d.writeAttrRawBytes("OriginX", d.scratch); err != nil {
		return b.fail(err)
	}
	d.scratch = appendNumber(d.scratch[:0], origin.Y)
	if err := d.writeAttrRawBytes("OriginY", d.scratch); err != nil {
		return b.fail(err)
	}
	if o.CaretStops != "" {
		if err := d.writeAttrString("CaretStops", o.CaretStops); err != nil {
			return b.fail(err)
		}
	}
	if o.BidiLevel != 0 {
		d.scratch = strconv.AppendInt(d.scratch[:0], int64(o.BidiLevel), 10)
		if err := d.writeAttrRawBytes("BidiLevel", d.scratch); err != nil {
			return b.fail(err)
		}
	}
	if o.IsSideways {
		if err := d.writeAttrRaw("IsSideways", "true"); err != nil {
			return b.fail(err)
		}
	}
	if o.StyleSimulations != "" && o.StyleSimulations != StyleSimulationNone {
		if err := d.writeAttrRaw("StyleSimulations", string(o.StyleSimulations)); err != nil {
			return b.fail(err)
		}
	}
	if hasAnyText {
		d.buf.WriteString(` UnicodeString="`)
		if firstByte == '{' {
			d.buf.WriteString("{}")
		}
		for i := range clusters {
			if clusters[i].Text != "" {
				writeXMLEscapedString(d.buf, clusters[i].Text, true)
			}
		}
		d.buf.WriteByte('"')
		if err := d.checkBudget(); err != nil {
			return b.fail(err)
		}
	}
	if o.DeviceFontName != "" {
		if err := d.writeAttrGlyphString("DeviceFontName", o.DeviceFontName, deviceFontNeedsEscape); err != nil {
			return b.fail(err)
		}
	}
	boldExtra := 0.0
	if o.StyleSimulations == StyleSimulationBold || o.StyleSimulations == StyleSimulationBoldItalic {
		boldExtra = 2
	}
	omitDefaultAdv := o.OmitDefaultAdvanceWidth && o.Tracking == 0 && font != nil
	var gidTarget *preparedFontFaceGIDs
	var deferredCmap *fontCmap
	var deferredNumGlyphs uint16
	var deferredKnown bool
	var unresolvedGlyphs []rune
	if b.writer != nil {
		gidTarget, deferredCmap, deferredNumGlyphs, deferredKnown = b.acquireDeferredGIDTarget(fontRef)
	}
	maxLen := d.limits.MaxPartBytes - int64(d.buf.Len())
	d.scratch = d.scratch[:0]
	entries := 0
	hasNonSemicolon := false
	for i := range clusters {
		cluster := &clusters[i]
		codeUnits := 1
		scalarCount := 0
		var singleRune rune
		if hasAnyText {
			codeUnits = 0
			text := cluster.Text
			for j := 0; j < len(text); {
				if text[j] < utf8.RuneSelf {
					if scalarCount == 0 {
						singleRune = rune(text[j])
					}
					scalarCount++
					codeUnits++
					j++
					continue
				}
				r, size := utf8.DecodeRuneInString(text[j:])
				if scalarCount == 0 {
					singleRune = r
				}
				scalarCount++
				codeUnits++
				if r > 0xffff {
					codeUnits++
				}
				j += size
			}
		}
		hasGlyphCount := hasAnyText && len(cluster.Glyphs) > 1
		hasMapping := hasAnyText && (hasGlyphCount || codeUnits > 1)
		for idx, item := range cluster.Glyphs {
			if err := d.step(depth); err != nil {
				return b.fail(err)
			}
			hasIndex := !item.OmitGlyphID
			var resolvedGID uint16
			hasResolvedGID := false
			if !hasIndex {
				if !hasAnyText || len(cluster.Glyphs) != 1 || scalarCount != 1 {
					return b.fail(fmt.Errorf("%w: omitted glyph ID requires single Unicode scalar cluster", ErrInvalid))
				}
				if font != nil {
					gid, ok := font.RuneGlyph(singleRune)
					if !ok && o.RejectMissingGlyphs {
						return b.fail(fmt.Errorf("%w: missing glyph for rune %U", ErrInvalid, singleRune))
					}
					if int(gid) >= font.GlyphCount || deferredNumGlyphs > 0 && gid >= deferredNumGlyphs {
						return b.fail(fmt.Errorf("%w: glyph index %d exceeds font glyph count", ErrInvalid, gid))
					}
					resolvedGID, hasResolvedGID = gid, true
				} else if deferredCmap != nil {
					gid, gErr := deferredCmap.unicodeGlyph(singleRune)
					ok := gErr == nil && gid != 0 && (deferredNumGlyphs == 0 || gid < deferredNumGlyphs)
					if !ok && o.RejectMissingGlyphs {
						return b.fail(fmt.Errorf("%w: missing glyph for rune %U", ErrInvalid, singleRune))
					}
					if gErr == nil && (deferredNumGlyphs == 0 || gid < deferredNumGlyphs) {
						resolvedGID, hasResolvedGID = gid, true
					}
				}
			} else {
				if o.RejectMissingGlyphs && item.GlyphID == 0 {
					return b.fail(fmt.Errorf("%w: missing glyph index 0 rejected", ErrInvalid))
				}
				if font != nil && int(item.GlyphID) >= font.GlyphCount {
					return b.fail(fmt.Errorf("%w: glyph index %d exceeds font glyph count", ErrInvalid, item.GlyphID))
				}
				if deferredNumGlyphs > 0 && item.GlyphID >= deferredNumGlyphs {
					return b.fail(fmt.Errorf("%w: glyph index %d exceeds font glyph count", ErrInvalid, item.GlyphID))
				}
				resolvedGID, hasResolvedGID = item.GlyphID, true
			}
			if gidTarget != nil {
				if hasResolvedGID {
					if deferredNumGlyphs > 0 {
						if resolvedGID < deferredNumGlyphs {
							setGIDBit(&gidTarget.words, resolvedGID)
						}
					} else if !deferredKnown {
						setGIDBit(&gidTarget.words, resolvedGID)
					}
				} else if deferredCmap == nil {
					if deferredKnown {
						gidTarget.missingCmap = true
					} else {
						unresolvedGlyphs = append(unresolvedGlyphs, singleRune)
					}
				}
			}
			hasAdv := item.HasAdvanceWidth || item.AdvanceWidth != 0
			advVal := item.AdvanceWidth
			if hasAdv && (!finite1(advVal) || advVal < 0) {
				return b.fail(fmt.Errorf("%w: invalid cluster glyph advance", ErrInvalid))
			}
			if hasAdv && omitDefaultAdv && hasResolvedGID {
				var defaultAdvEm float64
				if o.IsSideways {
					defaultAdvEm, err = font.GlyphVerticalAdvance(resolvedGID)
				} else {
					defaultAdvEm, err = font.GlyphAdvance(resolvedGID)
				}
				if err == nil && math.Abs(advVal-(defaultAdvEm*100+boldExtra)) <= 1e-9 {
					hasAdv = false
					advVal = 0
				}
			}
			hasU := item.HasUOffset || item.UOffset != 0
			if hasU && !finite1(item.UOffset) {
				return b.fail(fmt.Errorf("%w: invalid cluster glyph UOffset", ErrInvalid))
			}
			hasV := item.HasVOffset || item.VOffset != 0
			if hasV && !finite1(item.VOffset) {
				return b.fail(fmt.Errorf("%w: invalid cluster glyph VOffset", ErrInvalid))
			}
			if entries != 0 {
				d.scratch = append(d.scratch, ';')
			}
			entries++
			if idx == 0 && hasMapping {
				hasNonSemicolon = true
				d.scratch = append(d.scratch, '(')
				d.scratch = strconv.AppendInt(d.scratch, int64(codeUnits), 10)
				if hasGlyphCount {
					d.scratch = append(d.scratch, ':')
					d.scratch = strconv.AppendInt(d.scratch, int64(len(cluster.Glyphs)), 10)
				}
				d.scratch = append(d.scratch, ')')
			}
			if hasIndex {
				hasNonSemicolon = true
				d.scratch = strconv.AppendUint(d.scratch, uint64(item.GlyphID), 10)
			}
			last := -1
			if hasV {
				last = 2
			} else if hasU {
				last = 1
			} else if hasAdv {
				last = 0
			}
			if last >= 0 {
				hasNonSemicolon = true
				d.scratch = append(d.scratch, ',')
				if hasAdv {
					d.scratch = appendNumber(d.scratch, advVal)
				}
			}
			if last >= 1 {
				d.scratch = append(d.scratch, ',')
				if hasU {
					d.scratch = appendNumber(d.scratch, item.UOffset)
				}
			}
			if last >= 2 {
				d.scratch = append(d.scratch, ',')
				if hasV {
					d.scratch = appendNumber(d.scratch, item.VOffset)
				}
			}
			if int64(len(d.scratch)) > maxLen {
				return b.fail(fmt.Errorf("%w: glyph encoding bytes", ErrLimit))
			}
		}
	}
	if len(unresolvedGlyphs) != 0 {
		b.unresolved = append(b.unresolved, encodedGlyphUsage{
			fontPart:  fontRef.targetPart,
			faceIndex: fontRef.index,
			text:      string(unresolvedGlyphs),
		})
	}
	if !hasNonSemicolon {
		if !hasAnyText {
			return b.fail(fmt.Errorf("%w: glyphs requires UnicodeString or non-empty Indices", ErrInvalid))
		}
	} else {
		if err := d.writeAttrRawBytes("Indices", d.scratch); err != nil {
			return b.fail(err)
		}
	}
	fillElem, err := b.writeDirectBrushAttr("Fill", "Glyphs", &o.Fill, scope)
	if err != nil {
		return b.fail(err)
	}
	d.buf.WriteByte('>')
	if err := d.checkBudget(); err != nil {
		return b.fail(err)
	}
	if clipElem {
		if err := d.writeGeometryPropElement("Glyphs.Clip", o.Clip, depth+1, clipAllowAbbrev, scope); err != nil {
			return b.fail(err)
		}
	}
	if opacityMaskElem {
		if err := d.writeBrushPropElement("Glyphs.OpacityMask", o.OpacityMask, depth+1, scope); err != nil {
			return b.fail(err)
		}
	}
	if fillElem {
		if err := b.writeDirectBrushPropElement("Glyphs.Fill", &o.Fill, depth+1, scope); err != nil {
			return b.fail(err)
		}
	}
	d.buf.WriteString("</Glyphs>")
	if err := d.checkBudget(); err != nil {
		return b.fail(err)
	}
	return nil
}

// WriteGlyphs 将已有*Glyphs绘制模型流式直写至当前页面位置
// 入参: glyphs 字形模型
// 返回: error 校验、预算或构建器状态错误
func (b *DirectPageBuilder) WriteGlyphs(glyphs *Glyphs) error {
	return b.WriteElement(glyphs)
}

// WriteElement 将已有Element模型（*Canvas、*Path或*Glyphs）流式直写至当前页面位置
// 入参: elem 绘制元素模型
// 返回: error 校验、预算或构建器状态错误
func (b *DirectPageBuilder) WriteElement(elem Element) error {
	if err := b.checkWritable(); err != nil {
		return err
	}
	if err := b.enc.writeElement(elem, b.currentDepth(), b.currentScope(), ""); err != nil {
		return b.fail(err)
	}
	return nil
}

// FinishPreparedPage 闭合FixedPage、按需无锁预压缩并释放原始XML缓冲，产出可直接传给StreamWriter.AddPreparedPage的*PreparedPage
// 入参: ctx 取消Context，nil采用Background
// 返回: *PreparedPage 预备页面结果, error 未闭合Canvas、预算、取消或构建错误
func (b *DirectPageBuilder) FinishPreparedPage(ctx context.Context) (*PreparedPage, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		b.Close()
		return nil, err
	}
	if err := b.finishFixedPage(); err != nil {
		b.Close()
		return nil, err
	}
	d := b.enc
	rawLen := d.buf.Len()
	if int64(rawLen) > d.limits.MaxPartBytes {
		b.Close()
		return nil, fmt.Errorf("%w: stream part exceeds MaxPartBytes", ErrLimit)
	}
	var data []byte
	var rawBufHolder *bytes.Buffer
	var precompressed []byte
	var precompHolder *compressionBuffer
	var precompCRC uint32
	var precompMethod uint16
	hasPrecomp := false
	if b.writer != nil && b.writer.interleaveBytes == 0 && (b.writer.compression == CompressionDeflate || b.writer.compression == CompressionOptimize) {
		var preErr error
		precompHolder, precompressed, precompCRC, precompMethod, hasPrecomp, preErr = precompressPagePayload(ctx, d.buf.Bytes(), b.writer.compression)
		if preErr != nil {
			b.Close()
			return nil, preErr
		}
		if hasPrecomp && precompMethod == zip.Store {
			data = d.buf.Bytes()
			rawBufHolder = b.buf
			precompressed = data
			b.buf = nil
		} else if !hasPrecomp {
			data = d.buf.Bytes()
			rawBufHolder = b.buf
			b.buf = nil
		}
	} else {
		data = d.buf.Bytes()
		rawBufHolder = b.buf
		b.buf = nil
	}
	pageTargetNames := slices.Clone(d.pageTargetNames)
	pageNavs := slices.Clone(d.pageNavs)
	deps := slices.Clone(d.deps)
	var extraGIDs []preparedFontFaceGIDs
	var extraUnresolved []encodedGlyphUsage
	if b.writer != nil && len(d.glyphUsages) != 0 {
		extraGIDs, extraUnresolved = b.writer.collectPreparedDeferredGIDs(d.glyphUsages)
	}
	deferredGIDs := mergeDirectDeferredGIDLists(b.deferredGIDs, extraGIDs)
	unresolved := b.unresolved
	if len(extraUnresolved) != 0 {
		unresolved = append(unresolved, extraUnresolved...)
	}
	pageMeta := b.pageMeta
	encodedPart := b.encodedPart
	b.Close()
	return &PreparedPage{
		page:             pageMeta,
		encodedPart:      encodedPart,
		data:             data,
		rawBufHolder:     rawBufHolder,
		rawLen:           rawLen,
		precompressed:    precompressed,
		precompHolder:    precompHolder,
		precompCRC:       precompCRC,
		precompMethod:    precompMethod,
		hasPrecomp:       hasPrecomp,
		pageTargetNames:  pageTargetNames,
		pageNavs:         pageNavs,
		deps:             deps,
		deferredGIDs:     deferredGIDs,
		unresolvedUsages: unresolved,
		directBuilt:      true,
		ready:            true,
	}, nil
}

// FinishBytes 闭合FixedPage并返回独立UTF-8 FixedPage XML字节切片，随后归还内部池化缓冲区
// 入参: ctx 取消Context，nil采用Background
// 返回: []byte 合规FixedPage XML字节, error 未闭合Canvas、预算、取消或构建错误
func (b *DirectPageBuilder) FinishBytes(ctx context.Context) ([]byte, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		b.Close()
		return nil, err
	}
	if err := b.finishFixedPage(); err != nil {
		b.Close()
		return nil, err
	}
	out := bytes.Clone(b.buf.Bytes())
	b.Close()
	return out, nil
}

// Close 幂等归还构建器借用的池化编码器与字节缓冲区，建议搭配defer确保异常退出无泄漏
func (b *DirectPageBuilder) Close() {
	if b == nil || b.closed {
		return
	}
	b.closed = true
	if b.enc != nil {
		releaseDirectPageEncoder(b.enc)
		b.enc = nil
	}
	if b.buf != nil {
		releaseEncodeBuffer(b.buf)
		b.buf = nil
	}
}

// checkWritable 校验构建器是否处于可写状态
// 返回: error 空指针、已关闭、已完成或先前记录的粘性错误
func (b *DirectPageBuilder) checkWritable() error {
	if b == nil {
		return fmt.Errorf("%w: nil direct page builder", ErrInvalid)
	}
	if b.err != nil {
		return b.err
	}
	if b.closed || b.finished || b.enc == nil {
		return fmt.Errorf("%w: direct page builder is finished or closed", ErrInvalid)
	}
	return nil
}

// fail 记录并返回构建器的粘性错误，防止后续写入产出残缺XML
// 入参: err 触发的错误
// 返回: error 原错误
func (b *DirectPageBuilder) fail(err error) error {
	if b.err == nil && err != nil {
		b.err = err
	}
	return err
}

// currentDepth 返回当前待写入元素的XML嵌套深度（FixedPage子元素深度为2）
// 返回: int XML嵌套深度
func (b *DirectPageBuilder) currentDepth() int {
	return len(b.scopes) + 1
}

// currentScope 返回当前有效的资源字典作用域
// 返回: *directResourceScope 当前作用域，无字典时为nil
func (b *DirectPageBuilder) currentScope() *directResourceScope {
	return b.scopes[len(b.scopes)-1]
}

// finishFixedPage 校验Canvas栈已完全闭合后写出FixedPage结束标签并检查预算
// 返回: error 栈未闭合、状态或预算错误
func (b *DirectPageBuilder) finishFixedPage() error {
	if err := b.checkWritable(); err != nil {
		return err
	}
	if len(b.scopes) != 1 {
		return b.fail(fmt.Errorf("%w: unclosed Canvas in direct page builder", ErrInvalid))
	}
	b.enc.buf.WriteString("</FixedPage>")
	if err := b.enc.finalizeDirectXML(); err != nil {
		return b.fail(err)
	}
	b.finished = true
	return nil
}

// writeDirectCommonAttrs 免ElementProperties包装直写元素公共属性，并返回需作为属性元素写出的Clip与OpacityMask标志
// 入参: elemName 元素名, opacity 不透明度, name 元素名锚点, language 语言指针, navURI 超链接指针, transform 局部变换, transformRes 变换资源键, clip 裁切几何, opacityMask 蒙版画刷, depth 元素深度, scope 资源作用域
// 返回: bool Clip属性元素标志, bool Clip缩写标志, bool OpacityMask属性元素标志, error 校验或预算错误
func (b *DirectPageBuilder) writeDirectCommonAttrs(elemName string, opacity float64, name string, language, navURI *string, transform *Matrix, transformRes string, clip *Geometry, opacityMask *Brush, depth int, scope *directResourceScope) (bool, bool, bool, error) {
	d := b.enc
	if !finite1(opacity) || opacity < 0 || opacity > 1 {
		return false, false, false, fmt.Errorf("%w: element opacity", ErrInvalid)
	}
	if opacity != 1 {
		d.scratch = appendNumber(d.scratch[:0], opacity)
		if err := d.writeAttrRawBytes("Opacity", d.scratch); err != nil {
			return false, false, false, err
		}
	}
	if name != "" {
		if err := d.writeNameAttr(name, elemName); err != nil {
			return false, false, false, err
		}
	}
	if language != nil {
		if *language != "" && !fixedLanguageTag(*language) {
			return false, false, false, fmt.Errorf("%w: invalid xml:lang on %s", ErrInvalid, elemName)
		}
		if err := d.writeAttrString("xml:lang", *language); err != nil {
			return false, false, false, err
		}
	}
	if navURI != nil {
		rawNav := *navURI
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
		d.pageNavs = append(d.pageNavs, rawNav)
	}
	if transform != nil && transformRes != "" {
		return false, false, false, fmt.Errorf("%w: conflicting element transform and transform resource", ErrInvalid)
	}
	if transformRes != "" {
		if err := d.checkStaticResource(scope, transformRes, "Transform", elemName, "RenderTransform"); err != nil {
			return false, false, false, err
		}
		if err := d.writeStaticResourceAttr("RenderTransform", transformRes); err != nil {
			return false, false, false, err
		}
	} else if transform != nil {
		if !geometryFillMatrixFinite(*transform) {
			return false, false, false, fmt.Errorf("%w: element matrix", ErrInvalid)
		}
		d.scratch = appendMatrix(d.scratch[:0], *transform)
		if err := d.writeAttrRawBytes("RenderTransform", d.scratch); err != nil {
			return false, false, false, err
		}
	}
	clipElem, clipAllowAbbrev, err := d.writeGeometryAttr("Clip", elemName, clip, depth, scope)
	if err != nil {
		return false, false, false, err
	}
	opacityMaskElem, err := d.writeBrushAttr("OpacityMask", elemName, opacityMask, scope)
	if err != nil {
		return false, false, false, err
	}
	return clipElem, clipAllowAbbrev, opacityMaskElem, nil
}

// writeDirectBrushAttr 按零分配快路径写出纯色简写属性或指示改用属性元素
// 入参: attrName 属性名, elemName 所属元素名, brush 流式画刷值指针, scope 资源作用域
// 返回: bool 是否需作为属性元素写出, error 校验或预算错误
func (b *DirectPageBuilder) writeDirectBrushAttr(attrName, elemName string, brush *DirectBrush, scope *directResourceScope) (bool, error) {
	d := b.enc
	switch brush.Kind {
	case DirectBrushNone:
		return false, nil
	case DirectBrushSolid8:
		if !finite1(brush.Opacity) || brush.Opacity < 0 || brush.Opacity > 1 {
			return false, fmt.Errorf("%w: brush model", ErrInvalid)
		}
		if brush.Transform != nil {
			return false, fmt.Errorf("%w: brush matrix", ErrInvalid)
		}
		if brush.Opacity == 1 {
			d.buf.WriteByte(' ')
			d.buf.WriteString(attrName)
			d.buf.WriteString(`="#`)
			if brush.Solid.A != 0xff {
				d.buf.WriteByte(hexUpperDigits[brush.Solid.A>>4])
				d.buf.WriteByte(hexUpperDigits[brush.Solid.A&15])
			}
			d.buf.WriteByte(hexUpperDigits[brush.Solid.R>>4])
			d.buf.WriteByte(hexUpperDigits[brush.Solid.R&15])
			d.buf.WriteByte(hexUpperDigits[brush.Solid.G>>4])
			d.buf.WriteByte(hexUpperDigits[brush.Solid.G&15])
			d.buf.WriteByte(hexUpperDigits[brush.Solid.B>>4])
			d.buf.WriteByte(hexUpperDigits[brush.Solid.B&15])
			d.buf.WriteByte('"')
			return false, d.checkBudget()
		}
		return true, nil
	case DirectBrushColor:
		if !finite1(brush.Opacity) || brush.Opacity < 0 || brush.Opacity > 1 {
			return false, fmt.Errorf("%w: brush model", ErrInvalid)
		}
		if brush.Transform != nil {
			return false, fmt.Errorf("%w: brush matrix", ErrInvalid)
		}
		if brush.Opacity == 1 && (brush.Color.Space == ColorSRGB || brush.Color.Space == ColorScRGB || brush.Color.Space == ColorContext && d.compact) {
			var err error
			d.scratch, err = d.appendColor(d.scratch[:0], brush.Color, "")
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
		return true, nil
	case DirectBrushModel:
		return d.writeBrushAttr(attrName, elemName, brush.Model, scope)
	case DirectBrushImage, DirectBrushLinearGradient, DirectBrushRadialGradient:
		return true, nil
	default:
		return false, fmt.Errorf("%w: brush model", ErrInvalid)
	}
}

// writeDirectBrushPropElement 直写包装流式画刷的属性元素，避免常规画刷堆分配
// 入参: propTag 属性元素名, brush 流式画刷值指针, propDepth 属性元素深度, scope 资源作用域
// 返回: error 画刷、依赖或预算错误
func (b *DirectPageBuilder) writeDirectBrushPropElement(propTag string, brush *DirectBrush, propDepth int, scope *directResourceScope) error {
	d := b.enc
	switch brush.Kind {
	case DirectBrushSolid8:
		if err := d.step(propDepth); err != nil {
			return err
		}
		d.buf.WriteByte('<')
		d.buf.WriteString(propTag)
		d.buf.WriteByte('>')
		if err := d.checkBudget(); err != nil {
			return err
		}
		if err := d.step(propDepth + 1); err != nil {
			return err
		}
		d.buf.WriteString("<SolidColorBrush")
		if brush.Opacity != 1 {
			d.scratch = appendNumber(d.scratch[:0], brush.Opacity)
			if err := d.writeAttrRawBytes("Opacity", d.scratch); err != nil {
				return err
			}
		}
		d.buf.WriteString(` Color="#`)
		if brush.Solid.A != 0xff {
			d.buf.WriteByte(hexUpperDigits[brush.Solid.A>>4])
			d.buf.WriteByte(hexUpperDigits[brush.Solid.A&15])
		}
		d.buf.WriteByte(hexUpperDigits[brush.Solid.R>>4])
		d.buf.WriteByte(hexUpperDigits[brush.Solid.R&15])
		d.buf.WriteByte(hexUpperDigits[brush.Solid.G>>4])
		d.buf.WriteByte(hexUpperDigits[brush.Solid.G&15])
		d.buf.WriteByte(hexUpperDigits[brush.Solid.B>>4])
		d.buf.WriteByte(hexUpperDigits[brush.Solid.B&15])
		d.buf.WriteString(`"></SolidColorBrush></`)
		d.buf.WriteString(propTag)
		d.buf.WriteByte('>')
		return d.checkBudget()
	case DirectBrushColor:
		model := Brush{Kind: BrushSolidColor, Opacity: brush.Opacity, Transform: brush.Transform, Color: brush.Color}
		return d.writeBrushPropElement(propTag, &model, propDepth, scope)
	case DirectBrushImage:
		model := Brush{Kind: BrushImage, Opacity: brush.Opacity, Transform: brush.Transform, ImageSource: brush.ImageSource, ImageProfileURI: brush.ImageProfileURI, Viewbox: brush.Viewbox, Viewport: brush.Viewport, TileMode: brush.TileMode}
		return d.writeBrushPropElement(propTag, &model, propDepth, scope)
	case DirectBrushLinearGradient:
		model := Brush{Kind: BrushLinearGradient, Opacity: brush.Opacity, Transform: brush.Transform, StartPoint: brush.StartPoint, EndPoint: brush.EndPoint, SpreadMethod: brush.SpreadMethod, ColorInterpolationMode: brush.ColorSpace, Stops: brush.Stops}
		return d.writeBrushPropElement(propTag, &model, propDepth, scope)
	case DirectBrushRadialGradient:
		model := Brush{Kind: BrushRadialGradient, Opacity: brush.Opacity, Transform: brush.Transform, Center: brush.Center, GradientOrigin: brush.GradientOrigin, RadiusX: brush.RadiusX, RadiusY: brush.RadiusY, SpreadMethod: brush.SpreadMethod, ColorInterpolationMode: brush.ColorSpace, Stops: brush.Stops}
		return d.writeBrushPropElement(propTag, &model, propDepth, scope)
	case DirectBrushModel:
		return d.writeBrushPropElement(propTag, brush.Model, propDepth, scope)
	default:
		return fmt.Errorf("%w: brush model", ErrInvalid)
	}
}

// resolveFontRef 解析并按同页缓存字体URI的规范部件路径、相对路径及集合索引
// 入参: fontURI 原始字体URI
// 返回: directFontRef 已缓存的解析结果, error URI解析错误
func (b *DirectPageBuilder) resolveFontRef(fontURI string) (directFontRef, error) {
	if cached, ok := b.fontRefs[fontURI]; ok {
		return cached, nil
	}
	uri, idx, hasIdx, err := ParseFontURI(fontURI)
	if err != nil {
		return directFontRef{}, err
	}
	targetPart, relFont, err := b.enc.referenceResolved("", uri)
	if err != nil {
		return directFontRef{}, err
	}
	ref := directFontRef{
		targetPart: targetPart,
		partKey:    strings.ToLower(targetPart),
		relFont:    relFont,
		index:      idx,
		hasIndex:   hasIdx,
	}
	if b.fontRefs == nil {
		b.fontRefs = make(map[string]directFontRef, 4)
	}
	b.fontRefs[fontURI] = ref
	return ref, nil
}

// isPresent 判断流式画刷值是否表示有效画刷
// 返回: bool 非空画刷返回true
func (b DirectBrush) isPresent() bool {
	return b.Kind != DirectBrushNone && (b.Kind != DirectBrushModel || b.Model != nil)
}

// acquireDeferredGIDTarget 为关联StreamWriter的字体面分配或复用页内紧凑GID位图槽位及可选延迟字体元数据
// 入参: fontRef 已解析字体引用
// 返回: *preparedFontFaceGIDs 页内紧凑位图槽位指针, *fontCmap 可选延迟字体cmap, uint16 可选延迟字体字形总数, bool 是否已匹配到已登记延迟字体元数据
func (b *DirectPageBuilder) acquireDeferredGIDTarget(fontRef directFontRef) (*preparedFontFaceGIDs, *fontCmap, uint16, bool) {
	meta, checked := b.deferredMeta[fontRef.partKey]
	if !checked && !b.deferredChecked[fontRef.partKey] {
		b.writer.deferredMetaMu.RLock()
		meta = b.writer.deferredMeta[fontRef.partKey]
		b.writer.deferredMetaMu.RUnlock()
		if b.deferredChecked == nil {
			b.deferredChecked = make(map[string]bool, 4)
		}
		b.deferredChecked[fontRef.partKey] = true
		if meta != nil {
			if b.deferredMeta == nil {
				b.deferredMeta = make(map[string]*streamDeferredFontMeta, 4)
			}
			b.deferredMeta[fontRef.partKey] = meta
		}
	}
	var cmap *fontCmap
	var numGlyphs uint16
	known := meta != nil
	if meta != nil {
		if m := meta.faceMetrics[fontRef.index]; m != nil {
			numGlyphs = m.numGlyphs
		}
		cmap = meta.faceCmaps[fontRef.index]
	}
	faceKey := fontCacheKey{part: fontRef.partKey, index: fontRef.index}
	idx, ok := b.deferredIndex[faceKey]
	if !ok {
		if b.deferredIndex == nil {
			b.deferredIndex = make(map[fontCacheKey]int, 4)
		}
		idx = len(b.deferredGIDs)
		b.deferredIndex[faceKey] = idx
		entry := preparedFontFaceGIDs{partKey: fontRef.partKey, faceIndex: fontRef.index}
		setGIDBit(&entry.words, 0)
		b.deferredGIDs = append(b.deferredGIDs, entry)
	}
	return &b.deferredGIDs[idx], cmap, numGlyphs, known
}

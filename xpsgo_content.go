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
	"encoding/xml"
	"fmt"
	"math"
	"math/big"
	"slices"
	"sort"
	"strconv"
	"strings"
	"unicode/utf8"
)

// ReadingPage 等常量表示文档内容的阅读组织顺序
const (
	// ReadingPage 表示按固定页面顺序组织文档内容
	ReadingPage ReadingOrder = iota
	// ReadingStory 表示按文档故事结构顺序组织文档内容
	ReadingStory
)

// LineCapFlat 等常量表示路径描边端点及虚线帽样式枚举
const (
	// LineCapFlat 表示平头线帽样式
	LineCapFlat LineCap = "Flat"
	// LineCapRound 表示圆头线帽样式
	LineCapRound LineCap = "Round"
	// LineCapSquare 表示方头线帽样式
	LineCapSquare LineCap = "Square"
	// LineCapTriangle 表示三角线帽样式
	LineCapTriangle LineCap = "Triangle"
)

// LineJoinMiter 等常量表示路径描边折角连接样式枚举
const (
	// LineJoinMiter 表示尖角线段连接样式
	LineJoinMiter LineJoin = "Miter"
	// LineJoinBevel 表示斜切线段连接样式
	LineJoinBevel LineJoin = "Bevel"
	// LineJoinRound 表示圆角线段连接样式
	LineJoinRound LineJoin = "Round"
)

// EdgeModeAliased 等常量表示画布渲染边缘对齐模式枚举
const (
	// EdgeModeAliased 表示禁用抗锯齿的像素对齐边缘模式
	EdgeModeAliased EdgeMode = "Aliased"
)

// StyleSimulationNone 等常量表示字形合成样式模拟选项枚举
const (
	// StyleSimulationNone 表示不启用字体样式模拟
	StyleSimulationNone StyleSimulation = "None"
	// StyleSimulationBold 表示启用粗体样式模拟
	StyleSimulationBold StyleSimulation = "BoldSimulation"
	// StyleSimulationItalic 表示启用斜体样式模拟
	StyleSimulationItalic StyleSimulation = "ItalicSimulation"
	// StyleSimulationBoldItalic 表示同时启用粗体与斜体样式模拟
	StyleSimulationBoldItalic StyleSimulation = "BoldItalicSimulation"
)

// GeometryEvenOdd 等常量表示路径几何填充规则枚举
const (
	// GeometryEvenOdd 表示奇偶填充规则
	GeometryEvenOdd GeometryFillRule = iota
	// GeometryNonZero 表示非零环绕填充规则
	GeometryNonZero
)

// GeometryLine 等常量表示路径轮廓几何线段类别枚举
const (
	// GeometryLine 表示直线段
	GeometryLine GeometrySegmentKind = iota
	// GeometryCubic 表示三次贝塞尔曲线段
	GeometryCubic
	// GeometryQuadratic 表示二次贝塞尔曲线段
	GeometryQuadratic
	// GeometryArc 表示椭圆圆弧段
	GeometryArc
)

// geomAttrFigures 等位掩码定义PathGeometry、PathFigure及几何段零Map属性解析标记
const (
	geomAttrFigures uint32 = 1 << iota
	geomAttrFillRule
	geomAttrTransform
	geomAttrKey
	geomAttrDefaultXMLNS
)

// figAttrStartPoint 等位掩码定义PathFigure属性存在标记
const (
	figAttrStartPoint uint32 = 1 << iota
	figAttrIsClosed
	figAttrIsFilled
	figAttrDefaultXMLNS
)

// segAttrPoints 等位掩码定义多段几何与圆弧段属性存在标记
const (
	segAttrPoints uint32 = 1 << iota
	segAttrIsStroked
	segAttrPoint
	segAttrSize
	segAttrRotationAngle
	segAttrIsLargeArc
	segAttrSweepDirection
	segAttrDefaultXMLNS
)

// ReadingOrder 选择按页面或按故事组织内容，不从版面位置覆盖作者指定的顺序
type ReadingOrder uint8

// LineCap 表示路径描边端点及虚线帽样式
type LineCap string

// LineJoin 表示路径描边折角连接样式
type LineJoin string

// EdgeMode 表示画布渲染边缘对齐模式
type EdgeMode string

// StyleSimulation 表示字形合成样式模拟选项
type StyleSimulation string

// ContentLimits 规定单次内容读取的解压字节、节点、关联及字形字体预算，零值采用默认值
// Text输出的UTF-8字节数另受MaxBytes约束，XML解析同时受阅读器上限约束
type ContentLimits struct {
	MaxBytes  int64
	MaxNodes  int
	MaxWork   uint64
	MaxGlyphs int
	MaxFonts  int
}

// ContentOptions 设置阅读顺序与资源上限，零值按页面组织
// ResolveGlyphs启用字形定位并读取所需字体；未启用时保留声明数据，不解码字体
type ContentOptions struct {
	Order         ReadingOrder
	Limits        ContentLimits
	ResolveGlyphs bool
}

// ContentReference 保存已绑定的页面及名称，Page为阅读器的零基全局页号
type ContentReference struct {
	Page int
	Part string
	Name string
}

// ContentSegment 保存续接节点在各源片段中的属性，不丢弃跨页属性差异
type ContentSegment struct {
	Page       int
	RowSpan    int32
	ColumnSpan int32
}

// ContentNode 保存绑定后的语义结构，命名元素与列表标记的来源在跨页合并后仍可追溯
type ContentNode struct {
	Kind       StructureKind
	RowSpan    int32
	ColumnSpan int32
	References []ContentReference
	Markers    []ContentReference
	Segments   []ContentSegment
	Children   []ContentNode
}

// ContentFragment 保存已绑定的单页片段及断点，Part为原故事片段部件
type ContentFragment struct {
	Page         int
	Part         string
	StoryName    *string
	FragmentName *string
	Type         FragmentType
	BreakBefore  bool
	BreakAfter   bool
	Content      []ContentNode
}

// ContentStory 保存作者指定的片段顺序及按断点规则续接的完整语义结构
type ContentStory struct {
	Name      string
	Fragments []ContentFragment
	Content   []ContentNode
}

// ContentPage 保存指定文档内的页面及其声明顺序的片段，Page为零基全局页号
type ContentPage struct {
	Page      int
	Part      string
	Fragments []ContentFragment
}

// ContentItem 保存阅读顺序中的绘制元素及有效变换、语言与链接，画布子内容作为独立条目出现
// VisualSource标记视觉画刷源引用，此时Transform为定义坐标变换
// Glyphs仅在启用ResolveGlyphs后填充定位结果，不同调用不共享可变数据
type ContentItem struct {
	Page         int
	Part         string
	Element      Element
	Transform    Matrix
	Language     string
	NavigateURI  *string
	StoryName    *string
	FragmentName *string
	FragmentType FragmentType
	VisualSource bool
	Glyphs       []GlyphPosition
}

// DocumentContent 保存文档的页面、故事及实际阅读顺序，不对缺少的语义结构进行版面猜测
type DocumentContent struct {
	Part        string
	Pages       []ContentPage
	Stories     []ContentStory
	Items       []ContentItem
	Diagnostics []Diagnostic
}

// contentGraph 保存单次内容读取的私有索引与预算，不修改原阅读器的状态
type contentGraph struct {
	reader    *Reader
	document  Document
	options   ContentOptions
	context   context.Context
	bytes     int64
	nodes     int
	work      uint64
	glyphs    int
	pages     []*contentPage
	structure *DocumentStructure
	result    DocumentContent
}

// GlyphPosition 保存字形编号、UTF-16半开簇范围及页面坐标定位
// 无Unicode文字时TextStart和TextEnd为-1，Origin为页面锚点，Nominal为未偏移行进原点
// LocalOrigin为Glyphs局部坐标系锚点，VerticalOrigin为IsSideways竖排局部垂直基线偏移
// Advance为页面步进向量，Transform将字体设计单位映射到页面并含斜体模拟变换
type GlyphPosition struct {
	Index           uint16
	Cluster         int
	TextStart       int
	TextEnd         int
	ExplicitIndex   bool
	ExplicitAdvance bool
	Nominal         Point
	Origin          Point
	LocalOrigin     Point
	VerticalOrigin  float64
	Advance         Point
	Transform       Matrix
}

// Element 表示页面或画布中的绘制元素
type Element interface {
	element()
}

// ElementProperties 保存元素的局部变换、静态资源变换引用、透明度、链接与语言声明
// Language和NavigateURI为nil时沿用父级或使用位置的环境值
type ElementProperties struct {
	Part                    string
	Name                    string
	RenderTransform         *Matrix
	RenderTransformResource string
	Clip                    *Geometry
	Opacity                 float64
	OpacityMask             *Brush
	Language                *string
	NavigateURI             *string
	source                  *xmlElement
}

// Canvas 保存按声明顺序绘制并作为整体合成的子元素及可选资源字典，坐标与变换均采用1/96英寸设备无关单位
// EdgeMode省略为空字符串时默认启用抗锯齿，非空合法取值为EdgeModeAliased
type Canvas struct {
	ElementProperties
	Resources          *ResourceDictionary
	Elements           []Element
	EdgeMode           EdgeMode
	AutomationName     string
	AutomationHelpText string
}

// Path 保存路径几何、填充画刷及描边参数，几何坐标与StrokeThickness采用1/96英寸单位
// StrokeDashArray与StrokeDashOffset以StrokeThickness为倍数单位
// 线帽取值为LineCap*常量，线段连接取值为LineJoin*常量
type Path struct {
	ElementProperties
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
}

// Glyphs 保存嵌入字体引用、字形映射及局部定位参数，不重新排版已有字形
// FontRenderingEmSize与Origin采用1/96英寸设备无关单位，Text为已去除XML前导{}转义的纯文本
// StyleSimulations合法取值为StyleSimulationNone、StyleSimulationBold、StyleSimulationItalic、StyleSimulationBoldItalic
type Glyphs struct {
	ElementProperties
	FontURI             string
	FontPart            string
	FontRenderingEmSize float64
	Origin              Point
	Fill                *Brush
	BidiLevel           int
	Text                string
	Indices             []GlyphCluster
	StyleSimulations    StyleSimulation
	CaretStops          string
	DeviceFontName      string
	CollectionIndex     uint32
	HasCollectionIndex  bool
	IsSideways          bool
	validated           bool
	glyphCount          int
}

// contentRange 表示页面索引中一个元素及其画布子内容的半开范围
type contentRange struct {
	first int
	last  int
}

// contentSource 保存非直接页面元素的定义变换、语言与链接状态
type contentSource struct {
	element   Element
	transform Matrix
	language  string
	link      *string
}

// contentPage 保存一次读取的页面内容、名称索引和已输出标记
type contentPage struct {
	page      *Page
	number    int
	items     []ContentItem
	names     map[string]contentRange
	extras    map[string]contentSource
	seen      []bool
	fragments []ContentFragment
}

// contentFragmentKey 区分页面、故事及片段名称的省略状态，不把空名称折叠为未命名
type contentFragmentKey struct {
	page  int
	story string
	name  string
	named bool
}

// GlyphIndex 表示字形条目，Has字段保留省略状态，度量单位为em的百分之一
type GlyphIndex struct {
	AdvanceWidth    float64
	UOffset         float64
	VOffset         float64
	Index           uint16
	HasIndex        bool
	HasAdvanceWidth bool
	HasUOffset      bool
	HasVOffset      bool
}

// GlyphCluster 表示UTF-16字形簇，HasMapping标记显式前缀，HasGlyphCount区分(n)与(n:1)
type GlyphCluster struct {
	CodeUnitCount int
	Glyphs        []GlyphIndex
	HasMapping    bool
	HasGlyphCount bool
}

// Point 表示二维坐标
type Point struct {
	X, Y float64
}

// Rect 表示由原点和宽高定义的轴对齐矩形
type Rect struct {
	X, Y, Width, Height float64
}

// Matrix 表示满足x'=A*x+C*y+E、y'=B*x+D*y+F的列向量仿射变换
type Matrix struct {
	A, B, C, D, E, F float64
}

// GeometryFillRule 表示几何整体的奇偶或非零填充规则
type GeometryFillRule uint8

// GeometrySegmentKind 表示规范化后的直线、三次曲线、二次曲线或圆弧类别
type GeometrySegmentKind uint8

// GeometrySegment 保存绝对终点、依次排列的控制点及圆弧参数，圆弧旋转角以度计
type GeometrySegment struct {
	Kind                            GeometrySegmentKind
	Point, Control1, Control2       Point
	RadiusX, RadiusY, RotationAngle float64
	IsLargeArc, SweepClockwise      bool
	IsStroked                       bool
}

// GeometryFigure 表示由起点、线段及闭合标志组成的子路径，闭合边不重复存入线段列表
type GeometryFigure struct {
	StartPoint Point
	Segments   []GeometrySegment
	IsClosed   bool
	IsFilled   bool
}

// Geometry 表示统一的局部坐标路径几何，Transform为nil时表示单位变换
// ResourceKey非空时在写侧编码为StaticResource引用，TransformResource表示变换矩阵静态资源键
type Geometry struct {
	ResourceKey       string
	FillRule          GeometryFillRule
	Figures           []GeometryFigure
	Transform         *Matrix
	TransformResource string
}

// GeometrySyntaxError 记录几何或矩阵语法错误的零基字节偏移及原因
type GeometrySyntaxError struct {
	Offset  int
	Message string
}

// geometryScanner 保存严格词法扫描状态及首个错误位置
type geometryScanner struct {
	text string
	pos  int
	err  error
}

// geometryEdge 表示设备空间中保留方向的填充边
type geometryEdge struct {
	start, end Point
}

// geometryFillBuilder 保存填充边及实现资源预算，不修改输入几何
type geometryFillBuilder struct {
	edges     []geometryEdge
	tolerance float64
	maxEdges  int
	splits    int
}

// DefaultContentLimits 返回默认内容读取预算
// 返回: ContentLimits 资源上限
func DefaultContentLimits() ContentLimits {
	limits := DefaultLimits()
	return ContentLimits{MaxBytes: limits.MaxPackageBytes, MaxNodes: limits.MaxXMLNodes, MaxWork: 1 << 26, MaxGlyphs: 1 << 20, MaxFonts: 256}
}

// DefaultContentOptions 返回按页面组织内容的默认参数
// 返回: ContentOptions 内容参数
func DefaultContentOptions() ContentOptions {
	return ContentOptions{Order: ReadingPage, Limits: DefaultContentLimits()}
}

// EscapeUnicodeString 为纯文本补齐XPS/OpenXPS规定的前导{}转义以生成UnicodeString原始属性值
// 以左花括号开头的文本添加前导{}转义，其余文本原样返回
// 入参: text 纯文本
// 返回: string XML原始UnicodeString属性值
func EscapeUnicodeString(text string) string {
	if strings.HasPrefix(text, "{") {
		return "{}" + text
	}
	return text
}

// UnescapeUnicodeString 校验并去除XML原始UnicodeString属性的前导{}转义
// 若输入为非法UTF-8或以左花括号开头但缺少前导{}转义则返回ErrInvalid
// 入参: rawUnicodeString XML解码后尚未去除前导{}转义的原始UnicodeString属性值
// 返回: string 去除前导{}转义后的纯文本, error 编码或转义错误
func UnescapeUnicodeString(rawUnicodeString string) (string, error) {
	if !utf8.ValidString(rawUnicodeString) {
		return "", fmt.Errorf("%w: invalid UnicodeString UTF-8", ErrInvalid)
	}
	if strings.HasPrefix(rawUnicodeString, "{}") {
		return rawUnicodeString[2:], nil
	}
	if strings.HasPrefix(rawUnicodeString, "{") {
		return "", fmt.Errorf("%w: UnicodeString requires a leading {} escape", ErrInvalid)
	}
	return rawUnicodeString, nil
}

// ParseCaretStops 解析逻辑光标停靠位置，要求传入尚未去除{}转义的原始UnicodeString属性值
// 返回长度为去转义后UTF-16单元数加一，空串及未覆盖位置默认为true，多余位或非零填充位返回错误
// 入参: text CaretStops属性文本，缺省传空串, rawUnicodeString 尚未去除{}前缀的原始UnicodeString属性值
// 返回: []bool 逻辑光标停靠标志, error 词法或长度错误
func ParseCaretStops(text, rawUnicodeString string) ([]bool, error) {
	unicodeString, err := UnescapeUnicodeString(rawUnicodeString)
	if err != nil {
		return nil, err
	}
	count, trimmed, err := validateCaretStopsCount(text, unicodeString)
	if err != nil {
		return nil, err
	}
	stops := make([]bool, count)
	for i := range stops {
		if i/4 >= len(trimmed) {
			stops[i] = true
		} else {
			n, _ := caretHexDigit(trimmed[i/4])
			stops[i] = n&(8>>uint(i%4)) != 0
		}
	}
	return stops, nil
}

// validateCaretStopsCount 零分配校验已去转义纯文本与CaretStops属性词法，返回光标停靠位数与去空白属性串
// 入参: text CaretStops属性文本, unicodeString 已去转义纯文本
// 返回: int 光标位置数, string 去除首尾空白的CaretStops文本, error 词法或长度错误
func validateCaretStopsCount(text, unicodeString string) (int, string, error) {
	count := 0
	for i := 0; i < len(unicodeString); {
		if unicodeString[i] < utf8.RuneSelf {
			count++
			i++
			continue
		}
		r, size := utf8.DecodeRuneInString(unicodeString[i:])
		count++
		if r > 0xffff {
			count++
		}
		i += size
	}
	if count == int(^uint(0)>>1) {
		return 0, "", fmt.Errorf("%w: caret position count exceeds int range", ErrLimit)
	}
	count++
	text = strings.Trim(text, " \t\r\n")
	digits := count / 4
	if count%4 != 0 {
		digits++
	}
	if len(text) > digits {
		return 0, "", fmt.Errorf("%w: CaretStops exceeds UnicodeString UTF-16 length plus one", ErrInvalid)
	}
	for i := range len(text) {
		n, ok := caretHexDigit(text[i])
		if !ok {
			return 0, "", fmt.Errorf("%w: CaretStops contains a non-hexadecimal byte at %d", ErrInvalid, i)
		}
		if i == digits-1 && count%4 != 0 && n&byte((1<<uint(4-count%4))-1) != 0 {
			return 0, "", fmt.Errorf("%w: CaretStops has nonzero trailing padding bits", ErrInvalid)
		}
	}
	return count, text, nil
}

// ParseGlyphIndices 解析Indices字形索引与度量属性，返回连续紧凑分配的字形簇与字形切片
// 入参: text XML解码后的属性值
// 返回: []GlyphCluster 字形簇切片，空属性返回nil, error 语法、范围或簇结构错误
func ParseGlyphIndices(text string) ([]GlyphCluster, error) {
	text = strings.Trim(text, " \t\r\n")
	if text == "" {
		return nil, nil
	}
	entries := strings.Count(text, ";") + 1
	clusters := make([]GlyphCluster, 0, entries)
	flat := make([]GlyphIndex, 0, entries)
	return parseGlyphIndicesCore(text, entries, clusters, flat)
}

// parseGlyphIndicesInto 解析Indices字形索引与度量属性并紧凑写入调用方提供的连续Cluster与无指针GlyphIndex切片
// 入参: text XML解码后的属性值, clusters 目标簇切片指针，nil表示独立分配, glyphs 目标字形切片指针，nil表示独立分配
// 返回: []GlyphCluster 字形簇切片，空属性返回nil, error 语法、范围或簇结构错误
func parseGlyphIndicesInto(text string, clusters *[]GlyphCluster, glyphs *[]GlyphIndex) ([]GlyphCluster, error) {
	if clusters == nil || glyphs == nil {
		return ParseGlyphIndices(text)
	}
	text = strings.Trim(text, " \t\r\n")
	if text == "" {
		return nil, nil
	}
	entries := strings.Count(text, ";") + 1
	cStart := len(*clusters)
	gStart := len(*glyphs)
	if cap(*clusters)-cStart < entries {
		*clusters = slices.Grow(*clusters, entries)
	}
	if cap(*glyphs)-gStart < entries {
		*glyphs = slices.Grow(*glyphs, entries)
	}
	cSlice, gSlice, err := parseGlyphIndicesAppend(text, entries, *clusters, *glyphs)
	if err != nil {
		clear(cSlice[cStart:])
		*clusters = cSlice[:cStart]
		*glyphs = gSlice[:gStart]
		return nil, err
	}
	*clusters = cSlice
	*glyphs = gSlice
	return cSlice[cStart:len(cSlice):len(cSlice)], nil
}

// parseGlyphIndicesCore 在独立预分配切片上解析字形簇并直接返回结果切片
// 入参: text 已去首尾空白的Indices文本, entries 分号分隔条目总数, clusters 预分配簇切片, flat 预分配无指针字形切片
// 返回: []GlyphCluster 字形簇切片, error 语法、范围或簇结构错误
func parseGlyphIndicesCore(text string, entries int, clusters []GlyphCluster, flat []GlyphIndex) ([]GlyphCluster, error) {
	cSlice, _, err := parseGlyphIndicesAppend(text, entries, clusters, flat)
	if err != nil {
		return nil, err
	}
	return cSlice, nil
}

// parseGlyphIndicesAppend 将已校验条数的Indices文本单遍字节扫描解析并追加至已预留足够容量的簇与无指针字形切片
// 入参: text 已去首尾空白的Indices文本, entries 条目总数, clusters 已有足够剩余容量的簇切片, flat 已有足够剩余容量的字形切片
// 返回: []GlyphCluster 更新后的簇切片, []GlyphIndex 更新后的字形切片, error 语法、范围或簇结构错误
func parseGlyphIndicesAppend(text string, entries int, clusters []GlyphCluster, flat []GlyphIndex) ([]GlyphCluster, []GlyphIndex, error) {
	pos, n := 0, len(text)
	for i := 0; i < entries; {
		cluster := GlyphCluster{CodeUnitCount: 1}
		count := 1
		if pos < n && text[pos] == '(' {
			pos++
			uStart := pos
			var uVal int
			uFast := pos < n && text[pos] >= '1' && text[pos] <= '9'
			for pos < n {
				c := text[pos]
				if c == ':' || c == ')' || c == ';' {
					break
				}
				d := c - '0'
				if uFast && d <= 9 && pos-uStart < 9 {
					uVal = uVal*10 + int(d)
				} else {
					uFast = false
				}
				pos++
			}
			if pos >= n || text[pos] == ';' {
				return clusters, flat, fmt.Errorf("%w: glyph entry %d: unclosed cluster mapping", ErrInvalid, i)
			}
			if uFast {
				cluster.CodeUnitCount = uVal
			} else {
				units, err := parseGlyphClusterCount(text[uStart:pos])
				if err != nil {
					return clusters, flat, fmt.Errorf("glyph entry %d: code unit count: %w", i, err)
				}
				cluster.CodeUnitCount = units
			}
			hasCount := false
			if text[pos] == ':' {
				hasCount = true
				pos++
				cStart := pos
				var cVal int
				cFast := pos < n && text[pos] >= '1' && text[pos] <= '9'
				for pos < n {
					c := text[pos]
					if c == ')' || c == ';' {
						break
					}
					d := c - '0'
					if cFast && d <= 9 && pos-cStart < 9 {
						cVal = cVal*10 + int(d)
					} else {
						cFast = false
					}
					pos++
				}
				if pos >= n || text[pos] == ';' {
					return clusters, flat, fmt.Errorf("%w: glyph entry %d: unclosed cluster mapping", ErrInvalid, i)
				}
				if cFast {
					count = cVal
				} else {
					var err error
					count, err = parseGlyphClusterCount(text[cStart:pos])
					if err != nil {
						return clusters, flat, fmt.Errorf("glyph entry %d: glyph count: %w", i, err)
					}
				}
			}
			pos++
			cluster.HasMapping = true
			cluster.HasGlyphCount = hasCount
		}
		if count > entries-i {
			return clusters, flat, fmt.Errorf("%w: glyph entry %d: incomplete cluster of %d glyphs", ErrInvalid, i, count)
		}
		start := len(flat)
		for j := 0; j < count; j++ {
			if pos == n || text[pos] == ';' {
				if count > 1 {
					return clusters, flat, fmt.Errorf("%w: glyph entry %d: explicit cluster requires a glyph index", ErrInvalid, i+j)
				}
				flat = append(flat, GlyphIndex{})
				if pos < n {
					pos++
				}
				continue
			}
			var glyph GlyphIndex
			idxStart := pos
			var val uint32
			for pos < n {
				d := text[pos] - '0'
				if d <= 9 {
					if val <= 65535 {
						val = val*10 + uint32(d)
					}
					pos++
					continue
				}
				break
			}
			if pos > idxStart {
				if pos == n || text[pos] == ';' {
					if val > 65535 {
						_, err := parseGlyphIndexValue(text[idxStart:pos])
						return clusters, flat, fmt.Errorf("glyph entry %d: %w", i+j, err)
					}
					glyph.Index = uint16(val)
					glyph.HasIndex = true
					flat = append(flat, glyph)
					if pos < n {
						pos++
					}
					continue
				}
				if text[pos] != ',' {
					end := pos
					for end < n && text[end] != ',' && text[end] != ';' {
						end++
					}
					_, err := parseGlyphIndexValue(text[idxStart:end])
					return clusters, flat, fmt.Errorf("glyph entry %d: %w", i+j, err)
				}
				if val > 65535 {
					_, err := parseGlyphIndexValue(text[idxStart:pos])
					return clusters, flat, fmt.Errorf("glyph entry %d: %w", i+j, err)
				}
				glyph.Index = uint16(val)
				glyph.HasIndex = true
			} else if text[pos] != ',' {
				end := pos
				for end < n && text[end] != ',' && text[end] != ';' {
					end++
				}
				_, err := parseGlyphIndexValue(text[idxStart:end])
				return clusters, flat, fmt.Errorf("glyph entry %d: %w", i+j, err)
			}
			pos++
			if pos < n && text[pos] != ',' && text[pos] != ';' {
				v, next, err := parseGlyphMetricAt(text, pos, false)
				if err != nil {
					return clusters, flat, fmt.Errorf("glyph entry %d: %w", i+j, err)
				}
				glyph.AdvanceWidth = v
				glyph.HasAdvanceWidth = true
				pos = next
			}
			if pos < n && text[pos] == ',' {
				pos++
				if pos < n && text[pos] != ',' && text[pos] != ';' {
					v, next, err := parseGlyphMetricAt(text, pos, true)
					if err != nil {
						return clusters, flat, fmt.Errorf("glyph entry %d: %w", i+j, err)
					}
					glyph.UOffset = v
					glyph.HasUOffset = true
					pos = next
				}
				if pos < n && text[pos] == ',' {
					pos++
					if pos == n || text[pos] == ';' {
						return clusters, flat, fmt.Errorf("glyph entry %d: %w: vOffset cannot be empty after its comma", i+j, ErrInvalid)
					}
					if text[pos] == ',' {
						return clusters, flat, fmt.Errorf("glyph entry %d: %w: too many glyph metric fields", i+j, ErrInvalid)
					}
					v, next, err := parseGlyphMetricAt(text, pos, true)
					if err != nil {
						return clusters, flat, fmt.Errorf("glyph entry %d: %w", i+j, err)
					}
					if next < n && text[next] == ',' {
						return clusters, flat, fmt.Errorf("glyph entry %d: %w: too many glyph metric fields", i+j, ErrInvalid)
					}
					glyph.VOffset = v
					glyph.HasVOffset = true
					pos = next
				}
			}
			if pos < n {
				pos++
			}
			if !glyph.HasIndex && count > 1 {
				return clusters, flat, fmt.Errorf("%w: glyph entry %d: explicit cluster requires a glyph index", ErrInvalid, i+j)
			}
			flat = append(flat, glyph)
		}
		cluster.Glyphs = flat[start:len(flat):len(flat)]
		clusters = append(clusters, cluster)
		i += count
	}
	return clusters, flat, nil
}

// ValidateGlyphIndices 校验字形簇与原始UnicodeString属性的UTF-16映射，要求传入尚未去除{}转义的原文
// 校验代理对边界与补充平面显式映射，允许未覆盖的BMP尾部，不检查字体cmap
// 入参: clusters 字形簇切片, rawUnicodeString 尚未去除{}前缀的原始UnicodeString属性值
// 返回: error 结构或映射错误
func ValidateGlyphIndices(clusters []GlyphCluster, rawUnicodeString string) error {
	unicodeString, err := UnescapeUnicodeString(rawUnicodeString)
	if err != nil {
		return err
	}
	_, err = validateGlyphIndicesUnescaped(clusters, unicodeString)
	return err
}

// validateGlyphIndicesUnescaped 单遍校验字形簇与已去转义纯文本的UTF-16映射并返回输出字形总数
// 入参: clusters 字形簇切片, unicodeString 已去除前导{}的合法UTF-8文本
// 返回: int 输出字形总数, error 结构或映射错误
func validateGlyphIndicesUnescaped(clusters []GlyphCluster, unicodeString string) (int, error) {
	if unicodeString == "" && len(clusters) == 0 {
		return 0, fmt.Errorf("%w: neither UnicodeString nor glyph indices are present", ErrInvalid)
	}
	remaining := unicodeString
	count := 0
	for i, cluster := range clusters {
		if cluster.CodeUnitCount <= 0 || len(cluster.Glyphs) == 0 {
			return 0, fmt.Errorf("%w: cluster %d: counts must be positive", ErrInvalid, i)
		}
		if !cluster.HasMapping && (cluster.CodeUnitCount != 1 || len(cluster.Glyphs) != 1 || cluster.HasGlyphCount) {
			return 0, fmt.Errorf("%w: cluster %d: missing cluster mapping", ErrInvalid, i)
		}
		if !cluster.HasGlyphCount && len(cluster.Glyphs) != 1 {
			return 0, fmt.Errorf("%w: cluster %d: missing explicit glyph count", ErrInvalid, i)
		}
		for _, glyph := range cluster.Glyphs {
			if !glyph.HasIndex && (unicodeString == "" || len(cluster.Glyphs) != 1) {
				return 0, fmt.Errorf("%w: cluster %d: glyph index cannot be inferred", ErrInvalid, i)
			}
			if glyph.HasAdvanceWidth && (!finite1(glyph.AdvanceWidth) || glyph.AdvanceWidth < 0) {
				return 0, fmt.Errorf("%w: cluster %d: invalid advance width", ErrInvalid, i)
			}
			if glyph.HasUOffset && !finite1(glyph.UOffset) || glyph.HasVOffset && !finite1(glyph.VOffset) {
				return 0, fmt.Errorf("%w: cluster %d: invalid offset", ErrInvalid, i)
			}
		}
		count += len(cluster.Glyphs)
		if unicodeString == "" {
			continue
		}
		scalars := 0
		for units := cluster.CodeUnitCount; units > 0; {
			if remaining == "" {
				return 0, fmt.Errorf("%w: cluster %d: exceeds UnicodeString UTF-16 length", ErrInvalid, i)
			}
			r, size := utf8.DecodeRuneInString(remaining)
			width := 1
			if r > 0xffff {
				width = 2
				if !cluster.HasMapping || units < width {
					return 0, fmt.Errorf("%w: cluster %d: surrogate pair requires an unsplit explicit mapping", ErrInvalid, i)
				}
			}
			units -= width
			remaining = remaining[size:]
			scalars++
		}
		if len(cluster.Glyphs) == 1 && !cluster.Glyphs[0].HasIndex && scalars != 1 {
			return 0, fmt.Errorf("%w: cluster %d: glyph index cannot be inferred", ErrInvalid, i)
		}
	}
	for _, r := range remaining {
		if r > 0xffff {
			return 0, fmt.Errorf("%w: supplementary Unicode character requires an explicit cluster mapping", ErrInvalid)
		}
		count++
	}
	return count, nil
}

// IdentityMatrix 创建单位矩阵
// 返回: Matrix 不改变坐标的仿射矩阵
func IdentityMatrix() Matrix {
	return Matrix{A: 1, D: 1}
}

// ParseMatrix 解析六个逗号分隔的仿射矩阵系数
// 入参: s 逗号分隔的六个实数
// 返回: Matrix 仿射矩阵, error 错误信息
func ParseMatrix(s string) (Matrix, error) {
	p := geometryScanner{text: s}
	p.space()
	var v [6]float64
	for i := range v {
		if i > 0 {
			p.separator(',')
		}
		v[i] = p.number()
	}
	p.space()
	if p.pos != len(s) {
		p.fail("unexpected trailing matrix data")
	}
	if p.err != nil {
		return Matrix{}, p.err
	}
	return Matrix{v[0], v[1], v[2], v[3], v[4], v[5]}, nil
}

// ParseGeometry 解析固定布局路径缩写语法并展开为绝对坐标几何，支持F0/F1及M/L/H/V/C/S/Q/A/Z命令
// 结果Transform为nil，子路径IsFilled与线段IsStroked均为true，Z仅置IsClosed而不追加闭合段
// 入参: s 可含首部F0/F1的Data或Clip文本
// 返回: *Geometry 绝对坐标几何, error 带位置的语法错误
func ParseGeometry(s string) (*Geometry, error) {
	return parseGeometryLimited(s, nil)
}

// ParseGeometryXML 解析独立的PathGeometry XML元素并执行标记兼容性预处理，零值或nil上限采用默认值
// 独立元素不允许资源键，依赖资源字典的变换引用返回ErrUnsupported
// 入参: ctx 取消Context，nil采用Background, data 包含命名空间声明的XML数据, limits 可选XML资源上限，nil采用默认值
// 返回: *Geometry 保留局部变换及填充和描边标志的几何, error XML、语法、预算或取消错误
func ParseGeometryXML(ctx context.Context, data []byte, limits *Limits) (*Geometry, error) {
	ctx = normalizeContext(ctx)
	effective := DefaultLimits()
	if limits != nil {
		effective = mergeLimits(effective, *limits)
	}
	if err := validateLimits(effective); err != nil {
		return nil, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if int64(len(data)) > min(effective.MaxPartBytes, effective.MaxPackageBytes) {
		return nil, fmt.Errorf("%w: geometry XML exceeds part byte limit", ErrLimit)
	}
	root, err := decodeXMLReader(bytes.NewReader(data), effective, ctx, nil)
	if err != nil {
		return nil, err
	}
	ns := root.Name.Space
	if ns != xpsNamespace && ns != openXPSNamespace {
		return nil, fmt.Errorf("%w: geometry namespace %q", ErrUnsupported, ns)
	}
	root, err = preprocessXMLContext(root, []string{ns, ns + "/resourcedictionary-key"}, ctx)
	if err != nil {
		return nil, err
	}
	return parseGeometryElementLimited(root, nil, false, func(int, int) error { return checkContext(ctx) }, nil)
}

// contentConfiguration 补齐零值预算并校验内容参数，不修改调用方参数
// 入参: options 内容参数，nil采用默认值
// 返回: ContentOptions 独立参数, error 非法参数错误
func contentConfiguration(options *ContentOptions) (ContentOptions, error) {
	configuration := DefaultContentOptions()
	if options != nil {
		configuration.Order = options.Order
		configuration.ResolveGlyphs = options.ResolveGlyphs
		if options.Limits.MaxBytes != 0 {
			configuration.Limits.MaxBytes = options.Limits.MaxBytes
		}
		if options.Limits.MaxNodes != 0 {
			configuration.Limits.MaxNodes = options.Limits.MaxNodes
		}
		if options.Limits.MaxWork != 0 {
			configuration.Limits.MaxWork = options.Limits.MaxWork
		}
		if options.Limits.MaxGlyphs != 0 {
			configuration.Limits.MaxGlyphs = options.Limits.MaxGlyphs
		}
		if options.Limits.MaxFonts != 0 {
			configuration.Limits.MaxFonts = options.Limits.MaxFonts
		}
	}
	if configuration.Order != ReadingPage && configuration.Order != ReadingStory || configuration.Limits.MaxBytes < 1 || configuration.Limits.MaxNodes < 1 || configuration.Limits.MaxGlyphs < 1 || configuration.Limits.MaxFonts < 1 {
		return ContentOptions{}, fmt.Errorf("%w: content options", ErrInvalid)
	}
	return configuration, nil
}

// contentGlyphPosition 按书写方向将局部定位结果映射到有效页面坐标，并保留局部原点与竖排垂直基线偏移
// 入参: glyph 已定位字形, transform 元素到页面的变换, rtl 是否从右向左行进, sideways 是否为竖排侧置字形
// 返回: GlyphPosition 页面坐标定位, error 数值范围错误
func contentGlyphPosition(glyph positionedGlyph, transform Matrix, rtl, sideways bool) (GlyphPosition, error) {
	advance := glyph.advance
	if rtl {
		advance = -advance
	}
	nominal, err := geometryFillPoint(transform, glyph.nominal)
	if err != nil {
		return GlyphPosition{}, err
	}
	origin, err := geometryFillPoint(transform, glyph.origin)
	if err != nil {
		return GlyphPosition{}, err
	}
	verticalOrigin := 0.0
	if sideways {
		verticalOrigin = glyph.matrix.E - glyph.origin.X
	}
	position := GlyphPosition{Index: glyph.gid, Cluster: glyph.cluster, TextStart: glyph.clusterStart, TextEnd: glyph.clusterEnd, ExplicitIndex: glyph.explicitIndex, ExplicitAdvance: glyph.explicitAdvance, Nominal: nominal, Origin: origin, LocalOrigin: glyph.origin, VerticalOrigin: verticalOrigin, Advance: Point{X: transform.A * advance, Y: transform.B * advance}, Transform: strokePathCompose(transform, glyph.matrix)}
	if !(finite6(position.Nominal.X, position.Nominal.Y, position.Origin.X, position.Origin.Y, position.LocalOrigin.X, position.LocalOrigin.Y) && finite3(position.VerticalOrigin, position.Advance.X, position.Advance.Y)) || !geometryFillMatrixFinite(position.Transform) {
		return GlyphPosition{}, fmt.Errorf("%w: content glyph position range", ErrLimit)
	}
	return position, nil
}

// caretHexDigit 解析单个ASCII十六进制数字
// 入参: c 待解析字节
// 返回: byte 四位数值, bool 是否为合法数字
func caretHexDigit(c byte) (byte, bool) {
	n := opcHex(c)
	if n < 0 {
		return 0, false
	}
	return byte(n), true
}

// contentProperties 返回绘制元素的局部属性指针
// 入参: element 绘制元素
// 返回: *ElementProperties 局部属性，未知或空元素返回nil
func contentProperties(element Element) *ElementProperties {
	switch element := element.(type) {
	case *Canvas:
		if element != nil {
			return &element.ElementProperties
		}
	case *Path:
		if element != nil {
			return &element.ElementProperties
		}
	case *Glyphs:
		if element != nil {
			return &element.ElementProperties
		}
	}
	return nil
}

// parseGlyphClusterCount 读取ST_Indices的正整数计数
// 入参: text 不含前导零的十进制计数
// 返回: int 正整数, error 错误信息
func parseGlyphClusterCount(text string) (int, error) {
	if len(text) == 0 || text[0] < '1' || text[0] > '9' {
		return 0, fmt.Errorf("%w: invalid positive decimal count %q", ErrInvalid, text)
	}
	if len(text) <= 9 {
		var n int
		for i := range len(text) {
			c := text[i]
			if c < '0' || c > '9' {
				return 0, fmt.Errorf("%w: invalid positive decimal count %q", ErrInvalid, text)
			}
			n = n*10 + int(c-'0')
		}
		return n, nil
	}
	if !linkPageNumber(text) {
		return 0, fmt.Errorf("%w: invalid positive decimal count %q", ErrInvalid, text)
	}
	n, err := strconv.ParseUint(text, 10, strconv.IntSize-1)
	if err != nil {
		return 0, fmt.Errorf("%w: cluster count out of range: %w", ErrInvalid, err)
	}
	return int(n), nil
}

// parseGlyphIndexValue 解析十六位无符号字形索引，拒绝非十进制字符与范围溢出
// 入参: text 非空字形索引文本
// 返回: uint16 字形编号, error 语法或范围错误
func parseGlyphIndexValue(text string) (uint16, error) {
	var val uint32
	for i := range len(text) {
		c := text[i]
		if c < '0' || c > '9' {
			return 0, fmt.Errorf("%w: invalid glyph index %q", ErrInvalid, text)
		}
		if val <= 65535 {
			val = val*10 + uint32(c-'0')
		}
	}
	if val > 65535 {
		_, err := strconv.ParseUint(text, 10, 16)
		return 0, fmt.Errorf("%w: glyph index out of range: %w", ErrInvalid, err)
	}
	return uint16(val), nil
}

// parseGlyphMetricAt 从指定偏移单遍扫描并按Clinger 0-ULP快速路径解析单个字形度量，遇逗号、分号或结尾停止
// 入参: text 完整Indices文本, start 度量起始偏移, allowNegative 是否允许负号
// 返回: float64 有限度量值, int 结束位置（指向分隔符或文本末尾）, error 词法或范围错误
func parseGlyphMetricAt(text string, start int, allowNegative bool) (float64, int, error) {
	n := len(text)
	i := start
	neg := false
	if i < n && (text[i] == '+' || text[i] == '-') {
		if text[i] == '-' {
			if !allowNegative {
				end := i
				for end < n && text[end] != ',' && text[end] != ';' {
					end++
				}
				return 0, end, fmt.Errorf("%w: invalid glyph metric %q", ErrInvalid, text[start:end])
			}
			neg = true
		}
		i++
	}
	var mant uint64
	sigDigits := 0
	exp10 := 0
	fastOK := true
	intStart := i
	for i < n {
		d := text[i] - '0'
		if d > 9 {
			break
		}
		if fastOK {
			if sigDigits == 0 {
				if d != 0 {
					mant = uint64(d)
					sigDigits = 1
				}
			} else if sigDigits < 15 {
				mant = mant*10 + uint64(d)
				sigDigits++
			} else if d == 0 {
				exp10++
			} else {
				fastOK = false
			}
		}
		i++
	}
	if i < n && text[i] == '.' {
		i++
		fracStart := i
		for i < n {
			d := text[i] - '0'
			if d > 9 {
				break
			}
			if fastOK {
				if sigDigits == 0 {
					if d != 0 {
						mant = uint64(d)
						sigDigits = 1
					}
					exp10--
				} else if sigDigits < 15 {
					mant = mant*10 + uint64(d)
					sigDigits++
					exp10--
				} else if d != 0 {
					fastOK = false
				}
			}
			i++
		}
		if i == fracStart {
			end := i
			for end < n && text[end] != ',' && text[end] != ';' {
				end++
			}
			return 0, end, fmt.Errorf("%w: invalid glyph metric %q", ErrInvalid, text[start:end])
		}
	} else if i == intStart {
		end := i
		for end < n && text[end] != ',' && text[end] != ';' {
			end++
		}
		return 0, end, fmt.Errorf("%w: invalid glyph metric %q", ErrInvalid, text[start:end])
	}
	if i < n && text[i] != ',' && text[i] != ';' {
		if text[i] != 'e' && text[i] != 'E' {
			end := i
			for end < n && text[end] != ',' && text[end] != ';' {
				end++
			}
			return 0, end, fmt.Errorf("%w: invalid glyph metric %q", ErrInvalid, text[start:end])
		}
		i++
		expNeg := false
		if i < n && (text[i] == '+' || text[i] == '-') {
			expNeg = text[i] == '-'
			i++
		}
		expStart := i
		expVal := 0
		for i < n {
			d := text[i] - '0'
			if d > 9 {
				break
			}
			if expVal < 10000 {
				expVal = expVal*10 + int(d)
			}
			if expVal >= 10000 {
				fastOK = false
			}
			i++
		}
		if i == expStart || i < n && text[i] != ',' && text[i] != ';' {
			end := i
			for end < n && text[end] != ',' && text[end] != ';' {
				end++
			}
			return 0, end, fmt.Errorf("%w: invalid glyph metric %q", ErrInvalid, text[start:end])
		}
		if expNeg {
			exp10 -= expVal
		} else {
			exp10 += expVal
		}
	}
	if fastOK {
		if mant == 0 {
			if neg {
				return math.Copysign(0, -1), i, nil
			}
			return 0, i, nil
		}
		if exp10 == 0 {
			v := float64(mant)
			if neg {
				return -v, i, nil
			}
			return v, i, nil
		}
		if exp10 > 0 && exp10 <= 22 {
			v := float64(mant) * pow10Exact[exp10]
			if neg {
				return -v, i, nil
			}
			return v, i, nil
		}
		if exp10 < 0 && exp10 >= -22 {
			v := float64(mant) / pow10Exact[-exp10]
			if neg {
				return -v, i, nil
			}
			return v, i, nil
		}
	}
	field := text[start:i]
	value, err := parseDecimalFloat64Slow(field)
	if err != nil || !finite1(value) {
		return 0, i, fmt.Errorf("%w: glyph metric out of range %q", ErrInvalid, field)
	}
	return value, i, nil
}

// geometryExactInverse 精确计算极端量级矩阵的逆，避免中间结果溢出或下溢
// 入参: m 系数均为有限数值的矩阵
// 返回: Matrix 舍入到float64的逆矩阵, error 错误信息
func geometryExactInverse(m Matrix) (Matrix, error) {
	a, b := new(big.Rat).SetFloat64(m.A), new(big.Rat).SetFloat64(m.B)
	c, d := new(big.Rat).SetFloat64(m.C), new(big.Rat).SetFloat64(m.D)
	e, f := new(big.Rat).SetFloat64(m.E), new(big.Rat).SetFloat64(m.F)
	det := new(big.Rat).Sub(new(big.Rat).Mul(a, d), new(big.Rat).Mul(b, c))
	if det.Sign() == 0 {
		return Matrix{}, fmt.Errorf("%w: singular matrix", ErrInvalid)
	}
	numerators := []*big.Rat{
		d, new(big.Rat).Neg(b), new(big.Rat).Neg(c), a,
		new(big.Rat).Sub(new(big.Rat).Mul(c, f), new(big.Rat).Mul(d, e)),
		new(big.Rat).Sub(new(big.Rat).Mul(b, e), new(big.Rat).Mul(a, f)),
	}
	var v [6]float64
	for i, numerator := range numerators {
		v[i], _ = new(big.Rat).Quo(numerator, det).Float64()
	}
	if !finite6(v[0], v[1], v[2], v[3], v[4], v[5]) {
		return Matrix{}, fmt.Errorf("%w: inverse exceeds finite float64 range", ErrLimit)
	}
	return Matrix{v[0], v[1], v[2], v[3], v[4], v[5]}, nil
}

// parseGeometryLimited 共用缩写解析，在追加子路径和线段前检查调用方容量
// 入参: s 几何缩写, charge 新子路径及语义段计费回调，nil表示不额外限制
// 返回: *Geometry 绝对坐标几何, error 语法、预算或取消错误
func parseGeometryLimited(s string, charge func(int, int) error) (*Geometry, error) {
	return parseGeometryInto(s, charge, nil, nil, nil)
}

// parseGeometryInto 将固定布局路径缩写语法解析并追加至调用方连续Geometry、Figure与无指针Segment切片，闭合Figure时一次切出零倍增扩容
// 入参: s 几何缩写, charge 新子路径及语义段计费回调，nil表示不额外限制, geoms/figs/segs 目标连续缓冲指针，任意为nil时独立分配
// 返回: *Geometry 绝对坐标几何, error 语法、预算或取消错误
func parseGeometryInto(s string, charge func(int, int) error, geoms *[]Geometry, figs *[]GeometryFigure, segs *[]GeometrySegment) (*Geometry, error) {
	pooled := geoms != nil && figs != nil && segs != nil
	var fSlice []GeometryFigure
	var sSlice []GeometrySegment
	geomStart, figStart, segStart := 0, 0, 0
	if pooled {
		geomStart = len(*geoms)
		figStart = len(*figs)
		segStart = len(*segs)
		fSlice = *figs
		sSlice = *segs
	}
	rollback := func(err error) (*Geometry, error) {
		if pooled {
			*geoms = (*geoms)[:geomStart]
			clear(fSlice[figStart:])
			*figs = fSlice[:figStart]
			*segs = sSlice[:segStart]
		}
		return nil, err
	}
	p := geometryScanner{text: s}
	var fillRule GeometryFillRule
	p.space()
	if p.peek() == 'F' {
		p.pos++
		p.space()
		fillRule = GeometryFillRule(p.flag())
		p.space()
	}
	if p.peek() != 'M' && p.peek() != 'm' {
		p.fail("geometry must begin with M or m after optional F0/F1")
	}
	var current Point
	figOpen := false
	curFigIdx := -1
	curSegStart := segStart
	for p.err == nil && p.pos < len(s) {
		cmd := p.peek()
		p.pos++
		relative := cmd >= 'a' && cmd <= 'z'
		upper := cmd
		if relative {
			upper -= 'a' - 'A'
		}
		if upper == 'Z' {
			if figOpen {
				curSegEnd := len(sSlice)
				if curSegEnd > curSegStart {
					fSlice[curFigIdx].Segments = sSlice[curSegStart:curSegEnd:curSegEnd]
				}
				fSlice[curFigIdx].IsClosed = true
				current = fSlice[curFigIdx].StartPoint
				figOpen = false
			}
			p.space()
			continue
		}
		p.space()
		switch upper {
		case 'M':
			x := p.number()
			p.separator(',')
			y := p.number()
			if p.err != nil {
				break
			}
			end := geometryPoint(x, y, current, relative)
			if !finite2(end.X, end.Y) {
				p.fail("resolved coordinates exceed finite float64 range")
				break
			}
			if figOpen {
				curSegEnd := len(sSlice)
				if curSegEnd > curSegStart {
					fSlice[curFigIdx].Segments = sSlice[curSegStart:curSegEnd:curSegEnd]
				}
				figOpen = false
			}
			if charge != nil {
				if err := charge(1, 0); err != nil {
					return rollback(err)
				}
			}
			curSegStart = len(sSlice)
			curFigIdx = len(fSlice)
			fSlice = append(fSlice, GeometryFigure{StartPoint: end, IsFilled: true})
			figOpen = true
			current = end
			p.space()
			next := p.peek()
			if next == '+' || next == '-' || next == '.' || (next >= '0' && next <= '9') {
				p.fail("M accepts exactly one point; use an explicit L command")
			}
		case 'L':
			for p.err == nil {
				x := p.number()
				p.separator(',')
				y := p.number()
				if p.err != nil {
					break
				}
				end := geometryPoint(x, y, current, relative)
				if !finite2(end.X, end.Y) {
					p.fail("resolved coordinates exceed finite float64 range")
					break
				}
				if !figOpen {
					if charge != nil {
						if err := charge(1, 0); err != nil {
							return rollback(err)
						}
					}
					curSegStart = len(sSlice)
					curFigIdx = len(fSlice)
					fSlice = append(fSlice, GeometryFigure{StartPoint: current, IsFilled: true})
					figOpen = true
				}
				current = end
				if charge != nil {
					if err := charge(0, 1); err != nil {
						return rollback(err)
					}
				}
				sSlice = append(sSlice, GeometrySegment{Kind: GeometryLine, Point: end, IsStroked: true})
				space := p.space()
				next := p.peek()
				if next != '+' && next != '-' && next != '.' && (next < '0' || next > '9') {
					break
				}
				if !space {
					p.fail("repeated parameters require whitespace")
				}
			}
		case 'H':
			for p.err == nil {
				x := p.number()
				if p.err != nil {
					break
				}
				endX := x
				if relative {
					endX += current.X
				}
				end := Point{endX, current.Y}
				if !finite2(end.X, end.Y) {
					p.fail("resolved coordinates exceed finite float64 range")
					break
				}
				if !figOpen {
					if charge != nil {
						if err := charge(1, 0); err != nil {
							return rollback(err)
						}
					}
					curSegStart = len(sSlice)
					curFigIdx = len(fSlice)
					fSlice = append(fSlice, GeometryFigure{StartPoint: current, IsFilled: true})
					figOpen = true
				}
				current = end
				if charge != nil {
					if err := charge(0, 1); err != nil {
						return rollback(err)
					}
				}
				sSlice = append(sSlice, GeometrySegment{Kind: GeometryLine, Point: end, IsStroked: true})
				space := p.space()
				next := p.peek()
				if next != '+' && next != '-' && next != '.' && (next < '0' || next > '9') {
					break
				}
				if !space {
					p.fail("repeated parameters require whitespace")
				}
			}
		case 'V':
			for p.err == nil {
				y := p.number()
				if p.err != nil {
					break
				}
				endY := y
				if relative {
					endY += current.Y
				}
				end := Point{current.X, endY}
				if !finite2(end.X, end.Y) {
					p.fail("resolved coordinates exceed finite float64 range")
					break
				}
				if !figOpen {
					if charge != nil {
						if err := charge(1, 0); err != nil {
							return rollback(err)
						}
					}
					curSegStart = len(sSlice)
					curFigIdx = len(fSlice)
					fSlice = append(fSlice, GeometryFigure{StartPoint: current, IsFilled: true})
					figOpen = true
				}
				current = end
				if charge != nil {
					if err := charge(0, 1); err != nil {
						return rollback(err)
					}
				}
				sSlice = append(sSlice, GeometrySegment{Kind: GeometryLine, Point: end, IsStroked: true})
				space := p.space()
				next := p.peek()
				if next != '+' && next != '-' && next != '.' && (next < '0' || next > '9') {
					break
				}
				if !space {
					p.fail("repeated parameters require whitespace")
				}
			}
		case 'C':
			for p.err == nil {
				v0 := p.number()
				p.separator(',')
				v1 := p.number()
				p.separator(' ')
				v2 := p.number()
				p.separator(',')
				v3 := p.number()
				p.separator(' ')
				v4 := p.number()
				p.separator(',')
				v5 := p.number()
				if p.err != nil {
					break
				}
				c1 := geometryPoint(v0, v1, current, relative)
				c2 := geometryPoint(v2, v3, current, relative)
				end := geometryPoint(v4, v5, current, relative)
				if !finite6(end.X, end.Y, c1.X, c1.Y, c2.X, c2.Y) {
					p.fail("resolved coordinates exceed finite float64 range")
					break
				}
				if !figOpen {
					if charge != nil {
						if err := charge(1, 0); err != nil {
							return rollback(err)
						}
					}
					curSegStart = len(sSlice)
					curFigIdx = len(fSlice)
					fSlice = append(fSlice, GeometryFigure{StartPoint: current, IsFilled: true})
					figOpen = true
				}
				current = end
				if charge != nil {
					if err := charge(0, 1); err != nil {
						return rollback(err)
					}
				}
				sSlice = append(sSlice, GeometrySegment{Kind: GeometryCubic, Control1: c1, Control2: c2, Point: end, IsStroked: true})
				space := p.space()
				next := p.peek()
				if next != '+' && next != '-' && next != '.' && (next < '0' || next > '9') {
					break
				}
				if !space {
					p.fail("repeated parameters require whitespace")
				}
			}
		case 'Q':
			for p.err == nil {
				v0 := p.number()
				p.separator(',')
				v1 := p.number()
				p.separator(' ')
				v2 := p.number()
				p.separator(',')
				v3 := p.number()
				if p.err != nil {
					break
				}
				c1 := geometryPoint(v0, v1, current, relative)
				end := geometryPoint(v2, v3, current, relative)
				if !finite4(end.X, end.Y, c1.X, c1.Y) {
					p.fail("resolved coordinates exceed finite float64 range")
					break
				}
				if !figOpen {
					if charge != nil {
						if err := charge(1, 0); err != nil {
							return rollback(err)
						}
					}
					curSegStart = len(sSlice)
					curFigIdx = len(fSlice)
					fSlice = append(fSlice, GeometryFigure{StartPoint: current, IsFilled: true})
					figOpen = true
				}
				current = end
				if charge != nil {
					if err := charge(0, 1); err != nil {
						return rollback(err)
					}
				}
				sSlice = append(sSlice, GeometrySegment{Kind: GeometryQuadratic, Control1: c1, Point: end, IsStroked: true})
				space := p.space()
				next := p.peek()
				if next != '+' && next != '-' && next != '.' && (next < '0' || next > '9') {
					break
				}
				if !space {
					p.fail("repeated parameters require whitespace")
				}
			}
		case 'S':
			for p.err == nil {
				v0 := p.number()
				p.separator(',')
				v1 := p.number()
				p.separator(' ')
				v2 := p.number()
				p.separator(',')
				v3 := p.number()
				if p.err != nil {
					break
				}
				if !figOpen {
					if charge != nil {
						if err := charge(1, 0); err != nil {
							return rollback(err)
						}
					}
					curSegStart = len(sSlice)
					curFigIdx = len(fSlice)
					fSlice = append(fSlice, GeometryFigure{StartPoint: current, IsFilled: true})
					figOpen = true
				}
				c2 := geometryPoint(v0, v1, current, relative)
				end := geometryPoint(v2, v3, current, relative)
				c1 := current
				if curSegEnd := len(sSlice); curSegEnd > curSegStart && sSlice[curSegEnd-1].Kind == GeometryCubic {
					last := sSlice[curSegEnd-1].Control2
					c1 = Point{current.X + (current.X - last.X), current.Y + (current.Y - last.Y)}
				}
				if !finite6(end.X, end.Y, c1.X, c1.Y, c2.X, c2.Y) {
					p.fail("resolved coordinates exceed finite float64 range")
					break
				}
				current = end
				if charge != nil {
					if err := charge(0, 1); err != nil {
						return rollback(err)
					}
				}
				sSlice = append(sSlice, GeometrySegment{Kind: GeometryCubic, Control1: c1, Control2: c2, Point: end, IsStroked: true})
				space := p.space()
				next := p.peek()
				if next != '+' && next != '-' && next != '.' && (next < '0' || next > '9') {
					break
				}
				if !space {
					p.fail("repeated parameters require whitespace")
				}
			}
		case 'A':
			for p.err == nil {
				rx := p.number()
				p.separator(',')
				ry := p.number()
				p.separator(' ')
				rot := p.number()
				p.separator(' ')
				large := p.flag()
				p.separator(' ')
				sweep := p.flag()
				p.separator(' ')
				ex := p.number()
				p.separator(',')
				ey := p.number()
				if p.err != nil {
					break
				}
				if rx < 0 || ry < 0 {
					p.fail("arc radii must not be negative")
					break
				}
				end := geometryPoint(ex, ey, current, relative)
				if !finite2(end.X, end.Y) {
					p.fail("resolved coordinates exceed finite float64 range")
					break
				}
				if !figOpen {
					if charge != nil {
						if err := charge(1, 0); err != nil {
							return rollback(err)
						}
					}
					curSegStart = len(sSlice)
					curFigIdx = len(fSlice)
					fSlice = append(fSlice, GeometryFigure{StartPoint: current, IsFilled: true})
					figOpen = true
				}
				current = end
				if charge != nil {
					if err := charge(0, 1); err != nil {
						return rollback(err)
					}
				}
				sSlice = append(sSlice, GeometrySegment{
					Kind: GeometryArc, Point: end,
					RadiusX: rx, RadiusY: ry, RotationAngle: rot,
					IsLargeArc: large == 1, SweepClockwise: sweep == 1,
					IsStroked: true,
				})
				space := p.space()
				next := p.peek()
				if next != '+' && next != '-' && next != '.' && (next < '0' || next > '9') {
					break
				}
				if !space {
					p.fail("repeated parameters require whitespace")
				}
			}
		default:
			p.pos--
			p.fail(fmt.Sprintf("unsupported XPS command %q", cmd))
		}
	}
	if p.err != nil {
		return rollback(p.err)
	}
	if figOpen {
		curSegEnd := len(sSlice)
		if curSegEnd > curSegStart {
			fSlice[curFigIdx].Segments = sSlice[curSegStart:curSegEnd:curSegEnd]
		}
	}
	var figures []GeometryFigure
	if figEnd := len(fSlice); figEnd > figStart {
		figures = fSlice[figStart:figEnd:figEnd]
	}
	if pooled {
		*figs = fSlice
		*segs = sSlice
		*geoms = append(*geoms, Geometry{FillRule: fillRule, Figures: figures})
		return &(*geoms)[geomStart], nil
	}
	return &Geometry{FillRule: fillRule, Figures: figures}, nil
}

// geometryArcExtremaInto 由椭圆弧端点参数方程求解轴向极值候选点并写入调用方缓冲
// 入参: dst 复用目标切片, start 圆弧起点, s 具有绝对终点的圆弧线段
// 返回: []Point 轴向边界候选点，各点仅一个分量对应弧段极值, error 错误信息
func geometryArcExtremaInto(dst []Point, start Point, s GeometrySegment) ([]Point, error) {
	rx, ry := s.RadiusX, s.RadiusY
	if !finite3(rx, ry, s.RotationAngle) || rx < 0 || ry < 0 {
		return nil, fmt.Errorf("%w: invalid arc radii or rotation", ErrInvalid)
	}
	if start == s.Point || rx == 0 || ry == 0 {
		return dst, nil
	}
	if max(math.Abs(start.X), math.Abs(start.Y), math.Abs(s.Point.X), math.Abs(s.Point.Y), rx, ry) < 0x1p-500 {
		scaled := s
		scaled.RadiusX, scaled.RadiusY = math.Ldexp(rx, 512), math.Ldexp(ry, 512)
		scaled.Point = Point{math.Ldexp(s.Point.X, 512), math.Ldexp(s.Point.Y, 512)}
		var tmp [4]Point
		points, err := geometryArcExtremaInto(tmp[:0], Point{math.Ldexp(start.X, 512), math.Ldexp(start.Y, 512)}, scaled)
		if err != nil {
			return nil, err
		}
		for _, p := range points {
			var low, high Point
			low.X, high.X = geometryUnscaleInterval(p.X, 512)
			low.Y, high.Y = geometryUnscaleInterval(p.Y, 512)
			dst = append(dst, low, high)
		}
		return dst, nil
	}
	sin, cos := geometryArcRotation(s.RotationAngle)
	dx, dy := geometryHalfDifference(start.X, s.Point.X), geometryHalfDifference(start.Y, s.Point.Y)
	chordExponent := 0
	if dx == 0 && dy == 0 {
		dx, dy = math.Ldexp(start.X-s.Point.X, 512)/2, math.Ldexp(start.Y-s.Point.Y, 512)/2
		chordExponent = -512
	}
	x := geometryLinearCombination(0, cos, dx, sin, dy)
	y := geometryLinearCombination(0, -sin, dx, cos, dy)
	if !finite2(x, y) {
		return nil, fmt.Errorf("%w: rotated arc chord exceeds finite float64 range", ErrLimit)
	}
	u, v, norm, exponent := geometryArcRatios(x, rx, y, ry)
	exponent += chordExponent
	h := math.Ldexp(norm, exponent)
	if h > 1 {
		mx, ex := math.Frexp(rx)
		my, ey := math.Frexp(ry)
		rx, ry = math.Ldexp(mx*norm, ex+exponent), math.Ldexp(my*norm, ey+exponent)
		h = 1
		norm, exponent = 1, 0
	}
	if !finite2(rx, ry) || norm == 0 {
		return nil, fmt.Errorf("%w: arc normalization exceeds float64 range", ErrLimit)
	}
	k := math.Sqrt((1 - h) * (1 + h))
	if s.IsLargeArc == s.SweepClockwise {
		k = -k
	}
	sweep := 2 * math.Asin(h)
	if s.IsLargeArc {
		sweep = 2*math.Pi - sweep
	}
	ax, bx, ay, by := rx*cos, -ry*sin, rx*sin, ry*cos
	axes := [2][2]float64{{ax, bx}, {ay, by}}
	signs := [2]float64{1, -1}
	for axis, coefficients := range axes {
		support := fastHypot(coefficients[0], coefficients[1])
		if !finite1(support) {
			return nil, fmt.Errorf("%w: arc axis radius exceeds finite float64 range", ErrLimit)
		}
		if support == 0 {
			continue
		}
		chord, first, last := dx, start.X, s.Point.X
		if axis == 1 {
			chord, first, last = dy, start.Y, s.Point.Y
		}
		mc, ec := math.Frexp(chord)
		ms, es := math.Frexp(support)
		projection := math.Ldexp(mc/ms/norm, ec-es-exponent+chordExponent)
		projection = max(-1, min(1, projection))
		perpendicular := math.Copysign(math.Sqrt((1-projection)*(1+projection)), geometryLinearCombination(0, coefficients[1], u, -coefficients[0], v))
		midpoint := geometryHalfDifference(first, -last)
		tolerance := 32 * 0x1p-52 * min(1, sweep)
		for _, sign := range signs {
			cross := sign * math.FMA(h, perpendicular, -k*projection)
			angle := math.Atan2(cross, sign*math.FMA(h, projection, k*perpendicular))
			if !s.SweepClockwise {
				angle = -angle
			}
			if (angle < -tolerance && (sweep < math.Pi || angle+2*math.Pi > sweep+tolerance)) || angle > sweep+tolerance {
				continue
			}
			centerOffset := k * perpendicular
			value := 0.0
			if sign*centerOffset >= 0 {
				gap := (geometryProductSquare(support, h) + geometryProductSquare(support, k*projection)) / (1 + math.Abs(centerOffset))
				value = midpoint + sign*gap
			} else {
				value = geometryLinearCombination(midpoint, support, sign, -support, centerOffset)
			}
			if !finite1(value) {
				return nil, fmt.Errorf("%w: arc extrema exceed finite float64 range", ErrLimit)
			}
			p := start
			if axis == 0 {
				p.X = value
			} else {
				p.Y = value
			}
			dst = append(dst, p)
		}
	}
	return dst, nil
}

// geometryUnscaleInterval 将缩放结果转换为向外舍入的区间，保留次正规数边界
// 入参: value 缩放后的数值, exponent 缩放指数
// 返回: float64 下界, float64 上界
func geometryUnscaleInterval(value float64, exponent int) (float64, float64) {
	v := math.Ldexp(value, -exponent)
	restored := math.Ldexp(v, exponent)
	if restored > value {
		return math.Nextafter(v, math.Inf(-1)), v
	}
	if restored < value {
		return v, math.Nextafter(v, math.Inf(1))
	}
	return v, v
}

// geometryArcRatios 用独立指数计算归一化弦向量，避免半径比例运算溢出
// 入参: x 横向半弦, rx 横向半径, y 纵向半弦, ry 纵向半径
// 返回: float64 横向单位分量, float64 纵向单位分量, float64 长度尾数, int 长度指数
func geometryArcRatios(x, rx, y, ry float64) (float64, float64, float64, int) {
	mx, ex := math.Frexp(x)
	mrx, erx := math.Frexp(rx)
	my, ey := math.Frexp(y)
	mry, ery := math.Frexp(ry)
	ex, ey = ex-erx, ey-ery
	exponent := max(ex, ey)
	if x == 0 {
		exponent = ey
	} else if y == 0 {
		exponent = ex
	}
	u, v := math.Ldexp(mx/mrx, ex-exponent), math.Ldexp(my/mry, ey-exponent)
	norm := fastHypot(u, v)
	return u / norm, v / norm, norm, exponent
}

// geometryArcRotation 归约角度并保留直角的精确零值
// 入参: degrees 以度计的有限旋转角
// 返回: float64 正弦, float64 余弦
func geometryArcRotation(degrees float64) (float64, float64) {
	degrees = math.Remainder(degrees, 360)
	quadrant := math.Round(degrees / 90)
	sin, cos := math.Sincos((degrees - quadrant*90) * (math.Pi / 180))
	switch int(quadrant) {
	case 1:
		return cos, -sin
	case -1:
		return -cos, sin
	case 2, -2:
		return -sin, -cos
	default:
		return sin, cos
	}
}

// geometryHalfDifference 计算半差并规避异号大数相减溢出
// 入参: a 被减数, b 减数
// 返回: float64 半差
func geometryHalfDifference(a, b float64) float64 {
	d := a - b
	if math.IsInf(d, 0) {
		return a/2 - b/2
	}
	return d / 2
}

// geometryLinearCombination 计算含常数的二项线性组合，必要时精确消除中间溢出
// 入参: base 常数, a 第一系数, x 第一变量, b 第二系数, y 第二变量
// 返回: float64 舍入后的线性组合
func geometryLinearCombination(base, a, x, b, y float64) float64 {
	v := math.FMA(a, x, math.FMA(b, y, base))
	if finite1(v) {
		return v
	}
	r := new(big.Rat).SetFloat64(base)
	r.Add(r, new(big.Rat).Mul(new(big.Rat).SetFloat64(a), new(big.Rat).SetFloat64(x)))
	r.Add(r, new(big.Rat).Mul(new(big.Rat).SetFloat64(b), new(big.Rat).SetFloat64(y)))
	v, _ = r.Float64()
	return v
}

// geometryProductSquare 按指数分解计算平方乘积，避免中间平方下溢
// 入参: factor 乘数, value 待平方数值
// 返回: float64 factor*value*value
func geometryProductSquare(factor, value float64) float64 {
	mf, ef := math.Frexp(factor)
	mv, ev := math.Frexp(value)
	return math.Ldexp(mf*mv*mv, ef+2*ev)
}

// geometryExtremaArray 在栈数组内求贝塞尔单轴驻点，避免堆切片分配
// 入参: points 控制点, y 是否使用纵坐标
// 返回: [2]float64 导数的实根候选值, int 有效候选数量
func geometryExtremaArray(points []Point, y bool) ([2]float64, int) {
	var v [4]float64
	scale := 0.0
	for i, p := range points {
		v[i] = p.X
		if y {
			v[i] = p.Y
		}
		scale = math.Max(scale, math.Abs(v[i]))
	}
	if scale == 0 {
		return [2]float64{}, 0
	}
	for i := range points {
		v[i] /= scale
	}
	u, w := v[1]-v[0], v[2]-v[1]
	if len(points) == 3 {
		if u == w {
			return [2]float64{}, 0
		}
		return [2]float64{u / (u - w)}, 1
	}
	a, b, c := u-2*w+(v[3]-v[2]), 2*(w-u), u
	if a == 0 {
		if b == 0 {
			return [2]float64{}, 0
		}
		return [2]float64{-c / b}, 1
	}
	d := b*b - 4*a*c
	if d < 0 {
		return [2]float64{}, 0
	}
	if d == 0 {
		return [2]float64{-b / (2 * a)}, 1
	}
	q := -0.5 * (b + math.Copysign(math.Sqrt(d), b))
	return [2]float64{q / a, c / q}, 2
}

// geometryExtrema 求贝塞尔单轴驻点
// 入参: points 控制点, y 是否使用纵坐标
// 返回: []float64 导数的实根候选值
func geometryExtrema(points []Point, y bool) []float64 {
	roots, count := geometryExtremaArray(points, y)
	if count == 0 {
		return nil
	}
	out := make([]float64, count)
	copy(out, roots[:count])
	return out
}

// geometryBezier 通过de Casteljau插值计算贝塞尔曲线点
// 入参: points 二次或三次控制点, t 曲线参数
// 返回: Point 插值坐标
func geometryBezier(points []Point, t float64) Point {
	var work [4]Point
	copy(work[:], points)
	for n := len(points) - 1; n > 0; n-- {
		for i := 0; i < n; i++ {
			work[i] = Point{(1-t)*work[i].X + t*work[i+1].X, (1-t)*work[i].Y + t*work[i+1].Y}
		}
	}
	return work[0]
}

// geometryPoint 换算绝对坐标
// 入参: x 横坐标, y 纵坐标, base 基点, relative 是否使用相对坐标
// 返回: Point 绝对坐标点
func geometryPoint(x, y float64, base Point, relative bool) Point {
	if relative {
		x, y = x+base.X, y+base.Y
	}
	return Point{x, y}
}

// finite1 判断单个浮点数是否为有限实数
// 入参: a 浮点数
// 返回: bool 非NaN且非无穷时为真
func finite1(a float64) bool {
	return a-a == 0
}

// finite2 判断两个浮点数是否均为有限实数
// 入参: a/b 浮点数
// 返回: bool 均为有限实数时为真
func finite2(a, b float64) bool {
	return (a-a)+(b-b) == 0
}

// finite3 判断三个浮点数是否均为有限实数
// 入参: a/b/c 浮点数
// 返回: bool 均为有限实数时为真
func finite3(a, b, c float64) bool {
	return (a-a)+(b-b)+(c-c) == 0
}

// finite4 判断四个浮点数是否均为有限实数
// 入参: a/b/c/d 浮点数
// 返回: bool 均为有限实数时为真
func finite4(a, b, c, d float64) bool {
	return (a-a)+(b-b)+(c-c)+(d-d) == 0
}

// finite6 判断六个浮点数是否均为有限实数
// 入参: a/b/c/d/e/f 浮点数
// 返回: bool 均为有限实数时为真
func finite6(a, b, c, d, e, f float64) bool {
	return (a-a)+(b-b)+(c-c)+(d-d)+(e-e)+(f-f) == 0
}

// geometryFillEdges 按几何与设备变换将填充子路径细分展开为有向设备边，隐式闭合各填充轮廓
// 入参: g 输入几何, transform 设备变换, tolerance 正的有限误差容限, maxEdges 非负输出边数及细分预算
// 返回: []geometryEdge 有向填充边, error 非法输入、预算或数值范围错误
func geometryFillEdges(g *Geometry, transform Matrix, tolerance float64, maxEdges int) ([]geometryEdge, error) {
	if g == nil || !finite1(tolerance) || tolerance <= 0 || maxEdges < 0 {
		return nil, fmt.Errorf("%w: invalid fill geometry or flattening parameters", ErrInvalid)
	}
	if g.FillRule != GeometryEvenOdd && g.FillRule != GeometryNonZero {
		return nil, fmt.Errorf("%w: invalid geometry fill rule", ErrInvalid)
	}
	if !geometryFillMatrixFinite(transform) || (g.Transform != nil && !geometryFillMatrixFinite(*g.Transform)) {
		return nil, fmt.Errorf("%w: non-finite fill transform", ErrInvalid)
	}
	if g.Transform != nil {
		transform = strokePathCompose(transform, *g.Transform)
		if !geometryFillMatrixFinite(transform) {
			return nil, fmt.Errorf("%w: fill transform composition overflow", ErrLimit)
		}
	}
	for _, figure := range g.Figures {
		if !finite2(figure.StartPoint.X, figure.StartPoint.Y) {
			return nil, fmt.Errorf("%w: non-finite fill start point", ErrInvalid)
		}
		for _, segment := range figure.Segments {
			if err := geometryFillValidateSegment(segment); err != nil {
				return nil, err
			}
		}
	}
	b := geometryFillBuilder{tolerance: tolerance, maxEdges: maxEdges}
	for _, figure := range g.Figures {
		if !figure.IsFilled {
			continue
		}
		start, err := geometryFillPoint(transform, figure.StartPoint)
		if err != nil {
			return nil, err
		}
		current, device := figure.StartPoint, start
		for _, segment := range figure.Segments {
			end, err := geometryFillPoint(transform, segment.Point)
			if err != nil {
				return nil, err
			}
			switch segment.Kind {
			case GeometryLine:
				err = b.edge(device, end)
			case GeometryQuadratic, GeometryCubic:
				var points [4]Point
				points[0] = device
				points[1], err = geometryFillPoint(transform, segment.Control1)
				n := 3
				if err == nil && segment.Kind == GeometryCubic {
					points[2], err = geometryFillPoint(transform, segment.Control2)
					n = 4
				}
				points[n-1] = end
				if err == nil {
					err = b.bezier(points, n, 0)
				}
			case GeometryArc:
				err = b.arc(current, segment, transform, device, end)
			}
			if err != nil {
				return nil, err
			}
			current, device = segment.Point, end
		}
		if err := b.edge(device, start); err != nil {
			return nil, err
		}
	}
	return b.edges, nil
}

// geometryFillMatrixFinite 检查仿射系数，不要求矩阵可逆
// 入参: m 待检查矩阵
// 返回: bool 系数是否均为有限值
func geometryFillMatrixFinite(m Matrix) bool {
	return finite6(m.A, m.B, m.C, m.D, m.E, m.F)
}

// geometryFillValidateSegment 检查线段枚举及其有效参数，不解释未使用的控制点字段
// 入参: s 待检查线段
// 返回: error 非法线段错误
func geometryFillValidateSegment(s GeometrySegment) error {
	valid := finite2(s.Point.X, s.Point.Y)
	switch s.Kind {
	case GeometryLine:
	case GeometryQuadratic:
		valid = valid && finite2(s.Control1.X, s.Control1.Y)
	case GeometryCubic:
		valid = valid && finite4(s.Control1.X, s.Control1.Y, s.Control2.X, s.Control2.Y)
	case GeometryArc:
		valid = valid && finite3(s.RadiusX, s.RadiusY, s.RotationAngle) && s.RadiusX >= 0 && s.RadiusY >= 0
	default:
		valid = false
	}
	if !valid {
		return fmt.Errorf("%w: invalid fill segment", ErrInvalid)
	}
	return nil
}

// geometryFillPoint 计算设备坐标并检测结果溢出，允许有限乘积间的精确抵消
// 入参: m 有限仿射矩阵, p 有限坐标
// 返回: Point 设备坐标, error 超出浮点表示范围的错误
func geometryFillPoint(m Matrix, p Point) (Point, error) {
	q := Point{geometryLinearCombination(m.E, m.A, p.X, m.C, p.Y), geometryLinearCombination(m.F, m.B, p.X, m.D, p.Y)}
	if !finite2(q.X, q.Y) {
		return Point{}, fmt.Errorf("%w: fill coordinate overflow", ErrLimit)
	}
	return q, nil
}

// geometryFillArcPoint 以相对角求设备空间弧点，避免直接计算cos(angle)-1的消减误差
// 入参: start 设备起点, p 径向向量, q 切向向量, angle 相对参数角
// 返回: Point 弧点, error 超出数值范围的错误
func geometryFillArcPoint(start, p, q Point, angle float64) (Point, error) {
	s := math.Sin(angle / 2)
	return geometryFillPoint(Matrix{A: p.X, B: p.Y, C: q.X, D: q.Y, E: start.X, F: start.Y}, Point{-2 * s * s, math.Sin(angle)})
}

// parseGeometryElementLimited 复用只读轮廓但始终重新解析变换，避免跨页资源绑定串用
// 入参: node 几何节点, resolveMatrix 当前作用域矩阵解析器, resource 是否为定义, charge 容量回调, shared 同源已校验轮廓
// 返回: *Geometry 独立外壳及局部变换, error 校验、预算或取消错误
func parseGeometryElementLimited(node *xmlElement, resolveMatrix func(string) (Matrix, error), resource bool, charge func(int, int) error, shared *Geometry) (*Geometry, error) {
	if node.Name.Space != xpsNamespace && node.Name.Space != openXPSNamespace {
		return nil, fmt.Errorf("%w: invalid geometry element namespace", ErrInvalid)
	}
	ns := node.Name.Space
	if node.Name.Local != "PathGeometry" {
		return nil, fmt.Errorf("%w: expected {%s}PathGeometry", ErrInvalid, ns)
	}
	if !xmlWhitespace(node.Text) {
		return nil, fmt.Errorf("%w: unexpected text in PathGeometry", ErrInvalid)
	}
	keyNS := ns + "/resourcedictionary-key"
	var mask uint32
	var figures, fillRule, transform string
	for i, attr := range node.Attr {
		if attr.Name.Space == xmlnsNamespace {
			if geometryXMLHasDuplicateXMLNS(node.Attr, i, attr.Name) {
				return nil, fmt.Errorf("%w: duplicate attribute %s", ErrInvalid, attr.Name.Local)
			}
			continue
		}
		if attr.Name.Space == "" && attr.Name.Local == "xmlns" {
			if mask&geomAttrDefaultXMLNS != 0 {
				return nil, fmt.Errorf("%w: duplicate attribute xmlns", ErrInvalid)
			}
			mask |= geomAttrDefaultXMLNS
			continue
		}
		if resource && attr.Name.Space == keyNS && attr.Name.Local == "Key" {
			if mask&geomAttrKey != 0 {
				return nil, fmt.Errorf("%w: duplicate attribute Key", ErrInvalid)
			}
			if !fixedNamePattern(attr.Value) {
				return nil, fmt.Errorf("%w: invalid resource key %q", ErrInvalid, attr.Value)
			}
			mask |= geomAttrKey
			continue
		}
		if attr.Name.Space != "" {
			return nil, fmt.Errorf("%w: unexpected attribute {%s}%s on PathGeometry", ErrInvalid, attr.Name.Space, attr.Name.Local)
		}
		switch attr.Name.Local {
		case "Figures":
			if mask&geomAttrFigures != 0 {
				return nil, fmt.Errorf("%w: duplicate attribute Figures", ErrInvalid)
			}
			mask |= geomAttrFigures
			figures = attr.Value
		case "FillRule":
			if mask&geomAttrFillRule != 0 {
				return nil, fmt.Errorf("%w: duplicate attribute FillRule", ErrInvalid)
			}
			mask |= geomAttrFillRule
			fillRule = attr.Value
		case "Transform":
			if mask&geomAttrTransform != 0 {
				return nil, fmt.Errorf("%w: duplicate attribute Transform", ErrInvalid)
			}
			mask |= geomAttrTransform
			transform = attr.Value
		default:
			return nil, fmt.Errorf("%w: unexpected attribute {}%s on PathGeometry", ErrInvalid, attr.Name.Local)
		}
	}
	if resource && mask&geomAttrKey == 0 {
		return nil, fmt.Errorf("%w: dictionary geometry requires a resource key", ErrInvalid)
	}
	g := &Geometry{}
	if shared != nil {
		g.Figures = shared.Figures
	}
	if mask&geomAttrFillRule != 0 {
		switch fillRule {
		case "EvenOdd":
		case "NonZero":
			g.FillRule = GeometryNonZero
		default:
			return nil, fmt.Errorf("%w: invalid FillRule %q", ErrInvalid, fillRule)
		}
	}
	hasFigures := mask&geomAttrFigures != 0
	hasTransform := mask&geomAttrTransform != 0
	for i, child := range node.Children {
		if child.Name.Space == ns && child.Name.Local == "PathGeometry.Transform" {
			if i != 0 || hasTransform {
				return nil, fmt.Errorf("%w: Transform must occur once before figures", ErrInvalid)
			}
			if err := geometryXMLNoAttributes(child, ns, "PathGeometry.Transform"); err != nil {
				return nil, err
			}
			if len(child.Children) != 1 {
				return nil, fmt.Errorf("%w: Transform requires one MatrixTransform", ErrInvalid)
			}
			matrix := child.Children[0]
			value, err := geometryXMLMatrixAttr(matrix, ns, false)
			if err != nil {
				return nil, err
			}
			if len(matrix.Children) != 0 {
				return nil, fmt.Errorf("%w: MatrixTransform cannot contain children", ErrInvalid)
			}
			m, err := ParseMatrix(value)
			if err != nil {
				return nil, fmt.Errorf("Matrix: %w", err)
			}
			g.Transform = &m
			continue
		}
		if hasFigures {
			return nil, fmt.Errorf("%w: Figures cannot be combined with child figures", ErrInvalid)
		}
		if shared != nil {
			continue
		}
		figure, err := geometryXMLFigureLimited(child, ns, charge)
		if err != nil {
			return nil, err
		}
		g.Figures = append(g.Figures, figure)
	}
	if hasFigures && shared == nil {
		if strings.HasPrefix(strings.TrimLeft(figures, " \t\r\n"), "F") {
			return nil, fmt.Errorf("%w: Figures cannot specify F0 or F1", ErrInvalid)
		}
		parsed, err := parseGeometryLimited(figures, charge)
		if err != nil {
			return nil, fmt.Errorf("Figures: %w", err)
		}
		g.Figures = parsed.Figures
	}
	if hasTransform {
		m, err := geometryXMLTransform(transform, resolveMatrix)
		if err != nil {
			return nil, fmt.Errorf("Transform: %w", err)
		}
		g.Transform = &m
	}
	return g, nil
}

// geometryXMLFigureLimited 在展开子路径前计费，多段元素沿用同一累计预算
// 入参: node 子路径节点, ns 文档命名空间, charge 容量回调
// 返回: GeometryFigure 子路径, error 校验、预算或取消错误
func geometryXMLFigureLimited(node *xmlElement, ns string, charge func(int, int) error) (GeometryFigure, error) {
	if charge != nil {
		if err := charge(1, 0); err != nil {
			return GeometryFigure{}, err
		}
	}
	if node.Name != (xml.Name{Space: ns, Local: "PathFigure"}) {
		return GeometryFigure{}, fmt.Errorf("%w: expected {%s}PathFigure", ErrInvalid, ns)
	}
	if !xmlWhitespace(node.Text) {
		return GeometryFigure{}, fmt.Errorf("%w: unexpected text in PathFigure", ErrInvalid)
	}
	var mask uint32
	var startPoint, isClosedText, isFilledText string
	for i, attr := range node.Attr {
		if attr.Name.Space == xmlnsNamespace {
			if geometryXMLHasDuplicateXMLNS(node.Attr, i, attr.Name) {
				return GeometryFigure{}, fmt.Errorf("%w: duplicate attribute %s", ErrInvalid, attr.Name.Local)
			}
			continue
		}
		if attr.Name.Space == "" && attr.Name.Local == "xmlns" {
			if mask&figAttrDefaultXMLNS != 0 {
				return GeometryFigure{}, fmt.Errorf("%w: duplicate attribute xmlns", ErrInvalid)
			}
			mask |= figAttrDefaultXMLNS
			continue
		}
		if attr.Name.Space != "" {
			return GeometryFigure{}, fmt.Errorf("%w: unexpected attribute {%s}%s on PathFigure", ErrInvalid, attr.Name.Space, attr.Name.Local)
		}
		switch attr.Name.Local {
		case "StartPoint":
			if mask&figAttrStartPoint != 0 {
				return GeometryFigure{}, fmt.Errorf("%w: duplicate attribute StartPoint", ErrInvalid)
			}
			mask |= figAttrStartPoint
			startPoint = attr.Value
		case "IsClosed":
			if mask&figAttrIsClosed != 0 {
				return GeometryFigure{}, fmt.Errorf("%w: duplicate attribute IsClosed", ErrInvalid)
			}
			mask |= figAttrIsClosed
			isClosedText = attr.Value
		case "IsFilled":
			if mask&figAttrIsFilled != 0 {
				return GeometryFigure{}, fmt.Errorf("%w: duplicate attribute IsFilled", ErrInvalid)
			}
			mask |= figAttrIsFilled
			isFilledText = attr.Value
		default:
			return GeometryFigure{}, fmt.Errorf("%w: unexpected attribute {}%s on PathFigure", ErrInvalid, attr.Name.Local)
		}
	}
	if mask&figAttrStartPoint == 0 {
		return GeometryFigure{}, fmt.Errorf("%w: missing StartPoint", ErrInvalid)
	}
	points, err := geometryXMLPoints(startPoint, true, false)
	if err != nil {
		return GeometryFigure{}, fmt.Errorf("StartPoint: %w", err)
	}
	f := GeometryFigure{StartPoint: points[0], IsFilled: true}
	if f.IsClosed, err = geometryXMLParseBool(isClosedText, mask&figAttrIsClosed != 0, "IsClosed", false); err != nil {
		return GeometryFigure{}, err
	}
	if f.IsFilled, err = geometryXMLParseBool(isFilledText, mask&figAttrIsFilled != 0, "IsFilled", true); err != nil {
		return GeometryFigure{}, err
	}
	if len(node.Children) == 0 {
		return GeometryFigure{}, fmt.Errorf("%w: PathFigure requires at least one segment", ErrInvalid)
	}
	for _, child := range node.Children {
		segments, err := geometryXMLSegmentsLimited(child, ns, charge)
		if err != nil {
			return GeometryFigure{}, err
		}
		f.Segments = append(f.Segments, segments...)
	}
	return f, nil
}

// geometryXMLSegmentsLimited 在点数组及语义段分配前检查容量，避免先展开大型Points
// 入参: node 段节点, ns 文档命名空间, charge 容量回调
// 返回: []GeometrySegment 规范化段, error 校验、预算或取消错误
func geometryXMLSegmentsLimited(node *xmlElement, ns string, charge func(int, int) error) ([]GeometrySegment, error) {
	name := node.Name.Local
	stride, kind := 1, GeometryLine
	isArc := false
	switch name {
	case "PolyLineSegment":
	case "PolyBezierSegment":
		stride, kind = 3, GeometryCubic
	case "PolyQuadraticBezierSegment":
		stride, kind = 2, GeometryQuadratic
	case "ArcSegment":
		isArc = true
	default:
		return nil, fmt.Errorf("%w: unknown XPS segment %s", ErrInvalid, name)
	}
	if node.Name.Space != ns {
		return nil, fmt.Errorf("%w: expected {%s}%s", ErrInvalid, ns, name)
	}
	if !xmlWhitespace(node.Text) {
		return nil, fmt.Errorf("%w: unexpected text in %s", ErrInvalid, name)
	}
	var mask uint32
	var pointsText, isStrokedText, arcPoint, arcSize, arcRotation, arcLarge, arcSweep string
	for i, attr := range node.Attr {
		if attr.Name.Space == xmlnsNamespace {
			if geometryXMLHasDuplicateXMLNS(node.Attr, i, attr.Name) {
				return nil, fmt.Errorf("%w: duplicate attribute %s", ErrInvalid, attr.Name.Local)
			}
			continue
		}
		if attr.Name.Space == "" && attr.Name.Local == "xmlns" {
			if mask&segAttrDefaultXMLNS != 0 {
				return nil, fmt.Errorf("%w: duplicate attribute xmlns", ErrInvalid)
			}
			mask |= segAttrDefaultXMLNS
			continue
		}
		if attr.Name.Space != "" {
			return nil, fmt.Errorf("%w: unexpected attribute {%s}%s on %s", ErrInvalid, attr.Name.Space, attr.Name.Local, name)
		}
		if isArc {
			switch attr.Name.Local {
			case "Point":
				if mask&segAttrPoint != 0 {
					return nil, fmt.Errorf("%w: duplicate attribute Point", ErrInvalid)
				}
				mask |= segAttrPoint
				arcPoint = attr.Value
			case "Size":
				if mask&segAttrSize != 0 {
					return nil, fmt.Errorf("%w: duplicate attribute Size", ErrInvalid)
				}
				mask |= segAttrSize
				arcSize = attr.Value
			case "RotationAngle":
				if mask&segAttrRotationAngle != 0 {
					return nil, fmt.Errorf("%w: duplicate attribute RotationAngle", ErrInvalid)
				}
				mask |= segAttrRotationAngle
				arcRotation = attr.Value
			case "IsLargeArc":
				if mask&segAttrIsLargeArc != 0 {
					return nil, fmt.Errorf("%w: duplicate attribute IsLargeArc", ErrInvalid)
				}
				mask |= segAttrIsLargeArc
				arcLarge = attr.Value
			case "SweepDirection":
				if mask&segAttrSweepDirection != 0 {
					return nil, fmt.Errorf("%w: duplicate attribute SweepDirection", ErrInvalid)
				}
				mask |= segAttrSweepDirection
				arcSweep = attr.Value
			case "IsStroked":
				if mask&segAttrIsStroked != 0 {
					return nil, fmt.Errorf("%w: duplicate attribute IsStroked", ErrInvalid)
				}
				mask |= segAttrIsStroked
				isStrokedText = attr.Value
			default:
				return nil, fmt.Errorf("%w: unexpected attribute {}%s on %s", ErrInvalid, attr.Name.Local, name)
			}
		} else {
			switch attr.Name.Local {
			case "Points":
				if mask&segAttrPoints != 0 {
					return nil, fmt.Errorf("%w: duplicate attribute Points", ErrInvalid)
				}
				mask |= segAttrPoints
				pointsText = attr.Value
			case "IsStroked":
				if mask&segAttrIsStroked != 0 {
					return nil, fmt.Errorf("%w: duplicate attribute IsStroked", ErrInvalid)
				}
				mask |= segAttrIsStroked
				isStrokedText = attr.Value
			default:
				return nil, fmt.Errorf("%w: unexpected attribute {}%s on %s", ErrInvalid, attr.Name.Local, name)
			}
		}
	}
	if len(node.Children) != 0 {
		return nil, fmt.Errorf("%w: %s cannot contain children", ErrInvalid, name)
	}
	stroked, err := geometryXMLParseBool(isStrokedText, mask&segAttrIsStroked != 0, "IsStroked", true)
	if err != nil {
		return nil, err
	}
	if isArc {
		if charge != nil {
			if err := charge(0, 1); err != nil {
				return nil, err
			}
		}
		if mask&segAttrPoint == 0 {
			return nil, fmt.Errorf("%w: missing Point", ErrInvalid)
		}
		if mask&segAttrSize == 0 {
			return nil, fmt.Errorf("%w: missing Size", ErrInvalid)
		}
		if mask&segAttrRotationAngle == 0 {
			return nil, fmt.Errorf("%w: missing RotationAngle", ErrInvalid)
		}
		if mask&segAttrIsLargeArc == 0 {
			return nil, fmt.Errorf("%w: missing IsLargeArc", ErrInvalid)
		}
		if mask&segAttrSweepDirection == 0 {
			return nil, fmt.Errorf("%w: missing SweepDirection", ErrInvalid)
		}
		end, err := geometryXMLPoints(arcPoint, true, false)
		if err != nil {
			return nil, fmt.Errorf("Point: %w", err)
		}
		size, err := geometryXMLPoints(arcSize, true, true)
		if err != nil {
			return nil, fmt.Errorf("Size: %w", err)
		}
		rotation, err := xmlNumber(arcRotation)
		if err != nil {
			return nil, fmt.Errorf("RotationAngle: %w", err)
		}
		large, err := geometryXMLParseBool(arcLarge, true, "IsLargeArc", false)
		if err != nil {
			return nil, err
		}
		if arcSweep != "Clockwise" && arcSweep != "Counterclockwise" {
			return nil, fmt.Errorf("%w: invalid SweepDirection %q", ErrInvalid, arcSweep)
		}
		return []GeometrySegment{{Kind: GeometryArc, Point: end[0], RadiusX: size[0].X, RadiusY: size[0].Y,
			RotationAngle: rotation, IsLargeArc: large, SweepClockwise: arcSweep == "Clockwise", IsStroked: stroked}}, nil
	}
	if mask&segAttrPoints == 0 {
		return nil, fmt.Errorf("%w: missing Points", ErrInvalid)
	}
	var pointCharge func(int) error
	if charge != nil {
		pointCharge = func(index int) error {
			if index%stride == 0 {
				return charge(0, 1)
			}
			return nil
		}
	}
	points, err := geometryXMLPointsLimited(pointsText, false, false, pointCharge)
	if err != nil {
		return nil, fmt.Errorf("Points: %w", err)
	}
	if len(points)%stride != 0 {
		return nil, fmt.Errorf("%w: %s point count must be a multiple of %d", ErrInvalid, name, stride)
	}
	segments := make([]GeometrySegment, 0, len(points)/stride)
	for i := 0; i < len(points); i += stride {
		s := GeometrySegment{Kind: kind, Point: points[i+stride-1], IsStroked: stroked}
		if stride > 1 {
			s.Control1 = points[i]
		}
		if stride == 3 {
			s.Control2 = points[i+1]
		}
		segments = append(segments, s)
	}
	return segments, nil
}

// geometryXMLHasDuplicateXMLNS 零分配检查属性列表前缀中是否存在同名xmlns前缀声明
// 入参: attrs 完整属性切片, idx 当前属性索引, name 当前xmlns属性限定名
// 返回: bool 是否重复声明
func geometryXMLHasDuplicateXMLNS(attrs []xml.Attr, idx int, name xml.Name) bool {
	for j := range idx {
		if attrs[j].Name == name {
			return true
		}
	}
	return false
}

// geometryXMLNoAttributes 零分配校验仅允许命名空间声明且不含非空白文本的元素
// 入参: node 目标元素, ns 预期命名空间, name 预期本地名
// 返回: error 元素名、文本或非法属性错误
func geometryXMLNoAttributes(node *xmlElement, ns, name string) error {
	if node.Name != (xml.Name{Space: ns, Local: name}) {
		return fmt.Errorf("%w: expected {%s}%s", ErrInvalid, ns, name)
	}
	if !xmlWhitespace(node.Text) {
		return fmt.Errorf("%w: unexpected text in %s", ErrInvalid, name)
	}
	hasDefaultXMLNS := false
	for i, attr := range node.Attr {
		if attr.Name.Space == xmlnsNamespace {
			if geometryXMLHasDuplicateXMLNS(node.Attr, i, attr.Name) {
				return fmt.Errorf("%w: duplicate attribute %s", ErrInvalid, attr.Name.Local)
			}
			continue
		}
		if attr.Name.Space == "" && attr.Name.Local == "xmlns" {
			if hasDefaultXMLNS {
				return fmt.Errorf("%w: duplicate attribute xmlns", ErrInvalid)
			}
			hasDefaultXMLNS = true
			continue
		}
		return fmt.Errorf("%w: unexpected attribute {%s}%s on %s", ErrInvalid, attr.Name.Space, attr.Name.Local, name)
	}
	return nil
}

// geometryXMLMatrixAttr 零分配校验MatrixTransform元素属性并返回必需的Matrix属性文本
// 入参: node 矩阵元素, ns 预期命名空间, resource 是否要求资源键
// 返回: string Matrix属性原文, error 结构、属性或缺失错误
func geometryXMLMatrixAttr(node *xmlElement, ns string, resource bool) (string, error) {
	if node.Name != (xml.Name{Space: ns, Local: "MatrixTransform"}) {
		return "", fmt.Errorf("%w: expected {%s}MatrixTransform", ErrInvalid, ns)
	}
	if !xmlWhitespace(node.Text) {
		return "", fmt.Errorf("%w: unexpected text in MatrixTransform", ErrInvalid)
	}
	keyNS := ns + "/resourcedictionary-key"
	var mask uint32
	var matrixText string
	for i, attr := range node.Attr {
		if attr.Name.Space == xmlnsNamespace {
			if geometryXMLHasDuplicateXMLNS(node.Attr, i, attr.Name) {
				return "", fmt.Errorf("%w: duplicate attribute %s", ErrInvalid, attr.Name.Local)
			}
			continue
		}
		if attr.Name.Space == "" && attr.Name.Local == "xmlns" {
			if mask&1 != 0 {
				return "", fmt.Errorf("%w: duplicate attribute xmlns", ErrInvalid)
			}
			mask |= 1
			continue
		}
		if resource && attr.Name.Space == keyNS && attr.Name.Local == "Key" {
			if mask&2 != 0 {
				return "", fmt.Errorf("%w: duplicate attribute Key", ErrInvalid)
			}
			if !fixedNamePattern(attr.Value) {
				return "", fmt.Errorf("%w: invalid resource key %q", ErrInvalid, attr.Value)
			}
			mask |= 2
			continue
		}
		if attr.Name.Space == "" && attr.Name.Local == "Matrix" {
			if mask&4 != 0 {
				return "", fmt.Errorf("%w: duplicate attribute Matrix", ErrInvalid)
			}
			mask |= 4
			matrixText = attr.Value
			continue
		}
		return "", fmt.Errorf("%w: unexpected attribute {%s}%s on MatrixTransform", ErrInvalid, attr.Name.Space, attr.Name.Local)
	}
	if resource && mask&2 == 0 {
		return "", fmt.Errorf("%w: dictionary geometry requires a resource key", ErrInvalid)
	}
	if mask&4 == 0 {
		return "", fmt.Errorf("%w: missing Matrix", ErrInvalid)
	}
	return matrixText, nil
}

// geometryXMLParseBool 按ST_Boolean解析可选布尔属性文本，禁止数字布尔值
// 入参: value 属性原文, present 属性是否显式出现, name 属性名, fallback 缺省值
// 返回: bool 属性值, error 词法错误
func geometryXMLParseBool(value string, present bool, name string, fallback bool) (bool, error) {
	if !present {
		return fallback, nil
	}
	switch strings.Trim(value, " \t\r\n") {
	case "true":
		return true, nil
	case "false":
		return false, nil
	default:
		return false, fmt.Errorf("%w: invalid %s boolean %q", ErrInvalid, name, value)
	}
}

// geometryXMLPoints 解析点或非空点集合，使用标准逗号及XML空白分隔
// 入参: text 属性文本, single 是否仅允许一个点, nonnegative 是否采用禁止负号的ST_PointGE0
// 返回: []Point 坐标集合, error 错误信息
func geometryXMLPoints(text string, single, nonnegative bool) ([]Point, error) {
	return geometryXMLPointsLimited(text, single, nonnegative, nil)
}

// geometryXMLPointsLimited 共用点词法解析，允许调用方在每个点追加前检查累计容量
// 入参: text 点文本, single 是否单点, nonnegative 是否非负, charge 零基点序号计费回调
// 返回: []Point 坐标集合, error 语法、预算或取消错误
func geometryXMLPointsLimited(text string, single, nonnegative bool, charge func(int) error) ([]Point, error) {
	p := geometryScanner{text: text}
	p.space()
	var points []Point
	for p.err == nil {
		var v [2]float64
		for i := range v {
			if i != 0 {
				p.separator(',')
			}
			if nonnegative && p.peek() == '-' {
				p.fail("ST_PointGE0 does not allow a negative sign")
			}
			v[i] = p.number()
		}
		if p.err != nil {
			break
		}
		if charge != nil {
			if err := charge(len(points)); err != nil {
				return nil, err
			}
		}
		points = append(points, Point{v[0], v[1]})
		space := p.space()
		if p.pos == len(text) {
			return points, nil
		}
		if single {
			p.fail("expected exactly one point")
		} else if !space {
			p.fail("expected whitespace between points")
		}
	}
	return nil, p.err
}

// geometryXMLTransform 解析矩阵属性或将合法资源键交给作用域解析器
// 入参: text 变换属性文本, resolve 资源解析回调
// 返回: Matrix 有限系数矩阵, error 错误信息
func geometryXMLTransform(text string, resolve func(string) (Matrix, error)) (Matrix, error) {
	trimmed := strings.TrimLeft(text, " \t\r\n")
	if !strings.HasPrefix(trimmed, "{") {
		return ParseMatrix(text)
	}
	p := geometryScanner{text: strings.TrimRight(trimmed, " \t\r\n")}
	const prefix = "{StaticResource"
	if !strings.HasPrefix(p.text, prefix) || !strings.HasSuffix(p.text, "}") {
		return Matrix{}, fmt.Errorf("%w: invalid matrix resource reference", ErrInvalid)
	}
	p.pos = len(prefix)
	if !p.space() || p.pos >= len(p.text)-1 {
		return Matrix{}, fmt.Errorf("%w: missing matrix resource key", ErrInvalid)
	}
	key := p.text[p.pos : len(p.text)-1]
	if !fixedNamePattern(key) {
		return Matrix{}, fmt.Errorf("%w: invalid matrix resource key %q", ErrInvalid, key)
	}
	if resolve == nil {
		return Matrix{}, fmt.Errorf("%w: matrix resource %q requires a resource scope", ErrUnsupported, key)
	}
	m, err := resolve(key)
	if err != nil {
		return Matrix{}, err
	}
	if !geometryFillMatrixFinite(m) {
		return Matrix{}, fmt.Errorf("%w: non-finite matrix resource %q", ErrInvalid, key)
	}
	return m, nil
}

// String 返回阅读顺序的可读名称
// 返回: string 阅读顺序名称
func (o ReadingOrder) String() string {
	switch o {
	case ReadingPage:
		return "page"
	case ReadingStory:
		return "story"
	default:
		return "unknown"
	}
}

// Content 读取固定文档的绑定内容和阅读顺序，出错或取消时不返回部分结果
// 调用期间保持阅读器读锁，Context在各处理步骤间检查取消状态
// 入参: ctx 取消Context，nil采用Background, docIndex 零基固定文档序号, options 内容参数，nil采用默认值
// 返回: *DocumentContent 独立内容结果, error 读取、关联、预算或取消错误
func (r *Reader) Content(ctx context.Context, docIndex int, options *ContentOptions) (*DocumentContent, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	configuration, err := contentConfiguration(options)
	if err != nil {
		return nil, err
	}
	return r.readContent(ctx, docIndex, configuration)
}

// Text 按指定阅读顺序连接Glyphs声明的Unicode文字，跳过合法省略UnicodeString的字形元素
// 入参: ctx 取消Context，nil采用Background, docIndex 零基固定文档序号, options 内容参数，nil采用默认值
// 返回: string 完整声明文字，失败时为空字符串, error 读取、预算或取消错误
func (r *Reader) Text(ctx context.Context, docIndex int, options *ContentOptions) (string, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return "", err
	}
	defer r.mu.RUnlock()
	configuration, err := contentConfiguration(options)
	if err != nil {
		return "", err
	}
	configuration.ResolveGlyphs = false
	view, flush := r.bufferedWarningView()
	content, err := view.readContent(ctx, docIndex, configuration)
	if err != nil {
		return "", err
	}
	var text strings.Builder
	remaining := configuration.Limits.MaxBytes
	for _, item := range content.Items {
		if err := checkContext(ctx); err != nil {
			return "", err
		}
		if glyphs, ok := item.Element.(*Glyphs); ok {
			if _, present := glyphs.source.attribute("UnicodeString"); !present {
				continue
			}
			if int64(len(glyphs.Text)) > remaining || len(glyphs.Text) > int(^uint(0)>>1)-text.Len() {
				return "", fmt.Errorf("%w: content text byte budget", ErrLimit)
			}
			remaining -= int64(len(glyphs.Text))
			text.WriteString(glyphs.Text)
		}
	}
	if err := checkContext(ctx); err != nil {
		return "", err
	}
	flush()
	return text.String(), nil
}

// readContent 在调用方持有阅读器读锁时构建绑定内容和阅读顺序
// 入参: ctx 取消Context, index 零基固定文档序号, configuration 已校验的内容参数
// 返回: *DocumentContent 独立内容结果, error 读取、关联、预算或取消错误
func (r *Reader) readContent(ctx context.Context, index int, configuration ContentOptions) (*DocumentContent, error) {
	if index < 0 || index >= len(r.documents) {
		return nil, fmt.Errorf("%w: document index out of range: %d", ErrInvalid, index)
	}
	g := contentGraph{document: r.documents[index], options: configuration, context: ctx, bytes: configuration.Limits.MaxBytes, nodes: configuration.Limits.MaxNodes, work: configuration.Limits.MaxWork, glyphs: configuration.Limits.MaxGlyphs}
	collect, flush := newWarningBuffer(r.warning)
	pkg := *r.pkg
	pkg.beforeRead = g.readAllowance
	pkg.warning = collect
	g.reader = &Reader{pkg: &pkg, format: r.format, limits: r.limits, warning: collect, sequence: r.sequence, documents: r.documents, pages: r.pages, fixedXML: r.fixedXML}
	if err := g.charge(0); err != nil {
		return nil, err
	}
	structure, err := g.reader.readDocumentStructureContext(g.context, index)
	if err != nil {
		return nil, err
	}
	g.structure, g.result.Part = structure, g.document.Part
	first := 0
	for _, document := range r.documents[:index] {
		first += len(document.Pages)
	}
	for local := range len(g.document.Pages) {
		if err := g.loadPage(first + local); err != nil {
			return nil, err
		}
	}
	if err := g.bindStories(); err != nil {
		return nil, err
	}
	if err := g.readingOrder(); err != nil {
		return nil, err
	}
	if configuration.ResolveGlyphs {
		if err := g.positionGlyphs(); err != nil {
			return nil, err
		}
	}
	if err := g.charge(0); err != nil {
		return nil, err
	}
	flush()
	return &g.result, nil
}

// String 返回几何填充规则的名称
// 返回: string 填充规则名称
func (r GeometryFillRule) String() string {
	switch r {
	case GeometryEvenOdd:
		return "EvenOdd"
	case GeometryNonZero:
		return "NonZero"
	default:
		return fmt.Sprintf("GeometryFillRule(%d)", r)
	}
}

// String 返回几何线段类别的名称
// 返回: string 线段类别名称
func (k GeometrySegmentKind) String() string {
	switch k {
	case GeometryLine:
		return "Line"
	case GeometryCubic:
		return "Cubic"
	case GeometryQuadratic:
		return "Quadratic"
	case GeometryArc:
		return "Arc"
	default:
		return fmt.Sprintf("GeometrySegmentKind(%d)", k)
	}
}

// Transform 变换坐标
// 入参: p 待变换的点
// 返回: Point 变换后的坐标
func (m Matrix) Transform(p Point) Point {
	return Point{m.A*p.X + m.C*p.Y + m.E, m.B*p.X + m.D*p.Y + m.F}
}

// Mul 组合仿射矩阵，先应用n再应用m
// 入参: n 右乘矩阵
// 返回: Matrix 乘积m*n
func (m Matrix) Mul(n Matrix) Matrix {
	return Matrix{
		A: m.A*n.A + m.C*n.B,
		B: m.B*n.A + m.D*n.B,
		C: m.A*n.C + m.C*n.D,
		D: m.B*n.C + m.D*n.D,
		E: m.A*n.E + m.C*n.F + m.E,
		F: m.B*n.E + m.D*n.F + m.F,
	}
}

// Inverse 求逆矩阵，拒绝非有限、奇异及逆矩阵超出浮点范围的输入
// 返回: Matrix 逆矩阵, error 错误信息
func (m Matrix) Inverse() (Matrix, error) {
	if !geometryFillMatrixFinite(m) {
		return Matrix{}, fmt.Errorf("%w: matrix contains non-finite coefficients", ErrInvalid)
	}
	sx, sy := math.Max(math.Abs(m.A), math.Abs(m.B)), math.Max(math.Abs(m.C), math.Abs(m.D))
	if sx == 0 || sy == 0 {
		return Matrix{}, fmt.Errorf("%w: singular matrix", ErrInvalid)
	}
	a, b, c, d := m.A/sx, m.B/sx, m.C/sy, m.D/sy
	if (a == 0 && m.A != 0) || (b == 0 && m.B != 0) || (c == 0 && m.C != 0) || (d == 0 && m.D != 0) {
		return geometryExactInverse(m)
	}
	p, q := a*d, b*c
	det := (p - q) + (math.FMA(a, d, -p) - math.FMA(b, c, -q))
	if det == 0 {
		return geometryExactInverse(m)
	}
	n := Matrix{A: (d / det) / sx, B: (-b / det) / sy, C: (-c / det) / sx, D: (a / det) / sy}
	n.E, n.F = -(n.A*m.E + n.C*m.F), -(n.B*m.E + n.D*m.F)
	if !finite6(n.A, n.B, n.C, n.D, n.E, n.F) {
		return geometryExactInverse(m)
	}
	return n, nil
}

// Error 格式化语法错误
// 返回: string 包含字节偏移和原因的错误文本
func (e *GeometrySyntaxError) Error() string {
	if e == nil {
		return "<nil>"
	}
	return fmt.Sprintf("geometry syntax at byte %d: %s", e.Offset, e.Message)
}

// Unwrap 返回语法错误分类
// 返回: error 文档无效错误
func (e *GeometrySyntaxError) Unwrap() error {
	if e == nil {
		return nil
	}
	return ErrInvalid
}

// Bounds 计算直线、贝塞尔曲线、椭圆弧及孤立起点的局部轴对齐边界，空几何返回零矩形
// 不应用Transform也不计描边宽度，超出浮点表示范围返回ErrLimit
// 返回: Rect 几何边界, error 错误信息
func (g *Geometry) Bounds() (Rect, error) {
	var minX, minY, maxX, maxY float64
	have := false
	if g == nil {
		return Rect{}, fmt.Errorf("%w: nil geometry", ErrInvalid)
	}
	update := func(p Point) error {
		if !finite2(p.X, p.Y) {
			return fmt.Errorf("%w: computed coordinate exceeds finite float64 range", ErrLimit)
		}
		if !have {
			minX, minY, maxX, maxY, have = p.X, p.Y, p.X, p.Y, true
			return nil
		}
		minX, minY = math.Min(minX, p.X), math.Min(minY, p.Y)
		maxX, maxY = math.Max(maxX, p.X), math.Max(maxY, p.Y)
		return nil
	}
	var ctrlBuf [4]Point
	var arcBuf [8]Point
	for _, f := range g.Figures {
		current := f.StartPoint
		if !finite2(current.X, current.Y) {
			return Rect{}, fmt.Errorf("%w: non-finite figure coordinate", ErrInvalid)
		}
		if err := update(current); err != nil {
			return Rect{}, err
		}
		for _, s := range f.Segments {
			if !finite2(s.Point.X, s.Point.Y) {
				return Rect{}, fmt.Errorf("%w: non-finite segment coordinate", ErrInvalid)
			}
			if err := update(s.Point); err != nil {
				return Rect{}, err
			}
			switch s.Kind {
			case GeometryLine:
			case GeometryQuadratic, GeometryCubic:
				var controls []Point
				if s.Kind == GeometryCubic {
					ctrlBuf[0], ctrlBuf[1], ctrlBuf[2], ctrlBuf[3] = current, s.Control1, s.Control2, s.Point
					controls = ctrlBuf[:4]
				} else {
					ctrlBuf[0], ctrlBuf[1], ctrlBuf[2] = current, s.Control1, s.Point
					controls = ctrlBuf[:3]
				}
				for _, p := range controls {
					if !finite2(p.X, p.Y) {
						return Rect{}, fmt.Errorf("%w: non-finite curve coordinate", ErrInvalid)
					}
				}
				for axis := range 2 {
					roots, count := geometryExtremaArray(controls, axis == 1)
					for i := range count {
						t := roots[i]
						if t > 0 && t < 1 {
							if err := update(geometryBezier(controls, t)); err != nil {
								return Rect{}, err
							}
						}
					}
				}
			case GeometryArc:
				extrema, err := geometryArcExtremaInto(arcBuf[:0], current, s)
				if err != nil {
					return Rect{}, err
				}
				for _, p := range extrema {
					if err := update(p); err != nil {
						return Rect{}, err
					}
				}
			default:
				return Rect{}, fmt.Errorf("%w: unknown geometry segment kind %d", ErrInvalid, s.Kind)
			}
			current = s.Point
		}
	}
	r := Rect{minX, minY, maxX - minX, maxY - minY}
	if r.X+r.Width < maxX {
		r.Width = math.Nextafter(r.Width, math.Inf(1))
	}
	if r.Y+r.Height < maxY {
		r.Height = math.Nextafter(r.Height, math.Inf(1))
	}
	if !finite2(r.Width, r.Height) {
		return Rect{}, fmt.Errorf("%w: bounds exceed finite float64 range", ErrLimit)
	}
	return r, nil
}

// charge 检查取消并扣除整次处理的关联及遍历工作预算
// 入参: count 待处理的操作数量
// 返回: error 取消或预算不足错误
func (g *contentGraph) charge(count uint64) error {
	if err := checkContext(g.context); err != nil {
		return err
	}
	if count > g.work {
		return fmt.Errorf("%w: content work budget", ErrLimit)
	}
	g.work -= count
	return nil
}

// node 扣除索引、绑定或输出节点预算，不把多次引用展开视为免费操作
// 返回: error 取消或节点预算不足错误
func (g *contentGraph) node() error {
	if err := g.charge(1); err != nil {
		return err
	}
	if g.nodes == 0 {
		return fmt.Errorf("%w: content node budget", ErrLimit)
	}
	g.nodes--
	return nil
}

// readAllowance 在解压前计入每次逻辑部件读取，并将实际解压上限收紧到已计费的声明尺寸
// 入参: key 逻辑部件键, size 声明解压量, limit 原读取上限
// 返回: int64 实际读取上限, error 取消或字节预算错误
func (g *contentGraph) readAllowance(key string, size uint64, limit int64) (int64, error) {
	if err := g.charge(1); err != nil {
		return 0, err
	}
	if size > uint64(g.bytes) {
		return 0, fmt.Errorf("%w: content part %s exceeds byte budget", ErrLimit, key)
	}
	g.bytes -= int64(size)
	return min(limit, int64(size)), nil
}

// positionGlyphs 为实际阅读条目解析字形位置，共用渲染字体后端但不绘制或导出字体程序
// 返回: error 字体、定位、资源或取消错误
func (g *contentGraph) positionGlyphs() error {
	fonts := fontCache{pkg: g.reader.pkg, reader: g.reader, ctx: g.context, locked: true, data: make(map[string][]byte), faces: make(map[fontCacheKey]*fontSource), remaining: g.options.Limits.MaxBytes, maxFaces: g.options.Limits.MaxFonts}
	for index := range g.result.Items {
		if err := g.charge(1); err != nil {
			return err
		}
		item := &g.result.Items[index]
		glyphs, ok := item.Element.(*Glyphs)
		if !ok {
			continue
		}
		count, err := glyphRunCount(glyphs, min(g.glyphs, g.nodes))
		if err != nil {
			return &PartError{Part: item.Part, Element: "Glyphs", Err: err}
		}
		font, err := fonts.load(glyphs)
		if err != nil {
			return err
		}
		yMax := font.glyphYMax
		if fontIsBitmapOnly(font.face) {
			yMax = g.bitmapGlyphYMax(font, glyphs, item.Transform)
		}
		run, err := resolveGlyphRunWithStep(glyphs, font.metrics, font.glyphIndex, yMax, count, func() error { return g.charge(1) })
		if err != nil {
			return &PartError{Part: item.Part, Element: "Glyphs", Err: err}
		}
		g.glyphs -= count
		positions := make([]GlyphPosition, 0, count)
		for _, glyph := range run.glyphs {
			if err := g.node(); err != nil {
				return err
			}
			position, err := contentGlyphPosition(glyph, item.Transform, run.rtl, run.sideways)
			if err != nil {
				return &PartError{Part: item.Part, Element: "Glyphs", Err: err}
			}
			positions = append(positions, position)
		}
		item.Glyphs = positions
	}
	fonts.replayWarnings()
	return nil
}

// bitmapGlyphYMax 为纯位图字体按方向选择strike并提取设计单位字形顶部坐标，缺失度量时安全回退
// 入参: font 字体访问器, glyphs 字形元素, transform 元素有效页面变换
// 返回: func(uint16) (float64, error) 字形顶部查询回调
func (g *contentGraph) bitmapGlyphYMax(font *fontSource, glyphs *Glyphs, transform Matrix) func(uint16) (float64, error) {
	ready := false
	hasSelection := false
	var selection fontBitmapSelection
	fallback := float64(font.metrics.hhea.ascender)
	return func(gid uint16) (float64, error) {
		if gid >= font.metrics.numGlyphs {
			return 0, fmt.Errorf("%w: font glyph index %d", ErrInvalid, gid)
		}
		if err := g.charge(0); err != nil {
			return 0, err
		}
		if !ready {
			ready = true
			x, y := fastHypot(transform.A, transform.B), fastHypot(transform.C, transform.D)
			if glyphs.IsSideways {
				x, y = y, x
			}
			x, y = x*glyphs.FontRenderingEmSize, y*glyphs.FontRenderingEmSize
			if finite2(x, y) && x > 0 && y > 0 {
				px, py := math.Round(x), math.Round(y)
				if px >= 1 && py >= 1 && px <= 255 && py <= 255 && math.Abs(x-px) <= 1e-9 && math.Abs(y-py) <= 1e-9 {
					selected, present, err := font.selectBitmapStrikeWithWork(uint16(px), uint16(py), glyphs.IsSideways, g.charge)
					if err != nil {
						if fontBitmapRetry(err) {
							return 0, err
						}
					} else if present {
						selection, hasSelection = selected, true
					}
				}
			}
			if !hasSelection {
				if err := font.loadBitmaps(g.charge); err != nil {
					if fontBitmapRetry(err) {
						return 0, err
					}
				} else if font.bitmaps != nil && len(font.bitmaps.strikes) != 0 {
					if err := g.charge(uint64(len(font.bitmaps.strikes))); err != nil {
						return 0, err
					}
					wantFlag := uint8(fontBitmapFlagHorizontal)
					if glyphs.IsSideways {
						wantFlag = fontBitmapFlagVertical
					}
					best, bestDist := -1, math.Inf(1)
					hasTarget := finite2(x, y) && x > 0 && y > 0
					for _, matchDirection := range []bool{true, false} {
						for i, candidate := range font.bitmaps.strikes {
							if candidate.ppemX == 0 || candidate.ppemY == 0 {
								continue
							}
							if matchDirection && candidate.flags&wantFlag == 0 {
								continue
							}
							dist := 0.0
							if hasTarget {
								dist = fastHypot(float64(candidate.ppemX)-x, float64(candidate.ppemY)-y)
							}
							if best < 0 || dist < bestDist {
								best, bestDist = i, dist
							}
						}
						if best >= 0 {
							break
						}
					}
					if best >= 0 {
						strike := font.bitmaps.strikes[best]
						selection = fontBitmapSelection{strike: best, ppemX: strike.ppemX, ppemY: strike.ppemY, scaleX: 1, scaleY: 1}
						hasSelection = true
					}
				}
			}
		}
		if !hasSelection || font.bitmaps == nil {
			return fallback, nil
		}
		strike := &font.bitmaps.strikes[selection.strike]
		index := sort.Search(len(strike.entries), func(i int) bool { return strike.entries[i].gid >= gid })
		if index == len(strike.entries) || strike.entries[index].gid != gid {
			return fallback, nil
		}
		entry := strike.entries[index]
		if !entry.fixed && entry.start == entry.end {
			return 0, nil
		}
		metrics, _, err := strike.imageMetrics(entry, font.bitmaps.data[entry.start:entry.end])
		if err != nil {
			return fallback, nil
		}
		if metrics.hasHorizontal && selection.ppemY != 0 {
			return math.Round(float64(metrics.horizontal.bearingY)*selection.scaleY) * float64(font.metrics.unitsPerEm) / float64(selection.ppemY), nil
		}
		if metrics.hasVertical && selection.ppemY != 0 {
			return fallback - math.Round(float64(metrics.vertical.bearingY)*selection.scaleY)*float64(font.metrics.unitsPerEm)/float64(selection.ppemY), nil
		}
		return fallback, nil
	}
}

// readingOrder 采用明确选择的页面或故事顺序，并按标记顺序追加所有尚未引用的页面内容
// 返回: error 名称索引或资源错误
func (g *contentGraph) readingOrder() error {
	if g.options.Order == ReadingStory {
		for _, story := range g.result.Stories {
			for _, fragment := range story.Fragments {
				if err := g.emitContent(fragment.Content, fragment, 0); err != nil {
					return err
				}
			}
		}
	} else {
		for _, page := range g.pages {
			for _, fragment := range page.fragments {
				if err := g.emitContent(fragment.Content, fragment, 0); err != nil {
					return err
				}
			}
			if err := g.emitUnreferenced(page); err != nil {
				return err
			}
		}
		return nil
	}
	for _, page := range g.pages {
		if err := g.emitUnreferenced(page); err != nil {
			return err
		}
	}
	return nil
}

// emitContent 按语义树声明顺序输出列表标记和命名元素，重复的作者引用保留为重复内容
// 入参: nodes 绑定节点, fragment 来源片段, depth 当前深度
// 返回: error 引用、深度或资源错误
func (g *contentGraph) emitContent(nodes []ContentNode, fragment ContentFragment, depth int) error {
	if depth >= g.reader.limits.MaxXMLDepth {
		return fmt.Errorf("%w: reading order depth", ErrLimit)
	}
	for _, node := range nodes {
		if err := g.charge(1); err != nil {
			return err
		}
		for _, references := range [][]ContentReference{node.Markers, node.References} {
			for _, reference := range references {
				if err := g.emitReference(reference, fragment); err != nil {
					return err
				}
			}
		}
		if len(node.Children) != 0 {
			if err := g.emitContent(node.Children, fragment, depth+1); err != nil {
				return err
			}
		}
	}
	return nil
}

// emitReference 展开命名画布的标记顺序子内容，已输出标记只用于未引用内容的追加，不消除显式重复引用
// 入参: reference 已绑定引用, fragment 来源片段
// 返回: error 预算或取消错误
func (g *contentGraph) emitReference(reference ContentReference, fragment ContentFragment) error {
	page := g.pages[reference.Page-g.pages[0].number]
	span := page.names[reference.Name]
	for index := span.first; index < span.last; index++ {
		if err := g.node(); err != nil {
			return err
		}
		item := page.items[index]
		item.StoryName, item.FragmentName, item.FragmentType = fragment.StoryName, fragment.FragmentName, fragment.Type
		g.result.Items = append(g.result.Items, item)
		page.seen[index] = true
	}
	return nil
}

// emitUnreferenced 按页内标记顺序追加未被作者引用覆盖的元素，不因缺少结构标记丢弃内容
// 入参: page 页面索引
// 返回: error 资源或取消错误
func (g *contentGraph) emitUnreferenced(page *contentPage) error {
	for index, item := range page.items {
		if err := g.charge(1); err != nil {
			return err
		}
		if !page.seen[index] {
			if err := g.node(); err != nil {
				return err
			}
			g.result.Items = append(g.result.Items, item)
			page.seen[index] = true
		}
	}
	return nil
}

// loadPage 读取完整页面和片段并建立独立内容索引，不用几何位置重排文字
// 入参: number 全局零基页号
// 返回: error 页面、索引或片段绑定错误
func (g *contentGraph) loadPage(number int) error {
	if err := g.node(); err != nil {
		return err
	}
	page, err := g.reader.readPageHeader(number, nil, g.context)
	if err != nil {
		return err
	}
	page, err = g.reader.readPageSceneContentMode(page, true, true, nil, g.context)
	if err != nil {
		return err
	}
	index := &contentPage{page: page, number: number, names: make(map[string]contentRange), extras: make(map[string]contentSource)}
	for _, element := range page.Elements {
		if err := g.indexElement(index, element, IdentityMatrix(), page.Language, nil, false, 0); err != nil {
			return err
		}
	}
	if page.Name != "" {
		index.names[page.Name] = contentRange{0, len(index.items)}
	}
	if err := g.indexSources(index, page.root, IdentityMatrix(), page.Language, nil, false, 0); err != nil {
		return err
	}
	fragments, err := g.reader.readStoryFragmentsContext(g.context, number)
	if err != nil {
		return err
	}
	if fragments != nil {
		for _, fragment := range fragments.Fragments {
			content, err := g.bindContent(index, fragment.Content, 0)
			if err != nil {
				return &PartError{Part: fragments.Part, Element: "StoryFragment", Err: err}
			}
			index.fragments = append(index.fragments, ContentFragment{Page: number, Part: fragments.Part, StoryName: fragment.StoryName, FragmentName: fragment.FragmentName, Type: fragment.Type, BreakBefore: fragment.BreakBefore, BreakAfter: fragment.BreakAfter, Content: content})
		}
	}
	index.seen = make([]bool, len(index.items))
	g.pages = append(g.pages, index)
	g.result.Pages = append(g.result.Pages, ContentPage{Page: number, Part: page.Part, Fragments: index.fragments})
	g.result.Diagnostics = append(g.result.Diagnostics, page.Diagnostics...)
	return nil
}

// indexElement 保存绘制元素的有效语言、链接和变换，画布及其子元素保持声明顺序
// 入参: page 页面索引, element 绘制元素, transform 祖先变换, language 有效语言, link 祖先链接, visual 是否为视觉源, depth 当前深度
// 返回: error 上限、变换或元素错误
func (g *contentGraph) indexElement(page *contentPage, element Element, transform Matrix, language string, link *string, visual bool, depth int) error {
	if depth >= g.reader.limits.MaxXMLDepth {
		return fmt.Errorf("%w: content visual depth", ErrLimit)
	}
	if err := g.node(); err != nil {
		return err
	}
	properties := contentProperties(element)
	if properties == nil {
		return fmt.Errorf("%w: content visual element", ErrInvalid)
	}
	if properties.RenderTransform != nil {
		transform = strokePathCompose(transform, *properties.RenderTransform)
		if !geometryFillMatrixFinite(transform) {
			return fmt.Errorf("%w: content transform range", ErrLimit)
		}
	}
	if properties.Language != nil {
		language = *properties.Language
	}
	if properties.NavigateURI != nil {
		link = properties.NavigateURI
	}
	start := len(page.items)
	page.items = append(page.items, ContentItem{Page: page.number, Part: page.page.Part, Element: element, Transform: transform, Language: language, NavigateURI: link, VisualSource: visual})
	if canvas, ok := element.(*Canvas); ok {
		for _, child := range canvas.Elements {
			if err := g.indexElement(page, child, transform, language, link, visual, depth+1); err != nil {
				return err
			}
		}
	}
	rangeValue := contentRange{start, len(page.items)}
	if properties.Name != "" && strings.EqualFold(properties.Part, page.page.Part) {
		page.names[properties.Name] = rangeValue
	}
	return nil
}

// indexSources 为作者可能引用的页内视觉源建立一次性名称索引，避免每个引用重新扫描整个视觉图
// 入参: page 页面索引, node 原始页内节点, transform 祖先变换, language 有效语言, link 祖先链接, visual 是否为定义源, depth 当前深度
// 返回: error 取消、深度、变换或预算错误
func (g *contentGraph) indexSources(page *contentPage, node *xmlElement, transform Matrix, language string, link *string, visual bool, depth int) error {
	if err := g.charge(1); err != nil {
		return err
	}
	if depth >= g.reader.limits.MaxXMLDepth {
		return fmt.Errorf("%w: content source depth", ErrLimit)
	}
	if node.Name.Local == "ResourceDictionary" || node.Name.Local == "VisualBrush.Visual" {
		transform, link, visual = IdentityMatrix(), nil, true
	}
	if element := page.page.visuals[node]; element != nil {
		properties := contentProperties(element)
		if properties != nil {
			if visual && properties.Name != "" && strings.EqualFold(properties.Part, page.page.Part) {
				if err := g.node(); err != nil {
					return err
				}
				page.extras[properties.Name] = contentSource{element, transform, language, link}
			}
			if properties.RenderTransform != nil {
				transform = strokePathCompose(transform, *properties.RenderTransform)
				if !geometryFillMatrixFinite(transform) {
					return fmt.Errorf("%w: content source transform range", ErrLimit)
				}
			}
			if properties.Language != nil {
				language = *properties.Language
			}
			if properties.NavigateURI != nil {
				link = properties.NavigateURI
			}
		}
	}
	for _, child := range node.Children {
		if err := g.indexSources(page, child, transform, language, link, visual, depth+1); err != nil {
			return err
		}
	}
	return nil
}

// reference 绑定本页名称，显式引用视觉画刷子内容时保留该合法但不推荐的来源
// 入参: page 页面索引, name 规范化名称
// 返回: ContentReference 绑定目标, error 缺少目标或索引错误
func (g *contentGraph) reference(page *contentPage, name string) (ContentReference, error) {
	if err := g.charge(1); err != nil {
		return ContentReference{}, err
	}
	if _, exists := page.names[name]; !exists {
		source, exists := page.extras[name]
		if !exists {
			return ContentReference{}, fmt.Errorf("%w: named element %q is absent from page %s", ErrInvalid, name, page.page.Part)
		}
		if err := g.indexElement(page, source.element, source.transform, source.language, source.link, true, 0); err != nil {
			return ContentReference{}, err
		}
		g.result.Diagnostics = append(g.result.Diagnostics, Diagnostic{Part: page.page.Part, Element: "NamedElement", Attribute: "NameReference", Message: "document structure explicitly references visual-brush content"})
	}
	return ContentReference{Page: page.number, Part: page.page.Part, Name: name}, nil
}

// bindContent 将语义树中的命名元素和标记绑定到真实页面，保留空单元格及原始节点顺序
// 入参: page 页面索引, source 原始语义节点, depth 当前深度
// 返回: []ContentNode 独立绑定节点, error 名称、深度或预算错误
func (g *contentGraph) bindContent(page *contentPage, source []ContentStructure, depth int) ([]ContentNode, error) {
	if depth >= g.reader.limits.MaxXMLDepth {
		return nil, fmt.Errorf("%w: bound content depth", ErrLimit)
	}
	var result []ContentNode
	for _, node := range source {
		if err := g.node(); err != nil {
			return nil, err
		}
		value := ContentNode{Kind: node.Kind, RowSpan: node.RowSpan, ColumnSpan: node.ColumnSpan, Segments: []ContentSegment{{Page: page.number, RowSpan: node.RowSpan, ColumnSpan: node.ColumnSpan}}}
		if node.Kind == StructureNamedElement {
			reference, err := g.reference(page, node.NameReference)
			if err != nil {
				return nil, err
			}
			value.References = []ContentReference{reference}
		}
		if node.Marker != nil {
			reference, err := g.reference(page, *node.Marker)
			if err != nil {
				return nil, err
			}
			value.Markers = []ContentReference{reference}
		}
		if len(node.Children) != 0 {
			children, err := g.bindContent(page, node.Children, depth+1)
			if err != nil {
				return nil, err
			}
			value.Children = children
		}
		result = append(result, value)
	}
	return result, nil
}

// bindStories 按作者的片段引用顺序绑定故事，允许从后页返回前页的另一片段
// 返回: error 缺少、歧义或预算错误
func (g *contentGraph) bindStories() error {
	known := make(map[string]map[string]bool)
	if g.structure != nil {
		for _, story := range g.structure.Stories {
			if err := g.node(); err != nil {
				return err
			}
			known[story.Name] = nil
		}
	}
	locations := make(map[contentFragmentKey]*ContentFragment)
	for local, page := range g.pages {
		for index := range page.fragments {
			if err := g.node(); err != nil {
				return err
			}
			fragment := &page.fragments[index]
			if fragment.StoryName == nil {
				continue
			}
			fragmentNames, defined := known[*fragment.StoryName]
			if !defined {
				return &PartError{Part: fragment.Part, Element: "StoryFragment", Err: fmt.Errorf("%w: story %q is not defined in its fixed document", ErrInvalid, *fragment.StoryName)}
			}
			key := contentFragmentKey{page: local, story: *fragment.StoryName}
			if _, exists := locations[key]; exists {
				locations[key] = nil
			} else {
				locations[key] = fragment
			}
			if fragment.FragmentName != nil {
				key.named, key.name = true, *fragment.FragmentName
				if fragmentNames[key.name] {
					return &PartError{Part: fragment.Part, Element: "StoryFragment", Err: fmt.Errorf("%w: duplicate fragment name %q in story %q", ErrInvalid, key.name, key.story)}
				}
				if err := g.node(); err != nil {
					return err
				}
				if fragmentNames == nil {
					fragmentNames = make(map[string]bool)
					known[key.story] = fragmentNames
				}
				fragmentNames[key.name] = true
				locations[key] = fragment
			}
		}
	}
	if g.structure == nil {
		return nil
	}
	for _, story := range g.structure.Stories {
		if err := g.node(); err != nil {
			return err
		}
		result := ContentStory{Name: story.Name}
		previousBreak := true
		for _, reference := range story.Fragments {
			if err := g.node(); err != nil {
				return err
			}
			key := contentFragmentKey{page: reference.PageNumber - 1, story: story.Name}
			if reference.FragmentName != nil {
				key.named, key.name = true, *reference.FragmentName
			}
			candidate := locations[key]
			if candidate == nil {
				return &PartError{Part: g.structure.Part, Element: "StoryFragmentReference", Err: fmt.Errorf("%w: story %q page %d does not identify exactly one fragment", ErrInvalid, story.Name, reference.PageNumber)}
			}
			fragment := *candidate
			result.Fragments = append(result.Fragments, fragment)
			content, err := g.cloneContent(fragment.Content, 0)
			if err != nil {
				return err
			}
			if previousBreak || fragment.BreakBefore {
				result.Content = append(result.Content, content...)
			} else if err := g.mergeContent(&result.Content, content, 0); err != nil {
				return err
			}
			previousBreak = fragment.BreakAfter
		}
		g.result.Stories = append(g.result.Stories, result)
	}
	return nil
}

// cloneContent 为合并建立独占语义树，不修改页面片段或重用缓存中的子切片
// 入参: source 绑定节点, depth 当前深度
// 返回: []ContentNode 独立节点, error 深度或资源错误
func (g *contentGraph) cloneContent(source []ContentNode, depth int) ([]ContentNode, error) {
	if depth >= g.reader.limits.MaxXMLDepth {
		return nil, fmt.Errorf("%w: content copy depth", ErrLimit)
	}
	var result []ContentNode
	for _, node := range source {
		if err := g.node(); err != nil {
			return nil, err
		}
		value := node
		value.References = append([]ContentReference(nil), node.References...)
		value.Markers = append([]ContentReference(nil), node.Markers...)
		value.Segments = append([]ContentSegment(nil), node.Segments...)
		if len(node.Children) != 0 {
			children, err := g.cloneContent(node.Children, depth+1)
			if err != nil {
				return nil, err
			}
			value.Children = children
		}
		result = append(result, value)
	}
	return result, nil
}

// mergeContent 按首尾同名结构逐层续接，命名元素保持独立引用，不按页位置猜测边界
// 入参: previous 已独占的前段, next 已独占的后段, depth 当前深度
// 返回: error 续接深度或资源错误
func (g *contentGraph) mergeContent(previous *[]ContentNode, next []ContentNode, depth int) error {
	if err := g.charge(1); err != nil {
		return err
	}
	if depth >= g.reader.limits.MaxXMLDepth {
		return fmt.Errorf("%w: content continuation depth", ErrLimit)
	}
	if len(*previous) == 0 || len(next) == 0 {
		*previous = append(*previous, next...)
		return nil
	}
	left := &(*previous)[len(*previous)-1]
	right := next[0]
	if left.Kind != right.Kind || left.Kind == StructureNamedElement {
		*previous = append(*previous, next...)
		return nil
	}
	if err := g.mergeNode(left, right, depth); err != nil {
		return err
	}
	*previous = append(*previous, next[1:]...)
	return nil
}

// mergeNode 续接匹配的语义节点并保留各段原始属性，表格行按单元格位置对应合并
// 入参: left 独占的前节点, right 独占的后节点, depth 当前深度
// 返回: error 深度或资源错误
func (g *contentGraph) mergeNode(left *ContentNode, right ContentNode, depth int) error {
	if err := g.charge(1); err != nil {
		return err
	}
	if depth >= g.reader.limits.MaxXMLDepth {
		return fmt.Errorf("%w: content node continuation depth", ErrLimit)
	}
	left.Segments = append(left.Segments, right.Segments...)
	left.Markers = append(left.Markers, right.Markers...)
	if left.Kind == StructureCell && (left.RowSpan != right.RowSpan || left.ColumnSpan != right.ColumnSpan) {
		g.result.Diagnostics = append(g.result.Diagnostics, Diagnostic{Element: "TableCellStructure", Message: "continuing cell spans differ; per-fragment attributes retained"})
	}
	if left.Kind != StructureRow {
		return g.mergeContent(&left.Children, right.Children, depth+1)
	}
	if len(left.Children) != len(right.Children) {
		g.result.Diagnostics = append(g.result.Diagnostics, Diagnostic{Element: "TableRowStructure", Message: "continuing row cell counts differ; unmatched cells retained"})
	}
	for index := 0; index < min(len(left.Children), len(right.Children)); index++ {
		if err := g.mergeNode(&left.Children[index], right.Children[index], depth+1); err != nil {
			return err
		}
	}
	if len(right.Children) > len(left.Children) {
		left.Children = append(left.Children, right.Children[len(left.Children):]...)
	}
	return nil
}

// element 标记画布为绘制元素
func (*Canvas) element() {}

// element 标记路径为绘制元素
func (*Path) element() {}

// element 标记字形序列为绘制元素
func (*Glyphs) element() {}

// peek 查看当前字节
// 返回: byte 当前字节，结束时返回零
func (p *geometryScanner) peek() byte {
	if p.pos == len(p.text) {
		return 0
	}
	return p.text[p.pos]
}

// fail 记录首个错误
// 入参: message 错误原因
func (p *geometryScanner) fail(message string) {
	if p.err == nil {
		p.err = &GeometrySyntaxError{p.pos, message}
	}
}

// space 跳过XML空白
// 返回: bool 是否消费至少一个空格、制表符或换行符
func (p *geometryScanner) space() bool {
	start := p.pos
	for p.pos < len(p.text) {
		switch p.text[p.pos] {
		case ' ', '\t', '\r', '\n':
			p.pos++
		default:
			return p.pos != start
		}
	}
	return p.pos != start
}

// separator 消费指定分隔符，缺失时记录错误
// 入参: kind 逗号或必需空白
func (p *geometryScanner) separator(kind byte) {
	if p.err != nil {
		return
	}
	space := p.space()
	if kind == ' ' {
		if !space {
			p.fail("expected whitespace between parameters")
		}
		return
	}
	if p.peek() != ',' {
		p.fail("expected comma between coordinates")
		return
	}
	p.pos++
	p.space()
}

// flag 消费单字符布尔标志，其他字符记录错误
// 返回: byte 标志值0或1
func (p *geometryScanner) flag() byte {
	if p.err != nil {
		return 0
	}
	b := p.peek()
	if b != '0' && b != '1' {
		p.fail("expected flag 0 or 1")
		return 0
	}
	p.pos++
	return b - '0'
}

// number 消费规范实数，禁止尾随小数点、十六进制及非数值字面量，单遍执行Clinger 0-ULP精确解析
// 返回: float64 有限实数，失败时记录错误
func (p *geometryScanner) number() float64 {
	if p.err != nil {
		return 0
	}
	text := p.text
	n := len(text)
	start := p.pos
	i := start
	neg := false
	if i < n && (text[i] == '+' || text[i] == '-') {
		neg = text[i] == '-'
		i++
	}
	var mant uint64
	sigDigits := 0
	exp10 := 0
	fastOK := true
	intStart := i
	for i < n && text[i] >= '0' && text[i] <= '9' {
		d := uint64(text[i] - '0')
		if fastOK {
			if sigDigits == 0 {
				if d != 0 {
					mant = d
					sigDigits = 1
				}
			} else if sigDigits < 15 {
				mant = mant*10 + d
				sigDigits++
			} else if d == 0 {
				exp10++
			} else {
				fastOK = false
			}
		}
		i++
	}
	digits := i > intStart
	if i < n && text[i] == '.' {
		i++
		fracStart := i
		for i < n && text[i] >= '0' && text[i] <= '9' {
			d := uint64(text[i] - '0')
			if fastOK {
				if sigDigits == 0 {
					if d != 0 {
						mant = d
						sigDigits = 1
					}
					exp10--
				} else if sigDigits < 15 {
					mant = mant*10 + d
					sigDigits++
					exp10--
				} else if d != 0 {
					fastOK = false
				}
			}
			i++
		}
		if i == fracStart {
			p.pos = i
			p.fail("decimal point must be followed by digits")
			return 0
		}
	} else if !digits {
		p.pos = i
		p.fail("expected decimal number")
		return 0
	}
	if i < n && (text[i] == 'e' || text[i] == 'E') {
		i++
		expNeg := false
		if i < n && (text[i] == '+' || text[i] == '-') {
			expNeg = text[i] == '-'
			i++
		}
		expStart := i
		expVal := 0
		for i < n && text[i] >= '0' && text[i] <= '9' {
			if expVal < 10000 {
				expVal = expVal*10 + int(text[i]-'0')
			}
			if expVal >= 10000 {
				fastOK = false
			}
			i++
		}
		if i == expStart {
			p.pos = i
			p.fail("exponent must contain digits")
			return 0
		}
		if expNeg {
			exp10 -= expVal
		} else {
			exp10 += expVal
		}
	}
	p.pos = i
	if fastOK {
		if mant == 0 {
			if neg {
				return math.Copysign(0, -1)
			}
			return 0
		}
		if exp10 == 0 {
			v := float64(mant)
			if neg {
				return -v
			}
			return v
		}
		if exp10 > 0 && exp10 <= 22 {
			v := float64(mant) * pow10Exact[exp10]
			if neg {
				return -v
			}
			return v
		}
		if exp10 < 0 && exp10 >= -22 {
			v := float64(mant) / pow10Exact[-exp10]
			if neg {
				return -v
			}
			return v
		}
	}
	v, err := parseDecimalFloat64Slow(text[start:i])
	if err != nil || !finite1(v) {
		p.fail("number exceeds finite float64 range")
	}
	return v
}

// edge 添加非退化有向边，分配前检查调用者给定的边数预算
// 入参: start 设备空间起点, end 设备空间终点
// 返回: error 边数预算错误
func (b *geometryFillBuilder) edge(start, end Point) error {
	if start == end {
		return nil
	}
	if len(b.edges) >= b.maxEdges {
		return fmt.Errorf("%w: fill edge budget exceeded", ErrLimit)
	}
	b.edges = append(b.edges, geometryEdge{start, end})
	return nil
}

// bezier 以控制多边形与同参数弦的偏差上界细分，保留闭环及共线回折
// 入参: points 设备空间控制点, n 控制点数量, depth 当前细分深度
// 返回: error 边数、细分或精度预算错误
func (b *geometryFillBuilder) bezier(points [4]Point, n, depth int) error {
	flat := true
	for i := 1; i < n-1; i++ {
		t := float64(i) / float64(n-1)
		chord := points[0]
		if points[0] != points[n-1] {
			chord = Point{geometryLinearCombination(0, 1-t, points[0].X, t, points[n-1].X), geometryLinearCombination(0, 1-t, points[0].Y, t, points[n-1].Y)}
		}
		if fastHypot(points[i].X-chord.X, points[i].Y-chord.Y) > b.tolerance {
			flat = false
			break
		}
	}
	if flat {
		return b.edge(points[0], points[n-1])
	}
	if depth >= 64 || b.splits >= b.maxEdges {
		return fmt.Errorf("%w: fill curve subdivision budget exceeded", ErrLimit)
	}
	b.splits++
	work, left, right := points, [4]Point{}, [4]Point{}
	left[0], right[n-1] = points[0], points[n-1]
	for level := 1; level < n; level++ {
		for i := 0; i < n-level; i++ {
			work[i] = Point{geometryHalfDifference(work[i].X, -work[i+1].X), geometryHalfDifference(work[i].Y, -work[i+1].Y)}
		}
		left[level], right[n-level-1] = work[0], work[n-level-1]
	}
	if err := b.bezier(left, n, depth+1); err != nil {
		return err
	}
	return b.bezier(right, n, depth+1)
}

// arc 按端点参数方程与设备空间误差界将椭圆弧细分为有向线段
// 入参: start 局部起点, s 弧参数, m 设备变换, first 设备起点, last 设备终点
// 返回: error 数值表示或边数预算错误
func (b *geometryFillBuilder) arc(start Point, s GeometrySegment, m Matrix, first, last Point) error {
	if start == s.Point {
		return nil
	}
	if s.RadiusX == 0 || s.RadiusY == 0 {
		return b.edge(first, last)
	}
	if m.A == 0 && m.B == 0 && m.C == 0 && m.D == 0 {
		return nil
	}
	if max(math.Abs(start.X), math.Abs(start.Y), math.Abs(s.Point.X), math.Abs(s.Point.Y), s.RadiusX, s.RadiusY) < 0x1p-500 {
		start = Point{math.Ldexp(start.X, 512), math.Ldexp(start.Y, 512)}
		s.Point = Point{math.Ldexp(s.Point.X, 512), math.Ldexp(s.Point.Y, 512)}
		s.RadiusX, s.RadiusY = math.Ldexp(s.RadiusX, 512), math.Ldexp(s.RadiusY, 512)
		m.A, m.B, m.C, m.D = math.Ldexp(m.A, -512), math.Ldexp(m.B, -512), math.Ldexp(m.C, -512), math.Ldexp(m.D, -512)
		return b.arc(start, s, m, first, last)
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
		return fmt.Errorf("%w: fill arc chord overflow", ErrLimit)
	}
	u, v, norm, exponent := geometryArcRatios(x, rx, y, ry)
	if !finite3(u, v, norm) || norm <= 0 {
		return fmt.Errorf("%w: fill arc chord precision exhausted", ErrLimit)
	}
	exponent += chordExponent
	h := math.Ldexp(norm, exponent)
	if h > 1 {
		mx, ex := math.Frexp(rx)
		my, ey := math.Frexp(ry)
		rx, ry = math.Ldexp(mx*norm, ex+exponent), math.Ldexp(my*norm, ey+exponent)
		h = 1
	}
	if !finite2(rx, ry) {
		return fmt.Errorf("%w: fill arc normalization overflow", ErrLimit)
	}
	k := math.Sqrt((1 - h) * (1 + h))
	if s.IsLargeArc == s.SweepClockwise {
		k = -k
	}
	nx, ny := math.FMA(h, u, -k*v), math.FMA(h, v, k*u)
	linear := m
	linear.E, linear.F = 0, 0
	a, err := geometryFillPoint(linear, Point{rx * cos, rx * sin})
	if err != nil {
		return err
	}
	d, err := geometryFillPoint(linear, Point{-ry * sin, ry * cos})
	if err != nil {
		return err
	}
	p, err := geometryFillPoint(Matrix{A: a.X, B: a.Y, C: d.X, D: d.Y}, Point{nx, ny})
	if err != nil {
		return err
	}
	q, err := geometryFillPoint(Matrix{A: a.X, B: a.Y, C: d.X, D: d.Y}, Point{-ny, nx})
	if err != nil {
		return err
	}
	span := 2 * math.Asin(h)
	if s.IsLargeArc {
		span = 2*math.Pi - span
	}
	if !s.SweepClockwise {
		span = -span
	}
	scale := max(math.Abs(p.X), math.Abs(p.Y), math.Abs(q.X), math.Abs(q.Y))
	count, step := 1, span
	for math.Sqrt2*geometryProductSquare(scale, step/2) > b.tolerance/2 {
		if count > (b.maxEdges-len(b.edges))/2 {
			return fmt.Errorf("%w: fill arc subdivision budget exceeded", ErrLimit)
		}
		count *= 2
		step /= 2
	}
	computed, err := geometryFillArcPoint(first, p, q, span)
	if err != nil {
		return err
	}
	maxCoord := max(math.Abs(first.X), math.Abs(first.Y), math.Abs(last.X), math.Abs(last.Y), scale)
	if fastHypot(computed.X-last.X, computed.Y-last.Y) > max(b.tolerance/2, 1e-9*max(1, maxCoord)) {
		return fmt.Errorf("%w: fill arc endpoint precision exceeds tolerance", ErrLimit)
	}
	previous := first
	for i := 1; i <= count; i++ {
		next := last
		if i != count {
			next, err = geometryFillArcPoint(first, p, q, step*float64(i))
			if err != nil {
				return err
			}
		}
		if err := b.edge(previous, next); err != nil {
			return err
		}
		previous = next
	}
	return nil
}

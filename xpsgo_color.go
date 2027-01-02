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
	"cmp"
	"context"
	"crypto/md5"
	"encoding/binary"
	"fmt"
	"image/color"
	"maps"
	"math"
	"math/big"
	"net/url"
	"slices"
	"strings"
	"sync"
	"time"
	"unicode/utf8"
)

// ColorUnknown 等常量表示XPS文档元素的源色彩空间枚举
const (
	// ColorUnknown 表示未知源色彩空间
	ColorUnknown ColorSpace = iota
	// ColorSRGB 表示sRGB源色彩空间
	ColorSRGB
	// ColorScRGB 表示scRGB扩展线性色彩空间
	ColorScRGB
	// ColorContext 表示带ICC配置文件引用的ContextColor色彩空间
	ColorContext
)

// renderSRGB 等常量表示合成工作色彩空间
const (
	renderSRGB renderColorSpace = iota
	renderScRGB
)

// iccCurveIdentity 等常量表示ICC一维传递曲线编码类别
const (
	iccCurveIdentity iccCurveKind = iota
	iccCurveGamma
	iccCurveSampled
	iccCurveParametric
)

// iccStageMatrix 等常量表示ICC多阶段色彩转换步骤类型
const (
	iccStageMatrix iccStageKind = iota
	iccStageCurves
	iccStageCLUT
	iccStageFloatMatrix
	iccStageSegmentedCurves
)

// iccMaxChannels 等常量定义ICC最大色彩通道数、最小单精度浮点与色彩解析缓存淘汰容量
const (
	iccMaxChannels           = 15
	iccMinFloat32            = 1.1754943508222875e-38
	colorResolverMaxProfiles = 256
)

// cicpBT2100Red 等常量定义ITU-R BT.2100亮度权重与PQ、HLG传递特性常数
const (
	cicpBT2100Red   = 0.2627
	cicpBT2100Green = 0.6780
	cicpBT2100Blue  = 0.0593
	cicpPQC1        = 107.0 / 128
	cicpPQC2        = 2413.0 / 128
	cicpPQC3        = 2392.0 / 128
	cicpPQM1        = 1305.0 / 8192
	cicpPQM2        = 2523.0 / 32
	cicpHLGA        = 0.17883277
	cicpHLGB        = 1 - 4*cicpHLGA
	cicpHLGC        = 0.5599107295295620
)

// iccMetadataCacheEntries 定义ICC配置元数据去重缓存容量
const iccMetadataCacheEntries = 4096

// cicpBradford 等变量缓存CICP与BT.2446色彩转换所需的色度适应矩阵与常数
var (
	// cicpBradford 保存Bradford色度适应变换矩阵
	cicpBradford = [9]float64{0.8951, 0.2664, -0.1614, -0.7502, 1.7135, 0.0367, 0.0389, -0.0685, 1.0296}
	// cicpBradfordInverse 保存Bradford色度适应逆矩阵
	cicpBradfordInverse, _ = iccInverseMatrix(cicpBradford)
	// cicpBT2020ToSRGB 保存BT.2020线性RGB到D65线性sRGB的转换矩阵
	cicpBT2020ToSRGB, _, _, _ = cicpPrimariesMatrix(9)
	// cicpSRGBToBT2020 保存D65线性sRGB到BT.2020线性RGB的转换矩阵
	cicpSRGBToBT2020, _ = iccInverseMatrix(cicpBT2020ToSRGB)
	// cicpBT2446SDRRho 保存BT.2446方法A中100cd/m²输出的ρ减一
	cicpBT2446SDRRho = 32 * math.Pow(100.0/10000, 1/2.4)
	// cicpBT2446SDRLog 保存SDR的ρ对数
	cicpBT2446SDRLog = math.Log1p(cicpBT2446SDRRho)
)

// iccPCSFromLinearRGB 保存线性RGB到D50连接空间的转换矩阵
var iccPCSFromLinearRGB, _ = iccInverseMatrix(iccPCSDisplayMatrix)

// iccPCSWhite 保存ICC标准D50连接空间白点XYZ坐标
var iccPCSWhite = [3]float64{0.9642, 1, 0.8249}

// iccXYZD65ToLinearRGB 保存D65参考白XYZ到线性sRGB的直接显示矩阵
var iccXYZD65ToLinearRGB = iccDisplayD65Matrix()

// iccPCSDisplayMatrix 保存D50连接空间到线性sRGB显示空间的转换矩阵
var iccPCSDisplayMatrix = iccDisplayMatrix()

// srgbByteToLinear 缓存八位无符号sRGB通道对应的线性光查找表
var srgbByteToLinear = makeSRGBByteToLinear()

// srgbEncodeThresh 保存线性光量化为八位sRGB的255个精确单调阈值
var srgbEncodeThresh = makeSRGBEncodeThresh()

// imageCICPTransform 保存已校验的H.273 CICP信号范围、线性化及基色转换参数
type imageCICPTransform struct {
	linearMatrix [9]float64
	hlgLuma      [3]float64
	offset       float64
	scale        float64
	primaries    uint8
	transfer     uint8
	hdr          bool
	peakNits     float64
}

// ColorSpace 表示颜色的源色彩空间
type ColorSpace uint8

// Color 保存非预乘颜色、源分量、原始词法及尚未解析的ICC部件引用
type Color struct {
	Space      ColorSpace
	Alpha      float64
	Components []float64
	ProfileURI string
	Raw        string
}

// ColorResolveOptions 设置颜色解析的ICC渲染意图、打印输出色彩模式及反相开关
type ColorResolveOptions struct {
	Intent     RenderingIntent
	PrintColor PrintColorMode
	Negative   bool
}

// ResolvedSpotColor 保存ICC命名专色表（nmcl）中单个命中的专色名称、有效色调、连接空间坐标、满墨参考设备坐标及按色调缩放后的有效设备坐标
type ResolvedSpotColor struct {
	Name       string
	Tint       float64
	PCS        [3]float64
	FullDevice []float64
	Device     []float64
}

// ResolvedColor 保存颜色经ICC与打印色彩策略解析后的精确线性值、量化sRGB、源色彩空间、专色、有效设备分量及灰度结果
type ResolvedColor struct {
	Space            ColorSpace
	ColorSpace       string
	ProfilePart      string
	ProfileSpace     string
	SpotName         string
	SpotColors       []ResolvedSpotColor
	DeviceComponents []float64
	Components       []float64
	Alpha            float64
	SRGB             color.NRGBA
	SRGB16           color.NRGBA64
	Linear           [3]float64
	CMYK             [4]float64
	HasCMYK          bool
	Gray             float64
}

// colorResolverEntry 保存单个规范化ICC部件对应的已解析配置与四个标准渲染意图的变换缓存
type colorResolverEntry struct {
	profile    *iccProfile
	transforms [4]*iccTransform
}

// ColorResolver 提供并发安全且有界的ICC配置与变换缓存，用于高频复用ContextColor颜色解析
type ColorResolver struct {
	reader     *Reader
	view       *streamPageView
	mu         sync.RWMutex
	entries    map[string]*colorResolverEntry
	order      []string
	maxEntries int
}

// renderColorSpace 表示页面与图层的合成工作色彩空间
type renderColorSpace uint8

// renderColor 保存工作空间内的预乘颜色，scRGB允许扩展分量，透明黑为零值
type renderColor struct {
	r float64
	g float64
	b float64
	a float64
}

// iccNamedColor 保存命名色的名称、前后缀、连接空间坐标、相对色度XYZ及可选设备坐标
type iccNamedColor struct {
	name   string
	prefix string
	suffix string
	pcs    [3]float64
	xyz    [3]float64
	device []float64
}

// iccCurveKind 表示一维传递曲线的编码类型
type iccCurveKind uint8

// iccCurve 保存只读采样值或参数化曲线，不为大采样表重复分配浮点数组
type iccCurve struct {
	kind       iccCurveKind
	function   uint16
	parameters [7]float64
	values     []byte
	precision  int
}

// iccInverseCurve 保存已验证TRC的端点和分段值，避免逐像素重复计算准备阶段的幂函数
type iccInverseCurve struct {
	curve iccCurve
	first float64
	last  float64
	upper float64
}

// iccFloatCurveSegment 保存多阶段浮点曲线的单个公式段或采样段，采样字节共享只读配置存储
type iccFloatCurveSegment struct {
	sampled    bool
	function   uint16
	parameters [5]float64
	values     []byte
	startValue float64
}

// iccSegmentedCurve 保存按断点有序划分的浮点分段传递曲线
type iccSegmentedCurve struct {
	breakpoints []float64
	segments    []iccFloatCurveSegment
}

// iccStageKind 表示色彩转换中的矩阵、逐通道曲线或多维查找表
type iccStageKind uint8

// iccStage 保存一个转换阶段，查找表字节与原配置文件共享只读存储
type iccStage struct {
	kind        iccStageKind
	matrix      [12]float64
	floatMatrix []float64
	curves      []iccCurve
	segCurves   []iccSegmentedCurve
	grid        []int
	data        []byte
	clut        []float64
	precision   int
	inputs      int
	outputs     int
}

// iccPipeline 保存按处理顺序排列的转换阶段，整数管线采用归一化编码而浮点管线保留无裁剪数值
type iccPipeline struct {
	inputs         int
	outputs        int
	stages         []iccStage
	legacyLab      bool
	floating       bool
	inputPrecision int
}

// iccStageRange 记录处理元素范围，只有完全相同的曲线定义允许共享
type iccStageRange struct {
	offset uint64
	size   uint64
	curve  bool
}

// ICCNamedColor 保存ICC命名色条目的名称、前后缀、连接空间坐标、显示近似sRGB及可选设备坐标
type ICCNamedColor struct {
	Name   string
	Prefix string
	Suffix string
	PCS    [3]float64
	SRGB   color.NRGBA
	Device []float64
}

// ICCColorant 保存ICC色料表（clrt/clot）单个通道的色料名称、连接空间坐标及显示近似sRGB，DeviceLink配置的PCS与SRGB为零值
type ICCColorant struct {
	Name string
	PCS  [3]float64
	SRGB color.NRGBA
}

// ICCProfileInfo 保存ICC配置文件的头部属性、默认渲染意图、可选命名色表及可选输入与输出色料表与色料顺序信息
type ICCProfileInfo struct {
	Version          uint32
	Class            string
	ColorSpace       string
	PCS              string
	Channels         int
	DefaultIntent    RenderingIntent
	NamedColors      []ICCNamedColor
	Colorants        []ICCColorant
	ColorantOrder    []uint8
	OrderedColorants []string
	OutputColorants  []ICCColorant
}

// iccTag 保存标签的数据范围，多个标签可以共享完全相同的数据
type iccTag struct {
	offset uint32
	size   uint32
}

// iccProfile 保存ICC头和只读标签，不丢弃未知私有标签
type iccProfile struct {
	data     []byte
	tags     map[string]iccTag
	version  uint32
	class    string
	space    string
	pcs      string
	intent   uint32
	channels int
}

// iccMetadataValidator 执行ICC元数据校验与取消检查，不复制配置文件或改写私有标签
type iccMetadataValidator struct {
	ctx context.Context
}

// iccTargetTransform 将D50连接空间转换为目标设备分量，不承担源颜色解释或页面合成
type iccTargetTransform struct {
	profile     *iccProfile
	pipeline    *iccPipeline
	inverse     [3]iccInverseCurve
	matrix      [9]float64
	white       [3]float64
	absolutePCS bool
	gray        bool
	intent      uint32
}

// iccCLUT8Table 保存三维或四维CLUT管线的八位预采样线性sRGB快表
type iccCLUT8Table struct {
	ready   bool
	dims    int
	baked   bool
	s0      int
	s1      int
	s2      int
	s3      int
	inOff   [4][256]int
	inFrac  [4][256]float64
	grid    []float64
	post    []iccStage
	dispMat [9]float64
}

// iccTransform 保存已选渲染意图的源配置文件转换，输出D50参考条件的XYZ
type iccTransform struct {
	profile     *iccProfile
	pipeline    *iccPipeline
	curves      [3]iccCurve
	matrix      [9]float64
	white       [3]float64
	absolutePCS bool
	gray        bool
	intent      uint32
	named       []iccNamedColor
	trc8Once    sync.Once
	trc8        [3][256]float64
	trc8Mat     [9]float64
	trc8OK      bool
	clut8Once   sync.Once
	clut8       iccCLUT8Table
}

// ResolvePartURI 按源部件URI解析并规范化包内相对或绝对引用，拒绝外部URI、查询、片段及越界路径
// 入参: basePart 源部件的包根URI，包根使用/, relURI 相对或包根URI
// 返回: string 规范化包根URI, error 引用、编码或越界错误
func ResolvePartURI(basePart, relURI string) (string, error) {
	return resolvePart(basePart, relURI)
}

// ParseColor 解析sRGB、scRGB或ContextColor文本，不加载ICC配置文件或执行色彩转换
// sRGB、alpha及ContextColor分量裁剪到0至1，scRGB保留扩展分量，ContextColor允许1至8通道
// 入参: text 颜色属性文本
// 返回: Color 颜色数据, error 词法或引用错误
func ParseColor(text string) (Color, error) {
	s := strings.Trim(text, " \t\r\n")
	c := Color{Alpha: 1, Raw: text}
	switch {
	case strings.HasPrefix(s, "#"):
		if len(s) != 7 && len(s) != 9 {
			return Color{}, fmt.Errorf("%w: sRGB requires six or eight hexadecimal digits", ErrInvalid)
		}
		v, ok := parseColorHexUint32(s[1:])
		if !ok {
			return Color{}, fmt.Errorf("%w: invalid sRGB color %q", ErrInvalid, text)
		}
		c.Space = ColorSRGB
		c.Components = []float64{float64(v>>16&255) / 255, float64(v>>8&255) / 255, float64(v&255) / 255}
		if len(s) == 9 {
			c.Alpha = float64(v>>24) / 255
		}
	case strings.HasPrefix(s, "sc#"):
		v, err := colorComponents(s[3:], 3, 4)
		if err != nil {
			return Color{}, err
		}
		c.Space = ColorScRGB
		if len(v) == 4 {
			c.Alpha, v = colorClamp(v[0]), v[1:]
		}
		c.Components = v
	case strings.HasPrefix(s, "ContextColor"):
		const prefix = "ContextColor"
		if len(s) == len(prefix) || !xmlSpace(s[len(prefix)]) {
			return Color{}, fmt.Errorf("%w: missing ContextColor separator", ErrInvalid)
		}
		rest := strings.TrimLeft(s[len(prefix):], " \t\r\n")
		i := strings.IndexAny(rest, " \t\r\n")
		if i < 1 {
			return Color{}, fmt.Errorf("%w: missing ContextColor profile or components", ErrInvalid)
		}
		c.ProfileURI = rest[:i]
		if err := brushPartReference(c.ProfileURI); err != nil {
			return Color{}, fmt.Errorf("ContextColor profile: %w", err)
		}
		v, err := colorComponents(rest[i:], 2, 9)
		if err != nil {
			return Color{}, err
		}
		for i := range v {
			v[i] = colorClamp(v[i])
		}
		c.Space, c.Alpha, c.Components = ColorContext, v[0], v[1:]
	default:
		return Color{}, fmt.Errorf("%w: invalid color %q", ErrInvalid, text)
	}
	return c, nil
}

// InspectICCProfile 探测ICC配置文件头部、空间通道、默认渲染意图、可选ncl2命名专色表及可选clrt/clot/clro色料表与铺墨顺序
// 入参: data ICC配置文件完整字节
// 返回: *ICCProfileInfo 只读配置元数据, error 头部、标签、版本、命名色或色料表错误
func InspectICCProfile(data []byte) (*ICCProfileInfo, error) {
	profile, err := parseICCProfile(data)
	if err != nil {
		return nil, err
	}
	info := &ICCProfileInfo{
		Version:       profile.version,
		Class:         profile.class,
		ColorSpace:    profile.space,
		PCS:           profile.pcs,
		Channels:      profile.channels,
		DefaultIntent: RenderingIntent(profile.intent + 1),
	}
	if profile.class == "nmcl" || profile.tag("ncl2") != nil && (profile.pcs == "XYZ " || profile.pcs == "Lab ") {
		named, err := parseICCNamedColor(profile)
		if err != nil {
			return nil, err
		}
		info.NamedColors = make([]ICCNamedColor, len(named))
		for i, entry := range named {
			linear := iccMatrixColor(iccPCSDisplayMatrix, entry.xyz)
			info.NamedColors[i] = ICCNamedColor{
				Name:   entry.name,
				Prefix: entry.prefix,
				Suffix: entry.suffix,
				PCS:    entry.pcs,
				SRGB: color.NRGBA{
					R: colorQuantize8(renderLinearToSRGB(colorClamp(linear[0]))),
					G: colorQuantize8(renderLinearToSRGB(colorClamp(linear[1]))),
					B: colorQuantize8(renderLinearToSRGB(colorClamp(linear[2]))),
					A: 255,
				},
				Device: slices.Clone(entry.device),
			}
		}
	}
	colorants, err := parseICCColorantTable(profile, false)
	if err != nil {
		return nil, err
	}
	outputColorants, err := parseICCColorantTable(profile, true)
	if err != nil {
		return nil, err
	}
	order, err := parseICCColorantOrder(profile)
	if err != nil {
		return nil, err
	}
	info.Colorants = colorants
	info.OutputColorants = outputColorants
	info.ColorantOrder = order
	if len(colorants) > 0 {
		info.OrderedColorants = make([]string, len(colorants))
		if len(order) > 0 {
			for i, idx := range order {
				info.OrderedColorants[i] = colorants[idx].Name
			}
		} else {
			for i, entry := range colorants {
				info.OrderedColorants[i] = entry.Name
			}
		}
	}
	return info, nil
}

// newStreamColorResolver 创建绑定流式视图生命周期守卫的并发安全有界ICC缓存颜色解析器
// 入参: view 临时流式视图状态，回调结束后将关闭
// 返回: *ColorResolver 受视图生命周期守卫保护的颜色解析器
func newStreamColorResolver(view *streamPageView) *ColorResolver {
	return &ColorResolver{
		view:       view,
		entries:    make(map[string]*colorResolverEntry),
		maxEntries: colorResolverMaxProfiles,
	}
}

// finalizeResolvedColor 按打印色彩策略完成线性RGB后处理并填充解析颜色的线性、灰度及sRGB字段
// 入参: result 待填充解析颜色指针, linear 非预乘线性RGB分量, opts 色彩解析选项
// 返回: error 数值范围错误
func finalizeResolvedColor(result *ResolvedColor, linear [3]float64, opts ColorResolveOptions) error {
	outLinear, luminance, err := applyPrintLinearColor(linear, opts.Negative, opts.PrintColor)
	if err != nil {
		return err
	}
	srgb := [3]float64{
		renderLinearToSRGB(colorClamp(outLinear[0])),
		renderLinearToSRGB(colorClamp(outLinear[1])),
		renderLinearToSRGB(colorClamp(outLinear[2])),
	}
	result.Linear = outLinear
	result.Gray = renderLinearToSRGB(luminance)
	result.SRGB = color.NRGBA{
		R: colorQuantize8(srgb[0]),
		G: colorQuantize8(srgb[1]),
		B: colorQuantize8(srgb[2]),
		A: colorQuantize8(result.Alpha),
	}
	result.SRGB16 = color.NRGBA64{
		R: colorQuantize16(srgb[0]),
		G: colorQuantize16(srgb[1]),
		B: colorQuantize16(srgb[2]),
		A: colorQuantize16(result.Alpha),
	}
	return nil
}

// resolveLocalColor 在无需Reader及ICC配置文件的纯内存路径下解析sRGB与scRGB颜色
// 入参: value 待解析颜色, opts 色彩解析选项
// 返回: ResolvedColor 解析后的多空间颜色结果, error 参数、色彩空间、能力或数值范围错误
func resolveLocalColor(value Color, opts ColorResolveOptions) (ResolvedColor, error) {
	if !finite1(value.Alpha) || value.Alpha < 0 || value.Alpha > 1 {
		return ResolvedColor{}, fmt.Errorf("%w: invalid color alpha", ErrInvalid)
	}
	for _, component := range value.Components {
		if !finite1(component) {
			return ResolvedColor{}, fmt.Errorf("%w: non-finite color component", ErrInvalid)
		}
	}
	result := ResolvedColor{
		Space: value.Space,
		Alpha: value.Alpha,
	}
	var linear [3]float64
	switch value.Space {
	case ColorSRGB:
		if len(value.Components) != 3 {
			return ResolvedColor{}, fmt.Errorf("%w: sRGB color requires three components", ErrInvalid)
		}
		for i, component := range value.Components {
			if component < 0 || component > 1 {
				return ResolvedColor{}, fmt.Errorf("%w: sRGB component outside unit range", ErrInvalid)
			}
			linear[i] = renderSRGBToLinear(component)
		}
		result.ColorSpace = "sRGB"
	case ColorScRGB:
		if len(value.Components) != 3 {
			return ResolvedColor{}, fmt.Errorf("%w: scRGB color requires three components", ErrInvalid)
		}
		linear = [3]float64{value.Components[0], value.Components[1], value.Components[2]}
		result.ColorSpace = "scRGB"
	case ColorContext:
		return ResolvedColor{}, fmt.Errorf("%w: context color requires Reader or ColorResolver", ErrUnsupported)
	default:
		return ResolvedColor{}, fmt.Errorf("%w: unsupported color space", ErrInvalid)
	}
	if err := finalizeResolvedColor(&result, linear, opts); err != nil {
		return ResolvedColor{}, err
	}
	result.Components = slices.Clone(value.Components)
	return result, nil
}

// resolveICCNamedSpotMetadata 根据命名色配置、源色彩空间与各色调分量提取完整专色名、当前色调有效设备坐标及结构化专色列表
// 加色空间（RGB/GRAY）按1-tint*(1-value)向纸白缩放，减色空间按value*tint缩放；全零tint时保留全部专色条目与对应有效设备坐标
// 入参: space 命名色配置色彩空间标识, named 命名色表条目, tints 各命名色色调分量
// 返回: string 命中的完整专色名, []float64 单专色当前色调有效设备坐标或nil, []ResolvedSpotColor 结构化专色列表
func resolveICCNamedSpotMetadata(space string, named []iccNamedColor, tints []float64) (string, []float64, []ResolvedSpotColor) {
	additive := space == "RGB " || space == "GRAY"
	makeSpot := func(entry iccNamedColor, tint float64) ResolvedSpotColor {
		var fullDev, effDev []float64
		if len(entry.device) > 0 {
			fullDev = slices.Clone(entry.device)
			effDev = make([]float64, len(entry.device))
			if additive {
				for i, value := range entry.device {
					effDev[i] = 1 - tint*(1-value)
				}
			} else if tint > 0 {
				for i, value := range entry.device {
					effDev[i] = value * tint
				}
			}
		}
		return ResolvedSpotColor{
			Name:       entry.prefix + entry.name + entry.suffix,
			Tint:       tint,
			PCS:        entry.pcs,
			FullDevice: fullDev,
			Device:     effDev,
		}
	}
	var spots []ResolvedSpotColor
	for i, entry := range named {
		if tint := colorClamp(tints[i]); tint > 0 {
			spots = append(spots, makeSpot(entry, tint))
		}
	}
	if len(spots) == 0 {
		spots = make([]ResolvedSpotColor, len(named))
		for i, entry := range named {
			spots[i] = makeSpot(entry, 0)
		}
	}
	if len(spots) == 1 {
		return spots[0].Name, slices.Clone(spots[0].Device), spots
	}
	names := make([]string, len(spots))
	for i, spot := range spots {
		names[i] = spot.Name
	}
	return strings.Join(names, ", "), nil, spots
}

// applyPrintLinearColor 对非预乘线性RGB依次施加负片反相及灰度或黑白单色转换，并返回最终线性RGB与BT.709线性亮度
// 入参: linear 非预乘线性RGB分量, negative 是否启用负片反相, mode 打印输出色彩模式
// 返回: [3]float64 转换后的线性RGB分量, float64 归一化BT.709线性亮度, error 数值范围错误
func applyPrintLinearColor(linear [3]float64, negative bool, mode PrintColorMode) ([3]float64, float64, error) {
	if negative {
		for i := range 3 {
			linear[i] = renderSignedSRGBToLinear(1 - renderSignedLinearToSRGB(linear[i]))
		}
		if !finite3(linear[0], linear[1], linear[2]) {
			return [3]float64{}, 0, fmt.Errorf("%w: negative color arithmetic", ErrInvalid)
		}
	}
	luminance := colorClamp(0.2126*linear[0] + 0.7152*linear[1] + 0.0722*linear[2])
	if mode == PrintColorGrayscale || mode == PrintColorMonochrome {
		if mode == PrintColorMonochrome {
			if luminance >= 0.5 {
				luminance = 1
			} else {
				luminance = 0
			}
		}
		linear = [3]float64{luminance, luminance, luminance}
	}
	return linear, luminance, nil
}

// colorQuantize8 将归一化颜色或透明度分量四舍五入量化为八位无符号整数
// 入参: value 有限归一化分量
// 返回: uint8 八位量化结果
func colorQuantize8(value float64) uint8 {
	return uint8(math.Floor(colorClamp(value)*255 + 0.5))
}

// colorQuantize16 将归一化颜色或透明度分量四舍五入量化为十六位无符号整数
// 入参: value 有限归一化分量
// 返回: uint16 十六位量化结果
func colorQuantize16(value float64) uint16 {
	return uint16(math.Floor(colorClamp(value)*65535 + 0.5))
}

// parseColorHexUint32 零分配解析6位或8位sRGB十六进制色值
// 入参: digits 不含井号的十六进制数字串
// 返回: uint32 解析后的ARGB或RGB整型值, bool 是否全部为合法十六进制字符
func parseColorHexUint32(digits string) (uint32, bool) {
	var v uint32
	for i := range len(digits) {
		d := opcHex(digits[i])
		if d < 0 {
			return 0, false
		}
		v = v<<4 | uint32(d)
	}
	return v, true
}

// isColorDecimal 零分配校验十进制颜色分量词法，拒绝前导加号、指数及悬空小数点
// 入参: token 已去除首尾空白的分量文本
// 返回: bool 是否为合法十进制颜色分量
func isColorDecimal(token string) bool {
	if len(token) == 0 {
		return false
	}
	i := 0
	if token[0] == '-' {
		i = 1
		if i == len(token) {
			return false
		}
	}
	intDigits := 0
	for i < len(token) && token[i] >= '0' && token[i] <= '9' {
		intDigits++
		i++
	}
	if i == len(token) {
		return intDigits > 0
	}
	if token[i] != '.' {
		return false
	}
	i++
	fracDigits := 0
	for i < len(token) && token[i] >= '0' && token[i] <= '9' {
		fracDigits++
		i++
	}
	return i == len(token) && fracDigits > 0
}

// colorComponents 解析受数量限制的十进制颜色分量，拒绝指数和前导加号，优先命中Clinger 0-ULP精确快速解析
// 入参: text 逗号分隔文本, minimum 最少数量, maximum 最多数量
// 返回: []float64 有限分量, error 词法错误
func colorComponents(text string, minimum, maximum int) ([]float64, error) {
	count := strings.Count(text, ",") + 1
	if count < minimum || count > maximum {
		return nil, fmt.Errorf("%w: invalid color component count %d", ErrInvalid, count)
	}
	values := make([]float64, 0, count)
	rest := text
	for {
		token, tail, hasMore := strings.Cut(rest, ",")
		token = strings.Trim(token, " \t\r\n")
		if !isColorDecimal(token) {
			return nil, fmt.Errorf("%w: invalid color decimal %q", ErrInvalid, token)
		}
		value, ok := parseDecimalFloat64Fast(token)
		if !ok {
			var err error
			value, err = parseDecimalFloat64Slow(token)
			if err != nil || !finite1(value) {
				return nil, fmt.Errorf("%w: non-finite color component %q", ErrInvalid, token)
			}
		}
		values = append(values, value)
		if !hasMore {
			break
		}
		rest = tail
	}
	return values, nil
}

// colorClamp 将透明度或ICC输入分量裁剪到单位区间
// 入参: value 有限分量
// 返回: float64 裁剪结果
func colorClamp(value float64) float64 {
	return min(1, max(0, value))
}

// parseBrushColor 按固定布局命名空间解析颜色并校验ContextColor通道数范围
// 入参: text 颜色文本, namespace XPS或OpenXPS命名空间
// 返回: Color 颜色数据, error 颜色或方言错误
func parseBrushColor(text, namespace string) (Color, error) {
	if namespace != xpsNamespace && namespace != openXPSNamespace {
		return Color{}, fmt.Errorf("%w: invalid color namespace", ErrInvalid)
	}
	c, err := ParseColor(text)
	if err != nil {
		return Color{}, err
	}
	if namespace == xpsNamespace && c.Space == ColorContext && len(c.Components) < 3 {
		return Color{}, fmt.Errorf("%w: XPS ContextColor requires three to eight channels", ErrInvalid)
	}
	return c, nil
}

// brushPartReference 校验包内部件引用的基本语法形式，保留相对路径与Unicode文本
// 入参: value 待检查引用
// 返回: error 非法引用错误
func brushPartReference(value string) error {
	if value == "" || strings.HasPrefix(value, "//") {
		return fmt.Errorf("%w: invalid brush part reference %q", ErrInvalid, value)
	}
	fastASCII := true
	firstSegment := true
	for i := range len(value) {
		c := value[i]
		if opcPathByteTable[c] == 0 {
			fastASCII = false
			break
		}
		if c == '/' {
			firstSegment = false
		} else if c == ':' && firstSegment {
			fastASCII = false
			break
		}
	}
	if fastASCII {
		if strings.HasSuffix(value, "/") || strings.HasSuffix(value, "/.") || strings.HasSuffix(value, "/..") || value == "." || value == ".." {
			return fmt.Errorf("%w: brush reference identifies a directory", ErrInvalid)
		}
		return nil
	}
	if !utf8.ValidString(value) || strings.ContainsAny(value, "\\?#<>\"{}|^`") {
		return fmt.Errorf("%w: invalid brush part reference %q", ErrInvalid, value)
	}
	for _, c := range value {
		if c < 0x20 || c == 0x7f || c == 0xfffe || c == 0xffff {
			return fmt.Errorf("%w: invalid character in brush part reference", ErrInvalid)
		}
	}
	u, err := url.Parse(value)
	if err != nil || u.Scheme != "" || u.Host != "" || u.Opaque != "" || u.User != nil {
		return fmt.Errorf("%w: brush reference must identify a package part", ErrInvalid)
	}
	if strings.HasSuffix(value, "/") || strings.HasSuffix(value, "/.") || strings.HasSuffix(value, "/..") || value == "." || value == ".." {
		return fmt.Errorf("%w: brush reference identifies a directory", ErrInvalid)
	}
	return nil
}

// renderColorFromColor 将非预乘源颜色转换至目标工作空间并预乘alpha，sRGB目标裁剪色域
// 入参: c 非预乘颜色, space 目标合成空间
// 返回: renderColor 预乘颜色, error 颜色结构或未支持的颜色转换错误
func renderColorFromColor(c Color, space renderColorSpace) (renderColor, error) {
	if space != renderSRGB && space != renderScRGB {
		return renderColor{}, fmt.Errorf("%w: compositor color space", ErrUnsupported)
	}
	if !finite1(c.Alpha) {
		return renderColor{}, fmt.Errorf("%w: non-finite color alpha", ErrInvalid)
	}
	for _, value := range c.Components {
		if !finite1(value) {
			return renderColor{}, fmt.Errorf("%w: non-finite color component", ErrInvalid)
		}
	}
	if c.Space == ColorContext {
		return renderColor{}, fmt.Errorf("%w: ICC color transform requires a color backend", ErrUnsupported)
	}
	if c.Space != ColorSRGB && c.Space != ColorScRGB || len(c.Components) != 3 {
		return renderColor{}, fmt.Errorf("%w: compositor requires an RGB source color", ErrInvalid)
	}
	channels := [3]float64{c.Components[0], c.Components[1], c.Components[2]}
	for i, value := range channels {
		if c.Space == ColorSRGB {
			if value < 0 || value > 1 {
				return renderColor{}, fmt.Errorf("%w: sRGB component outside unit range", ErrInvalid)
			}
			if space == renderScRGB {
				channels[i] = renderSRGBToLinear(value)
			}
		} else if space == renderSRGB {
			channels[i] = renderLinearToSRGB(colorClamp(value))
		}
	}
	alpha := colorClamp(c.Alpha)
	if alpha == 0 {
		return renderColor{}, nil
	}
	return renderColor{channels[0] * alpha, channels[1] * alpha, channels[2] * alpha, alpha}, nil
}

// renderSRGBToLinear 将归一化sRGB分量解码为线性光值
// 入参: value 单位区间内的有限sRGB分量
// 返回: float64 对应线性分量
func renderSRGBToLinear(value float64) float64 {
	if value <= 0.04045 {
		return value / 12.92
	}
	return math.Pow((value+0.055)/1.055, 2.4)
}

// renderSignedSRGBToLinear 将带符号扩展色域sRGB分量按对称IEC 61966-2-1曲线解码为线性光值
// 入参: value 有限sRGB分量，允许小于零或大于一
// 返回: float64 对应线性分量
func renderSignedSRGBToLinear(value float64) float64 {
	magnitude := math.Abs(value)
	if magnitude <= 0.04045 {
		return value / 12.92
	}
	return math.Copysign(math.Pow((magnitude+0.055)/1.055, 2.4), value)
}

// makeSRGBByteToLinear 预计算八位无符号sRGB通道对应的线性光查找表
// 返回: [256]float64 逐比特等价于renderSRGBToLinear(imageByteToUnit[v])的查找表
func makeSRGBByteToLinear() [256]float64 {
	var table [256]float64
	for i := range table {
		table[i] = renderSRGBToLinear(float64(uint16(i)*257) / 65535)
	}
	return table
}

// makeSRGBEncodeThresh 预计算线性光量化为八位sRGB的255个精确单调阈值
// 返回: [255]float64 使renderLinearToSRGB8逐比特等价于原编码公式的阈值表
func makeSRGBEncodeThresh() [255]float64 {
	var table [255]float64
	for k := range table {
		v := renderSRGBToLinear((float64(k) + 0.5) / 255)
		for v > 0 && uint8(math.Floor(colorClamp(renderLinearToSRGB(math.Nextafter(v, 0)))*255+0.5)) > uint8(k) {
			v = math.Nextafter(v, 0)
		}
		for v < 1 && uint8(math.Floor(colorClamp(renderLinearToSRGB(v))*255+0.5)) <= uint8(k) {
			v = math.Nextafter(v, 1)
		}
		table[k] = v
	}
	return table
}

// renderLinearToSRGB8 使用单调线性阈值表将线性光分量精确量化为八位sRGB字节
// 入参: value 有限线性分量
// 返回: uint8 逐比特等价于uint8(math.Floor(colorClamp(renderLinearToSRGB(colorClamp(value)))*255+0.5))的字节值
func renderLinearToSRGB8(value float64) uint8 {
	if value <= 0 {
		return 0
	}
	if value >= 1 {
		return 255
	}
	i := 0
	if value >= srgbEncodeThresh[127] {
		i = 128
	}
	if value >= srgbEncodeThresh[i+63] {
		i += 64
	}
	if value >= srgbEncodeThresh[i+31] {
		i += 32
	}
	if value >= srgbEncodeThresh[i+15] {
		i += 16
	}
	if value >= srgbEncodeThresh[i+7] {
		i += 8
	}
	if value >= srgbEncodeThresh[i+3] {
		i += 4
	}
	if value >= srgbEncodeThresh[i+1] {
		i += 2
	}
	if value >= srgbEncodeThresh[i] {
		i++
	}
	return uint8(i)
}

// renderLinearToSRGB 将归一化线性分量编码为sRGB值，不变换alpha
// 入参: value 单位区间内的有限线性分量
// 返回: float64 对应sRGB分量
func renderLinearToSRGB(value float64) float64 {
	if value == 1 {
		return 1
	}
	if value <= 0.0031308 {
		return 12.92 * value
	}
	return 1.055*math.Pow(value, 1.0/2.4) - 0.055
}

// renderSourceOver 在同一工作空间执行预乘source-over合成，不在合成期间裁剪色域
// 入参: source 前景预乘颜色, destination 背景预乘颜色
// 返回: renderColor 合成结果, error 非法输入或浮点溢出错误
func renderSourceOver(source, destination renderColor) (renderColor, error) {
	if err := source.validate(); err != nil {
		return renderColor{}, err
	}
	if err := destination.validate(); err != nil {
		return renderColor{}, err
	}
	remaining := 1 - source.a
	result := renderColor{
		source.r + destination.r*remaining,
		source.g + destination.g*remaining,
		source.b + destination.b*remaining,
		source.a + destination.a*remaining,
	}
	if !finite4(result.r, result.g, result.b, result.a) {
		return renderColor{}, fmt.Errorf("%w: compositor arithmetic overflow", ErrInvalid)
	}
	return result, nil
}

// renderColorModulate 将不透明度与覆盖率施加于预乘RGB和alpha，下溢为零时安全归零
// 入参: c 预乘颜色, opacity 单位区间内的不透明度, coverage 单位区间内的覆盖率
// 返回: renderColor 调制结果, error 非法输入错误
func renderColorModulate(c renderColor, opacity, coverage float64) (renderColor, error) {
	if err := c.validate(); err != nil {
		return renderColor{}, err
	}
	if !finite2(opacity, coverage) || opacity < 0 || opacity > 1 || coverage < 0 || coverage > 1 {
		return renderColor{}, fmt.Errorf("%w: opacity or coverage outside unit range", ErrInvalid)
	}
	factor := opacity * coverage
	if factor == 0 {
		return renderColor{}, nil
	}
	result := renderColor{c.r * factor, c.g * factor, c.b * factor, c.a * factor}
	if result.a == 0 {
		return renderColor{}, nil
	}
	return result, nil
}

// renderColorToNRGBA 将工作空间预乘颜色还原、裁剪并量化为8位非预乘sRGB像素
// 入参: c 指定工作空间中的预乘颜色, space 工作空间
// 返回: color.NRGBA 非预乘sRGB像素, error 非法输入或未支持的工作空间错误
func renderColorToNRGBA(c renderColor, space renderColorSpace) (color.NRGBA, error) {
	if space != renderSRGB && space != renderScRGB {
		return color.NRGBA{}, fmt.Errorf("%w: compositor output color space", ErrUnsupported)
	}
	if err := c.validate(); err != nil {
		return color.NRGBA{}, err
	}
	alpha := uint8(math.Floor(c.a*255 + 0.5))
	if alpha == 0 {
		return color.NRGBA{}, nil
	}
	channels := [3]float64{c.r, c.g, c.b}
	var pixels [3]uint8
	if space == renderScRGB {
		for i, value := range channels {
			if value <= 0 {
				pixels[i] = 0
			} else if value >= c.a {
				pixels[i] = 255
			} else {
				pixels[i] = renderLinearToSRGB8(value / c.a)
			}
		}
		return color.NRGBA{R: pixels[0], G: pixels[1], B: pixels[2], A: alpha}, nil
	}
	for i, value := range channels {
		if value <= 0 {
			value = 0
		} else if value >= c.a {
			value = 1
		} else {
			value /= c.a
		}
		pixels[i] = uint8(math.Floor(colorClamp(value)*255 + 0.5))
	}
	return color.NRGBA{R: pixels[0], G: pixels[1], B: pixels[2], A: alpha}, nil
}

// renderColorToNRGBAToneMapped 按ITU-R BT.2446方法A将线性scRGB预乘颜色色调映射并量化为8位非预乘sRGB像素
// 入参: c 线性scRGB预乘颜色, peakNits HDR标称峰值亮度（cd/m²）
// 返回: color.NRGBA 非预乘sRGB像素, error 非法输入错误
func renderColorToNRGBAToneMapped(c renderColor, peakNits float64) (color.NRGBA, error) {
	if err := c.validate(); err != nil {
		return color.NRGBA{}, err
	}
	alpha := uint8(math.Floor(c.a*255 + 0.5))
	if alpha == 0 {
		return color.NRGBA{}, nil
	}
	mapped := renderBT2446MethodA([3]float64{c.r / c.a, c.g / c.a, c.b / c.a}, peakNits)
	return color.NRGBA{
		R: renderLinearToSRGB8(mapped[0]),
		G: renderLinearToSRGB8(mapped[1]),
		B: renderLinearToSRGB8(mapped[2]),
		A: alpha,
	}, nil
}

// parseICCNamedColor 读取namedColor2Type，区分设备坐标数与OpenXPS色调分量数
// 入参: profile 命名色配置文件
// 返回: []iccNamedColor 声明顺序的命名色, error 字段、编码或能力错误
func parseICCNamedColor(profile *iccProfile) ([]iccNamedColor, error) {
	if profile == nil || profile.pcs != "XYZ " && profile.pcs != "Lab " {
		return nil, fmt.Errorf("%w: ICC named connection space", ErrInvalid)
	}
	var colors []iccNamedColor
	err := walkICCNamedColor(profile, nil, true, func(count int, prefix, suffix, name string, pcs [3]uint16, devBytes []byte) error {
		if colors == nil {
			colors = make([]iccNamedColor, 0, count)
		}
		var pcsCoord, xyz [3]float64
		if profile.pcs == "XYZ " {
			for axis := range 3 {
				xyz[axis] = float64(pcs[axis]) / 32768
			}
			pcsCoord = xyz
		} else if profile.version >= 0x04000000 {
			pcsCoord = [3]float64{float64(pcs[0]) * 100 / 65535, float64(pcs[1])*255/65535 - 128, float64(pcs[2])*255/65535 - 128}
			xyz = iccLabToXYZ(pcsCoord)
		} else {
			pcsCoord = [3]float64{min(100, float64(pcs[0])*100/65280), float64(pcs[1])/256 - 128, float64(pcs[2])/256 - 128}
			xyz = iccLabToXYZ(pcsCoord)
		}
		var dev []float64
		if len(devBytes) != 0 {
			device := len(devBytes) / 2
			dev = make([]float64, device)
			for axis := range device {
				dev[axis] = float64(binary.BigEndian.Uint16(devBytes[axis*2:])) / 65535
			}
		}
		colors = append(colors, iccNamedColor{name: name, prefix: prefix, suffix: suffix, pcs: pcsCoord, xyz: xyz, device: dev})
		return nil
	})
	if err != nil {
		return nil, err
	}
	return colors, nil
}

// iccNamedASCIIText 校验并提取零终止的7位ASCII命名色文本及NUL后全零填充，不解释名称为文件或资源引用
// 入参: data 固定长度原始字段
// 返回: string 去除终止符的ASCII文本, error 编码、终止或填充错误
func iccNamedASCIIText(data []byte) (string, error) {
	end := bytes.IndexByte(data, 0)
	if end < 0 {
		return "", fmt.Errorf("%w: ICC named ASCII termination", ErrInvalid)
	}
	for _, value := range data[:end] {
		if value > 127 {
			return "", fmt.Errorf("%w: ICC named ASCII encoding", ErrInvalid)
		}
	}
	for _, value := range data[end:] {
		if value != 0 {
			return "", fmt.Errorf("%w: ICC named ASCII padding", ErrInvalid)
		}
	}
	return string(data[:end]), nil
}

// parseICCCurve 解析curveType及五种parametricCurveType，返回未计末尾对齐的字节数
// 入参: data 曲线定义及可能的后续数据
// 返回: iccCurve 曲线, int 本曲线字节数, error 数据或资源错误
func parseICCCurve(data []byte) (iccCurve, int, error) {
	if len(data) < 12 || binary.BigEndian.Uint32(data[4:]) != 0 {
		return iccCurve{}, 0, fmt.Errorf("%w: ICC curve header", ErrInvalid)
	}
	switch string(data[:4]) {
	case "curv":
		count := uint64(binary.BigEndian.Uint32(data[8:]))
		if count > (uint64(len(data))-12)/2 {
			return iccCurve{}, 0, fmt.Errorf("%w: ICC curve sample data", ErrInvalid)
		}
		size := uint64(12) + 2*count
		curve := iccCurve{kind: iccCurveIdentity}
		if count == 1 {
			curve.kind = iccCurveGamma
			curve.parameters[0] = float64(binary.BigEndian.Uint16(data[12:])) / 256
		} else if count > 1 {
			curve.kind = iccCurveSampled
			curve.values = data[12:size]
			curve.precision = 2
		}
		return curve, int(size), nil
	case "para":
		function := binary.BigEndian.Uint16(data[8:])
		if function > 4 {
			return iccCurve{}, 0, fmt.Errorf("%w: ICC parametric curve function", ErrUnsupported)
		}
		if binary.BigEndian.Uint16(data[10:]) != 0 {
			return iccCurve{}, 0, fmt.Errorf("%w: ICC parametric curve reserved field", ErrInvalid)
		}
		count := [5]int{1, 3, 4, 5, 7}[function]
		size := 12 + 4*count
		if len(data) < size {
			return iccCurve{}, 0, fmt.Errorf("%w: ICC parametric curve parameters", ErrInvalid)
		}
		curve := iccCurve{kind: iccCurveParametric, function: function}
		for i := range count {
			curve.parameters[i] = iccFixed(data[12+i*4:])
		}
		if (function == 1 || function == 2) && curve.parameters[1] == 0 {
			return iccCurve{}, 0, fmt.Errorf("%w: ICC parametric curve division", ErrInvalid)
		}
		return curve, size, nil
	default:
		return iccCurve{}, 0, fmt.Errorf("%w: ICC curve type %q", ErrUnsupported, string(data[:4]))
	}
}

// prepareICCInverseCurve 验证TRC并缓存求逆所需的端点及幂分段边界
// 入参: curve 原始曲线, ctx 取消Context
// 返回: iccInverseCurve 可直接求逆的曲线, error 能力、数值或取消错误
func prepareICCInverseCurve(curve iccCurve, ctx context.Context) (iccInverseCurve, error) {
	if err := validateICCInverseCurve(curve, ctx); err != nil {
		return iccInverseCurve{}, err
	}
	first, _ := curve.evaluate(0)
	last, _ := curve.evaluate(1)
	result := iccInverseCurve{curve: curve, first: first, last: last}
	if curve.kind == iccCurveParametric && curve.function >= 3 && curve.parameters[4] > 0 && curve.parameters[4] < 1 {
		result.upper, _ = curve.evaluate(curve.parameters[4])
	}
	return result, nil
}

// validateICCInverseCurve 检查可逆TRC的单调性，平坦段允许采用最左侧广义逆
// 入参: c 已解析曲线, ctx 取消Context
// 返回: error 非单调、常量、数值或取消错误
func validateICCInverseCurve(c iccCurve, ctx context.Context) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	a, err := c.evaluate(0)
	if err != nil {
		return err
	}
	b, err := c.evaluate(1)
	if err != nil {
		return err
	}
	if a == b {
		return fmt.Errorf("%w: constant ICC target curve", ErrUnsupported)
	}
	points := []float64{0, 1}
	if c.kind == iccCurveSampled {
		count := len(c.values) / c.precision
		previous := a
		for i := 1; i < count; i++ {
			if i&1023 == 0 {
				if err := checkContext(ctx); err != nil {
					return err
				}
			}
			value := iccInverseCurveSample(c, i)
			if b > a && value < previous || b < a && value > previous {
				return fmt.Errorf("%w: nonmonotonic ICC target curve", ErrUnsupported)
			}
			previous = value
		}
	} else if c.kind == iccCurveParametric {
		p := c.parameters
		boundary := 0.0
		if c.function == 1 || c.function == 2 {
			boundary = -p[2] / p[1]
		} else if c.function >= 3 {
			boundary = p[4]
		}
		if boundary > 0 && boundary < 1 {
			points = append(points, math.Nextafter(boundary, 0), boundary, math.Nextafter(boundary, 1))
		}
		if c.function == 0 && p[0] <= 0 || c.function != 0 && (p[0] <= 0 || p[1] <= 0) || c.function >= 3 && p[3] < 0 {
			return fmt.Errorf("%w: ICC target parametric curve inverse", ErrUnsupported)
		}
		if c.function >= 3 && boundary < 1 && p[1]*max(0, boundary)+p[2] < 0 {
			return fmt.Errorf("%w: ICC target curve power domain", ErrUnsupported)
		}
	}
	slices.Sort(points)
	previous := a
	for _, point := range points {
		value, err := c.evaluate(point)
		if err != nil {
			return err
		}
		if b > a && value < previous || b < a && value > previous {
			return fmt.Errorf("%w: discontinuous ICC target curve inverse", ErrUnsupported)
		}
		previous = value
	}
	return checkContext(ctx)
}

// inverseICCCurve 求已验证TRC的最左侧广义逆，超出曲线值域时取最近端点
// 入参: prepared 已准备的单调曲线, value 有限目标值
// 返回: float64 单位区间设备分量
func inverseICCCurve(prepared iccInverseCurve, value float64) float64 {
	c := prepared.curve
	if c.kind == iccCurveIdentity {
		return colorClamp(value)
	}
	if c.kind == iccCurveGamma {
		return math.Pow(colorClamp(value), 1/c.parameters[0])
	}
	a, b := prepared.first, prepared.last
	increasing := b > a
	if increasing && value <= a || !increasing && value >= a {
		return 0
	}
	if increasing && value > b || !increasing && value < b {
		return 1
	}
	if c.kind == iccCurveSampled {
		count := len(c.values) / c.precision
		low, high := 0, count-1
		for low < high {
			mid := low + (high-low)/2
			v := iccInverseCurveSample(c, mid)
			if increasing && v < value || !increasing && v > value {
				low = mid + 1
			} else {
				high = mid
			}
		}
		if low == 0 {
			return 0
		}
		x0, x1 := float64(low-1)/float64(count-1), float64(low)/float64(count-1)
		y0, y1 := iccInverseCurveSample(c, low-1), iccInverseCurveSample(c, low)
		if y0 == y1 {
			return x0
		}
		return x0 + (x1-x0)*(value-y0)/(y1-y0)
	}
	p := c.parameters
	if c.function == 0 {
		return colorClamp(math.Pow(value, 1/p[0]))
	}
	offset, boundary := 0.0, -p[2]/p[1]
	if c.function == 2 {
		offset = p[3]
	}
	if c.function >= 3 {
		boundary = p[4]
		linearOffset := 0.0
		if c.function == 4 {
			offset, linearOffset = p[5], p[6]
		}
		if boundary > 0 {
			limit := min(1, boundary)
			if value <= colorClamp(p[3]*limit+linearOffset) && p[3] > 0 {
				return min(limit, colorClamp((value-linearOffset)/p[3]))
			}
			if boundary < 1 {
				if value <= prepared.upper {
					return boundary
				}
			}
		}
	}
	return colorClamp(max(boundary, (math.Pow(max(0, value-offset), 1/p[0])-p[2])/p[1]))
}

// iccInverseCurveSample 读取已验证采样表的节点值，不对整数索引重复执行曲线插值
// 入参: curve 有效采样曲线, index 有效节点索引
// 返回: float64 归一化节点值
func iccInverseCurveSample(curve iccCurve, index int) float64 {
	if curve.precision == 1 {
		return float64(curve.values[index]) / 255
	}
	return float64(binary.BigEndian.Uint16(curve.values[index*2:])) / 65535
}

// decodeICCCLUT 将三维或四维ICC查找表一次性解码为本机序浮点切片，避免逐像素大端解码开销
// 入参: data 查找表原始字节, precision 精度(1/2/4), grid 各轴网格点数
// 返回: []float64 解码后的本机序查找表，非三维或四维表或超出上限时返回nil
func decodeICCCLUT(data []byte, precision int, grid []int) []float64 {
	if len(grid) != 3 && len(grid) != 4 {
		return nil
	}
	if precision != 1 && precision != 2 && precision != 4 {
		return nil
	}
	total := len(data) / precision
	if total <= 0 || total > 1<<22 {
		return nil
	}
	out := make([]float64, total)
	switch precision {
	case 1:
		for i, v := range data[:total] {
			out[i] = float64(v) / 255
		}
	case 2:
		for i := range total {
			out[i] = float64(binary.BigEndian.Uint16(data[i*2:])) / 65535
		}
	case 4:
		for i := range total {
			out[i] = float64(math.Float32frombits(binary.BigEndian.Uint32(data[i*4:])))
		}
	}
	return out
}

// parseICCLUT 解析lut8Type和lut16Type，仅在XYZ输入时读取矩阵并检查全部表格范围后再建立视图
// 入参: data 标签字节, inputXYZ 输入是否为XYZ空间
// 返回: *iccPipeline 转换阶段, error 数据、能力或资源错误
func parseICCLUT(data []byte, inputXYZ bool) (*iccPipeline, error) {
	if len(data) < 48 || binary.BigEndian.Uint32(data[4:]) != 0 || data[11] != 0 {
		return nil, fmt.Errorf("%w: ICC LUT header", ErrInvalid)
	}
	precision, inputEntries, outputEntries, offset := 1, 256, 256, 48
	switch string(data[:4]) {
	case "mft1":
	case "mft2":
		if len(data) < 52 {
			return nil, fmt.Errorf("%w: ICC LUT16 header", ErrInvalid)
		}
		precision, offset = 2, 52
		inputEntries = int(binary.BigEndian.Uint16(data[48:]))
		outputEntries = int(binary.BigEndian.Uint16(data[50:]))
		if inputEntries < 2 || inputEntries > 4096 || outputEntries < 2 || outputEntries > 4096 {
			return nil, fmt.Errorf("%w: ICC LUT16 table count", ErrInvalid)
		}
	default:
		return nil, fmt.Errorf("%w: ICC LUT type %q", ErrUnsupported, string(data[:4]))
	}
	inputs, outputs, points := int(data[8]), int(data[9]), int(data[10])
	if inputs == 0 || outputs == 0 {
		return nil, fmt.Errorf("%w: ICC LUT channels", ErrInvalid)
	}
	if inputs > iccMaxChannels || outputs > iccMaxChannels {
		return nil, fmt.Errorf("%w: ICC LUT channel count", ErrUnsupported)
	}
	if points < 2 {
		return nil, fmt.Errorf("%w: ICC LUT grid", ErrInvalid)
	}
	var matrix iccStage
	useMatrix := false
	if inputXYZ {
		if inputs != 3 {
			return nil, fmt.Errorf("%w: ICC XYZ LUT input count", ErrInvalid)
		}
		matrix = iccStage{kind: iccStageMatrix}
		for i := range 9 {
			matrix.matrix[i] = iccFixed(data[12+4*i:])
			want := 0.0
			if i%4 == 0 {
				want = 1
			}
			if matrix.matrix[i] != want {
				useMatrix = true
			}
		}
	}
	cells := uint64(outputs)
	for range inputs {
		if cells > uint64(len(data))/uint64(points) {
			return nil, fmt.Errorf("%w: ICC LUT grid size", ErrInvalid)
		}
		cells *= uint64(points)
	}
	inputBytes := inputs * inputEntries * precision
	outputBytes := outputs * outputEntries * precision
	if cells > uint64(len(data))/uint64(precision) || uint64(offset+inputBytes+outputBytes)+cells*uint64(precision) > uint64(len(data)) {
		return nil, fmt.Errorf("%w: ICC LUT data size", ErrInvalid)
	}
	p := &iccPipeline{inputs: inputs, outputs: outputs, legacyLab: precision == 2, inputPrecision: precision}
	if useMatrix {
		p.stages = append(p.stages, matrix)
	}
	input := iccStage{kind: iccStageCurves}
	for i := range inputs {
		first := offset + i*inputEntries*precision
		input.curves = append(input.curves, iccCurve{kind: iccCurveSampled, precision: precision, values: data[first : first+inputEntries*precision]})
	}
	p.stages = append(p.stages, input)
	offset += inputBytes
	clut := iccStage{kind: iccStageCLUT, precision: precision, outputs: outputs, data: data[offset : offset+int(cells)*precision]}
	for range inputs {
		clut.grid = append(clut.grid, points)
	}
	clut.clut = decodeICCCLUT(clut.data, precision, clut.grid)
	p.stages = append(p.stages, clut)
	offset += len(clut.data)
	output := iccStage{kind: iccStageCurves}
	for i := range outputs {
		first := offset + i*outputEntries*precision
		output.curves = append(output.curves, iccCurve{kind: iccCurveSampled, precision: precision, values: data[first : first+outputEntries*precision]})
	}
	p.stages = append(p.stages, output)
	return p, nil
}

// parseICCMultiLUT 解析正向或反向多阶段查找表，检查允许的阶段组合和共享曲线
// 入参: data lutAtoBType或lutBtoAType标签
// 返回: *iccPipeline 转换管线, error 数据、能力或资源错误
func parseICCMultiLUT(data []byte) (*iccPipeline, error) {
	if len(data) < 32 || binary.BigEndian.Uint32(data[4:]) != 0 || binary.BigEndian.Uint16(data[10:]) != 0 {
		return nil, fmt.Errorf("%w: ICC multi-stage LUT header", ErrInvalid)
	}
	reverse := string(data[:4]) == "mBA "
	if !reverse && string(data[:4]) != "mAB " {
		return nil, fmt.Errorf("%w: ICC multi-stage LUT type", ErrUnsupported)
	}
	inputs, outputs := int(data[8]), int(data[9])
	if inputs == 0 || outputs == 0 {
		return nil, fmt.Errorf("%w: ICC multi-stage LUT channels", ErrInvalid)
	}
	if inputs > iccMaxChannels || outputs > iccMaxChannels {
		return nil, fmt.Errorf("%w: ICC multi-stage LUT channel count", ErrUnsupported)
	}
	var offsets [5]uint64
	for i := range offsets {
		offsets[i] = uint64(binary.BigEndian.Uint32(data[12+4*i:]))
		if offsets[i] != 0 && (offsets[i] < 32 || offsets[i]%4 != 0 || offsets[i] >= uint64(len(data))) {
			return nil, fmt.Errorf("%w: ICC multi-stage LUT offset", ErrInvalid)
		}
	}
	if offsets[0] == 0 || (offsets[1] == 0) != (offsets[2] == 0) || (offsets[3] == 0) != (offsets[4] == 0) || inputs != outputs && offsets[3] == 0 {
		return nil, fmt.Errorf("%w: ICC multi-stage LUT combination", ErrInvalid)
	}
	curveChannels := outputs
	lastChannels := inputs
	if reverse {
		curveChannels, lastChannels = inputs, outputs
	}
	if offsets[1] != 0 && curveChannels != 3 {
		return nil, fmt.Errorf("%w: ICC multi-stage matrix channels", ErrInvalid)
	}
	var stages [5]iccStage
	var ranges []iccStageRange
	for _, index := range []int{0, 2, 4} {
		if offsets[index] == 0 {
			continue
		}
		count := curveChannels
		if index == 4 {
			count = lastChannels
		}
		stage, spans, err := iccEmbeddedCurves(data, offsets[index], count)
		if err != nil {
			return nil, err
		}
		stages[index] = stage
		ranges = append(ranges, spans...)
	}
	if offsets[1] != 0 {
		at := offsets[1]
		if at+48 > uint64(len(data)) {
			return nil, fmt.Errorf("%w: ICC multi-stage matrix data", ErrInvalid)
		}
		stages[1].kind = iccStageMatrix
		for i := range 12 {
			stages[1].matrix[i] = iccFixed(data[at+uint64(i)*4:])
		}
		ranges = append(ranges, iccStageRange{offset: at, size: 48})
	}
	if offsets[3] != 0 {
		stage, size, err := iccEmbeddedCLUT(data[offsets[3]:], inputs, outputs)
		if err != nil {
			return nil, err
		}
		stages[3] = stage
		ranges = append(ranges, iccStageRange{offset: offsets[3], size: uint64(size)})
	}
	slices.SortFunc(ranges, func(a, b iccStageRange) int {
		if value := cmp.Compare(a.offset, b.offset); value != 0 {
			return value
		}
		return cmp.Compare(a.size, b.size)
	})
	for i := 1; i < len(ranges); i++ {
		a, b := ranges[i-1], ranges[i]
		if b.offset < a.offset+a.size && (!a.curve || !b.curve || a.offset != b.offset || a.size != b.size) {
			return nil, fmt.Errorf("%w: overlapping ICC processing elements", ErrInvalid)
		}
	}
	p := &iccPipeline{inputs: inputs, outputs: outputs}
	order := []int{4, 3, 2, 1, 0}
	if reverse {
		order = []int{0, 1, 2, 3, 4}
	}
	for _, index := range order {
		if offsets[index] != 0 {
			p.stages = append(p.stages, stages[index])
		}
	}
	return p, nil
}

// iccEmbeddedCurves 读取顺序排列的逐通道曲线，并保留各曲线独立范围以校验共享
// 入参: data 标签字节, offset 首条曲线偏移, count 通道数
// 返回: iccStage 曲线阶段, []iccStageRange 曲线范围, error 曲线或对齐错误
func iccEmbeddedCurves(data []byte, offset uint64, count int) (iccStage, []iccStageRange, error) {
	stage := iccStage{kind: iccStageCurves}
	var ranges []iccStageRange
	for index := range count {
		if offset >= uint64(len(data)) {
			return iccStage{}, nil, fmt.Errorf("%w: ICC embedded curve offset", ErrInvalid)
		}
		curve, size, err := parseICCCurve(data[offset:])
		if err != nil {
			return iccStage{}, nil, err
		}
		ranges = append(ranges, iccStageRange{offset, uint64(size), true})
		stage.curves = append(stage.curves, curve)
		end := offset + uint64(size)
		next := (end + 3) &^ uint64(3)
		if next > uint64(len(data)) {
			if index == count-1 && end == uint64(len(data)) {
				break
			}
			return iccStage{}, nil, fmt.Errorf("%w: ICC curve alignment", ErrInvalid)
		}
		for _, value := range data[end:next] {
			if value != 0 {
				return iccStage{}, nil, fmt.Errorf("%w: ICC curve padding", ErrInvalid)
			}
		}
		offset = next
	}
	return stage, ranges, nil
}

// iccEmbeddedCLUT 读取各轴独立网格的八位或十六位表，不为表格分配副本
// 入参: data CLUT定义及后续数据, inputs 输入通道数, outputs 输出通道数
// 返回: iccStage 查找表阶段, int 元素字节数, error 数据或资源错误
func iccEmbeddedCLUT(data []byte, inputs, outputs int) (iccStage, int, error) {
	if len(data) < 20 || inputs < 1 || inputs > iccMaxChannels || outputs < 1 || outputs > iccMaxChannels {
		return iccStage{}, 0, fmt.Errorf("%w: ICC embedded CLUT header", ErrInvalid)
	}
	precision := int(data[16])
	if precision != 1 && precision != 2 || data[17] != 0 || data[18] != 0 || data[19] != 0 {
		return iccStage{}, 0, fmt.Errorf("%w: ICC embedded CLUT precision", ErrInvalid)
	}
	for _, value := range data[inputs:16] {
		if value != 0 {
			return iccStage{}, 0, fmt.Errorf("%w: ICC unused CLUT grid", ErrInvalid)
		}
	}
	stage := iccStage{kind: iccStageCLUT, precision: precision, outputs: outputs}
	cells := uint64(outputs)
	for _, value := range data[:inputs] {
		if value < 2 {
			return iccStage{}, 0, fmt.Errorf("%w: ICC embedded CLUT grid", ErrInvalid)
		}
		if cells > uint64(len(data)-20)/uint64(precision)/uint64(value) {
			return iccStage{}, 0, fmt.Errorf("%w: ICC embedded CLUT size", ErrInvalid)
		}
		cells *= uint64(value)
		stage.grid = append(stage.grid, int(value))
	}
	size := 20 + int(cells)*precision
	stage.data = data[20:size]
	stage.clut = decodeICCCLUT(stage.data, precision, stage.grid)
	return stage, size, nil
}

// iccFloat32 解码大端IEEE 754单精度浮点数并校验有限性
// 入参: data 至少四字节切片
// 返回: float64 有限浮点值, error 非有限数值错误
func iccFloat32(data []byte) (float64, error) {
	value := float64(math.Float32frombits(binary.BigEndian.Uint32(data)))
	if !finite1(value) {
		return 0, fmt.Errorf("%w: ICC non-finite float32", ErrInvalid)
	}
	return value, nil
}

// parseICCMultiProcess 解析ICC v4.3 multiProcessElementsType浮点管线，支持cvst、matf、clut、bACS与eACS
// 入参: data mpet标签完整字节
// 返回: *iccPipeline 无裁剪浮点转换管线, error 格式、能力或资源错误
func parseICCMultiProcess(data []byte) (*iccPipeline, error) {
	if len(data) < 16 || string(data[:4]) != "mpet" || binary.BigEndian.Uint32(data[4:]) != 0 {
		return nil, fmt.Errorf("%w: ICC multi-process header", ErrInvalid)
	}
	inputs, outputs := int(binary.BigEndian.Uint16(data[8:])), int(binary.BigEndian.Uint16(data[10:]))
	if inputs == 0 || outputs == 0 {
		return nil, fmt.Errorf("%w: ICC multi-process channels", ErrInvalid)
	}
	if inputs > iccMaxChannels || outputs > iccMaxChannels {
		return nil, fmt.Errorf("%w: ICC multi-process channel count", ErrUnsupported)
	}
	count := uint64(binary.BigEndian.Uint32(data[12:]))
	if count > (uint64(len(data))-16)/8 {
		return nil, fmt.Errorf("%w: ICC multi-process table", ErrInvalid)
	}
	first := uint64(16) + 8*count
	if count == 0 {
		if inputs != outputs {
			return nil, fmt.Errorf("%w: ICC empty multi-process channels", ErrInvalid)
		}
		return &iccPipeline{inputs: inputs, outputs: outputs, floating: true}, nil
	}
	positions := make([]iccTag, int(count))
	ranges := make([]iccTag, int(count))
	for i := range count {
		entry := data[16+8*i : 24+8*i]
		pos := iccTag{offset: binary.BigEndian.Uint32(entry[:4]), size: binary.BigEndian.Uint32(entry[4:])}
		if uint64(pos.offset) < first || pos.offset%4 != 0 || pos.size < 12 || uint64(pos.offset)+uint64(pos.size) > uint64(len(data)) {
			return nil, fmt.Errorf("%w: ICC multi-process element range", ErrInvalid)
		}
		positions[i] = pos
		ranges[i] = pos
	}
	slices.SortFunc(ranges, func(a, b iccTag) int {
		if value := cmp.Compare(a.offset, b.offset); value != 0 {
			return value
		}
		return cmp.Compare(a.size, b.size)
	})
	for i := 1; i < len(ranges); i++ {
		a, b := ranges[i-1], ranges[i]
		if uint64(b.offset) < uint64(a.offset)+uint64(a.size) && a != b {
			return nil, fmt.Errorf("%w: overlapping ICC multi-process elements", ErrInvalid)
		}
	}
	p := &iccPipeline{inputs: inputs, outputs: outputs, floating: true}
	current := inputs
	for _, pos := range positions {
		elem := data[uint64(pos.offset) : uint64(pos.offset)+uint64(pos.size)]
		if binary.BigEndian.Uint32(elem[4:]) != 0 {
			return nil, fmt.Errorf("%w: ICC process element reserved field", ErrInvalid)
		}
		inCh, outCh := int(binary.BigEndian.Uint16(elem[8:])), int(binary.BigEndian.Uint16(elem[10:]))
		if inCh != current || outCh == 0 {
			return nil, fmt.Errorf("%w: ICC process element channels", ErrInvalid)
		}
		if inCh > iccMaxChannels || outCh > iccMaxChannels {
			return nil, fmt.Errorf("%w: ICC process element channel count", ErrUnsupported)
		}
		switch string(elem[:4]) {
		case "bACS", "eACS":
			if len(elem) != 16 || inCh != outCh {
				return nil, fmt.Errorf("%w: ICC ACS process element", ErrInvalid)
			}
		case "matf":
			total := uint64(outCh)*uint64(inCh) + uint64(outCh)
			if uint64(len(elem)) != 12+4*total {
				return nil, fmt.Errorf("%w: ICC matrix process element size", ErrInvalid)
			}
			matrix := make([]float64, int(total))
			for i := range matrix {
				v, err := iccFloat32(elem[12+4*i:])
				if err != nil {
					return nil, err
				}
				matrix[i] = v
			}
			p.stages = append(p.stages, iccStage{kind: iccStageFloatMatrix, floatMatrix: matrix, inputs: inCh, outputs: outCh})
		case "clut":
			if len(elem) < 28 {
				return nil, fmt.Errorf("%w: ICC float CLUT header", ErrInvalid)
			}
			for _, unused := range elem[12+inCh : 28] {
				if unused != 0 {
					return nil, fmt.Errorf("%w: ICC unused float CLUT grid", ErrInvalid)
				}
			}
			grid := make([]int, inCh)
			cells := uint64(outCh)
			avail := uint64(len(elem)-28) / 4
			for i := range inCh {
				g := int(elem[12+i])
				if g < 2 {
					return nil, fmt.Errorf("%w: ICC float CLUT grid", ErrInvalid)
				}
				if cells > avail/uint64(g) {
					return nil, fmt.Errorf("%w: ICC float CLUT size", ErrInvalid)
				}
				cells *= uint64(g)
				grid[i] = g
			}
			if uint64(len(elem)-28) != cells*4 {
				return nil, fmt.Errorf("%w: ICC float CLUT length", ErrInvalid)
			}
			raw := elem[28:]
			var clut []float64
			if (inCh == 3 || inCh == 4) && cells <= 1<<22 {
				clut = make([]float64, int(cells))
				for i := range int(cells) {
					bits := binary.BigEndian.Uint32(raw[i*4:])
					if bits&0x7f800000 == 0x7f800000 {
						return nil, fmt.Errorf("%w: ICC float CLUT non-finite entry", ErrInvalid)
					}
					clut[i] = float64(math.Float32frombits(bits))
				}
			} else {
				for off := 0; off < len(raw); off += 4 {
					if binary.BigEndian.Uint32(raw[off:])&0x7f800000 == 0x7f800000 {
						return nil, fmt.Errorf("%w: ICC float CLUT non-finite entry", ErrInvalid)
					}
				}
			}
			p.stages = append(p.stages, iccStage{kind: iccStageCLUT, precision: 4, grid: grid, inputs: inCh, outputs: outCh, data: raw, clut: clut})
		case "cvst":
			if inCh != outCh {
				return nil, fmt.Errorf("%w: ICC curve set channels", ErrInvalid)
			}
			curves, err := parseICCCurveSet(elem, inCh)
			if err != nil {
				return nil, err
			}
			p.stages = append(p.stages, iccStage{kind: iccStageSegmentedCurves, segCurves: curves, inputs: inCh, outputs: outCh})
		default:
			return nil, fmt.Errorf("%w: ICC process element type %q", ErrUnsupported, string(elem[:4]))
		}
		current = outCh
	}
	if current != outputs {
		return nil, fmt.Errorf("%w: ICC multi-process output channels", ErrInvalid)
	}
	return p, nil
}

// parseICCCurveSet 解析cvst曲线集内各通道的偏移表与分段曲线定义，支持共享曲线与非紧邻布局
// 入参: data cvst元素完整字节, channels 通道数
// 返回: []iccSegmentedCurve 逐通道分段曲线, error 格式、能力或资源错误
func parseICCCurveSet(data []byte, channels int) ([]iccSegmentedCurve, error) {
	first := uint64(12) + 8*uint64(channels)
	if first > uint64(len(data)) {
		return nil, fmt.Errorf("%w: ICC curve set table", ErrInvalid)
	}
	positions := make([]iccTag, channels)
	ranges := make([]iccTag, channels)
	for i := range channels {
		entry := data[12+8*i : 20+8*i]
		pos := iccTag{offset: binary.BigEndian.Uint32(entry[:4]), size: binary.BigEndian.Uint32(entry[4:])}
		if uint64(pos.offset) < first || pos.offset%4 != 0 || pos.size < 12 || uint64(pos.offset)+uint64(pos.size) > uint64(len(data)) {
			return nil, fmt.Errorf("%w: ICC curve set entry range", ErrInvalid)
		}
		positions[i] = pos
		ranges[i] = pos
	}
	slices.SortFunc(ranges, func(a, b iccTag) int {
		if value := cmp.Compare(a.offset, b.offset); value != 0 {
			return value
		}
		return cmp.Compare(a.size, b.size)
	})
	for i := 1; i < len(ranges); i++ {
		a, b := ranges[i-1], ranges[i]
		if uint64(b.offset) < uint64(a.offset)+uint64(a.size) && a != b {
			return nil, fmt.Errorf("%w: overlapping ICC curve set entries", ErrInvalid)
		}
	}
	curves := make([]iccSegmentedCurve, channels)
	for i, pos := range positions {
		curve, err := parseICCSegmentedCurve(data[uint64(pos.offset) : uint64(pos.offset)+uint64(pos.size)])
		if err != nil {
			return nil, err
		}
		curves[i] = curve
	}
	return curves, nil
}

// parseICCSegmentedCurve 解析单通道curf分段曲线及内部的parf公式段与samf采样段
// 入参: data curf曲线完整字节
// 返回: iccSegmentedCurve 断点与分段列表, error 格式、能力或资源错误
func parseICCSegmentedCurve(data []byte) (iccSegmentedCurve, error) {
	if len(data) < 12 || string(data[:4]) != "curf" || binary.BigEndian.Uint32(data[4:]) != 0 || binary.BigEndian.Uint16(data[10:]) != 0 {
		return iccSegmentedCurve{}, fmt.Errorf("%w: ICC segmented curve header", ErrInvalid)
	}
	segCount := int(binary.BigEndian.Uint16(data[8:]))
	if segCount == 0 {
		return iccSegmentedCurve{}, fmt.Errorf("%w: ICC segmented curve count", ErrInvalid)
	}
	offset := uint64(12) + 4*uint64(segCount-1)
	if offset > uint64(len(data)) {
		return iccSegmentedCurve{}, fmt.Errorf("%w: ICC segmented curve breakpoints", ErrInvalid)
	}
	var breakpoints []float64
	if segCount > 1 {
		breakpoints = make([]float64, segCount-1)
		for i := range breakpoints {
			bp, err := iccFloat32(data[12+4*i:])
			if err != nil {
				return iccSegmentedCurve{}, err
			}
			if i > 0 && bp < breakpoints[i-1] {
				return iccSegmentedCurve{}, fmt.Errorf("%w: ICC segmented curve breakpoint order", ErrInvalid)
			}
			breakpoints[i] = bp
		}
	}
	segments := make([]iccFloatCurveSegment, segCount)
	for i := range segCount {
		if offset+12 > uint64(len(data)) || binary.BigEndian.Uint32(data[offset+4:]) != 0 {
			return iccSegmentedCurve{}, fmt.Errorf("%w: ICC curve segment header", ErrInvalid)
		}
		switch string(data[offset : offset+4]) {
		case "parf":
			fn := binary.BigEndian.Uint16(data[offset+8:])
			if binary.BigEndian.Uint16(data[offset+10:]) != 0 {
				return iccSegmentedCurve{}, fmt.Errorf("%w: ICC formula curve reserved field", ErrInvalid)
			}
			paramCount := 0
			switch fn {
			case 0:
				paramCount = 4
			case 1, 2:
				paramCount = 5
			default:
				return iccSegmentedCurve{}, fmt.Errorf("%w: ICC formula curve function %d", ErrUnsupported, fn)
			}
			end := offset + 12 + 4*uint64(paramCount)
			if end > uint64(len(data)) {
				return iccSegmentedCurve{}, fmt.Errorf("%w: ICC formula curve parameters", ErrInvalid)
			}
			seg := iccFloatCurveSegment{function: fn}
			for j := range paramCount {
				v, err := iccFloat32(data[offset+12+4*uint64(j):])
				if err != nil {
					return iccSegmentedCurve{}, err
				}
				seg.parameters[j] = v
			}
			segments[i] = seg
			offset = end
		case "samf":
			if i == 0 || i == segCount-1 {
				return iccSegmentedCurve{}, fmt.Errorf("%w: ICC sampled curve segment requires finite bounds", ErrInvalid)
			}
			count := uint64(binary.BigEndian.Uint32(data[offset+8:]))
			if count == 0 {
				return iccSegmentedCurve{}, fmt.Errorf("%w: ICC sampled curve segment count", ErrInvalid)
			}
			if count > (uint64(len(data))-offset-12)/4 {
				return iccSegmentedCurve{}, fmt.Errorf("%w: ICC sampled curve segment data", ErrInvalid)
			}
			end := offset + 12 + 4*count
			values := data[offset+12 : end]
			for pos := 0; pos < len(values); pos += 4 {
				if binary.BigEndian.Uint32(values[pos:])&0x7f800000 == 0x7f800000 {
					return iccSegmentedCurve{}, fmt.Errorf("%w: ICC sampled curve non-finite entry", ErrInvalid)
				}
			}
			prevLo, prevHi := 0.0, 0.0
			if i >= 2 {
				prevLo, prevHi = breakpoints[i-2], breakpoints[i-1]
			}
			startVal, err := segments[i-1].evaluateAt(breakpoints[i-1], prevLo, prevHi)
			if err != nil {
				return iccSegmentedCurve{}, err
			}
			segments[i] = iccFloatCurveSegment{sampled: true, values: values, startValue: startVal}
			offset = end
		default:
			return iccSegmentedCurve{}, fmt.Errorf("%w: ICC curve segment type %q", ErrUnsupported, string(data[offset:offset+4]))
		}
	}
	if offset != uint64(len(data)) {
		return iccSegmentedCurve{}, fmt.Errorf("%w: ICC segmented curve length", ErrInvalid)
	}
	return iccSegmentedCurve{breakpoints: breakpoints, segments: segments}, nil
}

// iccFloatPow 计算ICC浮点公式曲线的带符号保护幂运算
// 入参: base 底数, exp 指数
// 返回: float64 幂运算结果
func iccFloatPow(base, exp float64) float64 {
	switch {
	case exp == 0:
		return 1
	case base == 0:
		if exp < 0 {
			return math.MaxFloat32
		}
		return 0
	case base > 0 || math.Trunc(exp) == exp:
		return math.Pow(base, exp)
	case exp > 0:
		return -math.Pow(-base, exp)
	default:
		return 0
	}
}

// iccFloatClamp 将浮点中间结果安全钳位到ICC单精度有限范围，消除NaN与无穷大
// 入参: value 待保护的浮点值
// 返回: float64 有限单精度范围内的数值
func iccFloatClamp(value float64) float64 {
	if math.IsNaN(value) {
		return 0
	}
	if value > math.MaxFloat32 {
		return math.MaxFloat32
	}
	if value < -math.MaxFloat32 {
		return -math.MaxFloat32
	}
	return value
}

// imageCICPUsable 判断图像声明的CICP四元组是否包含需解析的色彩标识，全未指定时返回false
// 入参: cicp 图像CICP四元组
// 返回: bool 是否应由CICP管线接管
func imageCICPUsable(cicp *imageCICP) bool {
	return cicp != nil && !(cicp.primaries == 2 && cicp.transfer == 2 && cicp.matrix == 0)
}

// prepareImageCICP 校验并构建非JXR图像的H.273 CICP线性转换器，输出相对100cd/m²归一化的D65线性scRGB
// 入参: cicp 图像CICP四元组, channels 源颜色通道数, bits 每通道编码位深（8、16或0表示浮点）, hdrPeakNits 可选HDR峰值亮度
// 返回: *imageCICPTransform CICP转换器，未指定时为nil, error 不支持或非法的CICP参数错误
func prepareImageCICP(cicp *imageCICP, channels, bits int, hdrPeakNits float64) (*imageCICPTransform, error) {
	if !imageCICPUsable(cicp) {
		return nil, nil
	}
	if channels == 1 && cicp.primaries == 10 {
		return nil, fmt.Errorf("%w: CICP CIE XYZ primaries require three channels", ErrInvalid)
	}
	if cicp.matrix != 0 {
		return nil, fmt.Errorf("%w: unsupported CICP matrix %d for RGB/Gray image", ErrUnsupported, cicp.matrix)
	}
	transfer := cicp.transfer
	switch transfer {
	case 6, 14, 15:
		transfer = 1
	case 1, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18:
	default:
		return nil, fmt.Errorf("%w: unsupported CICP transfer %d", ErrUnsupported, cicp.transfer)
	}
	if cicp.primaries == 10 && transfer != 8 && transfer != 16 && transfer != 17 || transfer == 17 && cicp.primaries != 10 {
		return nil, fmt.Errorf("%w: unsupported CICP XYZ transfer combination", ErrUnsupported)
	}
	matrix, kr, kb, ok := cicpPrimariesMatrix(cicp.primaries)
	if !ok {
		return nil, fmt.Errorf("%w: unsupported CICP primaries %d", ErrUnsupported, cicp.primaries)
	}
	offset, scale := 0.0, 1.0
	if !cicp.fullRange {
		if bits >= 8 && bits <= 16 {
			maximum := math.Ldexp(1, bits) - 1
			step := math.Ldexp(1, bits-8)
			offset, scale = (16*step)/maximum, maximum/(219*step)
		} else {
			offset, scale = 16.0/256.0, 256.0/219.0
		}
	}
	hdr := transfer == 16 || transfer == 18
	peak := hdrPeakNits
	if hdr && peak <= 0 {
		if transfer == 16 {
			peak = 10000
		} else {
			peak = 1000
		}
	}
	var hlgLuma [3]float64
	if transfer == 18 {
		if cicp.primaries == 9 {
			hlgLuma = [3]float64{cicpBT2100Red, cicpBT2100Green, cicpBT2100Blue}
		} else {
			kg := 1 - kr - kb
			if kr < 0 || kg < 0 || kb < 0 {
				return nil, fmt.Errorf("%w: invalid CICP HLG primaries", ErrUnsupported)
			}
			hlgLuma = [3]float64{kr, kg, kb}
		}
	}
	return &imageCICPTransform{
		linearMatrix: matrix,
		hlgLuma:      hlgLuma,
		offset:       offset,
		scale:        scale,
		primaries:    cicp.primaries,
		transfer:     transfer,
		hdr:          hdr,
		peakNits:     peak,
	}, nil
}

// cicpPrimariesMatrix 由ITU-T H.273基色代码计算源线性RGB到D65线性sRGB矩阵及红蓝亮度权重
// 入参: code H.273基色代码
// 返回: [9]float64 源线性RGB到线性sRGB矩阵, float64 红基色亮度权重, float64 蓝基色亮度权重, bool 是否受支持
func cicpPrimariesMatrix(code uint8) ([9]float64, float64, float64, bool) {
	const d65x, d65y = 0.3127, 0.3290
	wx, wy := d65x, d65y
	var xy [3][2]float64
	switch code {
	case 1:
		return [9]float64{1, 0, 0, 0, 1, 0, 0, 0, 1}, 87098.0 / 409605, 12673.0 / 175545, true
	case 4:
		xy, wx, wy = [3][2]float64{{0.67, 0.33}, {0.21, 0.71}, {0.14, 0.08}}, 0.310, 0.316
	case 5:
		xy = [3][2]float64{{0.64, 0.33}, {0.29, 0.60}, {0.15, 0.06}}
	case 6, 7:
		xy = [3][2]float64{{0.630, 0.340}, {0.310, 0.595}, {0.155, 0.070}}
	case 8:
		xy, wx, wy = [3][2]float64{{0.681, 0.319}, {0.243, 0.692}, {0.145, 0.049}}, 0.310, 0.316
	case 9:
		xy = [3][2]float64{{0.708, 0.292}, {0.170, 0.797}, {0.131, 0.046}}
	case 10:
		return iccXYZD65ToLinearRGB, 0, 0, true
	case 11, 12:
		xy = [3][2]float64{{0.680, 0.320}, {0.265, 0.690}, {0.150, 0.060}}
		if code == 11 {
			wx, wy = 0.314, 0.351
		}
	case 22:
		xy = [3][2]float64{{0.630, 0.340}, {0.295, 0.605}, {0.155, 0.077}}
	default:
		return [9]float64{}, 0, 0, false
	}
	return cicpChromaticityToSRGB(xy, [2]float64{wx, wy})
}

// cicpChromaticityToSRGB 根据源基色与源白点色度推导经Bradford适配至D65线性sRGB的三阶矩阵
// 入参: xy 红绿蓝基色色度坐标, whiteXY 源白点色度坐标
// 返回: [9]float64 行优先线性RGB到线性sRGB矩阵, float64 红基色亮度权重, float64 蓝基色亮度权重, bool 矩阵是否有效
func cicpChromaticityToSRGB(xy [3][2]float64, whiteXY [2]float64) ([9]float64, float64, float64, bool) {
	wx, wy := whiteXY[0], whiteXY[1]
	if wx <= 0 || wy <= 0 || wx+wy >= 1 {
		return [9]float64{}, 0, 0, false
	}
	white := [3]float64{wx / wy, 1, (1 - wx - wy) / wy}
	var primaries [9]float64
	for col, p := range xy {
		primaries[col] = p[0]
		primaries[3+col] = p[1]
		primaries[6+col] = 1 - p[0] - p[1]
	}
	invPrimaries, err := iccInverseMatrix(primaries)
	if err != nil {
		return [9]float64{}, 0, 0, false
	}
	scale := iccMatrixColor(invPrimaries, white)
	for row := range 3 {
		for col := range 3 {
			primaries[row*3+col] *= scale[col]
		}
	}
	d65 := [3]float64{0.3127 / 0.3290, 1, (1 - 0.3127 - 0.3290) / 0.3290}
	coneSrc, coneDst := iccMatrixColor(cicpBradford, white), iccMatrixColor(cicpBradford, d65)
	adapt := cicpBradford
	for row := range 3 {
		for col := range 3 {
			adapt[row*3+col] *= coneDst[row] / coneSrc[row]
		}
	}
	cat := cicpMulMatrix3(cicpBradfordInverse, adapt)
	xyzToSRGB := cicpMulMatrix3(iccXYZD65ToLinearRGB, cat)
	out := cicpMulMatrix3(xyzToSRGB, primaries)
	for _, v := range out {
		if !finite1(v) {
			return [9]float64{}, 0, 0, false
		}
	}
	return out, primaries[3], primaries[5], true
}

// cicpMulMatrix3 计算两个行优先三阶矩阵的乘积
// 入参: a 左矩阵, b 右矩阵
// 返回: [9]float64 乘积矩阵
func cicpMulMatrix3(a, b [9]float64) [9]float64 {
	var out [9]float64
	for row := range 3 {
		for col := range 3 {
			for k := range 3 {
				out[row*3+col] += a[row*3+k] * b[k*3+col]
			}
		}
	}
	return out
}

// cicpSDRInverseTransfer 反解ITU-T H.273的SDR及线性传递特性
// 入参: value 非线性分量, transfer 规范化传递特性编号
// 返回: float64 线性光分量
func cicpSDRInverseTransfer(value float64, transfer uint8) float64 {
	switch transfer {
	case 4:
		return math.Pow(max(0, value), 2.2)
	case 5:
		return math.Pow(max(0, value), 2.8)
	case 8:
		return value
	case 9, 10:
		if value <= 0 {
			return 0
		}
		decades := 2.5
		if transfer == 9 {
			decades = 2
		}
		return math.Pow(10, decades*(value-1))
	case 17:
		return (52.37 / 48) * math.Pow(colorClamp(value), 2.6)
	}
	alpha, beta, slope, power := 1.099296826809442, 0.018053968510807, 4.5, 1/0.45
	switch transfer {
	case 7:
		alpha, beta, slope, power = 1.1115721959217313, 0.022821585529445028, 4, 1/0.45
	case 13:
		alpha, beta, slope, power = 1.055, 0.0031308, 12.92, 2.4
	}
	if transfer == 12 && value < -slope*beta/4 {
		return -math.Pow((alpha-1-4*value)/alpha, power) / 4
	}
	magnitude := value
	if transfer == 11 {
		magnitude = math.Abs(value)
	}
	if magnitude <= beta*slope {
		return value / slope
	}
	return math.Copysign(math.Pow((magnitude+alpha-1)/alpha, power), value)
}

// cicpHDRInverseTransfer 将PQ转换为相对10000 cd/m²的显示光或将HLG转换为场景光
// 入参: value 非线性HDR分量, transfer 16(PQ)或18(HLG)
// 返回: float64 线性光强度
func cicpHDRInverseTransfer(value float64, transfer uint8) float64 {
	value = colorClamp(value)
	if transfer == 16 {
		root := math.Pow(value, 1/cicpPQM2)
		return math.Pow(max(root-cicpPQC1, 0)/(cicpPQC2-cicpPQC3*root), 1/cicpPQM1)
	}
	if value <= 0.5 {
		return value * value / 3
	}
	return (math.Exp((value-cicpHLGC)/cicpHLGA) + cicpHLGB) / 12
}

// cicpHLGDisplayLight 按BT.2100-2参考峰值亮度及表5注5f系统伽马公式将HLG场景光转换为归一化显示光，防护极小峰值与极小亮度溢出
// 入参: rgb 线性场景RGB, weights 场景亮度权重, peakNits 参考显示峰值亮度
// 返回: [3]float64 相对peakNits归一化的显示光RGB
func cicpHLGDisplayLight(rgb, weights [3]float64, peakNits float64) [3]float64 {
	luma := weights[0]*rgb[0] + weights[1]*rgb[1] + weights[2]*rgb[2]
	if !(luma > 0) || !finite1(luma) {
		return [3]float64{}
	}
	if !(peakNits > 0) || !finite1(peakNits) {
		peakNits = 1000
	}
	gamma := 1.2
	if peakNits != 1000 {
		if peakNits >= 400 && peakNits <= 2000 {
			gamma = 1.2 + 0.42*math.Log10(peakNits/1000)
		} else {
			gamma = 1.2 * math.Pow(1.111, math.Log2(peakNits)-math.Log2(1000))
		}
	}
	gain := math.Pow(luma, gamma-1)
	lumaGamma := 0.0
	lumaLog := 0.0
	hasFallback := false
	for i := range rgb {
		if rgb[i] == 0 {
			continue
		}
		if finite1(gain) {
			if value := rgb[i] * gain; finite1(value) {
				rgb[i] = value
				continue
			}
		}
		if !hasFallback {
			lumaGamma, lumaLog, hasFallback = math.Pow(luma, gamma), math.Log(luma), true
		}
		if value := (rgb[i] / luma) * lumaGamma; finite1(value) {
			rgb[i] = value
			continue
		}
		value := math.Copysign(math.Exp(math.Log(math.Abs(rgb[i]))+(gamma-1)*lumaLog), rgb[i])
		if !finite1(value) {
			value = math.Copysign(math.MaxFloat64, rgb[i])
		}
		rgb[i] = value
	}
	return rgb
}

// renderBT2446MethodA 按ITU-R BT.2446方法A将相对100cd/m²的线性scRGB映射至100cd/m²线性sRGB，低于100cd/m²恒等裁剪并在100至200cd/m²按对数权重平滑过渡
// 入参: linearSRGB 相对100cd/m²归一化的线性scRGB, peakNits HDR标称峰值亮度（cd/m²）
// 返回: [3]float64 映射后的100cd/m²线性sRGB
func renderBT2446MethodA(linearSRGB [3]float64, peakNits float64) [3]float64 {
	if !(peakNits > 0) || !finite1(peakNits) {
		return linearSRGB
	}
	var clamped [3]float64
	if peakNits < 200 {
		for i, v := range linearSRGB {
			if v > 1 {
				clamped[i] = 1
			} else if v > 0 {
				clamped[i] = v
			}
		}
		if peakNits <= 100 {
			return clamped
		}
	}
	bt2020 := iccMatrixColor(cicpSRGBToBT2020, linearSRGB)
	invPeak := 100.0 / peakNits
	var rgb [3]float64
	for i, v := range bt2020 {
		scaled := v * invPeak
		if !(scaled > 0) {
			rgb[i] = 0
		} else if scaled >= 1 {
			rgb[i] = 1
		} else {
			rgb[i] = math.Pow(scaled, 1/2.4)
		}
	}
	luma := cicpBT2100Red*rgb[0] + cicpBT2100Green*rgb[1] + cicpBT2100Blue*rgb[2]
	var mapped [3]float64
	if luma > 0 {
		hdrRho := 32 * math.Pow(peakNits/10000, 1/2.4)
		perceptual := math.Log1p(hdrRho*luma) / math.Log1p(hdrRho)
		var compressed float64
		switch {
		case perceptual <= 0.7399:
			compressed = 1.0770 * perceptual
		case perceptual < 0.9909:
			compressed = (-1.1510*perceptual+2.7811)*perceptual - 0.6302
		default:
			compressed = 0.5*perceptual + 0.5
		}
		sdr := math.Expm1(cicpBT2446SDRLog*compressed) / cicpBT2446SDRRho
		gain := sdr / (1.1 * luma)
		cb, cr := gain*(rgb[2]-luma)/1.8814, gain*(rgb[0]-luma)/1.4746
		yPrime := sdr - max(0.1*cr, 0)
		red := yPrime + 2*(1-cicpBT2100Red)*cr
		blue := yPrime + 2*(1-cicpBT2100Blue)*cb
		green := (yPrime - cicpBT2100Red*red - cicpBT2100Blue*blue) / cicpBT2100Green
		sdrBT2020 := [3]float64{
			math.Pow(max(0, red), 2.4),
			math.Pow(max(0, green), 2.4),
			math.Pow(max(0, blue), 2.4),
		}
		mapped = iccMatrixColor(cicpBT2020ToSRGB, sdrBT2020)
	}
	if peakNits < 200 {
		t := math.Log2(peakNits / 100)
		for i := range mapped {
			mapped[i] = clamped[i]*(1-t) + mapped[i]*t
		}
	}
	return mapped
}

// parseICCColorantTable 解析ICC规范clrt输入色料表或DeviceLink的clot输出色料表标签
// 入参: profile 已解析ICC配置, output 是否解析clot输出色料表
// 返回: []ICCColorant 按声明顺序排列的色料条目，缺失目标标签时返回nil, error 结构、编码或通道数错误
func parseICCColorantTable(profile *iccProfile, output bool) ([]ICCColorant, error) {
	tag := "clrt"
	if output {
		tag = "clot"
	}
	data := profile.tag(tag)
	if data == nil {
		return nil, nil
	}
	return parseICCColorantTableData(data, profile, output, false, nil)
}

// parseICCColorantTableData 统一校验并解析clrt/clot色料表二进制载荷，供读写两侧复用
// 严格拒绝空色料名、重复色料名及NUL后非零填充；DeviceLink配置按ICC.1规范跳过PCS与SRGB转换
// 入参: data 色料表原始标签字节, p 已解析ICC配置, output 是否为DeviceLink输出色料表, strictSize 是否禁止尾随对齐填充字节, step 可选取消检查回调
// 返回: []ICCColorant 解析后的色料条目列表, error 结构、类型、编码、通道数、重复名或取消错误
func parseICCColorantTableData(data []byte, p *iccProfile, output, strictSize bool, step func() error) ([]ICCColorant, error) {
	if err := iccMetadataType(data, "clrt"); err != nil {
		return nil, err
	}
	if len(data) < 12 {
		return nil, fmt.Errorf("%w: ICC colorant table header", ErrInvalid)
	}
	channels := p.channels
	if output {
		if p.class != "link" {
			return nil, fmt.Errorf("%w: ICC output colorant profile class", ErrInvalid)
		}
		channels = iccColorChannels(p.pcs)
	}
	if channels == 0 {
		return nil, fmt.Errorf("%w: ICC colorant channels", ErrUnsupported)
	}
	count := uint64(binary.BigEndian.Uint32(data[8:]))
	if count == 0 || count > iccMaxChannels || count != uint64(channels) {
		return nil, fmt.Errorf("%w: ICC colorant table count", ErrInvalid)
	}
	const stride = 38
	expected := uint64(12) + count*stride
	if strictSize {
		if uint64(len(data)) != expected {
			return nil, fmt.Errorf("%w: ICC colorant table size", ErrInvalid)
		}
	} else {
		if uint64(len(data)) < expected || uint64(len(data))-expected > 3 {
			return nil, fmt.Errorf("%w: ICC colorant table size", ErrInvalid)
		}
		for _, value := range data[expected:] {
			if value != 0 {
				return nil, fmt.Errorf("%w: ICC colorant table padding", ErrInvalid)
			}
		}
	}
	names := make(map[string]bool, int(count))
	entries := make([]ICCColorant, int(count))
	for i := range count {
		if step != nil {
			if err := step(); err != nil {
				return nil, err
			}
		}
		row := data[12+i*stride : 12+(i+1)*stride]
		name, err := iccNamedASCIIText(row[:32])
		if err != nil {
			return nil, err
		}
		if name == "" {
			return nil, fmt.Errorf("%w: ICC empty colorant name", ErrInvalid)
		}
		if names[name] {
			return nil, fmt.Errorf("%w: ICC duplicate colorant name", ErrInvalid)
		}
		names[name] = true
		var pcsCoord [3]float64
		var srgb color.NRGBA
		if p.class != "link" {
			var raw [3]uint16
			for axis := range 3 {
				raw[axis] = binary.BigEndian.Uint16(row[32+axis*2:])
			}
			var xyz [3]float64
			hasXYZ := false
			if p.pcs == "XYZ " {
				for axis := range 3 {
					xyz[axis] = float64(raw[axis]) / 32768
				}
				pcsCoord, hasXYZ = xyz, true
			} else if p.pcs == "Lab " {
				if p.version >= 0x04000000 {
					pcsCoord = [3]float64{float64(raw[0]) * 100 / 65535, float64(raw[1])*255/65535 - 128, float64(raw[2])*255/65535 - 128}
				} else {
					pcsCoord = [3]float64{min(100, float64(raw[0])*100/65280), float64(raw[1])/256 - 128, float64(raw[2])/256 - 128}
				}
				xyz, hasXYZ = iccLabToXYZ(pcsCoord), true
			} else {
				for axis := range 3 {
					pcsCoord[axis] = float64(raw[axis]) / 65535
				}
			}
			if hasXYZ {
				linear := iccMatrixColor(iccPCSDisplayMatrix, xyz)
				srgb = color.NRGBA{
					R: colorQuantize8(renderLinearToSRGB(colorClamp(linear[0]))),
					G: colorQuantize8(renderLinearToSRGB(colorClamp(linear[1]))),
					B: colorQuantize8(renderLinearToSRGB(colorClamp(linear[2]))),
					A: 255,
				}
			}
		}
		entries[i] = ICCColorant{Name: name, PCS: pcsCoord, SRGB: srgb}
	}
	return entries, nil
}

// parseICCColorantOrder 解析ICC规范clro色料顺序标签，校验长度为设备通道数的完整无重复置换
// 入参: profile 已解析ICC配置
// 返回: []uint8 零基色料通道顺序索引，缺失clro时返回nil, error 结构、通道数或索引置换错误
func parseICCColorantOrder(profile *iccProfile) ([]uint8, error) {
	data := profile.tag("clro")
	if data == nil {
		return nil, nil
	}
	if len(data) < 12 || string(data[:4]) != "clro" || binary.BigEndian.Uint32(data[4:]) != 0 {
		return nil, fmt.Errorf("%w: ICC colorant order header", ErrInvalid)
	}
	count := uint64(binary.BigEndian.Uint32(data[8:]))
	if count == 0 || count > iccMaxChannels || int(count) != profile.channels {
		return nil, fmt.Errorf("%w: ICC colorant order count", ErrInvalid)
	}
	expected := uint64(12) + count
	if uint64(len(data)) < expected || uint64(len(data))-expected > 3 {
		return nil, fmt.Errorf("%w: ICC colorant order size", ErrInvalid)
	}
	for _, value := range data[expected:] {
		if value != 0 {
			return nil, fmt.Errorf("%w: ICC colorant order padding", ErrInvalid)
		}
	}
	var seen [iccMaxChannels]bool
	order := make([]uint8, int(count))
	for i := range int(count) {
		idx := data[12+i]
		if uint64(idx) >= count || seen[idx] {
			return nil, fmt.Errorf("%w: ICC colorant order index", ErrInvalid)
		}
		seen[idx] = true
		order[i] = idx
	}
	return order, nil
}

// parseICCProfile 校验ICC封装和标签范围，输入在配置文件使用期间不得修改
// 入参: data 配置文件字节
// 返回: *iccProfile 只读配置文件, error 数据、版本或资源错误
func parseICCProfile(data []byte) (*iccProfile, error) {
	if len(data) < 132 || string(data[36:40]) != "acsp" {
		return nil, fmt.Errorf("%w: ICC profile header", ErrInvalid)
	}
	size := uint64(binary.BigEndian.Uint32(data))
	if size < 132 || size > uint64(len(data)) {
		return nil, fmt.Errorf("%w: ICC profile length", ErrInvalid)
	}
	data = data[:size]
	version := binary.BigEndian.Uint32(data[8:])
	if version>>24 != 2 && version>>24 != 4 {
		return nil, fmt.Errorf("%w: ICC profile version", ErrUnsupported)
	}
	intent := binary.BigEndian.Uint32(data[64:])
	if intent > 3 {
		return nil, fmt.Errorf("%w: ICC rendering intent", ErrInvalid)
	}
	p := &iccProfile{data: data, tags: make(map[string]iccTag), version: version, class: string(data[12:16]), space: string(data[16:20]), pcs: string(data[20:24]), intent: intent}
	switch p.class {
	case "scnr", "mntr", "prtr", "link", "spac", "abst", "nmcl":
	default:
		return nil, fmt.Errorf("%w: ICC profile class %q", ErrUnsupported, p.class)
	}
	p.channels = iccColorChannels(p.space)
	if p.channels == 0 {
		return nil, fmt.Errorf("%w: ICC data color space %q", ErrUnsupported, p.space)
	}
	if p.class != "link" && p.pcs != "XYZ " && p.pcs != "Lab " {
		return nil, fmt.Errorf("%w: ICC connection space %q", ErrInvalid, p.pcs)
	}
	count := uint64(binary.BigEndian.Uint32(data[128:]))
	if count > (size-132)/12 {
		return nil, fmt.Errorf("%w: ICC tag directory", ErrInvalid)
	}
	end := uint64(132) + 12*count
	ranges := make([]iccTag, 0, int(count))
	for i := range count {
		entry := data[132+i*12 : 132+(i+1)*12]
		name := string(entry[:4])
		if _, exists := p.tags[name]; exists {
			return nil, fmt.Errorf("%w: duplicate ICC tag %q", ErrInvalid, name)
		}
		tag := iccTag{binary.BigEndian.Uint32(entry[4:]), binary.BigEndian.Uint32(entry[8:])}
		if uint64(tag.offset) < end || tag.offset%4 != 0 || tag.size < 8 || uint64(tag.offset)+uint64(tag.size) > size {
			return nil, fmt.Errorf("%w: ICC tag %q range", ErrInvalid, name)
		}
		p.tags[name] = tag
		ranges = append(ranges, tag)
	}
	slices.SortFunc(ranges, func(a, b iccTag) int {
		if value := cmp.Compare(a.offset, b.offset); value != 0 {
			return value
		}
		return cmp.Compare(a.size, b.size)
	})
	for i := 1; i < len(ranges); i++ {
		previous, current := ranges[i-1], ranges[i]
		if uint64(current.offset) < uint64(previous.offset)+uint64(previous.size) && current != previous {
			return nil, fmt.Errorf("%w: overlapping ICC tag data", ErrInvalid)
		}
	}
	return p, nil
}

// iccColorChannels 取得ICC定义的通道数，保留合法的多通道空间供转换能力单独判断
// 入参: signature 四字节色彩空间标识
// 返回: int 通道数，未知空间为零
func iccColorChannels(signature string) int {
	switch signature {
	case "GRAY":
		return 1
	case "RGB ", "XYZ ", "Lab ", "Luv ", "YCbr", "Yxy ", "HSV ", "HLS ", "CMY ":
		return 3
	case "CMYK":
		return 4
	}
	if len(signature) != 4 || signature[1:] != "CLR" {
		return 0
	}
	if signature[0] >= '2' && signature[0] <= '9' {
		return int(signature[0] - '0')
	}
	if signature[0] >= 'A' && signature[0] <= 'F' {
		return int(signature[0]-'A') + 10
	}
	return 0
}

// iccFixed 解码ICC有符号15.16定点数
// 入参: data 已检查长度的四字节数值
// 返回: float64 精确表示的定点值
func iccFixed(data []byte) float64 {
	return float64(int32(binary.BigEndian.Uint32(data))) / 65536
}

// iccXYZ 读取单个XYZ标签值，不提前裁剪配置文件的色彩空间参数
// 入参: data 标签字节
// 返回: [3]float64 XYZ三分量, error 标签错误
func iccXYZ(data []byte) ([3]float64, error) {
	if len(data) != 20 || string(data[:4]) != "XYZ " || binary.BigEndian.Uint32(data[4:]) != 0 {
		return [3]float64{}, fmt.Errorf("%w: ICC XYZ tag", ErrInvalid)
	}
	return [3]float64{iccFixed(data[8:]), iccFixed(data[12:]), iccFixed(data[16:])}, nil
}

// validateCreatedICCHeader 按ICC版本校验新写入配置文件的头部、白点、标识及外层数据布局
// 入参: p 已解析且保持不变的配置文件, ctx 可选取消Context
// 返回: error 头部、数据布局、标识校验或取消错误
func validateCreatedICCHeader(p *iccProfile, ctx context.Context) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	if p == nil || len(p.data) < 132 {
		return fmt.Errorf("%w: ICC profile header", ErrInvalid)
	}
	data := p.data
	if uint64(binary.BigEndian.Uint32(data)) != uint64(len(data)) || string(data[36:40]) != "acsp" {
		return fmt.Errorf("%w: ICC profile size or signature", ErrInvalid)
	}
	if data[8]>>4 > 9 || data[8]&15 > 9 || data[9]>>4 > 9 || data[9]&15 > 9 || binary.BigEndian.Uint16(data[10:]) != 0 {
		return fmt.Errorf("%w: ICC profile version encoding", ErrInvalid)
	}
	if data[8] != 2 && data[8] != 4 {
		return fmt.Errorf("%w: ICC profile major version", ErrUnsupported)
	}
	if err := validateCreatedICCSpaces(data); err != nil {
		return err
	}
	if err := validateCreatedICCDate(data[24:36]); err != nil {
		return err
	}
	switch platform := string(data[40:44]); platform {
	case "\x00\x00\x00\x00", "APPL", "MSFT", "SGI ", "SUNW":
	case "TGNT":
		if data[8] != 2 {
			return fmt.Errorf("%w: ICC primary platform %q", ErrUnsupported, platform)
		}
	default:
		return fmt.Errorf("%w: ICC primary platform %q", ErrUnsupported, platform)
	}
	if binary.BigEndian.Uint32(data[64:]) > 3 {
		return fmt.Errorf("%w: ICC rendering intent", ErrInvalid)
	}
	white := [3]float64{iccFixed(data[68:]), iccFixed(data[72:]), iccFixed(data[76:])}
	if !iccD50White(binary.BigEndian.Uint32(data[8:]), white) {
		return fmt.Errorf("%w: ICC PCS illuminant must be D50", ErrInvalid)
	}
	if data[8] == 4 && data[9]>>4 == 4 && binary.BigEndian.Uint32(data[60:])&^uint32(15) != 0 {
		return fmt.Errorf("%w: ICC reserved device attributes", ErrInvalid)
	}
	var reserved [28]byte
	if data[8] == 4 && !bytes.Equal(data[100:128], reserved[:]) {
		return fmt.Errorf("%w: ICC reserved profile header", ErrInvalid)
	}
	if err := validateCreatedICCLayout(p, ctx); err != nil {
		return err
	}
	if data[8] == 4 {
		return validateCreatedICCIdentity(data, ctx)
	}
	return checkContext(ctx)
}

// iccDisplayWhite 判断v4显示类白点是否符合D50约束，不对其他版本或类别施加显示类限制
// 入参: p 已解析的配置文件, white 从XYZType解码的白点
// 返回: bool 是否满足显示类白点约束，配置文件为nil时为false
func iccDisplayWhite(p *iccProfile, white [3]float64) bool {
	if p == nil {
		return false
	}
	if p.version>>24 != 4 || p.class != "mntr" {
		return true
	}
	return iccD50White(p.version, white)
}

// iccReadDisplayWhite 校验读取路径的显示类白点，放宽ICCv4.0至v4.2非D50白点而对v4.3及以上保持D50约束
// 入参: p 已解析的配置文件, white 从XYZType解码的白点
// 返回: bool 是否满足读取路径显示类白点约束
func iccReadDisplayWhite(p *iccProfile, white [3]float64) bool {
	if p.version>>24 != 4 || p.class != "mntr" || p.version>>20&15 < 3 {
		return true
	}
	return iccD50White(p.version, white)
}

// iccSelectTransformTag 按ICC.1:2010优先级选择源或目标转换标签，v4优先采用浮点管线并排除抽象配置的D2B3路由
// 入参: profile 已解析配置文件, intent ICC渲染意图, forward 是否为设备到PCS方向
// 返回: string 选中标签名, []byte 标签字节，未找到为空
func iccSelectTransformTag(profile *iccProfile, intent uint32, forward bool) (string, []byte) {
	if profile.class == "abst" {
		if !forward {
			return "", nil
		}
		if profile.version>>24 == 4 {
			if data := profile.tag("D2B0"); data != nil {
				return "D2B0", data
			}
		}
		if data := profile.tag("A2B0"); data != nil {
			return "A2B0", data
		}
		return "", nil
	}
	var candidates []string
	if profile.version>>24 == 4 {
		if forward {
			candidates = [4][]string{
				{"D2B0", "A2B0"},
				{"D2B1", "A2B1", "D2B0", "A2B0"},
				{"D2B2", "A2B2", "D2B0", "A2B0"},
				{"D2B3", "D2B1", "A2B1", "D2B0", "A2B0"},
			}[intent]
		} else {
			candidates = [4][]string{
				{"B2D0", "B2A0"},
				{"B2D1", "B2A1", "B2D0", "B2A0"},
				{"B2D2", "B2A2", "B2D0", "B2A0"},
				{"B2D3", "B2D1", "B2A1", "B2D0", "B2A0"},
			}[intent]
		}
	} else if forward {
		candidates = [4][]string{{"A2B0"}, {"A2B1", "A2B0"}, {"A2B2", "A2B0"}, {"A2B1", "A2B0"}}[intent]
	} else {
		candidates = [4][]string{{"B2A0"}, {"B2A1", "B2A0"}, {"B2A2", "B2A0"}, {"B2A1", "B2A0"}}[intent]
	}
	for _, name := range candidates {
		if data := profile.tag(name); data != nil {
			return name, data
		}
	}
	return "", nil
}

// iccD50White 按ICC版本校验s15Fixed16编码的D50标准白点
// 入参: version 配置文件版本, white 从XYZNumber解码的白点
// 返回: bool 是否符合当前版本的D50判定规则
func iccD50White(version uint32, white [3]float64) bool {
	for i, component := range []int64{9642, 10000, 8249} {
		scaled := white[i] * 65536
		if !(scaled >= -2147483648 && scaled <= 2147483647) || scaled != float64(int32(scaled)) {
			return false
		}
		value := int64(scaled)
		if version>>24 == 4 && version>>20&15 >= 4 {
			difference := value*10000 - component*65536
			if difference <= -32768 || difference >= 32768 {
				return false
			}
		} else if value != (component*65536+5000)/10000 {
			return false
		}
	}
	return true
}

// validateCreatedICCSpaces 校验设备空间、连接空间及抽象配置文件的PCS输入约束
// 入参: data 已检查长度的配置文件头
// 返回: error 配置文件类别或色彩空间错误
func validateCreatedICCSpaces(data []byte) error {
	class, space, pcs := string(data[12:16]), string(data[16:20]), string(data[20:24])
	switch class {
	case "scnr", "mntr", "prtr", "link", "spac", "abst", "nmcl":
	default:
		return fmt.Errorf("%w: ICC profile class %q", ErrUnsupported, class)
	}
	if iccColorChannels(space) == 0 {
		return fmt.Errorf("%w: ICC data color space %q", ErrUnsupported, space)
	}
	if class == "link" {
		if iccColorChannels(pcs) == 0 {
			return fmt.Errorf("%w: ICC DeviceLink output color space %q", ErrUnsupported, pcs)
		}
	} else if pcs != "XYZ " && pcs != "Lab " {
		return fmt.Errorf("%w: ICC connection space %q", ErrInvalid, pcs)
	}
	if class == "abst" && space != "XYZ " && space != "Lab " {
		return fmt.Errorf("%w: ICC abstract profile input must be PCS", ErrInvalid)
	}
	return nil
}

// validateCreatedICCDate 校验创建时间的公历日期及时分秒，不推测时区或限制年份为四位
// 入参: data 十二字节dateTimeNumber
// 返回: error 日期或时间分量错误
func validateCreatedICCDate(data []byte) error {
	year, month, day := int(binary.BigEndian.Uint16(data)), int(binary.BigEndian.Uint16(data[2:])), int(binary.BigEndian.Uint16(data[4:]))
	hour, minute, second := int(binary.BigEndian.Uint16(data[6:])), int(binary.BigEndian.Uint16(data[8:])), int(binary.BigEndian.Uint16(data[10:]))
	if month < 1 || month > 12 || day < 1 || day > 31 || hour > 23 || minute > 59 || second > 59 {
		return fmt.Errorf("%w: ICC profile creation time", ErrInvalid)
	}
	date := time.Date(year, time.Month(month), day, hour, minute, second, 0, time.UTC)
	if date.Day() != day {
		return fmt.Errorf("%w: ICC profile creation date", ErrInvalid)
	}
	return nil
}

// validateCreatedICCLayout 校验共享标签及对齐填充，仅对v4.4要求所有唯一数据连续排列
// 入参: p 已解析的配置文件, ctx 可选取消Context
// 返回: error 标签共用头、范围、对齐或取消错误
func validateCreatedICCLayout(p *iccProfile, ctx context.Context) error {
	data := p.data
	count := uint64(binary.BigEndian.Uint32(data[128:]))
	if count > (uint64(len(data))-132)/12 || count != uint64(len(p.tags)) {
		return fmt.Errorf("%w: ICC tag directory", ErrInvalid)
	}
	end := uint64(132) + 12*count
	ranges := make([]iccTag, 0, len(p.tags))
	for _, tag := range p.tags {
		if err := checkContext(ctx); err != nil {
			return err
		}
		if uint64(tag.offset) < end || tag.offset%4 != 0 || tag.size < 8 || uint64(tag.offset)+uint64(tag.size) > uint64(len(data)) {
			return fmt.Errorf("%w: ICC tag data range", ErrInvalid)
		}
		ranges = append(ranges, tag)
	}
	slices.SortFunc(ranges, func(a, b iccTag) int {
		if result := cmp.Compare(a.offset, b.offset); result != 0 {
			return result
		}
		return cmp.Compare(a.size, b.size)
	})
	var previous iccTag
	for _, tag := range ranges {
		if err := checkContext(ctx); err != nil {
			return err
		}
		if tag == previous {
			continue
		}
		if uint64(tag.offset) < end {
			return fmt.Errorf("%w: overlapping ICC tag data", ErrInvalid)
		}
		if data[8] == 4 && (previous.size == 0 || data[9]>>4 == 4) && uint64(tag.offset) != end {
			return fmt.Errorf("%w: ICC tag data gap", ErrInvalid)
		}
		start := uint64(tag.offset)
		if binary.BigEndian.Uint32(data[start+4:]) != 0 {
			return fmt.Errorf("%w: ICC reserved tag header", ErrInvalid)
		}
		end = start + uint64(tag.size)
		if data[8] == 4 {
			aligned := (end + 3) &^ uint64(3)
			if aligned > uint64(len(data)) {
				return fmt.Errorf("%w: ICC truncated tag padding", ErrInvalid)
			}
			for _, value := range data[end:aligned] {
				if value != 0 {
					return fmt.Errorf("%w: ICC nonzero tag padding", ErrInvalid)
				}
			}
			end = aligned
		}
		previous = tag
	}
	if data[8] == 4 && end != uint64(len(data)) {
		return fmt.Errorf("%w: ICC trailing profile data", ErrInvalid)
	}
	return checkContext(ctx)
}

// validateCreatedICCIdentity 分段计算并核验ICCv4非零ProfileID的MD5标识
// 入参: data 完整配置文件, ctx 可选取消Context
// 返回: error 标识不匹配或取消错误
func validateCreatedICCIdentity(data []byte, ctx context.Context) error {
	var zero [16]byte
	if bytes.Equal(data[84:100], zero[:]) {
		return checkContext(ctx)
	}
	digest := md5.New()
	for _, span := range []struct{ start, end int }{{0, 44}, {48, 64}, {68, 84}, {100, len(data)}} {
		for offset := span.start; offset < span.end; {
			if err := checkContext(ctx); err != nil {
				return err
			}
			end := offset + min(span.end-offset, 64<<10)
			_, _ = digest.Write(data[offset:end])
			offset = end
		}
		if span.end == 44 || span.end == 64 {
			_, _ = digest.Write(zero[:4])
		} else if span.end == 84 {
			_, _ = digest.Write(zero[:])
		}
	}
	if err := checkContext(ctx); err != nil {
		return err
	}
	if !bytes.Equal(digest.Sum(nil), data[84:100]) {
		return fmt.Errorf("%w: ICC profile ID mismatch", ErrInvalid)
	}
	return nil
}

// validateCreatedICCMetadata 按ICC版本校验描述、序列、色料及色度适应矩阵标签
// 入参: p 已解析的配置文件, ctx 可选取消Context
// 返回: error 标签格式、能力、资源或取消错误
func validateCreatedICCMetadata(p *iccProfile, ctx context.Context) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	if p == nil {
		return fmt.Errorf("%w: ICC metadata profile", ErrInvalid)
	}
	major := p.version >> 24
	if major != 2 && major != 4 {
		return fmt.Errorf("%w: ICC metadata version", ErrUnsupported)
	}
	v := iccMetadataValidator{ctx: ctx}
	for _, name := range [...]string{"desc", "cprt", "dmnd", "dmdd", "vued", "pseq", "clrt", "clot", "clro", "chad"} {
		tag, exists := p.tags[name]
		if !exists {
			continue
		}
		if err := v.step(); err != nil {
			return err
		}
		end := uint64(tag.offset) + uint64(tag.size)
		if tag.size < 8 || end > uint64(len(p.data)) {
			return fmt.Errorf("%w: ICC metadata %s range", ErrInvalid, name)
		}
		data := p.data[uint64(tag.offset):end]
		var err error
		switch name {
		case "desc", "cprt", "dmnd", "dmdd", "vued":
			if major == 4 {
				_, err = v.localized(data)
			} else if name == "cprt" {
				err = iccMetadataType(data, "text")
				if err == nil {
					err = v.ascii(data[8:])
				}
			} else {
				var used uint64
				used, err = v.description(data)
				if err == nil && used != uint64(len(data)) {
					err = fmt.Errorf("%w: ICC description size", ErrInvalid)
				}
			}
		case "pseq":
			err = v.sequence(data, major)
		case "clrt", "clot":
			minor := p.version >> 20 & 15
			defined := major == 4 && (name == "clrt" || name == "clot" && minor >= 2)
			if !defined {
				if binary.BigEndian.Uint32(data[4:]) != 0 {
					err = fmt.Errorf("%w: ICC extension type header", ErrInvalid)
				}
			} else {
				_, err = parseICCColorantTableData(data, p, name == "clot", true, v.step)
			}
		case "clro":
			_, err = parseICCColorantOrder(p)
		case "chad":
			err = iccMetadataAdaptation(data, major == 4)
		}
		if err != nil {
			return fmt.Errorf("ICC metadata %s: %w", name, err)
		}
	}
	return checkContext(ctx)
}

// iccMetadataType 区分错误的标准类型与尚未解释的扩展类型
// 入参: data 标签字节, expected 允许的类型标识
// 返回: error 格式或能力错误
func iccMetadataType(data []byte, expected string) error {
	if len(data) < 8 || binary.BigEndian.Uint32(data[4:]) != 0 {
		return fmt.Errorf("%w: ICC metadata type header", ErrInvalid)
	}
	typeName := string(data[:4])
	if typeName == expected {
		return nil
	}
	switch typeName {
	case "desc", "text", "mluc", "pseq", "clrt", "sf32", "chrm", "clro", "curv", "data", "dtim", "mft1", "mft2", "mAB ", "mBA ", "meas", "ncl2", "ncol", "para", "rcs2", "scrn", "sig ", "uf32", "bfd ", "ui16", "ui32", "ui64", "ui08", "view", "XYZ ", "crdi", "devs", "dict", "mpet", "psid", "cicp":
		return fmt.Errorf("%w: ICC metadata type %q, expected %q", ErrInvalid, typeName, expected)
	default:
		return fmt.Errorf("%w: ICC metadata type %q", ErrUnsupported, typeName)
	}
}

// iccMetadataAdaptation 检查九元素定点矩阵，并按v4要求精确判定其可逆性
// 入参: data 适应矩阵标签, invertible 是否要求可逆
// 返回: error 类型、长度或奇异矩阵错误
func iccMetadataAdaptation(data []byte, invertible bool) error {
	if err := iccMetadataType(data, "sf32"); err != nil {
		return err
	}
	if len(data) != 44 {
		return fmt.Errorf("%w: ICC adaptation matrix size", ErrInvalid)
	}
	if !invertible {
		return nil
	}
	var values [9]int64
	for i := range values {
		values[i] = int64(int32(binary.BigEndian.Uint32(data[8+4*i:])))
	}
	var determinant, term, factor big.Int
	for i := range 3 {
		term.SetInt64(values[i])
		factor.SetInt64(values[3+(i+1)%3])
		term.Mul(&term, &factor)
		factor.SetInt64(values[6+(i+2)%3])
		term.Mul(&term, &factor)
		determinant.Add(&determinant, &term)
		term.SetInt64(values[i])
		factor.SetInt64(values[3+(i+2)%3])
		term.Mul(&term, &factor)
		factor.SetInt64(values[6+(i+1)%3])
		term.Mul(&term, &factor)
		determinant.Sub(&determinant, &term)
	}
	if determinant.Sign() == 0 {
		return fmt.Errorf("%w: ICC singular adaptation matrix", ErrInvalid)
	}
	return nil
}

// validateCreatedICCProfile 校验新写入ICC配置文件的头部、必需标签及颜色转换表
// 入参: data 完整配置文件字节, ctx 取消Context
// 返回: *iccProfile 只读配置文件，失败为nil, error 结构、类型、能力、资源或取消错误
func validateCreatedICCProfile(data []byte, ctx context.Context) (*iccProfile, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	p, err := parseICCProfile(data)
	if err != nil {
		return nil, err
	}
	if len(p.data) != len(data) {
		return nil, fmt.Errorf("%w: produced ICC profile has trailing data", ErrInvalid)
	}
	if err := validateCreatedICCHeader(p, ctx); err != nil {
		return nil, err
	}
	if err := requiredICCTags(p); err != nil {
		return nil, err
	}
	if err := validateCreatedICCMetadata(p, ctx); err != nil {
		return nil, err
	}
	if err := validateCreatedICCTransforms(p, ctx); err != nil {
		return nil, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return p, nil
}

// requiredICCTags 按配置文件类别、版本与颜色模型校验必需标签集合
// 入参: p 已解析的配置文件
// 返回: error 缺少标签或模型声明错误
func requiredICCTags(p *iccProfile) error {
	required := []string{"desc", "cprt"}
	if p.class != "link" {
		required = append(required, "wtpt")
	}
	switch p.class {
	case "scnr", "mntr":
		matrix := []string{"rXYZ", "gXYZ", "bXYZ", "rTRC", "gTRC", "bTRC"}
		completeMatrix := p.channels == 3 && p.pcs == "XYZ "
		for _, name := range matrix {
			completeMatrix = completeMatrix && p.tag(name) != nil
		}
		if p.space == "GRAY" {
			required = append(required, "kTRC")
		} else if p.class == "mntr" && p.version>>24 == 2 && p.space == "RGB " && p.pcs == "XYZ " {
			required = append(required, matrix...)
		} else if !completeMatrix {
			required = append(required, "A2B0")
			if p.class == "mntr" && p.version>>24 == 4 {
				required = append(required, "B2A0")
			}
		}
	case "prtr":
		if p.space == "GRAY" {
			required = append(required, "kTRC")
		} else {
			required = append(required, "A2B0", "A2B1", "A2B2", "B2A0", "B2A1", "B2A2", "gamt")
			if p.version>>24 == 4 && p.version >= 0x04100000 && iccMultiColorSpace(p.space) {
				required = append(required, "clrt")
			}
		}
	case "link":
		required = append(required, "A2B0", "pseq")
		if p.version>>24 == 4 {
			if p.version >= 0x04100000 && iccMultiColorSpace(p.space) {
				required = append(required, "clrt")
			}
			if p.version >= 0x04200000 && iccMultiColorSpace(p.pcs) {
				required = append(required, "clot")
			}
		}
	case "spac":
		required = append(required, "A2B0", "B2A0")
	case "abst":
		if p.space != "XYZ " && p.space != "Lab " {
			return fmt.Errorf("%w: ICC abstract profile input is not a PCS", ErrInvalid)
		}
		required = append(required, "A2B0")
	case "nmcl":
		required = append(required, "ncl2")
	}
	for _, name := range required {
		if p.tag(name) == nil {
			return fmt.Errorf("%w: ICC %s profile needs %s", ErrInvalid, p.class, name)
		}
	}
	return nil
}

// iccMultiColorSpace 判断ICC的多色分量标识，不把RGB或CMYK误当作自定义色料列表
// 入参: space 已解析的色彩空间标识
// 返回: bool 是否采用xCLR标识
func iccMultiColorSpace(space string) bool {
	return len(space) == 4 && space[1:] == "CLR" && iccColorChannels(space) != 0
}

// validateCreatedICCTransforms 校验配置文件中全部曲线、矩阵、命名色及正反向查找表标签
// 入参: p 已解析的配置文件, ctx 取消Context
// 返回: error 标签、模型、能力、资源或取消错误
func validateCreatedICCTransforms(p *iccProfile, ctx context.Context) error {
	luts := make(map[iccTag]*iccPipeline)
	curves := make(map[iccTag]bool)
	for _, name := range slices.Sorted(maps.Keys(p.tags)) {
		if err := checkContext(ctx); err != nil {
			return err
		}
		data := p.tag(name)
		tag := p.tags[name]
		switch name {
		case "rTRC", "gTRC", "bTRC", "kTRC":
			if p.version>>24 == 2 && string(data[:4]) == "para" {
				return fmt.Errorf("%w: ICC v2 curve type", ErrInvalid)
			}
			if !curves[tag] {
				_, size, err := parseICCCurve(data)
				if err != nil {
					return err
				}
				if size != len(data) {
					return fmt.Errorf("%w: ICC standalone curve length", ErrInvalid)
				}
				curves[tag] = true
			}
		case "wtpt", "bkpt", "lumi", "rXYZ", "gXYZ", "bXYZ":
			value, err := iccXYZ(data)
			if err != nil {
				return err
			}
			if name == "wtpt" && (value[0] <= 0 || value[1] <= 0 || value[2] <= 0) {
				return fmt.Errorf("%w: ICC media white point", ErrInvalid)
			}
			if name == "wtpt" && !iccDisplayWhite(p, value) {
				return fmt.Errorf("%w: ICC display media white point", ErrInvalid)
			}
			if name == "bkpt" || name == "lumi" {
				for _, component := range value {
					if component < 0 {
						return fmt.Errorf("%w: ICC XYZ tristimulus value", ErrInvalid)
					}
				}
			}
		case "A2B0", "A2B1", "A2B2", "B2A0", "B2A1", "B2A2", "gamt", "D2B0", "D2B1", "D2B2", "D2B3", "B2D0", "B2D1", "B2D2", "B2D3":
			inputs, outputs, inputXYZ := p.channels, 3, p.space == "XYZ "
			if p.class == "link" {
				outputs = iccColorChannels(p.pcs)
			}
			forward := name[0] == 'A' || name[0] == 'D'
			if !forward {
				inputs, outputs, inputXYZ = 3, p.channels, p.pcs == "XYZ "
				if name == "gamt" {
					outputs = 1
				}
			}
			if err := validateCreatedICCLUT(p, name, forward, inputs, outputs, inputXYZ, luts); err != nil {
				return err
			}
		case "ncl2":
			if err := walkICCNamedColor(p, ctx, p.class == "nmcl", nil); err != nil {
				return err
			}
		}
	}
	return checkContext(ctx)
}

// validateCreatedICCLUT 校验标签允许的转换类型及通道约定，缓存不改变类型和方向检查
// 入参: p 配置文件, name 标签标识, forward 是否为设备到PCS方向, inputs 输入通道数, outputs 输出通道数, inputXYZ 输入是否为XYZ, cache 已解析查找表
// 返回: error 类型、方向、通道、结构或能力错误
func validateCreatedICCLUT(p *iccProfile, name string, forward bool, inputs, outputs int, inputXYZ bool, cache map[iccTag]*iccPipeline) error {
	data := p.tag(name)
	kind := string(data[:4])
	floatingTag := name[0] == 'D' || len(name) >= 3 && name[2] == 'D'
	if floatingTag {
		if p.version>>24 != 4 || kind != "mpet" {
			return fmt.Errorf("%w: ICC %s transform type %q", ErrInvalid, name, kind)
		}
	} else if kind == "mAB " && !forward || kind == "mBA " && forward || p.version>>24 == 2 && (kind == "mAB " || kind == "mBA ") {
		return fmt.Errorf("%w: ICC %s transform type %q", ErrInvalid, name, kind)
	}
	tag := p.tags[name]
	pipeline := cache[tag]
	if pipeline == nil {
		var err error
		switch kind {
		case "mft1", "mft2":
			pipeline, err = parseICCLUT(data, inputXYZ)
		case "mAB ", "mBA ":
			pipeline, err = parseICCMultiLUT(data)
		case "mpet":
			if !floatingTag {
				return fmt.Errorf("%w: ICC %s transform type %q", ErrInvalid, name, kind)
			}
			pipeline, err = parseICCMultiProcess(data)
		default:
			return fmt.Errorf("%w: ICC %s transform type %q", ErrUnsupported, name, kind)
		}
		if err != nil {
			return err
		}
		cache[tag] = pipeline
	}
	if pipeline.inputs != inputs || pipeline.outputs != outputs {
		return fmt.Errorf("%w: ICC %s transform channels", ErrInvalid, name)
	}
	if kind == "mft1" || kind == "mft2" {
		if !inputXYZ {
			for axis := range 9 {
				want := int32(0)
				if axis%4 == 0 {
					want = 65536
				}
				if int32(binary.BigEndian.Uint32(data[12+axis*4:])) != want {
					return fmt.Errorf("%w: ICC LUT matrix requires XYZ input", ErrInvalid)
				}
			}
		}
		size := 48
		if kind == "mft2" {
			size = 52
		}
		for _, stage := range pipeline.stages {
			switch stage.kind {
			case iccStageCLUT:
				size += len(stage.data)
			case iccStageCurves:
				for _, curve := range stage.curves {
					size += len(curve.values)
				}
			}
		}
		if size != len(data) {
			return fmt.Errorf("%w: ICC LUT length", ErrInvalid)
		}
	}
	return nil
}

// walkICCNamedColor 统一校验并遍历ncl2命名色表全部记录，供读写两侧复用
// 入参: p 配置文件, ctx 可选取消Context, requireNonEmpty 是否拒绝零条记录, visit 可选条目消费回调
// 返回: error 头部、通道、长度、编码或取消错误
func walkICCNamedColor(p *iccProfile, ctx context.Context, requireNonEmpty bool, visit func(count int, prefix, suffix, name string, pcs [3]uint16, devBytes []byte) error) error {
	data := p.tag("ncl2")
	if len(data) < 84 || string(data[:4]) != "ncl2" || binary.BigEndian.Uint32(data[4:]) != 0 {
		return fmt.Errorf("%w: ICC named color header", ErrInvalid)
	}
	count, device := uint64(binary.BigEndian.Uint32(data[12:])), uint64(binary.BigEndian.Uint32(data[16:]))
	if device != 0 && device != uint64(p.channels) {
		return fmt.Errorf("%w: ICC named color device coordinates", ErrInvalid)
	}
	stride := uint64(38) + 2*device
	if requireNonEmpty && count == 0 || count > (uint64(len(data))-84)/stride {
		return fmt.Errorf("%w: ICC named color length", ErrInvalid)
	}
	expected := uint64(84) + count*stride
	if uint64(len(data))-expected > 3 {
		return fmt.Errorf("%w: ICC named color length", ErrInvalid)
	}
	for _, value := range data[expected:] {
		if value != 0 {
			return fmt.Errorf("%w: ICC named color padding", ErrInvalid)
		}
	}
	prefix, err := iccNamedASCIIText(data[20:52])
	if err != nil {
		return err
	}
	suffix, err := iccNamedASCIIText(data[52:84])
	if err != nil {
		return err
	}
	for i := range count {
		if err := checkContext(ctx); err != nil {
			return err
		}
		row := data[84+i*stride : 84+(i+1)*stride]
		name, err := iccNamedASCIIText(row[:32])
		if err != nil {
			return err
		}
		if visit != nil {
			pcs := [3]uint16{
				binary.BigEndian.Uint16(row[32:]),
				binary.BigEndian.Uint16(row[34:]),
				binary.BigEndian.Uint16(row[36:]),
			}
			var devBytes []byte
			if device != 0 {
				devBytes = row[38:]
			}
			if err := visit(int(count), prefix, suffix, name, pcs, devBytes); err != nil {
				return err
			}
		}
	}
	return checkContext(ctx)
}

// prepareICCTarget 按目标意图选择B2A，缺省表不存在时使用允许的矩阵或灰阶模型
// 入参: profile 目标配置文件, intent ICC目标渲染意图, ctx 取消Context
// 返回: *iccTargetTransform 只读目标转换, error 配置、能力、数值或取消错误
func prepareICCTarget(profile *iccProfile, intent uint32, ctx context.Context) (*iccTargetTransform, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	t, err := newICCTarget(profile, intent)
	if err != nil {
		return nil, err
	}
	return prepareICCTargetDirection(t, ctx)
}

// newICCTarget 校验目标ICC的公共属性，不提前要求未使用的转换方向
// 入参: profile 目标配置文件, intent ICC目标渲染意图
// 返回: *iccTargetTransform 未准备方向的目标, error 类别、通道或白点错误
func newICCTarget(profile *iccProfile, intent uint32) (*iccTargetTransform, error) {
	if profile == nil || intent > 3 {
		return nil, fmt.Errorf("%w: ICC target configuration", ErrInvalid)
	}
	switch profile.class {
	case "scnr", "mntr", "prtr", "spac":
	default:
		return nil, fmt.Errorf("%w: ICC target class %q", ErrUnsupported, profile.class)
	}
	if profile.channels < 1 || profile.channels > iccMaxChannels {
		return nil, fmt.Errorf("%w: ICC target channels", ErrUnsupported)
	}
	white, err := iccXYZ(profile.tag("wtpt"))
	if err != nil {
		return nil, err
	}
	for _, value := range white {
		if value <= 0 {
			return nil, fmt.Errorf("%w: ICC target white point", ErrInvalid)
		}
	}
	if !iccReadDisplayWhite(profile, white) {
		return nil, fmt.Errorf("%w: ICC target display white", ErrInvalid)
	}
	if profile.class == "mntr" {
		white = iccPCSWhite
	}
	return &iccTargetTransform{profile: profile, white: white, intent: intent}, nil
}

// prepareICCTargetDirection 为已校验的目标准备实际使用的反向转换，v4优先采用B2D浮点管线
// 入参: t 已校验目标, ctx 取消Context
// 返回: *iccTargetTransform 可用转换, error 表、曲线或预算错误
func prepareICCTargetDirection(t *iccTargetTransform, ctx context.Context) (*iccTargetTransform, error) {
	profile, intent := t.profile, t.intent
	var err error
	name, data := iccSelectTransformTag(profile, intent, false)
	if data != nil {
		if len(name) >= 3 && name[2] == 'D' {
			if string(data[:4]) != "mpet" {
				return nil, fmt.Errorf("%w: ICC target float LUT type %q", ErrInvalid, string(data[:4]))
			}
			t.pipeline, err = parseICCMultiProcess(data)
			t.absolutePCS = name == "B2D3"
		} else {
			switch string(data[:4]) {
			case "mft1", "mft2":
				t.pipeline, err = parseICCLUT(data, profile.pcs == "XYZ ")
			case "mBA ":
				if profile.version>>24 != 4 {
					return nil, fmt.Errorf("%w: ICC v2 target LUT type", ErrInvalid)
				}
				t.pipeline, err = parseICCMultiLUT(data)
			default:
				return nil, fmt.Errorf("%w: ICC target LUT type %q", ErrUnsupported, string(data[:4]))
			}
		}
		if err != nil {
			return nil, err
		}
		if t.pipeline.inputs != 3 || t.pipeline.outputs != profile.channels {
			return nil, fmt.Errorf("%w: ICC target LUT channels", ErrInvalid)
		}
		return t, checkContext(ctx)
	}
	var curves [3]iccCurve
	if profile.space == "GRAY" {
		t.gray = true
		curves[0], _, err = parseICCCurve(profile.tag("kTRC"))
	} else if profile.space == "RGB " && profile.pcs == "XYZ " {
		for column, pair := range [][2]string{{"rXYZ", "rTRC"}, {"gXYZ", "gTRC"}, {"bXYZ", "bTRC"}} {
			values, e := iccXYZ(profile.tag(pair[0]))
			if e != nil {
				return nil, e
			}
			for row := range 3 {
				t.matrix[row*3+column] = values[row]
			}
			curves[column], _, err = parseICCCurve(profile.tag(pair[1]))
			if err != nil {
				return nil, err
			}
		}
		t.matrix, err = iccInverseMatrix(t.matrix)
	} else {
		return nil, fmt.Errorf("%w: missing ICC target transform", ErrUnsupported)
	}
	if err != nil {
		return nil, err
	}
	count := 3
	if t.gray {
		count = 1
	}
	for i, curve := range curves[:count] {
		t.inverse[i], err = prepareICCInverseCurve(curve, ctx)
		if err != nil {
			return nil, err
		}
	}
	return t, checkContext(ctx)
}

// iccXYZToLab 按D50参考白点计算物理CIELAB，不提前裁剪连接空间
// 入参: xyz 有限物理XYZ
// 返回: [3]float64 物理L、a、b分量
func iccXYZToLab(xyz [3]float64) [3]float64 {
	var f [3]float64
	for axis, value := range xyz {
		value /= iccPCSWhite[axis]
		if value > 216.0/24389 {
			f[axis] = math.Cbrt(value)
		} else {
			f[axis] = value*841/108 + 4.0/29
		}
	}
	return [3]float64{116*f[1] - 16, 500 * (f[0] - f[1]), 200 * (f[1] - f[2])}
}

// iccInverseMatrix 计算三分量颜色矩阵的逆，拒绝奇异矩阵及非有限结果
// 入参: m 行优先矩阵
// 返回: [9]float64 逆矩阵, error 奇异或数值范围错误
func iccInverseMatrix(m [9]float64) ([9]float64, error) {
	r := [9]float64{m[4]*m[8] - m[5]*m[7], m[2]*m[7] - m[1]*m[8], m[1]*m[5] - m[2]*m[4], m[5]*m[6] - m[3]*m[8], m[0]*m[8] - m[2]*m[6], m[2]*m[3] - m[0]*m[5], m[3]*m[7] - m[4]*m[6], m[1]*m[6] - m[0]*m[7], m[0]*m[4] - m[1]*m[3]}
	d := m[0]*r[0] + m[1]*r[3] + m[2]*r[6]
	if d == 0 {
		return [9]float64{}, fmt.Errorf("%w: singular ICC target matrix", ErrUnsupported)
	}
	for i := range r {
		r[i] /= d
		if !finite1(r[i]) {
			return [9]float64{}, fmt.Errorf("%w: ICC inverse matrix range", ErrInvalid)
		}
	}
	return r, nil
}

// prepareICCTransform 选择源设备至PCS的查找表，v4优先采用D2B浮点管线，缺省时使用规定的RGB或灰阶模型
// 入参: profile 已解析配置文件, intent ICC渲染意图
// 返回: *iccTransform 只读转换, error 配置文件、能力或结构错误
func prepareICCTransform(profile *iccProfile, intent uint32) (*iccTransform, error) {
	if profile == nil || intent > 3 {
		return nil, fmt.Errorf("%w: ICC transform configuration", ErrInvalid)
	}
	switch profile.class {
	case "scnr", "mntr", "prtr", "spac", "nmcl":
	default:
		return nil, fmt.Errorf("%w: ICC source profile class %q", ErrUnsupported, profile.class)
	}
	if profile.class != "nmcl" && profile.channels > iccMaxChannels {
		return nil, fmt.Errorf("%w: ICC transform channel count", ErrUnsupported)
	}
	white, err := iccXYZ(profile.tag("wtpt"))
	if err != nil {
		return nil, err
	}
	for _, value := range white {
		if value <= 0 {
			return nil, fmt.Errorf("%w: ICC media white point", ErrInvalid)
		}
	}
	if !iccReadDisplayWhite(profile, white) {
		return nil, fmt.Errorf("%w: ICC display media white point", ErrInvalid)
	}
	if profile.class == "mntr" || profile.class == "abst" {
		white = iccPCSWhite
	}
	t := &iccTransform{profile: profile, white: white, intent: intent}
	if profile.class == "nmcl" {
		t.named, err = parseICCNamedColor(profile)
		if err != nil {
			return nil, err
		}
		return t, nil
	}
	name, data := iccSelectTransformTag(profile, intent, true)
	if data != nil {
		if name[0] == 'D' {
			if string(data[:4]) != "mpet" {
				return nil, fmt.Errorf("%w: ICC source float transform type %q", ErrInvalid, string(data[:4]))
			}
			t.pipeline, err = parseICCMultiProcess(data)
			t.absolutePCS = name == "D2B3"
		} else {
			switch string(data[:4]) {
			case "mft1", "mft2":
				t.pipeline, err = parseICCLUT(data, profile.space == "XYZ ")
			case "mAB ":
				if profile.version>>24 != 4 {
					return nil, fmt.Errorf("%w: ICC v2 source LUT type", ErrInvalid)
				}
				t.pipeline, err = parseICCMultiLUT(data)
			default:
				return nil, fmt.Errorf("%w: ICC source transform type %q", ErrUnsupported, string(data[:4]))
			}
		}
		if err != nil {
			return nil, err
		}
		if t.pipeline.inputs != profile.channels || t.pipeline.outputs != 3 {
			return nil, fmt.Errorf("%w: ICC source transform channels", ErrInvalid)
		}
		return t, nil
	}
	if profile.space == "GRAY" {
		t.gray = true
		t.curves[0], _, err = parseICCCurve(profile.tag("kTRC"))
		if err != nil {
			return nil, err
		}
		return t, nil
	}
	if profile.space != "RGB " {
		return nil, fmt.Errorf("%w: missing ICC source LUT", ErrInvalid)
	}
	if profile.pcs != "XYZ " {
		return nil, fmt.Errorf("%w: ICC RGB matrix requires XYZ PCS", ErrInvalid)
	}
	for column, names := range [][2]string{{"rXYZ", "rTRC"}, {"gXYZ", "gTRC"}, {"bXYZ", "bTRC"}} {
		values, err := iccXYZ(profile.tag(names[0]))
		if err != nil {
			return nil, err
		}
		for row := range 3 {
			t.matrix[row*3+column] = values[row]
		}
		t.curves[column], _, err = parseICCCurve(profile.tag(names[1]))
		if err != nil {
			return nil, err
		}
	}
	return t, nil
}

// iccLabToXYZ 按CIE有理数阈值还原D50参考白点的CIELAB，不提前裁剪a和b
// 入参: lab 物理L、a、b分量
// 返回: [3]float64 D50条件XYZ
func iccLabToXYZ(lab [3]float64) [3]float64 {
	y := (lab[0] + 16) / 116
	values := [3]float64{y + lab[1]/500, y, y - lab[2]/200}
	for i, value := range values {
		if value > 6.0/29 {
			values[i] = value * value * value
		} else {
			values[i] = (value - 4.0/29) * (108.0 / 841)
		}
		values[i] *= iccPCSWhite[i]
	}
	return values
}

// iccMatrixColor 计算三通道矩阵乘积，不裁剪色彩空间或量化中间分量
// 入参: matrix 行优先矩阵, color 三通道颜色
// 返回: [3]float64 矩阵结果
func iccMatrixColor(matrix [9]float64, color [3]float64) [3]float64 {
	return [3]float64{
		matrix[0]*color[0] + matrix[1]*color[1] + matrix[2]*color[2],
		matrix[3]*color[0] + matrix[4]*color[1] + matrix[5]*color[2],
		matrix[6]*color[0] + matrix[7]*color[1] + matrix[8]*color[2],
	}
}

// iccDisplayD65Matrix 计算D65参考白XYZ到线性sRGB的直接转换矩阵
// 返回: [9]float64 D65条件XYZ至线性sRGB的行优先矩阵
func iccDisplayD65Matrix() [9]float64 {
	white := [3]float64{0.3127 / 0.3290, 1, (1 - 0.3127 - 0.3290) / 0.3290}
	primaries := [9]float64{0.64 / 0.33, 0.30 / 0.60, 0.15 / 0.06, 1, 1, 1, (1 - 0.64 - 0.33) / 0.33, (1 - 0.30 - 0.60) / 0.60, (1 - 0.15 - 0.06) / 0.06}
	inversePrimaries, _ := iccInverseMatrix(primaries)
	scale := iccMatrixColor(inversePrimaries, white)
	for row := range 3 {
		for column := range 3 {
			primaries[row*3+column] *= scale[column]
		}
	}
	display, _ := iccInverseMatrix(primaries)
	return display
}

// iccDisplayMatrix 按Bradford色度适应计算D50连接空间到线性sRGB的显示矩阵
// 返回: [9]float64 D50条件XYZ至线性sRGB的行优先矩阵
func iccDisplayMatrix() [9]float64 {
	white := [3]float64{0.3127 / 0.3290, 1, (1 - 0.3127 - 0.3290) / 0.3290}
	display := iccDisplayD65Matrix()
	coneSource, coneTarget := iccMatrixColor(cicpBradford, iccPCSWhite), iccMatrixColor(cicpBradford, white)
	adapt := cicpBradford
	for row := range 3 {
		for column := range 3 {
			adapt[row*3+column] *= coneTarget[row] / coneSource[row]
		}
	}
	combined := cicpMulMatrix3(cicpBradfordInverse, adapt)
	return cicpMulMatrix3(display, combined)
}

// String 返回源色彩空间的文本表示
// 返回: string 色彩空间名称
func (s ColorSpace) String() string {
	switch s {
	case ColorUnknown:
		return "Unknown"
	case ColorSRGB:
		return "sRGB"
	case ColorScRGB:
		return "scRGB"
	case ColorContext:
		return "ContextColor"
	default:
		return fmt.Sprintf("ColorSpace(%d)", s)
	}
}

// NewColorResolver 创建绑定当前阅读器的并发安全有界ICC缓存颜色解析器
// 返回: *ColorResolver 可跨页高频复用的颜色解析器
func (r *Reader) NewColorResolver() *ColorResolver {
	return &ColorResolver{
		reader:     r,
		entries:    make(map[string]*colorResolverEntry),
		maxEntries: colorResolverMaxProfiles,
	}
}

// ResolveColor 解析sRGB、scRGB及含ICC配置的ContextColor，支持按意图、负片及灰度黑白打印策略转换
// 源为四通道CMYK配置且未启用反相或灰度单色转换时在CMYK保留原始源分量并置HasCMYK为真
// 入参: ctx 取消Context，nil采用Background, basePart 源部件包根URI, value 待解析颜色, opts 色彩解析选项，nil采用默认值
// 返回: ResolvedColor 解析后的多空间颜色结果, error 状态、参数、部件、配置、转换或取消错误
func (r *Reader) ResolveColor(ctx context.Context, basePart string, value Color, opts *ColorResolveOptions) (ResolvedColor, error) {
	return r.resolveColorWithCache(ctx, basePart, value, opts, nil)
}

// resolveColorWithCache 共用颜色解析管线，支持可选有界ICC缓存并填充专色与设备分量元数据
// 入参: ctx 取消Context，nil采用Background, basePart 源部件包根URI, value 待解析颜色, opts 色彩解析选项, cache 可选有界缓存
// 返回: ResolvedColor 解析后的多空间颜色结果, error 状态、参数、部件、配置、转换或取消错误
func (r *Reader) resolveColorWithCache(ctx context.Context, basePart string, value Color, opts *ColorResolveOptions, cache *ColorResolver) (ResolvedColor, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return ResolvedColor{}, err
	}
	if err := r.readLock(); err != nil {
		return ResolvedColor{}, err
	}
	defer r.mu.RUnlock()
	var cfg ColorResolveOptions
	if opts != nil {
		cfg = *opts
	}
	if cfg.Intent > IntentAbsoluteColorimetric || cfg.PrintColor > PrintColorMonochrome {
		return ResolvedColor{}, fmt.Errorf("%w: color resolve options", ErrInvalid)
	}
	if value.Space != ColorContext {
		return resolveLocalColor(value, cfg)
	}
	if !finite1(value.Alpha) || value.Alpha < 0 || value.Alpha > 1 {
		return ResolvedColor{}, fmt.Errorf("%w: invalid color alpha", ErrInvalid)
	}
	for _, component := range value.Components {
		if !finite1(component) {
			return ResolvedColor{}, fmt.Errorf("%w: non-finite color component", ErrInvalid)
		}
	}
	result := ResolvedColor{
		Space: value.Space,
		Alpha: value.Alpha,
	}
	sourceBase := basePart
	if sourceBase == "" && strings.HasPrefix(value.ProfileURI, "/") {
		sourceBase = "/"
	}
	part, err := resolvePart(sourceBase, value.ProfileURI)
	if err != nil {
		return ResolvedColor{}, err
	}
	iccIntent := uint32(1)
	if cfg.Intent != IntentDefault {
		iccIntent = uint32(cfg.Intent - 1)
	}
	key := strings.ToLower(part)
	var profile *iccProfile
	var transform *iccTransform
	if cache != nil {
		profile, transform = cache.lookup(key, iccIntent)
	}
	if profile == nil {
		if r.colorCache != nil && r.pkg.open == nil && r.pkg.cache == nil {
			entry, loadErr := r.colorCache.loadPart(ctx, r.pkg, part)
			if loadErr != nil {
				return ResolvedColor{}, wrapPartError(part, "", loadErr)
			}
			if entry.profileErr != nil {
				return ResolvedColor{}, wrapPartError(part, "", entry.profileErr)
			}
			profile = entry.profile
			if transform == nil {
				transform, err = r.colorCache.transform(entry.key, profile, iccIntent)
				if err != nil {
					return ResolvedColor{}, wrapPartError(part, "", err)
				}
				if cache != nil {
					cache.store(key, iccIntent, profile, transform)
				}
			}
		} else {
			media, err := r.pkg.contentType(part)
			if err != nil {
				return ResolvedColor{}, wrapPartError(part, "", err)
			}
			if !requiredResourceMedia(requiredProfile, media) {
				return ResolvedColor{}, wrapPartError(part, "", fmt.Errorf("%w: color profile content type %q", ErrInvalid, media))
			}
			data, err := r.pkg.readPartContext(ctx, part)
			if err != nil {
				return ResolvedColor{}, wrapPartError(part, "", err)
			}
			profile, err = parseICCProfile(data)
			if err != nil {
				return ResolvedColor{}, wrapPartError(part, "", err)
			}
		}
	}
	if transform == nil {
		transform, err = prepareICCTransform(profile, iccIntent)
		if err != nil {
			return ResolvedColor{}, wrapPartError(part, "", err)
		}
		if cache != nil {
			cache.store(key, iccIntent, profile, transform)
		}
	}
	if len(value.Components) != transform.inputChannels() {
		return ResolvedColor{}, wrapPartError(part, "", fmt.Errorf("%w: context color channel count", ErrInvalid))
	}
	linear, err := transform.linearRGB(value.Components, false)
	if err != nil {
		return ResolvedColor{}, wrapPartError(part, "", err)
	}
	if err := finalizeResolvedColor(&result, linear, cfg); err != nil {
		return ResolvedColor{}, err
	}
	result.ProfilePart = part
	result.ProfileSpace = profile.space
	result.ColorSpace = strings.TrimSpace(profile.space)
	result.Components = slices.Clone(value.Components)
	postProcessed := cfg.Negative || cfg.PrintColor == PrintColorGrayscale || cfg.PrintColor == PrintColorMonochrome
	if profile.class == "nmcl" && len(transform.named) > 0 {
		if !postProcessed {
			result.SpotName, result.DeviceComponents, result.SpotColors = resolveICCNamedSpotMetadata(profile.space, transform.named, value.Components)
		}
	} else if !postProcessed {
		result.DeviceComponents = slices.Clone(value.Components)
	}
	if profile.space == "CMYK" && profile.class != "nmcl" && len(value.Components) == 4 && !postProcessed {
		result.CMYK = [4]float64{
			colorClamp(value.Components[0]),
			colorClamp(value.Components[1]),
			colorClamp(value.Components[2]),
			colorClamp(value.Components[3]),
		}
		result.HasCMYK = true
	}
	return result, nil
}

// ResolveColor 经有界ICC缓存解析sRGB、scRGB或ContextColor，避免重复读取和构建同一配置文件变换
// 入参: ctx 取消Context，nil采用Background, basePart 源部件包根URI, value 待解析颜色, opts 色彩解析选项，nil采用默认值
// 返回: ResolvedColor 解析后的多空间颜色及专色元数据, error 状态、参数、部件、配置、转换、关闭或取消错误
func (c *ColorResolver) ResolveColor(ctx context.Context, basePart string, value Color, opts *ColorResolveOptions) (ResolvedColor, error) {
	if c == nil {
		return ResolvedColor{}, fmt.Errorf("%w: color resolver has no reader", ErrInvalid)
	}
	if c.view != nil {
		r, resolveCtx, cleanup, err := c.view.prepareCall(ctx)
		if err != nil {
			return ResolvedColor{}, err
		}
		defer cleanup()
		return r.resolveColorWithCache(resolveCtx, basePart, value, opts, c)
	}
	if c.reader == nil {
		return ResolvedColor{}, fmt.Errorf("%w: color resolver has no reader", ErrInvalid)
	}
	return c.reader.resolveColorWithCache(ctx, basePart, value, opts, c)
}

// lookup 在读锁下查询已缓存的ICC配置及对应意图变换
// 入参: key 规范化小写部件名, intent ICC意图编号（0至3）
// 返回: *iccProfile 缓存配置，未命中为nil, *iccTransform 缓存变换，未命中为nil
func (c *ColorResolver) lookup(key string, intent uint32) (*iccProfile, *iccTransform) {
	c.mu.RLock()
	entry := c.entries[key]
	if entry == nil {
		c.mu.RUnlock()
		return nil, nil
	}
	profile := entry.profile
	transform := entry.transforms[intent]
	c.mu.RUnlock()
	return profile, transform
}

// store 在写锁下写入已解析ICC配置与对应意图变换，超出条目上限时按先进先出淘汰最旧项
// 入参: key 规范化小写部件名, intent ICC意图编号（0至3）, profile 已解析配置, transform 已准备变换
func (c *ColorResolver) store(key string, intent uint32, profile *iccProfile, transform *iccTransform) {
	c.mu.Lock()
	defer c.mu.Unlock()
	entry := c.entries[key]
	if entry == nil {
		for len(c.entries) >= c.maxEntries && len(c.order) > 0 {
			oldest := c.order[0]
			copy(c.order, c.order[1:])
			c.order[len(c.order)-1] = ""
			c.order = c.order[:len(c.order)-1]
			delete(c.entries, oldest)
		}
		entry = &colorResolverEntry{profile: profile}
		c.entries[key] = entry
		c.order = append(c.order, key)
	}
	entry.transforms[intent] = transform
}

// validate 检查工作颜色的有限性及透明色契约，不裁剪扩展RGB分量
// 返回: error 非法数值或未支持的零alpha发光分量错误
func (c renderColor) validate() error {
	if !finite4(c.r, c.g, c.b, c.a) || c.a < 0 || c.a > 1 {
		return fmt.Errorf("%w: invalid compositor color", ErrInvalid)
	}
	if c.a == 0 && (c.r != 0 || c.g != 0 || c.b != 0) {
		return fmt.Errorf("%w: nonzero premultiplied color with zero alpha", ErrUnsupported)
	}
	return nil
}

// inputChannels 取得转换所需分量数，命名色色调数量独立于可选设备坐标数量
// 返回: int 源分量数
func (t *iccTransform) inputChannels() int {
	if len(t.named) != 0 {
		return len(t.named)
	}
	return t.profile.channels
}

// namedXYZ 按相对白点的XYZ分量积混合命名色，单色按色调线性稀释
// 入参: input 各命名色的色调
// 返回: [3]float64 显示近似XYZ
func (t *iccTransform) namedXYZ(input []float64) [3]float64 {
	result := iccPCSWhite
	for i, color := range t.named {
		tint := colorClamp(input[i])
		for axis := range 3 {
			result[axis] *= 1 - tint + tint*color.xyz[axis]/iccPCSWhite[axis]
		}
	}
	return result
}

// toXYZ 将源分量转换为物理XYZ，区分现代和传统Lab编码及绝对色度白点，可选对矩阵及灰阶TRC启用无裁剪扩展外推
// 入参: input 源设备的颜色分量, extended 是否对TRC启用扩展范围外推
// 返回: [3]float64 D50条件XYZ, error 输入、计算或能力错误
func (t *iccTransform) toXYZ(input []float64, extended bool) ([3]float64, error) {
	if t == nil || t.profile == nil || len(input) != t.inputChannels() {
		return [3]float64{}, fmt.Errorf("%w: ICC source color channels", ErrInvalid)
	}
	for _, value := range input {
		if !finite1(value) {
			return [3]float64{}, fmt.Errorf("%w: ICC source color value", ErrInvalid)
		}
	}
	var xyz [3]float64
	if len(t.named) != 0 {
		xyz = t.namedXYZ(input)
	} else if t.pipeline != nil {
		output, err := t.pipeline.evaluate(input)
		if err != nil {
			return [3]float64{}, err
		}
		if t.pipeline.floating {
			if t.profile.pcs == "XYZ " {
				xyz = [3]float64{output[0], output[1], output[2]}
			} else {
				xyz = iccLabToXYZ([3]float64{output[0], output[1], output[2]})
			}
		} else if t.profile.pcs == "XYZ " {
			for i := range 3 {
				xyz[i] = output[i] * (65535.0 / 32768)
			}
		} else {
			lab := [3]float64{output[0] * 100, output[1]*255 - 128, output[2]*255 - 128}
			if t.pipeline.legacyLab {
				lab = [3]float64{min(100, output[0]*65535*100/65280), output[1]*65535/256 - 128, output[2]*65535/256 - 128}
			}
			xyz = iccLabToXYZ(lab)
		}
	} else if t.gray {
		var value float64
		var err error
		if extended {
			value, err = t.curves[0].evaluateExtended(input[0])
		} else {
			value, err = t.curves[0].evaluate(input[0])
		}
		if err != nil {
			return [3]float64{}, err
		}
		if t.profile.pcs == "Lab " {
			xyz = iccLabToXYZ([3]float64{100 * value, 0, 0})
		} else {
			for i := range 3 {
				xyz[i] = iccPCSWhite[i] * value
			}
		}
	} else {
		var linear [3]float64
		for i := range 3 {
			var value float64
			var err error
			if extended {
				value, err = t.curves[i].evaluateExtended(input[i])
			} else {
				value, err = t.curves[i].evaluate(input[i])
			}
			if err != nil {
				return [3]float64{}, err
			}
			linear[i] = value
		}
		xyz = iccMatrixColor(t.matrix, linear)
	}
	if t.intent == 3 && !t.absolutePCS && t.white != iccPCSWhite {
		for i := range 3 {
			xyz[i] *= t.white[i] / iccPCSWhite[i]
		}
	}
	if !finite3(xyz[0], xyz[1], xyz[2]) {
		return [3]float64{}, fmt.Errorf("%w: ICC connection color range", ErrInvalid)
	}
	return xyz, nil
}

// linearRGB 将源设备颜色经PCS转换为线性sRGB，支持TRC扩展外推
// 入参: input 源设备颜色分量, extended 是否对TRC启用扩展范围外推
// 返回: [3]float64 线性sRGB分量, error 源转换错误
func (t *iccTransform) linearRGB(input []float64, extended bool) ([3]float64, error) {
	xyz, err := t.toXYZ(input, extended)
	if err != nil {
		return [3]float64{}, err
	}
	return iccMatrixColor(iccPCSDisplayMatrix, xyz), nil
}

// isMatrixTRC 判断当前转换是否为三通道RGB矩阵加TRC模型
// 返回: bool 是否为三通道RGB矩阵加TRC模型
func (t *iccTransform) isMatrixTRC() bool {
	return t != nil && t.profile != nil && len(t.named) == 0 && t.pipeline == nil && !t.gray && t.profile.channels == 3
}

// isFastRGB8 判断当前转换是否支持三通道八位快表路径（含Matrix-TRC与CLUT管线）
// 返回: bool 是否支持三通道八位快表路径
func (t *iccTransform) isFastRGB8() bool {
	return t != nil && t.profile != nil && len(t.named) == 0 && !t.gray && t.profile.channels == 3 && (t.pipeline == nil || t.pipeline.inputs == 3)
}

// isFastCMYK8 判断当前转换是否支持四通道八位CLUT快表路径
// 返回: bool 是否支持四通道八位CLUT快表路径
func (t *iccTransform) isFastCMYK8() bool {
	return t != nil && t.profile != nil && len(t.named) == 0 && t.pipeline != nil && t.profile.channels == 4 && t.pipeline.inputs == 4
}

// displayMatrixWithWhite 返回合并绝对色度白点缩放与D50显示变换的组合矩阵
// 返回: [9]float64 组合变换矩阵, bool 所有元素是否有限
func (t *iccTransform) displayMatrixWithWhite() ([9]float64, bool) {
	m := iccPCSDisplayMatrix
	if t.intent == 3 && !t.absolutePCS && t.white != iccPCSWhite {
		for col := range 3 {
			scale := t.white[col] / iccPCSWhite[col]
			m[col] *= scale
			m[3+col] *= scale
			m[6+col] *= scale
		}
	}
	for _, v := range m {
		if !finite1(v) {
			return [9]float64{}, false
		}
	}
	return m, true
}

// initTRC8 惰性构建三通道八位Matrix-TRC查找表并预乘组合显示矩阵，并发安全且零重复幂运算
func (t *iccTransform) initTRC8() {
	t.trc8Once.Do(func() {
		if !t.isMatrixTRC() {
			return
		}
		for ch := range 3 {
			for v := range 256 {
				out, err := t.curves[ch].evaluate(float64(uint16(v)*257) / 65535)
				if err != nil {
					return
				}
				t.trc8[ch][v] = out
			}
		}
		dispMat, ok := t.displayMatrixWithWhite()
		if !ok {
			return
		}
		combined := cicpMulMatrix3(dispMat, t.matrix)
		for _, v := range combined {
			if !finite1(v) {
				return
			}
		}
		t.trc8Mat = combined
		t.trc8OK = true
	})
}

// initCLUT8 惰性构建三维与四维CLUT管线的八位预采样快表，并发安全且优先无损烘焙线性后置阶段
func (t *iccTransform) initCLUT8() {
	t.clut8Once.Do(func() {
		if t == nil || t.profile == nil || len(t.named) != 0 || t.pipeline == nil {
			return
		}
		dims := t.profile.channels
		if (dims != 3 && dims != 4) || t.pipeline.inputs != dims || t.pipeline.outputs != 3 {
			return
		}
		dispMat, ok := t.displayMatrixWithWhite()
		if !ok {
			return
		}
		p := t.pipeline
		clutIdx := -1
		for i, st := range p.stages {
			if st.kind == iccStageCLUT {
				if clutIdx >= 0 {
					clutIdx = -2
					break
				}
				clutIdx = i
			}
		}
		if clutIdx >= 0 {
			st := p.stages[clutIdx]
			if len(st.clut) > 0 && st.outputs == 3 && len(st.grid) == dims {
				canPre := true
				for _, pre := range p.stages[:clutIdx] {
					if pre.kind != iccStageCurves && pre.kind != iccStageSegmentedCurves {
						canPre = false
						break
					}
				}
				if canPre {
					strides := [4]int{}
					cur := 3
					validGrid := true
					for i := dims - 1; i >= 0; i-- {
						if st.grid[i] < 2 {
							validGrid = false
							break
						}
						strides[i] = cur
						cur *= st.grid[i]
					}
					if validGrid && cur <= len(st.clut) {
						var inOff [4][256]int
						var inFrac [4][256]float64
						preOK := true
						for ch := range dims {
							g := st.grid[ch]
							scale := float64(g - 1)
							for v := range 256 {
								val := float64(v) / 255
								for _, pre := range p.stages[:clutIdx] {
									var err error
									if pre.kind == iccStageCurves {
										val, err = pre.curves[ch].evaluate(val)
									} else {
										val, err = pre.segCurves[ch].evaluate(val)
									}
									if err != nil || !finite1(val) {
										preOK = false
										break
									}
								}
								if !preOK {
									break
								}
								pos := colorClamp(val) * scale
								low := min(int(pos), g-2)
								inOff[ch][v] = low * strides[ch]
								inFrac[ch][v] = pos - float64(low)
							}
							if !preOK {
								break
							}
						}
						if preOK {
							post := p.stages[clutIdx+1:]
							linearPost := t.profile.pcs == "XYZ "
							if linearPost {
								for _, ps := range post {
									if ps.kind == iccStageCurves {
										for _, c := range ps.curves {
											if c.kind != iccCurveIdentity {
												linearPost = false
												break
											}
										}
									} else if ps.kind != iccStageMatrix && ps.kind != iccStageFloatMatrix {
										linearPost = false
									}
									if !linearPost {
										break
									}
								}
							}
							if linearPost {
								baked := make([]float64, cur)
								bakeOK := true
								for idx := 0; idx < cur; idx += 3 {
									vals := [3]float64{st.clut[idx], st.clut[idx+1], st.clut[idx+2]}
									if st.precision != 4 {
										vals[0], vals[1], vals[2] = colorClamp(vals[0]), colorClamp(vals[1]), colorClamp(vals[2])
									}
									for _, ps := range post {
										if ps.kind == iccStageMatrix {
											orig := vals
											for row := range 3 {
												m := ps.matrix[row*3:]
												vv := m[0]*orig[0] + m[1]*orig[1] + m[2]*orig[2] + ps.matrix[9+row]
												if !p.floating {
													vv = colorClamp(vv)
												}
												vals[row] = vv
											}
										} else if ps.kind == iccStageFloatMatrix {
											orig := vals
											for row := range 3 {
												rb := row * 3
												vals[row] = ps.floatMatrix[9+row] + ps.floatMatrix[rb]*orig[0] + ps.floatMatrix[rb+1]*orig[1] + ps.floatMatrix[rb+2]*orig[2]
											}
										}
									}
									if !p.floating {
										vals[0] *= 65535.0 / 32768
										vals[1] *= 65535.0 / 32768
										vals[2] *= 65535.0 / 32768
									}
									rgb := iccMatrixColor(dispMat, vals)
									if !finite3(rgb[0], rgb[1], rgb[2]) {
										bakeOK = false
										break
									}
									baked[idx], baked[idx+1], baked[idx+2] = rgb[0], rgb[1], rgb[2]
								}
								if bakeOK {
									t.clut8 = iccCLUT8Table{
										ready:   true,
										dims:    dims,
										baked:   true,
										s0:      strides[0],
										s1:      strides[1],
										s2:      strides[2],
										s3:      strides[3],
										inOff:   inOff,
										inFrac:  inFrac,
										grid:    baked,
										dispMat: dispMat,
									}
									return
								}
							}
							if dims == 4 {
								t.clut8 = iccCLUT8Table{
									ready:   true,
									dims:    4,
									baked:   false,
									s0:      strides[0],
									s1:      strides[1],
									s2:      strides[2],
									s3:      strides[3],
									inOff:   inOff,
									inFrac:  inFrac,
									grid:    st.clut,
									post:    post,
									dispMat: dispMat,
								}
								return
							}
						}
					}
				}
			}
		}
		if dims == 3 {
			const g = 18
			const s2 = 3
			const s1 = s2 * g
			const s0 = s1 * g
			grid := make([]float64, g*g*g*3)
			var inBuf [3]float64
			for i0 := range g {
				inBuf[0] = float64(i0*15) / 255
				for i1 := range g {
					inBuf[1] = float64(i1*15) / 255
					for i2 := range g {
						inBuf[2] = float64(i2*15) / 255
						rgb, err := t.linearRGB(inBuf[:], false)
						if err != nil || !finite3(rgb[0], rgb[1], rgb[2]) {
							return
						}
						off := i0*s0 + i1*s1 + i2*s2
						grid[off], grid[off+1], grid[off+2] = rgb[0], rgb[1], rgb[2]
					}
				}
			}
			var inOff [4][256]int
			var inFrac [4][256]float64
			strides := [3]int{s0, s1, s2}
			for v := range 256 {
				low := min(v/15, g-2)
				frac := float64(v-low*15) / 15
				for ch := range 3 {
					inOff[ch][v] = low * strides[ch]
					inFrac[ch][v] = frac
				}
			}
			t.clut8 = iccCLUT8Table{
				ready:   true,
				dims:    3,
				baked:   true,
				s0:      s0,
				s1:      s1,
				s2:      s2,
				inOff:   inOff,
				inFrac:  inFrac,
				grid:    grid,
				dispMat: dispMat,
			}
		}
	})
}

// linearRGB8 使用预乘Matrix-TRC或三维CLUT八位预采样快表将八位RGB快速转换为线性sRGB
// 入参: r 红色字节, g 绿色字节, b 蓝色字节
// 返回: [3]float64 线性sRGB分量, bool 是否命中快路径, error 数值范围错误
func (t *iccTransform) linearRGB8(r, g, b uint8) ([3]float64, bool, error) {
	if t.isMatrixTRC() {
		t.initTRC8()
		if !t.trc8OK {
			return [3]float64{}, false, nil
		}
		lr, lg, lb := t.trc8[0][r], t.trc8[1][g], t.trc8[2][b]
		m := &t.trc8Mat
		out := [3]float64{
			m[0]*lr + m[1]*lg + m[2]*lb,
			m[3]*lr + m[4]*lg + m[5]*lb,
			m[6]*lr + m[7]*lg + m[8]*lb,
		}
		if !finite3(out[0], out[1], out[2]) {
			return [3]float64{}, false, fmt.Errorf("%w: ICC connection color range", ErrInvalid)
		}
		return out, true, nil
	}
	if !t.isFastRGB8() {
		return [3]float64{}, false, nil
	}
	t.initCLUT8()
	tbl := &t.clut8
	if !tbl.ready || !tbl.baked || tbl.dims != 3 {
		return [3]float64{}, false, nil
	}
	i000 := tbl.inOff[0][r] + tbl.inOff[1][g] + tbl.inOff[2][b]
	s0, s1, s2 := tbl.s0, tbl.s1, tbl.s2
	i001 := i000 + s2
	i010 := i000 + s1
	i011 := i010 + s2
	i100 := i000 + s0
	i101 := i100 + s2
	i110 := i100 + s1
	i111 := i110 + s2
	grid := tbl.grid
	_ = grid[i111+2]
	f0, f1, f2 := tbl.inFrac[0][r], tbl.inFrac[1][g], tbl.inFrac[2][b]
	rf0, rf1, rf2 := 1-f0, 1-f1, 1-f2
	w00, w01, w10, w11 := rf0*rf1, rf0*f1, f0*rf1, f0*f1
	w000, w001 := w00*rf2, w00*f2
	w010, w011 := w01*rf2, w01*f2
	w100, w101 := w10*rf2, w10*f2
	w110, w111 := w11*rf2, w11*f2
	out := [3]float64{
		grid[i000]*w000 + grid[i001]*w001 + grid[i010]*w010 + grid[i011]*w011 + grid[i100]*w100 + grid[i101]*w101 + grid[i110]*w110 + grid[i111]*w111,
		grid[i000+1]*w000 + grid[i001+1]*w001 + grid[i010+1]*w010 + grid[i011+1]*w011 + grid[i100+1]*w100 + grid[i101+1]*w101 + grid[i110+1]*w110 + grid[i111+1]*w111,
		grid[i000+2]*w000 + grid[i001+2]*w001 + grid[i010+2]*w010 + grid[i011+2]*w011 + grid[i100+2]*w100 + grid[i101+2]*w101 + grid[i110+2]*w110 + grid[i111+2]*w111,
	}
	if !finite3(out[0], out[1], out[2]) {
		return [3]float64{}, false, fmt.Errorf("%w: ICC connection color range", ErrInvalid)
	}
	return out, true, nil
}

// linearCMYK8 使用四维CLUT八位预采样快表将八位CMYK快速转换为线性sRGB
// 入参: c 青色字节, m 品红字节, y 黄色字节, k 黑色字节
// 返回: [3]float64 线性sRGB分量, bool 是否命中快路径, error 数值范围或曲线错误
func (t *iccTransform) linearCMYK8(c, m, y, k uint8) ([3]float64, bool, error) {
	if !t.isFastCMYK8() {
		return [3]float64{}, false, nil
	}
	t.initCLUT8()
	tbl := &t.clut8
	if !tbl.ready || tbl.dims != 4 {
		return [3]float64{}, false, nil
	}
	i0000 := tbl.inOff[0][c] + tbl.inOff[1][m] + tbl.inOff[2][y] + tbl.inOff[3][k]
	s0, s1, s2, s3 := tbl.s0, tbl.s1, tbl.s2, tbl.s3
	i0001 := i0000 + s3
	i0010 := i0000 + s2
	i0011 := i0010 + s3
	i0100 := i0000 + s1
	i0101 := i0100 + s3
	i0110 := i0100 + s2
	i0111 := i0110 + s3
	i1000 := i0000 + s0
	i1001 := i1000 + s3
	i1010 := i1000 + s2
	i1011 := i1010 + s3
	i1100 := i1000 + s1
	i1101 := i1100 + s3
	i1110 := i1100 + s2
	i1111 := i1110 + s3
	grid := tbl.grid
	_ = grid[i1111+2]
	f0, f1, f2, f3 := tbl.inFrac[0][c], tbl.inFrac[1][m], tbl.inFrac[2][y], tbl.inFrac[3][k]
	rf0, rf1, rf2, rf3 := 1-f0, 1-f1, 1-f2, 1-f3
	a00, a01, a10, a11 := rf0*rf1, rf0*f1, f0*rf1, f0*f1
	b00, b01, b10, b11 := rf2*rf3, rf2*f3, f2*rf3, f2*f3
	w0000, w0001, w0010, w0011 := a00*b00, a00*b01, a00*b10, a00*b11
	w0100, w0101, w0110, w0111 := a01*b00, a01*b01, a01*b10, a01*b11
	w1000, w1001, w1010, w1011 := a10*b00, a10*b01, a10*b10, a10*b11
	w1100, w1101, w1110, w1111 := a11*b00, a11*b01, a11*b10, a11*b11
	vals := [3]float64{
		grid[i0000]*w0000 + grid[i0001]*w0001 + grid[i0010]*w0010 + grid[i0011]*w0011 +
			grid[i0100]*w0100 + grid[i0101]*w0101 + grid[i0110]*w0110 + grid[i0111]*w0111 +
			grid[i1000]*w1000 + grid[i1001]*w1001 + grid[i1010]*w1010 + grid[i1011]*w1011 +
			grid[i1100]*w1100 + grid[i1101]*w1101 + grid[i1110]*w1110 + grid[i1111]*w1111,
		grid[i0000+1]*w0000 + grid[i0001+1]*w0001 + grid[i0010+1]*w0010 + grid[i0011+1]*w0011 +
			grid[i0100+1]*w0100 + grid[i0101+1]*w0101 + grid[i0110+1]*w0110 + grid[i0111+1]*w0111 +
			grid[i1000+1]*w1000 + grid[i1001+1]*w1001 + grid[i1010+1]*w1010 + grid[i1011+1]*w1011 +
			grid[i1100+1]*w1100 + grid[i1101+1]*w1101 + grid[i1110+1]*w1110 + grid[i1111+1]*w1111,
		grid[i0000+2]*w0000 + grid[i0001+2]*w0001 + grid[i0010+2]*w0010 + grid[i0011+2]*w0011 +
			grid[i0100+2]*w0100 + grid[i0101+2]*w0101 + grid[i0110+2]*w0110 + grid[i0111+2]*w0111 +
			grid[i1000+2]*w1000 + grid[i1001+2]*w1001 + grid[i1010+2]*w1010 + grid[i1011+2]*w1011 +
			grid[i1100+2]*w1100 + grid[i1101+2]*w1101 + grid[i1110+2]*w1110 + grid[i1111+2]*w1111,
	}
	if !finite3(vals[0], vals[1], vals[2]) {
		return [3]float64{}, false, fmt.Errorf("%w: ICC CLUT output range", ErrInvalid)
	}
	if tbl.baked {
		return vals, true, nil
	}
	p := t.pipeline
	if !p.floating {
		vals[0], vals[1], vals[2] = colorClamp(vals[0]), colorClamp(vals[1]), colorClamp(vals[2])
	}
	for _, st := range tbl.post {
		switch st.kind {
		case iccStageCurves:
			for i := range 3 {
				vv, err := st.curves[i].evaluate(vals[i])
				if err != nil {
					return [3]float64{}, false, err
				}
				vals[i] = vv
			}
		case iccStageSegmentedCurves:
			for i := range 3 {
				vv, err := st.segCurves[i].evaluate(vals[i])
				if err != nil {
					return [3]float64{}, false, err
				}
				vals[i] = vv
			}
		case iccStageMatrix:
			orig := vals
			for row := range 3 {
				mm := st.matrix[row*3:]
				vv := mm[0]*orig[0] + mm[1]*orig[1] + mm[2]*orig[2] + st.matrix[9+row]
				if !finite1(vv) {
					return [3]float64{}, false, fmt.Errorf("%w: ICC matrix stage range", ErrInvalid)
				}
				if !p.floating {
					vv = colorClamp(vv)
				}
				vals[row] = vv
			}
		case iccStageFloatMatrix:
			orig := vals
			for row := range 3 {
				rb := row * 3
				vv := st.floatMatrix[9+row] + st.floatMatrix[rb]*orig[0] + st.floatMatrix[rb+1]*orig[1] + st.floatMatrix[rb+2]*orig[2]
				if !finite1(vv) {
					return [3]float64{}, false, fmt.Errorf("%w: ICC float matrix stage range", ErrInvalid)
				}
				vals[row] = vv
			}
		default:
			return [3]float64{}, false, nil
		}
	}
	var xyz [3]float64
	if p.floating {
		if t.profile.pcs == "XYZ " {
			xyz = vals
		} else {
			xyz = iccLabToXYZ(vals)
		}
	} else if t.profile.pcs == "XYZ " {
		xyz = [3]float64{vals[0] * (65535.0 / 32768), vals[1] * (65535.0 / 32768), vals[2] * (65535.0 / 32768)}
	} else {
		lab := [3]float64{vals[0] * 100, vals[1]*255 - 128, vals[2]*255 - 128}
		if p.legacyLab {
			lab = [3]float64{min(100, vals[0]*65535*100/65280), vals[1]*65535/256 - 128, vals[2]*65535/256 - 128}
		}
		xyz = iccLabToXYZ(lab)
	}
	if !finite3(xyz[0], xyz[1], xyz[2]) {
		return [3]float64{}, false, fmt.Errorf("%w: ICC connection color range", ErrInvalid)
	}
	out := iccMatrixColor(tbl.dispMat, xyz)
	if !finite3(out[0], out[1], out[2]) {
		return [3]float64{}, false, fmt.Errorf("%w: ICC connection color range", ErrInvalid)
	}
	return out, true, nil
}

// evaluate 按ICC单位定义域求值并裁剪输出，不将gamma误解释为其倒数
// 入参: value 有限输入分量
// 返回: float64 单位区间输出, error 非实数函数或输入错误
func (c iccCurve) evaluate(value float64) (float64, error) {
	if !finite1(value) {
		return 0, fmt.Errorf("%w: ICC curve input", ErrInvalid)
	}
	value = colorClamp(value)
	var result float64
	switch c.kind {
	case iccCurveIdentity:
		return value, nil
	case iccCurveGamma:
		result = math.Pow(value, c.parameters[0])
	case iccCurveSampled:
		if c.precision != 1 && c.precision != 2 {
			return 0, fmt.Errorf("%w: ICC curve sample precision", ErrInvalid)
		}
		count := len(c.values) / c.precision
		if count < 2 {
			return 0, fmt.Errorf("%w: ICC sampled curve", ErrInvalid)
		}
		position := value * float64(count-1)
		index := min(int(position), count-2)
		fraction := position - float64(index)
		var a, b float64
		if c.precision == 1 {
			a, b = float64(c.values[index])/255, float64(c.values[index+1])/255
		} else {
			a, b = float64(binary.BigEndian.Uint16(c.values[2*index:]))/65535, float64(binary.BigEndian.Uint16(c.values[2*index+2:]))/65535
		}
		result = a*(1-fraction) + b*fraction
	case iccCurveParametric:
		p := c.parameters
		switch c.function {
		case 0:
			result = math.Pow(value, p[0])
		case 1, 2:
			if value >= -p[2]/p[1] {
				result = math.Pow(max(0, p[1]*value+p[2]), p[0])
			}
			if c.function == 2 {
				result += p[3]
			}
		case 3, 4:
			if value >= p[4] {
				result = math.Pow(p[1]*value+p[2], p[0])
				if c.function == 4 {
					result += p[5]
				}
			} else {
				result = p[3] * value
				if c.function == 4 {
					result += p[6]
				}
			}
		default:
			return 0, fmt.Errorf("%w: ICC curve function", ErrUnsupported)
		}
	default:
		return 0, fmt.Errorf("%w: ICC curve kind", ErrInvalid)
	}
	if math.IsNaN(result) {
		return 0, fmt.Errorf("%w: non-real ICC curve value", ErrInvalid)
	}
	return colorClamp(result), nil
}

// evaluateExtended 按ICC曲线公式在扩展范围无裁剪求值，采样曲线超出单位区间时沿端点斜率线性外推
// 入参: value 有限输入分量
// 返回: float64 无裁剪曲线输出, error 非实数函数或输入错误
func (c iccCurve) evaluateExtended(value float64) (float64, error) {
	if !finite1(value) {
		return 0, fmt.Errorf("%w: ICC curve input", ErrInvalid)
	}
	var result float64
	switch c.kind {
	case iccCurveIdentity:
		return value, nil
	case iccCurveGamma:
		g := c.parameters[0]
		if g == 0 {
			return 1, nil
		}
		if g == 1 {
			return value, nil
		}
		result = math.Copysign(math.Pow(math.Abs(value), g), value)
	case iccCurveSampled:
		if value >= 0 && value <= 1 {
			return c.evaluate(value)
		}
		if c.precision != 1 && c.precision != 2 {
			return 0, fmt.Errorf("%w: ICC curve sample precision", ErrInvalid)
		}
		count := len(c.values) / c.precision
		if count < 2 {
			return 0, fmt.Errorf("%w: ICC sampled curve", ErrInvalid)
		}
		if value < 0 {
			y0, y1 := iccInverseCurveSample(c, 0), iccInverseCurveSample(c, 1)
			result = y0 + (y1-y0)*float64(count-1)*value
		} else {
			y0, y1 := iccInverseCurveSample(c, count-2), iccInverseCurveSample(c, count-1)
			result = y1 + (y1-y0)*float64(count-1)*(value-1)
		}
	case iccCurveParametric:
		p := c.parameters
		switch c.function {
		case 0:
			if p[0] == 0 {
				return 1, nil
			}
			if p[0] == 1 {
				return value, nil
			}
			result = math.Copysign(math.Pow(math.Abs(value), p[0]), value)
		case 1, 2:
			if value >= -p[2]/p[1] {
				base := p[1]*value + p[2]
				if p[0] == 0 {
					result = 1
				} else if base > 0 {
					result = math.Pow(base, p[0])
				}
			}
			if c.function == 2 {
				result += p[3]
			}
		case 3, 4:
			if value >= p[4] {
				base := p[1]*value + p[2]
				if p[0] == 0 {
					result = 1
				} else if base != 0 || p[0] < 0 {
					result = math.Pow(base, p[0])
				}
				if c.function == 4 {
					result += p[5]
				}
			} else {
				result = p[3] * value
				if c.function == 4 {
					result += p[6]
				}
			}
		default:
			return 0, fmt.Errorf("%w: ICC curve function", ErrUnsupported)
		}
	default:
		return 0, fmt.Errorf("%w: ICC curve kind", ErrInvalid)
	}
	if !finite1(result) {
		return 0, fmt.Errorf("%w: non-real ICC curve value", ErrInvalid)
	}
	return result, nil
}

// evaluate 执行有界转换，保留阶段之间的浮点精度且浮点管线不裁剪范围
// 入参: input 源分量
// 返回: [iccMaxChannels]float64 目标分量，数量由管线定义, error 输入或阶段错误
func (p *iccPipeline) evaluate(input []float64) ([iccMaxChannels]float64, error) {
	if p == nil || len(input) != p.inputs || p.inputs < 1 || p.inputs > iccMaxChannels || p.outputs < 1 || p.outputs > iccMaxChannels {
		return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC pipeline channels", ErrInvalid)
	}
	var values [iccMaxChannels]float64
	for i, value := range input {
		if !finite1(value) {
			return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC pipeline input", ErrInvalid)
		}
		if p.floating {
			values[i] = value
		} else {
			values[i] = colorClamp(value)
		}
	}
	count := p.inputs
	for _, stage := range p.stages {
		switch stage.kind {
		case iccStageMatrix:
			if count != 3 {
				return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC matrix stage channels", ErrInvalid)
			}
			original := values
			for row := range 3 {
				m := stage.matrix[row*3:]
				v := m[0]*original[0] + m[1]*original[1] + m[2]*original[2] + stage.matrix[9+row]
				if !finite1(v) {
					return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC matrix stage range", ErrInvalid)
				}
				if p.floating {
					values[row] = v
				} else {
					values[row] = colorClamp(v)
				}
			}
		case iccStageFloatMatrix:
			if count != stage.inputs || stage.outputs < 1 || stage.outputs > iccMaxChannels || len(stage.floatMatrix) != stage.outputs*stage.inputs+stage.outputs {
				return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC float matrix stage channels", ErrInvalid)
			}
			var next [iccMaxChannels]float64
			offsetBase := stage.outputs * stage.inputs
			for row := range stage.outputs {
				sum := stage.floatMatrix[offsetBase+row]
				rowBase := row * stage.inputs
				for col := range stage.inputs {
					sum += stage.floatMatrix[rowBase+col] * values[col]
				}
				if !finite1(sum) {
					return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC float matrix stage range", ErrInvalid)
				}
				next[row] = sum
			}
			values = next
			count = stage.outputs
		case iccStageCurves:
			if len(stage.curves) != count {
				return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC curve stage channels", ErrInvalid)
			}
			for i, curve := range stage.curves {
				value, err := curve.evaluate(values[i])
				if err != nil {
					return [iccMaxChannels]float64{}, err
				}
				values[i] = value
			}
		case iccStageSegmentedCurves:
			if len(stage.segCurves) != count {
				return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC segmented curve stage channels", ErrInvalid)
			}
			for i, curve := range stage.segCurves {
				value, err := curve.evaluate(values[i])
				if err != nil {
					return [iccMaxChannels]float64{}, err
				}
				values[i] = value
			}
		case iccStageCLUT:
			var err error
			values, err = stage.lookup(values[:count])
			if err != nil {
				return [iccMaxChannels]float64{}, err
			}
			count = stage.outputs
		default:
			return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC stage kind", ErrInvalid)
		}
	}
	if count != p.outputs {
		return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC pipeline output channels", ErrInvalid)
	}
	return values, nil
}

// lookup 按首通道变化最慢的表布局执行多线性插值，支持八位、十六位及三十二位浮点查找表
// 入参: input 当前阶段分量
// 返回: [iccMaxChannels]float64 插值输出, error 布局或参数错误
func (s iccStage) lookup(input []float64) ([iccMaxChannels]float64, error) {
	n := len(s.grid)
	if n < 1 || n > iccMaxChannels || len(input) != n || s.outputs < 1 || s.outputs > iccMaxChannels || s.precision != 1 && s.precision != 2 && s.precision != 4 {
		return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC CLUT layout", ErrInvalid)
	}
	if len(s.clut) > 0 && s.outputs == 3 {
		if n == 3 {
			g0, g1, g2 := s.grid[0], s.grid[1], s.grid[2]
			if g0 >= 2 && g1 >= 2 && g2 >= 2 && g0*g1*g2*3 <= len(s.clut) {
				if !finite3(input[0], input[1], input[2]) {
					return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC CLUT input", ErrInvalid)
				}
				p0 := colorClamp(input[0]) * float64(g0-1)
				l0 := min(int(p0), g0-2)
				f0 := p0 - float64(l0)
				p1 := colorClamp(input[1]) * float64(g1-1)
				l1 := min(int(p1), g1-2)
				f1 := p1 - float64(l1)
				p2 := colorClamp(input[2]) * float64(g2-1)
				l2 := min(int(p2), g2-2)
				f2 := p2 - float64(l2)
				s2 := 3
				s1 := 3 * g2
				s0 := s1 * g1
				i000 := l0*s0 + l1*s1 + l2*s2
				i001 := i000 + s2
				i010 := i000 + s1
				i011 := i010 + s2
				i100 := i000 + s0
				i101 := i100 + s2
				i110 := i100 + s1
				i111 := i110 + s2
				clut := s.clut
				_ = clut[i111+2]
				rf0, rf1, rf2 := 1-f0, 1-f1, 1-f2
				w00, w01, w10, w11 := rf0*rf1, rf0*f1, f0*rf1, f0*f1
				w000, w001 := w00*rf2, w00*f2
				w010, w011 := w01*rf2, w01*f2
				w100, w101 := w10*rf2, w10*f2
				w110, w111 := w11*rf2, w11*f2
				var out [iccMaxChannels]float64
				out[0] = clut[i000]*w000 + clut[i001]*w001 + clut[i010]*w010 + clut[i011]*w011 + clut[i100]*w100 + clut[i101]*w101 + clut[i110]*w110 + clut[i111]*w111
				out[1] = clut[i000+1]*w000 + clut[i001+1]*w001 + clut[i010+1]*w010 + clut[i011+1]*w011 + clut[i100+1]*w100 + clut[i101+1]*w101 + clut[i110+1]*w110 + clut[i111+1]*w111
				out[2] = clut[i000+2]*w000 + clut[i001+2]*w001 + clut[i010+2]*w010 + clut[i011+2]*w011 + clut[i100+2]*w100 + clut[i101+2]*w101 + clut[i110+2]*w110 + clut[i111+2]*w111
				if !finite3(out[0], out[1], out[2]) {
					return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC CLUT output range", ErrInvalid)
				}
				if s.precision != 4 {
					out[0] = colorClamp(out[0])
					out[1] = colorClamp(out[1])
					out[2] = colorClamp(out[2])
				}
				return out, nil
			}
		} else if n == 4 {
			g0, g1, g2, g3 := s.grid[0], s.grid[1], s.grid[2], s.grid[3]
			if g0 >= 2 && g1 >= 2 && g2 >= 2 && g3 >= 2 && g0*g1*g2*g3*3 <= len(s.clut) {
				if !finite4(input[0], input[1], input[2], input[3]) {
					return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC CLUT input", ErrInvalid)
				}
				p0 := colorClamp(input[0]) * float64(g0-1)
				l0 := min(int(p0), g0-2)
				f0 := p0 - float64(l0)
				p1 := colorClamp(input[1]) * float64(g1-1)
				l1 := min(int(p1), g1-2)
				f1 := p1 - float64(l1)
				p2 := colorClamp(input[2]) * float64(g2-1)
				l2 := min(int(p2), g2-2)
				f2 := p2 - float64(l2)
				p3 := colorClamp(input[3]) * float64(g3-1)
				l3 := min(int(p3), g3-2)
				f3 := p3 - float64(l3)
				s3 := 3
				s2 := 3 * g3
				s1 := s2 * g2
				s0 := s1 * g1
				i0000 := l0*s0 + l1*s1 + l2*s2 + l3*s3
				i0001 := i0000 + s3
				i0010 := i0000 + s2
				i0011 := i0010 + s3
				i0100 := i0000 + s1
				i0101 := i0100 + s3
				i0110 := i0100 + s2
				i0111 := i0110 + s3
				i1000 := i0000 + s0
				i1001 := i1000 + s3
				i1010 := i1000 + s2
				i1011 := i1010 + s3
				i1100 := i1000 + s1
				i1101 := i1100 + s3
				i1110 := i1100 + s2
				i1111 := i1110 + s3
				clut := s.clut
				_ = clut[i1111+2]
				rf0, rf1, rf2, rf3 := 1-f0, 1-f1, 1-f2, 1-f3
				a00, a01, a10, a11 := rf0*rf1, rf0*f1, f0*rf1, f0*f1
				b00, b01, b10, b11 := rf2*rf3, rf2*f3, f2*rf3, f2*f3
				w0000, w0001, w0010, w0011 := a00*b00, a00*b01, a00*b10, a00*b11
				w0100, w0101, w0110, w0111 := a01*b00, a01*b01, a01*b10, a01*b11
				w1000, w1001, w1010, w1011 := a10*b00, a10*b01, a10*b10, a10*b11
				w1100, w1101, w1110, w1111 := a11*b00, a11*b01, a11*b10, a11*b11
				var out [iccMaxChannels]float64
				out[0] = clut[i0000]*w0000 + clut[i0001]*w0001 + clut[i0010]*w0010 + clut[i0011]*w0011 +
					clut[i0100]*w0100 + clut[i0101]*w0101 + clut[i0110]*w0110 + clut[i0111]*w0111 +
					clut[i1000]*w1000 + clut[i1001]*w1001 + clut[i1010]*w1010 + clut[i1011]*w1011 +
					clut[i1100]*w1100 + clut[i1101]*w1101 + clut[i1110]*w1110 + clut[i1111]*w1111
				out[1] = clut[i0000+1]*w0000 + clut[i0001+1]*w0001 + clut[i0010+1]*w0010 + clut[i0011+1]*w0011 +
					clut[i0100+1]*w0100 + clut[i0101+1]*w0101 + clut[i0110+1]*w0110 + clut[i0111+1]*w0111 +
					clut[i1000+1]*w1000 + clut[i1001+1]*w1001 + clut[i1010+1]*w1010 + clut[i1011+1]*w1011 +
					clut[i1100+1]*w1100 + clut[i1101+1]*w1101 + clut[i1110+1]*w1110 + clut[i1111+1]*w1111
				out[2] = clut[i0000+2]*w0000 + clut[i0001+2]*w0001 + clut[i0010+2]*w0010 + clut[i0011+2]*w0011 +
					clut[i0100+2]*w0100 + clut[i0101+2]*w0101 + clut[i0110+2]*w0110 + clut[i0111+2]*w0111 +
					clut[i1000+2]*w1000 + clut[i1001+2]*w1001 + clut[i1010+2]*w1010 + clut[i1011+2]*w1011 +
					clut[i1100+2]*w1100 + clut[i1101+2]*w1101 + clut[i1110+2]*w1110 + clut[i1111+2]*w1111
				if !finite3(out[0], out[1], out[2]) {
					return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC CLUT output range", ErrInvalid)
				}
				if s.precision != 4 {
					out[0] = colorClamp(out[0])
					out[1] = colorClamp(out[1])
					out[2] = colorClamp(out[2])
				}
				return out, nil
			}
		}
	}
	var activeFrac [iccMaxChannels]float64
	var activeStride [iccMaxChannels]int
	active, baseIndex, cells := 0, 0, s.outputs
	for i := n - 1; i >= 0; i-- {
		if s.grid[i] < 2 || cells > len(s.data)/s.precision/s.grid[i] {
			return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC CLUT data", ErrInvalid)
		}
		curStride := cells
		cells *= s.grid[i]
		if !finite1(input[i]) {
			return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC CLUT input", ErrInvalid)
		}
		position := colorClamp(input[i]) * float64(s.grid[i]-1)
		low := min(int(position), s.grid[i]-2)
		frac := position - float64(low)
		if frac == 0 {
			baseIndex += low * curStride
		} else if frac == 1 {
			baseIndex += (low + 1) * curStride
		} else {
			baseIndex += low * curStride
			activeStride[active] = curStride
			activeFrac[active] = frac
			active++
		}
	}
	var out [iccMaxChannels]float64
	for corner := 0; corner < 1<<active; corner++ {
		index, weight := baseIndex, 1.0
		for i := range active {
			if corner>>i&1 != 0 {
				index += activeStride[i]
				weight *= activeFrac[i]
			} else {
				weight *= 1 - activeFrac[i]
			}
		}
		if weight == 0 {
			continue
		}
		if len(s.clut) >= index+s.outputs {
			for channel := range s.outputs {
				out[channel] += s.clut[index+channel] * weight
			}
			continue
		}
		for channel := range s.outputs {
			value := 0.0
			switch s.precision {
			case 1:
				value = float64(s.data[index+channel]) / 255
			case 2:
				value = float64(binary.BigEndian.Uint16(s.data[(index+channel)*2:])) / 65535
			case 4:
				value = float64(math.Float32frombits(binary.BigEndian.Uint32(s.data[(index+channel)*4:])))
				if !finite1(value) {
					return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC CLUT float value", ErrInvalid)
				}
			}
			out[channel] += value * weight
		}
	}
	for channel := range s.outputs {
		if !finite1(out[channel]) {
			return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC CLUT output range", ErrInvalid)
		}
		if s.precision != 4 {
			out[channel] = colorClamp(out[channel])
		}
	}
	return out, nil
}

// evaluate 按断点选择所属分段并无裁剪求值
// 入参: x 有限浮点输入
// 返回: float64 有限浮点输出, error 输入或求值错误
func (c iccSegmentedCurve) evaluate(x float64) (float64, error) {
	if !finite1(x) || len(c.segments) == 0 {
		return 0, fmt.Errorf("%w: ICC segmented curve input", ErrInvalid)
	}
	idx := len(c.segments) - 1
	for i, bp := range c.breakpoints {
		if x <= bp {
			idx = i
			break
		}
	}
	lo, hi := 0.0, 0.0
	if idx > 0 && idx < len(c.segments)-1 {
		lo, hi = c.breakpoints[idx-1], c.breakpoints[idx]
	}
	return c.segments[idx].evaluateAt(x, lo, hi)
}

// evaluateAt 求单个公式段或采样段在指定坐标的值，采样段以左断点延续值作为起点线性插值
// 入参: x 输入值, lo 采样段左断点, hi 采样段右断点
// 返回: float64 有限输出值, error 非实数或溢出错误
func (s iccFloatCurveSegment) evaluateAt(x, lo, hi float64) (float64, error) {
	var result float64
	if s.sampled {
		count := len(s.values) / 4
		if count == 0 {
			return 0, fmt.Errorf("%w: ICC sampled curve segment", ErrInvalid)
		}
		if hi <= lo || x >= hi {
			result = float64(math.Float32frombits(binary.BigEndian.Uint32(s.values[(count-1)*4:])))
		} else if x <= lo {
			result = s.startValue
		} else {
			pos := (x - lo) / (hi - lo) * float64(count)
			idx := int(pos)
			if idx >= count {
				result = float64(math.Float32frombits(binary.BigEndian.Uint32(s.values[(count-1)*4:])))
			} else {
				frac := pos - float64(idx)
				y0 := s.startValue
				if idx > 0 {
					y0 = float64(math.Float32frombits(binary.BigEndian.Uint32(s.values[(idx-1)*4:])))
				}
				y1 := float64(math.Float32frombits(binary.BigEndian.Uint32(s.values[idx*4:])))
				result = y0*(1-frac) + y1*frac
			}
		}
	} else {
		p := s.parameters
		switch s.function {
		case 0:
			result = iccFloatClamp(iccFloatClamp(iccFloatPow(p[1]*x+p[2], p[0])) + p[3])
		case 1:
			arg := p[2]*iccFloatClamp(iccFloatPow(x, p[0])) + p[3]
			if !(arg > iccMinFloat32) {
				arg = iccMinFloat32
			} else if math.IsInf(arg, 1) {
				arg = math.MaxFloat32
			}
			result = iccFloatClamp(p[1]*math.Log10(arg) + p[4])
		case 2:
			exp := p[2]*x + p[3]
			var powered float64
			switch {
			case exp == 0:
				powered = 1
			case p[1] == 0:
				if exp < 0 {
					powered = math.MaxFloat32
				}
			case p[1] > 0:
				powered = math.Pow(p[1], exp)
			case math.Trunc(exp) == exp:
				powered = math.Pow(p[1], exp)
			}
			result = iccFloatClamp(p[0]*iccFloatClamp(powered) + p[4])
		default:
			return 0, fmt.Errorf("%w: ICC formula curve function", ErrUnsupported)
		}
	}
	if !finite1(result) {
		return 0, fmt.Errorf("%w: non-finite ICC segmented curve value", ErrInvalid)
	}
	return result, nil
}

// toLinearSRGB 将归一化源RGB或灰度像素按CICP转换为未裁剪的D65线性scRGB，HDR按100cd/m²归一化
// 入参: r/g/b 源像素分量, gray 是否为单通道灰度源
// 返回: [3]float64 线性scRGB三通道
func (t *imageCICPTransform) toLinearSRGB(r, g, b float64, gray bool) [3]float64 {
	if gray {
		g, b = r, r
	}
	rgb := [3]float64{
		(r - t.offset) * t.scale,
		(g - t.offset) * t.scale,
		(b - t.offset) * t.scale,
	}
	if t.hdr {
		for i, v := range rgb {
			rgb[i] = cicpHDRInverseTransfer(v, t.transfer)
		}
		scale := 100.0
		if t.transfer == 18 {
			rgb = cicpHLGDisplayLight(rgb, t.hlgLuma, t.peakNits)
			scale = t.peakNits / 100.0
		}
		for i := range rgb {
			rgb[i] *= scale
		}
	} else {
		for i, v := range rgb {
			rgb[i] = cicpSDRInverseTransfer(v, t.transfer)
		}
	}
	if gray && !t.hdr && t.primaries != 10 {
		return [3]float64{rgb[0], rgb[0], rgb[0]}
	}
	return iccMatrixColor(t.linearMatrix, rgb)
}

// tag 取得标签的原始只读字节，未定义时返回nil
// 入参: name 四字节标签标识
// 返回: []byte 原始标签
func (p *iccProfile) tag(name string) []byte {
	tag, ok := p.tags[name]
	if !ok {
		return nil
	}
	return p.data[uint64(tag.offset) : uint64(tag.offset)+uint64(tag.size)]
}

// inputChannels 返回ICC配置用于颜色分量校验的输入通道数，命名专色配置取ncl2命名色数量
// 返回: int 输入通道数
func (p *iccProfile) inputChannels() int {
	if p == nil {
		return 0
	}
	if p.class == "nmcl" {
		if ncl2 := p.tag("ncl2"); len(ncl2) >= 16 {
			return int(binary.BigEndian.Uint32(ncl2[12:16]))
		}
	}
	return p.channels
}

// step 检查取消状态
// 返回: error 取消错误
func (v *iccMetadataValidator) step() error {
	return checkContext(v.ctx)
}

// ascii 检查计入长度的7位ASCII字符串及其末尾终止符
// 入参: data 字符串字节
// 返回: error 编码、终止、资源或取消错误
func (v *iccMetadataValidator) ascii(data []byte) error {
	if len(data) == 0 || data[len(data)-1] != 0 {
		return fmt.Errorf("%w: ICC ASCII termination", ErrInvalid)
	}
	for i, value := range data[:len(data)-1] {
		if i%1024 == 0 {
			if err := v.step(); err != nil {
				return err
			}
		}
		if value > 127 || value == 0 {
			return fmt.Errorf("%w: ICC ASCII string", ErrInvalid)
		}
	}
	return nil
}

// description 校验ICCv2描述标签的ASCII、UTF-16BE及ScriptCode字段并返回占用字节数
// 入参: data 从描述类型起始处开始的字节
// 返回: uint64 描述占用字节数, error 格式、能力、资源或取消错误
func (v *iccMetadataValidator) description(data []byte) (uint64, error) {
	if err := iccMetadataType(data, "desc"); err != nil {
		return 0, err
	}
	if len(data) < 12 {
		return 0, fmt.Errorf("%w: ICC description count", ErrInvalid)
	}
	end := 12 + uint64(binary.BigEndian.Uint32(data[8:]))
	if end+8 > uint64(len(data)) {
		return 0, fmt.Errorf("%w: ICC description ASCII range", ErrInvalid)
	}
	if err := v.ascii(data[12:end]); err != nil {
		return 0, err
	}
	count := uint64(binary.BigEndian.Uint32(data[end+4:]))
	start := end + 8
	end = start + 2*count
	if end+70 > uint64(len(data)) {
		return 0, fmt.Errorf("%w: ICC description Unicode range", ErrInvalid)
	}
	if count != 0 {
		if binary.BigEndian.Uint16(data[end-2:]) != 0 {
			return 0, fmt.Errorf("%w: ICC description Unicode termination", ErrInvalid)
		}
		if err := v.utf16(data[start:end-2], true); err != nil {
			return 0, err
		}
	}
	scriptCount := int(data[end+2])
	if scriptCount > 67 || scriptCount != 0 && data[end+3+uint64(scriptCount)-1] != 0 {
		return 0, fmt.Errorf("%w: ICC ScriptCode description", ErrInvalid)
	}
	return end + 70, nil
}

// localized 检查mluc记录和UTF-16BE存储，允许记录共享字符串及扩展记录步长
// 入参: data 从mluc类型起始处开始的字节
// 返回: uint64 已引用数据的结束位置, error 格式、资源或取消错误
func (v *iccMetadataValidator) localized(data []byte) (uint64, error) {
	if err := iccMetadataType(data, "mluc"); err != nil {
		return 0, err
	}
	if len(data) < 16 {
		return 0, fmt.Errorf("%w: ICC localized header", ErrInvalid)
	}
	count, stride := uint64(binary.BigEndian.Uint32(data[8:])), uint64(binary.BigEndian.Uint32(data[12:]))
	if count == 0 {
		return 16, nil
	}
	if stride < 12 || 16+count*stride > uint64(len(data)) {
		return 0, fmt.Errorf("%w: ICC localized records", ErrInvalid)
	}
	end := 16 + count*stride
	used := end
	checked := make(map[iccTag]bool)
	for i := uint64(0); i < count; i++ {
		if err := v.step(); err != nil {
			return 0, err
		}
		row := data[16+i*stride:]
		if row[0] < 'a' || row[0] > 'z' || row[1] < 'a' || row[1] > 'z' || (row[2] != 0 || row[3] != 0) && (row[2] < 'A' || row[2] > 'Z' || row[3] < 'A' || row[3] > 'Z') {
			return 0, fmt.Errorf("%w: ICC localized language or region", ErrInvalid)
		}
		rangeKey := iccTag{offset: binary.BigEndian.Uint32(row[8:]), size: binary.BigEndian.Uint32(row[4:])}
		start, size := uint64(rangeKey.offset), uint64(rangeKey.size)
		if size%2 != 0 || start < end || start+size > uint64(len(data)) {
			return 0, fmt.Errorf("%w: ICC localized string range", ErrInvalid)
		}
		used = max(used, start+size)
		if checked[rangeKey] {
			continue
		}
		if err := v.utf16(data[start:start+size], false); err != nil {
			return 0, err
		}
		if len(checked) < iccMetadataCacheEntries {
			checked[rangeKey] = true
		}
	}
	return used, nil
}

// utf16 按码元长度检查UTF-16BE及代理对，不分配解码副本
// 入参: data 字符串字节，不含v2描述的终止符, nonzero 是否禁止字段内部出现零码元
// 返回: error 编码、资源或取消错误
func (v *iccMetadataValidator) utf16(data []byte, nonzero bool) error {
	if len(data)%2 != 0 {
		return fmt.Errorf("%w: ICC Unicode byte length", ErrInvalid)
	}
	checkpoint := 0
	for i := 0; i < len(data); i += 2 {
		if i >= checkpoint {
			if err := v.step(); err != nil {
				return err
			}
			checkpoint = i + 1024
		}
		value := binary.BigEndian.Uint16(data[i:])
		if nonzero && value == 0 {
			return fmt.Errorf("%w: ICC embedded Unicode terminator", ErrInvalid)
		}
		if value >= 0xd800 && value <= 0xdbff {
			if i+4 > len(data) {
				return fmt.Errorf("%w: ICC Unicode surrogate", ErrInvalid)
			}
			next := binary.BigEndian.Uint16(data[i+2:])
			if next < 0xdc00 || next > 0xdfff {
				return fmt.Errorf("%w: ICC Unicode surrogate", ErrInvalid)
			}
			i += 2
		} else if value >= 0xdc00 && value <= 0xdfff {
			return fmt.Errorf("%w: ICC Unicode surrogate", ErrInvalid)
		}
	}
	return nil
}

// sequence 检查配置文件序列及逐项内嵌的制造商、型号描述
// 入参: data 序列标签, major ICC主版本
// 返回: error 格式、能力、资源或取消错误
func (v *iccMetadataValidator) sequence(data []byte, major uint32) error {
	if err := iccMetadataType(data, "pseq"); err != nil {
		return err
	}
	if len(data) < 12 {
		return fmt.Errorf("%w: ICC sequence header", ErrInvalid)
	}
	count := uint64(binary.BigEndian.Uint32(data[8:]))
	minimum := uint64(52)
	if major == 2 {
		minimum = 202
	}
	if count > uint64(len(data)-12)/minimum {
		return fmt.Errorf("%w: ICC sequence count", ErrInvalid)
	}
	position := uint64(12)
	for range count {
		if err := v.step(); err != nil {
			return err
		}
		if position+20 > uint64(len(data)) {
			return fmt.Errorf("%w: ICC sequence entry", ErrInvalid)
		}
		position += 20
		for range 2 {
			var used uint64
			var err error
			if major == 2 {
				used, err = v.description(data[position:])
			} else {
				used, err = v.localized(data[position:])
			}
			if err != nil {
				return err
			}
			position += used
		}
	}
	if position != uint64(len(data)) {
		return fmt.Errorf("%w: ICC sequence size", ErrInvalid)
	}
	return nil
}

// fromXYZ 将物理XYZ编码为目标设备分量，支持最多十五通道、绝对色度及浮点B2D管线
// 入参: xyz D50连接空间值，绝对意图时为绝对色度
// 返回: [iccMaxChannels]float64 前profile.channels项有效, error 非有限输入或转换错误
func (t *iccTargetTransform) fromXYZ(xyz [3]float64) ([iccMaxChannels]float64, error) {
	if !finite3(xyz[0], xyz[1], xyz[2]) {
		return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC target PCS value", ErrInvalid)
	}
	if t.intent == 3 && !t.absolutePCS && t.white != iccPCSWhite {
		for axis := range 3 {
			xyz[axis] *= iccPCSWhite[axis] / t.white[axis]
		}
	}
	if !finite3(xyz[0], xyz[1], xyz[2]) {
		return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC target white adaptation", ErrInvalid)
	}
	if t.pipeline != nil {
		input := xyz
		if t.pipeline.floating {
			if t.profile.pcs == "Lab " {
				input = iccXYZToLab(xyz)
			}
		} else if t.profile.pcs == "XYZ " {
			for axis := range 3 {
				input[axis] *= 32768.0 / 65535
			}
		} else {
			lab := iccXYZToLab(xyz)
			input = [3]float64{lab[0] / 100, (lab[1] + 128) / 255, (lab[2] + 128) / 255}
			if t.pipeline.legacyLab {
				input = [3]float64{lab[0] * 65280 / (100 * 65535), (lab[1] + 128) * 256 / 65535, (lab[2] + 128) * 256 / 65535}
			}
		}
		if !finite3(input[0], input[1], input[2]) {
			return [iccMaxChannels]float64{}, fmt.Errorf("%w: ICC target PCS encoding range", ErrInvalid)
		}
		return t.pipeline.evaluate(input[:])
	}
	var result [iccMaxChannels]float64
	if t.gray {
		value := xyz[1] / iccPCSWhite[1]
		if t.profile.pcs == "Lab " {
			value = iccXYZToLab(xyz)[0] / 100
		}
		result[0] = inverseICCCurve(t.inverse[0], value)
	} else {
		linear := iccMatrixColor(t.matrix, xyz)
		if !finite3(linear[0], linear[1], linear[2]) {
			return result, fmt.Errorf("%w: ICC inverse matrix range", ErrInvalid)
		}
		for axis := range 3 {
			result[axis] = inverseICCCurve(t.inverse[axis], linear[axis])
		}
	}
	return result, nil
}

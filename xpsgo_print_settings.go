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
	"errors"
	"fmt"
	"io"
	"maps"
	"math"
	"math/big"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"
)

// PrintSelectionUnknown 等常量表示Print Schema Feature的选项选择模式枚举
const (
	// PrintSelectionUnknown 表示未知的Feature选择方式
	PrintSelectionUnknown PrintSelection = iota
	// PrintSelectionOne 表示同一Feature仅允许选择一个Option
	PrintSelectionOne
	// PrintSelectionMany 表示同一Feature允许同时选择多个Option
	PrintSelectionMany
)

// PrintScopeUnknown 等常量表示打印票据的作用域层级枚举
const (
	// PrintScopeUnknown 表示未知打印票据作用域
	PrintScopeUnknown PrintScope = iota
	// PrintScopeJob 表示作业级打印票据作用域
	PrintScopeJob
	// PrintScopeDocument 表示文档级打印票据作用域
	PrintScopeDocument
	// PrintScopePage 表示页面级打印票据作用域
	PrintScopePage
)

// printFrameworkNS 等常量定义Print Schema框架、关键字、值类型命名空间及票据内容类型
const (
	// printFrameworkNS 定义Print Schema Framework 1.0命名空间
	printFrameworkNS = "http://schemas.microsoft.com/windows/2003/08/printing/printschemaframework"
	// printFramework2NS 定义Print Schema Framework 2.0命名空间
	printFramework2NS = "http://schemas.microsoft.com/windows/2013/12/printing/printschemaframework2"
	// printKeywordsNS 定义Print Schema公共关键字1.0命名空间
	printKeywordsNS = "http://schemas.microsoft.com/windows/2003/08/printing/printschemakeywords"
	// printKeywordsV11NS 定义Print Schema公共关键字1.1命名空间
	printKeywordsV11NS = "http://schemas.microsoft.com/windows/2013/05/printing/printschemakeywordsv11"
	// printKeywordsV12NS 定义Print Schema公共关键字1.2命名空间
	printKeywordsV12NS = "http://schemas.microsoft.com/windows/2013/12/printing/printschemakeywordsv12"
	// printKeywords2NS 定义Print Schema公共关键字2.0命名空间
	printKeywords2NS = "http://schemas.microsoft.com/windows/2015/02/printing/printschemakeywords2"
	// printValueNS 定义XML Schema值类型命名空间
	printValueNS = "http://www.w3.org/2001/XMLSchema"
	// printTicketType 定义XPS 1.0打印票据内容类型
	printTicketType = "application/vnd.ms-printing.printticket+xml"
	// printTicket2Type 定义OpenXPS PrintTicket2内容类型
	printTicket2Type = "application/vnd.ms-printschematicket+xml"
	// printBuilderNS 定义打印票据构建器默认自定义关键字命名空间
	printBuilderNS = "http://schemas.xpsgo.dev/printing/keywords"
)

// PrintSettingUnknown 等常量表示Print Schema框架节点元素类型枚举
const (
	// PrintSettingUnknown 表示未知的Print Schema框架元素类型
	PrintSettingUnknown PrintSettingKind = iota
	// PrintSettingFeature 表示Feature元素
	PrintSettingFeature
	// PrintSettingOption 表示Option元素
	PrintSettingOption
	// PrintSettingParameterInit 表示ParameterInit元素
	PrintSettingParameterInit
	// PrintSettingParameterRef 表示ParameterRef元素
	PrintSettingParameterRef
	// PrintSettingProperty 表示Property元素
	PrintSettingProperty
	// PrintSettingScoredProperty 表示ScoredProperty元素
	PrintSettingScoredProperty
	// PrintSettingValue 表示Value元素
	PrintSettingValue
	// PrintSettingParameterDef 表示ParameterDef元素
	PrintSettingParameterDef
)

// PrintConstraintUnknown 等常量表示PrintCapabilities选项约束状态枚举
const (
	// PrintConstraintUnknown 表示未声明选项约束状态
	PrintConstraintUnknown PrintConstraint = iota
	// PrintConstraintNone 表示选项在当前配置下无约束
	PrintConstraintNone
	// PrintConstraintSettings 表示选项受当前打印票据设置约束
	PrintConstraintSettings
	// PrintConstraintAdministrator 表示选项受管理员策略约束
	PrintConstraintAdministrator
	// PrintConstraintDevice 表示选项受打印设备硬件配置约束
	PrintConstraintDevice
)

// printDocumentTicket 等常量表示打印设置XML文档的内部类别枚举
const (
	// printDocumentTicket 表示打印票据文档类别
	printDocumentTicket printDocumentMode = iota
	// printDocumentCapabilities 表示PrintCapabilities能力文档类别
	printDocumentCapabilities
	// printDocumentDeviceCapabilities 表示PrintDeviceCapabilities设备能力文档类别
	printDocumentDeviceCapabilities
)

// printSettingNames 保存Framework元素名称，索引对应公开元素类型
var printSettingNames = [...]string{"", "Feature", "Option", "ParameterInit", "ParameterRef", "Property", "ScoredProperty", "Value", "ParameterDef"}

// printConstraintNames 保存约束枚举对应的关键字名称，Unknown表示未声明
var printConstraintNames = [...]string{"", "None", "PrintTicketSettings", "AdminSettings", "DeviceSettings"}

// printAllowedOrientations 等变量保存Print Schema各标准特性允许的公共关键字白名单
var (
	// printAllowedOrientations 保存允许的页面方向关键字白名单
	printAllowedOrientations = []string{"Portrait", "Landscape", "ReversePortrait", "ReverseLandscape"}
	// printAllowedScalings 保存允许的页面缩放模式关键字白名单
	printAllowedScalings = []string{"None", "Custom", "CustomSquare", "FitApplicationMediaSizeToPageImageableSize", "FitApplicationContentSizeToPageImageableSize", "FitApplicationBleedSizeToPageImageableSize", "FitApplicationMediaSizeToPageMediaSize"}
	// printAllowedScaleOffsetAlignments 保存允许的缩放偏移对齐关键字白名单
	printAllowedScaleOffsetAlignments = []string{"Center", "TopLeft", "TopCenter", "TopRight", "LeftCenter", "RightCenter", "BottomLeft", "BottomCenter", "BottomRight"}
	// printAllowedMirrorImages 保存允许的页面镜像模式关键字白名单
	printAllowedMirrorImages = []string{"None", "MirrorImageWidth", "MirrorImageHeight"}
	// printAllowedPageOrders 保存允许的页面输出顺序关键字白名单
	printAllowedPageOrders = []string{"Standard", "Reverse"}
	// printAllowedCollateModes 保存允许的逐份打印关键字白名单
	printAllowedCollateModes = []string{"Collated", "Uncollated"}
	// printAllowedPresentationDirections 保存允许的多合一拼版排列方向关键字白名单
	printAllowedPresentationDirections = []string{"RightBottom", "BottomRight", "LeftBottom", "BottomLeft", "RightTop", "TopRight", "LeftTop", "TopLeft"}
	// printAllowedDuplexOptions 保存允许的双面打印选项关键字白名单
	printAllowedDuplexOptions = []string{"OneSided", "TwoSidedLongEdge", "TwoSidedShortEdge"}
	// printAllowedBorderlessOptions 保存允许的无边距打印选项关键字白名单
	printAllowedBorderlessOptions = []string{"None", "Borderless"}
	// printAllowedOutputColors 保存允许的输出色彩模式关键字白名单
	printAllowedOutputColors = []string{"Color", "Grayscale", "Monochrome"}
	// printAllowedColorManagements 保存允许的色彩管理模式关键字白名单
	printAllowedColorManagements = []string{"None", "Device", "Driver", "System"}
	// printAllowedRenderingIntents 保存允许的打印色彩渲染意图关键字白名单
	printAllowedRenderingIntents = []string{"AbsoluteColorimetric", "BusinessGraphics", "Photographs", "RelativeColorimetric"}
	// printAllowedOutputQualities 保存允许的打印质量关键字白名单
	printAllowedOutputQualities = []string{"Automatic", "Draft", "Fax", "High", "Normal", "Photographic", "Text"}
	// printAllowedPhotoPrintingIntents 保存允许的照片打印意图关键字白名单
	printAllowedPhotoPrintingIntents = []string{"None", "PhotoBest", "PhotoDraft", "PhotoStandard"}
	// printAllowedBindingOptions 保存允许的装订选项关键字白名单
	printAllowedBindingOptions = []string{"None", "Bale", "BindBottom", "BindLeft", "BindRight", "BindTop", "Booklet", "EdgeStitchBottom", "EdgeStitchLeft", "EdgeStitchRight", "EdgeStitchTop", "Fold", "JogOffset", "Trim"}
	// printAllowedStapleOptions 保存允许的订书选项关键字白名单
	printAllowedStapleOptions = []string{"None", "SaddleStitch", "StapleBottomLeft", "StapleBottomRight", "StapleDualBottom", "StapleDualLeft", "StapleDualRight", "StapleDualTop", "StapleTopLeft", "StapleTopRight"}
	// printAllowedHolePunchOptions 保存允许的打孔选项关键字白名单
	printAllowedHolePunchOptions = []string{"None", "BottomEdge", "LeftEdge", "RightEdge", "TopEdge"}
	// printAllowedWatermarkLayers 保存允许的水印图层位置关键字白名单
	printAllowedWatermarkLayers = []string{"Overlay", "Underlay"}
	// printMutexFeatureGroups 保存跨作业、文档与页面作用域互斥的公共Feature分组
	printMutexFeatureGroups = [][]string{
		{"JobBindAllDocuments", "DocumentBinding"},
		{"JobDuplexAllDocumentsContiguously", "DocumentDuplex"},
		{"JobNUpAllDocumentsContiguously", "DocumentNUp"},
		{"JobCollateAllDocuments", "DocumentCollate"},
		{"JobStapleAllDocuments", "DocumentStaple"},
		{"JobHolePunch", "DocumentHolePunch"},
		{"JobInputBin", "DocumentInputBin", "PageInputBin"},
		{"JobOutputBin", "DocumentOutputBin", "PageOutputBin"},
	}
	// printMutexParameterGroups 保存跨作业、文档与页面作用域互斥的公共Parameter分组
	printMutexParameterGroups = [][]string{
		{"JobCopiesAllDocuments", "DocumentCopiesAllPages", "PageCopies"},
	}
	// printDeviceControlFeatures 保存仅作用于打印设备硬件控制的公共Feature集合
	printDeviceControlFeatures = map[string]bool{
		"PageMediaType":              true,
		"PageOutputQuality":          true,
		"PagePhotoPrintingIntent":    true,
		"PageResolution":             true,
		"JobInputBin":                true,
		"DocumentInputBin":           true,
		"PageInputBin":               true,
		"JobOutputBin":               true,
		"DocumentOutputBin":          true,
		"PageOutputBin":              true,
		"JobStapleAllDocuments":      true,
		"DocumentStaple":             true,
		"JobHolePunch":               true,
		"DocumentHolePunch":          true,
		"PageTrueTypeFontMode":       true,
		"PageDeviceFontSubstitution": true,
	}
)

// PrintSelection 表示Feature允许同时选择一个或多个Option
type PrintSelection uint8

// PrintScope 表示打印票据所关联的作业、文档或页面层级
type PrintScope uint8

// PrintTicket 保存打印票据的关联位置、内容类型及独立数据，不推断设备能力或合并打印参数
// OpenXPS允许实现自定义票据格式，Data不限定为XML
type PrintTicket struct {
	Source      string
	Part        string
	Scope       PrintScope
	ContentType string
	Data        []byte
}

// PrintSettingKind 表示打印票据及设备能力文档的Framework元素类型
type PrintSettingKind uint8

// PrintConstraint 表示Option在当前设备配置下的选择约束
type PrintConstraint uint8

// PrintSettings 保存Framework版本、可选PDC变更标识及打印票据根元素列表
type PrintSettings struct {
	Version              uint32
	CapabilitiesChangeID string
	Elements             []PrintSetting
}

// PrintSetting 保存展开后的关键字名称、子元素或值，不依赖输入XML的前缀拼写
// Option允许省略Name，只有Value元素使用Value，Constraint仅适用于能力文档的Option
// Default与HasDefault保存Print Schema v2选项的psf2:default声明
type PrintSetting struct {
	Kind       PrintSettingKind
	Name       xml.Name
	Children   []PrintSetting
	Value      *PrintValue
	Constraint PrintConstraint
	Default    bool
	HasDefault bool
}

// PrintValue 保存值类型和字符数据，QName保存QName值或QName参数字符串默认值中的展开名称
// 空Type采用xs:string，空字符数据允许表示未赋值，字符串或QName类型的非空QName优先用于编码
type PrintValue struct {
	Type  xml.Name
	Text  string
	QName xml.Name
}

// PrintSettingsOptions 设置资源预算、票据关联层级与向前兼容校验选项，参数算术默认最多处理4096位数字
// Option匹配默认最多执行100000次比较，预算不足返回ErrLimit，不改为近似匹配
// 非Unknown层级会在Framework校验前移除更宽作用域的根设置，不推断私有设备约束
// IgnoreUndeclaredFeatures开启时，ValidatePrintSelection对已知命名空间中能力文档未声明的扩展Feature记录非致命诊断并忽略，仍严格拦截不支持的Option值
type PrintSettingsOptions struct {
	Limits                   Limits
	Scope                    PrintScope
	MaxNumericDigits         int
	MaxOptionComparisons     int
	IgnoreUndeclaredFeatures bool
}

// printSettingsConfig 保存已校验的打印设置预算、关联层级、忽略策略与取消Context
type printSettingsConfig struct {
	PrintSettingsOptions
	context           context.Context
	ignoreUnsupported bool
}

// printSettingsEncoder 在纯内存中执行两遍命名空间收集与流式XML编码或精确字节计费
type printSettingsEncoder struct {
	options      printSettingsConfig
	framework    string
	limit        int64
	prefixes     map[string]string
	scope        map[string]string
	out          io.Writer
	strOut       io.StringWriter
	bytes        int64
	nextPrefix   int
	capabilities bool
}

// printDocumentMode 表示内部校验与编码的Print Schema文档类别
type printDocumentMode uint8

// printPrefixKey 标识同一父级作用域下同类元素的命名空间与去前缀关键字族
type printPrefixKey struct {
	kind  PrintSettingKind
	space string
	local string
}

// PrintCapabilities 保存当前设备配置的Framework能力描述
type PrintCapabilities struct {
	Version  uint32
	Elements []PrintSetting
}

// PrintImageableAreaSummary 保存能力文档声明的可打印介质尺寸与可打印区域（微米）
type PrintImageableAreaSummary struct {
	WidthMicrons        int64
	HeightMicrons       int64
	OriginWidthMicrons  int64
	OriginHeightMicrons int64
	ExtentWidthMicrons  int64
	ExtentHeightMicrons int64
}

// PrintMediaSummary 保存能力文档支持的单个纸型选项只读摘要
type PrintMediaSummary struct {
	Name          xml.Name
	StandardName  string
	WidthMicrons  int64
	HeightMicrons int64
	ImageableArea *PrintImageableAreaSummary
	Default       bool
	Constrained   PrintConstraint
}

// PrintResolutionSummary 保存能力文档支持的单个输出分辨率选项只读摘要
type PrintResolutionSummary struct {
	Name        xml.Name
	X           int
	Y           int
	Qualitative string
	Default     bool
	Constrained PrintConstraint
}

// PrintParameterSummary 保存能力文档声明的单个参数域只读摘要
type PrintParameterSummary struct {
	Name         xml.Name
	DataType     string
	UnitType     string
	Mandatory    string
	MinValue     string
	MaxValue     string
	Multiple     string
	DefaultValue string
}

// PrintFeatureSummary 保存能力文档中标准或自定义Feature的选择方式、选项及递归子Feature只读摘要
type PrintFeatureSummary struct {
	Name           xml.Name
	Selection      PrintSelection
	Options        []xml.Name
	DefaultOptions []xml.Name
	SubFeatures    []PrintFeatureSummary
}

// PrintCapabilitiesSummary 保存PrintCapabilities的通用只读能力摘要视图
type PrintCapabilitiesSummary struct {
	Version              uint32
	ImageableArea        *PrintImageableAreaSummary
	MediaSizes           []PrintMediaSummary
	Resolutions          []PrintResolutionSummary
	Orientations         []string
	Scalings             []string
	MirrorImage          []string
	PageOrders           []string
	CollateModes         []string
	DuplexModes          []PrintDuplex
	NUpCounts            []int
	PosterCounts         []int
	MaxCopies            int
	ColorModes           []PrintColorMode
	ColorManagements     []string
	RenderingIntents     []string
	OutputQualities      []string
	PhotoPrintingIntents []string
	InputBins            []string
	OutputBins           []string
	MediaTypes           []string
	Bindings             []PrintBinding
	Staples              []string
	HolePunches          []string
	Borderless           bool
	Watermark            bool
	Parameters           []PrintParameterSummary
	Features             []PrintFeatureSummary
}

// printParameterDomain 保存一个参数的基础域、步进及默认值，不解释私有单位或设备间约束
type printParameterDomain struct {
	kind         xml.Name
	defaultValue PrintValue
	mandatory    string
	unit         string
	minimum      *big.Rat
	maximum      *big.Rat
	multiple     *big.Rat
}

// printSelectionChecker 校验能力快照中的选择声明并约束Option及标量比较工作量
type printSelectionChecker struct {
	options     printSettingsConfig
	domains     map[xml.Name]*printParameterDomain
	namespaces  map[string]bool
	diagnostics []Diagnostic
	remaining   int
}

// printModelValidator 在纯内存中校验PrintSettings结构、作用域、嵌套、节点与字节预算
type printModelValidator struct {
	options      printSettingsConfig
	capabilities bool
	strictURI    bool
	limit        int64
	nodes        int
	bytes        int64
}

// PrintNormalizeOptions 设置PrintTicket规范化合并、设备能力补全的作用域、资源预算及私有命名空间白名单透传策略
// PreserveNamespaces中的私有扩展命名空间URI允许其未在能力文档声明的Feature、ParameterInit与Property原样透传保留
type PrintNormalizeOptions struct {
	Settings           PrintSettingsOptions
	PreserveNamespaces []string
}

// printNormalizer 在单次规范化调用中保存能力索引、参数域、请求来源、白名单命名空间、比较预算及诊断列表
type printNormalizer struct {
	options     printSettingsConfig
	domains     map[xml.Name]*printParameterDomain
	deltaFeats  map[xml.Name]bool
	deltaParams map[xml.Name]bool
	reqFeats    map[xml.Name]bool
	preserveNS  map[string]bool
	diagnostics []Diagnostic
	remaining   int
}

// DefaultPrintSettingsOptions 返回默认的打印设置解析与校验参数
// 返回: PrintSettingsOptions 打印设置参数
func DefaultPrintSettingsOptions() PrintSettingsOptions {
	return PrintSettingsOptions{Limits: DefaultLimits(), MaxNumericDigits: 4096, MaxOptionComparisons: 100000}
}

// ParsePrintSettings 解析Microsoft PrintTicket并校验Framework结构、QName及基本值类型
// 保留未知关键字，不验证关键字专属参数、设备能力或ParameterRef的设备默认值
// 入参: ctx 取消Context，nil采用Background, data UTF-8或UTF-16票据XML, options 解析参数，nil采用默认值
// 返回: *PrintSettings 独立设置结构, error XML、Framework、资源或取消错误
func ParsePrintSettings(ctx context.Context, data []byte, options *PrintSettingsOptions) (*PrintSettings, error) {
	configuration, err := printSettingsOptions(ctx, options)
	if err != nil {
		return nil, err
	}
	if err := checkContext(configuration.context); err != nil {
		return nil, err
	}
	if int64(len(data)) > min(configuration.Limits.MaxPartBytes, configuration.Limits.MaxMetadataBytes, configuration.Limits.MaxPackageBytes) {
		return nil, fmt.Errorf("%w: print settings byte budget", ErrLimit)
	}
	root, err := decodeXML(data, configuration.Limits)
	if err != nil {
		return nil, err
	}
	return parsePrintSettings(root, configuration)
}

// MergePrintSettings 合并根设置，同名Feature递归合并子Feature、Option与Property，其他同名项由delta覆盖
// 同族不同作用域前缀按高优先级作用域覆盖低层级项，作用域过滤分别应用于两个输入，不执行设备默认值或约束求解
// 入参: ctx 取消Context，nil采用Background, baseline 基础设置, delta 优先设置, options 合并结果的关联层级及资源参数
// 返回: *PrintSettings 独立合并结构, error 结构、资源或取消错误
func MergePrintSettings(ctx context.Context, baseline, delta *PrintSettings, options *PrintSettingsOptions) (*PrintSettings, error) {
	configuration, err := printSettingsOptions(ctx, options)
	if err != nil {
		return nil, err
	}
	base, err := validatePrintSettingsModel(baseline, configuration, printDocumentTicket)
	if err != nil {
		return nil, err
	}
	change, err := validatePrintSettingsModel(delta, configuration, printDocumentTicket)
	if err != nil {
		return nil, err
	}
	result, err := mergePrintSettingsInternal(base, change, configuration)
	if err != nil {
		return nil, err
	}
	if err := validatePrintSettingsOutputBudget(result, configuration, printDocumentTicket); err != nil {
		return nil, err
	}
	return result, nil
}

// EncodePrintSettings 校验并编码Framework票据，省略的版本采用1，Value始终写出明确类型
// 结构、预算或取消错误发生在写入调用方流之前，不接管输出流生命周期
// 入参: ctx 取消Context，nil采用Background, output 输出流, settings 设置结构, options 编码参数，nil采用默认值
// 返回: int64 实际写入字节数, error 结构、预算、取消或输出错误
func EncodePrintSettings(ctx context.Context, output io.Writer, settings *PrintSettings, options *PrintSettingsOptions) (int64, error) {
	configuration, err := printSettingsOptions(ctx, options)
	if err != nil {
		return 0, err
	}
	if output == nil {
		return 0, fmt.Errorf("%w: nil print settings output", ErrInvalid)
	}
	validated, err := validatePrintSettingsModel(settings, configuration, printDocumentTicket)
	if err != nil {
		return 0, err
	}
	return writeEncodedPrintSettings(output, validated, configuration, printDocumentTicket)
}

// ParsePrintCapabilities 校验能力文档的Framework结构、参数域、默认值及选择约束声明
// 不推断私有关键字语义，不访问打印机或外部资源
// 入参: ctx 取消Context，nil采用Background, data UTF-8或UTF-16能力XML, options 资源参数，Scope须为Unknown
// 返回: *PrintCapabilities 独立能力结构, error XML、Framework、资源或取消错误
func ParsePrintCapabilities(ctx context.Context, data []byte, options *PrintSettingsOptions) (*PrintCapabilities, error) {
	configuration, err := printSettingsOptions(ctx, options)
	if err != nil {
		return nil, err
	}
	if configuration.Scope != PrintScopeUnknown {
		return nil, fmt.Errorf("%w: scope on print capabilities", ErrInvalid)
	}
	if err := checkContext(configuration.context); err != nil {
		return nil, err
	}
	if int64(len(data)) > min(configuration.Limits.MaxPartBytes, configuration.Limits.MaxMetadataBytes, configuration.Limits.MaxPackageBytes) {
		return nil, fmt.Errorf("%w: print capabilities byte budget", ErrLimit)
	}
	root, err := decodeXML(data, configuration.Limits)
	if err != nil {
		return nil, err
	}
	value, err := parsePrintDocument(root, configuration, true)
	if err != nil {
		return nil, err
	}
	return &PrintCapabilities{Version: value.Version, Elements: value.Elements}, nil
}

// EncodePrintCapabilities 校验并编码能力文档，省略的版本采用1，不修改调用方模型
// Framework、预算或取消错误不会提前写入输出流
// 入参: ctx 取消Context，nil采用Background, output 输出流, capabilities 能力结构, options 资源参数，Scope须为Unknown
// 返回: int64 实际写入字节数, error 结构、预算、取消或输出错误
func EncodePrintCapabilities(ctx context.Context, output io.Writer, capabilities *PrintCapabilities, options *PrintSettingsOptions) (int64, error) {
	configuration, err := printSettingsOptions(ctx, options)
	if err != nil {
		return 0, err
	}
	if output == nil || capabilities == nil || configuration.Scope != PrintScopeUnknown {
		return 0, fmt.Errorf("%w: print capabilities encode parameters", ErrInvalid)
	}
	validated, err := validatePrintSettingsModel(&PrintSettings{Version: capabilities.Version, Elements: capabilities.Elements}, configuration, printDocumentCapabilities)
	if err != nil {
		return 0, err
	}
	return writeEncodedPrintSettings(output, validated, configuration, printDocumentCapabilities)
}

// ResolvePrintParameters 按能力文档校验票据的已知参数初始值，并将ParameterRef替换为独立值
// 检查Unconditional和被引用的Conditional参数，不按Multiple舍入，不进行Feature选择或设备约束求解
// 入参: ctx 取消Context，nil采用Background, settings 候选票据, capabilities 当前能力描述, options 资源、关联层级及算术预算
// 返回: *PrintSettings 独立解析结构, error 参数缺失、定义、基础域、资源或取消错误
func ResolvePrintParameters(ctx context.Context, settings *PrintSettings, capabilities *PrintCapabilities, options *PrintSettingsOptions) (*PrintSettings, error) {
	configuration, err := printSettingsOptions(ctx, options)
	if err != nil {
		return nil, err
	}
	if capabilities == nil {
		return nil, fmt.Errorf("%w: nil print capabilities", ErrInvalid)
	}
	model, err := validatePrintSettingsModelMode(settings, configuration, printDocumentTicket, false)
	if err != nil {
		return nil, err
	}
	capModel, err := validatePrintSettingsModelMode(&PrintSettings{Version: capabilities.Version, Elements: capabilities.Elements}, configuration, printDocumentCapabilities, false)
	if err != nil {
		return nil, err
	}
	domains := make(map[xml.Name]*printParameterDomain)
	for _, parameter := range capModel.Elements {
		if parameter.Kind != PrintSettingParameterDef {
			continue
		}
		if err := checkContext(configuration.context); err != nil {
			return nil, err
		}
		domain, err := printParameterDefinition(parameter, configuration)
		if err != nil {
			return nil, err
		}
		domains[printCanonicalKey(parameter.Name)] = domain
	}
	if err := resolvePrintParameterModel(model, domains, configuration); err != nil {
		return nil, err
	}
	result, err := validatePrintSettingsModel(model, configuration, printDocumentTicket)
	if err != nil {
		return nil, err
	}
	if err := validatePrintSettingsOutputBudget(result, configuration, printDocumentTicket); err != nil {
		return nil, err
	}
	return result, nil
}

// ValidatePrintSelection 校验已知Feature的Option数量、声明值及当前快照约束，报告被忽略的未知命名空间
// 不修改输入，不补充缺少设置，不执行近似评分、动态设备约束或默认配置调整
// 入参: ctx 取消Context，nil采用Background, settings 候选票据, capabilities 当前能力快照, options 资源、作用域及比较预算
// 返回: []Diagnostic 非致命诊断, error 选择、参数、未支持能力、资源或取消错误
func ValidatePrintSelection(ctx context.Context, settings *PrintSettings, capabilities *PrintCapabilities, options *PrintSettingsOptions) ([]Diagnostic, error) {
	configuration, err := printSettingsOptions(ctx, options)
	if err != nil {
		return nil, err
	}
	if capabilities == nil {
		return nil, fmt.Errorf("%w: nil print capabilities", ErrInvalid)
	}
	model, err := validatePrintSettingsModelMode(settings, configuration, printDocumentTicket, false)
	if err != nil {
		return nil, err
	}
	capModel, err := validatePrintSettingsModelMode(&PrintSettings{Version: capabilities.Version, Elements: capabilities.Elements}, configuration, printDocumentCapabilities, false)
	if err != nil {
		return nil, err
	}
	checker := printSelectionChecker{options: configuration, domains: make(map[xml.Name]*printParameterDomain), namespaces: make(map[string]bool), remaining: configuration.MaxOptionComparisons}
	checker.collectNamespaces(capModel.Elements)
	for _, setting := range capModel.Elements {
		if setting.Kind == PrintSettingParameterDef {
			domain, err := printParameterDefinition(setting, configuration)
			if err != nil {
				return nil, err
			}
			checker.domains[printCanonicalKey(setting.Name)] = domain
		}
	}
	model.Elements = checker.filter(model.Elements, capModel.Elements)
	if err := resolvePrintParameterModel(model, checker.domains, configuration); err != nil {
		return checker.diagnostics, err
	}
	err = checker.features(model.Elements, capModel.Elements)
	return checker.diagnostics, err
}

// ParsePrintDeviceCapabilities 解析Windows V4驱动PrintDeviceCapabilities文档并校验PSF2结构与参数域
// 支持标准psf2:PrintDeviceCapabilities根元素并允许省略或显式声明version="2"，Scope须为Unknown
// 入参: ctx 取消Context，nil采用Background, data UTF-8或UTF-16设备能力XML, options 解析参数，nil采用默认值
// 返回: *PrintSettings 独立设备能力结构, error XML、Framework、资源或取消错误
func ParsePrintDeviceCapabilities(ctx context.Context, data []byte, options *PrintSettingsOptions) (*PrintSettings, error) {
	configuration, err := printSettingsOptions(ctx, options)
	if err != nil {
		return nil, err
	}
	if configuration.Scope != PrintScopeUnknown {
		return nil, fmt.Errorf("%w: scope on print device capabilities", ErrInvalid)
	}
	if err := checkContext(configuration.context); err != nil {
		return nil, err
	}
	if int64(len(data)) > min(configuration.Limits.MaxPartBytes, configuration.Limits.MaxMetadataBytes, configuration.Limits.MaxPackageBytes) {
		return nil, fmt.Errorf("%w: print device capabilities byte budget", ErrLimit)
	}
	root, err := decodeXML(data, configuration.Limits)
	if err != nil {
		return nil, err
	}
	return parsePrintDocumentMode(root, configuration, printDocumentDeviceCapabilities)
}

// EncodePrintDeviceCapabilities 校验并按原生PSF2语法编码Windows V4驱动PrintDeviceCapabilities文档
// 省略的版本采用2，不修改调用方模型，结构、预算或取消错误不会提前写入输出流
// 入参: ctx 取消Context，nil采用Background, output 输出流, settings 设备能力结构, options 编码参数，Scope须为Unknown
// 返回: int64 实际写入字节数, error 结构、预算、取消或输出错误
func EncodePrintDeviceCapabilities(ctx context.Context, output io.Writer, settings *PrintSettings, options *PrintSettingsOptions) (int64, error) {
	configuration, err := printSettingsOptions(ctx, options)
	if err != nil {
		return 0, err
	}
	if output == nil || settings == nil || configuration.Scope != PrintScopeUnknown {
		return 0, fmt.Errorf("%w: print device capabilities encode parameters", ErrInvalid)
	}
	validated, err := validatePrintSettingsModel(settings, configuration, printDocumentDeviceCapabilities)
	if err != nil {
		return 0, err
	}
	return writeEncodedPrintSettings(output, validated, configuration, printDocumentDeviceCapabilities)
}

// NormalizePrintTicket 直接基于PrintCapabilities对基础票据与增量票据执行合并、约束消解、默认补全与参数量化
// 入参: ctx 取消Context，nil采用Background, capabilities 设备PrintCapabilities能力文档, base 基础票据，允许为nil, delta 优先增量票据，允许为nil, options 作用域及资源预算，nil采用默认值
// 返回: *PrintSettings 规范化后的独立打印设置, []Diagnostic 规范化过程产生的诊断记录, error 结构、能力、预算或取消错误
func NormalizePrintTicket(ctx context.Context, capabilities *PrintCapabilities, base, delta *PrintSettings, options *PrintSettingsOptions) (*PrintSettings, []Diagnostic, error) {
	if capabilities == nil {
		return nil, nil, fmt.Errorf("%w: nil print capabilities", ErrInvalid)
	}
	configuration, err := printSettingsOptions(ctx, options)
	if err != nil {
		return nil, nil, err
	}
	return normalizePrintSettingsInternal(base, delta, &PrintSettings{Version: capabilities.Version, Elements: capabilities.Elements}, printDocumentCapabilities, configuration, nil, false, true)
}

// NormalizePrintSettings 按Microsoft Print Schema规范对基础票据与增量票据执行合并、设备能力校验、约束消解、默认补全与参数量化
// capabilities支持PrintCapabilities或PrintDeviceCapabilities模型，输出完全合法且独立的PrintSettings
// 入参: ctx 取消Context，nil采用Background, base 基础票据，允许为nil, delta 优先增量票据，允许为nil, capabilities 设备能力文档, options 规范化参数，nil采用默认值
// 返回: *PrintSettings 规范化后的独立打印设置, []Diagnostic 规范化过程产生的诊断记录, error 结构、能力、预算或取消错误
func NormalizePrintSettings(ctx context.Context, base, delta, capabilities *PrintSettings, options *PrintNormalizeOptions) (*PrintSettings, []Diagnostic, error) {
	var settingsOpts *PrintSettingsOptions
	var preserveNS map[string]bool
	if options != nil {
		optsCopy := options.Settings
		settingsOpts = &optsCopy
		var err error
		preserveNS, err = validatePrintPreserveNamespaces(options.PreserveNamespaces)
		if err != nil {
			return nil, nil, err
		}
	}
	configuration, err := printSettingsOptions(ctx, settingsOpts)
	if err != nil {
		return nil, nil, err
	}
	if capabilities == nil {
		return nil, nil, fmt.Errorf("%w: nil print capabilities", ErrInvalid)
	}
	return normalizePrintSettingsInternal(base, delta, capabilities, printCapabilitiesDocumentMode(capabilities), configuration, preserveNS, false, true)
}

// printFrameworkSpace 判断命名空间是否属于Print Schema v1或v2框架命名空间
// 入参: space 展开命名空间URI
// 返回: bool 是否为框架命名空间
func printFrameworkSpace(space string) bool {
	return space == printFrameworkNS || space == printFramework2NS
}

// printPublicKeywordSpace 判断命名空间是否属于Print Schema公共关键字命名空间（v1.0/v1.1/v1.2/v2）
// 入参: space 展开命名空间URI
// 返回: bool 是否为公共关键字命名空间
func printPublicKeywordSpace(space string) bool {
	return space == printKeywordsNS || space == printKeywordsV11NS || space == printKeywordsV12NS || space == printKeywords2NS
}

// printCanonicalKey 将v1与v2框架命名空间归并到规范框架命名空间用于合并与查重，公共关键字各版本及私有命名空间均保留真实命名空间
// 入参: name 展开关键字名称
// 返回: xml.Name 规范化后的展开名称
func printCanonicalKey(name xml.Name) xml.Name {
	if printFrameworkSpace(name.Space) {
		return xml.Name{Space: printFrameworkNS, Local: name.Local}
	}
	return name
}

// printFindChildSetting 在同级元素列表中按类型与规范化xml.Name查找首个匹配节点并返回独立深拷贝
// 入参: elements 同级元素列表, kind 目标元素类型, name 目标展开名称
// 返回: PrintSetting 独立深拷贝节点, bool 是否找到
func printFindChildSetting(elements []PrintSetting, kind PrintSettingKind, name xml.Name) (PrintSetting, bool) {
	target := printCanonicalKey(name)
	for _, element := range elements {
		if element.Kind == kind && printCanonicalKey(element.Name) == target {
			return printCloneSetting(element), true
		}
	}
	return PrintSetting{}, false
}

// printCommonValue 读取公共Property唯一的直接标量Value
// 入参: property 公共属性
// 返回: *PrintValue 值, error 结构错误
func printCommonValue(property PrintSetting) (*PrintValue, error) {
	if len(property.Children) != 1 || property.Children[0].Kind != PrintSettingValue || property.Children[0].Value == nil {
		return nil, fmt.Errorf("%w: print common property structure", ErrInvalid)
	}
	if property.Children[0].Value.Type == (xml.Name{}) {
		value := *property.Children[0].Value
		value.Type = xml.Name{Space: printValueNS, Local: "string"}
		return &value, nil
	}
	return property.Children[0].Value, nil
}

// validatePrintCommon 检查公共关键字的位置、文档类别及基本值，不约束私有同名属性
// 入参: settings 当前层级内容, parent 父元素类型，根使用Unknown, capabilities 是否为能力文档
// 返回: error 公共关键字错误
func validatePrintCommon(settings []PrintSetting, parent PrintSettingKind, capabilities bool) error {
	for _, setting := range settings {
		if setting.Kind == PrintSettingProperty {
			selection := printFrameworkSpace(setting.Name.Space) && setting.Name.Local == "SelectionType"
			identity := printFrameworkSpace(setting.Name.Space) && setting.Name.Local == "IdentityOption"
			displayUI := printPublicKeywordSpace(setting.Name.Space) && setting.Name.Local == "DisplayUI"
			displayName := printPublicKeywordSpace(setting.Name.Space) && setting.Name.Local == "DisplayName"
			if selection || identity || displayUI || displayName {
				if !capabilities || selection && parent != PrintSettingFeature || identity && parent != PrintSettingOption {
					return fmt.Errorf("%w: print common property context", ErrInvalid)
				}
				value, err := printCommonValue(setting)
				if err != nil {
					return err
				}
				if selection {
					if _, err := (PrintSetting{Kind: PrintSettingFeature, Children: []PrintSetting{setting}}).Selection(); err != nil {
						return err
					}
				} else {
					if value.Type != (xml.Name{Space: printValueNS, Local: "string"}) {
						return fmt.Errorf("%w: print common property value type", ErrInvalid)
					}
					if identity && value.Text != "True" && value.Text != "False" || displayUI && value.Text != "Show" && value.Text != "Hide" {
						return fmt.Errorf("%w: print common property value", ErrInvalid)
					}
				}
			}
		}
		if err := validatePrintCommon(setting.Children, setting.Kind, capabilities); err != nil {
			return err
		}
	}
	return nil
}

// printTicketScope 根据固定布局部件的内容类型确定关联层级
// 入参: media 内容类型
// 返回: PrintScope 关联层级，其他内容类型返回Unknown
func printTicketScope(media string) PrintScope {
	switch {
	case strings.EqualFold(media, fixedContentType("fixeddocumentsequence")):
		return PrintScopeJob
	case strings.EqualFold(media, fixedContentType("fixeddocument")):
		return PrintScopeDocument
	case strings.EqualFold(media, fixedContentType("fixedpage")):
		return PrintScopePage
	default:
		return PrintScopeUnknown
	}
}

// printTicketTarget 校验当前方言的票据关系数量及内部目标URI
// 入参: source 源部件, relations 关系列表, format 文档方言
// 返回: string 票据部件，没有关联时为空, error 重复、外部或非法目标错误
func printTicketTarget(source string, relations []Relationship, format Format) (string, error) {
	var part string
	for _, relation := range relations {
		if relation.Type != formatNamespace(format)+"/printticket" {
			continue
		}
		if part != "" {
			return "", &PartError{Part: source, Err: fmt.Errorf("%w: multiple print ticket relationships", ErrInvalid)}
		}
		if relation.TargetMode != "" && relation.TargetMode != TargetModeInternal {
			return "", &PartError{Part: source, Err: fmt.Errorf("%w: external print ticket relationship", ErrInvalid)}
		}
		var err error
		part, err = resolvePart(source, relation.Target)
		if err != nil {
			return "", &PartError{Part: source, Err: err}
		}
		if opcRelationshipName(part) {
			return "", &PartError{Part: source, Err: fmt.Errorf("%w: relationship part as print ticket", ErrInvalid)}
		}
	}
	return part, nil
}

// printSettingsOptions 合并默认资源上限并检查作用域和上限
// 入参: ctx 取消Context, options 调用方参数
// 返回: printSettingsConfig 独立内部配置, error 参数错误
func printSettingsOptions(ctx context.Context, options *PrintSettingsOptions) (printSettingsConfig, error) {
	value := DefaultPrintSettingsOptions()
	if options != nil {
		value = *options
		value.Limits = mergeLimits(DefaultLimits(), options.Limits)
		if value.MaxNumericDigits == 0 {
			value.MaxNumericDigits = 4096
		}
		if value.MaxOptionComparisons == 0 {
			value.MaxOptionComparisons = 100000
		}
	}
	config := printSettingsConfig{PrintSettingsOptions: value, context: normalizeContext(ctx)}
	if value.Scope > PrintScopePage {
		return config, fmt.Errorf("%w: print settings scope", ErrInvalid)
	}
	if value.MaxNumericDigits < 1 || value.MaxOptionComparisons < 1 {
		return config, fmt.Errorf("%w: print settings parameter budget", ErrInvalid)
	}
	return config, validateLimits(value.Limits)
}

// parsePrintSettings 校验根版本并在作用域过滤后解析根设置
// 入参: root 已解析XML根, options 已校验参数
// 返回: *PrintSettings 设置结构, error Framework、作用域或取消错误
func parsePrintSettings(root *xmlElement, options printSettingsConfig) (*PrintSettings, error) {
	return parsePrintDocument(root, options, false)
}

// parsePrintDocument 按票据或能力文档规则校验根结构，支持Print Schema v1与v2框架，只有票据执行关联层级过滤
// 入参: root 已解析XML根, options 已校验参数, capabilities 是否为设备能力文档
// 返回: *PrintSettings 独立Framework结构, error 结构、资源或取消错误
func parsePrintDocument(root *xmlElement, options printSettingsConfig, capabilities bool) (*PrintSettings, error) {
	mode := printDocumentTicket
	if capabilities {
		mode = printDocumentCapabilities
	}
	return parsePrintDocumentMode(root, options, mode)
}

// parsePrintDocumentMode 按票据、PrintCapabilities或PrintDeviceCapabilities模式校验根结构与子元素
// 入参: root 已解析XML根, options 已校验参数, mode 文档类别模式
// 返回: *PrintSettings 独立Framework结构, error 结构、资源或取消错误
func parsePrintDocumentMode(root *xmlElement, options printSettingsConfig, mode printDocumentMode) (*PrintSettings, error) {
	capabilities := mode != printDocumentTicket
	rootName := "PrintTicket"
	if mode == printDocumentCapabilities {
		rootName = "PrintCapabilities"
	} else if mode == printDocumentDeviceCapabilities {
		rootName = "PrintDeviceCapabilities"
	}
	validSpace := printFrameworkSpace(root.Name.Space)
	if mode == printDocumentDeviceCapabilities {
		validSpace = root.Name.Space == printFramework2NS
	}
	if !validSpace || root.Name.Local != rootName || !xmlWhitespace(root.Text) {
		return nil, fmt.Errorf("%w: print settings root", ErrInvalid)
	}
	if err := printSettingsElementAttributes(root, true, "version"); err != nil {
		return nil, err
	}
	version, exists := root.attribute("version")
	version = strings.Trim(version, " \t\r\n")
	var parsedVersion uint32
	if mode == printDocumentDeviceCapabilities && !exists {
		parsedVersion = 2
	} else {
		if !exists || !printInteger(version) || strings.HasPrefix(version, "-") {
			return nil, fmt.Errorf("%w: print settings version", ErrInvalid)
		}
		version = strings.TrimLeft(strings.TrimPrefix(version, "+"), "0")
		if version == "" {
			return nil, fmt.Errorf("%w: print settings version", ErrInvalid)
		}
		if root.Name.Space == printFrameworkNS {
			if version != "1" {
				return nil, fmt.Errorf("%w: print settings framework version", ErrUnsupported)
			}
			parsedVersion = 1
		} else {
			if version != "2" {
				return nil, fmt.Errorf("%w: print settings framework version", ErrUnsupported)
			}
			parsedVersion = 2
		}
	}
	value := &PrintSettings{Version: parsedVersion}
	seen := make(map[xml.Name]bool)
	seenChangeID := false
	for _, child := range root.Children {
		if err := checkContext(options.context); err != nil {
			return nil, err
		}
		if mode == printDocumentDeviceCapabilities && (child.Name.Space == "" || child.Name.Space == printFramework2NS) && child.Name.Local == "CapabilitiesChangeID" {
			if _, hasPSFType := child.attributeNS(printFramework2NS, "psftype"); !hasPSFType {
				if seenChangeID {
					return nil, fmt.Errorf("%w: duplicate print device capabilities CapabilitiesChangeID", ErrInvalid)
				}
				changeID, err := parsePrintCapabilitiesChangeID(child)
				if err != nil {
					return nil, err
				}
				seenChangeID = true
				value.CapabilitiesChangeID = changeID
				continue
			}
		}
		if mode == printDocumentDeviceCapabilities && child.Name == (xml.Name{Space: printFrameworkNS, Local: "ParameterDef"}) {
			name, err := printSettingsName(child, true)
			if err != nil {
				return nil, err
			}
			key := printCanonicalKey(name)
			if seen[key] {
				return nil, fmt.Errorf("%w: duplicate print setting {%s}%s", ErrInvalid, name.Space, name.Local)
			}
			seen[key] = true
			setting, err := parsePrintSetting(child, 1, [len(printSettingNames)]uint8{}, options.context, true)
			if err != nil {
				return nil, err
			}
			if _, err := printParameterDefinition(setting, options); err != nil {
				return nil, fmt.Errorf("print parameter {%s}%s: %w", setting.Name.Space, setting.Name.Local, err)
			}
			value.Elements = append(value.Elements, setting)
			continue
		}
		kind, psf2, err := printSettingKindForVersion(child, parsedVersion)
		if err != nil {
			return nil, err
		}
		parameterKind := PrintSettingParameterInit
		if capabilities {
			parameterKind = PrintSettingParameterDef
		}
		if kind != PrintSettingFeature && kind != parameterKind && kind != PrintSettingProperty {
			return nil, fmt.Errorf("%w: print settings root child %s", ErrInvalid, child.Name.Local)
		}
		var name xml.Name
		if psf2 {
			name = child.Name
		} else {
			name, err = printSettingsName(child, true)
			if err != nil {
				return nil, err
			}
		}
		scope := printKeywordScope(name)
		if !capabilities && options.Scope != PrintScopeUnknown && scope != PrintScopeUnknown && scope < options.Scope {
			continue
		}
		key := printCanonicalKey(name)
		if seen[key] {
			return nil, fmt.Errorf("%w: duplicate print setting {%s}%s", ErrInvalid, name.Space, name.Local)
		}
		seen[key] = true
		setting, err := parsePrintSetting(child, parsedVersion, [len(printSettingNames)]uint8{}, options.context, capabilities)
		if err != nil {
			return nil, err
		}
		if setting.Kind == PrintSettingParameterDef {
			if _, err := printParameterDefinition(setting, options); err != nil {
				return nil, fmt.Errorf("print parameter {%s}%s: %w", setting.Name.Space, setting.Name.Local, err)
			}
		}
		value.Elements = append(value.Elements, setting)
	}
	if !capabilities {
		if err := printSettingsPrefixConflicts(value.Elements); err != nil {
			return nil, err
		}
	}
	if err := validatePrintCommon(value.Elements, PrintSettingUnknown, capabilities); err != nil {
		return nil, err
	}
	return value, nil
}

// parsePrintCapabilitiesChangeID 解析并校验Windows V4 PDC根级CapabilitiesChangeID元素
// 入参: node CapabilitiesChangeID XML元素
// 返回: string 非空变更标识文本, error 结构、属性或类型错误
func parsePrintCapabilitiesChangeID(node *xmlElement) (string, error) {
	if len(node.Children) != 0 {
		return "", fmt.Errorf("%w: print device capabilities CapabilitiesChangeID children", ErrInvalid)
	}
	err := printSettingsWalkAttributes(node, false, func(attribute xml.Attr) (bool, error) {
		if attribute.Name == (xml.Name{Space: xsiNamespace, Local: "type"}) {
			typeName, err := printSettingsQName(node, attribute.Value)
			if err != nil || typeName != (xml.Name{Space: printValueNS, Local: "string"}) {
				return true, fmt.Errorf("%w: print device capabilities CapabilitiesChangeID type", ErrInvalid)
			}
			return true, nil
		}
		return false, nil
	})
	if err != nil {
		return "", err
	}
	if strings.TrimSpace(node.Text) == "" {
		return "", fmt.Errorf("%w: empty print device capabilities CapabilitiesChangeID", ErrInvalid)
	}
	return node.Text, nil
}

// printPrefixFamily 提取可参与作用域前缀族比对的键与作用域，仅限声明类Framework元素
// 入参: value 设置元素
// 返回: printPrefixKey 关键字族键, PrintScope 作用域层级, bool 是否具备有效作用域前缀族
func printPrefixFamily(value PrintSetting) (printPrefixKey, PrintScope, bool) {
	switch value.Kind {
	case PrintSettingFeature, PrintSettingProperty, PrintSettingScoredProperty, PrintSettingParameterInit, PrintSettingParameterDef:
	default:
		return printPrefixKey{}, PrintScopeUnknown, false
	}
	scope := printKeywordScope(value.Name)
	if scope == PrintScopeUnknown {
		return printPrefixKey{}, PrintScopeUnknown, false
	}
	prefix := "Job"
	if scope == PrintScopeDocument {
		prefix = "Document"
	} else if scope == PrintScopePage {
		prefix = "Page"
	}
	suffix := strings.TrimPrefix(value.Name.Local, prefix)
	if suffix == "" {
		return printPrefixKey{}, PrintScopeUnknown, false
	}
	canonical := printCanonicalKey(value.Name)
	return printPrefixKey{kind: value.Kind, space: canonical.Space, local: suffix}, scope, true
}

// printSettingsPrefixConflicts 检查同一父级作用域内同类元素中仅作用域前缀不同的关键字冲突
// 入参: settings 当前父级作用域下的直接子元素列表
// 返回: error 作用域前缀冲突错误
func printSettingsPrefixConflicts(settings []PrintSetting) error {
	seen := make(map[printPrefixKey]xml.Name)
	for _, value := range settings {
		if key, _, ok := printPrefixFamily(value); ok {
			canonical := printCanonicalKey(value.Name)
			if previous, exists := seen[key]; exists && previous != canonical {
				return fmt.Errorf("%w: print settings scope prefix conflict {%s}%s and %s", ErrInvalid, value.Name.Space, previous.Local, value.Name.Local)
			}
			seen[key] = canonical
		}
		if err := printSettingsPrefixConflicts(value.Children); err != nil {
			return err
		}
	}
	return nil
}

// parsePrintSetting 校验单个Framework元素及其子结构，按根版本严格区分PSF1与PSF2节点语法，能力文档同类型元素及票据Feature不得嵌套超过十层
// 入参: node XML元素, version 框架版本号, nesting 各类型已包含的层数, ctx 取消Context, capabilities 是否为设备能力文档
// 返回: PrintSetting 独立设置元素, error 结构、值或取消错误
func parsePrintSetting(node *xmlElement, version uint32, nesting [len(printSettingNames)]uint8, ctx context.Context, capabilities bool) (PrintSetting, error) {
	kind, psf2, err := printSettingKindForVersion(node, version)
	if err != nil {
		return PrintSetting{}, err
	}
	value := PrintSetting{Kind: kind}
	if err := checkContext(ctx); err != nil {
		return value, err
	}
	if value.Kind == PrintSettingUnknown {
		return value, fmt.Errorf("%w: print settings element {%s}%s", ErrInvalid, node.Name.Space, node.Name.Local)
	}
	nesting[value.Kind]++
	if (capabilities || value.Kind == PrintSettingFeature) && nesting[value.Kind] > 10 {
		return value, fmt.Errorf("%w: print settings element nesting", ErrInvalid)
	}
	if value.Kind == PrintSettingValue {
		value.Value, err = parsePrintValue(node)
		return value, err
	}
	inlineCapable := psf2 && (value.Kind == PrintSettingProperty || value.Kind == PrintSettingScoredProperty || value.Kind == PrintSettingParameterInit)
	xsiTypeText, hasXSIType := node.attributeNS(xsiNamespace, "type")
	inlineRef := false
	if psf2 && value.Kind == PrintSettingScoredProperty && hasXSIType {
		typeName, err := printSettingsQName(node, xsiTypeText)
		if err != nil {
			return value, err
		}
		if printFrameworkSpace(typeName.Space) && typeName.Local == "ParameterRef" {
			inlineRef = true
		}
	}
	inlineValue := inlineCapable && !inlineRef && (len(node.Children) == 0 || hasXSIType || !xmlWhitespace(node.Text))
	if !inlineValue && !inlineRef && !xmlWhitespace(node.Text) {
		return value, fmt.Errorf("%w: text in print settings %s", ErrInvalid, node.Name.Local)
	}
	var selectionProp *PrintSetting
	if psf2 {
		if err := printSettingsPSF2Attributes(node, value.Kind, capabilities, inlineCapable, &value.Constraint, &value.HasDefault, &value.Default, &selectionProp); err != nil {
			return value, err
		}
		value.Name = node.Name
	} else {
		allowedAttributes := []string{"name"}
		if capabilities && value.Kind == PrintSettingOption {
			allowedAttributes = append(allowedAttributes, "constrained")
			if text, present := node.attribute("constrained"); present {
				value.Constraint, err = printConstraint(node, text)
				if err != nil {
					return value, err
				}
			}
		}
		if err := printSettingsAttributes(node, allowedAttributes...); err != nil {
			return value, err
		}
		value.Name, err = printSettingsName(node, value.Kind != PrintSettingOption)
		if err != nil {
			return value, err
		}
	}
	seen := make(map[xml.Name]bool)
	values, choices := 0, 0
	if selectionProp != nil {
		seen[printCanonicalKey(selectionProp.Name)] = true
		value.Children = append(value.Children, *selectionProp)
	}
	if inlineRef {
		refName, err := printSettingsQName(node, node.Text)
		if err != nil || refName.Space == "" {
			return value, fmt.Errorf("%w: print settings inline ParameterRef %q", ErrInvalid, node.Text)
		}
		values++
		value.Children = append(value.Children, PrintSetting{Kind: PrintSettingParameterRef, Name: refName})
	} else if inlineValue {
		parsedVal, err := parsePrintValueContent(node, capabilities && psf2)
		if err != nil {
			return value, err
		}
		values++
		value.Children = append(value.Children, PrintSetting{Kind: PrintSettingValue, Value: parsedVal})
	}
	for _, child := range node.Children {
		childKind, _, err := printSettingKindForVersion(child, version)
		if err != nil {
			return value, err
		}
		allowed := false
		switch value.Kind {
		case PrintSettingFeature:
			allowed = childKind == PrintSettingProperty || childKind == PrintSettingFeature || childKind == PrintSettingOption
		case PrintSettingOption:
			allowed = childKind == PrintSettingProperty || childKind == PrintSettingScoredProperty
		case PrintSettingProperty:
			allowed = childKind == PrintSettingValue || childKind == PrintSettingProperty
		case PrintSettingScoredProperty:
			allowed = childKind == PrintSettingValue || childKind == PrintSettingParameterRef || childKind == PrintSettingProperty || childKind == PrintSettingScoredProperty
		case PrintSettingParameterInit:
			allowed = childKind == PrintSettingValue
		case PrintSettingParameterDef:
			allowed = capabilities && childKind == PrintSettingProperty
		}
		if !allowed {
			return value, fmt.Errorf("%w: %s child in print settings %s", ErrInvalid, child.Name.Local, node.Name.Local)
		}
		parsed, err := parsePrintSetting(child, version, nesting, ctx, capabilities)
		if err != nil {
			return value, err
		}
		if childKind != PrintSettingOption && parsed.Name != (xml.Name{}) {
			key := printCanonicalKey(parsed.Name)
			if seen[key] {
				return value, fmt.Errorf("%w: duplicate print setting child {%s}%s", ErrInvalid, parsed.Name.Space, parsed.Name.Local)
			}
			seen[key] = true
		}
		if childKind == PrintSettingValue || childKind == PrintSettingParameterRef {
			values++
		}
		if childKind == PrintSettingFeature || childKind == PrintSettingOption {
			choices++
		}
		value.Children = append(value.Children, parsed)
	}
	valid := true
	switch value.Kind {
	case PrintSettingFeature:
		valid = choices > 0
	case PrintSettingProperty:
		valid = len(value.Children) > 0 && values <= 1
	case PrintSettingScoredProperty, PrintSettingParameterInit:
		valid = values == 1
	case PrintSettingParameterRef:
		valid = len(value.Children) == 0
	case PrintSettingParameterDef:
		valid = capabilities
	}
	if !valid {
		return value, fmt.Errorf("%w: print settings %s child count", ErrInvalid, node.Name.Local)
	}
	if value.Kind == PrintSettingParameterDef {
		if err := printParameterDefaultQName(node, &value, psf2); err != nil {
			return value, err
		}
	}
	return value, nil
}

// printSettingKind 根据展开名称识别允许的Framework v1显式元素
// 入参: name 元素展开名称
// 返回: PrintSettingKind 元素类型，非Framework v1或未知元素返回Unknown
func printSettingKind(name xml.Name) PrintSettingKind {
	if name.Space == printFrameworkNS {
		for kind, local := range printSettingNames {
			if kind != 0 && name.Local == local {
				return PrintSettingKind(kind)
			}
		}
	}
	return PrintSettingUnknown
}

// printSettingKindForVersion 按框架版本严格识别v1显式包装元素或v2携带psf2:psftype属性的直接关键字元素
// 入参: node XML元素, version 框架版本号
// 返回: PrintSettingKind 元素类型, bool 是否为psf2:psftype直接元素, error 非法psftype或伪造包装元素错误
func printSettingKindForVersion(node *xmlElement, version uint32) (PrintSettingKind, bool, error) {
	if version != 2 {
		if kind := printSettingKind(node.Name); kind != PrintSettingUnknown {
			return kind, false, nil
		}
		return PrintSettingUnknown, false, nil
	}
	text, present := node.attributeNS(printFramework2NS, "psftype")
	if !present {
		return PrintSettingUnknown, false, nil
	}
	if node.Name.Space == "" {
		return PrintSettingUnknown, false, fmt.Errorf("%w: print settings v2 element without namespace", ErrInvalid)
	}
	if printFrameworkSpace(node.Name.Space) && (printSettingKind(xml.Name{Space: printFrameworkNS, Local: node.Name.Local}) != PrintSettingUnknown || node.Name.Local == "PrintTicket" || node.Name.Local == "PrintCapabilities" || node.Name.Local == "PrintDeviceCapabilities") {
		return PrintSettingUnknown, false, fmt.Errorf("%w: print settings v2 wrapper element {%s}%s", ErrInvalid, node.Name.Space, node.Name.Local)
	}
	text = strings.Trim(text, " \t\r\n")
	for kind, local := range printSettingNames {
		if kind != 0 && PrintSettingKind(kind) != PrintSettingValue && text == local {
			return PrintSettingKind(kind), true, nil
		}
	}
	return PrintSettingUnknown, false, fmt.Errorf("%w: print settings psf2:psftype %q", ErrInvalid, text)
}

// printSettingsXMLAttribute 校验标准XML 1.0及根元素XSD全局属性
// 入参: attribute XML属性, isRoot 是否位于文档根元素
// 返回: bool 是否已由标准全局属性规则处理, error 属性取值错误
func printSettingsXMLAttribute(attribute xml.Attr, isRoot bool) (bool, error) {
	if attribute.Name.Space == xmlNamespace {
		switch attribute.Name.Local {
		case "lang":
			return true, nil
		case "space":
			if attribute.Value != "default" && attribute.Value != "preserve" {
				return true, fmt.Errorf("%w: print settings xml:space value", ErrInvalid)
			}
			return true, nil
		}
	}
	if isRoot && attribute.Name.Space == xsiNamespace && (attribute.Name.Local == "schemaLocation" || attribute.Name.Local == "noNamespaceSchemaLocation") {
		return true, nil
	}
	return false, nil
}

// printSettingsWalkAttributes 统一遍历元素属性，跳过命名空间声明并校验XML全局属性，将剩余属性交给专用回调处理
// 入参: node XML元素, isRoot 是否位于文档根元素, handle 专用属性处理回调
// 返回: error 非法属性或取值错误
func printSettingsWalkAttributes(node *xmlElement, isRoot bool, handle func(xml.Attr) (bool, error)) error {
	for _, attribute := range node.Attr {
		if attribute.Name.Space == xmlnsNamespace || attribute.Name == (xml.Name{Local: "xmlns"}) {
			continue
		}
		if handled, err := printSettingsXMLAttribute(attribute, isRoot); handled {
			if err != nil {
				return err
			}
			continue
		}
		handled, err := handle(attribute)
		if err != nil {
			return err
		}
		if !handled {
			return fmt.Errorf("%w: print settings attribute {%s}%s", ErrInvalid, attribute.Name.Space, attribute.Name.Local)
		}
	}
	return nil
}

// printSettingsPSF2Attributes 校验Print Schema v2直接元素的框架属性并提取约束、默认标记与选择类型
// 入参: node XML元素, kind 已识别元素类型, capabilities 是否为能力文档, allowType 是否允许xsi:type, constraint 约束输出, hasDefault 默认声明标志输出, isDefault 默认选项值输出, selection 选择属性输出
// 返回: error 属性或取值错误
func printSettingsPSF2Attributes(node *xmlElement, kind PrintSettingKind, capabilities, allowType bool, constraint *PrintConstraint, hasDefault, isDefault *bool, selection **PrintSetting) error {
	return printSettingsWalkAttributes(node, false, func(attribute xml.Attr) (bool, error) {
		if attribute.Name == (xml.Name{Space: printFramework2NS, Local: "psftype"}) {
			return true, nil
		}
		if allowType && attribute.Name == (xml.Name{Space: xsiNamespace, Local: "type"}) {
			return true, nil
		}
		if capabilities && kind == PrintSettingOption && attribute.Name == (xml.Name{Space: printFramework2NS, Local: "default"}) {
			value := strings.Trim(attribute.Value, " \t\r\n")
			if value != "true" && value != "false" {
				return true, fmt.Errorf("%w: print settings psf2:default value", ErrInvalid)
			}
			*hasDefault = true
			*isDefault = value == "true"
			return true, nil
		}
		if capabilities && kind == PrintSettingOption && (attribute.Name == (xml.Name{Local: "constrained"}) || attribute.Name == (xml.Name{Space: printFramework2NS, Local: "constrained"})) {
			parsed, err := printConstraint(node, attribute.Value)
			if err != nil {
				return true, err
			}
			*constraint = parsed
			return true, nil
		}
		if capabilities && kind == PrintSettingFeature && attribute.Name == (xml.Name{Space: printFramework2NS, Local: "selectiontype"}) {
			qname, err := printSettingsQName(node, attribute.Value)
			if err != nil || !printPublicKeywordSpace(qname.Space) || (qname.Local != "PickOne" && qname.Local != "PickMany") {
				return true, fmt.Errorf("%w: print settings psf2:selectiontype value", ErrInvalid)
			}
			prop := PrintSetting{
				Kind: PrintSettingProperty,
				Name: xml.Name{Space: printFrameworkNS, Local: "SelectionType"},
				Children: []PrintSetting{{
					Kind:  PrintSettingValue,
					Value: &PrintValue{Type: xml.Name{Space: printValueNS, Local: "QName"}, Text: strings.Trim(attribute.Value, " \t\r\n"), QName: qname},
				}},
			}
			*selection = &prop
			return true, nil
		}
		return false, nil
	})
}

// printSettingsAttributes 检查允许的无命名空间属性、标准XML属性及Value的xsi:type，不接受私有XML属性
// 入参: node 元素, allowed 允许的无命名空间属性
// 返回: error 非法属性错误
func printSettingsAttributes(node *xmlElement, allowed ...string) error {
	return printSettingsElementAttributes(node, false, allowed...)
}

// printSettingsElementAttributes 校验元素属性，允许标准XML 1.0全局属性及根元素XSD架构位置属性
// 入参: node 元素, isRoot 是否为文档根元素, allowed 允许的无命名空间属性
// 返回: error 非法属性错误
func printSettingsElementAttributes(node *xmlElement, isRoot bool, allowed ...string) error {
	return printSettingsWalkAttributes(node, isRoot, func(attribute xml.Attr) (bool, error) {
		for _, name := range allowed {
			if name != "" && attribute.Name == (xml.Name{Local: name}) {
				return true, nil
			}
		}
		if !isRoot && node.Name.Local == "Value" && attribute.Name == (xml.Name{Space: xsiNamespace, Local: "type"}) {
			return true, nil
		}
		return false, nil
	})
}

// printSettingsName 读取关键字QName，Option允许完全省略名称但不允许显式空名称
// 入参: node 元素, required 是否要求名称
// 返回: xml.Name 展开关键字, error 缺失、空名称或QName错误
func printSettingsName(node *xmlElement, required bool) (xml.Name, error) {
	text, exists := node.attribute("name")
	if !exists && !required {
		return xml.Name{}, nil
	}
	if !exists {
		return xml.Name{}, fmt.Errorf("%w: missing print settings name", ErrInvalid)
	}
	name, err := printSettingsQName(node, text)
	if err != nil {
		return name, err
	}
	if name.Space == "" {
		return name, fmt.Errorf("%w: print settings keyword without namespace", ErrInvalid)
	}
	return name, nil
}

// printSettingsQName 按XML Schema空白规则解析QName，不接受通配符或未声明前缀
// 入参: node 命名空间作用域, text QName文本
// 返回: xml.Name 展开名称, error QName错误
func printSettingsQName(node *xmlElement, text string) (xml.Name, error) {
	text = strings.Trim(text, " \t\r\n")
	prefix, local, qualified := strings.Cut(text, ":")
	if !qualified {
		if !xmlNCName(text) {
			return xml.Name{}, fmt.Errorf("%w: print settings QName %q", ErrInvalid, text)
		}
		return xml.Name{Space: node.Namespaces[""], Local: text}, nil
	}
	if !xmlNCName(prefix) || !xmlNCName(local) || prefix == "xmlns" || node.Namespaces[prefix] == "" {
		return xml.Name{}, fmt.Errorf("%w: print settings QName %q", ErrInvalid, text)
	}
	return xml.Name{Space: node.Namespaces[prefix], Local: local}, nil
}

// printKeywordScope 读取关键字的作用域前缀，不按命名空间或厂商名称猜测设备语义
// 入参: name 展开关键字
// 返回: PrintScope 作用域，没有约定前缀时返回Unknown
func printKeywordScope(name xml.Name) PrintScope {
	switch {
	case strings.HasPrefix(name.Local, "Job"):
		return PrintScopeJob
	case strings.HasPrefix(name.Local, "Document"):
		return PrintScopeDocument
	case strings.HasPrefix(name.Local, "Page"):
		return PrintScopePage
	default:
		return PrintScopeUnknown
	}
}

// parsePrintValue 解析四种Framework基本值类型，省略xsi:type时采用string，空值保持未赋值
// 入参: node Value元素
// 返回: *PrintValue 独立值, error 结构、类型或字符数据错误
func parsePrintValue(node *xmlElement) (*PrintValue, error) {
	if len(node.Children) != 0 {
		return nil, fmt.Errorf("%w: print settings Value children", ErrInvalid)
	}
	if err := printSettingsAttributes(node, ""); err != nil {
		return nil, err
	}
	return parsePrintValueContent(node, false)
}

// parsePrintValueContent 解析元素文本与xsi:type为标准Framework标量值，PSF2内联值额外支持psf2:ImageableAreaType
// 入参: node 携带值文本与命名空间作用域的元素, allowPSF2 是否允许PSF2专属数据类型
// 返回: *PrintValue 独立值, error 类型或字符数据错误
func parsePrintValueContent(node *xmlElement, allowPSF2 bool) (*PrintValue, error) {
	value := &PrintValue{Type: xml.Name{Space: printValueNS, Local: "string"}, Text: node.Text}
	if text, exists := node.attributeNS(xsiNamespace, "type"); exists {
		var err error
		value.Type, err = printSettingsQName(node, text)
		if err != nil {
			return nil, err
		}
	}
	if allowPSF2 && value.Type == (xml.Name{Space: printFramework2NS, Local: "ImageableAreaType"}) {
		if !printImageableAreaValid(value.Text) {
			return nil, fmt.Errorf("%w: print settings ImageableAreaType value", ErrInvalid)
		}
		return value, nil
	}
	if value.Type.Space != printValueNS {
		return nil, fmt.Errorf("%w: print settings Value type", ErrInvalid)
	}
	text := strings.Trim(value.Text, " \t\r\n")
	valid := true
	switch value.Type.Local {
	case "string":
	case "integer":
		valid = text == "" || printInteger(text)
	case "decimal":
		valid = text == "" || printDecimal(text)
	case "QName":
		if text != "" {
			var err error
			value.QName, err = printSettingsQName(node, text)
			if err != nil {
				return nil, err
			}
		}
	default:
		valid = false
	}
	if !valid {
		return nil, fmt.Errorf("%w: print settings %s value", ErrInvalid, value.Type.Local)
	}
	return value, nil
}

// printImageableAreaValid 校验psf2:ImageableAreaType的四个逗号分隔非负int64微米整数词法与边界
// 入参: text 原始区域文本
// 返回: bool 是否为合法四元非负微米整数列表
func printImageableAreaValid(text string) bool {
	_, ok := printParseImageableArea(text)
	return ok
}

// printParseImageableArea 解析psf2:ImageableAreaType的四个非负微米整数值
// 入参: text 原始区域文本
// 返回: [4]int64 依次为原点X、原点Y、宽度与高度微米值, bool 是否解析成功
func printParseImageableArea(text string) ([4]int64, bool) {
	var result [4]int64
	rest := text
	for index := range 4 {
		part, tail, hasMore := strings.Cut(rest, ",")
		if (index < 3) != hasMore {
			return [4]int64{}, false
		}
		trimmed := strings.Trim(part, " \t\r\n")
		if trimmed == "" || strings.HasPrefix(trimmed, "-") || !printInteger(trimmed) {
			return [4]int64{}, false
		}
		parsed, err := strconv.ParseInt(trimmed, 10, 64)
		if err != nil || parsed < 0 {
			return [4]int64{}, false
		}
		result[index] = parsed
		rest = tail
	}
	return result, true
}

// printInteger 校验任意精度XML Schema整数的词法形式，不转为有限位数整数
// 入参: text 已去除首尾XML空白的文本
// 返回: bool 是否为合法整数
func printInteger(text string) bool {
	if text != "" && (text[0] == '+' || text[0] == '-') {
		text = text[1:]
	}
	if text == "" {
		return false
	}
	for i := range len(text) {
		if text[i] < '0' || text[i] > '9' {
			return false
		}
	}
	return true
}

// printDecimal 校验任意精度XML Schema十进制数，不接受指数、NaN或无穷大
// 入参: text 已去除首尾XML空白的文本
// 返回: bool 是否为合法十进制数
func printDecimal(text string) bool {
	if text != "" && (text[0] == '+' || text[0] == '-') {
		text = text[1:]
	}
	digits, points := 0, 0
	for i := range len(text) {
		if text[i] >= '0' && text[i] <= '9' {
			digits++
		} else if text[i] == '.' {
			points++
		} else {
			return false
		}
	}
	return digits > 0 && points <= 1
}

// mergePrintSettingsInternal 在纯内存中合并两份已校验打印票据模型并执行轻量复杂度与冲突校验，不修改入参亦不触发整树重校验或模拟编码
// 入参: base 已校验基础票据，nil视为版本1空票据, change 已校验增量票据，nil直接返回base, configuration 已校验配置
// 返回: *PrintSettings 合并后的打印设置模型, error 嵌套、预算、前缀冲突或取消错误
func mergePrintSettingsInternal(base, change *PrintSettings, configuration printSettingsConfig) (*PrintSettings, error) {
	if err := checkContext(configuration.context); err != nil {
		return nil, err
	}
	if base == nil {
		base = &PrintSettings{Version: 1}
	}
	if change == nil || len(change.Elements) == 0 && change.Version <= base.Version {
		return base, nil
	}
	merged, err := mergePrintSettingsValidated(base, change, configuration)
	if err != nil {
		return nil, err
	}
	if err := validatePrintSettingsMergedFast(merged, configuration); err != nil {
		return nil, err
	}
	return merged, nil
}

// validatePrintSettingsMergedFast 对由已校验票据合并生成的模型执行零拷贝节点数、深度、Feature嵌套、下界字节与作用域前缀冲突复验
// 入参: settings 合并后的票据模型, configuration 已校验配置
// 返回: error 结构深度、冲突、预算或取消错误
func validatePrintSettingsMergedFast(settings *PrintSettings, configuration printSettingsConfig) error {
	limit := min(configuration.Limits.MaxMetadataBytes, configuration.Limits.MaxPartBytes, configuration.Limits.MaxPackageBytes)
	nodes := 1
	bytesCount := int64(32)
	if bytesCount > limit || nodes > configuration.Limits.MaxXMLNodes || configuration.Limits.MaxXMLDepth < 1 {
		return fmt.Errorf("%w: print settings budget", ErrLimit)
	}
	var walk func(items []PrintSetting, depth int, featureDepth int) error
	walk = func(items []PrintSetting, depth int, featureDepth int) error {
		if depth > configuration.Limits.MaxXMLDepth {
			return fmt.Errorf("%w: print settings depth", ErrLimit)
		}
		for _, item := range items {
			if err := checkContext(configuration.context); err != nil {
				return err
			}
			nodes++
			if nodes > configuration.Limits.MaxXMLNodes {
				return fmt.Errorf("%w: print settings nodes", ErrLimit)
			}
			bytesCount += int64(len(item.Name.Local)) + 16
			if item.Value != nil {
				bytesCount += int64(len(item.Value.Text)) + int64(len(item.Value.QName.Local)) + 8
			}
			if bytesCount > limit {
				return fmt.Errorf("%w: print settings byte budget", ErrLimit)
			}
			nextFeat := featureDepth
			if item.Kind == PrintSettingFeature {
				nextFeat++
				if nextFeat > 10 {
					return fmt.Errorf("%w: print settings element nesting", ErrInvalid)
				}
			}
			if len(item.Children) > 0 {
				if err := walk(item.Children, depth+1, nextFeat); err != nil {
					return err
				}
			}
		}
		return nil
	}
	if err := walk(settings.Elements, 2, 0); err != nil {
		return err
	}
	return printSettingsPrefixConflicts(settings.Elements)
}

// mergePrintSettingsValidated 在纯内存中无副作用合并两份已校验且已按作用域过滤的打印票据模型
// 入参: base 已校验基础票据, change 已校验增量票据, configuration 已校验配置
// 返回: *PrintSettings 新建的合并打印设置模型, error 取消错误
func mergePrintSettingsValidated(base, change *PrintSettings, configuration printSettingsConfig) (*PrintSettings, error) {
	elements := make([]PrintSetting, len(base.Elements))
	copy(elements, base.Elements)
	removed := make([]bool, len(elements))
	indices := make(map[xml.Name]int, len(elements))
	families := make(map[printPrefixKey]int, len(elements))
	for index, value := range elements {
		indices[printCanonicalKey(value.Name)] = index
		if key, _, ok := printPrefixFamily(value); ok {
			families[key] = index
		}
	}
	for _, value := range change.Elements {
		if err := checkContext(configuration.context); err != nil {
			return nil, err
		}
		valueKey := printCanonicalKey(value.Name)
		familyKey, scope, hasFamily := printPrefixFamily(value)
		replacedIndex := -1
		if hasFamily {
			if existing, exists := families[familyKey]; exists && printCanonicalKey(elements[existing].Name) != valueKey {
				if scope < printKeywordScope(elements[existing].Name) {
					continue
				}
				delete(indices, printCanonicalKey(elements[existing].Name))
				delete(families, familyKey)
				removed[existing] = true
				replacedIndex = existing
			}
		}
		if index, exists := indices[valueKey]; exists {
			if elements[index].Kind == PrintSettingFeature && value.Kind == PrintSettingFeature {
				mergedFeature, err := mergePrintFeature(elements[index], value, configuration.context)
				if err != nil {
					return nil, err
				}
				elements[index] = mergedFeature
			} else {
				if oldKey, _, ok := printPrefixFamily(elements[index]); ok && families[oldKey] == index {
					delete(families, oldKey)
				}
				elements[index] = value
				if hasFamily {
					families[familyKey] = index
				}
			}
		} else if replacedIndex >= 0 {
			removed[replacedIndex] = false
			elements[replacedIndex] = value
			indices[valueKey] = replacedIndex
			families[familyKey] = replacedIndex
		} else {
			index := len(elements)
			elements = append(elements, value)
			removed = append(removed, false)
			indices[valueKey] = index
			if hasFamily {
				families[familyKey] = index
			}
		}
	}
	merged := make([]PrintSetting, 0, len(elements))
	for index, value := range elements {
		if !removed[index] {
			merged = append(merged, value)
		}
	}
	version := base.Version
	if version == 0 {
		version = 1
	}
	if change.Version > version {
		version = change.Version
	}
	result := &PrintSettings{Version: version, Elements: merged}
	if result.Version > 1 && printSettingsHasAnonymousOption(result.Elements) {
		result.Version = 1
		cloned := make([]PrintSetting, len(result.Elements))
		for index, element := range result.Elements {
			cloned[index] = printCloneSetting(element)
		}
		printStripOptionDefaults(cloned)
		result.Elements = cloned
	}
	return result, nil
}

// mergePrintFeature 递归合并同名Feature的直接子Feature、Option与Property，delta未提供直接Option时保留baseline的Option
// 入参: baseline 基础Feature, delta 优先Feature, ctx 取消Context
// 返回: PrintSetting 合并后的Feature, error 取消错误
func mergePrintFeature(baseline, delta PrintSetting, ctx context.Context) (PrintSetting, error) {
	if err := checkContext(ctx); err != nil {
		return PrintSetting{}, err
	}
	var baselineOption, deltaOption xml.Name
	baselineHasOption, deltaHasOption := false, false
	for _, child := range baseline.Children {
		if child.Kind == PrintSettingOption {
			baselineOption, baselineHasOption = child.Name, true
			break
		}
	}
	for _, child := range delta.Children {
		if child.Kind == PrintSettingOption {
			deltaOption, deltaHasOption = child.Name, true
			break
		}
	}
	watermark := printPublicKeywordSpace(baseline.Name.Space) && baseline.Name.Local == "PageWatermark"
	dropBaseSubfeatures := watermark && deltaHasOption && (!baselineHasOption || printCanonicalKey(deltaOption) != printCanonicalKey(baselineOption))
	dropDeltaLayering := watermark && !deltaHasOption && baselineHasOption && printPublicKeywordSpace(baselineOption.Space) && baselineOption.Local == "None"
	elements := make([]PrintSetting, 0, len(baseline.Children)+len(delta.Children))
	removed := make([]bool, 0, len(baseline.Children)+len(delta.Children))
	indices := make(map[xml.Name]int, len(baseline.Children))
	families := make(map[printPrefixKey]int, len(baseline.Children))
	for _, child := range baseline.Children {
		if child.Kind == PrintSettingOption && deltaHasOption {
			continue
		}
		if child.Kind == PrintSettingFeature && dropBaseSubfeatures {
			continue
		}
		index := len(elements)
		elements = append(elements, child)
		removed = append(removed, false)
		if child.Kind != PrintSettingOption && child.Name != (xml.Name{}) {
			indices[printCanonicalKey(child.Name)] = index
			if key, _, ok := printPrefixFamily(child); ok {
				families[key] = index
			}
		}
	}
	for _, child := range delta.Children {
		if err := checkContext(ctx); err != nil {
			return PrintSetting{}, err
		}
		if child.Kind == PrintSettingFeature && dropDeltaLayering && printPublicKeywordSpace(child.Name.Space) && child.Name.Local == "Layering" {
			continue
		}
		if child.Kind == PrintSettingOption {
			elements = append(elements, child)
			removed = append(removed, false)
			continue
		}
		childKey := printCanonicalKey(child.Name)
		familyKey, scope, hasFamily := printPrefixFamily(child)
		replacedIndex := -1
		if hasFamily {
			if existing, exists := families[familyKey]; exists && printCanonicalKey(elements[existing].Name) != childKey {
				if scope < printKeywordScope(elements[existing].Name) {
					continue
				}
				delete(indices, printCanonicalKey(elements[existing].Name))
				delete(families, familyKey)
				removed[existing] = true
				replacedIndex = existing
			}
		}
		if index, exists := indices[childKey]; exists {
			if elements[index].Kind == PrintSettingFeature && child.Kind == PrintSettingFeature {
				mergedChild, err := mergePrintFeature(elements[index], child, ctx)
				if err != nil {
					return PrintSetting{}, err
				}
				elements[index] = mergedChild
			} else {
				if oldKey, _, ok := printPrefixFamily(elements[index]); ok && families[oldKey] == index {
					delete(families, oldKey)
				}
				elements[index] = child
				if hasFamily {
					families[familyKey] = index
				}
			}
		} else if replacedIndex >= 0 {
			removed[replacedIndex] = false
			elements[replacedIndex] = child
			indices[childKey] = replacedIndex
			families[familyKey] = replacedIndex
		} else {
			index := len(elements)
			elements = append(elements, child)
			removed = append(removed, false)
			indices[childKey] = index
			if hasFamily {
				families[familyKey] = index
			}
		}
	}
	merged := make([]PrintSetting, 0, len(elements))
	for index, value := range elements {
		if !removed[index] {
			merged = append(merged, value)
		}
	}
	result := baseline
	if deltaHasOption {
		result.Name = delta.Name
	}
	result.Children = merged
	return result, nil
}

// writeEncodedPrintSettings 先在内存缓冲完成完整编码与预算检查，再原子写入调用方输出流
// 入参: output 调用方输出流, validated 已校验设置模型, options 已校验预算参数, mode 文档类别模式
// 返回: int64 实际写入字节数, error 预算、命名空间、取消或输出错误
func writeEncodedPrintSettings(output io.Writer, validated *PrintSettings, options printSettingsConfig, mode printDocumentMode) (int64, error) {
	var buffer bytes.Buffer
	if _, err := encodePrintSettingsDocument(&buffer, validated, options, mode); err != nil {
		return 0, err
	}
	counted := packageOutput{writer: output, context: options.context, limit: min(options.Limits.MaxMetadataBytes, options.Limits.MaxPartBytes, options.Limits.MaxPackageBytes)}
	_, err := counted.Write(buffer.Bytes())
	return counted.count, err
}

// encodePrintSettingsDocument 按两遍纯内存流式策略收集冻结根前缀表并直接写出或精确计费XML
// 入参: output 目标输出流，nil表示仅纯内存精确计费并校验输出预算与命名空间, settings 已校验打印设置模型, options 已校验预算参数, mode 文档类别模式
// 返回: int64 精确写出或计费字节数, error 版本、命名空间、预算、取消或写入错误
func encodePrintSettingsDocument(output io.Writer, settings *PrintSettings, options printSettingsConfig, mode printDocumentMode) (int64, error) {
	if err := checkContext(options.context); err != nil {
		return 0, err
	}
	capabilities := mode != printDocumentTicket
	version := settings.Version
	if mode == printDocumentDeviceCapabilities {
		if version == 0 {
			version = 2
		}
		if version != 2 {
			return 0, fmt.Errorf("%w: print device capabilities requires framework version 2", ErrUnsupported)
		}
	} else {
		if version == 0 {
			version = 1
		}
		if version != 1 && version != 2 {
			return 0, fmt.Errorf("%w: print settings framework version", ErrUnsupported)
		}
	}
	framework, rootPrefix := printFrameworkNS, "psf"
	if version == 2 {
		framework, rootPrefix = printFramework2NS, "psf2"
	}
	rootName := "PrintTicket"
	if mode == printDocumentCapabilities {
		rootName = "PrintCapabilities"
	} else if mode == printDocumentDeviceCapabilities {
		rootName = "PrintDeviceCapabilities"
	}
	enc := printSettingsEncoder{
		options:      options,
		framework:    framework,
		limit:        min(options.Limits.MaxMetadataBytes, options.Limits.MaxPartBytes, options.Limits.MaxPackageBytes),
		prefixes:     map[string]string{framework: rootPrefix},
		scope:        map[string]string{rootPrefix: framework},
		out:          output,
		capabilities: capabilities,
	}
	if sw, ok := output.(io.StringWriter); ok {
		enc.strOut = sw
	}
	if mode == printDocumentDeviceCapabilities && settings.CapabilitiesChangeID != "" {
		if err := enc.bindRoot(xml.Name{Space: printValueNS, Local: "string"}); err != nil {
			return 0, err
		}
		if err := enc.bindRoot(xml.Name{Space: xsiNamespace, Local: "type"}); err != nil {
			return 0, err
		}
	}
	for _, setting := range settings.Elements {
		if err := checkContext(options.context); err != nil {
			return 0, err
		}
		scope := printKeywordScope(setting.Name)
		if !capabilities && options.Scope != PrintScopeUnknown && scope != PrintScopeUnknown && scope < options.Scope {
			continue
		}
		var err error
		if version == 2 && !(mode == printDocumentDeviceCapabilities && setting.Kind == PrintSettingParameterDef) {
			err = enc.collectV2(setting)
		} else {
			err = enc.collectV1(setting)
		}
		if err != nil {
			return 0, err
		}
	}
	sortedPrefixes := make([]string, 0, len(enc.scope))
	for prefix := range enc.scope {
		sortedPrefixes = append(sortedPrefixes, prefix)
	}
	slices.Sort(sortedPrefixes)
	for _, prefix := range sortedPrefixes {
		if err := xmlNamespaceOutput(prefix, enc.scope[prefix]); err != nil {
			return 0, err
		}
	}
	rootTag := enc.resolveQName(enc.scope, xml.Name{Space: framework, Local: rootName})
	if err := enc.writeRaw("<" + rootTag); err != nil {
		return enc.bytes, err
	}
	for _, prefix := range sortedPrefixes {
		attrName := "xmlns"
		if prefix != "" {
			attrName += ":" + prefix
		}
		if err := enc.writeAttr(attrName, enc.scope[prefix]); err != nil {
			return enc.bytes, err
		}
	}
	if err := enc.writeAttr("version", strconv.FormatUint(uint64(version), 10)); err != nil {
		return enc.bytes, err
	}
	if err := enc.writeRaw(">"); err != nil {
		return enc.bytes, err
	}
	if mode == printDocumentDeviceCapabilities && settings.CapabilitiesChangeID != "" {
		tag := enc.resolveQName(enc.scope, xml.Name{Space: printFramework2NS, Local: "CapabilitiesChangeID"})
		typeAttr := enc.resolveQName(enc.scope, xml.Name{Space: xsiNamespace, Local: "type"})
		typeVal := enc.resolveQName(enc.scope, xml.Name{Space: printValueNS, Local: "string"})
		if err := enc.writeRaw("<" + tag); err != nil {
			return enc.bytes, err
		}
		if err := enc.writeAttr(typeAttr, typeVal); err != nil {
			return enc.bytes, err
		}
		if err := enc.writeRaw(">"); err != nil {
			return enc.bytes, err
		}
		if err := enc.writeEscaped(settings.CapabilitiesChangeID, false); err != nil {
			return enc.bytes, err
		}
		if err := enc.writeRaw("</" + tag + ">"); err != nil {
			return enc.bytes, err
		}
	}
	for _, setting := range settings.Elements {
		if err := checkContext(options.context); err != nil {
			return enc.bytes, err
		}
		scope := printKeywordScope(setting.Name)
		if !capabilities && options.Scope != PrintScopeUnknown && scope != PrintScopeUnknown && scope < options.Scope {
			continue
		}
		var err error
		if version == 2 && !(mode == printDocumentDeviceCapabilities && setting.Kind == PrintSettingParameterDef) {
			err = enc.writeV2(setting)
		} else {
			err = enc.writeV1(setting)
		}
		if err != nil {
			return enc.bytes, err
		}
	}
	if err := enc.writeRaw("</" + rootTag + ">"); err != nil {
		return enc.bytes, err
	}
	return enc.bytes, nil
}

// printSettingsPrefix 从当前作用域选取实际绑定的非默认前缀，不依赖固定拼写
// 入参: scope 命名空间作用域, uri 命名空间
// 返回: string 确定性前缀，没有绑定时为空
func printSettingsPrefix(scope map[string]string, uri string) string {
	preferred := printKnownNamespacePrefix(uri)
	if preferred != "" && scope[preferred] == uri {
		return preferred
	}
	result := ""
	for prefix, namespace := range scope {
		if prefix != "" && namespace == uri && (result == "" || prefix < result) {
			result = prefix
		}
	}
	return result
}

// printConstraint 解析约束枚举属性及其关键字QName并要求属于Print Schema公共关键字命名空间
// 入参: node Option命名空间作用域, text 约束属性文本
// 返回: PrintConstraint 约束类别, error 非法值错误
func printConstraint(node *xmlElement, text string) (PrintConstraint, error) {
	name, err := printSettingsQName(node, text)
	if err != nil || !printPublicKeywordSpace(name.Space) {
		return PrintConstraintUnknown, fmt.Errorf("%w: print Option constraint QName", ErrInvalid)
	}
	for value, local := range printConstraintNames {
		if value != 0 && local == name.Local {
			return PrintConstraint(value), nil
		}
	}
	return PrintConstraintUnknown, fmt.Errorf("%w: print Option constraint", ErrInvalid)
}

// printParameterDefaultQName 解析QName参数的字符串默认值，保留其声明位置的名称绑定
// 入参: node ParameterDef原节点, value 已解析参数定义, psf2 是否为Print Schema v2直接元素
// 返回: error 默认值QName错误
func printParameterDefaultQName(node *xmlElement, value *PrintSetting, psf2 bool) error {
	kind := xml.Name{}
	defaultIndex := -1
	for index, child := range value.Children {
		if !printFrameworkSpace(child.Name.Space) || len(child.Children) != 1 || child.Children[0].Value == nil {
			continue
		}
		if child.Name.Local == "DataType" {
			kind = child.Children[0].Value.QName
		} else if child.Name.Local == "DefaultValue" {
			defaultIndex = index
		}
	}
	if kind != (xml.Name{Space: printValueNS, Local: "QName"}) || defaultIndex < 0 {
		return nil
	}
	item := value.Children[defaultIndex].Children[0].Value
	if item.Type != (xml.Name{Space: printValueNS, Local: "string"}) {
		return fmt.Errorf("%w: QName parameter default value type", ErrInvalid)
	}
	scopeNode := node.Children[defaultIndex]
	if !psf2 && len(scopeNode.Children) > 0 {
		scopeNode = scopeNode.Children[0]
	}
	name, err := printSettingsQName(scopeNode, item.Text)
	if err != nil {
		return err
	}
	item.QName = name
	return nil
}

// printParameterDefinition 读取四种参数域所必需的Framework属性并校验范围及默认值
// 入参: parameter 参数定义, options 已校验参数
// 返回: *printParameterDomain 基础参数域, error 定义、资源或取消错误
func printParameterDefinition(parameter PrintSetting, options printSettingsConfig) (*printParameterDomain, error) {
	properties := make(map[string]*PrintValue)
	for _, property := range parameter.Children {
		if !printFrameworkSpace(property.Name.Space) {
			continue
		}
		if len(property.Children) != 1 || property.Children[0].Kind != PrintSettingValue || property.Children[0].Value == nil {
			return nil, fmt.Errorf("%w: print parameter property structure", ErrInvalid)
		}
		properties[property.Name.Local] = property.Children[0].Value
	}
	for _, name := range []string{"DataType", "Mandatory", "UnitType", "DefaultValue"} {
		if properties[name] == nil {
			return nil, fmt.Errorf("%w: missing print parameter property %s", ErrInvalid, name)
		}
	}
	dataType, mandatory, unit, defaultValue := properties["DataType"], properties["Mandatory"], properties["UnitType"], properties["DefaultValue"]
	if dataType.Type != (xml.Name{Space: printValueNS, Local: "QName"}) || dataType.QName.Space != printValueNS || mandatory.Type != (xml.Name{Space: printValueNS, Local: "QName"}) || !printPublicKeywordSpace(mandatory.QName.Space) || unit.Type != (xml.Name{Space: printValueNS, Local: "string"}) {
		return nil, fmt.Errorf("%w: print parameter required property", ErrInvalid)
	}
	domain := &printParameterDomain{kind: dataType.QName, mandatory: mandatory.QName.Local, unit: unit.Text, defaultValue: *defaultValue}
	if domain.mandatory != "Optional" && domain.mandatory != "Conditional" && domain.mandatory != "Unconditional" {
		return nil, fmt.Errorf("%w: print parameter Mandatory", ErrInvalid)
	}
	if strings.TrimSpace(domain.unit) == "" {
		return nil, fmt.Errorf("%w: empty print parameter unit", ErrInvalid)
	}
	var minimum, maximum *PrintValue
	switch domain.kind.Local {
	case "string", "QName":
		minimum, maximum = properties["MinLength"], properties["MaxLength"]
		if minimum == nil || maximum == nil || minimum.Type != (xml.Name{Space: printValueNS, Local: "integer"}) || maximum.Type != minimum.Type {
			return nil, fmt.Errorf("%w: print parameter length type", ErrInvalid)
		}
		if domain.kind.Local == "QName" {
			if defaultValue.Type != (xml.Name{Space: printValueNS, Local: "string"}) || defaultValue.QName.Local == "" {
				return nil, fmt.Errorf("%w: print QName parameter default", ErrInvalid)
			}
			domain.defaultValue.Type = domain.kind
		} else if defaultValue.Type != domain.kind {
			return nil, fmt.Errorf("%w: print string parameter default type", ErrInvalid)
		}
	case "integer", "decimal":
		minimum, maximum = properties["MinValue"], properties["MaxValue"]
		multiple := properties["Multiple"]
		if minimum == nil || maximum == nil || multiple == nil || minimum.Type != domain.kind || maximum.Type != domain.kind || multiple.Type != domain.kind || defaultValue.Type != domain.kind {
			return nil, fmt.Errorf("%w: print numeric parameter property type", ErrInvalid)
		}
		step, err := printParameterNumber(multiple.Text, options)
		if err != nil {
			return nil, err
		}
		if step.Sign() <= 0 {
			return nil, fmt.Errorf("%w: print parameter multiple must be positive", ErrInvalid)
		}
		domain.multiple = step
	default:
		return nil, fmt.Errorf("%w: print parameter data type", ErrInvalid)
	}
	var err error
	domain.minimum, err = printParameterNumber(minimum.Text, options)
	if err != nil {
		return nil, err
	}
	domain.maximum, err = printParameterNumber(maximum.Text, options)
	if err != nil {
		return nil, err
	}
	if domain.minimum.Cmp(domain.maximum) > 0 || (domain.kind.Local == "string" && domain.minimum.Sign() < 0) || (domain.kind.Local == "QName" && domain.minimum.Sign() <= 0) {
		return nil, fmt.Errorf("%w: print parameter range", ErrInvalid)
	}
	if printPublicKeywordSpace(parameter.Name.Space) && (domain.kind.Local == "string" && domain.unit != "base64" || domain.kind.Local == "QName") && domain.maximum.Cmp(big.NewRat(65535, 1)) > 0 {
		return nil, fmt.Errorf("%w: public print parameter string length", ErrInvalid)
	}
	if _, err := domain.value(&domain.defaultValue, options); err != nil {
		return nil, err
	}
	return domain, nil
}

// printParameterNumber 在算术精度预算内解析有限十进制数，不使用浮点近似
// 入参: text 数字文本, options 已校验参数
// 返回: *big.Rat 精确数值, error 词法、资源或取消错误
func printParameterNumber(text string, options printSettingsConfig) (*big.Rat, error) {
	if err := checkContext(options.context); err != nil {
		return nil, err
	}
	text = strings.Trim(text, " \t\r\n")
	remaining := options.MaxNumericDigits
	for _, character := range text {
		if character >= '0' && character <= '9' {
			remaining--
			if remaining < 0 {
				return nil, fmt.Errorf("%w: print parameter numeric precision", ErrLimit)
			}
		}
	}
	if !printDecimal(text) {
		return nil, fmt.Errorf("%w: print parameter number", ErrInvalid)
	}
	value, valid := new(big.Rat).SetString(text)
	if !valid {
		return nil, fmt.Errorf("%w: print parameter number", ErrInvalid)
	}
	return value, checkContext(options.context)
}

// resolvePrintParameterModel 在已复制并校验的模型中解析参数，允许选择校验复用已有定义索引
// 入参: model 独立票据模型, domains 已校验参数域, configuration 已校验参数
// 返回: error 初始化、基础域、资源或取消错误
func resolvePrintParameterModel(model *PrintSettings, domains map[xml.Name]*printParameterDomain, configuration printSettingsConfig) error {
	values := make(map[xml.Name]*PrintValue)
	for index := range model.Elements {
		parameter := &model.Elements[index]
		if parameter.Kind != PrintSettingParameterInit {
			continue
		}
		key := printCanonicalKey(parameter.Name)
		if domain := domains[key]; domain != nil {
			value, err := domain.value(parameter.Children[0].Value, configuration)
			if err != nil {
				return err
			}
			parameter.Children[0].Value = value
			values[key] = value
		}
	}
	mutexSatisfied := make(map[xml.Name]bool)
	if len(domains) >= 2 && len(values) > 0 {
		domainKeys := make([]xml.Name, 0, len(domains))
		domainSettings := make(map[xml.Name]PrintSetting, len(domains))
		for name := range domains {
			domainKeys = append(domainKeys, name)
			domainSettings[name] = PrintSetting{Kind: PrintSettingParameterDef, Name: name}
		}
		for _, group := range printBuildMutexKeyGroups(domainKeys, domainSettings, printMutexParameterGroups) {
			hasValue := false
			for _, member := range group {
				if values[member] != nil {
					hasValue = true
					break
				}
			}
			if hasValue {
				for _, member := range group {
					mutexSatisfied[member] = true
				}
			}
		}
	}
	for name, domain := range domains {
		scope := printKeywordScope(name)
		if configuration.Scope != PrintScopeUnknown && scope != PrintScopeUnknown && scope < configuration.Scope {
			continue
		}
		if domain.mandatory == "Unconditional" && values[name] == nil && !mutexSatisfied[name] {
			return fmt.Errorf("%w: unconditional print parameter not initialized", ErrInvalid)
		}
	}
	return resolvePrintParameterRefs(model.Elements, domains, values, configuration)
}

// resolvePrintParameterRefs 在已复制结构中解析参数参照，每次使用的值拥有独立指针
// 入参: settings 当前内容, domains 参数定义索引, values 显式初始值索引, options 已校验参数
// 返回: error 缺失参数、必须显式初始化、基础域或取消错误
func resolvePrintParameterRefs(settings []PrintSetting, domains map[xml.Name]*printParameterDomain, values map[xml.Name]*PrintValue, options printSettingsConfig) error {
	for index := range settings {
		if err := checkContext(options.context); err != nil {
			return err
		}
		setting := &settings[index]
		if setting.Kind != PrintSettingParameterRef {
			if err := resolvePrintParameterRefs(setting.Children, domains, values, options); err != nil {
				return err
			}
			continue
		}
		key := printCanonicalKey(setting.Name)
		domain := domains[key]
		if domain == nil {
			return fmt.Errorf("%w: referenced print parameter definition not available", ErrUnsupported)
		}
		value := values[key]
		if value == nil {
			if domain.mandatory != "Optional" {
				return fmt.Errorf("%w: referenced print parameter requires initialization", ErrInvalid)
			}
			var err error
			value, err = domain.value(&domain.defaultValue, options)
			if err != nil {
				return err
			}
			values[key] = value
		}
		copy := *value
		*setting = PrintSetting{Kind: PrintSettingValue, Value: &copy}
	}
	return nil
}

// printScoredCount 统计当前层级的ScoredProperty，不让说明性Property影响匹配
// 入参: settings 当前内容
// 返回: int 声明数量
func printScoredCount(settings []PrintSetting) int {
	count := 0
	for _, setting := range settings {
		if setting.Kind == PrintSettingScoredProperty {
			count++
		}
	}
	return count
}

// printMatchScoredExact 校验并匹配两组ScoredProperty及嵌套子项，供能力校验器与票据规范化器共享统一语义
// 入参: requested 请求子元素, supported 能力子元素, subset 是否允许请求省略候选已知描述, domains 能力参数域索引, paramValues 可选票据参数初值映射, options 预算与取消配置, step 步进预算检查回调, strictMissingDomain 缺失ParameterDef时是否返回ErrUnsupported
// 返回: bool 是否精确匹配, error 预算、缺失参数域或取消错误
func printMatchScoredExact(requested, supported []PrintSetting, subset bool, domains map[xml.Name]*printParameterDomain, paramValues map[xml.Name]*PrintValue, options printSettingsConfig, step func() error, strictMissingDomain bool) (bool, error) {
	if !subset && printScoredCount(requested) != printScoredCount(supported) {
		return false, nil
	}
	index := make(map[xml.Name]PrintSetting)
	for _, setting := range supported {
		if setting.Kind == PrintSettingScoredProperty {
			index[printCanonicalKey(setting.Name)] = setting
		}
	}
	for _, setting := range requested {
		if setting.Kind != PrintSettingScoredProperty {
			continue
		}
		if err := step(); err != nil {
			return false, err
		}
		capability, exists := index[printCanonicalKey(setting.Name)]
		if !exists {
			return false, nil
		}
		requestValue, requestRef := printScoredValue(setting.Children)
		capValue, capRef := printScoredValue(capability.Children)
		if capRef != (xml.Name{}) {
			if requestRef != (xml.Name{}) {
				if printCanonicalKey(requestRef) != printCanonicalKey(capRef) {
					return false, nil
				}
			} else {
				domain := domains[printCanonicalKey(capRef)]
				if domain == nil {
					if strictMissingDomain {
						return false, fmt.Errorf("%w: print Option parameter definition not available", ErrUnsupported)
					}
					return false, nil
				}
				if _, err := domain.value(requestValue, options); err != nil {
					if errors.Is(err, ErrInvalid) {
						return false, nil
					}
					return false, err
				}
			}
		} else {
			if requestRef != (xml.Name{}) {
				refKey := printCanonicalKey(requestRef)
				if paramValues != nil {
					requestValue = paramValues[refKey]
				}
				if requestValue == nil {
					if domain := domains[refKey]; domain != nil {
						requestValue = &domain.defaultValue
					}
				}
			}
			if err := step(); err != nil {
				return false, err
			}
			same, err := printValuesEqual(requestValue, capValue, options)
			if err != nil || !same {
				return same, err
			}
		}
		if same, err := printMatchScoredExact(setting.Children, capability.Children, subset, domains, paramValues, options, step, strictMissingDomain); err != nil || !same {
			return same, err
		}
	}
	return true, nil
}

// printScoredValue 获取ScoredProperty的唯一值或参数参照
// 入参: settings 已校验子内容
// 返回: *PrintValue 直接值或nil, xml.Name 参数参照或空名称
func printScoredValue(settings []PrintSetting) (*PrintValue, xml.Name) {
	for _, setting := range settings {
		if setting.Kind == PrintSettingValue {
			return setting.Value, xml.Name{}
		}
		if setting.Kind == PrintSettingParameterRef {
			return nil, setting.Name
		}
	}
	return nil, xml.Name{}
}

// printValuesEqual 按基本类型精确比较两个PrintValue是否等价，数值使用精确有理数比较，QName按真实关键字命名空间与统一框架命名空间比较
// 入参: requested 请求值, supported 能力值, options 解析与数值预算选项
// 返回: bool 是否等值, error 预算或取消错误
func printValuesEqual(requested, supported *PrintValue, options printSettingsConfig) (bool, error) {
	if requested == nil || supported == nil || requested.Type != supported.Type {
		return false, nil
	}
	switch requested.Type.Local {
	case "QName":
		return printCanonicalKey(requested.QName) == printCanonicalKey(supported.QName), nil
	case "integer", "decimal":
		left, right := strings.Trim(requested.Text, " \t\r\n"), strings.Trim(supported.Text, " \t\r\n")
		if left == "" || right == "" {
			return left == right, nil
		}
		a, err := printParameterNumber(left, options)
		if err != nil {
			return false, err
		}
		b, err := printParameterNumber(right, options)
		if err != nil {
			return false, err
		}
		return a.Cmp(b) == 0, nil
	default:
		return requested.Text == supported.Text, nil
	}
}

// printSettingsHasAnonymousOption 递归检查设置树中是否存在无名称的Option节点
// 入参: elements 待检查设置元素切片
// 返回: bool 是否存在匿名Option
func printSettingsHasAnonymousOption(elements []PrintSetting) bool {
	for _, element := range elements {
		if element.Kind == PrintSettingOption && element.Name == (xml.Name{}) {
			return true
		}
		if printSettingsHasAnonymousOption(element.Children) {
			return true
		}
	}
	return false
}

// printStripOptionDefaults 递归清除所有设置节点的Print Schema v2默认选项标记，供降级至v1序列化使用
// 入参: elements 待清理设置元素切片
func printStripOptionDefaults(elements []PrintSetting) {
	for index := range elements {
		elements[index].HasDefault = false
		elements[index].Default = false
		printStripOptionDefaults(elements[index].Children)
	}
}

// validatePrintSettingsModel 在纯内存中校验PrintSettings结构、版本、作用域过滤、嵌套层数、重复冲突、命名空间URI与参数定义并返回独立副本
// 入参: settings 待校验设置模型, options 已校验预算与作用域配置, mode 文档类别模式
// 返回: *PrintSettings 校验通过后的独立规范副本, error 结构、版本、预算或取消错误
func validatePrintSettingsModel(settings *PrintSettings, options printSettingsConfig, mode printDocumentMode) (*PrintSettings, error) {
	return validatePrintSettingsModelMode(settings, options, mode, true)
}

// validatePrintSettingsModelMode 在纯内存中校验PrintSettings结构，strictURI控制是否按RFC3986强制校验命名空间URI引用语法
// 入参: settings 待校验设置模型, options 已校验预算与作用域配置, mode 文档类别模式, strictURI 是否强制校验命名空间uriReference
// 返回: *PrintSettings 校验通过后的独立规范副本, error 结构、版本、预算或取消错误
func validatePrintSettingsModelMode(settings *PrintSettings, options printSettingsConfig, mode printDocumentMode, strictURI bool) (*PrintSettings, error) {
	if err := checkContext(options.context); err != nil {
		return nil, err
	}
	if settings == nil {
		return nil, fmt.Errorf("%w: nil print settings", ErrInvalid)
	}
	capabilities := mode != printDocumentTicket
	version := settings.Version
	if mode == printDocumentDeviceCapabilities {
		if version == 0 {
			version = 2
		}
		if version != 2 {
			return nil, fmt.Errorf("%w: print device capabilities requires framework version 2", ErrUnsupported)
		}
	} else {
		if version == 0 {
			version = 1
		}
		if version != 1 && version != 2 {
			return nil, fmt.Errorf("%w: print settings framework version", ErrUnsupported)
		}
	}
	limit := min(options.Limits.MaxMetadataBytes, options.Limits.MaxPartBytes, options.Limits.MaxPackageBytes)
	validator := printModelValidator{
		options:      options,
		capabilities: capabilities,
		strictURI:    strictURI,
		limit:        limit,
		nodes:        1,
	}
	result := &PrintSettings{Version: version}
	if mode == printDocumentDeviceCapabilities && settings.CapabilitiesChangeID != "" {
		changeID := settings.CapabilitiesChangeID
		if strings.TrimSpace(changeID) == "" || !xmlTextValid(changeID) {
			return nil, fmt.Errorf("%w: print device capabilities CapabilitiesChangeID", ErrInvalid)
		}
		if int64(len(changeID)) > limit {
			return nil, fmt.Errorf("%w: print settings byte budget", ErrLimit)
		}
		validator.nodes++
		if validator.nodes > options.Limits.MaxXMLNodes {
			return nil, fmt.Errorf("%w: print settings XML complexity", ErrLimit)
		}
		if err := validator.reserve(int64(len(changeID)) + 75); err != nil {
			return nil, err
		}
		result.CapabilitiesChangeID = changeID
	}
	parameterKind := PrintSettingParameterInit
	if capabilities {
		parameterKind = PrintSettingParameterDef
	}
	seen := make(map[xml.Name]bool, len(settings.Elements))
	for _, element := range settings.Elements {
		if err := checkContext(options.context); err != nil {
			return nil, err
		}
		if element.Kind != PrintSettingFeature && element.Kind != parameterKind && element.Kind != PrintSettingProperty {
			return nil, fmt.Errorf("%w: print settings root child", ErrInvalid)
		}
		if int64(len(element.Name.Space)) > limit-int64(len(element.Name.Local)) {
			return nil, fmt.Errorf("%w: print settings name byte budget", ErrLimit)
		}
		if element.Name.Space == "" || !xmlNCName(element.Name.Local) || !xmlTextValid(element.Name.Space) || element.Name.Space == xmlnsNamespace || strictURI && !uriReference(element.Name.Space) {
			return nil, fmt.Errorf("%w: print settings name", ErrInvalid)
		}
		scope := printKeywordScope(element.Name)
		if !capabilities && options.Scope != PrintScopeUnknown && scope != PrintScopeUnknown && scope < options.Scope {
			continue
		}
		key := printCanonicalKey(element.Name)
		if seen[key] {
			return nil, fmt.Errorf("%w: duplicate print setting {%s}%s", ErrInvalid, element.Name.Space, element.Name.Local)
		}
		seen[key] = true
		elemVersion := version
		if mode == printDocumentDeviceCapabilities && element.Kind == PrintSettingParameterDef {
			elemVersion = 1
		}
		validated, err := validator.setting(element, elemVersion, 2, [len(printSettingNames)]uint8{})
		if err != nil {
			return nil, err
		}
		if validated.Kind == PrintSettingParameterDef {
			if _, err := printParameterDefinition(validated, options); err != nil {
				return nil, fmt.Errorf("print parameter {%s}%s: %w", validated.Name.Space, validated.Name.Local, err)
			}
		}
		result.Elements = append(result.Elements, validated)
	}
	if !capabilities {
		if err := printSettingsPrefixConflicts(result.Elements); err != nil {
			return nil, err
		}
	}
	if err := validatePrintCommon(result.Elements, PrintSettingUnknown, capabilities); err != nil {
		return nil, err
	}
	return result, nil
}

// validatePrintValueModel 在纯内存中校验单个PrintValue的类型、词法、QName、命名空间URI与字节预算，不构造临时XML节点
// 入参: value 待校验标量值, allowPSF2 是否允许PSF2能力专属ImageableAreaType, options 已校验资源预算参数
// 返回: *PrintValue 校验并规范化后的独立值副本, error 类型、词法、命名空间或预算错误
func validatePrintValueModel(value *PrintValue, allowPSF2 bool, options printSettingsConfig) (*PrintValue, error) {
	return validatePrintValueModelMode(value, allowPSF2, true, options)
}

// validatePrintValueModelMode 在纯内存中校验单个PrintValue，strictURI控制是否按RFC3986强制校验命名空间URI引用
// 入参: value 待校验标量值, allowPSF2 是否允许PSF2能力专属ImageableAreaType, strictURI 是否强制校验命名空间uriReference, options 已校验资源预算参数
// 返回: *PrintValue 校验并规范化后的独立值副本, error 类型、词法、命名空间或预算错误
func validatePrintValueModelMode(value *PrintValue, allowPSF2, strictURI bool, options printSettingsConfig) (*PrintValue, error) {
	if value == nil {
		return nil, fmt.Errorf("%w: nil print settings value", ErrInvalid)
	}
	limit := min(options.Limits.MaxMetadataBytes, options.Limits.MaxPartBytes, options.Limits.MaxPackageBytes)
	if int64(len(value.Text)) > limit {
		return nil, fmt.Errorf("%w: print settings value byte budget", ErrLimit)
	}
	kind := value.Type
	if kind == (xml.Name{}) {
		kind = xml.Name{Space: printValueNS, Local: "string"}
	}
	if int64(len(kind.Space)) > limit-int64(len(kind.Local)) {
		return nil, fmt.Errorf("%w: print settings expanded name byte budget", ErrLimit)
	}
	if !xmlNCName(kind.Local) || !xmlTextValid(kind.Space) || kind.Space == xmlnsNamespace || strictURI && kind.Space != "" && !uriReference(kind.Space) {
		return nil, fmt.Errorf("%w: print settings Value type", ErrInvalid)
	}
	if allowPSF2 && kind == (xml.Name{Space: printFramework2NS, Local: "ImageableAreaType"}) {
		if value.QName != (xml.Name{}) {
			return nil, fmt.Errorf("%w: QName on non-QName print settings value", ErrInvalid)
		}
		if !xmlTextValid(value.Text) || !printImageableAreaValid(value.Text) {
			return nil, fmt.Errorf("%w: print settings ImageableAreaType value", ErrInvalid)
		}
		return &PrintValue{Type: kind, Text: value.Text}, nil
	}
	if kind.Space != printValueNS {
		return nil, fmt.Errorf("%w: print settings Value type", ErrInvalid)
	}
	out := &PrintValue{Type: kind, Text: value.Text, QName: value.QName}
	if kind.Local == "QName" || kind.Local == "string" && value.QName != (xml.Name{}) {
		if value.QName != (xml.Name{}) {
			if int64(len(value.QName.Space)) > limit-int64(len(value.QName.Local)) {
				return nil, fmt.Errorf("%w: print settings expanded name byte budget", ErrLimit)
			}
			text, err := validatePrintValueQName(*out, strictURI)
			if err != nil {
				return nil, err
			}
			out.Text = text
		} else if !xmlWhitespace(out.Text) {
			return nil, fmt.Errorf("%w: unresolved print settings QName value", ErrInvalid)
		}
	} else if value.QName != (xml.Name{}) {
		return nil, fmt.Errorf("%w: QName on non-QName print settings value", ErrInvalid)
	}
	if !xmlTextValid(out.Text) {
		return nil, fmt.Errorf("%w: print settings value XML text", ErrInvalid)
	}
	trimmed := strings.Trim(out.Text, " \t\r\n")
	switch kind.Local {
	case "string", "QName":
	case "integer":
		if trimmed != "" && !printInteger(trimmed) {
			return nil, fmt.Errorf("%w: print settings integer value", ErrInvalid)
		}
	case "decimal":
		if trimmed != "" && !printDecimal(trimmed) {
			return nil, fmt.Errorf("%w: print settings decimal value", ErrInvalid)
		}
	default:
		return nil, fmt.Errorf("%w: print settings %s value", ErrInvalid, kind.Local)
	}
	return out, nil
}

// validatePrintValueQName 在纯内存中校验含QName的值并保留匹配词法文本，不伪造合成前缀写回空Text
// 入参: value 含非空QName的值, strictURI 是否强制校验命名空间uriReference
// 返回: string 可安全保留的词法文本，未提供或不匹配时为空字符串, error 名称或命名空间错误
func validatePrintValueQName(value PrintValue, strictURI bool) (string, error) {
	if !xmlNCName(value.QName.Local) || !xmlTextValid(value.QName.Space) || value.QName.Space == xmlnsNamespace || strictURI && value.QName.Space != "" && !uriReference(value.QName.Space) {
		return "", fmt.Errorf("%w: print settings QName value", ErrInvalid)
	}
	text := strings.Trim(value.Text, " \t\r\n")
	if text == "" {
		return "", nil
	}
	prefix, local, qualified := strings.Cut(text, ":")
	if !qualified && text == value.QName.Local && xmlNCName(text) {
		if value.QName.Space == xmlNamespace {
			return "", fmt.Errorf("%w: print value namespace", ErrInvalid)
		}
		return text, nil
	}
	if qualified && xmlNCName(prefix) && xmlNCName(local) && prefix != "xmlns" && local == value.QName.Local && value.QName.Space != "" && (prefix != "xml" || value.QName.Space == xmlNamespace) {
		if value.QName.Space == xmlNamespace && prefix != "xml" {
			return "", fmt.Errorf("%w: print value namespace", ErrInvalid)
		}
		return text, nil
	}
	return "", nil
}

// printKnownNamespacePrefix 返回标准Print Schema及XML已知命名空间的默认推荐前缀
// 入参: uri 命名空间URI
// 返回: string 标准推荐前缀，非标准命名空间返回空字符串
func printKnownNamespacePrefix(uri string) string {
	switch uri {
	case printFrameworkNS:
		return "psf"
	case printFramework2NS:
		return "psf2"
	case printKeywordsNS:
		return "psk"
	case printKeywordsV11NS:
		return "psk11"
	case printKeywordsV12NS:
		return "psk12"
	case printKeywords2NS:
		return "psk2"
	case printValueNS:
		return "xs"
	case xsiNamespace:
		return "xsi"
	case xmlNamespace:
		return "xml"
	default:
		return ""
	}
}

// validatePrintParameterDefaultQName 校验QName类型ParameterDef的字符串默认值并补全无前缀展开名
// 入参: value 已完成基础结构校验的ParameterDef节点指针, strictURI 是否强制校验命名空间uriReference
// 返回: error 默认值类型或QName错误
func validatePrintParameterDefaultQName(value *PrintSetting, strictURI bool) error {
	kind := xml.Name{}
	defaultIndex := -1
	for index, child := range value.Children {
		if !printFrameworkSpace(child.Name.Space) || len(child.Children) != 1 || child.Children[0].Value == nil {
			continue
		}
		if child.Name.Local == "DataType" {
			kind = child.Children[0].Value.QName
		} else if child.Name.Local == "DefaultValue" {
			defaultIndex = index
		}
	}
	if kind != (xml.Name{Space: printValueNS, Local: "QName"}) || defaultIndex < 0 {
		return nil
	}
	item := value.Children[defaultIndex].Children[0].Value
	if item.Type != (xml.Name{Space: printValueNS, Local: "string"}) {
		return fmt.Errorf("%w: QName parameter default value type", ErrInvalid)
	}
	if item.QName != (xml.Name{}) {
		if !xmlNCName(item.QName.Local) || !xmlTextValid(item.QName.Space) || item.QName.Space == xmlnsNamespace || strictURI && item.QName.Space != "" && !uriReference(item.QName.Space) {
			return fmt.Errorf("%w: print settings QName value", ErrInvalid)
		}
		return nil
	}
	trimmed := strings.Trim(item.Text, " \t\r\n")
	if !strings.Contains(trimmed, ":") && xmlNCName(trimmed) {
		item.QName = xml.Name{Local: trimmed}
		return nil
	}
	return fmt.Errorf("%w: print settings QName %q", ErrInvalid, item.Text)
}

// validatePrintSettingsOutputBudget 在纯内存中按与流式编码完全一致的规则精确核算输出字节数与命名空间URI合法性
// 入参: settings 已校验打印设置模型, options 已校验资源预算配置, mode 文档类别模式
// 返回: error 命名空间URI非法、字节预算超限或取消错误
func validatePrintSettingsOutputBudget(settings *PrintSettings, options printSettingsConfig, mode printDocumentMode) error {
	_, err := encodePrintSettingsDocument(nil, settings, options, mode)
	return err
}

// printOptionUnconstrained 判断能力Option是否未受约束
// 入参: option 能力Option节点
// 返回: bool 是否未受约束
func printOptionUnconstrained(option PrintSetting) bool {
	return option.Constraint == PrintConstraintUnknown || option.Constraint == PrintConstraintNone
}

// printCapabilityDefaultOptionIndex 计算能力Feature中默认Option的下标，v2优先psf2:default，v1取首个未受约束项
// 入参: feature 能力Feature节点, version 文档框架版本号
// 返回: int 默认Option在全部Option中的序号，无可用项为负一
func printCapabilityDefaultOptionIndex(feature PrintSetting, version uint32) int {
	firstUnconstrained := -1
	optIdx := 0
	for _, child := range feature.Children {
		if child.Kind != PrintSettingOption {
			continue
		}
		if printOptionUnconstrained(child) {
			if version == 2 && child.Default {
				return optIdx
			}
			if firstUnconstrained < 0 {
				firstUnconstrained = optIdx
			}
		}
		optIdx++
	}
	return firstUnconstrained
}

// printCollectPublicOptionKeywords 收集Feature下所有未受约束的公共关键字Option本地名称并去重追加
// 入参: feature 能力Feature节点, dst 目标切片
// 返回: []string 追加去重后的关键字列表
func printCollectPublicOptionKeywords(feature PrintSetting, dst []string) []string {
	for _, child := range feature.Children {
		if child.Kind != PrintSettingOption || !printOptionUnconstrained(child) || !printPublicKeywordSpace(child.Name.Space) {
			continue
		}
		if !slices.Contains(dst, child.Name.Local) {
			dst = append(dst, child.Name.Local)
		}
	}
	return dst
}

// printExtractParameterSummary 从已校验ParameterDef提取只读参数域摘要
// 入参: param 参数定义节点
// 返回: PrintParameterSummary 参数域摘要
func printExtractParameterSummary(param PrintSetting) PrintParameterSummary {
	out := PrintParameterSummary{Name: param.Name}
	for _, prop := range param.Children {
		if prop.Kind != PrintSettingProperty || !printFrameworkSpace(prop.Name.Space) || len(prop.Children) != 1 || prop.Children[0].Value == nil {
			continue
		}
		val := prop.Children[0].Value
		switch prop.Name.Local {
		case "DataType":
			out.DataType = val.QName.Local
		case "UnitType":
			out.UnitType = val.Text
		case "Mandatory":
			out.Mandatory = val.QName.Local
		case "MinValue", "MinLength":
			out.MinValue = strings.TrimSpace(val.Text)
		case "MaxValue", "MaxLength":
			out.MaxValue = strings.TrimSpace(val.Text)
		case "Multiple":
			out.Multiple = strings.TrimSpace(val.Text)
		case "DefaultValue":
			out.DefaultValue = val.Text
		}
	}
	return out
}

// printExtractPageImageableSummary 从根级PageImageableSize属性树提取完整微米可打印区域摘要
// 入参: prop PageImageableSize属性节点
// 返回: PrintImageableAreaSummary 微米区域摘要, bool 是否提取成功
func printExtractPageImageableSummary(prop PrintSetting) (PrintImageableAreaSummary, bool) {
	var out PrintImageableAreaSummary
	got := 0
	parsePropInt := func(node PrintSetting) (int64, bool) {
		if len(node.Children) != 1 || node.Children[0].Value == nil {
			return 0, false
		}
		n, err := strconv.ParseInt(strings.TrimSpace(node.Children[0].Value.Text), 10, 64)
		return n, err == nil
	}
	for _, child := range prop.Children {
		if child.Kind != PrintSettingProperty || !printPublicKeywordSpace(child.Name.Space) {
			continue
		}
		switch child.Name.Local {
		case "ImageableSizeWidth":
			if v, ok := parsePropInt(child); ok {
				out.WidthMicrons = v
				got |= 1
			}
		case "ImageableSizeHeight":
			if v, ok := parsePropInt(child); ok {
				out.HeightMicrons = v
				got |= 2
			}
		case "ImageableArea":
			for _, sub := range child.Children {
				if sub.Kind != PrintSettingProperty || !printPublicKeywordSpace(sub.Name.Space) {
					continue
				}
				switch sub.Name.Local {
				case "OriginWidth":
					if v, ok := parsePropInt(sub); ok {
						out.OriginWidthMicrons = v
						got |= 4
					}
				case "OriginHeight":
					if v, ok := parsePropInt(sub); ok {
						out.OriginHeightMicrons = v
						got |= 8
					}
				case "ExtentWidth":
					if v, ok := parsePropInt(sub); ok {
						out.ExtentWidthMicrons = v
						got |= 16
					}
				case "ExtentHeight":
					if v, ok := parsePropInt(sub); ok {
						out.ExtentHeightMicrons = v
						got |= 32
					}
				}
			}
		}
	}
	return out, got == 63
}

// printExtractFeatureSummary 从单个能力Feature节点递归提取选择方式、可用选项、默认选项与子Feature摘要
// 入参: feature 能力Feature节点, version 文档框架版本号
// 返回: PrintFeatureSummary Feature摘要, error 选择属性非法错误
func printExtractFeatureSummary(feature PrintSetting, version uint32) (PrintFeatureSummary, error) {
	selection, err := feature.Selection()
	if err != nil {
		return PrintFeatureSummary{}, err
	}
	out := PrintFeatureSummary{Name: feature.Name, Selection: selection}
	defaultIdx := printCapabilityDefaultOptionIndex(feature, version)
	optIdx := 0
	for _, child := range feature.Children {
		if child.Kind == PrintSettingFeature {
			sub, err := printExtractFeatureSummary(child, version)
			if err != nil {
				return PrintFeatureSummary{}, err
			}
			out.SubFeatures = append(out.SubFeatures, sub)
			continue
		}
		if child.Kind != PrintSettingOption {
			continue
		}
		if printOptionUnconstrained(child) {
			out.Options = append(out.Options, child.Name)
			if version == 2 && selection == PrintSelectionMany {
				if child.HasDefault && child.Default {
					out.DefaultOptions = append(out.DefaultOptions, child.Name)
				}
			} else if optIdx == defaultIdx {
				out.DefaultOptions = append(out.DefaultOptions, child.Name)
			}
		}
		optIdx++
	}
	return out, nil
}

// printOptionScoredValue 读取Option下指定公共ScoredProperty的标量值，支持通过参数表解析ParameterRef
// 入参: option 选项节点, local 公共关键字本地名称, paramValues 参数值映射，可为nil
// 返回: *PrintValue 命中的标量值，未找到或未初始化为nil
func printOptionScoredValue(option PrintSetting, local string, paramValues map[xml.Name]*PrintValue) *PrintValue {
	for _, child := range option.Children {
		if child.Kind != PrintSettingScoredProperty || !printPublicKeywordSpace(child.Name.Space) || child.Name.Local != local {
			continue
		}
		val, ref := printScoredValue(child.Children)
		if ref != (xml.Name{}) {
			if paramValues == nil {
				return nil
			}
			return paramValues[printCanonicalKey(ref)]
		}
		return val
	}
	return nil
}

// printOptionScoredInt64 读取Option指定公共ScoredProperty的64位整数值，支持ParameterRef、xs:integer及xs:decimal数值
// 入参: option 选项节点, local 公共关键字本地名称, paramValues 参数值映射，可为nil, maxDigits 允许的最大数字长度
// 返回: int64 数值结果，不可解析或超限时为0
func printOptionScoredInt64(option PrintSetting, local string, paramValues map[xml.Name]*PrintValue, maxDigits int) int64 {
	val := printOptionScoredValue(option, local, paramValues)
	if val == nil || (val.Type != (xml.Name{Space: printValueNS, Local: "integer"}) && val.Type != (xml.Name{Space: printValueNS, Local: "decimal"})) {
		return 0
	}
	trimmed := strings.Trim(val.Text, " \t\r\n")
	if trimmed == "" {
		return 0
	}
	if maxDigits <= 0 {
		maxDigits = DefaultPrintSettingsOptions().MaxNumericDigits
	}
	remaining := maxDigits
	for _, character := range trimmed {
		if character >= '0' && character <= '9' {
			remaining--
			if remaining < 0 {
				return 0
			}
		}
	}
	if parsed, err := strconv.ParseInt(trimmed, 10, 64); err == nil {
		return parsed
	}
	if !printDecimal(trimmed) {
		return 0
	}
	rat, ok := new(big.Rat).SetString(trimmed)
	if !ok {
		return 0
	}
	f, _ := rat.Float64()
	if !finite1(f) {
		return 0
	}
	rounded := math.Round(f)
	if rounded < float64(math.MinInt64) || rounded >= float64(math.MaxInt64) {
		return 0
	}
	return int64(rounded)
}

// printOptionScoredInt 读取Option指定公共ScoredProperty的int数值，支持ParameterRef、xs:integer及xs:decimal
// 入参: option 选项节点, local 公共关键字本地名称, paramValues 参数值映射，可为nil, maxDigits 允许的最大数字长度
// 返回: int 数值结果，不可解析或超限时为0
func printOptionScoredInt(option PrintSetting, local string, paramValues map[xml.Name]*PrintValue, maxDigits int) int {
	v := printOptionScoredInt64(option, local, paramValues, maxDigits)
	if v < int64(math.MinInt) || v > int64(math.MaxInt) {
		return 0
	}
	return int(v)
}

// printOptionScoredKeyword 读取Option指定公共ScoredProperty的公共关键字或字符串值
// 入参: option 选项节点, local 公共关键字本地名称, paramValues 参数值映射，可为nil
// 返回: string 关键字或文本值，未声明时为空字符串
func printOptionScoredKeyword(option PrintSetting, local string, paramValues map[xml.Name]*PrintValue) string {
	val := printOptionScoredValue(option, local, paramValues)
	if val == nil {
		return ""
	}
	if val.QName != (xml.Name{}) && printPublicKeywordSpace(val.QName.Space) {
		return val.QName.Local
	}
	if val.Type == (xml.Name{}) || val.Type == (xml.Name{Space: printValueNS, Local: "string"}) {
		return strings.TrimSpace(val.Text)
	}
	return ""
}

// validatePrintPreserveNamespaces 校验规范化私有命名空间透传白名单，仅允许合法且非标准保留的私有命名空间URI
// 入参: namespaces 私有命名空间URI列表
// 返回: map[string]bool 去重后的白名单映射, error 非法或标准保留命名空间错误
func validatePrintPreserveNamespaces(namespaces []string) (map[string]bool, error) {
	if len(namespaces) == 0 {
		return nil, nil
	}
	result := make(map[string]bool, len(namespaces))
	for _, uri := range namespaces {
		if uri == "" || !xmlTextValid(uri) || uri == xmlnsNamespace || uri == xmlNamespace || uri == xsiNamespace || uri == printValueNS || printFrameworkSpace(uri) || printPublicKeywordSpace(uri) {
			return nil, fmt.Errorf("%w: invalid preserve print namespace %q", ErrInvalid, uri)
		}
		result[uri] = true
	}
	return result, nil
}

// printCapabilitiesDocumentMode 按文档结构特征区分V4 PrintDeviceCapabilities与PrintCapabilities，而非仅凭Version判断
// 入参: capabilities 能力设置模型
// 返回: printDocumentMode 文档类别模式
func printCapabilitiesDocumentMode(capabilities *PrintSettings) printDocumentMode {
	if capabilities == nil || capabilities.Version != 2 {
		return printDocumentCapabilities
	}
	if capabilities.CapabilitiesChangeID != "" {
		return printDocumentDeviceCapabilities
	}
	for _, element := range capabilities.Elements {
		if printSettingHasImageableAreaType(element) {
			return printDocumentDeviceCapabilities
		}
	}
	return printDocumentCapabilities
}

// normalizePrintSettingsInternal 在纯内存中执行票据合并、能力校验、跨Feature冲突消解、约束回退、白名单私有透传与参数规范化
// 入参: base 基础票据或nil, delta 增量票据或nil, capabilities 设备能力模型, capMode 能力文档模式, configuration 已校验配置, preserveNS 私有命名空间白名单, capValidated 能力模型是否已预校验, checkBudget 是否执行最终序列化字节预算检查
// 返回: *PrintSettings 规范化后的独立打印设置, []Diagnostic 诊断列表, error 校验、预算或取消错误
func normalizePrintSettingsInternal(base, delta, capabilities *PrintSettings, capMode printDocumentMode, configuration printSettingsConfig, preserveNS map[string]bool, capValidated, checkBudget bool) (*PrintSettings, []Diagnostic, error) {
	capConfig := configuration
	capConfig.Scope = PrintScopeUnknown
	capModel := capabilities
	var err error
	if !capValidated {
		capModel, err = validatePrintSettingsModel(capabilities, capConfig, capMode)
		if err != nil {
			return nil, nil, err
		}
	}
	deltaFeats := make(map[xml.Name]bool)
	deltaParams := make(map[xml.Name]bool)
	reqFeats := make(map[xml.Name]bool)
	var parsedBase, parsedDelta *PrintSettings
	if base != nil {
		parsedBase, err = validatePrintSettingsModel(base, configuration, printDocumentTicket)
		if err != nil {
			return nil, nil, err
		}
		for _, element := range parsedBase.Elements {
			if element.Kind == PrintSettingFeature {
				reqFeats[printCanonicalKey(element.Name)] = true
			}
		}
	}
	if delta != nil {
		parsedDelta, err = validatePrintSettingsModel(delta, configuration, printDocumentTicket)
		if err != nil {
			return nil, nil, err
		}
		for _, element := range parsedDelta.Elements {
			key := printCanonicalKey(element.Name)
			if element.Kind == PrintSettingFeature {
				deltaFeats[key] = true
				reqFeats[key] = true
			} else if element.Kind == PrintSettingParameterInit {
				deltaParams[key] = true
			}
		}
	}
	var ticket *PrintSettings
	if parsedBase != nil && parsedDelta != nil {
		ticket, err = mergePrintSettingsInternal(parsedBase, parsedDelta, configuration)
		if err != nil {
			return nil, nil, err
		}
	} else if parsedBase != nil {
		ticket = parsedBase
	} else if parsedDelta != nil {
		ticket = parsedDelta
	} else {
		ticket = &PrintSettings{Version: capModel.Version}
	}
	normalizer := printNormalizer{
		options:     configuration,
		domains:     make(map[xml.Name]*printParameterDomain),
		deltaFeats:  deltaFeats,
		deltaParams: deltaParams,
		reqFeats:    reqFeats,
		preserveNS:  preserveNS,
		remaining:   configuration.MaxOptionComparisons,
	}
	for _, element := range capModel.Elements {
		if element.Kind != PrintSettingParameterDef {
			continue
		}
		if err := checkContext(configuration.context); err != nil {
			return nil, nil, err
		}
		domain, err := printParameterDefinition(element, capConfig)
		if err != nil {
			return nil, nil, err
		}
		key := printCanonicalKey(element.Name)
		normalizer.domains[key] = domain
	}
	paramInits := make(map[xml.Name]PrintSetting)
	paramValues := make(map[xml.Name]*PrintValue)
	var preservedParams []PrintSetting
	var rootProperties []PrintSetting
	for _, element := range ticket.Elements {
		if err := checkContext(configuration.context); err != nil {
			return nil, nil, err
		}
		switch element.Kind {
		case PrintSettingParameterInit:
			key := printCanonicalKey(element.Name)
			if normalizer.domains[key] == nil {
				if preserveNS[element.Name.Space] {
					preservedParams = append(preservedParams, printCloneSetting(element))
					continue
				}
				normalizer.addDiagnostic("ParameterInit", "name", fmt.Sprintf("unsupported print ParameterInit %s removed", element.Name.Local))
				continue
			}
			paramInits[key] = element
			if len(element.Children) == 1 && element.Children[0].Value != nil {
				paramValues[key] = element.Children[0].Value
			}
		case PrintSettingProperty:
			rootProperties = append(rootProperties, element)
		}
	}
	skipCaps := normalizer.resolveRootMutexGroups(ticket.Elements, capModel.Elements, paramValues)
	normalizedFeatures, err := normalizer.normalizeFeatureList(ticket.Elements, capModel.Elements, paramInits, paramValues, true, skipCaps)
	if err != nil {
		return nil, nil, err
	}
	referenced := make(map[xml.Name]bool)
	printCollectParameterRefs(normalizedFeatures, referenced)
	normalizedParams, err := normalizer.normalizeParameters(capModel.Elements, paramInits, referenced)
	if err != nil {
		return nil, nil, err
	}
	effectiveParams := make(map[xml.Name]*PrintValue, len(normalizedParams)+len(normalizer.domains))
	for key, domain := range normalizer.domains {
		valCopy := domain.defaultValue
		effectiveParams[key] = &valCopy
	}
	for _, param := range normalizedParams {
		if len(param.Children) == 1 && param.Children[0].Value != nil {
			effectiveParams[printCanonicalKey(param.Name)] = param.Children[0].Value
		}
	}
	normalizedFeatures = normalizer.resolveCrossFeatureConflicts(normalizedFeatures, capModel.Elements, effectiveParams)
	finalReferenced := make(map[xml.Name]bool)
	printCollectParameterRefs(normalizedFeatures, finalReferenced)
	keptParams := make([]PrintSetting, 0, len(normalizedParams))
	keptParamKeys := make(map[xml.Name]bool, len(normalizedParams))
	keptParamFamilies := make(map[printPrefixKey]xml.Name)
	for _, param := range normalizedParams {
		key := printCanonicalKey(param.Name)
		domain := normalizer.domains[key]
		_, hadInit := paramInits[key]
		if hadInit || finalReferenced[key] || domain != nil && domain.mandatory == "Unconditional" {
			keptParams = append(keptParams, param)
			keptParamKeys[key] = true
			if familyKey, _, ok := printPrefixFamily(param); ok {
				keptParamFamilies[familyKey] = key
			}
		}
	}
	for _, element := range capModel.Elements {
		if element.Kind != PrintSettingParameterDef {
			continue
		}
		key := printCanonicalKey(element.Name)
		if !finalReferenced[key] || keptParamKeys[key] {
			continue
		}
		if domain := normalizer.domains[key]; domain != nil {
			defaultCopy := domain.defaultValue
			candidateParam := PrintSetting{
				Kind:     PrintSettingParameterInit,
				Name:     element.Name,
				Children: []PrintSetting{{Kind: PrintSettingValue, Value: &defaultCopy}},
			}
			if familyKey, _, ok := printPrefixFamily(candidateParam); ok {
				if prev, exists := keptParamFamilies[familyKey]; exists && prev != key {
					continue
				}
				keptParamFamilies[familyKey] = key
			}
			keptParams = append(keptParams, candidateParam)
			keptParamKeys[key] = true
		}
	}
	normalizedParams = keptParams
	resultElements := make([]PrintSetting, 0, len(normalizedFeatures)+len(rootProperties)+len(normalizedParams)+len(preservedParams))
	usedKeys := make(map[xml.Name]bool, len(normalizedFeatures)+len(normalizedParams)+len(preservedParams))
	usedFamilies := make(map[printPrefixKey]xml.Name)
	registerUsed := func(item PrintSetting) bool {
		key := printCanonicalKey(item.Name)
		if usedKeys[key] {
			return false
		}
		if familyKey, _, ok := printPrefixFamily(item); ok {
			if prev, exists := usedFamilies[familyKey]; exists && prev != key {
				return false
			}
			usedFamilies[familyKey] = key
		}
		usedKeys[key] = true
		return true
	}
	for _, feature := range normalizedFeatures {
		if registerUsed(feature) {
			resultElements = append(resultElements, feature)
		}
	}
	for _, param := range normalizedParams {
		registerUsed(param)
	}
	for _, prop := range rootProperties {
		if registerUsed(prop) {
			resultElements = append(resultElements, printCloneSetting(prop))
		}
	}
	resultElements = append(resultElements, normalizedParams...)
	for _, param := range preservedParams {
		if registerUsed(param) {
			resultElements = append(resultElements, param)
		}
	}
	version := ticket.Version
	if version == 0 {
		version = 1
	}
	if version > 1 && printSettingsHasAnonymousOption(resultElements) {
		version = 1
	}
	printStripOptionDefaults(resultElements)
	candidate := &PrintSettings{Version: version, Elements: resultElements}
	result, err := validatePrintSettingsModel(candidate, configuration, printDocumentTicket)
	if err != nil {
		return nil, nil, err
	}
	if checkBudget {
		if err := validatePrintSettingsOutputBudget(result, configuration, printDocumentTicket); err != nil {
			return nil, nil, err
		}
	}
	return result, normalizer.diagnostics, nil
}

// printBuildMutexKeyGroups 合并公共异名互斥表与printPrefixFamily同族规则，为同层级元素构造无重互斥键组列表
// 入参: keys 按出现顺序排列的规范键列表, settings 键到元素映射, explicitGroups 显式公共异名互斥本地名组列表
// 返回: [][]xml.Name 合并后的互斥键组列表
func printBuildMutexKeyGroups(keys []xml.Name, settings map[xml.Name]PrintSetting, explicitGroups [][]string) [][]xml.Name {
	parent := make(map[xml.Name]xml.Name, len(keys))
	for _, key := range keys {
		parent[key] = key
	}
	var find func(xml.Name) xml.Name
	find = func(k xml.Name) xml.Name {
		for parent[k] != k {
			parent[k] = parent[parent[k]]
			k = parent[k]
		}
		return k
	}
	unite := func(a, b xml.Name) {
		ra, rb := find(a), find(b)
		if ra != rb {
			parent[rb] = ra
		}
	}
	for _, names := range explicitGroups {
		var matched []xml.Name
		for _, key := range keys {
			if !printPublicKeywordSpace(key.Space) {
				continue
			}
			for _, local := range names {
				if key.Local == local {
					matched = append(matched, key)
					break
				}
			}
		}
		for i := 1; i < len(matched); i++ {
			unite(matched[0], matched[i])
		}
	}
	byFamily := make(map[printPrefixKey][]xml.Name)
	for _, key := range keys {
		if familyKey, _, ok := printPrefixFamily(settings[key]); ok {
			byFamily[familyKey] = append(byFamily[familyKey], key)
		}
	}
	for _, members := range byFamily {
		for i := 1; i < len(members); i++ {
			unite(members[0], members[i])
		}
	}
	grouped := make(map[xml.Name][]xml.Name)
	var roots []xml.Name
	for _, key := range keys {
		root := find(key)
		if _, exists := grouped[root]; !exists {
			roots = append(roots, root)
		}
		grouped[root] = append(grouped[root], key)
	}
	var result [][]xml.Name
	for _, root := range roots {
		if len(grouped[root]) >= 2 {
			result = append(result, grouped[root])
		}
	}
	return result
}

// printMutexFeatureNoOp 判断互斥装订、双面、拼版、钉装或打孔Feature在请求中是否为无效果恒等项
// 入参: feature 请求的Feature节点, paramValues 票据参数初值映射
// 返回: bool 是否为无效果恒等项
func printMutexFeatureNoOp(feature PrintSetting, paramValues map[xml.Name]*PrintValue) bool {
	for _, child := range feature.Children {
		if child.Kind != PrintSettingOption {
			continue
		}
		switch feature.Name.Local {
		case "JobBindAllDocuments", "DocumentBinding", "JobStapleAllDocuments", "DocumentStaple", "JobHolePunch", "DocumentHolePunch":
			return printPublicKeywordSpace(child.Name.Space) && child.Name.Local == "None"
		case "JobDuplexAllDocumentsContiguously", "DocumentDuplex":
			return printPublicKeywordSpace(child.Name.Space) && child.Name.Local == "OneSided"
		case "JobNUpAllDocumentsContiguously", "DocumentNUp":
			for _, prop := range child.Children {
				if prop.Kind == PrintSettingScoredProperty && printPublicKeywordSpace(prop.Name.Space) && prop.Name.Local == "PagesPerSheet" {
					val, ref := printScoredValue(prop.Children)
					if ref != (xml.Name{}) {
						val = paramValues[printCanonicalKey(ref)]
					}
					return val != nil && strings.Trim(val.Text, " \t\r\n") == "1"
				}
			}
			return false
		default:
			return false
		}
	}
	return true
}

// printFeatureSuppressesSubFeatures 判断指定Feature在当前选中项下是否应跳过子Feature默认补全及丢弃冲突子Feature
// 入参: featureName Feature名称, selectedOptions 最终选中的Option切片, hasRequestedSub 请求中是否显式声明了子Feature
// 返回: bool 是否跳过子Feature补全, bool 是否必须移除请求中携带的子Feature
func printFeatureSuppressesSubFeatures(featureName xml.Name, selectedOptions []PrintSetting, hasRequestedSub bool) (bool, bool) {
	if !printPublicKeywordSpace(featureName.Space) || len(selectedOptions) == 0 {
		return false, false
	}
	onlyNone := true
	for _, opt := range selectedOptions {
		if !printPublicKeywordSpace(opt.Name.Space) || opt.Name.Local != "None" {
			onlyNone = false
			break
		}
	}
	if !onlyNone {
		return false, false
	}
	if featureName.Local == "PageWatermark" {
		return true, true
	}
	if featureName.Local == "PageScaling" && !hasRequestedSub {
		return true, false
	}
	return false, false
}

// printCompleteOptionFromCapability 将匹配能力的请求Option转为合法票据Option，优先采用能力声明的规范Name并补齐缺失ScoredProperty与ParameterRef
// 入参: reqOpt 请求Option节点, capOpt 匹配的能力Option节点
// 返回: PrintSetting 补齐后的独立票据Option节点
func printCompleteOptionFromCapability(reqOpt, capOpt PrintSetting) PrintSetting {
	kept := printTicketOptionFromCapability(reqOpt)
	if capOpt.Name != (xml.Name{}) {
		kept.Name = capOpt.Name
	}
	kept.Children = printMergeMissingScored(kept.Children, capOpt.Children)
	return kept
}

// printMergeMissingScored 递归将能力节点中缺失的ScoredProperty补入目标节点子列表，保持请求既有值不变
// 入参: dstChildren 请求侧已拷贝子列表, capChildren 能力侧子列表
// 返回: []PrintSetting 补齐后的子列表
func printMergeMissingScored(dstChildren, capChildren []PrintSetting) []PrintSetting {
	existing := make(map[xml.Name]int)
	for index, child := range dstChildren {
		if child.Kind == PrintSettingScoredProperty {
			existing[printCanonicalKey(child.Name)] = index
		}
	}
	for _, capChild := range capChildren {
		if capChild.Kind != PrintSettingScoredProperty {
			continue
		}
		key := printCanonicalKey(capChild.Name)
		if idx, ok := existing[key]; ok {
			dstChildren[idx].Children = printMergeMissingScored(dstChildren[idx].Children, capChild.Children)
			continue
		}
		dstChildren = append(dstChildren, printTicketOptionFromCapability(capChild))
		existing[key] = len(dstChildren) - 1
	}
	return dstChildren
}

// printFormatDecimalRat 将有限十进制有理数精确格式化为XML Schema十进制词法字符串
// 入参: value 精确有理数, maxDigits 最大允许小数位数上限
// 返回: string 无多余尾随零的十进制字符串
func printFormatDecimalRat(value *big.Rat, maxDigits int) string {
	if value.IsInt() {
		return value.Num().String()
	}
	denom := new(big.Int).Set(value.Denom())
	two, five, zero := big.NewInt(2), big.NewInt(5), big.NewInt(0)
	rem := new(big.Int)
	c2, c5 := 0, 0
	for {
		q, _ := new(big.Int).QuoRem(denom, two, rem)
		if rem.Cmp(zero) != 0 {
			break
		}
		denom = q
		c2++
	}
	for {
		q, _ := new(big.Int).QuoRem(denom, five, rem)
		if rem.Cmp(zero) != 0 {
			break
		}
		denom = q
		c5++
	}
	prec := max(c2, c5)
	if denom.Cmp(big.NewInt(1)) != 0 || prec > maxDigits {
		prec = min(maxDigits, 32)
	}
	text := value.FloatString(prec)
	if strings.Contains(text, ".") {
		text = strings.TrimRight(text, "0")
		text = strings.TrimRight(text, ".")
	}
	return text
}

// printTruncateRunes 按Unicode码点数量截断字符串至指定上限
// 入参: text 原字符串, limit 最大Unicode码点数
// 返回: string 截断后的字符串
func printTruncateRunes(text string, limit int) string {
	if limit <= 0 {
		return ""
	}
	count := 0
	for index := range text {
		if count == limit {
			return text[:index]
		}
		count++
	}
	return text
}

// printCollectParameterRefs 递归收集设置树中全部ParameterRef的规范化名称
// 入参: settings 设置树元素列表, target 输出引用集合
func printCollectParameterRefs(settings []PrintSetting, target map[xml.Name]bool) {
	for _, setting := range settings {
		if setting.Kind == PrintSettingParameterRef {
			target[printCanonicalKey(setting.Name)] = true
			continue
		}
		printCollectParameterRefs(setting.Children, target)
	}
}

// printTicketOptionFromCapability 将能力或候选Option深拷贝为不含能力专属元数据的票据Option
// 入参: option 源Option节点
// 返回: PrintSetting 独立票据Option节点
func printTicketOptionFromCapability(option PrintSetting) PrintSetting {
	result := PrintSetting{Kind: option.Kind, Name: option.Name}
	if option.Value != nil {
		val := *option.Value
		result.Value = &val
	}
	for _, child := range option.Children {
		if child.Kind == PrintSettingProperty && (printFrameworkSpace(child.Name.Space) && (child.Name.Local == "SelectionType" || child.Name.Local == "IdentityOption") || printPublicKeywordSpace(child.Name.Space) && (child.Name.Local == "DisplayName" || child.Name.Local == "DisplayUI") || printSettingHasImageableAreaType(child)) {
			continue
		}
		result.Children = append(result.Children, printTicketOptionFromCapability(child))
	}
	return result
}

// printSettingHasImageableAreaType 检查Property节点或其子节点是否包含psf2:ImageableAreaType值
// 入参: setting 待检查设置节点
// 返回: bool 是否含PSF2可打印区域类型值
func printSettingHasImageableAreaType(setting PrintSetting) bool {
	if setting.Kind == PrintSettingValue && setting.Value != nil && setting.Value.Type == (xml.Name{Space: printFramework2NS, Local: "ImageableAreaType"}) {
		return true
	}
	for _, child := range setting.Children {
		if printSettingHasImageableAreaType(child) {
			return true
		}
	}
	return false
}

// printCloneSetting 深拷贝单个PrintSetting及其全部子元素和值指针
// 入参: setting 源设置节点
// 返回: PrintSetting 独立副本
func printCloneSetting(setting PrintSetting) PrintSetting {
	result := setting
	if setting.Value != nil {
		val := *setting.Value
		result.Value = &val
	}
	if len(setting.Children) > 0 {
		result.Children = make([]PrintSetting, len(setting.Children))
		for index, child := range setting.Children {
			result.Children[index] = printCloneSetting(child)
		}
	}
	return result
}

// printCloneSettings 深拷贝PrintSettings结构及其全部节点树与PDC变更标识
// 入参: src 源打印设置
// 返回: *PrintSettings 独立深拷贝
func printCloneSettings(src *PrintSettings) *PrintSettings {
	dst := &PrintSettings{Version: src.Version, CapabilitiesChangeID: src.CapabilitiesChangeID}
	if len(src.Elements) != 0 {
		dst.Elements = make([]PrintSetting, len(src.Elements))
		for index, element := range src.Elements {
			dst.Elements[index] = printCloneSetting(element)
		}
	}
	return dst
}

// String 返回Feature选择方式的名称
// 返回: string 选择方式名称
func (s PrintSelection) String() string {
	switch s {
	case PrintSelectionUnknown:
		return "Unknown"
	case PrintSelectionOne:
		return "PickOne"
	case PrintSelectionMany:
		return "PickMany"
	default:
		return fmt.Sprintf("PrintSelection(%d)", s)
	}
}

// String 返回打印票据作用域的名称
// 返回: string 作用域名称
func (s PrintScope) String() string {
	switch s {
	case PrintScopeUnknown:
		return "Unknown"
	case PrintScopeJob:
		return "Job"
	case PrintScopeDocument:
		return "Document"
	case PrintScopePage:
		return "Page"
	default:
		return fmt.Sprintf("PrintScope(%d)", s)
	}
}

// String 返回Framework元素类型的名称
// 返回: string 元素类型名称
func (k PrintSettingKind) String() string {
	if k == PrintSettingUnknown {
		return "Unknown"
	}
	if int(k) < len(printSettingNames) {
		return printSettingNames[k]
	}
	return fmt.Sprintf("PrintSettingKind(%d)", k)
}

// String 返回Option选择约束的名称
// 返回: string 约束状态名称
func (c PrintConstraint) String() string {
	if c == PrintConstraintUnknown {
		return "Unknown"
	}
	if int(c) < len(printConstraintNames) {
		return printConstraintNames[c]
	}
	return fmt.Sprintf("PrintConstraint(%d)", c)
}

// Selection 返回Feature的选择方式，能力文档省略声明时默认为PickOne
// 返回: PrintSelection 选择方式, error 元素或属性错误
func (p PrintSetting) Selection() (PrintSelection, error) {
	if p.Kind != PrintSettingFeature {
		return PrintSelectionUnknown, fmt.Errorf("%w: selection on non-Feature", ErrInvalid)
	}
	for _, property := range p.Children {
		if property.Kind != PrintSettingProperty || !printFrameworkSpace(property.Name.Space) || property.Name.Local != "SelectionType" {
			continue
		}
		value, err := printCommonValue(property)
		if err != nil || value.Type != (xml.Name{Space: printValueNS, Local: "QName"}) || !printPublicKeywordSpace(value.QName.Space) {
			return PrintSelectionUnknown, fmt.Errorf("%w: print SelectionType value", ErrInvalid)
		}
		switch value.QName.Local {
		case "PickOne":
			return PrintSelectionOne, nil
		case "PickMany":
			return PrintSelectionMany, nil
		default:
			return PrintSelectionUnknown, fmt.Errorf("%w: print SelectionType keyword", ErrInvalid)
		}
	}
	return PrintSelectionOne, nil
}

// Identity 返回Option是否声明为恒等选项，省略时默认为false
// 返回: bool 恒等选项声明, error 元素或属性错误
func (p PrintSetting) Identity() (bool, error) {
	if p.Kind != PrintSettingOption {
		return false, fmt.Errorf("%w: identity on non-Option", ErrInvalid)
	}
	for _, property := range p.Children {
		if property.Kind != PrintSettingProperty || !printFrameworkSpace(property.Name.Space) || property.Name.Local != "IdentityOption" {
			continue
		}
		value, err := printCommonValue(property)
		if err != nil || value.Type != (xml.Name{Space: printValueNS, Local: "string"}) {
			return false, fmt.Errorf("%w: print IdentityOption value", ErrInvalid)
		}
		switch value.Text {
		case "True":
			return true, nil
		case "False":
			return false, nil
		default:
			return false, fmt.Errorf("%w: print IdentityOption keyword", ErrInvalid)
		}
	}
	return false, nil
}

// Feature 按完整xml.Name只读检索根级Feature并返回独立深拷贝
// 入参: name 目标Feature的展开名称
// 返回: PrintSetting 独立Feature副本, bool 是否找到
func (p *PrintSettings) Feature(name xml.Name) (PrintSetting, bool) {
	if p == nil {
		return PrintSetting{}, false
	}
	return printFindChildSetting(p.Elements, PrintSettingFeature, name)
}

// Option 按Feature的完整xml.Name只读检索其首个直接Option并返回独立深拷贝
// 入参: feature 目标Feature的展开名称
// 返回: PrintSetting 独立Option副本, bool 是否找到
func (p *PrintSettings) Option(feature xml.Name) (PrintSetting, bool) {
	found, ok := p.Feature(feature)
	if !ok {
		return PrintSetting{}, false
	}
	return found.Option()
}

// Options 按Feature的完整xml.Name只读检索其全部直接Option并返回独立深拷贝切片
// 入参: feature 目标Feature的展开名称
// 返回: []PrintSetting 独立Option列表，未找到时为nil
func (p *PrintSettings) Options(feature xml.Name) []PrintSetting {
	found, ok := p.Feature(feature)
	if !ok {
		return nil
	}
	return found.Options()
}

// ScoredProperty 按Feature与ScoredProperty的完整xml.Name只读检索首个Option下的ScoredProperty并返回独立深拷贝
// 入参: feature 目标Feature的展开名称, property 目标ScoredProperty的展开名称
// 返回: PrintSetting 独立ScoredProperty副本, bool 是否找到
func (p *PrintSettings) ScoredProperty(feature, property xml.Name) (PrintSetting, bool) {
	option, ok := p.Option(feature)
	if !ok {
		return PrintSetting{}, false
	}
	return option.ScoredProperty(property)
}

// Property 按完整xml.Name只读检索根级Property并返回独立深拷贝
// 入参: name 目标Property的展开名称
// 返回: PrintSetting 独立Property副本, bool 是否找到
func (p *PrintSettings) Property(name xml.Name) (PrintSetting, bool) {
	if p == nil {
		return PrintSetting{}, false
	}
	return printFindChildSetting(p.Elements, PrintSettingProperty, name)
}

// ParameterInit 按完整xml.Name只读检索根级ParameterInit并返回独立深拷贝
// 入参: name 目标ParameterInit的展开名称
// 返回: PrintSetting 独立ParameterInit副本, bool 是否找到
func (p *PrintSettings) ParameterInit(name xml.Name) (PrintSetting, bool) {
	if p == nil {
		return PrintSetting{}, false
	}
	return printFindChildSetting(p.Elements, PrintSettingParameterInit, name)
}

// ParameterDef 按完整xml.Name只读检索根级ParameterDef并返回独立深拷贝
// 入参: name 目标ParameterDef的展开名称
// 返回: PrintSetting 独立ParameterDef副本, bool 是否找到
func (p *PrintSettings) ParameterDef(name xml.Name) (PrintSetting, bool) {
	if p == nil {
		return PrintSetting{}, false
	}
	return printFindChildSetting(p.Elements, PrintSettingParameterDef, name)
}

// Feature 按完整xml.Name只读检索当前节点的直接子Feature并返回独立深拷贝
// 入参: name 目标子Feature的展开名称
// 返回: PrintSetting 独立子Feature副本, bool 是否找到
func (p PrintSetting) Feature(name xml.Name) (PrintSetting, bool) {
	return printFindChildSetting(p.Children, PrintSettingFeature, name)
}

// Option 只读检索当前节点的首个直接子Option并返回独立深拷贝
// 返回: PrintSetting 独立Option副本, bool 是否找到
func (p PrintSetting) Option() (PrintSetting, bool) {
	for _, child := range p.Children {
		if child.Kind == PrintSettingOption {
			return printCloneSetting(child), true
		}
	}
	return PrintSetting{}, false
}

// Options 只读检索当前节点的全部直接子Option并返回独立深拷贝切片
// 返回: []PrintSetting 独立Option列表，无直接Option时为nil
func (p PrintSetting) Options() []PrintSetting {
	var result []PrintSetting
	for _, child := range p.Children {
		if child.Kind == PrintSettingOption {
			result = append(result, printCloneSetting(child))
		}
	}
	return result
}

// ScoredProperty 按完整xml.Name只读检索当前节点的直接子ScoredProperty并返回独立深拷贝
// 入参: name 目标ScoredProperty的展开名称
// 返回: PrintSetting 独立ScoredProperty副本, bool 是否找到
func (p PrintSetting) ScoredProperty(name xml.Name) (PrintSetting, bool) {
	return printFindChildSetting(p.Children, PrintSettingScoredProperty, name)
}

// Property 按完整xml.Name只读检索当前节点的直接子Property并返回独立深拷贝
// 入参: name 目标Property的展开名称
// 返回: PrintSetting 独立Property副本, bool 是否找到
func (p PrintSetting) Property(name xml.Name) (PrintSetting, bool) {
	return printFindChildSetting(p.Children, PrintSettingProperty, name)
}

// ScalarValue 只读提取当前节点的直接标量Value并返回独立深拷贝
// 返回: *PrintValue 独立值副本, bool 是否存在标量值
func (p PrintSetting) ScalarValue() (*PrintValue, bool) {
	if p.Kind == PrintSettingValue && p.Value != nil {
		val := *p.Value
		return &val, true
	}
	for _, child := range p.Children {
		if child.Kind == PrintSettingValue && child.Value != nil {
			val := *child.Value
			return &val, true
		}
	}
	return nil, false
}

// PrintTicket 读取指定固定布局部件的打印票据，没有关联时返回nil
// 入参: ctx 取消Context，nil采用Background, source 源部件名称，空字符串表示当前文档序列
// 返回: *PrintTicket 独立票据数据, error 关联、读取、资源或取消错误
func (r *Reader) PrintTicket(ctx context.Context, source string) (*PrintTicket, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	if source == "" {
		source = r.sequence
	}
	return r.readPrintTicket(ctx, source)
}

// PrintTicketHierarchy 依次读取指定页面的作业、文档及页面票据，省略没有票据的层级
// 关联层级不等同于参数合并，具体打印语义由票据格式和打印设备决定
// 入参: ctx 取消Context，nil采用Background, pageIndex 从零开始的全局页号
// 返回: []PrintTicket 独立票据数据, error 序号、关联、读取、资源或取消错误
func (r *Reader) PrintTicketHierarchy(ctx context.Context, pageIndex int) ([]PrintTicket, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	return r.readPrintTicketHierarchyOptions(pageIndex, r.limits, ctx)
}

// Settings 解析Print Schema1.1及2.0票据，默认采用票据关联层级过滤根设置
// 能力文档及自定义票据格式返回ErrUnsupported，不把未知格式误判为损坏XML
// 入参: ctx 取消Context，nil采用Background, options 解析参数，非Unknown的Scope覆盖票据层级，nil采用默认值
// 返回: *PrintSettings 独立设置结构, error 内容类型、XML、Framework或资源错误
func (t *PrintTicket) Settings(ctx context.Context, options *PrintSettingsOptions) (*PrintSettings, error) {
	ctx = normalizeContext(ctx)
	if t == nil {
		return nil, fmt.Errorf("%w: nil print ticket", ErrInvalid)
	}
	if known, capabilities := printResourceMedia(t.ContentType); !known || capabilities {
		return nil, fmt.Errorf("%w: print ticket format %s", ErrUnsupported, t.ContentType)
	}
	configuration := PrintSettingsOptions{}
	if options != nil {
		configuration = *options
	}
	if configuration.Scope == PrintScopeUnknown {
		configuration.Scope = t.Scope
	}
	return ParsePrintSettings(ctx, t.Data, &configuration)
}

// Settings 返回当前PrintCapabilities的独立PrintSettings能力树副本，可直接用于规范化与合并
// 返回: *PrintSettings 独立能力树副本，接收者为nil时返回nil
func (p *PrintCapabilities) Settings() *PrintSettings {
	if p == nil {
		return nil
	}
	elements := make([]PrintSetting, len(p.Elements))
	for index, element := range p.Elements {
		elements[index] = printCloneSetting(element)
	}
	return &PrintSettings{Version: p.Version, Elements: elements}
}

// ParameterValue 校验被引用参数的显式值，仅Optional参数允许省略初始值并采用设备默认值
// 不按Multiple量化，不推断私有单位或进行设备配置调整
// 入参: ctx 取消Context，nil采用Background, name 参数展开名称, initializer 显式初始值或nil, options 资源及参数算术预算，Scope须为Unknown
// 返回: *PrintValue 独立参数值, error 未支持参数、定义、类型、范围、资源或取消错误
func (p *PrintCapabilities) ParameterValue(ctx context.Context, name xml.Name, initializer *PrintValue, options *PrintSettingsOptions) (*PrintValue, error) {
	configuration, err := printSettingsOptions(ctx, options)
	if err != nil {
		return nil, err
	}
	if p == nil {
		return nil, fmt.Errorf("%w: nil print capabilities", ErrInvalid)
	}
	if configuration.Scope != PrintScopeUnknown {
		return nil, fmt.Errorf("%w: scope on print capabilities", ErrInvalid)
	}
	model, err := validatePrintSettingsModel(&PrintSettings{Version: p.Version, Elements: p.Elements}, configuration, printDocumentCapabilities)
	if err != nil {
		return nil, err
	}
	target := printCanonicalKey(name)
	for _, parameter := range model.Elements {
		if parameter.Kind != PrintSettingParameterDef || printCanonicalKey(parameter.Name) != target {
			continue
		}
		domain, err := printParameterDefinition(parameter, configuration)
		if err != nil {
			return nil, err
		}
		value := initializer
		if value == nil {
			if domain.mandatory != "Optional" {
				return nil, fmt.Errorf("%w: print parameter requires explicit initialization", ErrInvalid)
			}
			value = &domain.defaultValue
		}
		return domain.value(value, configuration)
	}
	return nil, fmt.Errorf("%w: print parameter definition not available", ErrUnsupported)
}

// Summary 使用默认资源预算提取PrintCapabilities的通用只读能力摘要视图，涵盖可打印区、支持纸型微米表、DPI列表、参数域与标准/自定义Feature
// 返回: PrintCapabilitiesSummary 只读能力摘要视图, error 接收者为空、资源预算或能力模型非法错误
func (p *PrintCapabilities) Summary() (PrintCapabilitiesSummary, error) {
	return p.SummaryWithOptions(context.Background(), nil)
}

// SummaryWithOptions 按指定取消Context与自定义资源预算提取PrintCapabilities的通用只读能力摘要视图，支持高复杂度与大体积能力文档
// 入参: ctx 取消Context，nil采用Background, options 校验预算参数，Scope须为Unknown，nil采用默认值
// 返回: PrintCapabilitiesSummary 只读能力摘要视图, error 接收者为空、参数、预算、取消或能力模型非法错误
func (p *PrintCapabilities) SummaryWithOptions(ctx context.Context, options *PrintSettingsOptions) (PrintCapabilitiesSummary, error) {
	if p == nil {
		return PrintCapabilitiesSummary{}, fmt.Errorf("%w: nil print capabilities", ErrInvalid)
	}
	configuration, err := printSettingsOptions(ctx, options)
	if err != nil {
		return PrintCapabilitiesSummary{}, err
	}
	if configuration.Scope != PrintScopeUnknown {
		return PrintCapabilitiesSummary{}, fmt.Errorf("%w: scope on print capabilities summary", ErrInvalid)
	}
	model, err := validatePrintSettingsModel(&PrintSettings{Version: p.Version, Elements: p.Elements}, configuration, printDocumentCapabilities)
	if err != nil {
		return PrintCapabilitiesSummary{}, err
	}
	summary := PrintCapabilitiesSummary{Version: model.Version}
	paramDefaults := make(map[xml.Name]*PrintValue)
	copiesPriority := 0
	for _, el := range model.Elements {
		if el.Kind != PrintSettingParameterDef {
			continue
		}
		param := printExtractParameterSummary(el)
		summary.Parameters = append(summary.Parameters, param)
		for _, prop := range el.Children {
			if prop.Kind == PrintSettingProperty && printFrameworkSpace(prop.Name.Space) && prop.Name.Local == "DefaultValue" && len(prop.Children) == 1 && prop.Children[0].Value != nil {
				valCopy := *prop.Children[0].Value
				paramDefaults[printCanonicalKey(el.Name)] = &valCopy
				break
			}
		}
		if printPublicKeywordSpace(el.Name.Space) && param.DataType == "integer" {
			priority := 0
			switch el.Name.Local {
			case "JobCopiesAllDocuments":
				priority = 3
			case "DocumentCopiesAllPages":
				priority = 2
			case "PageCopies":
				priority = 1
			}
			if priority > copiesPriority {
				if maxVal, err := strconv.ParseInt(strings.TrimSpace(param.MaxValue), 10, 64); err == nil && maxVal > 0 && maxVal <= int64(math.MaxInt) {
					summary.MaxCopies = int(maxVal)
					copiesPriority = priority
				}
			}
		}
	}
	for _, el := range model.Elements {
		if el.Kind == PrintSettingProperty && printPublicKeywordSpace(el.Name.Space) && el.Name.Local == "PageImageableSize" {
			if area, ok := printExtractPageImageableSummary(el); ok {
				summary.ImageableArea = &area
			}
			continue
		}
		if el.Kind != PrintSettingFeature {
			continue
		}
		featSummary, err := printExtractFeatureSummary(el, model.Version)
		if err != nil {
			return PrintCapabilitiesSummary{}, err
		}
		summary.Features = append(summary.Features, featSummary)
		if !printPublicKeywordSpace(el.Name.Space) {
			continue
		}
		defaultIdx := printCapabilityDefaultOptionIndex(el, model.Version)
		switch el.Name.Local {
		case "PageMediaSize":
			optIdx := 0
			for _, child := range el.Children {
				if child.Kind != PrintSettingOption {
					continue
				}
				media := PrintMediaSummary{
					Name:        child.Name,
					Default:     optIdx == defaultIdx,
					Constrained: child.Constraint,
				}
				if printPublicKeywordSpace(child.Name.Space) {
					media.StandardName = child.Name.Local
				}
				media.WidthMicrons = printOptionScoredInt64(child, "MediaSizeWidth", paramDefaults, configuration.MaxNumericDigits)
				media.HeightMicrons = printOptionScoredInt64(child, "MediaSizeHeight", paramDefaults, configuration.MaxNumericDigits)
				if (media.WidthMicrons == 0 || media.HeightMicrons == 0) && media.StandardName != "" {
					if dims, ok := printMediaSizes[media.StandardName]; ok {
						if media.WidthMicrons == 0 {
							media.WidthMicrons = int64(dims[0])
						}
						if media.HeightMicrons == 0 {
							media.HeightMicrons = int64(dims[1])
						}
					}
				}
				for _, prop := range child.Children {
					if prop.Kind == PrintSettingProperty && len(prop.Children) == 1 && prop.Children[0].Value != nil && prop.Children[0].Value.Type == (xml.Name{Space: printFramework2NS, Local: "ImageableAreaType"}) {
						if area, ok := printParseImageableArea(prop.Children[0].Value.Text); ok {
							media.ImageableArea = &PrintImageableAreaSummary{
								WidthMicrons:        media.WidthMicrons,
								HeightMicrons:       media.HeightMicrons,
								OriginWidthMicrons:  area[0],
								OriginHeightMicrons: area[1],
								ExtentWidthMicrons:  area[2],
								ExtentHeightMicrons: area[3],
							}
						}
					}
				}
				summary.MediaSizes = append(summary.MediaSizes, media)
				optIdx++
			}
		case "PageResolution":
			optIdx := 0
			for _, child := range el.Children {
				if child.Kind != PrintSettingOption {
					continue
				}
				summary.Resolutions = append(summary.Resolutions, PrintResolutionSummary{
					Name:        child.Name,
					X:           printOptionScoredInt(child, "ResolutionX", paramDefaults, configuration.MaxNumericDigits),
					Y:           printOptionScoredInt(child, "ResolutionY", paramDefaults, configuration.MaxNumericDigits),
					Qualitative: printOptionScoredKeyword(child, "QualitativeResolution", paramDefaults),
					Default:     optIdx == defaultIdx,
					Constrained: child.Constraint,
				})
				optIdx++
			}
		case "PageOrientation":
			summary.Orientations = printCollectPublicOptionKeywords(el, summary.Orientations)
		case "PageScaling":
			summary.Scalings = printCollectPublicOptionKeywords(el, summary.Scalings)
		case "PageMirrorImage":
			summary.MirrorImage = printCollectPublicOptionKeywords(el, summary.MirrorImage)
		case "JobPageOrder":
			summary.PageOrders = printCollectPublicOptionKeywords(el, summary.PageOrders)
		case "JobCollateAllDocuments", "DocumentCollate":
			summary.CollateModes = printCollectPublicOptionKeywords(el, summary.CollateModes)
		case "DocumentDuplex", "JobDuplexAllDocumentsContiguously":
			for _, child := range el.Children {
				if child.Kind != PrintSettingOption || !printOptionUnconstrained(child) || !printPublicKeywordSpace(child.Name.Space) {
					continue
				}
				var mode PrintDuplex
				switch child.Name.Local {
				case "OneSided":
					mode = PrintSimplex
				case "TwoSidedLongEdge":
					mode = PrintDuplexLongEdge
				case "TwoSidedShortEdge":
					mode = PrintDuplexShortEdge
				default:
					continue
				}
				if !slices.Contains(summary.DuplexModes, mode) {
					summary.DuplexModes = append(summary.DuplexModes, mode)
				}
			}
		case "DocumentNUp", "JobNUpAllDocumentsContiguously":
			for _, child := range el.Children {
				if child.Kind != PrintSettingOption || !printOptionUnconstrained(child) {
					continue
				}
				if count := printOptionScoredInt(child, "PagesPerSheet", paramDefaults, configuration.MaxNumericDigits); count > 0 && !slices.Contains(summary.NUpCounts, count) {
					summary.NUpCounts = append(summary.NUpCounts, count)
				}
			}
		case "PagePoster":
			for _, child := range el.Children {
				if child.Kind != PrintSettingOption || !printOptionUnconstrained(child) {
					continue
				}
				if count := printOptionScoredInt(child, "SheetsPerPage", paramDefaults, configuration.MaxNumericDigits); count > 0 && !slices.Contains(summary.PosterCounts, count) {
					summary.PosterCounts = append(summary.PosterCounts, count)
				}
			}
		case "PageOutputColor":
			for _, child := range el.Children {
				if child.Kind != PrintSettingOption || !printOptionUnconstrained(child) || !printPublicKeywordSpace(child.Name.Space) {
					continue
				}
				var mode PrintColorMode
				switch child.Name.Local {
				case "Color":
					mode = PrintColorPreserve
				case "Grayscale":
					mode = PrintColorGrayscale
				case "Monochrome":
					mode = PrintColorMonochrome
				default:
					continue
				}
				if !slices.Contains(summary.ColorModes, mode) {
					summary.ColorModes = append(summary.ColorModes, mode)
				}
			}
		case "PageColorManagement":
			summary.ColorManagements = printCollectPublicOptionKeywords(el, summary.ColorManagements)
		case "PageICMRenderingIntent":
			summary.RenderingIntents = printCollectPublicOptionKeywords(el, summary.RenderingIntents)
		case "PageOutputQuality":
			summary.OutputQualities = printCollectPublicOptionKeywords(el, summary.OutputQualities)
		case "PagePhotoPrintingIntent":
			summary.PhotoPrintingIntents = printCollectPublicOptionKeywords(el, summary.PhotoPrintingIntents)
		case "JobInputBin", "DocumentInputBin", "PageInputBin":
			summary.InputBins = printCollectPublicOptionKeywords(el, summary.InputBins)
		case "JobOutputBin", "DocumentOutputBin", "PageOutputBin":
			summary.OutputBins = printCollectPublicOptionKeywords(el, summary.OutputBins)
		case "PageMediaType":
			summary.MediaTypes = printCollectPublicOptionKeywords(el, summary.MediaTypes)
		case "DocumentBinding", "JobBindAllDocuments":
			for _, child := range el.Children {
				if child.Kind != PrintSettingOption || !printOptionUnconstrained(child) || !printPublicKeywordSpace(child.Name.Space) {
					continue
				}
				if binding, ok := printBindingNames[child.Name.Local]; ok && !slices.Contains(summary.Bindings, binding) {
					summary.Bindings = append(summary.Bindings, binding)
				}
			}
		case "DocumentStaple", "JobStapleAllDocuments":
			summary.Staples = printCollectPublicOptionKeywords(el, summary.Staples)
		case "DocumentHolePunch", "JobHolePunch":
			summary.HolePunches = printCollectPublicOptionKeywords(el, summary.HolePunches)
		case "PageBorderless":
			for _, child := range el.Children {
				if child.Kind == PrintSettingOption && printOptionUnconstrained(child) && printPublicKeywordSpace(child.Name.Space) && child.Name.Local == "Borderless" {
					summary.Borderless = true
				}
			}
		case "PageWatermark":
			for _, child := range el.Children {
				if child.Kind == PrintSettingOption && printOptionUnconstrained(child) && (!printPublicKeywordSpace(child.Name.Space) || child.Name.Local != "None") {
					summary.Watermark = true
				}
			}
		}
	}
	return summary, nil
}

// readPrintTicketHierarchyOptions 按调用方和阅读器的共同预算读取票据链，在读取步骤检查取消
// 入参: index 页面序号, limits 本次读取预算, ctx 取消Context
// 返回: []PrintTicket 独立票据链, error 状态、关联、读取、资源或取消错误
func (r *Reader) readPrintTicketHierarchyOptions(index int, limits Limits, ctx context.Context) ([]PrintTicket, error) {
	if r.closed {
		return nil, ErrClosed
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if index < 0 || index >= len(r.pages) {
		return nil, fmt.Errorf("%w: page index out of range: %d", ErrInvalid, index)
	}
	page := r.pages[index].Part
	document, _, _ := r.pageLocation(index)
	var result []PrintTicket
	remaining := min(r.limits.MaxPackageBytes, r.limits.MaxMetadataBytes, limits.MaxPackageBytes, limits.MaxMetadataBytes)
	for _, source := range []string{r.sequence, document, page} {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		value, err := r.printTicketReference(source)
		if err != nil {
			return nil, err
		}
		if value == nil {
			continue
		}
		if err := r.readPrintTicketData(value, min(remaining, r.limits.MaxPartBytes, limits.MaxPartBytes), ctx); err != nil {
			return nil, err
		}
		remaining -= int64(len(value.Data))
		result = append(result, *value)
	}
	return result, nil
}

// readPrintTicketData 在给定载荷预算内读取已定位的票据，供层级读取和作业缓存共用
// 入参: ticket 票据位置及数据接收者, maximum 字节上限, ctx 取消Context
// 返回: error 输入、资源或取消错误
func (r *Reader) readPrintTicketData(ticket *PrintTicket, maximum int64, ctx context.Context) error {
	if maximum <= 0 {
		return &PartError{Part: ticket.Part, Err: fmt.Errorf("%w: print ticket bytes", ErrLimit)}
	}
	input, err := r.pkg.openPartStream(ctx, strings.ToLower(ticket.Part), PartReadOptions{MaxBytes: maximum})
	if err != nil {
		return &PartError{Part: ticket.Part, Err: err}
	}
	data, err := io.ReadAll(input)
	closeErr := input.Close()
	if err != nil {
		return &PartError{Part: ticket.Part, Err: err}
	}
	if closeErr != nil {
		return &PartError{Part: ticket.Part, Err: closeErr}
	}
	if r.pkg.cache != nil {
		r.pkg.cache.mark(strings.ToLower(ticket.Part))
	}
	ticket.Data = data
	return nil
}

// readPrintTicket 在调用方持有读锁时读取一个层级的独立票据数据
// 入参: ctx 取消Context, source 源部件名称
// 返回: *PrintTicket 票据数据, error 关联、读取、预算或取消错误
func (r *Reader) readPrintTicket(ctx context.Context, source string) (*PrintTicket, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	value, err := r.printTicketReference(source)
	if err != nil || value == nil {
		return value, err
	}
	if err := r.readPrintTicketData(value, min(r.limits.MaxMetadataBytes, r.limits.MaxPartBytes, r.limits.MaxPackageBytes), ctx); err != nil {
		return nil, err
	}
	return value, nil
}

// printTicketReference 校验源部件及唯一的内部票据关联，不读取票据载荷
// 入参: source 源部件名称
// 返回: *PrintTicket 票据位置，没有关联时为nil, error 来源或关系错误
func (r *Reader) printTicketReference(source string) (*PrintTicket, error) {
	canonical, err := opcPartName(source)
	if err != nil {
		return nil, err
	}
	media, err := r.pkg.contentType(canonical)
	if err != nil {
		return nil, err
	}
	scope := printTicketScope(media)
	if scope == PrintScopeUnknown {
		return nil, &PartError{Part: canonical, Err: fmt.Errorf("%w: print ticket source", ErrInvalid)}
	}
	relations, err := r.pkg.relationships(canonical)
	if err != nil {
		return nil, err
	}
	part, err := printTicketTarget(canonical, relations, r.format)
	if err != nil || part == "" {
		return nil, err
	}
	typeName, err := r.pkg.contentType(part)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	return &PrintTicket{Source: r.pkg.parts[strings.ToLower(canonical)].name, Part: r.pkg.parts[strings.ToLower(part)].name, Scope: scope, ContentType: typeName}, nil
}

// validatePrintTicketLinks 校验输出包中当前方言的票据关联及已识别Microsoft票据的Framework结构
// 入参: ctx 取消Context
// 返回: error 来源、关系、缺失目标或取消错误
func (r *Reader) validatePrintTicketLinks(ctx context.Context) error {
	checked := make(map[string]map[PrintScope]bool)
	for _, key := range slices.Sorted(maps.Keys(r.pkg.parts)) {
		if !opcRelationshipName(key) {
			continue
		}
		if err := checkContext(ctx); err != nil {
			return err
		}
		source := relationshipSource(r.pkg.parts[key].name)
		relations, err := r.pkg.relationships(source)
		if err != nil {
			return err
		}
		part, err := printTicketTarget(source, relations, r.format)
		if err != nil {
			return err
		}
		if part == "" {
			continue
		}
		if source == "/" {
			return &PartError{Part: source, Err: fmt.Errorf("%w: print ticket source", ErrInvalid)}
		}
		media, err := r.pkg.contentType(source)
		scope := printTicketScope(media)
		if err != nil || scope == PrintScopeUnknown {
			return &PartError{Part: source, Err: fmt.Errorf("%w: print ticket source", ErrInvalid)}
		}
		typeName, err := r.pkg.contentType(part)
		if err != nil {
			return &PartError{Part: part, Err: err}
		}
		if r.format == FormatXPS && !matchStandardContentType(FormatXPS, typeName, printTicketType) {
			return &PartError{Part: part, Err: fmt.Errorf("%w: XPS print ticket content type", ErrInvalid)}
		}
		baseType := opcMediaTypeBase(typeName)
		known, capabilities := printResourceMedia(baseType)
		profile := known && !capabilities
		partKey := strings.ToLower(part)
		if !profile || checked[partKey][scope] {
			continue
		}
		data, err := r.pkg.readItems(partKey, min(r.limits.MaxMetadataBytes, r.limits.MaxPartBytes))
		if err != nil {
			return &PartError{Part: part, Err: err}
		}
		configuration, err := printSettingsOptions(ctx, &PrintSettingsOptions{Limits: r.limits, Scope: scope})
		if err != nil {
			return &PartError{Part: part, Err: err}
		}
		root, err := decodeXML(data, configuration.Limits)
		if err != nil {
			return &PartError{Part: part, Err: err}
		}
		if _, err := parsePrintSettings(root, configuration); err != nil {
			return &PartError{Part: part, Err: err}
		}
		if err := xmlNamespaceTreeOutput(root, ctx); err != nil {
			return &PartError{Part: part, Err: err}
		}
		if checked[partKey] == nil {
			checked[partKey] = make(map[PrintScope]bool)
		}
		checked[partKey][scope] = true
	}
	return nil
}

// writeRaw 累计字节并按需向输出流写入未转义原始片段
// 入参: text 待写入原始字符串
// 返回: error 字节预算超限或输出错误
func (e *printSettingsEncoder) writeRaw(text string) error {
	size := int64(len(text))
	if size > e.limit-e.bytes {
		return fmt.Errorf("%w: print settings byte budget", ErrLimit)
	}
	e.bytes += size
	if e.out == nil {
		return nil
	}
	if e.strOut != nil {
		_, err := e.strOut.WriteString(text)
		return err
	}
	_, err := io.WriteString(e.out, text)
	return err
}

// writeEscaped 按XML属性或字符数据规则转义并写出字符串，文本模式保持制表符与换行符单字节不膨胀
// 入参: text 待转义文本, attr 是否作为XML属性值转义
// 返回: error 字节预算超限或输出错误
func (e *printSettingsEncoder) writeEscaped(text string, attr bool) error {
	start := 0
	for i := range len(text) {
		var esc string
		switch text[i] {
		case '"':
			esc = "&#34;"
		case '\'':
			esc = "&#39;"
		case '&':
			esc = "&amp;"
		case '<':
			esc = "&lt;"
		case '>':
			esc = "&gt;"
		case '\t':
			if attr {
				esc = "&#x9;"
			}
		case '\n':
			if attr {
				esc = "&#xA;"
			}
		case '\r':
			esc = "&#xD;"
		}
		if esc == "" {
			continue
		}
		if i > start {
			if err := e.writeRaw(text[start:i]); err != nil {
				return err
			}
		}
		if err := e.writeRaw(esc); err != nil {
			return err
		}
		start = i + 1
	}
	if start < len(text) {
		return e.writeRaw(text[start:])
	}
	return nil
}

// writeAttr 写出单个带前导空格与双引号转义值的XML属性
// 入参: name 属性词法名称, value 属性值文本
// 返回: error 字节预算超限或输出错误
func (e *printSettingsEncoder) writeAttr(name, value string) error {
	if err := e.writeRaw(" "); err != nil {
		return err
	}
	if err := e.writeRaw(name); err != nil {
		return err
	}
	if err := e.writeRaw(`="`); err != nil {
		return err
	}
	if err := e.writeEscaped(value, true); err != nil {
		return err
	}
	return e.writeRaw(`"`)
}

// bindRoot 为展开名称分配确定性根命名空间前缀并写入根作用域映射
// 入参: name 展开名称
// 返回: error 名称或命名空间错误
func (e *printSettingsEncoder) bindRoot(name xml.Name) error {
	if name.Space == "" {
		return nil
	}
	if _, exists := e.prefixes[name.Space]; exists {
		return nil
	}
	if name.Space == xmlnsNamespace {
		return fmt.Errorf("%w: reserved print settings namespace", ErrInvalid)
	}
	prefix := printKnownNamespacePrefix(name.Space)
	if prefix == "" || e.scope[prefix] != "" && e.scope[prefix] != name.Space {
		for {
			e.nextPrefix++
			prefix = "n" + strconv.Itoa(e.nextPrefix)
			if e.scope[prefix] == "" || e.scope[prefix] == name.Space {
				break
			}
		}
	}
	e.prefixes[name.Space] = prefix
	e.scope[prefix] = name.Space
	return nil
}

// resolveQName 在给定冻结作用域中将展开名称解析为确定性词法QName
// 入参: scope 生效命名空间作用域, name 展开名称
// 返回: string 词法QName字符串
func (e *printSettingsEncoder) resolveQName(scope map[string]string, name xml.Name) string {
	if name.Space == "" {
		return name.Local
	}
	return printSettingsPrefix(scope, name.Space) + ":" + name.Local
}

// writeQName 按当前命名空间作用域零拼接写出或计费限定名
// 入参: scope 命名空间作用域, name 展开名称, attr 是否按属性值规则转义本地名
// 返回: error 字节预算超限或输出错误
func (e *printSettingsEncoder) writeQName(scope map[string]string, name xml.Name, attr bool) error {
	if name.Space != "" {
		if err := e.writeRaw(printSettingsPrefix(scope, name.Space)); err != nil {
			return err
		}
		if err := e.writeRaw(":"); err != nil {
			return err
		}
	}
	return e.writeEscaped(name.Local, attr)
}

// writeAttrQName 零拼接写出属性限定名与QName属性值
// 入参: scope 命名空间作用域, attrName 属性展开名称, value QName属性值
// 返回: error 字节预算超限或输出错误
func (e *printSettingsEncoder) writeAttrQName(scope map[string]string, attrName, value xml.Name) error {
	if err := e.writeRaw(" "); err != nil {
		return err
	}
	if err := e.writeQName(scope, attrName, false); err != nil {
		return err
	}
	if err := e.writeRaw(`="`); err != nil {
		return err
	}
	if err := e.writeQName(scope, value, true); err != nil {
		return err
	}
	return e.writeRaw(`"`)
}

// collectValueQName 在Pass1收集含QName标量值所需的前缀，保留无冲突词法前缀以便保持值长度不变
// 入参: value 含非空QName的标量值, hasChildren 所在元素是否含XML子节点
// 返回: error 命名空间错误
func (e *printSettingsEncoder) collectValueQName(value PrintValue, hasChildren bool) error {
	text := strings.Trim(value.Text, " \t\r\n")
	prefix, local, qualified := strings.Cut(text, ":")
	if !qualified && text == value.QName.Local && xmlNCName(text) {
		if value.QName.Space != "" && hasChildren {
			return e.bindRoot(value.QName)
		}
		return nil
	}
	if qualified && xmlNCName(prefix) && xmlNCName(local) && prefix != "xmlns" && local == value.QName.Local && value.QName.Space != "" && (prefix != "xml" || value.QName.Space == xmlNamespace) {
		if bound := e.scope[prefix]; bound == "" || bound == value.QName.Space {
			if !xmlTextValid(value.QName.Space) || value.QName.Space == xmlnsNamespace || (prefix == "xml") != (value.QName.Space == xmlNamespace) {
				return fmt.Errorf("%w: print value namespace", ErrInvalid)
			}
			if bound == "" {
				e.scope[prefix] = value.QName.Space
			}
			return nil
		}
		if hasChildren {
			return e.bindRoot(value.QName)
		}
		return nil
	}
	return e.bindRoot(value.QName)
}

// resolveValueQName 在Pass2决定含QName标量值的最终词法文本及必要时的局部命名空间重绑定作用域
// 入参: value 含非空QName的标量值, nodeSpace 所在元素命名空间, hasChildren 所在元素是否含XML子节点
// 返回: string 最终词法文本, map[string]string 局部作用域映射, [][2]string 局部xmlns声明列表, error 命名空间错误
func (e *printSettingsEncoder) resolveValueQName(value PrintValue, nodeSpace string, hasChildren bool) (string, map[string]string, [][2]string, error) {
	text := strings.Trim(value.Text, " \t\r\n")
	prefix, local, qualified := strings.Cut(text, ":")
	if !qualified && text == value.QName.Local && xmlNCName(text) {
		if value.QName.Space != "" {
			if hasChildren {
				return e.resolveQName(e.scope, value.QName), nil, nil, nil
			}
			localScope, localAttrs, err := e.buildLocalScope(nodeSpace, "", value.QName.Space)
			return text, localScope, localAttrs, err
		}
		return text, nil, nil, nil
	}
	if qualified && xmlNCName(prefix) && xmlNCName(local) && prefix != "xmlns" && local == value.QName.Local && value.QName.Space != "" && (prefix != "xml" || value.QName.Space == xmlNamespace) {
		if e.scope[prefix] == value.QName.Space {
			return text, nil, nil, nil
		}
		if hasChildren {
			return e.resolveQName(e.scope, value.QName), nil, nil, nil
		}
		localScope, localAttrs, err := e.buildLocalScope(nodeSpace, prefix, value.QName.Space)
		return text, localScope, localAttrs, err
	}
	return e.resolveQName(e.scope, value.QName), nil, nil, nil
}

// buildLocalScope 为存在前缀冲突的值节点构造局部命名空间作用域，并确保Framework、当前元素、xsi与xs均具无冲突前缀
// 入参: nodeSpace 元素命名空间, prefix 需局部绑定的前缀或空默认前缀, uri 局部绑定命名空间URI
// 返回: map[string]string 局部命名空间作用域, [][2]string 待写出的局部xmlns声明对, error 输出命名空间非法错误
func (e *printSettingsEncoder) buildLocalScope(nodeSpace, prefix, uri string) (map[string]string, [][2]string, error) {
	scope := make(map[string]string, len(e.scope)+5)
	maps.Copy(scope, e.scope)
	attrs := make([][2]string, 0, 5)
	addLocal := func(name, namespace string) error {
		if err := xmlNamespaceOutput(name, namespace); err != nil {
			return err
		}
		scope[name] = namespace
		attrs = append(attrs, [2]string{name, namespace})
		return nil
	}
	if err := addLocal(prefix, uri); err != nil {
		return nil, nil, err
	}
	required := []string{e.framework, xsiNamespace, printValueNS}
	if nodeSpace != "" && nodeSpace != e.framework && nodeSpace != xsiNamespace && nodeSpace != printValueNS {
		required = append(required, nodeSpace)
	}
	for _, namespace := range required {
		if printSettingsPrefix(scope, namespace) != "" {
			continue
		}
		index := 1
		name := "p1"
		for scope[name] != "" {
			index++
			name = "p" + strconv.Itoa(index)
		}
		if err := addLocal(name, namespace); err != nil {
			return nil, nil, err
		}
	}
	return scope, attrs, nil
}

// collectV1 在Pass1遍历PSF1设置子树收集根命名空间前缀
// 入参: value 已校验设置节点
// 返回: error 命名空间或取消错误
func (e *printSettingsEncoder) collectV1(value PrintSetting) error {
	if err := checkContext(e.options.context); err != nil {
		return err
	}
	if err := e.bindRoot(xml.Name{Space: printFrameworkNS, Local: printSettingNames[value.Kind]}); err != nil {
		return err
	}
	if value.Constraint != PrintConstraintUnknown {
		if err := e.bindRoot(xml.Name{Space: printKeywordsNS, Local: printConstraintNames[value.Constraint]}); err != nil {
			return err
		}
	}
	if value.Kind == PrintSettingValue {
		kind := value.Value.Type
		if kind == (xml.Name{}) {
			kind = xml.Name{Space: printValueNS, Local: "string"}
		}
		if err := e.bindRoot(kind); err != nil {
			return err
		}
		if err := e.bindRoot(xml.Name{Space: xsiNamespace, Local: "type"}); err != nil {
			return err
		}
		if (kind == (xml.Name{Space: printValueNS, Local: "QName"}) || kind == (xml.Name{Space: printValueNS, Local: "string"})) && value.Value.QName != (xml.Name{}) {
			normalized := *value.Value
			normalized.Type = kind
			return e.collectValueQName(normalized, false)
		}
		return nil
	}
	if value.Name != (xml.Name{}) {
		if err := e.bindRoot(value.Name); err != nil {
			return err
		}
	}
	for _, child := range value.Children {
		if err := e.collectV1(child); err != nil {
			return err
		}
	}
	return nil
}

// collectV2 在Pass1遍历PSF2直接关键字子树收集根命名空间前缀
// 入参: value 已校验设置节点
// 返回: error 命名空间或取消错误
func (e *printSettingsEncoder) collectV2(value PrintSetting) error {
	if err := checkContext(e.options.context); err != nil {
		return err
	}
	if err := e.bindRoot(value.Name); err != nil {
		return err
	}
	if value.Kind == PrintSettingOption && value.Constraint != PrintConstraintUnknown {
		if err := e.bindRoot(xml.Name{Space: printKeywordsNS, Local: printConstraintNames[value.Constraint]}); err != nil {
			return err
		}
	}
	selectionIndex, valueIndex, refIndex := -1, -1, -1
	xmlChildCount := 0
	for index, child := range value.Children {
		if e.capabilities && value.Kind == PrintSettingFeature && child.Kind == PrintSettingProperty && printFrameworkSpace(child.Name.Space) && child.Name.Local == "SelectionType" {
			selVal, err := printCommonValue(child)
			if err != nil {
				return err
			}
			if err := e.bindRoot(selVal.QName); err != nil {
				return err
			}
			selectionIndex = index
			continue
		}
		if child.Kind == PrintSettingValue {
			valueIndex = index
			continue
		}
		if child.Kind == PrintSettingParameterRef {
			refIndex = index
			continue
		}
		xmlChildCount++
	}
	for index, child := range value.Children {
		if index == selectionIndex || index == valueIndex || index == refIndex {
			continue
		}
		if err := e.collectV2(child); err != nil {
			return err
		}
	}
	if refIndex >= 0 {
		if err := e.bindRoot(xml.Name{Space: printFrameworkNS, Local: "ParameterRef"}); err != nil {
			return err
		}
		if err := e.bindRoot(xml.Name{Space: xsiNamespace, Local: "type"}); err != nil {
			return err
		}
		if err := e.bindRoot(value.Children[refIndex].Name); err != nil {
			return err
		}
	}
	if valueIndex >= 0 {
		valChild := value.Children[valueIndex]
		kind := valChild.Value.Type
		if kind == (xml.Name{}) {
			kind = xml.Name{Space: printValueNS, Local: "string"}
		}
		if err := e.bindRoot(kind); err != nil {
			return err
		}
		if err := e.bindRoot(xml.Name{Space: xsiNamespace, Local: "type"}); err != nil {
			return err
		}
		if (kind == (xml.Name{Space: printValueNS, Local: "QName"}) || kind == (xml.Name{Space: printValueNS, Local: "string"})) && valChild.Value.QName != (xml.Name{}) {
			normalized := *valChild.Value
			normalized.Type = kind
			if err := e.collectValueQName(normalized, xmlChildCount > 0); err != nil {
				return err
			}
		}
	}
	return nil
}

// writeV1 在Pass2按PSF1包装元素语法流式写出或精确计费节点子树
// 入参: value 已校验设置节点
// 返回: error 命名空间、预算、取消或输出错误
func (e *printSettingsEncoder) writeV1(value PrintSetting) error {
	if err := checkContext(e.options.context); err != nil {
		return err
	}
	local := printSettingNames[value.Kind]
	if value.Kind == PrintSettingValue {
		kind := value.Value.Type
		if kind == (xml.Name{}) {
			kind = xml.Name{Space: printValueNS, Local: "string"}
		}
		text := value.Value.Text
		activeScope := e.scope
		var localAttrs [][2]string
		if (kind == (xml.Name{Space: printValueNS, Local: "QName"}) || kind == (xml.Name{Space: printValueNS, Local: "string"})) && value.Value.QName != (xml.Name{}) {
			normalized := *value.Value
			normalized.Type = kind
			var localScope map[string]string
			var err error
			text, localScope, localAttrs, err = e.resolveValueQName(normalized, printFrameworkNS, false)
			if err != nil {
				return err
			}
			if localScope != nil {
				activeScope = localScope
			}
		}
		tagName := xml.Name{Space: printFrameworkNS, Local: local}
		if err := e.writeRaw("<"); err != nil {
			return err
		}
		if err := e.writeQName(activeScope, tagName, false); err != nil {
			return err
		}
		if err := e.writeAttrQName(activeScope, xml.Name{Space: xsiNamespace, Local: "type"}, kind); err != nil {
			return err
		}
		for _, pair := range localAttrs {
			if pair[0] == "" {
				if err := e.writeAttr("xmlns", pair[1]); err != nil {
					return err
				}
				continue
			}
			if err := e.writeRaw(" xmlns:"); err != nil {
				return err
			}
			if err := e.writeRaw(pair[0]); err != nil {
				return err
			}
			if err := e.writeRaw(`="`); err != nil {
				return err
			}
			if err := e.writeEscaped(pair[1], true); err != nil {
				return err
			}
			if err := e.writeRaw(`"`); err != nil {
				return err
			}
		}
		if err := e.writeRaw(">"); err != nil {
			return err
		}
		if err := e.writeEscaped(text, false); err != nil {
			return err
		}
		if err := e.writeRaw("</"); err != nil {
			return err
		}
		if err := e.writeQName(activeScope, tagName, false); err != nil {
			return err
		}
		return e.writeRaw(">")
	}
	tagName := xml.Name{Space: printFrameworkNS, Local: local}
	if err := e.writeRaw("<"); err != nil {
		return err
	}
	if err := e.writeQName(e.scope, tagName, false); err != nil {
		return err
	}
	if value.Constraint != PrintConstraintUnknown {
		if err := e.writeAttrQName(e.scope, xml.Name{Local: "constrained"}, xml.Name{Space: printKeywordsNS, Local: printConstraintNames[value.Constraint]}); err != nil {
			return err
		}
	}
	if value.Name != (xml.Name{}) {
		if err := e.writeAttrQName(e.scope, xml.Name{Local: "name"}, value.Name); err != nil {
			return err
		}
	}
	if err := e.writeRaw(">"); err != nil {
		return err
	}
	for _, child := range value.Children {
		if err := e.writeV1(child); err != nil {
			return err
		}
	}
	if err := e.writeRaw("</"); err != nil {
		return err
	}
	if err := e.writeQName(e.scope, tagName, false); err != nil {
		return err
	}
	return e.writeRaw(">")
}

// writeV2 在Pass2按PSF2直接关键字语法流式写出或精确计费节点子树
// 入参: value 已校验设置节点
// 返回: error 命名空间、预算、取消或输出错误
func (e *printSettingsEncoder) writeV2(value PrintSetting) error {
	if err := checkContext(e.options.context); err != nil {
		return err
	}
	selectionIndex, valueIndex, refIndex := -1, -1, -1
	xmlChildCount := 0
	var selQName xml.Name
	for index, child := range value.Children {
		if e.capabilities && value.Kind == PrintSettingFeature && child.Kind == PrintSettingProperty && printFrameworkSpace(child.Name.Space) && child.Name.Local == "SelectionType" {
			selVal, err := printCommonValue(child)
			if err != nil {
				return err
			}
			selQName = selVal.QName
			selectionIndex = index
			continue
		}
		if child.Kind == PrintSettingValue {
			valueIndex = index
			continue
		}
		if child.Kind == PrintSettingParameterRef {
			refIndex = index
			continue
		}
		xmlChildCount++
	}
	activeScope := e.scope
	var localAttrs [][2]string
	var xsiTypeVal, text string
	hasXsiType := false
	if refIndex >= 0 {
		hasXsiType = true
		xsiTypeVal = e.resolveQName(activeScope, xml.Name{Space: printFrameworkNS, Local: "ParameterRef"})
		text = e.resolveQName(activeScope, value.Children[refIndex].Name)
	} else if valueIndex >= 0 {
		valChild := value.Children[valueIndex]
		kind := valChild.Value.Type
		if kind == (xml.Name{}) {
			kind = xml.Name{Space: printValueNS, Local: "string"}
		}
		text = valChild.Value.Text
		if (kind == (xml.Name{Space: printValueNS, Local: "QName"}) || kind == (xml.Name{Space: printValueNS, Local: "string"})) && valChild.Value.QName != (xml.Name{}) {
			normalized := *valChild.Value
			normalized.Type = kind
			var localScope map[string]string
			var err error
			text, localScope, localAttrs, err = e.resolveValueQName(normalized, value.Name.Space, xmlChildCount > 0)
			if err != nil {
				return err
			}
			if localScope != nil {
				activeScope = localScope
			}
		}
		hasXsiType = true
		xsiTypeVal = e.resolveQName(activeScope, kind)
	}
	tag := e.resolveQName(activeScope, value.Name)
	psf2Prefix := printSettingsPrefix(activeScope, printFramework2NS)
	if err := e.writeRaw("<" + tag); err != nil {
		return err
	}
	if err := e.writeAttr(psf2Prefix+":psftype", printSettingNames[value.Kind]); err != nil {
		return err
	}
	if value.Kind == PrintSettingOption {
		if value.HasDefault || value.Default {
			if err := e.writeAttr(psf2Prefix+":default", strconv.FormatBool(value.Default)); err != nil {
				return err
			}
		}
		if value.Constraint != PrintConstraintUnknown {
			cVal := e.resolveQName(activeScope, xml.Name{Space: printKeywordsNS, Local: printConstraintNames[value.Constraint]})
			if err := e.writeAttr(psf2Prefix+":constrained", cVal); err != nil {
				return err
			}
		}
	}
	if selectionIndex >= 0 {
		if err := e.writeAttr(psf2Prefix+":selectiontype", e.resolveQName(activeScope, selQName)); err != nil {
			return err
		}
	}
	if hasXsiType {
		if err := e.writeAttr(e.resolveQName(activeScope, xml.Name{Space: xsiNamespace, Local: "type"}), xsiTypeVal); err != nil {
			return err
		}
	}
	for _, pair := range localAttrs {
		attrName := "xmlns"
		if pair[0] != "" {
			attrName += ":" + pair[0]
		}
		if err := e.writeAttr(attrName, pair[1]); err != nil {
			return err
		}
	}
	if err := e.writeRaw(">"); err != nil {
		return err
	}
	if text != "" {
		if err := e.writeEscaped(text, false); err != nil {
			return err
		}
	}
	for index, child := range value.Children {
		if index == selectionIndex || index == valueIndex || index == refIndex {
			continue
		}
		if err := e.writeV2(child); err != nil {
			return err
		}
	}
	return e.writeRaw("</" + tag + ">")
}

// value 校验已经声明类型的参数值，返回独立副本，不舍入、截断或补造数值
// 入参: value 待校验值, options 已校验参数
// 返回: *PrintValue 独立副本, error 类型、基础域、资源或取消错误
func (p *printParameterDomain) value(value *PrintValue, options printSettingsConfig) (*PrintValue, error) {
	if err := checkContext(options.context); err != nil {
		return nil, err
	}
	if value == nil {
		return nil, fmt.Errorf("%w: nil print parameter value", ErrInvalid)
	}
	kind := value.Type
	if kind == (xml.Name{}) {
		kind = xml.Name{Space: printValueNS, Local: "string"}
	}
	if kind != p.kind {
		return nil, fmt.Errorf("%w: print parameter value type", ErrInvalid)
	}
	parsed, err := validatePrintValueModel(value, false, options)
	if err != nil {
		return nil, err
	}
	value = parsed
	var measure *big.Rat
	if kind.Local == "integer" || kind.Local == "decimal" {
		text := strings.Trim(value.Text, " \t\r\n")
		if kind.Local == "integer" && !printInteger(text) || kind.Local == "decimal" && !printDecimal(text) {
			return nil, fmt.Errorf("%w: print parameter numeric value", ErrInvalid)
		}
		var err error
		measure, err = printParameterNumber(text, options)
		if err != nil {
			return nil, err
		}
	} else if kind.Local == "string" {
		if p.unit == "numeric" {
			for _, character := range value.Text {
				if character < '0' || character > '9' {
					return nil, fmt.Errorf("%w: numeric print parameter string", ErrInvalid)
				}
			}
		} else if p.unit == "sRGB" {
			if len(value.Text) != 9 || value.Text[0] != '#' {
				return nil, fmt.Errorf("%w: sRGB print parameter string", ErrInvalid)
			}
			for _, character := range value.Text[1:] {
				if !((character >= '0' && character <= '9') || (character >= 'a' && character <= 'f') || (character >= 'A' && character <= 'F')) {
					return nil, fmt.Errorf("%w: sRGB print parameter string", ErrInvalid)
				}
			}
		}
		measure = big.NewRat(int64(utf8.RuneCountInString(value.Text)), 1)
	} else {
		if !xmlNCName(value.QName.Local) || !xmlTextValid(value.QName.Space) || value.QName.Space != "" && !uriReference(value.QName.Space) {
			return nil, fmt.Errorf("%w: unresolved print parameter QName", ErrInvalid)
		}
		trimmed := strings.Trim(value.Text, " \t\r\n")
		if trimmed == "" {
			trimmed = value.QName.Local
		}
		measure = big.NewRat(int64(utf8.RuneCountInString(trimmed)), 1)
	}
	if measure.Cmp(p.minimum) < 0 || measure.Cmp(p.maximum) > 0 {
		return nil, fmt.Errorf("%w: print parameter value outside range", ErrInvalid)
	}
	if p.multiple != nil {
		diff := new(big.Rat).Sub(measure, p.minimum)
		if !new(big.Rat).Quo(diff, p.multiple).IsInt() {
			return nil, fmt.Errorf("%w: print parameter value multiple step", ErrInvalid)
		}
	}
	return value, nil
}

// collectNamespaces 递归收集能力文档声明的全部关键字命名空间
// 入参: settings 能力内容
func (c *printSelectionChecker) collectNamespaces(settings []PrintSetting) {
	for _, setting := range settings {
		if setting.Name.Space != "" {
			c.namespaces[printCanonicalKey(setting.Name).Space] = true
		}
		c.collectNamespaces(setting.Children)
	}
}

// filter 在参数解析前忽略未声明命名空间的设置，开启IgnoreUndeclaredFeatures时亦忽略已知命名空间中能力未声明的扩展Feature并记录诊断
// 入参: settings 已复制的候选内容, supported 同层级能力内容
// 返回: []PrintSetting 保留内容
func (c *printSelectionChecker) filter(settings, supported []PrintSetting) []PrintSetting {
	var capFeats map[xml.Name]PrintSetting
	if c.options.IgnoreUndeclaredFeatures && len(supported) > 0 {
		capFeats = make(map[xml.Name]PrintSetting)
		for _, item := range supported {
			if item.Kind == PrintSettingFeature {
				capFeats[printCanonicalKey(item.Name)] = item
			}
		}
	}
	result := settings[:0]
	for _, setting := range settings {
		if setting.Kind != PrintSettingOption && setting.Kind != PrintSettingParameterRef && setting.Name.Space != "" && !c.namespaces[printCanonicalKey(setting.Name).Space] {
			c.diagnostics = append(c.diagnostics, Diagnostic{Element: printSettingNames[setting.Kind], Attribute: "name", Message: "unknown print setting namespace ignored"})
			continue
		}
		var nextSupported []PrintSetting
		if setting.Kind == PrintSettingFeature && c.options.IgnoreUndeclaredFeatures {
			capFeat, exists := capFeats[printCanonicalKey(setting.Name)]
			if !exists {
				c.diagnostics = append(c.diagnostics, Diagnostic{Element: "Feature", Attribute: "name", Message: "undeclared print Feature ignored"})
				continue
			}
			nextSupported = capFeat.Children
		}
		setting.Children = c.filter(setting.Children, nextSupported)
		result = append(result, setting)
	}
	return result
}

// step 在比较前检查取消及总工作量上限
// 返回: error 资源或取消错误
func (c *printSelectionChecker) step() error {
	if err := checkContext(c.options.context); err != nil {
		return err
	}
	if c.remaining == 0 {
		return fmt.Errorf("%w: print Option comparison budget", ErrLimit)
	}
	c.remaining--
	return nil
}

// features 在同一层级按展开名称匹配Feature，未知命名空间不影响已知设置的校验
// 入参: requested 候选内容, supported 能力内容
// 返回: error 已知Feature未支持、选择或资源错误
func (c *printSelectionChecker) features(requested, supported []PrintSetting) error {
	index := make(map[xml.Name]PrintSetting)
	for _, setting := range supported {
		if setting.Kind == PrintSettingFeature {
			index[printCanonicalKey(setting.Name)] = setting
		}
	}
	for _, setting := range requested {
		if setting.Kind != PrintSettingFeature {
			continue
		}
		if err := c.step(); err != nil {
			return err
		}
		capability, exists := index[printCanonicalKey(setting.Name)]
		if !exists {
			return fmt.Errorf("%w: print Feature not declared by capabilities", ErrUnsupported)
		}
		if err := c.feature(setting, capability); err != nil {
			return err
		}
	}
	return nil
}

// feature 校验直接Option的选择数量及声明，递归处理同组子Feature
// 入参: requested 候选Feature, supported 能力Feature
// 返回: error 选择、约束或资源错误
func (c *printSelectionChecker) feature(requested, supported PrintSetting) error {
	selection, err := supported.Selection()
	if err != nil {
		return err
	}
	var options []PrintSetting
	byName := make(map[xml.Name][]PrintSetting)
	for _, setting := range supported.Children {
		if setting.Kind == PrintSettingOption {
			options = append(options, setting)
			key := printCanonicalKey(setting.Name)
			byName[key] = append(byName[key], setting)
		}
	}
	count, identities := 0, 0
	for _, requestedOption := range requested.Children {
		if requestedOption.Kind != PrintSettingOption {
			continue
		}
		count++
		candidates := options
		named := false
		reqKey := printCanonicalKey(requestedOption.Name)
		if requestedOption.Name != (xml.Name{}) && len(byName[reqKey]) > 0 {
			candidates, named = byName[reqKey], true
		}
		matched := false
		for _, candidate := range candidates {
			if err := c.step(); err != nil {
				return err
			}
			if candidate.Constraint != PrintConstraintUnknown && candidate.Constraint != PrintConstraintNone {
				continue
			}
			if !named && reqKey != printCanonicalKey(candidate.Name) && printScoredCount(requestedOption.Children) == 0 {
				continue
			}
			same, err := printMatchScoredExact(requestedOption.Children, candidate.Children, named, c.domains, nil, c.options, c.step, true)
			if err != nil {
				return err
			}
			if !same {
				continue
			}
			identity, err := candidate.Identity()
			if err != nil {
				return err
			}
			if identity {
				identities++
			}
			matched = true
			break
		}
		if !matched {
			return fmt.Errorf("%w: print Option not supported by current capabilities", ErrUnsupported)
		}
	}
	if len(options) != 0 && (count == 0 || selection == PrintSelectionOne && count != 1) {
		return fmt.Errorf("%w: print Feature selection count", ErrInvalid)
	}
	if identities > 0 && count > 1 {
		c.diagnostics = append(c.diagnostics, Diagnostic{Element: "Feature", Message: "identity print Option selected with other Options"})
	}
	return c.features(requested.Children, supported.Children)
}

// reserve 在纯内存校验阶段累计最小序列化字节下界并检查是否超出预算
// 入参: size 本次新增最小字节数
// 返回: error 字节预算超限错误
func (v *printModelValidator) reserve(size int64) error {
	if size > v.limit-v.bytes {
		return fmt.Errorf("%w: print settings byte budget", ErrLimit)
	}
	v.bytes += size
	return nil
}

// validateName 校验展开名称的本地名、命名空间URI合法性及字节预算
// 入参: name 待校验展开名称
// 返回: error 名称非法或预算超限错误
func (v *printModelValidator) validateName(name xml.Name) error {
	if int64(len(name.Space)) > v.limit-int64(len(name.Local)) {
		return fmt.Errorf("%w: print settings expanded name byte budget", ErrLimit)
	}
	if !xmlNCName(name.Local) || !xmlTextValid(name.Space) || name.Space == xmlnsNamespace || v.strictURI && name.Space != "" && !uriReference(name.Space) {
		return fmt.Errorf("%w: print settings expanded name", ErrInvalid)
	}
	return nil
}

// setting 按节点所属框架版本分派纯内存结构校验
// 入参: value 待校验设置元素, version 节点适用框架版本, depth 当前XML深度, nesting 各类型祖先嵌套层数
// 返回: PrintSetting 校验并深拷贝后的元素, error 结构、预算或取消错误
func (v *printModelValidator) setting(value PrintSetting, version uint32, depth int, nesting [len(printSettingNames)]uint8) (PrintSetting, error) {
	if version == 2 {
		return v.settingV2(value, depth, nesting)
	}
	return v.settingV1(value, depth, nesting)
}

// settingV1 按Print Schema v1语法规则纯内存校验设置节点及其子树
// 入参: value 待校验设置元素, depth 当前XML深度, nesting 各类型祖先嵌套层数
// 返回: PrintSetting 校验并深拷贝后的元素, error 结构、预算或取消错误
func (v *printModelValidator) settingV1(value PrintSetting, depth int, nesting [len(printSettingNames)]uint8) (PrintSetting, error) {
	if err := checkContext(v.options.context); err != nil {
		return PrintSetting{}, err
	}
	v.nodes++
	if v.nodes > v.options.Limits.MaxXMLNodes || depth > v.options.Limits.MaxXMLDepth {
		return PrintSetting{}, fmt.Errorf("%w: print settings XML complexity", ErrLimit)
	}
	if value.Kind == PrintSettingUnknown || int(value.Kind) >= len(printSettingNames) {
		return PrintSetting{}, fmt.Errorf("%w: print settings element kind", ErrInvalid)
	}
	if value.HasDefault || value.Default {
		return PrintSetting{}, fmt.Errorf("%w: print settings Option default requires version 2", ErrInvalid)
	}
	nesting[value.Kind]++
	if (v.capabilities || value.Kind == PrintSettingFeature) && nesting[value.Kind] > 10 {
		return PrintSetting{}, fmt.Errorf("%w: print settings element nesting", ErrInvalid)
	}
	local := printSettingNames[value.Kind]
	cost := int64(2*len(local) + 13)
	if value.Constraint != PrintConstraintUnknown {
		if !v.capabilities || value.Kind != PrintSettingOption || int(value.Constraint) >= len(printConstraintNames) {
			return PrintSetting{}, fmt.Errorf("%w: print settings Option constraint", ErrInvalid)
		}
		cost += int64(len(printConstraintNames[value.Constraint])) + 19
	}
	if value.Kind == PrintSettingValue {
		if value.Value == nil || value.Name != (xml.Name{}) || len(value.Children) != 0 {
			return PrintSetting{}, fmt.Errorf("%w: print settings Value structure", ErrInvalid)
		}
		validatedVal, err := validatePrintValueModelMode(value.Value, false, v.strictURI, v.options)
		if err != nil {
			return PrintSetting{}, err
		}
		cost += int64(len(validatedVal.Text)) + int64(len(validatedVal.Type.Local)) + 12
		if err := v.reserve(cost); err != nil {
			return PrintSetting{}, err
		}
		return PrintSetting{Kind: PrintSettingValue, Value: validatedVal}, nil
	}
	if value.Value != nil {
		return PrintSetting{}, fmt.Errorf("%w: value on print settings container", ErrInvalid)
	}
	if value.Name == (xml.Name{}) {
		if value.Kind != PrintSettingOption {
			return PrintSetting{}, fmt.Errorf("%w: missing print settings name", ErrInvalid)
		}
	} else {
		if value.Name.Space == "" {
			return PrintSetting{}, fmt.Errorf("%w: print settings keyword without namespace", ErrInvalid)
		}
		if err := v.validateName(value.Name); err != nil {
			return PrintSetting{}, err
		}
		cost += int64(len(value.Name.Local)) + 10
	}
	if err := v.reserve(cost); err != nil {
		return PrintSetting{}, err
	}
	out := PrintSetting{Kind: value.Kind, Name: value.Name, Constraint: value.Constraint}
	seen := make(map[xml.Name]bool, len(value.Children))
	values, choices := 0, 0
	for _, child := range value.Children {
		allowed := false
		switch value.Kind {
		case PrintSettingFeature:
			allowed = child.Kind == PrintSettingProperty || child.Kind == PrintSettingFeature || child.Kind == PrintSettingOption
		case PrintSettingOption:
			allowed = child.Kind == PrintSettingProperty || child.Kind == PrintSettingScoredProperty
		case PrintSettingProperty:
			allowed = child.Kind == PrintSettingValue || child.Kind == PrintSettingProperty
		case PrintSettingScoredProperty:
			allowed = child.Kind == PrintSettingValue || child.Kind == PrintSettingParameterRef || child.Kind == PrintSettingProperty || child.Kind == PrintSettingScoredProperty
		case PrintSettingParameterInit:
			allowed = child.Kind == PrintSettingValue
		case PrintSettingParameterDef:
			allowed = v.capabilities && child.Kind == PrintSettingProperty
		}
		if !allowed {
			return PrintSetting{}, fmt.Errorf("%w: %s child in print settings %s", ErrInvalid, child.Kind.String(), value.Kind.String())
		}
		parsed, err := v.settingV1(child, depth+1, nesting)
		if err != nil {
			return PrintSetting{}, err
		}
		if parsed.Kind != PrintSettingOption && parsed.Name != (xml.Name{}) {
			key := printCanonicalKey(parsed.Name)
			if seen[key] {
				return PrintSetting{}, fmt.Errorf("%w: duplicate print setting child {%s}%s", ErrInvalid, parsed.Name.Space, parsed.Name.Local)
			}
			seen[key] = true
		}
		if parsed.Kind == PrintSettingValue || parsed.Kind == PrintSettingParameterRef {
			values++
		}
		if parsed.Kind == PrintSettingFeature || parsed.Kind == PrintSettingOption {
			choices++
		}
		out.Children = append(out.Children, parsed)
	}
	valid := true
	switch out.Kind {
	case PrintSettingFeature:
		valid = choices > 0
	case PrintSettingProperty:
		valid = len(out.Children) > 0 && values <= 1
	case PrintSettingScoredProperty, PrintSettingParameterInit:
		valid = values == 1
	case PrintSettingParameterRef:
		valid = len(out.Children) == 0
	case PrintSettingParameterDef:
		valid = v.capabilities
	}
	if !valid {
		return PrintSetting{}, fmt.Errorf("%w: print settings %s child count", ErrInvalid, out.Kind.String())
	}
	if out.Kind == PrintSettingParameterDef {
		if err := validatePrintParameterDefaultQName(&out, v.strictURI); err != nil {
			return PrintSetting{}, err
		}
	}
	return out, nil
}

// settingV2 按Print Schema v2语法规则纯内存校验直接关键字节点、内联值、内联ParameterRef与属性约束
// 入参: value 待校验设置元素, depth 当前XML深度, nesting 各类型祖先嵌套层数
// 返回: PrintSetting 校验并深拷贝后的元素, error 结构、预算或取消错误
func (v *printModelValidator) settingV2(value PrintSetting, depth int, nesting [len(printSettingNames)]uint8) (PrintSetting, error) {
	if err := checkContext(v.options.context); err != nil {
		return PrintSetting{}, err
	}
	v.nodes++
	if v.nodes > v.options.Limits.MaxXMLNodes || depth > v.options.Limits.MaxXMLDepth {
		return PrintSetting{}, fmt.Errorf("%w: print settings XML complexity", ErrLimit)
	}
	if value.Kind == PrintSettingUnknown || int(value.Kind) >= len(printSettingNames) || value.Kind == PrintSettingValue {
		return PrintSetting{}, fmt.Errorf("%w: print settings v2 element kind", ErrInvalid)
	}
	if value.Value != nil {
		return PrintSetting{}, fmt.Errorf("%w: value on print settings container", ErrInvalid)
	}
	if (value.HasDefault || value.Default) && (!v.capabilities || value.Kind != PrintSettingOption) {
		return PrintSetting{}, fmt.Errorf("%w: print settings default requires capability Option", ErrInvalid)
	}
	if value.Constraint != PrintConstraintUnknown && (!v.capabilities || value.Kind != PrintSettingOption || int(value.Constraint) >= len(printConstraintNames)) {
		return PrintSetting{}, fmt.Errorf("%w: print settings Option constraint", ErrInvalid)
	}
	if value.Name.Space == "" {
		return PrintSetting{}, fmt.Errorf("%w: missing print settings v2 keyword name", ErrInvalid)
	}
	if printFrameworkSpace(value.Name.Space) && (printSettingKind(xml.Name{Space: printFrameworkNS, Local: value.Name.Local}) != PrintSettingUnknown || value.Name.Local == "PrintTicket" || value.Name.Local == "PrintCapabilities" || value.Name.Local == "PrintDeviceCapabilities") {
		return PrintSetting{}, fmt.Errorf("%w: print settings v2 framework wrapper element", ErrInvalid)
	}
	if err := v.validateName(value.Name); err != nil {
		return PrintSetting{}, err
	}
	nesting[value.Kind]++
	if (v.capabilities || value.Kind == PrintSettingFeature) && nesting[value.Kind] > 10 {
		return PrintSetting{}, fmt.Errorf("%w: print settings element nesting", ErrInvalid)
	}
	local := printSettingNames[value.Kind]
	cost := int64(2*len(value.Name.Local) + len(local) + 22)
	out := PrintSetting{Kind: value.Kind, Name: value.Name, Constraint: value.Constraint}
	if value.Kind == PrintSettingOption {
		if value.HasDefault || value.Default {
			out.HasDefault = true
			out.Default = value.Default
			cost += 20
		}
		if value.Constraint != PrintConstraintUnknown {
			cost += int64(len(printConstraintNames[value.Constraint])) + 24
		}
	}
	selectionIndex, valueIndex, refIndex := -1, -1, -1
	var selectionProp *PrintSetting
	for index, child := range value.Children {
		if v.capabilities && value.Kind == PrintSettingFeature && child.Kind == PrintSettingProperty && printFrameworkSpace(child.Name.Space) && child.Name.Local == "SelectionType" {
			if selectionIndex >= 0 {
				return PrintSetting{}, fmt.Errorf("%w: duplicate print settings SelectionType", ErrInvalid)
			}
			if child.Value != nil || child.Constraint != PrintConstraintUnknown || child.HasDefault || child.Default || len(child.Children) != 1 {
				return PrintSetting{}, fmt.Errorf("%w: print settings SelectionType structure", ErrInvalid)
			}
			if err := v.validateName(child.Name); err != nil {
				return PrintSetting{}, err
			}
			valChild := child.Children[0]
			if valChild.Kind != PrintSettingValue || valChild.Value == nil || valChild.Name != (xml.Name{}) || len(valChild.Children) != 0 || valChild.Constraint != PrintConstraintUnknown || valChild.HasDefault || valChild.Default {
				return PrintSetting{}, fmt.Errorf("%w: print settings SelectionType value structure", ErrInvalid)
			}
			validatedSel, err := validatePrintValueModel(valChild.Value, false, v.options)
			if err != nil {
				return PrintSetting{}, err
			}
			if validatedSel.Type != (xml.Name{Space: printValueNS, Local: "QName"}) || !printPublicKeywordSpace(validatedSel.QName.Space) || (validatedSel.QName.Local != "PickOne" && validatedSel.QName.Local != "PickMany") {
				return PrintSetting{}, fmt.Errorf("%w: print settings SelectionType value", ErrInvalid)
			}
			prop := PrintSetting{
				Kind: PrintSettingProperty,
				Name: xml.Name{Space: printFrameworkNS, Local: "SelectionType"},
				Children: []PrintSetting{{
					Kind:  PrintSettingValue,
					Value: validatedSel,
				}},
			}
			selectionProp = &prop
			cost += int64(len(valChild.Value.Text)) + int64(len(validatedSel.QName.Local)) + 26
			selectionIndex = index
			continue
		}
		if child.Kind == PrintSettingValue {
			if value.Kind != PrintSettingProperty && value.Kind != PrintSettingScoredProperty && value.Kind != PrintSettingParameterInit {
				return PrintSetting{}, fmt.Errorf("%w: print settings v2 Value child", ErrInvalid)
			}
			if valueIndex >= 0 || refIndex >= 0 {
				return PrintSetting{}, fmt.Errorf("%w: multiple print settings values", ErrInvalid)
			}
			valueIndex = index
		}
		if child.Kind == PrintSettingParameterRef {
			if value.Kind != PrintSettingScoredProperty {
				return PrintSetting{}, fmt.Errorf("%w: print settings v2 ParameterRef child", ErrInvalid)
			}
			if valueIndex >= 0 || refIndex >= 0 {
				return PrintSetting{}, fmt.Errorf("%w: multiple print settings values", ErrInvalid)
			}
			refIndex = index
		}
	}
	if err := v.reserve(cost); err != nil {
		return PrintSetting{}, err
	}
	seen := make(map[xml.Name]bool, len(value.Children))
	values, choices := 0, 0
	if selectionProp != nil {
		seen[printCanonicalKey(selectionProp.Name)] = true
		out.Children = append(out.Children, *selectionProp)
	}
	if refIndex >= 0 {
		refChild := value.Children[refIndex]
		if refChild.Name.Space == "" || len(refChild.Children) != 0 || refChild.Value != nil || refChild.Constraint != PrintConstraintUnknown || refChild.HasDefault || refChild.Default {
			return PrintSetting{}, fmt.Errorf("%w: print settings ParameterRef structure", ErrInvalid)
		}
		if err := v.validateName(refChild.Name); err != nil {
			return PrintSetting{}, err
		}
		if err := v.reserve(int64(len(refChild.Name.Local)) + 26); err != nil {
			return PrintSetting{}, err
		}
		values++
		out.Children = append(out.Children, PrintSetting{Kind: PrintSettingParameterRef, Name: refChild.Name})
	}
	if valueIndex >= 0 {
		valChild := value.Children[valueIndex]
		if valChild.Value == nil || valChild.Name != (xml.Name{}) || len(valChild.Children) != 0 || valChild.Constraint != PrintConstraintUnknown || valChild.HasDefault || valChild.Default {
			return PrintSetting{}, fmt.Errorf("%w: print settings Value structure", ErrInvalid)
		}
		validatedVal, err := validatePrintValueModelMode(valChild.Value, v.capabilities, v.strictURI, v.options)
		if err != nil {
			return PrintSetting{}, err
		}
		if err := v.reserve(int64(len(validatedVal.Text)) + int64(len(validatedVal.Type.Local)) + 12); err != nil {
			return PrintSetting{}, err
		}
		values++
		out.Children = append(out.Children, PrintSetting{Kind: PrintSettingValue, Value: validatedVal})
	}
	for index, child := range value.Children {
		if index == selectionIndex || index == valueIndex || index == refIndex {
			continue
		}
		allowed := false
		switch value.Kind {
		case PrintSettingFeature:
			allowed = child.Kind == PrintSettingProperty || child.Kind == PrintSettingFeature || child.Kind == PrintSettingOption
		case PrintSettingOption:
			allowed = child.Kind == PrintSettingProperty || child.Kind == PrintSettingScoredProperty
		case PrintSettingProperty:
			allowed = child.Kind == PrintSettingProperty
		case PrintSettingScoredProperty:
			allowed = child.Kind == PrintSettingProperty || child.Kind == PrintSettingScoredProperty
		case PrintSettingParameterDef:
			allowed = v.capabilities && child.Kind == PrintSettingProperty
		}
		if !allowed {
			return PrintSetting{}, fmt.Errorf("%w: %s child in print settings %s", ErrInvalid, child.Kind.String(), value.Kind.String())
		}
		parsed, err := v.settingV2(child, depth+1, nesting)
		if err != nil {
			return PrintSetting{}, err
		}
		if parsed.Kind != PrintSettingOption && parsed.Name != (xml.Name{}) {
			key := printCanonicalKey(parsed.Name)
			if seen[key] {
				return PrintSetting{}, fmt.Errorf("%w: duplicate print setting child {%s}%s", ErrInvalid, parsed.Name.Space, parsed.Name.Local)
			}
			seen[key] = true
		}
		if parsed.Kind == PrintSettingFeature || parsed.Kind == PrintSettingOption {
			choices++
		}
		out.Children = append(out.Children, parsed)
	}
	valid := true
	switch out.Kind {
	case PrintSettingFeature:
		valid = choices > 0
	case PrintSettingProperty:
		valid = len(out.Children) > 0 && values <= 1
	case PrintSettingScoredProperty, PrintSettingParameterInit:
		valid = values == 1
	case PrintSettingParameterRef:
		valid = len(out.Children) == 0
	case PrintSettingParameterDef:
		valid = v.capabilities
	}
	if !valid {
		return PrintSetting{}, fmt.Errorf("%w: print settings %s child count", ErrInvalid, out.Kind.String())
	}
	if out.Kind == PrintSettingParameterDef {
		if err := validatePrintParameterDefaultQName(&out, v.strictURI); err != nil {
			return PrintSetting{}, err
		}
	}
	return out, nil
}

// resolveRootMutexGroups 在根级规范化前按完整异名互斥表与printPrefixFamily同族规则消解多作用域Feature冲突，避免同时产出互斥或前缀冲突设置
// 入参: requestedElements 票据根元素, capElements 能力根元素, paramValues 票据参数初值映射
// 返回: map[xml.Name]bool 需跳过规范化与默认补全的能力Feature规范键集合
func (n *printNormalizer) resolveRootMutexGroups(requestedElements, capElements []PrintSetting, paramValues map[xml.Name]*PrintValue) map[xml.Name]bool {
	skip := make(map[xml.Name]bool)
	capOrder := make(map[xml.Name]int)
	capFeats := make(map[xml.Name]PrintSetting)
	var capKeys []xml.Name
	for index, element := range capElements {
		if element.Kind != PrintSettingFeature {
			continue
		}
		if n.options.Scope != PrintScopeUnknown {
			scope := printKeywordScope(element.Name)
			if scope != PrintScopeUnknown && scope < n.options.Scope {
				continue
			}
		}
		key := printCanonicalKey(element.Name)
		capOrder[key] = index
		capFeats[key] = element
		capKeys = append(capKeys, key)
	}
	reqFeats := make(map[xml.Name]PrintSetting)
	for _, element := range requestedElements {
		if element.Kind == PrintSettingFeature {
			reqFeats[printCanonicalKey(element.Name)] = element
		}
	}
	groups := printBuildMutexKeyGroups(capKeys, capFeats, printMutexFeatureGroups)
	for _, group := range groups {
		var presentCaps []xml.Name
		for _, key := range group {
			if !skip[key] {
				if _, ok := capFeats[key]; ok {
					presentCaps = append(presentCaps, key)
				}
			}
		}
		if len(presentCaps) < 2 {
			continue
		}
		var presentReqs []xml.Name
		for _, key := range presentCaps {
			if _, ok := reqFeats[key]; ok {
				presentReqs = append(presentReqs, key)
			}
		}
		var winner xml.Name
		if len(presentReqs) == 0 {
			winner = presentCaps[0]
			for _, key := range presentCaps[1:] {
				if capOrder[key] < capOrder[winner] {
					winner = key
				}
			}
		} else if len(presentReqs) == 1 {
			winner = presentReqs[0]
		} else {
			winner = presentReqs[0]
			for _, key := range presentReqs[1:] {
				if n.preferMutexFeature(key, winner, reqFeats, paramValues, capOrder) {
					winner = key
				}
			}
			for _, key := range presentReqs {
				if key != winner {
					n.addDiagnostic("Feature", "name", fmt.Sprintf("conflicting print Feature %s removed in favor of %s", key.Local, winner.Local))
				}
			}
		}
		for _, key := range presentCaps {
			if key != winner {
				skip[key] = true
			}
		}
	}
	return skip
}

// preferMutexFeature 比较两个同时请求的互斥Feature优先级，依次按增量来源、非恒等有效值、更具体作用域与能力声明顺序决出胜者
// 入参: candidate 候选键, current 当前胜出键, reqFeats 请求Feature索引, paramValues 票据参数初值映射, capOrder 能力声明序号
// 返回: bool 候选键是否优于当前胜出键
func (n *printNormalizer) preferMutexFeature(candidate, current xml.Name, reqFeats map[xml.Name]PrintSetting, paramValues map[xml.Name]*PrintValue, capOrder map[xml.Name]int) bool {
	candDelta, currDelta := n.deltaFeats[candidate], n.deltaFeats[current]
	if candDelta != currDelta {
		return candDelta
	}
	candNoOp := printMutexFeatureNoOp(reqFeats[candidate], paramValues)
	currNoOp := printMutexFeatureNoOp(reqFeats[current], paramValues)
	if candNoOp != currNoOp {
		return !candNoOp
	}
	candScope, currScope := printKeywordScope(candidate), printKeywordScope(current)
	if candScope != currScope {
		return candScope > currScope
	}
	return capOrder[candidate] < capOrder[current]
}

// addDiagnostic 记录一条规范化过程中的非致命修正诊断
// 入参: element 元素名称, attribute 属性名称, message 诊断消息
func (n *printNormalizer) addDiagnostic(element, attribute, message string) {
	n.diagnostics = append(n.diagnostics, Diagnostic{Element: element, Attribute: attribute, Message: message})
}

// step 在选项比较前检查取消状态与比较预算
// 返回: error 取消或预算超限错误
func (n *printNormalizer) step() error {
	if err := checkContext(n.options.context); err != nil {
		return err
	}
	if n.remaining == 0 {
		return fmt.Errorf("%w: print Option comparison budget", ErrLimit)
	}
	n.remaining--
	return nil
}

// featurePriority 返回根级Feature的冲突消解优先级，delta显式声明最高，base次之，默认补全最低
// 入参: key Feature规范化展开名
// 返回: int 优先级数值
func (n *printNormalizer) featurePriority(key xml.Name) int {
	if n.deltaFeats[key] {
		return 2
	}
	if n.reqFeats[key] {
		return 1
	}
	return 0
}

// resolveCrossFeatureConflicts 消解Booklet与OneSided、NUp、Poster、PageForceFrontSide及连续作业拼版与DocumentCollate=Uncollated等跨Feature冲突并记录诊断
// 入参: features 已规范化的根级Feature列表, capElements 能力根元素, paramValues 已规范化及默认补全的参数值映射
// 返回: []PrintSetting 冲突消解后的根级Feature列表
func (n *printNormalizer) resolveCrossFeatureConflicts(features, capElements []PrintSetting, paramValues map[xml.Name]*PrintValue) []PrintSetting {
	capByKey := make(map[xml.Name]PrintSetting)
	for _, el := range capElements {
		if el.Kind == PrintSettingFeature {
			capByKey[printCanonicalKey(el.Name)] = el
		}
	}
	findIdx := func(locals ...string) int {
		for idx, feat := range features {
			if feat.Kind != PrintSettingFeature || !printPublicKeywordSpace(feat.Name.Space) {
				continue
			}
			for _, local := range locals {
				if feat.Name.Local == local {
					return idx
				}
			}
		}
		return -1
	}
	removed := make([]bool, len(features))
	replaceOrDrop := func(idx int, opt *PrintSetting, msg string) {
		n.addDiagnostic("Feature", "name", msg)
		if opt == nil {
			removed[idx] = true
			return
		}
		var kept []PrintSetting
		kept = append(kept, printTicketOptionFromCapability(*opt))
		for _, child := range features[idx].Children {
			if child.Kind != PrintSettingOption {
				kept = append(kept, child)
			}
		}
		features[idx].Children = kept
	}
	findCapOption := func(feat PrintSetting, pred func(PrintSetting) bool) *PrintSetting {
		capFeat, ok := capByKey[printCanonicalKey(feat.Name)]
		if !ok {
			return nil
		}
		for _, child := range capFeat.Children {
			if child.Kind == PrintSettingOption && printOptionUnconstrained(child) && pred(child) {
				copyOpt := child
				return &copyOpt
			}
		}
		return nil
	}
	hasOptionKeyword := func(idx int, local string) bool {
		if idx < 0 || removed[idx] {
			return false
		}
		for _, child := range features[idx].Children {
			if child.Kind == PrintSettingOption && printPublicKeywordSpace(child.Name.Space) && child.Name.Local == local {
				return true
			}
		}
		return false
	}
	isBooklet := func(idx int) bool {
		return hasOptionKeyword(idx, "Booklet")
	}
	activeNUp := func(idx int) bool {
		if idx < 0 || removed[idx] {
			return false
		}
		for _, child := range features[idx].Children {
			if child.Kind == PrintSettingOption && printOptionScoredInt(child, "PagesPerSheet", paramValues, n.options.MaxNumericDigits) > 1 {
				return true
			}
		}
		return false
	}
	activePoster := func(idx int) bool {
		if idx < 0 || removed[idx] {
			return false
		}
		for _, child := range features[idx].Children {
			if child.Kind == PrintSettingOption && printOptionScoredInt(child, "SheetsPerPage", paramValues, n.options.MaxNumericDigits) > 1 {
				return true
			}
		}
		return false
	}
	isOneSided := func(idx int) bool {
		return hasOptionKeyword(idx, "OneSided")
	}
	dropBooklet := func(bindIdx int, rival string) {
		fallback := findCapOption(features[bindIdx], func(o PrintSetting) bool {
			return printPublicKeywordSpace(o.Name.Space) && o.Name.Local == "None"
		})
		if fallback == nil {
			fallback = findCapOption(features[bindIdx], func(o PrintSetting) bool {
				return !printPublicKeywordSpace(o.Name.Space) || o.Name.Local != "Booklet"
			})
		}
		replaceOrDrop(bindIdx, fallback, fmt.Sprintf("conflicting print Feature %s Booklet resolved in favor of %s", features[bindIdx].Name.Local, rival))
	}
	dropNUp := func(nupIdx int, rival string) {
		fallback := findCapOption(features[nupIdx], func(o PrintSetting) bool {
			return printOptionScoredInt(o, "PagesPerSheet", paramValues, n.options.MaxNumericDigits) == 1
		})
		replaceOrDrop(nupIdx, fallback, fmt.Sprintf("conflicting print Feature %s resolved in favor of %s", features[nupIdx].Name.Local, rival))
	}
	dropPoster := func(posterIdx int, rival string) {
		fallback := findCapOption(features[posterIdx], func(o PrintSetting) bool {
			return printOptionScoredInt(o, "SheetsPerPage", paramValues, n.options.MaxNumericDigits) == 1
		})
		replaceOrDrop(posterIdx, fallback, fmt.Sprintf("conflicting print Feature %s resolved in favor of %s", features[posterIdx].Name.Local, rival))
	}
	dropKeywordOption := func(idx int, fallbackLocal, rival string) {
		fallback := findCapOption(features[idx], func(o PrintSetting) bool {
			return printPublicKeywordSpace(o.Name.Space) && o.Name.Local == fallbackLocal
		})
		replaceOrDrop(idx, fallback, fmt.Sprintf("conflicting print Feature %s resolved in favor of %s", features[idx].Name.Local, rival))
	}
	bindIdx := findIdx("JobBindAllDocuments", "DocumentBinding")
	nupIdx := findIdx("JobNUpAllDocumentsContiguously", "DocumentNUp")
	posterIdx := findIdx("PagePoster")
	duplexIdx := findIdx("JobDuplexAllDocumentsContiguously", "DocumentDuplex")
	forceIdx := findIdx("PageForceFrontSide")
	var bookletTwoSided *PrintSetting
	if isBooklet(bindIdx) && isOneSided(duplexIdx) {
		bookletTwoSided = findCapOption(features[duplexIdx], func(o PrintSetting) bool {
			return printPublicKeywordSpace(o.Name.Space) && o.Name.Local == "TwoSidedShortEdge"
		})
		if bookletTwoSided == nil {
			bookletTwoSided = findCapOption(features[duplexIdx], func(o PrintSetting) bool {
				return printPublicKeywordSpace(o.Name.Space) && o.Name.Local == "TwoSidedLongEdge"
			})
		}
		if bookletTwoSided == nil || n.featurePriority(printCanonicalKey(features[duplexIdx].Name)) > n.featurePriority(printCanonicalKey(features[bindIdx].Name)) {
			dropBooklet(bindIdx, features[duplexIdx].Name.Local)
		}
	}
	if isBooklet(bindIdx) && activeNUp(nupIdx) {
		if n.featurePriority(printCanonicalKey(features[nupIdx].Name)) > n.featurePriority(printCanonicalKey(features[bindIdx].Name)) {
			dropBooklet(bindIdx, features[nupIdx].Name.Local)
		} else {
			dropNUp(nupIdx, features[bindIdx].Name.Local)
		}
	}
	if isBooklet(bindIdx) && activePoster(posterIdx) {
		if n.featurePriority(printCanonicalKey(features[posterIdx].Name)) > n.featurePriority(printCanonicalKey(features[bindIdx].Name)) {
			dropBooklet(bindIdx, features[posterIdx].Name.Local)
		} else {
			dropPoster(posterIdx, features[bindIdx].Name.Local)
		}
	}
	if isBooklet(bindIdx) && hasOptionKeyword(forceIdx, "ForceFrontSide") {
		if n.featurePriority(printCanonicalKey(features[forceIdx].Name)) > n.featurePriority(printCanonicalKey(features[bindIdx].Name)) {
			dropBooklet(bindIdx, features[forceIdx].Name.Local)
		} else {
			dropKeywordOption(forceIdx, "None", features[bindIdx].Name.Local)
		}
	}
	if isBooklet(bindIdx) && isOneSided(duplexIdx) && bookletTwoSided != nil {
		replaceOrDrop(duplexIdx, bookletTwoSided, fmt.Sprintf("conflicting print Feature %s OneSided upgraded for Booklet", features[duplexIdx].Name.Local))
	}
	if activeNUp(nupIdx) && activePoster(posterIdx) {
		if n.featurePriority(printCanonicalKey(features[posterIdx].Name)) > n.featurePriority(printCanonicalKey(features[nupIdx].Name)) {
			dropNUp(nupIdx, features[posterIdx].Name.Local)
		} else {
			dropPoster(posterIdx, features[nupIdx].Name.Local)
		}
	}
	jobNUpIdx := findIdx("JobNUpAllDocumentsContiguously")
	jobDuplexIdx := findIdx("JobDuplexAllDocumentsContiguously")
	docCollateIdx := findIdx("DocumentCollate")
	if hasOptionKeyword(docCollateIdx, "Uncollated") && activeNUp(jobNUpIdx) {
		if n.featurePriority(printCanonicalKey(features[docCollateIdx].Name)) > n.featurePriority(printCanonicalKey(features[jobNUpIdx].Name)) {
			dropNUp(jobNUpIdx, features[docCollateIdx].Name.Local)
		} else {
			dropKeywordOption(docCollateIdx, "Collated", features[jobNUpIdx].Name.Local)
		}
	}
	if hasOptionKeyword(docCollateIdx, "Uncollated") && jobDuplexIdx >= 0 && !removed[jobDuplexIdx] && !isOneSided(jobDuplexIdx) {
		if n.featurePriority(printCanonicalKey(features[docCollateIdx].Name)) > n.featurePriority(printCanonicalKey(features[jobDuplexIdx].Name)) {
			dropKeywordOption(jobDuplexIdx, "OneSided", features[docCollateIdx].Name.Local)
		} else {
			dropKeywordOption(docCollateIdx, "Collated", features[jobDuplexIdx].Name.Local)
		}
	}
	result := make([]PrintSetting, 0, len(features))
	for idx, feat := range features {
		if !removed[idx] {
			result = append(result, feat)
		}
	}
	return result
}

// normalizeFeatureList 在同一父级层级规范化Feature集合，移除未声明项、透传白名单私有Feature、执行互斥跳过并对缺失项执行Defaulting
// 入参: requestedElements 票据当前层级元素, capElements 能力当前层级元素, paramInits 票据参数初值节点映射, paramValues 票据参数初值映射, isRoot 是否位于文档根层级, skipCaps 需跳过的能力Feature规范键集合
// 返回: []PrintSetting 规范化后的Feature列表, error 预算或取消错误
func (n *printNormalizer) normalizeFeatureList(requestedElements, capElements []PrintSetting, paramInits map[xml.Name]PrintSetting, paramValues map[xml.Name]*PrintValue, isRoot bool, skipCaps map[xml.Name]bool) ([]PrintSetting, error) {
	capByKey := make(map[xml.Name]PrintSetting)
	var capKeys []xml.Name
	capOrder := make(map[xml.Name]int)
	for index, element := range capElements {
		if element.Kind == PrintSettingFeature {
			key := printCanonicalKey(element.Name)
			capByKey[key] = element
			capOrder[key] = index
			capKeys = append(capKeys, key)
		}
	}
	reqByKey := make(map[xml.Name]PrintSetting)
	var preserved []PrintSetting
	for _, element := range requestedElements {
		if element.Kind != PrintSettingFeature {
			continue
		}
		key := printCanonicalKey(element.Name)
		if _, exists := capByKey[key]; !exists {
			if n.preserveNS[element.Name.Space] {
				preserved = append(preserved, printCloneSetting(element))
				continue
			}
			n.addDiagnostic("Feature", "name", fmt.Sprintf("unsupported print Feature %s removed", element.Name.Local))
			continue
		}
		reqByKey[key] = element
	}
	if !isRoot && len(capKeys) >= 2 {
		subSkip := make(map[xml.Name]bool)
		for _, group := range printBuildMutexKeyGroups(capKeys, capByKey, nil) {
			var presentReqs []xml.Name
			for _, key := range group {
				if _, ok := reqByKey[key]; ok {
					presentReqs = append(presentReqs, key)
				}
			}
			winner := group[0]
			if len(presentReqs) == 1 {
				winner = presentReqs[0]
			} else if len(presentReqs) > 1 {
				winner = presentReqs[0]
				for _, key := range presentReqs[1:] {
					if printKeywordScope(key) > printKeywordScope(winner) || printKeywordScope(key) == printKeywordScope(winner) && capOrder[key] < capOrder[winner] {
						winner = key
					}
				}
				for _, key := range presentReqs {
					if key != winner {
						n.addDiagnostic("Feature", "name", fmt.Sprintf("conflicting print Feature %s removed in favor of %s", key.Local, winner.Local))
					}
				}
			} else {
				for _, key := range group[1:] {
					if capOrder[key] < capOrder[winner] {
						winner = key
					}
				}
			}
			for _, key := range group {
				if key != winner {
					subSkip[key] = true
				}
			}
		}
		if len(subSkip) > 0 {
			skipCaps = subSkip
		}
	}
	var result []PrintSetting
	usedKeys := make(map[xml.Name]bool)
	usedFamilies := make(map[printPrefixKey]xml.Name)
	for _, capFeat := range capElements {
		if capFeat.Kind != PrintSettingFeature {
			continue
		}
		if err := checkContext(n.options.context); err != nil {
			return nil, err
		}
		if isRoot && n.options.Scope != PrintScopeUnknown {
			scope := printKeywordScope(capFeat.Name)
			if scope != PrintScopeUnknown && scope < n.options.Scope {
				continue
			}
		}
		key := printCanonicalKey(capFeat.Name)
		if skipCaps[key] {
			continue
		}
		reqFeat, present := reqByKey[key]
		var reqPtr *PrintSetting
		if present {
			reqPtr = &reqFeat
		}
		normalized, ok, err := n.normalizeFeature(reqPtr, capFeat, paramInits, paramValues)
		if err != nil {
			return nil, err
		}
		if ok {
			result = append(result, normalized)
			normKey := printCanonicalKey(normalized.Name)
			usedKeys[normKey] = true
			if familyKey, _, hasFamily := printPrefixFamily(normalized); hasFamily {
				usedFamilies[familyKey] = normKey
			}
		}
	}
	for _, kept := range preserved {
		key := printCanonicalKey(kept.Name)
		if usedKeys[key] {
			continue
		}
		if familyKey, _, hasFamily := printPrefixFamily(kept); hasFamily {
			if prev, exists := usedFamilies[familyKey]; exists && prev != key {
				continue
			}
			usedFamilies[familyKey] = key
		}
		usedKeys[key] = true
		result = append(result, kept)
	}
	return result, nil
}

// normalizeFeature 规范化单个Feature及其直接Option和子Feature，支持参数化补全、内联参数裁剪、约束就近评分与PickMany恒等消解
// 入参: requested 票据中的Feature指针，缺失时为nil, capability 设备能力中的Feature, paramInits 票据参数初值节点映射, paramValues 票据参数初值映射
// 返回: PrintSetting 规范化Feature, bool 是否生成有效Feature, error 预算或取消错误
func (n *printNormalizer) normalizeFeature(requested *PrintSetting, capability PrintSetting, paramInits map[xml.Name]PrintSetting, paramValues map[xml.Name]*PrintValue) (PrintSetting, bool, error) {
	selection, err := capability.Selection()
	if err != nil {
		return PrintSetting{}, false, err
	}
	var allOptions []PrintSetting
	var unconstrained []PrintSetting
	unconstrainedNames := make(map[xml.Name]bool)
	constrainedNames := make(map[xml.Name]bool)
	for _, child := range capability.Children {
		if child.Kind != PrintSettingOption {
			continue
		}
		allOptions = append(allOptions, child)
		if child.Constraint == PrintConstraintUnknown || child.Constraint == PrintConstraintNone {
			unconstrained = append(unconstrained, child)
			if child.Name != (xml.Name{}) {
				unconstrainedNames[printCanonicalKey(child.Name)] = true
			}
		} else if child.Name != (xml.Name{}) {
			constrainedNames[printCanonicalKey(child.Name)] = true
		}
	}
	defaultIndex := -1
	for index := range unconstrained {
		if unconstrained[index].Default {
			defaultIndex = index
			break
		}
	}
	if defaultIndex < 0 && len(unconstrained) > 0 {
		defaultIndex = 0
	}
	var selectedOptions []PrintSetting
	var selectedCaps []PrintSetting
	selectDefaultOptions := func() {
		if selection == PrintSelectionMany {
			for _, candidate := range unconstrained {
				if candidate.Default {
					selectedOptions = append(selectedOptions, printTicketOptionFromCapability(candidate))
					selectedCaps = append(selectedCaps, candidate)
				}
			}
			if len(selectedOptions) > 0 {
				return
			}
		}
		selectedOptions = append(selectedOptions, printTicketOptionFromCapability(unconstrained[defaultIndex]))
		selectedCaps = append(selectedCaps, unconstrained[defaultIndex])
	}
	if requested == nil {
		if len(allOptions) > 0 {
			if defaultIndex < 0 {
				return PrintSetting{}, false, nil
			}
			selectDefaultOptions()
		}
		var children []PrintSetting
		children = append(children, selectedOptions...)
		suppressSub, _ := printFeatureSuppressesSubFeatures(capability.Name, selectedOptions, false)
		if !suppressSub {
			subFeatures, err := n.normalizeFeatureList(nil, capability.Children, paramInits, paramValues, false, nil)
			if err != nil {
				return PrintSetting{}, false, err
			}
			children = append(children, subFeatures...)
		}
		if len(children) == 0 {
			return PrintSetting{}, false, nil
		}
		return PrintSetting{Kind: PrintSettingFeature, Name: capability.Name, Children: children}, true, nil
	}
	var reqOptions []PrintSetting
	var reqProps []PrintSetting
	hasRequestedSub := false
	for _, child := range requested.Children {
		if child.Kind == PrintSettingOption {
			reqOptions = append(reqOptions, child)
		} else if child.Kind == PrintSettingProperty {
			reqProps = append(reqProps, child)
		} else if child.Kind == PrintSettingFeature {
			hasRequestedSub = true
		}
	}
	if len(allOptions) > 0 {
		if defaultIndex < 0 {
			n.addDiagnostic("Feature", "name", fmt.Sprintf("all options for print Feature %s are constrained", capability.Name.Local))
			return PrintSetting{}, false, nil
		}
		if len(reqOptions) == 0 {
			selectDefaultOptions()
		} else {
			if selection == PrintSelectionOne && len(reqOptions) > 1 {
				n.addDiagnostic("Feature", "name", fmt.Sprintf("multiple options on PickOne print Feature %s resolved", capability.Name.Local))
				chosenReq := reqOptions[0]
				picked := false
				for _, candidateReq := range reqOptions {
					if candidateReq.Name != (xml.Name{}) && constrainedNames[printCanonicalKey(candidateReq.Name)] && !unconstrainedNames[printCanonicalKey(candidateReq.Name)] {
						continue
					}
					matchedIndex, err := n.matchExactOption(candidateReq, unconstrained, paramValues)
					if err != nil {
						return PrintSetting{}, false, err
					}
					if matchedIndex >= 0 {
						chosenReq, picked = candidateReq, true
						break
					}
				}
				if !picked {
					for _, candidateReq := range reqOptions {
						if candidateReq.Name != (xml.Name{}) && constrainedNames[printCanonicalKey(candidateReq.Name)] && !unconstrainedNames[printCanonicalKey(candidateReq.Name)] {
							continue
						}
						if _, matchedIndex, ok, err := n.normalizeParameterizedOption(candidateReq, unconstrained, paramValues, false); err != nil {
							return PrintSetting{}, false, err
						} else if ok && matchedIndex >= 0 {
							chosenReq = candidateReq
							break
						}
					}
				}
				reqOptions = []PrintSetting{chosenReq}
			}
			selectedIndices := make(map[int]bool)
			for _, reqOpt := range reqOptions {
				reqConstrainedNamed := reqOpt.Name != (xml.Name{}) && constrainedNames[printCanonicalKey(reqOpt.Name)] && !unconstrainedNames[printCanonicalKey(reqOpt.Name)]
				if !reqConstrainedNamed {
					matchedIndex, err := n.matchExactOption(reqOpt, unconstrained, paramValues)
					if err != nil {
						return PrintSetting{}, false, err
					}
					if matchedIndex >= 0 {
						if selectedIndices[matchedIndex] {
							continue
						}
						selectedIndices[matchedIndex] = true
						kept := printCompleteOptionFromCapability(reqOpt, unconstrained[matchedIndex])
						selectedOptions = append(selectedOptions, kept)
						selectedCaps = append(selectedCaps, unconstrained[matchedIndex])
						continue
					}
					clampedOpt, clampedIndex, clampedOK, err := n.normalizeParameterizedOption(reqOpt, unconstrained, paramValues, true)
					if err != nil {
						return PrintSetting{}, false, err
					}
					if clampedOK && clampedIndex >= 0 {
						if selectedIndices[clampedIndex] {
							continue
						}
						selectedIndices[clampedIndex] = true
						selectedOptions = append(selectedOptions, clampedOpt)
						selectedCaps = append(selectedCaps, unconstrained[clampedIndex])
						continue
					}
				}
				scoringOpt := reqOpt
				if reqOpt.Name != (xml.Name{}) {
					reqKey := printCanonicalKey(reqOpt.Name)
					for _, capOpt := range allOptions {
						if printCanonicalKey(capOpt.Name) == reqKey && printScoredCount(capOpt.Children) > 0 {
							scoringOpt = printCompleteOptionFromCapability(reqOpt, capOpt)
							break
						}
					}
					if printScoredCount(scoringOpt.Children) == 0 && printPublicKeywordSpace(capability.Name.Space) && capability.Name.Local == "PageMediaSize" && printPublicKeywordSpace(reqOpt.Name.Space) {
						if dims, ok := printMediaSizes[reqOpt.Name.Local]; ok && dims[0] > 0 && dims[1] > 0 {
							scoringOpt = printTicketOptionFromCapability(reqOpt)
							scoringOpt.Children = append(scoringOpt.Children, printBuildIntScored("MediaSizeWidth", int64(dims[0])), printBuildIntScored("MediaSizeHeight", int64(dims[1])))
						}
					}
				}
				bestIndex, err := n.bestOption(scoringOpt, unconstrained, paramValues)
				if err != nil {
					return PrintSetting{}, false, err
				}
				chosenIndex := defaultIndex
				if bestIndex >= 0 {
					chosenIndex = bestIndex
				}
				chosen := unconstrained[chosenIndex]
				n.addDiagnostic("Option", "name", fmt.Sprintf("print Option %s on Feature %s replaced by %s", reqOpt.Name.Local, capability.Name.Local, chosen.Name.Local))
				if selectedIndices[chosenIndex] {
					continue
				}
				selectedIndices[chosenIndex] = true
				n.backfillParameterRefs(scoringOpt.Children, chosen.Children, paramInits, paramValues)
				selectedOptions = append(selectedOptions, printTicketOptionFromCapability(chosen))
				selectedCaps = append(selectedCaps, chosen)
			}
			if selection == PrintSelectionMany && len(selectedOptions) > 1 {
				hasIdentity, hasNonIdentity := false, false
				identities := make([]bool, len(selectedCaps))
				for index, capOpt := range selectedCaps {
					isID, err := capOpt.Identity()
					if err != nil {
						return PrintSetting{}, false, err
					}
					identities[index] = isID
					if isID {
						hasIdentity = true
					} else {
						hasNonIdentity = true
					}
				}
				if hasIdentity && hasNonIdentity {
					filtered := make([]PrintSetting, 0, len(selectedOptions))
					for index, opt := range selectedOptions {
						if identities[index] {
							n.addDiagnostic("Option", "name", fmt.Sprintf("identity print Option %s removed when combined with other Options on Feature %s", opt.Name.Local, capability.Name.Local))
							continue
						}
						filtered = append(filtered, opt)
					}
					selectedOptions = filtered
				}
			}
		}
	} else if len(reqOptions) > 0 {
		n.addDiagnostic("Option", "name", fmt.Sprintf("unsupported options on container print Feature %s removed", capability.Name.Local))
	}
	var children []PrintSetting
	children = append(children, selectedOptions...)
	suppressSub, dropReqSub := printFeatureSuppressesSubFeatures(capability.Name, selectedOptions, hasRequestedSub)
	var subFeatures []PrintSetting
	if suppressSub {
		if dropReqSub && hasRequestedSub {
			n.addDiagnostic("Feature", "name", fmt.Sprintf("incompatible subfeatures removed for print Feature %s", capability.Name.Local))
		}
	} else {
		subFeatures, err = n.normalizeFeatureList(requested.Children, capability.Children, paramInits, paramValues, false, nil)
		if err != nil {
			return PrintSetting{}, false, err
		}
		children = append(children, subFeatures...)
	}
	if len(children) == 0 {
		return PrintSetting{}, false, nil
	}
	usedPropKeys := make(map[xml.Name]bool, len(subFeatures))
	for _, sub := range subFeatures {
		usedPropKeys[printCanonicalKey(sub.Name)] = true
	}
	for _, prop := range reqProps {
		if !usedPropKeys[printCanonicalKey(prop.Name)] {
			children = append(children, printCloneSetting(prop))
		}
	}
	return PrintSetting{Kind: PrintSettingFeature, Name: capability.Name, Children: children}, true, nil
}

// backfillParameterRefs 在被约束或不支持选项回退至含ParameterRef的能力选项时，将原目标ScoredProperty值回填进参数初值表
// 入参: sourceChildren 原请求补齐后的子元素, targetChildren 选中能力选项的子元素, paramInits 参数初值节点映射, paramValues 参数初值映射
func (n *printNormalizer) backfillParameterRefs(sourceChildren, targetChildren []PrintSetting, paramInits map[xml.Name]PrintSetting, paramValues map[xml.Name]*PrintValue) {
	sourceByKey := make(map[xml.Name]PrintSetting)
	for _, child := range sourceChildren {
		if child.Kind == PrintSettingScoredProperty {
			sourceByKey[printCanonicalKey(child.Name)] = child
		}
	}
	for _, target := range targetChildren {
		if target.Kind != PrintSettingScoredProperty {
			continue
		}
		source, exists := sourceByKey[printCanonicalKey(target.Name)]
		if !exists {
			continue
		}
		_, capRef := printScoredValue(target.Children)
		if capRef != (xml.Name{}) {
			refKey := printCanonicalKey(capRef)
			if domain := n.domains[refKey]; domain != nil {
				srcVal, srcRef := printScoredValue(source.Children)
				if srcRef != (xml.Name{}) {
					srcVal = paramValues[printCanonicalKey(srcRef)]
				}
				if srcVal != nil {
					if normalized, _, ok, err := n.clampValueForDomain(*srcVal, domain); err == nil && ok {
						valCopy := normalized
						paramInits[refKey] = PrintSetting{
							Kind:     PrintSettingParameterInit,
							Name:     capRef,
							Children: []PrintSetting{{Kind: PrintSettingValue, Value: &valCopy}},
						}
						paramValues[refKey] = &valCopy
					}
				}
			}
		}
		n.backfillParameterRefs(source.Children, target.Children, paramInits, paramValues)
	}
}

// normalizeParameterizedOption 尝试将请求Option内联超界或未对齐的参数化ScoredProperty按对应ParameterDef裁剪量化以匹配未受约束候选
// 入参: reqOpt 请求Option, candidates 未受约束候选列表, paramValues 票据参数初值映射, emitDiag 是否记录修正诊断
// 返回: PrintSetting 裁剪补全后的票据Option, int 匹配候选下标, bool 是否匹配成功, error 预算或取消错误
func (n *printNormalizer) normalizeParameterizedOption(reqOpt PrintSetting, candidates []PrintSetting, paramValues map[xml.Name]*PrintValue, emitDiag bool) (PrintSetting, int, bool, error) {
	if printScoredCount(reqOpt.Children) == 0 {
		return PrintSetting{}, -1, false, nil
	}
	reqKey := printCanonicalKey(reqOpt.Name)
	hasNamed := false
	if reqOpt.Name != (xml.Name{}) {
		for _, cand := range candidates {
			if printCanonicalKey(cand.Name) == reqKey {
				hasNamed = true
				break
			}
		}
	}
	for index, cand := range candidates {
		if err := n.step(); err != nil {
			return PrintSetting{}, -1, false, err
		}
		sameName := reqOpt.Name != (xml.Name{}) && printCanonicalKey(cand.Name) == reqKey
		if hasNamed && !sameName {
			continue
		}
		cloned := printTicketOptionFromCapability(reqOpt)
		if cand.Name != (xml.Name{}) {
			cloned.Name = cand.Name
		}
		clampedChildren, changed, ok, err := n.normalizeParameterizedScored(cloned.Children, cand.Children, sameName, paramValues, emitDiag)
		if err != nil {
			return PrintSetting{}, -1, false, err
		}
		if ok && changed {
			cloned.Children = printMergeMissingScored(clampedChildren, cand.Children)
			return cloned, index, true, nil
		}
	}
	return PrintSetting{}, -1, false, nil
}

// normalizeParameterizedScored 递归校验并对参数化ScoredProperty的内联超界数值执行ParameterDef域内裁剪量化
// 入参: reqChildren 请求子元素, capChildren 能力子元素, subset 是否允许省略描述, paramValues 票据参数初值映射, emitDiag 是否记录诊断
// 返回: []PrintSetting 规范化后的子元素, bool 是否执行过参数裁剪量化, bool 是否完整匹配候选结构, error 预算或取消错误
func (n *printNormalizer) normalizeParameterizedScored(reqChildren, capChildren []PrintSetting, subset bool, paramValues map[xml.Name]*PrintValue, emitDiag bool) ([]PrintSetting, bool, bool, error) {
	if !subset && printScoredCount(reqChildren) != printScoredCount(capChildren) {
		return nil, false, false, nil
	}
	capByKey := make(map[xml.Name]PrintSetting)
	for _, setting := range capChildren {
		if setting.Kind == PrintSettingScoredProperty {
			capByKey[printCanonicalKey(setting.Name)] = setting
		}
	}
	result := make([]PrintSetting, len(reqChildren))
	copy(result, reqChildren)
	anyChanged := false
	for index := range result {
		setting := &result[index]
		if setting.Kind != PrintSettingScoredProperty {
			continue
		}
		if err := n.step(); err != nil {
			return nil, false, false, err
		}
		cand, exists := capByKey[printCanonicalKey(setting.Name)]
		if !exists {
			return nil, false, false, nil
		}
		reqVal, reqRef := printScoredValue(setting.Children)
		capVal, capRef := printScoredValue(cand.Children)
		if capRef != (xml.Name{}) {
			if reqRef != (xml.Name{}) {
				if printCanonicalKey(reqRef) != printCanonicalKey(capRef) {
					return nil, false, false, nil
				}
			} else {
				domain := n.domains[printCanonicalKey(capRef)]
				if domain == nil || reqVal == nil {
					return nil, false, false, nil
				}
				if _, err := domain.value(reqVal, n.options); err != nil {
					if !errors.Is(err, ErrInvalid) {
						return nil, false, false, err
					}
					clamped, adjusted, ok, err := n.clampValueForDomain(*reqVal, domain)
					if err != nil {
						return nil, false, false, err
					}
					if !ok {
						return nil, false, false, nil
					}
					for childIdx := range setting.Children {
						if setting.Children[childIdx].Kind == PrintSettingValue {
							valCopy := clamped
							setting.Children[childIdx].Value = &valCopy
							break
						}
					}
					if adjusted {
						anyChanged = true
						if emitDiag {
							n.addDiagnostic("ScoredProperty", "name", fmt.Sprintf("inline print ScoredProperty %s clamped or quantized to %s", setting.Name.Local, clamped.Text))
						}
					}
				}
			}
		} else {
			if reqRef != (xml.Name{}) {
				reqVal = paramValues[printCanonicalKey(reqRef)]
				if reqVal == nil {
					if domain := n.domains[printCanonicalKey(reqRef)]; domain != nil {
						reqVal = &domain.defaultValue
					}
				}
			}
			same, err := n.valuesEqual(reqVal, capVal)
			if err != nil || !same {
				return nil, false, false, err
			}
		}
		nestedChildren, nestedChanged, nestedOK, err := n.normalizeParameterizedScored(setting.Children, cand.Children, subset, paramValues, emitDiag)
		if err != nil || !nestedOK {
			return nil, false, false, err
		}
		setting.Children = nestedChildren
		anyChanged = anyChanged || nestedChanged
	}
	return result, anyChanged, true, nil
}

// normalizeValueForDomain 按ParameterDef域定义裁剪数值、按Multiple步进量化或截断超长字符串，无法合法修正时返回回退原因
// 入参: val 原始标量值, domain 参数域定义
// 返回: PrintValue 规范化后的值, bool 是否产生裁剪或截断, string 无法修正时的回退诊断原因，空表示合法, error 算术预算或取消错误
func (n *printNormalizer) normalizeValueForDomain(val PrintValue, domain *printParameterDomain) (PrintValue, bool, string, error) {
	if val.Type == (xml.Name{}) {
		val.Type = xml.Name{Space: printValueNS, Local: "string"}
	}
	if val.Type != domain.kind {
		return PrintValue{}, false, "type mismatch reset to default", nil
	}
	switch domain.kind.Local {
	case "integer", "decimal":
		text := strings.Trim(val.Text, " \t\r\n")
		if text == "" || domain.kind.Local == "integer" && !printInteger(text) || domain.kind.Local == "decimal" && !printDecimal(text) {
			return PrintValue{}, false, "invalid numeric value reset to default", nil
		}
		num, err := printParameterNumber(text, n.options)
		if err != nil {
			if errors.Is(err, ErrInvalid) {
				return PrintValue{}, false, "invalid numeric value reset to default", nil
			}
			return PrintValue{}, false, "", err
		}
		adjusted := false
		if num.Cmp(domain.minimum) < 0 {
			num = new(big.Rat).Set(domain.minimum)
			adjusted = true
		} else if num.Cmp(domain.maximum) > 0 {
			num = new(big.Rat).Set(domain.maximum)
			adjusted = true
		}
		if domain.multiple != nil {
			diff := new(big.Rat).Sub(num, domain.minimum)
			quot := new(big.Rat).Quo(diff, domain.multiple)
			if !quot.IsInt() {
				qInt := new(big.Int).Quo(quot.Num(), quot.Denom())
				rem := new(big.Int).Rem(quot.Num(), quot.Denom())
				twiceRem := new(big.Int).Lsh(rem, 1)
				chosen := new(big.Int).Set(qInt)
				if twiceRem.Cmp(quot.Denom()) >= 0 {
					ceilQ := new(big.Int).Add(qInt, big.NewInt(1))
					ceilVal := new(big.Rat).Add(domain.minimum, new(big.Rat).Mul(new(big.Rat).SetInt(ceilQ), domain.multiple))
					if ceilVal.Cmp(domain.maximum) <= 0 {
						chosen = ceilQ
					}
				}
				num = new(big.Rat).Add(domain.minimum, new(big.Rat).Mul(new(big.Rat).SetInt(chosen), domain.multiple))
				adjusted = true
			}
		}
		if adjusted {
			if domain.kind.Local == "integer" {
				val.Text = num.Num().String()
			} else {
				val.Text = printFormatDecimalRat(num, n.options.MaxNumericDigits)
			}
		}
		return val, adjusted, "", nil
	case "string":
		if _, err := domain.value(&val, n.options); err == nil {
			return val, false, "", nil
		} else if !errors.Is(err, ErrInvalid) {
			return PrintValue{}, false, "", err
		}
		if domain.unit == "sRGB" {
			return PrintValue{}, false, "invalid sRGB string reset to default", nil
		}
		if domain.unit == "numeric" {
			for _, character := range val.Text {
				if character < '0' || character > '9' {
					return PrintValue{}, false, "invalid numeric string reset to default", nil
				}
			}
		}
		count := big.NewRat(int64(utf8.RuneCountInString(val.Text)), 1)
		if count.Cmp(domain.maximum) > 0 {
			if !domain.maximum.IsInt() || !domain.maximum.Num().IsInt64() {
				return PrintValue{}, false, "string length exceeded reset to default", nil
			}
			val.Text = printTruncateRunes(val.Text, int(domain.maximum.Num().Int64()))
			if _, err := domain.value(&val, n.options); err != nil {
				if errors.Is(err, ErrInvalid) {
					return PrintValue{}, false, "truncated string invalid reset to default", nil
				}
				return PrintValue{}, false, "", err
			}
			return val, true, "", nil
		}
		return PrintValue{}, false, "string shorter than MinLength reset to default", nil
	default:
		validated, err := domain.value(&val, n.options)
		if err == nil {
			return *validated, false, "", nil
		}
		if errors.Is(err, ErrInvalid) {
			return PrintValue{}, false, "invalid QName value reset to default", nil
		}
		return PrintValue{}, false, "", err
	}
}

// clampValueForDomain 将类型匹配的数值或字符串值按ParameterDef的上下界与Multiple步进裁剪量化
// 入参: val 原始标量值, domain 参数域定义
// 返回: PrintValue 规范化后的值, bool 是否产生修正, bool 是否可按该域合法裁剪, error 算术预算或取消错误
func (n *printNormalizer) clampValueForDomain(val PrintValue, domain *printParameterDomain) (PrintValue, bool, bool, error) {
	normalized, adjusted, reason, err := n.normalizeValueForDomain(val, domain)
	if err != nil || reason != "" {
		return PrintValue{}, false, false, err
	}
	return normalized, adjusted, true, nil
}

// matchExactOption 在未受约束候选中查找与请求Option精确匹配的下标，未命中返回负一
// 入参: reqOpt 请求Option, candidates 未受约束候选列表, paramValues 票据参数初值映射
// 返回: int 命中候选下标，未命中为负一, error 预算或取消错误
func (n *printNormalizer) matchExactOption(reqOpt PrintSetting, candidates []PrintSetting, paramValues map[xml.Name]*PrintValue) (int, error) {
	reqKey := printCanonicalKey(reqOpt.Name)
	hasNamedCandidate := false
	if reqOpt.Name != (xml.Name{}) {
		for _, cand := range candidates {
			if printCanonicalKey(cand.Name) == reqKey {
				hasNamedCandidate = true
				break
			}
		}
	}
	for index, cand := range candidates {
		if err := n.step(); err != nil {
			return -1, err
		}
		sameName := reqOpt.Name != (xml.Name{}) && printCanonicalKey(cand.Name) == reqKey
		if hasNamedCandidate && !sameName {
			continue
		}
		if !sameName && printScoredCount(reqOpt.Children) == 0 {
			continue
		}
		matched, err := printMatchScoredExact(reqOpt.Children, cand.Children, sameName, n.domains, paramValues, n.options, n.step, false)
		if err != nil {
			return -1, err
		}
		if matched {
			return index, nil
		}
	}
	return -1, nil
}

// bestOption 按ScoredProperty匹配度评分查找最接近的未受约束候选下标，无匹配时返回负一
// 入参: reqOpt 请求Option, candidates 未受约束候选列表, paramValues 票据参数初值映射
// 返回: int 最佳候选下标，无匹配为负一, error 预算或取消错误
func (n *printNormalizer) bestOption(reqOpt PrintSetting, candidates []PrintSetting, paramValues map[xml.Name]*PrintValue) (int, error) {
	if printScoredCount(reqOpt.Children) == 0 {
		return -1, nil
	}
	bestIndex := -1
	bestScore := 0.0
	for index, cand := range candidates {
		if err := n.step(); err != nil {
			return -1, err
		}
		score, err := n.scoreScored(reqOpt.Children, cand.Children, paramValues)
		if err != nil {
			return -1, err
		}
		if score > 0 && reqOpt.Name != (xml.Name{}) && printCanonicalKey(reqOpt.Name) == printCanonicalKey(cand.Name) {
			score += 0.5
		}
		if score > bestScore || score > 0 && score == bestScore && cand.Default && bestIndex >= 0 && !candidates[bestIndex].Default {
			bestScore = score
			bestIndex = index
		}
	}
	return bestIndex, nil
}

// scoreScored 递归计算两组ScoredProperty的相似度评分，精确值、数值接近度与参数域匹配分别计分
// 入参: requested 请求子元素, supported 候选子元素, paramValues 票据参数初值映射
// 返回: float64 相似度总分, error 预算或取消错误
func (n *printNormalizer) scoreScored(requested, supported []PrintSetting, paramValues map[xml.Name]*PrintValue) (float64, error) {
	index := make(map[xml.Name]PrintSetting)
	for _, setting := range supported {
		if setting.Kind == PrintSettingScoredProperty {
			index[printCanonicalKey(setting.Name)] = setting
		}
	}
	total := 0.0
	for _, setting := range requested {
		if setting.Kind != PrintSettingScoredProperty {
			continue
		}
		if err := n.step(); err != nil {
			return 0, err
		}
		cand, exists := index[printCanonicalKey(setting.Name)]
		if !exists {
			continue
		}
		total += 1.0
		reqVal, reqRef := printScoredValue(setting.Children)
		capVal, capRef := printScoredValue(cand.Children)
		if reqRef != (xml.Name{}) {
			if capRef != (xml.Name{}) && printCanonicalKey(reqRef) == printCanonicalKey(capRef) {
				total += 100.0
			} else if v := paramValues[printCanonicalKey(reqRef)]; v != nil {
				reqVal = v
			} else if domain := n.domains[printCanonicalKey(reqRef)]; domain != nil {
				reqVal = &domain.defaultValue
			}
		}
		if capRef != (xml.Name{}) {
			if reqVal != nil {
				if domain := n.domains[printCanonicalKey(capRef)]; domain != nil {
					if _, err := domain.value(reqVal, n.options); err == nil {
						total += 80.0
					} else if !errors.Is(err, ErrInvalid) {
						return 0, err
					} else {
						capVal = &domain.defaultValue
					}
				}
			}
		}
		if reqVal != nil && capVal != nil {
			same, err := n.valuesEqual(reqVal, capVal)
			if err != nil {
				return 0, err
			}
			if same {
				total += 100.0
			} else if proximity, ok, err := n.numericProximity(reqVal, capVal); err != nil {
				return 0, err
			} else if ok {
				total += proximity
			}
		}
		nested, err := n.scoreScored(setting.Children, cand.Children, paramValues)
		if err != nil {
			return 0, err
		}
		total += nested
	}
	return total, nil
}

// valuesEqual 按基本类型精确比较两个PrintValue是否等价
// 入参: requested 请求值, supported 候选值
// 返回: bool 是否等值, error 预算或取消错误
func (n *printNormalizer) valuesEqual(requested, supported *PrintValue) (bool, error) {
	if err := n.step(); err != nil {
		return false, err
	}
	return printValuesEqual(requested, supported, n.options)
}

// numericProximity 计算两个数值PrintValue的接近度加分，越接近分值越高
// 入参: requested 请求值, supported 候选值
// 返回: float64 接近度分值, bool 是否为可比较数值, error 算术预算或取消错误
func (n *printNormalizer) numericProximity(requested, supported *PrintValue) (float64, bool, error) {
	if requested == nil || supported == nil {
		return 0, false, nil
	}
	if (requested.Type.Local != "integer" && requested.Type.Local != "decimal") || (supported.Type.Local != "integer" && supported.Type.Local != "decimal") {
		return 0, false, nil
	}
	left, right := strings.Trim(requested.Text, " \t\r\n"), strings.Trim(supported.Text, " \t\r\n")
	if left == "" || right == "" {
		return 0, false, nil
	}
	a, err := printParameterNumber(left, n.options)
	if err != nil {
		if errors.Is(err, ErrInvalid) {
			return 0, false, nil
		}
		return 0, false, err
	}
	b, err := printParameterNumber(right, n.options)
	if err != nil {
		if errors.Is(err, ErrInvalid) {
			return 0, false, nil
		}
		return 0, false, err
	}
	fa, _ := a.Float64()
	fb, _ := b.Float64()
	if math.IsNaN(fa) || math.IsInf(fa, 0) || math.IsNaN(fb) || math.IsInf(fb, 0) {
		return 0, false, nil
	}
	diff := math.Abs(fa - fb)
	scale := max(math.Abs(fa), math.Abs(fb), 1.0)
	return 50.0 / (1.0 + diff/scale), true, nil
}

// normalizeParameters 按设备ParameterDef校验、多作用域互斥消解、补全、裁剪与量化票据中的ParameterInit集合
// 入参: capElements 能力根元素列表, paramInits 票据已有ParameterInit索引, referenced 选定Option引用的参数集合
// 返回: []PrintSetting 规范化后的ParameterInit列表, error 预算或取消错误
func (n *printNormalizer) normalizeParameters(capElements []PrintSetting, paramInits map[xml.Name]PrintSetting, referenced map[xml.Name]bool) ([]PrintSetting, error) {
	skipParams := n.resolveRootMutexParameters(capElements, paramInits, referenced)
	var result []PrintSetting
	for _, element := range capElements {
		if element.Kind != PrintSettingParameterDef {
			continue
		}
		if err := checkContext(n.options.context); err != nil {
			return nil, err
		}
		if n.options.Scope != PrintScopeUnknown {
			scope := printKeywordScope(element.Name)
			if scope != PrintScopeUnknown && scope < n.options.Scope {
				continue
			}
		}
		key := printCanonicalKey(element.Name)
		if skipParams[key] {
			continue
		}
		domain := n.domains[key]
		if domain == nil {
			continue
		}
		existing, present := paramInits[key]
		if !present {
			if domain.mandatory == "Unconditional" || referenced[key] {
				defaultCopy := domain.defaultValue
				result = append(result, PrintSetting{
					Kind:     PrintSettingParameterInit,
					Name:     element.Name,
					Children: []PrintSetting{{Kind: PrintSettingValue, Value: &defaultCopy}},
				})
				n.addDiagnostic("ParameterInit", "name", fmt.Sprintf("missing print ParameterInit %s defaulted", element.Name.Local))
			}
			continue
		}
		normalized, err := n.normalizeParameterInit(existing, element.Name, domain)
		if err != nil {
			return nil, err
		}
		result = append(result, normalized)
	}
	return result, nil
}

// resolveRootMutexParameters 按完整异名互斥表与printPrefixFamily同族规则消解多作用域ParameterDef与ParameterInit冲突
// 入参: capElements 能力根元素列表, paramInits 票据已有ParameterInit索引, referenced 选定Option引用的参数集合
// 返回: map[xml.Name]bool 需跳过规范化与默认补全的能力ParameterDef规范键集合
func (n *printNormalizer) resolveRootMutexParameters(capElements []PrintSetting, paramInits map[xml.Name]PrintSetting, referenced map[xml.Name]bool) map[xml.Name]bool {
	skip := make(map[xml.Name]bool)
	capOrder := make(map[xml.Name]int)
	capParams := make(map[xml.Name]PrintSetting)
	var capKeys []xml.Name
	for index, element := range capElements {
		if element.Kind != PrintSettingParameterDef {
			continue
		}
		if n.options.Scope != PrintScopeUnknown {
			scope := printKeywordScope(element.Name)
			if scope != PrintScopeUnknown && scope < n.options.Scope {
				continue
			}
		}
		key := printCanonicalKey(element.Name)
		capOrder[key] = index
		capParams[key] = element
		capKeys = append(capKeys, key)
	}
	groups := printBuildMutexKeyGroups(capKeys, capParams, printMutexParameterGroups)
	for _, group := range groups {
		var active []xml.Name
		for _, key := range group {
			domain := n.domains[key]
			if domain == nil {
				continue
			}
			_, present := paramInits[key]
			if present || referenced[key] || domain.mandatory == "Unconditional" {
				active = append(active, key)
			}
		}
		if len(active) < 2 {
			continue
		}
		winner := active[0]
		for _, key := range active[1:] {
			if n.preferMutexParameter(key, winner, paramInits, referenced, capOrder) {
				winner = key
			}
		}
		for _, key := range group {
			if key == winner {
				continue
			}
			skip[key] = true
			if _, present := paramInits[key]; present {
				n.addDiagnostic("ParameterInit", "name", fmt.Sprintf("conflicting print ParameterInit %s removed in favor of %s", key.Local, winner.Local))
			}
		}
	}
	return skip
}

// preferMutexParameter 比较两个同时生效的互斥参数优先级，依次按被引用状态、增量来源、显式声明、更具体作用域与能力顺序决出胜者
// 入参: candidate 候选键, current 当前胜出键, paramInits 票据显式参数映射, referenced 被引用参数集合, capOrder 能力声明序号
// 返回: bool 候选键是否优于当前胜出键
func (n *printNormalizer) preferMutexParameter(candidate, current xml.Name, paramInits map[xml.Name]PrintSetting, referenced map[xml.Name]bool, capOrder map[xml.Name]int) bool {
	if referenced[candidate] != referenced[current] {
		return referenced[candidate]
	}
	if n.deltaParams[candidate] != n.deltaParams[current] {
		return n.deltaParams[candidate]
	}
	_, candPresent := paramInits[candidate]
	_, currPresent := paramInits[current]
	if candPresent != currPresent {
		return candPresent
	}
	candScope, currScope := printKeywordScope(candidate), printKeywordScope(current)
	if candScope != currScope {
		return candScope > currScope
	}
	return capOrder[candidate] < capOrder[current]
}

// normalizeParameterInit 校验单个ParameterInit，采用能力文档声明的规范名称，对越界数值裁剪量化、对越界字符串截断或回退默认值
// 入参: existing 票据已有ParameterInit, capName 能力文档声明的规范参数名称, domain 对应参数域定义
// 返回: PrintSetting 规范化后的ParameterInit, error 算术预算或取消错误
func (n *printNormalizer) normalizeParameterInit(existing PrintSetting, capName xml.Name, domain *printParameterDomain) (PrintSetting, error) {
	fallback := func(reason string) PrintSetting {
		defaultCopy := domain.defaultValue
		n.addDiagnostic("ParameterInit", "name", fmt.Sprintf("print ParameterInit %s %s", capName.Local, reason))
		return PrintSetting{
			Kind:     PrintSettingParameterInit,
			Name:     capName,
			Children: []PrintSetting{{Kind: PrintSettingValue, Value: &defaultCopy}},
		}
	}
	if len(existing.Children) != 1 || existing.Children[0].Value == nil {
		return fallback("reset to default"), nil
	}
	normalized, adjusted, reason, err := n.normalizeValueForDomain(*existing.Children[0].Value, domain)
	if err != nil {
		return PrintSetting{}, err
	}
	if reason != "" {
		return fallback(reason), nil
	}
	if adjusted {
		if domain.kind.Local == "string" {
			n.addDiagnostic("ParameterInit", "name", fmt.Sprintf("print ParameterInit %s truncated to MaxLength", capName.Local))
		} else {
			n.addDiagnostic("ParameterInit", "name", fmt.Sprintf("print ParameterInit %s clamped or quantized to %s", capName.Local, normalized.Text))
		}
	}
	return PrintSetting{Kind: PrintSettingParameterInit, Name: capName, Children: []PrintSetting{{Kind: PrintSettingValue, Value: &normalized}}}, nil
}

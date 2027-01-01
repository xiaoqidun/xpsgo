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
	"crypto/sha256"
	"encoding/base64"
	"encoding/xml"
	"errors"
	"fmt"
	"image"
	"image/color"
	"math"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"unicode/utf8"
)

// printResourceProfile 等常量表示打印流程额外依赖的资源类别
const (
	printResourceProfile printResourceKind = iota + 1
	printResourceContent
)

// PrintColorOriginal 等常量表示打印输出的目标纸面色彩模式枚举
const (
	// PrintColorOriginal 表示票据未指定目标纸面颜色模式
	PrintColorOriginal PrintColorMode = iota
	// PrintColorPreserve 表示保持彩色输出模式
	PrintColorPreserve
	// PrintColorGrayscale 表示转换为灰度输出模式
	PrintColorGrayscale
	// PrintColorMonochrome 表示转换为黑白单色输出模式
	PrintColorMonochrome
)

// PrintColorManagementNone 等常量定义打印票据色彩管理、源配置、目标模式与混合空间标准关键字
const (
	// PrintColorManagementNone 表示不启用额外色彩管理
	PrintColorManagementNone = "None"
	// PrintColorManagementDevice 表示由设备执行色彩管理
	PrintColorManagementDevice = "Device"
	// PrintColorManagementDriver 表示由驱动执行色彩管理
	PrintColorManagementDriver = "Driver"
	// PrintColorManagementSystem 表示由系统执行色彩管理
	PrintColorManagementSystem = "System"
	// PrintColorDeviceUsageMatchToDefault 表示匹配设备默认色彩空间
	PrintColorDeviceUsageMatchToDefault = "MatchToDefault"
	// PrintColorDeviceUsageOverrideDeviceDefault 表示覆盖设备默认色彩空间
	PrintColorDeviceUsageOverrideDeviceDefault = "OverrideDeviceDefault"
	// PrintColorSourceSpaceNone 表示未启用源色彩配置空间
	PrintColorSourceSpaceNone = "None"
	// PrintColorSourceSpaceRGB 表示源色彩配置空间为RGB
	PrintColorSourceSpaceRGB = "RGB"
	// PrintColorSourceSpaceCMYK 表示源色彩配置空间为CMYK
	PrintColorSourceSpaceCMYK = "CMYK"
	// PrintColorDestinationModeApplication 表示由应用程序提供目标色彩配置
	PrintColorDestinationModeApplication = "Application"
	// PrintColorDestinationModeDriverConfiguration 表示由驱动配置决定目标色彩配置
	PrintColorDestinationModeDriverConfiguration = "DriverConfiguration"
	// PrintColorBlendSpaceSRGB 表示混合色彩空间为sRGB
	PrintColorBlendSpaceSRGB = "sRGB"
	// PrintColorBlendSpaceScRGB 表示混合色彩空间为scRGB
	PrintColorBlendSpaceScRGB = "scRGB"
	// PrintColorBlendSpaceICCProfile 表示混合色彩空间由ICC配置指定
	PrintColorBlendSpaceICCProfile = "ICCProfile"
)

// printSurfacePoolMax 定义打印色彩渲染表面复用池的单缓冲区像素上限
const printSurfacePoolMax = 32 * 8 * 32 * 8

// printColorMaxPlanes 定义按三通道平面拆分十五通道颜色时的最大平面数
const printColorMaxPlanes = (iccMaxChannels + 2) / 3

// printResourceRules 保存Print Schema定义的资源参数与选项路径规则
var printResourceRules = [...]struct {
	parameter string
	feature   string
	options   []string
	property  string
	kind      printResourceKind
}{
	{"PageDeviceColorSpaceProfileURI", "", nil, "", printResourceProfile},
	{"PageBlendColorSpaceICCProfileURI", "PageBlendColorSpace", []string{"ICCProfile"}, "URI", printResourceProfile},
	{"PageDestinationColorProfileURI", "PageDestinationColorProfile", []string{"Application"}, "DestinationColorProfileURI", printResourceProfile},
	{"PageSourceColorProfileURI", "PageSourceColorProfile", []string{"RGB", "CMYK"}, "SourceColorProfileURI", printResourceProfile},
	{"JobPrimaryBannerSheetSource", "JobPrimaryBannerSheet", []string{"Custom"}, "BannerSheetSource", printResourceContent},
	{"DocumentBannerSheetSource", "DocumentBannerSheet", []string{"Custom"}, "BannerSheetSource", printResourceContent},
	{"JobErrorSheetSource", "JobErrorSheet", []string{"Custom"}, "ErrorSheetSource", printResourceContent},
	{"JobPrimaryCoverFrontSource", "JobPrimaryCoverFront", []string{"PrintFront", "PrintBack", "PrintBoth"}, "CoverFrontSource", printResourceContent},
	{"JobPrimaryCoverBackSource", "JobPrimaryCoverBack", []string{"PrintFront", "PrintBack", "PrintBoth"}, "CoverBackSource", printResourceContent},
	{"DocumentCoverFrontSource", "DocumentCoverFront", []string{"PrintFront", "PrintBack", "PrintBoth"}, "CoverFrontSource", printResourceContent},
	{"DocumentCoverBackSource", "DocumentCoverBack", []string{"PrintFront", "PrintBack", "PrintBoth"}, "CoverBackSource", printResourceContent},
}

// printSurfacePool 复用打印设备原生颜色图块缓冲
var printSurfacePool sync.Pool

// renderPrintColorLinearTable 保存八位sRGB的线性解码值，初始化后只读，供目标页像素转换共享
var renderPrintColorLinearTable = newRenderPrintColorLinearTable()

// printWorkingSRGB和printWorkingScRGB保存无ICC内建只读工作空间，避免逐像素反相或灰度转换产生堆分配
var (
	printWorkingSRGB  = &printWorkingSpace{space: ColorSRGB, channels: 3}
	printWorkingScRGB = &printWorkingSpace{space: ColorScRGB, channels: 3}
)

// PrintRenderOptions 设置单页或拼版纸面的打印绘制、水印、签名、色彩与加载预算，默认白色背景且Render.Transform须为nil
// Print用于单页打印入口；Transform在DPI缩放前应用于介质输出，MaxPages、MaxPageBytes、MaxResourceBytes与MaxXMLNodes用于拼版纸面入口
// MaxPages默认65536，MaxPageBytes与MaxResourceBytes默认64MiB，MaxXMLNodes零值采用阅读器上限，有符号预算字段负值表示不限制（仅保留平台切片可寻址防溢出检查）
type PrintRenderOptions struct {
	Print            PrintLayoutOptions
	Render           RenderOptions
	Transform        *Matrix
	Watermark        *PrintWatermarkOptions
	Signatures       *PrintSignatureOptions
	Color            *PrintColorOptions
	MaxPages         int
	MaxPageBytes     int64
	MaxResourceBytes int64
	MaxXMLNodes      int
}

// printSideXMLLoader 保存单次纸面绘制的XML预算及只读字典树，不与其他调用共享可变状态
type printSideXMLLoader struct {
	reader                 *Reader
	context                context.Context
	pageBytes              int64
	resourceBytes          int64
	totalBytes             int64
	nodes                  int
	unlimitedPageBytes     bool
	unlimitedResourceBytes bool
	unlimitedNodes         bool
	dictionaries           map[string]*xmlElement
}

// PrintWatermarkLayout 保存水印在源页坐标系中的定位矩阵、真实墨迹包围盒、字号、字形定位与合并矢量轮廓
type PrintWatermarkLayout struct {
	Transform Matrix
	InkBounds Rect
	FontSize  float64
	Glyphs    []GlyphPosition
	Geometry  *Geometry
}

// printWatermarkRenderer 保存源页水印的字体缓存与累计几何物化预算
type printWatermarkRenderer struct {
	fonts          *fontCache
	options        *PrintWatermarkOptions
	context        context.Context
	glyphs         int
	edges          int
	resources      int
	work           uint64
	externalFont   *fontSource
	externalLoaded bool
	externalErr    error
}

// printResourceKind 区分独立ICC配置文件和由打印消费者解释的辅助内容
type printResourceKind uint8

// printResourceDocument 指定Microsoft票据或能力模型及其关联层级，part仅用于错误定位
type printResourceDocument struct {
	model        *PrintSettings
	capabilities bool
	scope        PrintScope
	part         string
}

// printResourceReference 保存原模型Value路径、规范化包根URI及资源用途
type printResourceReference struct {
	path []int
	uri  string
	kind printResourceKind
}

// printResourceCollector 累计约束完整输入树、参数索引及输出引用，不访问包、文件或网络
type printResourceCollector struct {
	document   printResourceDocument
	options    printSettingsConfig
	nodes      int
	bytes      int64
	namespaces map[string]bool
	parameters map[xml.Name][]int
	references []printResourceReference
}

// printPageStateOptions 配置单页打印票据拆解与布局准备的可选策略
type printPageStateOptions struct {
	validated            bool
	stripPrivate         bool
	stripSignatures      bool
	stripSinglePoster    bool
	stripPlanFeatures    bool
	ignoreUnsupported    bool
	ignoreColorPlanError bool
	computeBackLayout    bool
}

// preparedPrintPageState 保存单页打印票据拆解后的水印、反相、输出色彩、色彩计划、分辨率、剩余设置与可选物理布局
type preparedPrintPageState struct {
	settings    *PrintSettings
	watermark   *PrintWatermark
	negative    bool
	outputColor PrintColor
	colorPlan   *PrintColorPlan
	resolution  *PrintResolution
	layout      *PrintLayout
	rotation    Matrix
	backLayout  *PrintLayout
}

// PrintColorMode 表示目标纸面的输出色彩，零值表示票据未声明，不改变输出
type PrintColorMode uint8

// PrintColor 保存目标纸面的输出色彩模式及设备、驱动色深意图
// DeviceBitsPerPixel与DriverBitsPerPixel为零表示未声明，均不得为负
type PrintColor struct {
	Mode               PrintColorMode
	DeviceBitsPerPixel int
	DriverBitsPerPixel int
}

// PrintColorProfile 保存票据中的包根ICC引用或独立嵌入数据，两者不同时使用
type PrintColorProfile struct {
	URI  string
	Data []byte
}

// PrintColorPlan 保存有效源页的颜色管理计划，空字符串与IntentDefault表示未声明，URI按包根解析
// Management取PrintColorManagement*常量，DeviceUsage取PrintColorDeviceUsage*常量，SourceSpace取PrintColorSourceSpace*常量
// DestinationMode取PrintColorDestinationMode*常量，BlendSpace取PrintColorBlendSpace*常量
type PrintColorPlan struct {
	Management      string
	DeviceUsage     string
	Intent          RenderingIntent
	Device          PrintColorProfile
	Source          PrintColorProfile
	SourceSpace     string
	Destination     PrintColorProfile
	DestinationMode string
	Blend           PrintColorProfile
	BlendSpace      string
}

// PrintColorOptions 提供设备默认ICC、原生设备ICC及颜色覆盖策略，调用期间不得修改其切片数据
// NativeProfiles仅在匹配Conditions与Colorants顺序时保留原生分量；Override允许显式目标或意图替代票据策略
// 透明混合直接在所选混合空间合成，混合策略差异或跨政策重叠在DeviceImage.Diagnostics中报告
type PrintColorOptions struct {
	Profile        []byte
	Conditions     string
	Colorants      []string
	NativeProfiles [][]byte
	Override       bool
}

// printSurfaceBuffer 保存可复用的多通道打印表面及其预留存活像素预算
type printSurfaceBuffer struct {
	pixels   []printNativeColor
	reserved int
}

// printWorkingSpace 保存本次绘制的颜色编码及已准备的双向连接，不跨调用共享
type printWorkingSpace struct {
	profile      *iccProfile
	forward      atomic.Pointer[iccTransform]
	reverse      atomic.Pointer[iccTargetTransform]
	initMu       sync.Mutex
	space        ColorSpace
	channels     int
	intent       RenderingIntent
	outputIntent RenderingIntent
	renderer     *sceneRenderer
	hash         [32]byte
}

// printNativeColor 保存最多十五个非预乘颜色分量，alpha与编码身份独立
type printNativeColor struct {
	value  [iccMaxChannels]float64
	alpha  float64
	space  *printWorkingSpace
	blend  *printWorkingSpace
	intent RenderingIntent
}

// printNativeSample 在设备坐标中读取保持编码身份的颜色
type printNativeSample func(Point, Point) (printNativeColor, error)

// printColorRuntime 保存一个源页的颜色政策和本次共享资源缓存
type printColorRuntime struct {
	plan          *PrintColorPlan
	options       *PrintColorOptions
	colors        *sceneColorCache
	target        *deviceRenderState
	working       *printWorkingSpace
	device        *printWorkingSpace
	source        *iccProfile
	nativeProfile *iccProfile
	format        Format
	renderer      *sceneRenderer
	mu            sync.RWMutex
	transforms    map[*iccProfile][4]*iccTransform
	nativeMatch   map[*iccProfile]bool
}

// printNativePixel 保存工作空间预乘多通道分量与透明度，供打印图像单遍双线性与面积滤波共享
type printNativePixel struct {
	value [iccMaxChannels]float64
	alpha float64
}

// printImageSampleCache 保存单个工作Goroutine独占的打印图像单点结果及JPEG XR滑动行缓存
type printImageSampleCache struct {
	point Point
	pixel printNativePixel
	valid bool
	jxr   jxrRowCache
}

// printImageFilter 保存打印多通道图像小图块面积加权均值缓存
type printImageFilter struct {
	values []printNativePixel
	first  int
}

// printImageSampler 在四至十五通道打印工作空间执行单遍源解码与ICC转换，消除多平面重复计算
type printImageSampler struct {
	base           *imageSampler
	runtime        *printColorRuntime
	profile        *iccProfile
	working        *printWorkingSpace
	intent         RenderingIntent
	useExtendedTRC bool
	filter         *printImageFilter
	filterErr      error
	reserved       int
	cache          printImageSampleCache
	cachePool      sync.Pool
	mu             sync.Mutex
}

// DefaultPrintRenderOptions 返回白色背景及默认打印设置、绘制与拼版加载预算的打印绘制配置
// 返回: PrintRenderOptions 打印绘制参数
func DefaultPrintRenderOptions() PrintRenderOptions {
	render := DefaultRenderOptions()
	render.Background = color.White
	limits := DefaultLimits()
	return PrintRenderOptions{
		Print:            PrintLayoutOptions{Settings: DefaultPrintSettingsOptions()},
		Render:           render,
		MaxPages:         printRenderDefaultMaxPages,
		MaxPageBytes:     printRenderDefaultMaxPageBytes,
		MaxResourceBytes: printRenderDefaultMaxResourceBytes,
		MaxXMLNodes:      limits.MaxXMLNodes,
	}
}

// LayoutPrintWatermark 按外部字体字节计算水印在源页坐标系中的定位矩阵、墨迹包围盒、字形定位与合并矢量轮廓
// options须提供FontData字节（可选CollectionIndex、ImageableOrigin及Layout回调），同时设置FontURI返回ErrInvalid
// 入参: ctx 取消Context，nil采用Background, watermark 水印描述, options 外部字体及水印原点配置
// 返回: *PrintWatermarkLayout 水印矢量布局结果, error 参数、字体、排版、预算或取消错误
func LayoutPrintWatermark(ctx context.Context, watermark PrintWatermark, options *PrintWatermarkOptions) (*PrintWatermarkLayout, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if err := validatePrintWatermarkDescriptor(watermark); err != nil {
		return nil, err
	}
	if options == nil {
		return nil, fmt.Errorf("%w: LayoutPrintWatermark requires FontData", ErrUnsupported)
	}
	if options.FontURI != "" && len(options.FontData) > 0 {
		return nil, fmt.Errorf("%w: watermark options cannot specify both FontURI and FontData", ErrInvalid)
	}
	if len(options.FontData) == 0 {
		if options.FontURI != "" {
			return nil, fmt.Errorf("%w: LayoutPrintWatermark requires FontData", ErrUnsupported)
		}
		if options.FontData != nil {
			return nil, fmt.Errorf("%w: empty watermark font data", ErrInvalid)
		}
		return nil, fmt.Errorf("%w: LayoutPrintWatermark requires FontData", ErrUnsupported)
	}
	settings := defaultSceneRenderOptions()
	settings.context = ctx
	renderer := newPrintWatermarkRenderer(nil, options, settings)
	_, layout, err := renderer.materialize("", watermark, true)
	if err != nil {
		return nil, err
	}
	return layout, nil
}

// newPrintWatermarkRenderer 创建单次打印操作的水印物化器，不提前校验未使用的配置
// 入参: r 持有读锁的阅读器, options 显式字体及内容原点配置, settings 绘制预算和取消Context
// 返回: *printWatermarkRenderer 串行使用且字体缓存不跨请求共享的物化器
func newPrintWatermarkRenderer(r *Reader, options *PrintWatermarkOptions, settings sceneRenderOptions) *printWatermarkRenderer {
	fonts := &fontCache{data: make(map[string][]byte), faces: make(map[fontCacheKey]*fontSource), remaining: settings.fontBytes, maxFaces: settings.fonts, ctx: settings.context, locked: true}
	if r != nil {
		fonts.pkg = r.pkg
		fonts.reader = r
	}
	var configuration *PrintWatermarkOptions
	if options != nil {
		copied := *options
		if options.FontData != nil {
			copied.FontData = slices.Clone(options.FontData)
		}
		configuration = &copied
	}
	return &printWatermarkRenderer{fonts: fonts, options: configuration, context: settings.context, glyphs: settings.glyphs, edges: settings.edges, resources: settings.elements, work: settings.work}
}

// watermarkFontError 在存在包内字体部件时包装为带位置信息的PartError
// 入参: fontPart 字体部件URI，外部字体为空, err 原始错误
// 返回: error 包装后的错误
func watermarkFontError(fontPart string, err error) error {
	if err == nil || fontPart == "" {
		return err
	}
	return &PartError{Part: fontPart, Element: "Glyphs", Err: err}
}

// validatePrintWatermarkDescriptor 独立校验公开水印值，不假定其一定来自票据解析器
// 入参: mark 标量水印描述，字号和原点已换算为内容单位
// 返回: error 非有限数值、范围、字符或层次错误
func validatePrintWatermarkDescriptor(mark PrintWatermark) error {
	if !(finite4(mark.Origin.X, mark.Origin.Y, mark.FontSize, mark.Angle) && finite1(mark.Transparency)) || mark.FontSize <= 0 || mark.Angle < 0 || mark.Angle > 359 || math.Trunc(mark.Angle) != mark.Angle || mark.Transparency < 0 || mark.Transparency > 100 || math.Trunc(mark.Transparency) != mark.Transparency {
		return fmt.Errorf("%w: watermark numeric descriptor", ErrInvalid)
	}
	if mark.Layer != PrintWatermarkOverlay && mark.Layer != PrintWatermarkUnderlay {
		return fmt.Errorf("%w: watermark layer descriptor", ErrInvalid)
	}
	if !utf8.ValidString(mark.Text) || !xmlTextValid(mark.Text) || len(mark.Text) > 4*printWatermarkTextLimit || utf8.RuneCountInString(mark.Text) > printWatermarkTextLimit {
		return fmt.Errorf("%w: watermark text descriptor", ErrInvalid)
	}
	return nil
}

// preparePrintPageState 单遍校验有效票据并拆解水印、反相、输出色彩、色彩计划与页级分辨率，按需剥离拼版Feature并计算正背面布局
// 入参: ctx 取消Context, ticket 有效打印票据, config 票据解析配置, page 可选页面头, media 物理介质, opts 拆解与校验策略
// 返回: preparedPrintPageState 单页打印准备状态, error 票据、特征、布局或取消错误
func preparePrintPageState(ctx context.Context, ticket *PrintSettings, config printSettingsConfig, page *Page, media PrintMedia, opts printPageStateOptions) (preparedPrintPageState, error) {
	var state preparedPrintPageState
	configuration, err := printSettingsOptions(ctx, &config.PrintSettingsOptions)
	if err != nil {
		return state, err
	}
	if ticket == nil {
		ticket = &PrintSettings{Version: 1}
	}
	model := ticket
	if opts.stripPrivate {
		model = printStripPrivateExtensions(model)
	}
	validated := model
	if !opts.validated {
		validated, err = validatePrintSettingsModel(model, configuration, printDocumentTicket)
		if err != nil {
			return state, err
		}
	}
	control := newPrintLayoutSettings(validated, configuration)
	hasPoster, hasWatermark, hasOutputColor, hasResolution := false, false, false, false
	for _, element := range validated.Elements {
		if element.Kind != PrintSettingFeature || !printPublicKeywordSpace(element.Name.Space) {
			continue
		}
		switch element.Name.Local {
		case "PagePoster":
			hasPoster = true
		case "PageWatermark":
			hasWatermark = true
		case "PageOutputColor", "PageNegativeImage":
			hasOutputColor = true
		case "PageResolution":
			hasResolution = true
		}
	}
	if opts.stripSinglePoster && hasPoster {
		count, err := control.poster(int(^uint(0) >> 1))
		if err != nil {
			return state, err
		}
		if count != 1 {
			return state, fmt.Errorf("%w: multiple poster sheets require PrintPlan", ErrUnsupported)
		}
	}
	if hasWatermark {
		state.watermark, err = control.watermark()
		if err != nil {
			return state, err
		}
	}
	if hasOutputColor {
		state.negative, state.outputColor, err = control.printColors()
		if err != nil {
			return state, err
		}
	}
	colorPlan, _, err := control.extractColorPlan()
	if err != nil {
		if !opts.ignoreColorPlanError || !errors.Is(err, ErrUnsupported) {
			return state, err
		}
		state.colorPlan = nil
	} else {
		state.colorPlan = colorPlan
	}
	if opts.stripPlanFeatures && hasResolution {
		res, err := control.resolution()
		if err != nil {
			if !opts.ignoreUnsupported || !errors.Is(err, ErrUnsupported) {
				return state, err
			}
		} else {
			state.resolution = res
		}
	}
	filtered := &PrintSettings{Version: validated.Version, Elements: make([]PrintSetting, 0, len(validated.Elements))}
	for _, setting := range validated.Elements {
		if printColorPlanName(setting.Name) && (setting.Kind == PrintSettingFeature || setting.Kind == PrintSettingParameterInit) {
			continue
		}
		if setting.Kind == PrintSettingFeature && printPublicKeywordSpace(setting.Name.Space) {
			switch setting.Name.Local {
			case "PageWatermark", "PageOutputColor", "PageNegativeImage":
				continue
			case "PagePoster":
				if opts.stripSinglePoster || opts.stripPlanFeatures {
					continue
				}
			case "JobDigitalSignatureProcessing":
				if opts.stripSignatures {
					continue
				}
			case "PageResolution":
				if opts.stripPlanFeatures {
					for _, child := range setting.Children {
						if child.Kind == PrintSettingFeature {
							return state, fmt.Errorf("%w: unhandled print plan subfeature", ErrUnsupported)
						}
					}
					continue
				}
			case "JobCollateAllDocuments", "DocumentCollate", "JobPageOrder", "PageForceFrontSide", "JobBindAllDocuments", "DocumentBinding", "JobDuplexAllDocumentsContiguously", "DocumentDuplex", "JobNUpAllDocumentsContiguously", "DocumentNUp":
				if opts.stripPlanFeatures {
					for _, child := range setting.Children {
						if child.Kind != PrintSettingFeature {
							continue
						}
						if setting.Name.Local != "JobNUpAllDocumentsContiguously" && setting.Name.Local != "DocumentNUp" || !printPublicKeywordSpace(child.Name.Space) || child.Name.Local != "PresentationDirection" {
							return state, fmt.Errorf("%w: unhandled print plan subfeature", ErrUnsupported)
						}
					}
					continue
				}
			}
		}
		filtered.Elements = append(filtered.Elements, setting)
	}
	if opts.stripPlanFeatures {
		if err := validatePrintLayoutFeatures(filtered, opts.ignoreUnsupported); err != nil {
			return state, err
		}
	}
	state.settings = filtered
	if page != nil {
		if err := state.computeLayout(configuration, page, media, opts.computeBackLayout); err != nil {
			return state, err
		}
	}
	return state, nil
}

// printResourceMedia 识别Microsoft两代票据及能力媒体类型，不接受参数或猜测自定义票据
// 入参: media 不含参数的部件内容类型
// 返回: bool 是否为已知Microsoft格式, bool 是否为能力文档
func printResourceMedia(media string) (known bool, capabilities bool) {
	switch strings.ToLower(media) {
	case printTicketType, printTicket2Type:
		return true, false
	case "application/vnd.ms-printing.printcapabilities+xml", "application/vnd.ms-printschemacapabilities+xml":
		return true, true
	default:
		return false, false
	}
}

// collectPrintResourceReferences 按标准资源参数与选项路径提取票据或能力模型中的资源引用
// 入参: ctx 取消Context, document 原模型及用途, options 资源参数，Scope不得与document冲突
// 返回: []printResourceReference 独立引用位置，失败为nil, error 结构、资源标识、预算或取消错误
func collectPrintResourceReferences(ctx context.Context, document printResourceDocument, options *PrintSettingsOptions) ([]printResourceReference, error) {
	configuration, err := printSettingsOptions(ctx, options)
	if err != nil {
		return nil, err
	}
	if err := checkContext(configuration.context); err != nil {
		return nil, err
	}
	if document.model == nil || document.scope > PrintScopePage || configuration.Scope != PrintScopeUnknown && document.scope != PrintScopeUnknown && configuration.Scope != document.scope {
		return nil, fmt.Errorf("%w: print resource model or scope", ErrInvalid)
	}
	if document.scope == PrintScopeUnknown {
		document.scope = configuration.Scope
	}
	configuration.Scope = document.scope
	if document.capabilities && document.scope != PrintScopeUnknown {
		return nil, fmt.Errorf("%w: scope on print capabilities resources", ErrInvalid)
	}
	if document.part != "" {
		if _, err := opcPartName(document.part); err != nil {
			return nil, err
		}
	}
	c := &printResourceCollector{document: document, options: configuration, nodes: 1, namespaces: map[string]bool{printFrameworkNS: true}, parameters: make(map[xml.Name][]int)}
	result, err := c.collect()
	if err != nil {
		if document.part != "" {
			err = &PartError{Part: document.part, Err: err}
		}
		return nil, err
	}
	return result, nil
}

// printColorPlanSettings 提取标准颜色语义，只有完整验证的设置才从内部执行视图移除
// 入参: ctx 取消Context, model 有效票据, options 资源参数
// 返回: *PrintSettings 剩余设置, *PrintColorPlan 独立颜色计划, error 格式或能力错误
func printColorPlanSettings(ctx context.Context, model *PrintSettings, options *PrintSettingsOptions) (*PrintSettings, *PrintColorPlan, error) {
	configuration, err := printSettingsOptions(ctx, options)
	if err != nil {
		return nil, nil, err
	}
	validated, err := validatePrintSettingsModel(model, configuration, printDocumentTicket)
	if err != nil {
		return nil, nil, err
	}
	plan, present, err := newPrintLayoutSettings(validated, configuration).extractColorPlan()
	if err != nil {
		return nil, nil, err
	}
	if !present {
		return model, nil, nil
	}
	result := &PrintSettings{Version: validated.Version, Elements: make([]PrintSetting, 0, len(validated.Elements))}
	for _, value := range validated.Elements {
		if printColorPlanName(value.Name) && (value.Kind == PrintSettingFeature || value.Kind == PrintSettingParameterInit) {
			continue
		}
		result.Elements = append(result.Elements, value)
	}
	return result, plan, nil
}

// printColorPlanName 识别本执行组解释的公共颜色Feature及标准参数名称
// 入参: name 展开关键字
// 返回: bool 是否属于本组
func printColorPlanName(name xml.Name) bool {
	if !printPublicKeywordSpace(name.Space) {
		return false
	}
	switch name.Local {
	case "PageColorManagement", "PageDeviceColorSpaceUsage", "PageICMRenderingIntent", "PageBlendColorSpace", "PageSourceColorProfile", "PageDestinationColorProfile", "PageDeviceColorSpaceProfileURI", "PageBlendColorSpaceICCProfileURI", "PageSourceColorProfileURI", "PageSourceColorProfileEmbedded", "PageDestinationColorProfileURI", "PageDestinationColorProfileEmbedded":
		return true
	}
	return false
}

// printColorProfileValue 解析包根URI或有界base64，不访问外部资源
// 入参: value 字符串值, embedded 是否为嵌入数据, remaining 累计数据预算
// 返回: PrintColorProfile 独立描述, error 类型、URI、编码或预算错误
func printColorProfileValue(value *PrintValue, embedded bool, remaining *int64) (PrintColorProfile, error) {
	if value == nil || value.Type != (xml.Name{Space: printValueNS, Local: "string"}) {
		return PrintColorProfile{}, fmt.Errorf("%w: print color profile string", ErrInvalid)
	}
	if !embedded {
		uri, err := opcPartName(value.Text)
		if err != nil {
			return PrintColorProfile{}, err
		}
		return PrintColorProfile{URI: uri}, nil
	}
	if int64(len(value.Text)) > *remaining {
		return PrintColorProfile{}, fmt.Errorf("%w: embedded print profile input", ErrLimit)
	}
	text := strings.Map(func(r rune) rune {
		if r == ' ' || r == '\t' || r == '\r' || r == '\n' {
			return -1
		}
		return r
	}, value.Text)
	if len(text) == 0 || len(text)%4 != 0 {
		return PrintColorProfile{}, fmt.Errorf("%w: embedded print profile base64", ErrInvalid)
	}
	n := base64.StdEncoding.DecodedLen(len(text))
	if strings.HasSuffix(text, "==") {
		n -= 2
	} else if strings.HasSuffix(text, "=") {
		n--
	}
	if int64(n) > *remaining {
		return PrintColorProfile{}, fmt.Errorf("%w: embedded print profile bytes", ErrLimit)
	}
	data, err := base64.StdEncoding.Strict().DecodeString(text)
	if err != nil || len(data) == 0 {
		return PrintColorProfile{}, fmt.Errorf("%w: embedded print profile base64", ErrInvalid)
	}
	*remaining -= int64(len(data))
	return PrintColorProfile{Data: data}, nil
}

// clonePrintColorPlan 复制颜色描述及嵌入数据，避免副本间共享可变载荷
// 入参: source 原颜色计划
// 返回: *PrintColorPlan 独立副本，nil保持nil
func clonePrintColorPlan(source *PrintColorPlan) *PrintColorPlan {
	if source == nil {
		return nil
	}
	result := *source
	result.Device.Data = bytes.Clone(source.Device.Data)
	result.Source.Data = bytes.Clone(source.Source.Data)
	result.Destination.Data = bytes.Clone(source.Destination.Data)
	result.Blend.Data = bytes.Clone(source.Blend.Data)
	return &result
}

// printColorTargetEqual 比较两个源页颜色计划是否共享同一目标声明
// 入参: a, b 两个源页颜色计划
// 返回: bool 是否可共享同一目标声明
func printColorTargetEqual(a, b *PrintColorPlan) bool {
	if a == nil {
		a = &PrintColorPlan{}
	}
	if b == nil {
		b = &PrintColorPlan{}
	}
	overrideA, overrideB := a.DeviceUsage == PrintColorDeviceUsageOverrideDeviceDefault, b.DeviceUsage == PrintColorDeviceUsageOverrideDeviceDefault
	if a.DestinationMode != b.DestinationMode || overrideA != overrideB {
		return false
	}
	if !strings.EqualFold(a.Destination.URI, b.Destination.URI) || !bytes.Equal(a.Destination.Data, b.Destination.Data) {
		return false
	}
	if overrideA && (!strings.EqualFold(a.Device.URI, b.Device.URI) || !bytes.Equal(a.Device.Data, b.Device.Data)) {
		return false
	}
	return true
}

// printSideColorTargetEqual 检查已有纸面是否能接受相同目标声明的源页
// 入参: side 已有纸面, plan 新源页颜色计划
// 返回: bool 是否可以共面
func printSideColorTargetEqual(side PrintSide, plan *PrintColorPlan) bool {
	return len(side.Pages) == 0 || printColorTargetEqual(side.Pages[0].Color, plan)
}

// releasePrintSurfaceBuffer 将常规尺寸打印表面缓冲归还有界对象池并重置预留计数
// 入参: buf 不再使用的打印表面缓冲
func releasePrintSurfaceBuffer(buf *printSurfaceBuffer) {
	if buf == nil || buf.pixels == nil {
		return
	}
	if cap(buf.pixels) > 0 && cap(buf.pixels) <= printSurfacePoolMax {
		pooled := buf.pixels[:cap(buf.pixels)]
		clear(pooled)
		printSurfacePool.Put(&pooled)
	}
	buf.pixels = nil
	buf.reserved = 0
}

// allocPrintSurfacePixels 优先从对象池取出并清零打印表面像素切片，超限时独立分配
// 入参: count 所需像素数
// 返回: []printNativeColor 已清零像素切片
func allocPrintSurfacePixels(count int) []printNativeColor {
	if count <= printSurfacePoolMax {
		if pooled, ok := printSurfacePool.Get().(*[]printNativeColor); ok && pooled != nil && cap(*pooled) >= count {
			pixels := (*pooled)[:count]
			clear(pixels)
			return pixels
		}
	}
	return make([]printNativeColor, count)
}

// newRenderPrintColorLinearTable 预计算八位sRGB解码，避免在每个目标像素内重复执行幂运算
// 返回: [256]float64 按八位通道值索引的有限线性分量表
func newRenderPrintColorLinearTable() [256]float64 {
	var result [256]float64
	for i := range result {
		result[i] = renderSRGBToLinear(float64(i) / 255)
	}
	return result
}

// validatePrintColor 校验目标页颜色模式与设备、驱动色深组合是否合法
// 入参: value 目标页颜色设置
// 返回: error 模式或色深组合错误
func validatePrintColor(value PrintColor) error {
	switch value.Mode {
	case PrintColorOriginal:
		if value.DeviceBitsPerPixel != 0 || value.DriverBitsPerPixel != 0 {
			return fmt.Errorf("%w: unspecified print output color has bit depth", ErrInvalid)
		}
	case PrintColorPreserve, PrintColorGrayscale, PrintColorMonochrome:
		if value.DeviceBitsPerPixel < 0 || value.DriverBitsPerPixel < 0 {
			return fmt.Errorf("%w: print output color bit depth", ErrInvalid)
		}
	default:
		return fmt.Errorf("%w: print output color mode %d", ErrInvalid, value.Mode)
	}
	return nil
}

// renderPrintOutputColor 按目标页颜色模式将非预乘sRGB像素转换为NRGBA并保留alpha通道
// 入参: value 非预乘八位sRGB像素, mode 目标页颜色模式
// 返回: color.NRGBA 转换后的像素, error 模式错误
func renderPrintOutputColor(value color.NRGBA, mode PrintColorMode) (color.NRGBA, error) {
	switch mode {
	case PrintColorOriginal, PrintColorPreserve:
		return value, nil
	case PrintColorGrayscale, PrintColorMonochrome:
	default:
		return color.NRGBA{}, fmt.Errorf("%w: print output color mode %d", ErrInvalid, mode)
	}
	luminance := 0.2126*renderPrintColorLinearTable[value.R] + 0.7152*renderPrintColorLinearTable[value.G] + 0.0722*renderPrintColorLinearTable[value.B]
	var level uint8
	if mode == PrintColorMonochrome {
		if luminance >= 0.5 {
			level = 255
		}
	} else {
		level = uint8(math.Floor(colorClamp(renderLinearToSRGB(luminance))*255 + 0.5))
	}
	return color.NRGBA{R: level, G: level, B: level, A: value.A}, nil
}

// newPrintWorkingSpace 建立明确意图的ICC编码，使用时才准备所需方向
// 入参: profile ICC，nil采用space, space 内建编码, intent 连接意图, r 场景渲染器
// 返回: *printWorkingSpace 独立编码, error 方向、表或预算错误
func newPrintWorkingSpace(profile *iccProfile, space ColorSpace, intent RenderingIntent, r *sceneRenderer) (*printWorkingSpace, error) {
	result := &printWorkingSpace{profile: profile, space: space, channels: 3, renderer: r}
	if profile == nil {
		return result, nil
	}
	if err := r.charge(uint64(len(profile.data))); err != nil {
		return nil, err
	}
	if intent == IntentDefault {
		intent = IntentRelativeColorimetric
	}
	result.intent, result.channels = intent, profile.channels
	result.hash = sha256.Sum256(profile.data)
	return result, nil
}

// printWorkingEquivalent 比较混合编码及组输出政策，不以分配地址区分等价源页
// 入参: a, b 两个混合空间
// 返回: bool 是否可直接共享混合编码和输出意图
func printWorkingEquivalent(a, b *printWorkingSpace) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil || a.intent != b.intent || a.outputIntent != b.outputIntent || a.channels != b.channels {
		return false
	}
	if a.profile == nil || b.profile == nil {
		return a.profile == nil && b.profile == nil && a.space == b.space
	}
	return a.hash == b.hash
}

// printWorkingIntent 解析给定混合空间的有效组输出意图，缺省回退至相对色度
// 入参: working 所选混合编码
// 返回: RenderingIntent 混合profile意图或页面缺省相对色度
func printWorkingIntent(working *printWorkingSpace) RenderingIntent {
	intent := IntentRelativeColorimetric
	if working != nil && working.intent != IntentDefault {
		intent = working.intent
	}
	if working != nil && working.outputIntent != IntentDefault {
		intent = working.outputIntent
	}
	return intent
}

// newPrintColorRuntime 验证页面颜色计划和显式设备目标，准备所有实际需要的连接
// 入参: plan 页面计划, options 设备条件, colors 共用ICC缓存, r 场景渲染器
// 返回: *printColorRuntime 页面独立政策, error 目标冲突、资源或能力错误
func newPrintColorRuntime(plan *PrintColorPlan, options *PrintColorOptions, colors *sceneColorCache, r *sceneRenderer) (*printColorRuntime, error) {
	if plan == nil {
		plan = &PrintColorPlan{}
	}
	if r.options.device == nil {
		return nil, fmt.Errorf("%w: print color requires explicit device output", ErrUnsupported)
	}
	c := &printColorRuntime{plan: plan, options: options, colors: colors, target: r.options.device, format: r.options.format, renderer: r, transforms: make(map[*iccProfile][4]*iccTransform), nativeMatch: make(map[*iccProfile]bool)}
	if options != nil && options.Override {
		c.target.printDiagnostic("PrintColor", "explicit device color override enabled")
	}
	for _, test := range []struct {
		value   string
		allowed []string
	}{
		{plan.Management, []string{"", PrintColorManagementNone, PrintColorManagementDevice, PrintColorManagementDriver, PrintColorManagementSystem}},
		{plan.DeviceUsage, []string{"", PrintColorDeviceUsageMatchToDefault, PrintColorDeviceUsageOverrideDeviceDefault}},
		{plan.SourceSpace, []string{"", PrintColorSourceSpaceNone, PrintColorSourceSpaceRGB, PrintColorSourceSpaceCMYK}},
		{plan.DestinationMode, []string{"", PrintColorDestinationModeApplication, PrintColorDestinationModeDriverConfiguration}},
		{plan.BlendSpace, []string{"", PrintColorBlendSpaceSRGB, PrintColorBlendSpaceScRGB, PrintColorBlendSpaceICCProfile}},
	} {
		valid := false
		for _, name := range test.allowed {
			if test.value == name {
				valid = true
			}
		}
		if !valid {
			return nil, fmt.Errorf("%w: print color plan option", ErrInvalid)
		}
	}
	if plan.Intent > IntentAbsoluteColorimetric {
		return nil, fmt.Errorf("%w: print color plan intent", ErrInvalid)
	}
	if (plan.Source.URI != "" || len(plan.Source.Data) != 0) && plan.SourceSpace != PrintColorSourceSpaceRGB && plan.SourceSpace != PrintColorSourceSpaceCMYK {
		return nil, fmt.Errorf("%w: print source profile selection", ErrInvalid)
	}
	if (plan.Destination.URI != "" || len(plan.Destination.Data) != 0) && plan.DestinationMode != PrintColorDestinationModeApplication {
		return nil, fmt.Errorf("%w: print destination profile selection", ErrInvalid)
	}
	if options != nil {
		if len(options.NativeProfiles) > colors.maxProfiles || len(options.Colorants) > iccMaxChannels {
			return nil, fmt.Errorf("%w: print native profile count", ErrLimit)
		}
		remaining := r.options.profileBytes
		for _, data := range options.NativeProfiles {
			if int64(len(data)) > remaining {
				return nil, fmt.Errorf("%w: print native profile bytes", ErrLimit)
			}
			remaining -= int64(len(data))
		}
		seen := make(map[string]bool)
		for _, name := range options.Colorants {
			if name == "" || seen[name] {
				return nil, fmt.Errorf("%w: print device colorant identity", ErrInvalid)
			}
			seen[name] = true
		}
		if len(options.NativeProfiles) != 0 && (options.Conditions == "" || len(options.Colorants) != c.target.target.profile.channels) {
			return nil, fmt.Errorf("%w: print native device conditions", ErrInvalid)
		}
	}
	destination, err := c.profileData(plan.Destination)
	if err != nil {
		return nil, err
	}
	if plan.DestinationMode == PrintColorDestinationModeApplication && destination == nil {
		return nil, fmt.Errorf("%w: application print destination", ErrUnsupported)
	}
	if destination != nil && !bytes.Equal(destination.data, c.target.target.profile.data) && (options == nil || !options.Override) {
		return nil, fmt.Errorf("%w: explicit and ticket print destination conflict", ErrUnsupported)
	}
	if plan.DestinationMode == PrintColorDestinationModeDriverConfiguration && (options == nil || !bytes.Equal(options.Profile, c.target.target.profile.data)) {
		return nil, fmt.Errorf("%w: unresolved driver color profile", ErrUnsupported)
	}
	c.nativeProfile, err = c.profileData(plan.Device)
	if err != nil {
		return nil, err
	}
	if plan.DeviceUsage == PrintColorDeviceUsageOverrideDeviceDefault && c.nativeProfile != nil && !bytes.Equal(c.nativeProfile.data, c.target.target.profile.data) && (options == nil || !options.Override) {
		return nil, fmt.Errorf("%w: override device profile target conflict", ErrUnsupported)
	}
	c.source, err = c.profileData(plan.Source)
	if err != nil {
		return nil, err
	}
	if c.source == nil && (plan.SourceSpace == PrintColorSourceSpaceRGB || plan.SourceSpace == PrintColorSourceSpaceCMYK) {
		return nil, fmt.Errorf("%w: missing print source profile", ErrUnsupported)
	}
	if c.nativeProfile == nil && plan.DeviceUsage == PrintColorDeviceUsageOverrideDeviceDefault {
		return nil, fmt.Errorf("%w: missing device override profile", ErrUnsupported)
	}
	if c.source != nil && (plan.SourceSpace == PrintColorSourceSpaceRGB && c.source.space != "RGB " || plan.SourceSpace == PrintColorSourceSpaceCMYK && c.source.space != "CMYK") {
		return nil, fmt.Errorf("%w: print source profile model", ErrInvalid)
	}
	c.device, err = newPrintWorkingSpace(c.target.target.profile, ColorUnknown, IntentRelativeColorimetric, r)
	if err != nil {
		return nil, err
	}
	c.working = &printWorkingSpace{space: ColorSRGB, channels: 3, intent: c.destinationIntent(nil, false)}
	if plan.BlendSpace == PrintColorBlendSpaceScRGB {
		c.working.space = ColorScRGB
	}
	if plan.BlendSpace == PrintColorBlendSpaceICCProfile {
		p, e := c.profileData(plan.Blend)
		if e != nil {
			return nil, e
		}
		valid := p != nil && p.class == "prtr"
		for _, name := range []string{"A2B0", "A2B1", "A2B2", "B2A0", "B2A1", "B2A2"} {
			if p == nil || p.tag(name) == nil {
				valid = false
			}
		}
		if valid {
			c.working, err = newPrintWorkingSpace(p, ColorUnknown, RenderingIntent(p.intent+1), r)
			if err != nil {
				return nil, err
			}
			if plan.Intent != IntentDefault || options != nil && options.Override && c.target.explicitIntent != IntentDefault {
				c.working.outputIntent = c.destinationIntent(nil, false)
			}
		} else {
			c.target.printDiagnostic("PageBlendColorSpace", "ICC blend profile ignored: output class and six transform tables required")
		}
	}
	return c, nil
}

// printICCSourceWork 计算源管线每次求值的保守工作权重，包含全部CLUT角点、浮点矩阵与分段曲线
// 入参: transform 已准备源连接
// 返回: uint64 本次求值工作量
func printICCSourceWork(transform *iccTransform) uint64 {
	work := uint64(64 + transform.inputChannels()*8)
	if transform.pipeline != nil {
		for _, stage := range transform.pipeline.stages {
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
	}
	return work
}

// RenderPrint 按有效票据映射页面到物理介质，并同时应用页面边界和可打印区域裁剪
// 不执行设备约束求解、作业编排、设备色彩管理或通道打包；相关Feature须由上层处理后移除
// 入参: ctx 取消Context，nil采用Background, pageIndex 从零开始的全局页号, options 打印及绘制参数，nil采用默认值
// 返回: *image.NRGBA 独立打印栅格，失败为nil, error 设置、页面、资源、绘制或取消错误
func (r *Reader) RenderPrint(ctx context.Context, pageIndex int, options *PrintRenderOptions) (*image.NRGBA, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	view, flush := r.bufferedWarningView()
	img, err := view.renderPrint(ctx, pageIndex, options, nil)
	if err != nil {
		return nil, err
	}
	flush()
	return img, nil
}

// RenderPrintDevice 按打印布局将单页编码至目标ICC设备图像，未支持的票据Feature返回ErrUnsupported
// 原生分量透传须在Color中声明设备条件，显式意图与票据冲突时须设置Color.Override，默认白色背景
// 入参: ctx 取消Context，nil采用Background, pageIndex 从零开始的全局页号, device 必需目标配置, options 打印及绘制参数
// 返回: *DeviceImage 独立设备图像，失败为nil, error 设置、资源、转换或取消错误
func (r *Reader) RenderPrintDevice(ctx context.Context, pageIndex int, device *DeviceColorTarget, options *PrintRenderOptions) (*DeviceImage, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	var configuration PrintRenderOptions
	if options != nil {
		configuration = *options
	}
	configuration.Render = deviceRenderConfiguration(&configuration.Render)
	state, err := newDeviceRenderStateMode(ctx, device, configuration.Render, true)
	if err != nil {
		return nil, err
	}
	view, flush := r.bufferedWarningView()
	_, err = view.renderPrint(ctx, pageIndex, &configuration, state)
	result, err := state.output(err)
	if err != nil {
		return nil, err
	}
	flush()
	return result, nil
}

// RenderPrintSideDevice 将完整拼版纸面的高精度合成结果编码至指定目标ICC，共享全部源页资源预算
// 各放置保留独立源页颜色政策，目标冲突须显式设置覆盖，默认白色背景
// 入参: ctx 取消Context，nil采用Background, side 纸面布局, device 必需目标配置, options 打印及页面加载预算
// 返回: *DeviceImage 独立纸面设备图像，失败为nil, error 布局、资源、转换或取消错误
func (r *Reader) RenderPrintSideDevice(ctx context.Context, side *PrintSide, device *DeviceColorTarget, options *PrintRenderOptions) (*DeviceImage, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	var configuration PrintRenderOptions
	if options != nil {
		configuration = *options
	}
	configuration.Render = deviceRenderConfiguration(&configuration.Render)
	state, err := newDeviceRenderStateMode(ctx, device, configuration.Render, true)
	if err != nil {
		return nil, err
	}
	view, flush := r.bufferedWarningView()
	_, err = view.renderPrintSide(ctx, side, &configuration, state)
	result, err := state.output(err)
	if err != nil {
		return nil, err
	}
	flush()
	return result, nil
}

// PrintColorPlan 解析指定源页的有效颜色票据，不执行设备默认选择或颜色转换
// 入参: ctx 取消Context，nil采用Background, pageIndex 从零开始的全局页号, defaults 消费者基础设置, options 票据解析预算
// 返回: *PrintColorPlan 独立颜色计划，未声明时为nil, error 结构、引用、预算或取消错误
func (r *Reader) PrintColorPlan(ctx context.Context, pageIndex int, defaults *PrintSettings, options *PrintSettingsOptions) (*PrintColorPlan, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	settings, err := r.readPrintSettings(ctx, pageIndex, defaults, options)
	if err != nil {
		return nil, err
	}
	configuration, err := printSettingsOptions(ctx, options)
	if err != nil {
		return nil, err
	}
	plan, _, err := newPrintLayoutSettings(settings, configuration).extractColorPlan()
	return plan, err
}

// renderPrint 在调用方持有读锁时共用打印场景，设备输出不改写预览契约
// 入参: ctx 取消Context, pageIndex 从零开始的全局页号, options 打印参数, device 可选目标状态
// 返回: *image.NRGBA 预览，设备输出时为nil, error 设置、资源、绘制或取消错误
func (r *Reader) renderPrint(ctx context.Context, pageIndex int, options *PrintRenderOptions, device *deviceRenderState) (*image.NRGBA, error) {
	if r.closed {
		return nil, ErrClosed
	}
	configuration := PrintRenderOptions{}
	if options != nil {
		configuration = *options
	}
	if configuration.Render.Transform != nil {
		return nil, fmt.Errorf("%w: transform on print rendering", ErrInvalid)
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if configuration.Render.Background == nil {
		configuration.Render.Background = color.White
	}
	settings, transform, err := configuration.Render.settings(ctx)
	if err != nil {
		return nil, err
	}
	if configuration.Transform != nil {
		if !geometryFillMatrixFinite(*configuration.Transform) {
			return nil, fmt.Errorf("%w: print transform", ErrInvalid)
		}
		transform = transform.Mul(*configuration.Transform)
		if !geometryFillMatrixFinite(transform) {
			return nil, fmt.Errorf("%w: print transform range", ErrLimit)
		}
	}
	if device != nil {
		if err := device.apply(&settings); err != nil {
			return nil, err
		}
	}
	page, ticket, layout, err := r.readPrintPageHeader(ctx, pageIndex, configuration.Print)
	if err != nil {
		return nil, err
	}
	signatures, err := r.readPrintSignatures(settings.context, ticket, configuration.Signatures)
	if err != nil {
		return nil, err
	}
	if !signatures.Allowed {
		return nil, &PrintSignatureError{Report: signatures}
	}
	if signatures.NeedsErrorSheet {
		return nil, fmt.Errorf("%w: signature error sheet requires a print job plan", ErrUnsupported)
	}
	printConfig := printSettingsConfig{PrintSettingsOptions: configuration.Print.Settings, context: ctx}
	state, err := preparePrintPageState(ctx, ticket, printConfig, nil, PrintMedia{}, printPageStateOptions{
		validated:            true,
		stripPrivate:         configuration.Print.IgnoreUnsupportedFeatures,
		stripSignatures:      true,
		stripSinglePoster:    true,
		ignoreUnsupported:    configuration.Print.IgnoreUnsupportedFeatures,
		ignoreColorPlanError: device == nil && configuration.Print.IgnoreUnsupportedFeatures,
	})
	if err != nil {
		return nil, err
	}
	settings.outputColor = state.outputColor.Mode
	if device == nil && (configuration.Color != nil || state.colorPlan != nil && !configuration.Print.IgnoreUnsupportedFeatures) {
		return nil, fmt.Errorf("%w: print color requires explicit device output", ErrUnsupported)
	}
	if err := validatePrintLayoutFeatures(state.settings, configuration.Print.IgnoreUnsupportedFeatures); err != nil {
		return nil, err
	}
	var bounds image.Rectangle
	if configuration.Render.Region != nil {
		bounds = *configuration.Render.Region
	} else {
		bounds, err = renderPageBounds(&Page{Width: layout.Width, Height: layout.Height}, transform, settings.samples)
		if err != nil {
			return nil, err
		}
	}
	if _, err := validateSceneOutput(bounds, transform, settings); err != nil {
		return nil, err
	}
	if configuration.Render.Limits.MaxWork == 0 {
		settings.work = defaultScaledSceneWork(bounds, settings.samples, settings.work)
	}
	page, err = r.readPageSceneContentMode(page, false, true, nil, settings.context)
	if err != nil {
		return nil, err
	}
	watermarkOpts := configuration.Watermark
	if watermarkOpts != nil && watermarkOpts.ImageableOrigin == (Point{}) && (layout.ImageableArea.X != 0 || layout.ImageableArea.Y != 0) {
		copied := *watermarkOpts
		copied.ImageableOrigin = Point{X: layout.ImageableArea.X, Y: layout.ImageableArea.Y}
		watermarkOpts = &copied
	}
	watermarks := newPrintWatermarkRenderer(r, watermarkOpts, settings)
	elements, err := watermarks.elements(page.Part, page.Elements, state.watermark)
	if err != nil {
		return nil, err
	}
	content := &Canvas{ElementProperties: ElementProperties{Part: page.Part, Opacity: 1, Clip: renderBoxGeometry(layout.PageClip), RenderTransform: &layout.Transform}, Elements: elements}
	if device != nil {
		settings.printPlan = map[*Canvas]*PrintColorPlan{content: state.colorPlan}
		settings.printOptions = configuration.Color
	}
	if state.negative {
		settings.negative = map[*Canvas]bool{content: true}
	}
	media := &Canvas{ElementProperties: ElementProperties{Part: page.Part, Opacity: 1, Clip: renderBoxGeometry(layout.MediaClip)}, Elements: []Element{content}}
	result, err := r.renderLoadedElementsFonts([]Element{media}, transform, bounds, watermarks.remainingSettings(settings), watermarks.fonts)
	if err != nil {
		return nil, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return result, nil
}

// String 返回打印输出色彩模式名称
// 返回: string 模式名称
func (m PrintColorMode) String() string {
	switch m {
	case PrintColorOriginal:
		return "Original"
	case PrintColorPreserve:
		return "Preserve"
	case PrintColorGrayscale:
		return "Grayscale"
	case PrintColorMonochrome:
		return "Monochrome"
	default:
		return fmt.Sprintf("PrintColorMode(%d)", m)
	}
}

// ColorPlan 从已合并打印设置中提取颜色管理计划，不执行设备默认选择或颜色转换
// 入参: ctx 取消Context，nil采用Background, options 票据解析预算，nil采用默认值
// 返回: *PrintColorPlan 独立颜色计划，未声明时为nil, error 结构、引用、预算或取消错误
func (s *PrintSettings) ColorPlan(ctx context.Context, options *PrintSettingsOptions) (*PrintColorPlan, error) {
	ctx = normalizeContext(ctx)
	if s == nil {
		configuration, err := printSettingsOptions(ctx, options)
		if err != nil {
			return nil, err
		}
		return nil, checkContext(configuration.context)
	}
	_, result, err := printColorPlanSettings(ctx, s, options)
	return result, err
}

// scenePart 按严格包内URI加载普通页或辅助页，沿用相同的类型、资源及累计预算校验
// 入参: part 页面部件URI, budget 本次纸面共用的几何及资源容量
// 返回: *Page 独立页面, error URI、读取、绑定、必需资源、预算或取消错误
func (l *printSideXMLLoader) scenePart(part string, budget *printSideGeometryBudget) (*Page, error) {
	r := l.reader
	part, err := opcPartName(part)
	if err != nil {
		return nil, err
	}
	root, err := r.readFixedPartLoader(part, "fixedpage", "FixedPage", func(name string) (*xmlElement, error) {
		return l.read(name, false)
	}, l.context)
	if err != nil {
		return nil, err
	}
	page, err := parsePageHeader(root, part, r.format)
	if err != nil {
		return nil, err
	}
	graphLimits := r.limits
	if l.unlimitedNodes {
		graphLimits.MaxXMLNodes = l.nodes
	}
	page.resources, err = parseResourceGraphContext(part, root, r.format, graphLimits, l.dictionary, l.context)
	if err != nil {
		return nil, err
	}
	if err := checkContext(l.context); err != nil {
		return nil, err
	}
	parser := newSceneParser(r.format, page.resources)
	parser.shareSolid = true
	parser.budget = budget
	page.Elements, err = parser.parse(root)
	if err != nil {
		return nil, err
	}
	if _, err := r.validateRequiredResources(l.context, part, page.resources); err != nil {
		return nil, err
	}
	if err := checkContext(l.context); err != nil {
		return nil, err
	}
	return page, nil
}

// dictionary 每个不同字典只读取和预处理一次，跨页面复用不可变树
// 入参: part 字典部件URI
// 返回: *xmlElement 只读预处理字典, error 读取、校验、预算或取消错误
func (l *printSideXMLLoader) dictionary(part string) (*xmlElement, error) {
	if err := checkContext(l.context); err != nil {
		return nil, err
	}
	canonical, err := opcPartName(part)
	if err != nil {
		return nil, err
	}
	key := strings.ToLower(canonical)
	if root := l.dictionaries[key]; root != nil {
		return root, nil
	}
	root, err := l.reader.readResourceDictionaryLoader(canonical, func(name string) (*xmlElement, error) {
		return l.read(name, true)
	}, l.context)
	if err != nil {
		return nil, err
	}
	l.dictionaries[key] = root
	return root, nil
}

// read 先核对声明字节与剩余容量，再用剩余节点上限解析全部原始XML
// 入参: part 部件URI, dictionary 是否计入远程字典字节预算
// 返回: *xmlElement 原始树, error 读取、CRC、XML、预算或取消错误
func (l *printSideXMLLoader) read(part string, dictionary bool) (*xmlElement, error) {
	if err := checkContext(l.context); err != nil {
		return nil, err
	}
	canonical, err := opcPartName(part)
	if err != nil {
		return nil, err
	}
	size, err := l.reader.pkg.partSize(strings.ToLower(canonical))
	if err != nil {
		return nil, err
	}
	remaining := l.pageBytes
	unlimitedBytes := l.unlimitedPageBytes
	if dictionary {
		remaining = l.resourceBytes
		unlimitedBytes = l.unlimitedResourceBytes
	}
	limits := l.reader.limits
	if unlimitedBytes {
		limits.MaxPartBytes = min(remaining, renderUnlimitedBytes)
	} else {
		limits.MaxPartBytes = min(limits.MaxPartBytes, remaining, l.totalBytes)
	}
	if l.unlimitedNodes {
		limits.MaxXMLNodes = l.nodes
	} else {
		limits.MaxXMLNodes = min(limits.MaxXMLNodes, l.nodes)
	}
	if limits.MaxPartBytes < 1 || limits.MaxXMLNodes < 1 || size > uint64(limits.MaxPartBytes) {
		return nil, &PartError{Part: canonical, Err: fmt.Errorf("%w: print side XML capacity", ErrLimit)}
	}
	nodes := 0
	root, err := l.reader.pkg.readXMLPartLimits(canonical, l.context, limits, func(token xml.Token, node *xmlElement, start, end int64) error {
		if _, ok := token.(xml.StartElement); ok {
			nodes++
		}
		return nil
	})
	if err != nil {
		return nil, err
	}
	if !l.unlimitedNodes {
		l.nodes -= nodes
	}
	if !unlimitedBytes {
		l.totalBytes -= int64(size)
		if dictionary {
			l.resourceBytes -= int64(size)
		} else {
			l.pageBytes -= int64(size)
		}
	}
	return root, nil
}

// remainingSettings 将物化水印已消费的字形预算从最终正文绘制预算中扣除
// 入参: settings 原场景绘制参数，几何物化和最终栅格工作分别计费
// 返回: sceneRenderOptions 保留色彩及其他设置、使用剩余字形容量的绘制参数
func (r *printWatermarkRenderer) remainingSettings(settings sceneRenderOptions) sceneRenderOptions {
	settings.glyphs = min(settings.glyphs, r.glyphs)
	return settings
}

// elements 在源页空间物化并按叠放层级组合水印元素，不修改正文切片及调用方描述
// 入参: part 源页面部件, elements 原正文, watermark 水印描述，nil原样返回正文
// 返回: []Element 完整组合，错误时为nil, error 描述、字体、排版、物化预算或取消错误
func (r *printWatermarkRenderer) elements(part string, elements []Element, watermark *PrintWatermark) ([]Element, error) {
	if watermark == nil {
		return elements, nil
	}
	mark := *watermark
	canvas, _, err := r.materialize(part, mark, false)
	if err != nil {
		return nil, err
	}
	if err := r.charge(uint64(len(elements)) + 1); err != nil {
		return nil, err
	}
	result := make([]Element, 0, len(elements)+1)
	if mark.Layer == PrintWatermarkUnderlay {
		result = append(result, canvas)
	}
	result = append(result, elements...)
	if mark.Layer == PrintWatermarkOverlay {
		result = append(result, canvas)
	}
	return result, nil
}

// watermarkCanvas 独立物化源页水印为单层Canvas并返回叠放层级，不合并原页面元素
// 入参: part 源页面部件, watermark 水印描述
// 返回: *Canvas 水印独立画布, PrintWatermarkLayer 叠放层级, error 描述、字体、排版、预算或取消错误
func (r *printWatermarkRenderer) watermarkCanvas(part string, watermark *PrintWatermark) (*Canvas, PrintWatermarkLayer, error) {
	mark := *watermark
	canvas, _, err := r.materialize(part, mark, false)
	if err != nil {
		return nil, PrintWatermarkLayerUnknown, err
	}
	return canvas, mark.Layer, nil
}

// loadWatermarkFont 按已经由materialize校验过的FontData或包内FontURI加载并缓存水印字体
// 入参: part 源页面部件URI，用于解析相对FontURI
// 返回: *fontSource 只读字体源, string 规范化字体部件URI（外部字体为空）, error 配置、字体或预算错误
func (r *printWatermarkRenderer) loadWatermarkFont(part string) (*fontSource, string, error) {
	if len(r.options.FontData) > 0 {
		if r.externalLoaded {
			return r.externalFont, "", r.externalErr
		}
		if len(r.fonts.faces) >= r.fonts.maxFaces || r.fonts.remaining < 0 || int64(len(r.options.FontData)) > r.fonts.remaining {
			return nil, "", fmt.Errorf("%w: watermark font budget", ErrLimit)
		}
		face, err := parseFontFace(r.options.FontData, r.options.CollectionIndex)
		if err != nil {
			r.externalLoaded, r.externalErr = true, err
			return nil, "", err
		}
		var warning func(Diagnostic)
		if r.fonts.pkg != nil {
			warning = r.fonts.pkg.warning
		}
		source, err := newFontSourceWithWarning(face, "", warning)
		if err != nil {
			r.externalLoaded, r.externalErr = true, err
			return nil, "", err
		}
		r.fonts.remaining -= int64(len(r.options.FontData))
		r.fonts.maxFaces--
		r.externalFont, r.externalLoaded = source, true
		return source, "", nil
	}
	uri, index, hasIndex, err := ParseFontURI(r.options.FontURI)
	if err != nil {
		return nil, "", fmt.Errorf("watermark font URI: %w", err)
	}
	if !hasIndex && r.options.CollectionIndex != 0 {
		index, hasIndex = r.options.CollectionIndex, true
	} else if hasIndex && r.options.CollectionIndex != 0 && index != r.options.CollectionIndex {
		return nil, "", fmt.Errorf("%w: conflicting watermark collection index", ErrInvalid)
	}
	fontPart, err := resolvePart(part, uri)
	if err != nil {
		return nil, "", fmt.Errorf("watermark font part: %w", err)
	}
	if r.fonts.pkg == nil {
		return nil, "", fmt.Errorf("%w: watermark reader", ErrInvalid)
	}
	source, err := r.fonts.load(&Glyphs{ElementProperties: ElementProperties{Part: part, Opacity: 1}, FontURI: r.options.FontURI, FontPart: fontPart, CollectionIndex: index, HasCollectionIndex: hasIndex})
	if err != nil {
		return nil, "", err
	}
	return source, fontPart, nil
}

// materialize 完成水印字形布局、墨迹定位与轮廓物化，并按需导出合并几何及源页包围盒
// 入参: part 源页面部件URI, mark 水印值副本, wantLayout 是否同时构建PrintWatermarkLayout
// 返回: *Canvas 水印画布, *PrintWatermarkLayout 可选水印矢量布局, error 描述、字体、排版、预算或取消错误
func (r *printWatermarkRenderer) materialize(part string, mark PrintWatermark, wantLayout bool) (*Canvas, *PrintWatermarkLayout, error) {
	if err := validatePrintWatermarkDescriptor(mark); err != nil {
		return nil, nil, err
	}
	if err := r.charge(0); err != nil {
		return nil, nil, err
	}
	if r.options == nil || (r.options.FontURI == "" && len(r.options.FontData) == 0) {
		if r.options != nil && r.options.FontData != nil {
			return nil, nil, fmt.Errorf("%w: empty watermark font data", ErrInvalid)
		}
		return nil, nil, fmt.Errorf("%w: watermark needs an explicit package font or FontData and imageable origin", ErrUnsupported)
	}
	if r.options.FontURI != "" && len(r.options.FontData) > 0 {
		return nil, nil, fmt.Errorf("%w: watermark options cannot specify both FontURI and FontData", ErrInvalid)
	}
	if !finite2(r.options.ImageableOrigin.X, r.options.ImageableOrigin.Y) || (r.options.FontURI != "" && !utf8.ValidString(r.options.FontURI)) {
		return nil, nil, fmt.Errorf("%w: watermark configuration", ErrInvalid)
	}
	if r.options.Layout == nil {
		count := utf8.RuneCountInString(mark.Text)
		if count > r.glyphs || uint64(count) > r.work/2 {
			return nil, nil, fmt.Errorf("%w: watermark nominal layout capacity", ErrLimit)
		}
	}
	source, fontPart, err := r.loadWatermarkFont(part)
	if err != nil {
		return nil, nil, err
	}
	if err := r.charge(0); err != nil {
		return nil, nil, err
	}
	glyphs := &Glyphs{ElementProperties: ElementProperties{Part: part, Opacity: 1}, FontURI: r.options.FontURI, FontPart: fontPart, CollectionIndex: r.options.CollectionIndex, FontRenderingEmSize: mark.FontSize, Text: mark.Text}
	glyphs.Indices, err = r.layout(mark, source)
	if err != nil {
		return nil, nil, err
	}
	var run *glyphRun
	bitmapOnly := fontIsBitmapOnly(source.face)
	var bitmapSelection fontBitmapSelection
	var bitmapDecoder fontBitmapDecode
	if mark.Text != "" || len(glyphs.Indices) != 0 {
		yMax := source.glyphYMax
		if bitmapOnly {
			bitmapSelection, err = r.bitmapStrike(source, mark.FontSize, glyphs.IsSideways)
			if err != nil {
				return nil, nil, watermarkFontError(fontPart, err)
			}
			allowance := int(min(r.work, uint64(^uint(0)>>1)))
			bitmapDecoder = fontBitmapDecode{font: source.bitmaps, strike: &source.bitmaps.strikes[bitmapSelection.strike], path: make(map[uint16]bool), cache: make(map[uint16]fontBitmapDecoded), components: min(fontBitmapMaxComponents, allowance), pixels: min(fontBitmapMaxPixels, allowance)}
			yMax = func(gid uint16) (float64, error) {
				decoded, err := r.decodeBitmapGlyph(&bitmapDecoder, gid)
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
					return 0, fmt.Errorf("%w: watermark bitmap has no positioning metrics", ErrUnsupported)
				}
				return math.Round(float64(decoded.metrics.horizontal.bearingY)*bitmapSelection.scaleY) * float64(source.metrics.unitsPerEm) / float64(bitmapSelection.ppemY), nil
			}
		}
		run, err = resolveGlyphRunWithStep(glyphs, source.metrics, source.glyphIndex, yMax, r.glyphs, func() error {
			if err := r.charge(1); err != nil {
				return err
			}
			r.glyphs--
			return nil
		})
		if err != nil {
			return nil, nil, err
		}
	} else {
		run = &glyphRun{}
	}
	if err := r.resource(); err != nil {
		return nil, nil, err
	}
	brush := &Brush{Kind: BrushSolidColor, Part: part, Opacity: 1, Color: Color{Space: ColorSRGB, Alpha: 1, Components: []float64{float64(mark.Color.R) / 255, float64(mark.Color.G) / 255, float64(mark.Color.B) / 255}}}
	var paths []Element
	var ink Point
	hasInk := false
	for _, glyph := range run.glyphs {
		if bitmapOnly {
			items, left, present, err := r.bitmapGlyphPaths(source, bitmapSelection, &bitmapDecoder, glyph, run.sideways, part, brush)
			if err != nil {
				return nil, nil, watermarkFontError(fontPart, err)
			}
			paths = append(paths, items...)
			if present {
				if !hasInk {
					ink, hasInk = left, true
				} else {
					ink.X, ink.Y = min(ink.X, left.X), min(ink.Y, left.Y)
				}
			}
			continue
		}
		geometry, err := r.outline(source, glyph.gid)
		if err != nil {
			return nil, nil, watermarkFontError(fontPart, err)
		}
		figures := geometry.Figures[:0]
		var minX, maxY float64
		for _, figure := range geometry.Figures {
			if figure.IsFilled && len(figure.Segments) != 0 {
				box, err := (&Geometry{Figures: []GeometryFigure{figure}}).Bounds()
				if err != nil {
					return nil, nil, err
				}
				if box.Width == 0 || box.Height == 0 {
					continue
				}
				top := box.Y + box.Height
				if len(figures) == 0 {
					minX, maxY = box.X, top
				} else {
					minX, maxY = min(minX, box.X), max(maxY, top)
				}
				figures = append(figures, figure)
			}
		}
		if len(figures) == 0 {
			continue
		}
		geometry.Figures = figures
		left := glyph.matrix.Transform(Point{X: minX, Y: maxY})
		if !finite2(left.X, left.Y) {
			return nil, nil, fmt.Errorf("%w: watermark ink position", ErrLimit)
		}
		if !hasInk {
			ink, hasInk = left, true
		} else {
			ink.X, ink.Y = min(ink.X, left.X), min(ink.Y, left.Y)
		}
		if err := r.resource(); err != nil {
			return nil, nil, err
		}
		matrix := glyph.matrix
		paths = append(paths, &Path{ElementProperties: ElementProperties{Part: part, Opacity: 1, RenderTransform: &matrix}, Data: &geometry, Fill: brush})
	}
	sine, cosine := math.Sincos(mark.Angle * math.Pi / 180)
	rotation := Matrix{A: cosine, B: -sine, C: sine, D: cosine, E: r.options.ImageableOrigin.X + mark.Origin.X, F: r.options.ImageableOrigin.Y + mark.Origin.Y}
	matrix := rotation.Mul(Matrix{A: 1, D: 1, E: -ink.X, F: -ink.Y})
	if !geometryFillMatrixFinite(matrix) {
		return nil, nil, fmt.Errorf("%w: watermark positioning transform", ErrLimit)
	}
	alpha := float64(mark.Color.A) / 255
	if mark.HasTransparency {
		alpha *= 1 - mark.Transparency/100
	}
	if err := r.resource(); err != nil {
		return nil, nil, err
	}
	canvas := &Canvas{ElementProperties: ElementProperties{Part: part, Opacity: alpha, RenderTransform: &matrix}, Elements: paths}
	var layout *PrintWatermarkLayout
	if wantLayout {
		positions := make([]GlyphPosition, 0, len(run.glyphs))
		for _, glyph := range run.glyphs {
			pos, err := contentGlyphPosition(glyph, matrix, run.rtl, run.sideways)
			if err != nil {
				return nil, nil, err
			}
			positions = append(positions, pos)
		}
		merged := &Geometry{FillRule: GeometryNonZero}
		for _, item := range paths {
			p := item.(*Path)
			copied := Geometry{FillRule: p.Data.FillRule, Figures: make([]GeometryFigure, len(p.Data.Figures))}
			for i, fig := range p.Data.Figures {
				fig.Segments = slices.Clone(fig.Segments)
				copied.Figures[i] = fig
			}
			combined := strokePathCompose(matrix, *p.RenderTransform)
			if !geometryFillMatrixFinite(combined) {
				return nil, nil, fmt.Errorf("%w: watermark outline transform", ErrLimit)
			}
			if err := fontTransformOutline(&copied, combined); err != nil {
				return nil, nil, err
			}
			merged.Figures = append(merged.Figures, copied.Figures...)
		}
		var inkBounds Rect
		if len(merged.Figures) > 0 {
			inkBounds, err = merged.Bounds()
			if err != nil {
				return nil, nil, err
			}
		}
		layout = &PrintWatermarkLayout{
			Transform: matrix,
			InkBounds: inkBounds,
			FontSize:  mark.FontSize,
			Glyphs:    positions,
			Geometry:  merged,
		}
	}
	return canvas, layout, nil
}

// layout 获取并复制同一字体的簇映射，缺省只按Unicode选择字形而不重塑形
// 入参: mark 值副本, source 所选字体
// 返回: []GlyphCluster 独立且与Text一致的字形簇, error 回调、映射、预算或取消错误
func (r *printWatermarkRenderer) layout(mark PrintWatermark, source *fontSource) ([]GlyphCluster, error) {
	if r.options.Layout == nil {
		count := utf8.RuneCountInString(mark.Text)
		if count > r.glyphs {
			return nil, fmt.Errorf("%w: watermark nominal glyph count", ErrLimit)
		}
		if err := r.charge(uint64(count)); err != nil {
			return nil, err
		}
		clusters := make([]GlyphCluster, 0, count)
		for _, character := range mark.Text {
			if err := r.charge(0); err != nil {
				return nil, err
			}
			lookup := character
			switch character {
			case '\t', '\r', '\n', 0x85, 0x2028, 0x2029:
				lookup = ' '
			}
			gid, err := source.glyphIndex(lookup)
			if err != nil {
				return nil, err
			}
			units := 1
			if character > 0xffff {
				units = 2
			}
			clusters = append(clusters, GlyphCluster{CodeUnitCount: units, HasMapping: true, Glyphs: []GlyphIndex{{Index: gid, HasIndex: true}}})
		}
		return clusters, nil
	}
	clusters, err := r.options.Layout(r.context, mark)
	if canceled := r.charge(0); canceled != nil {
		return nil, canceled
	}
	if err != nil {
		return nil, err
	}
	if len(clusters) > r.glyphs {
		return nil, fmt.Errorf("%w: watermark layout cluster count", ErrLimit)
	}
	count := 0
	for _, cluster := range clusters {
		if len(cluster.Glyphs) > r.glyphs-count {
			return nil, fmt.Errorf("%w: watermark layout glyph count", ErrLimit)
		}
		count += len(cluster.Glyphs)
		if err := r.charge(uint64(len(cluster.Glyphs)) + 1); err != nil {
			return nil, err
		}
	}
	if mark.Text == "" && len(clusters) != 0 {
		return nil, fmt.Errorf("%w: watermark layout has glyphs without text", ErrInvalid)
	}
	if mark.Text != "" {
		if _, err := glyphRunCount(&Glyphs{Text: mark.Text, Indices: clusters, FontRenderingEmSize: mark.FontSize}, r.glyphs); err != nil {
			return nil, err
		}
	}
	owned := make([]GlyphCluster, len(clusters))
	for i, cluster := range clusters {
		owned[i] = cluster
		owned[i].Glyphs = append([]GlyphIndex(nil), cluster.Glyphs...)
	}
	return owned, nil
}

// outline 用既有字体解码器展开轮廓，并将解码工作计入整个打印请求的累计预算
// 入参: source 当前字体, gid 原始字形编号，保留缺字GID0
// 返回: Geometry 独立设计单位轮廓, error 字体、位图能力、预算或取消错误
func (r *printWatermarkRenderer) outline(source *fontSource, gid uint16) (Geometry, error) {
	if err := r.charge(1); err != nil {
		return Geometry{}, err
	}
	source.outlineOnce.Do(source.loadOutline)
	if source.outlineErr != nil {
		return Geometry{}, source.outlineErr
	}
	limit := int(min(r.work, uint64(^uint(0)>>1)))
	if limit == 0 {
		return Geometry{}, fmt.Errorf("%w: watermark outline work", ErrLimit)
	}
	if source.trueType != nil {
		budget := &trueTypeBudget{context: r.context, workLimit: limit}
		glyph, err := source.trueType.load(gid, budget)
		r.work -= uint64(budget.work)
		if err != nil {
			return Geometry{}, err
		}
		geometry, err := trueTypeGeometryWithStep(glyph.points, glyph.endPoints, r.reserveGeometry)
		if err != nil {
			return Geometry{}, err
		}
		_, bearing, err := source.metrics.horizontal(glyph.metricsGlyph)
		if err != nil {
			return Geometry{}, err
		}
		if err := fontTransformOutline(&geometry, Matrix{A: 1, D: 1, E: float64(bearing) - glyph.metricsBounds.X}); err != nil {
			return Geometry{}, err
		}
		return geometry, nil
	}
	if source.cff.paintType != 0 {
		return Geometry{}, fmt.Errorf("%w: watermark CFF PaintType", ErrUnsupported)
	}
	glyph, err := r.cffGlyph(source.cff, gid, &limit)
	consumed := min(r.work, uint64(^uint(0)>>1)) - uint64(limit)
	r.work -= consumed
	if err != nil {
		return Geometry{}, err
	}
	matrix, err := source.cff.designMatrix(gid, source.metrics.unitsPerEm)
	if err != nil {
		return Geometry{}, err
	}
	if err := fontTransformOutline(&glyph.geometry, matrix); err != nil {
		return Geometry{}, err
	}
	return glyph.geometry, nil
}

// bitmapStrike 按内容字号与书写方向优先匹配精确EBLC或EBSC代用strike，无匹配时按欧氏距离选取最近strike
// 入参: source 已加载纯位图字体, size 九十六dpi内容字号, sideways 是否采用竖排方向标志
// 返回: fontBitmapSelection 选中的strike与比例, error 尺寸、字体或预算错误
func (r *printWatermarkRenderer) bitmapStrike(source *fontSource, size float64, sideways bool) (fontBitmapSelection, error) {
	if !finite1(size) || size <= 0 {
		return fontBitmapSelection{}, fmt.Errorf("%w: bitmap watermark requires positive finite size", ErrUnsupported)
	}
	if err := r.charge(uint64(source.face.tables["EBLC"].length) + uint64(source.face.tables["EBSC"].length) + 1); err != nil {
		return fontBitmapSelection{}, err
	}
	rounded := math.Round(size)
	if rounded >= 1 && rounded <= 255 && math.Abs(size-rounded) <= 1e-9 {
		selection, present, err := source.selectBitmapStrikeWithWork(uint16(rounded), uint16(rounded), sideways, r.charge)
		if err != nil {
			return fontBitmapSelection{}, err
		}
		if present {
			return selection, nil
		}
	}
	if err := source.loadBitmaps(r.charge); err != nil {
		return fontBitmapSelection{}, err
	}
	if source.bitmaps == nil || len(source.bitmaps.strikes) == 0 {
		return fontBitmapSelection{}, fmt.Errorf("%w: no matching watermark bitmap strike", ErrUnsupported)
	}
	if err := r.charge(uint64(len(source.bitmaps.strikes))); err != nil {
		return fontBitmapSelection{}, err
	}
	wantFlag := uint8(fontBitmapFlagHorizontal)
	if sideways {
		wantFlag = fontBitmapFlagVertical
	}
	best, bestDist := -1, math.Inf(1)
	for _, matchDirection := range []bool{true, false} {
		for i, candidate := range source.bitmaps.strikes {
			if candidate.ppemX == 0 || candidate.ppemY == 0 {
				continue
			}
			if matchDirection && candidate.flags&wantFlag == 0 {
				continue
			}
			dist := fastHypot(float64(candidate.ppemX)-size, float64(candidate.ppemY)-size)
			if best < 0 || dist < bestDist {
				best, bestDist = i, dist
			}
		}
		if best >= 0 {
			break
		}
	}
	if best < 0 {
		return fontBitmapSelection{}, fmt.Errorf("%w: no matching watermark bitmap strike", ErrUnsupported)
	}
	strike := source.bitmaps.strikes[best]
	return fontBitmapSelection{strike: best, ppemX: strike.ppemX, ppemY: strike.ppemY, scaleX: 1, scaleY: 1}, nil
}

// decodeBitmapGlyph 在水印累计工作预算内解码并缓存单个位图字形
// 入参: decoder 复用位图解码器, gid 字形编号
// 返回: fontBitmapDecoded 解码后的掩码与度量, error 缺失、解码或预算错误
func (r *printWatermarkRenderer) decodeBitmapGlyph(decoder *fontBitmapDecode, gid uint16) (fontBitmapDecoded, error) {
	if err := r.charge(0); err != nil {
		return fontBitmapDecoded{}, err
	}
	allowance := int(min(r.work, uint64(^uint(0)>>1)))
	decoder.components = min(decoder.components, allowance)
	decoder.pixels = min(decoder.pixels, allowance)
	beforeComponents, beforePixels := decoder.components, decoder.pixels
	decoded, present, err := decoder.decode(gid)
	if charged := r.charge(uint64(beforeComponents-decoder.components) + uint64(beforePixels-decoder.pixels)); charged != nil {
		return fontBitmapDecoded{}, charged
	}
	if err != nil {
		return fontBitmapDecoded{}, err
	}
	if !present {
		return fontBitmapDecoded{}, fmt.Errorf("%w: watermark bitmap glyph %d is absent", ErrUnsupported, gid)
	}
	return decoded, nil
}

// bitmapGlyphPaths 使用已选strike与解码器将单个位图字形按横竖排度量转换为缩放后的像素行程路径
// 入参: source 字体, selection 已选strike与缩放, decoder 复用解码器, glyph 已定位字形, sideways 是否竖排, part 源页面部件, brush 不透明颜色
// 返回: []Element 像素行程路径, Point 实际非零像素左上角, bool 是否有墨迹, error 度量、数值或预算错误
func (r *printWatermarkRenderer) bitmapGlyphPaths(source *fontSource, selection fontBitmapSelection, decoder *fontBitmapDecode, glyph positionedGlyph, sideways bool, part string, brush *Brush) ([]Element, Point, bool, error) {
	if err := r.charge(1); err != nil {
		return nil, Point{}, false, err
	}
	decoded, err := r.decodeBitmapGlyph(decoder, glyph.gid)
	if err != nil {
		return nil, Point{}, false, err
	}
	metrics := decoded.metrics
	if decoded.mask == nil || decoded.mask.Rect.Empty() || metrics.width == 0 || metrics.height == 0 {
		return nil, Point{}, false, nil
	}
	axis := metrics.horizontal
	local := glyph.matrix
	vertical := sideways && metrics.hasVertical
	if vertical {
		axis = metrics.vertical
		local.E, local.F = glyph.origin.X, glyph.origin.Y
	} else if !metrics.hasHorizontal {
		return nil, Point{}, false, fmt.Errorf("%w: watermark bitmap has no horizontal bearing", ErrUnsupported)
	}
	width := int(math.Round(float64(metrics.width) * selection.scaleX))
	height := int(math.Round(float64(metrics.height) * selection.scaleY))
	if width == 0 || height == 0 {
		return nil, Point{}, false, nil
	}
	unitsX := float64(source.metrics.unitsPerEm) / float64(selection.ppemX)
	unitsY := float64(source.metrics.unitsPerEm) / float64(selection.ppemY)
	bearingY := math.Round(float64(axis.bearingY) * selection.scaleY)
	if vertical {
		bearingY = -bearingY
	}
	pixels := Matrix{A: unitsX, D: -unitsY, E: math.Round(float64(axis.bearingX)*selection.scaleX) * unitsX, F: bearingY * unitsY}
	pixelTransform := strokePathCompose(local, strokePathCompose(pixels, Matrix{A: selection.scaleX, D: selection.scaleY}))
	if !geometryFillMatrixFinite(pixelTransform) {
		return nil, Point{}, false, fmt.Errorf("%w: watermark bitmap transform range", ErrLimit)
	}
	mask := decoded.mask
	var coverage [256]Geometry
	var minX, minY, maxX, maxY int
	hasInk := false
	for y := mask.Rect.Min.Y; y < mask.Rect.Max.Y; y++ {
		if err := r.charge(uint64(mask.Rect.Dx())); err != nil {
			return nil, Point{}, false, err
		}
		for x := mask.Rect.Min.X; x < mask.Rect.Max.X; {
			alpha := mask.AlphaAt(x, y).A
			end := x + 1
			for end < mask.Rect.Max.X && mask.AlphaAt(end, y).A == alpha {
				end++
			}
			if alpha != 0 {
				if r.edges < 3 {
					return nil, Point{}, false, fmt.Errorf("%w: watermark bitmap edges", ErrLimit)
				}
				if err := r.charge(4); err != nil {
					return nil, Point{}, false, err
				}
				r.edges -= 3
				box := Rect{X: float64(x), Y: float64(y), Width: float64(end - x), Height: 1}
				geometry := &coverage[alpha]
				geometry.FillRule = GeometryNonZero
				geometry.Figures = append(geometry.Figures, renderBoxGeometry(box).Figures[0])
				if !hasInk {
					minX, minY, maxX, maxY, hasInk = x, y, end, y+1, true
				} else {
					minX, minY = min(minX, x), min(minY, y)
					maxX, maxY = max(maxX, end), max(maxY, y+1)
				}
			}
			x = end
		}
	}
	var ink Point
	if hasInk {
		corners := [4]Point{
			pixelTransform.Transform(Point{X: float64(minX), Y: float64(minY)}),
			pixelTransform.Transform(Point{X: float64(maxX), Y: float64(minY)}),
			pixelTransform.Transform(Point{X: float64(minX), Y: float64(maxY)}),
			pixelTransform.Transform(Point{X: float64(maxX), Y: float64(maxY)}),
		}
		for i, corner := range corners {
			if !finite2(corner.X, corner.Y) {
				return nil, Point{}, false, fmt.Errorf("%w: watermark bitmap pixel overflow", ErrLimit)
			}
			if i == 0 {
				ink = corner
			} else {
				ink.X, ink.Y = min(ink.X, corner.X), min(ink.Y, corner.Y)
			}
		}
	}
	var paths []Element
	for alpha := 1; alpha < len(coverage); alpha++ {
		if len(coverage[alpha].Figures) == 0 {
			continue
		}
		if err := r.resource(); err != nil {
			return nil, Point{}, false, err
		}
		matrix := pixelTransform
		paths = append(paths, &Path{ElementProperties: ElementProperties{Part: part, Opacity: float64(alpha) / 255, RenderTransform: &matrix}, Data: &coverage[alpha], Fill: brush})
	}
	return paths, ink, hasInk, nil
}

// cffGlyph 在同一Type2累计预算内解析普通字形及合法的非嵌套seac组合
// 入参: font 已解析CFF字体, gid 当前字形, remaining 剩余解码工作
// 返回: *type2Glyph 独立原始轮廓, error 程序、组合或预算错误
func (r *printWatermarkRenderer) cffGlyph(font *cffFont, gid uint16, remaining *int) (*type2Glyph, error) {
	if font.charstringType != 2 {
		return nil, fmt.Errorf("%w: watermark CFF CharstringType %g", ErrUnsupported, font.charstringType)
	}
	geometryStep := func(edges int) error {
		if err := checkContext(r.context); err != nil {
			return err
		}
		if edges > r.edges || *remaining <= 0 {
			return fmt.Errorf("%w: watermark CFF geometry capacity", ErrLimit)
		}
		r.edges -= edges
		*remaining -= 1
		return nil
	}
	decode := func(index uint16) (*type2Glyph, error) {
		private := font.top.private
		if font.cid {
			private = font.fontDict[font.fdSelect[index]].private
		}
		return parseType2(font.charstrings[index], type2Context{globalSubr: font.set.globalSubr, localSubr: private.localSubr, defaultWidth: private.defaultWidth, nominalWidth: private.nominalWidth, randomSeed: private.randomSeed, context: r.context, work: remaining, geometryStep: geometryStep})
	}
	glyph, err := decode(gid)
	if err != nil || glyph.seac == nil {
		return glyph, err
	}
	if font.cid {
		return nil, fmt.Errorf("%w: CID CFF watermark seac", ErrInvalid)
	}
	for i, code := range []byte{glyph.seac.base, glyph.seac.accent} {
		sid := cffStandardSID(code)
		index, present := font.charset.glyph(sid)
		if sid == 0 || !present {
			return nil, fmt.Errorf("%w: missing watermark CFF seac component", ErrInvalid)
		}
		component, err := decode(index)
		if err != nil {
			return nil, err
		}
		if component.seac != nil {
			return nil, fmt.Errorf("%w: nested watermark CFF seac", ErrInvalid)
		}
		if i == 1 {
			if err := cffTranslateGlyph(&component.geometry, glyph.seac.offset); err != nil {
				return nil, err
			}
		}
		glyph.geometry.Figures = append(glyph.geometry.Figures, component.geometry.Figures...)
	}
	glyph.seac = nil
	return glyph, nil
}

// charge 检查取消并扣除累计物化工作，不因透明水印或空输出区域省略验证
// 入参: count 本步骤工作量
// 返回: error 取消或累计预算不足错误
func (r *printWatermarkRenderer) charge(count uint64) error {
	if err := checkContext(r.context); err != nil {
		return err
	}
	if count > r.work {
		return fmt.Errorf("%w: watermark materialization work", ErrLimit)
	}
	r.work -= count
	return nil
}

// resource 在追加画刷或绘制元素前检查累计资源外壳容量
// 返回: error 资源容量、工作或取消错误
func (r *printWatermarkRenderer) resource() error {
	if err := r.charge(1); err != nil {
		return err
	}
	if r.resources <= 0 {
		return fmt.Errorf("%w: watermark materialization resources", ErrLimit)
	}
	r.resources--
	return nil
}

// reserveGeometry 在追加一个子路径或语义段前预留累计容量，包括不产生墨迹的退化轮廓
// 入参: edges 本次语义段数，子路径为零、线段为一
// 返回: error 几何物化预算或取消错误
func (r *printWatermarkRenderer) reserveGeometry(edges int) error {
	if edges > r.edges {
		return fmt.Errorf("%w: watermark materialization edges", ErrLimit)
	}
	if err := r.charge(1); err != nil {
		return err
	}
	r.edges -= edges
	return nil
}

// computeLayout 按已校验且拆解完成的布局票据计算单页物理正面布局及可选的旋转背面布局，不再重复整树校验
// 入参: config 票据解析配置, page 页面头, media 物理介质, computeBack 是否计算非对称背面布局
// 返回: error 页面、介质或布局错误
func (s *preparedPrintPageState) computeLayout(config printSettingsConfig, page *Page, media PrintMedia, computeBack bool) error {
	if err := checkContext(config.context); err != nil {
		return err
	}
	if err := validatePrintLayoutPageMedia(config, page, media); err != nil {
		return err
	}
	control := newPrintLayoutSettings(s.settings, config)
	layout, rotation, err := control.layoutWithRotation(page, media)
	if err != nil {
		return err
	}
	s.layout = layout
	s.rotation = rotation
	if computeBack {
		if backClip := printRotateBox180(layout.MediaClip, layout.Width, layout.Height); backClip != layout.MediaClip {
			backMedia := media
			backMedia.Width, backMedia.Height = layout.Width, layout.Height
			backMedia.ImageableArea = &backClip
			backLayout, _, err := control.layoutWithRotation(page, backMedia)
			if err != nil {
				return err
			}
			s.backLayout = backLayout
		}
	}
	return nil
}

// collect 先校验累计输入规模和Framework，再按原始索引建立参数表及标准引用
// 返回: []printResourceReference 完整结果, error 结构、标识、预算或取消错误
func (c *printResourceCollector) collect() ([]printResourceReference, error) {
	if err := c.scan(c.document.model.Elements, 2); err != nil {
		return nil, err
	}
	mode := printDocumentTicket
	if c.document.capabilities {
		mode = printDocumentCapabilities
	}
	validated, err := validatePrintSettingsModel(c.document.model, c.options, mode)
	if err != nil {
		return nil, err
	}
	if err := validatePrintSettingsOutputBudget(validated, c.options, mode); err != nil {
		return nil, err
	}
	parameterKind := PrintSettingParameterInit
	if c.document.capabilities {
		parameterKind = PrintSettingParameterDef
	}
	for i := range c.document.model.Elements {
		if err := checkContext(c.options.context); err != nil {
			return nil, err
		}
		element := &c.document.model.Elements[i]
		if c.inScope(element.Name) && element.Kind == parameterKind {
			path := []int{i, 0}
			if c.document.capabilities {
				path = nil
				for j := range element.Children {
					property := &element.Children[j]
					if property.Kind == PrintSettingProperty && printFrameworkSpace(property.Name.Space) && property.Name.Local == "DefaultValue" {
						path = []int{i, j, 0}
					}
				}
			}
			if err := c.reserve(int64(len(path)) * 8); err != nil {
				return nil, err
			}
			c.parameters[printCanonicalKey(element.Name)] = path
		}
	}
	for i := range c.document.model.Elements {
		if err := checkContext(c.options.context); err != nil {
			return nil, err
		}
		element := &c.document.model.Elements[i]
		if !c.inScope(element.Name) {
			continue
		}
		if element.Kind == parameterKind {
			for _, rule := range printResourceRules {
				if printPublicKeywordSpace(element.Name.Space) && element.Name.Local == rule.parameter {
					if err := c.parameter(element.Name, rule.kind); err != nil {
						return nil, err
					}
					break
				}
			}
			continue
		}
		if err := c.features(element, []int{i}); err != nil {
			return nil, err
		}
	}
	if err := checkContext(c.options.context); err != nil {
		return nil, err
	}
	return c.references, nil
}

// features 递归遍历设置子树并按标准Feature与Option路径收集资源引用
// 入参: element 当前设置, path 当前设置在原模型中的路径
// 返回: error 引用、预算或取消错误
func (c *printResourceCollector) features(element *PrintSetting, path []int) error {
	if err := checkContext(c.options.context); err != nil {
		return err
	}
	if element.Kind == PrintSettingFeature {
		for _, rule := range printResourceRules {
			if rule.feature == "" || !printPublicKeywordSpace(element.Name.Space) || element.Name.Local != rule.feature {
				continue
			}
			for i := range element.Children {
				option := &element.Children[i]
				if option.Kind != PrintSettingOption || !printPublicKeywordSpace(option.Name.Space) || !slices.Contains(rule.options, option.Name.Local) {
					continue
				}
				for j := range option.Children {
					property := &option.Children[j]
					if property.Kind != PrintSettingScoredProperty || !printPublicKeywordSpace(property.Name.Space) || property.Name.Local != rule.property {
						continue
					}
					for k := range property.Children {
						value := &property.Children[k]
						if value.Kind == PrintSettingValue {
							if err := c.value(append(path[:len(path):len(path)], i, j, k), rule.kind); err != nil {
								return err
							}
						} else if value.Kind == PrintSettingParameterRef {
							if err := c.parameter(value.Name, rule.kind); err != nil {
								return err
							}
						}
					}
				}
			}
		}
	}
	for i := range element.Children {
		if err := c.features(&element.Children[i], append(path, i)); err != nil {
			return err
		}
	}
	return nil
}

// scan 在复制XML或建立索引前累计计算全部输入，包括被层级过滤的设置与私有内容
// 入参: elements 当前层内容, depth 包含Framework根的XML深度
// 返回: error 节点、深度、字符串总量或取消错误
func (c *printResourceCollector) scan(elements []PrintSetting, depth int) error {
	for i := range elements {
		if err := checkContext(c.options.context); err != nil {
			return err
		}
		if c.nodes >= c.options.Limits.MaxXMLNodes || depth > c.options.Limits.MaxXMLDepth {
			return fmt.Errorf("%w: print resource input complexity", ErrLimit)
		}
		c.nodes++
		element := &elements[i]
		for _, text := range []string{element.Name.Space, element.Name.Local} {
			if err := c.reserve(int64(len(text))); err != nil {
				return err
			}
		}
		if err := c.namespace(element.Name.Space); err != nil {
			return err
		}
		if element.Value != nil {
			for _, text := range []string{element.Value.Type.Space, element.Value.Type.Local, element.Value.Text, element.Value.QName.Space, element.Value.QName.Local} {
				if err := c.reserve(int64(len(text))); err != nil {
					return err
				}
			}
			for _, space := range []string{printValueNS, xsiNamespace, element.Value.Type.Space, element.Value.QName.Space} {
				if err := c.namespace(space); err != nil {
					return err
				}
			}
		}
		if len(element.Children) != 0 {
			if err := c.scan(element.Children, depth+1); err != nil {
				return err
			}
		}
	}
	return nil
}

// namespace 累计约束模型编码所需的不同命名空间，不为每个子树重置绑定限额
// 入参: space 已计入字符串总量的命名空间，空值不占绑定
// 返回: error 绑定预算错误
func (c *printResourceCollector) namespace(space string) error {
	if space == "" || c.namespaces[space] {
		return nil
	}
	if len(c.namespaces) >= c.options.Limits.MaxXMLBindings {
		return fmt.Errorf("%w: print resource namespace budget", ErrLimit)
	}
	c.namespaces[space] = true
	return nil
}

// reserve 累计输入字符串及输出URI和路径的存储量，采用减法避免整数溢出
// 入参: size 本次新增字节数
// 返回: error 总量错误
func (c *printResourceCollector) reserve(size int64) error {
	limit := min(c.options.Limits.MaxMetadataBytes, c.options.Limits.MaxPartBytes, c.options.Limits.MaxPackageBytes)
	if size < 0 || size > limit-c.bytes {
		return fmt.Errorf("%w: print resource byte budget", ErrLimit)
	}
	c.bytes += size
	return nil
}

// inScope 按关键字约定的作用域前缀过滤根设置，与现有票据解析保持一致
// 入参: name 根设置的展开名称
// 返回: bool 是否保留该设置
func (c *printResourceCollector) inScope(name xml.Name) bool {
	scope := printKeywordScope(name)
	return c.document.capabilities || c.document.scope == PrintScopeUnknown || scope == PrintScopeUnknown || scope >= c.document.scope
}

// parameter 定位显式初始化或能力默认值，不补造设备参数，不把空值解释为包根
// 入参: name 实际参数名称, kind 标准位置确定的资源用途
// 返回: error 未初始化参数、定义、资源或预算错误
func (c *printResourceCollector) parameter(name xml.Name, kind printResourceKind) error {
	path, exists := c.parameters[printCanonicalKey(name)]
	if !exists {
		return fmt.Errorf("%w: print resource parameter {%s}%s is not initialized", ErrUnsupported, name.Space, name.Local)
	}
	if len(path) == 0 {
		return fmt.Errorf("%w: missing print resource default", ErrInvalid)
	}
	return c.value(path, kind)
}

// value 校验资源字符串和严格OPC部件名，并保存独立定位路径，不合并共享初始化值
// 入参: path 原模型中的Value路径, kind 资源用途
// 返回: error 字符串类型、能力默认值、部件名或引用预算错误
func (c *printResourceCollector) value(path []int, kind printResourceKind) error {
	elements := c.document.model.Elements
	var element *PrintSetting
	for _, index := range path {
		if index < 0 || index >= len(elements) {
			return fmt.Errorf("%w: print resource value path", ErrInvalid)
		}
		element = &elements[index]
		elements = element.Children
	}
	if element == nil || element.Kind != PrintSettingValue || element.Value == nil {
		return fmt.Errorf("%w: print resource value", ErrInvalid)
	}
	value := element.Value
	if value.Type != (xml.Name{}) && value.Type != (xml.Name{Space: printValueNS, Local: "string"}) || value.QName != (xml.Name{}) {
		return fmt.Errorf("%w: print resource string type", ErrInvalid)
	}
	if value.Text == "" {
		return nil
	}
	uri, err := opcPartName(value.Text)
	if err != nil {
		return err
	}
	if len(c.references) >= c.options.Limits.MaxPartCount {
		return fmt.Errorf("%w: print resource reference budget", ErrLimit)
	}
	if err := c.reserve(int64(len(uri)) + int64(len(path))*8); err != nil {
		return err
	}
	c.references = append(c.references, printResourceReference{path: slices.Clone(path), uri: uri, kind: kind})
	return nil
}

// printColors 读取源页反色和目标页颜色设置，二者分别在源页合成和目标栅格输出阶段执行
// 返回: bool 是否反色, PrintColor 目标纸面设置, error 结构、类型、范围或能力错误
func (s *printLayoutSettings) printColors() (bool, PrintColor, error) {
	negative, err := s.choice("PageNegativeImage", "None", "None", "Negative")
	if err != nil {
		return false, PrintColor{}, err
	}
	option, feature, err := s.option(s.model.Elements, "PageOutputColor")
	if err != nil || option == nil {
		return negative == "Negative", PrintColor{}, err
	}
	for _, child := range feature.Children {
		if child.Kind == PrintSettingFeature {
			return false, PrintColor{}, fmt.Errorf("%w: print output color subfeature", ErrUnsupported)
		}
	}
	if err := printOptionProperties(option, "DeviceBitsPerPixel", "DriverBitsPerPixel"); err != nil {
		return false, PrintColor{}, err
	}
	result := PrintColor{}
	if !printPublicKeywordSpace(option.Name.Space) {
		return false, result, fmt.Errorf("%w: private print output color", ErrUnsupported)
	}
	switch option.Name.Local {
	case "Color":
		result.Mode = PrintColorPreserve
	case "Grayscale":
		result.Mode = PrintColorGrayscale
	case "Monochrome":
		result.Mode = PrintColorMonochrome
	default:
		return false, result, fmt.Errorf("%w: print output color option %s", ErrUnsupported, option.Name.Local)
	}
	for _, field := range []struct {
		name  string
		value *int
	}{
		{"DeviceBitsPerPixel", &result.DeviceBitsPerPixel},
		{"DriverBitsPerPixel", &result.DriverBitsPerPixel},
	} {
		value, err := s.scored(option, field.name)
		if err != nil {
			return false, PrintColor{}, err
		}
		if value == nil {
			continue
		}
		*field.value, err = s.integer(value, field.name, int(^uint(0)>>1))
		if err != nil {
			return false, PrintColor{}, err
		}
	}
	if err := validatePrintColor(result); err != nil {
		return false, PrintColor{}, err
	}
	return negative == "Negative", result, checkContext(s.options.context)
}

// extractColorPlan 在已校验票据模型上直接提取标准颜色计划与是否存在颜色计划声明，不重复整树校验
// 返回: *PrintColorPlan 独立颜色计划，未声明为nil, bool 是否存在颜色计划相关元素, error 格式、预算或能力错误
func (s *printLayoutSettings) extractColorPlan() (*PrintColorPlan, bool, error) {
	p := &PrintColorPlan{}
	features := []struct {
		name    string
		output  *string
		allowed []string
	}{
		{"PageColorManagement", &p.Management, printAllowedColorManagements},
		{"PageDeviceColorSpaceUsage", &p.DeviceUsage, []string{PrintColorDeviceUsageMatchToDefault, PrintColorDeviceUsageOverrideDeviceDefault}},
		{"PageBlendColorSpace", &p.BlendSpace, []string{PrintColorBlendSpaceSRGB, PrintColorBlendSpaceScRGB, PrintColorBlendSpaceICCProfile}},
		{"PageSourceColorProfile", &p.SourceSpace, []string{PrintColorSourceSpaceNone, PrintColorSourceSpaceRGB, PrintColorSourceSpaceCMYK}},
		{"PageDestinationColorProfile", &p.DestinationMode, []string{PrintColorDestinationModeApplication, PrintColorDestinationModeDriverConfiguration}},
	}
	for _, f := range features {
		option, err := s.leafOption(s.model.Elements, f.name)
		if err != nil {
			return nil, false, err
		}
		if option == nil {
			continue
		}
		if !printPublicKeywordSpace(option.Name.Space) {
			return nil, false, fmt.Errorf("%w: private print color option", ErrUnsupported)
		}
		if !slices.Contains(f.allowed, option.Name.Local) {
			return nil, false, fmt.Errorf("%w: print color option %s", ErrUnsupported, option.Name.Local)
		}
		*f.output = option.Name.Local
		var names []string
		switch f.name {
		case "PageBlendColorSpace":
			if p.BlendSpace == PrintColorBlendSpaceICCProfile {
				names = []string{"URI"}
			}
		case "PageSourceColorProfile":
			if p.SourceSpace != PrintColorSourceSpaceNone {
				names = []string{"SourceColorProfileURI", "SourceColorProfileEmbedded"}
			}
		case "PageDestinationColorProfile":
			if p.DestinationMode == PrintColorDestinationModeApplication {
				names = []string{"DestinationColorProfileURI", "DestinationColorProfileEmbedded"}
			}
		}
		if err := printOptionProperties(option, names...); err != nil {
			return nil, false, err
		}
	}
	intent, err := s.leafOption(s.model.Elements, "PageICMRenderingIntent")
	if err != nil {
		return nil, false, err
	}
	if intent != nil {
		if err := printOptionProperties(intent); err != nil {
			return nil, false, err
		}
		if !printPublicKeywordSpace(intent.Name.Space) {
			return nil, false, fmt.Errorf("%w: private print rendering intent", ErrUnsupported)
		}
		switch intent.Name.Local {
		case "Photographs":
			p.Intent = IntentPerceptual
		case "RelativeColorimetric":
			p.Intent = IntentRelativeColorimetric
		case "BusinessGraphics":
			p.Intent = IntentSaturation
		case "AbsoluteColorimetric":
			p.Intent = IntentAbsoluteColorimetric
		default:
			return nil, false, fmt.Errorf("%w: print rendering intent", ErrUnsupported)
		}
	}
	remaining := min(s.options.Limits.MaxPartBytes, s.options.Limits.MaxMetadataBytes, s.options.Limits.MaxPackageBytes)
	if value := printParamValue(s.values, "PageDeviceColorSpaceProfileURI"); value != nil {
		p.Device, err = printColorProfileValue(value, false, &remaining)
		if err != nil {
			return nil, false, err
		}
	}
	for _, f := range []struct {
		feature, uri, embedded string
		output                 *PrintColorProfile
		selected               bool
	}{
		{"PageBlendColorSpace", "URI", "", &p.Blend, p.BlendSpace == PrintColorBlendSpaceICCProfile},
		{"PageSourceColorProfile", "SourceColorProfileURI", "SourceColorProfileEmbedded", &p.Source, p.SourceSpace == PrintColorSourceSpaceRGB || p.SourceSpace == PrintColorSourceSpaceCMYK},
		{"PageDestinationColorProfile", "DestinationColorProfileURI", "DestinationColorProfileEmbedded", &p.Destination, p.DestinationMode == PrintColorDestinationModeApplication},
	} {
		if !f.selected {
			continue
		}
		if err := checkContext(s.options.context); err != nil {
			return nil, false, err
		}
		option, _, e := s.option(s.model.Elements, f.feature)
		if e != nil {
			return nil, false, e
		}
		if option == nil {
			return nil, false, fmt.Errorf("%w: missing print color option %s", ErrInvalid, f.feature)
		}
		uri, e := s.scored(option, f.uri)
		if e != nil {
			return nil, false, e
		}
		var embedded *PrintValue
		if f.embedded != "" {
			embedded, e = s.scored(option, f.embedded)
			if e != nil {
				return nil, false, e
			}
		}
		if uri == nil && embedded == nil {
			return nil, false, fmt.Errorf("%w: missing print color profile", ErrUnsupported)
		}
		if uri != nil && embedded != nil {
			return nil, false, fmt.Errorf("%w: ambiguous print color profile", ErrUnsupported)
		}
		if uri != nil {
			*f.output, err = printColorProfileValue(uri, false, &remaining)
		} else {
			*f.output, err = printColorProfileValue(embedded, true, &remaining)
		}
		if err != nil {
			return nil, false, err
		}
	}
	present := false
	for _, value := range s.model.Elements {
		if printColorPlanName(value.Name) && (value.Kind == PrintSettingFeature || value.Kind == PrintSettingParameterInit) {
			parameter := strings.HasSuffix(value.Name.Local, "URI") || strings.HasSuffix(value.Name.Local, "Embedded")
			if parameter != (value.Kind == PrintSettingParameterInit) {
				return nil, false, fmt.Errorf("%w: print color keyword kind", ErrInvalid)
			}
			if parameter && (len(value.Children) == 0 || value.Children[0].Value == nil || value.Children[0].Value.Type != (xml.Name{Space: printValueNS, Local: "string"})) {
				return nil, false, fmt.Errorf("%w: print color parameter type", ErrInvalid)
			}
			present = true
		}
	}
	if err := checkContext(s.options.context); err != nil {
		return nil, false, err
	}
	if !present {
		return nil, false, nil
	}
	return p, true, nil
}

// vector 保留原始矢量颜色的ICC身份及源页意图
// 入参: part 定义部件, value 原始颜色
// 返回: printNativeColor 页面颜色, error 引用或转换错误
func (c *printColorRuntime) vector(part string, value Color) (printNativeColor, error) {
	var components [iccMaxChannels]float64
	if len(value.Components) > len(components) {
		return printNativeColor{}, fmt.Errorf("%w: print color channels", ErrInvalid)
	}
	copy(components[:], value.Components)
	var profile *iccProfile
	if value.Space == ColorContext {
		var err error
		profile, err = c.colors.profile(part, value.ProfileURI)
		if err != nil {
			return printNativeColor{}, err
		}
		channels := profile.channels
		if profile.class == "nmcl" {
			named, err := parseICCNamedColor(profile)
			if err != nil {
				return printNativeColor{}, err
			}
			channels = len(named)
		}
		if channels != len(value.Components) {
			return printNativeColor{}, fmt.Errorf("%w: print vector profile channels", ErrInvalid)
		}
	}
	return c.color(profile, components, value.Alpha, value.Space, false)
}

// previewSample 为既有视觉过滤器提供高精度RGB视图，不产生八位中间图像
// 入参: sample 原生分量采样器
// 返回: sceneSample 同位置的RGB采样器
func (c *printColorRuntime) previewSample(sample printNativeSample) sceneSample {
	return func(point, center Point) (renderColor, error) {
		value, err := sample(point, center)
		if err != nil {
			return renderColor{}, err
		}
		space := printWorkingScRGB
		if c.renderer.options.space == renderSRGB {
			space = printWorkingSRGB
		}
		value, err = value.convert(space, c.renderer)
		if err != nil {
			return renderColor{}, err
		}
		return renderColor{r: value.value[0] * value.alpha, g: value.value[1] * value.alpha, b: value.value[2] * value.alpha, a: value.alpha}, nil
	}
}

// brush 为打印执行建立保持颜色编码的采样器，复用既有几何和图块映射并支持透明度掩模透传
// 入参: brush 原始画刷, transform 使用位置变换, aliased 边缘模式, depth 当前深度, alphaOnly 是否仅读取透明度掩模
// 返回: printNativeSample 原生采样器, error 画刷、资源或预算错误
func (c *printColorRuntime) brush(brush *Brush, transform Matrix, aliased bool, depth int, alphaOnly bool) (printNativeSample, error) {
	r := c.renderer
	if brush == nil || !finite1(brush.Opacity) || brush.Opacity < 0 || brush.Opacity > 1 {
		return nil, fmt.Errorf("%w: print brush opacity", ErrInvalid)
	}
	if err := r.charge(1 + uint64(len(brush.Stops))); err != nil {
		return nil, err
	}
	switch brush.Kind {
	case BrushSolidColor:
		value, err := c.vector(brush.Part, brush.Color)
		if err != nil {
			return nil, err
		}
		value.alpha *= brush.Opacity
		return func(Point, Point) (printNativeColor, error) { return value, nil }, nil
	case BrushLinearGradient, BrushRadialGradient:
		return c.gradient(brush, transform)
	case BrushImage:
		return c.image(brush, transform, alphaOnly)
	case BrushVisual:
		r.nativeSample = nil
		_, err := r.visualBrush(brush, transform, aliased, depth, alphaOnly)
		if err != nil {
			return nil, err
		}
		if r.nativeSample != nil {
			return r.nativeSample, nil
		}
		return func(Point, Point) (printNativeColor, error) { return printNativeColor{}, nil }, nil
	default:
		return nil, fmt.Errorf("%w: print brush kind", ErrUnsupported)
	}
}

// gradient 在已选工作空间逐通道插值，几何与色标边界沿用共用渐变采样器
// 入参: brush 渐变画刷, transform 使用位置变换
// 返回: printNativeSample 高精度渐变, error 颜色、几何或预算错误
func (c *printColorRuntime) gradient(brush *Brush, transform Matrix) (printNativeSample, error) {
	working := c.working
	if c.format == FormatXPS {
		native, opaque, builtin := false, brush.Opacity == 1, false
		for _, stop := range brush.Stops {
			opaque = opaque && stop.Color.Alpha == 1
			builtin = builtin || stop.Color.Space == ColorSRGB || stop.Color.Space == ColorScRGB
			if stop.Color.Space == ColorContext {
				profile, err := c.colors.profile(brush.Part, stop.Color.ProfileURI)
				if err != nil {
					return nil, err
				}
				verified, err := c.native(profile)
				if err != nil {
					return nil, err
				}
				native = native || verified
			}
		}
		if native && opaque && builtin {
			return nil, fmt.Errorf("%w: opaque XPS native gradient with RGB stops requires an explicit M8.11/M8.25 execution policy", ErrUnsupported)
		}
		if native && opaque {
			working = c.device
			c.target.printDiagnostic("PageBlendColorSpace", "opaque XPS native gradient retains device encoding under M8.11")
		}
	}
	for _, stop := range brush.Stops {
		if stop.Color.Space == ColorSRGB || stop.Color.Space == ColorScRGB {
			space := ColorSRGB
			if brush.ColorInterpolationMode == ColorInterpolationScRGB {
				space = ColorScRGB
			}
			working = &printWorkingSpace{space: space, channels: 3, intent: c.destinationIntent(nil, false)}
			break
		}
	}
	stops := make([]printNativeColor, len(brush.Stops))
	for i, stop := range brush.Stops {
		value, err := c.vector(brush.Part, stop.Color)
		if err != nil {
			return nil, err
		}
		stops[i], err = value.convert(working, c.renderer)
		if err != nil {
			return nil, err
		}
	}
	count := (working.channels + 2) / 3
	var samplers [printColorMaxPlanes]*gradientSampler
	for plane := range count {
		copyBrush := *brush
		copyBrush.ColorInterpolationMode = ColorInterpolationScRGB
		copyBrush.Stops = append([]GradientStop(nil), brush.Stops...)
		for i, stop := range stops {
			values := make([]float64, 3)
			for j := range 3 {
				if channel := plane*3 + j; channel < working.channels {
					values[j] = stop.value[channel]
				}
			}
			copyBrush.Stops[i].Color = Color{Space: ColorScRGB, Alpha: stop.alpha, Components: values}
		}
		var err error
		samplers[plane], err = newGradientSampler(&copyBrush, transform)
		if err != nil {
			return nil, err
		}
	}
	intent := printWorkingIntent(working)
	sourceIntent := c.destinationIntent(nil, false)
	mismatch := sourceIntent != IntentDefault && sourceIntent != intent
	var reported atomic.Bool
	return func(point, _ Point) (printNativeColor, error) {
		if mismatch && !reported.Load() && reported.CompareAndSwap(false, true) {
			c.renderer.options.device.printDiagnostic("PrintColor", "mixed colors use the blend group output intent; per-object destination recommendations apply only before blending")
		}
		value := printNativeColor{space: working, blend: c.working, intent: intent}
		for plane := range count {
			if err := c.renderer.charge(8); err != nil {
				return printNativeColor{}, err
			}
			color, err := samplers[plane].sample(point)
			if err != nil {
				return printNativeColor{}, err
			}
			value.alpha = color.Alpha
			for j := range 3 {
				if channel := plane*3 + j; channel < working.channels {
					value.value[channel] = color.Components[j]
				}
			}
		}
		return value, nil
	}, nil
}

// image 复用原生图像解码及重采样器，在取样前选择正确ICC而不先降为RGB图像，多通道工作空间单遍转换
// 入参: brush 图像画刷, transform 使用位置变换, alphaOnly 是否仅用于透明度掩模
// 返回: printNativeSample 原生图像采样器, error 解码、配置或预算错误
func (c *printColorRuntime) image(brush *Brush, transform Matrix, alphaOnly bool) (printNativeSample, error) {
	if c.renderer.options.image == nil {
		return nil, fmt.Errorf("%w: print image loader", ErrUnsupported)
	}
	source, err := c.renderer.options.image(brush)
	if err != nil {
		return nil, err
	}
	if alphaOnly {
		sampler, err := newImageSampler(brush, source, transform, renderScRGB, true, IntentDefault, c.renderer.options.hdrPeakNits)
		if err != nil {
			return nil, err
		}
		sampler.ctx = normalizeContext(c.renderer.options.context)
		sampler.filterMaxWork, sampler.filterMaxCache = deriveImageFilterLimits(c.renderer.options)
		sampler.charge, sampler.reserve, sampler.release = c.renderer.charge, c.renderer.reservePixels, c.renderer.releaseLive
		if sampler.filterX || sampler.filterY {
			c.renderer.hasFiltered = true
		}
		c.renderer.registerCleanup(sampler.releaseFilter)
		return func(point, center Point) (printNativeColor, error) {
			var col renderColor
			var err error
			if c.renderer.concurrent {
				col, err = sampler.sampleAtPooled(point, center)
			} else {
				col, err = sampler.sampleAt(point, center)
			}
			if err != nil {
				return printNativeColor{}, err
			}
			return printNativeColor{alpha: col.a}, nil
		}, nil
	}
	var profile *iccProfile
	profile = source.selectedProfile
	if source.transform != nil {
		profile = source.transform.profile
	}
	tagged := imageCICPUsable(source.cicp) || source.srgb || source.jxr != nil && source.jxr.info.ColorEncoding != nil
	if profile == nil && !tagged && !source.multiChannel && c.source != nil && (c.plan.SourceSpace == PrintColorSourceSpaceRGB && !source.linear && imageColorChannels(source) == 3 || c.plan.SourceSpace == PrintColorSourceSpaceCMYK && imageColorChannels(source) == 4) {
		profile = c.source
		copySource := *source
		copySource.selectedProfile = profile
		source = &copySource
	}
	working := c.working
	native, err := c.native(profile)
	if err != nil {
		return nil, err
	}
	if profile != nil && !native {
		if _, err := c.sourceTransform(profile, true); err != nil {
			if c.format != FormatOpenXPS || !source.associatedProfile || len(source.profile) == 0 || !colorProfileUnusable(err) {
				return nil, err
			}
			part, resolveErr := resolvePart(brush.Part, brush.ImageSource)
			if resolveErr != nil {
				return nil, resolveErr
			}
			fallback, fallbackErr := c.colors.embeddedProfile(part, source.profile, source.profileCompressed)
			if fallbackErr != nil {
				return nil, fallbackErr
			}
			compatible, fallbackErr := imageICCCompatible(source, fallback)
			if fallbackErr != nil {
				return nil, fallbackErr
			}
			if !compatible {
				return nil, fmt.Errorf("%w: fallback print image profile channels", ErrInvalid)
			}
			view := *source
			view.selectedProfile, view.associatedProfile = fallback, false
			source, profile = &view, fallback
			native, fallbackErr = c.native(profile)
			if fallbackErr != nil {
				return nil, fallbackErr
			}
			if !native {
				if _, fallbackErr = c.sourceTransform(profile, true); fallbackErr != nil {
					return nil, fallbackErr
				}
			}
		}
	}
	if profile != nil && source.selectedProfile == nil {
		view := *source
		view.selectedProfile = profile
		source = &view
	}
	if native {
		working = c.device
	}
	jxrIntent := c.sourceIntent(profile, true)
	sampler, err := newImageSampler(brush, source, transform, renderScRGB, false, jxrIntent, c.renderer.options.hdrPeakNits)
	if err != nil {
		return nil, err
	}
	sampler.ctx = normalizeContext(c.renderer.options.context)
	sampler.filterMaxWork, sampler.filterMaxCache = deriveImageFilterLimits(c.renderer.options)
	sampler.charge, sampler.reserve, sampler.release = c.renderer.charge, c.renderer.reservePixels, c.renderer.releaseLive
	if sampler.filterX || sampler.filterY {
		c.renderer.hasFiltered = true
	}
	c.renderer.registerCleanup(sampler.releaseFilter)
	intent := c.destinationIntent(profile, true)
	useExtendedTRC := imageUseExtendedTRC(source, sampler.jxrMode)
	defaultCMYK := profile == nil && imageColorChannels(source) == 4 && !source.multiChannel && sampler.jxrMode != jxrSampleLinear && sampler.cicp == nil
	if working.channels <= 3 {
		sampler.convert = func(components [iccMaxChannels]float64, alpha float64, linear bool) (renderColor, error) {
			alpha = colorClamp(alpha)
			if alpha == 0 {
				return renderColor{}, nil
			}
			space := ColorSRGB
			if defaultCMYK {
				cv, mv, yv, kv := colorClamp(components[0]), colorClamp(components[1]), colorClamp(components[2]), colorClamp(components[3])
				components = [iccMaxChannels]float64{(1 - cv) * (1 - kv), (1 - mv) * (1 - kv), (1 - yv) * (1 - kv)}
			} else if linear {
				space = ColorScRGB
			}
			value, err := c.colorWith(profile, components, alpha, space, true, source, useExtendedTRC)
			if err != nil {
				return renderColor{}, err
			}
			value, err = value.convert(working, c.renderer)
			if err != nil {
				return renderColor{}, err
			}
			packed := renderColor{a: alpha}
			var values [3]float64
			for j := range working.channels {
				values[j] = value.value[j] * alpha
			}
			packed.r, packed.g, packed.b = values[0], values[1], values[2]
			return packed, nil
		}
		return func(point, center Point) (printNativeColor, error) {
			var color renderColor
			var err error
			if c.renderer.concurrent {
				color, err = sampler.sampleAtPooled(point, center)
			} else {
				color, err = sampler.sampleAt(point, center)
			}
			if err != nil {
				return printNativeColor{}, err
			}
			value := printNativeColor{alpha: color.a, space: working, blend: c.working, intent: intent}
			if color.a == 0 {
				return value, nil
			}
			for j, component := range [3]float64{color.r, color.g, color.b} {
				if j < working.channels {
					value.value[j] = component / color.a
				}
			}
			return value, nil
		}, nil
	}
	multi := &printImageSampler{
		base:           sampler,
		runtime:        c,
		profile:        profile,
		working:        working,
		intent:         intent,
		useExtendedTRC: useExtendedTRC,
	}
	c.renderer.registerCleanup(multi.releaseFilter)
	return multi.sample, nil
}

// filteredVisual 在所选混合空间复用有界视觉积分，不经过RGB或八位中间图像
// 入参: source 已准备的视觉过滤器
// 返回: printNativeSample 保留最多十五个分量的积分采样器
func (c *printColorRuntime) filteredVisual(source *visualBrushFilter) printNativeSample {
	working := c.working
	count := (working.channels + 2) / 3
	var filters [printColorMaxPlanes]visualBrushFilter
	for plane := range count {
		filters[plane] = visualBrushFilter{
			renderer: source.renderer,
			node:     source.node,
			inverse:  source.inverse,
			viewport: source.viewport,
			width:    source.width,
			height:   source.height,
			filterX:  source.filterX,
			filterY:  source.filterY,
			pointX:   source.pointX,
			pointY:   source.pointY,
			tile:     source.tile,
			opacity:  source.opacity,
		}
		filters[plane].read = func(point, center Point) (renderColor, error) {
			value, err := c.renderer.samplePrintColorNode(source.node, point, center)
			if err != nil {
				return renderColor{}, err
			}
			value, err = value.convert(working, c.renderer)
			if err != nil {
				return renderColor{}, err
			}
			c.renderer.printMixIntent(working, value.intent)
			var values [3]float64
			for j := range 3 {
				if channel := plane*3 + j; channel < working.channels {
					values[j] = value.value[channel] * value.alpha
				}
			}
			return renderColor{r: values[0], g: values[1], b: values[2], a: value.alpha}, nil
		}
	}
	intent := printWorkingIntent(working)
	return func(point, center Point) (printNativeColor, error) {
		result := printNativeColor{space: working, blend: working, intent: intent}
		for plane := range count {
			value, err := filters[plane].sample(point, center)
			if err != nil {
				return printNativeColor{}, err
			}
			result.alpha = value.a
			if value.a == 0 {
				continue
			}
			for j, component := range [3]float64{value.r, value.g, value.b} {
				if channel := plane*3 + j; channel < working.channels {
					result.value[channel] = component / value.a
				}
			}
		}
		return result, nil
	}
}

// profileData 按包根或嵌入数据读取ICC，计入共用的数量和字节预算
// 入参: ref 票据资源描述
// 返回: *iccProfile 只读profile，未声明为nil, error 资源或解析错误
func (c *printColorRuntime) profileData(ref PrintColorProfile) (*iccProfile, error) {
	if ref.URI != "" && len(ref.Data) != 0 {
		return nil, fmt.Errorf("%w: ambiguous print profile", ErrInvalid)
	}
	if ref.URI != "" {
		lower := strings.ToLower(ref.URI)
		if !c.colors.hasCachedProfile(lower) {
			size, err := c.colors.pkg.partSize(lower)
			if err != nil {
				return nil, err
			}
			if err := c.renderer.charge(size); err != nil {
				return nil, err
			}
		}
		return c.colors.profile("/", ref.URI)
	}
	if len(ref.Data) == 0 {
		return nil, nil
	}
	key := fmt.Sprintf("#print:%x", sha256.Sum256(ref.Data))
	return c.colors.cachedProfileData(key, ref.Data, c.renderer.charge)
}

// native 校验源profile是否匹配当前设备条件与原生ICC清单，并发读写受读写锁保护
// 入参: profile 颜色profile
// 返回: bool 是否允许保留原生分量, error 身份比较预算或取消错误
func (c *printColorRuntime) native(profile *iccProfile) (bool, error) {
	c.mu.RLock()
	result, present := c.nativeMatch[profile]
	c.mu.RUnlock()
	if present {
		return result, nil
	}
	if profile != nil {
		work := uint64(len(profile.data))
		if c.options != nil {
			for _, data := range c.options.NativeProfiles {
				work += uint64(len(data))
			}
		}
		if err := c.renderer.charge(work); err != nil {
			return false, err
		}
	}
	c.mu.Lock()
	if cached, ok := c.nativeMatch[profile]; ok {
		c.mu.Unlock()
		return cached, nil
	}
	result = c.matchNative(profile)
	c.nativeMatch[profile] = result
	c.mu.Unlock()
	return result, nil
}

// matchNative 检查一次完整profile身份，结果由源页运行时缓存
// 入参: profile 源ICC
// 返回: bool 是否适用于当前设备条件
func (c *printColorRuntime) matchNative(profile *iccProfile) bool {
	if profile == nil || profile.class == "nmcl" || profile.class == "link" || profile.class == "abst" {
		return false
	}
	if c.plan.Management != PrintColorManagementNone && (c.nativeProfile == nil || !bytes.Equal(profile.data, c.nativeProfile.data)) {
		return false
	}
	if c.options == nil || c.options.Conditions == "" || c.device == nil || len(c.options.Colorants) != profile.channels || profile.channels != c.device.channels || profile.space != c.device.profile.space {
		return false
	}
	for _, data := range c.options.NativeProfiles {
		if bytes.Equal(data, profile.data) {
			return true
		}
	}
	return false
}

// sourceIntent 按profile属性、票据及方言缺省决定当前源连接意图
// 入参: profile 源ICC, raster 是否为图像
// 返回: RenderingIntent 有效意图
func (c *printColorRuntime) sourceIntent(profile *iccProfile, raster bool) RenderingIntent {
	if c.options != nil && c.options.Override && c.target.sourceIntent != IntentDefault {
		return c.target.sourceIntent
	}
	if profile != nil {
		return RenderingIntent(profile.intent + 1)
	}
	if c.plan.Intent != IntentDefault {
		return c.plan.Intent
	}
	if c.format == FormatOpenXPS && raster {
		return IntentPerceptual
	}
	return IntentRelativeColorimetric
}

// destinationIntent 按页面意图及对象类别决定目标渲染意图
// 入参: profile 源ICC, raster 是否为图像
// 返回: RenderingIntent 目标意图
func (c *printColorRuntime) destinationIntent(profile *iccProfile, raster bool) RenderingIntent {
	if c.options != nil && c.options.Override && c.target.explicitIntent != IntentDefault {
		return c.target.explicitIntent
	}
	if c.plan.Intent != IntentDefault {
		return c.plan.Intent
	}
	if c.format == FormatOpenXPS && raster && (profile == nil || profile.space == "RGB " || profile.space == "CMYK" || profile.space == "GRAY") {
		return IntentPerceptual
	}
	return IntentRelativeColorimetric
}

// color 将源分量连接到PCS，已验证的output-ready颜色直接保留设备编码
// 入参: profile 源ICC，nil表示内建编码, value 原始分量, alpha 透明度, space 内建源编码, raster 是否为图像
// 返回: printNativeColor 非预乘颜色, error 变换或预算错误
func (c *printColorRuntime) color(profile *iccProfile, value [iccMaxChannels]float64, alpha float64, space ColorSpace, raster bool) (printNativeColor, error) {
	return c.colorWith(profile, value, alpha, space, raster, nil, false)
}

// colorWith 将源分量连接到PCS，对扩展范围图像按DToB优先、矩阵TRC外推、整数LUT防截断规则处理
// 入参: profile 源ICC，nil表示内建编码, value 原始分量, alpha 透明度, space 内建源编码, raster 是否为图像, source 可选源图像资源, extendedTRC 是否对TRC启用扩展外推
// 返回: printNativeColor 非预乘颜色, error 变换、扩展范围或预算错误
func (c *printColorRuntime) colorWith(profile *iccProfile, value [iccMaxChannels]float64, alpha float64, space ColorSpace, raster bool, source *rasterImage, extendedTRC bool) (printNativeColor, error) {
	result := printNativeColor{value: value, alpha: alpha, blend: c.working, intent: c.destinationIntent(profile, raster)}
	native, err := c.native(profile)
	if err != nil {
		return printNativeColor{}, err
	}
	if native {
		result.space = c.device
		return result, nil
	}
	if alpha == 0 {
		return printNativeColor{}, nil
	}
	if c.plan.Management == PrintColorManagementNone {
		verified, err := c.native(c.device.profile)
		if err != nil {
			return printNativeColor{}, err
		}
		if profile == nil && space == ColorSRGB && c.device.channels == 3 && verified {
			result.space = c.device
			return result, nil
		}
		return printNativeColor{}, fmt.Errorf("%w: unverified already-managed print color", ErrUnsupported)
	}
	if c.target.sourceIntent != IntentDefault && c.target.sourceIntent != c.sourceIntent(profile, raster) || c.target.explicitIntent != IntentDefault && c.target.explicitIntent != result.intent {
		return printNativeColor{}, fmt.Errorf("%w: explicit print intent requires color override", ErrUnsupported)
	}
	var xyz [3]float64
	if profile != nil {
		transform, e := c.sourceTransform(profile, raster)
		if e != nil {
			return printNativeColor{}, e
		}
		input := value[:transform.inputChannels()]
		if source != nil && transform.pipeline != nil && !transform.pipeline.floating && imageRejectClampedLUT(source, input) {
			return printNativeColor{}, fmt.Errorf("%w: extended-range image requires floating-point ICC DToB or matrix-TRC transform", ErrUnsupported)
		}
		if e := c.renderer.charge(printICCSourceWork(transform)); e != nil {
			return printNativeColor{}, e
		}
		xyz, err = transform.toXYZ(input, extendedTRC)
	} else {
		builtin := printWorkingSpace{space: space, channels: 3}
		xyz, err = builtin.xyz(value)
	}
	if err != nil {
		return printNativeColor{}, err
	}
	result.value = [iccMaxChannels]float64{xyz[0], xyz[1], xyz[2]}
	return result, nil
}

// sourceTransform 按源页实际意图复用准备结果，不在逐像素阶段重新解析profile
// 入参: profile 已解析源ICC, raster 是否为图像
// 返回: *iccTransform 源连接, error 表、预算或取消错误
func (c *printColorRuntime) sourceTransform(profile *iccProfile, raster bool) (*iccTransform, error) {
	intent := c.sourceIntent(profile, raster)
	c.mu.RLock()
	values := c.transforms[profile]
	transform := values[intent-1]
	c.mu.RUnlock()
	if transform != nil {
		return transform, nil
	}
	if err := c.renderer.charge(uint64(len(profile.data))); err != nil {
		return nil, err
	}
	c.mu.Lock()
	values = c.transforms[profile]
	if cached := values[intent-1]; cached != nil {
		c.mu.Unlock()
		return cached, nil
	}
	prepared, err := prepareICCTransform(profile, uint32(intent-1))
	if err != nil {
		c.mu.Unlock()
		return nil, err
	}
	values[intent-1] = prepared
	c.transforms[profile] = values
	c.mu.Unlock()
	return prepared, nil
}

// pixelColor 单遍读取源像素分量并执行一次多通道ICC及工作空间转换，输出预乘多通道像素
// 入参: x 源横坐标, y 源纵坐标, jxrCache 可选JPEG XR滑动行缓存
// 返回: printNativePixel 工作空间预乘像素, error 采样、扩展范围或颜色转换错误
func (p *printImageSampler) pixelColor(x, y int, jxrCache *jxrRowCache) (printNativePixel, error) {
	components, alpha, channels, linear, _, err := p.base.sampleSourceComponents(x, y, jxrCache)
	if err != nil {
		return printNativePixel{}, err
	}
	alpha = colorClamp(alpha)
	if alpha == 0 {
		return printNativePixel{}, nil
	}
	if channels < 1 || channels > len(components) {
		return printNativePixel{}, fmt.Errorf("%w: image source channels", ErrUnsupported)
	}
	space := ColorSRGB
	if p.profile == nil && channels == 4 && !p.base.image.multiChannel {
		cv, mv, yv, kv := colorClamp(components[0]), colorClamp(components[1]), colorClamp(components[2]), colorClamp(components[3])
		components = [iccMaxChannels]float64{(1 - cv) * (1 - kv), (1 - mv) * (1 - kv), (1 - yv) * (1 - kv)}
	} else if linear {
		space = ColorScRGB
	}
	value, err := p.runtime.colorWith(p.profile, components, alpha, space, true, p.base.image, p.useExtendedTRC)
	if err != nil {
		return printNativePixel{}, err
	}
	value, err = value.convert(p.working, p.runtime.renderer)
	if err != nil {
		return printNativePixel{}, err
	}
	out := printNativePixel{alpha: alpha}
	for ch := range p.working.channels {
		out.value[ch] = value.value[ch] * alpha
	}
	return out, nil
}

// bilinearWithCache 对多通道工作空间像素执行单遍预乘双线性插值
// 入参: point 已换算物理分辨率的源像素坐标, jxrCache 可选JPEG XR滑动行缓存
// 返回: printNativePixel 插值后的预乘多通道像素, error 颜色转换错误
func (p *printImageSampler) bilinearWithCache(point Point, jxrCache *jxrRowCache) (printNativePixel, error) {
	bounds := p.base.image.bounds()
	dx, dy := bounds.Dx(), bounds.Dy()
	x := max(0, min(float64(dx-1), point.X-0.5))
	y := max(0, min(float64(dy-1), point.Y-0.5))
	x0, y0 := int(math.Floor(x)), int(math.Floor(y))
	tx, ty := x-float64(x0), y-float64(y0)
	if tx == 0 && ty == 0 {
		return p.pixelColor(bounds.Min.X+x0, bounds.Min.Y+y0, jxrCache)
	}
	x1, y1 := min(x0+1, dx-1), min(y0+1, dy-1)
	chCount := p.working.channels
	if ty == 0 {
		c0, err := p.pixelColor(bounds.Min.X+x0, bounds.Min.Y+y0, jxrCache)
		if err != nil {
			return printNativePixel{}, err
		}
		c1, err := p.pixelColor(bounds.Min.X+x1, bounds.Min.Y+y0, jxrCache)
		if err != nil {
			return printNativePixel{}, err
		}
		w0 := 1 - tx
		out := printNativePixel{alpha: colorClamp(c0.alpha*w0 + c1.alpha*tx)}
		for ch := range chCount {
			out.value[ch] = c0.value[ch]*w0 + c1.value[ch]*tx
		}
		return out, nil
	}
	if tx == 0 {
		c0, err := p.pixelColor(bounds.Min.X+x0, bounds.Min.Y+y0, jxrCache)
		if err != nil {
			return printNativePixel{}, err
		}
		c1, err := p.pixelColor(bounds.Min.X+x0, bounds.Min.Y+y1, jxrCache)
		if err != nil {
			return printNativePixel{}, err
		}
		w0 := 1 - ty
		out := printNativePixel{alpha: colorClamp(c0.alpha*w0 + c1.alpha*ty)}
		for ch := range chCount {
			out.value[ch] = c0.value[ch]*w0 + c1.value[ch]*ty
		}
		return out, nil
	}
	c00, err := p.pixelColor(bounds.Min.X+x0, bounds.Min.Y+y0, jxrCache)
	if err != nil {
		return printNativePixel{}, err
	}
	c10, err := p.pixelColor(bounds.Min.X+x1, bounds.Min.Y+y0, jxrCache)
	if err != nil {
		return printNativePixel{}, err
	}
	c01, err := p.pixelColor(bounds.Min.X+x0, bounds.Min.Y+y1, jxrCache)
	if err != nil {
		return printNativePixel{}, err
	}
	c11, err := p.pixelColor(bounds.Min.X+x1, bounds.Min.Y+y1, jxrCache)
	if err != nil {
		return printNativePixel{}, err
	}
	wx0, wx1, wy0, wy1 := 1-tx, tx, 1-ty, ty
	w00, w10, w01, w11 := wx0*wy0, wx1*wy0, wx0*wy1, wx1*wy1
	out := printNativePixel{alpha: colorClamp(((c00.alpha*w00 + c10.alpha*w10) + c01.alpha*w01) + c11.alpha*w11)}
	for ch := range chCount {
		out.value[ch] = ((c00.value[ch]*w00 + c10.value[ch]*w10) + c01.value[ch]*w01) + c11.value[ch]*w11
	}
	return out, nil
}

// prepareFilter 延迟构建多通道小图块面积加权均值缓存
// 返回: error 转换、预算或取消错误
func (p *printImageSampler) prepareFilter() error {
	if p.filter != nil || p.filterErr != nil {
		return p.filterErr
	}
	value, err := p.buildFilter()
	if err != nil {
		p.filterErr = err
		return err
	}
	p.filter = value
	return nil
}

// buildFilter 单遍遍历源像素积分全部工作空间通道，严格按等效平面容量扣减存活预算
// 返回: *printImageFilter 完整均值缓存, error 转换、预算或取消错误
func (p *printImageSampler) buildFilter() (*printImageFilter, error) {
	s := p.base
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
	reserveUnits := count * ((p.working.channels + 2) / 3)
	committed := false
	if s.reserve != nil {
		if err := s.reserve(reserveUnits); err != nil {
			return nil, err
		}
		p.reserved += reserveUnits
		defer func() {
			if !committed && s.release != nil && reserveUnits > 0 {
				p.reserved -= reserveUnits
				s.release(reserveUnits)
			}
		}()
	}
	values := make([]printNativePixel, count)
	if nx == 0 || ny == 0 {
		committed = true
		return &printImageFilter{values: values}, nil
	}
	var rows jxrRowCache
	var visited uint64
	chCount := p.working.channels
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
			c, err := p.pixelColor(bounds.Min.X+px, bounds.Min.Y+py, &rows)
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
			for ch := range chCount {
				v.value[ch] += c.value[ch] * weight
			}
			v.alpha += c.alpha * weight
		}
	}
	if err := s.imageFilterCharge(0); err != nil {
		return nil, err
	}
	committed = true
	return &printImageFilter{values: values, first: first}, nil
}

// filteredColor 读取多通道均值缓存并对未平均轴执行线性插值
// 入参: point 像素中心对应的源像素位置
// 返回: printNativePixel 预乘多通道颜色, error 缓存构建错误
func (p *printImageSampler) filteredColor(point Point) (printNativePixel, error) {
	if err := p.prepareFilter(); err != nil {
		return printNativePixel{}, err
	}
	f := p.filter
	if len(f.values) == 0 {
		return printNativePixel{}, nil
	}
	if p.base.filterX && p.base.filterY {
		c := f.values[0]
		c.alpha = colorClamp(c.alpha)
		return c, nil
	}
	position, count := point.X, p.base.image.bounds().Dx()
	if p.base.filterX {
		position, count = point.Y, p.base.image.bounds().Dy()
	}
	pos := max(0, min(float64(count-1), position-0.5))
	index := int(math.Floor(pos))
	t := pos - float64(index)
	i, j := max(0, min(len(f.values)-1, index-f.first)), max(0, min(len(f.values)-1, index+1-f.first))
	a, b := f.values[i], f.values[j]
	w0 := 1 - t
	out := printNativePixel{alpha: colorClamp(a.alpha*w0 + b.alpha*t)}
	for ch := range p.working.channels {
		out.value[ch] = a.value[ch]*w0 + b.value[ch]*t
	}
	return out, nil
}

// releaseFilter 释放多通道过滤与行缓存并归还存活像素预算
func (p *printImageSampler) releaseFilter() {
	p.filter = nil
	p.cache.jxr.source = nil
	p.cache.jxr.valid = [2]bool{}
	if p.reserved != 0 && p.base != nil && p.base.release != nil {
		count := p.reserved
		p.reserved = 0
		p.base.release(count)
	}
}

// sample 并发安全地采样多通道打印图像画刷，非滤波路径通过对象池零锁复用单点及JPEG XR行缓存
// 入参: point 当前覆盖位置, center 设备像素中心
// 返回: printNativeColor 非预乘多通道工作颜色, error 采样、预算或数值错误
func (p *printImageSampler) sample(point, center Point) (printNativeColor, error) {
	if !finite4(point.X, point.Y, center.X, center.Y) {
		return printNativeColor{}, fmt.Errorf("%w: image device coordinates", ErrLimit)
	}
	s := p.base
	filtered := s.filterX || s.filterY
	concurrent := p.runtime.renderer.concurrent
	var cache *printImageSampleCache
	if filtered {
		if concurrent {
			p.mu.Lock()
			defer p.mu.Unlock()
		}
		if err := s.imageFilterCharge(1); err != nil {
			return printNativeColor{}, err
		}
		cache = &p.cache
	} else if concurrent {
		if pooled, ok := p.cachePool.Get().(*printImageSampleCache); ok && pooled != nil {
			cache = pooled
		} else {
			cache = &printImageSampleCache{}
		}
		defer p.cachePool.Put(cache)
	} else {
		cache = &p.cache
	}
	pt, visible, err := s.coordinate(point, true)
	if err != nil || !visible {
		return printNativeColor{space: p.working, blend: p.runtime.working, intent: p.intent}, err
	}
	bounds := s.image.bounds()
	if !s.filterX && (pt.X < 0 || pt.X >= float64(bounds.Dx())) || !s.filterY && (pt.Y < 0 || pt.Y >= float64(bounds.Dy())) {
		return printNativeColor{space: p.working, blend: p.runtime.working, intent: p.intent}, nil
	}
	pt, _, err = s.coordinate(center, false)
	if err != nil {
		return printNativeColor{}, err
	}
	var px printNativePixel
	if cache.valid && pt == cache.point {
		px = cache.pixel
	} else {
		if filtered {
			px, err = p.filteredColor(pt)
		} else {
			px, err = p.bilinearWithCache(pt, &cache.jxr)
		}
		if err != nil {
			return printNativeColor{}, err
		}
		cache.point, cache.pixel, cache.valid = pt, px, true
	}
	alpha := px.alpha * s.opacity
	out := printNativeColor{space: p.working, blend: p.runtime.working, intent: p.intent}
	if alpha == 0 {
		return out, nil
	}
	out.alpha = alpha
	for ch := range p.working.channels {
		out.value[ch] = px.value[ch] / px.alpha
	}
	return out, nil
}

// renderPrintColorScene 在独立设备分量表面绘制，支持有界多核图块并行与工作缓冲复用
// 入参: elements 场景, transform 设备变换, bounds 输出范围
// 返回: *image.NRGBA 始终为nil, error 准备、绘制或设备编码错误
func (r *sceneRenderer) renderPrintColorScene(elements []Element, transform Matrix, bounds image.Rectangle) (*image.NRGBA, error) {
	if r.options.device == nil {
		return nil, fmt.Errorf("%w: print color device target", ErrUnsupported)
	}
	if r.options.printSide {
		intent := IntentRelativeColorimetric
		if r.options.printOptions != nil && r.options.printOptions.Override && r.options.device.explicitIntent != IntentDefault {
			intent = r.options.device.explicitIntent
		}
		r.printSideSpace = &printWorkingSpace{space: ColorSRGB, channels: 3, intent: intent}
	}
	r.printContext = make(map[*Canvas]*printColorRuntime)
	if err := r.preparePrintColorContext(elements); err != nil {
		return nil, err
	}
	nodes, err := r.prepare(elements, transform, false, 0)
	if err != nil {
		return nil, err
	}
	if err := r.options.device.allocate(bounds); err != nil {
		return nil, err
	}
	var background printNativeColor
	if r.options.background.a != 0 {
		space := ColorScRGB
		if r.options.space == renderSRGB {
			space = ColorSRGB
		}
		background = printNativeColor{
			value: [iccMaxChannels]float64{r.options.background.r / r.options.background.a, r.options.background.g / r.options.background.a, r.options.background.b / r.options.background.a},
			alpha: r.options.background.a,
			space: &printWorkingSpace{space: space, channels: 3},
		}
	}
	if bounds.Empty() {
		return nil, nil
	}
	if err := runPreparedTiles(r, nodes, bounds, 4, r.acquirePrintSurface, r.releasePrintSurface, func(surface *printSurfaceBuffer, tile image.Rectangle, worker *sceneWorkerState) error {
		return r.printColorTile(nodes, surface, background, tile, worker)
	}); err != nil {
		return nil, err
	}
	return nil, nil
}

// printColorTile 绘制单个打印颜色图块并降采样编码写入设备输出缓冲
// 入参: nodes 已准备根节点, storage 复用打印表面, background 背景原生颜色, tileOut 输出像素范围, worker 工作Goroutine独占状态
// 返回: error 绘制、预算或编码错误
func (r *sceneRenderer) printColorTile(nodes []*sceneNode, storage *printSurfaceBuffer, background printNativeColor, tileOut image.Rectangle, worker *sceneWorkerState) error {
	samples := r.options.samples
	tile := image.Rect(tileOut.Min.X*samples, tileOut.Min.Y*samples, tileOut.Max.X*samples, tileOut.Max.Y*samples)
	pixels := storage.pixels[:tile.Dx()*tile.Dy()]
	if background.alpha != 0 {
		if err := r.charge(uint64(len(pixels))); err != nil {
			return err
		}
		for i := range pixels {
			pixels[i] = background
		}
	} else {
		clear(pixels)
	}
	for _, node := range nodes {
		if err := r.drawPrintColor(node, pixels, tile, 0, worker); err != nil {
			return err
		}
	}
	for py := tileOut.Min.Y; py < tileOut.Max.Y; py++ {
		for px := tileOut.Min.X; px < tileOut.Max.X; px++ {
			value, err := r.averagePrintColor(pixels, tile, px, py)
			if err != nil {
				return err
			}
			if r.options.outputColor == PrintColorGrayscale || r.options.outputColor == PrintColorMonochrome {
				value, err = value.convert(printWorkingScRGB, r)
				if err != nil {
					return err
				}
				level := colorClamp(.2126*value.value[0] + .7152*value.value[1] + .0722*value.value[2])
				if r.options.outputColor == PrintColorMonochrome {
					if level >= .5 {
						level = 1
					} else {
						level = 0
					}
				}
				value.value = [iccMaxChannels]float64{level, level, level}
			}
			if err := r.options.device.printPixel(px, py, value, r); err != nil {
				return err
			}
		}
	}
	return nil
}

// preparePrintColorContext 在字体及图像载入前验证全部源页的设备目标和颜色资源
// 入参: elements 尚未准备的源场景
// 返回: error 票据、profile、预算或取消错误
func (r *sceneRenderer) preparePrintColorContext(elements []Element) error {
	for _, element := range elements {
		if err := r.charge(1); err != nil {
			return err
		}
		canvas, ok := element.(*Canvas)
		if !ok || canvas == nil {
			continue
		}
		if plan, present := r.options.printPlan[canvas]; present {
			value, err := newPrintColorRuntime(plan, r.options.printOptions, r.options.printProfiles, r)
			if err != nil {
				return err
			}
			r.printContext[canvas] = value
		}
		if err := r.preparePrintColorContext(canvas.Elements); err != nil {
			return err
		}
	}
	return nil
}

// reservePrintSurface 检查表面尺寸并预留存活像素预算与工作量
// 入参: bounds 表面像素范围
// 返回: int 像素数量, int 预留存活像素单位, error 容量或取消错误
func (r *sceneRenderer) reservePrintSurface(bounds image.Rectangle) (int, int, error) {
	count := uint64(bounds.Dx()) * uint64(bounds.Dy())
	if count > uint64(^uint(0)>>1)/256 {
		return 0, 0, fmt.Errorf("%w: print channel surface", ErrLimit)
	}
	reserved := int(count) * 4
	if err := r.reservePixels(reserved); err != nil {
		return 0, 0, fmt.Errorf("%w: print channel surface", ErrLimit)
	}
	if err := r.charge(count); err != nil {
		r.releaseLive(reserved)
		return 0, 0, err
	}
	return int(count), reserved, nil
}

// acquirePrintSurface 按四个RGB等价单位预留存活预算并从对象池租用多通道打印表面
// 入参: bounds 表面范围
// 返回: *printSurfaceBuffer 可复用打印表面, error 容量或取消错误
func (r *sceneRenderer) acquirePrintSurface(bounds image.Rectangle) (*printSurfaceBuffer, error) {
	count, reserved, err := r.reservePrintSurface(bounds)
	if err != nil {
		return nil, err
	}
	return &printSurfaceBuffer{pixels: allocPrintSurfacePixels(count), reserved: reserved}, nil
}

// releasePrintSurface 归还打印表面缓冲并按原始预留容量精确释放存活像素预算
// 入参: buf 待释放的打印表面
func (r *sceneRenderer) releasePrintSurface(buf *printSurfaceBuffer) {
	if buf == nil {
		return
	}
	reserved := buf.reserved
	releasePrintSurfaceBuffer(buf)
	r.releaseLive(reserved)
}

// acquirePrintIsolatedSurface 按嵌套深度复用工作Goroutine的打印隔离表面并扣减存活像素预算
// 入参: bounds 子像素范围, depth 当前隔离深度, worker 工作Goroutine独占状态
// 返回: *printSurfaceBuffer 已清零的打印隔离表面, error 容量或取消错误
func (r *sceneRenderer) acquirePrintIsolatedSurface(bounds image.Rectangle, depth int, worker *sceneWorkerState) (*printSurfaceBuffer, error) {
	count, reserved, err := r.reservePrintSurface(bounds)
	if err != nil {
		return nil, err
	}
	for len(worker.printIsolated) <= depth {
		worker.printIsolated = append(worker.printIsolated, nil)
	}
	buf := worker.printIsolated[depth]
	if buf != nil && cap(buf.pixels) >= count {
		buf.pixels = buf.pixels[:count]
		buf.reserved = reserved
		clear(buf.pixels)
		return buf, nil
	}
	if buf != nil {
		releasePrintSurfaceBuffer(buf)
		worker.printIsolated[depth] = nil
	}
	buf = &printSurfaceBuffer{pixels: allocPrintSurfacePixels(count), reserved: reserved}
	worker.printIsolated[depth] = buf
	return buf, nil
}

// samplePrintPaint 使用保持原生编码的画刷，固有RGB位图字形走高精度连接
// 入参: node 所属节点, paint 画笔, point, center 采样坐标
// 返回: printNativeColor 颜色, error 采样或转换错误
func (r *sceneRenderer) samplePrintPaint(node *sceneNode, paint scenePaint, point, center Point) (printNativeColor, error) {
	if paint.native != nil {
		return paint.native(point, center)
	}
	value, err := paint.sample(point, center)
	if err != nil || value.a == 0 {
		return printNativeColor{}, err
	}
	if node.color == nil {
		return printNativeColor{}, fmt.Errorf("%w: missing page print color context", ErrInvalid)
	}
	space := ColorScRGB
	if r.options.space == renderSRGB {
		space = ColorSRGB
	}
	return node.color.color(nil, [iccMaxChannels]float64{value.r / value.a, value.g / value.a, value.b / value.a}, value.a, space, false)
}

// drawPrintColorPaint 按相交覆盖掩码无锁逐像素采样并合成单条打印画笔
// 入参: node 所属节点, paint 画笔, mask 覆盖掩模, surface 目标表面, bounds 目标表面子像素范围, subBounds 实际绘制子像素范围, scale 采样缩放系数
// 返回: error 采样、预算或合成错误
func (r *sceneRenderer) drawPrintColorPaint(node *sceneNode, paint scenePaint, mask *image.Alpha, surface []printNativeColor, bounds, subBounds image.Rectangle, scale float64) error {
	stride := bounds.Dx()
	for y := subBounds.Min.Y; y < subBounds.Max.Y; y++ {
		rowBase := (y - bounds.Min.Y) * stride
		for x := subBounds.Min.X; x < subBounds.Max.X; x++ {
			if mask.AlphaAt(x, y).A == 0 {
				continue
			}
			point := Point{(float64(x) + .5) / scale, (float64(y) + .5) / scale}
			value, err := r.samplePrintPaint(node, paint, point, scenePixelCenter(point))
			if err != nil {
				return err
			}
			at := rowBase + x - bounds.Min.X
			surface[at], err = value.over(surface[at], r)
			if err != nil {
				return err
			}
		}
	}
	return nil
}

// drawPrintColor 复用区域覆盖和层级隔离规则，在多通道表面按实际相交子区域完成合成
// 入参: node 节点, target 背景表面, bounds 子像素范围, isoDepth 当前隔离嵌套深度, worker 工作Goroutine独占状态
// 返回: error 采样、资源或颜色错误
func (r *sceneRenderer) drawPrintColor(node *sceneNode, target []printNativeColor, bounds image.Rectangle, isoDepth int, worker *sceneWorkerState) error {
	if err := r.charge(1); err != nil {
		return err
	}
	samples := r.options.samples
	coarse := image.Rect(bounds.Min.X/samples, bounds.Min.Y/samples, bounds.Max.X/samples, bounds.Max.Y/samples)
	nodeTile := node.bounds.Intersect(coarse)
	if node.opacity == 0 || nodeTile.Empty() {
		return nil
	}
	isolated := node.opacity != 1 || node.mask != nil || node.clip != nil || node.negative
	surface := target
	surfaceBounds := bounds
	drawBounds := coarse
	nextDepth := isoDepth
	if isolated {
		isoBounds := image.Rect(nodeTile.Min.X*samples, nodeTile.Min.Y*samples, nodeTile.Max.X*samples, nodeTile.Max.Y*samples).Intersect(bounds)
		if isoBounds.Empty() {
			return nil
		}
		isoBuf, err := r.acquirePrintIsolatedSurface(isoBounds, isoDepth, worker)
		if err != nil {
			return err
		}
		defer func() {
			reserved := isoBuf.reserved
			isoBuf.reserved = 0
			r.releaseLive(reserved)
		}()
		surface = isoBuf.pixels
		surfaceBounds = isoBounds
		drawBounds = nodeTile
		nextDepth = isoDepth + 1
	}
	scale := float64(samples)
	for _, paint := range node.paints {
		paintTile := paint.bounds.Intersect(drawBounds)
		if paintTile.Empty() {
			continue
		}
		subBounds := image.Rect(paintTile.Min.X*samples, paintTile.Min.Y*samples, paintTile.Max.X*samples, paintTile.Max.Y*samples).Intersect(surfaceBounds)
		if subBounds.Empty() {
			continue
		}
		regions := paint.regions
		indices := paint.regionIndices
		if len(paint.regionBounds) == len(paint.regions) {
			filtered := worker.regions[:0]
			var filteredIdx []*rasterRegionYIndex
			hasIdx := len(indices) == len(paint.regions)
			if hasIdx {
				filteredIdx = worker.regionIndices[:0]
			}
			for i, rb := range paint.regionBounds {
				if rb.Overlaps(paintTile) {
					filtered = append(filtered, paint.regions[i])
					if hasIdx {
						filteredIdx = append(filteredIdx, indices[i])
					}
				}
			}
			worker.regions = filtered
			if hasIdx {
				worker.regionIndices = filteredIdx
			}
			if len(filtered) == 0 {
				continue
			}
			regions = filtered
			indices = filteredIdx
		}
		minY, maxY := float64(subBounds.Min.Y), float64(subBounds.Max.Y)
		if paint.aliased {
			minY, maxY = float64(paintTile.Min.Y), float64(paintTile.Max.Y)
		}
		var spans []rasterRegionYSpan
		if len(indices) > 0 {
			if cap(worker.regionSpans) < len(regions) {
				worker.regionSpans = make([]rasterRegionYSpan, len(regions))
			} else {
				worker.regionSpans = worker.regionSpans[:len(regions)]
			}
			spans = worker.regionSpans
		}
		var edgeCost uint64
		for i, region := range regions {
			var idx *rasterRegionYIndex
			if i < len(indices) {
				idx = indices[i]
			}
			c, sp := sceneRegionEdgeCostAndSpan(region, idx, minY, maxY)
			edgeCost += c
			if spans != nil {
				spans[i] = sp
			}
		}
		if err := r.chargeWorker(worker, uint64(subBounds.Dx())*uint64(subBounds.Dy())+edgeCost); err != nil {
			return err
		}
		mask, err := r.coverageScratchIndexed(regions, indices, spans, paint.aliased, subBounds, &worker.mask, worker)
		if err != nil {
			return err
		}
		if err := r.drawPrintColorPaint(node, paint, mask, surface, surfaceBounds, subBounds, scale); err != nil {
			return err
		}
	}
	for _, child := range node.children {
		if err := r.drawPrintColor(child, surface, surfaceBounds, nextDepth, worker); err != nil {
			return err
		}
	}
	if !isolated {
		return nil
	}
	var clip *image.Alpha
	if node.clip != nil {
		minY, maxY := float64(surfaceBounds.Min.Y), float64(surfaceBounds.Max.Y)
		if node.aliased {
			minY, maxY = float64(nodeTile.Min.Y), float64(nodeTile.Max.Y)
		}
		clipCost, clipSpan := sceneRegionEdgeCostAndSpan(*node.clip, node.clipIndex, minY, maxY)
		if err := r.charge(clipCost); err != nil {
			return err
		}
		var clipIndices []*rasterRegionYIndex
		var clipSpans []rasterRegionYSpan
		if node.clipIndex != nil {
			clipIndices = []*rasterRegionYIndex{node.clipIndex}
			clipSpans = []rasterRegionYSpan{clipSpan}
		}
		var err error
		clip, err = r.coverageScratchIndexed([]rasterRegion{*node.clip}, clipIndices, clipSpans, node.aliased, surfaceBounds, &worker.clip, worker)
		if err != nil {
			return err
		}
	}
	srcStride := surfaceBounds.Dx()
	dstStride := bounds.Dx()
	for y := surfaceBounds.Min.Y; y < surfaceBounds.Max.Y; y++ {
		srcRowBase := (y - surfaceBounds.Min.Y) * srcStride
		dstRowBase := (y - bounds.Min.Y) * dstStride
		for x := surfaceBounds.Min.X; x < surfaceBounds.Max.X; x++ {
			srcAt := srcRowBase + x - surfaceBounds.Min.X
			value := surface[srcAt]
			if value.alpha == 0 || clip != nil && clip.AlphaAt(x, y).A == 0 {
				continue
			}
			if err := r.charge(8); err != nil {
				return err
			}
			point := Point{(float64(x) + .5) / scale, (float64(y) + .5) / scale}
			if node.nativeMask != nil {
				mask, err := node.nativeMask(point, scenePixelCenter(point))
				if err != nil {
					return err
				}
				value.alpha *= mask.alpha
			} else if node.mask != nil {
				mask, err := node.mask(point, scenePixelCenter(point))
				if err != nil {
					return err
				}
				value.alpha *= mask.a
			}
			value.alpha *= node.opacity
			if node.negative {
				var err error
				value, err = value.convert(printWorkingSRGB, r)
				if err != nil {
					return err
				}
				for i := range 3 {
					value.value[i] = 1 - value.value[i]
				}
			}
			dstAt := dstRowBase + x - bounds.Min.X
			var err error
			target[dstAt], err = value.over(target[dstAt], r)
			if err != nil {
				return err
			}
		}
	}
	return nil
}

// averagePrintColor 在工作空间按预乘覆盖率降采样，均匀原生内区不执行RGB往返
// 入参: pixels 子像素表面, bounds 子像素范围, x, y 输出位置
// 返回: printNativeColor 降采样结果, error 转换或预算错误
func (r *sceneRenderer) averagePrintColor(pixels []printNativeColor, bounds image.Rectangle, x, y int) (printNativeColor, error) {
	samples := r.options.samples
	first := pixels[(y*samples-bounds.Min.Y)*bounds.Dx()+x*samples-bounds.Min.X]
	uniform := true
	for j := range samples {
		for i := range samples {
			value := pixels[(y*samples+j-bounds.Min.Y)*bounds.Dx()+x*samples+i-bounds.Min.X]
			if value != first {
				uniform = false
			}
		}
	}
	if uniform {
		return first, nil
	}
	working := first.blend
	sideSpace := r.printSideSpace
	for j := range samples {
		for i := range samples {
			value := pixels[(y*samples+j-bounds.Min.Y)*bounds.Dx()+x*samples+i-bounds.Min.X]
			if working == nil && value.blend != nil && value.alpha != 0 {
				working = value.blend
			}
			if sideSpace != nil && working != sideSpace && value.alpha != 0 && value.blend != nil && working != nil && !printWorkingEquivalent(working, value.blend) {
				working = sideSpace
				r.options.device.printDiagnostic("PrintSide", "overlapping source-page blend policies use the shared sRGB side space")
			}
		}
	}
	intent := printWorkingIntent(working)
	result := printNativeColor{space: working, blend: working, intent: intent}
	count := 3
	if working != nil {
		count = working.channels
	}
	factor := 1 / float64(samples*samples)
	reported := false
	for j := range samples {
		for i := range samples {
			value := pixels[(y*samples+j-bounds.Min.Y)*bounds.Dx()+x*samples+i-bounds.Min.X]
			if !reported && value.intent != IntentDefault && value.intent != intent {
				r.options.device.printDiagnostic("PrintColor", "mixed colors use the blend group output intent; per-object destination recommendations apply only before blending")
				reported = true
			}
			if value.alpha == 0 {
				continue
			}
			var err error
			value, err = value.convert(working, r)
			if err != nil {
				return printNativeColor{}, err
			}
			weight := value.alpha * factor
			result.alpha += weight
			for channel := range count {
				result.value[channel] += value.value[channel] * weight
			}
		}
	}
	if result.alpha != 0 {
		for channel := range count {
			result.value[channel] /= result.alpha
		}
	}
	return result, nil
}

// samplePrintColorNode 在单个位置完成视觉画刷的原生分量隔离合成
// 入参: node 节点, point, center 设备坐标
// 返回: printNativeColor 颜色, error 几何、采样或预算错误
func (r *sceneRenderer) samplePrintColorNode(node *sceneNode, point, center Point) (printNativeColor, error) {
	if err := r.charge(1); err != nil {
		return printNativeColor{}, err
	}
	if node.opacity == 0 {
		return printNativeColor{}, nil
	}
	if node.clip != nil {
		inside, err := r.regionContainsIndexed(*node.clip, node.clipIndex, point, center, node.aliased, nil)
		if err != nil || !inside {
			return printNativeColor{}, err
		}
	}
	var result printNativeColor
	for _, paint := range node.paints {
		inside := false
		for j, region := range paint.regions {
			var idx *rasterRegionYIndex
			if j < len(paint.regionIndices) {
				idx = paint.regionIndices[j]
			}
			var err error
			inside, err = r.regionContainsIndexed(region, idx, point, center, paint.aliased, nil)
			if err != nil {
				return printNativeColor{}, err
			}
			if inside {
				break
			}
		}
		if !inside {
			continue
		}
		value, err := r.samplePrintPaint(node, paint, point, center)
		if err != nil {
			return printNativeColor{}, err
		}
		result, err = value.over(result, r)
		if err != nil {
			return printNativeColor{}, err
		}
	}
	for _, child := range node.children {
		value, err := r.samplePrintColorNode(child, point, center)
		if err != nil {
			return printNativeColor{}, err
		}
		result, err = value.over(result, r)
		if err != nil {
			return printNativeColor{}, err
		}
	}
	if node.nativeMask != nil {
		mask, err := node.nativeMask(point, center)
		if err != nil {
			return printNativeColor{}, err
		}
		result.alpha *= mask.alpha
	} else if node.mask != nil {
		mask, err := node.mask(point, center)
		if err != nil {
			return printNativeColor{}, err
		}
		result.alpha *= mask.a
	}
	result.alpha *= node.opacity
	if node.negative && result.alpha != 0 {
		var err error
		result, err = result.convert(printWorkingSRGB, r)
		if err != nil {
			return printNativeColor{}, err
		}
		for i := range 3 {
			result.value[i] = 1 - result.value[i]
		}
	}
	return result, nil
}

// printMixIntent 为实际混合后的颜色选择组输出意图，不对每个源先作目标往返
// 入参: working 所选混合编码, intents 参与混合的对象目标意图
// 返回: RenderingIntent 混合profile意图或页面缺省相对色度
func (r *sceneRenderer) printMixIntent(working *printWorkingSpace, intents ...RenderingIntent) RenderingIntent {
	intent := printWorkingIntent(working)
	for _, source := range intents {
		if source != IntentDefault && source != intent {
			r.options.device.printDiagnostic("PrintColor", "mixed colors use the blend group output intent; per-object destination recommendations apply only before blending")
			break
		}
	}
	return intent
}

// printColorImage 先选择有效图像ICC，设备执行在实际需要时才准备源转换
// 入参: brush 图像画刷, part 图像部件, source 不可变原始图像
// 返回: *rasterImage 具有独立颜色选择的视图, error 引用、profile或资源错误
func (c *sceneImageCache) printColorImage(brush *Brush, part string, source *rasterImage) (*rasterImage, error) {
	if err := checkContext(c.context); err != nil {
		return nil, err
	}
	if brush.ImageProfileURI == "" && (len(source.profile) == 0 || source.jxr == nil && imageCICPUsable(source.cicp)) {
		return source, nil
	}
	if c.colors == nil {
		return nil, fmt.Errorf("%w: print image ICC loader", ErrUnsupported)
	}
	var associatedErr error
	if brush.ImageProfileURI != "" {
		profile, unusable, err := c.colors.profileUsability(brush.Part, brush.ImageProfileURI, c.context)
		if err != nil && !unusable {
			return nil, err
		}
		if err == nil {
			compatible, e := imageICCCompatible(source, profile)
			if e != nil {
				err = e
			} else if compatible {
				value := *source
				value.selectedProfile = profile
				value.associatedProfile = true
				return &value, nil
			} else {
				if c.format == FormatXPS {
					return defaultImageProfile(source), nil
				}
				err = fmt.Errorf("%w: associated print image profile channels", ErrInvalid)
			}
		}
		associatedErr = err
		if c.format == FormatXPS && err != nil {
			return nil, err
		}
	}
	if len(source.profile) != 0 {
		profile, err := c.colors.embeddedProfile(part, source.profile, source.profileCompressed)
		if err != nil {
			return nil, errors.Join(associatedErr, err)
		}
		compatible, err := imageICCCompatible(source, profile)
		if err != nil {
			return nil, errors.Join(associatedErr, err)
		}
		if !compatible {
			if c.format == FormatXPS {
				return defaultImageProfile(source), nil
			}
			return nil, errors.Join(associatedErr, fmt.Errorf("%w: embedded print image profile channels", ErrInvalid))
		}
		value := *source
		value.selectedProfile = profile
		return &value, nil
	}
	return nil, associatedErr
}

// xyz 将非预乘分量连接到D50物理XYZ，保留扩展范围并保证多核并发安全初始化
// 入参: values 编码分量
// 返回: [3]float64 PCS, error 变换或数据错误
func (s *printWorkingSpace) xyz(values [iccMaxChannels]float64) ([3]float64, error) {
	if s == nil {
		return [3]float64{values[0], values[1], values[2]}, nil
	}
	if s.profile != nil {
		forward := s.forward.Load()
		if forward == nil {
			s.initMu.Lock()
			forward = s.forward.Load()
			if forward == nil {
				if err := s.renderer.charge(uint64(len(s.profile.data))); err != nil {
					s.initMu.Unlock()
					return [3]float64{}, err
				}
				prepared, err := prepareICCTransform(s.profile, uint32(s.intent-1))
				if err != nil {
					s.initMu.Unlock()
					return [3]float64{}, err
				}
				s.forward.Store(prepared)
				forward = prepared
			}
			s.initMu.Unlock()
		}
		if err := s.renderer.charge(printICCSourceWork(forward)); err != nil {
			return [3]float64{}, err
		}
		return forward.toXYZ(values[:s.channels], false)
	}
	rgb := [3]float64{values[0], values[1], values[2]}
	if s.space == ColorSRGB {
		for i := range rgb {
			rgb[i] = renderSRGBToLinear(colorClamp(rgb[i]))
		}
	}
	return iccMatrixColor(iccPCSFromLinearRGB, rgb), nil
}

// encode 将D50物理XYZ连接到工作编码，支持最多十五通道并保证多核并发安全初始化
// 入参: xyz PCS
// 返回: [iccMaxChannels]float64 工作分量, error 变换错误
func (s *printWorkingSpace) encode(xyz [3]float64) ([iccMaxChannels]float64, error) {
	if s == nil {
		return [iccMaxChannels]float64{xyz[0], xyz[1], xyz[2]}, nil
	}
	if s.profile != nil {
		reverse := s.reverse.Load()
		if reverse == nil {
			s.initMu.Lock()
			reverse = s.reverse.Load()
			if reverse == nil {
				if err := s.renderer.charge(uint64(len(s.profile.data))); err != nil {
					s.initMu.Unlock()
					return [iccMaxChannels]float64{}, err
				}
				prepared, err := prepareICCTarget(s.profile, uint32(s.intent-1), s.renderer.options.context)
				if err != nil {
					s.initMu.Unlock()
					return [iccMaxChannels]float64{}, err
				}
				s.reverse.Store(prepared)
				reverse = prepared
			}
			s.initMu.Unlock()
		}
		if err := s.renderer.charge(iccTargetWork(reverse)); err != nil {
			return [iccMaxChannels]float64{}, err
		}
		return reverse.fromXYZ(xyz)
	}
	rgb := iccMatrixColor(iccPCSDisplayMatrix, xyz)
	if s.space == ColorSRGB {
		for i := range rgb {
			rgb[i] = renderLinearToSRGB(colorClamp(rgb[i]))
		}
	}
	return [iccMaxChannels]float64{rgb[0], rgb[1], rgb[2]}, nil
}

// convert 保持相同编码的原始分量，否则通过PCS作一次明确连接
// 入参: target 目标工作编码, r 场景渲染器
// 返回: printNativeColor 目标编码颜色, error 预算或变换错误
func (c printNativeColor) convert(target *printWorkingSpace, r *sceneRenderer) (printNativeColor, error) {
	if c.space == target || c.alpha == 0 || c.space != nil && target != nil && (c.space.profile != nil && target.profile != nil && c.space.hash == target.hash || c.space.profile == nil && target.profile == nil && c.space.space == target.space) {
		c.space = target
		return c, nil
	}
	if err := r.charge(128); err != nil {
		return printNativeColor{}, err
	}
	xyz, err := c.space.xyz(c.value)
	if err != nil {
		return printNativeColor{}, err
	}
	value, err := target.encode(xyz)
	if err != nil {
		return printNativeColor{}, err
	}
	c.value, c.space = value, target
	return c, nil
}

// over 按当前源页混合空间执行source-over，满覆盖前景不丢失原生编码身份
// 入参: background 背景颜色, r 场景渲染器
// 返回: printNativeColor 合成颜色, error 变换或预算错误
func (c printNativeColor) over(background printNativeColor, r *sceneRenderer) (printNativeColor, error) {
	if c.alpha == 0 {
		return background, nil
	}
	if c.alpha == 1 || background.alpha == 0 {
		return c, nil
	}
	working := c.blend
	if r.printSideSpace != nil && background.blend != nil && working != nil && !printWorkingEquivalent(working, background.blend) {
		working = r.printSideSpace
		r.options.device.printDiagnostic("PrintSide", "overlapping source-page blend policies use the shared sRGB side space")
	}
	foreground, err := c.convert(working, r)
	if err != nil {
		return printNativeColor{}, err
	}
	back, err := background.convert(working, r)
	if err != nil {
		return printNativeColor{}, err
	}
	alpha := foreground.alpha + back.alpha*(1-foreground.alpha)
	count := 3
	if working != nil {
		count = working.channels
	}
	for i := range count {
		foreground.value[i] = (foreground.value[i]*foreground.alpha + back.value[i]*back.alpha*(1-foreground.alpha)) / alpha
	}
	foreground.alpha = alpha
	foreground.blend = working
	foreground.intent = r.printMixIntent(working, c.intent, background.intent)
	return foreground, nil
}

// printPixel 将完整高精度颜色编码为设备分量，只在最终写入时量化并支持十五通道并发输出
// 入参: x, y 输出坐标, value 合成结果, r 场景渲染器
// 返回: error 转换、预算或数值错误
func (s *deviceRenderState) printPixel(x, y int, value printNativeColor, r *sceneRenderer) error {
	if !finite1(value.alpha) || value.alpha < 0 || value.alpha > 1 {
		return fmt.Errorf("%w: print output alpha", ErrLimit)
	}
	var channels [iccMaxChannels]float64
	alpha := uint16(math.Floor(colorClamp(value.alpha)*65535 + .5))
	if alpha != 0 {
		if value.space != nil && value.space.profile != nil && value.space.hash == s.printProfileHash {
			channels = value.value
		} else {
			xyz, err := value.space.xyz(value.value)
			if err != nil {
				return err
			}
			intent := value.intent
			if intent == IntentDefault {
				intent = IntentRelativeColorimetric
			}
			target := s.printTarget[intent-1].Load()
			if target == nil {
				s.printTargetMu.Lock()
				target = s.printTarget[intent-1].Load()
				if target == nil {
					if err := r.charge(uint64(len(s.target.profile.data))); err != nil {
						s.printTargetMu.Unlock()
						return err
					}
					prepared, err := prepareICCTarget(s.target.profile, uint32(intent-1), r.options.context)
					if err != nil {
						s.printTargetMu.Unlock()
						return err
					}
					s.printTarget[intent-1].Store(prepared)
					target = prepared
				}
				s.printTargetMu.Unlock()
			}
			if err := r.charge(iccTargetWork(target)); err != nil {
				return err
			}
			channels, err = target.fromXYZ(xyz)
			if err != nil {
				return err
			}
		}
	}
	if err := r.charge(uint64(8 + s.result.Channels*4)); err != nil {
		return err
	}
	at := (y-s.result.Rect.Min.Y)*s.result.Stride + (x-s.result.Rect.Min.X)*(s.result.Channels+1)
	for i := range s.result.Channels {
		if !finite1(channels[i]) {
			return fmt.Errorf("%w: print output component", ErrLimit)
		}
		s.result.Pix[at+i] = uint16(math.Floor(colorClamp(channels[i])*65535 + 0.5))
	}
	s.result.Pix[at+s.result.Channels] = alpha
	return nil
}

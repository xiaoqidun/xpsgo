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
	"errors"
	"fmt"
	"image"
	"image/color"
	"io"
	"maps"
	"math"
	"slices"
	"strings"
	"sync"

	"github.com/xiaoqidun/gfxgo"
	"github.com/xiaoqidun/jxrgo"
)

// jxrRowCacheMaxBytes 定义单个JPEG XR两行滑动缓存允许占用的最大内存字节数
const jxrRowCacheMaxBytes = 32 << 20

// jxrSampleNative 等常量表示JPEG XR渲染采样阶段选择的数据通道视图
const (
	jxrSampleNative jxrSampleMode = iota
	jxrSampleRGB
	jxrSampleLinear
)

// defaultLossyImageQuality 定义有损图像重压缩未指定质量时的默认JPEG品质
const defaultLossyImageQuality = 85

// jxrSampleMode 表示JPEG XR采样器读取原生分量、设备域RGB或线性scRGB的模式
type jxrSampleMode uint8

// jxrLinearKey 唯一标识一组按需缓存的JPEG XR线性读取器参数
type jxrLinearKey struct {
	applyCICP   bool
	applyICC    bool
	intent      jxrgo.RenderingIntent
	hdrPeakNits float64
}

// jxrImage 保存独立解码图像的原生通道、八位直出图像与按需缓存读取器，取样时处理非预乘，不复制整幅像素
type jxrImage struct {
	bounds        image.Rectangle
	raster        *jxrgo.Raster
	direct        image.Image
	info          jxrgo.Info
	components    [iccMaxChannels + 1]jxrgo.Component
	limits        jxrgo.Limits
	channels      int
	alpha         bool
	premultiplied bool
	linear        bool
	ycc           bool
	units         uint64
	readerMu      sync.Mutex
	rgbReader     *jxrgo.RGBReader
	linearReaders map[jxrLinearKey]*jxrgo.LinearReader
	rowPool       sync.Pool
}

// jxrRowBuffer 保存JPEG XR单行批量读取的可复用通道、四分量行与位模式缓冲
type jxrRowBuffer struct {
	channels [iccMaxChannels][]float64
	alpha    []float64
	rgba     []float64
	bits     []uint32
}

// jxrRowCache 保存单工作Goroutine独占的两行滑动行缓存及读取器引用，避免双线性采样重复逐像素读取
type jxrRowCache struct {
	source       *jxrImage
	ctx          context.Context
	mode         jxrSampleMode
	key          jxrLinearKey
	linearReader *jxrgo.LinearReader
	rgbReader    *jxrgo.RGBReader
	rows         [2]jxrRowBuffer
	ys           [2]int
	valid        [2]bool
	ctxTick      uint8
}

// jxrDecodeWorkersKey 用于在Context中传递本次绘制允许的JPEG XR解码并发上限
type jxrDecodeWorkersKey struct{}

// imageDisplayRequirement 记录全包页面与资源字典中对单张图像的最大显示缩放要求与外挂配置状态
type imageDisplayRequirement struct {
	maxScaleX       float64
	maxScaleY       float64
	hasBounds       bool
	uncertain       bool
	externalProfile bool
	directColor     bool
}

// areaDownsampleSpan 保存可分离盒滤波单个目标列在源图像上的水平覆盖区间及两端截断权重
type areaDownsampleSpan struct {
	ix0    int
	ix1    int
	wFirst float64
	wLast  float64
	totalW float64
}

// withJXRDecodeWorkers 将绘制选项中的显式并发上限附着至图像解码Context
// 入参: ctx 基础取消Context, workers 绘制并发上限，零值保持自动策略
// 返回: context.Context 携带并发上限的Context
func withJXRDecodeWorkers(ctx context.Context, workers int) context.Context {
	if workers <= 0 {
		return ctx
	}
	return context.WithValue(ctx, jxrDecodeWorkersKey{}, workers)
}

// jxrDecodeWorkers 根据Context并发上限、像素规模与内存预算计算JPEG XR有效解码工作数
// 入参: ctx 解码Context, maxPixels 剩余像素预算, memoryLimit 可用解码内存上限
// 返回: int 合法的解码并发工作数
func jxrDecodeWorkers(ctx context.Context, maxPixels, memoryLimit uint64) int {
	requested, _ := ctx.Value(jxrDecodeWorkersKey{}).(int)
	if requested == 1 || maxPixels < 16384 || memoryLimit < 4<<20 {
		return 1
	}
	tasks := int(min(maxPixels/4096, 64))
	return budgetXPSWorkers(resolveXPSWorkers(requested, tasks), memoryLimit, 2<<20)
}

// jxrDecodeMemoryLimit 依据字节与像素预算推导JPEG XR解码工作内存上限，执行饱和防溢出保护
// 入参: inputBytes 输入文件字节数, maxPixels 剩余RGBA64等价容量, maxBytes 调用方声明的图像字节上限
// 返回: uint64 受地址空间保护的工作内存上限
func jxrDecodeMemoryLimit(inputBytes, maxPixels, maxBytes uint64) uint64 {
	const maxAddressable = uint64(^uint(0) >> 1)
	limit := uint64(rasterMaxWork)
	if maxBytes > limit {
		limit = min(maxBytes, maxAddressable)
	}
	if inputBytes > limit {
		limit = min(inputBytes, maxAddressable)
	}
	var pixelBytes uint64
	if maxPixels > maxAddressable/16 {
		pixelBytes = maxAddressable
	} else {
		pixelBytes = maxPixels * 16
	}
	if pixelBytes > limit {
		limit = pixelBytes
	}
	return limit
}

// selectJXRPrimaryImage 在JPEG XR多图容器中跳过Preview目录并选出首个主图索引及信息
// 入参: ctx 取消Context, decoder 已初始化的JPEG XR解码器
// 返回: int 选中的图像目录索引, jxrgo.Info 选中图像元数据, error 目录读取、取消或仅含预览图错误
func selectJXRPrimaryImage(ctx context.Context, decoder *jxrgo.Decoder) (int, jxrgo.Info, error) {
	count, err := decoder.ImageCount(ctx)
	if err != nil {
		return 0, jxrgo.Info{}, jxrImageError(err)
	}
	if count <= 1 {
		info := decoder.Info()
		if info.ImageType&jxrgo.ImageTypePreview != 0 {
			return 0, jxrgo.Info{}, fmt.Errorf("%w: JPEG XR container has only preview image", ErrInvalid)
		}
		return 0, info, nil
	}
	for index := range count {
		info, err := decoder.ImageInfo(ctx, index)
		if err != nil {
			return 0, jxrgo.Info{}, jxrImageError(err)
		}
		if info.ImageType&jxrgo.ImageTypePreview == 0 {
			return index, info, nil
		}
	}
	return 0, jxrgo.Info{}, fmt.Errorf("%w: JPEG XR container has no primary image", ErrInvalid)
}

// jxrImageCICP 将JXRGo的CICP色彩编码结构转换为文档图像统一的四元组描述
// 入参: encoding 可选JPEG XR CICP编码声明
// 返回: *imageCICP 统一CICP四元组，空指针保持nil
func jxrImageCICP(encoding *jxrgo.ColorEncoding) *imageCICP {
	if encoding == nil {
		return nil
	}
	return &imageCICP{
		primaries: encoding.Primaries,
		transfer:  encoding.Transfer,
		matrix:    encoding.Matrix,
		fullRange: encoding.FullRange,
	}
}

// jxrImageColorSpace 将JXRGo色彩空间枚举映射为公开图像源色彩空间类别
// 入参: space JXRGo色彩空间标识
// 返回: ImageColorSpace 公开图像源色彩空间
func jxrImageColorSpace(space jxrgo.ColorSpace) ImageColorSpace {
	switch space {
	case jxrgo.ColorGray:
		return ImageColorGray
	case jxrgo.ColorRGB:
		return ImageColorRGB
	case jxrgo.ColorYCC:
		return ImageColorYCC
	case jxrgo.ColorCMYK, jxrgo.ColorCMYKDirect:
		return ImageColorCMYK
	case jxrgo.ColorMultiChannel:
		return ImageColorMultiChannel
	default:
		return ImageColorUnknown
	}
}

// jxrEXIFOrientation 将JPEG XR的0至7方向枚举转换为EXIF/TIFF Tag 274的1至8方向编码
// 入参: orientation JXRGo声明方向
// 返回: uint32 标准EXIF/TIFF方向值（1至8）
func jxrEXIFOrientation(orientation jxrgo.Orientation) uint32 {
	switch orientation {
	case jxrgo.OrientationNone:
		return 1
	case jxrgo.OrientationFlipY:
		return 4
	case jxrgo.OrientationFlipX:
		return 2
	case jxrgo.OrientationFlipXY:
		return 3
	case jxrgo.OrientationRotate90:
		return 6
	case jxrgo.OrientationRotate90FlipY:
		return 7
	case jxrgo.OrientationRotate90FlipX:
		return 5
	case jxrgo.OrientationRotate90FlipXY:
		return 8
	default:
		return 1
	}
}

// jxrIsFloating 判断JPEG XR颜色通道是否采用IEEE半精度或单精度浮点样本编码
// 入参: info JPEG XR图像元数据
// 返回: bool 是否为浮点样本
func jxrIsFloating(info jxrgo.Info) bool {
	count := min(info.Channels, len(info.Components))
	for i := range count {
		if info.Components[i].Format == jxrgo.SampleFloat {
			return true
		}
	}
	return false
}

// jxrIntentFromICC 将ICC头部标准意图编码映射为JXRGo渲染意图枚举
// 入参: intent ICC意图编号，0感知、1相对、2饱和度、3绝对
// 返回: jxrgo.RenderingIntent 对应的JXRGo渲染意图
func jxrIntentFromICC(intent uint32) jxrgo.RenderingIntent {
	switch intent {
	case 0:
		return jxrgo.IntentPerceptual
	case 2:
		return jxrgo.IntentSaturation
	case 3:
		return jxrgo.IntentAbsolute
	default:
		return jxrgo.IntentRelative
	}
}

// jxrIntentFromRender 将公开RenderingIntent映射为JXRGo渲染意图枚举
// 入参: intent 文档渲染意图
// 返回: jxrgo.RenderingIntent 对应的JXRGo渲染意图
func jxrIntentFromRender(intent RenderingIntent) jxrgo.RenderingIntent {
	switch intent {
	case IntentPerceptual:
		return jxrgo.IntentPerceptual
	case IntentSaturation:
		return jxrgo.IntentSaturation
	case IntentAbsoluteColorimetric:
		return jxrgo.IntentAbsolute
	default:
		return jxrgo.IntentRelative
	}
}

// jxrDecodeOptions 构造JXRGo解码参数，并在配置警告回调时将JPEG XR恢复诊断附带部件名与字节偏移转发
// 入参: workers 并发Goroutine上限, limits JXRGo资源上限, part 所属图像部件URI, warning 非标准恢复警告回调
// 返回: *jxrgo.DecodeOptions JXRGo解码选项
func jxrDecodeOptions(workers int, limits jxrgo.Limits, part string, warning func(Diagnostic)) *jxrgo.DecodeOptions {
	opts := &jxrgo.DecodeOptions{Workers: workers, Limits: limits}
	if warning != nil {
		opts.Warning = func(diag jxrgo.Diagnostic) {
			message := diag.Message
			if diag.Offset >= 0 {
				message = fmt.Sprintf("offset %d: %s", diag.Offset, diag.Message)
			}
			emitWarning(warning, Diagnostic{Part: part, Message: message})
		}
	}
	return opts
}

// jxrCanDirect8 判断JPEG XR主图是否严格满足jxrgo.DecodeContext零中间NRGBA64无损直出八位标准图像的条件
// 入参: info 已方向变换的主图元数据, imageIndex 选中的图像目录索引
// 返回: bool 是否可安全直出*image.Gray、*image.RGBA或*image.NRGBA
func jxrCanDirect8(info jxrgo.Info, imageIndex int) bool {
	if imageIndex != 0 || len(info.ICCProfile) != 0 || info.ColorEncoding != nil || info.Linear || info.Premultiplied || info.ColorHint == jxrgo.ColorHintUnspecified {
		return false
	}
	if info.Bounds.Empty() || info.Bounds.Min != (image.Point{}) {
		return false
	}
	switch info.ColorSpace {
	case jxrgo.ColorGray:
		if info.Channels != 1 {
			return false
		}
	case jxrgo.ColorRGB:
		if info.Channels != 3 {
			return false
		}
	default:
		return false
	}
	stride := info.Channels
	if info.Alpha {
		stride++
	}
	if len(info.Components) != stride {
		return false
	}
	for _, comp := range info.Components {
		if comp.Format != jxrgo.SampleUnsigned || comp.Inverted || comp.Precision != 8 || comp.XStep != 1 || comp.YStep != 1 || comp.Bounds != info.Bounds {
			return false
		}
		if comp.XPositionKnown && comp.XOffset != 0 || comp.YPositionKnown && comp.YOffset != 0 {
			return false
		}
	}
	return true
}

// decodeJXRImageWithWarning 按警告回调使用JXRGo重建主图，对八位无符号灰度/RGB/非预乘RGBA直出紧凑标准图像，其余保留原生栅格与ICC/CICP元数据
// 入参: ctx 已规范化取消Context, data JPEG XR文件, maxPixels 剩余RGBA64等价容量, maxBytes 调用方图像字节上限, part 所属图像部件URI, warning 非标准恢复警告回调
// 返回: *rasterImage 独立原生图像, error 数据、能力、资源或取消错误
func decodeJXRImageWithWarning(ctx context.Context, data []byte, maxPixels, maxBytes uint64, part string, warning func(Diagnostic)) (*rasterImage, error) {
	return decodeJXRImageCore(ctx, data, maxPixels, maxBytes, part, warning, true)
}

// decodeJXRRasterWithWarning 强制重建原生*jxrgo.Raster供无损重编码使用，完整保留原始多通道与编码提示元数据
// 入参: ctx 已规范化取消Context, data JPEG XR文件, maxPixels 剩余RGBA64等价容量, maxBytes 调用方图像字节上限, part 所属图像部件URI, warning 非标准恢复警告回调
// 返回: *rasterImage 携带原生jxrgo.Raster的图像, error 数据、能力、资源或取消错误
func decodeJXRRasterWithWarning(ctx context.Context, data []byte, maxPixels, maxBytes uint64, part string, warning func(Diagnostic)) (*rasterImage, error) {
	return decodeJXRImageCore(ctx, data, maxPixels, maxBytes, part, warning, false)
}

// decodeJXRImageCore 统一执行JPEG XR容器校验、预算检查、八位直出优化及原生栅格回退解码
// 入参: ctx 已规范化取消Context, data JPEG XR文件, maxPixels 剩余RGBA64等价容量, maxBytes 调用方图像字节上限, part 所属图像部件URI, warning 非标准恢复警告回调, allowDirect8 是否启用八位直出路径
// 返回: *rasterImage 独立解码图像, error 数据、能力、资源或取消错误
func decodeJXRImageCore(ctx context.Context, data []byte, maxPixels, maxBytes uint64, part string, warning func(Diagnostic), allowDirect8 bool) (*rasterImage, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if maxPixels == 0 {
		return nil, fmt.Errorf("%w: JPEG XR document pixel capacity", ErrLimit)
	}
	if maxBytes > 0 && uint64(len(data)) > maxBytes {
		return nil, fmt.Errorf("%w: JPEG XR input byte budget", ErrLimit)
	}
	memoryLimit := jxrDecodeMemoryLimit(uint64(len(data)), maxPixels, maxBytes)
	workers := jxrDecodeWorkers(ctx, maxPixels, memoryLimit)
	limits := jxrgo.Limits{MaxInputBytes: uint64(max(1, len(data))), MaxPixels: maxPixels, MaxMemoryBytes: memoryLimit}
	collect, flush := newWarningBuffer(warning)
	decoder, err := jxrgo.NewDecoderBytes(ctx, data, jxrDecodeOptions(workers, limits, part, collect))
	if err != nil {
		return nil, jxrImageError(err)
	}
	defer decoder.Close()
	if decoder.Info().Format != jxrgo.FormatJXR {
		return nil, fmt.Errorf("%w: JPEG XR requires a file container", ErrInvalid)
	}
	imageIndex, info, err := selectJXRPrimaryImage(ctx, decoder)
	if err != nil {
		return nil, err
	}
	stride := info.Channels
	if info.Alpha {
		stride++
	}
	if info.Channels < 1 || info.Channels > iccMaxChannels || len(info.Components) != stride {
		return nil, fmt.Errorf("%w: JPEG XR component count", ErrUnsupported)
	}
	ycc := false
	switch info.ColorSpace {
	case jxrgo.ColorGray, jxrgo.ColorRGB, jxrgo.ColorCMYK, jxrgo.ColorCMYKDirect, jxrgo.ColorMultiChannel:
	case jxrgo.ColorYCC:
		if info.Channels != 3 {
			return nil, fmt.Errorf("%w: JPEG XR YCC component count", ErrUnsupported)
		}
		ycc = true
	default:
		return nil, fmt.Errorf("%w: JPEG XR document color interpretation", ErrUnsupported)
	}
	storage := 0
	for _, component := range info.Components {
		if !ycc && (component.Bounds != info.Bounds || component.XStep != 1 || component.YStep != 1) {
			return nil, fmt.Errorf("%w: JPEG XR subsampled document components", ErrUnsupported)
		}
		width := 2
		if component.Precision == 32 && (component.Format == jxrgo.SampleFloat || component.Format == jxrgo.SampleFixed) {
			width = 4
		}
		storage += width
	}
	units := uint64((storage + 7) / 8)
	count := uint64(info.Bounds.Dx()) * uint64(info.Bounds.Dy())
	if info.Bounds.Min != (image.Point{}) || info.Bounds.Empty() || info.Bounds.Dx() > rasterMaxDimension || info.Bounds.Dy() > rasterMaxDimension || count > maxPixels/units {
		return nil, fmt.Errorf("%w: JPEG XR document pixel capacity", ErrLimit)
	}
	if allowDirect8 && jxrCanDirect8(info, imageIndex) {
		directImg, derr := decoder.DecodeDisplay(ctx)
		if derr != nil {
			return nil, jxrImageError(derr)
		}
		_ = decoder.Close()
		switch directImg.(type) {
		case *image.Gray, *image.RGBA, *image.NRGBA:
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
			view := &jxrImage{
				bounds:   info.Bounds,
				direct:   directImg,
				info:     info,
				limits:   limits,
				channels: info.Channels,
				alpha:    info.Alpha,
				units:    units,
			}
			flush()
			return &rasterImage{
				pixels:      directImg,
				jxr:         view,
				dpi:         Point{info.Resolution.X, info.Resolution.Y},
				channels:    info.Channels,
				srgb:        info.ColorHint == jxrgo.ColorHintSRGB,
				colorSpace:  jxrImageColorSpace(info.ColorSpace),
				hasAlpha:    info.Alpha,
				bitDepth:    8,
				orientation: jxrEXIFOrientation(info.Orientation),
			}, nil
		}
		return decodeJXRImageCore(ctx, data, maxPixels, maxBytes, part, warning, false)
	}
	var raster *jxrgo.Raster
	if imageIndex == 0 {
		raster, err = decoder.Decode(ctx)
	} else {
		raster, err = decoder.DecodeImage(ctx, imageIndex)
	}
	if err != nil {
		return nil, jxrImageError(err)
	}
	_ = decoder.Close()
	premultiplied := info.Premultiplied && info.Alpha
	view := &jxrImage{
		bounds:        info.Bounds,
		raster:        raster,
		info:          info,
		limits:        limits,
		channels:      info.Channels,
		alpha:         info.Alpha,
		premultiplied: premultiplied,
		linear:        info.Linear,
		ycc:           ycc,
		units:         units,
	}
	for index := range stride {
		component, err := raster.Component(index)
		if err != nil {
			return nil, jxrImageError(err)
		}
		view.components[index] = component
	}
	for index := range stride {
		isAlpha := view.alpha && index == view.channels
		compInfo := view.components[index].Info()
		if compInfo.Format == jxrgo.SampleFloat || isAlpha && view.linear {
			if err := validateJXRFiniteComponent(ctx, view.components[index], compInfo.Bounds, isAlpha); err != nil {
				return nil, err
			}
		}
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	flush()
	return &rasterImage{
		jxr:          view,
		dpi:          Point{info.Resolution.X, info.Resolution.Y},
		channels:     info.Channels,
		profile:      info.ICCProfile,
		cicp:         jxrImageCICP(info.ColorEncoding),
		srgb:         info.ColorHint == jxrgo.ColorHintSRGB,
		linear:       info.Linear,
		multiChannel: info.ColorSpace == jxrgo.ColorMultiChannel,
		colorSpace:   jxrImageColorSpace(info.ColorSpace),
		hasAlpha:     info.Alpha,
		bitDepth:     int(info.Components[0].Precision),
		floating:     jxrIsFloating(info),
		orientation:  jxrEXIFOrientation(info.Orientation),
	}, nil
}

// validateJXRFiniteComponent 批量校验浮点或线性透明分量的有限性，浮点通道使用位模式行读取避免逐像素转换
// 入参: ctx 取消Context, component 分量视图, bounds 分量自身像素范围, isAlpha 是否为透明度分量
// 返回: error 取消、读取或非有限数值错误
func validateJXRFiniteComponent(ctx context.Context, component jxrgo.Component, bounds image.Rectangle, isAlpha bool) error {
	label := "JPEG XR non-finite color"
	if isAlpha {
		label = "JPEG XR non-finite alpha"
	}
	info := component.Info()
	switch info.Format {
	case jxrgo.SampleUnsigned, jxrgo.SampleFixed, jxrgo.SampleRGBE:
		return checkContext(ctx)
	case jxrgo.SampleFloat:
		if info.Precision == 32 || info.Precision == 16 {
			mask := uint32(0x7f800000)
			if info.Precision == 16 {
				mask = 0x7c00
			}
			row := make([]uint32, bounds.Dx())
			for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
				if err := checkContext(ctx); err != nil {
					return err
				}
				if err := component.ReadRowBits(y, row); err != nil {
					return jxrImageError(err)
				}
				for _, bits := range row {
					if bits&mask == mask {
						return fmt.Errorf("%w: %s", ErrUnsupported, label)
					}
				}
			}
			return nil
		}
	}
	row := make([]float64, bounds.Dx())
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		if err := checkContext(ctx); err != nil {
			return err
		}
		if err := component.ReadRow(y, row); err != nil {
			return jxrImageError(err)
		}
		for _, value := range row {
			if !finite1(value) {
				return fmt.Errorf("%w: %s", ErrUnsupported, label)
			}
		}
	}
	return nil
}

// jxrUnpremultiply 展开JPEG XR预乘颜色分量，扩展范围通道保留原始域并统一拒绝非有限结果
// 入参: value 源颜色分量, alpha 已校验的单位区间透明度, preserveExtended 是否保留超单位区间分量
// 返回: float64 非预乘颜色分量, error 非有限颜色错误
func jxrUnpremultiply(value, alpha float64, preserveExtended bool) (float64, error) {
	if !finite1(value) {
		return 0, fmt.Errorf("%w: JPEG XR non-finite color", ErrUnsupported)
	}
	if alpha == 0 {
		return 0, nil
	}
	unpremultiplied := value / alpha
	if !finite1(unpremultiplied) {
		return 0, fmt.Errorf("%w: JPEG XR non-finite color", ErrUnsupported)
	}
	if preserveExtended {
		return unpremultiplied, nil
	}
	return colorClamp(unpremultiplied), nil
}

// jxrEffectiveChromaOffset 返回子采样分量的有效色度相位偏移，未知相位采用ITU-T T.832默认居中相位
// 入参: offset 声明的相位偏移, step 下采样步长, known 是否显式声明相位
// 返回: float64 有效相位偏移
func jxrEffectiveChromaOffset(offset float64, step uint8, known bool) float64 {
	if known {
		return offset
	}
	return float64(step-1) * 0.5
}

// jxrResampleAxis 按源分量相位步长计算主网格坐标在子采样平面上的双线性邻点与权重
// 入参: at 零起点主网格坐标, count 子采样轴长度, offset 有效相位偏移, step 下采样步长
// 返回: int 低索引, int 高索引, float64 插值权重
func jxrResampleAxis(at, count int, offset float64, step uint8) (int, int, float64) {
	if count <= 1 || step <= 1 {
		idx := max(0, min(count-1, at))
		return idx, idx, 0
	}
	position := (float64(at) - offset) / float64(step)
	position = max(0, min(float64(count-1), position))
	low := int(math.Floor(position))
	return low, min(low+1, count-1), position - float64(low)
}

// jxrSampleComponent 在主图网格读取单个源分量，子采样分量执行零分配相位双线性上采样
// 入参: comp 源分量视图, x, y 主图坐标, bounds 主图范围
// 返回: float64 原生源分量数值, error 取样或非有限插值错误
func jxrSampleComponent(comp jxrgo.Component, x, y int, bounds image.Rectangle) (float64, error) {
	info := comp.Info()
	if info.XStep == 1 && info.YStep == 1 && info.Bounds == bounds {
		value, err := comp.Sample(x, y)
		if err != nil {
			return 0, jxrImageError(err)
		}
		return value, nil
	}
	ox := jxrEffectiveChromaOffset(info.XOffset, info.XStep, info.XPositionKnown)
	oy := jxrEffectiveChromaOffset(info.YOffset, info.YStep, info.YPositionKnown)
	x0, x1, fx := jxrResampleAxis(x-bounds.Min.X, info.Bounds.Dx(), ox, info.XStep)
	y0, y1, fy := jxrResampleAxis(y-bounds.Min.Y, info.Bounds.Dy(), oy, info.YStep)
	bx, by := info.Bounds.Min.X, info.Bounds.Min.Y
	if fx == 0 && fy == 0 {
		value, err := comp.Sample(bx+x0, by+y0)
		if err != nil {
			return 0, jxrImageError(err)
		}
		return value, nil
	}
	var values [4]float64
	for idx, pt := range [4]image.Point{{x0, y0}, {x1, y0}, {x0, y1}, {x1, y1}} {
		if idx&1 != 0 && fx == 0 || idx&2 != 0 && fy == 0 {
			continue
		}
		v, err := comp.Sample(bx+pt.X, by+pt.Y)
		if err != nil {
			return 0, jxrImageError(err)
		}
		if !finite1(v) {
			return 0, fmt.Errorf("%w: JPEG XR non-finite color", ErrUnsupported)
		}
		values[idx] = v
	}
	return (values[0]*(1-fx)+values[1]*fx)*(1-fy) + (values[2]*(1-fx)+values[3]*fx)*fy, nil
}

// jxrRowCacheBytes 计算单个JPEG XR两行滑动缓存所需字节数，供受控内存预算判定使用
// 入参: source 只读JPEG XR视图, mode 采样模式
// 返回: uint64 两行滑动缓存估算字节数
func jxrRowCacheBytes(source *jxrImage, mode jxrSampleMode) uint64 {
	width := source.bounds.Dx()
	if width <= 0 {
		return 0
	}
	if mode != jxrSampleNative {
		return uint64(width) * 4 * 8 * 2
	}
	planes := uint64(source.channels)
	if source.alpha {
		planes++
	}
	return uint64(width) * (planes*8 + 4) * 2
}

// jxrImageError 将底层JPEG XR编解码器错误映射到文档引擎分类，优先透传Context取消及已有引擎哨兵并保留原始错误链
// 入参: err 底层编解码错误
// 返回: error 文档层错误
func jxrImageError(err error) error {
	if err == nil {
		return nil
	}
	if errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
		return err
	}
	if errors.Is(err, ErrInvalid) || errors.Is(err, ErrUnsupported) || errors.Is(err, ErrLimit) || errors.Is(err, ErrClosed) || errors.Is(err, ErrNotFound) {
		return err
	}
	var category error
	switch {
	case errors.Is(err, jxrgo.ErrInvalid):
		category = ErrInvalid
	case errors.Is(err, jxrgo.ErrUnsupported):
		category = ErrUnsupported
	case errors.Is(err, jxrgo.ErrLimit):
		category = ErrLimit
	case errors.Is(err, jxrgo.ErrClosed):
		category = ErrClosed
	default:
		return err
	}
	return fmt.Errorf("%w: JPEG XR: %w", category, err)
}

// gfxImageError 将底层gfxgo图像编解码与重采样错误映射到文档引擎分类，优先透传Context取消及已有引擎哨兵并保留原始错误链
// 入参: err 底层编解码或重采样错误
// 返回: error 文档层错误
func gfxImageError(err error) error {
	if err == nil {
		return nil
	}
	if errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
		return err
	}
	if errors.Is(err, ErrInvalid) || errors.Is(err, ErrUnsupported) || errors.Is(err, ErrLimit) || errors.Is(err, ErrClosed) || errors.Is(err, ErrNotFound) {
		return err
	}
	var category error
	switch {
	case errors.Is(err, gfxgo.ErrInvalid):
		category = ErrInvalid
	case errors.Is(err, gfxgo.ErrUnsupported):
		category = ErrUnsupported
	case errors.Is(err, gfxgo.ErrLimit):
		category = ErrLimit
	default:
		return err
	}
	return fmt.Errorf("%w: gfxgo: %w", category, err)
}

// readJXRImageInfoWithWarning 按警告回调零拷贝解析JPEG XR字节切片主图文件头元数据
// 入参: ctx 已规范化取消Context, data JPEG XR字节数据, part 部件包根URI, media 内容类型, maxBytes 字节上限, warning 非标准恢复警告回调
// 返回: *ImageInfo 主图视觉头元数据, error 容器、目录、预算或取消错误
func readJXRImageInfoWithWarning(ctx context.Context, data []byte, part, media string, maxBytes uint64, warning func(Diagnostic)) (*ImageInfo, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	limits := jxrgo.Limits{MaxInputBytes: uint64(max(1, len(data))), MaxPixels: uint64(rasterMaxDimension) * uint64(rasterMaxDimension), MaxMemoryBytes: jxrDecodeMemoryLimit(uint64(len(data)), 1<<24, maxBytes)}
	collect, flush := newWarningBuffer(warning)
	decoder, err := jxrgo.NewDecoderBytes(ctx, data, jxrDecodeOptions(1, limits, part, collect))
	if err != nil {
		return nil, jxrImageError(err)
	}
	defer decoder.Close()
	return readJXRImageInfoFromDecoder(ctx, decoder, part, media, flush)
}

// readJXRImageInfoAtWithWarning 按警告回调基于io.ReaderAt解析JPEG XR容器主图文件头元数据
// 入参: ctx 已规范化取消Context, ra 图像按需随机读取器, size 图像逻辑总字节数, part 部件包根URI, media 内容类型, maxBytes 字节上限, warning 非标准恢复警告回调
// 返回: *ImageInfo 主图视觉头元数据, error 容器、目录、预算或取消错误
func readJXRImageInfoAtWithWarning(ctx context.Context, ra io.ReaderAt, size int64, part, media string, maxBytes uint64, warning func(Diagnostic)) (*ImageInfo, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	limits := jxrgo.Limits{MaxInputBytes: uint64(max(1, size)), MaxPixels: uint64(rasterMaxDimension) * uint64(rasterMaxDimension), MaxMemoryBytes: jxrDecodeMemoryLimit(uint64(size), 1<<24, maxBytes)}
	collect, flush := newWarningBuffer(warning)
	decoder, err := jxrgo.NewDecoderAt(ctx, ra, size, jxrDecodeOptions(1, limits, part, collect))
	if err != nil {
		return nil, jxrImageError(err)
	}
	defer decoder.Close()
	return readJXRImageInfoFromDecoder(ctx, decoder, part, media, flush)
}

// readJXRImageInfoFromDecoder 从已初始化的JPEG XR解码器提取主图文件头视觉元数据
// 入参: ctx 已规范化取消Context, decoder 已打开的JXRGo解码器, part 部件包根URI, media 内容类型, flush 警告刷新回调
// 返回: *ImageInfo 主图视觉头元数据, error 容器、目录、预算或取消错误
func readJXRImageInfoFromDecoder(ctx context.Context, decoder *jxrgo.Decoder, part, media string, flush func()) (*ImageInfo, error) {
	if decoder.Info().Format != jxrgo.FormatJXR {
		return nil, fmt.Errorf("%w: JPEG XR requires a file container", ErrInvalid)
	}
	_, info, err := selectJXRPrimaryImage(ctx, decoder)
	if err != nil {
		return nil, err
	}
	if info.Bounds.Min != (image.Point{}) || info.Bounds.Empty() || info.Bounds.Dx() > rasterMaxDimension || info.Bounds.Dy() > rasterMaxDimension {
		return nil, fmt.Errorf("%w: JPEG XR document pixel capacity", ErrLimit)
	}
	colorSpace := jxrImageColorSpace(info.ColorSpace)
	if colorSpace == ImageColorUnknown {
		return nil, fmt.Errorf("%w: JPEG XR document color interpretation", ErrUnsupported)
	}
	dpiX, dpiY := info.Resolution.X, info.Resolution.Y
	if !finite2(dpiX, dpiY) || dpiX <= 0 || dpiY <= 0 {
		dpiX, dpiY = 96, 96
	}
	bitDepth := 0
	if len(info.Components) > 0 {
		bitDepth = int(info.Components[0].Precision)
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	flush()
	return &ImageInfo{
		Part:          part,
		ContentType:   media,
		Width:         info.Bounds.Dx(),
		Height:        info.Bounds.Dy(),
		DPIX:          dpiX,
		DPIY:          dpiY,
		ColorSpace:    colorSpace,
		HasAlpha:      info.Alpha,
		BitDepth:      bitDepth,
		IsFloat:       jxrIsFloating(info),
		Orientation:   jxrEXIFOrientation(info.Orientation),
		HasICCProfile: len(info.ICCProfile) > 0,
		HasCICP:       info.ColorEncoding != nil,
	}, nil
}

// jxrExtraToneMapPeak 返回无CICP线性扩展JPEG XR在显式指定HDRPeakNits时需额外施加的BT.2446峰值亮度
// 入参: info JPEG XR图像元数据, cfg 色彩转换选项
// 返回: float64 需额外色调映射的峰值亮度，零表示无需额外映射
func jxrExtraToneMapPeak(info jxrgo.Info, cfg ImageConvertOptions) float64 {
	if info.Linear && info.ColorEncoding == nil && cfg.HDRPeakNits > 0 {
		return cfg.HDRPeakNits
	}
	return 0
}

// jxrDisplayConverter 按转换选项构造可复用的JXRGo ColorConverter，外挂ICC、命名色表或不支持格式返回false以回退
// 入参: ctx 已规范化取消Context, info JPEG XR图像元数据, cfg 已校验转换选项, limits JXRGo资源限制
// 返回: *jxrgo.ColorConverter 色彩转换器, bool 是否适用JXRGo原生转换管线, error ICC解析或参数错误
func jxrDisplayConverter(ctx context.Context, info jxrgo.Info, cfg ImageConvertOptions, limits jxrgo.Limits) (*jxrgo.ColorConverter, bool, error) {
	if len(cfg.Profile) > 0 {
		return nil, false, nil
	}
	hasEmbeddedICC := len(info.ICCProfile) > 0
	intent := jxrIntentFromRender(cfg.Intent)
	if hasEmbeddedICC {
		parsed, err := parseICCProfile(info.ICCProfile)
		if err != nil {
			return nil, false, err
		}
		if parsed.class == "nmcl" {
			return nil, false, nil
		}
		if cfg.Intent == IntentDefault {
			intent = jxrIntentFromICC(imageICCIntent(parsed))
		}
	} else if info.ColorSpace == jxrgo.ColorMultiChannel {
		return nil, false, nil
	}
	dispOpts := &jxrgo.DisplayOptions{
		Filter:      jxrgo.ResampleBilinear,
		ApplyICC:    hasEmbeddedICC,
		Intent:      intent,
		HDRPeakNits: cfg.HDRPeakNits,
		Limits:      limits,
	}
	conv, err := jxrgo.NewColorConverter(ctx, info, dispOpts)
	if err != nil {
		if errors.Is(err, jxrgo.ErrUnsupported) {
			return nil, false, nil
		}
		return nil, false, jxrImageError(err)
	}
	return conv, true, nil
}

// jxrIntLCM 计算两个正整数的最小公倍数，用于对齐跨带分量采样边界
// 入参: a, b 正整数
// 返回: int 最小公倍数
func jxrIntLCM(a, b int) int {
	if a <= 1 {
		return max(1, b)
	}
	if b <= 1 {
		return a
	}
	x, y := a, b
	for y != 0 {
		x, y = y, x%y
	}
	return a / x * b
}

// jxrStripAxisBorder 根据各分量在拼接轴上的采样步长与相位偏移计算跨带双线性所需最小边界行数或列数
// 入参: info 图像元数据, horizontal 是否沿水平轴拼接（竖直列带）
// 返回: int 起点侧跨带行/列数, int 终点侧跨带行/列数, int 采样步长最小公倍数（0表示无需跨带）, bool 是否含RGBE格式
func jxrStripAxisBorder(info jxrgo.Info, horizontal bool) (int, int, int, bool) {
	needStart, needEnd, stepLCM := 0, 0, 0
	hasRGBE := false
	for _, comp := range info.Components {
		if comp.Format == jxrgo.SampleRGBE {
			hasRGBE = true
		}
		step := int(comp.YStep)
		offset, known := comp.YOffset, comp.YPositionKnown
		if horizontal {
			step = int(comp.XStep)
			offset, known = comp.XOffset, comp.XPositionKnown
		}
		if step <= 1 {
			continue
		}
		if stepLCM == 0 {
			stepLCM = step
		} else {
			stepLCM = jxrIntLCM(stepLCM, step)
		}
		eff := offset
		if !known {
			eff = float64(step-1) * 0.5
		}
		if ns := int(math.Ceil(eff)); ns > needStart {
			needStart = ns
		}
		if ne := int(math.Ceil(float64(step)-eff)) - 1; ne > needEnd {
			needEnd = ne
		}
	}
	return needStart, needEnd, stepLCM, hasRGBE
}

// jxrCopyStripSubRaster 将源条带内的局部子矩形样本复制到可复用的精简边界Raster，消除整带深拷贝与元数据重复分配
// 入参: ctx 取消Context, src 源条带, dst 可复用目标Raster指针, sub 源条带内局部子矩形, rowBits 可复用行位缓冲, limits JXR资源限制
// 返回: error 分配、读取、写入或取消错误
func jxrCopyStripSubRaster(ctx context.Context, src *jxrgo.Raster, dst **jxrgo.Raster, sub image.Rectangle, rowBits *[]uint32, limits jxrgo.Limits) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	w, h := sub.Dx(), sub.Dy()
	srcInfo := src.Info()
	if *dst == nil || (*dst).Bounds().Dx() != w || (*dst).Bounds().Dy() != h {
		subInfo := jxrgo.Info{
			ColorSpace:    srcInfo.ColorSpace,
			Channels:      srcInfo.Channels,
			Alpha:         srcInfo.Alpha,
			Premultiplied: srcInfo.Premultiplied,
			Linear:        srcInfo.Linear,
			PixelFormat:   srcInfo.PixelFormat,
			Bounds:        image.Rect(0, 0, w, h),
			Components:    make([]jxrgo.ComponentInfo, len(srcInfo.Components)),
		}
		for i, c := range srcInfo.Components {
			c.Bounds = image.Rect(0, 0, w/int(c.XStep), h/int(c.YStep))
			subInfo.Components[i] = c
		}
		created, err := jxrgo.NewRaster(subInfo, limits)
		if err != nil {
			return jxrImageError(err)
		}
		*dst = created
	}
	target := *dst
	for i := range srcInfo.Components {
		sc, err := src.Component(i)
		if err != nil {
			return jxrImageError(err)
		}
		dc, err := target.Component(i)
		if err != nil {
			return jxrImageError(err)
		}
		cInfo := sc.Info()
		sx, sy := int(cInfo.XStep), int(cInfo.YStep)
		srcB := sc.Bounds()
		dstB := dc.Bounds()
		fullCompW := srcB.Dx()
		if cap(*rowBits) < fullCompW {
			*rowBits = make([]uint32, fullCompW)
		}
		buf := (*rowBits)[:fullCompW]
		xOff := sub.Min.X / sx
		yOff := sub.Min.Y / sy
		cw, ch := w/sx, h/sy
		for y := range ch {
			if err := sc.ReadRowBits(srcB.Min.Y+yOff+y, buf); err != nil {
				return jxrImageError(err)
			}
			slice := buf[xOff : xOff+cw]
			for x, v := range slice {
				if err := dc.SetSampleBits(dstB.Min.X+x, dstB.Min.Y+y, v); err != nil {
					return jxrImageError(err)
				}
			}
		}
	}
	return nil
}

// decodeJXRImageRowsWithWarning 按警告回调逐条带流式导出JPEG XR八位NRGBA行，仅保留跨带双线性所需的最小边界行切片
// 入参: ctx 已规范化取消Context, data JPEG XR字节数据, maxPixels 像素容量上限, maxBytes 字节上限, cfg 色彩转换选项, part 所属图像部件URI, warning 非标准恢复警告回调, fn 逐行回调
// 返回: bool 是否已由流式条带管线处理完成, error 解码、色彩、预算、回调或取消错误
func decodeJXRImageRowsWithWarning(ctx context.Context, data []byte, maxPixels, maxBytes uint64, cfg ImageConvertOptions, part string, warning func(Diagnostic), fn func(y int, nrgba []byte) error) (bool, error) {
	if len(cfg.Profile) > 0 {
		return false, nil
	}
	if err := checkContext(ctx); err != nil {
		return false, err
	}
	if maxPixels == 0 {
		return false, fmt.Errorf("%w: JPEG XR document pixel capacity", ErrLimit)
	}
	if maxBytes > 0 && uint64(len(data)) > maxBytes {
		return false, fmt.Errorf("%w: JPEG XR input byte budget", ErrLimit)
	}
	memoryLimit := jxrDecodeMemoryLimit(uint64(len(data)), maxPixels, maxBytes)
	workers := jxrDecodeWorkers(ctx, maxPixels, memoryLimit)
	limits := jxrgo.Limits{MaxInputBytes: uint64(max(1, len(data))), MaxPixels: maxPixels, MaxMemoryBytes: memoryLimit}
	collect, flush := newWarningBuffer(warning)
	decoder, err := jxrgo.NewDecoderBytes(ctx, data, jxrDecodeOptions(workers, limits, part, collect))
	if err != nil {
		return false, jxrImageError(err)
	}
	defer decoder.Close()
	if decoder.Info().Format != jxrgo.FormatJXR {
		return false, fmt.Errorf("%w: JPEG XR requires a file container", ErrInvalid)
	}
	imageIndex, info, err := selectJXRPrimaryImage(ctx, decoder)
	if err != nil {
		return false, err
	}
	fullW, fullH := info.Bounds.Dx(), info.Bounds.Dy()
	if info.Bounds.Min != (image.Point{}) || info.Bounds.Empty() || fullW > rasterMaxDimension || fullH > rasterMaxDimension || uint64(fullW)*uint64(fullH) > maxPixels {
		return false, fmt.Errorf("%w: JPEG XR document pixel capacity", ErrLimit)
	}
	conv, usable, err := jxrDisplayConverter(ctx, info, cfg, limits)
	if err != nil || !usable {
		return false, err
	}
	imgDec := decoder
	if imageIndex != 0 {
		sub, subErr := decoder.ImageDecoderWithOptions(ctx, imageIndex, jxrDecodeOptions(workers, limits, part, collect))
		if subErr != nil {
			if errors.Is(subErr, jxrgo.ErrUnsupported) {
				return false, nil
			}
			return false, jxrImageError(subErr)
		}
		defer sub.Close()
		imgDec = sub
	}
	toneMapPeak := jxrExtraToneMapPeak(info, cfg)
	fastNRGBA := cfg.Background == nil && !cfg.Negative && cfg.ColorMode == PrintColorOriginal && toneMapPeak == 0
	var bgLinear [3]float64
	bgAlpha := 0.0
	hasBG := cfg.Background != nil
	if hasBG {
		bgLinear, bgAlpha, _ = imageConvertBackground(cfg.Background)
	}
	directStream := info.Orientation == jxrgo.OrientationNone || info.Orientation == jxrgo.OrientationFlipX
	verticalStrips := info.Orientation >= jxrgo.OrientationRotate90
	needStart, needEnd, stepLCM, hasRGBE := jxrStripAxisBorder(info, verticalStrips)
	needNeighbors := stepLCM > 1
	var frameBuf []byte
	if !directStream {
		need := uint64(fullW) * uint64(fullH) * 4
		if need > memoryLimit || need > uint64(^uint(0)>>1) {
			return false, fmt.Errorf("%w: image row buffer memory budget", ErrLimit)
		}
		frameBuf = make([]byte, int(need))
	}
	var rowBytes []byte
	var rowLinear []float64
	var copyBits []uint32
	emitted := false
	processStripRows := func(prev, curr, next jxrgo.StripRegion, startY, endY int) error {
		sw := curr.Region.Dx()
		if emitted && (curr.Region.Min.X != 0 || sw != fullW) {
			return fmt.Errorf("%w: non-full-width JPEG XR strip after streaming output", ErrUnsupported)
		}
		if cap(rowBytes) < sw*4 {
			rowBytes = make([]byte, sw*4)
		} else {
			rowBytes = rowBytes[:sw*4]
		}
		if !fastNRGBA {
			if cap(rowLinear) < sw*4 {
				rowLinear = make([]float64, sw*4)
			} else {
				rowLinear = rowLinear[:sw*4]
			}
		}
		for ly := startY; ly < endY; ly++ {
			if err := checkContext(ctx); err != nil {
				return err
			}
			if fastNRGBA {
				if err := conv.ConvertStripRegionNRGBA(ctx, prev, curr, next, ly, rowBytes); err != nil {
					return jxrImageError(err)
				}
				if info.Alpha {
					zeroTransparentNRGBARow(rowBytes)
				}
			} else {
				if err := conv.ConvertStripRegionLinear(ctx, prev, curr, next, ly, rowLinear); err != nil {
					return jxrImageError(err)
				}
				if err := finishLinearRowToNRGBA(rowLinear, sw, toneMapPeak, hasBG, bgLinear, bgAlpha, cfg.Negative, cfg.ColorMode, rowBytes); err != nil {
					return err
				}
			}
			gy := curr.Region.Min.Y + ly
			if directStream && curr.Region.Min.X == 0 && sw == fullW {
				emitted = true
				if err := fn(gy, rowBytes); err != nil {
					return err
				}
			} else {
				if frameBuf == nil {
					need := uint64(fullW) * uint64(fullH) * 4
					if need > memoryLimit || need > uint64(^uint(0)>>1) {
						return fmt.Errorf("%w: image row buffer memory budget", ErrLimit)
					}
					frameBuf = make([]byte, int(need))
					directStream = false
				}
				dstOff := (gy*fullW + curr.Region.Min.X) * 4
				copy(frameBuf[dstOff:dstOff+sw*4], rowBytes)
			}
		}
		return nil
	}
	keepSpan := 0
	if needNeighbors {
		keepSpan = max(stepLCM, ((needStart+needEnd+stepLCM-1)/stepLCM)*stepLCM)
	}
	var tail, tailPrev, vPrev, vCurr jxrgo.StripRegion
	var tailBuf, tailPrevBuf, vPrevBuf, vCurrBuf *jxrgo.Raster
	tailStart, tailEnd := 0, 0
	descending := info.Orientation == jxrgo.OrientationFlipY || info.Orientation == jxrgo.OrientationFlipXY
	stripErr := imgDec.DecodeStrips(ctx, func(cbCtx context.Context, region image.Rectangle, source *jxrgo.Raster) error {
		incoming := jxrgo.StripRegion{Region: region, Raster: source}
		if !needNeighbors {
			return processStripRows(jxrgo.StripRegion{}, incoming, jxrgo.StripRegion{}, 0, region.Dy())
		}
		if !verticalStrips && !hasRGBE && region.Min.X == 0 && region.Dx() == fullW {
			sh := region.Dy()
			if !descending {
				if tail.Raster != nil {
					if tailStart < tailEnd {
						if err := processStripRows(tailPrev, tail, incoming, tailStart, tailEnd); err != nil {
							return err
						}
					}
				}
				if region.Max.Y == fullH {
					if err := processStripRows(tail, incoming, jxrgo.StripRegion{}, 0, sh); err != nil {
						return err
					}
					tail, tailPrev, tailStart, tailEnd = jxrgo.StripRegion{}, jxrgo.StripRegion{}, 0, 0
					return nil
				}
				safeEnd := max(0, sh-needEnd)
				if safeEnd > 0 {
					if err := processStripRows(tail, incoming, jxrgo.StripRegion{}, 0, safeEnd); err != nil {
						return err
					}
				}
				if sh >= keepSpan {
					sub := image.Rect(0, sh-keepSpan, fullW, sh)
					if err := jxrCopyStripSubRaster(cbCtx, source, &tailBuf, sub, &copyBits, limits); err != nil {
						return err
					}
					tail = jxrgo.StripRegion{Region: image.Rect(0, region.Max.Y-keepSpan, fullW, region.Max.Y), Raster: tailBuf}
					tailPrev = jxrgo.StripRegion{}
					tailStart, tailEnd = keepSpan-needEnd, keepSpan
					return nil
				}
				if tail.Raster != nil {
					prevSub := image.Rect(0, tail.Region.Dy()-stepLCM, fullW, tail.Region.Dy())
					if err := jxrCopyStripSubRaster(cbCtx, tail.Raster, &tailPrevBuf, prevSub, &copyBits, limits); err != nil {
						return err
					}
					tailPrev = jxrgo.StripRegion{Region: image.Rect(0, tail.Region.Max.Y-stepLCM, fullW, tail.Region.Max.Y), Raster: tailPrevBuf}
				} else {
					tailPrev = jxrgo.StripRegion{}
				}
				if err := jxrCopyStripSubRaster(cbCtx, source, &tailBuf, image.Rect(0, 0, fullW, sh), &copyBits, limits); err != nil {
					return err
				}
				tail = jxrgo.StripRegion{Region: region, Raster: tailBuf}
				tailStart, tailEnd = safeEnd, sh
				return nil
			}
			if tail.Raster != nil {
				if tailStart < tailEnd {
					if err := processStripRows(incoming, tail, tailPrev, tailStart, tailEnd); err != nil {
						return err
					}
				}
			}
			if region.Min.Y == 0 {
				if err := processStripRows(jxrgo.StripRegion{}, incoming, tail, 0, sh); err != nil {
					return err
				}
				tail, tailPrev, tailStart, tailEnd = jxrgo.StripRegion{}, jxrgo.StripRegion{}, 0, 0
				return nil
			}
			safeStart := min(sh, needStart)
			if safeStart < sh {
				if err := processStripRows(jxrgo.StripRegion{}, incoming, tail, safeStart, sh); err != nil {
					return err
				}
			}
			if sh >= keepSpan {
				sub := image.Rect(0, 0, fullW, keepSpan)
				if err := jxrCopyStripSubRaster(cbCtx, source, &tailBuf, sub, &copyBits, limits); err != nil {
					return err
				}
				tail = jxrgo.StripRegion{Region: image.Rect(0, region.Min.Y, fullW, region.Min.Y+keepSpan), Raster: tailBuf}
				tailPrev = jxrgo.StripRegion{}
				tailStart, tailEnd = 0, needStart
				return nil
			}
			if tail.Raster != nil {
				prevSub := image.Rect(0, 0, fullW, stepLCM)
				if err := jxrCopyStripSubRaster(cbCtx, tail.Raster, &tailPrevBuf, prevSub, &copyBits, limits); err != nil {
					return err
				}
				tailPrev = jxrgo.StripRegion{Region: image.Rect(0, tail.Region.Min.Y, fullW, tail.Region.Min.Y+stepLCM), Raster: tailPrevBuf}
			} else {
				tailPrev = jxrgo.StripRegion{}
			}
			if err := jxrCopyStripSubRaster(cbCtx, source, &tailBuf, image.Rect(0, 0, fullW, sh), &copyBits, limits); err != nil {
				return err
			}
			tail = jxrgo.StripRegion{Region: region, Raster: tailBuf}
			tailStart, tailEnd = 0, safeStart
			return nil
		}
		if vCurr.Raster != nil {
			if err := processStripRows(vPrev, vCurr, incoming, 0, vCurr.Region.Dy()); err != nil {
				return err
			}
			if !hasRGBE && verticalStrips && vCurr.Region.Dy() == fullH && vCurr.Region.Dx() >= stepLCM {
				if region.Min.X == vCurr.Region.Max.X {
					sub := image.Rect(vCurr.Region.Dx()-stepLCM, 0, vCurr.Region.Dx(), fullH)
					if err := jxrCopyStripSubRaster(cbCtx, vCurr.Raster, &vPrevBuf, sub, &copyBits, limits); err != nil {
						return err
					}
					vPrev = jxrgo.StripRegion{Region: image.Rect(vCurr.Region.Max.X-stepLCM, 0, vCurr.Region.Max.X, fullH), Raster: vPrevBuf}
				} else if region.Max.X == vCurr.Region.Min.X {
					sub := image.Rect(0, 0, stepLCM, fullH)
					if err := jxrCopyStripSubRaster(cbCtx, vCurr.Raster, &vPrevBuf, sub, &copyBits, limits); err != nil {
						return err
					}
					vPrev = jxrgo.StripRegion{Region: image.Rect(vCurr.Region.Min.X, 0, vCurr.Region.Min.X+stepLCM, fullH), Raster: vPrevBuf}
				} else {
					clonedPrev, cloneErr := vCurr.Raster.Clone(cbCtx, limits)
					if cloneErr != nil {
						return jxrImageError(cloneErr)
					}
					vPrev = jxrgo.StripRegion{Region: vCurr.Region, Raster: clonedPrev}
				}
			} else {
				vPrev = vCurr
			}
		}
		if !hasRGBE {
			if err := jxrCopyStripSubRaster(cbCtx, source, &vCurrBuf, image.Rect(0, 0, region.Dx(), region.Dy()), &copyBits, limits); err != nil {
				return err
			}
			vCurr = jxrgo.StripRegion{Region: region, Raster: vCurrBuf}
			return nil
		}
		cloned, cloneErr := source.Clone(cbCtx, limits)
		if cloneErr != nil {
			return jxrImageError(cloneErr)
		}
		vCurr = jxrgo.StripRegion{Region: region, Raster: cloned}
		return nil
	})
	if stripErr != nil {
		if !emitted && errors.Is(stripErr, jxrgo.ErrUnsupported) {
			return false, nil
		}
		return emitted, jxrImageError(stripErr)
	}
	if tail.Raster != nil && tailStart < tailEnd {
		if descending {
			if err := processStripRows(jxrgo.StripRegion{}, tail, tailPrev, tailStart, tailEnd); err != nil {
				return emitted, err
			}
		} else {
			if err := processStripRows(tailPrev, tail, jxrgo.StripRegion{}, tailStart, tailEnd); err != nil {
				return emitted, err
			}
		}
	}
	if vCurr.Raster != nil {
		if err := processStripRows(vPrev, vCurr, jxrgo.StripRegion{}, 0, vCurr.Region.Dy()); err != nil {
			return emitted, err
		}
	}
	if frameBuf != nil {
		for y := range fullH {
			if err := checkContext(ctx); err != nil {
				return true, err
			}
			if err := fn(y, frameBuf[y*fullW*4:(y+1)*fullW*4]); err != nil {
				return true, err
			}
		}
	}
	if err := checkContext(ctx); err != nil {
		return true, err
	}
	flush()
	return true, nil
}

// collectImageDisplayRequirements 扫描全包固定页面与远程资源字典计算每张图像的最大物理显示倍率
// 入参: ctx 取消Context, r 包读取快照, p 可编辑包, budget 扫描与工作预算
// 返回: map[string]*imageDisplayRequirement 按小写部件名索引的显示要求, error 解析、预算或取消错误
func collectImageDisplayRequirements(ctx context.Context, r *Reader, p *Package, budget *resourceMergeBudget) (map[string]*imageDisplayRequirement, error) {
	reqs := make(map[string]*imageDisplayRequirement)
	getReq := func(part string) *imageDisplayRequirement {
		key := strings.ToLower(part)
		req := reqs[key]
		if req == nil {
			req = &imageDisplayRequirement{}
			reqs[key] = req
		}
		return req
	}
	var walkElements func(elements []Element, transform Matrix, depth int) error
	var walkBrush func(brush *Brush, part string, transform Matrix, depth int) error
	walkBrush = func(brush *Brush, part string, transform Matrix, depth int) error {
		if brush == nil {
			return nil
		}
		if err := budget.charge(1); err != nil {
			return err
		}
		m := transform
		if brush.Transform != nil {
			if !geometryFillMatrixFinite(*brush.Transform) {
				return nil
			}
			m = m.Mul(*brush.Transform)
		}
		switch brush.Kind {
		case BrushImage:
			base := brush.Part
			if base == "" {
				base = part
			}
			target := ""
			if brush.ImageSource != "" {
				resolved, err := resolvePart(base, brush.ImageSource)
				if err == nil {
					target = resolved
				}
			}
			if target == "" {
				return nil
			}
			req := getReq(target)
			if brush.ImageProfileURI != "" {
				req.externalProfile = true
			} else {
				req.directColor = true
			}
			vbW, vbH := brush.Viewbox.Width, brush.Viewbox.Height
			vpW, vpH := brush.Viewport.Width, brush.Viewport.Height
			if vbW > 0 && vbH > 0 && vpW > 0 && vpH > 0 && geometryFillMatrixFinite(m) {
				sx := (vpW / vbW) * fastHypot(m.A, m.B)
				sy := (vpH / vbH) * fastHypot(m.C, m.D)
				if finite2(sx, sy) && sx > 0 && sy > 0 {
					req.maxScaleX = max(req.maxScaleX, sx)
					req.maxScaleY = max(req.maxScaleY, sy)
					req.hasBounds = true
					return nil
				}
			}
			req.uncertain = true
		case BrushVisual:
			if depth >= 32 || brush.Visual == nil {
				return nil
			}
			vbW, vbH := brush.Viewbox.Width, brush.Viewbox.Height
			vpW, vpH := brush.Viewport.Width, brush.Viewport.Height
			if !(vbW > 0 && vbH > 0 && vpW > 0 && vpH > 0 && geometryFillMatrixFinite(m)) {
				return nil
			}
			vm := m.Mul(Matrix{A: vpW / vbW, D: vpH / vbH, E: brush.Viewport.X - brush.Viewbox.X*vpW/vbW, F: brush.Viewport.Y - brush.Viewbox.Y*vpH/vbH})
			if !geometryFillMatrixFinite(vm) {
				return nil
			}
			return walkElements([]Element{brush.Visual}, vm, depth+1)
		}
		return nil
	}
	walkElements = func(elements []Element, transform Matrix, depth int) error {
		if depth >= 64 {
			return nil
		}
		for _, element := range elements {
			if err := budget.charge(1); err != nil {
				return err
			}
			switch value := element.(type) {
			case *Canvas:
				m := transform
				if value.RenderTransform != nil && geometryFillMatrixFinite(*value.RenderTransform) {
					m = m.Mul(*value.RenderTransform)
				}
				if err := walkBrush(value.OpacityMask, value.Part, m, depth+1); err != nil {
					return err
				}
				if err := walkElements(value.Elements, m, depth+1); err != nil {
					return err
				}
			case *Path:
				m := transform
				if value.RenderTransform != nil && geometryFillMatrixFinite(*value.RenderTransform) {
					m = m.Mul(*value.RenderTransform)
				}
				for _, b := range []*Brush{value.Fill, value.Stroke, value.OpacityMask} {
					if err := walkBrush(b, value.Part, m, depth+1); err != nil {
						return err
					}
				}
			case *Glyphs:
				m := transform
				if value.RenderTransform != nil && geometryFillMatrixFinite(*value.RenderTransform) {
					m = m.Mul(*value.RenderTransform)
				}
				for _, b := range []*Brush{value.Fill, value.OpacityMask} {
					if err := walkBrush(b, value.Part, m, depth+1); err != nil {
						return err
					}
				}
			}
		}
		return nil
	}
	for pageIndex := range len(r.pages) {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		page, err := r.Page(ctx, pageIndex)
		if err != nil {
			return nil, err
		}
		if err := walkElements(page.Elements, IdentityMatrix(), 0); err != nil {
			return nil, err
		}
	}
	for _, key := range slices.Sorted(maps.Keys(p.parts)) {
		if err := budget.charge(1); err != nil {
			return nil, err
		}
		part := p.parts[key]
		if !strings.EqualFold(part.media, resourceDictionaryContentType) {
			continue
		}
		node, err := decodeXML(part.data, p.limits)
		if err != nil {
			continue
		}
		var scanDict func(el *xmlElement, depth int) error
		scanDict = func(el *xmlElement, depth int) error {
			if el == nil || depth >= 64 {
				return nil
			}
			if err := budget.charge(1); err != nil {
				return err
			}
			if el.Name.Local == "ImageBrush" {
				if src, ok := el.attribute("ImageSource"); ok {
					imgRef, iccRef, err := parseBrushImageSource(src)
					if err == nil && imgRef != "" {
						if target, err := resolvePart(part.name, imgRef); err == nil {
							req := getReq(target)
							if iccRef != "" {
								req.externalProfile = true
							} else {
								req.directColor = true
							}
							if !req.hasBounds {
								req.uncertain = true
							}
						}
					}
				}
			}
			for _, child := range el.Children {
				if err := scanDict(child, depth+1); err != nil {
					return err
				}
			}
			return nil
		}
		if err := scanDict(node, 0); err != nil {
			return nil, err
		}
	}
	for _, sourceKey := range slices.Sorted(maps.Keys(p.relations)) {
		base := "/"
		if sourceKey != "/" {
			if part, ok := p.parts[sourceKey]; ok && part.name != "" {
				base = part.name
			} else {
				base = sourceKey
			}
		}
		for _, rel := range p.relations[sourceKey] {
			if rel.Type == thumbnailRelationship && rel.TargetMode != TargetModeExternal {
				if target, err := resolvePart(base, rel.Target); err == nil {
					req := getReq(target)
					req.uncertain = true
					req.directColor = true
				}
			}
		}
	}
	return reqs, nil
}

// recompressJPEGLossless 在不重新量化DCT系数的前提下剥离JPEG冗余元数据分段，保留物理分辨率、ICC与Adobe标记
// 入参: data 原JPEG字节, part 所属图像部件URI, warning 非标准恢复警告回调, budget 扫描预算
// 返回: []byte 更小的无损候选，无收益时为nil, error 校验、预算或取消错误
func recompressJPEGLossless(data []byte, part string, warning func(Diagnostic), budget *resourceMergeBudget) ([]byte, error) {
	if err := budget.charge(1 + max(0, len(data)-1)/4096); err != nil {
		return nil, err
	}
	collect, flush := newWarningBuffer(warning)
	meta, err := jpegImageMetadataWithWarning(data, max(1, budget.bytes), part, collect)
	if err != nil {
		return nil, err
	}
	var out bytes.Buffer
	out.Grow(len(data))
	out.Write([]byte{0xff, 0xd8})
	hasJFIF := false
	needSyntheticJFIF := !meta.jpegJFIF && finite2(meta.dpi.X, meta.dpi.Y) && meta.dpi.X > 0 && meta.dpi.Y > 0 && (meta.dpi.X != 96 || meta.dpi.Y != 96)
	if needSyntheticJFIF {
		dx, errX := encodeJPEGDPI(meta.dpi.X)
		dy, errY := encodeJPEGDPI(meta.dpi.Y)
		if errX == nil && errY == nil {
			out.Write([]byte{0xff, 0xe0, 0x00, 0x10, 'J', 'F', 'I', 'F', 0x00, 0x01, 0x01, 0x01, byte(dx >> 8), byte(dx), byte(dy >> 8), byte(dy), 0x00, 0x00})
			hasJFIF = true
		}
	}
	for pos := 2; pos < len(data); {
		if err := budget.charge(1); err != nil {
			return nil, err
		}
		if data[pos] != 0xff {
			return nil, fmt.Errorf("%w: JPEG marker alignment", ErrInvalid)
		}
		for pos < len(data) && data[pos] == 0xff {
			pos++
		}
		if pos >= len(data) {
			return nil, fmt.Errorf("%w: truncated JPEG marker", ErrInvalid)
		}
		marker := data[pos]
		pos++
		if marker == 0xd9 {
			out.Write([]byte{0xff, 0xd9})
			if pos != len(data) {
				return nil, fmt.Errorf("%w: trailing JPEG data", ErrInvalid)
			}
			flush()
			if out.Len() >= len(data) {
				return nil, nil
			}
			return out.Bytes(), nil
		}
		if marker == 0x01 || marker >= 0xd0 && marker <= 0xd7 {
			out.Write([]byte{0xff, marker})
			continue
		}
		if len(data)-pos < 2 {
			return nil, fmt.Errorf("%w: truncated JPEG segment length", ErrInvalid)
		}
		size := int(binary.BigEndian.Uint16(data[pos:]))
		if size < 2 || size > len(data)-pos {
			return nil, fmt.Errorf("%w: invalid JPEG segment length", ErrInvalid)
		}
		segment := data[pos : pos+size]
		pos += size
		if marker == 0xda {
			out.Write([]byte{0xff, marker})
			out.Write(segment)
			scanStart := pos
			for pos < len(data) {
				if data[pos] != 0xff {
					pos++
					continue
				}
				next := pos
				for next < len(data) && data[next] == 0xff {
					next++
				}
				if next >= len(data) {
					return nil, fmt.Errorf("%w: truncated JPEG entropy stream", ErrInvalid)
				}
				m := data[next]
				if m == 0x00 || m >= 0xd0 && m <= 0xd7 {
					pos = next + 1
					continue
				}
				break
			}
			out.Write(data[scanStart:pos])
			continue
		}
		keep := true
		switch {
		case marker == 0xfe:
			keep = false
		case marker == 0xe0:
			keep = !hasJFIF && len(segment) >= 16 && bytes.Equal(segment[2:7], []byte{'J', 'F', 'I', 'F', 0})
			if keep {
				hasJFIF = true
			}
		case marker == 0xe2:
			keep = len(segment) >= 16 && bytes.Equal(segment[2:14], []byte("ICC_PROFILE\x00"))
		case marker == 0xee:
			keep = len(segment) >= 14 && bytes.Equal(segment[2:7], []byte("Adobe"))
		case marker >= 0xe1 && marker <= 0xef:
			keep = false
		}
		if keep {
			out.Write([]byte{0xff, marker})
			out.Write(segment)
		}
	}
	return nil, fmt.Errorf("%w: missing JPEG EOI marker", ErrInvalid)
}

// rasterImageToLosslessGoImage 将解码后的非浮点栅格图像无损还原为标准Go图像供TIFF重编码使用
// 入参: source 已解码栅格图像
// 返回: image.Image 无损Go图像, bool 是否为纯黑白二值图像, error 不支持格式错误
func rasterImageToLosslessGoImage(source *rasterImage) (image.Image, bool, error) {
	if source.floating {
		return nil, false, fmt.Errorf("%w: lossless recompression of HDR, CICP or multi-channel image", ErrUnsupported)
	}
	if source.native != nil {
		if source.native.alpha {
			return nil, false, fmt.Errorf("%w: lossless recompression of floating or alpha native image", ErrUnsupported)
		}
		bounds := source.native.bounds
		w, h := bounds.Dx(), bounds.Dy()
		if source.bitDepth <= 8 {
			dst := image.NewCMYK(image.Rect(0, 0, w, h))
			for i := range w * h {
				dst.Pix[i*4] = uint8(source.native.values[i*4] >> 8)
				dst.Pix[i*4+1] = uint8(source.native.values[i*4+1] >> 8)
				dst.Pix[i*4+2] = uint8(source.native.values[i*4+2] >> 8)
				dst.Pix[i*4+3] = uint8(source.native.values[i*4+3] >> 8)
			}
			return dst, false, nil
		}
		dst := NewImageCMYK16(image.Rect(0, 0, w, h))
		for i, v := range source.native.values {
			binary.BigEndian.PutUint16(dst.Pix[i*2:], v)
		}
		return dst, false, nil
	}
	if source.colorSpace == ImageColorGray && source.hasAlpha {
		return nil, false, fmt.Errorf("%w: grayscale alpha TIFF lossless recompression", ErrUnsupported)
	}
	switch src := source.pixels.(type) {
	case *image.Gray:
		b := src.Bounds()
		w, h := b.Dx(), b.Dy()
		bilevel := true
		for y := range h {
			row := src.Pix[y*src.Stride : y*src.Stride+w]
			for _, v := range row {
				if v != 0 && v != 255 {
					bilevel = false
					break
				}
			}
			if !bilevel {
				break
			}
		}
		return src, bilevel, nil
	case *image.Gray16:
		if source.bitDepth > 8 {
			return src, false, nil
		}
		b := src.Bounds()
		w, h := b.Dx(), b.Dy()
		dst := image.NewGray(image.Rect(0, 0, w, h))
		bilevel := true
		for y := range h {
			srcRow := src.Pix[y*src.Stride : y*src.Stride+w*2]
			dstRow := dst.Pix[y*dst.Stride : y*dst.Stride+w]
			for x := range w {
				v := srcRow[x*2]
				dstRow[x] = v
				if v != 0 && v != 255 {
					bilevel = false
				}
			}
		}
		return dst, bilevel, nil
	case *image.NRGBA:
		if source.colorSpace == ImageColorGray {
			b := src.Bounds()
			w, h := b.Dx(), b.Dy()
			dst := image.NewGray(image.Rect(0, 0, w, h))
			bilevel := true
			for y := range h {
				srcRow := src.Pix[y*src.Stride : y*src.Stride+w*4]
				dstRow := dst.Pix[y*dst.Stride : y*dst.Stride+w]
				for x := range w {
					v := srcRow[x*4]
					dstRow[x] = v
					if v != 0 && v != 255 {
						bilevel = false
					}
				}
			}
			return dst, bilevel, nil
		}
		return src, false, nil
	case *image.NRGBA64:
		bounds := src.Bounds()
		w, h := bounds.Dx(), bounds.Dy()
		if source.colorSpace == ImageColorGray {
			if source.bitDepth <= 8 {
				dst := image.NewGray(image.Rect(0, 0, w, h))
				bilevel := true
				for y := range h {
					srcRow := src.Pix[y*src.Stride : y*src.Stride+w*8]
					dstRow := dst.Pix[y*dst.Stride : y*dst.Stride+w]
					for x := range w {
						v := srcRow[x*8]
						dstRow[x] = v
						if v != 0 && v != 255 {
							bilevel = false
						}
					}
				}
				return dst, bilevel, nil
			}
			dst := image.NewGray16(image.Rect(0, 0, w, h))
			for y := range h {
				srcRow := src.Pix[y*src.Stride : y*src.Stride+w*8]
				dstRow := dst.Pix[y*dst.Stride : y*dst.Stride+w*2]
				for x := range w {
					dstRow[x*2], dstRow[x*2+1] = srcRow[x*8], srcRow[x*8+1]
				}
			}
			return dst, false, nil
		}
		if source.bitDepth <= 8 {
			dst := image.NewNRGBA(image.Rect(0, 0, w, h))
			for y := range h {
				srcRow := src.Pix[y*src.Stride : y*src.Stride+w*8]
				dstRow := dst.Pix[y*dst.Stride : y*dst.Stride+w*4]
				for x := range w {
					si, di := x*8, x*4
					dstRow[di], dstRow[di+1], dstRow[di+2], dstRow[di+3] = srcRow[si], srcRow[si+2], srcRow[si+4], srcRow[si+6]
				}
			}
			return dst, false, nil
		}
		return src, false, nil
	default:
		bounds := source.pixels.Bounds()
		w, h := bounds.Dx(), bounds.Dy()
		if source.bitDepth <= 8 {
			dst := image.NewNRGBA(image.Rect(0, 0, w, h))
			for y := range h {
				dstRow := dst.Pix[y*dst.Stride : y*dst.Stride+w*4]
				for x := range w {
					c := imagePixel(source.pixels, bounds.Min.X+x, bounds.Min.Y+y)
					di := x * 4
					dstRow[di], dstRow[di+1], dstRow[di+2], dstRow[di+3] = byte(c.R>>8), byte(c.G>>8), byte(c.B>>8), byte(c.A>>8)
				}
			}
			return dst, false, nil
		}
		dst := image.NewNRGBA64(image.Rect(0, 0, w, h))
		for y := range h {
			dstRow := dst.Pix[y*dst.Stride : y*dst.Stride+w*8]
			for x := range w {
				c := imagePixel(source.pixels, bounds.Min.X+x, bounds.Min.Y+y)
				di := x * 8
				dstRow[di], dstRow[di+1], dstRow[di+2], dstRow[di+3], dstRow[di+4], dstRow[di+5], dstRow[di+6], dstRow[di+7] = byte(c.R>>8), byte(c.R), byte(c.G>>8), byte(c.G), byte(c.B>>8), byte(c.B), byte(c.A>>8), byte(c.A)
			}
		}
		return dst, false, nil
	}
}

// recompressTIFFLossless 在保留位深、色彩空间、DPI与内嵌ICC的前提下尝试最优无损TIFF压缩编码
// 入参: ctx 取消Context, data 原TIFF字节, maxPixels 图像像素上限, part 所属图像部件URI, warning 非标准恢复警告回调, budget 扫描预算
// 返回: []byte 更小的无损候选，无收益时为nil, error 解码、编码、预算或取消错误
func recompressTIFFLossless(ctx context.Context, data []byte, maxPixels uint64, part string, warning func(Diagnostic), budget *resourceMergeBudget) ([]byte, error) {
	if err := budget.charge(1 + max(0, len(data)-1)/4096); err != nil {
		return nil, err
	}
	collect, flush := newWarningBuffer(warning)
	decoded, err := decodeRasterImageWithWarning(ctx, data, "image/tiff", maxPixels, uint64(max(1, budget.bytes)), part, collect)
	if err != nil {
		return nil, err
	}
	goImg, bilevel, err := rasterImageToLosslessGoImage(decoded)
	if err != nil {
		return nil, err
	}
	icc, err := imageEmbeddedProfileBytes(decoded, uint64(max(1, budget.bytes)))
	if err != nil {
		return nil, err
	}
	if len(icc) != 0 {
		parsed, err := validateCreatedICCProfile(icc, ctx)
		if err != nil || parsed.class == "link" || parsed.class == "abst" {
			return nil, fmt.Errorf("%w: embedded TIFF ICC profile cannot be preserved", ErrUnsupported)
		}
	}
	methods := []TIFFCompression{TIFFCompressionDeflate, TIFFCompressionLZW}
	if bilevel {
		methods = append(methods, TIFFCompressionCCITTGroup4)
	}
	var best []byte
	bestLen := len(data)
	for _, method := range methods {
		if err := budget.charge(1); err != nil {
			return nil, err
		}
		cand, err := encodeGoImageTIFF(ctx, goImg, method, decoded.dpi.X, decoded.dpi.Y, icc, int64(bestLen-1), maxPixels)
		if err != nil {
			if errors.Is(err, ErrLimit) || errors.Is(err, ErrUnsupported) {
				continue
			}
			return nil, err
		}
		if len(cand) < bestLen {
			best, bestLen = cand, len(cand)
		}
	}
	flush()
	return best, nil
}

// recompressJXRLossless 使用jxrgo无损重编码JPEG XR原生栅格并保留分辨率、ICC与颜色提示元数据
// 入参: ctx 取消Context, data 原JXR字节, maxPixels 图像像素上限, part 所属图像部件URI, warning 非标准恢复警告回调, budget 扫描预算
// 返回: []byte 更小的无损候选，无收益时为nil, error 解码、编码、预算或取消错误
func recompressJXRLossless(ctx context.Context, data []byte, maxPixels uint64, part string, warning func(Diagnostic), budget *resourceMergeBudget) ([]byte, error) {
	if err := budget.charge(1 + max(0, len(data)-1)/4096); err != nil {
		return nil, err
	}
	collect, flush := newWarningBuffer(warning)
	decoded, err := decodeJXRRasterWithWarning(ctx, data, maxPixels, uint64(max(1, budget.bytes)), part, collect)
	if err != nil {
		return nil, err
	}
	info := decoded.jxr.info
	if info.ImageType != 0 {
		return nil, fmt.Errorf("%w: multi-frame or preview JPEG XR image", ErrUnsupported)
	}
	opts := &jxrgo.EncodeOptions{
		MaxOutputBytes: uint64(len(data)),
		Limits:         jxrgo.Limits{MaxPixels: maxPixels},
	}
	if decoded.dpi.X > 0 && decoded.dpi.Y > 0 {
		opts.Resolution = &jxrgo.Resolution{X: decoded.dpi.X, Y: decoded.dpi.Y}
	}
	if info.ColorHint != jxrgo.ColorHintNone {
		hint := info.ColorHint
		opts.ColorHint = &hint
	}
	var out bytes.Buffer
	counted := packageOutput{writer: &out, context: ctx, limit: int64(len(data) - 1)}
	if err := jxrgo.EncodeRaster(ctx, &counted, decoded.jxr.raster, opts); err != nil {
		if errors.Is(err, ErrLimit) || errors.Is(err, jxrgo.ErrLimit) {
			flush()
			return nil, nil
		}
		return nil, jxrImageError(err)
	}
	flush()
	if out.Len() >= len(data) {
		return nil, nil
	}
	return out.Bytes(), nil
}

// encodeCompactPNG 使用池化gfxgo最高压缩级别编码标准PNG并写入合法pHYs物理分辨率
// 入参: ctx 取消Context, img 源Go图像, dpix 水平DPI, dpiy 垂直DPI, maxBytes 字节上限
// 返回: []byte 紧凑PNG字节, error 编码、预算或取消错误
func encodeCompactPNG(ctx context.Context, img image.Image, dpix, dpiy float64, maxBytes int64) ([]byte, error) {
	return encodeGoImagePNGLevel(ctx, img, 9, dpix, dpiy, nil, maxBytes)
}

// areaDownsampleNRGBA 在预乘Alpha空间降采样NRGBA图像，不透明图直走gfxgo高精度盒滤波，含透明图走两遍可分离盒滤波
// 入参: ctx 取消Context, src 源八位非预乘图像, dstW 目标宽度, dstH 目标高度, opaque 是否全不透明, budget 工作预算
// 返回: *image.NRGBA 降采样后独立图像, error 预算或取消错误
func areaDownsampleNRGBA(ctx context.Context, src *image.NRGBA, dstW, dstH int, opaque bool, budget *resourceMergeBudget) (*image.NRGBA, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if src == nil || dstW <= 0 || dstH <= 0 {
		return nil, fmt.Errorf("%w: invalid NRGBA downsample arguments", ErrInvalid)
	}
	sb := src.Bounds()
	srcW, srcH := sb.Dx(), sb.Dy()
	if srcW <= 0 || srcH <= 0 || src.Stride < srcW*4 || len(src.Pix) < (srcH-1)*src.Stride+srcW*4 {
		return nil, fmt.Errorf("%w: invalid NRGBA image buffer", ErrInvalid)
	}
	if opaque {
		if err := budget.charge(1 + (dstH-1)/16); err != nil {
			return nil, err
		}
		resized, err := gfxgo.ResizeImageContext(ctx, src, dstW, dstH, gfxgo.FilterAuto)
		if err != nil {
			return nil, gfxImageError(err)
		}
		return &image.NRGBA{Pix: resized.Pix, Stride: resized.Stride, Rect: resized.Rect}, nil
	}
	dst := image.NewNRGBA(image.Rect(0, 0, dstW, dstH))
	scaleX := float64(srcW) / float64(dstW)
	scaleY := float64(srcH) / float64(dstH)
	spans := make([]areaDownsampleSpan, dstW)
	for dx := range dstW {
		sx0 := float64(dx) * scaleX
		sx1 := float64(dx+1) * scaleX
		ix0 := max(0, int(math.Floor(sx0)))
		ix1 := min(srcW-1, int(math.Ceil(sx1))-1)
		wFirst := min(sx1, float64(ix0+1)) - max(sx0, float64(ix0))
		wLast := 0.0
		if ix1 > ix0 {
			wLast = min(sx1, float64(ix1+1)) - max(sx0, float64(ix1))
		}
		spans[dx] = areaDownsampleSpan{ix0: ix0, ix1: ix1, wFirst: wFirst, wLast: wLast, totalW: sx1 - sx0}
	}
	horiz := make([]float64, dstW*4)
	acc := make([]float64, dstW*4)
	cachedSY := -1
	for dy := range dstH {
		if dy&15 == 0 {
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
			if err := budget.charge(1); err != nil {
				return nil, err
			}
		}
		sy0 := float64(dy) * scaleY
		sy1 := float64(dy+1) * scaleY
		iy0 := max(0, int(math.Floor(sy0)))
		iy1 := min(srcH-1, int(math.Ceil(sy1))-1)
		clear(acc)
		totalWY := 0.0
		for sy := iy0; sy <= iy1; sy++ {
			wy := min(sy1, float64(sy+1)) - max(sy0, float64(sy))
			if wy <= 0 {
				continue
			}
			totalWY += wy
			if sy != cachedSY {
				srcRow := src.Pix[sy*src.Stride : sy*src.Stride+srcW*4]
				for dx, sp := range spans {
					var hR, hG, hB, hA float64
					for sx := sp.ix0; sx <= sp.ix1; sx++ {
						wx := 1.0
						if sx == sp.ix0 {
							wx = sp.wFirst
						} else if sx == sp.ix1 {
							wx = sp.wLast
						}
						off := sx * 4
						a := float64(srcRow[off+3]) * (1.0 / 255.0)
						wa := wx * a
						hR += float64(srcRow[off]) * wa
						hG += float64(srcRow[off+1]) * wa
						hB += float64(srcRow[off+2]) * wa
						hA += wa
					}
					hi := dx * 4
					horiz[hi], horiz[hi+1], horiz[hi+2], horiz[hi+3] = hR, hG, hB, hA
				}
				cachedSY = sy
			}
			for i := 0; i < dstW*4; i += 4 {
				acc[i] += horiz[i] * wy
				acc[i+1] += horiz[i+1] * wy
				acc[i+2] += horiz[i+2] * wy
				acc[i+3] += horiz[i+3] * wy
			}
		}
		if totalWY <= 0 {
			continue
		}
		dstRow := dst.Pix[dy*dst.Stride : dy*dst.Stride+dstW*4]
		for dx, sp := range spans {
			ai := dx * 4
			sumA := acc[ai+3]
			totalW := sp.totalW * totalWY
			if totalW <= 0 || sumA <= 0 {
				continue
			}
			invA := 1.0 / sumA
			dstRow[ai] = uint8(min(255, max(0, int(math.Round(acc[ai]*invA)))))
			dstRow[ai+1] = uint8(min(255, max(0, int(math.Round(acc[ai+1]*invA)))))
			dstRow[ai+2] = uint8(min(255, max(0, int(math.Round(acc[ai+2]*invA)))))
			dstRow[ai+3] = uint8(min(255, max(0, int(math.Round((sumA/totalW)*255.0)))))
		}
	}
	return dst, nil
}

// rasterRawRGBToNRGBA 在跳过内嵌ICC变换时将RGB或灰度栅格图像直接转换为八位非预乘NRGBA以兼容外挂ColorConvertedBitmap配置
// 入参: ctx 取消Context, source 已解码栅格图像
// 返回: *image.NRGBA 八位非预乘图像, error 转换或取消错误
func rasterRawRGBToNRGBA(ctx context.Context, source *rasterImage) (*image.NRGBA, error) {
	bounds := source.bounds()
	w, h := bounds.Dx(), bounds.Dy()
	dst := image.NewNRGBA(image.Rect(0, 0, w, h))
	if source.jxr != nil && source.jxr.raster != nil {
		if len(source.jxr.info.Components) > 0 && source.jxr.info.Components[0].Format == jxrgo.SampleRGBE {
			return nil, fmt.Errorf("%w: external ColorConvertedBitmap profile with RGBE source", ErrUnsupported)
		}
		for y := range h {
			if y&31 == 0 {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
			}
			row := dst.Pix[y*dst.Stride : y*dst.Stride+w*4]
			if err := source.jxr.raster.ReadRowNRGBA(bounds.Min.Y+y, row); err != nil {
				return nil, jxrImageError(err)
			}
		}
		return dst, nil
	}
	if source.pixels == nil {
		return nil, fmt.Errorf("%w: unsupported external-profile pixel source", ErrUnsupported)
	}
	switch img := source.pixels.(type) {
	case *image.NRGBA:
		for y := range h {
			if y&31 == 0 {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
			}
			srcOff := (bounds.Min.Y+y-img.Rect.Min.Y)*img.Stride + (bounds.Min.X-img.Rect.Min.X)*4
			copy(dst.Pix[y*dst.Stride:y*dst.Stride+w*4], img.Pix[srcOff:srcOff+w*4])
		}
		return dst, nil
	case *image.RGBA:
		for y := range h {
			if y&31 == 0 {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
			}
			srcOff := (bounds.Min.Y+y-img.Rect.Min.Y)*img.Stride + (bounds.Min.X-img.Rect.Min.X)*4
			srcRow := img.Pix[srcOff : srcOff+w*4]
			dstRow := dst.Pix[y*dst.Stride : y*dst.Stride+w*4]
			for x := range w {
				off := x * 4
				a := srcRow[off+3]
				if a == 255 {
					dstRow[off], dstRow[off+1], dstRow[off+2], dstRow[off+3] = srcRow[off], srcRow[off+1], srcRow[off+2], 255
				} else if a == 0 {
					dstRow[off], dstRow[off+1], dstRow[off+2], dstRow[off+3] = 0, 0, 0, 0
				} else {
					a16 := uint32(a) * 257
					dstRow[off] = uint8(uint16(uint32(srcRow[off])*257*65535/a16) >> 8)
					dstRow[off+1] = uint8(uint16(uint32(srcRow[off+1])*257*65535/a16) >> 8)
					dstRow[off+2] = uint8(uint16(uint32(srcRow[off+2])*257*65535/a16) >> 8)
					dstRow[off+3] = a
				}
			}
		}
		return dst, nil
	case *image.Gray:
		for y := range h {
			if y&31 == 0 {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
			}
			srcOff := (bounds.Min.Y+y-img.Rect.Min.Y)*img.Stride + (bounds.Min.X - img.Rect.Min.X)
			srcRow := img.Pix[srcOff : srcOff+w]
			dstRow := dst.Pix[y*dst.Stride : y*dst.Stride+w*4]
			for x, v := range srcRow {
				off := x * 4
				dstRow[off], dstRow[off+1], dstRow[off+2], dstRow[off+3] = v, v, v, 255
			}
		}
		return dst, nil
	}
	for y := range h {
		if y&31 == 0 {
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
		}
		row := dst.Pix[y*dst.Stride : y*dst.Stride+w*4]
		for x := range w {
			c := color.NRGBAModel.Convert(source.pixels.At(bounds.Min.X+x, bounds.Min.Y+y)).(color.NRGBA)
			off := x * 4
			row[off], row[off+1], row[off+2], row[off+3] = c.R, c.G, c.B, c.A
		}
	}
	return dst, nil
}

// recompressImageLossy 按目标品质与最大物理显示DPI执行图像降采样及JPEG或紧凑PNG有损重压缩，仅在体积更小时返回候选
// 入参: ctx 取消Context, media 原媒体类型, data 原图像字节, maxPixels 图像像素上限, part 所属图像部件URI, warning 非标准恢复警告回调, req 全包最大显示倍率与外挂配置状态, quality 有损品质(1至100), maxDPI 最大物理显示DPI(0表示不降采样), budget 扫描预算
// 返回: []byte 更小的候选字节，无收益为nil, string 候选媒体类型, error 解码、编码、预算或取消错误
func recompressImageLossy(ctx context.Context, media string, data []byte, maxPixels uint64, part string, warning func(Diagnostic), req *imageDisplayRequirement, quality int, maxDPI float64, budget *resourceMergeBudget) ([]byte, string, error) {
	if err := budget.charge(1 + max(0, len(data)-1)/4096); err != nil {
		return nil, "", err
	}
	collect, flush := newWarningBuffer(warning)
	decoded, err := decodeRasterImageWithWarning(ctx, data, media, maxPixels, uint64(max(1, budget.bytes)), part, collect)
	if err != nil {
		return nil, "", err
	}
	res := &ImageResource{source: decoded, maxBytes: uint64(max(int64(64<<20), budget.bytes))}
	srcSpace := res.ColorSpace()
	if req != nil && req.externalProfile && req.directColor && len(decoded.profile) != 0 {
		return nil, "", fmt.Errorf("%w: mixed external ColorConvertedBitmap and embedded ICC usage", ErrUnsupported)
	}
	if req != nil && req.externalProfile && srcSpace != ImageColorRGB && srcSpace != ImageColorGray {
		return nil, "", fmt.Errorf("%w: external ColorConvertedBitmap profile with non-RGB/Gray source", ErrUnsupported)
	}
	var nrgba *image.NRGBA
	if req != nil && req.externalProfile {
		nrgba, err = rasterRawRGBToNRGBA(ctx, decoded)
	} else {
		nrgba, err = res.ToNRGBA(ctx, nil)
	}
	if err != nil {
		return nil, "", err
	}
	bounds := nrgba.Bounds()
	srcW, srcH := bounds.Dx(), bounds.Dy()
	oldDPIX, oldDPIY := decoded.dpi.X, decoded.dpi.Y
	if !finite2(oldDPIX, oldDPIY) || oldDPIX <= 0 || oldDPIY <= 0 {
		oldDPIX, oldDPIY = 96, 96
	}
	hasAlpha := !goImageIsOpaque(nrgba)
	dstW, dstH := srcW, srcH
	newDPIX, newDPIY := oldDPIX, oldDPIY
	if maxDPI > 0 && req != nil && req.hasBounds && !req.uncertain && req.maxScaleX > 0 && req.maxScaleY > 0 {
		dispInX := (float64(srcW) / oldDPIX) * req.maxScaleX
		dispInY := (float64(srcH) / oldDPIY) * req.maxScaleY
		needW := math.Ceil(dispInX * maxDPI)
		needH := math.Ceil(dispInY * maxDPI)
		ratio := max(needW/float64(srcW), needH/float64(srcH))
		if finite1(ratio) && ratio > 0 && ratio < 1 {
			candW := max(1, int(math.Ceil(float64(srcW)*ratio)))
			candH := max(1, int(math.Ceil(float64(srcH)*ratio)))
			candDPIX := oldDPIX * float64(candW) / float64(srcW)
			candDPIY := oldDPIY * float64(candH) / float64(srcH)
			if !hasAlpha && candDPIX <= 65535 && candDPIY <= 65535 {
				intX := max(1.0, math.Round(candDPIX))
				intY := max(1.0, math.Round(candDPIY))
				candW = min(srcW, max(1, int(math.Round(intX*float64(srcW)/oldDPIX))))
				candH = min(srcH, max(1, int(math.Round(intY*float64(srcH)/oldDPIY))))
				candDPIX, candDPIY = intX, intY
			}
			if candW < srcW || candH < srcH {
				dstW, dstH = candW, candH
				newDPIX, newDPIY = candDPIX, candDPIY
			}
		}
	}
	workImg := nrgba
	if dstW < srcW || dstH < srcH {
		workImg, err = areaDownsampleNRGBA(ctx, nrgba, dstW, dstH, !hasAlpha, budget)
		if err != nil {
			return nil, "", err
		}
	}
	var encImg image.Image = workImg
	if req != nil && req.externalProfile && srcSpace == ImageColorGray {
		if hasAlpha {
			return nil, "", fmt.Errorf("%w: external ColorConvertedBitmap profile with alpha grayscale source", ErrUnsupported)
		}
		gray := image.NewGray(image.Rect(0, 0, dstW, dstH))
		for y := range dstH {
			srcRow := workImg.Pix[y*workImg.Stride:]
			dstRow := gray.Pix[y*gray.Stride:]
			for x := range dstW {
				dstRow[x] = srcRow[x*4]
			}
		}
		encImg = gray
	}
	var encoded []byte
	targetMedia := "image/png"
	keepGray := req != nil && req.externalProfile && srcSpace == ImageColorGray
	if !hasAlpha && !keepGray && newDPIX <= 65535 && newDPIY <= 65535 {
		targetMedia = "image/jpeg"
		encoded, err = encodeGoImageJPEG(ctx, encImg, quality, newDPIX, newDPIY, nil, int64(len(data)-1))
		if err != nil && !errors.Is(err, ErrLimit) {
			return nil, "", err
		}
		if errors.Is(err, ErrLimit) {
			encoded = nil
		}
		if strings.EqualFold(media, "image/jpeg") && dstW == srcW && dstH == srcH {
			var stripWarn func(Diagnostic)
			if warning != nil {
				stripWarn = func(Diagnostic) {}
			}
			stripped, stripErr := recompressJPEGLossless(data, part, stripWarn, budget)
			if stripErr != nil {
				if cerr := budget.context.Err(); cerr != nil {
					return nil, "", cerr
				}
				if errors.Is(stripErr, ErrLimit) {
					return nil, "", stripErr
				}
			} else if len(stripped) != 0 && (len(encoded) == 0 || len(stripped) < len(encoded)) {
				encoded = stripped
			}
		}
	} else {
		encoded, err = encodeCompactPNG(ctx, encImg, newDPIX, newDPIY, int64(len(data)-1))
		if err != nil && !errors.Is(err, ErrLimit) {
			return nil, "", err
		}
		if errors.Is(err, ErrLimit) {
			encoded = nil
		}
	}
	flush()
	if len(encoded) == 0 || len(encoded) >= len(data) {
		return nil, "", nil
	}
	return encoded, targetMedia, nil
}

// getLinearReader 线程安全地按参数键复用或惰性创建JXRGo线性读取器
// 入参: ctx 取消Context, key 线性读取配置键
// 返回: *jxrgo.LinearReader 只读并发安全的线性读取器, error 构建或取消错误
func (source *jxrImage) getLinearReader(ctx context.Context, key jxrLinearKey) (*jxrgo.LinearReader, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if source.raster == nil {
		return nil, fmt.Errorf("%w: JPEG XR linear reader requires native raster", ErrUnsupported)
	}
	source.readerMu.Lock()
	defer source.readerMu.Unlock()
	if reader := source.linearReaders[key]; reader != nil {
		return reader, nil
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	opts := jxrgo.LinearOptions{
		Filter:        jxrgo.ResampleBilinear,
		ApplyCICP:     key.applyCICP,
		ApplyICC:      key.applyICC,
		Intent:        key.intent,
		HDRPeakNits:   key.hdrPeakNits,
		Unpremultiply: true,
		Limits:        source.limits,
	}
	reader, err := source.raster.NewLinearReader(ctx, &opts)
	if err != nil {
		return nil, jxrImageError(err)
	}
	if source.linearReaders == nil {
		source.linearReaders = make(map[jxrLinearKey]*jxrgo.LinearReader)
	}
	source.linearReaders[key] = reader
	return reader, nil
}

// getRGBReader 线程安全地复用或惰性创建JXRGo设备域非线性RGB读取器
// 入参: ctx 取消Context
// 返回: *jxrgo.RGBReader 只读并发安全的设备RGB读取器, error 构建或取消错误
func (source *jxrImage) getRGBReader(ctx context.Context) (*jxrgo.RGBReader, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if source.raster == nil {
		return nil, fmt.Errorf("%w: JPEG XR RGB reader requires native raster", ErrUnsupported)
	}
	source.readerMu.Lock()
	defer source.readerMu.Unlock()
	if source.rgbReader != nil {
		return source.rgbReader, nil
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	opts := jxrgo.RGBOptions{
		Filter:          jxrgo.ResampleBilinear,
		ApplyCICPMatrix: source.info.ColorEncoding != nil,
		Unpremultiply:   true,
		Limits:          source.limits,
	}
	reader, err := source.raster.NewRGBReader(ctx, &opts)
	if err != nil {
		return nil, jxrImageError(err)
	}
	source.rgbReader = reader
	return reader, nil
}

// sampleRow4 复用对象池行缓冲经指定行读取函数提取单像素三通道与透明度
// 入参: ctx 取消Context, read 行读取回调, x, y 像素坐标, components 至少三通道输出缓冲
// 返回: float64 有限且归一化的透明度, error 读取、取消或非有限数值错误
func (source *jxrImage) sampleRow4(ctx context.Context, read func(context.Context, int, []float64) error, x, y int, components []float64) (float64, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return 0, err
	}
	need := source.bounds.Dx() * 4
	var holder *[]float64
	if pooled, ok := source.rowPool.Get().(*[]float64); ok && pooled != nil && cap(*pooled) >= need {
		holder = pooled
		*holder = (*holder)[:need]
	} else {
		buf := make([]float64, need)
		holder = &buf
	}
	row := *holder
	err := read(ctx, y, row)
	if err != nil {
		source.rowPool.Put(holder)
		return 0, jxrImageError(err)
	}
	at := (x - source.bounds.Min.X) * 4
	r, g, b, alpha := row[at], row[at+1], row[at+2], row[at+3]
	source.rowPool.Put(holder)
	if !finite1(alpha) {
		return 0, fmt.Errorf("%w: JPEG XR non-finite alpha", ErrUnsupported)
	}
	if !finite3(r, g, b) {
		return 0, fmt.Errorf("%w: JPEG XR non-finite color", ErrUnsupported)
	}
	components[0], components[1], components[2] = r, g, b
	return colorClamp(alpha), nil
}

// sampleLinear 经缓存线性读取器按单行采样YCC或CICP线性scRGB颜色及透明度
// 入参: ctx 取消Context, x, y 像素位置, components 至少三通道颜色缓冲区, key 线性读取配置键
// 返回: float64 有限且归一化的透明度, error 取样、取消或数值错误
func (source *jxrImage) sampleLinear(ctx context.Context, x, y int, components []float64, key jxrLinearKey) (float64, error) {
	reader, err := source.getLinearReader(ctx, key)
	if err != nil {
		return 0, err
	}
	return source.sampleRow4(ctx, reader.ReadRow, x, y, components)
}

// sampleRGB 经缓存设备RGB读取器按单行采样YCC解码后的非线性设备RGB颜色及透明度
// 入参: ctx 取消Context, x, y 像素位置, components 至少三通道颜色缓冲区
// 返回: float64 有限且归一化的透明度, error 取样、取消或数值错误
func (source *jxrImage) sampleRGB(ctx context.Context, x, y int, components []float64) (float64, error) {
	reader, err := source.getRGBReader(ctx)
	if err != nil {
		return 0, err
	}
	return source.sampleRow4(ctx, reader.ReadRow, x, y, components)
}

// readRow4 经四分量行读取器批量读取整行颜色与透明度并原地校验有限性及钳位透明度
// 入参: ctx 取消Context, read 行读取回调, y 图像行坐标, buf 可复用行缓冲
// 返回: error 行读取、取消或非有限数值错误
func (source *jxrImage) readRow4(ctx context.Context, read func(context.Context, int, []float64) error, y int, buf *jxrRowBuffer) error {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return err
	}
	width := source.bounds.Dx()
	need := width * 4
	if cap(buf.rgba) < need {
		buf.rgba = make([]float64, need)
	} else {
		buf.rgba = buf.rgba[:need]
	}
	if err := read(ctx, y, buf.rgba); err != nil {
		return jxrImageError(err)
	}
	for x := range width {
		at := x * 4
		r, g, b, alpha := buf.rgba[at], buf.rgba[at+1], buf.rgba[at+2], buf.rgba[at+3]
		if !finite1(alpha) {
			return fmt.Errorf("%w: JPEG XR non-finite alpha", ErrUnsupported)
		}
		if !finite3(r, g, b) {
			return fmt.Errorf("%w: JPEG XR non-finite color", ErrUnsupported)
		}
		buf.rgba[at+3] = colorClamp(alpha)
	}
	return nil
}

// sample 忠实读取源空间原生分量并展开预乘，子采样YCC按源相位上采样，不套用ICC或显示颜色转换
// 入参: ctx 取消Context, x, y 像素位置, components 颜色分量缓冲区
// 返回: float64 有限且归一化的透明度, error 取样、取消或数值错误
func (source *jxrImage) sample(ctx context.Context, x, y int, components []float64) (float64, error) {
	if err := checkContext(ctx); err != nil {
		return 0, err
	}
	if source.direct != nil {
		switch img := source.direct.(type) {
		case *image.Gray:
			if x < img.Rect.Min.X || x >= img.Rect.Max.X || y < img.Rect.Min.Y || y >= img.Rect.Max.Y {
				return 0, fmt.Errorf("%w: JPEG XR sample coordinates", ErrInvalid)
			}
			components[0] = imageByteToUnit[img.Pix[(y-img.Rect.Min.Y)*img.Stride+(x-img.Rect.Min.X)]]
			return 1, nil
		case *image.RGBA:
			if x < img.Rect.Min.X || x >= img.Rect.Max.X || y < img.Rect.Min.Y || y >= img.Rect.Max.Y {
				return 0, fmt.Errorf("%w: JPEG XR sample coordinates", ErrInvalid)
			}
			off := (y-img.Rect.Min.Y)*img.Stride + (x-img.Rect.Min.X)*4
			components[0] = imageByteToUnit[img.Pix[off]]
			components[1] = imageByteToUnit[img.Pix[off+1]]
			components[2] = imageByteToUnit[img.Pix[off+2]]
			return 1, nil
		case *image.NRGBA:
			if x < img.Rect.Min.X || x >= img.Rect.Max.X || y < img.Rect.Min.Y || y >= img.Rect.Max.Y {
				return 0, fmt.Errorf("%w: JPEG XR sample coordinates", ErrInvalid)
			}
			off := (y-img.Rect.Min.Y)*img.Stride + (x-img.Rect.Min.X)*4
			if source.channels == 1 {
				components[0] = imageByteToUnit[img.Pix[off]]
			} else {
				components[0] = imageByteToUnit[img.Pix[off]]
				components[1] = imageByteToUnit[img.Pix[off+1]]
				components[2] = imageByteToUnit[img.Pix[off+2]]
			}
			return imageByteToUnit[img.Pix[off+3]], nil
		}
	}
	alpha := 1.0
	if source.alpha {
		var value float64
		var err error
		if source.ycc {
			value, err = jxrSampleComponent(source.components[source.channels], x, y, source.bounds)
		} else {
			value, err = source.components[source.channels].Sample(x, y)
			if err != nil {
				err = jxrImageError(err)
			}
		}
		if err != nil {
			return 0, err
		}
		if !finite1(value) {
			return 0, fmt.Errorf("%w: JPEG XR non-finite alpha", ErrUnsupported)
		}
		alpha = colorClamp(value)
	}
	premultiplied := source.premultiplied
	if !premultiplied && source.linear && !source.ycc {
		for channel := range source.channels {
			value, err := source.components[channel].Sample(x, y)
			if err != nil {
				return 0, jxrImageError(err)
			}
			if !finite1(value) {
				return 0, fmt.Errorf("%w: JPEG XR non-finite color", ErrUnsupported)
			}
			components[channel] = value
		}
		return alpha, nil
	}
	for channel := range source.channels {
		comp := source.components[channel]
		var value float64
		var err error
		if source.ycc {
			value, err = jxrSampleComponent(comp, x, y, source.bounds)
		} else {
			value, err = comp.Sample(x, y)
			if err != nil {
				err = jxrImageError(err)
			}
		}
		if err != nil {
			return 0, err
		}
		preserveExtended := source.linear || comp.Info().Format != jxrgo.SampleUnsigned
		if premultiplied {
			value, err = jxrUnpremultiply(value, alpha, preserveExtended)
			if err != nil {
				return 0, err
			}
		} else if !finite1(value) {
			return 0, fmt.Errorf("%w: JPEG XR non-finite color", ErrUnsupported)
		}
		if !preserveExtended {
			value = math.Floor(colorClamp(value)*65535+0.5) / 65535
		}
		components[channel] = value
	}
	if !source.linear {
		alpha = math.Floor(alpha*65535+0.5) / 65535
	}
	return alpha, nil
}

// readRow 批量读取整行原生分量并执行非预乘展开与十六位舍入，结果与逐像素sample一致
// 入参: ctx 取消Context, y 图像行坐标, buf 调用方独占的可复用行缓冲
// 返回: error 行读取、取消或非有限颜色及透明度错误
func (source *jxrImage) readRow(ctx context.Context, y int, buf *jxrRowBuffer) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	width := source.bounds.Dx()
	for channel := range source.channels {
		if cap(buf.channels[channel]) < width {
			buf.channels[channel] = make([]float64, width)
		} else {
			buf.channels[channel] = buf.channels[channel][:width]
		}
	}
	if source.alpha {
		if cap(buf.alpha) < width {
			buf.alpha = make([]float64, width)
		} else {
			buf.alpha = buf.alpha[:width]
		}
	}
	if source.direct != nil {
		switch img := source.direct.(type) {
		case *image.Gray:
			if y < img.Rect.Min.Y || y >= img.Rect.Max.Y {
				return fmt.Errorf("%w: JPEG XR row coordinates", ErrInvalid)
			}
			srcRow := img.Pix[(y-img.Rect.Min.Y)*img.Stride : (y-img.Rect.Min.Y)*img.Stride+width]
			dst0 := buf.channels[0][:width]
			for x, v := range srcRow {
				dst0[x] = imageByteToUnit[v]
			}
			return nil
		case *image.RGBA:
			if y < img.Rect.Min.Y || y >= img.Rect.Max.Y {
				return fmt.Errorf("%w: JPEG XR row coordinates", ErrInvalid)
			}
			srcRow := img.Pix[(y-img.Rect.Min.Y)*img.Stride : (y-img.Rect.Min.Y)*img.Stride+width*4]
			dst0, dst1, dst2 := buf.channels[0][:width], buf.channels[1][:width], buf.channels[2][:width]
			for x := range width {
				off := x * 4
				dst0[x] = imageByteToUnit[srcRow[off]]
				dst1[x] = imageByteToUnit[srcRow[off+1]]
				dst2[x] = imageByteToUnit[srcRow[off+2]]
			}
			return nil
		case *image.NRGBA:
			if y < img.Rect.Min.Y || y >= img.Rect.Max.Y {
				return fmt.Errorf("%w: JPEG XR row coordinates", ErrInvalid)
			}
			srcRow := img.Pix[(y-img.Rect.Min.Y)*img.Stride : (y-img.Rect.Min.Y)*img.Stride+width*4]
			alphaRow := buf.alpha[:width]
			if source.channels == 1 {
				dst0 := buf.channels[0][:width]
				for x := range width {
					off := x * 4
					dst0[x] = imageByteToUnit[srcRow[off]]
					alphaRow[x] = imageByteToUnit[srcRow[off+3]]
				}
			} else {
				dst0, dst1, dst2 := buf.channels[0][:width], buf.channels[1][:width], buf.channels[2][:width]
				for x := range width {
					off := x * 4
					dst0[x] = imageByteToUnit[srcRow[off]]
					dst1[x] = imageByteToUnit[srcRow[off+1]]
					dst2[x] = imageByteToUnit[srcRow[off+2]]
					alphaRow[x] = imageByteToUnit[srcRow[off+3]]
				}
			}
			return nil
		}
	}
	if source.alpha {
		if err := source.readAlphaRow(y, buf.alpha); err != nil {
			return err
		}
	}
	premultiplied := source.premultiplied
	for channel := range source.channels {
		if err := checkContext(ctx); err != nil {
			return err
		}
		row := buf.channels[channel][:width]
		component := source.components[channel]
		info := component.Info()
		subsampled := source.ycc && (info.XStep != 1 || info.YStep != 1 || info.Bounds != source.bounds)
		preserveExtended := source.linear || info.Format != jxrgo.SampleUnsigned
		if !subsampled && !preserveExtended && !premultiplied && !info.Inverted && (info.Precision == 8 || info.Precision == 16) {
			if cap(buf.bits) < width {
				buf.bits = make([]uint32, width)
			}
			bitsRow := buf.bits[:width]
			if err := component.ReadRowBits(y, bitsRow); err != nil {
				return jxrImageError(err)
			}
			if info.Precision == 8 {
				for x, value := range bitsRow {
					if value > 255 {
						value = 255
					}
					row[x] = float64(value*257) / 65535
				}
			} else {
				for x, value := range bitsRow {
					if value > 65535 {
						value = 65535
					}
					row[x] = float64(value) / 65535
				}
			}
			continue
		}
		if subsampled {
			for x := range width {
				v, err := jxrSampleComponent(component, source.bounds.Min.X+x, y, source.bounds)
				if err != nil {
					return err
				}
				row[x] = v
			}
		} else if err := component.ReadRow(y, row); err != nil {
			return jxrImageError(err)
		}
		if premultiplied {
			alphaRow := buf.alpha[:width]
			if preserveExtended {
				for x, value := range row {
					unpremultiplied, err := jxrUnpremultiply(value, alphaRow[x], true)
					if err != nil {
						return err
					}
					row[x] = unpremultiplied
				}
			} else {
				for x, value := range row {
					unpremultiplied, err := jxrUnpremultiply(value, alphaRow[x], false)
					if err != nil {
						return err
					}
					row[x] = math.Floor(colorClamp(unpremultiplied)*65535+0.5) / 65535
				}
			}
		} else if preserveExtended {
			for _, value := range row {
				if !finite1(value) {
					return fmt.Errorf("%w: JPEG XR non-finite color", ErrUnsupported)
				}
			}
		} else {
			for x, value := range row {
				if !finite1(value) {
					return fmt.Errorf("%w: JPEG XR non-finite color", ErrUnsupported)
				}
				row[x] = math.Floor(colorClamp(value)*65535+0.5) / 65535
			}
		}
	}
	if source.alpha && !source.linear {
		alphaRow := buf.alpha[:width]
		for x, value := range alphaRow {
			alphaRow[x] = math.Floor(value*65535+0.5) / 65535
		}
	}
	return nil
}

// sample 优先从两行滑动缓存返回整行批量读取的结果，支持原生、设备域RGB及线性scRGB三种模式
// 入参: ctx 取消Context, source 只读JPEG XR视图, x, y 像素坐标, components 输出颜色分量缓冲区, mode 采样模式, key 线性读取配置键
// 返回: float64 有限且归一化的透明度, error 取样、取消或数值错误
func (cache *jxrRowCache) sample(ctx context.Context, source *jxrImage, x, y int, components []float64, mode jxrSampleMode, key jxrLinearKey) (float64, error) {
	if cache != nil && cache.ctx != nil {
		ctx = cache.ctx
	}
	needBytes := jxrRowCacheBytes(source, mode)
	limit := uint64(jxrRowCacheMaxBytes)
	if source.limits.MaxMemoryBytes > 0 && source.limits.MaxMemoryBytes < limit {
		limit = source.limits.MaxMemoryBytes
	}
	if cache == nil || needBytes == 0 || needBytes > limit || x < source.bounds.Min.X || x >= source.bounds.Max.X || y < source.bounds.Min.Y || y >= source.bounds.Max.Y {
		switch mode {
		case jxrSampleLinear:
			return source.sampleLinear(ctx, x, y, components, key)
		case jxrSampleRGB:
			return source.sampleRGB(ctx, x, y, components)
		default:
			return source.sample(ctx, x, y, components)
		}
	}
	if cache.source != source || cache.mode != mode || mode == jxrSampleLinear && cache.key != key {
		cache.source = source
		cache.mode = mode
		cache.key = key
		cache.linearReader = nil
		cache.rgbReader = nil
		cache.valid = [2]bool{}
	}
	slot := y & 1
	if !cache.valid[slot] || cache.ys[slot] != y {
		if err := checkContext(ctx); err != nil {
			return 0, err
		}
		switch mode {
		case jxrSampleLinear:
			if cache.linearReader == nil {
				reader, err := source.getLinearReader(ctx, key)
				if err != nil {
					return 0, err
				}
				cache.linearReader = reader
			}
			if err := source.readRow4(ctx, cache.linearReader.ReadRow, y, &cache.rows[slot]); err != nil {
				return 0, err
			}
		case jxrSampleRGB:
			if cache.rgbReader == nil {
				reader, err := source.getRGBReader(ctx)
				if err != nil {
					return 0, err
				}
				cache.rgbReader = reader
			}
			if err := source.readRow4(ctx, cache.rgbReader.ReadRow, y, &cache.rows[slot]); err != nil {
				return 0, err
			}
		default:
			if err := source.readRow(ctx, y, &cache.rows[slot]); err != nil {
				return 0, err
			}
		}
		cache.ys[slot] = y
		cache.valid[slot] = true
	} else if contextHasCancel(ctx) {
		cache.ctxTick++
		if cache.ctxTick == 0 {
			if err := ctx.Err(); err != nil {
				return 0, err
			}
		}
	}
	col := x - source.bounds.Min.X
	row := &cache.rows[slot]
	if mode != jxrSampleNative {
		at := col * 4
		components[0], components[1], components[2] = row.rgba[at], row.rgba[at+1], row.rgba[at+2]
		return row.rgba[at+3], nil
	}
	for channel := range source.channels {
		components[channel] = row.channels[channel][col]
	}
	if !source.alpha {
		return 1, nil
	}
	return row.alpha[col], nil
}

// readAlphaRow 批量读取JPEG XR单行归一化透明度值，支持常规通道与子采样通道
// 入参: y 目标显示行坐标, dst 长度至少为图像宽度的浮点切片
// 返回: error 读取或非有限透明度错误
func (source *jxrImage) readAlphaRow(y int, dst []float64) error {
	width := source.bounds.Dx()
	if !source.alpha {
		for x := range width {
			dst[x] = 1
		}
		return nil
	}
	if img, ok := source.direct.(*image.NRGBA); ok {
		if y < img.Rect.Min.Y || y >= img.Rect.Max.Y {
			return fmt.Errorf("%w: JPEG XR row coordinates", ErrInvalid)
		}
		srcRow := img.Pix[(y-img.Rect.Min.Y)*img.Stride : (y-img.Rect.Min.Y)*img.Stride+width*4]
		for x := range width {
			dst[x] = imageByteToUnit[srcRow[x*4+3]]
		}
		return nil
	}
	alphaComp := source.components[source.channels]
	alphaInfo := alphaComp.Info()
	if source.ycc && (alphaInfo.XStep != 1 || alphaInfo.YStep != 1 || alphaInfo.Bounds != source.bounds) {
		for x := range width {
			v, err := jxrSampleComponent(alphaComp, source.bounds.Min.X+x, y, source.bounds)
			if err != nil {
				return err
			}
			dst[x] = v
		}
	} else if err := alphaComp.ReadRow(y, dst[:width]); err != nil {
		return jxrImageError(err)
	}
	for x := range width {
		if !finite1(dst[x]) {
			return fmt.Errorf("%w: JPEG XR non-finite alpha", ErrUnsupported)
		}
		dst[x] = colorClamp(dst[x])
	}
	return nil
}

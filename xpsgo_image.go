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
	"compress/zlib"
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"hash/crc32"
	"image"
	"image/color"
	"image/jpeg"
	"image/png"
	"io"
	"maps"
	"math"
	"slices"
	"strings"

	"github.com/xiaoqidun/gfxgo"
	"github.com/xiaoqidun/jxrgo"
)

const (
	// ImageColorUnknown 表示未知图像源色彩空间
	ImageColorUnknown ImageColorSpace = iota
	// ImageColorGray 表示灰度图像源色彩空间
	ImageColorGray
	// ImageColorRGB 表示红绿蓝图像源色彩空间
	ImageColorRGB
	// ImageColorYCC 表示亮度色度YCC图像源色彩空间
	ImageColorYCC
	// ImageColorCMYK 表示青品黄黑CMYK图像源色彩空间
	ImageColorCMYK
	// ImageColorMultiChannel 表示通用多通道N色图像源色彩空间
	ImageColorMultiChannel
)

// losslessColorGray 等常量表示独立无损JPEG解析确定的源色彩空间类别
const (
	losslessColorGray losslessJPEGColor = iota + 1
	losslessColorRGB
	losslessColorYCbCr
	losslessColorCMYK
	losslessColorYCCK
)

// ImageColorSpace 表示解码图像的源色彩空间类别
type ImageColorSpace uint8

// ImageCICP 保存图像声明的ITU-T H.273 CICP色彩编码四元组
type ImageCICP struct {
	Primaries uint8
	Transfer  uint8
	Matrix    uint8
	FullRange bool
}

// ImageInfo 保存从PNG、JPEG、TIFF或JPEG XR文件头提取的轻量元数据，不含解码像素缓冲
type ImageInfo struct {
	Part          string
	ContentType   string
	Width         int
	Height        int
	DPIX          float64
	DPIY          float64
	ColorSpace    ImageColorSpace
	HasAlpha      bool
	BitDepth      int
	IsFloat       bool
	Orientation   uint32
	HasICCProfile bool
	HasCICP       bool
}

// ImageConvertOptions 设置图像色彩管理导出的外挂ICC配置、渲染意图、HDR峰值、背景合成色、打印色彩策略及预算上限
type ImageConvertOptions struct {
	Profile     []byte
	Intent      RenderingIntent
	HDRPeakNits float64
	ColorMode   PrintColorMode
	Negative    bool
	Background  color.Color
	Limits      Limits
}

// losslessJPEGColor 表示独立无损JPEG解析确定的源色彩空间
type losslessJPEGColor uint8

// imageCICP 保存图像声明的CICP色彩编码标识，对应ITU-T H.273四元组
type imageCICP struct {
	primaries uint8
	transfer  uint8
	matrix    uint8
	fullRange bool
}

// rasterImage 保存图像原生分量、颜色解释、源格式元数据及物理分辨率
type rasterImage struct {
	pixels            image.Image
	native            *imageComponents
	jxr               *jxrImage
	dpi               Point
	channels          int
	profile           []byte
	profileCompressed bool
	cicp              *imageCICP
	srgb              bool
	hdrPeakNits       float64
	transform         *iccTransform
	selectedProfile   *iccProfile
	associatedProfile bool
	linear            bool
	multiChannel      bool
	colorSpace        ImageColorSpace
	hasAlpha          bool
	bitDepth          int
	floating          bool
	orientation       uint32
}

// sceneImageCache 按包内部件身份复用本次绘制的图像并优先接入Reader跨页共享LRU缓存，同时严格限制解压字节及解码像素
type sceneImageCache struct {
	pkg        *packageReader
	shared     *readerImageCache
	images     map[string]*rasterImage
	bytes      int64
	pixels     uint64
	maxImages  int
	colors     *sceneColorCache
	context    context.Context
	format     Format
	deferColor bool
}

// imageComponents 保存非预乘设备分量，整数保留十六位精度，浮点保留扩展范围
type imageComponents struct {
	bounds   image.Rectangle
	channels int
	alpha    bool
	values   []uint16
	floating []float64
}

// ImageOptions 设置图像读取的字节及解码容量上限，零值采用默认值
// MaxPixels按RGBA64存储容量计费，多通道及浮点图像采用解码器的容量折算
type ImageOptions struct {
	MaxBytes  int64
	MaxPixels uint64
}

// ImageResource 保存原始图像部件、解码样本、生效内存预算及未应用的内嵌ICC，不以显示转换替代源数据
// Data和Profile独立拥有字节；Profile为解压后的ICC，未内嵌时为空
// Resolution单位为DPI，图像元数据未声明物理分辨率时缺省为96
type ImageResource struct {
	Part        string
	ContentType string
	Resolution  Point
	Data        []byte
	Profile     []byte
	source      *rasterImage
	maxBytes    uint64
}

// pngHeaderState 保存PNG单遍头与辅助块解析状态，供ImageInfo、元数据校验与非隔行流式逐行解码共用
type pngHeaderState struct {
	width                int
	height               int
	rawBitDepth          int
	colorType            byte
	interlace            byte
	hasIHDR              bool
	paletteSeen          bool
	imageSeen            bool
	idatClosed           bool
	allowUnknownCritical bool
	part                 string
	warning              func(Diagnostic)
	physSeen             bool
	profileSeen          bool
	srgbSeen             bool
	cicpSeen             bool
	mdcvSeen             bool
	clliSeen             bool
	trnsSeen             bool
	palette              []byte
	trns                 []byte
	mdcvMaxNits          float64
	clliMaxNits          float64
	metadata             rasterMetadata
}

// jpegHeaderState 保存JPEG单遍标记段解析状态，供ImageInfo、轻量头探测与解码元数据提取共用
type jpegHeaderState struct {
	width        int
	height       int
	hasFrame     bool
	hasScan      bool
	sofPayload   []byte
	part         string
	warning      func(Diagnostic)
	exif         Point
	hasExif      bool
	exifAbsolute bool
	jfifAbsolute bool
	profiles     [256][]byte
	profileSeen  [256]bool
	profileCount int
	profileSize  int64
	metadata     rasterMetadata
}

// inspectedImageMetadata 保存轻量容器头探测提取的尺寸与内嵌ICC配置信息，不含解码像素
type inspectedImageMetadata struct {
	width             int
	height            int
	profile           []byte
	profileCompressed bool
}

// rasterMetadata 保存图像分辨率、原生通道数、颜色空间、位深、透明度及颜色提示元数据
type rasterMetadata struct {
	dpi                Point
	channels           int
	colorSpace         ImageColorSpace
	hasAlpha           bool
	bitDepth           int
	profile            []byte
	profileCompressed  bool
	cicp               *imageCICP
	srgb               bool
	hdrPeakNits        float64
	jpegProcess        byte
	jpegJFIF           bool
	jpegAdobe          bool
	jpegAdobeTransform byte
}

// pngCompressionLayout 保存连续IDAT块的物理范围，范围内只包含图像压缩流及块封装
type pngCompressionLayout struct {
	start int
	end   int
}

// pngCompressionSink 保存有界压缩候选，容量不足后继续接收但不保存，便于完整校验原压缩流
type pngCompressionSink struct {
	buffer compressionBuffer
	full   bool
}

// pngCompressedReader 顺序读取已校验的连续IDAT载荷，不合并分配原压缩数据或吞掉zlib末尾字节
type pngCompressedReader struct {
	data  []byte
	start int
	end   int
	next  int
	limit int
}

// partPrefixReaderAt 按需从OPC顺序流增量缓冲前缀并实现io.ReaderAt，避免仅读图像头时整图读入内存
type partPrefixReaderAt struct {
	rc    io.ReadCloser
	buf   []byte
	limit int64
	eof   bool
	err   error
}

// losslessHuffman 保存无损JPEG差值类别的规范码区间及符号视图
type losslessHuffman struct {
	first   [16]uint32
	count   [16]uint32
	index   [16]int
	symbols []byte
}

// losslessBits 保存JPEG字节填充、剩余位及标记读取状态
type losslessBits struct {
	data []byte
	pos  int
	word uint32
	left uint
}

// DefaultImageOptions 返回图像读取的默认字节上限及解码容量
// 返回: ImageOptions 默认参数
func DefaultImageOptions() ImageOptions {
	return ImageOptions{MaxBytes: DefaultLimits().MaxPartBytes, MaxPixels: 1 << 27}
}

// decodeRasterImageWithWarning 按警告回调检查取消状态并按内容类型解码，忽略JPEG EXIF和TIFF方向标签
// 入参: ctx 取消上下文, data 图像字节, media 声明内容类型, maxPixels 剩余RGBA64容量, maxBytes 图像字节上限, part 所属图像部件URI, warning 非标准恢复警告回调
// 返回: *rasterImage 原生图像, error 数据、能力、资源或取消错误
func decodeRasterImageWithWarning(ctx context.Context, data []byte, media string, maxPixels, maxBytes uint64, part string, warning func(Diagnostic)) (*rasterImage, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	var config image.Config
	var metadata rasterMetadata
	var err error
	collect, flush := newWarningBuffer(warning)
	switch strings.ToLower(media) {
	case "image/png":
		metadata, err = pngImageMetadataWithWarning(data, part, collect)
		if err == nil {
			config, err = png.DecodeConfig(bytes.NewReader(data))
		}
	case "image/jpeg":
		metadata, err = jpegImageMetadataWithWarning(data, 64<<20, part, collect)
		if err == nil && metadata.jpegProcess == 0xc3 {
			res, err := decodeLosslessJPEGImage(ctx, data, metadata, maxPixels)
			if err != nil {
				return nil, err
			}
			flush()
			return res, nil
		}
		if err == nil {
			config, err = jpeg.DecodeConfig(bytes.NewReader(data))
		}
	case "image/tiff":
		return decodeTIFFImageWithWarning(ctx, data, maxPixels, part, warning)
	case "image/vnd.ms-photo":
		return decodeJXRImageWithWarning(ctx, data, maxPixels, maxBytes, part, warning)
	default:
		return nil, fmt.Errorf("%w: unexpected image content type %q", ErrInvalid, media)
	}
	if err != nil {
		return nil, rasterImageDecodeError(err)
	}
	if config.Width <= 0 || config.Height <= 0 {
		return nil, fmt.Errorf("%w: empty image", ErrInvalid)
	}
	count := uint64(config.Width) * uint64(config.Height)
	if config.Width > rasterMaxDimension || config.Height > rasterMaxDimension || count > maxPixels || count > uint64(^uint(0)>>1)/8 {
		return nil, fmt.Errorf("%w: decoded image pixels", ErrLimit)
	}
	var decoded image.Image
	if strings.EqualFold(media, "image/png") {
		if metadata.bitDepth <= 8 {
			if !metadata.hasAlpha {
				if surf, gerr := gfxgo.DecodePNGToSurfaceContext(ctx, data); gerr == nil {
					decoded = gfxSurfaceToImage(surf)
				} else if ctxErr := checkContext(ctx); ctxErr != nil {
					return nil, ctxErr
				}
			} else {
				if nrgba, gerr := gfxgo.DecodePNGToNRGBAContext(ctx, data); gerr == nil {
					decoded = nrgba
				} else if ctxErr := checkContext(ctx); ctxErr != nil {
					return nil, ctxErr
				}
			}
		}
		if decoded == nil {
			decoded, err = png.Decode(bytes.NewReader(data))
		}
	} else {
		if metadata.jpegProcess == 0xc0 && (metadata.channels == 1 || metadata.channels == 3) && !(metadata.jpegAdobe && metadata.jpegAdobeTransform == 0) {
			jWorkers, _ := ctx.Value(jxrDecodeWorkersKey{}).(int)
			if surf, gerr := gfxgo.DecodeJPEGToSurfaceContext(ctx, data, gfxgo.JPEGDecodeOptions{Workers: jWorkers}); gerr == nil {
				decoded = gfxSurfaceToImage(surf)
			} else if ctxErr := checkContext(ctx); ctxErr != nil {
				return nil, ctxErr
			}
		}
		if decoded == nil {
			decoded, err = jpeg.Decode(bytes.NewReader(data))
		}
	}
	if err != nil {
		return nil, rasterImageDecodeError(err)
	}
	if decoded.Bounds() != image.Rect(0, 0, config.Width, config.Height) {
		return nil, fmt.Errorf("%w: inconsistent decoded image dimensions", ErrInvalid)
	}
	flush()
	out := &rasterImage{
		pixels:            decoded,
		dpi:               metadata.dpi,
		channels:          metadata.channels,
		profile:           metadata.profile,
		profileCompressed: metadata.profileCompressed,
		cicp:              metadata.cicp,
		srgb:              metadata.srgb,
		hdrPeakNits:       metadata.hdrPeakNits,
		colorSpace:        metadata.colorSpace,
		hasAlpha:          metadata.hasAlpha,
		bitDepth:          metadata.bitDepth,
		orientation:       1,
	}
	return out, nil
}

// gfxSurfaceToImage 将gfxgo不透明解码Surface零拷贝封装为标准image.Image视图，保持通道与色彩元数据完全一致
// 入参: surf gfxgo解码像素表面
// 返回: image.Image 封装后的只读图像视图，不支持格式返回nil
func gfxSurfaceToImage(surf *gfxgo.Surface) image.Image {
	if surf == nil {
		return nil
	}
	rect := image.Rect(0, 0, surf.Width, surf.Height)
	switch surf.Format {
	case gfxgo.PixelRGBA8Premul:
		return &image.NRGBA{Pix: surf.Data, Stride: surf.Stride, Rect: rect}
	case gfxgo.PixelGray8:
		return &image.Gray{Pix: surf.Data, Stride: surf.Stride, Rect: rect}
	case gfxgo.PixelGray1:
		gray := image.NewGray(rect)
		for y := range surf.Height {
			srcRow := surf.Data[y*surf.Stride:]
			dstRow := gray.Pix[y*gray.Stride:]
			for x := range surf.Width {
				if (srcRow[x>>3]>>uint(7-(x&7)))&1 != 0 {
					dstRow[x] = 255
				}
			}
		}
		return gray
	default:
		return nil
	}
}

// rasterImageDecodeError 保留资源和能力错误，不将标准解码器的能力缺失误判为无效图像
// 入参: err 图像读取错误
// 返回: error 带数据、能力或资源分类的错误
func rasterImageDecodeError(err error) error {
	if errors.Is(err, ErrInvalid) || errors.Is(err, ErrUnsupported) || errors.Is(err, ErrLimit) || errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
		return err
	}
	var pngUnsupported png.UnsupportedError
	if errors.As(err, &pngUnsupported) && string(pngUnsupported) == "dimension overflow" {
		return fmt.Errorf("%w: image decode: %w", ErrLimit, err)
	}
	var unsupported jpeg.UnsupportedError
	if errors.As(err, &unsupported) {
		return fmt.Errorf("%w: image decode: %w", ErrUnsupported, err)
	}
	return fmt.Errorf("%w: image decode: %w", ErrInvalid, err)
}

// newImageComponents 检查设备通道和存储预算后分配连续样本，预算按RGBA64容量折算
// 入参: bounds 图像范围, channels 颜色通道数, alpha 是否包含透明度, maxPixels 剩余RGBA64像素容量
// 返回: *imageComponents 原生分量图像, error 结构或资源错误
func newImageComponents(bounds image.Rectangle, channels int, alpha bool, maxPixels uint64) (*imageComponents, error) {
	if bounds.Empty() || bounds.Min.X != 0 || bounds.Min.Y != 0 || channels < 1 || channels > 8 {
		return nil, fmt.Errorf("%w: image component layout", ErrInvalid)
	}
	stride := channels
	if alpha {
		stride++
	}
	count := uint64(bounds.Dx()) * uint64(bounds.Dy())
	units := uint64((stride + 3) / 4)
	if bounds.Dx() > rasterMaxDimension || bounds.Dy() > rasterMaxDimension || count > maxPixels/units || count > uint64(^uint(0)>>1)/uint64(2*stride) {
		return nil, fmt.Errorf("%w: image component storage", ErrLimit)
	}
	return &imageComponents{bounds: bounds, channels: channels, alpha: alpha, values: make([]uint16, int(count)*stride)}, nil
}

// validateImageConvertOptionsWithDefault 规范化并校验色彩转换选项，未显式设置Limits时继承调用方生效字节上限
// 入参: opts 可选转换选项, defaultMaxBytes 默认生效字节上限，零值回退DefaultLimits().MaxPartBytes
// 返回: ImageConvertOptions 规范化选项, uint64 有效内存字节上限, error 选项或预算错误
func validateImageConvertOptionsWithDefault(opts *ImageConvertOptions, defaultMaxBytes uint64) (ImageConvertOptions, uint64, error) {
	var cfg ImageConvertOptions
	if opts != nil {
		cfg = *opts
	}
	if cfg.Intent > IntentAbsoluteColorimetric || cfg.ColorMode > PrintColorMonochrome || !finite1(cfg.HDRPeakNits) || cfg.HDRPeakNits < 0 {
		return ImageConvertOptions{}, 0, fmt.Errorf("%w: image convert options", ErrInvalid)
	}
	if cfg.Limits.MaxPartBytes < 0 || cfg.Limits.MaxPackageBytes < 0 || cfg.Limits.MaxMetadataBytes < 0 || cfg.Limits.MaxPartCount < 0 || cfg.Limits.MaxXMLDepth < 0 || cfg.Limits.MaxXMLNodes < 0 || cfg.Limits.MaxXMLBindings < 0 || cfg.Limits.MaxPageCount < 0 {
		return ImageConvertOptions{}, 0, fmt.Errorf("%w: negative image convert limits", ErrInvalid)
	}
	maxBytes := defaultMaxBytes
	if maxBytes == 0 {
		maxBytes = uint64(DefaultLimits().MaxPartBytes)
	}
	if cfg.Limits.MaxPartBytes > 0 {
		maxBytes = uint64(cfg.Limits.MaxPartBytes)
	}
	if cfg.Limits.MaxPackageBytes > 0 && (cfg.Limits.MaxPartBytes == 0 || uint64(cfg.Limits.MaxPackageBytes) < maxBytes) {
		maxBytes = uint64(cfg.Limits.MaxPackageBytes)
	}
	if uint64(len(cfg.Profile)) > maxBytes {
		return ImageConvertOptions{}, 0, fmt.Errorf("%w: image convert profile budget", ErrLimit)
	}
	return cfg, maxBytes, nil
}

// imageConvertValidate 校验图像导出参数、取消状态及输出缓冲与外挂配置的内存预算上限
// 入参: ctx 已规范化取消Context, r 图像资源, opts 可选转换选项, bytesPerPixel 单像素输出字节数
// 返回: ImageConvertOptions 规范化选项, image.Rectangle 图像范围, uint64 有效内存字节预算, error 参数、资源或取消错误
func imageConvertValidate(ctx context.Context, r *ImageResource, opts *ImageConvertOptions, bytesPerPixel uint64) (ImageConvertOptions, image.Rectangle, uint64, error) {
	if err := checkContext(ctx); err != nil {
		return ImageConvertOptions{}, image.Rectangle{}, 0, err
	}
	if r == nil || r.source == nil || r.source.bounds().Empty() {
		return ImageConvertOptions{}, image.Rectangle{}, 0, fmt.Errorf("%w: empty image resource", ErrInvalid)
	}
	cfg, maxBytes, err := validateImageConvertOptionsWithDefault(opts, r.maxBytes)
	if err != nil {
		return ImageConvertOptions{}, image.Rectangle{}, 0, err
	}
	bounds := r.source.bounds()
	w, h := bounds.Dx(), bounds.Dy()
	if w > rasterMaxDimension || h > rasterMaxDimension {
		return ImageConvertOptions{}, image.Rectangle{}, 0, fmt.Errorf("%w: image convert dimensions", ErrLimit)
	}
	pixels := uint64(w) * uint64(h)
	if pixels > maxBytes/bytesPerPixel || pixels > uint64(^uint(0)>>1)/bytesPerPixel {
		return ImageConvertOptions{}, image.Rectangle{}, 0, fmt.Errorf("%w: image convert memory budget", ErrLimit)
	}
	return cfg, bounds, maxBytes, nil
}

// imageConvertBackground 将可选背景色按16位高精度换算为非预乘线性sRGB三分量、归一化背景Alpha与八位CMYK四分量
// 入参: bg 背景色
// 返回: [3]float64 16位精度线性sRGB背景色, float64 归一化背景Alpha, [4]uint8 八位CMYK背景色
func imageConvertBackground(bg color.Color) ([3]float64, float64, [4]uint8) {
	n64 := color.NRGBA64Model.Convert(bg).(color.NRGBA64)
	lin := [3]float64{
		renderSRGBToLinear(float64(n64.R) / 65535),
		renderSRGBToLinear(float64(n64.G) / 65535),
		renderSRGBToLinear(float64(n64.B) / 65535),
	}
	alpha := float64(n64.A) / 65535
	if cmyk, ok := bg.(color.CMYK); ok {
		return lin, 1, [4]uint8{cmyk.C, cmyk.M, cmyk.Y, cmyk.K}
	}
	c, m, y, k := color.RGBToCMYK(colorQuantize8(float64(n64.R)/65535), colorQuantize8(float64(n64.G)/65535), colorQuantize8(float64(n64.B)/65535))
	return lin, alpha, [4]uint8{c, m, y, k}
}

// imageConvertLinearPixelWithBG 对线性scRGB预乘像素执行色调映射、Porter-Duff背景Alpha合成、反相与灰度黑白转换
// 入参: c 线性scRGB预乘像素, toneMapPeak HDR色调映射峰值亮度, hasBG 是否启用背景合成, bgLinear 线性sRGB背景色, bgAlpha 背景Alpha, negative 是否反相, mode 打印输出色彩模式
// 返回: [3]float64 最终非预乘线性RGB分量, float64 最终归一化透明度, error 数值范围错误
func imageConvertLinearPixelWithBG(c renderColor, toneMapPeak float64, hasBG bool, bgLinear [3]float64, bgAlpha float64, negative bool, mode PrintColorMode) ([3]float64, float64, error) {
	if c.a == 0 {
		if !hasBG || bgAlpha <= 0 {
			return [3]float64{}, 0, nil
		}
		lin, _, err := applyPrintLinearColor(bgLinear, negative, mode)
		if err != nil {
			return [3]float64{}, 0, err
		}
		return lin, colorClamp(bgAlpha), nil
	}
	lin := [3]float64{c.r / c.a, c.g / c.a, c.b / c.a}
	if toneMapPeak > 0 {
		lin = renderBT2446MethodA(lin, toneMapPeak)
	}
	alpha := colorClamp(c.a)
	if hasBG && bgAlpha > 0 {
		ba := colorClamp(bgAlpha)
		inv := ba * (1 - alpha)
		outAlpha := alpha + inv
		lin[0] = (lin[0]*alpha + bgLinear[0]*inv) / outAlpha
		lin[1] = (lin[1]*alpha + bgLinear[1]*inv) / outAlpha
		lin[2] = (lin[2]*alpha + bgLinear[2]*inv) / outAlpha
		alpha = outAlpha
	}
	lin, _, err := applyPrintLinearColor(lin, negative, mode)
	if err != nil {
		return [3]float64{}, 0, err
	}
	return lin, alpha, nil
}

// zeroTransparentNRGBARow 将八位NRGBA行中全透明像素的RGB分量清零，与透明黑契约对齐
// 入参: row 长度为4*width的八位NRGBA行切片
func zeroTransparentNRGBARow(row []byte) {
	for i := 0; i+3 < len(row); i += 4 {
		if row[i+3] == 0 {
			row[i], row[i+1], row[i+2] = 0, 0, 0
		}
	}
}

// zeroTransparentNRGBA64Row 将大端十六位NRGBA64行中全透明像素的RGB分量清零
// 入参: row 长度为8*width的十六位NRGBA64行切片
func zeroTransparentNRGBA64Row(row []byte) {
	for i := 0; i+7 < len(row); i += 8 {
		if row[i+6] == 0 && row[i+7] == 0 {
			clear(row[i : i+6])
		}
	}
}

// finishLinearPixel 对单像素非预乘线性RGBA执行有限性检查、色调映射、背景Alpha合成及打印色彩转换
// 入参: r/g/b/a 非预乘线性RGBA分量, toneMapPeak 额外BT.2446峰值亮度，零禁用, hasBG 是否启用背景合成, bgLinear 线性背景色, bgAlpha 背景Alpha, negative 是否反相, mode 打印色彩模式
// 返回: [3]float64 输出线性RGB分量, float64 输出归一化透明度, error 非有限像素或数值范围错误
func finishLinearPixel(r, g, b, a, toneMapPeak float64, hasBG bool, bgLinear [3]float64, bgAlpha float64, negative bool, mode PrintColorMode) ([3]float64, float64, error) {
	if !finite4(r, g, b, a) {
		return [3]float64{}, 0, fmt.Errorf("%w: non-finite linear image pixel", ErrUnsupported)
	}
	alpha := colorClamp(a)
	lin := [3]float64{r, g, b}
	if alpha == 0 {
		if !hasBG || bgAlpha <= 0 {
			return [3]float64{}, 0, nil
		}
		lin, alpha = bgLinear, colorClamp(bgAlpha)
	} else {
		if toneMapPeak > 0 {
			lin = renderBT2446MethodA(lin, toneMapPeak)
		}
		if hasBG && bgAlpha > 0 {
			ba := colorClamp(bgAlpha)
			inv := ba * (1 - alpha)
			outAlpha := alpha + inv
			lin[0] = (lin[0]*alpha + bgLinear[0]*inv) / outAlpha
			lin[1] = (lin[1]*alpha + bgLinear[1]*inv) / outAlpha
			lin[2] = (lin[2]*alpha + bgLinear[2]*inv) / outAlpha
			alpha = outAlpha
		}
	}
	outLin, _, err := applyPrintLinearColor(lin, negative, mode)
	if err != nil {
		return [3]float64{}, 0, err
	}
	return outLin, alpha, nil
}

// finishLinearRowToNRGBA 将单行非预乘线性scRGB与Alpha执行可选色调映射、背景Alpha合成、反相与打印模式转换并写入八位NRGBA行
// 入参: src 长度为4*width的线性RGBA浮点行, width 像素宽度, toneMapPeak 额外BT.2446峰值亮度，零禁用, hasBG 是否启用背景合成, bgLinear 线性背景色, bgAlpha 背景Alpha, negative 是否反相, mode 打印色彩模式, dst 目标八位NRGBA行
// 返回: error 数值范围错误
func finishLinearRowToNRGBA(src []float64, width int, toneMapPeak float64, hasBG bool, bgLinear [3]float64, bgAlpha float64, negative bool, mode PrintColorMode, dst []byte) error {
	for x := range width {
		at := x * 4
		outLin, alpha, err := finishLinearPixel(src[at], src[at+1], src[at+2], src[at+3], toneMapPeak, hasBG, bgLinear, bgAlpha, negative, mode)
		if err != nil {
			return err
		}
		a8 := colorQuantize8(alpha)
		if a8 == 0 {
			dst[at], dst[at+1], dst[at+2], dst[at+3] = 0, 0, 0, 0
			continue
		}
		dst[at] = colorQuantize8(renderLinearToSRGB(colorClamp(outLin[0])))
		dst[at+1] = colorQuantize8(renderLinearToSRGB(colorClamp(outLin[1])))
		dst[at+2] = colorQuantize8(renderLinearToSRGB(colorClamp(outLin[2])))
		dst[at+3] = a8
	}
	return nil
}

// finishLinearRowToNRGBA64 将单行非预乘线性scRGB与Alpha执行可选色调映射、背景Alpha合成、反相与打印模式转换并写入十六位大端NRGBA64行
// 入参: src 长度为4*width的线性RGBA浮点行, width 像素宽度, toneMapPeak 额外BT.2446峰值亮度，零禁用, hasBG 是否启用背景合成, bgLinear 线性背景色, bgAlpha 背景Alpha, negative 是否反相, mode 打印色彩模式, dst 目标十六位NRGBA64行
// 返回: error 数值范围错误
func finishLinearRowToNRGBA64(src []float64, width int, toneMapPeak float64, hasBG bool, bgLinear [3]float64, bgAlpha float64, negative bool, mode PrintColorMode, dst []byte) error {
	for x := range width {
		at := x * 4
		outOff := x * 8
		outLin, alpha, err := finishLinearPixel(src[at], src[at+1], src[at+2], src[at+3], toneMapPeak, hasBG, bgLinear, bgAlpha, negative, mode)
		if err != nil {
			return err
		}
		a16 := colorQuantize16(alpha)
		if a16 == 0 {
			clear(dst[outOff : outOff+8])
			continue
		}
		binary.BigEndian.PutUint16(dst[outOff:], colorQuantize16(renderLinearToSRGB(colorClamp(outLin[0]))))
		binary.BigEndian.PutUint16(dst[outOff+2:], colorQuantize16(renderLinearToSRGB(colorClamp(outLin[1]))))
		binary.BigEndian.PutUint16(dst[outOff+4:], colorQuantize16(renderLinearToSRGB(colorClamp(outLin[2]))))
		binary.BigEndian.PutUint16(dst[outOff+6:], a16)
	}
	return nil
}

// convertSamplerRowToNRGBA 使用采样器将单行源像素执行色彩管理、色调映射、背景合成及打印色彩变换并写入八位NRGBA行缓冲
// 入参: ctx 已规范化取消Context, sampler 图像采样器, jxrCache JXR行缓存, srcMinX 源起始横坐标, srcY 源纵坐标, width 行像素宽度, flipX 是否水平翻转采样, hasBG 是否启用背景合成, bgLinear 线性背景色, bgAlpha 背景Alpha, negative 是否反相, mode 打印色彩模式, dst 长度为4*width的目标八位NRGBA行缓冲
// 返回: error 采样、数值或取消错误
func convertSamplerRowToNRGBA(ctx context.Context, sampler *imageSampler, jxrCache *jxrRowCache, srcMinX, srcY, width int, flipX, hasBG bool, bgLinear [3]float64, bgAlpha float64, negative bool, mode PrintColorMode, dst []byte) error {
	clear(dst[:width*4])
	for x := range width {
		if x&1023 == 0 {
			if err := checkContext(ctx); err != nil {
				return err
			}
		}
		srcX := srcMinX + x
		if flipX {
			srcX = srcMinX + width - 1 - x
		}
		c, err := sampler.pixelColorWithCache(srcX, srcY, jxrCache)
		if err != nil {
			return err
		}
		lin, alpha, err := imageConvertLinearPixelWithBG(c, sampler.toneMapPeak, hasBG, bgLinear, bgAlpha, negative, mode)
		if err != nil {
			return err
		}
		a8 := colorQuantize8(alpha)
		if a8 == 0 {
			continue
		}
		off := x * 4
		dst[off] = colorQuantize8(renderLinearToSRGB(colorClamp(lin[0])))
		dst[off+1] = colorQuantize8(renderLinearToSRGB(colorClamp(lin[1])))
		dst[off+2] = colorQuantize8(renderLinearToSRGB(colorClamp(lin[2])))
		dst[off+3] = a8
	}
	return nil
}

// pngValidateChunkType 按ISO/IEC 15948 5.4校验四字节PNG块名均为ASCII字母且第三字节保留位必须为大写
// 入参: kind 四字节块类型
// 返回: error 非法块名或非法保留位错误
func pngValidateChunkType(kind []byte) error {
	if len(kind) != 4 {
		return fmt.Errorf("%w: PNG chunk type", ErrInvalid)
	}
	for _, value := range kind {
		if value < 'A' || value > 'Z' && value < 'a' || value > 'z' {
			return fmt.Errorf("%w: PNG chunk type", ErrInvalid)
		}
	}
	if kind[2]&32 != 0 {
		return fmt.Errorf("%w: PNG reserved chunk bit", ErrInvalid)
	}
	return nil
}

// walkPNGChunks 统一校验PNG签名、每块长度、CRC32、块类型保留位及IEND结束结构，并顺序分发每个块给回调
// 入参: ctx 可选取消Context, data 完整PNG字节, fn 逐块处理回调，接收块起始偏移、四字节块名与载荷切片
// 返回: error 签名、块结构、CRC、块名、取消或回调错误
func walkPNGChunks(ctx context.Context, data []byte, fn func(pos uint64, kind string, payload []byte) error) error {
	if !bytes.HasPrefix(data, []byte("\x89PNG\r\n\x1a\n")) {
		return fmt.Errorf("%w: PNG signature", ErrInvalid)
	}
	for pos := uint64(8); pos < uint64(len(data)); {
		if err := checkContext(ctx); err != nil {
			return err
		}
		if uint64(len(data))-pos < 12 {
			return fmt.Errorf("%w: truncated PNG chunk", ErrInvalid)
		}
		size := uint64(binary.BigEndian.Uint32(data[pos:]))
		if size > uint64(len(data))-pos-12 {
			return fmt.Errorf("%w: PNG chunk size", ErrInvalid)
		}
		chunk := data[pos+4 : pos+8+size]
		if crc32.ChecksumIEEE(chunk) != binary.BigEndian.Uint32(data[pos+8+size:]) {
			return fmt.Errorf("%w: PNG chunk checksum", ErrInvalid)
		}
		if err := pngValidateChunkType(chunk[:4]); err != nil {
			return err
		}
		kind := string(chunk[:4])
		payload := chunk[4:]
		if kind == "IEND" {
			if size != 0 || pos+12 != uint64(len(data)) {
				return fmt.Errorf("%w: PNG ending", ErrInvalid)
			}
			return fn(pos, kind, payload)
		}
		if err := fn(pos, kind, payload); err != nil {
			return err
		}
		pos += size + 12
	}
	return fmt.Errorf("%w: missing PNG ending", ErrInvalid)
}

// newPNGHeaderState 初始化带默认96DPI的PNG头与元数据解析状态
// 返回: pngHeaderState 初始解析状态
func newPNGHeaderState() pngHeaderState {
	return pngHeaderState{metadata: rasterMetadata{dpi: Point{96, 96}}}
}

// readPNGImageInfoWithWarning 按警告回调流式读取PNG首个IDAT之前的头部元数据块
// 入参: ctx 已规范化取消Context, stream 只读流, part 部件包根URI, media 内容类型, maxBytes 单块字节上限, warning 非标准恢复警告回调
// 返回: *ImageInfo 轻量图像头元数据, error 签名、块结构、CRC、预算或取消错误
func readPNGImageInfoWithWarning(ctx context.Context, stream io.Reader, part, media string, maxBytes int64, warning func(Diagnostic)) (*ImageInfo, error) {
	var sig [8]byte
	if _, err := io.ReadFull(stream, sig[:]); err != nil || !bytes.Equal(sig[:], []byte("\x89PNG\r\n\x1a\n")) {
		return nil, fmt.Errorf("%w: PNG signature", ErrInvalid)
	}
	state := newPNGHeaderState()
	collect, flush := newWarningBuffer(warning)
	state.part, state.warning = part, collect
	var header [8]byte
	var crcBuf [4]byte
	for {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		if _, err := io.ReadFull(stream, header[:]); err != nil {
			return nil, fmt.Errorf("%w: truncated PNG chunk", ErrInvalid)
		}
		if err := pngValidateChunkType(header[4:8]); err != nil {
			return nil, err
		}
		size := uint64(binary.BigEndian.Uint32(header[:4]))
		kind := string(header[4:8])
		if kind != "IHDR" && kind != "PLTE" && kind != "IDAT" && kind != "IEND" && header[4]&32 == 0 {
			return nil, fmt.Errorf("%w: unknown critical PNG chunk %s", ErrInvalid, kind)
		}
		if maxBytes > 0 && size > uint64(maxBytes) {
			return nil, fmt.Errorf("%w: PNG chunk size", ErrLimit)
		}
		if kind == "IDAT" {
			if err := state.consumeChunk("IDAT", nil); err != nil {
				return nil, err
			}
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
			flush()
			return &ImageInfo{
				Part:          part,
				ContentType:   media,
				Width:         state.width,
				Height:        state.height,
				DPIX:          state.metadata.dpi.X,
				DPIY:          state.metadata.dpi.Y,
				ColorSpace:    state.metadata.colorSpace,
				HasAlpha:      state.metadata.hasAlpha,
				BitDepth:      state.metadata.bitDepth,
				Orientation:   1,
				HasICCProfile: state.profileSeen,
				HasCICP:       state.cicpSeen,
			}, nil
		}
		if kind == "IEND" {
			return nil, fmt.Errorf("%w: PNG missing IDAT", ErrInvalid)
		}
		hasher := crc32.NewIEEE()
		_, _ = hasher.Write(header[4:8])
		needPayload := kind == "IHDR" || kind == "PLTE" || kind == "tRNS" || kind == "cICP" || kind == "mDCV" || kind == "cLLI" || kind == "pHYs" || kind == "iCCP" || kind == "sRGB"
		var payload []byte
		if needPayload {
			if size > uint64(^uint(0)>>1) {
				return nil, fmt.Errorf("%w: PNG chunk size", ErrLimit)
			}
			payload = make([]byte, int(size))
			if _, err := io.ReadFull(stream, payload); err != nil {
				return nil, fmt.Errorf("%w: truncated PNG %s", ErrInvalid, kind)
			}
			_, _ = hasher.Write(payload)
		} else if size > 0 {
			if _, err := io.CopyN(hasher, stream, int64(size)); err != nil {
				return nil, fmt.Errorf("%w: truncated PNG chunk payload", ErrInvalid)
			}
		}
		if _, err := io.ReadFull(stream, crcBuf[:]); err != nil {
			return nil, fmt.Errorf("%w: truncated PNG CRC", ErrInvalid)
		}
		if hasher.Sum32() != binary.BigEndian.Uint32(crcBuf[:]) {
			return nil, fmt.Errorf("%w: PNG chunk checksum", ErrInvalid)
		}
		if err := state.consumeChunk(kind, payload); err != nil {
			return nil, err
		}
	}
}

// decodePNGImageRowsWithWarning 按警告回调对非隔行PNG执行流式逐行解码与色彩管理导出
// 入参: ctx 已规范化取消Context, data 完整PNG字节, maxPixels 像素容量上限, maxBytes 色彩配置与行工作内存上限, cfg 已校验色彩转换选项, part 所属图像部件URI, warning 非标准恢复警告回调, fn 逐行消费回调
// 返回: bool 是否已由流式逐行路径处理, error 解码、色彩、预算、回调或取消错误
func decodePNGImageRowsWithWarning(ctx context.Context, data []byte, maxPixels, maxBytes uint64, cfg ImageConvertOptions, part string, warning func(Diagnostic), fn func(y int, nrgba []byte) error) (bool, error) {
	if err := checkContext(ctx); err != nil {
		return false, err
	}
	state := newPNGHeaderState()
	collect, flush := newWarningBuffer(warning)
	state.part, state.warning = part, collect
	idatStart, idatEnd := 0, 0
	if err := walkPNGChunks(ctx, data, func(pos uint64, kind string, payload []byte) error {
		if kind == "IEND" {
			return nil
		}
		if err := state.consumeChunk(kind, payload); err != nil {
			return err
		}
		if kind == "IDAT" {
			if idatStart == 0 {
				idatStart = int(pos)
			}
			idatEnd = int(pos + uint64(len(payload)) + 12)
		}
		return nil
	}); err != nil {
		return false, err
	}
	if !state.hasIHDR || idatStart == 0 {
		return false, fmt.Errorf("%w: incomplete PNG stream", ErrInvalid)
	}
	if state.interlace != 0 {
		return false, nil
	}
	w, h := state.width, state.height
	pixels := uint64(w) * uint64(h)
	if pixels > maxPixels || pixels > uint64(^uint(0)>>1)/8 {
		return false, fmt.Errorf("%w: decoded image pixels", ErrLimit)
	}
	samples := 1
	switch state.colorType {
	case 2:
		samples = 3
	case 4:
		samples = 2
	case 6:
		samples = 4
	}
	scanlineBytes := (uint64(w)*uint64(samples)*uint64(state.rawBitDepth) + 7) / 8
	rowWork := scanlineBytes*2 + uint64(w)*12
	if maxBytes > 0 && rowWork > maxBytes || scanlineBytes > uint64(^uint(0)>>1) {
		return false, fmt.Errorf("%w: PNG row buffer memory budget", ErrLimit)
	}
	metadata := state.finalize()
	rowOut := image.NewNRGBA64(image.Rect(0, 0, w, 1))
	rowRaster := &rasterImage{
		pixels:            rowOut,
		dpi:               metadata.dpi,
		channels:          metadata.channels,
		profile:           metadata.profile,
		profileCompressed: metadata.profileCompressed,
		cicp:              metadata.cicp,
		srgb:              metadata.srgb,
		hdrPeakNits:       metadata.hdrPeakNits,
		colorSpace:        metadata.colorSpace,
		hasAlpha:          metadata.hasAlpha,
		bitDepth:          metadata.bitDepth,
		orientation:       1,
	}
	sampler, err := prepareImageConvertSampler(ctx, &ImageResource{source: rowRaster}, cfg, maxBytes)
	if err != nil {
		return false, err
	}
	var bgLinear [3]float64
	bgAlpha := 0.0
	hasBG := cfg.Background != nil
	if hasBG {
		bgLinear, bgAlpha, _ = imageConvertBackground(cfg.Background)
	}
	idat := &pngCompressedReader{data: data, next: idatStart, limit: idatEnd}
	zr, err := zlib.NewReader(idat)
	if err != nil {
		return false, fmt.Errorf("%w: PNG zlib header: %w", ErrInvalid, err)
	}
	defer zr.Close()
	bpp := max(1, (samples*state.rawBitDepth)/8)
	prevRow := make([]byte, int(scanlineBytes))
	curRow := make([]byte, int(scanlineBytes))
	rowBuf := make([]byte, w*4)
	var filterBuf [1]byte
	var jxrCache jxrRowCache
	for y := range h {
		if err := checkContext(ctx); err != nil {
			return true, err
		}
		if _, err := io.ReadFull(zr, filterBuf[:]); err != nil {
			return true, fmt.Errorf("%w: truncated PNG scanline filter: %w", ErrInvalid, err)
		}
		if _, err := io.ReadFull(zr, curRow); err != nil {
			return true, fmt.Errorf("%w: truncated PNG scanline data: %w", ErrInvalid, err)
		}
		if err := pngUnfilterRow(filterBuf[0], curRow, prevRow, bpp); err != nil {
			return true, err
		}
		if err := pngUnpackRowToNRGBA64(curRow, rowOut, w, state.colorType, state.rawBitDepth, state.palette, state.trns); err != nil {
			return true, err
		}
		if err := convertSamplerRowToNRGBA(ctx, sampler, &jxrCache, 0, 0, w, false, hasBG, bgLinear, bgAlpha, cfg.Negative, cfg.ColorMode, rowBuf); err != nil {
			return true, err
		}
		if err := fn(y, rowBuf); err != nil {
			return true, err
		}
		prevRow, curRow = curRow, prevRow
	}
	var extra [1]byte
	if n, err := zr.Read(extra[:]); n != 0 || err != io.EOF {
		return true, fmt.Errorf("%w: trailing PNG scanline data", ErrInvalid)
	}
	if err := zr.Close(); err != nil {
		return true, fmt.Errorf("%w: PNG zlib checksum: %w", ErrInvalid, err)
	}
	if _, err := idat.ReadByte(); err != io.EOF {
		return true, fmt.Errorf("%w: trailing PNG IDAT data", ErrInvalid)
	}
	if err := checkContext(ctx); err != nil {
		return true, err
	}
	flush()
	return true, nil
}

// pngUnfilterRow 按ISO/IEC 15948 9标准算法原地还原单条PNG过滤扫描行
// 入参: filter 滤镜类型0至4, cur 当前行缓冲, prev 上一行缓冲（首行全零）, bpp 像素字节步长
// 返回: error 未知滤镜类型错误
func pngUnfilterRow(filter byte, cur, prev []byte, bpp int) error {
	switch filter {
	case 0:
		return nil
	case 1:
		for i := bpp; i < len(cur); i++ {
			cur[i] += cur[i-bpp]
		}
	case 2:
		for i := range cur {
			cur[i] += prev[i]
		}
	case 3:
		for i := range cur {
			a := 0
			if i >= bpp {
				a = int(cur[i-bpp])
			}
			cur[i] += byte((a + int(prev[i])) >> 1)
		}
	case 4:
		for i := range cur {
			a, b, c := 0, int(prev[i]), 0
			if i >= bpp {
				a, c = int(cur[i-bpp]), int(prev[i-bpp])
			}
			cur[i] += byte(pngPaethPredictor(a, b, c))
		}
	default:
		return fmt.Errorf("%w: PNG filter type %d", ErrInvalid, filter)
	}
	return nil
}

// pngPaethPredictor 按ISO/IEC 15948 9.4计算Paeth滤镜预测值
// 入参: a 左侧字节, b 上方字节, c 左上字节
// 返回: int Paeth预测值
func pngPaethPredictor(a, b, c int) int {
	p := a + b - c
	pa := p - a
	if pa < 0 {
		pa = -pa
	}
	pb := p - b
	if pb < 0 {
		pb = -pb
	}
	pc := p - c
	if pc < 0 {
		pc = -pc
	}
	if pa <= pb && pa <= pc {
		return a
	}
	if pb <= pc {
		return b
	}
	return c
}

// pngUnpackRowToNRGBA64 将已解滤的PNG单行原始样本精确解包写入1行16位NRGBA64缓冲，支持全部标准色彩类型、位深、调色板与tRNS透明色键
// 入参: raw 已解滤扫描行, dst 高度为1的目标NRGBA64图像, width 像素宽度, colorType PNG色型, bitDepth 原始位深, palette 可选PLTE字节, trns 可选tRNS字节
// 返回: error 调色板索引越界错误
func pngUnpackRowToNRGBA64(raw []byte, dst *image.NRGBA64, width int, colorType byte, bitDepth int, palette, trns []byte) error {
	pix := dst.Pix
	switch colorType {
	case 0:
		hasTRNS := len(trns) == 2
		trnsKey := uint16(0)
		if hasTRNS {
			trnsKey = binary.BigEndian.Uint16(trns)
		}
		if bitDepth == 16 {
			for x := range width {
				v := binary.BigEndian.Uint16(raw[x*2:])
				a := uint16(65535)
				if hasTRNS && v == trnsKey {
					a = 0
				}
				off := x * 8
				binary.BigEndian.PutUint16(pix[off:], v)
				binary.BigEndian.PutUint16(pix[off+2:], v)
				binary.BigEndian.PutUint16(pix[off+4:], v)
				binary.BigEndian.PutUint16(pix[off+6:], a)
			}
			return nil
		}
		mask := byte((1 << bitDepth) - 1)
		scale := uint16(65535 / ((1 << bitDepth) - 1))
		perByte := 8 / bitDepth
		for x := range width {
			shift := uint(8 - bitDepth*(x%perByte+1))
			v := uint16((raw[x/perByte] >> shift) & mask)
			a := uint16(65535)
			if hasTRNS && v == trnsKey {
				a = 0
			}
			v16 := v * scale
			off := x * 8
			binary.BigEndian.PutUint16(pix[off:], v16)
			binary.BigEndian.PutUint16(pix[off+2:], v16)
			binary.BigEndian.PutUint16(pix[off+4:], v16)
			binary.BigEndian.PutUint16(pix[off+6:], a)
		}
	case 2:
		hasTRNS := len(trns) == 6
		var tr, tg, tb uint16
		if hasTRNS {
			tr, tg, tb = binary.BigEndian.Uint16(trns[0:]), binary.BigEndian.Uint16(trns[2:]), binary.BigEndian.Uint16(trns[4:])
		}
		if bitDepth == 16 {
			for x := range width {
				r := binary.BigEndian.Uint16(raw[x*6:])
				g := binary.BigEndian.Uint16(raw[x*6+2:])
				b := binary.BigEndian.Uint16(raw[x*6+4:])
				a := uint16(65535)
				if hasTRNS && r == tr && g == tg && b == tb {
					a = 0
				}
				off := x * 8
				binary.BigEndian.PutUint16(pix[off:], r)
				binary.BigEndian.PutUint16(pix[off+2:], g)
				binary.BigEndian.PutUint16(pix[off+4:], b)
				binary.BigEndian.PutUint16(pix[off+6:], a)
			}
			return nil
		}
		for x := range width {
			r, g, b := uint16(raw[x*3]), uint16(raw[x*3+1]), uint16(raw[x*3+2])
			a := uint16(65535)
			if hasTRNS && r == tr && g == tg && b == tb {
				a = 0
			}
			off := x * 8
			binary.BigEndian.PutUint16(pix[off:], r*0x0101)
			binary.BigEndian.PutUint16(pix[off+2:], g*0x0101)
			binary.BigEndian.PutUint16(pix[off+4:], b*0x0101)
			binary.BigEndian.PutUint16(pix[off+6:], a)
		}
	case 3:
		palCount := len(palette) / 3
		mask := byte((1 << bitDepth) - 1)
		perByte := 8 / bitDepth
		for x := range width {
			shift := uint(8 - bitDepth*(x%perByte+1))
			idx := int((raw[x/perByte] >> shift) & mask)
			if idx >= palCount {
				return fmt.Errorf("%w: PNG palette index out of range", ErrInvalid)
			}
			a := uint16(65535)
			if idx < len(trns) {
				a = uint16(trns[idx]) * 0x0101
			}
			off := x * 8
			binary.BigEndian.PutUint16(pix[off:], uint16(palette[idx*3])*0x0101)
			binary.BigEndian.PutUint16(pix[off+2:], uint16(palette[idx*3+1])*0x0101)
			binary.BigEndian.PutUint16(pix[off+4:], uint16(palette[idx*3+2])*0x0101)
			binary.BigEndian.PutUint16(pix[off+6:], a)
		}
	case 4:
		if bitDepth == 16 {
			for x := range width {
				v := binary.BigEndian.Uint16(raw[x*4:])
				a := binary.BigEndian.Uint16(raw[x*4+2:])
				off := x * 8
				binary.BigEndian.PutUint16(pix[off:], v)
				binary.BigEndian.PutUint16(pix[off+2:], v)
				binary.BigEndian.PutUint16(pix[off+4:], v)
				binary.BigEndian.PutUint16(pix[off+6:], a)
			}
			return nil
		}
		for x := range width {
			v := uint16(raw[x*2]) * 0x0101
			a := uint16(raw[x*2+1]) * 0x0101
			off := x * 8
			binary.BigEndian.PutUint16(pix[off:], v)
			binary.BigEndian.PutUint16(pix[off+2:], v)
			binary.BigEndian.PutUint16(pix[off+4:], v)
			binary.BigEndian.PutUint16(pix[off+6:], a)
		}
	case 6:
		if bitDepth == 16 {
			copy(pix[:width*8], raw[:width*8])
			return nil
		}
		for x := range width {
			off := x * 8
			binary.BigEndian.PutUint16(pix[off:], uint16(raw[x*4])*0x0101)
			binary.BigEndian.PutUint16(pix[off+2:], uint16(raw[x*4+1])*0x0101)
			binary.BigEndian.PutUint16(pix[off+4:], uint16(raw[x*4+2])*0x0101)
			binary.BigEndian.PutUint16(pix[off+6:], uint16(raw[x*4+3])*0x0101)
		}
	}
	return nil
}

// newJPEGHeaderState 初始化带默认96DPI的JPEG标记段解析状态
// 返回: jpegHeaderState 初始解析状态
func newJPEGHeaderState() jpegHeaderState {
	return jpegHeaderState{metadata: rasterMetadata{dpi: Point{96, 96}}}
}

// readJPEGImageInfoWithWarning 按警告回调流式扫描JPEG标记段并返回图像头元数据
// 入参: ctx 已规范化取消Context, stream 只读流, part 部件包根URI, media 内容类型, maxProfileBytes ICC配置字节预算上限, warning 非标准恢复警告回调
// 返回: *ImageInfo 图像头元数据, error 标记、元数据、预算或取消错误
func readJPEGImageInfoWithWarning(ctx context.Context, stream io.Reader, part, media string, maxProfileBytes int64, warning func(Diagnostic)) (*ImageInfo, error) {
	var soi [2]byte
	if _, err := io.ReadFull(stream, soi[:]); err != nil || soi[0] != 0xff || soi[1] != 0xd8 {
		return nil, fmt.Errorf("%w: JPEG signature", ErrInvalid)
	}
	state := newJPEGHeaderState()
	collect, flush := newWarningBuffer(warning)
	state.part, state.warning = part, collect
	var single [1]byte
	var lengthBuf [2]byte
	for {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		if _, err := io.ReadFull(stream, single[:]); err != nil {
			return nil, fmt.Errorf("%w: truncated JPEG", ErrInvalid)
		}
		if single[0] != 0xff {
			return nil, fmt.Errorf("%w: JPEG marker", ErrInvalid)
		}
		for single[0] == 0xff {
			if _, err := io.ReadFull(stream, single[:]); err != nil {
				return nil, fmt.Errorf("%w: truncated JPEG marker", ErrInvalid)
			}
		}
		marker := single[0]
		if marker == 0xd9 || marker == 0xda {
			break
		}
		if marker == 0x01 || marker >= 0xd0 && marker <= 0xd7 {
			continue
		}
		if _, err := io.ReadFull(stream, lengthBuf[:]); err != nil {
			return nil, fmt.Errorf("%w: truncated JPEG marker length", ErrInvalid)
		}
		size := int(binary.BigEndian.Uint16(lengthBuf[:]))
		if size < 2 {
			return nil, fmt.Errorf("%w: JPEG marker length", ErrInvalid)
		}
		payloadLen := size - 2
		needPayload := marker >= 0xc0 && marker <= 0xcf && marker != 0xc4 && marker != 0xc8 && marker != 0xcc || marker == 0xe0 || marker == 0xe1 || marker == 0xe2 || marker == 0xee
		if !needPayload {
			if _, err := io.CopyN(io.Discard, stream, int64(payloadLen)); err != nil {
				return nil, fmt.Errorf("%w: truncated JPEG segment", ErrInvalid)
			}
			continue
		}
		payload := make([]byte, payloadLen)
		if _, err := io.ReadFull(stream, payload); err != nil {
			return nil, fmt.Errorf("%w: truncated JPEG segment", ErrInvalid)
		}
		if err := state.consumeSegment(marker, payload, maxProfileBytes, false); err != nil {
			return nil, err
		}
	}
	if !state.hasFrame {
		return nil, fmt.Errorf("%w: missing JPEG frame header", ErrInvalid)
	}
	if state.hasExif && (state.exifAbsolute || !state.jfifAbsolute) {
		state.metadata.dpi = state.exif
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	flush()
	return &ImageInfo{
		Part:          part,
		ContentType:   media,
		Width:         state.width,
		Height:        state.height,
		DPIX:          state.metadata.dpi.X,
		DPIY:          state.metadata.dpi.Y,
		ColorSpace:    state.metadata.colorSpace,
		BitDepth:      state.metadata.bitDepth,
		Orientation:   1,
		HasICCProfile: state.profileCount > 0,
	}, nil
}

// imageEmbeddedProfileBytes 在预算内提取源图像内嵌ICC的未压缩字节视图，不修改源图像状态
// 入参: source 只读栅格图像, maxBytes 允许的最大字节预算
// 返回: []byte 未压缩ICC字节，无内嵌时为nil, error 解压或预算错误
func imageEmbeddedProfileBytes(source *rasterImage, maxBytes uint64) ([]byte, error) {
	if source == nil || len(source.profile) == 0 {
		return nil, nil
	}
	if source.profileCompressed {
		limit := int64(min(maxBytes, uint64(math.MaxInt64)))
		return inflatePNGProfile(source.profile, limit)
	}
	if uint64(len(source.profile)) > maxBytes {
		return nil, fmt.Errorf("%w: embedded image profile budget", ErrLimit)
	}
	return source.profile, nil
}

// prepareImageConvertSampler 在源图像的浅拷贝只读视图上构建色彩管理采样器，不修改原ImageResource状态
// 入参: ctx 取消上下文, r 只读图像资源, cfg 已校验转换选项, maxBytes 内存字节上限
// 返回: *imageSampler 线性scRGB输出采样器, error 配置解析、通道不匹配或管线错误
func prepareImageConvertSampler(ctx context.Context, r *ImageResource, cfg ImageConvertOptions, maxBytes uint64) (*imageSampler, error) {
	view := *r.source
	if !finite2(view.dpi.X, view.dpi.Y) || view.dpi.X <= 0 || view.dpi.Y <= 0 {
		view.dpi = Point{96, 96}
	}
	if len(cfg.Profile) > 0 {
		profile, err := parseICCProfile(bytes.Clone(cfg.Profile))
		if err != nil {
			return nil, err
		}
		compatible, err := imageICCCompatible(&view, profile)
		if err != nil {
			return nil, err
		}
		if !compatible {
			return nil, fmt.Errorf("%w: associated image profile channels", ErrInvalid)
		}
		iccIntent := imageICCIntent(profile)
		if cfg.Intent != IntentDefault {
			iccIntent = uint32(cfg.Intent - 1)
		}
		transform, err := prepareICCTransform(profile, iccIntent)
		if err != nil {
			return nil, err
		}
		view.transform = transform
		view.selectedProfile = profile
		view.associatedProfile = true
		view.profile = nil
		view.profileCompressed = false
	} else if !(view.jxr == nil && imageCICPUsable(view.cicp)) && len(view.profile) > 0 {
		embedded, err := imageEmbeddedProfileBytes(&view, maxBytes)
		if err != nil {
			return nil, err
		}
		profile, err := parseICCProfile(embedded)
		if err != nil {
			return nil, err
		}
		iccIntent := imageICCIntent(profile)
		if cfg.Intent != IntentDefault {
			iccIntent = uint32(cfg.Intent - 1)
		}
		transform, err := prepareICCTransform(profile, iccIntent)
		if err != nil {
			return nil, err
		}
		if !imageProfileCompatible(&view, transform) {
			return nil, fmt.Errorf("%w: embedded image profile channels", ErrInvalid)
		}
		view.transform = transform
		view.selectedProfile = nil
		view.associatedProfile = false
	}
	bounds := view.bounds()
	brush := Brush{
		Kind:     BrushImage,
		Opacity:  1,
		Viewbox:  Rect{Width: float64(bounds.Dx()) * 96 / view.dpi.X, Height: float64(bounds.Dy()) * 96 / view.dpi.Y},
		Viewport: Rect{Width: float64(bounds.Dx()), Height: float64(bounds.Dy())},
	}
	sampler, err := newImageSampler(&brush, &view, IdentityMatrix(), renderScRGB, false, cfg.Intent, cfg.HDRPeakNits)
	if err != nil {
		return nil, err
	}
	sampler.ctx = normalizeContext(ctx)
	return sampler, nil
}

// exportDirectCMYK 直接无损导出已方向纠正的原生CMYK样本为八位CMYK图像，支持JXR整数行快路径、透明清零与背景合成
// 入参: ctx 已规范化取消Context, source 只读CMYK栅格图像, bounds 图像范围, background 可选合成背景色
// 返回: *image.CMYK 独立八位CMYK图像, error 采样、数值或取消错误
func exportDirectCMYK(ctx context.Context, source *rasterImage, bounds image.Rectangle, background color.Color) (*image.CMYK, error) {
	out := image.NewCMYK(bounds)
	width := bounds.Dx()
	hasBG := background != nil
	var bgCMYK [4]uint8
	bgAlpha := 0.0
	if hasBG {
		_, bgAlpha, bgCMYK = imageConvertBackground(background)
	}
	blendCMYK := func(dst []byte, c, m, y, k, alpha uint8) {
		if alpha == 255 {
			dst[0], dst[1], dst[2], dst[3] = c, m, y, k
			return
		}
		if alpha == 0 {
			if hasBG && bgAlpha > 0 {
				dst[0], dst[1], dst[2], dst[3] = bgCMYK[0], bgCMYK[1], bgCMYK[2], bgCMYK[3]
			} else {
				dst[0], dst[1], dst[2], dst[3] = 0, 0, 0, 0
			}
			return
		}
		if !hasBG || bgAlpha <= 0 {
			dst[0], dst[1], dst[2], dst[3] = c, m, y, k
			return
		}
		a := float64(alpha) / 255
		inv := colorClamp(bgAlpha) * (1 - a)
		outAlpha := a + inv
		dst[0] = colorQuantize8((float64(c)*a + float64(bgCMYK[0])*inv) / (255 * outAlpha))
		dst[1] = colorQuantize8((float64(m)*a + float64(bgCMYK[1])*inv) / (255 * outAlpha))
		dst[2] = colorQuantize8((float64(y)*a + float64(bgCMYK[2])*inv) / (255 * outAlpha))
		dst[3] = colorQuantize8((float64(k)*a + float64(bgCMYK[3])*inv) / (255 * outAlpha))
	}
	if src, ok := source.pixels.(*image.CMYK); ok {
		for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
			sOff := src.PixOffset(bounds.Min.X, y)
			dOff := out.PixOffset(bounds.Min.X, y)
			copy(out.Pix[dOff:dOff+width*4], src.Pix[sOff:sOff+width*4])
		}
		return out, checkContext(ctx)
	}
	if source.jxr != nil {
		if !source.jxr.alpha {
			fastOK := true
			for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
				rowOff := (y - bounds.Min.Y) * out.Stride
				if err := source.jxr.raster.ReadRowCMYK(y, out.Pix[rowOff:rowOff+width*4]); err != nil {
					if y == bounds.Min.Y && errors.Is(err, jxrgo.ErrUnsupported) {
						fastOK = false
						break
					}
					return nil, jxrImageError(err)
				}
			}
			if fastOK {
				return out, checkContext(ctx)
			}
		} else {
			fastOK := true
			cmykRow := make([]byte, width*4)
			alphaRow := make([]byte, width)
			for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
				if err := source.jxr.raster.ReadRowCMYKAlpha(y, cmykRow, alphaRow); err != nil {
					if y == bounds.Min.Y && errors.Is(err, jxrgo.ErrUnsupported) {
						fastOK = false
						break
					}
					return nil, jxrImageError(err)
				}
				rowOff := (y - bounds.Min.Y) * out.Stride
				for x := range width {
					at := x * 4
					blendCMYK(out.Pix[rowOff+at:rowOff+at+4], cmykRow[at], cmykRow[at+1], cmykRow[at+2], cmykRow[at+3], alphaRow[x])
				}
			}
			if fastOK {
				return out, checkContext(ctx)
			}
		}
		var jxrCache jxrRowCache
		var components [iccMaxChannels]float64
		for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
			rowOff := (y - bounds.Min.Y) * out.Stride
			for x := bounds.Min.X; x < bounds.Max.X; x++ {
				if (x-bounds.Min.X)&1023 == 0 {
					if err := checkContext(ctx); err != nil {
						return nil, err
					}
				}
				alpha, err := jxrCache.sample(ctx, source.jxr, x, y, components[:], jxrSampleNative, jxrLinearKey{})
				if err != nil {
					return nil, err
				}
				for ch := range 4 {
					if !finite1(components[ch]) {
						return nil, fmt.Errorf("%w: non-finite CMYK sample", ErrUnsupported)
					}
				}
				off := rowOff + (x-bounds.Min.X)*4
				a8 := uint8(255)
				if source.jxr.alpha {
					a8 = colorQuantize8(colorClamp(alpha))
				}
				blendCMYK(out.Pix[off:off+4], colorQuantize8(components[0]), colorQuantize8(components[1]), colorQuantize8(components[2]), colorQuantize8(components[3]), a8)
			}
		}
		return out, checkContext(ctx)
	}
	if native := source.native; native != nil {
		stride := native.channels
		if native.alpha {
			stride++
		}
		for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
			rowOff := (y - bounds.Min.Y) * out.Stride
			for x := bounds.Min.X; x < bounds.Max.X; x++ {
				if (x-bounds.Min.X)&1023 == 0 {
					if err := checkContext(ctx); err != nil {
						return nil, err
					}
				}
				at := ((y-native.bounds.Min.Y)*native.bounds.Dx() + x - native.bounds.Min.X) * stride
				off := rowOff + (x-bounds.Min.X)*4
				a8 := uint8(255)
				if native.floating != nil {
					if native.alpha {
						av := native.floating[at+native.channels]
						if !finite1(av) {
							return nil, fmt.Errorf("%w: non-finite CMYK alpha", ErrUnsupported)
						}
						a8 = colorQuantize8(colorClamp(av))
					}
					var c4 [4]uint8
					for ch := range 4 {
						v := native.floating[at+ch]
						if !finite1(v) {
							return nil, fmt.Errorf("%w: non-finite CMYK sample", ErrUnsupported)
						}
						c4[ch] = colorQuantize8(v)
					}
					blendCMYK(out.Pix[off:off+4], c4[0], c4[1], c4[2], c4[3], a8)
				} else {
					if native.alpha {
						a8 = colorQuantize8(float64(native.values[at+native.channels]) / 65535)
					}
					blendCMYK(
						out.Pix[off:off+4],
						colorQuantize8(float64(native.values[at])/65535),
						colorQuantize8(float64(native.values[at+1])/65535),
						colorQuantize8(float64(native.values[at+2])/65535),
						colorQuantize8(float64(native.values[at+3])/65535),
						a8,
					)
				}
			}
		}
		return out, checkContext(ctx)
	}
	return nil, fmt.Errorf("%w: unavailable CMYK source pixels", ErrUnsupported)
}

// pngImageMetadataWithWarning 按警告回调读取PNG头元数据并校验块顺序与CRC
// 入参: data 完整PNG数据, part 所属图像部件URI, warning 非标准恢复警告回调
// 返回: rasterMetadata 图像元数据, error 数据或资源错误
func pngImageMetadataWithWarning(data []byte, part string, warning func(Diagnostic)) (rasterMetadata, error) {
	state := newPNGHeaderState()
	collect, flush := newWarningBuffer(warning)
	state.part, state.warning = part, collect
	if err := walkPNGChunks(nil, data, func(_ uint64, kind string, payload []byte) error {
		if kind == "IEND" {
			if !state.hasIHDR {
				return fmt.Errorf("%w: PNG header placement", ErrInvalid)
			}
			return nil
		}
		return state.consumeChunk(kind, payload)
	}); err != nil {
		return rasterMetadata{}, err
	}
	flush()
	return state.finalize(), nil
}

// jpegImageMetadataWithWarning 按警告回调解析JPEG分辨率与内嵌ICC配置文件
// 入参: data 完整JPEG数据, maxProfileBytes 配置文件字节上限, part 所属图像部件URI, warning 非标准恢复警告回调
// 返回: rasterMetadata 图像元数据, error 标记、元数据或资源错误
func jpegImageMetadataWithWarning(data []byte, maxProfileBytes int64, part string, warning func(Diagnostic)) (rasterMetadata, error) {
	state, err := parseJPEGMetadataState(nil, data, maxProfileBytes, part, warning)
	if err != nil {
		return rasterMetadata{}, err
	}
	return state.metadata, nil
}

// parseJPEGMetadataState 扫描JPEG标记段并利用字节索引快扫跳过熵编码扫描体，校验EOI并拼接全部APP2 ICC分片
// 入参: ctx 可选取消Context, data 完整JPEG字节, maxProfileBytes ICC配置字节预算上限, part 所属图像部件URI, warning 非标准恢复警告回调
// 返回: jpegHeaderState 完整标记段解析状态, error 标记、结构、ICC分片、预算或取消错误
func parseJPEGMetadataState(ctx context.Context, data []byte, maxProfileBytes int64, part string, warning func(Diagnostic)) (jpegHeaderState, error) {
	if !bytes.HasPrefix(data, []byte{0xff, 0xd8}) {
		return jpegHeaderState{}, fmt.Errorf("%w: JPEG signature", ErrInvalid)
	}
	state := newJPEGHeaderState()
	collect, flush := newWarningBuffer(warning)
	state.part, state.warning = part, collect
	entropy := false
	for pos := 2; pos < len(data); {
		if err := checkContext(ctx); err != nil {
			return jpegHeaderState{}, err
		}
		if data[pos] != 0xff {
			if !entropy {
				return jpegHeaderState{}, fmt.Errorf("%w: JPEG marker", ErrInvalid)
			}
			next := bytes.IndexByte(data[pos:], 0xff)
			if next < 0 {
				break
			}
			pos += next
		}
		for pos < len(data) && data[pos] == 0xff {
			pos++
		}
		if pos == len(data) {
			break
		}
		marker := data[pos]
		pos++
		if entropy && (marker == 0 || marker >= 0xd0 && marker <= 0xd7) {
			continue
		}
		entropy = false
		if marker == 0xd9 {
			if state.hasExif && (state.exifAbsolute || !state.jfifAbsolute) {
				state.metadata.dpi = state.exif
			}
			if state.profileCount != 0 {
				for i := 1; i <= state.profileCount; i++ {
					if state.profiles[i] == nil {
						return jpegHeaderState{}, fmt.Errorf("%w: missing JPEG ICC fragment", ErrInvalid)
					}
				}
				state.metadata.profile = make([]byte, 0, int(state.profileSize))
				for i := 1; i <= state.profileCount; i++ {
					state.metadata.profile = append(state.metadata.profile, state.profiles[i]...)
				}
			}
			flush()
			return state, nil
		}
		if marker == 1 {
			continue
		}
		if len(data)-pos < 2 {
			break
		}
		size := int(binary.BigEndian.Uint16(data[pos:]))
		if size < 2 || size > len(data)-pos {
			return jpegHeaderState{}, fmt.Errorf("%w: JPEG marker length", ErrInvalid)
		}
		payload := data[pos+2 : pos+size]
		pos += size
		if err := state.consumeSegment(marker, payload, maxProfileBytes, true); err != nil {
			return jpegHeaderState{}, err
		}
		if marker == 0xda {
			state.hasScan = true
			entropy = true
		}
	}
	return jpegHeaderState{}, fmt.Errorf("%w: truncated JPEG", ErrInvalid)
}

// inspectImageMetadata 轻量校验PNG、JPEG、TIFF或JPEG XR容器头、结构完整性、像素上限并提取内嵌ICC，完全跳过像素解码
// 入参: ctx 已规范化取消Context, data 完整图像字节, media 已识别媒体类型, maxPixels 最大允许像素数, maxBytes 最大图像字节数, maxProfileBytes ICC配置字节上限, part 所属图像部件URI, warning 非标准恢复警告回调
// 返回: inspectedImageMetadata 轻量探测结果, error 容器头、CRC、结构、能力、预算或取消错误
func inspectImageMetadata(ctx context.Context, data []byte, media string, maxPixels, maxBytes uint64, maxProfileBytes int64, part string, warning func(Diagnostic)) (inspectedImageMetadata, error) {
	if err := checkContext(ctx); err != nil {
		return inspectedImageMetadata{}, err
	}
	collect, flush := newWarningBuffer(warning)
	switch strings.ToLower(media) {
	case "image/png":
		state := newPNGHeaderState()
		state.part, state.warning = part, collect
		if err := walkPNGChunks(ctx, data, func(_ uint64, kind string, payload []byte) error {
			if kind == "IEND" {
				if !state.hasIHDR || !state.imageSeen {
					return fmt.Errorf("%w: incomplete PNG stream", ErrInvalid)
				}
				return nil
			}
			return state.consumeChunk(kind, payload)
		}); err != nil {
			return inspectedImageMetadata{}, err
		}
		pixels := uint64(state.width) * uint64(state.height)
		if pixels > maxPixels || pixels > uint64(^uint(0)>>1)/8 {
			return inspectedImageMetadata{}, fmt.Errorf("%w: decoded image pixels", ErrLimit)
		}
		meta := state.finalize()
		flush()
		return inspectedImageMetadata{width: state.width, height: state.height, profile: meta.profile, profileCompressed: meta.profileCompressed}, nil
	case "image/jpeg":
		state, err := parseJPEGMetadataState(ctx, data, maxProfileBytes, part, collect)
		if err != nil {
			return inspectedImageMetadata{}, err
		}
		if !state.hasFrame || !state.hasScan {
			return inspectedImageMetadata{}, fmt.Errorf("%w: incomplete JPEG stream", ErrInvalid)
		}
		pixels := uint64(state.width) * uint64(state.height)
		if pixels > maxPixels || pixels > uint64(^uint(0)>>1)/8 {
			return inspectedImageMetadata{}, fmt.Errorf("%w: decoded image pixels", ErrLimit)
		}
		if state.metadata.jpegProcess == 0xc3 {
			if err := validateLosslessJPEGHeader(state.sofPayload, state.metadata, maxPixels); err != nil {
				return inspectedImageMetadata{}, err
			}
		} else {
			config, err := jpeg.DecodeConfig(bytes.NewReader(data))
			if err != nil {
				return inspectedImageMetadata{}, rasterImageDecodeError(err)
			}
			if config.Width != state.width || config.Height != state.height {
				return inspectedImageMetadata{}, fmt.Errorf("%w: inconsistent JPEG dimensions", ErrInvalid)
			}
		}
		flush()
		return inspectedImageMetadata{width: state.width, height: state.height, profile: state.metadata.profile}, nil
	case "image/tiff":
		profileLimit := uint64(0)
		if maxProfileBytes > 0 {
			profileLimit = uint64(maxProfileBytes)
		}
		spec, err := parseTIFFDecodeSpec(ctx, data, maxPixels, profileLimit, true, part, collect)
		if err != nil {
			return inspectedImageMetadata{}, err
		}
		flush()
		return inspectedImageMetadata{width: int(spec.hdr.width), height: int(spec.hdr.height), profile: spec.profile}, nil
	case "image/vnd.ms-photo":
		if maxPixels == 0 {
			return inspectedImageMetadata{}, fmt.Errorf("%w: JPEG XR document pixel capacity", ErrLimit)
		}
		if maxBytes > 0 && uint64(len(data)) > maxBytes {
			return inspectedImageMetadata{}, fmt.Errorf("%w: JPEG XR input byte budget", ErrLimit)
		}
		memoryLimit := jxrDecodeMemoryLimit(uint64(len(data)), maxPixels, maxBytes)
		limits := jxrgo.Limits{MaxInputBytes: uint64(max(1, len(data))), MaxPixels: maxPixels, MaxMemoryBytes: memoryLimit}
		decoder, err := jxrgo.NewDecoderBytes(ctx, data, jxrDecodeOptions(1, limits, part, collect))
		if err != nil {
			return inspectedImageMetadata{}, jxrImageError(err)
		}
		defer decoder.Close()
		if decoder.Info().Format != jxrgo.FormatJXR {
			return inspectedImageMetadata{}, fmt.Errorf("%w: JPEG XR requires a file container", ErrInvalid)
		}
		_, info, err := selectJXRPrimaryImage(ctx, decoder)
		if err != nil {
			return inspectedImageMetadata{}, err
		}
		stride := info.Channels
		if info.Alpha {
			stride++
		}
		if info.Channels < 1 || info.Channels > iccMaxChannels || len(info.Components) != stride {
			return inspectedImageMetadata{}, fmt.Errorf("%w: JPEG XR component count", ErrUnsupported)
		}
		ycc := false
		switch info.ColorSpace {
		case jxrgo.ColorGray, jxrgo.ColorRGB, jxrgo.ColorCMYK, jxrgo.ColorCMYKDirect, jxrgo.ColorMultiChannel:
		case jxrgo.ColorYCC:
			if info.Channels != 3 {
				return inspectedImageMetadata{}, fmt.Errorf("%w: JPEG XR YCC component count", ErrUnsupported)
			}
			ycc = true
		default:
			return inspectedImageMetadata{}, fmt.Errorf("%w: JPEG XR document color interpretation", ErrUnsupported)
		}
		storage := 0
		for _, component := range info.Components {
			if !ycc && (component.Bounds != info.Bounds || component.XStep != 1 || component.YStep != 1) {
				return inspectedImageMetadata{}, fmt.Errorf("%w: JPEG XR subsampled document components", ErrUnsupported)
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
			return inspectedImageMetadata{}, fmt.Errorf("%w: JPEG XR document pixel capacity", ErrLimit)
		}
		flush()
		return inspectedImageMetadata{width: info.Bounds.Dx(), height: info.Bounds.Dy(), profile: bytes.Clone(info.ICCProfile)}, nil
	default:
		return inspectedImageMetadata{}, fmt.Errorf("%w: unexpected image content type %q", ErrInvalid, media)
	}
}

// validateLosslessJPEGHeader 校验无损JPEG(SOF3)帧头精度、分量数、采样因子与色彩解释，不解码熵流
// 入参: frame SOF3帧载荷, metadata 已解析元数据, maxPixels 最大允许像素数
// 返回: error 帧结构、色彩解释、能力或预算错误
func validateLosslessJPEGHeader(frame []byte, metadata rasterMetadata, maxPixels uint64) error {
	components := metadata.channels
	if components != 1 && components != 3 && components != 4 {
		return fmt.Errorf("%w: lossless JPEG color component interpretation", ErrUnsupported)
	}
	if len(frame) != 6+3*components || frame[0] < 2 || frame[0] > 16 {
		return fmt.Errorf("%w: lossless JPEG frame", ErrInvalid)
	}
	width, height := int(binary.BigEndian.Uint16(frame[3:])), int(binary.BigEndian.Uint16(frame[1:]))
	if width == 0 || height == 0 {
		return fmt.Errorf("%w: lossless JPEG frame dimensions", ErrInvalid)
	}
	const losslessJPEGMaxSamples = uint64(1) << 30
	pixels := uint64(width) * uint64(height)
	if pixels > maxPixels || pixels > uint64(^uint(0)>>1)/8 || pixels > losslessJPEGMaxSamples/uint64(components) {
		return fmt.Errorf("%w: lossless JPEG decoded pixels", ErrLimit)
	}
	var identities [256]bool
	var ids [4]byte
	for c := range components {
		identity := frame[6+c*3]
		if identities[identity] || frame[8+c*3] != 0 {
			return fmt.Errorf("%w: lossless JPEG frame component", ErrInvalid)
		}
		identities[identity] = true
		if frame[7+c*3] != 0x11 {
			return fmt.Errorf("%w: subsampled lossless JPEG components", ErrUnsupported)
		}
		if c < len(ids) {
			ids[c] = identity
		}
	}
	if _, err := resolveLosslessJPEGColor(components, ids, metadata.jpegJFIF, metadata.jpegAdobe, metadata.jpegAdobeTransform); err != nil {
		return err
	}
	return nil
}

// exifImageMetadata 从EXIF首个图像目录读取分辨率与绝对物理单位标志，按ECMA-388忽略Tag 274方向
// 入参: data 去除EXIF前缀的TIFF数据, part 所属图像部件URI, warning 非标准恢复警告回调
// 返回: Point 分辨率, bool 是否指定分辨率, bool 是否具备绝对物理单位, error 目录或数值错误
func exifImageMetadata(data []byte, part string, warning func(Diagnostic)) (Point, bool, bool, error) {
	invalid := fmt.Errorf("%w: EXIF resolution metadata", ErrInvalid)
	if len(data) < 8 {
		return Point{}, false, false, invalid
	}
	var order binary.ByteOrder
	switch string(data[:2]) {
	case "II":
		order = binary.LittleEndian
	case "MM":
		order = binary.BigEndian
	default:
		return Point{}, false, false, invalid
	}
	if order.Uint16(data[2:]) != 42 {
		return Point{}, false, false, invalid
	}
	pos := uint64(order.Uint32(data[4:]))
	if pos < 8 || pos > uint64(len(data))-2 {
		return Point{}, false, false, invalid
	}
	count := uint64(order.Uint16(data[pos:]))
	if count*12+6 > uint64(len(data))-pos {
		return Point{}, false, false, invalid
	}
	dpi := Point{}
	unit := uint16(2)
	seen := [3]bool{}
	hasColor := false
	zeroRes := false
	for i := uint64(0); i < count; i++ {
		entry := data[pos+2+12*i : pos+14+12*i]
		tag := order.Uint16(entry)
		if tag == 34665 {
			if hasColor || order.Uint16(entry[2:]) != 4 || order.Uint32(entry[4:]) != 1 {
				return Point{}, false, false, invalid
			}
			hasColor = true
			offset := uint64(order.Uint32(entry[8:]))
			if offset == pos {
				return Point{}, false, false, invalid
			}
			if err := exifImageColor(data, order, offset); err != nil {
				return Point{}, false, false, err
			}
		}
		if tag != 282 && tag != 283 && tag != 296 {
			continue
		}
		index := int(tag - 282)
		if tag == 296 {
			index = 2
		}
		if seen[index] || order.Uint32(entry[4:]) != 1 {
			return Point{}, false, false, invalid
		}
		seen[index] = true
		if tag == 296 {
			if order.Uint16(entry[2:]) != 3 {
				return Point{}, false, false, invalid
			}
			unit = order.Uint16(entry[8:])
			continue
		}
		if order.Uint16(entry[2:]) != 5 {
			return Point{}, false, false, invalid
		}
		offset := uint64(order.Uint32(entry[8:]))
		if offset > uint64(len(data))-8 {
			return Point{}, false, false, invalid
		}
		n, d := order.Uint32(data[offset:]), order.Uint32(data[offset+4:])
		if n == 0 || d == 0 {
			if warning == nil {
				return Point{}, false, false, invalid
			}
			emitWarning(warning, Diagnostic{Part: part, Message: "JPEG EXIF header has zero resolution, falling back to 96 DPI"})
			zeroRes = true
			continue
		}
		if tag == 282 {
			dpi.X = float64(n) / float64(d)
		} else {
			dpi.Y = float64(n) / float64(d)
		}
	}
	if unit < 1 || unit > 3 || seen[0] != seen[1] {
		return Point{}, false, false, invalid
	}
	if !seen[0] {
		return Point{}, false, false, nil
	}
	if zeroRes {
		return Point{96, 96}, true, false, nil
	}
	if unit == 1 {
		return Point{96, 96}, true, false, nil
	}
	if unit == 3 {
		dpi.X *= 2.54
		dpi.Y *= 2.54
	}
	return dpi, true, true, nil
}

// exifImageColor 校验EXIF颜色空间声明，未校准颜色由ICC或像素格式解释
// 入参: data TIFF数据, order 字节序, offset EXIF目录偏移
// 返回: error EXIF目录或颜色空间标签格式错误
func exifImageColor(data []byte, order binary.ByteOrder, offset uint64) error {
	if len(data) < 2 || offset < 8 || offset > uint64(len(data))-2 {
		return fmt.Errorf("%w: EXIF color directory offset", ErrInvalid)
	}
	count := uint64(order.Uint16(data[offset:]))
	if count*12+6 > uint64(len(data))-offset {
		return fmt.Errorf("%w: EXIF color directory size", ErrInvalid)
	}
	seen := false
	for i := uint64(0); i < count; i++ {
		entry := data[offset+2+12*i : offset+14+12*i]
		if order.Uint16(entry) != 0xa001 {
			continue
		}
		if seen || order.Uint16(entry[2:]) != 3 || order.Uint32(entry[4:]) != 1 {
			return fmt.Errorf("%w: EXIF color space tag", ErrInvalid)
		}
		seen = true
	}
	return nil
}

// pngICCStream 检查配置文件关键字和压缩方法，保留压缩流供颜色选择阶段使用
// 入参: data iCCP块内容
// 返回: []byte 压缩流视图, error 关键字或压缩方法错误
func pngICCStream(data []byte) ([]byte, error) {
	end := bytes.IndexByte(data, 0)
	if end < 1 || end > 79 || len(data)-end < 3 || data[end+1] != 0 || data[0] == ' ' || data[end-1] == ' ' {
		return nil, fmt.Errorf("%w: PNG ICC keyword or compression method", ErrInvalid)
	}
	space := false
	for _, value := range data[:end] {
		if value < 32 || value > 126 && value < 161 || space && value == ' ' {
			return nil, fmt.Errorf("%w: PNG ICC keyword", ErrInvalid)
		}
		space = value == ' '
	}
	return data[end+2:], nil
}

// inflatePNGProfile 在受限缓冲区中解压已选用的配置文件，不解压被关联配置文件覆盖的数据
// 入参: data zlib压缩流, limit 解压字节上限
// 返回: []byte ICC字节, error 压缩或资源错误
func inflatePNGProfile(data []byte, limit int64) ([]byte, error) {
	if limit < 0 || limit >= int64(^uint(0)>>1) {
		return nil, fmt.Errorf("%w: PNG ICC byte budget", ErrLimit)
	}
	p, err := acquireTIFFZlibBytesReader(data)
	if err != nil {
		return nil, fmt.Errorf("%w: PNG ICC compression: %w", ErrInvalid, err)
	}
	profile, err := io.ReadAll(io.LimitReader(p.zr, limit+1))
	closeErr := p.zr.Close()
	trailing := p.src.Len()
	releaseTIFFZlibBytesReader(p)
	if int64(len(profile)) > limit {
		return nil, fmt.Errorf("%w: PNG ICC byte budget", ErrLimit)
	}
	if err != nil || closeErr != nil || trailing != 0 {
		return nil, fmt.Errorf("%w: PNG ICC stream", ErrInvalid)
	}
	return profile, nil
}

// imageColorChannels 取得原生颜色通道数，透明度不计入配置文件输入
// 入参: source 源图像
// 返回: int 颜色通道数
func imageColorChannels(source *rasterImage) int {
	if source.channels != 0 {
		return source.channels
	}
	if source.native != nil {
		return source.native.channels
	}
	switch source.pixels.(type) {
	case *image.Gray, *image.Gray16:
		return 1
	case *image.CMYK:
		return 4
	default:
		return 3
	}
}

// imageProfileCompatible 检查配置文件分量数，三通道N色图像允许标准规定的双色配置文件忽略第三通道
// 入参: source 原生图像, transform 配置文件转换
// 返回: bool 配置文件是否适用于源颜色通道
func imageProfileCompatible(source *rasterImage, transform *iccTransform) bool {
	channels := imageColorChannels(source)
	return transform.inputChannels() == channels || source.multiChannel && channels == 3 && transform.inputChannels() == 2
}

// imageICCCompatible 检查原生像素与ICC输入分量，不以设备坐标数替代命名色色调数
// 入参: source 原生图像, profile 已解析ICC
// 返回: bool 分量是否兼容, error 命名色数据错误
func imageICCCompatible(source *rasterImage, profile *iccProfile) (bool, error) {
	channels := profile.channels
	if profile.class == "nmcl" {
		named, err := parseICCNamedColor(profile)
		if err != nil {
			return false, err
		}
		channels = len(named)
	}
	count := imageColorChannels(source)
	return channels == count || source.multiChannel && count == 3 && channels == 2, nil
}

// imageICCIntent 根据图像颜色模型选择缺省源渲染意图，不改变目标显示策略
// 入参: profile 已解析源配置文件
// 返回: uint32 ICC源渲染意图
func imageICCIntent(profile *iccProfile) uint32 {
	if profile.space == "RGB " && profile.class != "nmcl" {
		return 0
	}
	return 1
}

// defaultImageProfile 建立采用像素默认编码的视图，不修改原始图像或其嵌入资产
// 入参: source 原始图像
// 返回: *rasterImage 不执行不兼容ICC的独立视图
func defaultImageProfile(source *rasterImage) *rasterImage {
	value := *source
	value.profile, value.transform = nil, nil
	value.selectedProfile = nil
	value.associatedProfile = false
	value.profileCompressed = false
	return &value
}

// standaloneImageColor 准备未绑定包内资源的图像配置文件，不猜测关联配置文件的位置
// 入参: source 图像资源
// 返回: *rasterImage 颜色解释独立的图像视图, error 配置文件或能力错误
func standaloneImageColor(source *rasterImage) (*rasterImage, error) {
	if source.transform != nil || source.selectedProfile != nil || source.jxr == nil && imageCICPUsable(source.cicp) || len(source.profile) == 0 {
		return source, nil
	}
	data := source.profile
	if source.profileCompressed {
		value, err := inflatePNGProfile(data, 64<<20)
		if err != nil {
			return nil, err
		}
		data = value
	}
	profile, err := parseICCProfile(data)
	if err != nil {
		return nil, err
	}
	transform, err := prepareICCTransform(profile, imageICCIntent(profile))
	if err != nil {
		return nil, err
	}
	if !imageProfileCompatible(source, transform) {
		return nil, fmt.Errorf("%w: embedded image profile channels", ErrInvalid)
	}
	value := *source
	value.transform = transform
	return &value, nil
}

// recompressPNGWithWarning 按警告回调重压缩原过滤行并合并连续IDAT，其他块逐字节保留
// 入参: data 原PNG, maxPixels 图像像素上限, part 所属图像部件URI, warning 非标准恢复警告回调, budget 扫描预算, compressor 复用压缩器, candidate 复用候选, buffer 复用扫描缓冲
// 返回: []byte 更小的独立候选，无收益时为nil, error 数据、能力、预算或取消错误
func recompressPNGWithWarning(data []byte, maxPixels uint64, part string, warning func(Diagnostic), budget *resourceMergeBudget, compressor *zlib.Writer, candidate *pngCompressionSink, buffer []byte) ([]byte, error) {
	if err := budget.charge(1 + max(0, len(data)-1)/4096); err != nil {
		return nil, err
	}
	collect, flush := newWarningBuffer(warning)
	layout, err := pngCompressionChunksWithWarning(data, part, collect, budget)
	if err != nil {
		return nil, err
	}
	config, err := png.DecodeConfig(bytes.NewReader(data))
	if err != nil {
		return nil, rasterImageDecodeError(err)
	}
	if config.Width < 1 || config.Height < 1 || config.Width > rasterMaxDimension || config.Height > rasterMaxDimension || uint64(config.Width)*uint64(config.Height) > maxPixels {
		return nil, fmt.Errorf("%w: PNG recompression pixels", ErrLimit)
	}
	candidate.buffer.reset(min(compressionBufferLimit, layout.end-layout.start-12))
	candidate.full = false
	compressor.Reset(candidate)
	input := pngCompressedReader{data: data, next: layout.start, limit: layout.end}
	decoder, err := zlib.NewReader(&input)
	if err != nil {
		return nil, fmt.Errorf("%w: PNG image compression: %w", ErrInvalid, err)
	}
	defer decoder.Close()
	if err := recompressPNGScanlines(decoder, compressor, data[24:29], config.Width, config.Height, budget, buffer); err != nil {
		return nil, err
	}
	var last [1]byte
	n, err := decoder.Read(last[:])
	if n != 0 || err != io.EOF {
		return nil, fmt.Errorf("%w: PNG filtered data ending", ErrInvalid)
	}
	if _, err := input.ReadByte(); err != io.EOF {
		return nil, fmt.Errorf("%w: trailing PNG compressed data", ErrInvalid)
	}
	if err := compressor.Close(); err != nil {
		return nil, err
	}
	if err := budget.charge(1); err != nil {
		return nil, err
	}
	if candidate.full || candidate.buffer.Len()+12 >= layout.end-layout.start {
		flush()
		return nil, nil
	}
	payload := candidate.buffer.Bytes()
	output := make([]byte, 0, len(data)-(layout.end-layout.start)+len(payload)+12)
	output = append(output, data[:layout.start]...)
	output = binary.BigEndian.AppendUint32(output, uint32(len(payload)))
	start := len(output)
	output = append(output, "IDAT"...)
	output = append(output, payload...)
	output = binary.BigEndian.AppendUint32(output, crc32.ChecksumIEEE(output[start:]))
	output = append(output, data[layout.end:]...)
	flush()
	return output, nil
}

// pngCompressionChunksWithWarning 按警告回调校验PNG结构、元数据、IDAT连续性及编辑器复制规则
// 入参: data 完整PNG字节, part 所属图像部件URI, warning 非标准恢复警告回调, budget 遍历预算
// 返回: pngCompressionLayout IDAT范围, error 块顺序、能力或预算错误
func pngCompressionChunksWithWarning(data []byte, part string, warning func(Diagnostic), budget *resourceMergeBudget) (pngCompressionLayout, error) {
	var layout pngCompressionLayout
	state := newPNGHeaderState()
	state.allowUnknownCritical = true
	state.part, state.warning = part, warning
	if err := walkPNGChunks(nil, data, func(pos uint64, kind string, payload []byte) error {
		if err := budget.charge(1); err != nil {
			return err
		}
		if kind == "IEND" {
			if !state.hasIHDR {
				return fmt.Errorf("%w: PNG header placement", ErrInvalid)
			}
			return nil
		}
		if err := state.consumeChunk(kind, payload); err != nil {
			return err
		}
		switch kind {
		case "IDAT":
			if layout.start == 0 {
				layout.start = int(pos)
			}
			layout.end = int(pos + uint64(len(payload)) + 12)
		case "IHDR", "PLTE":
		default:
			if kind[0]&32 == 0 || kind[3]&32 == 0 && !slices.Contains([]string{"tRNS", "cHRM", "gAMA", "iCCP", "sBIT", "sRGB", "cICP", "mDCV", "cLLI", "bKGD", "hIST", "sPLT", "tIME"}, kind) {
				return fmt.Errorf("%w: PNG preserved chunk %s", ErrUnsupported, kind)
			}
		}
		return nil
	}); err != nil {
		return pngCompressionLayout{}, err
	}
	if layout.start == 0 {
		return pngCompressionLayout{}, fmt.Errorf("%w: missing PNG image data", ErrInvalid)
	}
	return layout, nil
}

// recompressPNGScanlines 按原色型及Adam7分组校验过滤行，只复制过滤字节和压缩前数据
// 入参: input 解压流, output 压缩器, header IHDR后五字节, width/height 图像尺寸, budget 累计扫描预算, buffer 复用缓冲
// 返回: error 过滤行、压缩、扫描预算或取消错误
func recompressPNGScanlines(input io.Reader, output io.Writer, header []byte, width, height int, budget *resourceMergeBudget, buffer []byte) error {
	channels := 0
	switch header[1] {
	case 0, 3:
		channels = 1
	case 2:
		channels = 3
	case 4:
		channels = 2
	case 6:
		channels = 4
	}
	passes := [][4]int{{0, 0, 1, 1}}
	if header[4] == 1 {
		passes = [][4]int{{0, 0, 8, 8}, {4, 0, 8, 8}, {0, 4, 4, 8}, {2, 0, 4, 4}, {0, 2, 2, 4}, {1, 0, 2, 2}, {0, 1, 1, 2}}
	}
	var filter [1]byte
	for _, pass := range passes {
		if width <= pass[0] || height <= pass[1] {
			continue
		}
		columns := (width - pass[0] + pass[2] - 1) / pass[2]
		rows := (height - pass[1] + pass[3] - 1) / pass[3]
		rowBytes := (int64(columns)*int64(channels)*int64(header[0]) + 7) / 8
		for range rows {
			if err := budget.charge(1); err != nil {
				return err
			}
			if rowBytes+1 > budget.bytes {
				return fmt.Errorf("%w: PNG decompression scan budget", ErrLimit)
			}
			budget.bytes -= rowBytes + 1
			if _, err := io.ReadFull(input, filter[:]); err != nil || filter[0] > 4 {
				return fmt.Errorf("%w: PNG filtered scanline", ErrInvalid)
			}
			if n, err := output.Write(filter[:]); err != nil {
				return err
			} else if n != 1 {
				return io.ErrShortWrite
			}
			for remaining := rowBytes; remaining > 0; {
				if err := budget.charge(1); err != nil {
					return err
				}
				count := int(min(remaining, int64(len(buffer))))
				if _, err := io.ReadFull(input, buffer[:count]); err != nil {
					return fmt.Errorf("%w: PNG filtered scanline data: %w", ErrInvalid, err)
				}
				if n, err := output.Write(buffer[:count]); err != nil {
					return err
				} else if n != count {
					return io.ErrShortWrite
				}
				remaining -= int64(count)
			}
		}
	}
	return nil
}

// resolveLosslessJPEGColor 按APP14、APP0及帧分量标识确定无损JPEG色彩空间
// 入参: components 已校验为1、3或4的分量数, ids 帧分量标识, jfif 是否存在APP0 JFIF, adobe 是否存在APP14 Adobe, transform Adobe色彩变换码
// 返回: losslessJPEGColor 色彩空间类型, error 未支持的色彩解释错误
func resolveLosslessJPEGColor(components int, ids [4]byte, jfif, adobe bool, transform byte) (losslessJPEGColor, error) {
	switch components {
	case 1:
		return losslessColorGray, nil
	case 3:
		three := [3]byte{ids[0], ids[1], ids[2]}
		if adobe {
			switch transform {
			case 0:
				if three != [3]byte{'R', 'G', 'B'} && three != [3]byte{1, 2, 3} {
					return 0, fmt.Errorf("%w: unspecified lossless JPEG RGB component mapping", ErrUnsupported)
				}
				return losslessColorRGB, nil
			case 1:
				if three != [3]byte{1, 2, 3} && three != [3]byte{'Y', 'C', 'c'} {
					return 0, fmt.Errorf("%w: unspecified lossless JPEG YCbCr component mapping", ErrUnsupported)
				}
				return losslessColorYCbCr, nil
			default:
				return 0, fmt.Errorf("%w: lossless JPEG Adobe color transform %d", ErrUnsupported, transform)
			}
		}
		if jfif {
			if three != [3]byte{1, 2, 3} && three != [3]byte{'R', 'G', 'B'} {
				return 0, fmt.Errorf("%w: unspecified lossless JPEG JFIF component mapping", ErrUnsupported)
			}
			return losslessColorYCbCr, nil
		}
		if three == [3]byte{'R', 'G', 'B'} || three == [3]byte{1, 2, 3} {
			return losslessColorRGB, nil
		}
		return 0, fmt.Errorf("%w: unspecified lossless JPEG RGB component mapping", ErrUnsupported)
	default:
		if !adobe {
			return 0, fmt.Errorf("%w: lossless JPEG color component interpretation", ErrUnsupported)
		}
		switch transform {
		case 0:
			return losslessColorCMYK, nil
		case 2:
			return losslessColorYCCK, nil
		default:
			return 0, fmt.Errorf("%w: lossless JPEG Adobe color transform %d", ErrUnsupported, transform)
		}
	}
}

// losslessYCbCrToRGB16 按ITU-T T.871将十六位归一化YCbCr分量转换为十六位RGB分量
// 入参: y/cb/cr 归一化十六位分量, mid 对应采样精度的零色度中点
// 返回: uint16 红色分量, uint16 绿色分量, uint16 蓝色分量
func losslessYCbCrToRGB16(y, cb, cr uint16, mid float64) (uint16, uint16, uint16) {
	yf := float64(y)
	cbf := float64(cb) - mid
	crf := float64(cr) - mid
	clamp16 := func(v float64) uint16 {
		if v <= 0 {
			return 0
		}
		if v >= 65535 {
			return 65535
		}
		return uint16(math.Round(v))
	}
	return clamp16(yf + 1.402*crf), clamp16(yf - 0.344136*cbf - 0.714136*crf), clamp16(yf + 1.772*cbf)
}

// convertLosslessJPEGColor 在全部扫描完成后按源色彩空间原地转换像素分量并定期响应取消
// 入参: ctx 取消上下文, out 解码目标图像, space 已判定的色彩空间, bits 帧样本精度
// 返回: error 上下文取消错误
func convertLosslessJPEGColor(ctx context.Context, out *rasterImage, space losslessJPEGColor, bits uint32) error {
	mid := float64(uint32(1<<(bits-1)) * 65535 / ((1 << bits) - 1))
	switch space {
	case losslessColorYCbCr:
		pixels := out.pixels.(*image.NRGBA64)
		for at := 0; at < len(pixels.Pix); at += 8 {
			if (at>>3)&4095 == 0 {
				if err := checkContext(ctx); err != nil {
					return err
				}
			}
			yVal := binary.BigEndian.Uint16(pixels.Pix[at:])
			cbVal := binary.BigEndian.Uint16(pixels.Pix[at+2:])
			crVal := binary.BigEndian.Uint16(pixels.Pix[at+4:])
			r, g, b := losslessYCbCrToRGB16(yVal, cbVal, crVal, mid)
			binary.BigEndian.PutUint16(pixels.Pix[at:], r)
			binary.BigEndian.PutUint16(pixels.Pix[at+2:], g)
			binary.BigEndian.PutUint16(pixels.Pix[at+4:], b)
		}
	case losslessColorCMYK:
		values := out.native.values
		for i, v := range values {
			if i&16383 == 0 {
				if err := checkContext(ctx); err != nil {
					return err
				}
			}
			values[i] = 65535 - v
		}
	case losslessColorYCCK:
		values := out.native.values
		for at := 0; at < len(values); at += 4 {
			if (at>>2)&4095 == 0 {
				if err := checkContext(ctx); err != nil {
					return err
				}
			}
			c, m, y := losslessYCbCrToRGB16(values[at], values[at+1], values[at+2], mid)
			values[at], values[at+1], values[at+2], values[at+3] = c, m, y, 65535-values[at+3]
		}
	}
	return nil
}

// decodeLosslessJPEGImage 解码灰度、RGB、YCbCr、CMYK或YCCK无损JPEG，逐扫描保留原始精度与颜色配置文件并响应取消
// 入参: ctx 取消上下文, data 完整码流, metadata 图像元数据, maxPixels 剩余像素预算
// 返回: *rasterImage 解码图像, error 数据、能力、资源或取消错误
func decodeLosslessJPEGImage(ctx context.Context, data []byte, metadata rasterMetadata, maxPixels uint64) (*rasterImage, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	const losslessJPEGMaxSamples = uint64(1) << 30
	if uint64(len(data)) > min(uint64(^uint(0)>>1), losslessJPEGMaxSamples) {
		return nil, fmt.Errorf("%w: lossless JPEG input budget", ErrLimit)
	}
	stream, err := normalizeTIFFJPEG(data, false, tiffJPEGTable{})
	if err != nil {
		return nil, err
	}
	if stream.process != 0xc3 {
		return nil, fmt.Errorf("%w: lossless JPEG frame process", ErrInvalid)
	}
	if stream.components != 1 && stream.components != 3 && stream.components != 4 {
		return nil, fmt.Errorf("%w: lossless JPEG color component interpretation", ErrUnsupported)
	}
	var frame []byte
	var huffman [4]losslessHuffman
	var restart uint16
	var covered uint8
	var colorSpace losslessJPEGColor
	var out *rasterImage
	for pos := 2; pos < len(stream.data); {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		for pos < len(stream.data) && stream.data[pos] == 0xff {
			pos++
		}
		if pos == len(stream.data) {
			return nil, fmt.Errorf("%w: lossless JPEG marker", ErrInvalid)
		}
		marker := stream.data[pos]
		pos++
		if marker == 0xd9 {
			if out == nil || covered != uint8(1<<stream.components)-1 || pos != len(stream.data) {
				return nil, fmt.Errorf("%w: incomplete lossless JPEG components", ErrInvalid)
			}
			if err := convertLosslessJPEGColor(ctx, out, colorSpace, uint32(frame[0])); err != nil {
				return nil, err
			}
			return out, nil
		}
		if marker == 1 {
			continue
		}
		if len(stream.data)-pos < 2 {
			return nil, fmt.Errorf("%w: lossless JPEG marker length", ErrInvalid)
		}
		size := int(binary.BigEndian.Uint16(stream.data[pos:]))
		if size < 2 || size > len(stream.data)-pos {
			return nil, fmt.Errorf("%w: lossless JPEG marker range", ErrInvalid)
		}
		payload := stream.data[pos+2 : pos+size]
		pos += size
		switch marker {
		case 0xc3:
			if len(payload) != 6+3*stream.components || payload[0] < 2 || payload[0] > 16 {
				return nil, fmt.Errorf("%w: lossless JPEG frame", ErrInvalid)
			}
			width, height := int(binary.BigEndian.Uint16(payload[3:])), int(binary.BigEndian.Uint16(payload[1:]))
			if width == 0 || height == 0 {
				return nil, fmt.Errorf("%w: lossless JPEG frame dimensions", ErrInvalid)
			}
			pixels := uint64(width) * uint64(height)
			if pixels > maxPixels || pixels > uint64(^uint(0)>>1)/8 || pixels > losslessJPEGMaxSamples/uint64(stream.components) {
				return nil, fmt.Errorf("%w: lossless JPEG decoded pixels", ErrLimit)
			}
			var identities [256]bool
			var ids [4]byte
			for c := range stream.components {
				identity := payload[6+c*3]
				if identities[identity] || payload[8+c*3] != 0 {
					return nil, fmt.Errorf("%w: lossless JPEG frame component", ErrInvalid)
				}
				identities[identity] = true
				if payload[7+c*3] != 0x11 {
					return nil, fmt.Errorf("%w: subsampled lossless JPEG components", ErrUnsupported)
				}
				if c < len(ids) {
					ids[c] = identity
				}
			}
			colorSpace, err = resolveLosslessJPEGColor(stream.components, ids, metadata.jpegJFIF, metadata.jpegAdobe, metadata.jpegAdobeTransform)
			if err != nil {
				return nil, err
			}
			frame = payload
			imgSpace := ImageColorRGB
			if colorSpace == losslessColorGray {
				imgSpace = ImageColorGray
			} else if colorSpace == losslessColorCMYK || colorSpace == losslessColorYCCK {
				imgSpace = ImageColorCMYK
			}
			if stream.components == 4 {
				native, err := newImageComponents(image.Rect(0, 0, width, height), 4, false, maxPixels)
				if err != nil {
					return nil, err
				}
				out = &rasterImage{native: native, dpi: metadata.dpi, channels: 4, profile: metadata.profile, colorSpace: imgSpace, bitDepth: int(frame[0]), orientation: 1}
			} else {
				out = &rasterImage{pixels: image.NewNRGBA64(image.Rect(0, 0, width, height)), dpi: metadata.dpi, channels: stream.components, profile: metadata.profile, colorSpace: imgSpace, bitDepth: int(frame[0]), orientation: 1}
			}
		case 0xc4:
			for len(payload) != 0 {
				selector := payload[0]
				payload = payload[1:]
				size := 16
				for _, count := range payload[:16] {
					size += int(count)
				}
				if selector>>4 == 0 {
					huffman[selector&15], err = readLosslessHuffman(payload[:size])
					if err != nil {
						return nil, err
					}
				}
				payload = payload[size:]
			}
		case 0xdd:
			if len(payload) != 2 {
				return nil, fmt.Errorf("%w: lossless JPEG restart header", ErrInvalid)
			}
			restart = binary.BigEndian.Uint16(payload)
		case 0xda:
			end, err := losslessJPEGEntropyEnd(stream.data, pos)
			if err != nil {
				return nil, err
			}
			mask, err := decodeLosslessJPEGScan(ctx, out, frame, payload, stream.data[pos:end], huffman, restart, covered)
			if err != nil {
				return nil, err
			}
			covered |= mask
			pos = end
		}
	}
	return nil, fmt.Errorf("%w: missing lossless JPEG end marker", ErrInvalid)
}

// losslessJPEGEntropyEnd 定位扫描末尾并检查独立扫描的首个重启序号
// 入参: data 完整码流, pos 熵编码起点
// 返回: int 后继标记起点, error 截断或重启错误
func losslessJPEGEntropyEnd(data []byte, pos int) (int, error) {
	first := true
	for pos < len(data) {
		if data[pos] != 0xff {
			pos++
			continue
		}
		start := pos
		for pos < len(data) && data[pos] == 0xff {
			pos++
		}
		if pos == len(data) {
			break
		}
		marker := data[pos]
		if marker != 0 && (marker < 0xd0 || marker > 0xd7) {
			return start, nil
		}
		if marker != 0 {
			if first && marker != 0xd0 {
				return 0, fmt.Errorf("%w: lossless JPEG first restart sequence", ErrInvalid)
			}
			first = false
		}
		pos++
	}
	return 0, fmt.Errorf("%w: lossless JPEG entropy end", ErrInvalid)
}

// decodeLosslessJPEGScan 校验当前扫描的分量和码表，只更新对应颜色通道
// 入参: ctx 取消上下文, out 目标图像, frame 帧定义, scan 扫描定义, data 熵编码, huffman 当前码表, restart 重启间隔, covered 已解码分量
// 返回: uint8 本次分量标记, error 参数、重复分量、熵编码或取消错误
func decodeLosslessJPEGScan(ctx context.Context, out *rasterImage, frame, scan, data []byte, huffman [4]losslessHuffman, restart uint16, covered uint8) (uint8, error) {
	if err := checkContext(ctx); err != nil {
		return 0, err
	}
	if out == nil || len(scan) < 4 || scan[0] == 0 || int(scan[0]) > out.channels || len(scan) != 4+2*int(scan[0]) {
		return 0, fmt.Errorf("%w: lossless JPEG scan size", ErrInvalid)
	}
	predictor, point := uint32(scan[len(scan)-3]), uint32(scan[len(scan)-1])
	if predictor < 1 || predictor > 7 || scan[len(scan)-2] != 0 || point >= uint32(frame[0]) {
		return 0, fmt.Errorf("%w: lossless JPEG prediction parameters", ErrInvalid)
	}
	if restart != 0 && int(restart)%out.bounds().Dx() != 0 {
		return 0, fmt.Errorf("%w: lossless JPEG restart interval", ErrInvalid)
	}
	l := tiffLegacyJPEG{channels: int(scan[0]), lossless: true, bits: uint32(frame[0]), restart: restart}
	var components [4]int
	var mask uint8
	for index := range l.channels {
		identity, selector := scan[1+index*2], scan[2+index*2]
		component := -1
		for c := range out.channels {
			if frame[6+c*3] == identity {
				component = c
				break
			}
		}
		if component < 0 || (covered|mask)&(1<<component) != 0 || selector&15 != 0 || selector>>4 > 3 || huffman[selector>>4].symbols == nil {
			return 0, fmt.Errorf("%w: lossless JPEG scan component", ErrInvalid)
		}
		mask |= 1 << component
		components[index] = component
		l.huffman[index] = huffman[selector>>4]
		l.scanOrder[index] = byte(index)
		l.predictor[index], l.point[index] = predictor, point
	}
	if err := l.losslessBlockDecode(ctx, out, data, out.bounds(), 1, components[:l.channels]); err != nil {
		return 0, err
	}
	return mask, nil
}

// readLosslessHuffman 校验规范霍夫曼码及差值类别，拒绝全一编码和不完整定义
// 入参: data 十六项码长计数及类别符号
// 返回: losslessHuffman 只读解码表, error 码表错误
func readLosslessHuffman(data []byte) (losslessHuffman, error) {
	var h losslessHuffman
	if len(data) < 17 {
		return h, fmt.Errorf("%w: lossless JPEG Huffman size", ErrInvalid)
	}
	code, index := uint32(0), 0
	for i, count := range data[:16] {
		h.first[i], h.count[i], h.index[i] = code, uint32(count), index
		code += uint32(count)
		index += int(count)
		if code >= 1<<uint(i+1) {
			return h, fmt.Errorf("%w: lossless JPEG Huffman code space", ErrInvalid)
		}
		code <<= 1
	}
	if index == 0 || index > 17 || len(data) != 16+index {
		return h, fmt.Errorf("%w: lossless JPEG Huffman symbols", ErrInvalid)
	}
	var seen [17]bool
	for _, symbol := range data[16:] {
		if symbol > 16 || seen[symbol] {
			return h, fmt.Errorf("%w: lossless JPEG difference category", ErrInvalid)
		}
		seen[symbol] = true
	}
	h.symbols = data[16:]
	return h, nil
}

// losslessPrediction 用完整有符号整数计算七种空间预测，右移采用算术右移
// 入参: selection 预测编号, left 左邻样本, above 上邻样本, diagonal 左上样本
// 返回: int 预测值，不裁剪到输入精度
func losslessPrediction(selection uint32, left, above, diagonal int) int {
	switch selection {
	case 1:
		return left
	case 2:
		return above
	case 3:
		return diagonal
	case 4:
		return left + above - diagonal
	case 5:
		return left + ((above - diagonal) >> 1)
	case 6:
		return above + ((left - diagonal) >> 1)
	default:
		return (left + above) >> 1
	}
}

// ImageInfo 仅解析PNG、JPEG、TIFF或JPEG XR文件头返回尺寸、分辨率、色彩空间、位深、方向与ICC/CICP标记，完全不解码像素
// 入参: ctx 取消Context，nil采用Background, part 图像部件包根URI
// 返回: *ImageInfo 轻量图像头元数据, error 状态、媒体类型、文件头、预算或取消错误
func (r *Reader) ImageInfo(ctx context.Context, part string) (*ImageInfo, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	canonical, err := opcPartName(part)
	if err != nil {
		return nil, err
	}
	media, err := r.pkg.contentType(canonical)
	if err != nil {
		return nil, &PartError{Part: canonical, Err: err}
	}
	key := strings.ToLower(canonical)
	switch strings.ToLower(media) {
	case "image/png":
		stream, err := r.pkg.openPartStream(ctx, key, PartReadOptions{MaxBytes: r.limits.MaxPartBytes})
		if err != nil {
			return nil, &PartError{Part: canonical, Err: err}
		}
		defer stream.Close()
		info, err := readPNGImageInfoWithWarning(ctx, stream, canonical, media, r.limits.MaxPartBytes, r.warning)
		if err != nil {
			return nil, &PartError{Part: canonical, Err: err}
		}
		return info, nil
	case "image/jpeg":
		stream, err := r.pkg.openPartStream(ctx, key, PartReadOptions{MaxBytes: r.limits.MaxPartBytes})
		if err != nil {
			return nil, &PartError{Part: canonical, Err: err}
		}
		defer stream.Close()
		info, err := readJPEGImageInfoWithWarning(ctx, stream, canonical, media, r.limits.MaxPartBytes, r.warning)
		if err != nil {
			return nil, &PartError{Part: canonical, Err: err}
		}
		return info, nil
	case "image/tiff":
		info, err := r.readImageInfoStream(ctx, key, canonical,
			func(ra io.ReaderAt, size int64) (*ImageInfo, error) {
				return readTIFFImageInfoAtWithWarning(ctx, ra, size, canonical, media, r.warning)
			},
			func(data []byte) (*ImageInfo, error) {
				return readTIFFImageInfoWithWarning(data, canonical, media, r.warning)
			},
		)
		if err != nil {
			return nil, &PartError{Part: canonical, Err: err}
		}
		return info, nil
	case "image/vnd.ms-photo":
		info, err := r.readImageInfoStream(ctx, key, canonical,
			func(ra io.ReaderAt, size int64) (*ImageInfo, error) {
				return readJXRImageInfoAtWithWarning(ctx, ra, size, canonical, media, uint64(r.limits.MaxPartBytes), r.warning)
			},
			func(data []byte) (*ImageInfo, error) {
				return readJXRImageInfoWithWarning(ctx, data, canonical, media, uint64(r.limits.MaxPartBytes), r.warning)
			},
		)
		if err != nil {
			return nil, &PartError{Part: canonical, Err: err}
		}
		return info, nil
	default:
		return nil, &PartError{Part: canonical, Err: fmt.Errorf("%w: unexpected image content type %q", ErrInvalid, media)}
	}
}

// DecodeImageRows 按行流式解码并色彩管理导出包内图像为八位非预乘sRGB行字节
// 非隔行PNG、非JPEG非转置条带与分块TIFF及JPEG XR优先走真流式逐行转换，隔行PNG、JPEG及需转置TIFF平滑回退整帧后逐行输出
// 回调按y从0到Height-1递增接收Width*4字节行切片，缓冲在行间复用，调用方不得跨回调长期持有切片
// 入参: ctx 取消Context，nil采用Background, part 图像部件包根URI, options 图像解码选项，nil继承阅读器字节上限与默认像素上限, convert 色彩转换选项，nil继承本次有效字节上限, fn 逐行消费回调
// 返回: error 状态、参数、媒体类型、解码、色彩、回调或取消错误
func (r *Reader) DecodeImageRows(ctx context.Context, part string, options *ImageOptions, convert *ImageConvertOptions, fn func(y int, nrgba []byte) error) error {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return err
	}
	if fn == nil {
		return fmt.Errorf("%w: nil image row consumer", ErrInvalid)
	}
	if err := r.readLock(); err != nil {
		return err
	}
	imgCfg := DefaultImageOptions()
	if r.limits.MaxPartBytes > 0 {
		imgCfg.MaxBytes = r.limits.MaxPartBytes
	}
	if options != nil {
		if options.MaxBytes != 0 {
			imgCfg.MaxBytes = options.MaxBytes
		}
		if options.MaxPixels != 0 {
			imgCfg.MaxPixels = options.MaxPixels
		}
	}
	if imgCfg.MaxBytes < 1 {
		r.mu.RUnlock()
		return fmt.Errorf("%w: image byte limit", ErrInvalid)
	}
	cfg, maxConvertBytes, err := validateImageConvertOptionsWithDefault(convert, uint64(imgCfg.MaxBytes))
	if err != nil {
		r.mu.RUnlock()
		return err
	}
	canonical, err := opcPartName(part)
	if err != nil {
		r.mu.RUnlock()
		return err
	}
	media, err := r.pkg.contentType(canonical)
	if err != nil {
		r.mu.RUnlock()
		return &PartError{Part: canonical, Err: err}
	}
	if !requiredResourceMedia(requiredImage, media) {
		r.mu.RUnlock()
		return &PartError{Part: canonical, Err: fmt.Errorf("%w: unexpected image content type %q", ErrInvalid, media)}
	}
	data, err := r.pkg.readItemsContext(ctx, strings.ToLower(canonical), min(imgCfg.MaxBytes, r.limits.MaxPartBytes))
	r.mu.RUnlock()
	if err != nil {
		return &PartError{Part: canonical, Err: err}
	}
	var callbackErr error
	rowFn := func(y int, nrgba []byte) error {
		if err := fn(y, nrgba); err != nil {
			callbackErr = err
			return err
		}
		return nil
	}
	rowBudget := min(uint64(imgCfg.MaxBytes), maxConvertBytes)
	var explicitStripBudget uint64
	if convert != nil && (convert.Limits.MaxPartBytes > 0 || convert.Limits.MaxPackageBytes > 0) {
		explicitStripBudget = maxConvertBytes
	}
	collect, flush := newWarningBuffer(r.warning)
	switch strings.ToLower(media) {
	case "image/vnd.ms-photo":
		handled, jxrErr := decodeJXRImageRowsWithWarning(ctx, data, imgCfg.MaxPixels, rowBudget, cfg, canonical, collect, rowFn)
		if callbackErr != nil {
			return callbackErr
		}
		if handled || jxrErr != nil {
			if jxrErr != nil {
				return &PartError{Part: canonical, Err: jxrErr}
			}
			flush()
			return nil
		}
	case "image/png":
		handled, pngErr := decodePNGImageRowsWithWarning(ctx, data, imgCfg.MaxPixels, rowBudget, cfg, canonical, collect, rowFn)
		if callbackErr != nil {
			return callbackErr
		}
		if handled || pngErr != nil {
			if pngErr != nil {
				return &PartError{Part: canonical, Err: pngErr}
			}
			flush()
			return nil
		}
	case "image/tiff":
		handled, tiffErr := decodeTIFFImageRowsWithWarning(ctx, data, imgCfg.MaxPixels, rowBudget, explicitStripBudget, cfg, canonical, collect, rowFn)
		if callbackErr != nil {
			return callbackErr
		}
		if handled || tiffErr != nil {
			if tiffErr != nil {
				return &PartError{Part: canonical, Err: tiffErr}
			}
			flush()
			return nil
		}
	}
	source, err := decodeRasterImageWithWarning(ctx, data, media, imgCfg.MaxPixels, uint64(imgCfg.MaxBytes), canonical, collect)
	if err != nil {
		if errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
			return err
		}
		return wrapPartError(canonical, "", err)
	}
	res := &ImageResource{Part: canonical, ContentType: media, Resolution: source.dpi, Data: data, source: source, maxBytes: uint64(imgCfg.MaxBytes)}
	if err := res.exportRowsNRGBA(ctx, cfg, maxConvertBytes, rowFn); err != nil {
		if callbackErr != nil {
			return callbackErr
		}
		if errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
			return err
		}
		return wrapPartError(canonical, "", err)
	}
	flush()
	return nil
}

// Image 读取指定包内图像部件并保留源样本与内嵌ICC，不应用关联ICC颜色转换
// 读取和解码边界检查ctx取消信号及options字节与像素容量上限
// 入参: ctx 取消Context，nil采用Background, part 图像部件的包根URI, options 图像参数，nil继承阅读器字节上限与默认像素上限
// 返回: *ImageResource 独立图像数据, error 输入、解码、资源或取消错误
func (r *Reader) Image(ctx context.Context, part string, options *ImageOptions) (*ImageResource, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	return r.readImage(ctx, part, options)
}

// readImageInfoStream 使用按需前缀流探测支持随机读取的图像容器头元数据，流尺寸未知时回退整部件读取
// 入参: ctx 已规范化取消Context, key 规范化小写部件键, canonical 包根URI, readAt 按需随机读取探测回调, readData 整部件字节回退探测回调
// 返回: *ImageInfo 轻量图像头元数据, error 预算、流读取或图像头错误
func (r *Reader) readImageInfoStream(ctx context.Context, key, canonical string, readAt func(io.ReaderAt, int64) (*ImageInfo, error), readData func([]byte) (*ImageInfo, error)) (*ImageInfo, error) {
	size, sizeErr := r.pkg.partSize(key)
	if sizeErr == nil && size > uint64(r.limits.MaxPartBytes) {
		return nil, fmt.Errorf("%w: part %q exceeds byte limit", ErrLimit, canonical)
	}
	if sizeErr == nil && size > 0 && size <= uint64(math.MaxInt64) {
		stream, err := r.pkg.openPartStream(ctx, key, PartReadOptions{MaxBytes: r.limits.MaxPartBytes})
		if err != nil {
			return nil, err
		}
		defer stream.Close()
		ra := &partPrefixReaderAt{rc: stream, limit: r.limits.MaxPartBytes}
		return readAt(ra, int64(size))
	}
	data, err := r.pkg.readItemsContext(ctx, key, r.limits.MaxPartBytes)
	if err != nil {
		return nil, err
	}
	return readData(data)
}

// readImage 在调用方持有读锁时加载独立图像，供图像与缩略图读取共用预算及解码路径
// 入参: ctx 已规范化取消Context, part 图像部件名, options 字节及像素参数
// 返回: *ImageResource 独立图像, error 引用、解码或资源错误
func (r *Reader) readImage(ctx context.Context, part string, options *ImageOptions) (*ImageResource, error) {
	configuration := DefaultImageOptions()
	if r.limits.MaxPartBytes > 0 {
		configuration.MaxBytes = r.limits.MaxPartBytes
	}
	if options != nil {
		if options.MaxBytes != 0 {
			configuration.MaxBytes = options.MaxBytes
		}
		if options.MaxPixels != 0 {
			configuration.MaxPixels = options.MaxPixels
		}
	}
	if configuration.MaxBytes < 1 {
		return nil, fmt.Errorf("%w: image byte limit", ErrInvalid)
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	part, err := opcPartName(part)
	if err != nil {
		return nil, err
	}
	media, err := r.pkg.contentType(part)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	if !requiredResourceMedia(requiredImage, media) {
		return nil, &PartError{Part: part, Err: fmt.Errorf("%w: unexpected image content type %q", ErrInvalid, media)}
	}
	data, err := r.pkg.readItemsContext(ctx, strings.ToLower(part), min(configuration.MaxBytes, r.limits.MaxPartBytes))
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	collect, flush := newWarningBuffer(r.warning)
	source, err := decodeRasterImageWithWarning(ctx, data, media, configuration.MaxPixels, uint64(configuration.MaxBytes), part, collect)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	profile := source.profile
	if source.profileCompressed {
		profileLimit := configuration.MaxBytes
		if r.limits.MaxMetadataBytes > 0 {
			profileLimit = min(profileLimit, r.limits.MaxMetadataBytes)
		}
		profile, err = inflatePNGProfile(profile, profileLimit)
		if err != nil {
			return nil, &PartError{Part: part, Err: err}
		}
	} else {
		profile = bytes.Clone(profile)
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	flush()
	return &ImageResource{Part: part, ContentType: media, Resolution: source.dpi, Data: data, Profile: profile, source: source, maxBytes: uint64(configuration.MaxBytes)}, nil
}

// ReadAt 按需从底层顺序流增量读取到目标区间并拷贝，超过字节上限时返回ErrLimit
// 入参: p 目标接收切片, off 逻辑起始偏移
// 返回: int 实际读取字节数, error 越界、上限、底层读取或EOF错误
func (r *partPrefixReaderAt) ReadAt(p []byte, off int64) (int, error) {
	if off < 0 {
		return 0, fmt.Errorf("%w: negative read offset", ErrInvalid)
	}
	if len(p) == 0 {
		return 0, nil
	}
	need := off + int64(len(p))
	if need < off {
		return 0, fmt.Errorf("%w: read offset overflow", ErrLimit)
	}
	for !r.eof && int64(len(r.buf)) < need {
		if r.err != nil {
			break
		}
		cur := int64(len(r.buf))
		if cur >= r.limit {
			var probe [1]byte
			n, err := r.rc.Read(probe[:])
			if n > 0 {
				r.err = fmt.Errorf("%w: part exceeds byte limit", ErrLimit)
				return 0, r.err
			}
			if err == io.EOF {
				r.eof = true
				break
			}
			if err != nil {
				r.err = err
				return 0, err
			}
			continue
		}
		want := min(max(need-cur, 4096), r.limit-cur)
		if want > 64<<10 {
			want = 64 << 10
		}
		start := len(r.buf)
		maxBuf := min(r.limit, int64(^uint(0)>>1))
		minCap := int64(start) + want
		if minCap > maxBuf {
			r.err = fmt.Errorf("%w: part exceeds byte limit", ErrLimit)
			return 0, r.err
		}
		if cap(r.buf)-start < int(want) {
			nextCap := max(min(int64(cap(r.buf))*2, maxBuf), minCap)
			grown := make([]byte, start, int(nextCap))
			copy(grown, r.buf)
			r.buf = grown
		}
		r.buf = r.buf[:start+int(want)]
		n, err := r.rc.Read(r.buf[start:])
		r.buf = r.buf[:start+n]
		if err == io.EOF {
			r.eof = true
			break
		}
		if err != nil {
			r.err = err
			break
		}
	}
	if off >= int64(len(r.buf)) {
		if r.err != nil {
			return 0, r.err
		}
		return 0, io.EOF
	}
	copied := copy(p, r.buf[off:])
	if copied < len(p) {
		if r.err != nil {
			return copied, r.err
		}
		return copied, io.EOF
	}
	return copied, nil
}

// Bounds 返回解码图像的像素范围，空资源返回空范围
// 返回: image.Rectangle 像素范围
func (r *ImageResource) Bounds() image.Rectangle {
	if r == nil || r.source == nil {
		return image.Rectangle{}
	}
	return r.source.bounds()
}

// Channels 返回源颜色通道数，不含透明度通道，空资源返回零
// 返回: int 颜色通道数
func (r *ImageResource) Channels() int {
	if r == nil || r.source == nil {
		return 0
	}
	return imageColorChannels(r.source)
}

// Linear 报告解码样本是否采用线性色值，不对设备颜色或ICC作假定
// 返回: bool 是否为线性色值
func (r *ImageResource) Linear() bool {
	return r != nil && r.source != nil && r.source.linear
}

// MultiChannel 报告源图像是否属于N色通道，不将通道数恰为三或四的N色图像误作RGB或CMYK
// 返回: bool 是否为N色图像
func (r *ImageResource) MultiChannel() bool {
	return r != nil && r.source != nil && r.source.multiChannel
}

// ColorSpace 返回源图像的色彩空间类别，精确区分灰度、RGB、YCC、CMYK及通用多通道
// 返回: ImageColorSpace 源色彩空间，空资源返回ImageColorUnknown
func (r *ImageResource) ColorSpace() ImageColorSpace {
	if r == nil || r.source == nil {
		return ImageColorUnknown
	}
	if r.source.colorSpace != ImageColorUnknown {
		return r.source.colorSpace
	}
	if r.source.jxr != nil {
		return jxrImageColorSpace(r.source.jxr.info.ColorSpace)
	}
	if r.source.multiChannel {
		return ImageColorMultiChannel
	}
	switch imageColorChannels(r.source) {
	case 1:
		return ImageColorGray
	case 3:
		return ImageColorRGB
	case 4:
		return ImageColorCMYK
	default:
		return ImageColorMultiChannel
	}
}

// HasAlpha 报告源图像是否包含透明度通道或PNG tRNS简单透明声明
// 返回: bool 是否包含透明度通道
func (r *ImageResource) HasAlpha() bool {
	if r == nil || r.source == nil {
		return false
	}
	if r.source.hasAlpha {
		return true
	}
	if r.source.colorSpace != ImageColorUnknown {
		return false
	}
	if r.source.jxr != nil {
		return r.source.jxr.alpha
	}
	if r.source.native != nil {
		return r.source.native.alpha
	}
	switch r.source.pixels.(type) {
	case *image.NRGBA, *image.NRGBA64, *image.RGBA, *image.RGBA64, *image.NYCbCrA, *image.Alpha, *image.Alpha16:
		return true
	default:
		return false
	}
}

// BitDepth 返回源图像单颜色分量的位深，空资源返回零
// 返回: int 每分量位深
func (r *ImageResource) BitDepth() int {
	if r == nil || r.source == nil {
		return 0
	}
	if r.source.bitDepth > 0 {
		return r.source.bitDepth
	}
	if r.source.jxr != nil && len(r.source.jxr.info.Components) > 0 {
		return int(r.source.jxr.info.Components[0].Precision)
	}
	if r.source.native != nil {
		if r.source.native.floating != nil {
			return 32
		}
		return 16
	}
	if r.source.pixels == nil {
		return 0
	}
	switch r.source.pixels.(type) {
	case *image.NRGBA64, *image.RGBA64, *image.Gray16, *image.Alpha16:
		return 16
	default:
		return 8
	}
}

// IsFloating 报告源图像是否采用浮点样本编码（如16F/32F JPEG XR或SampleFormat=3 TIFF）
// 返回: bool 是否为浮点样本
func (r *ImageResource) IsFloating() bool {
	if r == nil || r.source == nil {
		return false
	}
	if r.source.floating {
		return true
	}
	if r.source.jxr != nil {
		return jxrIsFloating(r.source.jxr.info)
	}
	return r.source.native != nil && r.source.native.floating != nil
}

// Orientation 返回JPEG XR编码方向转换后的标准方向编号（1至8），JPEG与TIFF按ECMA-388忽略方向标签返回1，空资源返回0
// 解码样本与导出图像均已应用JPEG XR方向纠正，调用方可据此判断Data原始字节能否免旋转透传
// 返回: uint32 原始方向编号
func (r *ImageResource) Orientation() uint32 {
	if r == nil || r.source == nil {
		return 0
	}
	if r.source.orientation >= 1 && r.source.orientation <= 8 {
		return r.source.orientation
	}
	if r.source.jxr != nil {
		return jxrEXIFOrientation(r.source.jxr.info.Orientation)
	}
	return 1
}

// SRGB 报告源图像是否显式声明sRGB标识（如PNG sRGB块或JPEG XR sRGB颜色提示）
// 返回: bool 是否显式声明sRGB
func (r *ImageResource) SRGB() bool {
	return r != nil && r.source != nil && r.source.srgb
}

// CICP 返回源图像声明的ITU-T H.273 CICP四元组独立副本，未声明时返回nil
// 返回: *ImageCICP 独立CICP副本
func (r *ImageResource) CICP() *ImageCICP {
	if r == nil || r.source == nil || r.source.cicp == nil {
		return nil
	}
	c := r.source.cicp
	return &ImageCICP{Primaries: c.primaries, Transfer: c.transfer, Matrix: c.matrix, FullRange: c.fullRange}
}

// HDRPeakNits 返回源图像元数据声明的HDR峰值亮度（单位cd/m²），未声明时返回零
// 返回: float64 峰值亮度
func (r *ImageResource) HDRPeakNits() float64 {
	if r == nil || r.source == nil {
		return 0
	}
	return r.source.hdrPeakNits
}

// ToNRGBA 按完整色彩管理管线将已方向纠正的源图像导出为八位非预乘sRGB图像，并发安全且不修改原资源
// 支持外挂ICC覆盖、内嵌ICC、CICP、BT.2446色调映射、背景合成以及打印负片与灰度黑白模式
// 入参: ctx 取消Context，nil采用Background, opts 转换选项，nil采用默认值
// 返回: *image.NRGBA 独立八位非预乘图像, error 参数、配置、预算、转换或取消错误
func (r *ImageResource) ToNRGBA(ctx context.Context, opts *ImageConvertOptions) (*image.NRGBA, error) {
	ctx = normalizeContext(ctx)
	cfg, bounds, maxBytes, err := imageConvertValidate(ctx, r, opts, 4)
	if err != nil {
		return nil, err
	}
	out := image.NewNRGBA(bounds)
	width := bounds.Dx()
	if handled, err := r.convertJXRDisplayRows(ctx, bounds, cfg, false, func(y int) []byte {
		rowOff := (y - bounds.Min.Y) * out.Stride
		return out.Pix[rowOff : rowOff+width*4]
	}, nil); handled || err != nil {
		if err != nil {
			return nil, err
		}
		return out, nil
	}
	sampler, err := prepareImageConvertSampler(ctx, r, cfg, maxBytes)
	if err != nil {
		return nil, err
	}
	var bgLinear [3]float64
	bgAlpha := 0.0
	hasBG := cfg.Background != nil
	if hasBG {
		bgLinear, bgAlpha, _ = imageConvertBackground(cfg.Background)
	}
	var jxrCache jxrRowCache
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		rowOff := (y - bounds.Min.Y) * out.Stride
		if err := convertSamplerRowToNRGBA(ctx, sampler, &jxrCache, bounds.Min.X, y, width, false, hasBG, bgLinear, bgAlpha, cfg.Negative, cfg.ColorMode, out.Pix[rowOff:rowOff+width*4]); err != nil {
			return nil, err
		}
	}
	return out, checkContext(ctx)
}

// ToNRGBA64 按完整色彩管理管线将已方向纠正的源图像导出为十六位非预乘sRGB图像，并发安全且不修改原资源
// 入参: ctx 取消Context，nil采用Background, opts 转换选项，nil采用默认值
// 返回: *image.NRGBA64 独立十六位非预乘图像, error 参数、配置、预算、转换或取消错误
func (r *ImageResource) ToNRGBA64(ctx context.Context, opts *ImageConvertOptions) (*image.NRGBA64, error) {
	ctx = normalizeContext(ctx)
	cfg, bounds, maxBytes, err := imageConvertValidate(ctx, r, opts, 8)
	if err != nil {
		return nil, err
	}
	out := image.NewNRGBA64(bounds)
	width := bounds.Dx()
	if handled, err := r.convertJXRDisplayRows(ctx, bounds, cfg, true, func(y int) []byte {
		rowOff := (y - bounds.Min.Y) * out.Stride
		return out.Pix[rowOff : rowOff+width*8]
	}, nil); handled || err != nil {
		if err != nil {
			return nil, err
		}
		return out, nil
	}
	sampler, err := prepareImageConvertSampler(ctx, r, cfg, maxBytes)
	if err != nil {
		return nil, err
	}
	var bgLinear [3]float64
	bgAlpha := 0.0
	hasBG := cfg.Background != nil
	if hasBG {
		bgLinear, bgAlpha, _ = imageConvertBackground(cfg.Background)
	}
	var jxrCache jxrRowCache
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		rowOff := (y - bounds.Min.Y) * out.Stride
		for x := bounds.Min.X; x < bounds.Max.X; x++ {
			if (x-bounds.Min.X)&1023 == 0 {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
			}
			c, err := sampler.pixelColorWithCache(x, y, &jxrCache)
			if err != nil {
				return nil, err
			}
			lin, alpha, err := imageConvertLinearPixelWithBG(c, sampler.toneMapPeak, hasBG, bgLinear, bgAlpha, cfg.Negative, cfg.ColorMode)
			if err != nil {
				return nil, err
			}
			a16 := colorQuantize16(alpha)
			if a16 == 0 {
				continue
			}
			off := rowOff + (x-bounds.Min.X)*8
			binary.BigEndian.PutUint16(out.Pix[off:], colorQuantize16(renderLinearToSRGB(colorClamp(lin[0]))))
			binary.BigEndian.PutUint16(out.Pix[off+2:], colorQuantize16(renderLinearToSRGB(colorClamp(lin[1]))))
			binary.BigEndian.PutUint16(out.Pix[off+4:], colorQuantize16(renderLinearToSRGB(colorClamp(lin[2]))))
			binary.BigEndian.PutUint16(out.Pix[off+6:], a16)
		}
	}
	return out, checkContext(ctx)
}

// ToCMYK 将已方向纠正的源图像导出为八位CMYK图像，并发安全且不修改原资源
// 当源为CMYK且无外挂非CMYK配置、未启用反相及灰度单色模式时直接无损导出并附带对应CMYK ICC副本，否则经sRGB换算并返回nil配置
// 未指定Background时全透明像素输出CMYK零值（0,0,0,0），指定Background时按透明度合成背景色
// 入参: ctx 取消Context，nil采用Background, opts 转换选项，nil采用默认值
// 返回: *image.CMYK 独立八位CMYK图像, []byte 对应CMYK ICC副本或nil, error 参数、配置、预算、转换或取消错误
func (r *ImageResource) ToCMYK(ctx context.Context, opts *ImageConvertOptions) (*image.CMYK, []byte, error) {
	ctx = normalizeContext(ctx)
	cfg, bounds, maxBytes, err := imageConvertValidate(ctx, r, opts, 4)
	if err != nil {
		return nil, nil, err
	}
	direct := r.ColorSpace() == ImageColorCMYK && !cfg.Negative && cfg.ColorMode != PrintColorGrayscale && cfg.ColorMode != PrintColorMonochrome
	var directProfile []byte
	if direct {
		profileBytes := cfg.Profile
		profileLabel := "associated"
		if len(profileBytes) == 0 {
			embedded, err := imageEmbeddedProfileBytes(r.source, maxBytes)
			if err != nil {
				return nil, nil, err
			}
			profileBytes = embedded
			profileLabel = "embedded"
		}
		if len(profileBytes) > 0 {
			parsed, err := parseICCProfile(profileBytes)
			if err != nil {
				return nil, nil, err
			}
			compatible, err := imageICCCompatible(r.source, parsed)
			if err != nil {
				return nil, nil, err
			}
			if !compatible {
				return nil, nil, fmt.Errorf("%w: %s image profile channels", ErrInvalid, profileLabel)
			}
			if parsed.space == "CMYK" && parsed.class != "nmcl" {
				directProfile = bytes.Clone(profileBytes)
			} else {
				direct = false
			}
		}
	}
	if direct {
		out, err := exportDirectCMYK(ctx, r.source, bounds, cfg.Background)
		if err != nil {
			return nil, nil, err
		}
		return out, directProfile, nil
	}
	sampler, err := prepareImageConvertSampler(ctx, r, cfg, maxBytes)
	if err != nil {
		return nil, nil, err
	}
	var bgLinear [3]float64
	bgAlpha := 0.0
	hasBG := cfg.Background != nil
	if hasBG {
		bgLinear, bgAlpha, _ = imageConvertBackground(cfg.Background)
	}
	out := image.NewCMYK(bounds)
	var jxrCache jxrRowCache
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		if err := checkContext(ctx); err != nil {
			return nil, nil, err
		}
		rowOff := (y - bounds.Min.Y) * out.Stride
		for x := bounds.Min.X; x < bounds.Max.X; x++ {
			if (x-bounds.Min.X)&1023 == 0 {
				if err := checkContext(ctx); err != nil {
					return nil, nil, err
				}
			}
			c, err := sampler.pixelColorWithCache(x, y, &jxrCache)
			if err != nil {
				return nil, nil, err
			}
			lin, alpha, err := imageConvertLinearPixelWithBG(c, sampler.toneMapPeak, hasBG, bgLinear, bgAlpha, cfg.Negative, cfg.ColorMode)
			if err != nil {
				return nil, nil, err
			}
			if colorQuantize8(alpha) == 0 {
				continue
			}
			r8 := colorQuantize8(renderLinearToSRGB(colorClamp(lin[0])))
			g8 := colorQuantize8(renderLinearToSRGB(colorClamp(lin[1])))
			b8 := colorQuantize8(renderLinearToSRGB(colorClamp(lin[2])))
			cv, mv, yv, kv := color.RGBToCMYK(r8, g8, b8)
			off := rowOff + (x-bounds.Min.X)*4
			out.Pix[off], out.Pix[off+1], out.Pix[off+2], out.Pix[off+3] = cv, mv, yv, kv
		}
	}
	return out, nil, checkContext(ctx)
}

// ToGray 按完整色彩管理管线与BT.709亮度规则导出已方向纠正的八位灰度图像，并发安全且不修改原资源
// 支持原生单通道灰度、外挂与内嵌ICC、CICP、BT.2446色调映射、背景合成、负片反相及黑白单色阈值模式
// 入参: ctx 取消Context，nil采用Background, opts 转换选项，nil采用默认值
// 返回: *image.Gray 独立八位灰度图像, error 参数、配置、预算、转换或取消错误
func (r *ImageResource) ToGray(ctx context.Context, opts *ImageConvertOptions) (*image.Gray, error) {
	ctx = normalizeContext(ctx)
	cfg, bounds, maxBytes, err := imageConvertValidate(ctx, r, opts, 1)
	if err != nil {
		return nil, err
	}
	sampler, err := prepareImageConvertSampler(ctx, r, cfg, maxBytes)
	if err != nil {
		return nil, err
	}
	var bgLinear [3]float64
	bgAlpha := 0.0
	hasBG := cfg.Background != nil
	if hasBG {
		bgLinear, bgAlpha, _ = imageConvertBackground(cfg.Background)
	}
	out := image.NewGray(bounds)
	var jxrCache jxrRowCache
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		rowOff := (y - bounds.Min.Y) * out.Stride
		for x := bounds.Min.X; x < bounds.Max.X; x++ {
			if (x-bounds.Min.X)&1023 == 0 {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
			}
			c, err := sampler.pixelColorWithCache(x, y, &jxrCache)
			if err != nil {
				return nil, err
			}
			lin, alpha, err := imageConvertLinearPixelWithBG(c, sampler.toneMapPeak, hasBG, bgLinear, bgAlpha, cfg.Negative, cfg.ColorMode)
			if err != nil {
				return nil, err
			}
			if colorQuantize8(alpha) == 0 {
				continue
			}
			lum := colorClamp(0.2126*lin[0] + 0.7152*lin[1] + 0.0722*lin[2])
			out.Pix[rowOff+x-bounds.Min.X] = colorQuantize8(renderLinearToSRGB(lum))
		}
	}
	return out, checkContext(ctx)
}

// AlphaMask 独立导出已方向纠正源图像的八位透明度蒙版，无透明度通道时全图填充255
// 入参: ctx 取消Context，nil采用Background
// 返回: *image.Gray 独立八位Alpha通道图像, error 空资源、预算、读取或取消错误
func (r *ImageResource) AlphaMask(ctx context.Context) (*image.Gray, error) {
	ctx = normalizeContext(ctx)
	_, bounds, _, err := imageConvertValidate(ctx, r, nil, 1)
	if err != nil {
		return nil, err
	}
	mask := image.NewGray(bounds)
	width := bounds.Dx()
	if !r.HasAlpha() {
		for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
			rowOff := (y - bounds.Min.Y) * mask.Stride
			for x := range width {
				mask.Pix[rowOff+x] = 255
			}
		}
		return mask, checkContext(ctx)
	}
	source := r.source
	if source.jxr != nil {
		alphaRow := make([]float64, width)
		for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
			if err := source.jxr.readAlphaRow(y, alphaRow); err != nil {
				return nil, err
			}
			rowOff := (y - bounds.Min.Y) * mask.Stride
			for x := range width {
				mask.Pix[rowOff+x] = colorQuantize8(alphaRow[x])
			}
		}
		return mask, checkContext(ctx)
	}
	if native := source.native; native != nil {
		stride := native.channels + 1
		for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
			rowOff := (y - bounds.Min.Y) * mask.Stride
			for x := bounds.Min.X; x < bounds.Max.X; x++ {
				at := ((y-native.bounds.Min.Y)*native.bounds.Dx() + x - native.bounds.Min.X) * stride
				if native.floating != nil {
					v := native.floating[at+native.channels]
					if !finite1(v) {
						return nil, fmt.Errorf("%w: non-finite alpha sample", ErrUnsupported)
					}
					mask.Pix[rowOff+x-bounds.Min.X] = colorQuantize8(colorClamp(v))
				} else {
					mask.Pix[rowOff+x-bounds.Min.X] = colorQuantize8(float64(native.values[at+native.channels]) / 65535)
				}
			}
		}
		return mask, checkContext(ctx)
	}
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		rowOff := (y - bounds.Min.Y) * mask.Stride
		for x := bounds.Min.X; x < bounds.Max.X; x++ {
			px := imagePixel(source.pixels, x, y)
			mask.Pix[rowOff+x-bounds.Min.X] = colorQuantize8(float64(px.A) / 65535)
		}
	}
	return mask, checkContext(ctx)
}

// Pixels 返回已有标准图像表示，不转换原生多通道或浮点样本，也不应用ICC
// 返回图像归属当前资源独占，修改其可变像素会影响后续Sample结果
// 返回: image.Image 解码图像, error 需经Sample读取原生分量时返回ErrUnsupported
func (r *ImageResource) Pixels() (image.Image, error) {
	if r == nil || r.source == nil {
		return nil, fmt.Errorf("%w: empty image resource", ErrInvalid)
	}
	if r.source.pixels == nil {
		return nil, fmt.Errorf("%w: image requires native component access", ErrUnsupported)
	}
	return r.source.pixels, nil
}

// Sample 将解码后的非预乘源颜色分量写入调用方缓冲区，不进行ICC或RGB显示转换
// 整数分量归一到0至1，浮点分量保留扩展范围；多出的缓冲区位置保持不变
// 入参: x 像素横坐标, y 像素纵坐标, components 至少容纳Channels个分量的缓冲区
// 返回: float64 透明度，未含透明度时为1, error 空资源、越界或缓冲区错误
func (r *ImageResource) Sample(x, y int, components []float64) (float64, error) {
	if r == nil || r.source == nil || !image.Pt(x, y).In(r.Bounds()) || len(components) < r.Channels() {
		return 0, fmt.Errorf("%w: image sample coordinates or buffer", ErrInvalid)
	}
	source := r.source
	if source.jxr != nil {
		return source.jxr.sample(nil, x, y, components)
	}
	if native := source.native; native != nil {
		stride := native.channels
		if native.alpha {
			stride++
		}
		start := ((y-native.bounds.Min.Y)*native.bounds.Dx() + x - native.bounds.Min.X) * stride
		alpha := 1.0
		if native.floating != nil {
			copy(components, native.floating[start:start+native.channels])
			if native.alpha {
				alpha = native.floating[start+native.channels]
			}
		} else {
			for channel, value := range native.values[start : start+native.channels] {
				components[channel] = float64(value) / 65535
			}
			if native.alpha {
				alpha = float64(native.values[start+native.channels]) / 65535
			}
		}
		return alpha, nil
	}
	if pixels, ok := source.pixels.(*image.CMYK); ok {
		value := pixels.CMYKAt(x, y)
		components[0], components[1], components[2], components[3] = float64(value.C)/255, float64(value.M)/255, float64(value.Y)/255, float64(value.K)/255
		return 1, nil
	}
	value := imagePixel(source.pixels, x, y)
	components[0] = float64(value.R) / 65535
	if r.Channels() == 3 {
		components[1], components[2] = float64(value.G)/65535, float64(value.B)/65535
	}
	return float64(value.A) / 65535, nil
}

// convertJXRDisplayRows 使用JXRGo原生色彩转换器逐行导出八位或十六位NRGBA行，不适用时返回false由上层回退
// 入参: ctx 已规范化取消Context, bounds 图像范围, cfg 已校验转换选项, wide 是否导出十六位NRGBA64, rowDst 返回第y行目标写入切片的回调, onRow 单行写完后的可选回调
// 返回: bool 是否已由JXRGo原生路径完成转换, error 转换、回调或取消错误
func (r *ImageResource) convertJXRDisplayRows(ctx context.Context, bounds image.Rectangle, cfg ImageConvertOptions, wide bool, rowDst func(y int) []byte, onRow func(y int, row []byte) error) (bool, error) {
	if r.source.jxr == nil {
		return false, nil
	}
	jxr := r.source.jxr
	if jxr.direct != nil {
		if wide || len(cfg.Profile) > 0 || cfg.Background != nil || cfg.Negative || cfg.ColorMode != PrintColorOriginal {
			return false, nil
		}
		width := bounds.Dx()
		switch img := jxr.direct.(type) {
		case *image.RGBA:
			for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
				if err := checkContext(ctx); err != nil {
					return true, err
				}
				dstRow := rowDst(y)
				srcOff := (y-img.Rect.Min.Y)*img.Stride + (bounds.Min.X-img.Rect.Min.X)*4
				copy(dstRow[:width*4], img.Pix[srcOff:srcOff+width*4])
				if onRow != nil {
					if err := onRow(y-bounds.Min.Y, dstRow); err != nil {
						return true, err
					}
				}
			}
			return true, checkContext(ctx)
		case *image.NRGBA:
			for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
				if err := checkContext(ctx); err != nil {
					return true, err
				}
				dstRow := rowDst(y)
				srcOff := (y-img.Rect.Min.Y)*img.Stride + (bounds.Min.X-img.Rect.Min.X)*4
				copy(dstRow[:width*4], img.Pix[srcOff:srcOff+width*4])
				if jxr.alpha {
					zeroTransparentNRGBARow(dstRow[:width*4])
				}
				if onRow != nil {
					if err := onRow(y-bounds.Min.Y, dstRow); err != nil {
						return true, err
					}
				}
			}
			return true, checkContext(ctx)
		case *image.Gray:
			for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
				if err := checkContext(ctx); err != nil {
					return true, err
				}
				dstRow := rowDst(y)
				srcOff := (y-img.Rect.Min.Y)*img.Stride + (bounds.Min.X - img.Rect.Min.X)
				srcRow := img.Pix[srcOff : srcOff+width]
				for x, v := range srcRow {
					off := x * 4
					dstRow[off], dstRow[off+1], dstRow[off+2], dstRow[off+3] = v, v, v, 255
				}
				if onRow != nil {
					if err := onRow(y-bounds.Min.Y, dstRow); err != nil {
						return true, err
					}
				}
			}
			return true, checkContext(ctx)
		}
		return false, nil
	}
	conv, usable, err := jxrDisplayConverter(ctx, jxr.info, cfg, jxr.limits)
	if err != nil || !usable {
		return false, err
	}
	width := bounds.Dx()
	toneMapPeak := jxrExtraToneMapPeak(jxr.info, cfg)
	hasBG := cfg.Background != nil
	var bgLinear [3]float64
	bgAlpha := 0.0
	if hasBG {
		bgLinear, bgAlpha, _ = imageConvertBackground(cfg.Background)
	}
	fast := !hasBG && !cfg.Negative && cfg.ColorMode == PrintColorOriginal && toneMapPeak == 0
	var linRow []float64
	if !fast {
		linRow = make([]float64, width*4)
	}
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		if err := checkContext(ctx); err != nil {
			return true, err
		}
		dstRow := rowDst(y)
		if fast {
			if wide {
				if err := conv.ConvertRowNRGBA64(ctx, jxr.raster, y, dstRow); err != nil {
					return true, jxrImageError(err)
				}
				if jxr.alpha {
					zeroTransparentNRGBA64Row(dstRow)
				}
			} else {
				if err := conv.ConvertRowNRGBA(ctx, jxr.raster, y, dstRow); err != nil {
					return true, jxrImageError(err)
				}
				if jxr.alpha {
					zeroTransparentNRGBARow(dstRow)
				}
			}
		} else {
			if err := conv.ConvertRowLinear(ctx, jxr.raster, y, linRow); err != nil {
				return true, jxrImageError(err)
			}
			if wide {
				err = finishLinearRowToNRGBA64(linRow, width, toneMapPeak, hasBG, bgLinear, bgAlpha, cfg.Negative, cfg.ColorMode, dstRow)
			} else {
				err = finishLinearRowToNRGBA(linRow, width, toneMapPeak, hasBG, bgLinear, bgAlpha, cfg.Negative, cfg.ColorMode, dstRow)
			}
			if err != nil {
				return true, err
			}
		}
		if onRow != nil {
			if err := onRow(y-bounds.Min.Y, dstRow); err != nil {
				return true, err
			}
		}
	}
	return true, checkContext(ctx)
}

// exportRowsNRGBA 使用单行缓冲将已解码图像逐行色彩管理后回调给调用方，无需分配整帧NRGBA输出
// 入参: ctx 已规范化取消Context, cfg 已校验转换选项, maxBytes 内存字节预算, fn 逐行回调
// 返回: error 采样、转换、回调或取消错误
func (r *ImageResource) exportRowsNRGBA(ctx context.Context, cfg ImageConvertOptions, maxBytes uint64, fn func(y int, nrgba []byte) error) error {
	bounds := r.source.bounds()
	width := bounds.Dx()
	rowBuf := make([]byte, width*4)
	if handled, err := r.convertJXRDisplayRows(ctx, bounds, cfg, false, func(int) []byte { return rowBuf }, fn); handled || err != nil {
		return err
	}
	var bgLinear [3]float64
	bgAlpha := 0.0
	hasBG := cfg.Background != nil
	if hasBG {
		bgLinear, bgAlpha, _ = imageConvertBackground(cfg.Background)
	}
	sampler, err := prepareImageConvertSampler(ctx, r, cfg, maxBytes)
	if err != nil {
		return err
	}
	var jxrCache jxrRowCache
	for y := bounds.Min.Y; y < bounds.Max.Y; y++ {
		if err := checkContext(ctx); err != nil {
			return err
		}
		if err := convertSamplerRowToNRGBA(ctx, sampler, &jxrCache, bounds.Min.X, y, width, false, hasBG, bgLinear, bgAlpha, cfg.Negative, cfg.ColorMode, rowBuf); err != nil {
			return err
		}
		if err := fn(y-bounds.Min.Y, rowBuf); err != nil {
			return err
		}
	}
	return checkContext(ctx)
}

// String 返回图像源色彩空间的可读名称
// 返回: string 色彩空间名称
func (s ImageColorSpace) String() string {
	switch s {
	case ImageColorUnknown:
		return "Unknown"
	case ImageColorGray:
		return "Gray"
	case ImageColorRGB:
		return "RGB"
	case ImageColorYCC:
		return "YCC"
	case ImageColorCMYK:
		return "CMYK"
	case ImageColorMultiChannel:
		return "MultiChannel"
	default:
		return fmt.Sprintf("ImageColorSpace(%d)", s)
	}
}

// RecompressImages 重压缩包内PNG、JPEG、TIFF与JPEG XR标准图像资源并仅提交体积更小的候选，不改变部件URI和页面引用
// 无损模式执行同格式最佳无损重压缩并保留像素、物理分辨率与安全元数据；有损模式按Quality与MaxDPI降采样并按透明通道编码为JPEG或紧凑PNG，媒体类型变更时同步更新内容类型覆盖声明
// 未支持的特殊特性或受保护资源原样保留并记入结果，保留原包签名且不自动重签
// 入参: ctx 取消Context，nil采用Background, options 优化参数，nil采用包上限与无损模式
// 返回: []ResourceOptimization 按部件名排列的图像结果，失败为nil, error 结构、扫描、许可或取消错误
func (p *Package) RecompressImages(ctx context.Context, options *OptimizationOptions) ([]ResourceOptimization, error) {
	ctx = normalizeContext(ctx)
	if err := p.lock(); err != nil {
		return nil, err
	}
	defer p.mu.Unlock()
	configuration := OptimizationOptions{MaxBytes: p.limits.MaxPackageBytes, MaxWork: p.limits.MaxXMLNodes}
	if options != nil {
		if options.MaxBytes != 0 {
			configuration.MaxBytes = options.MaxBytes
		}
		if options.MaxWork != 0 {
			configuration.MaxWork = options.MaxWork
		}
		configuration.Lossy = options.Lossy
		configuration.Quality = options.Quality
		configuration.MaxDPI = options.MaxDPI
	}
	if configuration.MaxBytes < 1 || configuration.MaxWork < 1 || configuration.Quality < 0 || configuration.Quality > 100 || !finite1(configuration.MaxDPI) || configuration.MaxDPI < 0 {
		return nil, fmt.Errorf("%w: image recompression limits", ErrInvalid)
	}
	quality := configuration.Quality
	if quality == 0 {
		quality = defaultLossyImageQuality
	}
	collect, flush := newWarningBuffer(p.warning)
	snap := p.snapshot()
	snap.warning = collect
	r, err := snap.reader(ctx)
	if err != nil {
		return nil, err
	}
	defer r.Close()
	budget := resourceMergeBudget{bytes: configuration.MaxBytes, work: configuration.MaxWork, seen: make(map[string]bool), context: ctx}
	var displayReqs map[string]*imageDisplayRequirement
	if configuration.Lossy {
		displayReqs, err = collectImageDisplayRequirements(ctx, r, p, &budget)
		if err != nil {
			return nil, err
		}
	}
	compressor, err := zlib.NewWriterLevel(io.Discard, zlib.BestCompression)
	if err != nil {
		return nil, err
	}
	defer compressor.Close()
	buffer := make([]byte, 32<<10)
	var candidate pngCompressionSink
	var result []ResourceOptimization
	pending := make(map[string]packagePart)
	for _, key := range slices.Sorted(maps.Keys(p.parts)) {
		if err := budget.charge(1); err != nil {
			return nil, err
		}
		part := p.parts[key]
		if !requiredResourceMedia(requiredImage, part.media) {
			continue
		}
		entry := ResourceOptimization{Part: part.name, OriginalBytes: int64(len(part.data)), Bytes: int64(len(part.data))}
		if err := p.editable(part.name); err != nil {
			entry.Err = err
			result = append(result, entry)
			continue
		}
		if err := budget.part(key, len(part.data)); err != nil {
			return nil, err
		}
		var encoded []byte
		targetMedia := part.media
		if configuration.Lossy {
			encoded, targetMedia, err = recompressImageLossy(ctx, part.media, part.data, p.maxImagePixels, part.name, collect, displayReqs[key], quality, configuration.MaxDPI, &budget)
		} else {
			switch strings.ToLower(part.media) {
			case "image/png":
				encoded, err = recompressPNGWithWarning(part.data, p.maxImagePixels, part.name, collect, &budget, compressor, &candidate, buffer)
			case "image/jpeg":
				encoded, err = recompressJPEGLossless(part.data, part.name, collect, &budget)
			case "image/tiff":
				encoded, err = recompressTIFFLossless(ctx, part.data, p.maxImagePixels, part.name, collect, &budget)
			case "image/vnd.ms-photo":
				encoded, err = recompressJXRLossless(ctx, part.data, p.maxImagePixels, part.name, collect, &budget)
			}
		}
		if err != nil {
			if !errors.Is(err, ErrUnsupported) {
				return nil, &PartError{Part: part.name, Err: err}
			}
			entry.Err = &PartError{Part: part.name, Err: err}
		} else if len(encoded) != 0 && len(encoded) < len(part.data) {
			entry.Bytes, entry.Changed = int64(len(encoded)), true
			pending[key] = packagePart{name: part.name, media: targetMedia, data: encoded}
		}
		result = append(result, entry)
	}
	if len(pending) == 0 {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		flush()
		return result, nil
	}
	q := p.signingCopy()
	q.warning = collect
	for key, part := range pending {
		if err := budget.charge(1); err != nil {
			return nil, err
		}
		q.total -= int64(len(q.parts[key].data) - len(part.data))
		q.parts[key], q.dirty[key] = part, true
	}
	verified, err := q.reader(ctx)
	if err != nil {
		return nil, err
	}
	verified.Close()
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	p.parts, p.dirty, p.total = q.parts, q.dirty, q.total
	p.invalidatePartHashIndexLocked()
	flush()
	return result, nil
}

// Write 接收压缩输出，容量耗尽时放弃候选而不终止输入校验
// 入参: data 压缩字节
// 返回: int 已接收字节数, error 缓冲错误
func (s *pngCompressionSink) Write(data []byte) (int, error) {
	if !s.full {
		if _, err := s.buffer.Write(data); err != nil {
			s.full = true
		}
	}
	return len(data), nil
}

// Read 读取当前压缩载荷片段并跳过块封装，允许空IDAT块
// 入参: output 读取缓冲区
// 返回: int 已读字节数, error 流结束信息
func (r *pngCompressedReader) Read(output []byte) (int, error) {
	if len(output) == 0 {
		return 0, nil
	}
	for r.start == r.end {
		if r.next == r.limit {
			return 0, io.EOF
		}
		size := int(binary.BigEndian.Uint32(r.data[r.next:]))
		r.start, r.end = r.next+8, r.next+8+size
		r.next = r.end + 4
	}
	count := copy(output, r.data[r.start:r.end])
	r.start += count
	return count, nil
}

// ReadByte 为zlib提供精确逐字节读取，避免额外缓冲隐藏末尾未消费的数据
// 返回: byte 压缩字节, error 流结束信息
func (r *pngCompressedReader) ReadByte() (byte, error) {
	var value [1]byte
	_, err := r.Read(value[:])
	return value[0], err
}

// load 根据画刷定义位置解析图像资源，不以文件扩展名选择解码器
// 入参: brush 图像画刷
// 返回: *rasterImage 已解码图像, error 部件、解码、颜色或资源错误
func (c *sceneImageCache) load(brush *Brush) (*rasterImage, error) {
	part, err := resolvePart(brush.Part, brush.ImageSource)
	if err != nil {
		return nil, err
	}
	key := strings.ToLower(part)
	if value := c.images[key]; value != nil {
		return c.colorImage(brush, part, value)
	}
	if len(c.images) >= c.maxImages {
		return nil, fmt.Errorf("%w: render image count", ErrLimit)
	}
	if c.shared != nil && c.pkg != nil && c.pkg.beforeRead == nil && c.pkg.open == nil && c.pkg.cache == nil {
		entry, loadErr := c.shared.load(normalizeContext(c.context), c.pkg, part, key, c.pixels, c.bytes, c.pkg.warning)
		if loadErr != nil {
			return nil, loadErr
		}
		c.bytes -= entry.rawBytes
		c.pixels -= entry.pixelUnits
		c.images[key] = entry.image
		return c.colorImage(brush, part, entry.image)
	}
	size, err := c.pkg.partSize(key)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	if c.bytes < 0 || size > uint64(c.bytes) {
		return nil, &PartError{Part: part, Err: fmt.Errorf("%w: render image byte budget", ErrLimit)}
	}
	media, err := c.pkg.contentType(part)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	data, err := c.pkg.readPart(part)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	decoded, err := decodeRasterImageWithWarning(normalizeContext(c.context), data, media, c.pixels, uint64(c.bytes), part, c.pkg.warning)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	c.bytes -= int64(len(data))
	c.pixels -= decoded.pixelUnits()
	c.images[key] = decoded
	return c.colorImage(brush, part, decoded)
}

// colorImage 按关联优先、内嵌其次选择兼容ICC并构建独立颜色视图，OpenXPS缺失可用ICC时报错
// 入参: brush 图像画刷, part 图像部件, source 已解码图像
// 返回: *rasterImage 带独立颜色解释的图像视图, error 配置文件、能力或资源错误
func (c *sceneImageCache) colorImage(brush *Brush, part string, source *rasterImage) (result *rasterImage, err error) {
	if c.deferColor {
		return c.printColorImage(brush, part, source)
	}
	if err := checkContext(c.context); err != nil {
		return nil, err
	}
	if brush.ImageProfileURI == "" && (source.jxr == nil && imageCICPUsable(source.cicp) || len(source.profile) == 0) {
		return source, nil
	}
	if c.colors == nil {
		return nil, fmt.Errorf("%w: image color resource loader is unavailable", ErrUnsupported)
	}
	defer func() {
		if err != nil {
			err = &PartError{Part: part, Err: err}
		}
	}()
	var transform *iccTransform
	var associatedErr error
	if brush.ImageProfileURI != "" {
		profile, unusable, e := c.colors.profileUsability(brush.Part, brush.ImageProfileURI, c.context)
		if e != nil && !unusable {
			return nil, e
		}
		if e == nil {
			if c.format == FormatXPS {
				compatible, err := imageICCCompatible(source, profile)
				if err != nil {
					return nil, err
				}
				if !compatible {
					return defaultImageProfile(source), nil
				}
			}
			transform, e = c.colors.transform(brush.Part, brush.ImageProfileURI, imageICCIntent(profile))
			if e != nil && !colorProfileUnusable(e) {
				return nil, e
			}
		}
		if e == nil && !imageProfileCompatible(source, transform) {
			if c.format == FormatXPS {
				return defaultImageProfile(source), nil
			}
			transform = nil
			profilePart, _ := resolvePart(brush.Part, brush.ImageProfileURI)
			e = &PartError{Part: profilePart, Err: fmt.Errorf("%w: associated image profile channels", ErrInvalid)}
		}
		associatedErr = e
		if c.format == FormatXPS && e != nil {
			return nil, e
		}
	}
	if transform == nil && (source.jxr != nil || !imageCICPUsable(source.cicp)) && len(source.profile) != 0 {
		transform, err = c.colors.embedded(part, source.profile, source.profileCompressed)
		if e := checkContext(c.context); e != nil {
			return nil, e
		}
		if err != nil {
			if !colorProfileUnusable(err) {
				return nil, err
			}
			return nil, errors.Join(associatedErr, err)
		}
		if !imageProfileCompatible(source, transform) {
			if c.format == FormatXPS {
				return defaultImageProfile(source), nil
			}
			return nil, errors.Join(associatedErr, fmt.Errorf("%w: embedded image profile channels", ErrInvalid))
		}
	}
	if transform == nil {
		return nil, associatedErr
	}
	if err := checkContext(c.context); err != nil {
		return nil, err
	}
	value := *source
	value.transform = transform
	return &value, nil
}

// bounds 取得标准图像或设备分量图像的范围，不构造虚假的RGB像素
// 返回: image.Rectangle 源图像范围，缺少图像时为空
func (source *rasterImage) bounds() image.Rectangle {
	if source.jxr != nil {
		return source.jxr.bounds
	}
	if source.native != nil {
		return source.native.bounds
	}
	if source.pixels != nil {
		return source.pixels.Bounds()
	}
	return image.Rectangle{}
}

// pixelUnits 计算图像占用的RGBA64容量，向上折算多通道及透明度存储
// 返回: uint64 本次绘制的解码容量计费
func (source *rasterImage) pixelUnits() uint64 {
	bounds := source.bounds()
	units := uint64(bounds.Dx()) * uint64(bounds.Dy())
	if source.jxr != nil {
		return units * source.jxr.units
	}
	if source.native != nil {
		stride := source.native.channels
		if source.native.alpha {
			stride++
		}
		if source.native.floating != nil {
			units *= uint64(stride)
		} else {
			units *= uint64((stride + 3) / 4)
		}
	}
	return units
}

// consumeChunk 统一校验并吸收PNG单个非像素元数据块，供ImageInfo、元数据解析及流式逐行解码共用
// 入参: kind 已前置校验的四字节块类型, payload 块载荷字节（不含长度、类型与CRC）
// 返回: error 块顺序、长度、数值范围或组合非法错误
func (s *pngHeaderState) consumeChunk(kind string, payload []byte) error {
	size := uint64(len(payload))
	if !s.hasIHDR && kind != "IHDR" {
		return fmt.Errorf("%w: PNG header placement", ErrInvalid)
	}
	if kind != "IDAT" && s.imageSeen {
		s.idatClosed = true
	}
	switch kind {
	case "IHDR":
		if s.hasIHDR || size != 13 {
			return fmt.Errorf("%w: PNG header placement", ErrInvalid)
		}
		w := binary.BigEndian.Uint32(payload[0:4])
		h := binary.BigEndian.Uint32(payload[4:8])
		if w == 0 || h == 0 {
			return fmt.Errorf("%w: empty PNG image", ErrInvalid)
		}
		if w > rasterMaxDimension || h > rasterMaxDimension {
			return fmt.Errorf("%w: PNG image dimensions", ErrLimit)
		}
		bitDepth := int(payload[8])
		colorType := payload[9]
		compression, filter, interlace := payload[10], payload[11], payload[12]
		if compression != 0 || filter != 0 || interlace > 1 {
			return fmt.Errorf("%w: PNG header method", ErrInvalid)
		}
		validDepth := false
		switch colorType {
		case 0:
			validDepth = bitDepth == 1 || bitDepth == 2 || bitDepth == 4 || bitDepth == 8 || bitDepth == 16
			s.metadata.channels = 1
			s.metadata.colorSpace = ImageColorGray
			s.metadata.bitDepth = bitDepth
		case 2:
			validDepth = bitDepth == 8 || bitDepth == 16
			s.metadata.channels = 3
			s.metadata.colorSpace = ImageColorRGB
			s.metadata.bitDepth = bitDepth
		case 3:
			validDepth = bitDepth == 1 || bitDepth == 2 || bitDepth == 4 || bitDepth == 8
			s.metadata.channels = 3
			s.metadata.colorSpace = ImageColorRGB
			s.metadata.bitDepth = 8
		case 4:
			validDepth = bitDepth == 8 || bitDepth == 16
			s.metadata.channels = 1
			s.metadata.colorSpace = ImageColorGray
			s.metadata.bitDepth = bitDepth
			s.metadata.hasAlpha = true
		case 6:
			validDepth = bitDepth == 8 || bitDepth == 16
			s.metadata.channels = 3
			s.metadata.colorSpace = ImageColorRGB
			s.metadata.bitDepth = bitDepth
			s.metadata.hasAlpha = true
		default:
			return fmt.Errorf("%w: PNG color type %d", ErrInvalid, colorType)
		}
		if !validDepth {
			return fmt.Errorf("%w: PNG color type %d bit depth %d", ErrInvalid, colorType, bitDepth)
		}
		s.width, s.height = int(w), int(h)
		s.rawBitDepth, s.colorType, s.interlace = bitDepth, colorType, interlace
		s.hasIHDR = true
	case "PLTE":
		if s.paletteSeen || s.imageSeen || s.colorType == 0 || s.colorType == 4 || size == 0 || size%3 != 0 || size > 256*3 {
			return fmt.Errorf("%w: PNG PLTE chunk", ErrInvalid)
		}
		if s.colorType == 3 && size/3 > uint64(1)<<s.rawBitDepth {
			return fmt.Errorf("%w: PNG PLTE length", ErrInvalid)
		}
		s.paletteSeen = true
		s.palette = payload
	case "tRNS":
		if s.trnsSeen || s.imageSeen {
			return fmt.Errorf("%w: PNG tRNS placement", ErrInvalid)
		}
		switch s.colorType {
		case 0:
			if size != 2 {
				return fmt.Errorf("%w: PNG tRNS length", ErrInvalid)
			}
		case 2:
			if size != 6 {
				return fmt.Errorf("%w: PNG tRNS length", ErrInvalid)
			}
		case 3:
			if !s.paletteSeen || size == 0 || size > uint64(len(s.palette)/3) {
				return fmt.Errorf("%w: PNG tRNS length", ErrInvalid)
			}
		default:
			return fmt.Errorf("%w: PNG tRNS forbidden for color type %d", ErrInvalid, s.colorType)
		}
		s.trnsSeen = true
		s.trns = payload
		s.metadata.hasAlpha = true
	case "IDAT":
		if s.idatClosed {
			return fmt.Errorf("%w: non-contiguous PNG IDAT", ErrInvalid)
		}
		if s.colorType == 3 && !s.paletteSeen {
			return fmt.Errorf("%w: PNG missing PLTE", ErrInvalid)
		}
		s.imageSeen = true
	case "cICP":
		if s.cicpSeen || s.paletteSeen || s.imageSeen || size != 4 || payload[3] > 1 {
			return fmt.Errorf("%w: PNG cICP chunk", ErrInvalid)
		}
		s.cicpSeen = true
		s.metadata.cicp = &imageCICP{primaries: payload[0], transfer: payload[1], matrix: payload[2], fullRange: payload[3] == 1}
	case "mDCV":
		if s.mdcvSeen || s.paletteSeen || s.imageSeen || size != 24 {
			return fmt.Errorf("%w: PNG mDCV chunk", ErrInvalid)
		}
		for i := range 4 {
			cx := binary.BigEndian.Uint16(payload[i*4:])
			cy := binary.BigEndian.Uint16(payload[2+i*4:])
			if cx > 50000 || cy > 50000 || uint32(cx)+uint32(cy) > 50000 {
				return fmt.Errorf("%w: PNG mDCV chromaticity", ErrInvalid)
			}
		}
		maxLum := binary.BigEndian.Uint32(payload[16:])
		minLum := binary.BigEndian.Uint32(payload[20:])
		if minLum > maxLum || maxLum > 0 && minLum == maxLum {
			return fmt.Errorf("%w: PNG mDCV luminance", ErrInvalid)
		}
		s.mdcvSeen = true
		if maxLum > 0 {
			s.mdcvMaxNits = float64(maxLum) / 10000
		}
	case "cLLI":
		if s.clliSeen || s.paletteSeen || s.imageSeen || size != 8 {
			return fmt.Errorf("%w: PNG cLLI chunk", ErrInvalid)
		}
		maxCLL := binary.BigEndian.Uint32(payload[0:])
		maxFALL := binary.BigEndian.Uint32(payload[4:])
		if maxCLL > 0 && maxFALL > maxCLL {
			return fmt.Errorf("%w: PNG cLLI luminance", ErrInvalid)
		}
		s.clliSeen = true
		if maxCLL > 0 {
			s.clliMaxNits = float64(maxCLL) / 10000
		}
	case "pHYs":
		if s.physSeen || s.imageSeen || size != 9 || payload[8] > 1 {
			return fmt.Errorf("%w: PNG physical dimensions", ErrInvalid)
		}
		s.physSeen = true
		x, y := binary.BigEndian.Uint32(payload[0:]), binary.BigEndian.Uint32(payload[4:])
		if payload[8] == 1 {
			if x == 0 || y == 0 {
				if s.warning != nil {
					emitWarning(s.warning, Diagnostic{Part: s.part, Message: "PNG pHYs chunk has zero physical density, falling back to 96 DPI"})
					s.metadata.dpi = Point{96, 96}
					return nil
				}
				return fmt.Errorf("%w: zero PNG resolution", ErrInvalid)
			}
			s.metadata.dpi = Point{float64(x) * 0.0254, float64(y) * 0.0254}
		} else {
			s.metadata.dpi = Point{96, 96}
		}
	case "iCCP":
		if s.profileSeen || s.paletteSeen || s.imageSeen {
			return fmt.Errorf("%w: PNG profile placement", ErrInvalid)
		}
		s.profileSeen = true
		profile, err := pngICCStream(payload)
		if err != nil {
			return err
		}
		s.metadata.profile = profile
		s.metadata.profileCompressed = true
		s.metadata.srgb = false
	case "sRGB":
		if s.srgbSeen || s.paletteSeen || s.imageSeen || size != 1 || payload[0] > 3 {
			return fmt.Errorf("%w: PNG sRGB chunk", ErrInvalid)
		}
		s.srgbSeen = true
		if !s.profileSeen {
			s.metadata.srgb = true
		}
	case "gAMA", "cHRM", "sBIT":
	default:
		if kind[0]&32 == 0 && !s.allowUnknownCritical {
			return fmt.Errorf("%w: unknown critical PNG chunk %s", ErrInvalid, kind)
		}
	}
	return nil
}

// finalize 汇总PNG颜色提示优先级与HDR峰值亮度并返回最终元数据
// 返回: rasterMetadata 汇总后的PNG图像元数据
func (s *pngHeaderState) finalize() rasterMetadata {
	if s.clliMaxNits > 0 {
		s.metadata.hdrPeakNits = s.clliMaxNits
	} else if s.mdcvMaxNits > 0 {
		s.metadata.hdrPeakNits = s.mdcvMaxNits
	}
	return s.metadata
}

// consumeSegment 统一校验并吸收JPEG帧头、JFIF、Adobe、EXIF及APP2 ICC分片标记段，供ImageInfo与解码路径共用
// 入参: marker 标记字节, payload 段载荷, maxProfileBytes ICC配置字节预算上限, storeICC 是否保留ICC分片切片
// 返回: error 帧结构、分辨率、方向、ICC分片序数或预算错误
func (s *jpegHeaderState) consumeSegment(marker byte, payload []byte, maxProfileBytes int64, storeICC bool) error {
	switch {
	case marker >= 0xc0 && marker <= 0xcf && marker != 0xc4 && marker != 0xc8 && marker != 0xcc:
		if len(payload) < 6 || s.hasFrame {
			return fmt.Errorf("%w: JPEG frame metadata", ErrInvalid)
		}
		nf := int(payload[5])
		if nf == 0 || len(payload) != 6+3*nf || payload[0] == 0 {
			return fmt.Errorf("%w: JPEG frame component layout", ErrInvalid)
		}
		h := int(binary.BigEndian.Uint16(payload[1:3]))
		w := int(binary.BigEndian.Uint16(payload[3:5]))
		if w == 0 || h == 0 {
			return fmt.Errorf("%w: empty JPEG image", ErrInvalid)
		}
		if w > rasterMaxDimension || h > rasterMaxDimension {
			return fmt.Errorf("%w: JPEG image dimensions", ErrLimit)
		}
		s.width, s.height = w, h
		s.sofPayload = payload
		s.metadata.bitDepth = int(payload[0])
		s.metadata.channels = nf
		s.metadata.jpegProcess = marker
		switch nf {
		case 1:
			s.metadata.colorSpace = ImageColorGray
		case 3:
			s.metadata.colorSpace = ImageColorRGB
		case 4:
			s.metadata.colorSpace = ImageColorCMYK
		default:
			s.metadata.colorSpace = ImageColorMultiChannel
		}
		s.hasFrame = true
	case marker == 0xe0 && bytes.HasPrefix(payload, []byte("JFIF\x00")):
		if len(payload) < 14 {
			return fmt.Errorf("%w: truncated JFIF", ErrInvalid)
		}
		s.metadata.jpegJFIF = true
		unit, x, y := payload[7], binary.BigEndian.Uint16(payload[8:]), binary.BigEndian.Uint16(payload[10:])
		if unit > 2 {
			return fmt.Errorf("%w: JFIF density", ErrInvalid)
		}
		if x == 0 || y == 0 {
			if s.warning == nil {
				return fmt.Errorf("%w: JFIF density", ErrInvalid)
			}
			emitWarning(s.warning, Diagnostic{Part: s.part, Message: "JPEG JFIF header has zero pixel density, falling back to 96 DPI"})
			s.metadata.dpi = Point{96, 96}
			s.jfifAbsolute = false
		} else if unit == 0 {
			s.metadata.dpi = Point{96, 96}
			s.jfifAbsolute = false
		} else {
			factor := 1.0
			if unit == 2 {
				factor = 2.54
			}
			s.metadata.dpi = Point{float64(x) * factor, float64(y) * factor}
			s.jfifAbsolute = true
		}
	case marker == 0xee && len(payload) >= 12 && bytes.HasPrefix(payload, []byte("Adobe")):
		s.metadata.jpegAdobe = true
		s.metadata.jpegAdobeTransform = payload[11]
	case marker == 0xe1 && bytes.HasPrefix(payload, []byte("Exif\x00\x00")):
		value, present, absolute, err := exifImageMetadata(payload[6:], s.part, s.warning)
		if err != nil {
			return err
		}
		if present {
			if s.hasExif && (s.exif != value || s.exifAbsolute != absolute) {
				return fmt.Errorf("%w: conflicting EXIF resolution", ErrInvalid)
			}
			s.exif, s.hasExif, s.exifAbsolute = value, true, absolute
		}
	case marker == 0xe2 && bytes.HasPrefix(payload, []byte("ICC_PROFILE\x00")):
		if len(payload) <= 14 {
			return fmt.Errorf("%w: JPEG ICC fragment header", ErrInvalid)
		}
		index, count := int(payload[12]), int(payload[13])
		if index == 0 || count == 0 || index > count || s.profileSeen[index] || s.profileCount != 0 && s.profileCount != count {
			return fmt.Errorf("%w: JPEG ICC fragment sequence", ErrInvalid)
		}
		s.profileCount = count
		s.profileSeen[index] = true
		fragSize := int64(len(payload) - 14)
		if maxProfileBytes >= 0 && fragSize > maxProfileBytes-s.profileSize {
			return fmt.Errorf("%w: JPEG ICC byte budget", ErrLimit)
		}
		s.profileSize += fragSize
		if storeICC {
			s.profiles[index] = payload[14:]
		}
	}
	return nil
}

// embedded 复用图像内部配置文件，将其解压字节和数量纳入本次绘制的颜色预算
// 入参: part 图像部件, data 配置文件数据, compressed 是否采用PNG的zlib压缩
// 返回: *iccTransform 对应图像模型的源转换, error 封装、能力或资源错误
func (c *sceneColorCache) embedded(part string, data []byte, compressed bool) (*iccTransform, error) {
	profile, err := c.embeddedProfile(part, data, compressed)
	if err != nil {
		return nil, err
	}
	return c.profileTransform(strings.ToLower(part)+"#embedded", profile, imageICCIntent(profile))
}

// embeddedProfile 读取并缓存图像内ICC，不提前准备尚未使用的转换方向
// 入参: part 图像部件, data ICC数据, compressed 是否为zlib
// 返回: *iccProfile 完整只读profile, error 编码或预算错误
func (c *sceneColorCache) embeddedProfile(part string, data []byte, compressed bool) (*iccProfile, error) {
	key := strings.ToLower(part) + "#embedded"
	profile := c.profiles[key]
	if profile == nil {
		if err := c.profileErrors[key]; err != nil {
			return nil, err
		}
		if len(c.profiles)+len(c.profileErrors) >= c.maxProfiles || c.bytes < 0 {
			return nil, fmt.Errorf("%w: embedded image profile budget", ErrLimit)
		}
		if c.shared != nil {
			entry, loadErr := c.shared.loadEmbedded(data, compressed, c.bytes)
			if loadErr != nil {
				return nil, loadErr
			}
			c.bytes -= entry.rawBytes
			if c.sharedKeys == nil {
				c.sharedKeys = make(map[string]string)
			}
			c.sharedKeys[key] = entry.key
			if entry.profileErr != nil {
				if c.profileErrors == nil {
					c.profileErrors = make(map[string]error)
				}
				c.profileErrors[key] = entry.profileErr
				return nil, entry.profileErr
			}
			c.profiles[key] = entry.profile
			return entry.profile, nil
		}
		if compressed {
			value, err := inflatePNGProfile(data, c.bytes)
			if err != nil {
				return nil, err
			}
			data = value
		}
		if int64(len(data)) > c.bytes {
			return nil, fmt.Errorf("%w: embedded image profile byte budget", ErrLimit)
		}
		value, err := c.cacheProfile(key, data)
		if err != nil {
			return nil, err
		}
		profile = value
	}
	return profile, nil
}

// bits 读取高位优先的熵编码位，处理字节填充但不越过重启标记
// 入参: count 所需位数，范围零到十六
// 返回: uint32 读取值, error 截断或标记错误
func (b *losslessBits) bits(count uint) (uint32, error) {
	if count > 16 {
		return 0, fmt.Errorf("%w: lossless JPEG bit count", ErrInvalid)
	}
	for b.left < count {
		if b.pos >= len(b.data) {
			return 0, fmt.Errorf("%w: lossless JPEG entropy end", ErrInvalid)
		}
		value := b.data[b.pos]
		b.pos++
		if value == 0xff {
			if b.pos >= len(b.data) || b.data[b.pos] != 0 {
				return 0, fmt.Errorf("%w: lossless JPEG entropy stuffing", ErrInvalid)
			}
			b.pos++
		}
		b.word = b.word<<8 | uint32(value)
		b.left += 8
	}
	b.left -= count
	return b.word >> b.left & uint32(1<<count-1), nil
}

// difference 解码有符号模差值，十六类差值无需附加位
// 入参: h 当前分量的霍夫曼码表
// 返回: int 差值, error 类别或熵编码错误
func (b *losslessBits) difference(h *losslessHuffman) (int, error) {
	code := uint32(0)
	for length := range 16 {
		bit, err := b.bits(1)
		if err != nil {
			return 0, err
		}
		code = code<<1 | bit
		if code < h.first[length] || code-h.first[length] >= h.count[length] {
			continue
		}
		category := uint(h.symbols[h.index[length]+int(code-h.first[length])])
		if category == 16 {
			return 32768, nil
		}
		value, err := b.bits(category)
		if err != nil {
			return 0, err
		}
		if category != 0 && value < 1<<(category-1) {
			return int(value) - (1<<category - 1), nil
		}
		return int(value), nil
	}
	return 0, fmt.Errorf("%w: lossless JPEG Huffman code", ErrInvalid)
}

// align 检查熵编码段末尾的全一填充位，并移到字节边界
// 返回: error 填充错误
func (b *losslessBits) align() error {
	if b.left > 7 || b.word&uint32(1<<b.left-1) != uint32(1<<b.left-1) {
		return fmt.Errorf("%w: lossless JPEG entropy padding", ErrInvalid)
	}
	b.left = 0
	return nil
}

// restart 读取行边界的重启标记，首个编号可由外层TIFF条带的全局相位决定
// 入参: previous 前次编号，负值表示尚无编号
// 返回: int 当前编号, error 标记错误
func (b *losslessBits) restart(previous int) (int, error) {
	if err := b.align(); err != nil {
		return 0, err
	}
	if b.pos == len(b.data) || b.data[b.pos] != 0xff {
		return 0, fmt.Errorf("%w: lossless JPEG missing restart", ErrInvalid)
	}
	for b.pos < len(b.data) && b.data[b.pos] == 0xff {
		b.pos++
	}
	if b.pos == len(b.data) {
		return 0, fmt.Errorf("%w: lossless JPEG truncated restart", ErrInvalid)
	}
	marker := b.data[b.pos]
	b.pos++
	if marker < 0xd0 || marker > 0xd7 || previous >= 0 && int(marker-0xd0) != (previous+1)&7 {
		return 0, fmt.Errorf("%w: lossless JPEG restart sequence", ErrInvalid)
	}
	return int(marker - 0xd0), nil
}

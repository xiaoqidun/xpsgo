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
	"encoding/binary"
	"errors"
	"fmt"
	"image"
	"image/color"
	"maps"
	"math"
	"slices"
	"strings"

	"github.com/xiaoqidun/gfxgo"
	"github.com/xiaoqidun/jxrgo"
)

// defaultLossyImageQuality 定义有损图像重压缩未指定质量时的默认JPEG品质
const defaultLossyImageQuality = 85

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
				sx := (vpW / vbW) * math.Hypot(m.A, m.B)
				sy := (vpH / vbH) * math.Hypot(m.C, m.D)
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
	decoded, err := decodeRasterImageWithWarning(ctx, data, "image/vnd.ms-photo", maxPixels, uint64(max(1, budget.bytes)), part, collect)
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
		if errors.Is(err, jxrgo.ErrUnsupported) {
			return nil, fmt.Errorf("%w: %v", ErrUnsupported, err)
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
	if opaque {
		if err := budget.charge(1 + (dstH-1)/16); err != nil {
			return nil, err
		}
		resized, err := gfxgo.ResizeImageContext(ctx, src, dstW, dstH, gfxgo.FilterAuto)
		if err != nil {
			return nil, err
		}
		return &image.NRGBA{Pix: resized.Pix, Stride: resized.Stride, Rect: resized.Rect}, nil
	}
	sb := src.Bounds()
	srcW, srcH := sb.Dx(), sb.Dy()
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

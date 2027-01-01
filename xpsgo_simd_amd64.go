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

//go:build amd64 && !purego

package xpsgo

// simdHasAVX2 标记当前amd64平台硬件AVX2向量指令集可用状态
var simdHasAVX2 bool

// init 在amd64平台通过零依赖CPUID与XGETBV探测OS与CPU对AVX2的支持状态
func init() {
	simdHasAVX2 = cpuHasAVX2Asm()
}

// cpuHasAVX2Asm 通过CPUID与XGETBV探测当前CPU与操作系统是否支持AVX2指令集
// 返回: bool 是否支持AVX2
//
//go:noescape
func cpuHasAVX2Asm() bool

// fillRenderColorAVX2 使用AVX2内核批量填充预乘双精度颜色
// 入参: dst 目标像素首地址, c 填充颜色指针, count 像素数量
//
//go:noescape
func fillRenderColorAVX2(dst *renderColor, c *renderColor, count int)

// blendSolidRowSRGBAVX2 使用AVX2内核执行sRGB空间无掩模半透明实色行源叠合成
// 入参: dst 目标像素首地址, fg 预乘前景色指针, rem 背景保留系数(1-fg.a), count 像素数量
//
//go:noescape
func blendSolidRowSRGBAVX2(dst *renderColor, fg *renderColor, rem float64, count int)

// paintBinarySolidRowOpaqueAVX2 使用AVX2内核执行不透明实色二值掩模行写入
// 入参: dst 目标像素首地址, mask 二值覆盖掩模首地址, fg 预乘不透明前景色指针, count 像素数量
//
//go:noescape
func paintBinarySolidRowOpaqueAVX2(dst *renderColor, mask *byte, fg *renderColor, count int)

// paintBinarySolidRowBlendSRGBAVX2 使用AVX2内核执行sRGB空间半透明实色二值掩模行源叠合成
// 入参: dst 目标像素首地址, mask 二值覆盖掩模首地址, fg 预乘前景色指针, rem 背景保留系数(1-fg.a), count 像素数量
//
//go:noescape
func paintBinarySolidRowBlendSRGBAVX2(dst *renderColor, mask *byte, fg *renderColor, rem float64, count int)

// sourceOverRowSRGBAVX2 使用AVX2内核执行sRGB空间无掩模预乘源叠行合成
// 入参: dst 目标像素首地址, src 源像素首地址, count 像素数量
//
//go:noescape
func sourceOverRowSRGBAVX2(dst, src *renderColor, count int)

// sourceOverRowMaskSRGBAVX2 使用AVX2内核执行sRGB空间二值裁剪掩模预乘源叠行合成
// 入参: dst 目标像素首地址, src 源像素首地址, mask 二值裁剪掩模首地址, count 像素数量
//
//go:noescape
func sourceOverRowMaskSRGBAVX2(dst, src *renderColor, mask *byte, count int)

// downsample2x2RowAVX2 使用AVX2内核执行2x2超采样整行降采样
// 入参: out 输出降采样行首地址, pixels 子像素行首地址, stride 子像素行跨距, width 输出像素宽度
//
//go:noescape
func downsample2x2RowAVX2(out, pixels *renderColor, stride, width int)

// downsample4x4RowAVX2 使用AVX2内核执行4x4超采样整行降采样
// 入参: out 输出降采样行首地址, pixels 子像素行首地址, stride 子像素行跨距, width 输出像素宽度
//
//go:noescape
func downsample4x4RowAVX2(out, pixels *renderColor, stride, width int)

// blendSolidRowScRGBAVX2 使用AVX2内核执行ScRGB空间无掩模实色行源叠合成并检测有限性
// 入参: dst 目标像素首地址, fg 预乘前景色指针, rem 背景保留系数(1-fg.a), count 像素数量
// 返回: bool 是否全部通道保持有限
//
//go:noescape
func blendSolidRowScRGBAVX2(dst *renderColor, fg *renderColor, rem float64, count int) bool

// paintBinarySolidRowBlendScRGBAVX2 使用AVX2内核执行ScRGB空间实色二值掩模行源叠合成并检测有限性
// 入参: dst 目标像素首地址, mask 二值覆盖掩模首地址, fg 预乘前景色指针, rem 背景保留系数(1-fg.a), count 像素数量
// 返回: bool 是否全部通道保持有限
//
//go:noescape
func paintBinarySolidRowBlendScRGBAVX2(dst *renderColor, mask *byte, fg *renderColor, rem float64, count int) bool

// linearGradientSpanSRGBAVX2 使用AVX2内核执行sRGB空间无掩模线性渐变单调段插值与源叠合成
// 入参: dst 目标像素首地址, lo 段起点非预乘RGBA指针, diff 段差值RGBA指针, u0 起始局部比例, du 每像素局部步进, opacity 画刷不透明度, count 像素数量
//
//go:noescape
func linearGradientSpanSRGBAVX2(dst *renderColor, lo, diff *[4]float64, u0, du, opacity float64, count int)

// linearGradientSpanMaskSRGBAVX2 使用AVX2内核执行sRGB空间二值掩模线性渐变单调段插值与源叠合成
// 入参: dst 目标像素首地址, mask 二值覆盖掩模首地址, lo 段起点非预乘RGBA指针, diff 段差值RGBA指针, u0 起始局部比例, du 每像素局部步进, opacity 画刷不透明度, count 像素数量
//
//go:noescape
func linearGradientSpanMaskSRGBAVX2(dst *renderColor, mask *byte, lo, diff *[4]float64, u0, du, opacity float64, count int)

// downsample8x8RowAVX2 使用AVX2内核执行8x8超采样整行降采样
// 入参: out 输出降采样行首地址, pixels 子像素行首地址, stride 子像素行跨距, width 输出像素宽度
//
//go:noescape
func downsample8x8RowAVX2(out, pixels *renderColor, stride, width int)

// sourceOverRowOpacitySRGBAVX2 使用AVX2内核执行sRGB空间带不透明度调制的无掩模预乘源叠行合成
// 入参: dst 目标像素首地址, src 源像素首地址, opacity 不透明度, count 像素数量
//
//go:noescape
func sourceOverRowOpacitySRGBAVX2(dst, src *renderColor, opacity float64, count int)

// sourceOverRowOpacityMaskSRGBAVX2 使用AVX2内核执行sRGB空间带不透明度调制与二值掩模的预乘源叠行合成
// 入参: dst 目标像素首地址, src 源像素首地址, mask 二值裁剪掩模首地址, opacity 不透明度, count 像素数量
//
//go:noescape
func sourceOverRowOpacityMaskSRGBAVX2(dst, src *renderColor, mask *byte, opacity float64, count int)

// radialGradientRootsRowAVX2 使用AVX2四通道向量内核批量求径向渐变扫描行二次方程根与奇异状态
// 入参: outT 根值输出首地址, outState 状态输出首地址, p 扫描行参数指针, count 像素数量
//
//go:noescape
func radialGradientRootsRowAVX2(outT *float64, outState *uint8, p *radialRowParams, count int)

// bilinearNRGBARowSRGBAVX2 使用AVX2内核对轴对齐NRGBA单行有效列批量执行双线性插值
// 入参: dst 输出颜色首地址, row0 上源行首地址, row1 下源行首地址, srcX 源横坐标首地址, lut 八位到单位浮点查找表首地址, validMask 需采样列位图, dx 源图像宽度, ty 纵向权重, wy0 上行权重, wy1 下行权重
//
//go:noescape
func bilinearNRGBARowSRGBAVX2(dst *renderColor, row0, row1 *byte, srcX *float64, lut *float64, validMask uint32, dx int, ty, wy0, wy1 float64)

// fillRenderColor 将预乘双精度颜色填充至目标行缓冲，优先分发至AVX2内核
// 入参: dst 目标像素切片, c 填充颜色
func fillRenderColor(dst []renderColor, c renderColor) {
	if len(dst) == 0 {
		return
	}
	if simdHasAVX2 {
		fillRenderColorAVX2(&dst[0], &c, len(dst))
		return
	}
	fillRenderColorScalar(dst, c)
}

// blendSolidRowSRGB 执行sRGB空间无掩模半透明实色行源叠合成，优先分发至AVX2内核
// 入参: dst 目标像素行, fg 预乘前景色, rem 背景保留系数(1-fg.a)
func blendSolidRowSRGB(dst []renderColor, fg renderColor, rem float64) {
	if len(dst) == 0 {
		return
	}
	if simdHasAVX2 {
		blendSolidRowSRGBAVX2(&dst[0], &fg, rem, len(dst))
		return
	}
	blendSolidRowSRGBScalar(dst, fg, rem)
}

// paintBinarySolidRowOpaque 执行不透明实色二值掩模行写入，优先分发至AVX2内核
// 入参: dst 目标像素行, mask 二值覆盖掩模行, fg 预乘不透明前景色
func paintBinarySolidRowOpaque(dst []renderColor, mask []byte, fg renderColor) {
	n := len(dst)
	if n == 0 {
		return
	}
	_ = mask[n-1]
	if simdHasAVX2 {
		paintBinarySolidRowOpaqueAVX2(&dst[0], &mask[0], &fg, n)
		return
	}
	paintBinarySolidRowOpaqueScalar(dst, mask, fg)
}

// paintBinarySolidRowBlendSRGB 执行sRGB空间半透明实色二值掩模行源叠合成，优先分发至AVX2内核
// 入参: dst 目标像素行, mask 二值覆盖掩模行, fg 预乘前景色, rem 背景保留系数(1-fg.a)
func paintBinarySolidRowBlendSRGB(dst []renderColor, mask []byte, fg renderColor, rem float64) {
	n := len(dst)
	if n == 0 {
		return
	}
	_ = mask[n-1]
	if simdHasAVX2 {
		paintBinarySolidRowBlendSRGBAVX2(&dst[0], &mask[0], &fg, rem, n)
		return
	}
	paintBinarySolidRowBlendSRGBScalar(dst, mask, fg, rem)
}

// sourceOverRowSRGB 执行sRGB空间无掩模预乘源叠行合成，优先分发至AVX2内核
// 入参: dst 目标像素行, src 源像素行
func sourceOverRowSRGB(dst, src []renderColor) {
	n := len(dst)
	if n == 0 {
		return
	}
	_ = src[n-1]
	if simdHasAVX2 {
		sourceOverRowSRGBAVX2(&dst[0], &src[0], n)
		return
	}
	sourceOverRowSRGBScalar(dst, src)
}

// sourceOverRowMaskSRGB 执行sRGB空间二值裁剪掩模预乘源叠行合成，优先分发至AVX2内核
// 入参: dst 目标像素行, src 源像素行, mask 二值裁剪掩模行
func sourceOverRowMaskSRGB(dst, src []renderColor, mask []byte) {
	n := len(dst)
	if n == 0 {
		return
	}
	_ = src[n-1]
	_ = mask[n-1]
	if simdHasAVX2 {
		sourceOverRowMaskSRGBAVX2(&dst[0], &src[0], &mask[0], n)
		return
	}
	sourceOverRowMaskSRGBScalar(dst, src, mask)
}

// downsample2x2Row 执行2x2超采样整行降采样，优先分发至AVX2内核
// 入参: out 输出降采样行, pixels 当前输出行起始子像素切片, stride 子像素行跨距, width 输出像素宽度
func downsample2x2Row(out []renderColor, pixels []renderColor, stride, width int) {
	if width <= 0 {
		return
	}
	if simdHasAVX2 && stride >= width*2 && width <= len(pixels)/2 && stride <= len(pixels)-width*2 {
		_ = out[width-1]
		_ = pixels[stride+width*2-1]
		downsample2x2RowAVX2(&out[0], &pixels[0], stride, width)
		return
	}
	downsample2x2RowScalar(out, pixels, stride, width)
}

// downsample4x4Row 执行4x4超采样整行降采样，优先分发至AVX2内核
// 入参: out 输出降采样行, pixels 当前输出行起始子像素切片, stride 子像素行跨距, width 输出像素宽度
func downsample4x4Row(out []renderColor, pixels []renderColor, stride, width int) {
	if width <= 0 {
		return
	}
	if simdHasAVX2 && stride >= width*4 && width <= len(pixels)/4 && stride <= (len(pixels)-width*4)/3 {
		_ = out[width-1]
		_ = pixels[3*stride+width*4-1]
		downsample4x4RowAVX2(&out[0], &pixels[0], stride, width)
		return
	}
	downsample4x4RowScalar(out, pixels, stride, width)
}

// blendSolidRowScRGB 执行ScRGB空间无掩模实色行源叠合成并检测算术溢出，优先分发至AVX2内核
// 入参: dst 目标像素行, fg 预乘前景色, rem 背景保留系数(1-fg.a)
// 返回: bool 是否全部通道保持有限
func blendSolidRowScRGB(dst []renderColor, fg renderColor, rem float64) bool {
	if len(dst) == 0 {
		return true
	}
	if simdHasAVX2 {
		return blendSolidRowScRGBAVX2(&dst[0], &fg, rem, len(dst))
	}
	return blendSolidRowScRGBScalar(dst, fg, rem)
}

// paintBinarySolidRowBlendScRGB 执行ScRGB空间实色二值掩模行源叠合成并检测算术溢出，优先分发至AVX2内核
// 入参: dst 目标像素行, mask 二值覆盖掩模行, fg 预乘前景色, rem 背景保留系数(1-fg.a)
// 返回: bool 是否全部通道保持有限
func paintBinarySolidRowBlendScRGB(dst []renderColor, mask []byte, fg renderColor, rem float64) bool {
	n := len(dst)
	if n == 0 {
		return true
	}
	_ = mask[n-1]
	if simdHasAVX2 {
		return paintBinarySolidRowBlendScRGBAVX2(&dst[0], &mask[0], &fg, rem, n)
	}
	return paintBinarySolidRowBlendScRGBScalar(dst, mask, fg, rem)
}

// linearGradientSpanSRGB 执行sRGB空间无掩模线性渐变单调段插值与源叠合成，优先分发至AVX2内核
// 入参: dst 目标像素行, lo 段起点非预乘RGBA, diff 段差值RGBA, u0 起始局部比例, du 每像素局部步进, opacity 画刷不透明度
func linearGradientSpanSRGB(dst []renderColor, lo, diff [4]float64, u0, du, opacity float64) {
	if len(dst) == 0 {
		return
	}
	if simdHasAVX2 {
		linearGradientSpanSRGBAVX2(&dst[0], &lo, &diff, u0, du, opacity, len(dst))
		return
	}
	linearGradientSpanSRGBScalar(dst, lo, diff, u0, du, opacity)
}

// linearGradientSpanMaskSRGB 执行sRGB空间二值掩模线性渐变单调段插值与源叠合成，优先分发至AVX2内核
// 入参: dst 目标像素行, mask 二值覆盖掩模行, lo 段起点非预乘RGBA, diff 段差值RGBA, u0 起始局部比例, du 每像素局部步进, opacity 画刷不透明度
func linearGradientSpanMaskSRGB(dst []renderColor, mask []byte, lo, diff [4]float64, u0, du, opacity float64) {
	n := len(dst)
	if n == 0 {
		return
	}
	_ = mask[n-1]
	if simdHasAVX2 {
		linearGradientSpanMaskSRGBAVX2(&dst[0], &mask[0], &lo, &diff, u0, du, opacity, n)
		return
	}
	linearGradientSpanMaskSRGBScalar(dst, mask, lo, diff, u0, du, opacity)
}

// downsample8x8Row 执行8x8超采样整行降采样，优先分发至AVX2内核
// 入参: out 输出降采样行, pixels 当前输出行起始子像素切片, stride 子像素行跨距, width 输出像素宽度
func downsample8x8Row(out []renderColor, pixels []renderColor, stride, width int) {
	if width <= 0 {
		return
	}
	if simdHasAVX2 && stride >= width*8 && width <= len(pixels)/8 && stride <= (len(pixels)-width*8)/7 {
		_ = out[width-1]
		_ = pixels[7*stride+width*8-1]
		downsample8x8RowAVX2(&out[0], &pixels[0], stride, width)
		return
	}
	downsample8x8RowScalar(out, pixels, stride, width)
}

// sourceOverRowOpacitySRGB 执行sRGB空间带不透明度调制的无掩模预乘源叠行合成，优先分发至AVX2内核
// 入参: dst 目标像素行, src 源像素行, opacity 单位区间内的不透明度
func sourceOverRowOpacitySRGB(dst, src []renderColor, opacity float64) {
	n := len(dst)
	if n == 0 || opacity == 0 {
		return
	}
	_ = src[n-1]
	if simdHasAVX2 {
		sourceOverRowOpacitySRGBAVX2(&dst[0], &src[0], opacity, n)
		return
	}
	sourceOverRowOpacitySRGBScalar(dst, src, opacity)
}

// sourceOverRowOpacityMaskSRGB 执行sRGB空间带不透明度调制与二值掩模的预乘源叠行合成，优先分发至AVX2内核
// 入参: dst 目标像素行, src 源像素行, mask 二值裁剪掩模行, opacity 单位区间内的不透明度
func sourceOverRowOpacityMaskSRGB(dst, src []renderColor, mask []byte, opacity float64) {
	n := len(dst)
	if n == 0 || opacity == 0 {
		return
	}
	_ = src[n-1]
	_ = mask[n-1]
	if simdHasAVX2 {
		sourceOverRowOpacityMaskSRGBAVX2(&dst[0], &src[0], &mask[0], opacity, n)
		return
	}
	sourceOverRowOpacityMaskSRGBScalar(dst, src, mask, opacity)
}

// radialGradientRootsRow 批量计算径向渐变扫描行各像素的二次方程最小非负根与奇异状态，优先分发至AVX2内核
// 入参: outT 根值输出缓冲, outState 状态输出缓冲, p 扫描行步进与椭圆参数, count 像素数量
func radialGradientRootsRow(outT []float64, outState []uint8, p *radialRowParams, count int) {
	if count <= 0 {
		return
	}
	_ = outT[count-1]
	_ = outState[count-1]
	if simdHasAVX2 {
		radialGradientRootsRowAVX2(&outT[0], &outState[0], p, count)
		return
	}
	radialGradientRootsRowScalar(outT, outState, p, count)
}

// bilinearNRGBARowSRGB 对轴对齐NRGBA图像单行有效列批量执行双线性插值，优先分发至AVX2内核
// 入参: dst 输出颜色缓冲, row0 上源行NRGBA字节, row1 下源行NRGBA字节, srcX 各列源横坐标, validMask 需采样列位图, dx 源图像宽度, ty 纵向插值权重, wy0 上行权重, wy1 下行权重
func bilinearNRGBARowSRGB(dst []renderColor, row0, row1 []byte, srcX []float64, validMask uint32, dx int, ty, wy0, wy1 float64) {
	if validMask == 0 || dx <= 0 {
		return
	}
	if simdHasAVX2 && len(row0) >= dx*4 && len(row1) >= dx*4 {
		maxCol := 31
		for (validMask>>uint(maxCol))&1 == 0 {
			maxCol--
		}
		_ = dst[maxCol]
		_ = srcX[maxCol]
		bilinearNRGBARowSRGBAVX2(&dst[0], &row0[0], &row1[0], &srcX[0], &imageByteToUnit[0], validMask, dx, ty, wy0, wy1)
		return
	}
	bilinearNRGBARowSRGBScalar(dst, row0, row1, srcX, validMask, dx, ty, wy0, wy1)
}

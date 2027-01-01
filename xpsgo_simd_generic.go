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

//go:build (!amd64 && !arm64) || purego

package xpsgo

// fillRenderColor 将预乘双精度颜色填充至目标行缓冲
// 入参: dst 目标像素切片, c 填充颜色
func fillRenderColor(dst []renderColor, c renderColor) {
	fillRenderColorScalar(dst, c)
}

// blendSolidRowSRGB 执行sRGB空间无掩模半透明实色行源叠合成
// 入参: dst 目标像素行, fg 预乘前景色, rem 背景保留系数(1-fg.a)
func blendSolidRowSRGB(dst []renderColor, fg renderColor, rem float64) {
	blendSolidRowSRGBScalar(dst, fg, rem)
}

// paintBinarySolidRowOpaque 执行不透明实色二值掩模行写入
// 入参: dst 目标像素行, mask 二值覆盖掩模行, fg 预乘不透明前景色
func paintBinarySolidRowOpaque(dst []renderColor, mask []byte, fg renderColor) {
	paintBinarySolidRowOpaqueScalar(dst, mask, fg)
}

// paintBinarySolidRowBlendSRGB 执行sRGB空间半透明实色二值掩模行源叠合成
// 入参: dst 目标像素行, mask 二值覆盖掩模行, fg 预乘前景色, rem 背景保留系数(1-fg.a)
func paintBinarySolidRowBlendSRGB(dst []renderColor, mask []byte, fg renderColor, rem float64) {
	paintBinarySolidRowBlendSRGBScalar(dst, mask, fg, rem)
}

// sourceOverRowSRGB 执行sRGB空间无掩模预乘源叠行合成
// 入参: dst 目标像素行, src 源像素行
func sourceOverRowSRGB(dst, src []renderColor) {
	sourceOverRowSRGBScalar(dst, src)
}

// sourceOverRowMaskSRGB 执行sRGB空间二值裁剪掩模预乘源叠行合成
// 入参: dst 目标像素行, src 源像素行, mask 二值裁剪掩模行
func sourceOverRowMaskSRGB(dst, src []renderColor, mask []byte) {
	sourceOverRowMaskSRGBScalar(dst, src, mask)
}

// downsample2x2Row 执行2x2超采样整行降采样
// 入参: out 输出降采样行, pixels 当前输出行起始子像素切片, stride 子像素行跨距, width 输出像素宽度
func downsample2x2Row(out []renderColor, pixels []renderColor, stride, width int) {
	downsample2x2RowScalar(out, pixels, stride, width)
}

// downsample4x4Row 执行4x4超采样整行降采样
// 入参: out 输出降采样行, pixels 当前输出行起始子像素切片, stride 子像素行跨距, width 输出像素宽度
func downsample4x4Row(out []renderColor, pixels []renderColor, stride, width int) {
	downsample4x4RowScalar(out, pixels, stride, width)
}

// blendSolidRowScRGB 执行ScRGB空间无掩模实色行源叠合成并检测算术溢出
// 入参: dst 目标像素行, fg 预乘前景色, rem 背景保留系数(1-fg.a)
// 返回: bool 是否全部通道保持有限
func blendSolidRowScRGB(dst []renderColor, fg renderColor, rem float64) bool {
	return blendSolidRowScRGBScalar(dst, fg, rem)
}

// paintBinarySolidRowBlendScRGB 执行ScRGB空间实色二值掩模行源叠合成并检测算术溢出
// 入参: dst 目标像素行, mask 二值覆盖掩模行, fg 预乘前景色, rem 背景保留系数(1-fg.a)
// 返回: bool 是否全部通道保持有限
func paintBinarySolidRowBlendScRGB(dst []renderColor, mask []byte, fg renderColor, rem float64) bool {
	return paintBinarySolidRowBlendScRGBScalar(dst, mask, fg, rem)
}

// linearGradientSpanSRGB 执行sRGB空间无掩模线性渐变单调段插值与源叠合成
// 入参: dst 目标像素行, lo 段起点非预乘RGBA, diff 段差值RGBA, u0 起始局部比例, du 每像素局部步进, opacity 画刷不透明度
func linearGradientSpanSRGB(dst []renderColor, lo, diff [4]float64, u0, du, opacity float64) {
	linearGradientSpanSRGBScalar(dst, lo, diff, u0, du, opacity)
}

// linearGradientSpanMaskSRGB 执行sRGB空间二值掩模线性渐变单调段插值与源叠合成
// 入参: dst 目标像素行, mask 二值覆盖掩模行, lo 段起点非预乘RGBA, diff 段差值RGBA, u0 起始局部比例, du 每像素局部步进, opacity 画刷不透明度
func linearGradientSpanMaskSRGB(dst []renderColor, mask []byte, lo, diff [4]float64, u0, du, opacity float64) {
	linearGradientSpanMaskSRGBScalar(dst, mask, lo, diff, u0, du, opacity)
}

// downsample8x8Row 执行8x8超采样整行降采样
// 入参: out 输出降采样行, pixels 当前输出行起始子像素切片, stride 子像素行跨距, width 输出像素宽度
func downsample8x8Row(out []renderColor, pixels []renderColor, stride, width int) {
	downsample8x8RowScalar(out, pixels, stride, width)
}

// sourceOverRowOpacitySRGB 执行sRGB空间带不透明度调制的无掩模预乘源叠行合成
// 入参: dst 目标像素行, src 源像素行, opacity 单位区间内的不透明度
func sourceOverRowOpacitySRGB(dst, src []renderColor, opacity float64) {
	sourceOverRowOpacitySRGBScalar(dst, src, opacity)
}

// sourceOverRowOpacityMaskSRGB 执行sRGB空间带不透明度调制与二值掩模的预乘源叠行合成
// 入参: dst 目标像素行, src 源像素行, mask 二值裁剪掩模行, opacity 单位区间内的不透明度
func sourceOverRowOpacityMaskSRGB(dst, src []renderColor, mask []byte, opacity float64) {
	sourceOverRowOpacityMaskSRGBScalar(dst, src, mask, opacity)
}

// radialGradientRootsRow 批量计算径向渐变扫描行各像素的二次方程最小非负根与奇异状态
// 入参: outT 根值输出缓冲, outState 状态输出缓冲, p 扫描行步进与椭圆参数, count 像素数量
func radialGradientRootsRow(outT []float64, outState []uint8, p *radialRowParams, count int) {
	radialGradientRootsRowScalar(outT, outState, p, count)
}

// bilinearNRGBARowSRGB 对轴对齐NRGBA图像单行有效列批量执行双线性插值
// 入参: dst 输出颜色缓冲, row0 上源行NRGBA字节, row1 下源行NRGBA字节, srcX 各列源横坐标, validMask 需采样列位图, dx 源图像宽度, ty 纵向插值权重, wy0 上行权重, wy1 下行权重
func bilinearNRGBARowSRGB(dst []renderColor, row0, row1 []byte, srcX []float64, validMask uint32, dx int, ty, wy0, wy1 float64) {
	bilinearNRGBARowSRGBScalar(dst, row0, row1, srcX, validMask, dx, ty, wy0, wy1)
}

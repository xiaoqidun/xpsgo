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
	"encoding/binary"
	"math"
)

// radialRowParams 保存径向渐变单条扫描行批量求根所需的只读步进与椭圆参数
type radialRowParams struct {
	qx0 float64
	qy0 float64
	dqx float64
	dqy float64
	dx  float64
	dy  float64
	a   float64
}

// fillRenderColorScalar 使用标量实现将预乘双精度颜色填充至目标行缓冲
// 入参: dst 目标像素切片, c 填充颜色
func fillRenderColorScalar(dst []renderColor, c renderColor) {
	for i := range dst {
		dst[i] = c
	}
}

// blendSolidRowSRGBScalar 使用标量实现执行sRGB空间无掩模半透明实色行源叠合成
// 入参: dst 目标像素行, fg 预乘前景色, rem 背景保留系数(1-fg.a)
func blendSolidRowSRGBScalar(dst []renderColor, fg renderColor, rem float64) {
	for i, d := range dst {
		dst[i] = renderColor{fg.r + float64(d.r*rem), fg.g + float64(d.g*rem), fg.b + float64(d.b*rem), fg.a + float64(d.a*rem)}
	}
}

// paintBinarySolidRowOpaqueScalar 使用标量实现执行不透明实色二值掩模行写入
// 入参: dst 目标像素行, mask 二值覆盖掩模行, fg 预乘不透明前景色
func paintBinarySolidRowOpaqueScalar(dst []renderColor, mask []byte, fg renderColor) {
	width := len(dst)
	if width == 0 {
		return
	}
	_ = mask[width-1]
	col := 0
	for ; col+8 <= width; col += 8 {
		word := binary.LittleEndian.Uint64(mask[col:])
		if word == 0 {
			continue
		}
		if word == 0xFFFFFFFFFFFFFFFF {
			dst[col] = fg
			dst[col+1] = fg
			dst[col+2] = fg
			dst[col+3] = fg
			dst[col+4] = fg
			dst[col+5] = fg
			dst[col+6] = fg
			dst[col+7] = fg
			continue
		}
		for k := range 8 {
			if mask[col+k] != 0 {
				dst[col+k] = fg
			}
		}
	}
	for ; col < width; col++ {
		if mask[col] != 0 {
			dst[col] = fg
		}
	}
}

// paintBinarySolidRowBlendSRGBScalar 使用标量实现执行sRGB空间半透明实色二值掩模行源叠合成
// 入参: dst 目标像素行, mask 二值覆盖掩模行, fg 预乘前景色, rem 背景保留系数(1-fg.a)
func paintBinarySolidRowBlendSRGBScalar(dst []renderColor, mask []byte, fg renderColor, rem float64) {
	width := len(dst)
	if width == 0 {
		return
	}
	_ = mask[width-1]
	col := 0
	for ; col+8 <= width; col += 8 {
		word := binary.LittleEndian.Uint64(mask[col:])
		if word == 0 {
			continue
		}
		if word == 0xFFFFFFFFFFFFFFFF {
			for k := range 8 {
				d := dst[col+k]
				dst[col+k] = renderColor{fg.r + float64(d.r*rem), fg.g + float64(d.g*rem), fg.b + float64(d.b*rem), fg.a + float64(d.a*rem)}
			}
			continue
		}
		for k := range 8 {
			if mask[col+k] != 0 {
				d := dst[col+k]
				dst[col+k] = renderColor{fg.r + float64(d.r*rem), fg.g + float64(d.g*rem), fg.b + float64(d.b*rem), fg.a + float64(d.a*rem)}
			}
		}
	}
	for ; col < width; col++ {
		if mask[col] != 0 {
			d := dst[col]
			dst[col] = renderColor{fg.r + float64(d.r*rem), fg.g + float64(d.g*rem), fg.b + float64(d.b*rem), fg.a + float64(d.a*rem)}
		}
	}
}

// sourceOverRowSRGBScalar 使用标量实现执行sRGB空间无掩模预乘源叠行合成
// 入参: dst 目标像素行, src 源像素行
func sourceOverRowSRGBScalar(dst, src []renderColor) {
	n := len(dst)
	if n == 0 {
		return
	}
	_ = src[n-1]
	for i, s := range src[:n] {
		if s.a == 0 {
			continue
		}
		if s.a == 1 {
			dst[i] = s
			continue
		}
		rem := 1 - s.a
		d := dst[i]
		dst[i] = renderColor{s.r + float64(d.r*rem), s.g + float64(d.g*rem), s.b + float64(d.b*rem), s.a + float64(d.a*rem)}
	}
}

// sourceOverRowMaskSRGBScalar 使用标量实现执行sRGB空间二值裁剪掩模预乘源叠行合成
// 入参: dst 目标像素行, src 源像素行, mask 二值裁剪掩模行
func sourceOverRowMaskSRGBScalar(dst, src []renderColor, mask []byte) {
	n := len(dst)
	if n == 0 {
		return
	}
	_ = src[n-1]
	_ = mask[n-1]
	for i, m := range mask[:n] {
		if m == 0 {
			continue
		}
		s := src[i]
		if s.a == 0 {
			continue
		}
		if s.a == 1 {
			dst[i] = s
			continue
		}
		rem := 1 - s.a
		d := dst[i]
		dst[i] = renderColor{s.r + float64(d.r*rem), s.g + float64(d.g*rem), s.b + float64(d.b*rem), s.a + float64(d.a*rem)}
	}
}

// renderColorAdd 返回两个预乘颜色逐通道双精度和，确保跨架构求值顺序一致
// 入参: a 左操作数, b 右操作数
// 返回: renderColor 逐通道和
func renderColorAdd(a, b renderColor) renderColor {
	return renderColor{a.r + b.r, a.g + b.g, a.b + b.b, a.a + b.a}
}

// renderColorScale 返回预乘颜色乘以双精度标量因子后的结果
// 入参: c 预乘颜色, k 缩放因子
// 返回: renderColor 缩放后颜色
func renderColorScale(c renderColor, k float64) renderColor {
	return renderColor{c.r * k, c.g * k, c.b * k, c.a * k}
}

// downsample2x2RowScalar 使用标量实现执行2x2超采样整行降采样，与向量内核保持严格IEEE-754逐位等价
// 入参: out 输出降采样行, pixels 当前输出行起始子像素切片, stride 子像素行跨距, width 输出像素宽度
func downsample2x2RowScalar(out []renderColor, pixels []renderColor, stride, width int) {
	for col := range width {
		base := col * 2
		r0 := pixels[base : base+2]
		r1 := pixels[stride+base : stride+base+2]
		p0 := r0[0]
		if p0 == r0[1] && p0 == r1[0] && p0 == r1[1] {
			out[col] = p0
			continue
		}
		s0 := renderColorAdd(r0[0], r0[1])
		s1 := renderColorAdd(r1[0], r1[1])
		out[col] = renderColorScale(renderColorAdd(s0, s1), 0.25)
	}
}

// downsample4x4RowScalar 使用标量实现执行4x4超采样整行降采样，与向量内核保持严格IEEE-754逐位等价
// 入参: out 输出降采样行, pixels 当前输出行起始子像素切片, stride 子像素行跨距, width 输出像素宽度
func downsample4x4RowScalar(out []renderColor, pixels []renderColor, stride, width int) {
	s2Off := 2 * stride
	s3Off := 3 * stride
	for col := range width {
		base := col * 4
		r0 := pixels[base : base+4]
		r1 := pixels[stride+base : stride+base+4]
		r2 := pixels[s2Off+base : s2Off+base+4]
		r3 := pixels[s3Off+base : s3Off+base+4]
		p0 := r0[0]
		if p0 == r0[1] && p0 == r0[2] && p0 == r0[3] &&
			p0 == r1[0] && p0 == r1[1] && p0 == r1[2] && p0 == r1[3] &&
			p0 == r2[0] && p0 == r2[1] && p0 == r2[2] && p0 == r2[3] &&
			p0 == r3[0] && p0 == r3[1] && p0 == r3[2] && p0 == r3[3] {
			out[col] = p0
			continue
		}
		s0 := renderColorAdd(renderColorAdd(r0[0], r0[1]), renderColorAdd(r0[2], r0[3]))
		s1 := renderColorAdd(renderColorAdd(r1[0], r1[1]), renderColorAdd(r1[2], r1[3]))
		s2 := renderColorAdd(renderColorAdd(r2[0], r2[1]), renderColorAdd(r2[2], r2[3]))
		s3 := renderColorAdd(renderColorAdd(r3[0], r3[1]), renderColorAdd(r3[2], r3[3]))
		out[col] = renderColorScale(renderColorAdd(renderColorAdd(s0, s1), renderColorAdd(s2, s3)), 0.0625)
	}
}

// blendSolidRowScRGBScalar 使用标量实现执行ScRGB空间无掩模实色行源叠合成并检测算术溢出
// 入参: dst 目标像素行, fg 预乘前景色, rem 背景保留系数(1-fg.a)
// 返回: bool 是否全部通道保持有限
func blendSolidRowScRGBScalar(dst []renderColor, fg renderColor, rem float64) bool {
	for i, d := range dst {
		r := fg.r + float64(d.r*rem)
		g := fg.g + float64(d.g*rem)
		b := fg.b + float64(d.b*rem)
		a := fg.a + float64(d.a*rem)
		if !finite4(r, g, b, a) {
			return false
		}
		dst[i] = renderColor{r, g, b, a}
	}
	return true
}

// paintBinarySolidRowBlendScRGBScalar 使用标量实现执行ScRGB空间实色二值掩模行源叠合成并检测算术溢出
// 入参: dst 目标像素行, mask 二值覆盖掩模行, fg 预乘前景色, rem 背景保留系数(1-fg.a)
// 返回: bool 是否全部通道保持有限
func paintBinarySolidRowBlendScRGBScalar(dst []renderColor, mask []byte, fg renderColor, rem float64) bool {
	width := len(dst)
	if width == 0 {
		return true
	}
	_ = mask[width-1]
	col := 0
	for ; col+8 <= width; col += 8 {
		word := binary.LittleEndian.Uint64(mask[col:])
		if word == 0 {
			continue
		}
		if word == 0xFFFFFFFFFFFFFFFF {
			for k := range 8 {
				d := dst[col+k]
				r := fg.r + float64(d.r*rem)
				g := fg.g + float64(d.g*rem)
				b := fg.b + float64(d.b*rem)
				a := fg.a + float64(d.a*rem)
				if !finite4(r, g, b, a) {
					return false
				}
				dst[col+k] = renderColor{r, g, b, a}
			}
			continue
		}
		for k := range 8 {
			if mask[col+k] != 0 {
				d := dst[col+k]
				r := fg.r + float64(d.r*rem)
				g := fg.g + float64(d.g*rem)
				b := fg.b + float64(d.b*rem)
				a := fg.a + float64(d.a*rem)
				if !finite4(r, g, b, a) {
					return false
				}
				dst[col+k] = renderColor{r, g, b, a}
			}
		}
	}
	for ; col < width; col++ {
		if mask[col] != 0 {
			d := dst[col]
			r := fg.r + float64(d.r*rem)
			g := fg.g + float64(d.g*rem)
			b := fg.b + float64(d.b*rem)
			a := fg.a + float64(d.a*rem)
			if !finite4(r, g, b, a) {
				return false
			}
			dst[col] = renderColor{r, g, b, a}
		}
	}
	return true
}

// linearGradientSpanSRGBScalar 使用标量实现执行sRGB空间无掩模线性渐变单调段插值与源叠合成
// 入参: dst 目标像素行, lo 段起点非预乘RGBA, diff 段差值RGBA, u0 起始局部比例, du 每像素局部步进, opacity 画刷不透明度
func linearGradientSpanSRGBScalar(dst []renderColor, lo, diff [4]float64, u0, du, opacity float64) {
	n := len(dst)
	if n == 0 {
		return
	}
	if lo[3] == 1 && diff[3] == 0 && opacity == 1 {
		for i := range n {
			u := u0 + float64(float64(i)*du)
			dst[i] = renderColor{lo[0] + float64(diff[0]*u), lo[1] + float64(diff[1]*u), lo[2] + float64(diff[2]*u), 1}
		}
		return
	}
	for i := range n {
		u := u0 + float64(float64(i)*du)
		a := float64((lo[3] + float64(diff[3]*u)) * opacity)
		if !(a > 0) {
			continue
		}
		if a >= 1 {
			dst[i] = renderColor{lo[0] + float64(diff[0]*u), lo[1] + float64(diff[1]*u), lo[2] + float64(diff[2]*u), 1}
			continue
		}
		r := float64((lo[0] + float64(diff[0]*u)) * a)
		g := float64((lo[1] + float64(diff[1]*u)) * a)
		b := float64((lo[2] + float64(diff[2]*u)) * a)
		rem := 1 - a
		d := dst[i]
		dst[i] = renderColor{r + float64(d.r*rem), g + float64(d.g*rem), b + float64(d.b*rem), a + float64(d.a*rem)}
	}
}

// linearGradientSpanMaskSRGBScalar 使用标量实现执行sRGB空间二值掩模线性渐变单调段插值与源叠合成
// 入参: dst 目标像素行, mask 二值覆盖掩模行, lo 段起点非预乘RGBA, diff 段差值RGBA, u0 起始局部比例, du 每像素局部步进, opacity 画刷不透明度
func linearGradientSpanMaskSRGBScalar(dst []renderColor, mask []byte, lo, diff [4]float64, u0, du, opacity float64) {
	n := len(dst)
	if n == 0 {
		return
	}
	_ = mask[n-1]
	if lo[3] == 1 && diff[3] == 0 && opacity == 1 {
		i := 0
		for ; i+8 <= n; i += 8 {
			word := binary.LittleEndian.Uint64(mask[i:])
			if word == 0 {
				continue
			}
			if word == 0xFFFFFFFFFFFFFFFF {
				for k := range 8 {
					u := u0 + float64(float64(i+k)*du)
					dst[i+k] = renderColor{lo[0] + float64(diff[0]*u), lo[1] + float64(diff[1]*u), lo[2] + float64(diff[2]*u), 1}
				}
				continue
			}
			for k := range 8 {
				if mask[i+k] != 0 {
					u := u0 + float64(float64(i+k)*du)
					dst[i+k] = renderColor{lo[0] + float64(diff[0]*u), lo[1] + float64(diff[1]*u), lo[2] + float64(diff[2]*u), 1}
				}
			}
		}
		for ; i < n; i++ {
			if mask[i] != 0 {
				u := u0 + float64(float64(i)*du)
				dst[i] = renderColor{lo[0] + float64(diff[0]*u), lo[1] + float64(diff[1]*u), lo[2] + float64(diff[2]*u), 1}
			}
		}
		return
	}
	i := 0
	for ; i+8 <= n; i += 8 {
		word := binary.LittleEndian.Uint64(mask[i:])
		if word == 0 {
			continue
		}
		for k := range 8 {
			if mask[i+k] == 0 {
				continue
			}
			u := u0 + float64(float64(i+k)*du)
			a := float64((lo[3] + float64(diff[3]*u)) * opacity)
			if !(a > 0) {
				continue
			}
			if a >= 1 {
				dst[i+k] = renderColor{lo[0] + float64(diff[0]*u), lo[1] + float64(diff[1]*u), lo[2] + float64(diff[2]*u), 1}
				continue
			}
			r := float64((lo[0] + float64(diff[0]*u)) * a)
			g := float64((lo[1] + float64(diff[1]*u)) * a)
			b := float64((lo[2] + float64(diff[2]*u)) * a)
			rem := 1 - a
			d := dst[i+k]
			dst[i+k] = renderColor{r + float64(d.r*rem), g + float64(d.g*rem), b + float64(d.b*rem), a + float64(d.a*rem)}
		}
	}
	for ; i < n; i++ {
		if mask[i] == 0 {
			continue
		}
		u := u0 + float64(float64(i)*du)
		a := float64((lo[3] + float64(diff[3]*u)) * opacity)
		if !(a > 0) {
			continue
		}
		if a >= 1 {
			dst[i] = renderColor{lo[0] + float64(diff[0]*u), lo[1] + float64(diff[1]*u), lo[2] + float64(diff[2]*u), 1}
			continue
		}
		r := float64((lo[0] + float64(diff[0]*u)) * a)
		g := float64((lo[1] + float64(diff[1]*u)) * a)
		b := float64((lo[2] + float64(diff[2]*u)) * a)
		rem := 1 - a
		d := dst[i]
		dst[i] = renderColor{r + float64(d.r*rem), g + float64(d.g*rem), b + float64(d.b*rem), a + float64(d.a*rem)}
	}
}

// downsample8x8RowScalar 使用标量实现执行8x8超采样整行降采样，与向量内核保持严格IEEE-754逐位等价
// 入参: out 输出降采样行, pixels 当前输出行起始子像素切片, stride 子像素行跨距, width 输出像素宽度
func downsample8x8RowScalar(out []renderColor, pixels []renderColor, stride, width int) {
	for col := range width {
		base := col * 8
		p0 := pixels[base]
		uniform := true
		for j := range 8 {
			row := pixels[j*stride+base : j*stride+base+8]
			if p0 != row[0] || p0 != row[1] || p0 != row[2] || p0 != row[3] ||
				p0 != row[4] || p0 != row[5] || p0 != row[6] || p0 != row[7] {
				uniform = false
				break
			}
		}
		if uniform {
			out[col] = p0
			continue
		}
		var rs [8]renderColor
		for j := range 8 {
			row := pixels[j*stride+base : j*stride+base+8]
			lo := renderColorAdd(renderColorAdd(row[0], row[1]), renderColorAdd(row[2], row[3]))
			hi := renderColorAdd(renderColorAdd(row[4], row[5]), renderColorAdd(row[6], row[7]))
			rs[j] = renderColorAdd(lo, hi)
		}
		top := renderColorAdd(renderColorAdd(rs[0], rs[1]), renderColorAdd(rs[2], rs[3]))
		bot := renderColorAdd(renderColorAdd(rs[4], rs[5]), renderColorAdd(rs[6], rs[7]))
		out[col] = renderColorScale(renderColorAdd(top, bot), 0.015625)
	}
}

// sourceOverRowOpacitySRGBScalar 使用标量实现执行sRGB空间带不透明度调制的无掩模预乘源叠行合成
// 入参: dst 目标像素行, src 源像素行, opacity 单位区间内的不透明度
func sourceOverRowOpacitySRGBScalar(dst, src []renderColor, opacity float64) {
	n := len(dst)
	if n == 0 || opacity == 0 {
		return
	}
	_ = src[n-1]
	for i, s := range src[:n] {
		if s.a == 0 {
			continue
		}
		sa := s.a * opacity
		if sa == 0 {
			continue
		}
		sr := s.r * opacity
		sg := s.g * opacity
		sb := s.b * opacity
		if sa == 1 {
			dst[i] = renderColor{sr, sg, sb, 1}
			continue
		}
		rem := 1 - sa
		d := dst[i]
		dst[i] = renderColor{sr + float64(d.r*rem), sg + float64(d.g*rem), sb + float64(d.b*rem), sa + float64(d.a*rem)}
	}
}

// sourceOverRowOpacityMaskSRGBScalar 使用标量实现执行sRGB空间带不透明度调制与二值掩模的预乘源叠行合成
// 入参: dst 目标像素行, src 源像素行, mask 二值裁剪掩模行, opacity 单位区间内的不透明度
func sourceOverRowOpacityMaskSRGBScalar(dst, src []renderColor, mask []byte, opacity float64) {
	n := len(dst)
	if n == 0 || opacity == 0 {
		return
	}
	_ = src[n-1]
	_ = mask[n-1]
	i := 0
	for ; i+8 <= n; i += 8 {
		if binary.LittleEndian.Uint64(mask[i:]) == 0 {
			continue
		}
		for k := range 8 {
			if mask[i+k] == 0 {
				continue
			}
			s := src[i+k]
			if s.a == 0 {
				continue
			}
			sa := s.a * opacity
			if sa == 0 {
				continue
			}
			sr := s.r * opacity
			sg := s.g * opacity
			sb := s.b * opacity
			if sa == 1 {
				dst[i+k] = renderColor{sr, sg, sb, 1}
				continue
			}
			rem := 1 - sa
			d := dst[i+k]
			dst[i+k] = renderColor{sr + float64(d.r*rem), sg + float64(d.g*rem), sb + float64(d.b*rem), sa + float64(d.a*rem)}
		}
	}
	for ; i < n; i++ {
		if mask[i] == 0 {
			continue
		}
		s := src[i]
		if s.a == 0 {
			continue
		}
		sa := s.a * opacity
		if sa == 0 {
			continue
		}
		sr := s.r * opacity
		sg := s.g * opacity
		sb := s.b * opacity
		if sa == 1 {
			dst[i] = renderColor{sr, sg, sb, 1}
			continue
		}
		rem := 1 - sa
		d := dst[i]
		dst[i] = renderColor{sr + float64(d.r*rem), sg + float64(d.g*rem), sb + float64(d.b*rem), sa + float64(d.a*rem)}
	}
}

// radialGradientRootsRowScalar 使用标量实现批量计算径向渐变扫描行各像素的二次方程最小非负根与奇异状态
// 入参: outT 根值输出缓冲, outState 状态输出缓冲(0透明/1有效根/2奇异回退), p 扫描行步进与椭圆参数, count 像素数量
func radialGradientRootsRowScalar(outT []float64, outState []uint8, p *radialRowParams, count int) {
	if count <= 0 {
		return
	}
	_ = outT[count-1]
	_ = outState[count-1]
	qx0, qy0, dqx, dqy := p.qx0, p.qy0, p.dqx, p.dqy
	dx, dy, a := p.dx, p.dy, p.a
	negA := -a
	for i := range count {
		fi := float64(i)
		qx := qx0 + float64(fi*dqx)
		qy := qy0 + float64(fi*dqy)
		b := float64(qx*dx) + float64(qy*dy)
		c := float64(qx*qx) + float64(qy*qy)
		b2 := b * b
		ac := a * c
		disc := b2 - ac
		if !finite3(b, c, disc) || c < 1e-200 || math.Abs(disc) <= 1e-12*(b2+math.Abs(ac)) {
			outState[i] = 2
			continue
		}
		if disc < 0 || a > 0 && b <= 0 {
			outState[i] = 0
			continue
		}
		root := math.Sqrt(disc)
		var t float64
		if b < 0 {
			t = (root - b) / negA
		} else {
			t = c / (b + root)
		}
		if !finite1(t) {
			outState[i] = 2
			continue
		}
		outT[i] = t
		outState[i] = 1
	}
}

// bilinearNRGBAPixelScalar 从NRGBA行字节切片按imageByteToUnit精确解码单个预乘sRGB像素
// 入参: row 源行NRGBA字节切片, x 列索引
// 返回: renderColor 预乘sRGB颜色
func bilinearNRGBAPixelScalar(row []byte, x int) renderColor {
	i := x * 4
	a := row[i+3]
	if a == 0 {
		return renderColor{}
	}
	if a == 255 {
		return renderColor{imageByteToUnit[row[i]], imageByteToUnit[row[i+1]], imageByteToUnit[row[i+2]], 1}
	}
	av := imageByteToUnit[a]
	return renderColor{imageByteToUnit[row[i]] * av, imageByteToUnit[row[i+1]] * av, imageByteToUnit[row[i+2]] * av, av}
}

// bilinearNRGBARowSRGBScalar 使用标量实现对轴对齐NRGBA图像单行有效列批量执行双线性插值，逐比特等价于bilinearDirectRow
// 入参: dst 输出颜色缓冲, row0 上源行NRGBA字节, row1 下源行NRGBA字节, srcX 各列源横坐标, validMask 需采样列位图, dx 源图像宽度, ty 纵向插值权重, wy0 上行权重, wy1 下行权重
func bilinearNRGBARowSRGBScalar(dst []renderColor, row0, row1 []byte, srcX []float64, validMask uint32, dx int, ty, wy0, wy1 float64) {
	if validMask == 0 || dx <= 0 {
		return
	}
	maxX := float64(dx - 1)
	maxIdx := dx - 1
	for m := validMask; m != 0; {
		col := 0
		for (m>>uint(col))&1 == 0 {
			col++
		}
		m &^= uint32(1) << uint(col)
		x := srcX[col] - 0.5
		if x < 0 {
			x = 0
		} else if x > maxX {
			x = maxX
		}
		x0 := int(math.Floor(x))
		tx := x - float64(x0)
		if tx == 0 && ty == 0 {
			c := bilinearNRGBAPixelScalar(row0, x0)
			c.a = colorClamp(c.a)
			dst[col] = c
			continue
		}
		x1 := min(x0+1, maxIdx)
		if ty == 0 {
			c0 := bilinearNRGBAPixelScalar(row0, x0)
			c1 := bilinearNRGBAPixelScalar(row0, x1)
			w0 := 1 - tx
			dst[col] = renderColor{c0.r*w0 + c1.r*tx, c0.g*w0 + c1.g*tx, c0.b*w0 + c1.b*tx, colorClamp(c0.a*w0 + c1.a*tx)}
			continue
		}
		if tx == 0 {
			c0 := bilinearNRGBAPixelScalar(row0, x0)
			c1 := bilinearNRGBAPixelScalar(row1, x0)
			dst[col] = renderColor{c0.r*wy0 + c1.r*ty, c0.g*wy0 + c1.g*ty, c0.b*wy0 + c1.b*ty, colorClamp(c0.a*wy0 + c1.a*ty)}
			continue
		}
		wx0, wx1 := 1-tx, tx
		c00 := bilinearNRGBAPixelScalar(row0, x0)
		c10 := bilinearNRGBAPixelScalar(row0, x1)
		c01 := bilinearNRGBAPixelScalar(row1, x0)
		c11 := bilinearNRGBAPixelScalar(row1, x1)
		w00, w10, w01, w11 := wx0*wy0, wx1*wy0, wx0*wy1, wx1*wy1
		dst[col] = renderColor{
			((c00.r*w00 + c10.r*w10) + c01.r*w01) + c11.r*w11,
			((c00.g*w00 + c10.g*w10) + c01.g*w01) + c11.g*w11,
			((c00.b*w00 + c10.b*w10) + c01.b*w01) + c11.b*w11,
			colorClamp(((c00.a*w00 + c10.a*w10) + c01.a*w01) + c11.a*w11),
		}
	}
}

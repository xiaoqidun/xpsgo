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
	"context"
	"fmt"
	"image"
	"io"
	"strings"
)

// 确保Reader、StreamPrintSheet与streamPageSceneSource实现SceneSource Interface
var (
	_ SceneSource = (*Reader)(nil)
	_ SceneSource = (*StreamPrintSheet)(nil)
	_ SceneSource = (*streamPageSceneSource)(nil)
)

// SceneSource 统一抽象随机阅读器、流式页面视图与流式拼版纸张视图的场景资源访问与局部回退渲染能力
type SceneSource interface {
	Format() Format
	ReadPart(ctx context.Context, name string) ([]byte, error)
	Font(ctx context.Context, fontURI string) (*FontResource, error)
	Image(ctx context.Context, part string, options *ImageOptions) (*ImageResource, error)
	ImageInfo(ctx context.Context, part string) (*ImageInfo, error)
	DecodeImageRows(ctx context.Context, part string, options *ImageOptions, convert *ImageConvertOptions, fn func(y int, nrgba []byte) error) error
	ColorProfile(ctx context.Context, uri string) ([]byte, error)
	ColorProfileFrom(ctx context.Context, basePart, profileURI string) ([]byte, error)
	ResolveColor(ctx context.Context, basePart string, value Color, options *ColorResolveOptions) (ResolvedColor, error)
	ResolveGradientStops(ctx context.Context, brush *Brush, basePart string, state WalkState, options *GradientResolveOptions) (*ResolvedGradient, error)
	NewColorResolver() *ColorResolver
	RenderElement(ctx context.Context, basePart string, elem Element, state WalkState, options *RenderOptions) (*image.NRGBA, Rect, error)
	RenderElementMapped(ctx context.Context, elem Element, state WalkState, options *RenderOptions) (*RenderedElement, error)
	RenderBrushTileWithState(ctx context.Context, brush *Brush, basePart string, state WalkState, options *RenderOptions) (*image.NRGBA, Rect, error)
}

// streamPageSceneSource 将单页流式视图适配为统一的SceneSource Interface
type streamPageSceneSource struct {
	*StreamPage
}

// DetectFormat 仅通过OPC包目录、内容类型表与包根关系轻量识别XPS 1.0或OpenXPS方言，不解压文档内容部件
// 入参: ctx 取消Context，nil采用Background, input 随机读取输入, size 输入总字节数
// 返回: Format 识别到的文档方言, error 封装、格式、上限或取消错误
func DetectFormat(ctx context.Context, input io.ReaderAt, size int64) (Format, error) {
	ctx = normalizeContext(ctx)
	if input == nil || size < 0 {
		return FormatUnknown, fmt.Errorf("%w: invalid input", ErrInvalid)
	}
	if err := checkContext(ctx); err != nil {
		return FormatUnknown, err
	}
	pkg, err := newPackageReaderWithWarning(ctx, input, size, DefaultLimits(), func(Diagnostic) {})
	if err != nil {
		return FormatUnknown, err
	}
	if _, exists := pkg.parts["/_rels/.rels"]; exists {
		if _, err := pkg.contentType("/_rels/.rels"); err != nil {
			return FormatUnknown, err
		}
	}
	rels, err := pkg.relationshipsContext(ctx, "/")
	if err != nil {
		return FormatUnknown, err
	}
	sequence := ""
	var selected Format
	for _, rel := range rels {
		var format Format
		switch rel.Type {
		case xpsNamespace + "/fixedrepresentation":
			format = FormatXPS
		case openXPSNamespace + "/fixedrepresentation":
			format = FormatOpenXPS
		default:
			continue
		}
		if sequence != "" {
			return FormatUnknown, fmt.Errorf("%w: multiple fixed representations", ErrInvalid)
		}
		if rel.TargetMode == TargetModeExternal {
			return FormatUnknown, fmt.Errorf("%w: external fixed representation", ErrInvalid)
		}
		sequence, err = resolvePart("/", rel.Target)
		if err != nil {
			return FormatUnknown, err
		}
		selected = format
	}
	if sequence == "" {
		return FormatUnknown, fmt.Errorf("%w: missing fixed representation relationship", ErrInvalid)
	}
	if _, exists := pkg.parts[strings.ToLower(sequence)]; !exists {
		return FormatUnknown, fmt.Errorf("%w: missing fixed document sequence %q", ErrInvalid, sequence)
	}
	media, err := pkg.contentType(sequence)
	if err != nil {
		return FormatUnknown, err
	}
	if !matchStandardContentType(selected, media, fixedContentType("fixeddocumentsequence")) {
		return FormatUnknown, fmt.Errorf("%w: fixed document sequence content type %q", ErrInvalid, media)
	}
	return selected, nil
}

// ColorProfile 以包根为基准解析URI并读取ICC颜色配置部件原始字节
// 入参: ctx 取消Context，nil采用Background, uri 包根或相对包根ICC配置URI
// 返回: []byte 独立ICC配置字节, error URI、类型、不存在、预算、取消或关闭错误
func (r *Reader) ColorProfile(ctx context.Context, uri string) ([]byte, error) {
	return r.ColorProfileFrom(ctx, "/", uri)
}

// ColorProfileFrom 以指定基准部件解析URI并读取ICC颜色配置部件原始字节
// 入参: ctx 取消Context，nil沿用Background, basePart 基准部件URI，空值回退为包根, profileURI 相对或包根ICC配置URI
// 返回: []byte 独立ICC配置字节, error URI、类型、不存在、预算、取消或关闭错误
func (r *Reader) ColorProfileFrom(ctx context.Context, basePart, profileURI string) ([]byte, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return nil, err
	}
	defer r.mu.RUnlock()
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if basePart == "" {
		basePart = "/"
	}
	part, err := resolvePart(basePart, profileURI)
	if err != nil {
		return nil, err
	}
	media, err := r.pkg.contentType(part)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	if !requiredResourceMedia(requiredProfile, media) {
		return nil, &PartError{Part: part, Err: fmt.Errorf("%w: unexpected color profile content type %q", ErrInvalid, media)}
	}
	data, err := r.pkg.readPartContext(ctx, part)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	return data, nil
}

// ResolveGradientStops 以指定基准部件规范化解算渐变停靠点与椭圆分解几何
// 入参: ctx 取消Context，nil采用Background, brush 线性或径向渐变画刷, basePart 相对资源解析基准部件URI, state 当前图形状态, options 可选解算参数
// 返回: *ResolvedGradient 规范化渐变模型, error 参数、色彩、几何、数值、关闭或取消错误
func (r *Reader) ResolveGradientStops(ctx context.Context, brush *Brush, basePart string, state WalkState, options *GradientResolveOptions) (*ResolvedGradient, error) {
	if err := r.readLock(); err != nil {
		return nil, err
	}
	r.mu.RUnlock()
	return ResolveGradientStops(ctx, r, brush, basePart, state, options)
}

// SceneSource 返回当前流式页面视图的统一SceneSource适配器，仅在OnPage回调期间可用
// 返回: SceneSource 统一场景资源访问Interface
func (p *StreamPage) SceneSource() SceneSource {
	return &streamPageSceneSource{StreamPage: p}
}

// ColorProfile 以包根为基准读取ICC配置字节
// 入参: ctx 取消Context, uri ICC配置URI
// 返回: []byte 配置字节, error 读取错误
func (s *streamPageSceneSource) ColorProfile(ctx context.Context, uri string) ([]byte, error) {
	return s.ColorProfileFrom(ctx, "/", uri)
}

// ResolveColor 以指定基准部件解析颜色
// 入参: ctx 取消Context, basePart 基准部件URI, value 待解析颜色, options 色彩解析选项
// 返回: ResolvedColor 解析结果, error 解析错误
func (s *streamPageSceneSource) ResolveColor(ctx context.Context, basePart string, value Color, options *ColorResolveOptions) (ResolvedColor, error) {
	return s.ResolveColorFrom(ctx, basePart, value, options)
}

// ResolveGradientStops 以指定基准部件解算渐变停靠点与几何
// 入参: ctx 取消Context, brush 渐变画刷, basePart 基准部件URI, state 图形状态, options 解算选项
// 返回: *ResolvedGradient 规范化渐变模型, error 解算错误
func (s *streamPageSceneSource) ResolveGradientStops(ctx context.Context, brush *Brush, basePart string, state WalkState, options *GradientResolveOptions) (*ResolvedGradient, error) {
	r, gradCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return nil, err
	}
	defer cleanup()
	if basePart == "" {
		basePart = s.Reference.Part
	}
	return ResolveGradientStops(gradCtx, r, brush, basePart, state, options)
}

// RenderElement 按指定基准部件隔离光栅化单个元素
// 入参: ctx 取消Context, basePart 基准部件URI, elem 视觉元素, state 图形状态, options 渲染选项
// 返回: *image.NRGBA 隔离图像, Rect 包围盒, error 渲染错误
func (s *streamPageSceneSource) RenderElement(ctx context.Context, basePart string, elem Element, state WalkState, options *RenderOptions) (*image.NRGBA, Rect, error) {
	r, renderCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return nil, Rect{}, err
	}
	defer cleanup()
	if basePart == "" {
		basePart = s.Reference.Part
	}
	return r.RenderElement(renderCtx, basePart, elem, state, options)
}

// RenderBrushTileWithState 按指定基准部件与状态光栅化单个画刷瓦片
// 入参: ctx 取消Context, brush 画刷, basePart 基准部件URI, state 图形状态, options 渲染选项
// 返回: *image.NRGBA 瓦片图像, Rect 瓦片矩形, error 渲染错误
func (s *streamPageSceneSource) RenderBrushTileWithState(ctx context.Context, brush *Brush, basePart string, state WalkState, options *RenderOptions) (*image.NRGBA, Rect, error) {
	r, renderCtx, cleanup, err := s.prepareCall(ctx)
	if err != nil {
		return nil, Rect{}, err
	}
	defer cleanup()
	if basePart == "" {
		basePart = s.Reference.Part
	}
	return r.RenderBrushTileWithState(renderCtx, brush, basePart, state, options)
}

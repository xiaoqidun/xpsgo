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

// Package xpsgo 首个原生、全平台、纯 Go 语言高性能 XPS 引擎
package xpsgo

import (
	"context"
	"errors"
	"fmt"
	"io"
	"os"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

// FormatUnknown 等常量表示支持的XPS文档格式枚举
const (
	// FormatUnknown 表示未知文档格式
	FormatUnknown Format = iota
	// FormatXPS 表示XPS 1.0文档格式
	FormatXPS
	// FormatOpenXPS 表示OpenXPS文档格式
	FormatOpenXPS
)

// readerStateClosedBit 等位常量编码内存只读模式下的在途活跃读计数、关闭态与排空等待标志
const (
	readerStateClosedBit int64 = 1 << 62
	readerStateWaitBit   int64 = 1 << 61
	readerStateCountMask int64 = readerStateWaitBit - 1
)

// defaultReaderFontCacheBytes 定义阅读器跨页共享只读字体缓存的默认字节上限
const defaultReaderFontCacheBytes = 64 << 20

// openPreloadMaxBytes 定义Open打开本地常规文件时预载入只读内存视图的最大字节阈值
const openPreloadMaxBytes int64 = 64 << 20

// ErrClosed 表示阅读器已经关闭
var ErrClosed = errors.New("reader is closed")

// ErrInvalid 表示文档结构或内容不符合格式要求
var ErrInvalid = errors.New("invalid document")

// ErrNotFound 表示请求的包内部件不存在
var ErrNotFound = errors.New("part not found")

// ErrUnsupported 表示尚未实现所需的格式能力
var ErrUnsupported = errors.New("unsupported feature")

// ErrLimit 表示处理过程超出配置的资源上限
var ErrLimit = errors.New("resource limit exceeded")

// ErrRestricted 表示字体嵌入许可禁止修改固定文档或其引用资源
var ErrRestricted = errors.New("font embedding restricts editing")

// closedContextDone 为已关闭的共享取消信号Channel
var closedContextDone = makeClosedContextDone()

// Format 表示文档格式
type Format uint8

// Limits 规定读取文档时的资源上限，MaxXMLBindings限制创建及复制命名空间绑定的累计数量
// MaxPackageBytes同时约束全部声明解压量及ZIP中央目录元数据，不限制整个压缩容器长度
type Limits struct {
	MaxPartBytes     int64
	MaxPackageBytes  int64
	MaxMetadataBytes int64
	MaxPartCount     int
	MaxXMLDepth      int
	MaxXMLNodes      int
	MaxXMLBindings   int
	MaxPageCount     int
}

// readerCachedFontData 保存单个字体部件解压并解混淆后的只读字节、原始混淆标志与LRU双链指针
type readerCachedFontData struct {
	partKey    string
	data       []byte
	obfuscated bool
	prev       *readerCachedFontData
	next       *readerCachedFontData
}

// readerFontKey 区分阅读器共享字体缓存中的部件、集合索引与宽松解析模式
type readerFontKey struct {
	part    string
	index   uint32
	lenient bool
}

// readerFontCall 协调并发加载同一字体面的singleflight单次执行状态
type readerFontCall struct {
	done       chan struct{}
	source     *fontSource
	obfuscated bool
	err        error
	panicked   bool
}

// readerFontCache 为Reader提供受RWMutex与singleflight保护的有界字节预算LRU只读字体缓存
type readerFontCache struct {
	mu        sync.RWMutex
	maxBytes  int64
	usedBytes int64
	warning   func(Diagnostic)
	data      map[string]*readerCachedFontData
	head      *readerCachedFontData
	tail      *readerCachedFontData
	faces     map[readerFontKey]*fontSource
	partFaces map[string][]readerFontKey
	inflight  map[readerFontKey]*readerFontCall
	closed    bool
}

// namedLinkAnchor 保存单页内单个已声明命名锚点的只读元素、累计页面变换与按需缓存包围盒
type namedLinkAnchor struct {
	element     Element
	transform   Matrix
	boundsMu    sync.Mutex
	boundsReady bool
	bounds      Rect
	hasBounds   bool
}

// namedLinkPageEntry 保存单个固定页面一次扫描后的页元数据及全部已声明命名锚点映射
type namedLinkPageEntry struct {
	part       string
	pageName   string
	pageWidth  float64
	pageHeight float64
	anchors    map[string]*namedLinkAnchor
	walkErr    error
}

// namedLinkPageCall 协调并发解析同一页面命名锚点的singleflight单次执行状态
type namedLinkPageCall struct {
	done     chan struct{}
	entry    *namedLinkPageEntry
	err      error
	panicked bool
}

// readerLinkCache 为Reader提供受RWMutex与singleflight保护的按页命名锚点并发缓存
type readerLinkCache struct {
	mu       sync.RWMutex
	pages    map[int]*namedLinkPageEntry
	inflight map[int]*namedLinkPageCall
	closed   bool
}

// readerImageExtentCache 为Reader提供受RWMutex保护的跨页图像96DPI物理尺寸只读缓存
type readerImageExtentCache struct {
	mu      sync.RWMutex
	entries map[string]walkImageExtent
	closed  bool
}

// Reader 持有文档结构和封装资源，支持并发读取
type Reader struct {
	mu               sync.RWMutex
	readState        atomic.Int64
	readDrained      chan struct{}
	readDrainedOnce  sync.Once
	releaseMemFn     func()
	releaseLockFn    func()
	pkgPtr           atomic.Pointer[packageReader]
	memOnly          bool
	pkg              *packageReader
	closer           io.Closer
	closed           bool
	format           Format
	limits           Limits
	warning          func(Diagnostic)
	sequence         string
	documents        []Document
	pages            []PageReference
	namedLinkPage    map[string]int
	docNamedLinkPage []map[string]int
	pageIndexByPart  map[string]int
	docRangeByPart   map[string][2]int
	fixedXML         func(string) (*xmlElement, bool, error)
	fontCache        *readerFontCache
	imageCache       *readerImageCache
	colorCache       *readerColorCache
	dictCache        *readerDictCache
	linkCache        *readerLinkCache
	imageExtentCache *readerImageExtentCache
}

// ReaderOptions 设置打开文档时的读取选项，Limits中的零值字段采用DefaultLimits
// Warning为nil时严格遵循XPS 1.0、OpenXPS与OPC标准；非nil时对可确定的非标准图像零密度、跨方言文档结构命名空间、非Macintosh平台cmap语言字段、孤立无ContentType包条目及非标JPEG XR码流执行恢复并回调通知
type ReaderOptions struct {
	Limits  Limits
	Warning func(Diagnostic)
}

// PartError 记录发生错误的部件及元素
type PartError struct {
	Part    string
	Element string
	Err     error
}

// mergedContext 合并主副取消Context，优先保留主Context的截止时间与键值链，冻结首个取消错误
type mergedContext struct {
	primary   context.Context
	secondary context.Context
	delegate  context.Context
	done      chan struct{}
	once      sync.Once
	err       error
}

// DefaultLimits 返回默认资源上限
// 返回: Limits 资源上限
func DefaultLimits() Limits {
	return Limits{MaxPartBytes: 256 << 20, MaxPackageBytes: 1 << 30, MaxMetadataBytes: 16 << 20, MaxPartCount: 100000, MaxXMLDepth: 256, MaxXMLNodes: 2000000, MaxXMLBindings: 2000000, MaxPageCount: 1000000}
}

// DefaultReaderOptions 返回默认阅读器选项
// 返回: ReaderOptions 阅读器选项
func DefaultReaderOptions() ReaderOptions {
	return ReaderOptions{Limits: DefaultLimits()}
}

// Open 打开文档文件，使用完毕后需调用Close
// 入参: ctx 取消Context，nil采用Background, path 文件路径, options 阅读器选项，nil采用默认值
// 返回: *Reader 阅读器实例, error 错误信息
func Open(ctx context.Context, path string, options *ReaderOptions) (*Reader, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	info, err := f.Stat()
	if err != nil {
		f.Close()
		return nil, err
	}
	size := info.Size()
	if info.Mode().IsRegular() && size > 0 && size <= openPreloadMaxBytes {
		limits := DefaultLimits()
		if options != nil {
			limits = mergeLimits(limits, options.Limits)
		}
		if validateLimits(limits) == nil && size <= min(openPreloadMaxBytes, limits.MaxPackageBytes) {
			if _, endErr := readPackageZIPEnd(ctx, f, size, limits); endErr == nil {
				raw, readErr := readFileBytesContext(ctx, f, size)
				if readErr == nil {
					_ = f.Close()
					return newReaderFromBytes(ctx, raw, options)
				}
				if errors.Is(readErr, context.Canceled) || errors.Is(readErr, context.DeadlineExceeded) {
					f.Close()
					return nil, readErr
				}
			}
		}
	}
	r, err := NewReader(ctx, f, size, options)
	if err != nil {
		f.Close()
		return nil, err
	}
	r.closer = f
	return r, nil
}

// readFileBytesContext 按固定块顺序将常规文件读入独立切片并在分块间响应Context取消
// 入参: ctx 取消Context, f 已打开文件句柄, size 预期文件长度
// 返回: []byte 完整文件字节, error 读取或取消错误
func readFileBytesContext(ctx context.Context, f *os.File, size int64) ([]byte, error) {
	buf := make([]byte, int(size))
	var offset int64
	const chunkBytes int64 = 1 << 20
	for offset < size {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		end := min(size, offset+chunkBytes)
		n, err := f.ReadAt(buf[offset:end], offset)
		offset += int64(n)
		if err != nil {
			if err == io.EOF && offset == size {
				break
			}
			return nil, err
		}
		if n == 0 {
			return nil, io.ErrUnexpectedEOF
		}
	}
	return buf, checkContext(ctx)
}

// OpenBytes 从内存字节切片打开文档，不额外拷贝原始切片，调用方须保证阅读期间切片不变
// 入参: ctx 取消Context，nil采用Background, data 完整文档字节切片, options 阅读器选项，nil采用默认值
// 返回: *Reader 阅读器实例, error 错误信息
func OpenBytes(ctx context.Context, data []byte, options *ReaderOptions) (*Reader, error) {
	return newReaderFromBytes(ctx, data, options)
}

// newReaderFromBytes 基于只读完整内存字节切片构造无内核锁并发阅读器
// 入参: ctx 取消Context，nil采用Background, data 完整文档字节切片, options 阅读器选项，nil采用默认值
// 返回: *Reader 阅读器实例, error 错误信息
func newReaderFromBytes(ctx context.Context, data []byte, options *ReaderOptions) (*Reader, error) {
	ctx = normalizeContext(ctx)
	limits := DefaultLimits()
	var warning func(Diagnostic)
	if options != nil {
		limits = mergeLimits(limits, options.Limits)
		warning = wrapWarning(options.Warning)
	}
	if err := validateLimits(limits); err != nil {
		return nil, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	pkg, err := newPackageReaderWithBytes(ctx, data, limits, warning)
	if err != nil {
		return nil, err
	}
	r := &Reader{
		memOnly:          true,
		readDrained:      make(chan struct{}),
		pkg:              pkg,
		limits:           limits,
		warning:          warning,
		fontCache:        newReaderFontCache(defaultReaderFontCacheBytes, warning),
		imageCache:       newReaderImageCache(defaultReaderImageCacheBytes),
		colorCache:       newReaderColorCache(defaultReaderColorCacheBytes),
		dictCache:        newReaderDictCache(defaultReaderDictCacheBytes),
		linkCache:        &readerLinkCache{},
		imageExtentCache: &readerImageExtentCache{},
	}
	r.releaseMemFn = r.releaseMemRead
	r.releaseLockFn = r.mu.RUnlock
	r.pkgPtr.Store(pkg)
	if err := r.readSequenceContext(ctx); err != nil {
		return nil, err
	}
	pkg.emitDiagnostics()
	return r, nil
}

// NewReader 从随机读取器打开文档，不接管输入的关闭责任
// 调用方须保证输入在阅读器使用期间不变；并发读取还要求输入支持并发ReadAt
// 入参: ctx 取消Context，nil采用Background, input 输入读取器, size 输入长度, options 阅读器选项，nil采用默认值
// 返回: *Reader 阅读器实例, error 错误信息
func NewReader(ctx context.Context, input io.ReaderAt, size int64, options *ReaderOptions) (*Reader, error) {
	ctx = normalizeContext(ctx)
	if input == nil || size < 0 {
		return nil, fmt.Errorf("%w: invalid input", ErrInvalid)
	}
	limits := DefaultLimits()
	var warning func(Diagnostic)
	if options != nil {
		limits = mergeLimits(limits, options.Limits)
		warning = wrapWarning(options.Warning)
	}
	if err := validateLimits(limits); err != nil {
		return nil, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	pkg, err := newPackageReaderWithWarning(ctx, input, size, limits, warning)
	if err != nil {
		return nil, err
	}
	r := &Reader{
		pkg:              pkg,
		limits:           limits,
		warning:          warning,
		fontCache:        newReaderFontCache(defaultReaderFontCacheBytes, warning),
		imageCache:       newReaderImageCache(defaultReaderImageCacheBytes),
		colorCache:       newReaderColorCache(defaultReaderColorCacheBytes),
		dictCache:        newReaderDictCache(defaultReaderDictCacheBytes),
		linkCache:        &readerLinkCache{},
		imageExtentCache: &readerImageExtentCache{},
	}
	r.releaseLockFn = r.mu.RUnlock
	r.pkgPtr.Store(pkg)
	if err := r.readSequenceContext(ctx); err != nil {
		return nil, err
	}
	pkg.emitDiagnostics()
	return r, nil
}

// newReaderFontCache 创建指定字节预算上限的阅读器共享只读字体LRU缓存
// 入参: maxBytes 缓存字节上限, warning 阅读器顶层持久警告回调
// 返回: *readerFontCache 字体缓存实例
func newReaderFontCache(maxBytes int64, warning func(Diagnostic)) *readerFontCache {
	if maxBytes < 0 {
		maxBytes = 0
	}
	return &readerFontCache{maxBytes: maxBytes, warning: warning}
}

// loadUncachedFontSourceWithPkg 基于给定包视图直接读取、解混淆并构造只读字体源
// 入参: ctx 取消Context, pkg 有效包视图, canonical 规范化字体部件URI, index 字体集合索引, maxBytes 字节预算上限, warn 持久警告回调, lenient 是否启用宽松cmap解析
// 返回: *fontSource 只读字体源, bool 是否原为ODTTF混淆格式, error 读取、解析、预算、关闭或取消错误
func loadUncachedFontSourceWithPkg(ctx context.Context, pkg *packageReader, canonical string, index uint32, maxBytes int64, warn func(Diagnostic), lenient bool) (*fontSource, bool, error) {
	if maxBytes >= 0 {
		size, err := pkg.partSize(strings.ToLower(canonical))
		if err != nil {
			return nil, false, wrapPartError(canonical, "", err)
		}
		if size > uint64(maxBytes) {
			return nil, false, wrapPartError(canonical, "", fmt.Errorf("%w: font byte budget", ErrLimit))
		}
	}
	limit := pkg.limits.MaxPartBytes
	if maxBytes >= 0 {
		limit = min(limit, maxBytes)
	}
	face, obfuscated, err := pkg.readFontFaceInfo(ctx, canonical, index, limit)
	if err != nil {
		return nil, false, err
	}
	source, err := newFontSourceWithWarning(face, canonical, warn)
	if err != nil {
		return nil, false, wrapPartError(canonical, "", err)
	}
	source.lenientCmap = lenient
	if lenient {
		source.deferCmapWarn = true
	}
	return source, obfuscated, nil
}

// wrapWarning 为警告回调附加互斥保护，确保并发读取或渲染时串行触发
// 入参: fn 原始警告回调
// 返回: func(Diagnostic) 线程安全的警告回调
func wrapWarning(fn func(Diagnostic)) func(Diagnostic) {
	if fn == nil {
		return nil
	}
	var mu sync.Mutex
	return func(diag Diagnostic) {
		mu.Lock()
		defer mu.Unlock()
		fn(diag)
	}
}

// emitWarning 在配置警告回调时上报单条非标准恢复诊断信息
// 入参: fn 警告回调, diag 诊断记录
func emitWarning(fn func(Diagnostic), diag Diagnostic) {
	if fn != nil {
		fn(diag)
	}
}

// newWarningBuffer 在启用警告回调时创建带去重的暂存收集器，供调用方在操作完全成功后统一提交诊断
// 入参: warning 外部警告回调，nil表示严格模式
// 返回: func(Diagnostic) 暂存收集回调，严格模式返回nil, func() 提交暂存诊断的刷新函数
func newWarningBuffer(warning func(Diagnostic)) (func(Diagnostic), func()) {
	if warning == nil {
		return nil, func() {}
	}
	var mu sync.Mutex
	var pending []Diagnostic
	seen := make(map[Diagnostic]struct{})
	collect := func(diag Diagnostic) {
		mu.Lock()
		defer mu.Unlock()
		if _, dup := seen[diag]; dup {
			return
		}
		seen[diag] = struct{}{}
		pending = append(pending, diag)
	}
	flush := func() {
		mu.Lock()
		items := pending
		pending = nil
		mu.Unlock()
		for _, diag := range items {
			emitWarning(warning, diag)
		}
	}
	return collect, flush
}

// mergeWarning 合并两组警告回调，优先使用显式覆盖，否则继承基础回调
// 入参: base 基础警告回调, override 显式警告回调
// 返回: func(Diagnostic) 生效的警告回调
func mergeWarning(base, override func(Diagnostic)) func(Diagnostic) {
	if override != nil {
		return wrapWarning(override)
	}
	return base
}

// mergeLimits 以非零字段覆盖现有资源上限，不改变调用方数据
// 入参: base 原始上限, override 待覆盖字段
// 返回: Limits 合并后的上限
func mergeLimits(base, override Limits) Limits {
	if override.MaxPartBytes != 0 {
		base.MaxPartBytes = override.MaxPartBytes
	}
	if override.MaxPackageBytes != 0 {
		base.MaxPackageBytes = override.MaxPackageBytes
	}
	if override.MaxMetadataBytes != 0 {
		base.MaxMetadataBytes = override.MaxMetadataBytes
	}
	if override.MaxPartCount != 0 {
		base.MaxPartCount = override.MaxPartCount
	}
	if override.MaxXMLDepth != 0 {
		base.MaxXMLDepth = override.MaxXMLDepth
	}
	if override.MaxXMLNodes != 0 {
		base.MaxXMLNodes = override.MaxXMLNodes
	}
	if override.MaxXMLBindings != 0 {
		base.MaxXMLBindings = override.MaxXMLBindings
	}
	if override.MaxPageCount != 0 {
		base.MaxPageCount = override.MaxPageCount
	}
	return base
}

// validateLimits 检查资源上限均为正值，供读取和编码路径使用
// 入参: limits 已合并默认值的资源上限
// 返回: error 非法上限错误
func validateLimits(limits Limits) error {
	if limits.MaxPartBytes < 1 || limits.MaxPackageBytes < 1 || limits.MaxMetadataBytes < 1 || limits.MaxPartCount < 1 || limits.MaxXMLDepth < 1 || limits.MaxXMLNodes < 1 || limits.MaxXMLBindings < 1 || limits.MaxPageCount < 1 {
		return fmt.Errorf("%w: limits must be positive", ErrInvalid)
	}
	return nil
}

// makeClosedContextDone 创建并立即关闭共享取消信号Channel
// 返回: chan struct{} 已关闭的Channel
func makeClosedContextDone() chan struct{} {
	ch := make(chan struct{})
	close(ch)
	return ch
}

// checkContext 检查可选取消Context，不创建额外执行任务
// 入参: ctx 可选Context
// 返回: error 取消错误
func checkContext(ctx context.Context) error {
	if ctx != nil {
		return ctx.Err()
	}
	return nil
}

// normalizeContext 将nil Context回退为context.Background
// 入参: ctx 可选Context
// 返回: context.Context 非空Context
func normalizeContext(ctx context.Context) context.Context {
	if ctx == nil {
		return context.Background()
	}
	return ctx
}

// mergeContext 合并优先与辅助Context，任一取消均立即冻结首个错误并保留双侧Value链
// 入参: primary 优先Context, secondary 辅助Context
// 返回: context.Context 合并后的非空Context, func() 释放关联的清理函数
func mergeContext(primary, secondary context.Context) (context.Context, func()) {
	if primary == nil {
		return normalizeContext(secondary), func() {}
	}
	if secondary == nil {
		return primary, func() {}
	}
	if err := primary.Err(); err != nil {
		return &mergedContext{primary: primary, secondary: secondary, done: closedContextDone, err: err}, func() {}
	}
	if err := secondary.Err(); err != nil {
		return &mergedContext{primary: primary, secondary: secondary, done: closedContextDone, err: err}, func() {}
	}
	if secondary.Done() == nil {
		return &mergedContext{primary: primary, secondary: secondary, delegate: primary}, func() {}
	}
	if primary.Done() == nil {
		return &mergedContext{primary: primary, secondary: secondary, delegate: secondary}, func() {}
	}
	merged := &mergedContext{primary: primary, secondary: secondary, done: make(chan struct{})}
	finish := func(source context.Context) {
		merged.once.Do(func() {
			err := source.Err()
			if err == nil {
				err = primary.Err()
			}
			if err == nil {
				err = secondary.Err()
			}
			merged.err = err
			close(merged.done)
		})
	}
	stopPrimary := context.AfterFunc(primary, func() { finish(primary) })
	stopSecondary := context.AfterFunc(secondary, func() { finish(secondary) })
	return merged, func() {
		stopPrimary()
		stopSecondary()
	}
}

// resolveXPSWorkers 根据请求并发上限与任务数确定有效工作数，单任务或单核直接返回1
// 入参: requested 请求并发上限，零值取当前CPU核数, tasks 待执行任务数
// 返回: int 最终并发工作数
func resolveXPSWorkers(requested, tasks int) int {
	if tasks <= 1 || requested == 1 {
		return 1
	}
	workers := requested
	if workers <= 0 {
		workers = runtime.GOMAXPROCS(0)
	}
	return min(tasks, workers)
}

// budgetXPSWorkers 根据可用内存或像素预算与单个工作区开销收缩并发度，最小保底为1
// 入参: workers 目标并发数, available 可用预算额度, perWorker 单个并发工作区开销
// 返回: int 预算安全范围内的并发数
func budgetXPSWorkers(workers int, available, perWorker uint64) int {
	if workers <= 1 {
		return 1
	}
	if perWorker == 0 {
		return workers
	}
	allowed := available / perWorker
	if allowed <= 1 {
		return 1
	}
	if allowed < uint64(workers) {
		return int(allowed)
	}
	return workers
}

// runXPSWorkerSlots 使用有界并发池执行独立任务并分配独占槽位，子Goroutine发生panic时汇总后重抛
// 入参: ctx 非空取消Context, workers 最大并发数, tasks 任务总数, fn 接收Context、槽位号与任务号的回调
// 返回: error 首个真实错误或Context取消错误
func runXPSWorkerSlots(ctx context.Context, workers, tasks int, fn func(context.Context, int, int) error) error {
	if fn == nil {
		return fmt.Errorf("%w: nil worker function", ErrInvalid)
	}
	if err := checkContext(ctx); err != nil {
		return err
	}
	if tasks <= 0 {
		return nil
	}
	if workers <= 1 || tasks <= 1 {
		for task := range tasks {
			if err := checkContext(ctx); err != nil {
				return err
			}
			if err := fn(ctx, 0, task); err != nil {
				return err
			}
		}
		return checkContext(ctx)
	}
	workers = min(workers, tasks)
	runCtx, cancel := context.WithCancel(ctx)
	defer cancel()
	var next atomic.Int64
	var errMu sync.Mutex
	var firstErr error
	firstTask := tasks
	hasRealErr := false
	var panicVal any
	hasPanic := false
	panicTask := tasks
	recordErr := func(task int, taskErr error) {
		isCancelErr := errors.Is(taskErr, context.Canceled) || errors.Is(taskErr, context.DeadlineExceeded)
		errMu.Lock()
		if firstErr == nil || !isCancelErr && !hasRealErr || (!isCancelErr || !hasRealErr) && task < firstTask {
			firstErr = taskErr
			firstTask = task
			hasRealErr = !isCancelErr
		}
		errMu.Unlock()
		cancel()
	}
	recordPanic := func(task int, recovered any) {
		errMu.Lock()
		if !hasPanic || task < panicTask {
			hasPanic = true
			panicTask = task
			panicVal = recovered
		}
		errMu.Unlock()
		cancel()
	}
	runSlot := func(slot int) {
		task := -1
		completed := false
		defer func() {
			if !completed {
				recordPanic(task, recover())
			}
		}()
		for runCtx.Err() == nil {
			idx := int(next.Add(1) - 1)
			if idx >= tasks {
				break
			}
			task = idx
			if taskErr := fn(runCtx, slot, idx); taskErr != nil {
				recordErr(idx, taskErr)
				break
			}
		}
		completed = true
	}
	var wg sync.WaitGroup
	wg.Add(workers - 1)
	for slot := 1; slot < workers; slot++ {
		go func() {
			defer wg.Done()
			runSlot(slot)
		}()
	}
	runSlot(0)
	wg.Wait()
	if hasPanic {
		panic(panicVal)
	}
	if firstErr != nil {
		return firstErr
	}
	return checkContext(ctx)
}

// String 返回文档格式的可读名称
// 返回: string 格式名称
func (f Format) String() string {
	switch f {
	case FormatXPS:
		return "xps"
	case FormatOpenXPS:
		return "openxps"
	default:
		return "unknown"
	}
}

// Error 返回包含部件位置的错误信息
// 返回: string 错误信息
func (e *PartError) Error() string {
	if e == nil {
		return "<nil>"
	}
	if e.Element != "" {
		return fmt.Sprintf("%s <%s>: %v", e.Part, e.Element, e.Err)
	}
	return fmt.Sprintf("%s: %v", e.Part, e.Err)
}

// Unwrap 返回原始错误
// 返回: error 原始错误
func (e *PartError) Unwrap() error {
	if e == nil {
		return nil
	}
	return e.Err
}

// Deadline 返回主副Context中更早的截止时间
// 返回: time.Time 截止时间, bool 是否存在截止时间
func (m *mergedContext) Deadline() (time.Time, bool) {
	pDeadline, pOK := m.primary.Deadline()
	sDeadline, sOK := m.secondary.Deadline()
	if !pOK {
		return sDeadline, sOK
	}
	if !sOK || !sDeadline.Before(pDeadline) {
		return pDeadline, true
	}
	return sDeadline, true
}

// Done 返回任一Context取消时关闭的Channel
// 返回: <-chan struct{} 取消信号Channel
func (m *mergedContext) Done() <-chan struct{} {
	if m.delegate != nil {
		return m.delegate.Done()
	}
	return m.done
}

// Err 在Done关闭前恒返回nil，关闭后恒返回首次冻结的取消错误
// 返回: error 取消错误
func (m *mergedContext) Err() error {
	if m.delegate != nil {
		return m.delegate.Err()
	}
	select {
	case <-m.done:
		return m.err
	default:
		return nil
	}
}

// Value 优先从主Context读取键值，未命中时回退副Context
// 入参: key 查询键
// 返回: any 对应键值
func (m *mergedContext) Value(key any) any {
	if value := m.primary.Value(key); value != nil {
		return value
	}
	return m.secondary.Value(key)
}

// Close 关闭阅读器，等待正在进行的读取结束后释放自有文件与全部跨页共享缓存
// 返回: error 错误信息
func (r *Reader) Close() error {
	if r == nil {
		return nil
	}
	r.mu.Lock()
	defer r.mu.Unlock()
	if r.closed {
		return nil
	}
	r.closed = true
	if r.memOnly && r.readDrained != nil {
		needWait := false
		for {
			old := r.readState.Load()
			next := old | readerStateClosedBit
			if old&readerStateCountMask != 0 {
				next |= readerStateWaitBit
			}
			if r.readState.CompareAndSwap(old, next) {
				needWait = next&readerStateWaitBit != 0
				break
			}
		}
		if needWait {
			<-r.readDrained
		}
	}
	r.pkgPtr.Store(nil)
	r.pkg = nil
	r.fixedXML = nil
	if r.fontCache != nil {
		r.fontCache.clear()
	}
	if r.imageCache != nil {
		r.imageCache.clear()
	}
	if r.colorCache != nil {
		r.colorCache.clear()
	}
	if r.dictCache != nil {
		r.dictCache.clear()
	}
	if r.linkCache != nil {
		r.linkCache.clear()
	}
	if r.imageExtentCache != nil {
		r.imageExtentCache.clear()
	}
	closer := r.closer
	r.closer = nil
	if closer != nil {
		return closer.Close()
	}
	return nil
}

// Format 返回文档格式
// 返回: Format 文档格式
func (r *Reader) Format() Format {
	if r == nil {
		return FormatUnknown
	}
	return r.format
}

// DocumentCount 返回文档数量
// 返回: int 文档数量
func (r *Reader) DocumentCount() int {
	if r == nil {
		return 0
	}
	return len(r.documents)
}

// PageCount 返回文档序列中的页面总数
// 返回: int 页面总数
func (r *Reader) PageCount() int {
	if r == nil {
		return 0
	}
	return len(r.pages)
}

// Document 返回指定文档的索引信息副本
// 入参: docIndex 从零开始的文档序号
// 返回: Document 文档索引, error 错误信息
func (r *Reader) Document(docIndex int) (Document, error) {
	_, release, err := r.readAcquire()
	if err != nil {
		return Document{}, err
	}
	defer release()
	if docIndex < 0 || docIndex >= len(r.documents) {
		return Document{}, fmt.Errorf("%w: document index out of range: %d", ErrInvalid, docIndex)
	}
	doc := r.documents[docIndex]
	doc.Pages = append([]PageReference(nil), doc.Pages...)
	for i := range doc.Pages {
		doc.Pages[i].LinkTargets = append([]string(nil), doc.Pages[i].LinkTargets...)
	}
	return doc, nil
}

// ReadPart 返回部件数据，不解析或获取外部资源
// 入参: ctx 取消Context，nil采用Background, name 部件名称
// 返回: []byte 部件数据, error 错误信息
func (r *Reader) ReadPart(ctx context.Context, name string) ([]byte, error) {
	ctx = normalizeContext(ctx)
	pkg, release, err := r.readAcquire()
	if err != nil {
		return nil, err
	}
	defer release()
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return pkg.readPartContext(ctx, name)
}

// Relationships 返回指定部件的关系，包级关系使用斜线作为来源
// 入参: ctx 取消Context，nil采用Background, source 来源部件
// 返回: []Relationship 关系列表, error 错误信息
func (r *Reader) Relationships(ctx context.Context, source string) ([]Relationship, error) {
	ctx = normalizeContext(ctx)
	pkg, release, err := r.readAcquire()
	if err != nil {
		return nil, err
	}
	defer release()
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if source != "/" && pkg.warning != nil {
		canonical, err := opcPartName(source)
		if err != nil {
			return nil, err
		}
		if !opcRelationshipName(canonical) {
			key := strings.ToLower(canonical)
			if _, exists := pkg.parts[key]; exists && pkg.declaredContentType(pkg.names[key]) == "" {
				return nil, &PartError{Part: pkg.names[key], Err: fmt.Errorf("%w: no content type", ErrInvalid)}
			}
		}
	}
	return pkg.relationshipsContext(ctx, source)
}

// readAcquire 校验阅读器状态并返回当前不可变包视图及配对释放回调，内存只读模式使用无锁活跃读引用计数，外部输入模式回退读锁
// 返回: *packageReader 有效包视图, func() 配对释放回调, error 空、已关闭或未初始化错误
func (r *Reader) readAcquire() (*packageReader, func(), error) {
	if r == nil {
		return nil, nil, fmt.Errorf("%w: nil reader", ErrInvalid)
	}
	if r.memOnly && r.readDrained != nil {
		if r.readState.Load()&readerStateClosedBit != 0 {
			return nil, nil, ErrClosed
		}
		if r.readState.Add(1)&readerStateClosedBit != 0 {
			r.releaseMemRead()
			return nil, nil, ErrClosed
		}
		pkg := r.pkgPtr.Load()
		if pkg == nil {
			r.releaseMemRead()
			if r.readState.Load()&readerStateClosedBit != 0 {
				return nil, nil, ErrClosed
			}
			return nil, nil, fmt.Errorf("%w: uninitialized reader", ErrInvalid)
		}
		release := r.releaseMemFn
		if release == nil {
			release = r.releaseMemRead
		}
		return pkg, release, nil
	}
	if err := r.readLock(); err != nil {
		return nil, nil, err
	}
	release := r.releaseLockFn
	if release == nil {
		release = r.mu.RUnlock
	}
	return r.pkg, release, nil
}

// readAcquireFast 零分配获取只读包视图并指示是否持有内存原子引用计数，须与readReleaseFast成对调用
// 返回: *packageReader 有效包视图, bool 是否为内存只读引用模式, error 空、已关闭或未初始化错误
func (r *Reader) readAcquireFast() (*packageReader, bool, error) {
	if r == nil {
		return nil, false, fmt.Errorf("%w: nil reader", ErrInvalid)
	}
	if r.memOnly && r.readDrained != nil {
		if r.readState.Load()&readerStateClosedBit != 0 {
			return nil, false, ErrClosed
		}
		if r.readState.Add(1)&readerStateClosedBit != 0 {
			r.releaseMemRead()
			return nil, false, ErrClosed
		}
		pkg := r.pkgPtr.Load()
		if pkg == nil {
			r.releaseMemRead()
			if r.readState.Load()&readerStateClosedBit != 0 {
				return nil, false, ErrClosed
			}
			return nil, false, fmt.Errorf("%w: uninitialized reader", ErrInvalid)
		}
		return pkg, true, nil
	}
	if err := r.readLock(); err != nil {
		return nil, false, err
	}
	return r.pkg, false, nil
}

// readReleaseFast 释放由readAcquireFast获取的内存只读引用或读锁
// 入参: mem 是否为内存只读引用模式
func (r *Reader) readReleaseFast(mem bool) {
	if mem {
		r.releaseMemRead()
		return
	}
	r.mu.RUnlock()
}

// releaseMemRead 释放一次内存只读活跃读引用，并在关闭等待且引用归零时唤醒Close
func (r *Reader) releaseMemRead() {
	if r.readState.Add(-1) == readerStateClosedBit|readerStateWaitBit {
		r.readDrainedOnce.Do(func() { close(r.readDrained) })
	}
}

// readLock 校验阅读器状态并获取读锁，成功返回后调用方须立即通过defer释放读锁
// 返回: error 空、已关闭或未初始化错误
func (r *Reader) readLock() error {
	if r == nil {
		return fmt.Errorf("%w: nil reader", ErrInvalid)
	}
	r.mu.RLock()
	if r.closed {
		r.mu.RUnlock()
		return ErrClosed
	}
	if r.pkg == nil {
		r.mu.RUnlock()
		return fmt.Errorf("%w: uninitialized reader", ErrInvalid)
	}
	return nil
}

// bufferedWarningView 为持有读锁的调用构造绑定独立警告暂存缓冲的临时阅读器视图与提交回调
// 返回: *Reader 独立警告缓冲阅读器视图, func() 成功后统一刷出警告的回调
func (r *Reader) bufferedWarningView() (*Reader, func()) {
	if r.warning == nil {
		return r, func() {}
	}
	collect, flush := newWarningBuffer(r.warning)
	pkg := *r.pkg
	pkg.warning = collect
	return &Reader{
		pkg:              &pkg,
		format:           r.format,
		limits:           r.limits,
		warning:          collect,
		sequence:         r.sequence,
		documents:        r.documents,
		pages:            r.pages,
		namedLinkPage:    r.namedLinkPage,
		docNamedLinkPage: r.docNamedLinkPage,
		pageIndexByPart:  r.pageIndexByPart,
		docRangeByPart:   r.docRangeByPart,
		fixedXML:         r.fixedXML,
		fontCache:        r.fontCache,
		imageCache:       r.imageCache,
		colorCache:       r.colorCache,
		dictCache:        r.dictCache,
		linkCache:        r.linkCache,
		imageExtentCache: r.imageExtentCache,
	}, flush
}

// loadCachedFontSource 通过跨页有界共享LRU缓存与singleflight获取只读fontSource，仅未命中时短暂持读锁读取与解混淆
// 入参: ctx 取消Context, part 字体部件URI, index 字体集合索引, maxBytes 本次调用允许的字节预算上限
// 返回: *fontSource 共享只读字体源, bool 原字体部件是否为ODTTF混淆格式, error 读取、解析、预算、关闭或取消错误
func (r *Reader) loadCachedFontSource(ctx context.Context, part string, index uint32, maxBytes int64) (*fontSource, bool, error) {
	return r.loadCachedFontSourceMode(ctx, part, index, maxBytes, false)
}

// loadCachedFontSourceMode 按调用方是否已持读锁复用跨页共享只读字体LRU缓存，避免sync.RWMutex递归读锁
// 入参: ctx 取消Context, part 字体部件URI, index 字体集合索引, maxBytes 本次调用允许的字节预算上限, locked 调用方是否已持Reader读锁
// 返回: *fontSource 共享只读字体源, bool 原字体部件是否为ODTTF混淆格式, error 读取、解析、预算、关闭或取消错误
func (r *Reader) loadCachedFontSourceMode(ctx context.Context, part string, index uint32, maxBytes int64, locked bool) (*fontSource, bool, error) {
	canonical, err := opcPartName(part)
	if err != nil {
		return nil, false, wrapPartError(part, "", err)
	}
	partKey := strings.ToLower(canonical)
	lenient := r.warning != nil
	key := readerFontKey{part: partKey, index: index, lenient: lenient}
	cache := r.fontCache
	if cache == nil {
		if locked {
			return r.loadUncachedFontSourceLocked(ctx, canonical, index, maxBytes, r.warning, lenient)
		}
		return r.loadUncachedFontSource(ctx, canonical, index, maxBytes, r.warning, lenient)
	}
	for {
		cache.mu.RLock()
		closed := cache.closed
		src := cache.faces[key]
		entry := cache.data[partKey]
		isHead := entry != nil && cache.head == entry
		cache.mu.RUnlock()
		if closed {
			return nil, false, ErrClosed
		}
		if src != nil {
			if maxBytes >= 0 && int64(len(src.face.data)) > maxBytes {
				return nil, false, wrapPartError(canonical, "", fmt.Errorf("%w: font byte budget", ErrLimit))
			}
			if entry != nil && !isHead {
				cache.mu.Lock()
				if !cache.closed && cache.data[partKey] == entry {
					cache.touchLocked(entry)
				}
				cache.mu.Unlock()
			}
			obf := false
			if entry != nil {
				obf = entry.obfuscated
			}
			return src, obf, nil
		}
		cache.mu.Lock()
		if cache.closed {
			cache.mu.Unlock()
			return nil, false, ErrClosed
		}
		if src = cache.faces[key]; src != nil {
			entry = cache.data[partKey]
			obf := false
			if entry != nil {
				cache.touchLocked(entry)
				obf = entry.obfuscated
			}
			cache.mu.Unlock()
			if maxBytes >= 0 && int64(len(src.face.data)) > maxBytes {
				return nil, false, wrapPartError(canonical, "", fmt.Errorf("%w: font byte budget", ErrLimit))
			}
			return src, obf, nil
		}
		if existing := cache.inflight[key]; existing != nil {
			cache.mu.Unlock()
			select {
			case <-existing.done:
			case <-ctx.Done():
				return nil, false, ctx.Err()
			}
			if existing.panicked {
				return nil, false, existing.err
			}
			if existing.err == nil && existing.source != nil {
				if maxBytes >= 0 && int64(len(existing.source.face.data)) > maxBytes {
					return nil, false, wrapPartError(canonical, "", fmt.Errorf("%w: font byte budget", ErrLimit))
				}
				return existing.source, existing.obfuscated, nil
			}
			if errors.Is(existing.err, context.Canceled) || errors.Is(existing.err, context.DeadlineExceeded) || errors.Is(existing.err, ErrLimit) {
				if err := checkContext(ctx); err != nil {
					return nil, false, err
				}
				continue
			}
			return nil, false, existing.err
		}
		call := &readerFontCall{done: make(chan struct{})}
		if cache.inflight == nil {
			cache.inflight = make(map[readerFontKey]*readerFontCall)
		}
		cache.inflight[key] = call
		cachedData := cache.data[partKey]
		cache.mu.Unlock()
		var loadedSrc *fontSource
		var loadedObf bool
		var loadErr error
		done := false
		func() {
			defer func() {
				cache.mu.Lock()
				delete(cache.inflight, key)
				if !done {
					if loadErr == nil {
						call.panicked = true
						call.err = errCacheSingleflightPanicked
					} else {
						call.err = loadErr
					}
				} else if loadErr == nil && loadedSrc != nil {
					if !cache.closed {
						cache.storeLocked(partKey, key, loadedSrc, loadedObf)
					}
					call.source, call.obfuscated = loadedSrc, loadedObf
				} else {
					call.err = loadErr
				}
				close(call.done)
				cache.mu.Unlock()
			}()
			if cachedData != nil {
				if maxBytes >= 0 && int64(len(cachedData.data)) > maxBytes {
					loadErr = wrapPartError(canonical, "", fmt.Errorf("%w: font byte budget", ErrLimit))
					return
				}
				var face *fontFace
				face, loadErr = parseFontFace(cachedData.data, index)
				if loadErr != nil {
					loadErr = wrapPartError(canonical, "", loadErr)
					return
				}
				loadedSrc, loadErr = newFontSourceWithWarning(face, canonical, cache.warning)
				if loadErr != nil {
					loadErr = wrapPartError(canonical, "", loadErr)
					return
				}
				loadedSrc.lenientCmap = key.lenient
				if key.lenient {
					loadedSrc.deferCmapWarn = true
				}
				loadedObf = cachedData.obfuscated
				done = true
				return
			}
			if locked {
				loadedSrc, loadedObf, loadErr = r.loadUncachedFontSourceLocked(ctx, canonical, index, maxBytes, cache.warning, key.lenient)
			} else {
				loadedSrc, loadedObf, loadErr = r.loadUncachedFontSource(ctx, canonical, index, maxBytes, cache.warning, key.lenient)
			}
			done = true
		}()
		if loadErr != nil {
			return nil, false, loadErr
		}
		return loadedSrc, loadedObf, nil
	}
}

// loadUncachedFontSource 在无锁只读视图或短暂读锁保护下读取、解混淆并构造只读字体源
// 入参: ctx 取消Context, canonical 规范化字体部件URI, index 字体集合索引, maxBytes 字节预算上限, warn 持久警告回调, lenient 是否启用宽松cmap解析
// 返回: *fontSource 只读字体源, bool 是否原为ODTTF混淆格式, error 读取、解析、预算、关闭或取消错误
func (r *Reader) loadUncachedFontSource(ctx context.Context, canonical string, index uint32, maxBytes int64, warn func(Diagnostic), lenient bool) (*fontSource, bool, error) {
	pkg, release, err := r.readAcquire()
	if err != nil {
		return nil, false, err
	}
	defer release()
	return loadUncachedFontSourceWithPkg(ctx, pkg, canonical, index, maxBytes, warn, lenient)
}

// loadUncachedFontSourceLocked 在调用方已持读锁时直接读取、解混淆并构造只读字体源
// 入参: ctx 取消Context, canonical 规范化字体部件URI, index 字体集合索引, maxBytes 字节预算上限, warn 持久警告回调, lenient 是否启用宽松cmap解析
// 返回: *fontSource 只读字体源, bool 是否原为ODTTF混淆格式, error 读取、解析、预算、关闭或取消错误
func (r *Reader) loadUncachedFontSourceLocked(ctx context.Context, canonical string, index uint32, maxBytes int64, warn func(Diagnostic), lenient bool) (*fontSource, bool, error) {
	return loadUncachedFontSourceWithPkg(ctx, r.pkg, canonical, index, maxBytes, warn, lenient)
}

// clear 清空所有缓存字体字节与解析后的字体面并标记关闭，在Reader.Close期间调用
func (c *readerFontCache) clear() {
	if c == nil {
		return
	}
	c.mu.Lock()
	c.closed = true
	c.data = nil
	c.head = nil
	c.tail = nil
	c.faces = nil
	c.partFaces = nil
	c.inflight = nil
	c.usedBytes = 0
	c.mu.Unlock()
}

// touchLocked 将命中的字体数据节点移至LRU双向链表头部
// 入参: node 命中的字体数据缓存节点
func (c *readerFontCache) touchLocked(node *readerCachedFontData) {
	if c.head == node {
		return
	}
	if node.prev != nil {
		node.prev.next = node.next
	}
	if node.next != nil {
		node.next.prev = node.prev
	}
	if c.tail == node {
		c.tail = node.prev
	}
	node.prev = nil
	node.next = c.head
	if c.head != nil {
		c.head.prev = node
	} else {
		c.tail = node
	}
	c.head = node
}

// storeLocked 在持有写锁时按有界字节预算与LRU淘汰策略写入字体字节与解析后的只读字体源
// 入参: partKey 小写规范部件键, key 字体面缓存键, src 只读字体源, obfuscated 是否为ODTTF混淆字体
func (c *readerFontCache) storeLocked(partKey string, key readerFontKey, src *fontSource, obfuscated bool) {
	if c.maxBytes <= 0 {
		return
	}
	raw := src.face.data
	size := int64(len(raw))
	if size > c.maxBytes {
		return
	}
	if c.data == nil {
		c.data = make(map[string]*readerCachedFontData)
		c.faces = make(map[readerFontKey]*fontSource)
		c.partFaces = make(map[string][]readerFontKey)
	}
	if existing := c.data[partKey]; existing != nil {
		c.touchLocked(existing)
	} else {
		for c.tail != nil && c.usedBytes+size > c.maxBytes {
			victim := c.tail
			c.tail = victim.prev
			if c.tail != nil {
				c.tail.next = nil
			} else {
				c.head = nil
			}
			victim.prev, victim.next = nil, nil
			delete(c.data, victim.partKey)
			c.usedBytes -= int64(len(victim.data))
			for _, fk := range c.partFaces[victim.partKey] {
				delete(c.faces, fk)
			}
			delete(c.partFaces, victim.partKey)
		}
		node := &readerCachedFontData{partKey: partKey, data: raw, obfuscated: obfuscated, next: c.head}
		if c.head != nil {
			c.head.prev = node
		} else {
			c.tail = node
		}
		c.head = node
		c.data[partKey] = node
		c.usedBytes += size
	}
	if _, exists := c.faces[key]; !exists {
		c.faces[key] = src
		c.partFaces[partKey] = append(c.partFaces[partKey], key)
	}
}

// clear 清空所有缓存页锚点并标记关闭，在Reader.Close期间调用
func (c *readerLinkCache) clear() {
	if c == nil {
		return
	}
	c.mu.Lock()
	c.closed = true
	c.pages = nil
	c.inflight = nil
	c.mu.Unlock()
}

// clear 清空跨页图像物理尺寸缓存并标记关闭，在Reader.Close期间调用
func (c *readerImageExtentCache) clear() {
	if c == nil {
		return
	}
	c.mu.Lock()
	c.closed = true
	c.entries = nil
	c.mu.Unlock()
}

// get 查询已缓存的图像96DPI物理尺寸
// 入参: key 小写规范部件键
// 返回: walkImageExtent 缓存尺寸, bool 是否命中
func (c *readerImageExtentCache) get(key string) (walkImageExtent, bool) {
	if c == nil {
		return walkImageExtent{}, false
	}
	c.mu.RLock()
	if c.closed || c.entries == nil {
		c.mu.RUnlock()
		return walkImageExtent{}, false
	}
	v, ok := c.entries[key]
	c.mu.RUnlock()
	return v, ok
}

// set 写入指定图像的96DPI物理尺寸缓存
// 入参: key 小写规范部件键, extent 图像物理尺寸
func (c *readerImageExtentCache) set(key string, extent walkImageExtent) {
	if c == nil {
		return
	}
	c.mu.Lock()
	if !c.closed {
		if c.entries == nil {
			c.entries = make(map[string]walkImageExtent)
		}
		c.entries[key] = extent
	}
	c.mu.Unlock()
}

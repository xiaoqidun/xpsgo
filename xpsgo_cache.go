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
	"crypto/sha256"
	"errors"
	"fmt"
	"strings"
	"sync"
)

// 阅读器跨页共享图像、色彩与外部资源字典缓存的默认有界字节预算上限
const (
	defaultReaderImageCacheBytes int64 = 128 << 20
	defaultReaderColorCacheBytes int64 = 32 << 20
	defaultReaderDictCacheBytes  int64 = 32 << 20
)

// errCacheSingleflightPanicked 表示共享缓存singleflight执行者发生panic导致并发加载中止
var errCacheSingleflightPanicked = errors.New("xpsgo: cache singleflight panicked")

// readerImageKey 按规范小写部件键与宽松恢复标志区分跨页共享解码图像
type readerImageKey struct {
	part    string
	lenient bool
}

// readerImageEntry 保存单张跨页共享只读解码图像、预算元数据、诊断记录及LRU双链指针
type readerImageEntry struct {
	key        readerImageKey
	image      *rasterImage
	rawBytes   int64
	pixelUnits uint64
	estBytes   int64
	diags      []Diagnostic
	prev       *readerImageEntry
	next       *readerImageEntry
}

// readerImageCall 协调并发解码同一图像部件的singleflight单次执行状态
type readerImageCall struct {
	done     chan struct{}
	entry    *readerImageEntry
	err      error
	panicked bool
}

// readerImageCache 为Reader提供受RWMutex与singleflight保护的有界字节预算LRU跨页图像缓存
type readerImageCache struct {
	mu        sync.RWMutex
	maxBytes  int64
	usedBytes int64
	entries   map[readerImageKey]*readerImageEntry
	head      *readerImageEntry
	tail      *readerImageEntry
	inflight  map[readerImageKey]*readerImageCall
	closed    bool
}

// readerColorEntry 保存单个包内或内嵌ICC配置的解析结果、各渲染意图转换及LRU双链指针
type readerColorEntry struct {
	key             string
	profile         *iccProfile
	profileErr      error
	unusable        bool
	rawBytes        int64
	estBytes        int64
	transforms      [4]*iccTransform
	transformErrors [4]error
	prev            *readerColorEntry
	next            *readerColorEntry
}

// readerColorCall 协调并发解析同一ICC配置的singleflight单次执行状态
type readerColorCall struct {
	done     chan struct{}
	entry    *readerColorEntry
	err      error
	panicked bool
}

// readerColorCache 为Reader提供受RWMutex与singleflight保护的有界字节预算LRU跨页ICC与转换缓存
type readerColorCache struct {
	mu        sync.RWMutex
	maxBytes  int64
	usedBytes int64
	entries   map[string]*readerColorEntry
	head      *readerColorEntry
	tail      *readerColorEntry
	inflight  map[string]*readerColorCall
	closed    bool
}

// readerDictKey 按规范小写部件键与文档方言区分外部资源字典缓存条目
type readerDictKey struct {
	part   string
	format Format
}

// readerDictEntry 保存外部资源字典预处理只读XML根、预解析作用域、必需资源依赖及LRU双链指针
type readerDictEntry struct {
	key          readerDictKey
	part         string
	root         *xmlElement
	graph        *resourceGraph
	scope        *resourceScope
	deps         []requiredResource
	partBytes    int64
	nodeCount    int
	maxDepth     int
	estBytes     int64
	prev         *readerDictEntry
	next         *readerDictEntry
	flatGraphMu  sync.Mutex
	flatGraphErr error
	flatReady    bool
}

// readerDictCall 协调并发加载同一外部资源字典的singleflight单次执行状态
type readerDictCall struct {
	done     chan struct{}
	entry    *readerDictEntry
	err      error
	panicked bool
}

// readerDictCache 为Reader提供受RWMutex与singleflight保护的有界字节预算LRU外部字典缓存
type readerDictCache struct {
	mu        sync.RWMutex
	maxBytes  int64
	usedBytes int64
	entries   map[readerDictKey]*readerDictEntry
	head      *readerDictEntry
	tail      *readerDictEntry
	inflight  map[readerDictKey]*readerDictCall
	closed    bool
}

// newReaderImageCache 创建指定字节预算上限的阅读器跨页只读图像LRU缓存
// 入参: maxBytes 缓存字节预算上限
// 返回: *readerImageCache 图像缓存实例
func newReaderImageCache(maxBytes int64) *readerImageCache {
	if maxBytes < 0 {
		maxBytes = 0
	}
	return &readerImageCache{maxBytes: maxBytes}
}

// newReaderColorCache 创建指定字节预算上限的阅读器跨页只读色彩配置LRU缓存
// 入参: maxBytes 缓存字节预算上限
// 返回: *readerColorCache 色彩缓存实例
func newReaderColorCache(maxBytes int64) *readerColorCache {
	if maxBytes < 0 {
		maxBytes = 0
	}
	return &readerColorCache{maxBytes: maxBytes}
}

// newReaderDictCache 创建指定字节预算上限的阅读器跨页外部资源字典LRU缓存
// 入参: maxBytes 缓存字节预算上限
// 返回: *readerDictCache 字典缓存实例
func newReaderDictCache(maxBytes int64) *readerDictCache {
	if maxBytes < 0 {
		maxBytes = 0
	}
	return &readerDictCache{maxBytes: maxBytes}
}

// estimateRasterImageBytes 估算解码后只读图像在内存中的常驻字节占用，供LRU有界淘汰核算
// 入参: img 已解码图像, rawBytes 原部件字节长度
// 返回: int64 估算常驻字节数
func estimateRasterImageBytes(img *rasterImage, rawBytes int64) int64 {
	if img == nil {
		return max(rawBytes, 1)
	}
	units := img.pixelUnits()
	var est int64
	if img.jxr != nil {
		est = rawBytes
		if img.jxr.direct != nil {
			est += int64(min(units, uint64(1<<30))) * 4
		} else {
			est += int64(min(units, uint64(1<<30))) * 8
		}
	} else if img.native != nil {
		if img.native.floating != nil {
			est = int64(len(img.native.floating)) * 8
		} else {
			est = int64(len(img.native.values)) * 2
		}
	} else {
		est = int64(min(units, uint64(1<<30))) * 4
	}
	est += int64(len(img.profile)) + 256
	if est < rawBytes {
		est = rawBytes
	}
	return max(est, 1)
}

// estimateXMLElementTreeStats 统计只读XML子树的节点数、最大深度与估算字节占用
// 入参: root XML子树根节点
// 返回: int 节点总数, int 最大深度, int64 估算内存字节数
func estimateXMLElementTreeStats(root *xmlElement) (int, int, int64) {
	if root == nil {
		return 0, 0, 0
	}
	type frame struct {
		node  *xmlElement
		depth int
	}
	stack := make([]frame, 1, 32)
	stack[0] = frame{node: root, depth: 1}
	nodes, maxDepth := 0, 0
	var est int64
	for len(stack) > 0 {
		top := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if top.node == nil {
			continue
		}
		nodes++
		if top.depth > maxDepth {
			maxDepth = top.depth
		}
		est += 128 + int64(len(top.node.Text)) + int64(len(top.node.Attr))*48 + int64(len(top.node.Children))*8
		for _, a := range top.node.Attr {
			est += int64(len(a.Value))
		}
		for _, ch := range top.node.Children {
			stack = append(stack, frame{node: ch, depth: top.depth + 1})
		}
	}
	return nodes, maxDepth, max(est, 256)
}

// replayCachedDiagnostics 将缓存条目记录的非标准恢复诊断重放至当前调用警告回调
// 入参: warning 目标警告回调, diags 已记录诊断列表
func replayCachedDiagnostics(warning func(Diagnostic), diags []Diagnostic) {
	if warning == nil || len(diags) == 0 {
		return
	}
	for _, d := range diags {
		warning(d)
	}
}

// embeddedICCKey 计算内嵌ICC字节内容的跨页去重缓存键，避免相同内嵌配置跨图像重复解析
// 入参: data 内嵌ICC原始字节, compressed 是否为PNG压缩流
// 返回: string 稳定内容哈希缓存键
func embeddedICCKey(data []byte, compressed bool) string {
	sum := sha256.Sum256(data)
	if compressed {
		return fmt.Sprintf("#ez:%x", sum)
	}
	return fmt.Sprintf("#er:%x", sum)
}

// clear 清空跨页图像缓存并标记关闭，在Reader.Close期间调用
func (c *readerImageCache) clear() {
	if c == nil {
		return
	}
	c.mu.Lock()
	c.closed = true
	c.entries = nil
	c.head = nil
	c.tail = nil
	c.inflight = nil
	c.usedBytes = 0
	c.mu.Unlock()
}

// touchLocked 将命中图像条目移至LRU双向链表头部
// 入参: e 命中的缓存条目
func (c *readerImageCache) touchLocked(e *readerImageEntry) {
	if c.head == e {
		return
	}
	if e.prev != nil {
		e.prev.next = e.next
	}
	if e.next != nil {
		e.next.prev = e.prev
	}
	if c.tail == e {
		c.tail = e.prev
	}
	e.prev = nil
	e.next = c.head
	if c.head != nil {
		c.head.prev = e
	} else {
		c.tail = e
	}
	c.head = e
}

// storeLocked 按有界字节预算将解码图像写入LRU缓存并在超预算时淘汰最久未使用条目
// 入参: e 待写入的图像缓存条目
func (c *readerImageCache) storeLocked(e *readerImageEntry) {
	if c.maxBytes <= 0 || e == nil || e.estBytes > c.maxBytes {
		return
	}
	if c.entries == nil {
		c.entries = make(map[readerImageKey]*readerImageEntry)
	}
	if existing := c.entries[e.key]; existing != nil {
		c.touchLocked(existing)
		return
	}
	for c.tail != nil && c.usedBytes+e.estBytes > c.maxBytes {
		victim := c.tail
		c.tail = victim.prev
		if c.tail != nil {
			c.tail.next = nil
		} else {
			c.head = nil
		}
		victim.prev, victim.next = nil, nil
		delete(c.entries, victim.key)
		c.usedBytes -= victim.estBytes
	}
	e.prev = nil
	e.next = c.head
	if c.head != nil {
		c.head.prev = e
	} else {
		c.tail = e
	}
	c.head = e
	c.entries[e.key] = e
	c.usedBytes += e.estBytes
}

// load 通过singleflight并发去重与有界LRU获取只读基础解码图像，同时严格执行单次绘制预算校验
// 入参: ctx 取消Context, pkg 有效包视图, part 规范化图像部件URI, key 小写部件键, maxPixels 单次剩余像素容量, maxBytes 单次剩余字节上限, warning 本次绘制警告回调
// 返回: *readerImageEntry 命中或新解码的图像条目, error 部件、解码、预算、关闭或取消错误
func (c *readerImageCache) load(ctx context.Context, pkg *packageReader, part, key string, maxPixels uint64, maxBytes int64, warning func(Diagnostic)) (*readerImageEntry, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	cacheKey := readerImageKey{part: key, lenient: warning != nil}
	for {
		c.mu.RLock()
		closed := c.closed
		entry := c.entries[cacheKey]
		isHead := entry != nil && c.head == entry
		c.mu.RUnlock()
		if closed {
			return nil, ErrClosed
		}
		if entry != nil {
			if maxBytes < 0 || entry.rawBytes > maxBytes {
				return nil, &PartError{Part: part, Err: fmt.Errorf("%w: render image byte budget", ErrLimit)}
			}
			if entry.pixelUnits > maxPixels {
				return nil, &PartError{Part: part, Err: fmt.Errorf("%w: decoded image pixels", ErrLimit)}
			}
			if !isHead {
				c.mu.Lock()
				if !c.closed && c.entries[cacheKey] == entry {
					c.touchLocked(entry)
				}
				c.mu.Unlock()
			}
			replayCachedDiagnostics(warning, entry.diags)
			return entry, nil
		}
		c.mu.Lock()
		if c.closed {
			c.mu.Unlock()
			return nil, ErrClosed
		}
		if entry = c.entries[cacheKey]; entry != nil {
			c.touchLocked(entry)
			c.mu.Unlock()
			if maxBytes < 0 || entry.rawBytes > maxBytes {
				return nil, &PartError{Part: part, Err: fmt.Errorf("%w: render image byte budget", ErrLimit)}
			}
			if entry.pixelUnits > maxPixels {
				return nil, &PartError{Part: part, Err: fmt.Errorf("%w: decoded image pixels", ErrLimit)}
			}
			replayCachedDiagnostics(warning, entry.diags)
			return entry, nil
		}
		if existing := c.inflight[cacheKey]; existing != nil {
			c.mu.Unlock()
			select {
			case <-existing.done:
			case <-ctx.Done():
				return nil, ctx.Err()
			}
			if existing.panicked {
				return nil, existing.err
			}
			if existing.err == nil && existing.entry != nil {
				if maxBytes < 0 || existing.entry.rawBytes > maxBytes {
					return nil, &PartError{Part: part, Err: fmt.Errorf("%w: render image byte budget", ErrLimit)}
				}
				if existing.entry.pixelUnits > maxPixels {
					return nil, &PartError{Part: part, Err: fmt.Errorf("%w: decoded image pixels", ErrLimit)}
				}
				replayCachedDiagnostics(warning, existing.entry.diags)
				return existing.entry, nil
			}
			if errors.Is(existing.err, context.Canceled) || errors.Is(existing.err, context.DeadlineExceeded) || errors.Is(existing.err, ErrLimit) {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
				continue
			}
			return nil, existing.err
		}
		call := &readerImageCall{done: make(chan struct{})}
		if c.inflight == nil {
			c.inflight = make(map[readerImageKey]*readerImageCall)
		}
		c.inflight[cacheKey] = call
		c.mu.Unlock()
		var loaded *readerImageEntry
		var loadErr error
		done := false
		func() {
			defer func() {
				c.mu.Lock()
				delete(c.inflight, cacheKey)
				if !done {
					if loadErr == nil {
						call.panicked = true
						call.err = errCacheSingleflightPanicked
					} else {
						call.err = loadErr
					}
				} else if loadErr == nil && loaded != nil {
					if !c.closed {
						c.storeLocked(loaded)
					}
					call.entry = loaded
				} else {
					call.err = loadErr
				}
				close(call.done)
				c.mu.Unlock()
			}()
			size, err := pkg.partSize(key)
			if err != nil {
				loadErr = &PartError{Part: part, Err: err}
				return
			}
			if maxBytes < 0 || size > uint64(maxBytes) {
				loadErr = &PartError{Part: part, Err: fmt.Errorf("%w: render image byte budget", ErrLimit)}
				return
			}
			media, err := pkg.contentType(part)
			if err != nil {
				loadErr = &PartError{Part: part, Err: err}
				return
			}
			data, err := pkg.readPartContext(ctx, part)
			if err != nil {
				loadErr = &PartError{Part: part, Err: err}
				return
			}
			if int64(len(data)) > maxBytes {
				loadErr = &PartError{Part: part, Err: fmt.Errorf("%w: render image byte budget", ErrLimit)}
				return
			}
			var diags []Diagnostic
			var warnFn func(Diagnostic)
			if warning != nil {
				warnFn = func(d Diagnostic) { diags = append(diags, d) }
			}
			decoded, err := decodeRasterImageWithWarning(ctx, data, media, maxPixels, uint64(maxBytes), part, warnFn)
			if err != nil {
				loadErr = &PartError{Part: part, Err: err}
				return
			}
			loaded = &readerImageEntry{
				key:        cacheKey,
				image:      decoded,
				rawBytes:   int64(len(data)),
				pixelUnits: decoded.pixelUnits(),
				estBytes:   estimateRasterImageBytes(decoded, int64(len(data))),
				diags:      diags,
			}
			done = true
		}()
		if loadErr != nil {
			return nil, loadErr
		}
		replayCachedDiagnostics(warning, loaded.diags)
		return loaded, nil
	}
}

// clear 清空跨页色彩配置与转换缓存并标记关闭，在Reader.Close期间调用
func (c *readerColorCache) clear() {
	if c == nil {
		return
	}
	c.mu.Lock()
	c.closed = true
	c.entries = nil
	c.head = nil
	c.tail = nil
	c.inflight = nil
	c.usedBytes = 0
	c.mu.Unlock()
}

// touchLocked 将命中色彩配置条目移至LRU双向链表头部
// 入参: e 命中的缓存条目
func (c *readerColorCache) touchLocked(e *readerColorEntry) {
	if c.head == e {
		return
	}
	if e.prev != nil {
		e.prev.next = e.next
	}
	if e.next != nil {
		e.next.prev = e.prev
	}
	if c.tail == e {
		c.tail = e.prev
	}
	e.prev = nil
	e.next = c.head
	if c.head != nil {
		c.head.prev = e
	} else {
		c.tail = e
	}
	c.head = e
}

// storeLocked 按有界字节预算将ICC配置条目写入LRU缓存并淘汰最久未使用条目
// 入参: e 待写入的色彩缓存条目
func (c *readerColorCache) storeLocked(e *readerColorEntry) {
	if c.maxBytes <= 0 || e == nil || e.estBytes > c.maxBytes {
		return
	}
	if c.entries == nil {
		c.entries = make(map[string]*readerColorEntry)
	}
	if existing := c.entries[e.key]; existing != nil {
		c.touchLocked(existing)
		return
	}
	for c.tail != nil && c.usedBytes+e.estBytes > c.maxBytes {
		victim := c.tail
		c.tail = victim.prev
		if c.tail != nil {
			c.tail.next = nil
		} else {
			c.head = nil
		}
		victim.prev, victim.next = nil, nil
		delete(c.entries, victim.key)
		c.usedBytes -= victim.estBytes
	}
	e.prev = nil
	e.next = c.head
	if c.head != nil {
		c.head.prev = e
	} else {
		c.tail = e
	}
	c.head = e
	c.entries[e.key] = e
	c.usedBytes += e.estBytes
}

// loadPart 通过singleflight与有界LRU加载包内ICC配置文件，预算不足或取消时不污染共享缓存
// 入参: ctx 取消Context, pkg 有效包视图, part 规范化配置部件URI, maxBytes 本次剩余字节上限
// 返回: *readerColorEntry 配置条目, error 读取、类型、预算、关闭或取消错误
func (c *readerColorCache) loadPart(ctx context.Context, pkg *packageReader, part string, maxBytes int64) (*readerColorEntry, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	key := strings.ToLower(part)
	for {
		c.mu.RLock()
		closed := c.closed
		entry := c.entries[key]
		isHead := entry != nil && c.head == entry
		c.mu.RUnlock()
		if closed {
			return nil, ErrClosed
		}
		if entry != nil {
			if maxBytes >= 0 && entry.rawBytes > maxBytes {
				return nil, fmt.Errorf("%w: render color profile byte budget", ErrLimit)
			}
			if !isHead {
				c.mu.Lock()
				if !c.closed && c.entries[key] == entry {
					c.touchLocked(entry)
				}
				c.mu.Unlock()
			}
			return entry, nil
		}
		c.mu.Lock()
		if c.closed {
			c.mu.Unlock()
			return nil, ErrClosed
		}
		if entry = c.entries[key]; entry != nil {
			c.touchLocked(entry)
			c.mu.Unlock()
			if maxBytes >= 0 && entry.rawBytes > maxBytes {
				return nil, fmt.Errorf("%w: render color profile byte budget", ErrLimit)
			}
			return entry, nil
		}
		if existing := c.inflight[key]; existing != nil {
			c.mu.Unlock()
			select {
			case <-existing.done:
			case <-ctx.Done():
				return nil, ctx.Err()
			}
			if existing.panicked {
				return nil, existing.err
			}
			if existing.err == nil && existing.entry != nil {
				if maxBytes >= 0 && existing.entry.rawBytes > maxBytes {
					return nil, fmt.Errorf("%w: render color profile byte budget", ErrLimit)
				}
				return existing.entry, nil
			}
			if errors.Is(existing.err, context.Canceled) || errors.Is(existing.err, context.DeadlineExceeded) || errors.Is(existing.err, ErrLimit) {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
				continue
			}
			return nil, existing.err
		}
		call := &readerColorCall{done: make(chan struct{})}
		if c.inflight == nil {
			c.inflight = make(map[string]*readerColorCall)
		}
		c.inflight[key] = call
		c.mu.Unlock()
		var loaded *readerColorEntry
		var loadErr error
		done := false
		func() {
			defer func() {
				c.mu.Lock()
				delete(c.inflight, key)
				if !done {
					if loadErr == nil {
						call.panicked = true
						call.err = errCacheSingleflightPanicked
					} else {
						call.err = loadErr
					}
				} else if loadErr == nil && loaded != nil {
					if !c.closed {
						c.storeLocked(loaded)
					}
					call.entry = loaded
				} else {
					call.err = loadErr
				}
				close(call.done)
				c.mu.Unlock()
			}()
			size, err := pkg.partSize(key)
			if err != nil {
				loadErr = err
				return
			}
			if maxBytes >= 0 && size > uint64(maxBytes) {
				loadErr = fmt.Errorf("%w: render color profile byte budget", ErrLimit)
				return
			}
			media, err := pkg.contentType(part)
			if err != nil {
				loadErr = err
				return
			}
			if !requiredResourceMedia(requiredProfile, media) {
				loadErr = fmt.Errorf("%w: color profile content type %q", ErrInvalid, media)
				return
			}
			data, err := pkg.readPartContext(ctx, part)
			if err != nil {
				loadErr = err
				return
			}
			if maxBytes >= 0 && int64(len(data)) > maxBytes {
				loadErr = fmt.Errorf("%w: render color profile byte budget", ErrLimit)
				return
			}
			if err := checkContext(ctx); err != nil {
				loadErr = err
				return
			}
			profile, parseErr := parseICCProfile(data)
			loaded = &readerColorEntry{
				key:        key,
				profile:    profile,
				profileErr: parseErr,
				unusable:   parseErr != nil && colorProfileUnusable(parseErr),
				rawBytes:   int64(len(data)),
				estBytes:   int64(len(data)) + 512,
			}
			done = true
		}()
		if loadErr != nil {
			return nil, loadErr
		}
		return loaded, nil
	}
}

// loadEmbedded 通过内容哈希在跨页缓存中复用内嵌ICC解压与解析结果，避免跨图像重复zlib解压
// 入参: data 内嵌ICC原始字节, compressed 是否采用PNG压缩, maxBytes 本次剩余字节上限
// 返回: *readerColorEntry 配置条目, error 解压、预算或关闭错误
func (c *readerColorCache) loadEmbedded(data []byte, compressed bool, maxBytes int64) (*readerColorEntry, error) {
	key := embeddedICCKey(data, compressed)
	c.mu.RLock()
	closed := c.closed
	entry := c.entries[key]
	isHead := entry != nil && c.head == entry
	c.mu.RUnlock()
	if closed {
		return nil, ErrClosed
	}
	if entry != nil {
		if maxBytes >= 0 && entry.rawBytes > maxBytes {
			return nil, fmt.Errorf("%w: embedded image profile byte budget", ErrLimit)
		}
		if !isHead {
			c.mu.Lock()
			if !c.closed && c.entries[key] == entry {
				c.touchLocked(entry)
			}
			c.mu.Unlock()
		}
		return entry, nil
	}
	raw := data
	if compressed {
		inflated, err := inflatePNGProfile(data, maxBytes)
		if err != nil {
			return nil, err
		}
		raw = inflated
	}
	if maxBytes >= 0 && int64(len(raw)) > maxBytes {
		return nil, fmt.Errorf("%w: embedded image profile byte budget", ErrLimit)
	}
	profile, parseErr := parseICCProfile(raw)
	loaded := &readerColorEntry{
		key:        key,
		profile:    profile,
		profileErr: parseErr,
		unusable:   parseErr != nil && colorProfileUnusable(parseErr),
		rawBytes:   int64(len(raw)),
		estBytes:   int64(len(raw)) + 512,
	}
	c.mu.Lock()
	if c.closed {
		c.mu.Unlock()
		return nil, ErrClosed
	}
	if existing := c.entries[key]; existing != nil {
		c.touchLocked(existing)
		c.mu.Unlock()
		return existing, nil
	}
	c.storeLocked(loaded)
	c.mu.Unlock()
	return loaded, nil
}

// transform 查询或构建指定配置与渲染意图的共享只读ICC转换，结果并发复用
// 入参: key 配置缓存键, profile 只读ICC配置, intent 目标渲染意图(0..3)
// 返回: *iccTransform 只读色彩转换, error 转换构建错误
func (c *readerColorCache) transform(key string, profile *iccProfile, intent uint32) (*iccTransform, error) {
	if intent > 3 {
		return nil, fmt.Errorf("%w: render color intent", ErrInvalid)
	}
	c.mu.RLock()
	closed := c.closed
	entry := c.entries[key]
	var cached *iccTransform
	var cachedErr error
	if entry != nil {
		cached = entry.transforms[intent]
		cachedErr = entry.transformErrors[intent]
	}
	c.mu.RUnlock()
	if closed {
		return nil, ErrClosed
	}
	if cached != nil {
		return cached, nil
	}
	if cachedErr != nil {
		return nil, cachedErr
	}
	built, err := prepareICCTransform(profile, intent)
	c.mu.Lock()
	if !c.closed {
		if entry = c.entries[key]; entry != nil {
			if entry.transforms[intent] != nil {
				built = entry.transforms[intent]
				err = nil
			} else if entry.transformErrors[intent] != nil {
				built = nil
				err = entry.transformErrors[intent]
			} else if err != nil {
				entry.transformErrors[intent] = err
			} else {
				entry.transforms[intent] = built
			}
			c.touchLocked(entry)
		}
	}
	c.mu.Unlock()
	return built, err
}

// clear 清空跨页外部资源字典缓存并标记关闭，在Reader.Close期间调用
func (c *readerDictCache) clear() {
	if c == nil {
		return
	}
	c.mu.Lock()
	c.closed = true
	c.entries = nil
	c.head = nil
	c.tail = nil
	c.inflight = nil
	c.usedBytes = 0
	c.mu.Unlock()
}

// touchLocked 将命中字典条目移至LRU双向链表头部
// 入参: e 命中的字典缓存条目
func (c *readerDictCache) touchLocked(e *readerDictEntry) {
	if c.head == e {
		return
	}
	if e.prev != nil {
		e.prev.next = e.next
	}
	if e.next != nil {
		e.next.prev = e.prev
	}
	if c.tail == e {
		c.tail = e.prev
	}
	e.prev = nil
	e.next = c.head
	if c.head != nil {
		c.head.prev = e
	} else {
		c.tail = e
	}
	c.head = e
}

// storeLocked 按有界字节预算将外部字典条目写入LRU缓存并淘汰最久未使用条目
// 入参: e 待写入的字典缓存条目
func (c *readerDictCache) storeLocked(e *readerDictEntry) {
	if c.maxBytes <= 0 || e == nil || e.estBytes > c.maxBytes {
		return
	}
	if c.entries == nil {
		c.entries = make(map[readerDictKey]*readerDictEntry)
	}
	if existing := c.entries[e.key]; existing != nil {
		c.touchLocked(existing)
		return
	}
	for c.tail != nil && c.usedBytes+e.estBytes > c.maxBytes {
		victim := c.tail
		c.tail = victim.prev
		if c.tail != nil {
			c.tail.next = nil
		} else {
			c.head = nil
		}
		victim.prev, victim.next = nil, nil
		delete(c.entries, victim.key)
		c.usedBytes -= victim.estBytes
	}
	e.prev = nil
	e.next = c.head
	if c.head != nil {
		c.head.prev = e
	} else {
		c.tail = e
	}
	c.head = e
	c.entries[e.key] = e
	c.usedBytes += e.estBytes
}

// load 通过singleflight并发去重与有界LRU获取外部资源字典只读预处理根，并严格复核当前调用资源上限
// 入参: ctx 取消Context, r 持有读锁或有效视图的阅读器, part 规范化字典部件URI
// 返回: *readerDictEntry 外部字典条目, error 读取、类型、校验、预算、关闭或取消错误
func (c *readerDictCache) load(ctx context.Context, r *Reader, part string) (*readerDictEntry, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	key := readerDictKey{part: strings.ToLower(part), format: r.format}
	limits := r.limits
	checkEntryLimits := func(e *readerDictEntry) error {
		if e.partBytes > limits.MaxPartBytes || e.partBytes > limits.MaxPackageBytes {
			return &PartError{Part: part, Err: fmt.Errorf("%w: part %q exceeds byte limit", ErrLimit, part)}
		}
		if e.nodeCount > limits.MaxXMLNodes || e.maxDepth > limits.MaxXMLDepth {
			return &PartError{Part: part, Err: fmt.Errorf("%w: XML complexity", ErrLimit)}
		}
		return nil
	}
	for {
		c.mu.RLock()
		closed := c.closed
		entry := c.entries[key]
		isHead := entry != nil && c.head == entry
		c.mu.RUnlock()
		if closed {
			return nil, ErrClosed
		}
		if entry != nil {
			if err := checkEntryLimits(entry); err != nil {
				return nil, err
			}
			if !isHead {
				c.mu.Lock()
				if !c.closed && c.entries[key] == entry {
					c.touchLocked(entry)
				}
				c.mu.Unlock()
			}
			return entry, nil
		}
		c.mu.Lock()
		if c.closed {
			c.mu.Unlock()
			return nil, ErrClosed
		}
		if entry = c.entries[key]; entry != nil {
			c.touchLocked(entry)
			c.mu.Unlock()
			if err := checkEntryLimits(entry); err != nil {
				return nil, err
			}
			return entry, nil
		}
		if existing := c.inflight[key]; existing != nil {
			c.mu.Unlock()
			select {
			case <-existing.done:
			case <-ctx.Done():
				return nil, ctx.Err()
			}
			if existing.panicked {
				return nil, existing.err
			}
			if existing.err == nil && existing.entry != nil {
				if err := checkEntryLimits(existing.entry); err != nil {
					return nil, err
				}
				return existing.entry, nil
			}
			if errors.Is(existing.err, context.Canceled) || errors.Is(existing.err, context.DeadlineExceeded) || errors.Is(existing.err, ErrLimit) {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
				continue
			}
			return nil, existing.err
		}
		call := &readerDictCall{done: make(chan struct{})}
		if c.inflight == nil {
			c.inflight = make(map[readerDictKey]*readerDictCall)
		}
		c.inflight[key] = call
		c.mu.Unlock()
		var loaded *readerDictEntry
		var loadErr error
		done := false
		func() {
			defer func() {
				c.mu.Lock()
				delete(c.inflight, key)
				if !done {
					if loadErr == nil {
						call.panicked = true
						call.err = errCacheSingleflightPanicked
					} else {
						call.err = loadErr
					}
				} else if loadErr == nil && loaded != nil {
					if !c.closed {
						c.storeLocked(loaded)
					}
					call.entry = loaded
				} else {
					call.err = loadErr
				}
				close(call.done)
				c.mu.Unlock()
			}()
			media, err := r.pkg.contentType(part)
			if err != nil {
				loadErr = &PartError{Part: part, Err: err}
				return
			}
			if !requiredResourceMedia(requiredDictionary, media) {
				loadErr = &PartError{Part: part, Err: fmt.Errorf("%w: unexpected resource dictionary content type %q", ErrInvalid, media)}
				return
			}
			size, _ := r.pkg.partSize(key.part)
			root, err := r.pkg.readXMLPart(part, ctx)
			if err == nil {
				ns := formatNamespace(r.format)
				root, err = preprocessXMLContext(root, []string{ns, ns + "/resourcedictionary-key"}, ctx)
			}
			if err == nil {
				err = fixedChild(root, r.format, "ResourceDictionary")
			}
			if err == nil {
				err = validateFixedNames(root, r.format)
			}
			if err == nil {
				err = checkContext(ctx)
			}
			if err != nil {
				loadErr = &PartError{Part: part, Err: err}
				return
			}
			nodeCount, maxDepth, est := estimateXMLElementTreeStats(root)
			loaded = &readerDictEntry{
				key:       key,
				part:      part,
				root:      root,
				partBytes: int64(size),
				nodeCount: nodeCount,
				maxDepth:  maxDepth,
				estBytes:  est,
			}
			done = true
		}()
		if loadErr != nil {
			return nil, loadErr
		}
		return loaded, nil
	}
}

// parsedScope 惰性并并发安全地解析并预校验外部资源字典的作用域、内部引用绑定及必需资源依赖，供跨页扁平解析零重建复用
// 入参: ctx 取消Context, format 文档方言, limits 当前资源上限
// 返回: *resourceScope 远程字典只读作用域, *resourceGraph 远程字典独立资源图, []requiredResource 远程字典内部必需资源依赖, error 字典解析、定义校验或预算错误
func (e *readerDictEntry) parsedScope(ctx context.Context, format Format, limits Limits) (*resourceScope, *resourceGraph, []requiredResource, error) {
	if err := checkContext(ctx); err != nil {
		return nil, nil, nil, err
	}
	if e.nodeCount > limits.MaxXMLNodes || e.maxDepth > limits.MaxXMLDepth {
		return nil, nil, nil, &PartError{Part: e.part, Err: fmt.Errorf("%w: resource graph complexity", ErrLimit)}
	}
	e.flatGraphMu.Lock()
	defer e.flatGraphMu.Unlock()
	if e.flatReady {
		if e.flatGraphErr != nil {
			return nil, nil, nil, e.flatGraphErr
		}
		return e.scope, e.graph, e.deps, nil
	}
	ns := formatNamespace(format)
	p := resourceParser{
		format:  format,
		ns:      ns,
		keyNS:   ns + "/resourcedictionary-key",
		limits:  limits,
		context: ctx,
		graph:   &resourceGraph{PagePart: "", RemoteParts: []string{e.part}},
	}
	scope, err := p.dictionary(e.root, e.part, nil, true, 1)
	if err != nil {
		if !errors.Is(err, context.Canceled) && !errors.Is(err, context.DeadlineExceeded) && !errors.Is(err, ErrLimit) {
			e.flatGraphErr = err
			e.flatReady = true
		}
		return nil, nil, nil, err
	}
	deps, err := collectRequiredResourcesNodes(p.graph.Nodes, p.graph, format)
	if err != nil {
		if !errors.Is(err, context.Canceled) && !errors.Is(err, context.DeadlineExceeded) && !errors.Is(err, ErrLimit) {
			e.flatGraphErr = err
			e.flatReady = true
		}
		return nil, nil, nil, err
	}
	validator := newSceneParser(format, p.graph)
	if err := validator.parseDefinitions(ctx); err != nil {
		if !errors.Is(err, context.Canceled) && !errors.Is(err, context.DeadlineExceeded) && !errors.Is(err, ErrLimit) {
			e.flatGraphErr = err
			e.flatReady = true
		}
		return nil, nil, nil, err
	}
	e.scope = scope
	e.graph = p.graph
	e.deps = deps
	e.flatReady = true
	return scope, p.graph, deps, nil
}

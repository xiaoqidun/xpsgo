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
	"archive/zip"
	"bytes"
	"compress/flate"
	"context"
	"encoding/binary"
	"encoding/xml"
	"errors"
	"fmt"
	"hash/crc32"
	"io"
	"io/fs"
	"mime"
	"net/netip"
	"net/url"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
	"unicode/utf8"

	"github.com/xiaoqidun/gfxgo"
)

// TargetModeInternal 等常量表示OPC关系的目标模式枚举
const (
	// TargetModeInternal 表示OPC关系指向包内部件
	TargetModeInternal TargetMode = "Internal"
	// TargetModeExternal 表示OPC关系指向包外资源
	TargetModeExternal TargetMode = "External"
)

// opcTypesNS 等常量定义OPC包命名空间、内容类型与核心部件名
const (
	opcTypesNS                  = "http://schemas.openxmlformats.org/package/2006/content-types"
	opcRelsNS                   = "http://schemas.openxmlformats.org/package/2006/relationships"
	opcRelsType                 = "application/vnd.openxmlformats-package.relationships+xml"
	opcTypesName                = "/[Content_Types].xml"
	opcTypesKey                 = "/[content_types].xml"
	packageZIPMaxPrealloc       = 8 << 20
	packageZIPWindowBytes       = 128 << 10
	packageZIPFlateDirectMaxOut = packageZIPMaxPrealloc
	packageZIPFlateDirectSlack  = 528
)

// opcCharUnreserved 等位掩码定义RFC 3986与OPC合法路径字节分类
const (
	opcCharUnreserved uint8 = 1 << iota
	opcCharSubDelim
	opcCharColon
	opcCharAt
	opcCharSlash
)

// packageZIPMetadataLimit 等常量定义ZIP元数据上限与结构头签名
const (
	packageZIPMetadataLimit       = 65535
	packageZIPLocalSignature      = 0x04034b50
	packageZIPCentralSignature    = 0x02014b50
	packageZIPDescriptorSignature = 0x08074b50
	packageZIPEndSignature        = 0x06054b50
	packageZIP64EndSignature      = 0x06064b50
	packageZIP64LocatorSignature  = 0x07064b50
	packageZIPDigitalSignature    = 0x05054b50
)

// uriSubDelimiters 定义RFC 3986 URI子分隔符集合
const uriSubDelimiters = "!$&'()*+,;="

// requiredFont 等常量表示固定页面所需的嵌入资源类别
const (
	requiredFont requiredResourceKind = iota + 1
	requiredImage
	requiredProfile
	requiredDictionary
	requiredModel
)

// xpsgoExactFlateReaderPool 池化前向顺序流精确边界校验复用的标准库flate.Reader
var xpsgoExactFlateReaderPool sync.Pool

// emptyFlateSource 提供只读空输入源，在标准库flate.Reader归还对象池前解除对底层大缓冲区的引用
var emptyFlateSource = bytes.NewReader(nil)

// opcPathByteTable 缓存ASCII字节在OPC路径中的合法类别位掩码
var opcPathByteTable = buildOPCPathByteTable()

// zipReadBufPool 池化单条目ZIP短生命周期XML读取字节缓冲
var zipReadBufPool sync.Pool

// zipCompBufPool 池化单次ReadAt读取压缩ZIP条目载荷的字节缓冲
var zipCompBufPool sync.Pool

// packageZIPWindowPool 池化ZIP结构校验复用的128KB顺序窗口缓冲
var packageZIPWindowPool sync.Pool

// pooledFlateReadCloser 封装从gfxgo热池借用的高速FlateReader，防止重复Close引发并发池污染
type pooledFlateReadCloser struct {
	fr     *gfxgo.FlateReader
	closed bool
}

// exactPooledFlateReadCloser 封装从对象池借用的精确不超读标准库flate解压流
type exactPooledFlateReadCloser struct {
	rc     io.ReadCloser
	closed bool
}

// TargetMode 表示OPC关系的目标模式，合法取值为TargetModeInternal或TargetModeExternal
type TargetMode string

// Relationship 表示OPC关系，Target保留原始URI，TargetMode缺省时为TargetModeInternal
type Relationship struct {
	ID         string
	Type       string
	Target     string
	TargetMode TargetMode
}

// cachedRelationships 保存单个源部件已解析的只读关系列表或无关系部件标记
type cachedRelationships struct {
	items []Relationship
	none  bool
}

// reqResValidatedKey 按文档方言与小写资源部件键标识已完成无required-resource校验的资源
type reqResValidatedKey struct {
	format Format
	part   string
}

// reqResKey 按资源类别与小写部件名唯一标识单页内的必需资源依赖
type reqResKey struct {
	kind requiredResourceKind
	part string
}

// packageMetaCache 为不可变packageReader提供并发只读关系列表与必需资源校验结果缓存
type packageMetaCache struct {
	relsMu     sync.RWMutex
	rels       map[string]cachedRelationships
	resNoReqMu sync.RWMutex
	resNoReq   map[reqResValidatedKey]bool
}

// memoryPieceReader 基于内存或底层ReaderAt区间流执行ZIP流式解压与尾部尺寸CRC校验
type memoryPieceReader struct {
	file       *zip.File
	raw        bytes.Reader
	src        io.Reader
	flate      *gfxgo.FlateReader
	crc        uint32
	readBytes  uint64
	compHolder *[]byte
	closed     bool
}

// packagePartEntry 紧凑合并保存单个逻辑部件的规范名称、小写键、ZIP物理条目与槽位索引或内存字节载荷
type packagePartEntry struct {
	name      string
	lower     string
	single    *zip.File
	singleRec int32
	pieces    []*zip.File
	pieceRecs []int32
	data      []byte
	hasData   bool
}

// packageZIPLocalSlot 保存单个物理ZIP条目的按需本地头校验状态、边界与中央目录元数据
type packageZIPLocalSlot struct {
	state       uint32
	rec         packageZIPLocal
	boundary    int64
	fileIdx     int32
	cdOffset64  bool
	cdSizeZIP64 bool
}

// packageZIPLocalState 维护跨浅拷贝packageReader并发共享的按需ZIP本地头、防重叠与描述符校验状态
type packageZIPLocalState struct {
	mu      sync.Mutex
	input   io.ReaderAt
	rawData []byte
	layout  packageZIPLayout
	slots   []packageZIPLocalSlot
	allDone atomic.Bool
}

// packageReader 持有只读OPC紧凑单索引，不接管输入生命周期，可在底层ReaderAt支持时并发读取
type packageReader struct {
	input       io.ReaderAt
	rawData     []byte
	files       []*zip.File
	fileRecs    []int32
	comment     string
	parts       map[string]packagePartEntry
	memory      bool
	original    map[string]packagePart
	zipLayout   packageZIPLayout
	zipState    *packageZIPLocalState
	defaults    map[string]string
	overrides   map[string]string
	limits      Limits
	baseLimits  Limits
	warning     func(Diagnostic)
	diagnostics []Diagnostic
	beforeRead  func(string, uint64, int64) (int64, error)
	open        func(string) (io.ReadCloser, error)
	missing     func(string)
	relation    func(string) ([]Relationship, bool, error)
	cache       *streamResourceCache
	metaCache   *packageMetaCache
}

// opcPiece 保存交错部件的分片编号及结束标记
type opcPiece struct {
	file   *zip.File
	recIdx int32
	index  int
	last   bool
}

// packageReadError 保留底层读取故障，避免上层将封装错误归为内容验证结论
type packageReadError struct {
	err error
}

// PartInfo 描述OPC逻辑部件，Size为ZIP声明的解压字节数
type PartInfo struct {
	Name        string
	ContentType string
	Size        int64
}

// xmlPartLoader 提供调用私有的XML树读取策略，不修改阅读器或封装的配置
type xmlPartLoader func(string) (*xmlElement, error)

// packageZIPLayout 保存中央目录和结束记录的结构边界
type packageZIPLayout struct {
	base    int64
	central int64
	end     int64
	footer  int64
	count   uint64
	comment string
}

// packageZIPLocal 保存中央目录指定的本地记录范围，供重叠及描述符校验使用
type packageZIPLocal struct {
	file         *zip.File
	start        int64
	data         int64
	end          int64
	finish       int64
	localVersion uint16
	zip64        bool
	cdSizeZIP64  bool
}

// zipHeaderFields 保存ZIP本地头或中央目录条目的安全校验关键字段
type zipHeaderFields struct {
	name         string
	version      uint16
	flags        uint16
	method       uint16
	crc32        uint32
	compressed   uint64
	uncompressed uint64
	zip64        bool
}

// packageZIPWindowReader 使用池化128KB顺序窗口或只读原始切片批量预读ZIP中央目录、本地头与数据描述符
type packageZIPWindowReader struct {
	input  io.ReaderAt
	raw    []byte
	end    int64
	base   int64
	buf    []byte
	holder *[]byte
	valid  int
}

// PartReadOptions 设置逻辑部件流的解压字节上限，零值沿用阅读器上限
type PartReadOptions struct {
	MaxBytes int64
}

// partStream 顺序读取内存或ZIP分片，逐片校验尺寸及CRC，不分配完整逻辑部件
type partStream struct {
	mu        sync.Mutex
	owner     *Reader
	pkg       *packageReader
	key       string
	context   context.Context
	memory    *bytes.Reader
	input     io.ReadCloser
	logical   bool
	index     int
	partBytes uint64
	pieceRead uint64
	closed    bool
	terminal  error
}

// requiredResourceKind 标识包内渲染依赖的类型
type requiredResourceKind uint8

// requiredResource 保存依赖目标及首次声明它的部件和属性位置
type requiredResource struct {
	Part       string
	Kind       requiredResourceKind
	SourcePart string
	Element    string
	Attribute  string
}

// CanonicalResourceKey 生成部件与可选片段的规范化去重键，部件路径统一规范为小写OPC名称
// 入参: part 部件URI, fragment 可选片段标识
// 返回: string 用于跨页资源复用的规范化去重键
func CanonicalResourceKey(part string, fragment string) string {
	trimmed := strings.TrimSpace(part)
	if trimmed != "" {
		if canonical, err := opcPartName(trimmed); err == nil {
			trimmed = canonical
		} else if canonical, err := resolvePart("/", trimmed); err == nil {
			trimmed = canonical
		}
	}
	key := strings.ToLower(trimmed)
	frag := strings.TrimPrefix(strings.TrimSpace(fragment), "#")
	if frag != "" {
		return key + "#" + frag
	}
	return key
}

// openPooledFlateReader 从gfxgo热池借用高速FlateReader供ZIP与已知边界流解压复用
// 入参: r 底层压缩输入流
// 返回: io.ReadCloser 池化解压流
func openPooledFlateReader(r io.Reader) io.ReadCloser {
	return &pooledFlateReadCloser{fr: gfxgo.AcquireFlateReader(r)}
}

// openExactPooledFlateReader 从对象池借用并重置标准库flate.Reader，供依赖io.ByteReader精确停靠边界的顺序流校验使用
// 入参: r 底层压缩输入流
// 返回: io.ReadCloser 精确边界池化解压流
func openExactPooledFlateReader(r io.Reader) io.ReadCloser {
	if cached := xpsgoExactFlateReaderPool.Get(); cached != nil {
		if rc, ok := cached.(io.ReadCloser); ok {
			if resetter, ok := rc.(flate.Resetter); ok && resetter.Reset(r, nil) == nil {
				return &exactPooledFlateReadCloser{rc: rc}
			}
		}
	}
	return &exactPooledFlateReadCloser{rc: flate.NewReader(r)}
}

// newPackageReaderWithWarning 建立ZIP部件索引并解析内容类型，按警告回调控制孤立未声明类型条目处理
// 入参: ctx 取消Context, r 随机读取器, size ZIP数据长度, limits 包、部件及XML资源上限, warning 非标准恢复警告回调
// 返回: *packageReader 包读取器, error 错误信息
func newPackageReaderWithWarning(ctx context.Context, r io.ReaderAt, size int64, limits Limits, warning func(Diagnostic)) (*packageReader, error) {
	return newPackageReaderCore(ctx, r, nil, size, limits, warning)
}

// newPackageReaderWithBytes 直接基于只读完整ZIP字节切片建立OPC包索引，免除读取期间系统调用与锁竞争
// 入参: ctx 取消Context, data 只读完整ZIP字节切片, limits 包、部件及XML资源上限, warning 非标准恢复警告回调
// 返回: *packageReader 包读取器, error 错误信息
func newPackageReaderWithBytes(ctx context.Context, data []byte, limits Limits, warning func(Diagnostic)) (*packageReader, error) {
	return newPackageReaderCore(ctx, bytes.NewReader(data), data, int64(len(data)), limits, warning)
}

// newPackageReaderCore 统一执行ZIP校验、本地偏移映射构建、并发元数据缓存初始化与内容类型解析
// 入参: ctx 取消Context, r 随机读取器, rawData 可选只读完整ZIP字节切片, size ZIP数据长度, limits 资源上限, warning 非标准恢复警告回调
// 返回: *packageReader 包读取器, error 错误信息
func newPackageReaderCore(ctx context.Context, r io.ReaderAt, rawData []byte, size int64, limits Limits, warning func(Diagnostic)) (*packageReader, error) {
	if r == nil || size < 0 {
		return nil, fmt.Errorf("%w: invalid package input", ErrInvalid)
	}
	if err := validateLimits(limits); err != nil {
		return nil, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	limit := limits.MaxPartBytes
	layout, err := readPackageZIPEndWithRaw(ctx, r, rawData, size, limits)
	if err != nil {
		return nil, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if layout.count > uint64(limits.MaxPartCount) {
		return nil, fmt.Errorf("%w: ZIP has more than %d entries", ErrLimit, limits.MaxPartCount)
	}
	files, slots, err := parsePackageZIPCentralWithRaw(ctx, r, rawData, layout)
	if err != nil {
		return nil, err
	}
	p := &packageReader{
		input:      r,
		rawData:    rawData,
		files:      files,
		comment:    layout.comment,
		parts:      make(map[string]packagePartEntry, len(files)),
		defaults:   make(map[string]string),
		overrides:  make(map[string]string),
		limits:     limits,
		baseLimits: limits,
		warning:    warning,
		metaCache:  &packageMetaCache{},
	}
	var pieces map[string][]opcPiece
	var pieceNames map[string]string
	seen := make(map[string]bool, len(files))
	var total uint64
	for fileIdx, file := range files {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		key := strings.ToLower(file.Name)
		if seen[key] {
			return nil, fmt.Errorf("%w: duplicate ZIP entry %q", ErrInvalid, file.Name)
		}
		seen[key] = true
		if file.Flags&1 != 0 || file.Method != zip.Store && file.Method != zip.Deflate {
			return nil, fmt.Errorf("%w: encrypted or unsupported ZIP entry %q", ErrUnsupported, file.Name)
		}
		if file.UncompressedSize64 > uint64(limit) || file.UncompressedSize64 > uint64(limits.MaxPackageBytes)-total {
			return nil, fmt.Errorf("%w: ZIP entry %q exceeds decompression budget", ErrLimit, file.Name)
		}
		total += file.UncompressedSize64
		if file.FileInfo().IsDir() {
			if file.UncompressedSize64 != 0 {
				return nil, fmt.Errorf("%w: nonempty ZIP directory %q", ErrInvalid, file.Name)
			}
			dir := strings.TrimSuffix(file.Name, "/")
			if !strings.EqualFold(dir, strings.TrimPrefix(opcTypesName, "/")) {
				if _, err := opcPartName("/" + dir); err != nil {
					return nil, fmt.Errorf("directory: %w", err)
				}
			}
			continue
		}
		if !file.Mode().IsRegular() {
			return nil, fmt.Errorf("%w: nonregular ZIP entry %q", ErrUnsupported, file.Name)
		}
		name, index, last, err := opcPieceName(file.Name)
		if err != nil {
			return nil, err
		}
		if !strings.EqualFold(name, strings.TrimPrefix(opcTypesName, "/")) {
			name, err = opcPartName("/" + name)
			if err != nil {
				return nil, fmt.Errorf("ZIP entry: %w", err)
			}
		} else {
			name = opcTypesName
		}
		key = strings.ToLower(name)
		if index >= 0 {
			if pieces == nil {
				pieces = make(map[string][]opcPiece)
				pieceNames = make(map[string]string)
			}
			if pieceNames[key] == "" {
				pieceNames[key] = name
			}
			pieces[key] = append(pieces[key], opcPiece{file: file, recIdx: int32(fileIdx), index: index, last: last})
		} else {
			if _, exists := p.parts[key]; exists {
				return nil, fmt.Errorf("%w: duplicate part %q", ErrInvalid, name)
			}
			p.parts[key] = packagePartEntry{name: name, lower: key, single: file, singleRec: int32(fileIdx)}
		}
	}
	for name, list := range pieces {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		if _, exists := p.parts[name]; exists {
			return nil, fmt.Errorf("%w: both whole part and pieces for %q", ErrInvalid, name)
		}
		sort.Slice(list, func(i, j int) bool { return list[i].index < list[j].index })
		var size uint64
		pieceFiles := make([]*zip.File, 0, len(list))
		pieceRecs := make([]int32, 0, len(list))
		for i, piece := range list {
			if piece.index != i || piece.last != (i == len(list)-1) {
				return nil, fmt.Errorf("%w: incomplete or duplicate piece sequence for %q", ErrInvalid, name)
			}
			if piece.file.UncompressedSize64 > uint64(limit)-size {
				return nil, fmt.Errorf("%w: assembled part %q exceeds limit", ErrLimit, name)
			}
			size += piece.file.UncompressedSize64
			pieceFiles = append(pieceFiles, piece.file)
			pieceRecs = append(pieceRecs, piece.recIdx)
		}
		p.parts[name] = packagePartEntry{name: pieceNames[name], lower: name, singleRec: -1, pieces: pieceFiles, pieceRecs: pieceRecs}
	}
	for name := range p.parts {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		for i := strings.LastIndexByte(name, '/'); i > 0; i = strings.LastIndexByte(name[:i], '/') {
			if _, exists := p.parts[name[:i]]; exists {
				return nil, fmt.Errorf("%w: part %q derives from another part", ErrInvalid, name)
			}
		}
	}
	zipState, fileRecs, err := finalizePackageZIPCentralSlots(r, rawData, layout, slots)
	if err != nil {
		return nil, err
	}
	p.zipLayout, p.zipState, p.fileRecs = layout, zipState, fileRecs
	for key, entry := range p.parts {
		if entry.single != nil && entry.singleRec >= 0 && int(entry.singleRec) < len(fileRecs) {
			entry.singleRec = fileRecs[entry.singleRec]
			p.parts[key] = entry
		} else if len(entry.pieceRecs) != 0 {
			for i, idx := range entry.pieceRecs {
				if idx >= 0 && int(idx) < len(fileRecs) {
					entry.pieceRecs[i] = fileRecs[idx]
				} else {
					entry.pieceRecs[i] = -1
				}
			}
			p.parts[key] = entry
		}
	}
	ctLimit := min(limit, limits.MaxMetadataBytes)
	var data []byte
	var ctHolder *[]byte
	if entry, ok := p.parts[opcTypesKey]; ok && entry.single != nil && entry.single.UncompressedSize64 <= uint64(min(ctLimit, limits.MaxPackageBytes)) && entry.single.UncompressedSize64 <= packageZIPMaxPrealloc {
		data, ctHolder, err = p.readPackageZIPFilePooled(ctx, opcTypesKey, entry.single, entry.singleRec, min(ctLimit, limits.MaxPackageBytes))
		if err != nil {
			return nil, fmt.Errorf("content types: %w", err)
		}
		defer releasePackageZIPReadBuf(ctHolder)
	} else {
		data, err = p.readItemsContext(ctx, opcTypesKey, ctLimit)
		if err != nil {
			return nil, fmt.Errorf("content types: %w", err)
		}
	}
	if err := p.parseContentTypesContext(ctx, data); err != nil {
		return nil, err
	}
	partNames := make([]string, 0, len(p.parts))
	for name := range p.parts {
		if name != opcTypesKey {
			partNames = append(partNames, name)
		}
	}
	slices.Sort(partNames)
	for _, name := range partNames {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		partName := p.parts[name].name
		if p.warning != nil && p.declaredContentType(partName) == "" {
			p.diagnostics = append(p.diagnostics, Diagnostic{Part: partName, Message: "package part has no declared ContentType, skipped unless referenced"})
			continue
		}
		if _, err := p.contentType(name); err != nil {
			return nil, err
		}
	}
	return p, nil
}

// opcPieceName 识别OPC分片后缀，拒绝前导零、溢出及不完整的分片名称
// 入参: name ZIP条目名称
// 返回: string 部件名称, int 分片编号，非分片为 -1, bool 是否末片, error 错误信息
func opcPieceName(name string) (string, int, bool, error) {
	slash := strings.LastIndexByte(name, '/')
	base := strings.ToLower(name[slash+1:])
	if !strings.HasPrefix(base, "[") {
		return name, -1, false, nil
	}
	if strings.EqualFold(name, strings.TrimPrefix(opcTypesName, "/")) {
		return name, -1, false, nil
	}
	end := strings.IndexByte(base, ']')
	if slash < 1 || end < 2 || base[end:] != "].piece" && base[end:] != "].last.piece" {
		return "", 0, false, fmt.Errorf("%w: invalid piece name %q", ErrInvalid, name)
	}
	digits := base[1:end]
	for _, c := range digits {
		if c < '0' || c > '9' {
			return "", 0, false, fmt.Errorf("%w: invalid piece number %q", ErrInvalid, name)
		}
	}
	index, err := strconv.ParseUint(digits, 10, 31)
	if err != nil || len(digits) > 1 && digits[0] == '0' {
		return "", 0, false, fmt.Errorf("%w: invalid piece number %q", ErrInvalid, name)
	}
	return name[:slash], int(index), base[end:] == "].last.piece", nil
}

// acquireZIPCompBuf 从对象池借用压缩载荷缓冲，满足单次ReadAt读取压缩条目需求
// 入参: size 目标字节长度
// 返回: []byte 定长缓冲切片, *[]byte 归还池句柄
func acquireZIPCompBuf(size int) ([]byte, *[]byte) {
	var holder *[]byte
	if pooled := zipCompBufPool.Get(); pooled != nil {
		holder = pooled.(*[]byte)
	} else {
		holder = new([]byte)
	}
	buf := *holder
	if cap(buf) < size {
		buf = make([]byte, size)
	} else {
		buf = buf[:size]
	}
	*holder = buf[:0]
	return buf, holder
}

// releaseZIPCompBuf 将容量受控的压缩载荷缓冲安全归还复用池
// 入参: holder 缓冲池句柄，nil时忽略
func releaseZIPCompBuf(holder *[]byte) {
	if holder == nil || cap(*holder) > packageZIPMaxPrealloc {
		return
	}
	*holder = (*holder)[:0]
	zipCompBufPool.Put(holder)
}

// releasePackageZIPReadBuf 将短生命周期ZIP读取缓冲安全归还复用池
// 入参: holder 缓冲池句柄，nil时忽略
func releasePackageZIPReadBuf(holder *[]byte) {
	if holder == nil || cap(*holder) > packageZIPMaxPrealloc+packageZIPFlateDirectSlack {
		return
	}
	*holder = (*holder)[:0]
	zipReadBufPool.Put(holder)
}

// appendZIPPayloadMemoryBounded 在纯内存中解压并校验已读入的ZIP条目载荷，零额外系统调用
// 入参: key 部件小写键, file ZIP条目, comp 压缩载荷字节, remaining 剩余允许字节数, dst 目标切片
// 返回: []byte 追加后的切片, error 限额、解压、尺寸或CRC32错误
func appendZIPPayloadMemoryBounded(key string, file *zip.File, comp []byte, remaining int64, dst []byte) ([]byte, error) {
	if remaining < 0 {
		return nil, fmt.Errorf("%w: part %q exceeds byte limit", ErrLimit, key)
	}
	if file.Method == zip.Store {
		if uint64(len(comp)) != file.UncompressedSize64 {
			return nil, &packageReadError{err: fmt.Errorf("%w: read %q: %w", ErrInvalid, file.Name, io.ErrUnexpectedEOF)}
		}
		if uint64(len(comp)) > uint64(remaining) {
			return nil, fmt.Errorf("%w: part %q exceeds byte limit", ErrLimit, key)
		}
		if crc32.ChecksumIEEE(comp) != file.CRC32 {
			return nil, &packageReadError{err: fmt.Errorf("%w: close %q: %w", ErrInvalid, file.Name, zip.ErrChecksum)}
		}
		return append(dst, comp...), nil
	}
	if file.Method != zip.Deflate {
		return nil, &packageReadError{err: fmt.Errorf("%w: open %q: %w", ErrInvalid, file.Name, zip.ErrAlgorithm)}
	}
	startLen := len(dst)
	if len(comp) > 0 && file.UncompressedSize64 <= packageZIPFlateDirectMaxOut {
		effectiveMax := min(file.UncompressedSize64, uint64(remaining))
		maxOut := int64(effectiveMax)
		if maxOut == 0 {
			maxOut = 1
		}
		needCap := int(maxOut) + packageZIPFlateDirectSlack
		if cap(dst)-startLen < needCap {
			grown := make([]byte, startLen, startLen+needCap)
			copy(grown, dst)
			dst = grown
		}
		out, err := gfxgo.DecompressFlateLimit(dst, comp, maxOut)
		if err != nil {
			if errors.Is(err, gfxgo.ErrLimit) {
				if uint64(remaining) <= file.UncompressedSize64 {
					return nil, fmt.Errorf("%w: part %q exceeds byte limit", ErrLimit, key)
				}
				return nil, &packageReadError{err: fmt.Errorf("%w: read %q: %w", ErrInvalid, file.Name, zip.ErrChecksum)}
			}
			return nil, &packageReadError{err: fmt.Errorf("%w: read %q: %w", ErrInvalid, file.Name, err)}
		}
		payload := out[startLen:]
		if int64(len(payload)) > remaining {
			return nil, fmt.Errorf("%w: part %q exceeds byte limit", ErrLimit, key)
		}
		if uint64(len(payload)) > file.UncompressedSize64 {
			return nil, &packageReadError{err: fmt.Errorf("%w: read %q: %w", ErrInvalid, file.Name, zip.ErrChecksum)}
		}
		if uint64(len(payload)) < file.UncompressedSize64 {
			return nil, &packageReadError{err: fmt.Errorf("%w: read %q: %w", ErrInvalid, file.Name, io.ErrUnexpectedEOF)}
		}
		if crc32.ChecksumIEEE(payload) != file.CRC32 {
			return nil, &packageReadError{err: fmt.Errorf("%w: close %q: %w", ErrInvalid, file.Name, zip.ErrChecksum)}
		}
		return out, nil
	}
	var br bytes.Reader
	br.Reset(comp)
	rc := gfxgo.AcquireFlateReader(&br)
	defer gfxgo.ReleaseFlateReader(rc)
	target := int(min(file.UncompressedSize64, uint64(remaining), packageZIPMaxPrealloc))
	var out []byte
	var readErr error
	if target > 0 && file.UncompressedSize64 <= packageZIPMaxPrealloc {
		if cap(dst)-startLen < target {
			grown := make([]byte, startLen, startLen+target)
			copy(grown, dst)
			dst = grown
		}
		slot := dst[startLen : startLen+target]
		n, err := io.ReadFull(rc, slot)
		out = dst[:startLen+n]
		if err == nil {
			var extra [1]byte
			m, probeErr := rc.Read(extra[:])
			if m != 0 {
				if int64(n) == remaining {
					return nil, fmt.Errorf("%w: part %q exceeds byte limit", ErrLimit, key)
				}
				return nil, &packageReadError{err: fmt.Errorf("%w: read %q: %w", ErrInvalid, file.Name, zip.ErrChecksum)}
			}
			if probeErr != nil && probeErr != io.EOF {
				return nil, &packageReadError{err: fmt.Errorf("%w: read %q: %w", ErrInvalid, file.Name, probeErr)}
			}
		} else if err != io.EOF && err != io.ErrUnexpectedEOF {
			return nil, &packageReadError{err: fmt.Errorf("%w: read %q: %w", ErrInvalid, file.Name, err)}
		}
	} else {
		readTotal := int64(0)
		var chunk [32 << 10]byte
		out = dst
		for readTotal < remaining {
			want := int(min(int64(len(chunk)), remaining-readTotal))
			n, err := rc.Read(chunk[:want])
			if n > 0 {
				out = append(out, chunk[:n]...)
				readTotal += int64(n)
			}
			if err != nil {
				if err != io.EOF {
					readErr = err
				}
				break
			}
		}
		if readErr != nil {
			return nil, &packageReadError{err: fmt.Errorf("%w: read %q: %w", ErrInvalid, file.Name, readErr)}
		}
		if readTotal == remaining {
			var extra [1]byte
			n, probeErr := rc.Read(extra[:])
			if n != 0 {
				return nil, fmt.Errorf("%w: part %q exceeds byte limit", ErrLimit, key)
			}
			if probeErr != nil && probeErr != io.EOF {
				return nil, &packageReadError{err: fmt.Errorf("%w: read %q: %w", ErrInvalid, file.Name, probeErr)}
			}
		}
	}
	payload := out[startLen:]
	if uint64(len(payload)) != file.UncompressedSize64 {
		return nil, &packageReadError{err: fmt.Errorf("%w: read %q: %w", ErrInvalid, file.Name, io.ErrUnexpectedEOF)}
	}
	if crc32.ChecksumIEEE(payload) != file.CRC32 {
		return nil, &packageReadError{err: fmt.Errorf("%w: close %q: %w", ErrInvalid, file.Name, zip.ErrChecksum)}
	}
	return out, nil
}

// appendPackageZIPFileStreamBounded 分块流式读取超大或无直读偏移ZIP条目
// 入参: key 部件小写键, file ZIP条目, stream 已打开的解压校验流, remaining 当前剩余允许字节数, dst 目标切片
// 返回: []byte 追加后的切片, error 限额、读取或关闭错误
func appendPackageZIPFileStreamBounded(key string, file *zip.File, stream io.ReadCloser, remaining int64, dst []byte) ([]byte, error) {
	if remaining < 0 {
		_ = stream.Close()
		return nil, fmt.Errorf("%w: part %q exceeds byte limit", ErrLimit, key)
	}
	startLen := len(dst)
	target := int(min(file.UncompressedSize64, uint64(remaining), packageZIPMaxPrealloc))
	if target > 0 && file.UncompressedSize64 <= packageZIPMaxPrealloc {
		if cap(dst)-startLen < target {
			grown := make([]byte, startLen, startLen+target)
			copy(grown, dst)
			dst = grown
		}
		slot := dst[startLen : startLen+target]
		n, readErr := io.ReadFull(stream, slot)
		dst = dst[:startLen+n]
		if readErr == nil {
			var extra [1]byte
			m, probeErr := stream.Read(extra[:])
			if m == 0 && probeErr == io.EOF {
				closeErr := stream.Close()
				if closeErr != nil {
					return nil, &packageReadError{err: fmt.Errorf("%w: close %q: %w", ErrInvalid, file.Name, closeErr)}
				}
				return dst, nil
			}
			if m != 0 {
				if int64(n) == remaining {
					_ = stream.Close()
					return nil, fmt.Errorf("%w: part %q exceeds byte limit", ErrLimit, key)
				}
				dst = append(dst, extra[0])
				if probeErr == nil {
					tail, tailErr := readPackageZIPStreamTail(key, file.Name, stream, remaining-int64(n)-1, dst)
					if tailErr != nil {
						return nil, tailErr
					}
					return tail, nil
				}
			}
			closeErr := stream.Close()
			if probeErr != nil && probeErr != io.EOF {
				return nil, &packageReadError{err: fmt.Errorf("%w: read %q: %w", ErrInvalid, file.Name, probeErr)}
			}
			if closeErr != nil {
				return nil, &packageReadError{err: fmt.Errorf("%w: close %q: %w", ErrInvalid, file.Name, closeErr)}
			}
			return dst, nil
		}
		closeErr := stream.Close()
		if readErr != io.EOF && readErr != io.ErrUnexpectedEOF {
			return nil, &packageReadError{err: fmt.Errorf("%w: read %q: %w", ErrInvalid, file.Name, readErr)}
		}
		if closeErr != nil {
			return nil, &packageReadError{err: fmt.Errorf("%w: close %q: %w", ErrInvalid, file.Name, closeErr)}
		}
		return dst, nil
	}
	return readPackageZIPStreamTail(key, file.Name, stream, remaining, dst)
}

// readPackageZIPStreamTail 在剩余字节上限内分块读完已打开的ZIP条目流并关闭流
// 入参: key 部件小写键, name 条目路径, stream 已打开条目流, remaining 剩余允许字节数, dst 目标切片
// 返回: []byte 完整数据切片, error 限额、读取或关闭错误
func readPackageZIPStreamTail(key, name string, stream io.ReadCloser, remaining int64, dst []byte) ([]byte, error) {
	readTotal := int64(0)
	var chunk [32 << 10]byte
	for readTotal < remaining {
		want := int(min(int64(len(chunk)), remaining-readTotal))
		n, err := stream.Read(chunk[:want])
		if n > 0 {
			dst = append(dst, chunk[:n]...)
			readTotal += int64(n)
		}
		if err != nil {
			closeErr := stream.Close()
			if err != io.EOF {
				return nil, &packageReadError{err: fmt.Errorf("%w: read %q: %w", ErrInvalid, name, err)}
			}
			if closeErr != nil {
				return nil, &packageReadError{err: fmt.Errorf("%w: close %q: %w", ErrInvalid, name, closeErr)}
			}
			return dst, nil
		}
	}
	var extra [1]byte
	n, probeErr := stream.Read(extra[:])
	closeErr := stream.Close()
	if n != 0 {
		return nil, fmt.Errorf("%w: part %q exceeds byte limit", ErrLimit, key)
	}
	if probeErr != nil && probeErr != io.EOF {
		return nil, &packageReadError{err: fmt.Errorf("%w: read %q: %w", ErrInvalid, name, probeErr)}
	}
	if closeErr != nil {
		return nil, &packageReadError{err: fmt.Errorf("%w: close %q: %w", ErrInvalid, name, closeErr)}
	}
	return dst, nil
}

// opcSpecificContentType 判断OPC自身定义且不允许参数的内容类型，不限制普通资源的MIME参数
// 入参: media 已解析并转为小写的MIME类型
// 返回: bool 是否为包专用内容类型
func opcSpecificContentType(media string) bool {
	switch media {
	case opcRelsType, opcCoreType, opcCertificateType, opcSignatureOriginType, opcSignatureType:
		return true
	}
	return false
}

// opcNormalizeExtension 按ECMA-376 Part 2 A.3校验并规范化Default/@Extension，解码未保留字符并校验UTF-8百分号序列
// 入参: value 原始扩展名字符串
// 返回: string 规范化扩展名, bool 是否符合ST_Extension
func opcNormalizeExtension(value string) (string, bool) {
	if value == "" {
		return "", false
	}
	const hex = "0123456789ABCDEF"
	var b strings.Builder
	b.Grow(len(value))
	var pctBuf [16]byte
	for i := 0; i < len(value); i++ {
		c := value[i]
		if c == '%' {
			pct := pctBuf[:0]
			for i < len(value) && value[i] == '%' {
				if i+2 >= len(value) {
					return "", false
				}
				hi, lo := opcHex(value[i+1]), opcHex(value[i+2])
				if hi < 0 || lo < 0 {
					return "", false
				}
				decoded := byte(hi*16 + lo)
				if decoded == '.' || decoded == '/' || decoded == '\\' {
					return "", false
				}
				pct = append(pct, decoded)
				if opcUnreserved(decoded) {
					b.WriteByte(decoded)
				} else {
					b.WriteByte('%')
					b.WriteByte(hex[hi])
					b.WriteByte(hex[lo])
				}
				i += 3
			}
			if !utf8.Valid(pct) {
				return "", false
			}
			i--
		} else if c == '.' || !(opcUnreserved(c) || strings.ContainsRune("!$&'()*+,:=@", rune(c))) {
			return "", false
		} else {
			b.WriteByte(c)
		}
	}
	return b.String(), true
}

// isStandardRelationshipTypeURI 零分配识别高频标准OPC与XPS关系类型绝对URI
// 入参: value 关系Type属性值
// 返回: bool 是否为已确认合法的标准绝对URI
func isStandardRelationshipTypeURI(value string) bool {
	switch value {
	case xpsNamespace + "/required-resource",
		openXPSNamespace + "/required-resource",
		xpsNamespace + "/fixedrepresentation",
		openXPSNamespace + "/fixedrepresentation",
		xpsNamespace + "/restricted-font",
		openXPSNamespace + "/restricted-font",
		xpsNamespace + "/documentstructure",
		openXPSNamespace + "/documentstructure",
		xpsNamespace + "/storyfragments",
		openXPSNamespace + "/storyfragments",
		xpsNamespace + "/discard-control",
		openXPSNamespace + "/discard-control",
		xpsNamespace + "/printticket",
		openXPSNamespace + "/printticket",
		opcCoreRel,
		thumbnailRelationship,
		opcSignatureOriginRel,
		opcSignatureRel,
		opcCertificateRel:
		return true
	}
	return false
}

// parseFastRelationshipsContext 使用零反射零DOM单遍字节扫描快速解析标准UTF-8关系部件，遇非标准前缀、MCE或CDATA时无缝回退通用管线
// 入参: ctx 取消Context, data 原始关系XML字节, limits XML资源上限, source 关系源部件URI
// 返回: []Relationship 解析结果, bool 是否由快速路径处理完成, error XML、关系或预算错误
func parseFastRelationshipsContext(ctx context.Context, data []byte, limits Limits, source string) ([]Relationship, bool, error) {
	if err := checkContext(ctx); err != nil {
		return nil, true, err
	}
	namespaceLimit := limits.MaxXMLBindings
	if namespaceLimit == 0 {
		namespaceLimit = DefaultLimits().MaxXMLBindings
	}
	if namespaceLimit < 1 {
		return nil, true, fmt.Errorf("%w: XML namespace binding limit", ErrInvalid)
	}
	decoded, encoding, _, err := xmlSplitEncodingAndBOM(data, limits.MaxPartBytes)
	if err != nil {
		return nil, true, err
	}
	n := len(decoded)
	pos := 0
	started := false
	skipMisc := func() (bool, error) {
		for pos < n {
			if decoded[pos] != '<' {
				textStart := pos
				lt := bytes.IndexByte(decoded[pos:], '<')
				if lt < 0 {
					pos = n
				} else {
					pos += lt
				}
				if !xmlWhitespaceBytes(decoded[textStart:pos]) {
					return false, fmt.Errorf("%w: text outside XML root", ErrInvalid)
				}
				started = true
				continue
			}
			if pos+1 >= n {
				return false, fmt.Errorf("%w: unexpected EOF after <", ErrInvalid)
			}
			switch decoded[pos+1] {
			case '!':
				if bytes.HasPrefix(decoded[pos:], xmlCommentPrefix) {
					end := bytes.Index(decoded[pos+4:], xmlCommentSuffix)
					if end < 0 {
						return false, fmt.Errorf("%w: unclosed XML comment", ErrInvalid)
					}
					body := decoded[pos+4 : pos+4+end]
					if bytes.Contains(body, xmlCommentDashDash) || len(body) > 0 && body[len(body)-1] == '-' || !xmlValidBytes(body) {
						return false, fmt.Errorf("%w: invalid XML comment", ErrInvalid)
					}
					pos += 4 + end + 3
					started = true
					continue
				}
				if bytes.HasPrefix(decoded[pos:], xmlCDATAPrefix) {
					return true, nil
				}
				return false, fmt.Errorf("%w: XML document type declarations are forbidden", ErrInvalid)
			case '?':
				end := bytes.Index(decoded[pos+2:], xmlPISuffix)
				if end < 0 {
					return false, fmt.Errorf("%w: unclosed XML processing instruction", ErrInvalid)
				}
				piRaw := decoded[pos : pos+2+end+2]
				inner := decoded[pos+2 : pos+2+end]
				if !xmlValidBytes(inner) {
					return false, fmt.Errorf("%w: invalid XML processing instruction", ErrInvalid)
				}
				tEnd := 0
				for tEnd < len(inner) && !xmlSpace(inner[tEnd]) {
					tEnd++
				}
				target := string(inner[:tEnd])
				if !xmlNCName(target) {
					return false, fmt.Errorf("%w: invalid XML processing instruction", ErrInvalid)
				}
				sep := 2 + len(target)
				if sep >= len(piRaw) || !xmlSpace(piRaw[sep]) && !bytes.Equal(piRaw[sep:], xmlPISuffix) {
					return false, fmt.Errorf("%w: invalid XML processing instruction", ErrInvalid)
				}
				if strings.EqualFold(target, "xml") {
					if started || target != "xml" {
						return false, fmt.Errorf("%w: misplaced XML declaration", ErrInvalid)
					}
					inst := bytes.TrimLeft(inner[tEnd:], " \t\r\n")
					if err := xmlDeclaration(inst, encoding); err != nil {
						return false, err
					}
				}
				pos += 2 + end + 2
				started = true
				continue
			default:
				return false, nil
			}
		}
		return false, nil
	}
	fallback, err := skipMisc()
	if fallback {
		return nil, false, nil
	}
	if err != nil {
		return nil, true, err
	}
	if pos >= n || decoded[pos] != '<' {
		return nil, true, fmt.Errorf("%w: empty XML", ErrInvalid)
	}
	if pos+1 >= n || decoded[pos+1] == '/' {
		return nil, true, fmt.Errorf("%w: mismatched XML end element", ErrInvalid)
	}
	pos++
	rootSp, rootLoc, nextPos, nameFallback, err := scanFastXMLQNameBytes(decoded, pos)
	if nameFallback {
		return nil, false, nil
	}
	if err != nil {
		return nil, true, err
	}
	if len(rootSp) != 0 || string(rootLoc) != "Relationships" {
		return nil, false, nil
	}
	pos = nextPos
	scratch := acquireFastXMLScratch()
	defer releaseFastXMLScratch(scratch)
	var localIntern [128]string
	rootSelfClosing := false
	hasDefaultNS := false
	nsBindings := 1
	for {
		wsStart := pos
		for pos < n && xmlSpace(decoded[pos]) {
			pos++
		}
		if pos >= n {
			return nil, true, fmt.Errorf("%w: incomplete start tag", ErrInvalid)
		}
		if decoded[pos] == '>' {
			pos++
			break
		}
		if decoded[pos] == '/' {
			if pos+1 >= n || decoded[pos+1] != '>' {
				return nil, true, fmt.Errorf("%w: malformed empty XML element", ErrInvalid)
			}
			rootSelfClosing = true
			pos += 2
			break
		}
		if pos == wsStart {
			return nil, true, fmt.Errorf("%w: missing whitespace between XML attributes", ErrInvalid)
		}
		aSp, aLoc, afterName, aFallback, aErr := scanFastXMLQNameBytes(decoded, pos)
		if aFallback {
			return nil, false, nil
		}
		if aErr != nil {
			return nil, true, aErr
		}
		pos = afterName
		for pos < n && xmlSpace(decoded[pos]) {
			pos++
		}
		if pos >= n || decoded[pos] != '=' {
			return nil, true, fmt.Errorf("%w: missing XML attribute assignment", ErrInvalid)
		}
		pos++
		for pos < n && xmlSpace(decoded[pos]) {
			pos++
		}
		if pos >= n || decoded[pos] != '"' && decoded[pos] != '\'' {
			return nil, true, fmt.Errorf("%w: unquoted XML attribute", ErrInvalid)
		}
		quote := decoded[pos]
		pos++
		qIdx := bytes.IndexByte(decoded[pos:], quote)
		if qIdx < 0 {
			return nil, true, fmt.Errorf("%w: incomplete XML attribute", ErrInvalid)
		}
		val, nextBuf, valErr := decodeFastXMLAttrBytes(decoded[pos:pos+qIdx], scratch.decodeBuf, &localIntern)
		scratch.decodeBuf = nextBuf
		if valErr != nil {
			return nil, true, valErr
		}
		pos += qIdx + 1
		if len(aSp) == 0 && string(aLoc) == "xmlns" {
			if hasDefaultNS {
				return nil, true, fmt.Errorf("%w: duplicate XML attribute xmlns", ErrInvalid)
			}
			if val != opcRelsNS {
				return nil, false, nil
			}
			hasDefaultNS = true
			nsBindings++
			if nsBindings > namespaceLimit {
				return nil, true, fmt.Errorf("%w: XML namespace binding budget", ErrLimit)
			}
			continue
		}
		return nil, false, nil
	}
	if !hasDefaultNS {
		return nil, false, nil
	}
	count := 1
	if count > limits.MaxXMLNodes || limits.MaxXMLDepth < 1 {
		return nil, true, fmt.Errorf("%w: XML complexity", ErrLimit)
	}
	var result []Relationship
	var ids map[string]struct{}
	if !rootSelfClosing {
		closedRoot := false
		for pos < n {
			if ctx != nil && count&63 == 0 {
				if err := checkContext(ctx); err != nil {
					return nil, true, err
				}
			}
			if decoded[pos] != '<' {
				textStart := pos
				lt := bytes.IndexByte(decoded[pos:], '<')
				if lt < 0 {
					return nil, true, fmt.Errorf("%w: unclosed XML element", ErrInvalid)
				}
				chunk := decoded[textStart : pos+lt]
				if !xmlWhitespaceBytes(chunk) {
					return nil, false, nil
				}
				pos += lt
				continue
			}
			if pos+1 >= n {
				return nil, true, fmt.Errorf("%w: unexpected EOF after <", ErrInvalid)
			}
			switch decoded[pos+1] {
			case '!':
				if bytes.HasPrefix(decoded[pos:], xmlCommentPrefix) {
					end := bytes.Index(decoded[pos+4:], xmlCommentSuffix)
					if end < 0 {
						return nil, true, fmt.Errorf("%w: unclosed XML comment", ErrInvalid)
					}
					body := decoded[pos+4 : pos+4+end]
					if bytes.Contains(body, xmlCommentDashDash) || len(body) > 0 && body[len(body)-1] == '-' || !xmlValidBytes(body) {
						return nil, true, fmt.Errorf("%w: invalid XML comment", ErrInvalid)
					}
					pos += 4 + end + 3
					continue
				}
				if bytes.HasPrefix(decoded[pos:], xmlCDATAPrefix) {
					return nil, false, nil
				}
				return nil, true, fmt.Errorf("%w: XML document type declarations are forbidden", ErrInvalid)
			case '?':
				end := bytes.Index(decoded[pos+2:], xmlPISuffix)
				if end < 0 {
					return nil, true, fmt.Errorf("%w: unclosed XML processing instruction", ErrInvalid)
				}
				piRaw := decoded[pos : pos+2+end+2]
				inner := decoded[pos+2 : pos+2+end]
				if !xmlValidBytes(inner) {
					return nil, true, fmt.Errorf("%w: invalid XML processing instruction", ErrInvalid)
				}
				tEnd := 0
				for tEnd < len(inner) && !xmlSpace(inner[tEnd]) {
					tEnd++
				}
				target := string(inner[:tEnd])
				if !xmlNCName(target) {
					return nil, true, fmt.Errorf("%w: invalid XML processing instruction", ErrInvalid)
				}
				sep := 2 + len(target)
				if sep >= len(piRaw) || !xmlSpace(piRaw[sep]) && !bytes.Equal(piRaw[sep:], xmlPISuffix) {
					return nil, true, fmt.Errorf("%w: invalid XML processing instruction", ErrInvalid)
				}
				if strings.EqualFold(target, "xml") {
					return nil, true, fmt.Errorf("%w: misplaced XML declaration", ErrInvalid)
				}
				pos += 2 + end + 2
				continue
			case '/':
				pos += 2
				endSp, endLoc, afterEnd, endFallback, endErr := scanFastXMLQNameBytes(decoded, pos)
				if endFallback {
					return nil, false, nil
				}
				if endErr != nil {
					return nil, true, endErr
				}
				pos = afterEnd
				for pos < n && xmlSpace(decoded[pos]) {
					pos++
				}
				if pos >= n || decoded[pos] != '>' {
					return nil, true, fmt.Errorf("%w: unclosed XML end tag", ErrInvalid)
				}
				pos++
				if len(endSp) != 0 || string(endLoc) != "Relationships" {
					return nil, true, fmt.Errorf("%w: mismatched XML end element", ErrInvalid)
				}
				closedRoot = true
			}
			if closedRoot {
				break
			}
			pos++
			childSp, childLoc, afterChild, childFallback, childErr := scanFastXMLQNameBytes(decoded, pos)
			if childFallback {
				return nil, false, nil
			}
			if childErr != nil {
				return nil, true, childErr
			}
			if len(childSp) != 0 || string(childLoc) != "Relationship" {
				return nil, false, nil
			}
			pos = afterChild
			count++
			if count > limits.MaxXMLNodes || limits.MaxXMLDepth < 2 {
				return nil, true, fmt.Errorf("%w: XML complexity", ErrLimit)
			}
			var idVal, typeVal, targetVal, modeVal string
			var seenMask uint8
			selfClosing := false
			for {
				wsStart := pos
				for pos < n && xmlSpace(decoded[pos]) {
					pos++
				}
				if pos >= n {
					return nil, true, fmt.Errorf("%w: incomplete start tag", ErrInvalid)
				}
				if decoded[pos] == '>' {
					pos++
					break
				}
				if decoded[pos] == '/' {
					if pos+1 >= n || decoded[pos+1] != '>' {
						return nil, true, fmt.Errorf("%w: malformed empty XML element", ErrInvalid)
					}
					selfClosing = true
					pos += 2
					break
				}
				if pos == wsStart {
					return nil, true, fmt.Errorf("%w: missing whitespace between XML attributes", ErrInvalid)
				}
				aSp, aLoc, afterAttr, aFallback, aErr := scanFastXMLQNameBytes(decoded, pos)
				if aFallback {
					return nil, false, nil
				}
				if aErr != nil {
					return nil, true, aErr
				}
				if len(aSp) != 0 {
					return nil, false, nil
				}
				pos = afterAttr
				for pos < n && xmlSpace(decoded[pos]) {
					pos++
				}
				if pos >= n || decoded[pos] != '=' {
					return nil, true, fmt.Errorf("%w: missing XML attribute assignment", ErrInvalid)
				}
				pos++
				for pos < n && xmlSpace(decoded[pos]) {
					pos++
				}
				if pos >= n || decoded[pos] != '"' && decoded[pos] != '\'' {
					return nil, true, fmt.Errorf("%w: unquoted XML attribute", ErrInvalid)
				}
				quote := decoded[pos]
				pos++
				qIdx := bytes.IndexByte(decoded[pos:], quote)
				if qIdx < 0 {
					return nil, true, fmt.Errorf("%w: incomplete XML attribute", ErrInvalid)
				}
				val, nextBuf, valErr := decodeFastXMLAttrBytes(decoded[pos:pos+qIdx], scratch.decodeBuf, &localIntern)
				scratch.decodeBuf = nextBuf
				if valErr != nil {
					return nil, true, valErr
				}
				pos += qIdx + 1
				switch string(aLoc) {
				case "Id":
					if seenMask&1 != 0 {
						return nil, true, fmt.Errorf("%w: duplicate XML attribute Id", ErrInvalid)
					}
					seenMask |= 1
					idVal = val
				case "Type":
					if seenMask&2 != 0 {
						return nil, true, fmt.Errorf("%w: duplicate XML attribute Type", ErrInvalid)
					}
					seenMask |= 2
					typeVal = val
				case "Target":
					if seenMask&4 != 0 {
						return nil, true, fmt.Errorf("%w: duplicate XML attribute Target", ErrInvalid)
					}
					seenMask |= 4
					targetVal = val
				case "TargetMode":
					if seenMask&8 != 0 {
						return nil, true, fmt.Errorf("%w: duplicate XML attribute TargetMode", ErrInvalid)
					}
					seenMask |= 8
					modeVal = val
				case "xmlns":
					return nil, false, nil
				default:
					return nil, true, fmt.Errorf("%w: unexpected OPC attribute %q", ErrInvalid, string(aLoc))
				}
			}
			if !selfClosing {
				closedChild := false
				for pos < n {
					if decoded[pos] != '<' {
						textStart := pos
						lt := bytes.IndexByte(decoded[pos:], '<')
						if lt < 0 {
							return nil, true, fmt.Errorf("%w: unclosed XML element", ErrInvalid)
						}
						_, nextBuf, txtErr := decodeFastXMLTextBytes(decoded[textStart:pos+lt], scratch.decodeBuf)
						scratch.decodeBuf = nextBuf
						if txtErr != nil {
							return nil, true, txtErr
						}
						pos += lt
						continue
					}
					if pos+1 >= n {
						return nil, true, fmt.Errorf("%w: unexpected EOF after <", ErrInvalid)
					}
					if decoded[pos+1] == '/' {
						pos += 2
						eSp, eLoc, afterEnd, eFallback, eErr := scanFastXMLQNameBytes(decoded, pos)
						if eFallback {
							return nil, false, nil
						}
						if eErr != nil {
							return nil, true, eErr
						}
						pos = afterEnd
						for pos < n && xmlSpace(decoded[pos]) {
							pos++
						}
						if pos >= n || decoded[pos] != '>' {
							return nil, true, fmt.Errorf("%w: unclosed XML end tag", ErrInvalid)
						}
						pos++
						if len(eSp) != 0 || string(eLoc) != "Relationship" {
							return nil, true, fmt.Errorf("%w: mismatched XML end element", ErrInvalid)
						}
						closedChild = true
						break
					}
					if decoded[pos+1] == '!' && bytes.HasPrefix(decoded[pos:], xmlCommentPrefix) {
						end := bytes.Index(decoded[pos+4:], xmlCommentSuffix)
						if end < 0 {
							return nil, true, fmt.Errorf("%w: unclosed XML comment", ErrInvalid)
						}
						body := decoded[pos+4 : pos+4+end]
						if bytes.Contains(body, xmlCommentDashDash) || len(body) > 0 && body[len(body)-1] == '-' || !xmlValidBytes(body) {
							return nil, true, fmt.Errorf("%w: invalid XML comment", ErrInvalid)
						}
						pos += 4 + end + 3
						continue
					}
					return nil, false, nil
				}
				if !closedChild {
					return nil, true, fmt.Errorf("%w: unclosed XML element", ErrInvalid)
				}
			}
			rel := Relationship{ID: strings.Trim(idVal, " \t\r\n"), Type: typeVal, Target: targetVal, TargetMode: TargetMode(modeVal)}
			if !xmlNCName(rel.ID) {
				return nil, true, fmt.Errorf("%w: invalid or duplicate relationship ID %q", ErrInvalid, rel.ID)
			}
			if ids == nil {
				ids = make(map[string]struct{}, 8)
			}
			if _, dup := ids[rel.ID]; dup {
				return nil, true, fmt.Errorf("%w: invalid or duplicate relationship ID %q", ErrInvalid, rel.ID)
			}
			ids[rel.ID] = struct{}{}
			if !isStandardRelationshipTypeURI(rel.Type) {
				typeURI, uErr := opcURI(rel.Type)
				if uErr != nil || typeURI.Scheme == "" {
					return nil, true, fmt.Errorf("%w: relationship type must be an absolute URI", ErrInvalid)
				}
			}
			if seenMask&8 == 0 {
				rel.TargetMode = TargetModeInternal
			}
			if rel.Target == "" {
				return nil, true, fmt.Errorf("%w: empty relationship target", ErrInvalid)
			}
			switch rel.TargetMode {
			case TargetModeInternal:
				target, rErr := resolvePart(source, rel.Target)
				if rErr != nil {
					return nil, true, fmt.Errorf("%w: relationship %q: %w", ErrInvalid, rel.ID, rErr)
				}
				if opcRelationshipName(target) {
					return nil, true, fmt.Errorf("%w: relationship targets a relationships part", ErrInvalid)
				}
			case TargetModeExternal:
				if _, uErr := opcURI(rel.Target); uErr != nil {
					return nil, true, fmt.Errorf("%w: relationship %q: %w", ErrInvalid, rel.ID, uErr)
				}
			default:
				return nil, true, fmt.Errorf("%w: invalid TargetMode %q", ErrInvalid, rel.TargetMode)
			}
			result = append(result, rel)
		}
		if !closedRoot {
			return nil, true, fmt.Errorf("%w: unclosed XML element", ErrInvalid)
		}
	}
	started = true
	tailFallback, err := skipMisc()
	if tailFallback {
		return nil, false, nil
	}
	if err != nil {
		return nil, true, err
	}
	if pos < n {
		return nil, true, fmt.Errorf("%w: multiple XML roots", ErrInvalid)
	}
	if err := checkContext(ctx); err != nil {
		return nil, true, err
	}
	return result, true, nil
}

// parseRelationship 共用关系属性、部件内ID及URI校验，不访问内部或外部目标
// 入参: source 关系源URI, element 已过滤元素, attrs 无限定属性, ids 本关系部件的已用ID
// 返回: Relationship 规范化关系，Target保留原值, error 结构、ID、URI或模式错误
func parseRelationship(source string, element xml.StartElement, attrs map[string]string, ids map[string]bool) (Relationship, error) {
	if element.Name != (xml.Name{Space: opcRelsNS, Local: "Relationship"}) {
		return Relationship{}, fmt.Errorf("%w: unexpected relationship element %q", ErrInvalid, element.Name.Local)
	}
	if err := opcAttributes(attrs, "Id", "Type", "Target", "TargetMode"); err != nil {
		return Relationship{}, err
	}
	rel := Relationship{ID: strings.Trim(attrs["Id"], " \t\r\n"), Type: attrs["Type"], Target: attrs["Target"], TargetMode: TargetMode(attrs["TargetMode"])}
	if !xmlNCName(rel.ID) || ids[rel.ID] {
		return Relationship{}, fmt.Errorf("%w: invalid or duplicate relationship ID %q", ErrInvalid, rel.ID)
	}
	ids[rel.ID] = true
	typeURI, err := opcURI(rel.Type)
	if err != nil || typeURI.Scheme == "" {
		return Relationship{}, fmt.Errorf("%w: relationship type must be an absolute URI", ErrInvalid)
	}
	if _, ok := attrs["TargetMode"]; !ok {
		rel.TargetMode = TargetModeInternal
	}
	if rel.Target == "" {
		return Relationship{}, fmt.Errorf("%w: empty relationship target", ErrInvalid)
	}
	switch rel.TargetMode {
	case TargetModeInternal:
		target, err := resolvePart(source, rel.Target)
		if err != nil {
			return Relationship{}, fmt.Errorf("%w: relationship %q: %w", ErrInvalid, rel.ID, err)
		}
		if opcRelationshipName(target) {
			return Relationship{}, fmt.Errorf("%w: relationship targets a relationships part", ErrInvalid)
		}
	case TargetModeExternal:
		if _, err := opcURI(rel.Target); err != nil {
			return Relationship{}, fmt.Errorf("%w: relationship %q: %w", ErrInvalid, rel.ID, err)
		}
	default:
		return Relationship{}, fmt.Errorf("%w: invalid TargetMode %q", ErrInvalid, rel.TargetMode)
	}
	return rel, nil
}

// opcMetadataContext 在取消检查下校验两层OPC元数据，对内容类型流与关系部件优先走无指针扁平XML表零树解析
// 入参: ctx 取消Context, data XML数据, limits 资源上限, namespace 预期命名空间, root 根元素名, visit 子元素处理函数
// 返回: error 错误信息
func opcMetadataContext(ctx context.Context, data []byte, limits Limits, namespace, root string, visit func(xml.StartElement, map[string]string) error) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	if doc, handled, err := decodeXMLFlatContext(data, limits, ctx); handled {
		if err != nil {
			return err
		}
		defer releaseFlatXMLDoc(doc)
		nsID := flatStaticNSID([]byte(namespace))
		rootID := flatStaticNameID([]byte(root))
		if !doc.hasMCE && nsID != flatNSEmpty && rootID != flatNameEmpty && doc.namespacesUnderstood(nsID, nsID) {
			rn := &doc.nodes[doc.root]
			if rn.spaceID != nsID || rn.localID != rootID {
				return fmt.Errorf("%w: invalid OPC XML root", ErrInvalid)
			}
			for i := rn.firstAttr; i < rn.firstAttr+rn.attrCount; i++ {
				a := doc.attrs[i]
				if a.flags&flatAttrIsXMLNS != 0 {
					continue
				}
				if a.spaceID != flatNSEmpty {
					return fmt.Errorf("%w: namespaced OPC attribute %q", ErrUnsupported, doc.nameString(a.localID))
				}
				return fmt.Errorf("%w: attributes on OPC XML root", ErrInvalid)
			}
			if !xmlWhitespaceBytes(doc.nodeTextBytes(rn)) {
				return fmt.Errorf("%w: attributes on OPC XML root", ErrInvalid)
			}
			attrs := make(map[string]string, 4)
			for c := rn.firstChild; c >= 0; c = doc.nodes[c].nextSib {
				cn := &doc.nodes[c]
				if cn.spaceID != nsID {
					return fmt.Errorf("%w: unexpected OPC namespace %q", ErrUnsupported, doc.nsString(cn.spaceID))
				}
				if namespace != opcRelsNS && !xmlWhitespaceBytes(doc.nodeTextBytes(cn)) {
					return fmt.Errorf("%w: unexpected OPC XML text", ErrInvalid)
				}
				clear(attrs)
				for i := cn.firstAttr; i < cn.firstAttr+cn.attrCount; i++ {
					a := doc.attrs[i]
					if a.flags&flatAttrIsXMLNS != 0 {
						continue
					}
					if a.spaceID != flatNSEmpty {
						return fmt.Errorf("%w: namespaced OPC attribute %q", ErrUnsupported, doc.nameString(a.localID))
					}
					attrs[doc.nameString(a.localID)] = doc.attrString(a)
				}
				if cn.childCount != 0 {
					return fmt.Errorf("%w: nested OPC metadata content", ErrInvalid)
				}
				if err := visit(xml.StartElement{Name: xml.Name{Space: namespace, Local: doc.nameString(cn.localID)}}, attrs); err != nil {
					return err
				}
			}
			return nil
		}
		document, err := doc.toXMLElement(ctx)
		if err != nil {
			return err
		}
		document, err = preprocessXMLContext(document, []string{namespace}, ctx)
		if err != nil {
			return err
		}
		return opcMetadataElements(document, namespace, root, visit)
	}
	document, err := decodeXMLContext(data, limits, ctx)
	if err != nil {
		return err
	}
	document, err = preprocessXMLContext(document, []string{namespace}, ctx)
	if err != nil {
		return err
	}
	return opcMetadataElements(document, namespace, root, visit)
}

// opcMetadataElements 校验已完成兼容处理的OPC元数据根及直接子元素，关系正文沿用正式模式的字符串类型
// 入参: document 已过滤根, namespace 预期命名空间, root 根名称, visit 子元素处理函数
// 返回: error 根、属性、子结构或处理错误
func opcMetadataElements(document *xmlElement, namespace, root string, visit func(xml.StartElement, map[string]string) error) error {
	if document.Name != (xml.Name{Space: namespace, Local: root}) {
		return fmt.Errorf("%w: invalid OPC XML root", ErrInvalid)
	}
	attrs, err := opcMetadataAttributes(document, namespace)
	if err != nil {
		return err
	}
	if len(attrs) != 0 || !xmlWhitespace(document.Text) {
		return fmt.Errorf("%w: attributes on OPC XML root", ErrInvalid)
	}
	for _, element := range document.Children {
		if namespace != opcRelsNS && !xmlWhitespace(element.Text) {
			return fmt.Errorf("%w: unexpected OPC XML text", ErrInvalid)
		}
		attrs, err := opcMetadataAttributes(element, namespace)
		if err != nil {
			return err
		}
		if len(element.Children) != 0 {
			return fmt.Errorf("%w: nested OPC metadata content", ErrInvalid)
		}
		if err := visit(xml.StartElement{Name: element.Name, Attr: element.Attr}, attrs); err != nil {
			return err
		}
	}
	return nil
}

// opcMetadataAttributes 校验OPC元素的命名空间及属性，文本约束由元素类型决定，忽略命名空间声明
// 入参: element 已解码的元素, namespace 预期命名空间
// 返回: map[string]string 无命名空间的属性, error 错误信息
func opcMetadataAttributes(element *xmlElement, namespace string) (map[string]string, error) {
	if element.Name.Space != namespace {
		return nil, fmt.Errorf("%w: unexpected OPC namespace %q", ErrUnsupported, element.Name.Space)
	}
	attrs := make(map[string]string)
	for _, attr := range element.Attr {
		if attr.Name.Space == xmlnsNamespace || attr.Name.Space == "" && attr.Name.Local == "xmlns" {
			continue
		}
		if attr.Name.Space != "" {
			return nil, fmt.Errorf("%w: namespaced OPC attribute %q", ErrUnsupported, attr.Name.Local)
		}
		attrs[attr.Name.Local] = attr.Value
	}
	return attrs, nil
}

// opcAttributes 检查无命名空间的属性是否属于允许集合
// 入参: attrs 属性映射, allowed 允许的属性名
// 返回: error 错误信息
func opcAttributes(attrs map[string]string, allowed ...string) error {
	for name := range attrs {
		if !slices.Contains(allowed, name) {
			return fmt.Errorf("%w: unexpected OPC attribute %q", ErrInvalid, name)
		}
	}
	return nil
}

// validateZIPMetadata 校验单个ZIP物理头的名称、扩展字段与注释字节总长不超过上限
// 入参: nameBytes 名称字节数, extraBytes 扩展字段字节数, commentBytes 注释字节数，本地头为零
// 返回: error 非法长度或超过65535字节的格式错误
func validateZIPMetadata(nameBytes, extraBytes, commentBytes int) error {
	remaining := packageZIPMetadataLimit
	for _, size := range [...]int{nameBytes, extraBytes, commentBytes} {
		if size < 0 || size > remaining {
			return fmt.Errorf("%w: ZIP item name, extra and comment exceed 65535 bytes", ErrInvalid)
		}
		remaining -= size
	}
	return nil
}

// readPackageZIPAt 严格读取已确认范围内的结构字段，保留底层读取错误
// 入参: input 包输入, size 输入总长, offset 结构偏移, output 字段缓冲
// 返回: error 边界、短读或输入错误
func readPackageZIPAt(input io.ReaderAt, size, offset int64, output []byte) error {
	if offset < 0 || offset > size || int64(len(output)) > size-offset {
		return fmt.Errorf("%w: ZIP structural range", ErrInvalid)
	}
	n, err := input.ReadAt(output, offset)
	if n != len(output) {
		if err == nil {
			err = io.ErrUnexpectedEOF
		}
		return &packageReadError{err: fmt.Errorf("%w: ZIP structural read: %w", ErrInvalid, err)}
	}
	if err != nil && err != io.EOF {
		return &packageReadError{err: err}
	}
	return nil
}

// acquirePackageZIPWindow 从对象池借用128KB顺序预读窗口缓冲供ZIP结构校验复用
// 返回: []byte 窗口缓冲切片, *[]byte 归还池句柄
func acquirePackageZIPWindow() ([]byte, *[]byte) {
	var holder *[]byte
	if pooled := packageZIPWindowPool.Get(); pooled != nil {
		holder = pooled.(*[]byte)
	} else {
		holder = new([]byte)
	}
	buf := *holder
	if cap(buf) < packageZIPWindowBytes {
		buf = make([]byte, packageZIPWindowBytes)
	} else {
		buf = buf[:packageZIPWindowBytes]
	}
	*holder = buf[:0]
	return buf, holder
}

// releasePackageZIPWindow 将容量受控的ZIP顺序窗口缓冲安全归还复用池
// 入参: holder 缓冲池句柄，nil时忽略
func releasePackageZIPWindow(holder *[]byte) {
	if holder == nil || cap(*holder) > packageZIPWindowBytes {
		return
	}
	*holder = (*holder)[:0]
	packageZIPWindowPool.Put(holder)
}

// zipDetectUTF8 判定名称或注释字节是否为合法UTF-8及是否含非ASCII字节，逻辑与Go archive/zip一致
// 入参: s 原始字节字符串
// 返回: bool 是否合法UTF-8, bool 是否含需UTF-8标志的非ASCII字符
func zipDetectUTF8(s string) (bool, bool) {
	require := false
	for i := 0; i < len(s); {
		if s[i] < utf8.RuneSelf {
			if s[i] < 0x20 || s[i] > 0x7d || s[i] == 0x5c {
				require = true
			}
			i++
			continue
		}
		r, size := utf8.DecodeRuneInString(s[i:])
		if r == utf8.RuneError && size == 1 {
			return false, false
		}
		require = true
		i += size
	}
	return true, require
}

// zipMSDOSTime 将MS-DOS日期时间字解码为UTC时间戳
// 入参: dosDate MS-DOS日期字, dosTime MS-DOS时间字
// 返回: time.Time 对应UTC时间
func zipMSDOSTime(dosDate, dosTime uint16) time.Time {
	return time.Date(
		int(dosDate>>9)+1980,
		time.Month((dosDate>>5)&0x0f),
		int(dosDate&0x1f),
		int(dosTime>>11),
		int((dosTime>>5)&0x3f),
		int(dosTime&0x1f)*2,
		0,
		time.UTC,
	)
}

// zipExtraModifiedTime 解析中央目录扩展字段中的Extended Timestamp、Info-ZIP Unix或NTFS修改时间
// 入参: extra 扩展字段原始字节, base MS-DOS基础时间戳
// 返回: time.Time 最终生效修改时间
func zipExtraModifiedTime(extra []byte, base time.Time) time.Time {
	modified := base
	for len(extra) >= 4 {
		tag := binary.LittleEndian.Uint16(extra)
		size := int(binary.LittleEndian.Uint16(extra[2:]))
		if size > len(extra)-4 {
			break
		}
		field := extra[4 : 4+size]
		extra = extra[4+size:]
		switch tag {
		case 0x5455:
			if len(field) >= 5 && field[0]&1 != 0 {
				modified = time.Unix(int64(int32(binary.LittleEndian.Uint32(field[1:]))), 0).UTC()
			}
		case 0x5855:
			if len(field) >= 8 {
				modified = time.Unix(int64(int32(binary.LittleEndian.Uint32(field[4:]))), 0).UTC()
			}
		case 0x000a:
			if len(field) >= 4 {
				sub := field[4:]
				for len(sub) >= 4 {
					subTag := binary.LittleEndian.Uint16(sub)
					subSize := int(binary.LittleEndian.Uint16(sub[2:]))
					if subSize > len(sub)-4 {
						break
					}
					if subTag == 0x0001 && subSize == 24 {
						ts := int64(binary.LittleEndian.Uint64(sub[4:])) - 116444736000000000
						modified = time.Unix(ts/1e7, (ts%1e7)*100).UTC()
						break
					}
					sub = sub[4+subSize:]
				}
			}
		}
	}
	return modified
}

// parsePackageZIPCentralWithRaw 单遍零拷贝解析ZIP中央目录，合并zip.FileHeader元数据构建与物理槽位提取，取代zip.NewReader二次扫描
// 入参: ctx 取消Context, input 包输入, rawData 可选只读完整ZIP切片, layout 已解析结束记录
// 返回: []*zip.File 连续Arena分配的条目切片, []packageZIPLocalSlot 未排序物理槽位切片, error 中央目录、ZIP64、多卷、偏移或输入错误
func parsePackageZIPCentralWithRaw(ctx context.Context, input io.ReaderAt, rawData []byte, layout packageZIPLayout) ([]*zip.File, []packageZIPLocalSlot, error) {
	win := packageZIPWindowReader{input: input, raw: rawData, end: layout.end}
	defer win.close()
	count := int(layout.count)
	fileArena := make([]zip.File, count)
	files := make([]*zip.File, count)
	slots := make([]packageZIPLocalSlot, count)
	position := layout.central
	hasLastDOS := false
	var lastDOSDate, lastDOSTime uint16
	var lastDOSTimeVal time.Time
	for idx := range count {
		if err := checkContext(ctx); err != nil {
			return nil, nil, err
		}
		fixed, err := win.slice(position, 46)
		if err != nil {
			return nil, nil, err
		}
		if binary.LittleEndian.Uint32(fixed) != packageZIPCentralSignature {
			return nil, nil, fmt.Errorf("%w: ZIP central record signature", ErrInvalid)
		}
		creatorVersion := binary.LittleEndian.Uint16(fixed[4:])
		readerVersion := binary.LittleEndian.Uint16(fixed[6:])
		flags := binary.LittleEndian.Uint16(fixed[8:])
		method := binary.LittleEndian.Uint16(fixed[10:])
		modTime := binary.LittleEndian.Uint16(fixed[12:])
		modDate := binary.LittleEndian.Uint16(fixed[14:])
		crc := binary.LittleEndian.Uint32(fixed[16:])
		cdComp := binary.LittleEndian.Uint32(fixed[20:])
		cdUncomp := binary.LittleEndian.Uint32(fixed[24:])
		nameBytes := int(binary.LittleEndian.Uint16(fixed[28:]))
		extraBytes := int(binary.LittleEndian.Uint16(fixed[30:]))
		commentBytes := int(binary.LittleEndian.Uint16(fixed[32:]))
		disk := uint64(binary.LittleEndian.Uint16(fixed[34:]))
		extAttrs := binary.LittleEndian.Uint32(fixed[38:])
		cdOffset := binary.LittleEndian.Uint32(fixed[42:])
		varLen := nameBytes + extraBytes + commentBytes
		variable, err := win.slice(position+46, varLen)
		if err != nil {
			return nil, nil, err
		}
		name := string(variable[:nameBytes])
		if err := validateZIPMetadata(nameBytes, extraBytes, commentBytes); err != nil {
			return nil, nil, &PartError{Part: "/" + strings.TrimPrefix(name, "/"), Err: err}
		}
		extraRaw := variable[nameBytes : nameBytes+extraBytes]
		uncomp64, comp64, offset, disk, _, err := packageZIP64Values(extraRaw, uint64(cdUncomp), uint64(cdComp), uint64(cdOffset), disk)
		if err != nil {
			return nil, nil, err
		}
		if disk != 0 {
			return nil, nil, fmt.Errorf("%w: multiple ZIP disks", ErrUnsupported)
		}
		if offset > uint64(layout.central-layout.base) {
			return nil, nil, fmt.Errorf("%w: ZIP local header offset", ErrInvalid)
		}
		var extraCopy []byte
		if extraBytes > 0 {
			if rawData != nil {
				extraCopy = extraRaw
			} else {
				extraCopy = bytes.Clone(extraRaw)
			}
		}
		var comment string
		if commentBytes > 0 {
			comment = string(variable[nameBytes+extraBytes:])
		}
		if !hasLastDOS || modDate != lastDOSDate || modTime != lastDOSTime {
			lastDOSDate, lastDOSTime = modDate, modTime
			lastDOSTimeVal = zipMSDOSTime(modDate, modTime)
			hasLastDOS = true
		}
		modified := lastDOSTimeVal
		if extraBytes >= 4 {
			modified = zipExtraModifiedTime(extraRaw, modified)
		}
		nonUTF8 := false
		if flags&0x800 == 0 {
			v1, r1 := zipDetectUTF8(name)
			v2, r2 := zipDetectUTF8(comment)
			if v1 && v2 && (r1 || r2) {
				nonUTF8 = true
			}
		}
		f := &fileArena[idx]
		f.FileHeader = zip.FileHeader{
			Name:               name,
			Comment:            comment,
			NonUTF8:            nonUTF8,
			CreatorVersion:     creatorVersion,
			ReaderVersion:      readerVersion,
			Flags:              flags,
			Method:             method,
			Modified:           modified,
			ModifiedTime:       modTime,
			ModifiedDate:       modDate,
			CRC32:              crc,
			CompressedSize:     cdComp,
			UncompressedSize:   cdUncomp,
			CompressedSize64:   comp64,
			UncompressedSize64: uncomp64,
			Extra:              extraCopy,
			ExternalAttrs:      extAttrs,
		}
		files[idx] = f
		cdOffset64 := cdOffset == 0xffffffff
		cdSizeZIP64 := cdUncomp == 0xffffffff || cdComp == 0xffffffff
		slots[idx] = packageZIPLocalSlot{
			rec:         packageZIPLocal{file: f, start: layout.base + int64(offset), zip64: cdOffset64, cdSizeZIP64: cdSizeZIP64},
			fileIdx:     int32(idx),
			cdOffset64:  cdOffset64,
			cdSizeZIP64: cdSizeZIP64,
		}
		position += 46 + int64(varLen)
	}
	if position != layout.end {
		signature, err := win.slice(position, 6)
		if err != nil {
			return nil, nil, err
		}
		if binary.LittleEndian.Uint32(signature) != packageZIPDigitalSignature || position+6+int64(binary.LittleEndian.Uint16(signature[4:])) != layout.end {
			return nil, nil, fmt.Errorf("%w: ZIP central trailing record", ErrInvalid)
		}
	}
	return files, slots, nil
}

// finalizePackageZIPCentralSlots 校验Store尺寸与ZIP64提取版本、按物理偏移排序并执行防重叠与数据描述符空间静态预检
// 入参: input 包输入, rawData 可选只读完整ZIP切片, layout 已解析结束记录, slots 中央目录物理槽位切片
// 返回: *packageZIPLocalState 并发共享按需校验状态, []int32 原始条目序号至物理槽位索引映射, error 尺寸、版本、重叠或截断错误
func finalizePackageZIPCentralSlots(input io.ReaderAt, rawData []byte, layout packageZIPLayout, slots []packageZIPLocalSlot) (*packageZIPLocalState, []int32, error) {
	for i := range slots {
		file := slots[i].rec.file
		if file.Method == zip.Store && file.CompressedSize64 != file.UncompressedSize64 {
			return nil, nil, &PartError{Part: "/" + strings.TrimPrefix(file.Name, "/"), Err: fmt.Errorf("%w: stored ZIP item sizes", ErrInvalid)}
		}
		if (slots[i].cdOffset64 || slots[i].cdSizeZIP64 || file.CompressedSize64 >= 0xffffffff || file.UncompressedSize64 >= 0xffffffff) && file.ReaderVersion < 45 {
			return nil, nil, &PartError{Part: "/" + strings.TrimPrefix(file.Name, "/"), Err: fmt.Errorf("%w: ZIP64 extraction version", ErrInvalid)}
		}
	}
	slices.SortFunc(slots, func(a, b packageZIPLocalSlot) int {
		if a.rec.start < b.rec.start {
			return -1
		}
		if a.rec.start > b.rec.start {
			return 1
		}
		return 0
	})
	fileRecs := make([]int32, len(slots))
	for i := range slots {
		boundary := layout.central
		if i+1 < len(slots) {
			boundary = slots[i+1].rec.start
		}
		slots[i].boundary = boundary
		file := slots[i].rec.file
		start := slots[i].rec.start
		if start >= boundary {
			return nil, nil, &PartError{Part: "/" + strings.TrimPrefix(file.Name, "/"), Err: fmt.Errorf("%w: overlapping ZIP items", ErrInvalid)}
		}
		avail := uint64(boundary - start)
		minHead := uint64(30 + len(file.Name))
		if minHead > avail || file.CompressedSize64 > avail-minHead {
			return nil, nil, &PartError{Part: "/" + strings.TrimPrefix(file.Name, "/"), Err: fmt.Errorf("%w: overlapping ZIP items", ErrInvalid)}
		}
		if file.Flags&8 != 0 {
			minDesc := uint64(12)
			if slots[i].cdSizeZIP64 || file.CompressedSize64 >= 0xffffffff || file.UncompressedSize64 >= 0xffffffff {
				minDesc = 20
			}
			if minDesc > avail-minHead-file.CompressedSize64 {
				return nil, nil, &PartError{Part: "/" + strings.TrimPrefix(file.Name, "/"), Err: fmt.Errorf("%w: truncated ZIP data descriptor", ErrInvalid)}
			}
		}
		if slots[i].fileIdx >= 0 && int(slots[i].fileIdx) < len(fileRecs) {
			fileRecs[slots[i].fileIdx] = int32(i)
		}
	}
	state := &packageZIPLocalState{input: input, rawData: rawData, layout: layout, slots: slots}
	if len(slots) == 0 {
		state.allDone.Store(true)
	}
	return state, fileRecs, nil
}

// indexPackageZIPCentralWithRaw 仅扫描中央目录并执行物理排序与零IO静态安全预检，将ZIP本地头与描述符校验下沉至首次按需访问
// 入参: ctx 取消Context, input 包输入, rawData 可选只读完整ZIP切片, layout 已解析结束记录, files 标准库索引
// 返回: *packageZIPLocalState 并发共享按需校验状态, error 中央目录、ZIP64、版本、重叠或输入错误
func indexPackageZIPCentralWithRaw(ctx context.Context, input io.ReaderAt, rawData []byte, layout packageZIPLayout, files []*zip.File) (*packageZIPLocalState, error) {
	if layout.count != uint64(len(files)) {
		return nil, fmt.Errorf("%w: ZIP central entry count", ErrInvalid)
	}
	win := packageZIPWindowReader{input: input, raw: rawData, end: layout.end}
	defer win.close()
	position := layout.central
	slots := make([]packageZIPLocalSlot, 0, len(files))
	for _, file := range files {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		fixed, err := win.slice(position, 46)
		if err != nil {
			return nil, err
		}
		if binary.LittleEndian.Uint32(fixed) != packageZIPCentralSignature {
			return nil, fmt.Errorf("%w: ZIP central record signature", ErrInvalid)
		}
		nameBytes := int(binary.LittleEndian.Uint16(fixed[28:]))
		extraBytes := int(binary.LittleEndian.Uint16(fixed[30:]))
		commentBytes := int(binary.LittleEndian.Uint16(fixed[32:]))
		if err := validateZIPMetadata(nameBytes, extraBytes, commentBytes); err != nil {
			return nil, &PartError{Part: "/" + strings.TrimPrefix(file.Name, "/"), Err: err}
		}
		cdUncomp := binary.LittleEndian.Uint32(fixed[24:])
		cdComp := binary.LittleEndian.Uint32(fixed[20:])
		cdOffset := binary.LittleEndian.Uint32(fixed[42:])
		disk := uint64(binary.LittleEndian.Uint16(fixed[34:]))
		varLen := nameBytes + extraBytes + commentBytes
		variable, err := win.slice(position+46, varLen)
		if err != nil {
			return nil, err
		}
		if string(variable[:nameBytes]) != file.Name {
			return nil, fmt.Errorf("%w: ZIP central name index", ErrInvalid)
		}
		offset := uint64(cdOffset)
		_, _, offset, disk, _, err = packageZIP64Values(variable[nameBytes:nameBytes+extraBytes], uint64(cdUncomp), uint64(cdComp), offset, disk)
		if err != nil {
			return nil, err
		}
		if disk != 0 {
			return nil, fmt.Errorf("%w: multiple ZIP disks", ErrUnsupported)
		}
		if offset > uint64(layout.central-layout.base) {
			return nil, fmt.Errorf("%w: ZIP local header offset", ErrInvalid)
		}
		cdOffset64 := cdOffset == 0xffffffff
		cdSizeZIP64 := cdUncomp == 0xffffffff || cdComp == 0xffffffff
		if file.Method == zip.Store && file.CompressedSize64 != file.UncompressedSize64 {
			return nil, &PartError{Part: "/" + strings.TrimPrefix(file.Name, "/"), Err: fmt.Errorf("%w: stored ZIP item sizes", ErrInvalid)}
		}
		if (cdOffset64 || cdSizeZIP64 || file.CompressedSize64 >= 0xffffffff || file.UncompressedSize64 >= 0xffffffff) && file.ReaderVersion < 45 {
			return nil, &PartError{Part: "/" + strings.TrimPrefix(file.Name, "/"), Err: fmt.Errorf("%w: ZIP64 extraction version", ErrInvalid)}
		}
		slots = append(slots, packageZIPLocalSlot{
			rec:         packageZIPLocal{file: file, start: layout.base + int64(offset), zip64: cdOffset64, cdSizeZIP64: cdSizeZIP64},
			cdOffset64:  cdOffset64,
			cdSizeZIP64: cdSizeZIP64,
		})
		position += 46 + int64(varLen)
	}
	if position != layout.end {
		signature, err := win.slice(position, 6)
		if err != nil {
			return nil, err
		}
		if binary.LittleEndian.Uint32(signature) != packageZIPDigitalSignature || position+6+int64(binary.LittleEndian.Uint16(signature[4:])) != layout.end {
			return nil, fmt.Errorf("%w: ZIP central trailing record", ErrInvalid)
		}
	}
	slices.SortFunc(slots, func(a, b packageZIPLocalSlot) int {
		if a.rec.start < b.rec.start {
			return -1
		}
		if a.rec.start > b.rec.start {
			return 1
		}
		return 0
	})
	for i := range slots {
		boundary := layout.central
		if i+1 < len(slots) {
			boundary = slots[i+1].rec.start
		}
		slots[i].boundary = boundary
		file := slots[i].rec.file
		start := slots[i].rec.start
		if start >= boundary {
			return nil, &PartError{Part: "/" + strings.TrimPrefix(file.Name, "/"), Err: fmt.Errorf("%w: overlapping ZIP items", ErrInvalid)}
		}
		avail := uint64(boundary - start)
		minHead := uint64(30 + len(file.Name))
		if minHead > avail || file.CompressedSize64 > avail-minHead {
			return nil, &PartError{Part: "/" + strings.TrimPrefix(file.Name, "/"), Err: fmt.Errorf("%w: overlapping ZIP items", ErrInvalid)}
		}
		if file.Flags&8 != 0 {
			minDesc := uint64(12)
			if slots[i].cdSizeZIP64 || file.CompressedSize64 >= 0xffffffff || file.UncompressedSize64 >= 0xffffffff {
				minDesc = 20
			}
			if minDesc > avail-minHead-file.CompressedSize64 {
				return nil, &PartError{Part: "/" + strings.TrimPrefix(file.Name, "/"), Err: fmt.Errorf("%w: truncated ZIP data descriptor", ErrInvalid)}
			}
		}
	}
	state := &packageZIPLocalState{input: input, rawData: rawData, layout: layout, slots: slots}
	if len(slots) == 0 {
		state.allDone.Store(true)
	}
	return state, nil
}

// validateSingleZIPLocalSlot 按需读取并校验单个ZIP条目的本地头、边界防重叠与数据描述符，绝不跨条目预读
// 入参: input 包输入, rawData 可选只读完整ZIP切片, central 中央目录物理起点, slot 待校验槽位
// 返回: packageZIPLocal 完整校验后的物理范围, error 头一致、ZIP64、重叠、描述符或输入错误
func validateSingleZIPLocalSlot(input io.ReaderAt, rawData []byte, central int64, slot *packageZIPLocalSlot) (packageZIPLocal, error) {
	file := slot.rec.file
	offset := slot.rec.start
	boundary := slot.boundary
	partErr := func(err error) error {
		return &PartError{Part: "/" + strings.TrimPrefix(file.Name, "/"), Err: err}
	}
	if offset < 0 || offset > central || central-offset < 30 {
		return packageZIPLocal{}, partErr(fmt.Errorf("%w: ZIP structural range", ErrInvalid))
	}
	var headRaw []byte
	if rawData != nil && central <= int64(len(rawData)) {
		if int64(len(rawData))-offset < 30 {
			return packageZIPLocal{}, partErr(fmt.Errorf("%w: ZIP structural range", ErrInvalid))
		}
		head := rawData[offset:central]
		if binary.LittleEndian.Uint32(head[:4]) != packageZIPLocalSignature {
			return packageZIPLocal{}, partErr(fmt.Errorf("%w: ZIP local record signature", ErrInvalid))
		}
		nameBytes := int(binary.LittleEndian.Uint16(head[26:]))
		extraBytes := int(binary.LittleEndian.Uint16(head[28:]))
		if err := validateZIPMetadata(nameBytes, extraBytes, 0); err != nil {
			return packageZIPLocal{}, partErr(err)
		}
		total := 30 + nameBytes + extraBytes
		if int64(total) > central-offset {
			return packageZIPLocal{}, partErr(fmt.Errorf("%w: ZIP structural range", ErrInvalid))
		}
		headRaw = head[:total]
	} else {
		var stackBuf [256]byte
		peekLen := int(min(central-offset, int64(len(stackBuf))))
		if err := readPackageZIPAt(input, central, offset, stackBuf[:peekLen]); err != nil {
			return packageZIPLocal{}, partErr(err)
		}
		if binary.LittleEndian.Uint32(stackBuf[:4]) != packageZIPLocalSignature {
			return packageZIPLocal{}, partErr(fmt.Errorf("%w: ZIP local record signature", ErrInvalid))
		}
		nameBytes := int(binary.LittleEndian.Uint16(stackBuf[26:]))
		extraBytes := int(binary.LittleEndian.Uint16(stackBuf[28:]))
		if err := validateZIPMetadata(nameBytes, extraBytes, 0); err != nil {
			return packageZIPLocal{}, partErr(err)
		}
		total := 30 + nameBytes + extraBytes
		if int64(total) > central-offset {
			return packageZIPLocal{}, partErr(fmt.Errorf("%w: ZIP structural range", ErrInvalid))
		}
		if total <= peekLen {
			headRaw = stackBuf[:total]
		} else {
			headRaw = make([]byte, total)
			copy(headRaw, stackBuf[:peekLen])
			if err := readPackageZIPAt(input, central, offset+int64(peekLen), headRaw[peekLen:]); err != nil {
				return packageZIPLocal{}, partErr(err)
			}
		}
	}
	validated, err := validatePackageZIPLocalBytes(headRaw, central, offset, file, slot.cdOffset64, slot.cdSizeZIP64)
	if err != nil {
		return packageZIPLocal{}, partErr(err)
	}
	if validated.end > boundary || validated.start >= boundary {
		return packageZIPLocal{}, partErr(fmt.Errorf("%w: overlapping ZIP items", ErrInvalid))
	}
	validated.finish = validated.end
	if file.Flags&8 != 0 {
		available := min(int64(28), boundary-validated.end)
		if available <= 0 {
			return packageZIPLocal{}, partErr(fmt.Errorf("%w: truncated ZIP data descriptor", ErrInvalid))
		}
		var descSlice []byte
		if rawData != nil && validated.end+available <= int64(len(rawData)) {
			descSlice = rawData[validated.end : validated.end+available]
		} else {
			var descBuf [28]byte
			if err := readPackageZIPAt(input, boundary, validated.end, descBuf[:int(available)]); err != nil {
				return packageZIPLocal{}, partErr(err)
			}
			descSlice = descBuf[:int(available)]
		}
		length, err := parsePackageZIPDescriptor(descSlice, boundary, validated)
		if err != nil {
			return packageZIPLocal{}, partErr(err)
		}
		validated.finish += int64(length)
	}
	return validated, nil
}

// validatePackageZIPLocalFromWindow 通过合并顺序窗口读取并校验单个ZIP本地头，超长本地头自动重读补全
// 入参: win 顺序窗口读取器, boundary 中央目录起点, offset 本地头偏移, file 中央索引, extendedOffset 中央偏移是否使用ZIP64, cdSizeZIP64 中央尺寸是否使用ZIP64, spanEnd 合并预读建议终点
// 返回: packageZIPLocal 物理范围, error 共同字段、ZIP64、边界或输入错误
func validatePackageZIPLocalFromWindow(win *packageZIPWindowReader, boundary, offset int64, file *zip.File, extendedOffset, cdSizeZIP64 bool, spanEnd int64) (packageZIPLocal, error) {
	if offset < 0 || offset > boundary || boundary-offset < 30 {
		return packageZIPLocal{}, fmt.Errorf("%w: ZIP structural range", ErrInvalid)
	}
	raw, err := win.peekCoalesced(offset, 30, spanEnd)
	if err != nil {
		return packageZIPLocal{}, err
	}
	if binary.LittleEndian.Uint32(raw[:4]) != packageZIPLocalSignature {
		return packageZIPLocal{}, fmt.Errorf("%w: ZIP local record signature", ErrInvalid)
	}
	nameBytes := int(binary.LittleEndian.Uint16(raw[26:]))
	extraBytes := int(binary.LittleEndian.Uint16(raw[28:]))
	if err := validateZIPMetadata(nameBytes, extraBytes, 0); err != nil {
		return packageZIPLocal{}, err
	}
	total := 30 + nameBytes + extraBytes
	if int64(total) > boundary-offset {
		return packageZIPLocal{}, fmt.Errorf("%w: ZIP structural range", ErrInvalid)
	}
	if len(raw) < total {
		raw, err = win.peekCoalesced(offset, total, max(spanEnd, offset+int64(total)))
		if err != nil {
			return packageZIPLocal{}, err
		}
	}
	return validatePackageZIPLocalBytes(raw[:total], boundary, offset, file, extendedOffset, cdSizeZIP64)
}

// validatePackageZIPLocalBytes 对已完整读入的ZIP本地头字节执行签名、ZIP64、字段一致性与跨边界校验
// 入参: raw 完整本地头字节（长度为30+nameBytes+extraBytes）, boundary 中央目录起点, offset 本地头偏移, file 中央索引, extendedOffset 中央偏移是否使用ZIP64, cdSizeZIP64 中央尺寸是否使用ZIP64
// 返回: packageZIPLocal 物理范围, error 共同字段、ZIP64或越界错误
func validatePackageZIPLocalBytes(raw []byte, boundary, offset int64, file *zip.File, extendedOffset, cdSizeZIP64 bool) (packageZIPLocal, error) {
	version := binary.LittleEndian.Uint16(raw[4:])
	flags := binary.LittleEndian.Uint16(raw[6:])
	method := binary.LittleEndian.Uint16(raw[8:])
	nameBytes := int(binary.LittleEndian.Uint16(raw[26:]))
	variable := raw[30:]
	uncompressed, compressed, zip64, err := packageZIPLocal64Values(variable[nameBytes:], uint64(binary.LittleEndian.Uint32(raw[22:])), uint64(binary.LittleEndian.Uint32(raw[18:])), file.Flags&8 != 0)
	if err != nil {
		return packageZIPLocal{}, err
	}
	localFields := zipHeaderFields{
		name:         string(variable[:nameBytes]),
		version:      version,
		flags:        flags,
		method:       method,
		crc32:        binary.LittleEndian.Uint32(raw[14:]),
		compressed:   compressed,
		uncompressed: uncompressed,
		zip64:        zip64,
	}
	centralFields := zipHeaderFields{
		name:         file.Name,
		version:      file.ReaderVersion,
		flags:        file.Flags,
		method:       file.Method,
		crc32:        file.CRC32,
		compressed:   file.CompressedSize64,
		uncompressed: file.UncompressedSize64,
		zip64:        extendedOffset || cdSizeZIP64,
	}
	if err := validateZIPLocalCentralHeaders(localFields, centralFields, file.Flags&8 == 0); err != nil {
		return packageZIPLocal{}, err
	}
	data := offset + int64(len(raw))
	if file.CompressedSize64 > uint64(boundary-data) {
		return packageZIPLocal{}, fmt.Errorf("%w: ZIP data crosses central directory", ErrInvalid)
	}
	return packageZIPLocal{file: file, start: offset, data: data, end: data + int64(file.CompressedSize64), localVersion: version, zip64: zip64, cdSizeZIP64: cdSizeZIP64}, nil
}

// validZIPExtractVersion 判断ZIP提取版本号是否属于指定压缩方式与ZIP64条件下的合法APPNOTE标准版本集
// 入参: version 提取版本号, method 压缩方式, requireZIP64 是否要求支持ZIP64扩展
// 返回: bool 是否属于合法提取版本集
func validZIPExtractVersion(version, method uint16, requireZIP64 bool) bool {
	if requireZIP64 {
		return version == 45
	}
	switch version {
	case 10:
		return method == zip.Store
	case 20, 45:
		return true
	default:
		return false
	}
}

// validateZIPLocalCentralHeaders 统一校验ZIP本地头与中央目录的安全关键字段一致性，放宽时间戳、Deflate压缩提示位及合法版本集差异
// 入参: local 本地头字段, central 中央目录字段, exactSizes 是否严格核对CRC与尺寸
// 返回: error 名称、方法、标志、版本、CRC或尺寸冲突错误
func validateZIPLocalCentralHeaders(local, central zipHeaderFields, exactSizes bool) error {
	if local.name != central.name {
		return fmt.Errorf("%w: ZIP local/central names", ErrInvalid)
	}
	if local.method != central.method {
		return fmt.Errorf("%w: ZIP local/central common fields", ErrInvalid)
	}
	flagMask := uint16(0xffff)
	if central.method == zip.Deflate {
		flagMask &^= 0x0006
	}
	if local.flags&flagMask != central.flags&flagMask {
		return fmt.Errorf("%w: ZIP local/central common fields", ErrInvalid)
	}
	needCDZIP64 := central.zip64 || central.compressed >= 0xffffffff || central.uncompressed >= 0xffffffff
	if local.zip64 && local.version < 45 || needCDZIP64 && central.version < 45 || local.version >= 45 && central.version < 45 {
		return fmt.Errorf("%w: ZIP64 extraction version", ErrInvalid)
	}
	if local.version != central.version {
		if !validZIPExtractVersion(local.version, central.method, local.zip64) || !validZIPExtractVersion(central.version, central.method, needCDZIP64) {
			return fmt.Errorf("%w: ZIP local/central extraction version", ErrInvalid)
		}
	}
	if exactSizes {
		if local.crc32 != central.crc32 || local.uncompressed != central.uncompressed || local.compressed != central.compressed {
			return fmt.Errorf("%w: ZIP local/central CRC or sizes", ErrInvalid)
		}
	} else if local.crc32 != 0 && local.crc32 != central.crc32 || local.uncompressed != 0 && local.uncompressed != central.uncompressed || local.compressed != 0 && local.compressed != central.compressed {
		return fmt.Errorf("%w: ZIP descriptor local size placeholders", ErrInvalid)
	}
	if central.method == zip.Store && central.compressed != central.uncompressed {
		return fmt.Errorf("%w: stored ZIP item sizes", ErrInvalid)
	}
	return nil
}

// packageZIP64Extra 提取扩展字段中唯一的ZIP64载荷并校验全部扩展块边界
// 入参: extra 原始扩展字段字节
// 返回: []byte ZIP64扩展体, bool 是否存在0x0001扩展块, error 扩展边界或重复错误
func packageZIP64Extra(extra []byte) ([]byte, bool, error) {
	var extended []byte
	present := false
	for len(extra) != 0 {
		if len(extra) < 4 {
			return nil, false, fmt.Errorf("%w: ZIP extra field header", ErrInvalid)
		}
		size := int(binary.LittleEndian.Uint16(extra[2:]))
		if size > len(extra)-4 {
			return nil, false, fmt.Errorf("%w: ZIP extra field length", ErrInvalid)
		}
		if binary.LittleEndian.Uint16(extra) == 1 {
			if present {
				return nil, false, fmt.Errorf("%w: duplicate ZIP64 field", ErrInvalid)
			}
			present, extended = true, extra[4:4+size]
		}
		extra = extra[4+size:]
	}
	return extended, present, nil
}

// packageZIPLocal64Values 按APPNOTE 4.5.3解析本地头ZIP64扩展，要求包含大小时成对提供原始与压缩尺寸
// 入参: extra 本地头扩展字段, uncompressed/compressed 本地头32位尺寸字段, descriptor 是否启用数据描述符
// 返回: uint64 实际未压缩尺寸, uint64 实际压缩尺寸, bool 是否启用ZIP64扩展, error 扩展格式、长度或值冲突错误
func packageZIPLocal64Values(extra []byte, uncompressed, compressed uint64, descriptor bool) (uint64, uint64, bool, error) {
	extended, present, err := packageZIP64Extra(extra)
	if err != nil {
		return 0, 0, false, err
	}
	if uncompressed == 0xffffffff || compressed == 0xffffffff {
		if !present || len(extended) != 16 {
			return 0, 0, false, fmt.Errorf("%w: incomplete ZIP64 local field", ErrInvalid)
		}
		orig64 := binary.LittleEndian.Uint64(extended[:8])
		comp64 := binary.LittleEndian.Uint64(extended[8:16])
		if uncompressed != 0xffffffff && uncompressed != orig64 || compressed != 0xffffffff && compressed != comp64 {
			return 0, 0, false, fmt.Errorf("%w: mismatched ZIP64 local sizes", ErrInvalid)
		}
		return orig64, comp64, true, nil
	}
	if !present || !descriptor {
		return uncompressed, compressed, false, nil
	}
	if len(extended) == 0 {
		return uncompressed, compressed, true, nil
	}
	if len(extended) != 16 {
		return 0, 0, false, fmt.Errorf("%w: invalid ZIP64 local field length", ErrInvalid)
	}
	orig64 := binary.LittleEndian.Uint64(extended[:8])
	comp64 := binary.LittleEndian.Uint64(extended[8:16])
	if orig64 != uncompressed || comp64 != compressed {
		return 0, 0, false, fmt.Errorf("%w: mismatched ZIP64 local sizes", ErrInvalid)
	}
	return orig64, comp64, true, nil
}

// packageZIP64Values 按占位字段顺序读取中央目录ZIP64扩展，校验哨兵字段完整存在
// 入参: extra 扩展字段, uncompressed/compressed/offset/disk 传统字段
// 返回: uint64 实际未压缩尺寸, uint64 实际压缩尺寸, uint64 实际本地头偏移, uint64 实际起始磁盘号, bool 是否存在ZIP64字段, error 扩展或缺失字段错误
func packageZIP64Values(extra []byte, uncompressed, compressed, offset, disk uint64) (uint64, uint64, uint64, uint64, bool, error) {
	extended, present, err := packageZIP64Extra(extra)
	if err != nil {
		return 0, 0, 0, 0, false, err
	}
	values := []*uint64{&uncompressed, &compressed, &offset, &disk}
	for index, value := range values {
		marker, bytes := uint64(0xffffffff), 8
		if index == 3 {
			marker, bytes = 0xffff, 4
		}
		if *value != marker {
			continue
		}
		if !present || len(extended) < bytes {
			return 0, 0, 0, 0, false, fmt.Errorf("%w: incomplete ZIP64 field", ErrInvalid)
		}
		if bytes == 8 {
			*value = binary.LittleEndian.Uint64(extended)
		} else {
			*value = uint64(binary.LittleEndian.Uint32(extended))
		}
		extended = extended[bytes:]
	}
	if present && len(extended) != 0 {
		return 0, 0, 0, 0, false, fmt.Errorf("%w: trailing bytes in ZIP64 field", ErrInvalid)
	}
	return uncompressed, compressed, offset, disk, present, nil
}

// parsePackageZIPDescriptor 对已读入的数据描述符切片执行签名、宽度、CRC、尺寸与歧义后续签名核验
// 入参: data 描述符候选字节（最多28字节）, boundary 下一记录边界, record 当前物理条目
// 返回: int 合法描述符字节数, error 截断、CRC或尺寸不匹配错误
func parsePackageZIPDescriptor(data []byte, boundary int64, record packageZIPLocal) (int, error) {
	widths := [2]int{4, 0}
	widthCount := 1
	if record.zip64 || record.cdSizeZIP64 || record.file.CompressedSize64 >= 0xffffffff || record.file.UncompressedSize64 >= 0xffffffff {
		widths[0] = 8
	} else if record.localVersion >= 45 || record.file.ReaderVersion >= 45 {
		widths[0], widths[1] = 8, 4
		widthCount = 2
	}
	available := len(data)
	checked := false
	for wi := range widthCount {
		width := widths[wi]
		length := 4 + 2*width
		for _, start := range [2]int{0, 4} {
			if start != 0 && (available < 4 || binary.LittleEndian.Uint32(data) != packageZIPDescriptorSignature) {
				continue
			}
			if available < start+length {
				continue
			}
			checked = true
			if binary.LittleEndian.Uint32(data[start:]) != record.file.CRC32 {
				continue
			}
			compressed, uncompressed := uint64(0), uint64(0)
			if width == 4 {
				compressed = uint64(binary.LittleEndian.Uint32(data[start+4:]))
				uncompressed = uint64(binary.LittleEndian.Uint32(data[start+8:]))
			} else {
				compressed = binary.LittleEndian.Uint64(data[start+4:])
				uncompressed = binary.LittleEndian.Uint64(data[start+12:])
			}
			if compressed != record.file.CompressedSize64 || uncompressed != record.file.UncompressedSize64 {
				continue
			}
			if widthCount > 1 && width == 8 {
				endPos := record.end + int64(start+length)
				if endPos < boundary {
					if available < start+length+4 {
						continue
					}
					sig := binary.LittleEndian.Uint32(data[start+length : start+length+4])
					if sig != packageZIPLocalSignature && sig != packageZIPCentralSignature && sig != packageZIPEndSignature && sig != packageZIP64EndSignature && sig != packageZIPDigitalSignature {
						continue
					}
				}
			}
			return start + length, nil
		}
	}
	if !checked {
		return 0, fmt.Errorf("%w: truncated ZIP data descriptor", ErrInvalid)
	}
	return 0, fmt.Errorf("%w: ZIP descriptor CRC or sizes", ErrInvalid)
}

// locatePackageZIP64End 结合无前缀与前缀基址规则定位紧接定位器之前的ZIP64结束记录
// 入参: ctx 取消Context, input 包输入, locatorPos 定位器物理起点, relOffset 定位器声明的相对偏移, limits 预算上限
// 返回: int64 ZIP64结束记录物理起点, bool 是否找到合法结构, error 底层输入或取消错误
func locatePackageZIP64End(ctx context.Context, input io.ReaderAt, locatorPos int64, relOffset uint64, limits Limits) (int64, bool, error) {
	if locatorPos < 56 || relOffset > uint64(locatorPos-56) {
		return 0, false, nil
	}
	check := func(pos int64) (bool, error) {
		if err := checkContext(ctx); err != nil {
			return false, err
		}
		var head [12]byte
		if err := readPackageZIPAt(input, locatorPos, pos, head[:]); err != nil {
			return false, err
		}
		return binary.LittleEndian.Uint32(head[:4]) == packageZIP64EndSignature && binary.LittleEndian.Uint64(head[4:12]) == uint64(locatorPos-pos-12), nil
	}
	if ok, err := check(int64(relOffset)); err != nil || ok {
		return int64(relOffset), ok, err
	}
	if ok, err := check(locatorPos - 56); err != nil || ok {
		return locatorPos - 56, ok, err
	}
	floor := int64(relOffset)
	if limits.MaxPackageBytes < locatorPos-floor-12 {
		floor = locatorPos - limits.MaxPackageBytes - 12
	}
	const chunkSize = 64 << 10
	buf := make([]byte, chunkSize+11)
	for high := locatorPos - 56; high >= floor; {
		if err := checkContext(ctx); err != nil {
			return 0, false, err
		}
		low := max(floor, high-chunkSize+1)
		readLen := int(high - low + 12)
		if err := readPackageZIPAt(input, locatorPos, low, buf[:readLen]); err != nil {
			return 0, false, err
		}
		for i := int(high - low); i >= 0; i-- {
			pos := low + int64(i)
			if binary.LittleEndian.Uint32(buf[i:i+4]) == packageZIP64EndSignature && binary.LittleEndian.Uint64(buf[i+4:i+12]) == uint64(locatorPos-pos-12) {
				return pos, true, nil
			}
		}
		high = low - 1
	}
	return 0, false, nil
}

// readPackageZIPEnd 解析传统及ZIP64结束记录，支持ZIP64哨兵与归档前缀基址，在分配索引前检查数量和元数据预算
// 入参: ctx 取消Context, input 包输入, size 输入总长, limits 读取上限
// 返回: packageZIPLayout 结构边界, error 结束记录、跨卷、ZIP64、取消或资源错误
func readPackageZIPEnd(ctx context.Context, input io.ReaderAt, size int64, limits Limits) (packageZIPLayout, error) {
	return readPackageZIPEndWithRaw(ctx, input, nil, size, limits)
}

// readPackageZIPEndWithRaw 优先使用只读切片或128KB池化窗口缓冲解析传统及ZIP64结束记录，消除每次打开的64KB临时分配
// 入参: ctx 取消Context, input 包输入, rawData 可选只读完整ZIP切片, size 输入总长, limits 读取上限
// 返回: packageZIPLayout 结构边界, error 结束记录、跨卷、ZIP64、取消或资源错误
func readPackageZIPEndWithRaw(ctx context.Context, input io.ReaderAt, rawData []byte, size int64, limits Limits) (packageZIPLayout, error) {
	if size < 22 {
		return packageZIPLayout{}, fmt.Errorf("%w: missing ZIP end record", ErrInvalid)
	}
	length := min(size, 65535+22)
	var ending []byte
	if rawData != nil && int64(len(rawData)) >= size {
		ending = rawData[size-length : size]
	} else {
		winBuf, winHolder := acquirePackageZIPWindow()
		defer releasePackageZIPWindow(winHolder)
		ending = winBuf[:int(length)]
		if err := readPackageZIPAt(input, size, size-length, ending); err != nil {
			return packageZIPLayout{}, err
		}
	}
	position := -1
	for index := len(ending) - 22; index >= 0; index-- {
		if binary.LittleEndian.Uint32(ending[index:]) == packageZIPEndSignature && index+22+int(binary.LittleEndian.Uint16(ending[index+20:])) == len(ending) {
			position = index
			break
		}
	}
	if position < 0 {
		return packageZIPLayout{}, fmt.Errorf("%w: ZIP end record length", ErrInvalid)
	}
	end := ending[position:]
	diskNumber := binary.LittleEndian.Uint16(end[4:])
	cdStartDisk := binary.LittleEndian.Uint16(end[6:])
	diskEntries := binary.LittleEndian.Uint16(end[8:])
	totalEntries := binary.LittleEndian.Uint16(end[10:])
	commentLen := int(binary.LittleEndian.Uint16(end[20:]))
	var comment string
	if commentLen > 0 {
		comment = string(end[22 : 22+commentLen])
	}
	layout := packageZIPLayout{footer: size - length + int64(position), count: uint64(totalEntries), comment: comment}
	directorySize := uint64(binary.LittleEndian.Uint32(end[12:]))
	directoryOffset := uint64(binary.LittleEndian.Uint32(end[16:]))
	boundary := layout.footer
	saturated := diskNumber == 0xffff || cdStartDisk == 0xffff || diskEntries == 0xffff || totalEntries == 0xffff || directorySize == 0xffffffff || directoryOffset == 0xffffffff
	var locator [20]byte
	present := layout.footer >= 20
	if present {
		if position >= 20 {
			copy(locator[:], ending[position-20:position])
		} else if err := readPackageZIPAt(input, size, layout.footer-20, locator[:]); err != nil {
			return packageZIPLayout{}, err
		}
		present = binary.LittleEndian.Uint32(locator[:]) == packageZIP64LocatorSignature
	}
	hasZIP64Base := false
	if present {
		relEndOffset := binary.LittleEndian.Uint64(locator[8:])
		physEndOffset, found, err := locatePackageZIP64End(ctx, input, layout.footer-20, relEndOffset, limits)
		if err != nil {
			return packageZIPLayout{}, err
		}
		if !found && !saturated {
			present = false
		} else {
			if binary.LittleEndian.Uint32(locator[4:]) != 0 || binary.LittleEndian.Uint32(locator[16:]) != 1 {
				return packageZIPLayout{}, fmt.Errorf("%w: multiple ZIP64 disks", ErrUnsupported)
			}
			if !found {
				return packageZIPLayout{}, fmt.Errorf("%w: ZIP64 end offset", ErrInvalid)
			}
			if diskNumber != 0 && diskNumber != 0xffff || cdStartDisk != 0 && cdStartDisk != 0xffff {
				return packageZIPLayout{}, fmt.Errorf("%w: multiple ZIP disks", ErrUnsupported)
			}
			count, bytes, start, err := readPackageZIP64End(input, layout.footer-20, physEndOffset, limits)
			if err != nil {
				return packageZIPLayout{}, err
			}
			if diskEntries != 0xffff && uint64(diskEntries) != count || totalEntries != 0xffff && uint64(totalEntries) != count || directorySize != 0xffffffff && directorySize != bytes || directoryOffset != 0xffffffff && directoryOffset != start {
				return packageZIPLayout{}, fmt.Errorf("%w: ZIP32/ZIP64 end fields", ErrInvalid)
			}
			layout.count, directorySize, directoryOffset, boundary = count, bytes, start, physEndOffset
			layout.base, hasZIP64Base = physEndOffset-int64(relEndOffset), true
		}
	}
	if !present {
		if diskNumber != 0 || cdStartDisk != 0 || diskEntries != totalEntries {
			return packageZIPLayout{}, fmt.Errorf("%w: multiple ZIP disks", ErrUnsupported)
		}
		if diskEntries == 0xffff || totalEntries == 0xffff || directorySize == 0xffffffff || directoryOffset == 0xffffffff {
			return packageZIPLayout{}, fmt.Errorf("%w: missing ZIP64 end locator", ErrInvalid)
		}
	}
	if layout.count > uint64(limits.MaxPartCount) || directorySize > uint64(limits.MaxPackageBytes) {
		return packageZIPLayout{}, fmt.Errorf("%w: ZIP central metadata budget", ErrLimit)
	}
	if hasZIP64Base {
		if layout.base < 0 || directorySize > uint64(boundary-layout.base) || directoryOffset > uint64(boundary-layout.base)-directorySize {
			return packageZIPLayout{}, fmt.Errorf("%w: ZIP central directory bounds", ErrInvalid)
		}
	} else {
		if directorySize > uint64(boundary) || directoryOffset > uint64(boundary)-directorySize {
			return packageZIPLayout{}, fmt.Errorf("%w: ZIP central directory bounds", ErrInvalid)
		}
		dirSize, dirOff := int64(directorySize), int64(directoryOffset)
		validCentralChain := func(start int64) (bool, error) {
			if dirSize == 0 {
				return layout.count == 0 && start >= 0 && start <= boundary, nil
			}
			if start < 0 || dirSize > boundary-start {
				return false, nil
			}
			pos, limit := start, start+dirSize
			for entryIndex := range layout.count {
				if entryIndex&255 == 0 {
					if err := checkContext(ctx); err != nil {
						return false, err
					}
				}
				if limit-pos < 46 {
					return false, nil
				}
				var fixed [46]byte
				if err := readPackageZIPAt(input, limit, pos, fixed[:]); err != nil {
					return false, err
				}
				if binary.LittleEndian.Uint32(fixed[:]) != packageZIPCentralSignature {
					return false, nil
				}
				nameBytes := int(binary.LittleEndian.Uint16(fixed[28:]))
				extraBytes := int(binary.LittleEndian.Uint16(fixed[30:]))
				commentBytes := int(binary.LittleEndian.Uint16(fixed[32:]))
				if validateZIPMetadata(nameBytes, extraBytes, commentBytes) != nil {
					return false, nil
				}
				entryLen := 46 + int64(nameBytes) + int64(extraBytes) + int64(commentBytes)
				if entryLen > limit-pos {
					return false, nil
				}
				pos += entryLen
			}
			if pos == limit {
				return true, nil
			}
			if limit-pos < 6 {
				return false, nil
			}
			var digital [6]byte
			if err := readPackageZIPAt(input, limit, pos, digital[:]); err != nil {
				return false, err
			}
			return binary.LittleEndian.Uint32(digital[:]) == packageZIPDigitalSignature && pos+6+int64(binary.LittleEndian.Uint16(digital[4:])) == limit, nil
		}
		hasDigitalSig := func(pos int64) (bool, error) {
			if pos < 0 || boundary-pos < 6 {
				return false, nil
			}
			var digital [6]byte
			if err := readPackageZIPAt(input, boundary, pos, digital[:]); err != nil {
				return false, err
			}
			return binary.LittleEndian.Uint32(digital[:]) == packageZIPDigitalSignature && pos+6+int64(binary.LittleEndian.Uint16(digital[4:])) == boundary, nil
		}
		resolved := false
		if dirOff+dirSize == boundary {
			layout.base, resolved = 0, true
		} else {
			okCentral, err := validCentralChain(dirOff)
			if err != nil {
				return packageZIPLayout{}, err
			}
			if okCentral {
				okSig, err := hasDigitalSig(dirOff + dirSize)
				if err != nil {
					return packageZIPLayout{}, err
				}
				if okSig {
					layout.base, resolved = 0, true
				}
			}
		}
		if !resolved && dirSize > 0 {
			candBase := boundary - dirSize - dirOff
			okCentral, err := validCentralChain(candBase + dirOff)
			if err != nil {
				return packageZIPLayout{}, err
			}
			if okCentral {
				layout.base, resolved = candBase, true
			}
		}
		if !resolved && dirSize > 0 {
			minSigPos := max(dirOff+dirSize, boundary-(6+packageZIPMetadataLimit))
			maxSigPos := boundary - 6
			if minSigPos <= maxSigPos {
				scan := make([]byte, int(boundary-minSigPos))
				if err := readPackageZIPAt(input, boundary, minSigPos, scan); err != nil {
					return packageZIPLayout{}, err
				}
				for idx := int(maxSigPos - minSigPos); idx >= 0; idx-- {
					sigPos := minSigPos + int64(idx)
					if binary.LittleEndian.Uint32(scan[idx:idx+4]) != packageZIPDigitalSignature || sigPos+6+int64(binary.LittleEndian.Uint16(scan[idx+4:idx+6])) != boundary {
						continue
					}
					candBase := sigPos - dirSize - dirOff
					okCentral, err := validCentralChain(candBase + dirOff)
					if err != nil {
						return packageZIPLayout{}, err
					}
					if okCentral {
						layout.base, resolved = candBase, true
						break
					}
				}
			}
		}
		if !resolved {
			layout.base = 0
		}
	}
	layout.central = layout.base + int64(directoryOffset)
	layout.end = layout.central + int64(directorySize)
	if layout.end != boundary {
		var digital [6]byte
		if err := readPackageZIPAt(input, boundary, layout.end, digital[:]); err != nil {
			return packageZIPLayout{}, err
		}
		if binary.LittleEndian.Uint32(digital[:]) != packageZIPDigitalSignature || layout.end+6+int64(binary.LittleEndian.Uint16(digital[4:])) != boundary {
			return packageZIPLayout{}, fmt.Errorf("%w: ZIP central/end record gap", ErrInvalid)
		}
	}
	return layout, nil
}

// readPackageZIP64End 校验单卷ZIP64第一版记录和可传递的扩展区，不处理第二版中央目录加密
// 入参: input 包输入, boundary 定位器起点, offset ZIP64结束记录起点, limits 元数据上限
// 返回: uint64 条目数, uint64 中央目录长度, uint64 中央目录偏移, error 结构、版本、跨卷或资源错误
func readPackageZIP64End(input io.ReaderAt, boundary, offset int64, limits Limits) (uint64, uint64, uint64, error) {
	var record [56]byte
	if err := readPackageZIPAt(input, boundary, offset, record[:]); err != nil {
		return 0, 0, 0, err
	}
	if binary.LittleEndian.Uint32(record[:]) != packageZIP64EndSignature {
		return 0, 0, 0, fmt.Errorf("%w: ZIP64 end signature", ErrInvalid)
	}
	size := binary.LittleEndian.Uint64(record[4:])
	if size < 44 || size != uint64(boundary-offset-12) {
		return 0, 0, 0, fmt.Errorf("%w: ZIP64 end size", ErrInvalid)
	}
	if size > uint64(limits.MaxPackageBytes) {
		return 0, 0, 0, fmt.Errorf("%w: ZIP64 metadata budget", ErrLimit)
	}
	if binary.LittleEndian.Uint16(record[14:]) >= 62 {
		return 0, 0, 0, fmt.Errorf("%w: ZIP64 second-version end record", ErrUnsupported)
	}
	if binary.LittleEndian.Uint32(record[16:]) != 0 || binary.LittleEndian.Uint32(record[20:]) != 0 || binary.LittleEndian.Uint64(record[24:]) != binary.LittleEndian.Uint64(record[32:]) {
		return 0, 0, 0, fmt.Errorf("%w: multiple ZIP64 disks", ErrUnsupported)
	}
	return binary.LittleEndian.Uint64(record[32:]), binary.LittleEndian.Uint64(record[40:]), binary.LittleEndian.Uint64(record[48:]), nil
}

// buildOPCPathByteTable 构造RFC 3986与OPC合法路径ASCII字节分类查找表
// 返回: [256]uint8 字节分类位掩码表
func buildOPCPathByteTable() [256]uint8 {
	var table [256]uint8
	for c := 'a'; c <= 'z'; c++ {
		table[c] = opcCharUnreserved
	}
	for c := 'A'; c <= 'Z'; c++ {
		table[c] = opcCharUnreserved
	}
	for c := '0'; c <= '9'; c++ {
		table[c] = opcCharUnreserved
	}
	table['-'], table['.'], table['_'], table['~'] = opcCharUnreserved, opcCharUnreserved, opcCharUnreserved, opcCharUnreserved
	for i := range len(uriSubDelimiters) {
		table[uriSubDelimiters[i]] = opcCharSubDelim
	}
	table[':'] = opcCharColon
	table['@'] = opcCharAt
	table['/'] = opcCharSlash
	return table
}

// opcSplitSegments 使用栈上初始切片按斜杠拆分路径，避免常规深度触发strings.Split堆分配
// 入参: path 不含前导斜杠的路径文本, scratch 栈上初始缓冲
// 返回: []string 路径段切片
func opcSplitSegments(path string, scratch []string) []string {
	segments := scratch[:0]
	start := 0
	for i := range len(path) {
		if path[i] == '/' {
			segments = append(segments, path[start:i])
			start = i + 1
		}
	}
	return append(segments, path[start:])
}

// opcFastTargetKind 检查目标引用是否为无百分号转义、无查询片段、无首段冒号的纯ASCII内部路径
// 入参: target 原始目标引用
// 返回: bool 是否为可直接返回的规范包根绝对路径, bool 是否为可免url.Parse折叠的纯ASCII内部路径
func opcFastTargetKind(target string) (bool, bool) {
	n := len(target)
	if n == 0 || n >= 2 && target[0] == '/' && target[1] == '/' {
		return false, false
	}
	if target[0] == '/' {
		if n == 1 {
			return false, false
		}
		segStart := 1
		hasDotOrEmpty := false
		for i := 1; i < n; i++ {
			c := target[i]
			if opcPathByteTable[c] == 0 {
				return false, false
			}
			if c == '/' {
				if segStart == i || target[i-1] == '.' {
					hasDotOrEmpty = true
				}
				segStart = i + 1
			}
		}
		if segStart == n || target[n-1] == '.' {
			hasDotOrEmpty = true
		}
		return !hasDotOrEmpty, true
	}
	firstSegment := true
	for i := range n {
		c := target[i]
		mask := opcPathByteTable[c]
		if mask == 0 {
			return false, false
		}
		if c == '/' {
			firstSegment = false
		} else if c == ':' && firstSegment {
			return false, false
		}
	}
	return false, true
}

// opcFoldPartPath 按源部件与已校验规范路径执行零strings.Split的段折叠与最终OPC部件校验
// 入参: source 已校验源部件URI, escaped 已完成字符与转义规范化的目标路径, target 原始目标引用用于报错
// 返回: string 规范化包根URI, error 越界、目录或空段错误
func opcFoldPartPath(source, escaped, target string) (string, error) {
	var segBuf [32]string
	segments := segBuf[:0]
	if !strings.HasPrefix(escaped, "/") && source != "/" {
		segments = opcSplitSegments(source[1:], segments)
		segments = segments[:len(segments)-1]
	}
	trimmed := strings.TrimPrefix(escaped, "/")
	start := 0
	for i := 0; i <= len(trimmed); i++ {
		if i < len(trimmed) && trimmed[i] != '/' {
			continue
		}
		segment := trimmed[start:i]
		start = i + 1
		switch segment {
		case ".":
		case "..":
			if len(segments) == 0 {
				return "", fmt.Errorf("%w: part reference escapes package root: %q", ErrInvalid, target)
			}
			segments = segments[:len(segments)-1]
		case "":
			return "", fmt.Errorf("%w: empty path segment in %q", ErrInvalid, target)
		default:
			segments = append(segments, segment)
		}
	}
	if strings.HasSuffix(escaped, "/.") || strings.HasSuffix(escaped, "/..") || escaped == "." || escaped == ".." {
		return "", fmt.Errorf("%w: part reference identifies a directory: %q", ErrInvalid, target)
	}
	if len(segments) == 0 {
		return "", fmt.Errorf("%w: invalid part name %q", ErrInvalid, "/")
	}
	totalLen := 0
	for _, segment := range segments {
		if segment == "" || segment[len(segment)-1] == '.' {
			return "", fmt.Errorf("%w: invalid part name segment in %q", ErrInvalid, target)
		}
		totalLen += 1 + len(segment)
	}
	var b strings.Builder
	b.Grow(totalLen)
	for _, segment := range segments {
		b.WriteByte('/')
		b.WriteString(segment)
	}
	return b.String(), nil
}

// resolvePart 按源部件URI解析包内引用并规范化转义，拒绝外部URI、查询、片段及越界路径
// 入参: source 源部件的包根URI，包本身使用/, target 相对或包根URI
// 返回: string 规范化的包根URI, error 错误信息
func resolvePart(source, target string) (string, error) {
	if source != "/" {
		var err error
		source, err = opcPartName(source)
		if err != nil {
			return "", fmt.Errorf("invalid source: %w", err)
		}
	}
	if directAbs, fastASCII := opcFastTargetKind(target); directAbs {
		return target, nil
	} else if fastASCII {
		return opcFoldPartPath(source, target, target)
	}
	u, err := opcURI(target)
	if err != nil {
		return "", err
	}
	if target == "" || u.Scheme != "" || u.Host != "" || u.User != nil || u.Opaque != "" || strings.HasPrefix(target, "//") {
		return "", fmt.Errorf("%w: target is not an internal part reference: %q", ErrInvalid, target)
	}
	if strings.ContainsAny(target, "?#") {
		return "", fmt.Errorf("%w: query or fragment in part reference: %q", ErrUnsupported, target)
	}
	escaped, err := opcNormalizePath(target, true)
	if err != nil {
		return "", err
	}
	return opcFoldPartPath(source, escaped, target)
}

// relativePart 将规范部件地址转换为相对于源部件的路径，保留转义及目标文件名
// 入参: source 源部件地址，包根使用/, target 目标部件地址
// 返回: string 不含方案、包根前缀或片段的相对引用, error 部件地址错误
func relativePart(source, target string) (string, error) {
	var err error
	if source != "/" {
		source, err = opcPartName(source)
		if err != nil {
			return "", err
		}
	}
	target, err = opcPartName(target)
	if err != nil {
		return "", err
	}
	var baseBuf, partBuf [32]string
	var base []string
	if source != "/" {
		base = opcSplitSegments(source[1:], baseBuf[:0])
		base = base[:len(base)-1]
	}
	parts := opcSplitSegments(target[1:], partBuf[:0])
	common := 0
	for common < len(base) && common < len(parts)-1 && base[common] == parts[common] {
		common++
	}
	ups := len(base) - common
	tail := parts[common:]
	needPrefix := ups == 0 && len(tail) > 0 && strings.IndexByte(tail[0], ':') >= 0
	totalLen := ups * 3
	if needPrefix {
		totalLen += 2
	}
	for i, part := range tail {
		if i > 0 {
			totalLen++
		}
		totalLen += len(part)
	}
	var b strings.Builder
	b.Grow(totalLen)
	if needPrefix {
		b.WriteString("./")
	}
	for range ups {
		b.WriteString("../")
	}
	for i, part := range tail {
		if i > 0 {
			b.WriteByte('/')
		}
		b.WriteString(part)
	}
	return b.String(), nil
}

// opcPartName 校验严格的OPC部件URI，不执行可能掩盖非法名称的路径清理
// 入参: name 包根URI，非ASCII字符须使用UTF-8百分号编码
// 返回: string 转义十六进制大写的URI, error 错误信息
func opcPartName(name string) (string, error) {
	n := len(name)
	if n < 2 || name[0] != '/' || name[1] == '/' {
		return "", fmt.Errorf("%w: invalid part name %q", ErrInvalid, name)
	}
	segStart := 1
	for i := 1; i < n; i++ {
		c := name[i]
		if c == '%' {
			return opcPartNameSlow(name)
		}
		if opcPathByteTable[c] == 0 {
			if c == '?' || c == '#' {
				return "", fmt.Errorf("%w: invalid part name %q", ErrInvalid, name)
			}
			return "", fmt.Errorf("%w: invalid URI path character in %q", ErrInvalid, name)
		}
		if c == '/' {
			if segStart == i || name[i-1] == '.' {
				return "", fmt.Errorf("%w: invalid part name segment in %q", ErrInvalid, name)
			}
			segStart = i + 1
		}
	}
	if segStart == n || name[n-1] == '.' {
		return "", fmt.Errorf("%w: invalid part name segment in %q", ErrInvalid, name)
	}
	return name, nil
}

// opcPartNameSlow 处理含百分号转义的严格OPC部件名规范化与段校验
// 入参: name 含百分号转义的包根URI
// 返回: string 转义十六进制大写的URI, error 错误信息
func opcPartNameSlow(name string) (string, error) {
	if strings.ContainsAny(name, "?#") {
		return "", fmt.Errorf("%w: invalid part name %q", ErrInvalid, name)
	}
	canonical, err := opcNormalizePath(name, false)
	if err != nil {
		return "", err
	}
	segStart := 1
	for i := 1; i < len(canonical); i++ {
		if canonical[i] == '/' {
			if segStart == i || canonical[i-1] == '.' {
				return "", fmt.Errorf("%w: invalid part name segment in %q", ErrInvalid, name)
			}
			segStart = i + 1
		}
	}
	if segStart == len(canonical) || canonical[len(canonical)-1] == '.' {
		return "", fmt.Errorf("%w: invalid part name segment in %q", ErrInvalid, name)
	}
	return canonical, nil
}

// parseInternalURI 零分配解析常规无转义、无查询、无协议头的内部导航URI，复杂情况回退标准net/url.Parse
// 入参: raw 原始非外部URI引用
// 返回: string 保留转义的路径部分, string 片段部分, bool 是否含查询串, error 非法URI语法错误
func parseInternalURI(raw string) (string, string, bool, error) {
	n := len(raw)
	if n == 0 {
		return "", "", false, nil
	}
	if n >= 2 && raw[0] == '/' && raw[1] == '/' {
		return parseInternalURISlow(raw)
	}
	hash := -1
	firstSegment := true
	for i := range n {
		c := raw[i]
		if c == '#' {
			if hash >= 0 {
				return parseInternalURISlow(raw)
			}
			hash = i
			firstSegment = false
			continue
		}
		mask := opcPathByteTable[c]
		if mask == 0 {
			return parseInternalURISlow(raw)
		}
		if c == '/' {
			firstSegment = false
		} else if c == ':' && firstSegment {
			return parseInternalURISlow(raw)
		}
	}
	if hash < 0 {
		return raw, "", false, nil
	}
	return raw[:hash], raw[hash+1:], false, nil
}

// parseInternalURISlow 回退标准net/url.Parse解析含转义、查询或复杂分量的导航URI
// 入参: raw 原始URI引用
// 返回: string 保留转义的路径部分, string 解码后片段部分, bool 是否含查询串, error 非法URI语法错误
func parseInternalURISlow(raw string) (string, string, bool, error) {
	u, err := url.Parse(raw)
	if err != nil {
		return "", "", false, err
	}
	return u.EscapedPath(), u.Fragment, u.RawQuery != "" || u.ForceQuery, nil
}

// opcNormalizePath 共用OPC路径字符校验与百分号编码规范化，decodeUnreserved控制是否解码未保留字符
// 入参: value 原始路径, decodeUnreserved 是否按相对URI等价规则解码未保留ASCII字符
// 返回: string 规范化路径, error 错误信息
func opcNormalizePath(value string, decodeUnreserved bool) (string, error) {
	const hex = "0123456789ABCDEF"
	var b strings.Builder
	b.Grow(len(value))
	var pctBuf [16]byte
	for i := 0; i < len(value); i++ {
		c := value[i]
		if c == '%' {
			pct := pctBuf[:0]
			for i < len(value) && value[i] == '%' {
				if i+2 >= len(value) {
					return "", fmt.Errorf("%w: invalid percent escape in %q", ErrInvalid, value)
				}
				hi, lo := opcHex(value[i+1]), opcHex(value[i+2])
				if hi < 0 || lo < 0 {
					return "", fmt.Errorf("%w: invalid percent escape in %q", ErrInvalid, value)
				}
				decoded := byte(hi*16 + lo)
				if decoded == '/' || decoded == '\\' {
					return "", fmt.Errorf("%w: forbidden percent escape in %q", ErrInvalid, value)
				}
				pct = append(pct, decoded)
				if opcUnreserved(decoded) {
					if !decodeUnreserved {
						return "", fmt.Errorf("%w: forbidden percent escape in %q", ErrInvalid, value)
					}
					b.WriteByte(decoded)
				} else {
					b.WriteByte('%')
					b.WriteByte(hex[hi])
					b.WriteByte(hex[lo])
				}
				i += 3
			}
			if !utf8.Valid(pct) {
				return "", fmt.Errorf("%w: invalid UTF-8 percent escape in %q", ErrInvalid, value)
			}
			i--
		} else if opcPathByteTable[c] != 0 {
			b.WriteByte(c)
		} else {
			return "", fmt.Errorf("%w: invalid URI path character in %q", ErrInvalid, value)
		}
	}
	return b.String(), nil
}

// opcURI 校验URI引用的通用语法并解析分量，禁止隐式修复文件系统路径
// 入参: value URI引用
// 返回: *url.URL 已解析引用, error 错误信息
func opcURI(value string) (*url.URL, error) {
	if !uriReference(value) {
		return nil, fmt.Errorf("%w: invalid URI %q", ErrInvalid, value)
	}
	u, err := url.Parse(value)
	if err != nil {
		return nil, fmt.Errorf("%w: invalid URI %q: %w", ErrInvalid, value, err)
	}
	return u, nil
}

// opcUnreserved 判断字符是否属于RFC 3986的未保留ASCII字符
// 入参: c 待检查字节
// 返回: bool 是否属于未保留字符
func opcUnreserved(c byte) bool {
	return c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9' || c == '-' || c == '.' || c == '_' || c == '~'
}

// opcHex 将十六进制字符转换为数值
// 入参: c 待转换字节
// 返回: int 数值，非法字符返回-1
func opcHex(c byte) int {
	switch {
	case c >= '0' && c <= '9':
		return int(c - '0')
	case c >= 'a' && c <= 'f':
		return int(c-'a') + 10
	case c >= 'A' && c <= 'F':
		return int(c-'A') + 10
	default:
		return -1
	}
}

// opcRelationshipName 判断部件名称是否符合OPC关系部件的保留命名规则
// 入参: name 已校验的包根URI
// 返回: bool 是否为关系部件
func opcRelationshipName(name string) bool {
	lastSlash := strings.LastIndexByte(name, '/')
	if lastSlash < 0 {
		return false
	}
	last := name[lastSlash+1:]
	if len(last) < len(".rels") || !strings.EqualFold(last[len(last)-len(".rels"):], ".rels") {
		return false
	}
	prevSlash := strings.LastIndexByte(name[:lastSlash], '/')
	if prevSlash < 0 || !strings.EqualFold(name[prevSlash+1:lastSlash], "_rels") {
		return false
	}
	return len(last) > len(".rels") || prevSlash == 0
}

// opcMetadataPart 判断部件是否属于受MaxMetadataBytes约束的OPC元数据部件
// 入参: name 部件包根URI, media 部件内容类型
// 返回: bool 是否为关系部件、内容类型流或核心属性部件
func opcMetadataPart(name, media string) bool {
	return opcRelationshipName(name) || strings.EqualFold(name, opcTypesName) || strings.EqualFold(media, opcCoreType)
}

// opcMediaTypeBase 按RFC 2045截取媒体类型分号前的主子类型并去除首尾空白
// 入参: media 原始媒体类型字符串
// 返回: string 无参数媒体类型
func opcMediaTypeBase(media string) string {
	base, _, _ := strings.Cut(media, ";")
	return strings.TrimSpace(base)
}

// uriReference 校验RFC3986通用引用语法，不规范化字符或执行协议专属校验和网络访问
// 入参: value URI引用，允许空值及相对引用
// 返回: bool 是否符合通用语法
func uriReference(value string) bool {
	body, fragment, present := strings.Cut(value, "#")
	if present && !uriCharacters(fragment, ":@/?", true) {
		return false
	}
	body, query, present := strings.Cut(body, "?")
	if present && !uriCharacters(query, ":@/?", true) {
		return false
	}
	colon, slash := strings.IndexByte(body, ':'), strings.IndexByte(body, '/')
	if colon >= 0 && (slash < 0 || colon < slash) {
		if !uriScheme(body[:colon]) {
			return false
		}
		body = body[colon+1:]
	}
	if strings.HasPrefix(body, "//") {
		authority := body[2:]
		body = ""
		if end := strings.IndexByte(authority, '/'); end >= 0 {
			body, authority = authority[end:], authority[:end]
		}
		if !uriAuthority(authority) {
			return false
		}
	}
	return uriCharacters(body, ":@/", true)
}

// uriScheme 校验由字母起始的协议名称，不限定可用协议集合
// 入参: value 协议名称
// 返回: bool 是否符合协议名称语法
func uriScheme(value string) bool {
	if value == "" || !(value[0] >= 'A' && value[0] <= 'Z' || value[0] >= 'a' && value[0] <= 'z') {
		return false
	}
	for index := 1; index < len(value); index++ {
		c := value[index]
		if !(c >= 'A' && c <= 'Z' || c >= 'a' && c <= 'z' || c >= '0' && c <= '9' || c == '+' || c == '-' || c == '.') {
			return false
		}
	}
	return true
}

// uriAuthority 校验用户信息、主机及端口，不查询主机或限制协议允许的端口范围
// 入参: value URI权威部分
// 返回: bool 是否符合权威部分语法
func uriAuthority(value string) bool {
	if before, after, present := strings.Cut(value, "@"); present {
		if !uriCharacters(before, ":", true) {
			return false
		}
		value = after
	}
	port := ""
	if strings.HasPrefix(value, "[") {
		end := strings.IndexByte(value, ']')
		if end < 0 || !uriIPLiteral(value[1:end]) {
			return false
		}
		tail := value[end+1:]
		if tail != "" {
			if tail[0] != ':' {
				return false
			}
			port = tail[1:]
		}
	} else {
		host := value
		if before, after, present := strings.Cut(value, ":"); present {
			host, port = before, after
		}
		if !uriCharacters(host, "", true) {
			return false
		}
	}
	for index := range len(port) {
		if port[index] < '0' || port[index] > '9' {
			return false
		}
	}
	return true
}

// uriIPLiteral 校验IPv6及IPvFuture字面量，不将作用域标识扩展混入RFC3986语法
// 入参: value 不含方括号的地址字面量
// 返回: bool 是否符合地址字面量语法
func uriIPLiteral(value string) bool {
	if value != "" && (value[0] == 'v' || value[0] == 'V') {
		version, address, present := strings.Cut(value[1:], ".")
		if !present || version == "" || address == "" {
			return false
		}
		for index := range len(version) {
			if opcHex(version[index]) < 0 {
				return false
			}
		}
		return uriCharacters(address, ":", false)
	}
	address, err := netip.ParseAddr(value)
	return err == nil && address.Is6() && address.Zone() == ""
}

// uriCharacters 校验未保留字符、子分隔符、指定分隔符及可选百分号编码，不解码标识内容
// 入参: value 待检查内容, extra 当前分量允许的额外分隔符, escapes 是否允许百分号编码
// 返回: bool 是否仅包含允许的字符
func uriCharacters(value, extra string, escapes bool) bool {
	for index := 0; index < len(value); index++ {
		c := value[index]
		if escapes && c == '%' {
			if index+2 >= len(value) || opcHex(value[index+1]) < 0 || opcHex(value[index+2]) < 0 {
				return false
			}
			index += 2
		} else if !opcUnreserved(c) && !strings.ContainsRune(uriSubDelimiters, rune(c)) && !strings.ContainsRune(extra, rune(c)) {
			return false
		}
	}
	return true
}

// collectRequiredResources 枚举预处理后页面及远程字典的全部包内部件引用，含字典中未使用的定义
// 入参: graph 完整资源图, format 文档格式
// 返回: []requiredResource 按类型及OPC等价部件名去重的依赖, error URI或引用语法错误
func collectRequiredResources(graph *resourceGraph, format Format) ([]requiredResource, error) {
	if graph == nil || len(graph.Nodes) == 0 || formatNamespace(format) == "" {
		return nil, fmt.Errorf("%w: incomplete required resource graph", ErrInvalid)
	}
	return collectRequiredResourcesNodes(graph.Nodes, graph, format)
}

// collectRequiredResourcesNodes 枚举指定XML节点切片的全部包内部件引用并按类型及OPC等价部件名去重
// 入参: nodes 待扫描XML节点切片, graph 节点所属资源图, format 文档格式
// 返回: []requiredResource 去重后的依赖列表, error URI或引用语法错误
func collectRequiredResourcesNodes(nodes []*xmlElement, graph *resourceGraph, format Format) ([]requiredResource, error) {
	if graph == nil || formatNamespace(format) == "" {
		return nil, fmt.Errorf("%w: incomplete required resource graph", ErrInvalid)
	}
	type resolvedRef struct {
		part  string
		lower string
	}
	var result []requiredResource
	seen := make(map[reqResKey]struct{}, 8)
	var uriCache map[scenePartURIKey]resolvedRef
	for _, node := range nodes {
		nodePart := graph.partOf(node)
		if node == nil || node.Name.Space != formatNamespace(format) || nodePart == "" {
			return nil, fmt.Errorf("%w: missing resource definition provenance", ErrInvalid)
		}
		mandatory := ""
		switch node.Name.Local {
		case "Glyphs":
			mandatory = "FontUri"
		case "ImageBrush":
			mandatory = "ImageSource"
		}
		if mandatory != "" {
			if _, present := node.attribute(mandatory); !present {
				return nil, resourceError(nodePart, node, "missing "+mandatory)
			}
		}
		for _, attr := range node.Attr {
			if graph.bindingOf(node, attr.Name.Local) != nil {
				continue
			}
			references, err := resourceAttributeReferences(node, attr)
			if err != nil {
				return nil, &PartError{Part: nodePart, Element: node.Name.Local, Err: fmt.Errorf("%s: %w", attr.Name.Local, err)}
			}
			for _, reference := range references {
				uKey := scenePartURIKey{source: nodePart, target: reference.uri}
				resolved, hit := uriCache[uKey]
				if !hit {
					part, rErr := resolvePart(nodePart, reference.uri)
					if rErr != nil {
						return nil, requiredResourceError(requiredResource{Kind: reference.kind, SourcePart: nodePart, Element: node.Name.Local, Attribute: attr.Name.Local}, rErr)
					}
					resolved = resolvedRef{part: part, lower: strings.ToLower(part)}
					if uriCache == nil {
						uriCache = make(map[scenePartURIKey]resolvedRef, 8)
					}
					uriCache[uKey] = resolved
				}
				rk := reqResKey{kind: reference.kind, part: resolved.lower}
				if _, dup := seen[rk]; !dup {
					seen[rk] = struct{}{}
					result = append(result, requiredResource{Part: resolved.part, Kind: reference.kind, SourcePart: nodePart, Element: node.Name.Local, Attribute: attr.Name.Local})
				}
			}
		}
	}
	return result, nil
}

// requiredColorAttribute 判断属性是否直接承载颜色或画刷字面值
// 入参: element 元素本地名称, attribute 属性本地名称
// 返回: bool 是否需要从颜色中提取ICC引用
func requiredColorAttribute(element, attribute string) bool {
	return (element == "SolidColorBrush" || element == "GradientStop") && attribute == "Color" || (element == "Path" || element == "Glyphs") && attribute == "Fill" || element == "Path" && attribute == "Stroke"
}

// standardXPSContentType 按ECMA-388表D-3/D-4与XPS 1.0表I-3/I-4判断媒体类型是否禁止携带MIME参数
// 入参: format 文档格式, baseMedia 不含参数的主子媒体类型
// 返回: bool 是否属于标准表内禁参媒体类型
func standardXPSContentType(format Format, baseMedia string) bool {
	base := strings.ToLower(strings.TrimSpace(baseMedia))
	switch base {
	case opcCoreType,
		opcCertificateType,
		opcSignatureOriginType,
		opcSignatureType,
		opcRelsType,
		fixedContentType("signaturedefinitions"),
		fixedContentType("fixeddocumentsequence"),
		fixedContentType("fixeddocument"),
		fixedContentType("fixedpage"),
		fixedContentType("discard-control"),
		fixedContentType("documentstructure"),
		fixedContentType("storyfragments"),
		resourceDictionaryContentType,
		"application/vnd.ms-opentype",
		"application/vnd.ms-package.obfuscated-opentype",
		"application/vnd.ms-color.iccprofile",
		"image/jpeg",
		"image/png",
		"image/tiff",
		"image/vnd.ms-photo":
		return true
	case "model/x3d+xml", "model/x3d+binary":
		return format != FormatXPS
	case printTicketType:
		return format == FormatXPS
	}
	return false
}

// matchStandardContentType 依据方言标准表校验媒体类型匹配，表内类型禁止任何MIME参数，非表内类型按OPC允许合法参数
// 入参: format 文档格式, media 实际媒体类型字符串, expected 期望的无参数主子媒体类型
// 返回: bool 是否匹配期望的媒体类型
func matchStandardContentType(format Format, media, expected string) bool {
	if expected == "" {
		return false
	}
	if standardXPSContentType(format, expected) {
		return !strings.Contains(media, ";") && strings.EqualFold(media, expected)
	}
	if !strings.Contains(media, ";") {
		return strings.EqualFold(media, expected)
	}
	parsed, _, err := mime.ParseMediaType(media)
	if err != nil {
		return false
	}
	return strings.EqualFold(parsed, expected)
}

// requiredResourceMedia 按双格式最终规范严格核对被访问资源的媒体类型，表内标准类型禁止MIME参数
// 入参: kind 资源种类, media 内容类型
// 返回: bool 类型是否符合用途
func requiredResourceMedia(kind requiredResourceKind, media string) bool {
	switch kind {
	case requiredFont:
		return matchStandardContentType(FormatOpenXPS, media, "application/vnd.ms-opentype") || matchStandardContentType(FormatOpenXPS, media, "application/vnd.ms-package.obfuscated-opentype")
	case requiredImage:
		return matchStandardContentType(FormatOpenXPS, media, "image/jpeg") || matchStandardContentType(FormatOpenXPS, media, "image/png") || matchStandardContentType(FormatOpenXPS, media, "image/tiff") || matchStandardContentType(FormatOpenXPS, media, "image/vnd.ms-photo")
	case requiredProfile:
		return matchStandardContentType(FormatOpenXPS, media, "application/vnd.ms-color.iccprofile")
	case requiredDictionary:
		return matchStandardContentType(FormatOpenXPS, media, resourceDictionaryContentType)
	case requiredModel:
		model, err := resourceModelMedia(media)
		return model && err == nil
	}
	return false
}

// graphicResourceMedia 判断媒体类型是否属于字体、图像、色彩配置或远程资源字典等图形资源
// 入参: media 无参数内容类型
// 返回: bool 是否为图形资源类型
func graphicResourceMedia(media string) bool {
	for _, kind := range [...]requiredResourceKind{requiredFont, requiredImage, requiredProfile, requiredDictionary} {
		if requiredResourceMedia(kind, media) {
			return true
		}
	}
	return false
}

// requiredResourceError 包装依赖声明位置及属性名
// 入参: resource 资源依赖, err 原始错误
// 返回: error 含部件与属性来源的错误
func requiredResourceError(resource requiredResource, err error) error {
	return &PartError{Part: resource.SourcePart, Element: resource.Element, Err: fmt.Errorf("%s: %w", resource.Attribute, err)}
}

// Read 从底层池化高速FlateReader读取解压后的字节
// 入参: dst 目标字节切片
// 返回: int 实际读取字节数, error 读取或EOF错误
func (p *pooledFlateReadCloser) Read(dst []byte) (int, error) {
	if p.closed || p.fr == nil {
		return 0, io.EOF
	}
	return p.fr.Read(dst)
}

// Close 关闭底层高速FlateReader并安全归还gfxgo热池
// 返回: error 关闭错误
func (p *pooledFlateReadCloser) Close() error {
	if p.closed || p.fr == nil {
		return nil
	}
	p.closed = true
	fr := p.fr
	p.fr = nil
	err := fr.Close()
	gfxgo.ReleaseFlateReader(fr)
	return err
}

// Read 从底层精确不超读池化flate解压流读取解压后的字节
// 入参: dst 目标字节切片
// 返回: int 实际读取字节数, error 读取或EOF错误
func (p *exactPooledFlateReadCloser) Read(dst []byte) (int, error) {
	if p.closed || p.rc == nil {
		return 0, io.EOF
	}
	return p.rc.Read(dst)
}

// Close 关闭底层精确不超读flate解压流、清空源引用并安全归还对象池
// 返回: error 关闭错误
func (p *exactPooledFlateReadCloser) Close() error {
	if p.closed || p.rc == nil {
		return nil
	}
	p.closed = true
	rc := p.rc
	p.rc = nil
	err := rc.Close()
	if resetter, ok := rc.(flate.Resetter); ok {
		_ = resetter.Reset(emptyFlateSource, nil)
		xpsgoExactFlateReaderPool.Put(rc)
	}
	return err
}

// Error 返回原读取错误的说明
// 返回: string 错误说明
func (e *packageReadError) Error() string { return e.err.Error() }

// Unwrap 保留底层错误及已有错误分类
// 返回: error 原读取错误
func (e *packageReadError) Unwrap() error { return e.err }

// Parts 返回按部件URI排列的独立索引，包含关系及未知部件，不包含目录、物理分片或内容类型流
// 大小写按包中首次出现的部件名称保留，百分号编码统一为大写
// 返回: []PartInfo 部件索引, error 阅读器关闭或索引错误
func (r *Reader) Parts() ([]PartInfo, error) {
	pkg, release, err := r.readAcquire()
	if err != nil {
		return nil, err
	}
	defer release()
	keys := make([]string, 0, len(pkg.parts))
	for key := range pkg.parts {
		if key != strings.ToLower(opcTypesName) {
			keys = append(keys, key)
		}
	}
	slices.Sort(keys)
	result := make([]PartInfo, 0, len(keys))
	for _, key := range keys {
		name := pkg.parts[key].name
		if pkg.isSkippedUntypedPart(name, pkg.warning != nil) {
			continue
		}
		media, err := pkg.contentType(name)
		if err != nil {
			return nil, err
		}
		size, err := pkg.partSize(key)
		if err != nil {
			return nil, err
		}
		result = append(result, PartInfo{Name: name, ContentType: media, Size: int64(size)})
	}
	return result, nil
}

// OpenPart 打开独立逻辑部件读取流并按序拼接分片，使用后须关闭流，读取至EOF后完成全部CRC与尺寸校验
// 关闭流不影响阅读器，阅读器关闭后流不可读；同一流的Read和Close可并发调用
// 入参: ctx 取消Context，nil采用Background, name 部件URI, options 读取参数，nil采用默认值
// 返回: io.ReadCloser 部件流，失败为nil, error 部件、预算、关闭或取消错误
func (r *Reader) OpenPart(ctx context.Context, name string, options *PartReadOptions) (io.ReadCloser, error) {
	ctx = normalizeContext(ctx)
	pkg, release, err := r.readAcquire()
	if err != nil {
		return nil, err
	}
	defer release()
	part, err := opcPartName(name)
	if err != nil {
		return nil, err
	}
	if pkg.warning != nil {
		if _, err := pkg.contentType(part); err != nil {
			return nil, err
		}
	}
	configuration := PartReadOptions{MaxBytes: r.limits.MaxPartBytes}
	if options != nil && options.MaxBytes != 0 {
		configuration.MaxBytes = options.MaxBytes
	}
	stream, err := pkg.openPartStream(ctx, strings.ToLower(part), configuration)
	if err != nil {
		return nil, err
	}
	stream.owner = r
	return stream, nil
}

// validateRequiredResources 校验单页直接与间接资源的关系覆盖、存在性及媒体类型，调用方须持有阅读器读锁
// 入参: ctx 取消Context, part 页面部件URI, graph 已完成MCE和资源绑定的完整单页资源图
// 返回: []requiredResource 按首次出现顺序去重的资源依赖, error 依赖、取消或关系错误
func (r *Reader) validateRequiredResources(ctx context.Context, part string, graph *resourceGraph) ([]requiredResource, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	canonical, err := opcPartName(part)
	if err != nil {
		return nil, err
	}
	if graph == nil || !strings.EqualFold(canonical, graph.PagePart) || formatNamespace(r.format) == "" {
		return nil, fmt.Errorf("%w: required resources need the matching page resource graph", ErrInvalid)
	}
	resources, err := collectRequiredResources(graph, r.format)
	if err != nil {
		return nil, err
	}
	return r.validateRequiredResourcesList(ctx, canonical, resources)
}

// validateRequiredResourcesList 核对单页已收集的必需资源依赖与页面关系、媒体类型及资源部件无反向关系约束，复用并发只读校验缓存
// 入参: ctx 取消Context, canonical 已规范化页面部件URI, resources 已去重的必需资源依赖切片
// 返回: []requiredResource 已通过校验的资源依赖切片, error 关系、类型或取消错误
func (r *Reader) validateRequiredResourcesList(ctx context.Context, canonical string, resources []requiredResource) ([]requiredResource, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	relations, err := r.pkg.relationshipsReadOnlyContext(ctx, canonical)
	if err != nil {
		return nil, &PartError{Part: canonical, Err: err}
	}
	typeURI := formatNamespace(r.format) + "/required-resource"
	var targets map[string]string
	for _, relation := range relations {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		if relation.Type != typeURI {
			continue
		}
		if relation.TargetMode != TargetModeInternal {
			return nil, &PartError{Part: canonical, Err: fmt.Errorf("%w: external Required Resource relationship %q", ErrInvalid, relation.ID)}
		}
		target, err := resolvePart(canonical, relation.Target)
		if err != nil {
			return nil, &PartError{Part: canonical, Err: err}
		}
		media, err := r.pkg.contentType(target)
		if err != nil {
			return nil, &PartError{Part: canonical, Err: fmt.Errorf("Required Resource relationship %q target %s: %w", relation.ID, target, err)}
		}
		if targets == nil {
			targets = make(map[string]string, len(relations))
		}
		targets[strings.ToLower(target)] = media
	}
	for _, dependency := range resources {
		media, ok := targets[strings.ToLower(dependency.Part)]
		if !ok {
			return nil, requiredResourceError(dependency, fmt.Errorf("%w: missing Required Resource relationship from page %s to %s", ErrInvalid, canonical, dependency.Part))
		}
		if !requiredResourceMedia(dependency.Kind, media) {
			return nil, requiredResourceError(dependency, fmt.Errorf("%w: unexpected resource content type %q for %s", ErrInvalid, media, dependency.Part))
		}
	}
	if len(resources) == 0 {
		return resources, checkContext(ctx)
	}
	useCache := r.pkg.canUseMetaCache()
	checked := make(map[string]struct{}, len(resources))
	for _, dependency := range resources {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		key := strings.ToLower(dependency.Part)
		if _, done := checked[key]; done {
			continue
		}
		checked[key] = struct{}{}
		valKey := reqResValidatedKey{format: r.format, part: key}
		if useCache {
			r.pkg.metaCache.resNoReqMu.RLock()
			ok := r.pkg.metaCache.resNoReq[valKey]
			r.pkg.metaCache.resNoReqMu.RUnlock()
			if ok {
				continue
			}
		}
		resRels, err := r.pkg.relationshipsReadOnlyContext(ctx, dependency.Part)
		if err != nil {
			return nil, &PartError{Part: dependency.Part, Err: err}
		}
		for _, relation := range resRels {
			if relation.Type == typeURI {
				return nil, &PartError{Part: dependency.Part, Err: fmt.Errorf("%w: Required Resource relationship %q must originate from FixedPage, not a resource part", ErrInvalid, relation.ID)}
			}
		}
		if useCache {
			r.pkg.metaCache.resNoReqMu.Lock()
			if r.pkg.metaCache.resNoReq == nil {
				r.pkg.metaCache.resNoReq = make(map[reqResValidatedKey]bool, 16)
			}
			r.pkg.metaCache.resNoReq[valKey] = true
			r.pkg.metaCache.resNoReqMu.Unlock()
		}
	}
	return resources, checkContext(ctx)
}

// Read 顺序读取当前分片，空分片不产生无进展读取，错误及EOF在后续读取中保持不变
// 入参: output 读取缓冲
// 返回: int 已读字节数, error 封装、尺寸、CRC、关闭或取消错误
func (s *partStream) Read(output []byte) (int, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return 0, ErrClosed
	}
	if s.owner != nil {
		_, mem, err := s.owner.readAcquireFast()
		if err != nil {
			return 0, s.finish(err)
		}
		defer s.owner.readReleaseFast(mem)
	}
	if s.terminal != nil {
		return 0, s.terminal
	}
	if err := checkContext(s.context); err != nil {
		return 0, s.finish(err)
	}
	if len(output) == 0 {
		return 0, nil
	}
	if s.memory != nil {
		n, err := s.memory.Read(output)
		if err != nil {
			s.terminal = err
		}
		return n, err
	}
	if s.logical {
		return s.readLogical(output)
	}
	for {
		if err := checkContext(s.context); err != nil {
			return 0, s.finish(err)
		}
		entry := s.pkg.parts[s.key]
		if s.input == nil {
			if s.index == entry.fileCount() {
				if s.partBytes != 0 {
					return 0, s.finish(s.streamError(errors.New("part stream size")))
				}
				return 0, s.finish(io.EOF)
			}
			file, recIdx := entry.fileAt(s.index)
			var err error
			s.input, err = s.pkg.openZIPPieceReader(file, recIdx)
			if err != nil {
				return 0, s.finish(s.streamError(&packageReadError{err: err}))
			}
			s.pieceRead = 0
		}
		file, _ := entry.fileAt(s.index)
		remaining := min(s.partBytes, file.UncompressedSize64-s.pieceRead)
		target := output
		var probe [1]byte
		if remaining == 0 {
			target = probe[:]
		} else if uint64(len(target)) > remaining {
			target = target[:int(remaining)]
		}
		n, err := s.input.Read(target)
		if uint64(n) > s.partBytes || uint64(n) > file.UncompressedSize64-s.pieceRead {
			return 0, s.finish(s.streamError(errors.New("part stream declared size")))
		}
		s.partBytes -= uint64(n)
		s.pieceRead += uint64(n)
		if err != nil {
			if err != io.EOF {
				return n, s.finish(s.streamError(&packageReadError{err: err}))
			}
			closeErr := s.input.Close()
			s.input = nil
			if closeErr != nil {
				return n, s.finish(s.streamError(&packageReadError{err: closeErr}))
			}
			if s.pieceRead != file.UncompressedSize64 {
				return n, s.finish(s.streamError(errors.New("part stream piece size or close")))
			}
			s.index++
			if n != 0 {
				return n, nil
			}
			continue
		}
		if n == 0 {
			return 0, s.finish(s.streamError(&packageReadError{err: io.ErrNoProgress}))
		}
		return n, nil
	}
}

// Close 释放当前解压器，不接管包输入或阅读器的关闭责任，重复关闭无副作用
// 返回: error 当前分片关闭错误
func (s *partStream) Close() error {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return nil
	}
	s.closed = true
	s.memory, s.pkg, s.owner, s.context = nil, nil, nil, nil
	if s.input != nil {
		err := s.input.Close()
		s.input = nil
		return err
	}
	return nil
}

// finish 保留终止状态并释放当前解压器，调用方须持有流锁
// 入参: err EOF、读取或取消错误
// 返回: error 原终止状态
func (s *partStream) finish(err error) error {
	if s.input != nil {
		_ = s.input.Close()
		s.input = nil
	}
	s.terminal = err
	return err
}

// readLogical 校验前向存储后端返回的逻辑部件尺寸，保持与ZIP分片读取相同的预算及终止语义
// 入参: output 读取缓冲
// 返回: int 已读字节数, error 后端、尺寸或结束信息
func (s *partStream) readLogical(output []byte) (int, error) {
	var probe [1]byte
	target := output
	if s.partBytes == 0 {
		target = probe[:]
	} else if uint64(len(target)) > s.partBytes {
		target = target[:int(s.partBytes)]
	}
	n, err := s.input.Read(target)
	if uint64(n) > s.partBytes {
		return 0, s.finish(s.streamError(errors.New("logical stream declared size")))
	}
	s.partBytes -= uint64(n)
	if err != nil {
		if err != io.EOF {
			return n, s.finish(s.logicalError(err))
		}
		if s.partBytes != 0 {
			return n, s.finish(s.streamError(errors.New("logical stream truncated")))
		}
		closeErr := s.input.Close()
		s.input = nil
		if closeErr != nil {
			return n, s.finish(s.logicalError(closeErr))
		}
		return n, s.finish(io.EOF)
	}
	if n == 0 {
		return 0, s.finish(s.streamError(&packageReadError{err: io.ErrNoProgress}))
	}
	return n, nil
}

// logicalError 透传取消、限额及关闭错误，其余底层读取或关闭故障归类为部件流错误
// 入参: err 底层读取或关闭错误
// 返回: error 保留原分类或带部件信息的错误
func (s *partStream) logicalError(err error) error {
	if errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) || errors.Is(err, ErrLimit) || errors.Is(err, ErrClosed) {
		return err
	}
	return s.streamError(&packageReadError{err: err})
}

// streamError 保留逻辑部件来源及原始ZIP错误分类
// 入参: err 原始错误
// 返回: error 带部件信息的错误
func (s *partStream) streamError(err error) error {
	return &PartError{Part: s.pkg.parts[s.key].name, Err: fmt.Errorf("%w: part stream: %w", ErrInvalid, err)}
}

// fileCount 返回单个逻辑部件关联的ZIP物理条目数量
// 返回: int 物理条目数
func (e packagePartEntry) fileCount() int {
	if e.single != nil {
		return 1
	}
	return len(e.pieces)
}

// fileAt 返回指定序号的ZIP物理条目与对应本地校验槽位索引
// 入参: index 零基分片序号
// 返回: *zip.File 物理条目, int32 校验槽位索引，无槽位返回-1
func (e packagePartEntry) fileAt(index int) (*zip.File, int32) {
	if e.single != nil {
		return e.single, e.singleRec
	}
	rec := int32(-1)
	if index < len(e.pieceRecs) {
		rec = e.pieceRecs[index]
	}
	return e.pieces[index], rec
}

// firstFile 返回逻辑部件的首个ZIP物理条目，内存或占位部件返回nil
// 返回: *zip.File 首个物理条目
func (e packagePartEntry) firstFile() *zip.File {
	if e.single != nil {
		return e.single
	}
	if len(e.pieces) != 0 {
		return e.pieces[0]
	}
	return nil
}

// ensureSlot 并发安全地按需校验单个物理ZIP条目的本地头、防重叠边界与数据描述符，已校验槽位走无锁原子快路径
// 入参: idx 槽位索引
// 返回: packageZIPLocal 已校验物理范围, bool 是否命中有效槽位, error 头一致、重叠、描述符或输入错误
func (s *packageZIPLocalState) ensureSlot(idx int32) (packageZIPLocal, bool, error) {
	if s == nil || idx < 0 || int(idx) >= len(s.slots) {
		return packageZIPLocal{}, false, nil
	}
	slot := &s.slots[idx]
	if atomic.LoadUint32(&slot.state) == 1 {
		return slot.rec, true, nil
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if atomic.LoadUint32(&slot.state) == 1 {
		return slot.rec, true, nil
	}
	validated, err := validateSingleZIPLocalSlot(s.input, s.rawData, s.layout.central, slot)
	if err != nil {
		return packageZIPLocal{}, false, err
	}
	slot.rec = validated
	atomic.StoreUint32(&slot.state, 1)
	return validated, true, nil
}

// validateAll 使用128KB合并顺序窗口批量补齐尚未校验的全部物理条目并返回完整物理记录列表，供流式核对与整包写出使用
// 入参: ctx 取消Context
// 返回: []packageZIPLocal 按物理偏移升序排列的全部已校验记录, error 取消、头一致、重叠、描述符或输入错误
func (s *packageZIPLocalState) validateAll(ctx context.Context) ([]packageZIPLocal, error) {
	if s == nil {
		return nil, nil
	}
	if s.allDone.Load() {
		records := make([]packageZIPLocal, len(s.slots))
		for i := range s.slots {
			records[i] = s.slots[i].rec
		}
		return records, nil
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if !s.allDone.Load() {
		win := packageZIPWindowReader{input: s.input, raw: s.rawData, end: s.layout.central}
		defer win.close()
		const localPeekBytes = 256
		estLocalEnd := func(slot *packageZIPLocalSlot) int64 {
			est := max(int64(localPeekBytes), int64(30+len(slot.rec.file.Name)+64))
			return min(s.layout.central, slot.rec.start+est)
		}
		for i := range s.slots {
			if i > 0 && i&255 == 0 {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
			}
			slot := &s.slots[i]
			if atomic.LoadUint32(&slot.state) == 1 {
				continue
			}
			offset := slot.rec.start
			spanEnd := offset + localPeekBytes
			if !win.has(offset, min(s.layout.central-offset, localPeekBytes)) {
				spanEnd = estLocalEnd(slot)
				maxEnd := min(s.layout.central, offset+packageZIPWindowBytes)
				if slot.rec.file.Flags&8 != 0 && slot.rec.file.CompressedSize64 <= uint64(maxEnd-spanEnd) {
					descEnd := spanEnd + int64(slot.rec.file.CompressedSize64) + 28
					if descEnd <= maxEnd && descEnd > spanEnd {
						spanEnd = descEnd
					}
				}
				for j := i + 1; j < len(s.slots); j++ {
					if atomic.LoadUint32(&s.slots[j].state) == 1 {
						continue
					}
					nextStart := s.slots[j].rec.start
					if nextStart >= maxEnd {
						break
					}
					nextEnd := min(maxEnd, estLocalEnd(&s.slots[j]))
					if nextEnd > spanEnd {
						spanEnd = nextEnd
					}
					if s.slots[j].rec.file.Flags&8 != 0 && s.slots[j].rec.file.CompressedSize64 <= uint64(maxEnd-nextEnd) {
						descEnd := nextEnd + int64(s.slots[j].rec.file.CompressedSize64) + 28
						if descEnd <= maxEnd && descEnd > spanEnd {
							spanEnd = descEnd
						}
					}
				}
			}
			validated, err := validatePackageZIPLocalFromWindow(&win, s.layout.central, offset, slot.rec.file, slot.cdOffset64, slot.cdSizeZIP64, spanEnd)
			if err != nil {
				return nil, &PartError{Part: "/" + strings.TrimPrefix(slot.rec.file.Name, "/"), Err: err}
			}
			boundary := slot.boundary
			if validated.end > boundary || validated.start >= boundary {
				return nil, &PartError{Part: "/" + strings.TrimPrefix(slot.rec.file.Name, "/"), Err: fmt.Errorf("%w: overlapping ZIP items", ErrInvalid)}
			}
			validated.finish = validated.end
			if validated.file.Flags&8 != 0 {
				available := min(int64(28), boundary-validated.end)
				if available <= 0 {
					return nil, &PartError{Part: "/" + strings.TrimPrefix(validated.file.Name, "/"), Err: fmt.Errorf("%w: truncated ZIP data descriptor", ErrInvalid)}
				}
				descSpanEnd := validated.end + available
				if !win.has(validated.end, available) {
					maxEnd := min(s.layout.central, validated.end+packageZIPWindowBytes)
					for j := i + 1; j < len(s.slots); j++ {
						if atomic.LoadUint32(&s.slots[j].state) == 1 || s.slots[j].rec.file.Flags&8 == 0 {
							continue
						}
						if s.slots[j].rec.start >= maxEnd {
							break
						}
						nextEnd := min(maxEnd, s.slots[j].boundary)
						if nextEnd > descSpanEnd {
							descSpanEnd = nextEnd
						}
					}
				}
				rawDesc, err := win.peekCoalesced(validated.end, int(available), descSpanEnd)
				if err != nil {
					return nil, &PartError{Part: "/" + strings.TrimPrefix(validated.file.Name, "/"), Err: err}
				}
				length, err := parsePackageZIPDescriptor(rawDesc[:int(available)], boundary, validated)
				if err != nil {
					return nil, &PartError{Part: "/" + strings.TrimPrefix(validated.file.Name, "/"), Err: err}
				}
				validated.finish += int64(length)
			}
			slot.rec = validated
			atomic.StoreUint32(&slot.state, 1)
		}
		s.allDone.Store(true)
	}
	records := make([]packageZIPLocal, len(s.slots))
	for i := range s.slots {
		records[i] = s.slots[i].rec
	}
	return records, nil
}

// setMemoryPart 在紧凑单索引中登记或更新带内存载荷的逻辑部件条目
// 入参: key 小写部件键, name 原始大小写规范部件名, data 内存部件字节载荷
func (p *packageReader) setMemoryPart(key, name string, data []byte) {
	if p.parts == nil {
		p.parts = make(map[string]packagePartEntry)
	}
	p.memory = true
	p.parts[key] = packagePartEntry{name: name, lower: key, singleRec: -1, data: data, hasData: true}
}

// setPlaceholderPart 在紧凑单索引中登记仅作存在性或虚拟流占位的部件条目
// 入参: key 小写部件键, name 原始大小写规范部件名, files 可选ZIP文件列表
func (p *packageReader) setPlaceholderPart(key, name string, files []*zip.File) {
	if p.parts == nil {
		p.parts = make(map[string]packagePartEntry)
	}
	entry := packagePartEntry{name: name, lower: key, singleRec: -1}
	if len(files) == 1 {
		entry.single = files[0]
	} else if len(files) > 1 {
		entry.pieces = files
	}
	p.parts[key] = entry
}

// ensurePartZIPLocals 按需校验单个逻辑部件关联的全部ZIP物理条目本地头与描述符
// 入参: ctx 取消Context, entry 目标逻辑部件索引项
// 返回: error 取消、本地头、重叠、描述符或读取错误
func (p *packageReader) ensurePartZIPLocals(ctx context.Context, entry packagePartEntry) error {
	if p == nil || p.zipState == nil || entry.hasData {
		return nil
	}
	if entry.single != nil {
		_, _, err := p.zipState.ensureSlot(entry.singleRec)
		return err
	}
	for i := range entry.pieces {
		if i > 0 && i&255 == 0 {
			if err := checkContext(ctx); err != nil {
				return err
			}
		}
		_, recIdx := entry.fileAt(i)
		if _, _, err := p.zipState.ensureSlot(recIdx); err != nil {
			return err
		}
	}
	return nil
}

// validateAllZIPLocals 批量补齐校验包内全部物理ZIP条目的本地头、重叠与数据描述符
// 入参: ctx 取消Context
// 返回: []packageZIPLocal 按物理偏移升序排列的全部物理记录, error 校验、取消或读取错误
func (p *packageReader) validateAllZIPLocals(ctx context.Context) ([]packageZIPLocal, error) {
	if p == nil || p.zipState == nil {
		return nil, nil
	}
	return p.zipState.validateAll(ctx)
}

// emitDiagnostics 按序将打开阶段暂存的非标准恢复诊断转发至警告回调并清空缓存
func (p *packageReader) emitDiagnostics() {
	if p == nil || p.warning == nil || len(p.diagnostics) == 0 {
		return
	}
	for _, diag := range p.diagnostics {
		emitWarning(p.warning, diag)
	}
	p.diagnostics = nil
}

// readPart 读取完整逻辑部件，逐片校验ZIP校验和并限制实际解压量
// 入参: name 部件的包根URI
// 返回: []byte 独立的部件数据, error 错误信息
func (p *packageReader) readPart(name string) ([]byte, error) {
	return p.readPartContext(nil, name)
}

// resolveCanonicalKey 使用栈上单遍ASCII校验与小写映射实现零分配规范键查询，含转义或超长路径回退完整OPC校验
// 入参: name 部件URI
// 返回: string 规范包根URI, string 小写部件键, error 部件名称错误
func (p *packageReader) resolveCanonicalKey(name string) (string, string, error) {
	n := len(name)
	if n >= 2 && n <= 256 && name[0] == '/' && name[1] != '/' {
		var buf [256]byte
		buf[0] = '/'
		segStart := 1
		fast := true
		hasUpper := false
		for i := 1; i < n; i++ {
			c := name[i]
			if c == '%' || opcPathByteTable[c] == 0 {
				fast = false
				break
			}
			if c == '/' {
				if segStart == i || name[i-1] == '.' {
					fast = false
					break
				}
				segStart = i + 1
			}
			if c >= 'A' && c <= 'Z' {
				buf[i] = c + ('a' - 'A')
				hasUpper = true
			} else {
				buf[i] = c
			}
		}
		if fast && segStart < n && name[n-1] != '.' {
			if !hasUpper {
				return name, name, nil
			}
			if entry, ok := p.parts[string(buf[:n])]; ok && entry.lower != "" {
				return name, entry.lower, nil
			}
			return name, string(buf[:n]), nil
		}
	}
	canonical, err := opcPartName(name)
	if err != nil {
		return "", "", err
	}
	return canonical, strings.ToLower(canonical), nil
}

// readPartContext 在取消检查下读取完整逻辑部件，逐片校验ZIP校验和并限制实际解压量
// 入参: ctx 取消Context, name 部件的包根URI
// 返回: []byte 独立的部件数据, error 错误信息
func (p *packageReader) readPartContext(ctx context.Context, name string) ([]byte, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	canonical, key, err := p.resolveCanonicalKey(name)
	if err != nil {
		return nil, err
	}
	if p.warning != nil {
		if _, err := p.contentType(canonical); err != nil {
			return nil, err
		}
	}
	limit := p.limits.MaxPartBytes
	if opcRelationshipName(canonical) {
		limit = min(limit, p.limits.MaxMetadataBytes)
	}
	return p.readItemsContext(ctx, key, limit)
}

// readItems 按顺序读取底层条目，不信任中央目录中的解压尺寸
// 入参: key 已规范化的小写索引键, limit 本次读取的字节上限
// 返回: []byte 拼接数据, error 错误信息
func (p *packageReader) readItems(key string, limit int64) ([]byte, error) {
	return p.readItemsContext(nil, key, limit)
}

// readItemsContext 在取消检查下按顺序读取底层条目，不信任中央目录中的解压尺寸
// 入参: ctx 取消Context, key 已规范化的小写索引键, limit 本次读取的字节上限
// 返回: []byte 拼接数据, error 错误信息
func (p *packageReader) readItemsContext(ctx context.Context, key string, limit int64) ([]byte, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	entry, ok := p.parts[key]
	if p.open != nil || p.cache != nil {
		if p.open == nil && p.cache != nil {
			effLimit := min(limit, p.limits.MaxPartBytes, p.limits.MaxPackageBytes)
			if opcRelationshipName(entry.name) || key == opcTypesKey {
				effLimit = min(effLimit, p.limits.MaxMetadataBytes)
			}
			if cached, present := p.cache.get(key); present {
				if p.beforeRead != nil {
					allowed, err := p.beforeRead(key, uint64(len(cached)), effLimit)
					if err != nil {
						return nil, err
					}
					if allowed < 0 {
						return nil, fmt.Errorf("%w: part stream read allowance", ErrLimit)
					}
					effLimit = min(effLimit, allowed)
				}
				if int64(len(cached)) > effLimit {
					return nil, &PartError{Part: entry.name, Err: fmt.Errorf("%w: part stream bytes", ErrLimit)}
				}
				return append([]byte(nil), cached...), nil
			}
			if ok && entry.single != nil && !entry.hasData {
				if p.beforeRead != nil {
					allowed, err := p.beforeRead(key, entry.single.UncompressedSize64, effLimit)
					if err != nil {
						return nil, err
					}
					if allowed < 0 {
						return nil, fmt.Errorf("%w: part stream read allowance", ErrLimit)
					}
					effLimit = min(effLimit, allowed)
				}
				if entry.single.UncompressedSize64 > uint64(effLimit) {
					return nil, &PartError{Part: entry.name, Err: fmt.Errorf("%w: part stream bytes", ErrLimit)}
				}
				data, err := p.readPackageZIPFileBounded(ctx, key, entry.single, entry.singleRec, effLimit)
				if err != nil {
					return nil, err
				}
				media, _ := p.contentType(entry.name)
				p.cache.put(key, data, graphicResourceMedia(media))
				return data, nil
			}
		}
		stream, err := p.openPartStream(ctx, key, PartReadOptions{MaxBytes: limit})
		if err != nil {
			return nil, err
		}
		data, err := io.ReadAll(stream)
		closeErr := stream.Close()
		if err != nil {
			return nil, err
		}
		if closeErr != nil {
			return nil, closeErr
		}
		if p.cache != nil {
			media, _ := p.contentType(entry.name)
			p.cache.put(key, data, graphicResourceMedia(media))
		}
		return data, nil
	}
	if !ok {
		return nil, fmt.Errorf("%w: part %q: %w", ErrNotFound, key, fs.ErrNotExist)
	}
	limit = min(limit, p.limits.MaxPackageBytes)
	if entry.hasData {
		if p.beforeRead != nil {
			allowed, err := p.beforeRead(key, uint64(len(entry.data)), limit)
			if err != nil {
				return nil, err
			}
			if allowed < 0 {
				return nil, fmt.Errorf("%w: part read allowance", ErrLimit)
			}
			limit = min(limit, allowed)
		}
		if int64(len(entry.data)) > limit {
			return nil, fmt.Errorf("%w: part %q exceeds byte limit", ErrLimit, key)
		}
		return append([]byte(nil), entry.data...), nil
	}
	if entry.single != nil {
		if p.beforeRead != nil {
			allowed, err := p.beforeRead(key, entry.single.UncompressedSize64, limit)
			if err != nil {
				return nil, err
			}
			if allowed < 0 {
				return nil, fmt.Errorf("%w: part read allowance", ErrLimit)
			}
			limit = min(limit, allowed)
		}
		if entry.single.UncompressedSize64 > uint64(limit) {
			return nil, fmt.Errorf("%w: part %q exceeds byte limit", ErrLimit, key)
		}
		return p.readPackageZIPFileBounded(ctx, key, entry.single, entry.singleRec, limit)
	}
	if p.beforeRead != nil {
		size, err := p.partSize(key)
		if err != nil {
			return nil, err
		}
		allowed, err := p.beforeRead(key, size, limit)
		if err != nil {
			return nil, err
		}
		if allowed < 0 {
			return nil, fmt.Errorf("%w: part read allowance", ErrLimit)
		}
		limit = min(limit, allowed)
	}
	var totalDeclared uint64
	for _, file := range entry.pieces {
		if file.UncompressedSize64 > uint64(limit)-totalDeclared {
			return nil, fmt.Errorf("%w: part %q exceeds byte limit", ErrLimit, key)
		}
		totalDeclared += file.UncompressedSize64
	}
	result := make([]byte, 0, int(min(totalDeclared, packageZIPMaxPrealloc)))
	for i := range entry.pieces {
		if i > 0 {
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
		}
		file, recIdx := entry.fileAt(i)
		remaining := limit - int64(len(result))
		if file.UncompressedSize64 > uint64(remaining) {
			return nil, fmt.Errorf("%w: part %q exceeds byte limit", ErrLimit, key)
		}
		var err error
		result, err = p.appendPackageZIPFileBounded(key, file, recIdx, remaining, result)
		if err != nil {
			return nil, err
		}
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return result, nil
}

// loadZIPCompressedPayload 按需完成物理条目本地头与描述符校验后获取压缩载荷，优先零拷贝内存视图，否则单次ReadAt读入池化缓冲
// 入参: file ZIP条目, recIdx 物理校验槽位索引
// 返回: []byte 压缩载荷视图, *[]byte 池句柄（零拷贝或回退时为nil）, bool 是否已直读载荷, error 校验或读取错误
func (p *packageReader) loadZIPCompressedPayload(file *zip.File, recIdx int32) ([]byte, *[]byte, bool, error) {
	if p == nil || p.zipState == nil || recIdx < 0 {
		return nil, nil, false, nil
	}
	loc, ok, err := p.zipState.ensureSlot(recIdx)
	if err != nil {
		return nil, nil, true, err
	}
	if !ok || loc.data < 0 || loc.end < loc.data || uint64(loc.end-loc.data) != file.CompressedSize64 {
		return nil, nil, false, nil
	}
	if p.rawData != nil && loc.end <= int64(len(p.rawData)) {
		return p.rawData[loc.data:loc.end], nil, true, nil
	}
	if p.input == nil || file.CompressedSize64 > packageZIPMaxPrealloc {
		return nil, nil, false, nil
	}
	compLen := int(file.CompressedSize64)
	if compLen == 0 {
		return nil, nil, true, nil
	}
	buf, holder := acquireZIPCompBuf(compLen)
	n, err := p.input.ReadAt(buf, loc.data)
	if n != compLen || (err != nil && err != io.EOF) {
		releaseZIPCompBuf(holder)
		if err == nil || err == io.EOF {
			err = io.ErrUnexpectedEOF
		}
		return nil, nil, true, &packageReadError{err: fmt.Errorf("%w: read %q: %w", ErrInvalid, file.Name, err)}
	}
	return buf, holder, true, nil
}

// fileRec 返回指定原始条目序号对应的物理校验槽位索引，无槽位返回-1
// 入参: index p.files中的原始条目索引
// 返回: int32 物理校验槽位索引
func (p *packageReader) fileRec(index int) int32 {
	if p == nil || index < 0 || index >= len(p.fileRecs) {
		return -1
	}
	return p.fileRecs[index]
}

// openZIPRawEntry 按需完成本地头校验并返回ZIP条目的原始未解压载荷流
// 入参: file ZIP条目, recIdx 物理校验槽位索引
// 返回: io.Reader 原始压缩载荷读取器, error 校验或打开错误
func (p *packageReader) openZIPRawEntry(file *zip.File, recIdx int32) (io.Reader, error) {
	if p == nil || p.zipState == nil || recIdx < 0 {
		return nil, fmt.Errorf("%w: zip entry state", ErrInvalid)
	}
	loc, ok, err := p.zipState.ensureSlot(recIdx)
	if err != nil {
		return nil, err
	}
	if !ok || loc.data < 0 || loc.end < loc.data || uint64(loc.end-loc.data) != file.CompressedSize64 {
		return nil, fmt.Errorf("%w: zip entry range", ErrInvalid)
	}
	if p.rawData != nil && loc.end <= int64(len(p.rawData)) {
		return bytes.NewReader(p.rawData[loc.data:loc.end]), nil
	}
	if p.input == nil {
		return nil, fmt.Errorf("%w: zip entry source", ErrInvalid)
	}
	return io.NewSectionReader(p.input, loc.data, loc.end-loc.data), nil
}

// openZIPEntryStream 按需完成本地头校验并返回带尺寸与CRC32校验的ZIP解压流
// 入参: file ZIP条目, recIdx 物理校验槽位索引
// 返回: io.ReadCloser 解压校验流, error 校验或打开错误
func (p *packageReader) openZIPEntryStream(file *zip.File, recIdx int32) (io.ReadCloser, error) {
	if file.Method != zip.Store && file.Method != zip.Deflate {
		return nil, zip.ErrAlgorithm
	}
	if p == nil || p.zipState == nil || recIdx < 0 {
		return nil, fmt.Errorf("%w: zip entry state", ErrInvalid)
	}
	loc, ok, err := p.zipState.ensureSlot(recIdx)
	if err != nil {
		return nil, err
	}
	if !ok || loc.data < 0 || loc.end < loc.data || uint64(loc.end-loc.data) != file.CompressedSize64 {
		return nil, fmt.Errorf("%w: zip entry range", ErrInvalid)
	}
	reader := &memoryPieceReader{file: file}
	if p.rawData != nil && loc.end <= int64(len(p.rawData)) {
		reader.raw.Reset(p.rawData[loc.data:loc.end])
		if file.Method == zip.Deflate {
			reader.flate = gfxgo.AcquireFlateReader(&reader.raw)
		}
		return reader, nil
	}
	if p.input == nil {
		return nil, fmt.Errorf("%w: zip entry source", ErrInvalid)
	}
	reader.src = io.NewSectionReader(p.input, loc.data, loc.end-loc.data)
	if file.Method == zip.Deflate {
		reader.flate = gfxgo.AcquireFlateReader(reader.src)
	}
	return reader, nil
}

// openZIPPieceReader 按需校验本地头后为流式分片读取构造基于内存或单次ReadAt的解压校验流，超大条目回退区间流式解压
// 入参: file ZIP条目, recIdx 物理校验槽位索引
// 返回: io.ReadCloser 分片解压流, error 校验、打开或读取错误
func (p *packageReader) openZIPPieceReader(file *zip.File, recIdx int32) (io.ReadCloser, error) {
	if file.Method != zip.Store && file.Method != zip.Deflate {
		return nil, zip.ErrAlgorithm
	}
	comp, holder, ok, err := p.loadZIPCompressedPayload(file, recIdx)
	if err != nil {
		return nil, err
	}
	if !ok {
		return p.openZIPEntryStream(file, recIdx)
	}
	reader := &memoryPieceReader{file: file, compHolder: holder}
	reader.raw.Reset(comp)
	if file.Method == zip.Deflate {
		reader.flate = gfxgo.AcquireFlateReader(&reader.raw)
	}
	return reader, nil
}

// readPackageZIPFileBounded 有界预分配并读取单个ZIP条目载荷，优先零拷贝内存视图或单次ReadAt并按需完成本地头校验
// 入参: ctx 取消Context, key 部件小写键, file ZIP条目, recIdx 物理校验槽位索引, limit 最大允许字节数
// 返回: []byte 完整条目载荷, error 限额、校验、读取或关闭错误
func (p *packageReader) readPackageZIPFileBounded(ctx context.Context, key string, file *zip.File, recIdx int32, limit int64) ([]byte, error) {
	if limit < 0 {
		return nil, fmt.Errorf("%w: part %q exceeds byte limit", ErrLimit, key)
	}
	hint := int(min(file.UncompressedSize64, uint64(limit), packageZIPMaxPrealloc))
	if file.Method == zip.Deflate && file.CompressedSize64 > 0 && file.UncompressedSize64 <= packageZIPFlateDirectMaxOut {
		hint = max(hint, 1) + packageZIPFlateDirectSlack
	}
	buf := make([]byte, 0, hint)
	data, err := p.appendPackageZIPFileBounded(key, file, recIdx, limit, buf)
	if err != nil {
		return nil, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return data, nil
}

// readPackageZIPFilePooled 借用可回收字节缓冲读取单个ZIP条目供短生命周期XML解析，调用方须在解析后归还缓冲句柄
// 入参: ctx 取消Context, key 部件小写键, file ZIP条目, recIdx 物理校验槽位索引, limit 最大允许字节数
// 返回: []byte 条目载荷视图, *[]byte 归还池句柄, error 限额、校验、读取或关闭错误
func (p *packageReader) readPackageZIPFilePooled(ctx context.Context, key string, file *zip.File, recIdx int32, limit int64) ([]byte, *[]byte, error) {
	if limit < 0 {
		return nil, nil, fmt.Errorf("%w: part %q exceeds byte limit", ErrLimit, key)
	}
	hint := int(min(file.UncompressedSize64, uint64(limit), packageZIPMaxPrealloc))
	if file.Method == zip.Deflate && file.CompressedSize64 > 0 && file.UncompressedSize64 <= packageZIPFlateDirectMaxOut {
		hint = max(hint, 1) + packageZIPFlateDirectSlack
	}
	var holder *[]byte
	if pooled := zipReadBufPool.Get(); pooled != nil {
		holder = pooled.(*[]byte)
	} else {
		holder = new([]byte)
	}
	buf := (*holder)[:0]
	if cap(buf) < hint {
		buf = make([]byte, 0, hint)
	}
	data, err := p.appendPackageZIPFileBounded(key, file, recIdx, limit, buf)
	if err != nil {
		if cap(buf) <= packageZIPMaxPrealloc+packageZIPFlateDirectSlack {
			*holder = buf[:0]
			zipReadBufPool.Put(holder)
		}
		return nil, nil, err
	}
	if err := checkContext(ctx); err != nil {
		if cap(data) <= packageZIPMaxPrealloc+packageZIPFlateDirectSlack {
			*holder = data[:0]
			zipReadBufPool.Put(holder)
		}
		return nil, nil, err
	}
	if cap(data) <= packageZIPMaxPrealloc+packageZIPFlateDirectSlack {
		*holder = data[:0]
		return data, holder, nil
	}
	return data, nil, nil
}

// appendPackageZIPFileBounded 读取单个ZIP条目并追加到目标切片，优先走单次ReadAt内存高速直解并严格校验本地头、尺寸、预算与CRC32
// 入参: key 部件小写键, file ZIP条目, recIdx 物理校验槽位索引, remaining 当前剩余允许字节数, dst 目标切片
// 返回: []byte 追加后的切片, error 限额、校验、读取或关闭错误
func (p *packageReader) appendPackageZIPFileBounded(key string, file *zip.File, recIdx int32, remaining int64, dst []byte) ([]byte, error) {
	comp, holder, direct, err := p.loadZIPCompressedPayload(file, recIdx)
	if err != nil {
		return nil, err
	}
	if direct {
		if holder != nil {
			defer releaseZIPCompBuf(holder)
		}
		return appendZIPPayloadMemoryBounded(key, file, comp, remaining, dst)
	}
	stream, err := p.openZIPEntryStream(file, recIdx)
	if err != nil {
		return nil, &packageReadError{err: fmt.Errorf("%w: open %q: %w", ErrInvalid, file.Name, err)}
	}
	return appendPackageZIPFileStreamBounded(key, file, stream, remaining, dst)
}

// partSize 返回内存部件或交错ZIP部件的解压尺寸，供读取前预算检查使用
// 入参: key 已规范化的小写索引键
// 返回: uint64 声明或实际数据长度, error 缺失或尺寸溢出错误
func (p *packageReader) partSize(key string) (uint64, error) {
	entry, exists := p.parts[key]
	if !exists {
		if p.missing != nil {
			p.missing(key)
		}
		return 0, fmt.Errorf("%w: part %q: %w", ErrNotFound, key, fs.ErrNotExist)
	}
	if entry.hasData {
		return uint64(len(entry.data)), nil
	}
	if entry.single != nil {
		return entry.single.UncompressedSize64, nil
	}
	var size uint64
	for _, file := range entry.pieces {
		if file.UncompressedSize64 > ^uint64(0)-size {
			return 0, fmt.Errorf("%w: part size overflow", ErrLimit)
		}
		size += file.UncompressedSize64
	}
	return size, nil
}

// contentType 获取已存在部件的内容类型，Override优先于Default，名称按ASCII不区分大小写
// 入参: name 部件的包根URI
// 返回: string 内容类型, error 错误信息
func (p *packageReader) contentType(name string) (string, error) {
	_, key, err := p.resolveCanonicalKey(name)
	if err != nil {
		return "", err
	}
	if _, ok := p.parts[key]; !ok {
		if p.missing != nil {
			p.missing(key)
		}
		return "", fmt.Errorf("%w: part %q: %w", ErrNotFound, key, fs.ErrNotExist)
	}
	value := p.declaredContentTypeKey(key)
	if value == "" {
		return "", fmt.Errorf("%w: no content type for %q", ErrInvalid, name)
	}
	if opcRelationshipName(key) {
		if !strings.EqualFold(value, opcRelsType) {
			return "", fmt.Errorf("%w: incorrect relationship content type for %q", ErrInvalid, name)
		}
		return opcRelsType, nil
	}
	return value, nil
}

// declaredContentType 查询规范部件名的类型声明，未命中Override或Default时返回空字符串
// 入参: name 规范部件URI
// 返回: string 声明媒体类型，无声明时为空
func (p *packageReader) declaredContentType(name string) string {
	n := len(name)
	if n > 0 && n <= 256 {
		var buf [256]byte
		hasUpper := false
		for i := range n {
			c := name[i]
			if c >= 'A' && c <= 'Z' {
				buf[i] = c + ('a' - 'A')
				hasUpper = true
			} else {
				buf[i] = c
			}
		}
		if !hasUpper {
			return p.declaredContentTypeKey(name)
		}
		if entry, ok := p.parts[string(buf[:n])]; ok && entry.lower != "" {
			return p.declaredContentTypeKey(entry.lower)
		}
		return p.declaredContentTypeKey(string(buf[:n]))
	}
	return p.declaredContentTypeKey(strings.ToLower(name))
}

// declaredContentTypeKey 按已规范化小写部件键查询Override或Default媒体类型声明
// 入参: key 小写部件键
// 返回: string 声明媒体类型，无声明时为空
func (p *packageReader) declaredContentTypeKey(key string) string {
	value := p.overrides[key]
	if value == "" {
		base := key[strings.LastIndexByte(key, '/')+1:]
		if dot := strings.LastIndexByte(base, '.'); dot >= 0 {
			value = p.defaults[base[dot+1:]]
		}
	}
	return value
}

// isSkippedUntypedPart 判断在非标准恢复模式下是否应跳过无声明ContentType的孤立部件或其附属关系部件
// 入参: name 规范部件URI, warning 是否启用非标准恢复
// 返回: bool 是否应作为未引用无类型孤立部件跳过
func (p *packageReader) isSkippedUntypedPart(name string, warning bool) bool {
	if !warning || strings.EqualFold(name, opcTypesName) {
		return false
	}
	if p.declaredContentType(name) == "" {
		return true
	}
	if opcRelationshipName(name) {
		source := relationshipSource(name)
		if source != "/" {
			if entry, exists := p.parts[strings.ToLower(source)]; exists && p.declaredContentType(entry.name) == "" {
				return true
			}
		}
	}
	return false
}

// parseContentTypes 解析OPC内容类型索引，检查命名空间、属性及重复定义
// 入参: data 内容类型XML
// 返回: error 错误信息
func (p *packageReader) parseContentTypes(data []byte) error {
	return p.parseContentTypesContext(nil, data)
}

// parseContentTypesContext 在取消检查下解析OPC内容类型索引，检查命名空间、属性及重复定义
// 入参: ctx 取消Context, data 内容类型XML
// 返回: error 错误信息
func (p *packageReader) parseContentTypesContext(ctx context.Context, data []byte) error {
	count := 0
	err := opcMetadataContext(ctx, data, p.limits, opcTypesNS, "Types", func(element xml.StartElement, attrs map[string]string) error {
		if err := checkContext(ctx); err != nil {
			return err
		}
		if _, _, err := p.registerContentTypeElement(element, attrs); err != nil {
			return err
		}
		count++
		return nil
	})
	if err == nil && count == 0 {
		return fmt.Errorf("%w: empty content types stream", ErrInvalid)
	}
	return err
}

// registerContentTypeElement 校验并登记单条Default或Override内容类型声明，供全量及交错流式解析共用
// 入参: element 已过滤元素, attrs 无命名空间属性映射
// 返回: string 命中的规范部件键（仅Override非空）, string 声明媒体类型, error 属性、MIME、扩展名或重复定义错误
func (p *packageReader) registerContentTypeElement(element xml.StartElement, attrs map[string]string) (string, string, error) {
	if err := opcAttributes(attrs, "ContentType", "Extension", "PartName"); err != nil {
		return "", "", err
	}
	value := attrs["ContentType"]
	mediaType, parameters, err := mime.ParseMediaType(value)
	baseMedia, _, hasParams := strings.Cut(value, ";")
	if err != nil || !strings.Contains(mediaType, "/") || strings.ContainsAny(value, "\r\n\t") || strings.TrimSpace(value) != value || strings.ContainsAny(strings.TrimRight(baseMedia, " "), " ") || hasParams && strings.Count(value, ";") != len(parameters) {
		return "", "", fmt.Errorf("%w: invalid content type %q", ErrInvalid, value)
	}
	if len(parameters) != 0 && opcSpecificContentType(mediaType) {
		return "", "", fmt.Errorf("%w: parameters on package-specific content type %q", ErrInvalid, value)
	}
	switch element.Name.Local {
	case "Default":
		ext := attrs["Extension"]
		if len(attrs) != 2 || ext == "" {
			return "", "", fmt.Errorf("%w: invalid Default attributes", ErrInvalid)
		}
		normalized, ok := opcNormalizeExtension(ext)
		if !ok {
			return "", "", fmt.Errorf("%w: invalid extension %q", ErrInvalid, ext)
		}
		key := strings.ToLower(normalized)
		if _, exists := p.defaults[key]; exists {
			return "", "", fmt.Errorf("%w: duplicate content type default %q", ErrInvalid, ext)
		}
		p.defaults[key] = value
		return "", value, nil
	case "Override":
		name, err := opcPartName(attrs["PartName"])
		if err != nil || len(attrs) != 2 {
			return "", "", fmt.Errorf("%w: invalid Override part name or attributes", ErrInvalid)
		}
		key := strings.ToLower(name)
		if _, exists := p.overrides[key]; exists {
			return "", "", fmt.Errorf("%w: duplicate content type override %q", ErrInvalid, name)
		}
		p.overrides[key] = value
		return key, value, nil
	default:
		return "", "", fmt.Errorf("%w: unexpected content type element %q", ErrInvalid, element.Name.Local)
	}
}

// relationships 获取指定源的OPC关系，外部目标仅保留元数据，不访问网络或文件系统
// 入参: source 源部件的包根URI，包级关系使用/
// 返回: []Relationship 关系列表，无关系部件时为空, error 错误信息
func (p *packageReader) relationships(source string) ([]Relationship, error) {
	return p.relationshipsContext(nil, source)
}

// canUseMetaCache 判断当前包视图是否处于无钩子、无覆写且全部相关限额与基线严格一致的纯不可变只读状态
// 返回: bool 是否允许读写共享并发元数据缓存
func (p *packageReader) canUseMetaCache() bool {
	return p != nil && p.metaCache != nil && p.relation == nil && p.beforeRead == nil && p.open == nil && p.missing == nil && p.warning == nil && !p.memory && p.limits.MaxMetadataBytes == p.baseLimits.MaxMetadataBytes && p.limits.MaxPartBytes == p.baseLimits.MaxPartBytes && p.limits.MaxPackageBytes == p.baseLimits.MaxPackageBytes && p.limits.MaxXMLNodes == p.baseLimits.MaxXMLNodes && p.limits.MaxXMLDepth == p.baseLimits.MaxXMLDepth && p.limits.MaxXMLBindings == p.baseLimits.MaxXMLBindings
}

// relationshipsContext 在取消检查下获取指定源的OPC关系副本，优先命中并发只读缓存
// 入参: ctx 取消Context, source 源部件的包根URI，包级关系使用/
// 返回: []Relationship 独立关系列表，无关系部件时为空, error 错误信息
func (p *packageReader) relationshipsContext(ctx context.Context, source string) ([]Relationship, error) {
	items, err := p.relationshipsReadOnlyContext(ctx, source)
	if err != nil || len(items) == 0 {
		return items, err
	}
	return slices.Clone(items), nil
}

// relationshipsReadOnlyContext 在取消检查下获取指定源的只读OPC关系视图，优先命中并发只读缓存，调用方不得修改返回切片
// 入参: ctx 取消Context, source 源部件的包根URI，包级关系使用/
// 返回: []Relationship 只读关系列表，无关系部件时为空, error 错误信息
func (p *packageReader) relationshipsReadOnlyContext(ctx context.Context, source string) ([]Relationship, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	name := "/_rels/.rels"
	sourceKey := "/"
	if source != "/" {
		canonical, key, err := p.resolveCanonicalKey(source)
		if err != nil {
			return nil, err
		}
		if opcRelationshipName(canonical) {
			return nil, fmt.Errorf("%w: relationships cannot originate from a relationships part", ErrInvalid)
		}
		source = canonical
		sourceKey = key
	}
	if p.relation != nil {
		if items, handled, err := p.relation(source); handled || err != nil {
			return items, err
		}
	}
	if source != "/" {
		if _, ok := p.parts[sourceKey]; !ok {
			return nil, fmt.Errorf("%w: part %q: %w", ErrNotFound, sourceKey, fs.ErrNotExist)
		}
	}
	useCache := p.canUseMetaCache()
	if useCache {
		p.metaCache.relsMu.RLock()
		cached, hit := p.metaCache.rels[sourceKey]
		p.metaCache.relsMu.RUnlock()
		if hit {
			if cached.none {
				return nil, nil
			}
			return cached.items, nil
		}
	}
	if source != "/" {
		if p.warning != nil {
			if _, err := p.contentType(source); err != nil {
				return nil, err
			}
		}
		slash := strings.LastIndexByte(source, '/')
		name = source[:slash+1] + "_rels/" + source[slash+1:] + ".rels"
	}
	key := strings.ToLower(name)
	if _, ok := p.parts[key]; !ok {
		if p.missing != nil {
			p.missing(key)
		}
		if useCache {
			p.metaCache.relsMu.Lock()
			if p.metaCache.rels == nil {
				p.metaCache.rels = make(map[string]cachedRelationships, 16)
			}
			p.metaCache.rels[sourceKey] = cachedRelationships{none: true}
			p.metaCache.relsMu.Unlock()
		}
		return nil, nil
	}
	items, err := p.readRelationshipsContext(ctx, source, name)
	if err != nil {
		return nil, err
	}
	if useCache {
		p.metaCache.relsMu.Lock()
		if p.metaCache.rels == nil {
			p.metaCache.rels = make(map[string]cachedRelationships, 16)
		}
		p.metaCache.rels[sourceKey] = cachedRelationships{items: items}
		p.metaCache.relsMu.Unlock()
	}
	return items, nil
}

// readRelationships 共用完整关系部件解析，源存在性由普通读取器或临时关系后端验证
// 入参: source 已校验源URI, name 完整关系部件URI
// 返回: []Relationship 完整关系, error 读取、XML、结构或关系错误
func (p *packageReader) readRelationships(source, name string) ([]Relationship, error) {
	return p.readRelationshipsContext(nil, source, name)
}

// readRelationshipsContext 在取消检查下共用完整关系部件解析，优先走零反射快速关系解析器
// 入参: ctx 取消Context, source 已校验源URI, name 完整关系部件URI
// 返回: []Relationship 完整关系, error 读取、XML、结构或关系错误
func (p *packageReader) readRelationshipsContext(ctx context.Context, source, name string) ([]Relationship, error) {
	if p.warning != nil {
		if _, err := p.contentType(name); err != nil {
			return nil, err
		}
	}
	key := strings.ToLower(name)
	limit := min(p.limits.MaxPartBytes, p.limits.MaxMetadataBytes)
	var data []byte
	var holder *[]byte
	var err error
	if p.open == nil && p.cache == nil && p.beforeRead == nil && !p.memory {
		if entry, ok := p.parts[key]; ok && entry.single != nil && !entry.hasData && entry.single.UncompressedSize64 <= uint64(min(limit, p.limits.MaxPackageBytes)) && entry.single.UncompressedSize64 <= packageZIPMaxPrealloc {
			data, holder, err = p.readPackageZIPFilePooled(ctx, key, entry.single, entry.singleRec, min(limit, p.limits.MaxPackageBytes))
			if err != nil {
				return nil, err
			}
			defer releasePackageZIPReadBuf(holder)
		}
	}
	if data == nil {
		data, err = p.readItemsContext(ctx, key, limit)
		if err != nil {
			return nil, err
		}
	}
	if fastRels, handled, fastErr := parseFastRelationshipsContext(ctx, data, p.limits, source); handled {
		if fastErr != nil {
			return nil, fmt.Errorf("relationship part %q: %w", name, fastErr)
		}
		return fastRels, nil
	}
	var result []Relationship
	ids := make(map[string]bool)
	err = opcMetadataContext(ctx, data, p.limits, opcRelsNS, "Relationships", func(element xml.StartElement, attrs map[string]string) error {
		if err := checkContext(ctx); err != nil {
			return err
		}
		rel, err := parseRelationship(source, element, attrs, ids)
		if err != nil {
			return err
		}
		result = append(result, rel)
		return nil
	})
	if err != nil {
		return nil, fmt.Errorf("relationship part %q: %w", name, err)
	}
	return result, nil
}

// readXMLPart 从逻辑部件流解析XML树，远程字典复用有界缓存，调用方须保证包索引稳定
// 入参: name 部件URI, ctx 取消Context
// 返回: *xmlElement 完整根元素，失败为nil, error 部件、XML、CRC、预算或取消错误
func (p *packageReader) readXMLPart(name string, ctx context.Context) (*xmlElement, error) {
	canonical, key, err := p.resolveCanonicalKey(name)
	if err != nil {
		return nil, err
	}
	if p.cache != nil {
		media, err := p.contentType(canonical)
		if err != nil {
			return nil, err
		}
		if strings.EqualFold(opcMediaTypeBase(media), resourceDictionaryContentType) {
			data, err := p.readItemsContext(ctx, key, p.limits.MaxPartBytes)
			if err != nil {
				return nil, err
			}
			return decodeXMLContext(data, p.limits, ctx)
		}
	}
	root, err := p.readXMLPartLimits(canonical, ctx, p.limits, nil)
	if err == nil && p.cache != nil {
		p.cache.mark(key)
	}
	return root, err
}

// readXMLPartFlat 优先解析逻辑部件为全标量无指针扁平XML文档并移交池化ZIP读缓冲所有权，遇非快速路径自动回退xmlElement
// 入参: name 部件URI, ctx 取消Context, limits 本次解析上限
// 返回: *flatXMLDoc 无指针扁平文档（调用方须defer归还）, *xmlElement 回退路径根元素（二选一非nil）, error 部件、XML、CRC、预算或取消错误
func (p *packageReader) readXMLPartFlat(name string, ctx context.Context, limits Limits) (*flatXMLDoc, *xmlElement, error) {
	_, key, err := p.resolveCanonicalKey(name)
	if err != nil {
		return nil, nil, err
	}
	if p.beforeRead == nil && limits.MaxPartBytes > 0 && limits.MaxPackageBytes > 0 && limits.MaxXMLDepth > 0 && limits.MaxXMLNodes > 0 {
		entry, ok := p.parts[key]
		limit := min(limits.MaxPartBytes, p.limits.MaxPartBytes, limits.MaxPackageBytes, p.limits.MaxPackageBytes)
		if opcRelationshipName(entry.name) || key == opcTypesKey {
			limit = min(limit, p.limits.MaxMetadataBytes)
		}
		if ok && entry.hasData {
			if int64(len(entry.data)) > limit {
				return nil, nil, &PartError{Part: entry.name, Err: fmt.Errorf("%w: part stream bytes", ErrLimit)}
			}
			if doc, handled, derr := decodeXMLFlatContext(entry.data, limits, ctx); handled {
				return doc, nil, derr
			}
			root, derr := decodeXMLContext(entry.data, limits, ctx)
			return nil, root, derr
		}
		if p.cache != nil {
			if data, present := p.cache.get(key); present {
				if int64(len(data)) > limit {
					return nil, nil, &PartError{Part: entry.name, Err: fmt.Errorf("%w: part stream bytes", ErrLimit)}
				}
				if doc, handled, derr := decodeXMLFlatContext(data, limits, ctx); handled {
					return doc, nil, derr
				}
				root, derr := decodeXMLContext(data, limits, ctx)
				return nil, root, derr
			}
		} else if p.open == nil && ok && entry.single != nil && entry.single.UncompressedSize64 <= packageZIPMaxPrealloc && entry.single.UncompressedSize64 <= uint64(limit) {
			raw, okRaw, rawErr := p.rawStoreSlice(entry.single, entry.singleRec)
			if rawErr != nil {
				return nil, nil, rawErr
			}
			if okRaw {
				if crc32.ChecksumIEEE(raw) != entry.single.CRC32 {
					return nil, nil, &packageReadError{err: fmt.Errorf("%w: close %q: %w", ErrInvalid, entry.single.Name, zip.ErrChecksum)}
				}
				if doc, handled, derr := decodeXMLFlatContext(raw, limits, ctx); handled {
					return doc, nil, derr
				}
				root, derr := decodeXMLContext(raw, limits, ctx)
				return nil, root, derr
			}
			data, holder, readErr := p.readPackageZIPFilePooled(ctx, key, entry.single, entry.singleRec, limit)
			if readErr != nil {
				return nil, nil, readErr
			}
			if doc, handled, derr := decodeXMLFlatContext(data, limits, ctx); handled {
				if derr != nil {
					releasePackageZIPReadBuf(holder)
					return nil, nil, derr
				}
				doc.zipBufHolder = holder
				return doc, nil, nil
			}
			root, derr := decodeXMLContext(data, limits, ctx)
			releasePackageZIPReadBuf(holder)
			return nil, root, derr
		}
	}
	root, err := p.readXMLPartLimits(name, ctx, limits, nil)
	return nil, root, err
}

// readXMLPartLimits 通过独立流按调用方的只读上限解析XML，不填充共享字节缓存
// 入参: name 部件URI, ctx 取消Context, limits 本次解析上限, visit 可选词元访问器
// 返回: *xmlElement 完整根元素，失败为nil, error 部件、XML、CRC、预算或取消错误
func (p *packageReader) readXMLPartLimits(name string, ctx context.Context, limits Limits, visit xmlTokenSpanVisitor) (*xmlElement, error) {
	_, key, err := p.resolveCanonicalKey(name)
	if err != nil {
		return nil, err
	}
	if visit == nil && p.beforeRead == nil && limits.MaxPartBytes > 0 && limits.MaxPackageBytes > 0 && limits.MaxXMLDepth > 0 && limits.MaxXMLNodes > 0 {
		entry, ok := p.parts[key]
		limit := min(limits.MaxPartBytes, p.limits.MaxPartBytes, limits.MaxPackageBytes, p.limits.MaxPackageBytes)
		if opcRelationshipName(entry.name) || key == opcTypesKey {
			limit = min(limit, p.limits.MaxMetadataBytes)
		}
		if ok && entry.hasData {
			if int64(len(entry.data)) > limit {
				return nil, &PartError{Part: entry.name, Err: fmt.Errorf("%w: part stream bytes", ErrLimit)}
			}
			return decodeXMLContext(entry.data, limits, ctx)
		}
		if p.cache != nil {
			if data, present := p.cache.get(key); present {
				if int64(len(data)) > limit {
					return nil, &PartError{Part: entry.name, Err: fmt.Errorf("%w: part stream bytes", ErrLimit)}
				}
				return decodeXMLContext(data, limits, ctx)
			}
		} else if p.open == nil && ok && entry.single != nil && entry.single.UncompressedSize64 <= packageZIPMaxPrealloc && entry.single.UncompressedSize64 <= uint64(limit) {
			data, holder, readErr := p.readPackageZIPFilePooled(ctx, key, entry.single, entry.singleRec, limit)
			if readErr != nil {
				return nil, readErr
			}
			defer releasePackageZIPReadBuf(holder)
			return decodeXMLContext(data, limits, ctx)
		}
	}
	input, err := p.openPartStream(ctx, key, PartReadOptions{MaxBytes: limits.MaxPartBytes})
	if err != nil {
		return nil, err
	}
	root, err := decodeXMLReader(input, limits, ctx, visit)
	closeErr := input.Close()
	if err != nil {
		return nil, err
	}
	if closeErr != nil {
		return nil, closeErr
	}
	return root, nil
}

// openPartStream 校验声明尺寸、按需完成本地头校验及读取预算后建立惰性流，调用方须保证包索引不可变
// 入参: ctx 取消Context, key 规范化部件键, options 字节上限参数
// 返回: *partStream 独立流, error 部件、校验、预算或取消错误
func (p *packageReader) openPartStream(ctx context.Context, key string, options PartReadOptions) (*partStream, error) {
	if options.MaxBytes < 1 {
		return nil, fmt.Errorf("%w: part stream byte limit", ErrInvalid)
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	size, err := p.partSize(key)
	if err != nil {
		return nil, err
	}
	entry := p.parts[key]
	limit := min(options.MaxBytes, p.limits.MaxPartBytes, p.limits.MaxPackageBytes)
	if opcRelationshipName(entry.name) || key == opcTypesKey {
		limit = min(limit, p.limits.MaxMetadataBytes)
	}
	if p.beforeRead != nil {
		allowed, err := p.beforeRead(key, size, limit)
		if err != nil {
			return nil, err
		}
		if allowed < 0 {
			return nil, fmt.Errorf("%w: part stream read allowance", ErrLimit)
		}
		limit = min(limit, allowed)
	}
	if size > uint64(limit) {
		return nil, &PartError{Part: entry.name, Err: fmt.Errorf("%w: part stream bytes", ErrLimit)}
	}
	stream := &partStream{pkg: p, key: key, context: ctx, partBytes: size}
	if entry.hasData {
		stream.memory = bytes.NewReader(entry.data)
	} else if p.cache != nil {
		if data, present := p.cache.get(key); present {
			stream.memory = bytes.NewReader(data)
		}
	}
	if stream.memory == nil && p.open != nil {
		stream.input, err = p.open(key)
		if err != nil {
			return nil, &packageReadError{err: err}
		}
		stream.logical = true
	} else if stream.memory == nil {
		if err := p.ensurePartZIPLocals(ctx, entry); err != nil {
			return nil, err
		}
		if entry.single != nil {
			raw, okRaw, rawErr := p.rawStoreSlice(entry.single, entry.singleRec)
			if rawErr != nil {
				return nil, rawErr
			}
			if okRaw && crc32.ChecksumIEEE(raw) == entry.single.CRC32 {
				stream.memory = bytes.NewReader(raw)
			}
		}
	}
	return stream, nil
}

// rawStoreSlice 按需校验本地头与边界后返回内存中无压缩ZIP条目的零拷贝原始字节切片
// 入参: file 单部件ZIP条目, recIdx 物理校验槽位索引
// 返回: []byte 原始字节切片, bool 是否满足无压缩边界条件, error 校验或读取错误
func (p *packageReader) rawStoreSlice(file *zip.File, recIdx int32) ([]byte, bool, error) {
	if p.rawData == nil || file == nil || file.Method != zip.Store || p.zipState == nil || recIdx < 0 {
		return nil, false, nil
	}
	loc, ok, err := p.zipState.ensureSlot(recIdx)
	if err != nil {
		return nil, false, err
	}
	if !ok || loc.data < 0 || loc.end < loc.data || loc.end > int64(len(p.rawData)) || uint64(loc.end-loc.data) != file.CompressedSize64 || file.CompressedSize64 != file.UncompressedSize64 {
		return nil, false, nil
	}
	return p.rawData[loc.data:loc.end], true, nil
}

// Read 从内存压缩载荷中读取解压数据并增量累加CRC32，读至EOF时严格核对尺寸与校验和
// 入参: dst 目标输出缓冲
// 返回: int 实际读取字节数, error 解压、尺寸、校验和或EOF错误
func (m *memoryPieceReader) Read(dst []byte) (int, error) {
	if m.closed {
		return 0, io.EOF
	}
	var n int
	var err error
	if m.flate != nil {
		n, err = m.flate.Read(dst)
	} else if m.src != nil {
		n, err = m.src.Read(dst)
	} else {
		n, err = m.raw.Read(dst)
	}
	if n > 0 {
		m.crc = crc32.Update(m.crc, crc32.IEEETable, dst[:n])
		m.readBytes += uint64(n)
	}
	if err == io.EOF {
		if m.readBytes != m.file.UncompressedSize64 {
			return n, io.ErrUnexpectedEOF
		}
		if m.crc != m.file.CRC32 {
			return n, zip.ErrChecksum
		}
	}
	return n, err
}

// Close 归还池化解压器与压缩载荷缓冲，重复关闭无副作用
// 返回: error 关闭错误
func (m *memoryPieceReader) Close() error {
	if m.closed {
		return nil
	}
	m.closed = true
	var err error
	if m.flate != nil {
		err = m.flate.Close()
		gfxgo.ReleaseFlateReader(m.flate)
		m.flate = nil
	}
	if m.compHolder != nil {
		releaseZIPCompBuf(m.compHolder)
		m.compHolder = nil
	}
	m.raw.Reset(nil)
	return err
}

// close 归还顺序窗口借用的池化缓冲并解除底层切片引用
func (r *packageZIPWindowReader) close() {
	if r.holder != nil {
		releasePackageZIPWindow(r.holder)
		r.holder = nil
	}
	r.buf = nil
	r.valid = 0
}

// resetBound 切换窗口读取边界并重置已缓存区间，复用既有池化缓冲避免重复借还
// 入参: end 新的绝对偏移上界
func (r *packageZIPWindowReader) resetBound(end int64) {
	r.end = end
	r.base = 0
	r.valid = 0
}

// ensureBuf 确保窗口缓冲具备至少want字节容量，首次按需从128KB对象池借用
// 入参: want 所需容量
func (r *packageZIPWindowReader) ensureBuf(want int) {
	if r.buf == nil && want <= packageZIPWindowBytes {
		r.buf, r.holder = acquirePackageZIPWindow()
	}
	if cap(r.buf) < want {
		if r.holder != nil {
			releasePackageZIPWindow(r.holder)
			r.holder = nil
		}
		r.buf = make([]byte, want)
	}
}

// has 判断给定字节范围是否已命中当前缓存窗口或零拷贝原始切片
// 入参: offset 绝对偏移, length 所需字节数
// 返回: bool 是否可直接零IO切片命中
func (r *packageZIPWindowReader) has(offset int64, length int64) bool {
	if length <= 0 {
		return true
	}
	if r.raw != nil && offset >= 0 && offset+length <= int64(len(r.raw)) {
		return true
	}
	return r.valid > 0 && offset >= r.base && offset+length <= r.base+int64(r.valid)
}

// slice 返回中央目录指定位置与长度的只读视图，优先零拷贝原始切片，否则使用池化128KB窗口顺序批量预读
// 入参: offset 绝对偏移, length 所需字节数
// 返回: []byte 只读数据切片, error 边界、短读或输入错误
func (r *packageZIPWindowReader) slice(offset int64, length int) ([]byte, error) {
	if offset < 0 || offset > r.end || int64(length) > r.end-offset {
		return nil, fmt.Errorf("%w: ZIP structural range", ErrInvalid)
	}
	if length == 0 {
		return nil, nil
	}
	if r.raw != nil && offset+int64(length) <= int64(len(r.raw)) {
		return r.raw[offset : offset+int64(length)], nil
	}
	if r.valid > 0 && offset >= r.base && offset+int64(length) <= r.base+int64(r.valid) {
		rel := int(offset - r.base)
		return r.buf[rel : rel+length], nil
	}
	want := int(min(r.end-offset, int64(max(packageZIPWindowBytes, length))))
	r.ensureBuf(want)
	r.buf = r.buf[:want]
	if err := readPackageZIPAt(r.input, r.end, offset, r.buf); err != nil {
		return nil, err
	}
	r.base = offset
	r.valid = want
	return r.buf[:length], nil
}

// peekCoalesced 在边界内按合并顺序窗口批量预读指定偏移数据，跨条目预读遇底层错误时自动回退至最小需求精确读取
// 入参: offset 绝对偏移, minNeed 最低必需字节数, spanEnd 合并顺序预读建议终点
// 返回: []byte 至少包含minNeed字节的只读数据视图, error 边界、短读或输入错误
func (r *packageZIPWindowReader) peekCoalesced(offset int64, minNeed int, spanEnd int64) ([]byte, error) {
	if offset < 0 || offset > r.end || int64(minNeed) > r.end-offset {
		return nil, fmt.Errorf("%w: ZIP structural range", ErrInvalid)
	}
	if minNeed == 0 {
		return nil, nil
	}
	if r.raw != nil && offset+int64(minNeed) <= int64(len(r.raw)) {
		rawEnd := min(r.end, int64(len(r.raw)))
		return r.raw[offset:rawEnd], nil
	}
	if r.valid > 0 && offset >= r.base && offset+int64(minNeed) <= r.base+int64(r.valid) {
		rel := int(offset - r.base)
		return r.buf[rel:r.valid], nil
	}
	targetEnd := min(r.end, max(offset+int64(minNeed), spanEnd))
	want := int(min(targetEnd-offset, int64(max(packageZIPWindowBytes, minNeed))))
	r.ensureBuf(want)
	r.valid = 0
	dst := r.buf[:want]
	n, readErr := r.input.ReadAt(dst, offset)
	if n >= minNeed && (readErr == nil || readErr == io.EOF) {
		r.base = offset
		r.valid = n
		return dst[:n], nil
	}
	if want > minNeed {
		exact := r.buf[:minNeed]
		n2, err2 := r.input.ReadAt(exact, offset)
		if n2 < minNeed {
			if err2 == nil {
				err2 = io.ErrUnexpectedEOF
			}
			return nil, &packageReadError{err: fmt.Errorf("%w: ZIP structural read: %w", ErrInvalid, err2)}
		}
		if err2 != nil && err2 != io.EOF {
			return nil, &packageReadError{err: err2}
		}
		r.base = offset
		r.valid = n2
		return exact[:n2], nil
	}
	if n < minNeed {
		if readErr == nil {
			readErr = io.ErrUnexpectedEOF
		}
		return nil, &packageReadError{err: fmt.Errorf("%w: ZIP structural read: %w", ErrInvalid, readErr)}
	}
	return nil, &packageReadError{err: readErr}
}

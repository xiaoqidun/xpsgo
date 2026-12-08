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
	"archive/zip"
	"bytes"
	"compress/flate"
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"hash/crc32"
	"io"
	"maps"
	"math"
	"slices"
	"strconv"
	"strings"
	"time"
	"unicode/utf8"
)

const (
	// CompressionOriginal 表示写出时保留原有压缩载荷与方式
	CompressionOriginal Compression = iota
	// CompressionStore 表示写出时采用无压缩直接存储
	CompressionStore
	// CompressionDeflate 表示写出时统一使用Deflate重新压缩
	CompressionDeflate
	// CompressionOptimize 表示写出时尝试无损压缩并在体积更小时采用
	CompressionOptimize
)

// compressionBufferLimit 定义写出压缩候选缓冲的内存上限
const compressionBufferLimit = 8 << 20

// interleaveActiveParts 定义交错写出时同时活跃的逻辑部件并发窗口大小
const interleaveActiveParts = 16

// errCompressionBuffer 表示候选压缩载荷达到内存预算，调用方回退采用原始载荷
var errCompressionBuffer = errors.New("compression buffer limit exceeded")

// Compression 选择保留原压缩数据、直接存储、重新Deflate或无损优化，不改变逻辑部件内容
type Compression uint8

// WriteOptions 设置整包写出压缩方式、字体子集化、紧凑字形重映射、交错分片、普通部件顺序及输出字节上限
// 零值保留原压缩数据（内存包沿用导入方法或Deflate），Optimize仅在候选更小时替换，SubsetFonts与CompactFontGIDs仅作用于Package写出
// InterleaveBytes非零时按至多8MiB分片并按元数据优先与PartOrder轮转写出，MaxBytes零值沿用包上限
type WriteOptions struct {
	Compression     Compression
	SubsetFonts     bool
	CompactFontGIDs bool
	InterleaveBytes int64
	PartOrder       []string
	MaxBytes        int64
}

// packageOutput 记录实际写出的字节并约束输出预算，不接管调用方的Writer生命周期
type packageOutput struct {
	writer  io.Writer
	context context.Context
	limit   int64
	count   int64
}

// compressionBuffer 按需增长候选载荷缓冲，不接收超出预算的部分，供一次写出的条目复用
type compressionBuffer struct {
	bytes.Buffer
	limit int
}

// interleavePart 保存逻辑部件的分片输出状态，输入流仅在开始输出该部件时打开
type interleavePart struct {
	key       string
	header    zip.FileHeader
	remaining uint64
	index     int
	priority  int
	input     *partStream
	done      bool
}

// zipEntryWriter 提供已有ZIP条目写出逻辑需要的两个创建入口
type zipEntryWriter interface {
	CreateHeader(*zip.FileHeader) (io.Writer, error)
	CreateRaw(*zip.FileHeader) (io.Writer, error)
}

// zipMetadataWriter 封装标准库ZIP写出器，在创建与关闭阶段检查含ZIP64扩展的头元数据长度
type zipMetadataWriter struct {
	*zip.Writer
	headers []*zip.FileHeader
	context context.Context
}

// partNameRegistry 维护已占用部件名称及祖先路径引用计数，统一执行OPC M1.11派生路径冲突检测与回滚
type partNameRegistry struct {
	names   map[string]bool
	parents map[string]int
}

// String 返回压缩方式的可读名称
// 返回: string 压缩方式名称
func (c Compression) String() string {
	switch c {
	case CompressionOriginal:
		return "original"
	case CompressionStore:
		return "store"
	case CompressionDeflate:
		return "deflate"
	case CompressionOptimize:
		return "optimize"
	default:
		return "unknown"
	}
}

// DefaultWriteOptions 返回默认整包写出选项
// 返回: WriteOptions 写出选项
func DefaultWriteOptions() WriteOptions {
	return WriteOptions{Compression: CompressionOriginal, MaxBytes: DefaultLimits().MaxPackageBytes}
}

// WriteTo 将已打开文档写入输出流，保留原压缩数据与部件内容，不验证签名且不关闭输出流
// 入参: output 输出流
// 返回: int64 已写字节数, error 校验、读取或写出错误
func (r *Reader) WriteTo(output io.Writer) (int64, error) {
	return r.Write(context.Background(), output, nil)
}

// Write 校验全部物理条目的解压尺寸与CRC后写出整包，默认保留原顺序与未知部件，不验证内容或签名
// 指定InterleaveBytes时重新分片并移除目录条目，按OPC规则重建ZIP64记录，不关闭输出流
// 入参: ctx 取消Context，nil采用Background, output 输出流, options 写出参数，nil采用默认值
// 返回: int64 已写字节数，失败时可能已写入部分容器, error 校验、读取、资源、取消或写出错误
func (r *Reader) Write(ctx context.Context, output io.Writer, options *WriteOptions) (int64, error) {
	ctx = normalizeContext(ctx)
	if err := r.readLock(); err != nil {
		return 0, err
	}
	defer r.mu.RUnlock()
	configuration := WriteOptions{Compression: CompressionOriginal, MaxBytes: r.limits.MaxPackageBytes}
	if options != nil {
		configuration.Compression = options.Compression
		configuration.InterleaveBytes, configuration.PartOrder = options.InterleaveBytes, options.PartOrder
		if options.MaxBytes != 0 {
			configuration.MaxBytes = options.MaxBytes
		}
	}
	if output == nil || configuration.MaxBytes < 1 || configuration.Compression > CompressionOptimize || configuration.InterleaveBytes < 0 || configuration.InterleaveBytes > compressionBufferLimit || configuration.InterleaveBytes == 0 && len(configuration.PartOrder) != 0 {
		return 0, fmt.Errorf("%w: package write parameters", ErrInvalid)
	}
	if err := checkContext(ctx); err != nil {
		return 0, err
	}
	if configuration.InterleaveBytes != 0 {
		return r.writeInterleaved(ctx, output, configuration)
	}
	if r.pkg.data != nil {
		return r.writeMemory(ctx, output, configuration)
	}
	buffer := make([]byte, 32<<10)
	for _, file := range r.pkg.files {
		if _, err := writeEntryHeader(file, configuration.Compression); err != nil {
			return 0, err
		}
		if err := validateWriteEntry(file, buffer, ctx); err != nil {
			return 0, err
		}
	}
	counted := packageOutput{writer: output, context: ctx, limit: configuration.MaxBytes}
	archive := newZIPMetadataWriter(&counted, ctx)
	if err := archive.SetComment(r.pkg.comment); err != nil {
		return 0, err
	}
	var optimizer *flate.Writer
	var candidate compressionBuffer
	if configuration.Compression == CompressionOptimize {
		var err error
		optimizer, err = flate.NewWriter(io.Discard, flate.BestCompression)
		if err != nil {
			return 0, err
		}
		defer optimizer.Close()
	}
	for _, file := range r.pkg.files {
		if err := checkContext(ctx); err != nil {
			return counted.count, err
		}
		if file.FileInfo().IsDir() {
			continue
		}
		var err error
		if configuration.Compression == CompressionOriginal {
			err = copyWriteEntry(archive, file, buffer)
		} else if configuration.Compression == CompressionOptimize {
			err = optimizeWriteEntry(archive, file, buffer, ctx, optimizer, &candidate)
		} else {
			err = rewriteEntry(archive, file, configuration.Compression, buffer, ctx)
		}
		if err != nil {
			return counted.count, err
		}
	}
	return counted.count, archive.Close()
}

// writeEntryHeader 保留可传递的条目元数据，移除旧ZIP64字段，重压缩时不追加时间戳或沿用压缩级别标志
// 入参: file 原始条目, compression 输出压缩方式
// 返回: zip.FileHeader 独立条目头, error 扩展字段结构错误
func writeEntryHeader(file *zip.File, compression Compression) (zip.FileHeader, error) {
	header := file.FileHeader
	if err := validateZIPMetadata(len(header.Name), len(header.Extra), len(header.Comment)); err != nil {
		return zip.FileHeader{}, &PartError{Part: file.Name, Err: err}
	}
	header.Extra = nil
	hasTimestamp := false
	for extra := file.Extra; len(extra) != 0; {
		if len(extra) < 4 {
			return zip.FileHeader{}, fmt.Errorf("%w: ZIP entry %s has truncated extra field", ErrInvalid, file.Name)
		}
		length := 4 + int(binary.LittleEndian.Uint16(extra[2:4]))
		if length > len(extra) {
			return zip.FileHeader{}, fmt.Errorf("%w: ZIP entry %s has truncated extra data", ErrInvalid, file.Name)
		}
		tag := binary.LittleEndian.Uint16(extra[:2])
		if tag == 0x5455 {
			hasTimestamp = true
		}
		if tag != 1 {
			header.Extra = append(header.Extra, extra[:length]...)
		}
		extra = extra[length:]
	}
	if compression == CompressionStore || compression == CompressionDeflate {
		header.Modified = time.Time{}
		header.Flags &^= 6
	} else if hasTimestamp {
		header.Modified = time.Time{}
	}
	return header, nil
}

// copyWriteEntry 保留原始压缩载荷，同时使ZIP64记录适应新的容器偏移
// 入参: archive 输出ZIP, file 输入条目, buffer 复用缓冲区
// 返回: error 读取或输出错误
func copyWriteEntry(archive zipEntryWriter, file *zip.File, buffer []byte) error {
	header, err := writeEntryHeader(file, CompressionOriginal)
	if err != nil {
		return err
	}
	input, err := file.OpenRaw()
	if err != nil {
		return err
	}
	output, err := archive.CreateRaw(&header)
	if err != nil {
		return err
	}
	_, err = io.CopyBuffer(output, input, buffer)
	return err
}

// Write 约束一次底层输出，保留短写和原始错误，计数始终反映调用方实际接收的字节
// 入参: data 待写数据
// 返回: int 已接收字节数, error 输出、取消或预算错误
func (w *packageOutput) Write(data []byte) (int, error) {
	if err := checkContext(w.context); err != nil {
		return 0, err
	}
	if int64(len(data)) > w.limit-w.count {
		return 0, fmt.Errorf("%w: package output byte budget", ErrLimit)
	}
	n, err := w.writer.Write(data)
	if n < 0 || n > len(data) {
		return 0, fmt.Errorf("%w: output writer returned invalid byte count", ErrInvalid)
	}
	w.count += int64(n)
	if n < len(data) && err == nil {
		err = io.ErrShortWrite
	}
	return n, err
}

// validateWriteEntry 在任何输出前完整检查物理条目，不依赖曾读取的固定布局页面或中央目录声明尺寸
// 入参: file ZIP条目, buffer 复用缓冲区, ctx 取消Context
// 返回: error 解压、CRC、尺寸或取消错误
func validateWriteEntry(file *zip.File, buffer []byte, ctx context.Context) error {
	reader, err := file.Open()
	if err != nil {
		return fmt.Errorf("%w: ZIP entry %s: %w", ErrInvalid, file.Name, err)
	}
	var count uint64
	for {
		if err := checkContext(ctx); err != nil {
			_ = reader.Close()
			return err
		}
		n, err := reader.Read(buffer)
		if uint64(n) > file.UncompressedSize64-count {
			_ = reader.Close()
			return fmt.Errorf("%w: ZIP entry %s exceeds declared size", ErrInvalid, file.Name)
		}
		count += uint64(n)
		if err != nil {
			closeErr := reader.Close()
			if err != io.EOF {
				return fmt.Errorf("%w: ZIP entry %s: %w", ErrInvalid, file.Name, err)
			}
			if closeErr != nil || count != file.UncompressedSize64 {
				return fmt.Errorf("%w: ZIP entry %s size or close", ErrInvalid, file.Name)
			}
			return nil
		}
		if n == 0 {
			_ = reader.Close()
			return fmt.Errorf("%w: ZIP entry %s: %w", ErrInvalid, file.Name, io.ErrNoProgress)
		}
	}
}

// isPrecompressedMediaExt 判断文件扩展名是否属于不可再压缩的已压缩图像媒体格式
// 入参: ext 不含前导点的扩展名
// 返回: bool 是否为已压缩媒体扩展名
func isPrecompressedMediaExt(ext string) bool {
	return strings.EqualFold(ext, "jpg") || strings.EqualFold(ext, "jpeg") || strings.EqualFold(ext, "png") || strings.EqualFold(ext, "wdp") || strings.EqualFold(ext, "jxr") || strings.EqualFold(ext, "hdp") || strings.EqualFold(ext, "hdphoto")
}

// isPrecompressedMediaEntry 判断ZIP条目名称（含OPC交错分片路径）是否对应已压缩图像媒体
// 入参: name ZIP物理条目路径
// 返回: bool 是否应直接采用Store存储
func isPrecompressedMediaEntry(name string) bool {
	if strings.HasSuffix(name, ".piece") {
		if idx := strings.LastIndex(name, "/["); idx > 0 {
			tail := name[idx+2 : len(name)-len(".piece")]
			tail = strings.TrimSuffix(tail, ".last")
			if len(tail) > 1 && tail[len(tail)-1] == ']' {
				digits := tail[:len(tail)-1]
				allDigit := true
				for i := range len(digits) {
					if digits[i] < '0' || digits[i] > '9' {
						allDigit = false
						break
					}
				}
				if allDigit {
					name = name[:idx]
				}
			}
		}
	}
	if slash := strings.LastIndexByte(name, '/'); slash >= 0 {
		name = name[slash+1:]
	}
	dot := strings.LastIndexByte(name, '.')
	if dot < 0 || dot == len(name)-1 {
		return false
	}
	return isPrecompressedMediaExt(name[dot+1:])
}

// rewriteEntry 重写单个物理条目的压缩封装，不拼接交错部件或修改内容字节
// 入参: archive 输出ZIP, file 输入条目, compression 压缩方式, buffer 复用缓冲区, ctx 取消Context
// 返回: error 读取、取消或输出错误
func rewriteEntry(archive zipEntryWriter, file *zip.File, compression Compression, buffer []byte, ctx context.Context) error {
	header, err := writeEntryHeader(file, compression)
	if err != nil {
		return err
	}
	header.Method = zip.Store
	if compression == CompressionDeflate && !isPrecompressedMediaEntry(file.Name) {
		header.Method = zip.Deflate
	}
	writer, err := archive.CreateHeader(&header)
	if err != nil {
		return err
	}
	reader, err := file.Open()
	if err != nil {
		return err
	}
	readErr := writeCompressionInput(writer, reader, buffer, ctx)
	closeErr := reader.Close()
	if readErr != nil {
		return readErr
	}
	return closeErr
}

// interleavePriorities 计算交错写出优先级，将流式前置元数据、签名、票据及文档目录部件置于普通部件之前
// 入参: ctx 取消Context
// 返回: map[string]int 优先级, error 部件类型、票据引用或取消错误
func (r *Reader) interleavePriorities(ctx context.Context) (map[string]int, error) {
	priority := map[string]int{strings.ToLower(opcTypesName): 7, "/_rels/.rels": 6}
	discardMedia := fixedContentType("discard-control")
	for key := range r.pkg.parts {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		if key == strings.ToLower(opcTypesName) || r.pkg.isSkippedUntypedPart(r.pkg.names[key], r.pkg.warning != nil) {
			continue
		}
		media, err := r.pkg.contentType(r.pkg.names[key])
		if err != nil {
			return nil, err
		}
		lower := strings.ToLower(media)
		if lower == discardMedia {
			priority[key] = max(priority[key], 5)
		} else if slices.Contains([]string{opcSignatureOriginType, opcSignatureType, opcCertificateType}, lower) {
			priority[key] = max(priority[key], 4)
			relKey := strings.ToLower(createdRelationshipPart(r.pkg.names[key]))
			priority[relKey] = max(priority[relKey], 4)
		}
	}
	rootRels, err := r.pkg.relationshipsContext(ctx, "/")
	if err != nil {
		return nil, err
	}
	target, err := discardControlTarget(rootRels, r.format)
	if err != nil {
		return nil, err
	}
	if target != "" {
		key := strings.ToLower(target)
		if _, exists := r.pkg.parts[key]; !exists {
			return nil, fmt.Errorf("%w: discard control part %q missing", ErrInvalid, target)
		}
		if _, err := r.pkg.contentType(target); err != nil {
			return nil, err
		}
		priority[key] = max(priority[key], 5)
	}
	seqKey := strings.ToLower(r.sequence)
	priority[seqKey] = max(priority[seqKey], 2)
	seqRelKey := strings.ToLower(createdRelationshipPart(r.sequence))
	priority[seqRelKey] = max(priority[seqRelKey], 2)
	owners := []string{r.sequence}
	for _, document := range r.documents {
		docKey := strings.ToLower(document.Part)
		priority[docKey] = max(priority[docKey], 1)
		docRelKey := strings.ToLower(createdRelationshipPart(document.Part))
		priority[docRelKey] = max(priority[docRelKey], 1)
		owners = append(owners, document.Part)
		for _, page := range document.Pages {
			owners = append(owners, page.Part)
		}
	}
	for _, owner := range owners {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		relations, err := r.pkg.relationshipsContext(ctx, owner)
		if err != nil {
			return nil, err
		}
		for _, relation := range relations {
			if relation.Type != formatNamespace(r.format)+"/printticket" {
				continue
			}
			if relation.TargetMode == TargetModeExternal {
				return nil, fmt.Errorf("%w: external interleaved PrintTicket", ErrInvalid)
			}
			target, err := resolvePart(owner, relation.Target)
			if err != nil {
				return nil, err
			}
			key := strings.ToLower(target)
			if _, exists := r.pkg.parts[key]; !exists {
				return nil, fmt.Errorf("%w: missing interleaved PrintTicket %s", ErrInvalid, target)
			}
			if _, err := r.pkg.contentType(target); err != nil {
				return nil, err
			}
			priority[key] = max(priority[key], 3)
		}
	}
	return priority, nil
}

// Write 将候选载荷写入有界缓冲，超过预算时保持已有数据并拒绝本次写入
// 入参: data 压缩数据
// 返回: int 接收字节数, error 缓冲预算错误
func (b *compressionBuffer) Write(data []byte) (int, error) {
	if len(data) > b.limit-b.Len() {
		return 0, errCompressionBuffer
	}
	if len(data) > b.Available() {
		needed := b.Len() + len(data)
		capacity := b.limit
		if b.Cap() <= b.limit/2 {
			capacity = max(needed, b.Cap()*2)
		}
		buffer := make([]byte, b.Len(), capacity)
		copy(buffer, b.Bytes())
		b.Buffer = *bytes.NewBuffer(buffer)
	}
	return b.Buffer.Write(data)
}

// reset 清空候选长度并更新载荷上限，保留本次写出已分配的缓冲容量
// 入参: limit 本条目的候选字节上限
func (b *compressionBuffer) reset(limit int) {
	b.Buffer.Reset()
	b.limit = limit
}

// optimizeWriteEntry 尝试最佳级别Deflate，仅在压缩载荷更小且未超缓冲上限时替换原载荷，已压缩媒体直接Store存储
// 入参: archive 输出ZIP, file 输入条目, buffer 读取缓冲区, ctx 取消Context, compressor 本次写出独占的压缩器, candidate 本次写出复用的候选缓冲
// 返回: error 读取、取消或写出错误
func optimizeWriteEntry(archive zipEntryWriter, file *zip.File, buffer []byte, ctx context.Context, compressor *flate.Writer, candidate *compressionBuffer) error {
	if isPrecompressedMediaEntry(file.Name) {
		if file.Method == zip.Store {
			return copyWriteEntry(archive, file, buffer)
		}
		return rewriteEntry(archive, file, CompressionStore, buffer, ctx)
	}
	limit := compressionBufferLimit
	if file.CompressedSize64 < uint64(limit) {
		limit = int(file.CompressedSize64)
	}
	if limit == 0 {
		return copyWriteEntry(archive, file, buffer)
	}
	candidate.reset(limit)
	compressor.Reset(candidate)
	input, err := file.Open()
	if err != nil {
		_ = compressor.Close()
		return err
	}
	copyErr := writeCompressionInput(compressor, input, buffer, ctx)
	closeInputErr := input.Close()
	closeOutputErr := compressor.Close()
	if closeInputErr != nil {
		return closeInputErr
	}
	if err := checkContext(ctx); err != nil {
		return err
	}
	if copyErr != nil && !errors.Is(copyErr, errCompressionBuffer) {
		return copyErr
	}
	if closeOutputErr != nil && !errors.Is(closeOutputErr, errCompressionBuffer) {
		return closeOutputErr
	}
	if copyErr != nil || closeOutputErr != nil || uint64(candidate.Len()) >= file.CompressedSize64 {
		return copyWriteEntry(archive, file, buffer)
	}
	header, err := writeEntryHeader(file, CompressionOriginal)
	if err != nil {
		return err
	}
	header.Method = zip.Deflate
	header.Flags &^= 0xe
	header.ReaderVersion = 20
	header.CreatorVersion = header.CreatorVersion&0xff00 | 20
	header.CompressedSize, header.CompressedSize64 = uint32(candidate.Len()), uint64(candidate.Len())
	output, err := archive.CreateRaw(&header)
	if err != nil {
		return err
	}
	_, err = io.CopyBuffer(output, bytes.NewReader(candidate.Bytes()), buffer)
	return err
}

// writeCompressionInput 逐块读取部件并检查取消，不让压缩器接管输入或输出的生命周期
// 入参: output 压缩器, input 部件流, buffer 复用缓冲区, ctx 取消Context
// 返回: error 读取、短写、取消或压缩错误
func writeCompressionInput(output io.Writer, input io.Reader, buffer []byte, ctx context.Context) error {
	for {
		if err := checkContext(ctx); err != nil {
			return err
		}
		n, readErr := input.Read(buffer)
		if n != 0 {
			written, err := output.Write(buffer[:n])
			if err != nil {
				return err
			}
			if written != n {
				return io.ErrShortWrite
			}
		}
		if readErr != nil {
			if readErr == io.EOF {
				return nil
			}
			return readErr
		}
		if n == 0 {
			return io.ErrNoProgress
		}
	}
}

// writeInterleaved 校验输入与分片计划后按有界窗口交错写出分片，复用首条目元数据与首片增长提示
// 入参: ctx 取消Context, output 输出流, options 已校验分片参数
// 返回: int64 实际写出字节数, error 输入、计划、压缩、取消或输出错误
func (r *Reader) writeInterleaved(ctx context.Context, output io.Writer, options WriteOptions) (int64, error) {
	plan, err := r.interleavePlan(ctx, options)
	if err != nil {
		return 0, err
	}
	buffer := make([]byte, 32<<10)
	for _, file := range r.pkg.files {
		if _, err := writeEntryHeader(file, CompressionDeflate); err != nil {
			return 0, err
		}
		if err := validateWriteEntry(file, buffer, ctx); err != nil {
			return 0, err
		}
	}
	var maximum uint64
	for _, part := range plan {
		maximum = max(maximum, min(uint64(options.InterleaveBytes), part.remaining))
	}
	payload := make([]byte, int(maximum))
	counted := packageOutput{writer: output, context: ctx, limit: options.MaxBytes}
	archive := newZIPMetadataWriter(&counted, ctx)
	if err := archive.SetComment(r.pkg.comment); err != nil {
		return 0, err
	}
	var compressor *flate.Writer
	if options.Compression == CompressionOptimize {
		compressor, err = flate.NewWriter(io.Discard, flate.BestCompression)
		if err != nil {
			return 0, err
		}
		defer compressor.Close()
	}
	defer func() {
		for _, part := range plan {
			if part.input != nil {
				_ = part.input.Close()
			}
		}
	}()
	var candidate compressionBuffer
	for start := 0; start < len(plan); {
		end := min(len(plan), start+interleaveActiveParts)
		if plan[start].priority != 0 {
			end = start + 1
		}
		remaining := end - start
		for remaining > 0 {
			for _, part := range plan[start:end] {
				if part.done {
					continue
				}
				if err := checkContext(ctx); err != nil {
					return counted.count, err
				}
				if part.input == nil {
					part.input, err = r.pkg.openPartStream(ctx, part.key, PartReadOptions{MaxBytes: r.limits.MaxPartBytes})
					if err != nil {
						return counted.count, err
					}
				}
				count := int(min(uint64(options.InterleaveBytes), part.remaining))
				if _, err := io.ReadFull(part.input, payload[:count]); err != nil {
					return counted.count, err
				}
				part.remaining -= uint64(count)
				last := part.remaining == 0
				if last {
					var extra [1]byte
					if n, err := part.input.Read(extra[:]); n != 0 || err != io.EOF {
						if err != nil && err != io.EOF {
							return counted.count, err
						}
						return counted.count, &PartError{Part: r.pkg.names[part.key], Err: fmt.Errorf("%w: interleaved source ending", ErrInvalid)}
					}
					if err := part.input.Close(); err != nil {
						return counted.count, err
					}
					part.input = nil
				}
				header := interleavePieceHeader(part, part.index, last)
				if err := writeZIPBufferEntry(ctx, archive, header, payload[:count], options.Compression, compressor, &candidate, buffer); err != nil {
					return counted.count, err
				}
				part.index++
				if last {
					part.done = true
					remaining--
				}
			}
		}
		start = end
	}
	return counted.count, archive.Close()
}

// interleavePlan 检查完整输出分片数及名称，再安排元数据优先级和调用方指定的普通部件顺序
// 入参: ctx 取消Context, options 分片大小及部件顺序参数
// 返回: []*interleavePart 独立输出状态, error 部件、名称、数量或取消错误
func (r *Reader) interleavePlan(ctx context.Context, options WriteOptions) ([]*interleavePart, error) {
	priority, err := r.interleavePriorities(ctx)
	if err != nil {
		return nil, err
	}
	if len(options.PartOrder) > r.limits.MaxPartCount {
		return nil, fmt.Errorf("%w: interleaved part order count", ErrLimit)
	}
	order := make(map[string]int)
	for index, name := range options.PartOrder {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		part, err := opcPartName(name)
		if err != nil {
			return nil, err
		}
		key := strings.ToLower(part)
		if _, exists := r.pkg.parts[key]; !exists {
			return nil, fmt.Errorf("%w: interleaved order part %s missing", ErrInvalid, part)
		}
		if key != strings.ToLower(opcTypesName) {
			if _, err := r.pkg.contentType(r.pkg.names[key]); err != nil {
				return nil, err
			}
		}
		if _, duplicate := order[key]; duplicate {
			return nil, fmt.Errorf("%w: interleaved order part %s repeated", ErrInvalid, part)
		}
		order[key] = index
	}
	var plan []*interleavePart
	var entries uint64
	for _, key := range slices.Sorted(maps.Keys(r.pkg.parts)) {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		if r.pkg.isSkippedUntypedPart(r.pkg.names[key], r.pkg.warning != nil) {
			continue
		}
		size, err := r.pkg.partSize(key)
		if err != nil {
			return nil, err
		}
		limit := min(r.limits.MaxPartBytes, r.limits.MaxPackageBytes)
		if opcRelationshipName(r.pkg.names[key]) || key == strings.ToLower(opcTypesName) {
			limit = min(limit, r.limits.MaxMetadataBytes)
		}
		if size > uint64(limit) {
			return nil, &PartError{Part: r.pkg.names[key], Err: fmt.Errorf("%w: interleaved logical part bytes", ErrLimit)}
		}
		count := uint64(1)
		if size != 0 {
			count += (size - 1) / uint64(options.InterleaveBytes)
		}
		maxEntries := uint64(streamMaxPhysicalEntries(r.limits.MaxPartCount))
		if count > maxEntries-entries {
			return nil, fmt.Errorf("%w: interleaved ZIP entry count", ErrLimit)
		}
		entries += count
		var first zip.FileHeader
		if r.pkg.data != nil {
			first = r.pkg.memoryItems(key)[0].header
		} else {
			first = r.pkg.parts[key][0].FileHeader
		}
		header, err := writeEntryHeader(&zip.File{FileHeader: first}, CompressionDeflate)
		if err != nil {
			return nil, err
		}
		header.Name = strings.TrimPrefix(r.pkg.names[key], "/")
		part := &interleavePart{key: key, header: header, remaining: size, priority: priority[key]}
		last := interleavePieceHeader(part, int(count-1), true)
		firstPiece := interleavePieceHeader(part, 0, count == 1)
		if err := validateZIPMetadata(len(firstPiece.Name), len(firstPiece.Extra), len(firstPiece.Comment)); err != nil {
			return nil, err
		}
		if err := validateZIPMetadata(len(last.Name), len(last.Extra), len(last.Comment)); err != nil {
			return nil, err
		}
		plan = append(plan, part)
	}
	slices.SortStableFunc(plan, func(a, b *interleavePart) int {
		if a.priority != b.priority {
			return b.priority - a.priority
		}
		left, first := order[a.key]
		right, second := order[b.key]
		if first != second {
			if first {
				return -1
			}
			return 1
		}
		if first && left != right {
			return left - right
		}
		return strings.Compare(a.key, b.key)
	})
	return plan, checkContext(ctx)
}

// interleavePieceHeader 为新分片构造名称，增长提示只保留在首片，不沿用旧尺寸和压缩标志
// 入参: part 部件状态, index 分片编号, last 是否末片
// 返回: zip.FileHeader 独立分片头
func interleavePieceHeader(part *interleavePart, index int, last bool) zip.FileHeader {
	header := part.header
	header.Name += "/[" + strconv.Itoa(index) + "]"
	if last {
		header.Name += ".last"
	}
	header.Name += ".piece"
	if index != 0 {
		header.Extra = nil
		for extra := part.header.Extra; len(extra) != 0; {
			size := int(binary.LittleEndian.Uint16(extra[2:4])) + 4
			if binary.LittleEndian.Uint16(extra) != 0xa220 {
				header.Extra = append(header.Extra, extra[:size]...)
			}
			extra = extra[size:]
		}
	}
	header.Flags &^= 0xe
	header.ReaderVersion = 20
	header.CreatorVersion = header.CreatorVersion&0xff00 | 20
	header.CompressedSize, header.UncompressedSize = 0, 0
	header.CompressedSize64, header.UncompressedSize64, header.CRC32 = 0, 0, 0
	return header
}

// writeMemory 写出内存包，保留未修改条目的元数据与分片，Original沿用导入压缩方法且新条目采用Deflate
// 入参: ctx 取消Context, output 输出流, options 已校验的写出选项
// 返回: int64 实际写出字节数, error 取消、压缩或输出错误
func (r *Reader) writeMemory(ctx context.Context, output io.Writer, options WriteOptions) (int64, error) {
	keys := make([]string, 0, len(r.pkg.data))
	for key := range r.pkg.data {
		keys = append(keys, key)
	}
	slices.Sort(keys)
	type memoryWriteItem struct {
		key    string
		header zip.FileHeader
		start  int
		end    int
	}
	planned := make([]memoryWriteItem, 0, len(keys))
	count := 0
	for _, key := range keys {
		if err := checkContext(ctx); err != nil {
			return 0, err
		}
		items := r.pkg.memoryItems(key)
		if len(items) > r.limits.MaxPartCount-count {
			return 0, fmt.Errorf("%w: output ZIP entry count", ErrLimit)
		}
		count += len(items)
		for _, item := range items {
			header, err := writeEntryHeader(&zip.File{FileHeader: item.header}, options.Compression)
			if err != nil {
				return 0, err
			}
			planned = append(planned, memoryWriteItem{key: key, header: header, start: item.start, end: item.end})
		}
	}
	counted := packageOutput{writer: output, context: ctx, limit: options.MaxBytes}
	archive := newZIPMetadataWriter(&counted, ctx)
	if err := archive.SetComment(r.pkg.comment); err != nil {
		return 0, err
	}
	buffer := make([]byte, 32<<10)
	var optimizer *flate.Writer
	var candidate compressionBuffer
	if options.Compression == CompressionOptimize {
		var err error
		optimizer, err = flate.NewWriter(io.Discard, flate.BestCompression)
		if err != nil {
			return 0, err
		}
		defer optimizer.Close()
	}
	for _, item := range planned {
		if err := checkContext(ctx); err != nil {
			return counted.count, err
		}
		data := r.pkg.data[item.key][item.start:item.end]
		if err := writeZIPBufferEntry(ctx, archive, item.header, data, options.Compression, optimizer, &candidate, buffer); err != nil {
			return counted.count, err
		}
	}
	return counted.count, archive.Close()
}

// memoryItems 为未修改部件沿用原物理条目，修改后的部件以完整条目写出
// 入参: key 内存部件索引
// 返回: []packageItem 输出条目及数据范围
func (p *packageReader) memoryItems(key string) []packageItem {
	data := p.data[key]
	old, exists := p.original[key]
	if exists && old.name == p.names[key] && len(old.items) != 0 && bytes.Equal(old.data, data) {
		return old.items
	}
	header := zip.FileHeader{Name: strings.TrimPrefix(p.names[key], "/"), Method: zip.Deflate}
	if exists && len(old.items) == 1 {
		header = old.items[0].header
		header.Name = strings.TrimPrefix(p.names[key], "/")
	}
	return []packageItem{{header: header, end: len(data)}}
}

// newZIPMetadataWriter 为包输出建立元数据校验入口，不接管输出流生命周期
// 入参: output 输出流, ctx 取消Context
// 返回: *zipMetadataWriter 使用标准库压缩和目录生成的写出器
func newZIPMetadataWriter(output io.Writer, ctx context.Context) *zipMetadataWriter {
	return &zipMetadataWriter{Writer: zip.NewWriter(output), context: ctx}
}

// CreateHeader 检查自动时间戳所占字节，再保留标准库实际创建的头供最终检查
// 入参: header 标准库接管的条目头，调用后不得修改
// 返回: io.Writer 未压缩载荷入口, error 元数据、取消或标准库错误
func (w *zipMetadataWriter) CreateHeader(header *zip.FileHeader) (io.Writer, error) {
	if err := checkContext(w.context); err != nil {
		return nil, err
	}
	extra := len(header.Extra)
	if !header.Modified.IsZero() {
		extra += 9
	}
	if err := validateZIPMetadata(len(header.Name), extra, len(header.Comment)); err != nil {
		return nil, err
	}
	output, err := w.Writer.CreateHeader(header)
	if err != nil {
		return nil, err
	}
	if err := validateZIPMetadata(len(header.Name), len(header.Extra), len(header.Comment)); err != nil {
		return nil, err
	}
	w.headers = append(w.headers, header)
	return output, nil
}

// CreateRaw 检查已知尺寸触发的本地和中央ZIP64字段，偏移扩展在关闭后按实际头检查
// 入参: header 标准库接管的条目头，调用后不得修改
// 返回: io.Writer 原始压缩载荷入口, error 元数据、取消或标准库错误
func (w *zipMetadataWriter) CreateRaw(header *zip.FileHeader) (io.Writer, error) {
	if err := checkContext(w.context); err != nil {
		return nil, err
	}
	extra := len(header.Extra)
	if header.Flags&8 == 0 && (header.CompressedSize64 >= 1<<32-1 || header.UncompressedSize64 >= 1<<32-1) {
		extra += 20
	}
	if err := validateZIPMetadata(len(header.Name), extra, 0); err != nil {
		return nil, err
	}
	extra = len(header.Extra)
	for _, size := range [...]uint64{header.UncompressedSize64, header.CompressedSize64} {
		if size >= 1<<32-1 {
			if extra == len(header.Extra) {
				extra += 4
			}
			extra += 8
		}
	}
	if err := validateZIPMetadata(len(header.Name), extra, len(header.Comment)); err != nil {
		return nil, err
	}
	output, err := w.Writer.CreateRaw(header)
	if err != nil {
		return nil, err
	}
	w.headers = append(w.headers, header)
	return output, nil
}

// Close 完成标准库目录写出并复核最终条目头元数据长度，越界时返回错误
// 返回: error 标准库、取消或最终元数据长度错误
func (w *zipMetadataWriter) Close() error {
	if err := checkContext(w.context); err != nil {
		return err
	}
	if err := w.Writer.Close(); err != nil {
		return err
	}
	for _, header := range w.headers {
		if err := checkContext(w.context); err != nil {
			return err
		}
		if err := validateZIPMetadata(len(header.Name), len(header.Extra), len(header.Comment)); err != nil {
			return err
		}
	}
	return checkContext(w.context)
}

// writeZIPStoreRawEntry 使用已知IEEE CRC32以无压缩Store方式通过CreateRaw写入ZIP条目，保持时间戳和UTF-8标志一致
// 入参: ctx 已规范化取消Context, archive 输出ZIP写入器, header 目标条目头, data 载荷字节, crc 已计算的IEEE CRC32, buffer 复制缓冲区
// 返回: error 取消或ZIP写出错误
func writeZIPStoreRawEntry(ctx context.Context, archive zipEntryWriter, header zip.FileHeader, data []byte, crc uint32, buffer []byte) error {
	header.Method = zip.Store
	header.CRC32 = crc
	header.UncompressedSize64, header.CompressedSize64 = uint64(len(data)), uint64(len(data))
	header.UncompressedSize, header.CompressedSize = 0, 0
	if header.UncompressedSize64 < uint64(^uint32(0)) {
		header.UncompressedSize, header.CompressedSize = uint32(len(data)), uint32(len(data))
	}
	header.Flags &^= 0xe
	header.ReaderVersion, header.CreatorVersion = 20, header.CreatorVersion&0xff00|20
	prepareRawZIPHeader(&header)
	writer, err := archive.CreateRaw(&header)
	if err != nil {
		return err
	}
	return writeCompressionInput(writer, bytes.NewReader(data), buffer, ctx)
}

// writeZIPBufferEntry 将内存载荷按指定压缩策略写入单个ZIP条目，支持Store、Deflate与无损Optimize模式，已压缩媒体直接Store存储
// 入参: ctx 已规范化取消Context, archive 输出ZIP写入器, header 目标条目头, data 未压缩载荷字节, compression 压缩策略, optimizer Optimize模式复用压缩器, candidate Optimize模式复用候选缓冲, buffer 复制缓冲区
// 返回: error 压缩、取消或ZIP写出错误
func writeZIPBufferEntry(ctx context.Context, archive zipEntryWriter, header zip.FileHeader, data []byte, compression Compression, optimizer *flate.Writer, candidate *compressionBuffer, buffer []byte) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	if (compression == CompressionDeflate || compression == CompressionOptimize) && isPrecompressedMediaEntry(header.Name) {
		compression = CompressionStore
	}
	if compression == CompressionStore {
		header.Method = zip.Store
	} else if compression == CompressionDeflate {
		header.Method = zip.Deflate
	}
	if compression == CompressionOptimize {
		limit := min(len(data), compressionBufferLimit)
		candidate.reset(limit)
		optimizer.Reset(candidate)
		copyErr := writeCompressionInput(optimizer, bytes.NewReader(data), buffer, ctx)
		closeErr := optimizer.Close()
		if err := checkContext(ctx); err != nil {
			return err
		}
		if copyErr != nil && !errors.Is(copyErr, errCompressionBuffer) {
			return copyErr
		}
		if closeErr != nil && !errors.Is(closeErr, errCompressionBuffer) {
			return closeErr
		}
		crc, err := zipChunkedCRC32(ctx, data, len(buffer))
		if err != nil {
			return err
		}
		header.Method = zip.Store
		payload := data
		if copyErr == nil && closeErr == nil && candidate.Len() < len(data) {
			header.Method = zip.Deflate
			payload = candidate.Bytes()
		}
		header.CRC32 = crc
		header.UncompressedSize64 = uint64(len(data))
		header.CompressedSize64 = uint64(len(payload))
		header.UncompressedSize, header.CompressedSize = 0, 0
		if header.UncompressedSize64 < uint64(^uint32(0)) && header.CompressedSize64 < uint64(^uint32(0)) {
			header.UncompressedSize = uint32(len(data))
			header.CompressedSize = uint32(len(payload))
		}
		header.Flags &^= 0xe
		header.ReaderVersion, header.CreatorVersion = 20, header.CreatorVersion&0xff00|20
		prepareRawZIPHeader(&header)
		writer, err := archive.CreateRaw(&header)
		if err != nil {
			return err
		}
		return writeCompressionInput(writer, bytes.NewReader(payload), buffer, ctx)
	}
	if header.Method == zip.Store && (compression == CompressionStore || header.Modified.IsZero()) {
		crc, err := zipChunkedCRC32(ctx, data, len(buffer))
		if err != nil {
			return err
		}
		return writeZIPStoreRawEntry(ctx, archive, header, data, crc, buffer)
	}
	writer, err := archive.CreateHeader(&header)
	if err != nil {
		return err
	}
	return writeCompressionInput(writer, bytes.NewReader(data), buffer, ctx)
}

// prepareRawZIPHeader 在CreateRaw前按PKWARE与Go archive/zip规则补齐DOS时间、0x5455扩展时间戳及UTF-8标志位
// 入参: header 待写出的ZIP条目头指针
func prepareRawZIPHeader(header *zip.FileHeader) {
	if !header.NonUTF8 && (zipNeedsUTF8(header.Name) || zipNeedsUTF8(header.Comment)) {
		header.Flags |= 0x800
	}
	if header.Modified.IsZero() {
		return
	}
	if header.ModifiedDate == 0 && header.ModifiedTime == 0 {
		t := header.Modified
		year := t.Year()
		if year < 1980 {
			header.ModifiedDate = uint16(1<<5 | 1)
			header.ModifiedTime = 0
		} else if year > 2107 {
			header.ModifiedDate = uint16((2107-1980)<<9 | 12<<5 | 31)
			header.ModifiedTime = uint16(23<<11 | 59<<5 | 29)
		} else {
			header.ModifiedDate = uint16((year-1980)<<9 | int(t.Month())<<5 | t.Day())
			header.ModifiedTime = uint16(t.Hour()<<11 | t.Minute()<<5 | t.Second()/2)
		}
	}
	if zipExtraHasTag(header.Extra, 0x5455) {
		return
	}
	unix := header.Modified.Unix()
	if unix < math.MinInt32 || unix > math.MaxInt32 {
		return
	}
	extra := make([]byte, len(header.Extra), len(header.Extra)+9)
	copy(extra, header.Extra)
	extra = binary.LittleEndian.AppendUint16(extra, 0x5455)
	extra = binary.LittleEndian.AppendUint16(extra, 5)
	extra = append(extra, 1)
	extra = binary.LittleEndian.AppendUint32(extra, uint32(int32(unix)))
	header.Extra = extra
}

// zipNeedsUTF8 判断字符串是否为包含非ASCII字节的合法UTF-8序列，用于设置ZIP通用标志位Bit 11
// 入参: text 待检查文件名或注释
// 返回: bool 是否需要置位UTF-8标志
func zipNeedsUTF8(text string) bool {
	if !utf8.ValidString(text) {
		return false
	}
	for i := range len(text) {
		if text[i] >= 0x80 {
			return true
		}
	}
	return false
}

// zipExtraHasTag 检查ZIP扩展字段缓冲区中是否已存在指定标识块，避免重复追加时间戳等扩展记录
// 入参: extra 原始扩展字段字节, target 目标两字节扩展块标识
// 返回: bool 是否已包含目标标识块
func zipExtraHasTag(extra []byte, target uint16) bool {
	for len(extra) >= 4 {
		tag := binary.LittleEndian.Uint16(extra[:2])
		size := int(binary.LittleEndian.Uint16(extra[2:4]))
		if 4+size > len(extra) {
			return false
		}
		if tag == target {
			return true
		}
		extra = extra[4+size:]
	}
	return false
}

// zipChunkedCRC32 分块计算内存载荷的IEEE CRC32并在块间响应取消信号
// 入参: ctx 取消Context, data 待校验字节, chunk 单块大小
// 返回: uint32 CRC32校验值, error 取消错误
func zipChunkedCRC32(ctx context.Context, data []byte, chunk int) (uint32, error) {
	checksum := crc32.NewIEEE()
	for start := 0; start < len(data); start += chunk {
		if err := checkContext(ctx); err != nil {
			return 0, err
		}
		_, _ = checksum.Write(data[start:min(start+chunk, len(data))])
	}
	return checksum.Sum32(), nil
}

// newPartNameRegistry 创建空OPC部件名称与派生路径冲突登记表
// 返回: partNameRegistry 初始化完成的登记表
func newPartNameRegistry() partNameRegistry {
	return partNameRegistry{names: make(map[string]bool), parents: make(map[string]int)}
}

// init 惰性初始化零值登记表的底层映射
func (r *partNameRegistry) init() {
	if r.names == nil {
		r.names = make(map[string]bool)
	}
	if r.parents == nil {
		r.parents = make(map[string]int)
	}
}

// clone 复制独立的部件名称与祖先计数登记表，用于事务回滚快照
// 返回: partNameRegistry 独立副本
func (r *partNameRegistry) clone() partNameRegistry {
	return partNameRegistry{names: maps.Clone(r.names), parents: maps.Clone(r.parents)}
}

// count 返回当前已登记的逻辑部件名称总数
// 返回: int 名称数量
func (r *partNameRegistry) count() int {
	return len(r.names)
}

// has 判断已规范化部件名称是否已被占用
// 入参: part 规范化部件URI
// 返回: bool 是否已登记
func (r *partNameRegistry) has(part string) bool {
	return r.names[strings.ToLower(part)]
}

// available 检查部件名称及其祖先、后代路径是否均未被占用，强制遵守OPC M1.11派生路径约束
// 入参: part 已规范化部件URI
// 返回: error 同名或派生路径冲突错误
func (r *partNameRegistry) available(part string) error {
	key := strings.ToLower(part)
	if r.names[key] || r.parents[key] != 0 {
		return fmt.Errorf("%w: part name collision %s", ErrInvalid, part)
	}
	for slash := strings.LastIndexByte(key, '/'); slash > 0; slash = strings.LastIndexByte(key[:slash], '/') {
		if r.names[key[:slash]] {
			return fmt.Errorf("%w: derived part name %s", ErrInvalid, part)
		}
	}
	return nil
}

// register 幂等登记部件名称并递增全部祖先路径占用计数
// 入参: part 已规范化部件URI
func (r *partNameRegistry) register(part string) {
	r.init()
	key := strings.ToLower(part)
	if r.names[key] {
		return
	}
	r.names[key] = true
	for slash := strings.LastIndexByte(key, '/'); slash > 0; slash = strings.LastIndexByte(key[:slash], '/') {
		r.parents[key[:slash]]++
	}
}

// unregister 幂等撤销部件名称并递减全部祖先路径占用计数
// 入参: part 已规范化部件URI
func (r *partNameRegistry) unregister(part string) {
	key := strings.ToLower(part)
	if !r.names[key] {
		return
	}
	delete(r.names, key)
	for slash := strings.LastIndexByte(key, '/'); slash > 0; slash = strings.LastIndexByte(key[:slash], '/') {
		parent := key[:slash]
		if r.parents[parent] <= 1 {
			delete(r.parents, parent)
		} else {
			r.parents[parent]--
		}
	}
}

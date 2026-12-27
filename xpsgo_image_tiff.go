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
	"image"
	"image/color"
	"image/jpeg"
	"io"
	"math"
	"math/bits"
	"sync"

	"github.com/xiaoqidun/gfxgo"
)

const (
	// tiffFaxVertical 表示CCITT传真二维垂直模式
	tiffFaxVertical = iota
	// tiffFaxHorizontal 表示CCITT传真二维水平模式
	tiffFaxHorizontal
	// tiffFaxPass 表示CCITT传真二维直通模式
	tiffFaxPass
	// tiffFaxUncompressed 表示CCITT传真二维未压缩模式
	tiffFaxUncompressed
	// tiffFaxEnd 表示CCITT传真行结束标记
	tiffFaxEnd
)

// tiffBit1GrayTable 保存一位二值字节按黑白极性展开为八个灰度字节的查找表
var tiffBit1GrayTable = func() [2][256][8]byte {
	var table [2][256][8]byte
	for b := range 256 {
		for bit := range 8 {
			if (b>>uint(7-bit))&1 != 0 {
				table[1][b][bit] = 255
			} else {
				table[0][b][bit] = 255
			}
		}
	}
	return table
}()

// tiffFaxWhite 保存ITU-T T.4白色游程霍夫曼解码前缀树
var tiffFaxWhite = newTIFFFaxTree([]string{
	"00110101", "000111", "0111", "1000", "1011", "1100", "1110", "1111",
	"10011", "10100", "00111", "01000", "001000", "000011", "110100", "110101",
	"101010", "101011", "0100111", "0001100", "0001000", "0010111", "0000011", "0000100",
	"0101000", "0101011", "0010011", "0100100", "0011000", "00000010", "00000011", "00011010",
	"00011011", "00010010", "00010011", "00010100", "00010101", "00010110", "00010111", "00101000",
	"00101001", "00101010", "00101011", "00101100", "00101101", "00000100", "00000101", "00001010",
	"00001011", "01010010", "01010011", "01010100", "01010101", "00100100", "00100101", "01011000",
	"01011001", "01011010", "01011011", "01001010", "01001011", "00110010", "00110011", "00110100",
	"11011", "10010", "010111", "0110111", "00110110", "00110111", "01100100", "01100101",
	"01101000", "01100111", "011001100", "011001101", "011010010", "011010011", "011010100", "011010101",
	"011010110", "011010111", "011011000", "011011001", "011011010", "011011011", "010011000", "010011001",
	"010011010", "011000", "010011011", "00000001000", "00000001100", "00000001101", "000000010010", "000000010011",
	"000000010100", "000000010101", "000000010110", "000000010111", "000000011100", "000000011101", "000000011110", "000000011111",
})

// tiffFaxBlack 保存ITU-T T.4黑色游程霍夫曼解码前缀树
var tiffFaxBlack = newTIFFFaxTree([]string{
	"0000110111", "010", "11", "10", "011", "0011", "0010", "00011",
	"000101", "000100", "0000100", "0000101", "0000111", "00000100", "00000111", "000011000",
	"0000010111", "0000011000", "0000001000", "00001100111", "00001101000", "00001101100", "00000110111", "00000101000",
	"00000010111", "00000011000", "000011001010", "000011001011", "000011001100", "000011001101", "000001101000", "000001101001",
	"000001101010", "000001101011", "000011010010", "000011010011", "000011010100", "000011010101", "000011010110", "000011010111",
	"000001101100", "000001101101", "000011011010", "000011011011", "000001010100", "000001010101", "000001010110", "000001010111",
	"000001100100", "000001100101", "000001010010", "000001010011", "000000100100", "000000110111", "000000111000", "000000100111",
	"000000101000", "000001011000", "000001011001", "000000101011", "000000101100", "000001011010", "000001100110", "000001100111",
	"0000001111", "000011001000", "000011001001", "000001011011", "000000110011", "000000110100", "000000110101", "0000001101100",
	"0000001101101", "0000001001010", "0000001001011", "0000001001100", "0000001001101", "0000001110010", "0000001110011", "0000001110100",
	"0000001110101", "0000001110110", "0000001110111", "0000001010010", "0000001010011", "0000001010100", "0000001010101", "0000001011010",
	"0000001011011", "0000001100100", "0000001100101", "00000001000", "00000001100", "00000001101", "000000010010", "000000010011",
	"000000010100", "000000010101", "000000010110", "000000010111", "000000011100", "000000011101", "000000011110", "000000011111",
})

// tiffFaxWhiteLUT 保存白色游程十位首级直查表
var tiffFaxWhiteLUT = buildTIFFFaxLUT(tiffFaxWhite)

// tiffFaxBlackLUT 保存黑色游程十位首级直查表
var tiffFaxBlackLUT = buildTIFFFaxLUT(tiffFaxBlack)

// tiffFaxModeLUT 保存二维模式七位首级直查表
var tiffFaxModeLUT = func() [128]tiffFaxModeEntry {
	var table [128]tiffFaxModeEntry
	fill := func(prefix, bitsLen uint, mode, delta int8) {
		shift := 7 - bitsLen
		start := prefix << shift
		end := (prefix + 1) << shift
		for i := start; i < end; i++ {
			table[i] = tiffFaxModeEntry{mode: mode, delta: delta, length: uint8(bitsLen)}
		}
	}
	fill(1, 1, tiffFaxVertical, 0)
	fill(3, 3, tiffFaxVertical, 1)
	fill(2, 3, tiffFaxVertical, -1)
	fill(1, 3, tiffFaxHorizontal, 0)
	fill(1, 4, tiffFaxPass, 0)
	fill(3, 6, tiffFaxVertical, 2)
	fill(2, 6, tiffFaxVertical, -2)
	fill(3, 7, tiffFaxVertical, 3)
	fill(2, 7, tiffFaxVertical, -3)
	return table
}()

// tiffZlibReaderPool 复用TIFF Deflate与PNG配置解压用的zlib读取器
var tiffZlibReaderPool sync.Pool

// tiffDirectory 保存首个图像目录及原始字节或按需随机读取器，不读取后续目录
type tiffDirectory struct {
	data  []byte
	ra    io.ReaderAt
	size  uint64
	ctx   context.Context
	order binary.ByteOrder
	entry map[uint16][]byte
}

// tiffLayout 保存条带或图块的存储尺寸、位置索引及经过校验的字节范围
type tiffLayout struct {
	height         int
	blockWidth     int
	blockHeight    int
	across         int
	blocksPerPlane int
	planes         int
	count          int
	rowBytes       int
	rowChannels    int
	ycbcrSubX      int
	ycbcrSubY      int
	chromaRowBytes int
	tiled          bool
	offsets        []byte
	counts         []byte
	offsetWidth    int
	countWidth     int
}

// tiffYCbCrSpec 保存非JPEG压缩YCbCr图像的色度子采样、亮度系数及参考黑白电平参数
type tiffYCbCrSpec struct {
	subX      int
	subY      int
	lumaRed   float64
	lumaGreen float64
	lumaBlue  float64
	refBW     [6]float64
}

// tiffLegacyJPEG 保存旧式TIFF/JPEG的分量码表、抽样及重启参数
type tiffLegacyJPEG struct {
	tables        []byte
	sampling      [4]byte
	quant         [4]byte
	dc            [4]byte
	ac            [4]byte
	scanOrder     [4]byte
	channels      int
	restart       uint16
	interchange   bool
	strictRestart bool
	lossless      bool
	bits          uint32
	predictor     [4]uint32
	point         [4]uint32
	huffman       [4]losslessHuffman
}

// tiffLegacyHeader 保存基线JPEG头中的原始码表、帧、扫描及重启定义
type tiffLegacyHeader struct {
	quant   [4][]byte
	huffman [8][]byte
	frame   []byte
	scan    []byte
	restart uint16
}

// tiffHeader 保存首个TIFF目录完成标准校验后的头元数据，供零像素读头与解码路径共享
type tiffHeader struct {
	dir             *tiffDirectory
	width           uint32
	height          uint32
	compression     uint32
	jpegCompression bool
	photo           uint32
	channels        uint32
	base            uint32
	sampleFormat    uint32
	bits            uint32
	alpha           uint32
	dpi             Point
	colorChannels   int
	colorSpace      ImageColorSpace
	bitDepth        int
}

// tiffPixelFormat 保存已经校验的样本布局、有符号值域及颜色解释
type tiffPixelFormat struct {
	order        binary.ByteOrder
	photo        uint32
	bits         uint32
	channels     uint32
	alpha        uint32
	sampleFormat uint32
	palette      []byte
	hasSMin      bool
	hasSMax      bool
	sMin         [5]float64
	sMax         [5]float64
	ycbcr        tiffYCbCrSpec
}

// tiffDecodeSpec 保存完成全部IFD标签、样本布局、压缩参数与块边界校验的TIFF解码规格，供整图与流式解码共用
type tiffDecodeSpec struct {
	hdr         *tiffHeader
	layout      tiffLayout
	format      tiffPixelFormat
	profile     []byte
	fillOrder   uint32
	predictor   uint32
	fax         bool
	faxOptions  uint32
	jpegTables  tiffJPEGTable
	legacy      tiffLegacyJPEG
	legacyExtra tiffLegacyExtraJPEG
}

// tiffFaxLUTEntry 保存十位首级直查表的命中游程、码长或前缀树续查节点
type tiffFaxLUTEntry struct {
	value  uint16
	length uint8
}

// tiffFaxModeEntry 保存七位二维模式首级直查表的模式、偏移及码长
type tiffFaxModeEntry struct {
	mode   int8
	delta  int8
	length uint8
}

// tiffFaxNode 保存T.4终止码和补充码的只读前缀树节点，value为游程加一
type tiffFaxNode struct {
	next  [2]uint16
	value uint16
}

// tiffFaxReader 保存单个条带的六十四位缓冲、位位置、位顺序和工作预算，不跨条带保留参考行
type tiffFaxReader struct {
	data         []byte
	bytePos      int
	bitBuf       uint64
	bitCount     uint
	position     uint64
	fillOrder    uint32
	work         uint64
	allowLiteral bool
	literal      bool
	literalWhite uint8
	literalBlack bool
	literalExit  bool
	exitBlack    bool
}

// tiffJPEGEntropyWriter 保存单个DCT分量的熵编码位及字节填充状态
type tiffJPEGEntropyWriter struct {
	data  []byte
	word  uint32
	count uint
}

// tiffLegacyExtraJPEG 保存具有完整交换流的多扫描TIFF解码状态
type tiffLegacyExtraJPEG struct {
	stream  tiffJPEGTable
	entropy []byte
}

// tiffJPEGTable 保存JPEG码表、帧参数及已占用的码表槽位
type tiffJPEGTable struct {
	data       []byte
	quant      uint16
	huffman    uint16
	process    byte
	precision  byte
	width      uint16
	height     uint16
	components int
	sampling   [5]byte
	identities [5]byte
}

// tiffPooledZlibReader 封装可复用zlib解码器及绑定输入视图，归还时清空底层字节切片引用避免驻留内存
type tiffPooledZlibReader struct {
	src bytes.Reader
	zr  io.ReadCloser
}

// tiffWorkBudget 根据输入字节数与已校验像素规模推导TIFF解码工作上限，受地址空间保护且不低于默认光栅工作预算
// 入参: inputBytes 完整TIFF字节长度, pixels 图像总像素数, maxPixels 调用方像素上限
// 返回: uint64 TIFF工作预算字节数
func tiffWorkBudget(inputBytes, pixels, maxPixels uint64) uint64 {
	const maxAddressable = uint64(^uint(0) >> 1)
	budget := uint64(rasterMaxWork)
	if inputBytes > maxAddressable/2 {
		budget = maxAddressable
	} else if inputBytes*2 > budget {
		budget = inputBytes * 2
	}
	effectivePixels := pixels
	if maxPixels > 0 && effectivePixels > maxPixels {
		effectivePixels = maxPixels
	}
	if effectivePixels > maxAddressable/32 {
		budget = maxAddressable
	} else if effectivePixels*32 > budget {
		budget = effectivePixels * 32
	}
	return budget
}

// tiffJPEGSampleBufferWithLimit 按像素上限为独立JPEG块分配有界原始样本，不提前解释颜色或透明度
// 入参: region 块存储矩形, channels 包含附加样本的分量数, maxPixels 调用方像素上限，零采用64MiB默认块缓冲上限
// 返回: *rasterImage 块内原始分量, error 布局或容量错误
func tiffJPEGSampleBufferWithLimit(region image.Rectangle, channels int, maxPixels uint64) (*rasterImage, error) {
	count := uint64(region.Dx()) * uint64(region.Dy())
	if region.Empty() || channels < 1 || channels > 5 {
		return nil, fmt.Errorf("%w: TIFF JPEG sample buffer layout", ErrInvalid)
	}
	limitBytes := uint64(64 << 20)
	if maxPixels > 0 {
		limitBytes = max(limitBytes, tiffWorkBudget(0, count, maxPixels))
	}
	if count > limitBytes/uint64(2*channels) || (maxPixels > 0 && count > maxPixels) {
		return nil, fmt.Errorf("%w: TIFF JPEG sample buffer budget", ErrLimit)
	}
	native, err := newImageComponents(image.Rect(0, 0, region.Dx(), region.Dy()), channels, false, count*2)
	if err != nil {
		return nil, err
	}
	return &rasterImage{native: native, channels: channels}, nil
}

// decodeTIFFPackBitsContext 在取消检查下按行解码字节游程，不允许游程跨越行边界
// 入参: ctx 取消上下文, dst 目标字节, src 条带字节, rowBytes 每行字节数
// 返回: error 游程、长度或取消错误
func decodeTIFFPackBitsContext(ctx context.Context, dst, src []byte, rowBytes int) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	if rowBytes <= 0 || len(dst)%rowBytes != 0 {
		return fmt.Errorf("%w: TIFF PackBits row size", ErrInvalid)
	}
	pos, steps := 0, 0
	for len(src) > 0 {
		if steps&4095 == 0 {
			if err := checkContext(ctx); err != nil {
				return err
			}
		}
		steps++
		code := int(int8(src[0]))
		src = src[1:]
		if code == -128 {
			continue
		}
		count := code + 1
		if code < 0 {
			count = 1 - code
		}
		if pos == len(dst) || count > rowBytes-pos%rowBytes || count > len(dst)-pos {
			return fmt.Errorf("%w: TIFF PackBits run length", ErrInvalid)
		}
		if code < 0 {
			if len(src) == 0 {
				return fmt.Errorf("%w: TIFF PackBits repeated byte", ErrInvalid)
			}
			for i := range count {
				dst[pos+i] = src[0]
			}
			src = src[1:]
		} else {
			if len(src) < count {
				return fmt.Errorf("%w: TIFF PackBits literal bytes", ErrInvalid)
			}
			copy(dst[pos:pos+count], src[:count])
			src = src[count:]
		}
		pos += count
	}
	if pos != len(dst) {
		return fmt.Errorf("%w: short TIFF PackBits strip", ErrInvalid)
	}
	return nil
}

// decodeTIFFLZWContext 在取消检查下解码高位优先的TIFF变长码，按提前扩位规则维护有界字典
// 入参: ctx 取消上下文, dst 目标字节, src 条带字节
// 返回: error 码字、字典、长度或取消错误
func decodeTIFFLZWContext(ctx context.Context, dst, src []byte) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	var prefix [4096]uint16
	var suffix [4096]byte
	var stack [4096]byte
	width, next, previous := uint(9), uint16(258), uint16(4096)
	var bit uint64
	pos, steps, started := 0, 0, false
	for {
		if steps&4095 == 0 {
			if err := checkContext(ctx); err != nil {
				return err
			}
		}
		steps++
		if bit+uint64(width) > uint64(len(src))*8 {
			return fmt.Errorf("%w: TIFF LZW end code", ErrInvalid)
		}
		at, shift := int(bit/8), uint(bit%8)
		window := uint32(src[at])<<16 | uint32(src[at+1])<<8
		if shift+width > 16 {
			window |= uint32(src[at+2])
		}
		code := uint16(window>>(24-shift-width)) & uint16(1<<width-1)
		bit += uint64(width)
		if !started && code != 256 {
			return fmt.Errorf("%w: TIFF LZW initial clear code", ErrInvalid)
		}
		started = true
		if code == 256 {
			width, next, previous = 9, 258, 4096
			continue
		}
		if code == 257 {
			if pos != len(dst) {
				return fmt.Errorf("%w: short TIFF LZW strip", ErrInvalid)
			}
			return nil
		}
		current, n := code, 0
		if code == next && previous != 4096 {
			current = previous
			stack[0] = 0
			n = 1
		} else if code >= next {
			return fmt.Errorf("%w: TIFF LZW dictionary code", ErrInvalid)
		}
		for current >= 258 {
			if current >= next || n >= len(stack)-1 || prefix[current] >= current {
				return fmt.Errorf("%w: TIFF LZW dictionary chain", ErrInvalid)
			}
			stack[n] = suffix[current]
			n++
			current = prefix[current]
		}
		if current >= 256 {
			return fmt.Errorf("%w: TIFF LZW literal code", ErrInvalid)
		}
		first := byte(current)
		stack[n] = first
		n++
		if code == next {
			stack[0] = first
		}
		if n > len(dst)-pos {
			return fmt.Errorf("%w: excessive TIFF LZW output", ErrInvalid)
		}
		for i := n - 1; i >= 0; i-- {
			dst[pos] = stack[i]
			pos++
		}
		if previous != 4096 && next < 4096 {
			prefix[next], suffix[next] = previous, first
			next++
			if width < 12 && next == 1<<width-1 {
				width++
			}
		}
		previous = code
	}
}

// decodeTIFFDeflateContext 在取消检查下按TIFF补充规范解压zlib流，拒绝截断、超长或尾部冗余字节
// 入参: ctx 取消上下文, dst 目标字节, src 压缩条带或图块字节
// 返回: error zlib解压、校验、长度或取消错误
func decodeTIFFDeflateContext(ctx context.Context, dst, src []byte) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	p, err := acquireTIFFZlibBytesReader(src)
	if err != nil {
		return fmt.Errorf("%w: TIFF deflate stream: %w", ErrInvalid, err)
	}
	for pos := 0; pos < len(dst); {
		if err := checkContext(ctx); err != nil {
			_ = p.zr.Close()
			releaseTIFFZlibBytesReader(p)
			return err
		}
		end := min(pos+64<<10, len(dst))
		n, rerr := p.zr.Read(dst[pos:end])
		pos += n
		if rerr != nil {
			if rerr == io.EOF && pos == len(dst) {
				break
			}
			_ = p.zr.Close()
			releaseTIFFZlibBytesReader(p)
			return fmt.Errorf("%w: TIFF deflate data: %w", ErrInvalid, rerr)
		}
	}
	var extra [1]byte
	n, err := p.zr.Read(extra[:])
	if n != 0 || err != io.EOF {
		_ = p.zr.Close()
		releaseTIFFZlibBytesReader(p)
		return fmt.Errorf("%w: excessive TIFF deflate output", ErrInvalid)
	}
	if err := p.zr.Close(); err != nil {
		releaseTIFFZlibBytesReader(p)
		return fmt.Errorf("%w: TIFF deflate checksum: %w", ErrInvalid, err)
	}
	trailing := p.src.Len()
	releaseTIFFZlibBytesReader(p)
	if trailing != 0 {
		return fmt.Errorf("%w: trailing TIFF deflate data", ErrInvalid)
	}
	return nil
}

// faxStripContext 在取消检查下解码独立的MH、T.4或T.6条带，输出逻辑游程位图后由TIFF解释黑白极性
// 入参: ctx 取消上下文, dst 限定尺寸的位图, src 编码条带, width 有效列数, compression 压缩标识, fillOrder 编码位顺序, options T.4或T.6选项
// 返回: error 尺寸、码流、能力、资源或取消错误
func faxStripContext(ctx context.Context, dst, src []byte, width int, compression, fillOrder, options uint32) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	rowBytes := (width + 7) / 8
	if width <= 0 || width > rasterMaxDimension || len(dst)%rowBytes != 0 || fillOrder != 1 && fillOrder != 2 {
		return fmt.Errorf("%w: TIFF fax strip layout", ErrInvalid)
	}
	if compression < 2 || compression > 4 || compression == 2 && options != 0 || compression == 3 && options&^7 != 0 || compression == 4 && options&^2 != 0 {
		return fmt.Errorf("%w: TIFF fax options", ErrInvalid)
	}
	clear(dst)
	workLimit := uint64(len(src))*8 + uint64(len(dst))*16 + 1024
	f := tiffFaxReader{data: src, fillOrder: fillOrder, work: workLimit, allowLiteral: options&2 != 0}
	reference, changes := make([]int, 2, width+3), make([]int, 0, width+3)
	reference[0], reference[1] = width, width
	for y := 0; y < len(dst)/rowBytes; y++ {
		if y&63 == 0 {
			if err := checkContext(ctx); err != nil {
				return err
			}
		}
		oneDimensional := compression != 4
		if compression == 3 {
			if err := f.eol(); err != nil {
				return err
			}
			if options&4 != 0 && f.position&7 != 0 {
				return fmt.Errorf("%w: TIFF T.4 EOL byte alignment", ErrInvalid)
			}
			if options&1 != 0 {
				bit, err := f.bits(1)
				if err != nil {
					return err
				}
				oneDimensional = bit == 1
				if y == 0 && !oneDimensional {
					return fmt.Errorf("%w: TIFF T.4 first strip row", ErrInvalid)
				}
			}
		}
		row := dst[y*rowBytes : (y+1)*rowBytes]
		var err error
		if oneDimensional {
			changes, err = f.line1(row, width, changes[:0])
		} else {
			var end bool
			changes, end, err = f.line2(row, width, reference, changes[:0])
			if end {
				return fmt.Errorf("%w: TIFF fax premature EOFB", ErrInvalid)
			}
		}
		if err != nil {
			return err
		}
		if compression == 3 && f.literal {
			if f.literalWhite != 0 || f.literalBlack {
				return fmt.Errorf("%w: TIFF T.4 uncompressed line width", ErrInvalid)
			}
			if err := f.literalWord(); err != nil || !f.literalExit || f.literalWhite != 0 {
				return fmt.Errorf("%w: TIFF T.4 uncompressed line boundary", ErrInvalid)
			}
			f.literal, f.literalExit = false, false
		}
		for len(changes) > 0 && changes[len(changes)-1] == width {
			changes = changes[:len(changes)-1]
		}
		changes = append(changes, width, width, width)
		reference, changes = changes, reference[:0]
		if compression == 2 {
			f.alignByte()
		}
	}
	return nil
}

// tiffPaletteIs8Bit 检查调色板全部十六位条目是否均由八位通道复制扩展而成
// 入参: palette TIFF调色板原始字节, order 文件字节序
// 返回: bool 是否可无损表示为八位调色板
func tiffPaletteIs8Bit(palette []byte, order binary.ByteOrder) bool {
	for i := 0; i+1 < len(palette); i += 2 {
		v := order.Uint16(palette[i:])
		if v>>8 != v&0xff {
			return false
		}
	}
	return true
}

// tiffCompactPixelKind 根据TIFF采样布局选择零精度损失的最紧凑标准图像类别，返回每像素字节数
// 入参: format TIFF像素格式, jpegCompression 是否为JPEG压缩
// 返回: uint8 像素类别（1=Gray,2=Gray16,4=NRGBA,8=NRGBA64）
func tiffCompactPixelKind(format *tiffPixelFormat, jpegCompression bool) uint8 {
	bits8 := format.bits == 1 || format.bits == 2 || format.bits == 4 || format.bits == 8
	simpleRange := format.sampleFormat == 1 || (format.sampleFormat == 2 && !format.hasSMin && !format.hasSMax)
	if (format.photo == 0 || format.photo == 1) && format.alpha == 0 {
		if bits8 && simpleRange {
			return 1
		}
		return 2
	}
	if bits8 && simpleRange && format.alpha != 1 {
		if format.photo == 0 || format.photo == 1 || format.photo == 2 || (format.photo == 3 && tiffPaletteIs8Bit(format.palette, format.order)) {
			return 4
		}
	}
	return 8
}

// allocateTIFFPixelImage 按源位深与色彩通道分配零精度损失的紧凑标准图像缓冲
// 入参: bounds 图像边界, format TIFF像素格式, jpegCompression 是否为JPEG压缩
// 返回: image.Image 紧凑像素图像, uint64 每像素字节数
func allocateTIFFPixelImage(bounds image.Rectangle, format *tiffPixelFormat, jpegCompression bool) (image.Image, uint64) {
	switch tiffCompactPixelKind(format, jpegCompression) {
	case 1:
		return image.NewGray(bounds), 1
	case 2:
		return image.NewGray16(bounds), 2
	case 4:
		return image.NewNRGBA(bounds), 4
	default:
		return image.NewNRGBA64(bounds), 8
	}
}

// readTIFFDirectory 读取经典TIFF头及首个目录，限制目录项数量
// 入参: data 图像字节
// 返回: *tiffDirectory 图像目录, error 数据或资源错误
func readTIFFDirectory(data []byte) (*tiffDirectory, error) {
	if len(data) < 8 {
		return nil, fmt.Errorf("%w: TIFF header", ErrInvalid)
	}
	d := &tiffDirectory{data: data, entry: make(map[uint16][]byte)}
	switch string(data[:2]) {
	case "II":
		d.order = binary.LittleEndian
	case "MM":
		d.order = binary.BigEndian
	default:
		return nil, fmt.Errorf("%w: TIFF byte order", ErrInvalid)
	}
	if d.order.Uint16(data[2:]) != 42 {
		return nil, fmt.Errorf("%w: TIFF version", ErrUnsupported)
	}
	offset := uint64(d.order.Uint32(data[4:]))
	if offset < 8 || offset+2 > uint64(len(data)) {
		return nil, fmt.Errorf("%w: TIFF directory offset", ErrInvalid)
	}
	count := uint64(d.order.Uint16(data[offset:]))
	if count > 4096 {
		return nil, fmt.Errorf("%w: TIFF directory entries", ErrLimit)
	}
	if count == 0 || offset+2+count*12+4 > uint64(len(data)) {
		return nil, fmt.Errorf("%w: TIFF directory size", ErrInvalid)
	}
	for i := range count {
		entry := data[offset+2+i*12 : offset+2+(i+1)*12]
		tag := d.order.Uint16(entry)
		if d.entry[tag] != nil {
			return nil, fmt.Errorf("%w: duplicate TIFF tag %d", ErrInvalid, tag)
		}
		d.entry[tag] = entry
	}
	return d, nil
}

// tiffReadAtExact 按指定偏移从io.ReaderAt精确读取目标字节长度，保留取消与预算错误
// 入参: ctx 取消Context, ra 按需随机读取器, dst 目标缓冲, offset 起始偏移
// 返回: error 取消、预算或读取截断错误
func tiffReadAtExact(ctx context.Context, ra io.ReaderAt, dst []byte, offset int64) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	if len(dst) == 0 {
		return nil
	}
	n, err := ra.ReadAt(dst, offset)
	if err != nil && !(err == io.EOF && n == len(dst)) {
		if errors.Is(err, ErrLimit) || errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
			return err
		}
		return fmt.Errorf("%w: TIFF read", ErrInvalid)
	}
	if n != len(dst) {
		return fmt.Errorf("%w: truncated TIFF data", ErrInvalid)
	}
	return checkContext(ctx)
}

// readTIFFDirectoryAt 通过io.ReaderAt按需读取经典TIFF头及首个IFD目录，不读取后续目录或像素数据
// 入参: ctx 取消Context, ra 按需随机读取器, size 逻辑文件总字节数
// 返回: *tiffDirectory 按需读取目录, error 取消、头结构或资源错误
func readTIFFDirectoryAt(ctx context.Context, ra io.ReaderAt, size int64) (*tiffDirectory, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if size < 8 {
		return nil, fmt.Errorf("%w: TIFF header", ErrInvalid)
	}
	var head [8]byte
	if err := tiffReadAtExact(ctx, ra, head[:], 0); err != nil {
		return nil, err
	}
	d := &tiffDirectory{ra: ra, size: uint64(size), ctx: ctx, entry: make(map[uint16][]byte)}
	switch string(head[:2]) {
	case "II":
		d.order = binary.LittleEndian
	case "MM":
		d.order = binary.BigEndian
	default:
		return nil, fmt.Errorf("%w: TIFF byte order", ErrInvalid)
	}
	if d.order.Uint16(head[2:]) != 42 {
		return nil, fmt.Errorf("%w: TIFF version", ErrUnsupported)
	}
	offset := uint64(d.order.Uint32(head[4:]))
	if offset < 8 || offset+2 > d.size {
		return nil, fmt.Errorf("%w: TIFF directory offset", ErrInvalid)
	}
	var countBuf [2]byte
	if err := tiffReadAtExact(ctx, ra, countBuf[:], int64(offset)); err != nil {
		return nil, err
	}
	count := uint64(d.order.Uint16(countBuf[:]))
	if count > 4096 {
		return nil, fmt.Errorf("%w: TIFF directory entries", ErrLimit)
	}
	if count == 0 || offset+2+count*12+4 > d.size {
		return nil, fmt.Errorf("%w: TIFF directory size", ErrInvalid)
	}
	rawEntries := make([]byte, int(count*12))
	if err := tiffReadAtExact(ctx, ra, rawEntries, int64(offset+2)); err != nil {
		return nil, err
	}
	for i := range count {
		entry := rawEntries[i*12 : (i+1)*12]
		tag := d.order.Uint16(entry)
		if d.entry[tag] != nil {
			return nil, fmt.Errorf("%w: duplicate TIFF tag %d", ErrInvalid, tag)
		}
		d.entry[tag] = entry
	}
	return d, nil
}

// parseTIFFHeaderWithWarning 按警告回调解析并校验TIFF首个IFD目录头部标签
// 入参: data 完整TIFF图像字节, part 所属图像部件URI, warning 非标准恢复警告回调
// 返回: *tiffHeader 已校验TIFF头元数据, error 目录、标签、压缩或能力错误
func parseTIFFHeaderWithWarning(data []byte, part string, warning func(Diagnostic)) (*tiffHeader, error) {
	d, err := readTIFFDirectory(data)
	if err != nil {
		return nil, err
	}
	return parseTIFFHeaderFromDirectoryWithWarning(d, part, warning)
}

// parseTIFFHeaderFromDirectoryWithWarning 按警告回调从已读取的首个TIFF目录解析头元数据，按ECMA-388忽略Tag 274方向
// 入参: d 已读取的TIFF首目录, part 所属图像部件URI, warning 非标准恢复警告回调
// 返回: *tiffHeader 已校验TIFF头元数据, error 标签、压缩或能力错误
func parseTIFFHeaderFromDirectoryWithWarning(d *tiffDirectory, part string, warning func(Diagnostic)) (*tiffHeader, error) {
	width, err := d.number(256, 0, true)
	if err != nil {
		return nil, err
	}
	height, err := d.number(257, 0, true)
	if err != nil {
		return nil, err
	}
	if width == 0 || height == 0 {
		return nil, fmt.Errorf("%w: empty TIFF image", ErrInvalid)
	}
	if width > rasterMaxDimension || height > rasterMaxDimension {
		return nil, fmt.Errorf("%w: TIFF image dimensions", ErrLimit)
	}
	compression, err := d.number(259, 1, false)
	if err != nil {
		return nil, err
	}
	if compression != 1 && compression != 2 && compression != 3 && compression != 4 && compression != 5 && compression != 6 && compression != 7 && compression != 8 && compression != 32773 && compression != 32946 {
		return nil, fmt.Errorf("%w: TIFF compression %d", ErrUnsupported, compression)
	}
	if d.entry[262] == nil {
		return nil, fmt.Errorf("%w: missing TIFF photometric interpretation", ErrInvalid)
	}
	photo, err := d.number(262, 0, false)
	if err != nil {
		return nil, err
	}
	jpegCompression := compression == 6 || compression == 7
	if photo > 3 && photo != 5 && photo != 6 {
		return nil, fmt.Errorf("%w: TIFF photometric interpretation %d", ErrUnsupported, photo)
	}
	channels, err := d.number(277, 1, false)
	if err != nil {
		return nil, err
	}
	base := uint32(1)
	if photo == 2 || photo == 6 {
		base = 3
	}
	if photo == 5 {
		base = 4
		inkSet, e := d.number(332, 1, false)
		if e != nil {
			return nil, e
		}
		inks, e := d.number(334, 4, false)
		if e != nil {
			return nil, e
		}
		if inkSet != 1 {
			return nil, fmt.Errorf("%w: TIFF separated ink set", ErrUnsupported)
		}
		if inks != 4 {
			return nil, fmt.Errorf("%w: TIFF CMYK ink count", ErrInvalid)
		}
	}
	if channels < base || channels > base+1 || photo == 3 && channels != 1 {
		return nil, fmt.Errorf("%w: TIFF sample count", ErrUnsupported)
	}
	sampleFormat := uint32(1)
	if d.entry[339] != nil {
		field, _, e := d.field(339, int(channels), false)
		if e != nil {
			return nil, e
		}
		sampleFormat = uint32(d.order.Uint16(field))
		if sampleFormat < 1 || sampleFormat > 3 {
			return nil, fmt.Errorf("%w: TIFF sample format", ErrUnsupported)
		}
		for i := 1; i < int(channels); i++ {
			if uint32(d.order.Uint16(field[2*i:])) != sampleFormat {
				return nil, fmt.Errorf("%w: mixed TIFF sample formats", ErrUnsupported)
			}
		}
	}
	bits := uint32(1)
	if d.entry[258] != nil {
		field, _, e := d.field(258, int(channels), false)
		if e != nil {
			return nil, e
		}
		bits = uint32(d.order.Uint16(field))
		for i := 1; i < int(channels); i++ {
			if uint32(d.order.Uint16(field[2*i:])) != bits {
				return nil, fmt.Errorf("%w: mixed TIFF sample depths", ErrUnsupported)
			}
		}
	}
	switch sampleFormat {
	case 1:
		if bits != 1 && bits != 4 && bits != 8 && bits != 16 || (photo == 2 || photo == 5 || photo == 6) && bits < 8 || photo == 3 && bits == 16 || channels > base && bits < 8 {
			return nil, fmt.Errorf("%w: TIFF sample depth", ErrUnsupported)
		}
	case 2:
		if bits != 8 && bits != 16 || photo == 3 || photo == 6 {
			return nil, fmt.Errorf("%w: TIFF signed sample depth", ErrUnsupported)
		}
	case 3:
		if bits != 32 || photo == 3 || photo == 6 {
			return nil, fmt.Errorf("%w: TIFF floating sample depth", ErrUnsupported)
		}
	}
	alpha := uint32(0)
	if d.entry[338] != nil {
		if channels != base+1 {
			return nil, fmt.Errorf("%w: unexpected TIFF extra sample", ErrInvalid)
		}
		alpha, err = d.number(338, 0, false)
		if err != nil {
			return nil, err
		}
		if alpha > 2 {
			return nil, fmt.Errorf("%w: TIFF alpha interpretation", ErrUnsupported)
		}
	} else if channels > base {
		return nil, fmt.Errorf("%w: missing TIFF ExtraSamples", ErrInvalid)
	}
	dpi, err := d.resolution(part, warning)
	if err != nil {
		return nil, err
	}
	colorChannels := 3
	colorSpace := ImageColorRGB
	if photo <= 1 {
		colorChannels = 1
		colorSpace = ImageColorGray
	} else if photo == 5 {
		colorChannels = 4
		colorSpace = ImageColorCMYK
	}
	bitDepth := int(bits)
	if photo == 3 {
		bitDepth = 16
	}
	return &tiffHeader{
		dir:             d,
		width:           width,
		height:          height,
		compression:     compression,
		jpegCompression: jpegCompression,
		photo:           photo,
		channels:        channels,
		base:            base,
		sampleFormat:    sampleFormat,
		bits:            bits,
		alpha:           alpha,
		dpi:             dpi,
		colorChannels:   colorChannels,
		colorSpace:      colorSpace,
		bitDepth:        bitDepth,
	}, nil
}

// tiffHeaderToImageInfo 将已校验的TIFF首目录头信息转换为ImageInfo，按ECMA-388保持原始像素宽高与DPI
// 入参: hdr 已校验TIFF头元数据, part 部件包根URI, media 内容类型
// 返回: *ImageInfo 图像头信息
func tiffHeaderToImageInfo(hdr *tiffHeader, part, media string) *ImageInfo {
	return &ImageInfo{
		Part:          part,
		ContentType:   media,
		Width:         int(hdr.width),
		Height:        int(hdr.height),
		DPIX:          hdr.dpi.X,
		DPIY:          hdr.dpi.Y,
		ColorSpace:    hdr.colorSpace,
		HasAlpha:      hdr.alpha != 0,
		BitDepth:      hdr.bitDepth,
		IsFloat:       hdr.sampleFormat == 3,
		Orientation:   1,
		HasICCProfile: hdr.dir.entry[34675] != nil,
	}
}

// readTIFFImageInfoWithWarning 按警告回调解析TIFF首个IFD目录标签返回轻量图像元数据
// 入参: data 完整TIFF图像字节, part 部件包根URI, media 内容类型, warning 非标准恢复警告回调
// 返回: *ImageInfo 图像头信息, error 目录、标签或能力错误
func readTIFFImageInfoWithWarning(data []byte, part, media string, warning func(Diagnostic)) (*ImageInfo, error) {
	collect, flush := newWarningBuffer(warning)
	hdr, err := parseTIFFHeaderWithWarning(data, part, collect)
	if err != nil {
		return nil, err
	}
	flush()
	return tiffHeaderToImageInfo(hdr, part, media), nil
}

// readTIFFImageInfoAtWithWarning 按警告回调基于io.ReaderAt读取TIFF首个IFD目录标签返回轻量元数据
// 入参: ctx 取消Context, ra 图像按需随机读取器, size 图像逻辑总字节数, part 部件包根URI, media 内容类型, warning 非标准恢复警告回调
// 返回: *ImageInfo 图像头信息, error 取消、预算、目录、标签或能力错误
func readTIFFImageInfoAtWithWarning(ctx context.Context, ra io.ReaderAt, size int64, part, media string, warning func(Diagnostic)) (*ImageInfo, error) {
	d, err := readTIFFDirectoryAt(ctx, ra, size)
	if err != nil {
		return nil, err
	}
	collect, flush := newWarningBuffer(warning)
	hdr, err := parseTIFFHeaderFromDirectoryWithWarning(d, part, collect)
	if err != nil {
		return nil, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	flush()
	return tiffHeaderToImageInfo(hdr, part, media), nil
}

// parseTIFFDecodeSpec 统一校验TIFF目录样本布局、ICC配置、预测器、传真、YCbCr与JPEG参数及全部块偏移，供整图与流式解码共用
// 当allowJPEG为false且遇到JPEG压缩时返回nil规格与nil错误，提示流式路径平滑回退整图解码
// 入参: ctx 取消上下文, data 完整TIFF字节, maxPixels 像素容量上限, profileLimit ICC配置字节上限，零采用64MiB, allowJPEG 是否允许JPEG压缩, part 所属图像部件URI, warning 非标准恢复警告回调
// 返回: *tiffDecodeSpec 已校验解码规格, error 结构、能力、资源或取消错误
func parseTIFFDecodeSpec(ctx context.Context, data []byte, maxPixels, profileLimit uint64, allowJPEG bool, part string, warning func(Diagnostic)) (*tiffDecodeSpec, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	hdr, err := parseTIFFHeaderWithWarning(data, part, warning)
	if err != nil {
		return nil, err
	}
	if !allowJPEG && hdr.jpegCompression {
		return nil, nil
	}
	d := hdr.dir
	width, height := hdr.width, hdr.height
	pixels := uint64(width) * uint64(height)
	if pixels > maxPixels || pixels > uint64(^uint(0)>>1)/8 {
		return nil, fmt.Errorf("%w: decoded TIFF pixels", ErrLimit)
	}
	compression, jpegCompression := hdr.compression, hdr.jpegCompression
	photo, channels, base := hdr.photo, hdr.channels, hdr.base
	sampleFormat, bits, alpha := hdr.sampleFormat, hdr.bits, hdr.alpha
	var sMin, sMax [5]float64
	var hasSMin, hasSMax bool
	if sampleFormat == 2 {
		defaultMin, defaultMax := -128.0, 127.0
		if bits == 16 {
			defaultMin, defaultMax = -32768.0, 32767.0
		}
		for i := range int(channels) {
			sMin[i], sMax[i] = defaultMin, defaultMax
		}
		if d.entry[340] != nil {
			values, err := d.sampleRange(340, int(channels))
			if err != nil {
				return nil, err
			}
			copy(sMin[:], values)
			hasSMin = true
		}
		if d.entry[341] != nil {
			values, err := d.sampleRange(341, int(channels))
			if err != nil {
				return nil, err
			}
			copy(sMax[:], values)
			hasSMax = true
		}
		for i := range int(channels) {
			if !finite2(sMin[i], sMax[i]) || sMax[i] <= sMin[i] {
				return nil, fmt.Errorf("%w: TIFF signed sample range", ErrInvalid)
			}
		}
	}
	fillOrder, err := d.number(266, 1, false)
	if err != nil {
		return nil, err
	}
	if fillOrder != 1 && fillOrder != 2 {
		return nil, fmt.Errorf("%w: TIFF fill order", ErrInvalid)
	}
	if fillOrder == 2 && bits != 1 {
		return nil, fmt.Errorf("%w: TIFF low-bit-order sample format", ErrUnsupported)
	}
	planar, err := d.number(284, 1, false)
	if err != nil {
		return nil, err
	}
	if planar != 1 && planar != 2 {
		return nil, fmt.Errorf("%w: TIFF planar configuration", ErrInvalid)
	}
	if profileLimit == 0 {
		profileLimit = 64 << 20
	}
	profile, err := d.byteField(34675, profileLimit)
	if err != nil {
		return nil, err
	}
	if profile != nil && len(profile) == 0 {
		return nil, fmt.Errorf("%w: empty TIFF ICC profile", ErrInvalid)
	}
	if d.entry[34665] != nil {
		offset, e := d.number(34665, 0, true)
		if e != nil {
			return nil, e
		}
		if e = exifImageColor(data, d.order, uint64(offset)); e != nil {
			return nil, e
		}
	}
	predictor, err := d.number(317, 1, false)
	if err != nil {
		return nil, err
	}
	if predictor < 1 || predictor > 3 || predictor == 2 && (sampleFormat == 3 || bits < 8) || predictor == 3 && (sampleFormat != 3 || bits != 32) {
		return nil, fmt.Errorf("%w: TIFF predictor", ErrUnsupported)
	}
	fax := compression >= 2 && compression <= 4
	faxOptions := uint32(0)
	if fax {
		if bits != 1 || channels != 1 || photo > 1 || predictor != 1 || sampleFormat != 1 {
			return nil, fmt.Errorf("%w: TIFF fax sample layout", ErrInvalid)
		}
		if compression == 3 || compression == 4 {
			tag := uint16(292)
			if compression == 4 {
				tag = 293
			}
			faxOptions, err = d.number(tag, 0, true)
			if err != nil {
				return nil, err
			}
		}
	}
	var ycbcr tiffYCbCrSpec
	subX, subY := 1, 1
	if !jpegCompression && photo == 6 {
		ycbcr, err = d.parseNonJPEGYCbCr(bits, channels, base, predictor)
		if err != nil {
			return nil, err
		}
		subX, subY = ycbcr.subX, ycbcr.subY
	}
	var jpegTables tiffJPEGTable
	var legacy tiffLegacyJPEG
	var legacyExtra tiffLegacyExtraJPEG
	if jpegCompression {
		if photo == 3 || predictor != 1 || sampleFormat != 1 || planar == 2 && channels > 1 || channels != base && photo != 2 && photo != 5 {
			return nil, fmt.Errorf("%w: TIFF JPEG sample layout", ErrUnsupported)
		}
		if photo == 6 {
			if bits != 8 {
				return nil, fmt.Errorf("%w: TIFF JPEG YCbCr precision", ErrUnsupported)
			}
			if err := d.jpegColor(); err != nil {
				return nil, err
			}
		}
		if compression == 7 {
			jpegTables, err = d.jpegTables()
			if err != nil {
				return nil, err
			}
		}
		if compression == 6 {
			if channels > 4 {
				legacyExtra, err = d.legacyExtraJPEG(width, height, channels, bits)
			} else {
				legacy, err = d.legacyJPEG(width, height, photo, channels, bits)
			}
			if err != nil {
				return nil, err
			}
		}
	}
	workBudget := tiffWorkBudget(uint64(len(data)), pixels, maxPixels)
	layout, err := d.imageLayout(width, height, channels, bits, compression, planar, subX, subY, workBudget)
	if err != nil {
		return nil, err
	}
	var palette []byte
	if photo == 3 {
		palette, _, err = d.field(320, 3*(1<<bits), false)
		if err != nil {
			return nil, err
		}
	}
	tableBytes := uint64(len(jpegTables.data)) + uint64(len(legacy.tables))
	rawLimit := uint64(len(data))
	if pixels <= (math.MaxUint64-rawLimit)/8 {
		rawLimit += pixels * 8
	} else {
		rawLimit = math.MaxUint64
	}
	blockOverhead := uint64(layout.count) * 64
	if rawLimit <= math.MaxUint64-blockOverhead {
		rawLimit += blockOverhead
	} else {
		rawLimit = math.MaxUint64
	}
	var rawBytes, totalWork uint64
	for i := range layout.count {
		if i&1023 == 0 {
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
		}
		offset, size := layout.block(d, i)
		if offset > uint64(len(data)) || size > uint64(len(data))-offset {
			return nil, fmt.Errorf("%w: TIFF block offset", ErrInvalid)
		}
		if rawBytes > math.MaxUint64-size {
			return nil, fmt.Errorf("%w: TIFF block work", ErrLimit)
		}
		rawBytes += size
		step := size + tableBytes + 64
		if totalWork > math.MaxUint64-step {
			return nil, fmt.Errorf("%w: TIFF block work", ErrLimit)
		}
		totalWork += step
		if rawBytes > rawLimit || totalWork > workBudget {
			return nil, fmt.Errorf("%w: TIFF block work", ErrLimit)
		}
	}
	return &tiffDecodeSpec{
		hdr:         hdr,
		layout:      layout,
		format:      tiffPixelFormat{order: d.order, photo: photo, bits: bits, channels: channels, alpha: alpha, sampleFormat: sampleFormat, palette: palette, hasSMin: hasSMin, hasSMax: hasSMax, sMin: sMin, sMax: sMax, ycbcr: ycbcr},
		profile:     profile,
		fillOrder:   fillOrder,
		predictor:   predictor,
		fax:         fax,
		faxOptions:  faxOptions,
		jpegTables:  jpegTables,
		legacy:      legacy,
		legacyExtra: legacyExtra,
	}, nil
}

// decodeTIFFImageWithWarning 按警告回调解码首个目录的条带或分块图像，保持16位颜色及独立透明度并响应上下文取消
// 入参: ctx 取消上下文, data 图像字节, maxPixels 剩余像素预算, part 所属图像部件URI, warning 非标准恢复警告回调
// 返回: *rasterImage 图像与分辨率, error 数据、能力、资源或取消错误
func decodeTIFFImageWithWarning(ctx context.Context, data []byte, maxPixels uint64, part string, warning func(Diagnostic)) (*rasterImage, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	collect, flush := newWarningBuffer(warning)
	spec, err := parseTIFFDecodeSpec(ctx, data, maxPixels, 64<<20, true, part, collect)
	if err != nil {
		return nil, err
	}
	hdr := spec.hdr
	d, layout, format := hdr.dir, spec.layout, spec.format
	width, height := hdr.width, hdr.height
	compression, jpegCompression := hdr.compression, hdr.jpegCompression
	photo, channels, base := hdr.photo, hdr.channels, hdr.base
	sampleFormat, bits, alpha := hdr.sampleFormat, hdr.bits, hdr.alpha
	fillOrder, predictor, fax, faxOptions := spec.fillOrder, spec.predictor, spec.fax, spec.faxOptions
	jpegTables, legacy, legacyExtra := spec.jpegTables, spec.legacy, spec.legacyExtra
	result := &rasterImage{
		dpi:         hdr.dpi,
		channels:    hdr.colorChannels,
		profile:     spec.profile,
		colorSpace:  hdr.colorSpace,
		hasAlpha:    alpha != 0,
		bitDepth:    hdr.bitDepth,
		floating:    sampleFormat == 3,
		orientation: 1,
	}
	bounds := image.Rect(0, 0, int(width), int(height))
	var out64 *image.NRGBA64
	if sampleFormat == 3 {
		result.native, err = newTIFFFloatComponents(bounds, hdr.colorChannels, alpha != 0, maxPixels)
		if err != nil {
			return nil, err
		}
		result.linear = photo != 5
	} else if photo == 5 {
		result.native, err = newImageComponents(bounds, 4, alpha != 0, maxPixels)
		if err != nil {
			return nil, err
		}
	} else if jpegCompression && photo == 6 && layout.count == 1 && layout.region(0) == bounds && channels == base {
	} else {
		result.pixels, _ = allocateTIFFPixelImage(bounds, &format, jpegCompression)
		out64, _ = result.pixels.(*image.NRGBA64)
	}
	var buffer, combined, floatScratch, reverseScratch []byte
	if !jpegCompression {
		buffer = make([]byte, layout.blockBufferSize())
		if layout.planes > 1 && !(photo == 6 && (layout.ycbcrSubX > 1 || layout.ycbcrSubY > 1)) {
			combined = make([]byte, layout.rowBytes*layout.planes)
		}
		if predictor == 3 {
			floatScratch = make([]byte, layout.rowBytes)
		}
	}
	var jpegFrame tiffJPEGTable
	subsampledYCbCr := !jpegCompression && photo == 6 && (layout.ycbcrSubX > 1 || layout.ycbcrSubY > 1)
	for i := range layout.blocksPerPlane {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		region := layout.region(i)
		visible := region.Intersect(bounds)
		if jpegCompression {
			offset, size := layout.block(d, i)
			block := data[offset : offset+size]
			if compression == 6 {
				if legacyExtra.stream.data != nil {
					if layout.count != 1 || region.Dx() != int(width) || region.Dy() != int(height) {
						return nil, fmt.Errorf("%w: TIFF multiscan interchange block mapping", ErrUnsupported)
					}
					if !bytes.Equal(block, legacyExtra.entropy) {
						return nil, fmt.Errorf("%w: TIFF multiscan interchange strip data", ErrInvalid)
					}
					if err := d.jpegBlock(ctx, result, legacyExtra.stream.data, tiffJPEGTable{}, &jpegFrame, region, layout.tiled, photo, bits, maxPixels); err != nil {
						return nil, err
					}
					continue
				}
				if legacy.lossless {
					if channels != base {
						raw, err := tiffJPEGSampleBufferWithLimit(region, int(channels), maxPixels)
						if err != nil {
							return nil, err
						}
						if err := legacy.losslessBlockDecode(ctx, raw, block, raw.bounds(), photo, nil); err != nil {
							return nil, err
						}
						format.writeJPEGSamples(result, raw.native, region)
						continue
					}
					if err := legacy.losslessBlockDecode(ctx, result, block, region, photo, nil); err != nil {
						return nil, err
					}
					continue
				}
				if legacy.interchange && layout.tiled && region.Dx() < int(width) && region.Dy() != 8*int(legacy.sampling[0]&15) {
					return nil, fmt.Errorf("%w: TIFF JPEG interchange tile height", ErrInvalid)
				}
				block, err = legacy.stream(block, region)
				if err != nil {
					return nil, err
				}
			}
			if err := d.jpegBlock(ctx, result, block, jpegTables, &jpegFrame, region, layout.tiled, photo, bits, maxPixels); err != nil {
				return nil, err
			}
			continue
		}
		planeOffsets, planeNeedRev, err := decodeTIFFBlockPlanes(ctx, buffer, data, d, layout, i, region, compression, fillOrder, fax, faxOptions, &reverseScratch)
		if err != nil {
			return nil, err
		}
		if subsampledYCbCr {
			for y := range visible.Dy() {
				if y&63 == 0 {
					if err := checkContext(ctx); err != nil {
						return nil, err
					}
				}
				format.writeSubsampledYCbCrRow(out64, visible.Min.X, visible.Min.Y+y, visible.Dx(), y, layout, buffer, planeOffsets)
			}
			continue
		}
		planeSize := layout.rowBytes * region.Dy()
		for y := range visible.Dy() {
			if y&63 == 0 {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
			}
			for plane := range layout.planes {
				row := buffer[planeOffsets[plane]+y*layout.rowBytes : planeOffsets[plane]+(y+1)*layout.rowBytes]
				if planeNeedRev[plane] {
					reverseTIFFBits(row)
				}
				if predictor == 2 {
					restoreTIFFPredictor(row, layout.rowChannels, int(bits), d.order)
				} else if predictor == 3 {
					restoreTIFFFloatPredictor(row, floatScratch, layout.rowChannels, d.order)
				}
			}
			row := buffer[y*layout.rowBytes : (y+1)*layout.rowBytes]
			if layout.planes > 1 {
				interleaveTIFFPlaneRows(combined, buffer, planeSize, layout.rowBytes, y, visible.Dx(), layout.planes, int(bits/8))
				row = combined
			}
			if sampleFormat == 3 {
				if err := format.writeFloatRange(result.native, visible.Min.X, visible.Min.Y+y, visible.Dx(), row); err != nil {
					return nil, err
				}
			} else if result.native != nil {
				format.writeComponentRange(result.native, visible.Min.X, visible.Min.Y+y, visible.Dx(), row)
			} else {
				format.writeRowImage(result.pixels, visible.Min.X, visible.Min.Y+y, visible.Dx(), row)
			}
		}
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	flush()
	return result, nil
}

// decodeTIFFBlockPlanes 在取消检查下解压单个条带或图块的全部平面到复用缓冲并记录各平面偏移及解包后位反转标记
// 入参: ctx 取消上下文, buffer 复用解压缓冲, data 完整TIFF字节, d 目录, layout 存储布局, blockIdx 平面内块号, region 块矩形, compression 压缩标识, fillOrder 位序标识, fax 是否传真压缩, faxOptions 传真选项, reverseScratch 可复用位反转临时缓冲
// 返回: [5]int 各平面起始偏移, [5]bool 各平面是否需逐行反转位序, error 解码或取消错误
func decodeTIFFBlockPlanes(ctx context.Context, buffer, data []byte, d *tiffDirectory, layout tiffLayout, blockIdx int, region image.Rectangle, compression, fillOrder uint32, fax bool, faxOptions uint32, reverseScratch *[]byte) ([5]int, [5]bool, error) {
	var offsets [5]int
	var needRev [5]bool
	pos := 0
	for plane := range layout.planes {
		if err := checkContext(ctx); err != nil {
			return offsets, needRev, err
		}
		planeSize, packRowBytes := layout.planeBufferSize(plane, region.Dy())
		offsets[plane] = pos
		strip := buffer[pos : pos+planeSize]
		pos += planeSize
		offset, size := layout.block(d, plane*layout.blocksPerPlane+blockIdx)
		if fax {
			if err := faxStripContext(ctx, strip, data[offset:offset+size], region.Dx(), compression, fillOrder, faxOptions); err != nil {
				return offsets, needRev, err
			}
		} else {
			rev, err := decodeTIFFBlockPayload(ctx, strip, data[offset:offset+size], compression, fillOrder, packRowBytes, reverseScratch)
			if err != nil {
				return offsets, needRev, err
			}
			needRev[plane] = rev
		}
	}
	return offsets, needRev, nil
}

// decodeTIFFImageRowsWithWarning 按警告回调增量流式解码非JPEG压缩TIFF并逐行色彩管理输出
// 入参: ctx 已规范化取消上下文, data 完整TIFF字节, maxPixels 像素容量上限, profileBudget 色彩配置字节上限, stripBudget 显式收紧的解压带内存上限，零表示跟随像素解码预算, cfg 已校验色彩转换选项, part 所属图像部件URI, warning 非标准恢复警告回调, fn 逐行消费回调
// 返回: bool 是否已由流式路径处理, error 解码、色彩、预算、回调或取消错误
func decodeTIFFImageRowsWithWarning(ctx context.Context, data []byte, maxPixels, profileBudget, stripBudget uint64, cfg ImageConvertOptions, part string, warning func(Diagnostic), fn func(y int, nrgba []byte) error) (bool, error) {
	if err := checkContext(ctx); err != nil {
		return false, err
	}
	collect, flush := newWarningBuffer(warning)
	spec, err := parseTIFFDecodeSpec(ctx, data, maxPixels, profileBudget, false, part, collect)
	if err != nil {
		return false, err
	}
	if spec == nil {
		return false, nil
	}
	hdr, layout, format := spec.hdr, spec.layout, spec.format
	d := hdr.dir
	width, height := hdr.width, hdr.height
	compression, photo, sampleFormat, bits, alpha := hdr.compression, hdr.photo, hdr.sampleFormat, hdr.bits, hdr.alpha
	fillOrder, predictor, fax, faxOptions := spec.fillOrder, spec.predictor, spec.fax, spec.faxOptions
	bandHeight := 1
	if layout.tiled {
		bandHeight = min(layout.blockHeight, int(height))
	}
	peakMem := uint64(layout.blockBufferSize())
	if layout.tiled {
		pixelBytes := uint64(tiffCompactPixelKind(&format, false))
		if sampleFormat == 3 {
			stride := uint64(hdr.colorChannels)
			if alpha != 0 {
				stride++
			}
			pixelBytes = stride * 8
		} else if photo == 5 {
			stride := uint64(4)
			if alpha != 0 {
				stride++
			}
			pixelBytes = stride * 2
		}
		peakMem += uint64(width) * uint64(bandHeight) * pixelBytes
	}
	if stripBudget > 0 && peakMem > stripBudget {
		return false, fmt.Errorf("%w: TIFF strip buffer memory budget", ErrLimit)
	}
	bandBounds := image.Rect(0, 0, int(width), bandHeight)
	bandRaster := &rasterImage{
		dpi:         hdr.dpi,
		channels:    hdr.colorChannels,
		profile:     spec.profile,
		colorSpace:  hdr.colorSpace,
		hasAlpha:    alpha != 0,
		bitDepth:    hdr.bitDepth,
		floating:    sampleFormat == 3,
		orientation: 1,
	}
	var bandOut64 *image.NRGBA64
	if sampleFormat == 3 {
		bandRaster.native, err = newTIFFFloatComponents(bandBounds, hdr.colorChannels, alpha != 0, maxPixels)
		if err != nil {
			return false, err
		}
		bandRaster.linear = photo != 5
	} else if photo == 5 {
		bandRaster.native, err = newImageComponents(bandBounds, 4, alpha != 0, maxPixels)
		if err != nil {
			return false, err
		}
	} else {
		bandRaster.pixels, _ = allocateTIFFPixelImage(bandBounds, &format, false)
		bandOut64, _ = bandRaster.pixels.(*image.NRGBA64)
	}
	sampler, err := prepareImageConvertSampler(ctx, &ImageResource{source: bandRaster}, cfg, profileBudget)
	if err != nil {
		return false, err
	}
	var bgLinear [3]float64
	bgAlpha := 0.0
	hasBG := cfg.Background != nil
	if hasBG {
		bgLinear, bgAlpha, _ = imageConvertBackground(cfg.Background)
	}
	subsampledYCbCr := photo == 6 && (layout.ycbcrSubX > 1 || layout.ycbcrSubY > 1)
	buffer := make([]byte, layout.blockBufferSize())
	var combined, floatScratch, reverseScratch []byte
	if layout.planes > 1 && !subsampledYCbCr {
		combined = make([]byte, layout.rowBytes*layout.planes)
	}
	if predictor == 3 {
		floatScratch = make([]byte, layout.rowBytes)
	}
	rowBuf := make([]byte, int(width)*4)
	outY := 0
	var jxrCache jxrRowCache
	if layout.tiled {
		tileRows := (int(height) + layout.blockHeight - 1) / layout.blockHeight
		for ty := range tileRows {
			if err := checkContext(ctx); err != nil {
				return true, err
			}
			visH := min(layout.blockHeight, int(height)-ty*layout.blockHeight)
			for tx := range layout.across {
				if err := checkContext(ctx); err != nil {
					return true, err
				}
				blockIdx := ty*layout.across + tx
				region := layout.region(blockIdx)
				visX := region.Min.X
				visW := min(region.Dx(), int(width)-visX)
				planeOffsets, planeNeedRev, err := decodeTIFFBlockPlanes(ctx, buffer, data, d, layout, blockIdx, region, compression, fillOrder, fax, faxOptions, &reverseScratch)
				if err != nil {
					return true, err
				}
				if subsampledYCbCr {
					for y := range visH {
						format.writeSubsampledYCbCrRow(bandOut64, visX, y, visW, y, layout, buffer, planeOffsets)
					}
					continue
				}
				planeSize := layout.rowBytes * region.Dy()
				for y := range visH {
					for plane := range layout.planes {
						row := buffer[planeOffsets[plane]+y*layout.rowBytes : planeOffsets[plane]+(y+1)*layout.rowBytes]
						if planeNeedRev[plane] {
							reverseTIFFBits(row)
						}
						if predictor == 2 {
							restoreTIFFPredictor(row, layout.rowChannels, int(bits), d.order)
						} else if predictor == 3 {
							restoreTIFFFloatPredictor(row, floatScratch, layout.rowChannels, d.order)
						}
					}
					row := buffer[y*layout.rowBytes : (y+1)*layout.rowBytes]
					if layout.planes > 1 {
						interleaveTIFFPlaneRows(combined, buffer, planeSize, layout.rowBytes, y, visW, layout.planes, int(bits/8))
						row = combined
					}
					if sampleFormat == 3 {
						if err := format.writeFloatRange(bandRaster.native, visX, y, visW, row); err != nil {
							return true, err
						}
					} else if bandRaster.native != nil {
						format.writeComponentRange(bandRaster.native, visX, y, visW, row)
					} else {
						format.writeRowImage(bandRaster.pixels, visX, y, visW, row)
					}
				}
			}
			for y := range visH {
				if err := checkContext(ctx); err != nil {
					return true, err
				}
				if err := convertSamplerRowToNRGBA(ctx, sampler, &jxrCache, 0, y, int(width), false, hasBG, bgLinear, bgAlpha, cfg.Negative, cfg.ColorMode, rowBuf); err != nil {
					return true, err
				}
				if err := fn(outY, rowBuf); err != nil {
					return true, err
				}
				outY++
			}
		}
		if err := checkContext(ctx); err != nil {
			return true, err
		}
		flush()
		return true, nil
	}
	for stripIdx := range layout.blocksPerPlane {
		if err := checkContext(ctx); err != nil {
			return true, err
		}
		region := layout.region(stripIdx)
		stripRows := region.Dy()
		planeOffsets, planeNeedRev, err := decodeTIFFBlockPlanes(ctx, buffer, data, d, layout, stripIdx, region, compression, fillOrder, fax, faxOptions, &reverseScratch)
		if err != nil {
			return true, err
		}
		planeSize := layout.rowBytes * stripRows
		for y := range stripRows {
			if err := checkContext(ctx); err != nil {
				return true, err
			}
			if subsampledYCbCr {
				format.writeSubsampledYCbCrRow(bandOut64, 0, 0, int(width), y, layout, buffer, planeOffsets)
			} else {
				for plane := range layout.planes {
					row := buffer[planeOffsets[plane]+y*layout.rowBytes : planeOffsets[plane]+(y+1)*layout.rowBytes]
					if planeNeedRev[plane] {
						reverseTIFFBits(row)
					}
					if predictor == 2 {
						restoreTIFFPredictor(row, layout.rowChannels, int(bits), d.order)
					} else if predictor == 3 {
						restoreTIFFFloatPredictor(row, floatScratch, layout.rowChannels, d.order)
					}
				}
				row := buffer[y*layout.rowBytes : (y+1)*layout.rowBytes]
				if layout.planes > 1 {
					interleaveTIFFPlaneRows(combined, buffer, planeSize, layout.rowBytes, y, int(width), layout.planes, int(bits/8))
					row = combined
				}
				if sampleFormat == 3 {
					if err := format.writeFloatRange(bandRaster.native, 0, 0, int(width), row); err != nil {
						return true, err
					}
				} else if bandRaster.native != nil {
					format.writeComponentRange(bandRaster.native, 0, 0, int(width), row)
				} else {
					format.writeRowImage(bandRaster.pixels, 0, 0, int(width), row)
				}
			}
			if err := convertSamplerRowToNRGBA(ctx, sampler, &jxrCache, 0, 0, int(width), false, hasBG, bgLinear, bgAlpha, cfg.Negative, cfg.ColorMode, rowBuf); err != nil {
				return true, err
			}
			if err := fn(outY, rowBuf); err != nil {
				return true, err
			}
			outY++
		}
	}
	if err := checkContext(ctx); err != nil {
		return true, err
	}
	flush()
	return true, nil
}

// restoreTIFFFloatPredictor 按TIFF技术说明3恢复浮点水平差分及大端字节平面重排
// 入参: row 当前行字节, scratch 同长临时缓冲, channels 行内通道数, order 文件字节序
func restoreTIFFFloatPredictor(row, scratch []byte, channels int, order binary.ByteOrder) {
	for i := channels; i < len(row); i++ {
		row[i] += row[i-channels]
	}
	copy(scratch, row)
	samples := len(row) / 4
	for i := range samples {
		value := uint32(scratch[i])<<24 | uint32(scratch[samples+i])<<16 | uint32(scratch[2*samples+i])<<8 | uint32(scratch[3*samples+i])
		order.PutUint32(row[i*4:], value)
	}
}

// interleaveTIFFPlaneRows 将分离平面块中的当前可见行重组为交织样本行
// 入参: dst 交织行缓冲, planes 全部平面解压缓冲, planeSize 单平面块字节数, rowBytes 单平面行字节数, y 块内行号, width 可见列数, count 平面数, sampleBytes 单样本字节数
func interleaveTIFFPlaneRows(dst, planes []byte, planeSize, rowBytes, y, width, count, sampleBytes int) {
	pixelBytes := count * sampleBytes
	for plane := range count {
		src := planes[plane*planeSize+y*rowBytes:]
		for x := range width {
			copy(dst[x*pixelBytes+plane*sampleBytes:x*pixelBytes+(plane+1)*sampleBytes], src[x*sampleBytes:(x+1)*sampleBytes])
		}
	}
}

// newTIFFFloatComponents 按浮点样本容量检查预算并分配连续扩展范围分量
// 入参: bounds 图像范围, channels 颜色通道数, alpha 是否包含透明度, maxPixels 剩余RGBA64像素容量
// 返回: *imageComponents 浮点原生分量图像, error 结构或资源错误
func newTIFFFloatComponents(bounds image.Rectangle, channels int, alpha bool, maxPixels uint64) (*imageComponents, error) {
	if bounds.Empty() || bounds.Min.X != 0 || bounds.Min.Y != 0 || channels < 1 || channels > 8 {
		return nil, fmt.Errorf("%w: image component layout", ErrInvalid)
	}
	stride := channels
	if alpha {
		stride++
	}
	count := uint64(bounds.Dx()) * uint64(bounds.Dy())
	units := uint64(stride)
	if bounds.Dx() > rasterMaxDimension || bounds.Dy() > rasterMaxDimension || count > maxPixels/units || count > uint64(^uint(0)>>1)/uint64(8*stride) {
		return nil, fmt.Errorf("%w: image component storage", ErrLimit)
	}
	return &imageComponents{bounds: bounds, channels: channels, alpha: alpha, floating: make([]float64, int(count)*stride)}, nil
}

// restoreTIFFPredictor 逐行恢复同一颜色通道的水平差分，16位样本遵循文件字节序
// 入参: row 当前行字节, channels 通道数, bits 样本位数, order 文件字节序
func restoreTIFFPredictor(row []byte, channels, bits int, order binary.ByteOrder) {
	step := channels * (bits / 8)
	if bits == 8 {
		for i := step; i < len(row); i++ {
			row[i] += row[i-step]
		}
		return
	}
	for i := step; i < len(row); i += 2 {
		order.PutUint16(row[i:], order.Uint16(row[i:])+order.Uint16(row[i-step:]))
	}
}

// reverseTIFFBits 将低位优先的二值样本恢复为内部高位优先布局，不用于LZW码字位序
// 入参: row 已解压的二值图像行
func reverseTIFFBits(row []byte) {
	for i, value := range row {
		row[i] = bits.Reverse8(value)
	}
}

// decodeTIFFBlockPayload 在取消检查下解压非传真TIFF块载荷，1-bit低位优先压缩流同时兼容标准像素位序与libtiff流位反转编码
// 入参: ctx 取消上下文, dst 目标字节, src 压缩块字节, compression 压缩标识, fillOrder 位序标识, rowBytes 每行字节数, reverseScratch 可复用位反转临时缓冲
// 返回: bool 解压后像素行是否仍需执行reverseTIFFBits, error 数据、能力或取消错误
func decodeTIFFBlockPayload(ctx context.Context, dst, src []byte, compression, fillOrder uint32, rowBytes int, reverseScratch *[]byte) (bool, error) {
	if fillOrder != 2 || compression == 1 {
		err := decodeTIFFStrip(ctx, dst, src, compression, rowBytes)
		return fillOrder == 2, err
	}
	if err := decodeTIFFStrip(ctx, dst, src, compression, rowBytes); err == nil {
		return true, nil
	} else if ctxErr := checkContext(ctx); ctxErr != nil {
		return false, ctxErr
	}
	buf := *reverseScratch
	if cap(buf) < len(src) {
		buf = make([]byte, len(src))
	} else {
		buf = buf[:len(src)]
	}
	for i, value := range src {
		buf[i] = bits.Reverse8(value)
	}
	*reverseScratch = buf
	if err := decodeTIFFStrip(ctx, dst, buf, compression, rowBytes); err != nil {
		return false, err
	}
	return false, nil
}

// decodeTIFFStrip 在取消检查下将条带解压到已限定大小的缓冲区，未压缩条带允许尾部对齐填充，拒绝不足的数据
// 入参: ctx 取消上下文, dst 目标字节, src 条带字节, compression 压缩标识, rowBytes 每行字节数
// 返回: error 数据、能力或取消错误
func decodeTIFFStrip(ctx context.Context, dst, src []byte, compression uint32, rowBytes int) error {
	switch compression {
	case 1:
		if err := checkContext(ctx); err != nil {
			return err
		}
		if len(src) < len(dst) {
			return fmt.Errorf("%w: TIFF uncompressed strip length", ErrInvalid)
		}
		copy(dst, src[:len(dst)])
		return nil
	case 5:
		return decodeTIFFLZWContext(ctx, dst, src)
	case 8, 32946:
		return decodeTIFFDeflateContext(ctx, dst, src)
	case 32773:
		return decodeTIFFPackBitsContext(ctx, dst, src, rowBytes)
	default:
		return fmt.Errorf("%w: TIFF compression %d", ErrUnsupported, compression)
	}
}

// decodeTIFFPackBits 按行解码字节游程，不允许游程跨越行边界
// 入参: dst 目标字节, src 条带字节, rowBytes 每行字节数
// 返回: error 游程或长度错误
func decodeTIFFPackBits(dst, src []byte, rowBytes int) error {
	return decodeTIFFPackBitsContext(context.Background(), dst, src, rowBytes)
}

// decodeTIFFLZW 解码高位优先的TIFF变长码，按提前扩位规则维护有界字典
// 入参: dst 目标字节, src 条带字节
// 返回: error 码字、字典或长度错误
func decodeTIFFLZW(dst, src []byte) error {
	return decodeTIFFLZWContext(context.Background(), dst, src)
}

// readTIFFLegacyHeader 读取已规范化码流的基线头，保留码表视图用于跨字段一致性检查
// 入参: data 完整码流或内部码表头
// 返回: tiffLegacyHeader 头定义, error 结构错误
func readTIFFLegacyHeader(data []byte) (tiffLegacyHeader, error) {
	var h tiffLegacyHeader
	for pos := 2; pos < len(data); {
		if data[pos] != 0xff {
			return h, fmt.Errorf("%w: TIFF JPEG header marker", ErrInvalid)
		}
		for pos < len(data) && data[pos] == 0xff {
			pos++
		}
		if len(data)-pos < 3 {
			return h, fmt.Errorf("%w: TIFF JPEG header marker length", ErrInvalid)
		}
		marker := data[pos]
		pos++
		length := int(binary.BigEndian.Uint16(data[pos:]))
		if length < 2 || length > len(data)-pos {
			return h, fmt.Errorf("%w: TIFF JPEG header length", ErrInvalid)
		}
		payload := data[pos+2 : pos+length]
		pos += length
		switch marker {
		case 0xdb, 0xc4:
			for len(payload) > 0 {
				selector := payload[0]
				payload = payload[1:]
				size := 64 * (1 + int(selector>>4))
				if marker == 0xc4 {
					if len(payload) < 16 || selector>>4 > 1 {
						return h, fmt.Errorf("%w: TIFF JPEG header Huffman table", ErrInvalid)
					}
					size = 16
					for _, count := range payload[:16] {
						size += int(count)
					}
				}
				if selector&15 > 3 || selector>>4 > 1 || size > len(payload) {
					return h, fmt.Errorf("%w: TIFF JPEG header table range", ErrInvalid)
				}
				if marker == 0xdb {
					h.quant[selector&15] = payload[:size]
				} else {
					h.huffman[int(selector&15)+int(selector>>4)*4] = payload[:size]
				}
				payload = payload[size:]
			}
		case 0xc0, 0xc3:
			h.frame = payload
		case 0xdd:
			if len(payload) != 2 {
				return h, fmt.Errorf("%w: TIFF JPEG restart header", ErrInvalid)
			}
			h.restart = binary.BigEndian.Uint16(payload)
		case 0xda:
			h.scan = payload
			return h, nil
		default:
			return h, fmt.Errorf("%w: TIFF baseline JPEG header marker", ErrInvalid)
		}
	}
	return h, nil
}

// appendTIFFJPEGMarker 写入有长度字段的JPEG标记，负载已经过调用方校验
// 入参: dst 目标码流, marker 标记编号, payload 标记负载
// 返回: []byte 追加后的码流
func appendTIFFJPEGMarker(dst []byte, marker byte, payload []byte) []byte {
	size := len(payload) + 2
	dst = append(dst, 0xff, marker, byte(size>>8), byte(size))
	return append(dst, payload...)
}

// tiffClampUint16 将浮点色彩值钳位并四舍五入为十六位无符号整数样本
// 入参: v 待量化浮点样本值
// 返回: uint16 十六位无符号样本
func tiffClampUint16(v float64) uint16 {
	if v <= 0 {
		return 0
	}
	if v >= 65535 {
		return 65535
	}
	return uint16(math.Round(v))
}

// imageUnassociateSample 还原16位原生预乘分量并四舍五入，舍弃超出单位区间的发光部分
// 入参: value 预乘分量, alpha 透明度
// 返回: uint16 非预乘单位区间分量
func imageUnassociateSample(value, alpha uint16) uint16 {
	if alpha == 0 {
		return 0
	}
	return uint16(min(65535, (uint32(value)*65535+uint32(alpha)/2)/uint32(alpha)))
}

// newTIFFFaxTree 将标准表按终止码0至63及补充码64至2560建立不可变前缀树
// 入参: codes 标准表中的二进制码字
// 返回: []tiffFaxNode 前缀树
func newTIFFFaxTree(codes []string) []tiffFaxNode {
	tree := make([]tiffFaxNode, 1, 256)
	for index, code := range codes {
		node := 0
		for _, bit := range code {
			branch := int(bit - '0')
			next := tree[node].next[branch]
			if next == 0 {
				next = uint16(len(tree))
				tree = append(tree, tiffFaxNode{})
				tree[node].next[branch] = next
			}
			node = int(next)
		}
		value := index
		if index >= 64 {
			value = (index - 63) * 64
		}
		tree[node].value = uint16(value + 1)
	}
	return tree
}

// buildTIFFFaxLUT 由游程前缀树生成十位首级直查表，超过十位的合法码字记录续查节点索引
// 入参: tree 游程霍夫曼前缀树
// 返回: [1024]tiffFaxLUTEntry 十位首级直查表
func buildTIFFFaxLUT(tree []tiffFaxNode) [1024]tiffFaxLUTEntry {
	var table [1024]tiffFaxLUTEntry
	for pattern := range 1024 {
		node := uint16(0)
		for bit := 9; bit >= 0; bit-- {
			node = tree[node].next[(pattern>>uint(bit))&1]
			if node == 0 {
				break
			}
			if tree[node].value != 0 {
				table[pattern] = tiffFaxLUTEntry{value: tree[node].value, length: uint8(10 - bit)}
				break
			}
		}
		if table[pattern].length == 0 && node != 0 {
			table[pattern] = tiffFaxLUTEntry{value: node}
		}
	}
	return table
}

// tiffFaxToggleChange 在指定列切换颜色变化点并抵消同列零长游程，保证变化点严格递增
// 入参: changes 变色点缓冲区, position 当前列号
// 返回: []int 更新后的变色点切片
func tiffFaxToggleChange(changes []int, position int) []int {
	if len(changes) > 0 && changes[len(changes)-1] == position {
		return changes[:len(changes)-1]
	}
	return append(changes, position)
}

// tiffFaxPaint 将已检查的逻辑黑色游程写入高位优先位图，白色及行尾填充保持零
// 入参: row 目标行, start 起始列, end 结束列, black 是否为黑色
func tiffFaxPaint(row []byte, start, end int, black bool) {
	if !black {
		return
	}
	for start < end && start&7 != 0 {
		row[start/8] |= 1 << uint(7-start&7)
		start++
	}
	for end-start >= 8 {
		row[start/8] = 255
		start += 8
	}
	for start < end {
		row[start/8] |= 1 << uint(7-start&7)
		start++
	}
}

// faxStrip 解码独立的MH、T.4或T.6条带，输出逻辑游程位图后由TIFF解释黑白极性
// 入参: dst 限定尺寸的位图, src 编码条带, width 有效列数, compression 压缩标识, fillOrder 编码位顺序, options T.4或T.6选项
// 返回: error 尺寸、码流、能力或资源错误
func faxStrip(dst, src []byte, width int, compression, fillOrder, options uint32) error {
	return faxStripContext(context.Background(), dst, src, width, compression, fillOrder, options)
}

// acquireTIFFZlibBytesReader 从复用池获取或新建绑定字节切片的zlib解码器
// 入参: data 压缩输入字节切片
// 返回: *tiffPooledZlibReader 池化解码包装, error 头部或初始化错误
func acquireTIFFZlibBytesReader(data []byte) (*tiffPooledZlibReader, error) {
	if cached := tiffZlibReaderPool.Get(); cached != nil {
		p := cached.(*tiffPooledZlibReader)
		p.src.Reset(data)
		if resetter, ok := p.zr.(zlib.Resetter); ok {
			if err := resetter.Reset(&p.src, nil); err != nil {
				p.src.Reset(nil)
				tiffZlibReaderPool.Put(p)
				return nil, err
			}
			return p, nil
		}
	}
	p := &tiffPooledZlibReader{}
	p.src.Reset(data)
	zr, err := zlib.NewReader(&p.src)
	if err != nil {
		p.src.Reset(nil)
		return nil, err
	}
	p.zr = zr
	return p, nil
}

// releaseTIFFZlibBytesReader 清空字节切片引用并将已关闭的zlib解码器归还复用池
// 入参: p 池化解码包装
func releaseTIFFZlibBytesReader(p *tiffPooledZlibReader) {
	if p != nil {
		p.src.Reset(nil)
		tiffZlibReaderPool.Put(p)
	}
}

// decodeTIFFDeflate 按TIFF补充规范解压zlib流，拒绝截断、超长或尾部冗余字节
// 入参: dst 目标字节, src 压缩条带或图块字节
// 返回: error zlib解压、校验或长度错误
func decodeTIFFDeflate(dst, src []byte) error {
	return decodeTIFFDeflateContext(context.Background(), dst, src)
}

// tiffJPEGBaselineLayout 判断TIFF内嵌JPEG块是否符合gfxgo原生Baseline SIMD解码条件并解析子采样比例与MCU倍率
// 入参: stream 已规范化的JPEG块元数据, photo TIFF颜色解释
// 返回: image.YCbCrSubsampleRatio 子采样枚举, int 水平MCU倍率, uint32 垂直MCU倍率, bool 是否支持gfxgo直解
func tiffJPEGBaselineLayout(stream tiffJPEGTable, photo uint32) (image.YCbCrSubsampleRatio, int, uint32, bool) {
	if stream.process != 0xc0 || stream.precision != 8 {
		return 0, 0, 0, false
	}
	switch photo {
	case 0, 1:
		if stream.components != 1 {
			return 0, 0, 0, false
		}
		return 0, 1, 1, true
	case 2:
		if stream.components != 3 || stream.sampling[0] != 0x11 || stream.sampling[1] != 0x11 || stream.sampling[2] != 0x11 {
			return 0, 0, 0, false
		}
		return image.YCbCrSubsampleRatio444, 1, 1, true
	case 5:
		if stream.components != 4 || stream.sampling != [5]byte{0x11, 0x11, 0x11, 0x11} {
			return 0, 0, 0, false
		}
		return 0, 1, 1, true
	case 6:
		if stream.components != 3 || stream.sampling[1] != 0x11 || stream.sampling[2] != 0x11 {
			return 0, 0, 0, false
		}
		switch stream.sampling[0] {
		case 0x11:
			return image.YCbCrSubsampleRatio444, 1, 1, true
		case 0x21:
			return image.YCbCrSubsampleRatio422, 2, 1, true
		case 0x12:
			return image.YCbCrSubsampleRatio440, 1, 2, true
		case 0x22:
			return image.YCbCrSubsampleRatio420, 2, 2, true
		default:
			return 0, 0, 0, false
		}
	default:
		return 0, 0, 0, false
	}
}

// scanTIFFJPEGColorMarkers 轻量无分配扫描JPEG头部的JFIF、Adobe APP14变换码及SOF0前三分量ID
// 入参: data JPEG码流
// 返回: bool 是否含JFIF标记, bool 是否含Adobe APP14标记, byte Adobe变换码, [3]byte 前三分量ID, bool 是否解析到SOF0
func scanTIFFJPEGColorMarkers(data []byte) (bool, bool, byte, [3]byte, bool) {
	n := len(data)
	if n < 2 || data[0] != 0xff || data[1] != 0xd8 {
		return false, false, 0, [3]byte{}, false
	}
	var hasJFIF, hasAdobe, hasSOF bool
	var adobeTransform byte
	var compIDs [3]byte
	for pos := 2; pos < n; {
		if data[pos] != 0xff {
			break
		}
		for pos < n && data[pos] == 0xff {
			pos++
		}
		if pos >= n {
			break
		}
		marker := data[pos]
		pos++
		if marker == 0x00 || marker == 0x01 || (marker >= 0xd0 && marker <= 0xd7) {
			continue
		}
		if marker == 0xd9 || marker == 0xda || pos+2 > n {
			break
		}
		segLen := int(binary.BigEndian.Uint16(data[pos:]))
		if segLen < 2 || pos+segLen > n {
			break
		}
		seg := data[pos+2 : pos+segLen]
		pos += segLen
		switch marker {
		case 0xe0:
			if len(seg) >= 5 && seg[0] == 'J' && seg[1] == 'F' && seg[2] == 'I' && seg[3] == 'F' && seg[4] == 0 {
				hasJFIF = true
			}
		case 0xee:
			if len(seg) >= 12 && seg[0] == 'A' && seg[1] == 'd' && seg[2] == 'o' && seg[3] == 'b' && seg[4] == 'e' {
				hasAdobe = true
				adobeTransform = seg[11]
			}
		case 0xc0:
			if !hasSOF && len(seg) >= 6 {
				nc := int(seg[5])
				if len(seg) == 6+nc*3 {
					for i := range min(nc, 3) {
						compIDs[i] = seg[6+i*3]
					}
					hasSOF = true
				}
			}
		}
	}
	return hasJFIF, hasAdobe, adobeTransform, compIDs, hasSOF
}

// tiffJPEGDecodeError 区分无效码流与标准解码器尚未提供的JPEG能力
// 入参: err 标准解码器错误
// 返回: error 带能力或数据分类的错误
func tiffJPEGDecodeError(err error) error {
	var unsupported jpeg.UnsupportedError
	if errors.As(err, &unsupported) {
		return fmt.Errorf("%w: TIFF JPEG decode: %w", ErrUnsupported, err)
	}
	return fmt.Errorf("%w: TIFF JPEG decode: %w", ErrInvalid, err)
}

// tiffJPEGSampleBuffer 为独立JPEG块分配有界原始样本，不提前解释颜色或透明度
// 入参: region 块存储矩形, channels 包含附加样本的分量数
// 返回: *rasterImage 块内原始分量, error 布局或容量错误
func tiffJPEGSampleBuffer(region image.Rectangle, channels int) (*rasterImage, error) {
	return tiffJPEGSampleBufferWithLimit(region, channels, 0)
}

// decodeTIFFJPEGPlanes 在取消检查下将顺序DCT扫描拆为独立灰度码流，复用标准库的反量化和IDCT
// 入参: ctx 取消上下文, out 原始分量缓冲, stream 已规范化的JPEG流
// 返回: error 帧、扫描、熵编码、容量或取消错误
func decodeTIFFJPEGPlanes(ctx context.Context, out *imageComponents, stream tiffJPEGTable) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	if stream.process != 0xc0 && stream.process != 0xc1 {
		return fmt.Errorf("%w: TIFF JPEG extra sample process", ErrUnsupported)
	}
	if stream.precision != 8 {
		return fmt.Errorf("%w: TIFF JPEG extra sample precision", ErrInvalid)
	}
	const planeWorkMax = uint64(1) << 30
	blocks := uint64((out.bounds.Dx()+7)/8) * uint64((out.bounds.Dy()+7)/8)
	planeBudget := min(planeWorkMax, max(uint64(rasterMaxWork), tiffWorkBudget(uint64(len(stream.data)), uint64(out.bounds.Dx())*uint64(out.bounds.Dy()), 0)))
	if blocks*uint64(out.channels)*64 > planeBudget || uint64(len(stream.data))*uint64(out.channels) > planeBudget {
		return fmt.Errorf("%w: TIFF JPEG component work", ErrLimit)
	}
	var identities [256]bool
	for c := range stream.components {
		id := stream.identities[c]
		if identities[id] {
			return fmt.Errorf("%w: duplicate TIFF JPEG frame component", ErrInvalid)
		}
		identities[id] = true
	}
	var huffman [8]losslessHuffman
	var quant [5]byte
	var seen [5]bool
	var restart uint16
	header := []byte{255, 216}
	for pos := 2; pos < len(stream.data); {
		if err := checkContext(ctx); err != nil {
			return err
		}
		start := pos
		for stream.data[pos] == 255 {
			pos++
		}
		marker := stream.data[pos]
		pos++
		if marker == 0xd9 {
			for c := range stream.components {
				if !seen[c] {
					return fmt.Errorf("%w: incomplete TIFF JPEG components", ErrInvalid)
				}
			}
			return nil
		}
		size := int(binary.BigEndian.Uint16(stream.data[pos:]))
		payload := stream.data[pos+2 : pos+size]
		pos += size
		switch marker {
		case 0xc0, 0xc1:
			for c := range stream.components {
				quant[c] = payload[8+c*3]
			}
		case 0xc4:
			for len(payload) != 0 {
				selector := payload[0]
				var h losslessHuffman
				code, index := uint32(0), 0
				for i, count := range payload[1:17] {
					h.first[i], h.count[i], h.index[i] = code, uint32(count), index
					code = (code + uint32(count)) << 1
					index += int(count)
				}
				h.symbols = payload[17 : 17+index]
				huffman[int(selector&15)+4*int(selector>>4)] = h
				payload = payload[17+index:]
			}
			header = append(header, stream.data[start:pos]...)
		case 0xdb:
			header = append(header, stream.data[start:pos]...)
		case 0xdd:
			if len(payload) != 2 {
				return fmt.Errorf("%w: TIFF JPEG restart header", ErrInvalid)
			}
			restart = binary.BigEndian.Uint16(payload)
			header = append(header, stream.data[start:pos]...)
		case 0xda:
			if len(payload) < 6 || payload[0] < 1 || payload[0] > 4 || len(payload) != 4+2*int(payload[0]) || !bytes.Equal(payload[len(payload)-3:], []byte{0, 63, 0}) {
				return fmt.Errorf("%w: TIFF sequential JPEG scan", ErrInvalid)
			}
			var components [4]int
			for i := range int(payload[0]) {
				component := -1
				for c := range stream.components {
					if stream.identities[c] == payload[1+i*2] {
						component = c
					}
				}
				if component < 0 || seen[component] {
					return fmt.Errorf("%w: TIFF sequential JPEG component coverage", ErrInvalid)
				}
				seen[component] = true
				components[i] = component
			}
			end, err := losslessJPEGEntropyEnd(stream.data, pos)
			if err != nil {
				return err
			}
			planes, err := tiffJPEGScanPlanes(stream.data[pos:end], payload, huffman, restart, int(blocks), stream.process)
			if err != nil {
				return err
			}
			for i := range int(payload[0]) {
				if err := checkContext(ctx); err != nil {
					return err
				}
				c := components[i]
				frame := []byte{8, byte(stream.height >> 8), byte(stream.height), byte(stream.width >> 8), byte(stream.width), 1, 1, 0x11, quant[c]}
				data := appendTIFFJPEGMarker(bytes.Clone(header), stream.process, frame)
				data = appendTIFFJPEGMarker(data, 0xda, []byte{1, 1, payload[2+i*2], 0, 63, 0})
				data = append(data, planes[i]...)
				data = append(data, 255, 217)
				if stream.process == 0xc0 {
					if surf, gerr := gfxgo.DecodeJPEGToSurfacePooledContext(ctx, data, gfxgo.JPEGDecodeOptions{}); gerr == nil {
						if surf.Format == gfxgo.PixelGray8 && surf.Width == out.bounds.Dx() && surf.Height == out.bounds.Dy() {
							w := out.bounds.Dx()
							for y := range out.bounds.Dy() {
								if y&63 == 0 {
									if err := checkContext(ctx); err != nil {
										surf.Release()
										return err
									}
								}
								srcRow := surf.Data[y*surf.Stride : y*surf.Stride+w]
								dstBase := y * w * out.channels
								for x := range w {
									out.values[dstBase+x*out.channels+c] = uint16(srcRow[x]) * 257
								}
							}
							surf.Release()
							continue
						}
						surf.Release()
					} else if ctxErr := checkContext(ctx); ctxErr != nil {
						return ctxErr
					}
				}
				decoded, err := jpeg.Decode(bytes.NewReader(data))
				if err != nil {
					return tiffJPEGDecodeError(err)
				}
				gray, ok := decoded.(*image.Gray)
				if !ok || gray.Bounds() != out.bounds {
					return fmt.Errorf("%w: TIFF JPEG component dimensions", ErrInvalid)
				}
				for y := range out.bounds.Dy() {
					if y&63 == 0 {
						if err := checkContext(ctx); err != nil {
							return err
						}
					}
					for x := range out.bounds.Dx() {
						out.values[(y*out.bounds.Dx()+x)*out.channels+c] = uint16(gray.GrayAt(x, y).Y) * 257
					}
				}
			}
			pos = end
		}
	}
	return fmt.Errorf("%w: missing TIFF JPEG end marker", ErrInvalid)
}

// tiffJPEGScanPlanes 按MCU顺序分离等抽样DCT分量，保留原始霍夫曼码和重启边界
// 入参: data 扫描熵编码, scan 扫描头, tables 当前霍夫曼表, restart 重启间隔, blocks MCU数量, process JPEG过程
// 返回: [4][]byte 独立分量熵编码, error 编码或扫描错误
func tiffJPEGScanPlanes(data, scan []byte, tables [8]losslessHuffman, restart uint16, blocks int, process byte) ([4][]byte, error) {
	var result [4][]byte
	var writers [4]tiffJPEGEntropyWriter
	b := losslessBits{data: data}
	last := -1
	for block := range blocks {
		if block != 0 && restart != 0 && block%int(restart) == 0 {
			var err error
			last, err = b.restart(last)
			if err != nil || last != (block/int(restart)-1)&7 {
				return result, fmt.Errorf("%w: TIFF JPEG scan restart", ErrInvalid)
			}
			for c := range int(scan[0]) {
				writers[c].finish()
				writers[c].data = append(writers[c].data, 255, byte(0xd0+last))
			}
		}
		for c := range int(scan[0]) {
			selector := scan[2+c*2]
			if selector>>4 > 3 || selector&15 > 3 || process == 0xc0 && (selector>>4 > 1 || selector&15 > 1) {
				return result, fmt.Errorf("%w: TIFF JPEG Huffman selector", ErrInvalid)
			}
			w := &writers[c]
			symbol, err := w.symbol(&b, &tables[selector>>4])
			if err != nil || symbol > 11 {
				return result, fmt.Errorf("%w: TIFF JPEG DC category", ErrInvalid)
			}
			if err := w.copy(&b, uint(symbol)); err != nil {
				return result, err
			}
			for k := 1; k < 64; {
				symbol, err := w.symbol(&b, &tables[4+int(selector&15)])
				if err != nil {
					return result, err
				}
				if symbol == 0 {
					break
				}
				size, run := symbol&15, int(symbol>>4)
				if size == 0 {
					if run != 15 || k+16 > 64 {
						return result, fmt.Errorf("%w: TIFF JPEG AC zero run", ErrInvalid)
					}
					k += 16
					continue
				}
				k += run
				if size > 10 || k >= 64 {
					return result, fmt.Errorf("%w: TIFF JPEG AC coefficient", ErrInvalid)
				}
				if err := w.copy(&b, uint(size)); err != nil {
					return result, err
				}
				k++
			}
		}
	}
	if err := b.align(); err != nil {
		return result, err
	}
	if b.pos != len(data) {
		return result, fmt.Errorf("%w: TIFF JPEG trailing scan entropy", ErrInvalid)
	}
	for c := range int(scan[0]) {
		writers[c].finish()
		result[c] = writers[c].data
	}
	return result, nil
}

// extractTIFFLegacyExtraEntropy 从原始旧式多扫描JPEG交换流定位首个SOS之后的熵编码载荷，跳过独立TEM及重启标记并校验段长边界
// 入参: source 原始JPEG交换流字节
// 返回: []byte 首个SOS至EOI前的熵编码载荷视图, error 标记或截断格式错误
func extractTIFFLegacyExtraEntropy(source []byte) ([]byte, error) {
	if len(source) < 4 || source[0] != 0xff || source[1] != 0xd8 {
		return nil, fmt.Errorf("%w: TIFF multiscan JPEG start marker", ErrInvalid)
	}
	for pos := 2; pos < len(source); {
		if source[pos] != 0xff {
			return nil, fmt.Errorf("%w: TIFF multiscan JPEG marker prefix", ErrInvalid)
		}
		for pos < len(source) && source[pos] == 0xff {
			pos++
		}
		if pos >= len(source) {
			return nil, fmt.Errorf("%w: truncated TIFF multiscan JPEG marker", ErrInvalid)
		}
		marker := source[pos]
		pos++
		if marker == 0xd9 {
			break
		}
		if marker == 0x01 || marker == 0x00 || marker == 0xd8 || marker >= 0xd0 && marker <= 0xd7 {
			continue
		}
		if pos+2 > len(source) {
			return nil, fmt.Errorf("%w: truncated TIFF multiscan JPEG segment length", ErrInvalid)
		}
		size := int(binary.BigEndian.Uint16(source[pos:]))
		if size < 2 || size > len(source)-pos {
			return nil, fmt.Errorf("%w: invalid TIFF multiscan JPEG segment length", ErrInvalid)
		}
		pos += size
		if marker == 0xda {
			end := len(source) - 2
			for end > pos && source[end-1] == 0xff {
				end--
			}
			if end < pos {
				return nil, fmt.Errorf("%w: invalid TIFF multiscan JPEG entropy range", ErrInvalid)
			}
			return source[pos:end], nil
		}
	}
	return nil, nil
}

// validateTIFFLegacyExtraScans 按扫描时的码表及分量身份核对交换流，不假定全部分量共享一个扫描
// 入参: stream 规范化交换流, definitions TIFF分量码表, predictors 预测器, points 点变换, interval TIFF重启间隔
// 返回: error 码表、覆盖或参数冲突
func validateTIFFLegacyExtraScans(stream tiffJPEGTable, definitions [3][5][]byte, predictors, points [5]uint32, interval uint16) error {
	var quant [5]byte
	var seen [5]bool
	var restart uint16
	tables := []byte{255, 216}
	for pos := 2; pos < len(stream.data); {
		start := pos
		for stream.data[pos] == 255 {
			pos++
		}
		marker := stream.data[pos]
		pos++
		if marker == 0xd9 {
			for _, covered := range seen {
				if !covered {
					return fmt.Errorf("%w: incomplete TIFF multiscan interchange", ErrInvalid)
				}
			}
			return nil
		}
		size := int(binary.BigEndian.Uint16(stream.data[pos:]))
		payload := stream.data[pos+2 : pos+size]
		pos += size
		switch marker {
		case 0xc0, 0xc3:
			for c := range 5 {
				quant[c] = payload[8+c*3]
			}
		case 0xc4, 0xdb:
			tables = append(tables, stream.data[start:pos]...)
		case 0xdd:
			if len(payload) != 2 {
				return fmt.Errorf("%w: TIFF multiscan restart header", ErrInvalid)
			}
			restart = binary.BigEndian.Uint16(payload)
		case 0xda:
			if len(payload) < 6 || payload[0] < 1 || payload[0] > 4 || len(payload) != 4+2*int(payload[0]) || restart != interval {
				return fmt.Errorf("%w: TIFF multiscan interchange scan", ErrInvalid)
			}
			header, err := readTIFFLegacyHeader(tables)
			if err != nil {
				return err
			}
			for i := range int(payload[0]) {
				c := -1
				for index := range 5 {
					if stream.identities[index] == payload[1+i*2] {
						c = index
					}
				}
				selector := payload[2+i*2]
				if c < 0 || seen[c] || selector>>4 > 3 || selector&15 > 3 {
					return fmt.Errorf("%w: TIFF multiscan interchange component", ErrInvalid)
				}
				seen[c] = true
				if !bytes.Equal(header.huffman[selector>>4], definitions[1][c]) {
					return fmt.Errorf("%w: conflicting TIFF multiscan DC table", ErrInvalid)
				}
				if stream.process == 0xc3 {
					if selector&15 != 0 || quant[c] != 0 || uint32(payload[len(payload)-3]) != predictors[c] || payload[len(payload)-2] != 0 || uint32(payload[len(payload)-1]) != points[c] {
						return fmt.Errorf("%w: conflicting TIFF multiscan prediction", ErrInvalid)
					}
				} else {
					if selector>>4 > 1 || selector&15 > 1 || quant[c] > 3 || !bytes.Equal(payload[len(payload)-3:], []byte{0, 63, 0}) || !bytes.Equal(header.quant[quant[c]], definitions[0][c]) || !bytes.Equal(header.huffman[4+int(selector&15)], definitions[2][c]) {
						return fmt.Errorf("%w: conflicting TIFF multiscan DCT definitions", ErrInvalid)
					}
				}
			}
			end, err := losslessJPEGEntropyEnd(stream.data, pos)
			if err != nil {
				return err
			}
			pos = end
		}
	}
	return fmt.Errorf("%w: missing TIFF multiscan interchange end", ErrInvalid)
}

// normalizeTIFFJPEG 校验JPEG标记，忽略TIFF不采用的APP和注释，并检查共享码表不能被条带重定义
// 入参: data JPEG数据, tables 是否为仅含码表的流, global 预加载的共享槽位
// 返回: tiffJPEGTable 规范化码流及其槽位, error 数据或能力错误
func normalizeTIFFJPEG(data []byte, tables bool, global tiffJPEGTable) (tiffJPEGTable, error) {
	if len(data) < 4 || data[0] != 0xff || data[1] != 0xd8 {
		return tiffJPEGTable{}, fmt.Errorf("%w: TIFF JPEG start marker", ErrInvalid)
	}
	value := tiffJPEGTable{data: make([]byte, 0, len(data))}
	value.data = append(value.data, 0xff, 0xd8)
	pos, sawScan := 2, false
	for pos < len(data) {
		start := pos
		if data[pos] != 0xff {
			return tiffJPEGTable{}, fmt.Errorf("%w: TIFF JPEG marker prefix", ErrInvalid)
		}
		for pos < len(data) && data[pos] == 0xff {
			pos++
		}
		if pos == len(data) {
			return tiffJPEGTable{}, fmt.Errorf("%w: truncated TIFF JPEG marker", ErrInvalid)
		}
		marker := data[pos]
		pos++
		if marker == 0xd9 {
			if pos != len(data) || !tables && !sawScan {
				return tiffJPEGTable{}, fmt.Errorf("%w: TIFF JPEG end marker", ErrInvalid)
			}
			value.data = append(value.data, 0xff, 0xd9)
			return value, nil
		}
		if marker == 1 {
			continue
		}
		if marker == 0xd8 || marker == 0 || marker >= 0xd0 && marker <= 0xd7 {
			return tiffJPEGTable{}, fmt.Errorf("%w: TIFF JPEG standalone marker", ErrInvalid)
		}
		if pos+2 > len(data) {
			return tiffJPEGTable{}, fmt.Errorf("%w: TIFF JPEG marker size", ErrInvalid)
		}
		size := int(binary.BigEndian.Uint16(data[pos:]))
		if size < 2 || size > len(data)-pos {
			return tiffJPEGTable{}, fmt.Errorf("%w: TIFF JPEG marker length", ErrInvalid)
		}
		payload := data[pos+2 : pos+size]
		pos += size
		if marker >= 0xe0 && marker <= 0xef || marker == 0xfe {
			continue
		}
		if tables && (marker == 0xcc || marker == 0xdd) {
			continue
		}
		if tables && marker != 0xdb && marker != 0xc4 {
			return tiffJPEGTable{}, fmt.Errorf("%w: TIFF JPEG table stream marker", ErrInvalid)
		}
		if marker == 0xdb || marker == 0xc4 {
			quant, huffman, err := tiffJPEGSlots(payload, marker)
			if err != nil {
				return tiffJPEGTable{}, err
			}
			if quant&global.quant != 0 || huffman&global.huffman != 0 {
				return tiffJPEGTable{}, fmt.Errorf("%w: redefined TIFF JPEG global table", ErrInvalid)
			}
			value.quant |= quant
			value.huffman |= huffman
		}
		if marker == 0xc0 || marker == 0xc1 || marker == 0xc2 || marker == 0xc3 {
			if value.process != 0 {
				return tiffJPEGTable{}, fmt.Errorf("%w: multiple TIFF JPEG frames", ErrInvalid)
			}
			value.process = marker
			if len(payload) < 6 || payload[5] == 0 || len(payload) != 6+3*int(payload[5]) {
				return tiffJPEGTable{}, fmt.Errorf("%w: TIFF JPEG frame components", ErrInvalid)
			}
			value.components = int(payload[5])
			value.precision = payload[0]
			value.height = binary.BigEndian.Uint16(payload[1:])
			value.width = binary.BigEndian.Uint16(payload[3:])
			for component := range min(value.components, len(value.sampling)) {
				value.sampling[component] = payload[7+3*component]
				value.identities[component] = payload[6+3*component]
			}
		}
		if marker == 0xdc {
			if len(payload) != 2 || binary.BigEndian.Uint16(payload) == 0 {
				return tiffJPEGTable{}, fmt.Errorf("%w: TIFF JPEG DNL marker", ErrInvalid)
			}
			return tiffJPEGTable{}, fmt.Errorf("%w: TIFF JPEG DNL marker", ErrUnsupported)
		}
		if marker != 0xdb && marker != 0xc4 && marker != 0xda && marker != 0xdd && marker != 0xc0 && marker != 0xc1 && marker != 0xc2 && marker != 0xc3 {
			return tiffJPEGTable{}, fmt.Errorf("%w: TIFF JPEG process marker %x", ErrUnsupported, marker)
		}
		value.data = append(value.data, data[start:pos]...)
		if marker == 0xda {
			if value.process == 0 {
				return tiffJPEGTable{}, fmt.Errorf("%w: TIFF JPEG scan before frame", ErrInvalid)
			}
			sawScan = true
			start = pos
			for pos < len(data) {
				if data[pos] != 0xff {
					pos++
					continue
				}
				mark := pos
				for pos < len(data) && data[pos] == 0xff {
					pos++
				}
				if pos == len(data) {
					return tiffJPEGTable{}, fmt.Errorf("%w: TIFF JPEG entropy end", ErrInvalid)
				}
				code := data[pos]
				if code == 0 || code >= 0xd0 && code <= 0xd7 {
					pos++
					continue
				}
				pos = mark
				break
			}
			value.data = append(value.data, data[start:pos]...)
		}
	}
	return tiffJPEGTable{}, fmt.Errorf("%w: missing TIFF JPEG end marker", ErrInvalid)
}

// tiffJPEGSlots 校验量化与霍夫曼定义并取得码表槽位，条带本地码表允许按扫描重定义
// 入参: data 标记负载, marker DQT或DHT标记
// 返回: uint16 量化槽位, uint16 霍夫曼槽位, error 定义错误
func tiffJPEGSlots(data []byte, marker byte) (uint16, uint16, error) {
	if len(data) == 0 {
		return 0, 0, fmt.Errorf("%w: empty JPEG table definition", ErrInvalid)
	}
	var quant, huffman uint16
	for len(data) > 0 {
		code := data[0]
		data = data[1:]
		kind, id := code>>4, code&15
		if id > 3 || kind > 1 {
			return 0, 0, fmt.Errorf("%w: TIFF JPEG table selector", ErrInvalid)
		}
		if marker == 0xdb {
			size := 64 * (1 + int(kind))
			if len(data) < size {
				return 0, 0, fmt.Errorf("%w: TIFF JPEG quantization size", ErrInvalid)
			}
			for i := 0; i < size; i += 1 + int(kind) {
				if kind == 0 && data[i] == 0 || kind == 1 && binary.BigEndian.Uint16(data[i:]) == 0 {
					return 0, 0, fmt.Errorf("%w: zero TIFF JPEG quantization value", ErrInvalid)
				}
			}
			quant |= 1 << id
			data = data[size:]
		} else {
			if len(data) < 16 {
				return 0, 0, fmt.Errorf("%w: TIFF JPEG Huffman counts", ErrInvalid)
			}
			size, available := 0, 1
			for _, count := range data[:16] {
				size += int(count)
				available = available*2 - int(count)
				if available < 0 {
					return 0, 0, fmt.Errorf("%w: oversubscribed TIFF JPEG Huffman table", ErrInvalid)
				}
			}
			if size == 0 || size > 256 || available == 0 || len(data)-16 < size {
				return 0, 0, fmt.Errorf("%w: TIFF JPEG Huffman values", ErrInvalid)
			}
			huffman |= 1 << (id + 4*kind)
			data = data[16+size:]
		}
	}
	return quant, huffman, nil
}

// decodeTIFFLosslessJPEG 在取消检查下解码压缩7的独立SOF3块，按扫描应用当前码表与预测参数并遵循TIFF颜色顺序
// 入参: ctx 取消上下文, out 目标图像, stream 已校验并载入共享码表的JPEG流, region 存储矩形, photo TIFF颜色解释
// 返回: error 帧、扫描、熵编码、能力或取消错误
func decodeTIFFLosslessJPEG(ctx context.Context, out *rasterImage, stream tiffJPEGTable, region image.Rectangle, photo uint32) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	if stream.components < 1 || stream.components > 5 || stream.precision < 2 || stream.precision > 16 {
		return fmt.Errorf("%w: TIFF lossless JPEG frame", ErrInvalid)
	}
	if photo == 6 {
		return fmt.Errorf("%w: TIFF lossless JPEG YCbCr sampling", ErrUnsupported)
	}
	var identities [256]bool
	for c := range stream.components {
		id := stream.identities[c]
		if identities[id] {
			return fmt.Errorf("%w: duplicate TIFF lossless JPEG component", ErrInvalid)
		}
		identities[id] = true
		if stream.sampling[c] != 0x11 {
			return fmt.Errorf("%w: TIFF lossless JPEG component sampling", ErrInvalid)
		}
	}
	var huffman [4]losslessHuffman
	var restart uint16
	covered, frameSeen := 0, false
	for pos := 2; pos < len(stream.data); {
		if err := checkContext(ctx); err != nil {
			return err
		}
		for pos < len(stream.data) && stream.data[pos] == 0xff {
			pos++
		}
		if pos == len(stream.data) {
			return fmt.Errorf("%w: TIFF lossless JPEG marker", ErrInvalid)
		}
		marker := stream.data[pos]
		pos++
		if marker == 0xd9 {
			if covered != stream.components || pos != len(stream.data) {
				return fmt.Errorf("%w: incomplete TIFF lossless JPEG components", ErrInvalid)
			}
			return nil
		}
		size := int(binary.BigEndian.Uint16(stream.data[pos:]))
		payload := stream.data[pos+2 : pos+size]
		pos += size
		switch marker {
		case 0xc3:
			frameSeen = true
			for c := range stream.components {
				if payload[8+c*3] != 0 {
					return fmt.Errorf("%w: TIFF lossless JPEG quantization selector", ErrInvalid)
				}
			}
		case 0xc4:
			for len(payload) != 0 {
				selector := payload[0]
				payload = payload[1:]
				length := 16
				for _, count := range payload[:16] {
					length += int(count)
				}
				if selector>>4 == 0 {
					var err error
					huffman[selector&15], err = readLosslessHuffman(payload[:length])
					if err != nil {
						return err
					}
				}
				payload = payload[length:]
			}
		case 0xdd:
			if len(payload) != 2 {
				return fmt.Errorf("%w: TIFF lossless JPEG restart header", ErrInvalid)
			}
			restart = binary.BigEndian.Uint16(payload)
		case 0xda:
			if !frameSeen || len(payload) < 4 || payload[0] == 0 || payload[0] > 4 || int(payload[0]) > stream.components-covered || len(payload) != 4+2*int(payload[0]) {
				return fmt.Errorf("%w: TIFF lossless JPEG scan", ErrInvalid)
			}
			predictor, point := uint32(payload[len(payload)-3]), uint32(payload[len(payload)-1])
			if predictor < 1 || predictor > 7 || payload[len(payload)-2] != 0 || point >= uint32(stream.precision) {
				return fmt.Errorf("%w: TIFF lossless JPEG scan parameters", ErrInvalid)
			}
			l := tiffLegacyJPEG{channels: int(payload[0]), lossless: true, bits: uint32(stream.precision), restart: restart, strictRestart: true}
			var components [4]int
			for c := range l.channels {
				id, selector := payload[1+c*2], payload[2+c*2]
				if id != stream.identities[covered+c] || selector&15 != 0 || selector>>4 > 3 || huffman[selector>>4].symbols == nil {
					return fmt.Errorf("%w: TIFF lossless JPEG scan component", ErrInvalid)
				}
				l.scanOrder[c] = byte(c)
				l.huffman[c] = huffman[selector>>4]
				l.predictor[c], l.point[c] = predictor, point
				components[c] = covered + c
			}
			end, err := losslessJPEGEntropyEnd(stream.data, pos)
			if err != nil {
				return err
			}
			if err := l.losslessBlockDecode(ctx, out, stream.data[pos:end], region, photo, components[:l.channels]); err != nil {
				return err
			}
			covered += l.channels
			pos = end
		}
	}
	return fmt.Errorf("%w: missing TIFF lossless JPEG end marker", ErrInvalid)
}

// slice 按偏移和字节数取得目录外部载荷，内存模式零拷贝切片，随机读取模式按需读取
// 入参: offset 起始偏移, size 载荷字节数
// 返回: []byte 载荷字节, error 越界、预算或取消错误
func (d *tiffDirectory) slice(offset, size uint64) ([]byte, error) {
	if d.ra != nil {
		if offset > d.size || size > d.size-offset {
			return nil, fmt.Errorf("%w: TIFF field offset", ErrInvalid)
		}
		buf := make([]byte, int(size))
		if err := tiffReadAtExact(d.ctx, d.ra, buf, int64(offset)); err != nil {
			return nil, err
		}
		return buf, nil
	}
	if offset > uint64(len(d.data)) || size > uint64(len(d.data))-offset {
		return nil, fmt.Errorf("%w: TIFF field offset", ErrInvalid)
	}
	return d.data[offset : offset+size], nil
}

// field 检查字段类型与数量后取得数据，不复制字段内容
// 入参: tag 字段标识, count 所需数量, long 是否接受LONG类型
// 返回: []byte 字段数据, int 单项字节数, error 字段错误
func (d *tiffDirectory) field(tag uint16, count int, long bool) ([]byte, int, error) {
	entry := d.entry[tag]
	if entry == nil {
		return nil, 0, fmt.Errorf("%w: missing TIFF tag %d", ErrInvalid, tag)
	}
	typ := d.order.Uint16(entry[2:])
	width := 2
	if typ == 4 && long {
		width = 4
	} else if typ != 3 {
		return nil, 0, fmt.Errorf("%w: TIFF tag %d type", ErrInvalid, tag)
	}
	if count < 0 || uint64(d.order.Uint32(entry[4:])) != uint64(count) {
		return nil, 0, fmt.Errorf("%w: TIFF tag %d count", ErrInvalid, tag)
	}
	size := uint64(count) * uint64(width)
	if size <= 4 {
		return entry[8 : 8+size], width, nil
	}
	offset := uint64(d.order.Uint32(entry[8:]))
	raw, err := d.slice(offset, size)
	if err != nil {
		if errors.Is(err, ErrLimit) || errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
			return nil, 0, err
		}
		return nil, 0, fmt.Errorf("%w: TIFF tag %d offset", ErrInvalid, tag)
	}
	return raw, width, nil
}

// byteField 读取UNDEFINED字段，保留字节流自身的编码及字节序
// 入参: tag 字段标识, limit 字节上限
// 返回: []byte 字段视图，缺省时为nil, error 字段或资源错误
func (d *tiffDirectory) byteField(tag uint16, limit uint64) ([]byte, error) {
	entry := d.entry[tag]
	if entry == nil {
		return nil, nil
	}
	if d.order.Uint16(entry[2:]) != 7 {
		return nil, fmt.Errorf("%w: TIFF byte tag %d type", ErrInvalid, tag)
	}
	size := uint64(d.order.Uint32(entry[4:]))
	if size > limit {
		return nil, fmt.Errorf("%w: TIFF byte tag %d budget", ErrLimit, tag)
	}
	if size <= 4 {
		return entry[8 : 8+size], nil
	}
	offset := uint64(d.order.Uint32(entry[8:]))
	if offset > uint64(len(d.data)) || size > uint64(len(d.data))-offset {
		return nil, fmt.Errorf("%w: TIFF byte tag %d offset", ErrInvalid, tag)
	}
	return d.data[offset : offset+size], nil
}

// number 读取单个无符号整数，字段缺省时返回指定值
// 入参: tag 字段标识, fallback 缺省值, long 是否接受LONG类型
// 返回: uint32 字段值, error 字段错误
func (d *tiffDirectory) number(tag uint16, fallback uint32, long bool) (uint32, error) {
	if d.entry[tag] == nil {
		return fallback, nil
	}
	data, width, err := d.field(tag, 1, long)
	if err != nil {
		return 0, err
	}
	return d.integer(data, width), nil
}

// integer 按字段宽度和文件字节序读取无符号整数
// 入参: data 已检查长度的数据, width 单项字节数
// 返回: uint32 字段值
func (d *tiffDirectory) integer(data []byte, width int) uint32 {
	if width == 2 {
		return uint32(d.order.Uint16(data))
	}
	return d.order.Uint32(data)
}

// resolution 读取横纵分辨率，按ECMA-388 9.1.5.3将ResolutionUnit=1与2同等按英寸解释，零值密度受警告回调控制
// 入参: part 所属图像部件URI, warning 非标准恢复警告回调
// 返回: Point 横纵分辨率, error 字段错误
func (d *tiffDirectory) resolution(part string, warning func(Diagnostic)) (Point, error) {
	unit, err := d.number(296, 2, false)
	if err != nil {
		return Point{}, err
	}
	if unit < 1 || unit > 3 {
		return Point{}, fmt.Errorf("%w: TIFF resolution unit", ErrInvalid)
	}
	value := [2]float64{96, 96}
	for i, tag := range [2]uint16{282, 283} {
		entry := d.entry[tag]
		if entry == nil {
			continue
		}
		if d.order.Uint16(entry[2:]) != 5 || d.order.Uint32(entry[4:]) != 1 {
			return Point{}, fmt.Errorf("%w: TIFF resolution field", ErrInvalid)
		}
		offset := uint64(d.order.Uint32(entry[8:]))
		raw, err := d.slice(offset, 8)
		if err != nil {
			if errors.Is(err, ErrLimit) || errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
				return Point{}, err
			}
			return Point{}, fmt.Errorf("%w: TIFF resolution offset", ErrInvalid)
		}
		n, q := d.order.Uint32(raw), d.order.Uint32(raw[4:])
		if n == 0 || q == 0 {
			if warning != nil {
				emitWarning(warning, Diagnostic{Part: part, Message: "TIFF header has zero resolution, falling back to 96 DPI"})
				value[i] = 96
				continue
			}
			return Point{}, fmt.Errorf("%w: TIFF resolution value", ErrInvalid)
		}
		value[i] = float64(n) / float64(q)
		if unit == 3 {
			value[i] *= 2.54
		}
	}
	return Point{value[0], value[1]}, nil
}

// rationalSlice 读取指定数量的RATIONAL字段为浮点数切片，字段缺省时返回present=false
// 入参: tag 字段标识, count 所需有理数个数
// 返回: []float64 浮点数切片, bool 字段是否存在, error 字段类型、数量、偏移或除零错误
func (d *tiffDirectory) rationalSlice(tag uint16, count int) ([]float64, bool, error) {
	entry := d.entry[tag]
	if entry == nil {
		return nil, false, nil
	}
	if d.order.Uint16(entry[2:]) != 5 || d.order.Uint32(entry[4:]) != uint32(count) {
		return nil, false, fmt.Errorf("%w: TIFF rational tag %d", ErrInvalid, tag)
	}
	offset := uint64(d.order.Uint32(entry[8:]))
	size := uint64(count) * 8
	if offset > uint64(len(d.data)) || size > uint64(len(d.data))-offset {
		return nil, false, fmt.Errorf("%w: TIFF rational tag %d offset", ErrInvalid, tag)
	}
	values := make([]float64, count)
	for i := range count {
		n := d.order.Uint32(d.data[offset+uint64(i)*8:])
		q := d.order.Uint32(d.data[offset+uint64(i)*8+4:])
		if q == 0 {
			return nil, false, fmt.Errorf("%w: TIFF rational tag %d denominator", ErrInvalid, tag)
		}
		values[i] = float64(n) / float64(q)
	}
	return values, true, nil
}

// parseNonJPEGYCbCr 解析非JPEG压缩YCbCr图像的色度子采样、亮度系数、参考黑白电平与色度定位并校验约束
// 入参: bits 样本位深, channels 样本通道数, base 基础颜色通道数, predictor 水平预测器标识
// 返回: tiffYCbCrSpec 已校验YCbCr参数, error 字段、预测器或能力错误
func (d *tiffDirectory) parseNonJPEGYCbCr(bits, channels, base, predictor uint32) (tiffYCbCrSpec, error) {
	if bits != 8 && bits != 16 {
		return tiffYCbCrSpec{}, fmt.Errorf("%w: TIFF YCbCr precision", ErrUnsupported)
	}
	subX, subY := 2, 2
	if d.entry[530] != nil {
		field, _, err := d.field(530, 2, false)
		if err != nil {
			return tiffYCbCrSpec{}, err
		}
		subX = int(d.order.Uint16(field))
		subY = int(d.order.Uint16(field[2:]))
	}
	if subX != 1 && subX != 2 && subX != 4 || subY != 1 && subY != 2 && subY != 4 {
		return tiffYCbCrSpec{}, fmt.Errorf("%w: TIFF YCbCr subsampling", ErrUnsupported)
	}
	if subX > 1 || subY > 1 {
		if predictor != 1 {
			return tiffYCbCrSpec{}, fmt.Errorf("%w: TIFF subsampled YCbCr predictor", ErrUnsupported)
		}
		if channels != base {
			return tiffYCbCrSpec{}, fmt.Errorf("%w: TIFF subsampled YCbCr extra sample", ErrUnsupported)
		}
	}
	pos, err := d.number(531, 1, false)
	if err != nil {
		return tiffYCbCrSpec{}, err
	}
	if pos != 1 && pos != 2 {
		return tiffYCbCrSpec{}, fmt.Errorf("%w: TIFF YCbCr positioning", ErrUnsupported)
	}
	spec := tiffYCbCrSpec{
		subX:      subX,
		subY:      subY,
		lumaRed:   0.299,
		lumaGreen: 0.587,
		lumaBlue:  0.114,
		refBW:     [6]float64{0, 255, 128, 255, 128, 255},
	}
	if bits == 16 {
		spec.refBW = [6]float64{0, 65535, 32768, 65535, 32768, 65535}
	}
	if coeffs, ok, err := d.rationalSlice(529, 3); err != nil {
		return tiffYCbCrSpec{}, err
	} else if ok {
		if coeffs[0] <= 0 || coeffs[1] <= 0 || coeffs[2] <= 0 || coeffs[0] >= 1 || coeffs[2] >= 1 {
			return tiffYCbCrSpec{}, fmt.Errorf("%w: TIFF YCbCr coefficients", ErrInvalid)
		}
		spec.lumaRed, spec.lumaGreen, spec.lumaBlue = coeffs[0], coeffs[1], coeffs[2]
	}
	if refBW, ok, err := d.rationalSlice(532, 6); err != nil {
		return tiffYCbCrSpec{}, err
	} else if ok {
		if refBW[1] == refBW[0] || refBW[3] == refBW[2] || refBW[5] == refBW[4] {
			return tiffYCbCrSpec{}, fmt.Errorf("%w: TIFF ReferenceBlackWhite range", ErrInvalid)
		}
		copy(spec.refBW[:], refBW)
	}
	return spec, nil
}

// sampleRange 解析SMinSampleValue或SMaxSampleValue的逐通道标量范围，允许单值广播到全部通道
// 入参: tag 字段标识, channels 图像样本通道数
// 返回: []float64 逐通道范围值, error 字段类型、数量、偏移或数值错误
func (d *tiffDirectory) sampleRange(tag uint16, channels int) ([]float64, error) {
	entry := d.entry[tag]
	typ := d.order.Uint16(entry[2:])
	count := d.order.Uint32(entry[4:])
	if count != 1 && int(count) != channels {
		return nil, fmt.Errorf("%w: TIFF sample range tag %d count", ErrInvalid, tag)
	}
	var width uint64
	switch typ {
	case 1, 6:
		width = 1
	case 3, 8:
		width = 2
	case 4, 9, 11:
		width = 4
	case 5, 10, 12:
		width = 8
	default:
		return nil, fmt.Errorf("%w: TIFF sample range tag %d type", ErrInvalid, tag)
	}
	size := uint64(count) * width
	var raw []byte
	if size <= 4 {
		raw = entry[8 : 8+size]
	} else {
		offset := uint64(d.order.Uint32(entry[8:]))
		if offset > uint64(len(d.data)) || size > uint64(len(d.data))-offset {
			return nil, fmt.Errorf("%w: TIFF sample range tag %d offset", ErrInvalid, tag)
		}
		raw = d.data[offset : offset+size]
	}
	result := make([]float64, channels)
	for i := range int(count) {
		slice := raw[uint64(i)*width:]
		var v float64
		switch typ {
		case 1:
			v = float64(slice[0])
		case 6:
			v = float64(int8(slice[0]))
		case 3:
			v = float64(d.order.Uint16(slice))
		case 8:
			v = float64(int16(d.order.Uint16(slice)))
		case 4:
			v = float64(d.order.Uint32(slice))
		case 9:
			v = float64(int32(d.order.Uint32(slice)))
		case 5:
			n, q := d.order.Uint32(slice), d.order.Uint32(slice[4:])
			if q == 0 {
				return nil, fmt.Errorf("%w: TIFF sample range rational denominator", ErrInvalid)
			}
			v = float64(n) / float64(q)
		case 10:
			n, q := int32(d.order.Uint32(slice)), int32(d.order.Uint32(slice[4:]))
			if q == 0 {
				return nil, fmt.Errorf("%w: TIFF sample range rational denominator", ErrInvalid)
			}
			v = float64(n) / float64(q)
		case 11:
			v = float64(math.Float32frombits(d.order.Uint32(slice)))
		case 12:
			v = math.Float64frombits(d.order.Uint64(slice))
		}
		if !finite1(v) {
			return nil, fmt.Errorf("%w: TIFF sample range non-finite value", ErrInvalid)
		}
		result[i] = v
	}
	if count == 1 {
		for i := 1; i < channels; i++ {
			result[i] = result[0]
		}
	}
	return result, nil
}

// imageLayout 校验条带与图块组织，计入分离平面、子采样YCbCr及边界填充的解码工作量和临时内存
// 入参: width 图像宽度, height 图像高度, channels 样本数, bits 样本位数, compression 压缩标识, planar 平面布局, subX 水平色度子采样因子, subY 垂直色度子采样因子, workBudget 解码工作预算
// 返回: tiffLayout 存储布局, error 字段或资源错误
func (d *tiffDirectory) imageLayout(width, height, channels, bits, compression, planar uint32, subX, subY int, workBudget uint64) (tiffLayout, error) {
	l := tiffLayout{height: int(height), blockWidth: int(width), across: 1, ycbcrSubX: subX, ycbcrSubY: subY}
	for _, tag := range []uint16{322, 323, 324, 325} {
		l.tiled = l.tiled || d.entry[tag] != nil
	}
	offsetTag, countTag := uint16(273), uint16(279)
	if l.tiled {
		for _, tag := range []uint16{273, 278, 279} {
			if d.entry[tag] != nil {
				return l, fmt.Errorf("%w: mixed TIFF strip and tile fields", ErrInvalid)
			}
		}
		for _, tag := range []uint16{322, 323, 324, 325} {
			if d.entry[tag] == nil {
				return l, fmt.Errorf("%w: missing TIFF tile tag %d", ErrInvalid, tag)
			}
		}
		w, err := d.number(322, 0, true)
		if err != nil {
			return l, err
		}
		h, err := d.number(323, 0, true)
		if err != nil {
			return l, err
		}
		multiple := uint32(16)
		if compression == 6 {
			multiple = 8
		}
		if w == 0 || h == 0 || w%multiple != 0 || h%multiple != 0 {
			return l, fmt.Errorf("%w: TIFF tile dimensions", ErrInvalid)
		}
		if w > rasterMaxDimension || h > rasterMaxDimension {
			return l, fmt.Errorf("%w: TIFF tile dimensions", ErrLimit)
		}
		l.blockWidth, l.blockHeight = int(w), int(h)
		l.across = int((uint64(width) + uint64(w) - 1) / uint64(w))
		offsetTag, countTag = 324, 325
		if d.order.Uint16(d.entry[offsetTag][2:]) != 4 {
			return l, fmt.Errorf("%w: TIFF tile offset type", ErrInvalid)
		}
	} else {
		rows, err := d.number(278, ^uint32(0), true)
		if err != nil {
			return l, err
		}
		if rows == 0 {
			return l, fmt.Errorf("%w: TIFF rows per strip", ErrInvalid)
		}
		l.blockHeight = int(min(rows, height))
	}
	planes, rowChannels := uint64(1), uint64(channels)
	if planar == 2 && channels > 1 {
		planes, rowChannels = uint64(channels), 1
	}
	down := (uint64(height) + uint64(l.blockHeight) - 1) / uint64(l.blockHeight)
	blocksPerPlane := uint64(l.across) * down
	count := blocksPerPlane * planes
	var rowBytes, chromaRowBytes, blockTotalBytes, decodedBytes uint64
	if subX > 1 || subY > 1 {
		sampleBytes := uint64(bits / 8)
		if planes == 1 {
			unitsX := (uint64(l.blockWidth) + uint64(subX) - 1) / uint64(subX)
			unitsY := (uint64(l.blockHeight) + uint64(subY) - 1) / uint64(subY)
			rowBytes = unitsX * (uint64(subX)*uint64(subY) + 2) * sampleBytes
			blockTotalBytes = rowBytes * unitsY
			if l.tiled {
				decodedBytes = blockTotalBytes * blocksPerPlane
			} else {
				totalUnitsY := (uint64(height)+uint64(subY)-1)/uint64(subY) + down
				decodedBytes = rowBytes * totalUnitsY
			}
		} else {
			rowBytes = uint64(l.blockWidth) * sampleBytes
			chromaRowBytes = ((uint64(l.blockWidth) + uint64(subX) - 1) / uint64(subX)) * sampleBytes
			chromaBlockH := (uint64(l.blockHeight) + uint64(subY) - 1) / uint64(subY)
			blockTotalBytes = rowBytes*uint64(l.blockHeight) + 2*chromaRowBytes*chromaBlockH
			if l.tiled {
				decodedBytes = blockTotalBytes * blocksPerPlane
			} else {
				totalChromaH := (uint64(height)+uint64(subY)-1)/uint64(subY) + down
				decodedBytes = rowBytes*uint64(height) + 2*chromaRowBytes*totalChromaH
			}
		}
	} else {
		rowBytes = (uint64(l.blockWidth)*rowChannels*uint64(bits) + 7) / 8
		blockTotalBytes = rowBytes * uint64(l.blockHeight) * planes
		decodedBytes = rowBytes * uint64(height) * planes
		if l.tiled {
			decodedBytes = blockTotalBytes * blocksPerPlane
		}
	}
	maxBuf := min(workBudget, uint64(^uint(0)>>1))
	if blocksPerPlane > workBudget/planes || blockTotalBytes > maxBuf || decodedBytes > workBudget || rowBytes > uint64(^uint(0)>>1)/planes || chromaRowBytes > uint64(^uint(0)>>1) {
		return l, fmt.Errorf("%w: TIFF block decoding budget", ErrLimit)
	}
	l.blocksPerPlane, l.planes, l.count, l.rowBytes, l.rowChannels, l.chromaRowBytes = int(blocksPerPlane), int(planes), int(count), int(rowBytes), int(rowChannels), int(chromaRowBytes)
	var err error
	l.offsets, l.offsetWidth, err = d.field(offsetTag, l.count, true)
	if err != nil {
		return l, err
	}
	l.counts, l.countWidth, err = d.field(countTag, l.count, true)
	if err != nil {
		return l, err
	}
	return l, nil
}

// blockBufferSize 计算单个条带或图块包含全部平面时的最大解压缓冲字节数
// 返回: int 最大解压缓冲字节数
func (l tiffLayout) blockBufferSize() int {
	total := 0
	for plane := range l.planes {
		size, _ := l.planeBufferSize(plane, l.blockHeight)
		total += size
	}
	return total
}

// planeBufferSize 计算指定平面在给定块高度下的解压字节数及PackBits行宽
// 入参: plane 平面序号, blockHeight 当前块高度
// 返回: int 平面解压字节数, int PackBits单行字节数
func (l tiffLayout) planeBufferSize(plane, blockHeight int) (int, int) {
	if l.ycbcrSubX > 1 || l.ycbcrSubY > 1 {
		if l.planes == 1 {
			unitsY := (blockHeight + l.ycbcrSubY - 1) / l.ycbcrSubY
			return l.rowBytes * unitsY, l.rowBytes
		}
		if plane == 0 {
			return l.rowBytes * blockHeight, l.rowBytes
		}
		chromaH := (blockHeight + l.ycbcrSubY - 1) / l.ycbcrSubY
		return l.chromaRowBytes * chromaH, l.chromaRowBytes
	}
	return l.rowBytes * blockHeight, l.rowBytes
}

// region 取得独立压缩块的完整矩形，图块保留图像边界外的填充范围
// 入参: index 已校验的块索引
// 返回: image.Rectangle 存储矩形
func (l tiffLayout) region(index int) image.Rectangle {
	x, y := 0, index*l.blockHeight
	if l.tiled {
		x, y = index%l.across*l.blockWidth, index/l.across*l.blockHeight
	}
	height := l.blockHeight
	if !l.tiled {
		height = min(height, l.height-y)
	}
	return image.Rect(x, y, x+l.blockWidth, y+height)
}

// block 取得已校验字段中的压缩块偏移和字节数
// 入参: d 所属目录, index 块索引
// 返回: uint64 文件偏移, uint64 字节数
func (l tiffLayout) block(d *tiffDirectory, index int) (uint64, uint64) {
	return uint64(d.integer(l.offsets[index*l.offsetWidth:], l.offsetWidth)), uint64(d.integer(l.counts[index*l.countWidth:], l.countWidth))
}

// legacyJPEG 读取TIFF/JPEG字段，码表按JPEG字节序解释，不采用应用标记的颜色定义
// 入参: width 图像宽度, height 图像高度, photo TIFF颜色解释, channels 分量数, bits 样本位数
// 返回: tiffLegacyJPEG 独立块重建参数, error 字段、码表或能力错误
func (d *tiffDirectory) legacyJPEG(width, height, photo, channels, bits uint32) (tiffLegacyJPEG, error) {
	l := tiffLegacyJPEG{channels: int(channels)}
	if d.entry[512] == nil {
		return l, fmt.Errorf("%w: missing TIFF JPEG process", ErrInvalid)
	}
	process, err := d.number(512, 0, false)
	if err != nil {
		return l, err
	}
	if process != 1 {
		if process == 14 {
			return d.legacyLosslessJPEG(width, height, photo, channels, bits)
		}
		return l, fmt.Errorf("%w: TIFF JPEG process", ErrInvalid)
	}
	if bits != 8 {
		return l, fmt.Errorf("%w: TIFF baseline JPEG precision", ErrInvalid)
	}
	if channels < 1 || channels > 4 {
		return l, fmt.Errorf("%w: TIFF JPEG component count", ErrUnsupported)
	}
	for c := range l.channels {
		l.sampling[c] = 0x11
		l.scanOrder[c] = byte(c)
	}
	if photo == 6 {
		x, y := uint32(2), uint32(2)
		if d.entry[530] != nil {
			field, _, e := d.field(530, 2, false)
			if e != nil {
				return l, e
			}
			x, y = uint32(d.order.Uint16(field)), uint32(d.order.Uint16(field[2:]))
		}
		if x != 1 && x != 2 && x != 4 || y != 1 && y != 2 && y != 4 {
			return l, fmt.Errorf("%w: TIFF JPEG sampling factors", ErrInvalid)
		}
		if x*y+2 > 10 {
			return l, fmt.Errorf("%w: TIFF JPEG MCU component blocks", ErrInvalid)
		}
		l.sampling[0] = byte(x<<4 | y)
	}
	restart, err := d.number(515, 0, false)
	if err != nil {
		return l, err
	}
	l.restart = uint16(restart)
	l.tables = []byte{0xff, 0xd8}
	var definitions [3][4][]byte
	var counts [3]int
	for kind, tag := range []uint16{519, 520, 521} {
		entry := d.entry[tag]
		if entry == nil || d.order.Uint16(entry[2:]) != 4 {
			return l, fmt.Errorf("%w: TIFF JPEG table offset field %d", ErrInvalid, tag)
		}
		field, _, e := d.field(tag, l.channels, true)
		if e != nil {
			return l, e
		}
		for c := range l.channels {
			offset := uint64(d.order.Uint32(field[c*4:]))
			size := uint64(64)
			marker := byte(0xdb)
			if tag != 519 {
				marker = 0xc4
				if offset > uint64(len(d.data)) || uint64(len(d.data))-offset < 16 {
					return l, fmt.Errorf("%w: TIFF JPEG Huffman table offset", ErrInvalid)
				}
				size = 16
				for _, count := range d.data[offset : offset+16] {
					size += uint64(count)
				}
			}
			if offset > uint64(len(d.data)) || size > uint64(len(d.data))-offset {
				return l, fmt.Errorf("%w: TIFF JPEG table range", ErrInvalid)
			}
			definition := d.data[offset : offset+size]
			id := counts[kind]
			for slot := range counts[kind] {
				if bytes.Equal(definitions[kind][slot], definition) {
					id = slot
					break
				}
			}
			selector := byte(id)
			if tag == 521 {
				selector |= 0x10
			}
			if tag != 519 && id > 1 {
				return l, fmt.Errorf("%w: TIFF baseline JPEG Huffman table count", ErrUnsupported)
			}
			switch tag {
			case 519:
				l.quant[c] = byte(id)
			case 520:
				l.dc[c] = byte(id)
			case 521:
				l.ac[c] = byte(id)
			}
			if id < counts[kind] {
				continue
			}
			definitions[kind][id] = definition
			counts[kind]++
			payload := make([]byte, 1+int(size))
			payload[0] = selector
			copy(payload[1:], d.data[offset:offset+size])
			if _, _, e := tiffJPEGSlots(payload, marker); e != nil {
				return l, e
			}
			if tag == 520 {
				for _, symbol := range payload[17:] {
					if symbol > 11 {
						return l, fmt.Errorf("%w: TIFF baseline JPEG DC category", ErrInvalid)
					}
				}
			}
			l.tables = appendTIFFJPEGMarker(l.tables, marker, payload)
		}
	}
	interchange, err := d.legacyInterchange()
	if err != nil {
		return l, err
	}
	if interchange != nil {
		stream, e := normalizeTIFFJPEG(interchange, false, tiffJPEGTable{})
		if e != nil {
			return l, e
		}
		if stream.process != 0xc0 || stream.components != l.channels || !bytes.Equal(stream.sampling[:l.channels], l.sampling[:l.channels]) {
			return l, fmt.Errorf("%w: TIFF JPEG interchange frame", ErrInvalid)
		}
		config, e := jpeg.DecodeConfig(bytes.NewReader(stream.data))
		if e != nil {
			return l, tiffJPEGDecodeError(e)
		}
		if config.Width != int(width) || config.Height != int(height) {
			return l, fmt.Errorf("%w: TIFF JPEG interchange dimensions", ErrInvalid)
		}
		if err := l.checkInterchange(stream.data); err != nil {
			return l, err
		}
		l.interchange = true
	}
	return l, nil
}

// legacyInterchange 读取可选JPEG交换码流，非零偏移必须具有完整且有界的长度字段
// 返回: []byte 码流视图，缺省时为nil, error 字段或资源错误
func (d *tiffDirectory) legacyInterchange() ([]byte, error) {
	if d.entry[513] != nil && d.order.Uint16(d.entry[513][2:]) != 4 {
		return nil, fmt.Errorf("%w: TIFF JPEG interchange offset type", ErrInvalid)
	}
	offset, err := d.number(513, 0, true)
	if err != nil || offset == 0 {
		return nil, err
	}
	if d.entry[514] == nil || d.order.Uint16(d.entry[514][2:]) != 4 {
		return nil, fmt.Errorf("%w: TIFF JPEG interchange length field", ErrInvalid)
	}
	length, err := d.number(514, 0, true)
	if err != nil {
		return nil, err
	}
	if length < 4 || uint64(offset) > uint64(len(d.data)) || uint64(length) > uint64(len(d.data))-uint64(offset) {
		return nil, fmt.Errorf("%w: TIFF JPEG interchange range", ErrInvalid)
	}
	if uint64(length) > max(uint64(rasterMaxWork), uint64(len(d.data))) {
		return nil, fmt.Errorf("%w: TIFF JPEG interchange budget", ErrLimit)
	}
	return d.data[uint64(offset) : uint64(offset)+uint64(length)], nil
}

// checkInterchange 核对交换码流和TIFF字段的逐分量码表及扫描定义，不按码表编号直接比较内容
// 入参: data 已规范化的完整交换码流
// 返回: error 冲突或结构错误
func (l *tiffLegacyJPEG) checkInterchange(data []byte) error {
	source, err := readTIFFLegacyHeader(data)
	if err != nil {
		return err
	}
	tables, err := readTIFFLegacyHeader(l.tables)
	if err != nil {
		return err
	}
	if len(source.frame) != 6+3*l.channels || source.frame[0] != 8 || len(source.scan) != 4+2*l.channels || int(source.scan[0]) != l.channels || !bytes.Equal(source.scan[len(source.scan)-3:], []byte{0, 63, 0}) || source.restart != l.restart {
		return fmt.Errorf("%w: TIFF JPEG interchange scan definition", ErrInvalid)
	}
	var seen [4]bool
	for scanIndex := range l.channels {
		identity := source.scan[1+scanIndex*2]
		component := -1
		for c := range l.channels {
			if source.frame[6+c*3] == identity {
				component = c
				break
			}
		}
		if component < 0 || seen[component] {
			return fmt.Errorf("%w: TIFF JPEG interchange component identity", ErrInvalid)
		}
		seen[component] = true
		l.scanOrder[scanIndex] = byte(component)
		quant := source.frame[8+component*3]
		selectors := source.scan[2+scanIndex*2]
		if quant > 3 || selectors>>4 > 1 || selectors&15 > 1 || len(source.quant[quant]) == 0 || len(source.huffman[selectors>>4]) == 0 || len(source.huffman[4+int(selectors&15)]) == 0 {
			return fmt.Errorf("%w: TIFF JPEG interchange table selector", ErrInvalid)
		}
		if !bytes.Equal(source.quant[quant], tables.quant[l.quant[component]]) || !bytes.Equal(source.huffman[selectors>>4], tables.huffman[l.dc[component]]) || !bytes.Equal(source.huffman[4+int(selectors&15)], tables.huffman[4+int(l.ac[component])]) {
			return fmt.Errorf("%w: conflicting TIFF JPEG interchange tables", ErrInvalid)
		}
	}
	return nil
}

// stream 将独立熵编码块重建为完整JPEG码流，重启编号转换为块内的顺序
// 入参: entropy TIFF熵编码字节, region 完整存储矩形
// 返回: []byte JPEG码流, error 码流或资源错误
func (l *tiffLegacyJPEG) stream(entropy []byte, region image.Rectangle) ([]byte, error) {
	if region.Dx() < 1 || region.Dy() < 1 || region.Dx() > 65535 || region.Dy() > 65535 {
		return nil, fmt.Errorf("%w: TIFF JPEG frame dimensions", ErrLimit)
	}
	if uint64(len(entropy))+uint64(len(l.tables))+128 > uint64(^uint(0)>>1) {
		return nil, fmt.Errorf("%w: TIFF JPEG block budget", ErrLimit)
	}
	data := make([]byte, 0, len(entropy)+len(l.tables)+128)
	data = append(data, l.tables...)
	frame := []byte{8, byte(region.Dy() >> 8), byte(region.Dy()), byte(region.Dx() >> 8), byte(region.Dx()), byte(l.channels)}
	scan := []byte{byte(l.channels)}
	for c := range l.channels {
		frame = append(frame, byte(c+1), l.sampling[c], l.quant[c])
		component := l.scanOrder[c]
		scan = append(scan, component+1, l.dc[component]<<4|l.ac[component])
	}
	data = appendTIFFJPEGMarker(data, 0xc0, frame)
	if l.restart != 0 {
		data = appendTIFFJPEGMarker(data, 0xdd, []byte{byte(l.restart >> 8), byte(l.restart)})
	}
	scan = append(scan, 0, 63, 0)
	data = appendTIFFJPEGMarker(data, 0xda, scan)
	previous, local := -1, byte(0)
	for pos := 0; pos < len(entropy); {
		if entropy[pos] != 0xff {
			data = append(data, entropy[pos])
			pos++
			continue
		}
		start := pos
		for pos < len(entropy) && entropy[pos] == 0xff {
			pos++
		}
		if pos == len(entropy) {
			return nil, fmt.Errorf("%w: TIFF JPEG entropy marker", ErrInvalid)
		}
		marker := entropy[pos]
		pos++
		if marker == 0 && pos-start == 2 {
			data = append(data, 0xff, 0)
		} else if marker >= 0xd0 && marker <= 0xd7 {
			if l.restart == 0 || previous >= 0 && int(marker-0xd0) != (previous+1)&7 {
				return nil, fmt.Errorf("%w: TIFF JPEG entropy restart sequence", ErrInvalid)
			}
			previous = int(marker - 0xd0)
			data = append(data, 0xff, 0xd0+local)
			local = (local + 1) & 7
		} else {
			return nil, fmt.Errorf("%w: TIFF JPEG entropy marker %x", ErrInvalid, marker)
		}
	}
	data = append(data, 0xff, 0xd9)
	return data, nil
}

// signedSample16 将全通道有符号二进制补码样本按SMinSampleValue/SMaxSampleValue或标准有符号范围线性映射到十六位
// 入参: raw 原始位宽样本值, channel 通道序号, scale 无符号位宽缩放因子
// 返回: uint16 十六位归一化样本
func (f *tiffPixelFormat) signedSample16(raw uint16, channel int, scale uint16) uint16 {
	if !f.hasSMin && !f.hasSMax {
		if f.bits == 16 {
			return raw ^ 0x8000
		}
		return (raw ^ 0x80) * scale
	}
	var v float64
	if f.bits == 16 {
		v = float64(int16(raw))
	} else {
		v = float64(int8(raw))
	}
	norm := (v - f.sMin[channel]) / (f.sMax[channel] - f.sMin[channel])
	if norm <= 0 {
		return 0
	}
	if norm >= 1 {
		return 65535
	}
	return uint16(math.Round(norm * 65535))
}

// ycbcrToNRGBA64 按TIFF 6.0第21节系数与参考黑白电平将YCbCr编码样本转换为十六位非预乘RGB像素
// 入参: yCode 亮度编码值, cbCode 蓝色色差编码值, crCode 红色色差编码值, alpha 十六位透明度
// 返回: color.NRGBA64 十六位非预乘颜色
func (f *tiffPixelFormat) ycbcrToNRGBA64(yCode, cbCode, crCode float64, alpha uint16) color.NRGBA64 {
	codingY, codingC, scaleOut := 255.0, 127.0, 257.0
	if f.bits == 16 {
		codingY, codingC, scaleOut = 65535.0, 32767.0, 1.0
	}
	yVal := (yCode - f.ycbcr.refBW[0]) * codingY / (f.ycbcr.refBW[1] - f.ycbcr.refBW[0])
	cbVal := (cbCode - f.ycbcr.refBW[2]) * codingC / (f.ycbcr.refBW[3] - f.ycbcr.refBW[2])
	crVal := (crCode - f.ycbcr.refBW[4]) * codingC / (f.ycbcr.refBW[5] - f.ycbcr.refBW[4])
	rNorm := crVal*(2-2*f.ycbcr.lumaRed) + yVal
	bNorm := cbVal*(2-2*f.ycbcr.lumaBlue) + yVal
	gNorm := (yVal - f.ycbcr.lumaBlue*bNorm - f.ycbcr.lumaRed*rNorm) / f.ycbcr.lumaGreen
	return color.NRGBA64{
		R: tiffClampUint16(rNorm * scaleOut),
		G: tiffClampUint16(gNorm * scaleOut),
		B: tiffClampUint16(bNorm * scaleOut),
		A: alpha,
	}
}

// readSampleCode 按像素位深与文件字节序读取单个无符号整数编码值
// 入参: buf 样本字节切片, offset 字节偏移
// 返回: float64 原始样本编码值
func (f *tiffPixelFormat) readSampleCode(buf []byte, offset int) float64 {
	if f.bits == 16 {
		return float64(f.order.Uint16(buf[offset:]))
	}
	return float64(buf[offset])
}

// writeSubsampledYCbCrRow 将子采样Chunky或Planar YCbCr块中的指定可见行转换为RGB并写入目标图像
// 入参: out 目标图像, x0 目标起始列, dstY 目标行号, width 可见列数, srcY 块内源行号, layout 块布局, block 已解压块缓冲, planeOffsets 各平面偏移
func (f *tiffPixelFormat) writeSubsampledYCbCrRow(out *image.NRGBA64, x0, dstY, width, srcY int, layout tiffLayout, block []byte, planeOffsets [5]int) {
	subX, subY := layout.ycbcrSubX, layout.ycbcrSubY
	sampleBytes := int(f.bits / 8)
	off := out.PixOffset(x0, dstY)
	dst := out.Pix[off : off+width*8]
	if layout.planes == 1 {
		uy, ly := srcY/subY, srcY%subY
		unitSamples := subX*subY + 2
		unitRowOff := uy * layout.rowBytes
		for x := range width {
			ux, lx := x/subX, x%subX
			unitOff := unitRowOff + ux*unitSamples*sampleBytes
			yCode := f.readSampleCode(block, unitOff+(ly*subX+lx)*sampleBytes)
			cbCode := f.readSampleCode(block, unitOff+(subX*subY)*sampleBytes)
			crCode := f.readSampleCode(block, unitOff+(subX*subY+1)*sampleBytes)
			pixel := f.ycbcrToNRGBA64(yCode, cbCode, crCode, 65535)
			di := x * 8
			dst[di], dst[di+1], dst[di+2], dst[di+3], dst[di+4], dst[di+5], dst[di+6], dst[di+7] = byte(pixel.R>>8), byte(pixel.R), byte(pixel.G>>8), byte(pixel.G), byte(pixel.B>>8), byte(pixel.B), 255, 255
		}
		return
	}
	cy := srcY / subY
	yRowOff := planeOffsets[0] + srcY*layout.rowBytes
	cbRowOff := planeOffsets[1] + cy*layout.chromaRowBytes
	crRowOff := planeOffsets[2] + cy*layout.chromaRowBytes
	for x := range width {
		cx := x / subX
		yCode := f.readSampleCode(block, yRowOff+x*sampleBytes)
		cbCode := f.readSampleCode(block, cbRowOff+cx*sampleBytes)
		crCode := f.readSampleCode(block, crRowOff+cx*sampleBytes)
		pixel := f.ycbcrToNRGBA64(yCode, cbCode, crCode, 65535)
		di := x * 8
		dst[di], dst[di+1], dst[di+2], dst[di+3], dst[di+4], dst[di+5], dst[di+6], dst[di+7] = byte(pixel.R>>8), byte(pixel.R), byte(pixel.G>>8), byte(pixel.G), byte(pixel.B>>8), byte(pixel.B), 255, 255
	}
}

// writeRowImage 按目标紧凑图像类型将压缩块可见行直接写入像素行切片
// 入参: out 目标紧凑图像, x0 目标起始列, y 目标行号, width 可见列数, row 完整存储行
func (f *tiffPixelFormat) writeRowImage(out image.Image, x0, y, width int, row []byte) {
	switch dst := out.(type) {
	case *image.Gray:
		f.writeRowGray(dst, x0, y, width, row)
	case *image.Gray16:
		f.writeRowGray16(dst, x0, y, width, row)
	case *image.NRGBA:
		f.writeRowNRGBA(dst, x0, y, width, row)
	case *image.NRGBA64:
		f.writeRowRange(dst, x0, y, width, row)
	}
}

// writeRowGray 将1/2/4/8位灰度存储行按行切片直写至八位灰度图像，支持忽略未指定附加样本
// 入参: out 目标灰度图像, x0 目标起始列, y 目标行号, width 可见列数, row 完整存储行
func (f *tiffPixelFormat) writeRowGray(out *image.Gray, x0, y, width int, row []byte) {
	off := out.PixOffset(x0, y)
	dst := out.Pix[off : off+width]
	invert := f.photo == 0
	chCount := int(f.channels)
	if chCount != 1 {
		scale := uint8(255 / ((1 << f.bits) - 1))
		for x := range width {
			var g uint8
			if f.bits == 8 {
				raw := row[x*chCount]
				if f.sampleFormat == 2 {
					g = raw ^ 0x80
				} else {
					g = raw
				}
			} else {
				bit := x * chCount * int(f.bits)
				g = ((row[bit/8] >> uint(8-int(f.bits)-bit%8)) & uint8((1<<f.bits)-1)) * scale
			}
			if invert {
				g = 255 - g
			}
			dst[x] = g
		}
		return
	}
	switch f.bits {
	case 1:
		table := &tiffBit1GrayTable[1]
		if invert {
			table = &tiffBit1GrayTable[0]
		}
		fullBytes := width / 8
		for bx := range fullBytes {
			copy(dst[bx*8:bx*8+8], table[row[bx]][:])
		}
		if rem := width & 7; rem != 0 {
			copy(dst[fullBytes*8:], table[row[fullBytes]][:rem])
		}
	case 8:
		if f.sampleFormat == 2 {
			if invert {
				for x := range width {
					dst[x] = 255 - (row[x] ^ 0x80)
				}
			} else {
				for x := range width {
					dst[x] = row[x] ^ 0x80
				}
			}
			return
		}
		if invert {
			for x := range width {
				dst[x] = 255 - row[x]
			}
			return
		}
		copy(dst, row[:width])
	case 4:
		for x := range width {
			v := (row[x>>1] >> uint(4-(x&1)*4)) & 0x0f
			g := v * 17
			if invert {
				g = 255 - g
			}
			dst[x] = g
		}
	case 2:
		for x := range width {
			v := (row[x>>2] >> uint(6-(x&3)*2)) & 0x03
			g := v * 85
			if invert {
				g = 255 - g
			}
			dst[x] = g
		}
	}
}

// writeRowGray16 将灰度存储行按行切片直写至十六位大端灰度图像，支持忽略未指定附加样本
// 入参: out 目标十六位灰度图像, x0 目标起始列, y 目标行号, width 可见列数, row 完整存储行
func (f *tiffPixelFormat) writeRowGray16(out *image.Gray16, x0, y, width int, row []byte) {
	off := out.PixOffset(x0, y)
	dst := out.Pix[off : off+width*2]
	invert := f.photo == 0
	chCount := int(f.channels)
	if chCount == 1 && f.bits == 16 && f.sampleFormat == 1 && !invert && f.order == binary.BigEndian {
		copy(dst, row[:width*2])
		return
	}
	scale := uint16(65535 / ((1 << f.bits) - 1))
	for x := range width {
		var v uint16
		switch f.bits {
		case 16:
			raw := f.order.Uint16(row[x*chCount*2:])
			if f.sampleFormat == 2 {
				v = f.signedSample16(raw, 0, 1)
			} else {
				v = raw
			}
		case 8:
			raw := uint16(row[x*chCount])
			if f.sampleFormat == 2 {
				v = f.signedSample16(raw, 0, scale)
			} else {
				v = raw * scale
			}
		default:
			bit := x * chCount * int(f.bits)
			v = (uint16(row[bit/8]>>uint(8-int(f.bits)-bit%8)) & uint16((1<<f.bits)-1)) * scale
		}
		if invert {
			v = 65535 - v
		}
		dst[x*2], dst[x*2+1] = byte(v>>8), byte(v)
	}
}

// writeRowNRGBA 将八位等价RGB、RGBA、灰度带透明或八位调色板存储行按行切片直写至NRGBA图像
// 入参: out 目标八位非预乘图像, x0 目标起始列, y 目标行号, width 可见列数, row 完整存储行
func (f *tiffPixelFormat) writeRowNRGBA(out *image.NRGBA, x0, y, width int, row []byte) {
	off := out.PixOffset(x0, y)
	dst := out.Pix[off : off+width*4]
	if f.photo == 2 && f.bits == 8 && f.sampleFormat == 1 {
		if f.channels == 4 && f.alpha != 0 {
			copy(dst, row[:width*4])
			return
		}
		if f.channels == 3 && f.alpha == 0 {
			for x := range width {
				si, di := x*3, x*4
				dst[di], dst[di+1], dst[di+2], dst[di+3] = row[si], row[si+1], row[si+2], 255
			}
			return
		}
	}
	chCount := int(f.channels)
	if f.photo == 3 {
		stride := 2 * (1 << f.bits)
		mask := uint8((1 << f.bits) - 1)
		hiOff := 0
		if f.order == binary.LittleEndian {
			hiOff = 1
		}
		for x := range width {
			var idx int
			if f.bits == 8 {
				idx = int(row[x*chCount]) * 2
			} else {
				bit := x * chCount * int(f.bits)
				idx = int((row[bit/8]>>uint(8-int(f.bits)-bit%8))&mask) * 2
			}
			di := x * 4
			dst[di], dst[di+1], dst[di+2], dst[di+3] = f.palette[idx+hiOff], f.palette[stride+idx+hiOff], f.palette[2*stride+idx+hiOff], 255
		}
		return
	}
	scale := uint8(255 / ((1 << f.bits) - 1))
	for x := range width {
		var sample [5]uint8
		for c := range chCount {
			if f.bits == 8 {
				raw := row[x*chCount+c]
				if f.sampleFormat == 2 {
					sample[c] = raw ^ 0x80
				} else {
					sample[c] = raw
				}
			} else {
				bit := (x*chCount + c) * int(f.bits)
				sample[c] = ((row[bit/8] >> uint(8-int(f.bits)-bit%8)) & uint8((1<<f.bits)-1)) * scale
			}
		}
		if f.photo == 0 {
			sample[0] = 255 - sample[0]
		}
		r, g, b, a := sample[0], sample[0], sample[0], uint8(255)
		if f.photo == 2 {
			g, b = sample[1], sample[2]
		}
		if f.alpha != 0 {
			a = sample[chCount-1]
		}
		di := x * 4
		dst[di], dst[di+1], dst[di+2], dst[di+3] = r, g, b, a
	}
}

// writeRowRange 将压缩块中的可见行区间转换为非预乘16位颜色，不读取边界填充
// 入参: out 目标图像, x0 目标起始列, y 目标行号, width 可见列数, row 完整存储行
func (f *tiffPixelFormat) writeRowRange(out *image.NRGBA64, x0, y, width int, row []byte) {
	off := out.PixOffset(x0, y)
	dst := out.Pix[off : off+width*8]
	scale := uint16(65535 / ((1 << f.bits) - 1))
	for x := range width {
		var sample [4]uint16
		for c := range int(f.channels) {
			bit := (x*int(f.channels) + c) * int(f.bits)
			switch f.bits {
			case 16:
				raw := f.order.Uint16(row[bit/8:])
				if f.sampleFormat == 2 {
					sample[c] = f.signedSample16(raw, c, 1)
				} else {
					sample[c] = raw
				}
			case 8:
				raw := uint16(row[bit/8])
				if f.sampleFormat == 2 {
					sample[c] = f.signedSample16(raw, c, scale)
				} else {
					sample[c] = raw
				}
			default:
				sample[c] = uint16(row[bit/8]>>uint(8-int(f.bits)-bit%8)) & uint16((1<<f.bits)-1)
			}
		}
		var pixel color.NRGBA64
		if f.photo == 3 {
			stride := 2 * (1 << f.bits)
			index := int(sample[0]) * 2
			pixel = color.NRGBA64{f.order.Uint16(f.palette[index:]), f.order.Uint16(f.palette[stride+index:]), f.order.Uint16(f.palette[2*stride+index:]), 65535}
		} else if f.photo == 6 {
			alpha := uint16(65535)
			if f.alpha != 0 {
				alpha = sample[f.channels-1] * scale
			}
			pixel = f.ycbcrToNRGBA64(float64(sample[0]), float64(sample[1]), float64(sample[2]), alpha)
			if f.alpha == 1 {
				if pixel.A == 0 {
					pixel.R, pixel.G, pixel.B = 0, 0, 0
				} else {
					pixel.R = imageUnassociateSample(pixel.R, pixel.A)
					pixel.G = imageUnassociateSample(pixel.G, pixel.A)
					pixel.B = imageUnassociateSample(pixel.B, pixel.A)
				}
			}
		} else {
			if f.sampleFormat != 2 {
				for c := range int(f.channels) {
					sample[c] *= scale
				}
			}
			if f.alpha == 1 {
				for c := range int(f.channels) - 1 {
					sample[c] = imageUnassociateSample(sample[c], sample[f.channels-1])
				}
			}
			if f.photo == 0 {
				sample[0] = 65535 - sample[0]
			}
			pixel = color.NRGBA64{sample[0], sample[0], sample[0], 65535}
			if f.photo == 2 {
				pixel.G, pixel.B = sample[1], sample[2]
			}
			if f.alpha != 0 {
				pixel.A = sample[f.channels-1]
				if f.alpha == 1 && pixel.A == 0 {
					pixel.R, pixel.G, pixel.B = 0, 0, 0
				}
			}
		}
		di := x * 8
		dst[di], dst[di+1], dst[di+2], dst[di+3], dst[di+4], dst[di+5], dst[di+6], dst[di+7] = byte(pixel.R>>8), byte(pixel.R), byte(pixel.G>>8), byte(pixel.G), byte(pixel.B>>8), byte(pixel.B), byte(pixel.A>>8), byte(pixel.A)
	}
}

// writeComponentRange 将压缩块的可见行区间写入原生分量图像，透明度不参与颜色转换
// 入参: out 原生分量图像, x0 目标起始列, y 目标行, width 可见列数, row 完整存储行
func (f *tiffPixelFormat) writeComponentRange(out *imageComponents, x0, y, width int, row []byte) {
	stride := out.channels
	if out.alpha {
		stride++
	}
	scale := uint16(65535 / ((1 << f.bits) - 1))
	for x := range width {
		var sample [5]uint16
		for channel := range int(f.channels) {
			at := (x*int(f.channels) + channel) * int(f.bits/8)
			if f.bits == 16 {
				value := f.order.Uint16(row[at:])
				if f.sampleFormat == 2 {
					sample[channel] = f.signedSample16(value, channel, 1)
				} else {
					sample[channel] = value
				}
			} else {
				value := uint16(row[at])
				if f.sampleFormat == 2 {
					sample[channel] = f.signedSample16(value, channel, scale)
				} else {
					sample[channel] = value * scale
				}
			}
		}
		at := (y*out.bounds.Dx() + x0 + x) * stride
		for channel := range out.channels {
			value := sample[channel]
			if f.alpha == 1 {
				value = imageUnassociateSample(value, sample[f.channels-1])
			}
			out.values[at+channel] = value
		}
		if out.alpha {
			out.values[at+out.channels] = sample[f.channels-1]
		}
	}
}

// writeFloatRange 将32位浮点存储行的可见区间写入扩展范围原生分量，校验全部通道有限性并按需展开预乘透明度
// 入参: out 浮点原生分量图像, x0 目标起始列, y 目标行, width 可见列数, row 完整交织存储行
// 返回: error 预乘、颜色或透明度非有限错误
func (f *tiffPixelFormat) writeFloatRange(out *imageComponents, x0, y, width int, row []byte) error {
	stride := out.channels
	if out.alpha {
		stride++
	}
	for x := range width {
		var sample [5]float64
		for channel := range int(f.channels) {
			at := (x*int(f.channels) + channel) * 4
			sample[channel] = float64(math.Float32frombits(f.order.Uint32(row[at:])))
		}
		alpha := 1.0
		if f.alpha != 0 {
			alpha = sample[f.channels-1]
			if !finite1(alpha) {
				return fmt.Errorf("%w: TIFF non-finite alpha", ErrUnsupported)
			}
			alpha = colorClamp(alpha)
		}
		at := (y*out.bounds.Dx() + x0 + x) * stride
		for channel := range out.channels {
			value := sample[channel]
			if !finite1(value) {
				return fmt.Errorf("%w: TIFF non-finite color", ErrUnsupported)
			}
			if f.alpha == 1 {
				if alpha == 0 {
					value = 0
				} else {
					value /= alpha
					if !finite1(value) {
						return fmt.Errorf("%w: TIFF non-finite color", ErrUnsupported)
					}
					if f.photo == 0 {
						value = 1 - value
					}
				}
			} else if f.photo == 0 {
				value = 1 - value
			}
			out.floating[at+channel] = value
		}
		if out.alpha {
			out.floating[at+out.channels] = alpha
		}
	}
	return nil
}

// refill 将后续字节按条带位序补充至六十四位高位优先缓冲
func (f *tiffFaxReader) refill() {
	if f.fillOrder == 1 && f.bitCount == 0 && f.bytePos+8 <= len(f.data) {
		f.bitBuf = binary.BigEndian.Uint64(f.data[f.bytePos:])
		f.bytePos += 8
		f.bitCount = 64
		return
	}
	for f.bitCount <= 56 && f.bytePos < len(f.data) {
		b := f.data[f.bytePos]
		f.bytePos++
		if f.fillOrder == 2 {
			b = bits.Reverse8(b)
		}
		f.bitBuf |= uint64(b) << (56 - f.bitCount)
		f.bitCount += 8
	}
}

// alignByte 将传真位流推进到下一字节边界以匹配MH行对齐规则
func (f *tiffFaxReader) alignByte() {
	rem := uint(f.position & 7)
	if rem == 0 {
		return
	}
	skip := 8 - rem
	if f.bitCount >= skip {
		f.bitBuf <<= skip
		f.bitCount -= skip
		f.position += uint64(skip)
		return
	}
	f.bitBuf = 0
	f.bitCount = 0
	f.position = (f.position + 7) &^ 7
	f.bytePos = int(f.position >> 3)
}

// bits 读取高位或低位优先的位流，在输入不足或工作预算耗尽时停止
// 入参: count 位数量
// 返回: uint32 位值, error 输入或资源错误
func (f *tiffFaxReader) bits(count uint) (uint32, error) {
	if count > 32 || uint64(count) > f.work {
		return 0, fmt.Errorf("%w: TIFF fax bit budget", ErrLimit)
	}
	if count == 0 {
		return 0, nil
	}
	if f.bitCount < count {
		f.refill()
		if f.bitCount < count {
			return 0, fmt.Errorf("%w: truncated TIFF fax bits", ErrInvalid)
		}
	}
	f.work -= uint64(count)
	value := uint32(f.bitBuf >> (64 - count))
	f.bitBuf <<= count
	f.bitCount -= count
	f.position += uint64(count)
	return value, nil
}

// peek 在不改变条带位置的情况下检查扩展前缀，输入不足时不匹配
// 入参: count 前视位数, value 待匹配位值
// 返回: bool 是否匹配
func (f *tiffFaxReader) peek(count uint, value uint32) bool {
	if count == 0 || count > 32 || uint64(count) > f.work {
		return false
	}
	if f.bitCount < count {
		f.refill()
		if f.bitCount < count {
			return false
		}
	}
	return uint32(f.bitBuf>>(64-count)) == value
}

// literalWord 解码一个未压缩模式码字，跨行保留待输出像素而不丢失填充或退出状态
// 返回: error 码字、输入或资源错误
func (f *tiffFaxReader) literalWord() error {
	for zeros := 0; zeros <= 10; zeros++ {
		bit, err := f.bits(1)
		if err != nil {
			return err
		}
		if bit == 0 {
			continue
		}
		switch {
		case zeros < 5:
			f.literalWhite, f.literalBlack = uint8(zeros), true
		case zeros == 5:
			f.literalWhite = 5
		default:
			f.literalWhite, f.literalExit = uint8(zeros-6), true
			tag, err := f.bits(1)
			if err != nil {
				return err
			}
			f.exitBlack = tag == 1
		}
		return nil
	}
	return fmt.Errorf("%w: TIFF fax uncompressed code", ErrInvalid)
}

// literalLine 输出当前行的未压缩像素，T.6字面量可以跨行，退出色作用于恢复压缩的位置
// 入参: row 当前行, width 行宽, position 起始列, black 当前假定颜色, changes 变色点缓冲区
// 返回: int 结束列, bool 恢复颜色, []int 变色点, error 字面量或输入错误
func (f *tiffFaxReader) literalLine(row []byte, width, position int, black bool, changes []int) (int, bool, []int, error) {
	setColor := func(color bool) {
		if color != black {
			changes = tiffFaxToggleChange(changes, position)
			black = color
		}
	}
	for {
		if f.literalWhite > 0 && position < width {
			count := min(int(f.literalWhite), width-position)
			setColor(false)
			position += count
			f.literalWhite -= uint8(count)
		}
		if f.literalWhite == 0 && f.literalBlack && position < width {
			setColor(true)
			tiffFaxPaint(row, position, position+1, true)
			position++
			f.literalBlack = false
		}
		if f.literalWhite == 0 && !f.literalBlack && f.literalExit {
			f.literalExit, f.literal = false, false
			setColor(f.exitBlack)
			return position, black, changes, nil
		}
		if position == width {
			return position, black, changes, nil
		}
		if f.literalWhite == 0 && !f.literalBlack {
			if err := f.literalWord(); err != nil {
				return 0, false, nil, err
			}
		}
	}
}

// run 读取同色补充码及唯一终止码，不允许游程越过当前行
// 入参: black 是否读取黑色表, limit 剩余行宽
// 返回: int 游程长度, error 码字、长度或资源错误
func (f *tiffFaxReader) run(black bool, limit int) (int, error) {
	tree, lut := tiffFaxWhite, &tiffFaxWhiteLUT
	if black {
		tree, lut = tiffFaxBlack, &tiffFaxBlackLUT
	}
	total := 0
	for {
		if f.bitCount < 13 {
			f.refill()
		}
		var value int
		e := lut[f.bitBuf>>54]
		if e.length != 0 && uint(e.length) <= f.bitCount {
			if uint64(e.length) > f.work {
				return 0, fmt.Errorf("%w: TIFF fax bit budget", ErrLimit)
			}
			f.work -= uint64(e.length)
			f.bitBuf <<= e.length
			f.bitCount -= uint(e.length)
			f.position += uint64(e.length)
			value = int(e.value) - 1
		} else if e.length == 0 && e.value != 0 && f.bitCount >= 10 {
			if f.work < 10 {
				return 0, fmt.Errorf("%w: TIFF fax bit budget", ErrLimit)
			}
			f.work -= 10
			f.bitBuf <<= 10
			f.bitCount -= 10
			f.position += 10
			node := e.value
			for depth := 10; depth < 13; depth++ {
				bit, err := f.bits(1)
				if err != nil {
					return 0, err
				}
				node = tree[node].next[bit]
				if node == 0 {
					return 0, fmt.Errorf("%w: TIFF fax run code", ErrInvalid)
				}
				if tree[node].value != 0 {
					break
				}
			}
			if tree[node].value == 0 {
				return 0, fmt.Errorf("%w: TIFF fax code length", ErrInvalid)
			}
			value = int(tree[node].value) - 1
		} else {
			node := uint16(0)
			for depth := 0; depth < 13; depth++ {
				bit, err := f.bits(1)
				if err != nil {
					return 0, err
				}
				node = tree[node].next[bit]
				if node == 0 {
					return 0, fmt.Errorf("%w: TIFF fax run code", ErrInvalid)
				}
				if tree[node].value != 0 {
					break
				}
			}
			if tree[node].value == 0 {
				return 0, fmt.Errorf("%w: TIFF fax code length", ErrInvalid)
			}
			value = int(tree[node].value) - 1
		}
		if value > limit-total {
			return 0, fmt.Errorf("%w: TIFF fax run width", ErrInvalid)
		}
		total += value
		if value < 64 {
			return total, nil
		}
	}
}

// eol 读取T.4行首标记及可变填充位，扫描受条带工作预算限制
// 返回: error 行首标记或输入错误
func (f *tiffFaxReader) eol() error {
	zeros := 0
	for {
		if f.bitCount == 0 {
			f.refill()
			if f.bitCount == 0 {
				if f.work == 0 {
					return fmt.Errorf("%w: TIFF fax bit budget", ErrLimit)
				}
				return fmt.Errorf("%w: truncated TIFF fax bits", ErrInvalid)
			}
		}
		lz := uint(bits.LeadingZeros64(f.bitBuf))
		if lz < f.bitCount {
			consume := lz + 1
			if uint64(consume) > f.work {
				return fmt.Errorf("%w: TIFF fax bit budget", ErrLimit)
			}
			f.work -= uint64(consume)
			f.bitBuf <<= consume
			f.bitCount -= consume
			f.position += uint64(consume)
			if zeros+int(lz) < 11 {
				return fmt.Errorf("%w: TIFF fax EOL", ErrInvalid)
			}
			return nil
		}
		if uint64(f.bitCount) > f.work {
			return fmt.Errorf("%w: TIFF fax bit budget", ErrLimit)
		}
		zeros += int(f.bitCount)
		f.work -= uint64(f.bitCount)
		f.position += uint64(f.bitCount)
		f.bitBuf = 0
		f.bitCount = 0
	}
}

// mode 读取T.4或T.6二维模式，保留垂直偏移和未压缩扩展的区别
// 返回: int 模式, int 垂直偏移, error 模式或输入错误
func (f *tiffFaxReader) mode() (int, int, error) {
	if f.bitCount < 7 {
		f.refill()
	}
	e := tiffFaxModeLUT[f.bitBuf>>57]
	if e.length != 0 && uint(e.length) <= f.bitCount {
		if uint64(e.length) > f.work {
			return 0, 0, fmt.Errorf("%w: TIFF fax bit budget", ErrLimit)
		}
		f.work -= uint64(e.length)
		f.bitBuf <<= e.length
		f.bitCount -= uint(e.length)
		f.position += uint64(e.length)
		return int(e.mode), int(e.delta), nil
	}
	code := uint32(0)
	for length := uint(1); length <= 7; length++ {
		bit, err := f.bits(1)
		if err != nil {
			return 0, 0, err
		}
		code = code<<1 | bit
		switch {
		case length == 1 && code == 1:
			return tiffFaxVertical, 0, nil
		case length == 3 && (code == 2 || code == 3):
			return tiffFaxVertical, int(code)*2 - 5, nil
		case length == 3 && code == 1:
			return tiffFaxHorizontal, 0, nil
		case length == 4 && code == 1:
			return tiffFaxPass, 0, nil
		case length == 6 && (code == 2 || code == 3):
			return tiffFaxVertical, int(code)*4 - 10, nil
		case length == 7 && (code == 2 || code == 3):
			return tiffFaxVertical, int(code)*6 - 15, nil
		case length == 7 && code == 1:
			extension, err := f.bits(3)
			if err != nil {
				return 0, 0, err
			}
			if extension != 7 {
				return 0, 0, fmt.Errorf("%w: TIFF fax extension %d", ErrUnsupported, extension)
			}
			return tiffFaxUncompressed, 0, nil
		}
	}
	if code == 0 {
		first, err := f.bits(5)
		if err != nil {
			return 0, 0, err
		}
		second, err := f.bits(12)
		if err != nil {
			return 0, 0, err
		}
		if first == 1 && second == 1 {
			return tiffFaxEnd, 0, nil
		}
	}
	return 0, 0, fmt.Errorf("%w: TIFF fax two-dimensional mode", ErrInvalid)
}

// line1 读取一维游程并记录变色点，防止无进展码流放大中间状态
// 入参: row 目标行, width 有效列数, changes 本行复用缓冲区
// 返回: []int 有序变色点, error 游程或资源错误
func (f *tiffFaxReader) line1(row []byte, width int, changes []int) ([]int, error) {
	position, black := 0, false
	for actions := 0; position < width; actions++ {
		if actions > width*4+32 {
			return nil, fmt.Errorf("%w: TIFF fax run count", ErrLimit)
		}
		if f.allowLiteral && f.peek(12, 15) {
			if _, err := f.bits(12); err != nil {
				return nil, err
			}
			f.literal = true
			var err error
			position, black, changes, err = f.literalLine(row, width, position, black, changes)
			if err != nil {
				return nil, err
			}
			if position == width && f.literal {
				if f.literalWhite != 0 || f.literalBlack {
					return nil, fmt.Errorf("%w: TIFF T.4 uncompressed line width", ErrInvalid)
				}
				if err := f.literalWord(); err != nil || !f.literalExit || f.literalWhite != 0 {
					return nil, fmt.Errorf("%w: TIFF T.4 uncompressed line boundary", ErrInvalid)
				}
				f.literal, f.literalExit = false, false
			}
			continue
		}
		length, err := f.run(black, width-position)
		if err != nil {
			return nil, err
		}
		tiffFaxPaint(row, position, position+length, black)
		position += length
		changes = tiffFaxToggleChange(changes, position)
		black = !black
	}
	return changes, nil
}

// line2 依据上一行的变色点读取二维模式，参考游标只向右移动
// 入参: row 目标行, width 有效列数, reference 上一行含哨兵的变色点, changes 本行复用缓冲区
// 返回: []int 本行变色点, bool 是否遇到行首EOFB, error 模式、长度或资源错误
func (f *tiffFaxReader) line2(row []byte, width int, reference, changes []int) ([]int, bool, error) {
	position, cursor, black := 0, 0, false
	started := false
	for actions := 0; position < width; actions++ {
		if actions > width*4+32 {
			return nil, false, fmt.Errorf("%w: TIFF fax mode count", ErrLimit)
		}
		if f.literal {
			before := position
			var err error
			position, black, changes, err = f.literalLine(row, width, position, black, changes)
			if err != nil {
				return nil, false, err
			}
			if position == width {
				break
			}
			started = started || position != before || black
			continue
		}
		for cursor < len(reference) && (reference[cursor] < position || started && reference[cursor] == position) {
			cursor++
		}
		index := cursor
		if (index&1 == 1) != black {
			index++
		}
		b1, b2 := width, width
		if index < len(reference) {
			b1 = reference[index]
		}
		if index+1 < len(reference) {
			b2 = reference[index+1]
		}
		mode, delta, err := f.mode()
		if err != nil {
			return nil, false, err
		}
		switch mode {
		case tiffFaxPass:
			started = true
			if b2 <= position || b2 > width {
				return nil, false, fmt.Errorf("%w: TIFF fax pass position", ErrInvalid)
			}
			tiffFaxPaint(row, position, b2, black)
			position = b2
		case tiffFaxHorizontal:
			started = true
			first, err := f.run(black, width-position)
			if err != nil {
				return nil, false, err
			}
			second, err := f.run(!black, width-position-first)
			if err != nil {
				return nil, false, err
			}
			if first+second == 0 {
				return nil, false, fmt.Errorf("%w: TIFF fax horizontal progress", ErrInvalid)
			}
			tiffFaxPaint(row, position, position+first, black)
			tiffFaxPaint(row, position+first, position+first+second, !black)
			position += first
			changes = tiffFaxToggleChange(changes, position)
			position += second
			changes = tiffFaxToggleChange(changes, position)
		case tiffFaxVertical:
			started = true
			end := b1 + delta
			if end < position || end > width {
				return nil, false, fmt.Errorf("%w: TIFF fax vertical position", ErrInvalid)
			}
			tiffFaxPaint(row, position, end, black)
			position = end
			changes = tiffFaxToggleChange(changes, position)
			black = !black
		case tiffFaxUncompressed:
			if !f.allowLiteral {
				return nil, false, fmt.Errorf("%w: TIFF fax uncompressed mode disabled", ErrInvalid)
			}
			f.literal = true
		case tiffFaxEnd:
			if actions != 0 {
				return nil, false, fmt.Errorf("%w: TIFF fax EOFB inside row", ErrInvalid)
			}
			return changes, true, nil
		}
	}
	if len(changes) == 0 || changes[len(changes)-1] != width {
		changes = append(changes, width)
	}
	return changes, false, nil
}

// jpegColor 校验TIFF的YCbCr解释，缺失ReferenceBlackWhite时按TIFF 6.0默认值处理并支持居中与共址色度定位
// 返回: error 字段或颜色能力错误
func (d *tiffDirectory) jpegColor() error {
	if err := d.rationalDefaults(529, [][2]uint32{{299, 1000}, {587, 1000}, {114, 1000}}); err != nil {
		return err
	}
	if err := d.rationalDefaults(532, [][2]uint32{{0, 1}, {255, 1}, {128, 1}, {255, 1}, {128, 1}, {255, 1}}); err != nil {
		return err
	}
	position, err := d.number(531, 1, false)
	if err != nil {
		return err
	}
	if position != 1 && position != 2 {
		return fmt.Errorf("%w: TIFF YCbCr positioning", ErrUnsupported)
	}
	return nil
}

// rationalDefaults 检查有理数字段及支持的默认解释，不将自定义参数静默替换
// 入参: tag 字段标识, expected 支持的分子分母列表
// 返回: error 字段或颜色能力错误
func (d *tiffDirectory) rationalDefaults(tag uint16, expected [][2]uint32) error {
	entry := d.entry[tag]
	if entry == nil {
		return nil
	}
	if d.order.Uint16(entry[2:]) != 5 || d.order.Uint32(entry[4:]) != uint32(len(expected)) {
		return fmt.Errorf("%w: TIFF rational tag %d", ErrInvalid, tag)
	}
	offset := uint64(d.order.Uint32(entry[8:]))
	size := uint64(len(expected)) * 8
	if offset > uint64(len(d.data)) || size > uint64(len(d.data))-offset {
		return fmt.Errorf("%w: TIFF rational tag %d offset", ErrInvalid, tag)
	}
	for i, want := range expected {
		n, q := d.order.Uint32(d.data[offset+uint64(i)*8:]), d.order.Uint32(d.data[offset+uint64(i)*8+4:])
		if q == 0 {
			return fmt.Errorf("%w: TIFF rational tag %d denominator", ErrInvalid, tag)
		}
		if uint64(n)*uint64(want[1]) != uint64(q)*uint64(want[0]) {
			return fmt.Errorf("%w: TIFF rational tag %d color interpretation", ErrUnsupported, tag)
		}
	}
	return nil
}

// jpegBlock 在取消检查下解码独立JPEG压缩块，按TIFF颜色解释读取原始分量并裁去边界填充
// 入参: ctx 取消上下文, out 目标图像, data JPEG压缩块, tables 共享码表, previous 前一块的帧参数, region 存储矩形, tiled 是否采用图块组织, photo TIFF颜色标识, bits 样本位数, maxPixels 像素容量上限
// 返回: error 码流、布局、颜色能力或取消错误
func (d *tiffDirectory) jpegBlock(ctx context.Context, out *rasterImage, data []byte, tables tiffJPEGTable, previous *tiffJPEGTable, region image.Rectangle, tiled bool, photo, bits uint32, maxPixels uint64) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	stream, err := normalizeTIFFJPEG(data, false, tables)
	if err != nil {
		return err
	}
	if previous.process != 0 && (previous.process != stream.process || previous.precision != stream.precision || previous.components != stream.components || previous.identities != stream.identities) {
		return fmt.Errorf("%w: inconsistent TIFF JPEG frames", ErrInvalid)
	}
	channels, err := d.number(277, 1, false)
	if err != nil {
		return err
	}
	if uint32(stream.precision) != bits || int(stream.width) != region.Dx() || int(stream.height) != region.Dy() || stream.components != int(channels) {
		return fmt.Errorf("%w: TIFF JPEG frame layout", ErrInvalid)
	}
	*previous = stream
	previous.data = nil
	if len(tables.data) > 0 {
		merged := make([]byte, 0, len(stream.data)+len(tables.data))
		merged = append(merged, 0xff, 0xd8)
		merged = append(merged, tables.data...)
		merged = append(merged, stream.data[2:]...)
		stream.data = merged
	}
	if stream.components != out.channels {
		return d.jpegExtraBlock(ctx, out, stream, region, tiled, photo, bits, maxPixels)
	}
	if stream.process == 0xc3 {
		return decodeTIFFLosslessJPEG(ctx, out, stream, region, photo)
	}
	if photo == 5 {
		if stream.components != 4 || stream.sampling != [5]byte{0x11, 0x11, 0x11, 0x11} {
			return fmt.Errorf("%w: TIFF CMYK JPEG component layout", ErrInvalid)
		}
	}
	if handled, gerr := d.decodeTIFFBaselineJPEGSIMDContext(ctx, out, stream, region, tiled, photo); handled {
		return gerr
	}
	if photo == 5 {
		hint := []byte{0xff, 0xd8, 0xff, 0xee, 0, 14, 'A', 'd', 'o', 'b', 'e', 0, 100, 0, 0, 0, 0, 0}
		stream.data = append(hint, stream.data[2:]...)
	}
	config, err := jpeg.DecodeConfig(bytes.NewReader(stream.data))
	if err != nil {
		return tiffJPEGDecodeError(err)
	}
	if config.Width != region.Dx() || config.Height != region.Dy() {
		return fmt.Errorf("%w: TIFF JPEG block dimensions", ErrInvalid)
	}
	if (config.ColorModel == color.CMYKModel) != (photo == 5) {
		return fmt.Errorf("%w: TIFF JPEG color component count", ErrInvalid)
	}
	decoded, err := jpeg.Decode(bytes.NewReader(stream.data))
	if err != nil {
		return tiffJPEGDecodeError(err)
	}
	gray, grayImage := decoded.(*image.Gray)
	cmyk, cmykImage := decoded.(*image.CMYK)
	ycbcr, ycbcrImage := decoded.(*image.YCbCr)
	if photo <= 1 && !grayImage || photo >= 2 && grayImage {
		return fmt.Errorf("%w: TIFF JPEG component count", ErrInvalid)
	}
	if ycbcrImage && photo == 2 && ycbcr.SubsampleRatio != image.YCbCrSubsampleRatio444 {
		return fmt.Errorf("%w: subsampled TIFF RGB JPEG", ErrInvalid)
	}
	if photo == 6 {
		if !ycbcrImage {
			return fmt.Errorf("%w: TIFF YCbCr JPEG components", ErrInvalid)
		}
		if err := d.jpegSubsampling(ycbcr.SubsampleRatio); err != nil {
			return err
		}
	}
	vertical := uint32(1)
	if ycbcrImage && (ycbcr.SubsampleRatio == image.YCbCrSubsampleRatio420 || ycbcr.SubsampleRatio == image.YCbCrSubsampleRatio440 || ycbcr.SubsampleRatio == image.YCbCrSubsampleRatio410) {
		vertical = 2
	}
	if tiled {
		horizontal := 1
		if ycbcrImage {
			switch ycbcr.SubsampleRatio {
			case image.YCbCrSubsampleRatio422, image.YCbCrSubsampleRatio420:
				horizontal = 2
			case image.YCbCrSubsampleRatio411, image.YCbCrSubsampleRatio410:
				horizontal = 4
			}
		}
		if region.Dx()%(8*horizontal) != 0 || region.Dy()%int(8*vertical) != 0 {
			return fmt.Errorf("%w: TIFF JPEG tile MCU alignment", ErrInvalid)
		}
	} else {
		stripRows, err := d.number(278, ^uint32(0), true)
		if err != nil {
			return err
		}
		if outHeight := out.bounds().Dy(); outHeight > 0 && stripRows < uint32(outHeight) && stripRows%(8*vertical) != 0 {
			return fmt.Errorf("%w: TIFF JPEG strip MCU alignment", ErrInvalid)
		}
	}
	if out.pixels == nil && out.native == nil && photo == 6 && ycbcrImage {
		if region == ycbcr.Bounds() {
			out.pixels = ycbcr
			return nil
		}
		out.pixels = image.NewNRGBA64(region)
	}
	visible := region.Intersect(out.bounds())
	visW, visH := visible.Dx(), visible.Dy()
	if cmykImage {
		outW := out.bounds().Dx()
		for y := range visH {
			srcOff := cmyk.PixOffset(0, y)
			srcRow := cmyk.Pix[srcOff : srcOff+visW*4]
			dstBase := ((region.Min.Y+y)*outW + region.Min.X) * 4
			for x := range visW {
				si, di := x*4, dstBase+x*4
				out.native.values[di] = 65535 - uint16(srcRow[si])*257
				out.native.values[di+1] = 65535 - uint16(srcRow[si+1])*257
				out.native.values[di+2] = 65535 - uint16(srcRow[si+2])*257
				out.native.values[di+3] = 65535 - uint16(srcRow[si+3])*257
			}
		}
		return nil
	}
	switch dst := out.pixels.(type) {
	case *image.Gray:
		for y := range visH {
			srcOff := gray.PixOffset(0, y)
			srcRow := gray.Pix[srcOff : srcOff+visW]
			dstOff := dst.PixOffset(region.Min.X, region.Min.Y+y)
			dstRow := dst.Pix[dstOff : dstOff+visW]
			if photo == 0 {
				for x := range visW {
					dstRow[x] = 255 - srcRow[x]
				}
			} else {
				copy(dstRow, srcRow)
			}
		}
	case *image.NRGBA:
		for y := range visH {
			dstOff := dst.PixOffset(region.Min.X, region.Min.Y+y)
			dstRow := dst.Pix[dstOff : dstOff+visW*4]
			if grayImage {
				srcOff := gray.PixOffset(0, y)
				srcRow := gray.Pix[srcOff : srcOff+visW]
				for x := range visW {
					v := srcRow[x]
					if photo == 0 {
						v = 255 - v
					}
					di := x * 4
					dstRow[di], dstRow[di+1], dstRow[di+2], dstRow[di+3] = v, v, v, 255
				}
			} else if ycbcrImage && photo == 2 {
				yOff := ycbcr.YOffset(0, y)
				cOff := ycbcr.COffset(0, y)
				yRow, cbRow, crRow := ycbcr.Y[yOff:yOff+visW], ycbcr.Cb[cOff:cOff+visW], ycbcr.Cr[cOff:cOff+visW]
				for x := range visW {
					di := x * 4
					dstRow[di], dstRow[di+1], dstRow[di+2], dstRow[di+3] = yRow[x], cbRow[x], crRow[x], 255
				}
			} else if ycbcrImage {
				for x := range visW {
					yi := ycbcr.YOffset(x, y)
					ci := ycbcr.COffset(x, y)
					r, g, b := color.YCbCrToRGB(ycbcr.Y[yi], ycbcr.Cb[ci], ycbcr.Cr[ci])
					di := x * 4
					dstRow[di], dstRow[di+1], dstRow[di+2], dstRow[di+3] = r, g, b, 255
				}
			} else {
				for x := range visW {
					px := imagePixel(decoded, x, y)
					di := x * 4
					dstRow[di], dstRow[di+1], dstRow[di+2], dstRow[di+3] = byte(px.R>>8), byte(px.G>>8), byte(px.B>>8), byte(px.A>>8)
				}
			}
		}
	case *image.NRGBA64:
		for y := range visH {
			dstOff := dst.PixOffset(region.Min.X, region.Min.Y+y)
			dstRow := dst.Pix[dstOff : dstOff+visW*8]
			for x := range visW {
				var pixel color.NRGBA64
				if grayImage {
					value := uint16(gray.GrayAt(x, y).Y) * 257
					if photo == 0 {
						value = 65535 - value
					}
					pixel = color.NRGBA64{value, value, value, 65535}
				} else if ycbcrImage && photo == 2 {
					value := ycbcr.YCbCrAt(x, y)
					pixel = color.NRGBA64{uint16(value.Y) * 257, uint16(value.Cb) * 257, uint16(value.Cr) * 257, 65535}
				} else {
					pixel = imagePixel(decoded, x, y)
				}
				di := x * 8
				dstRow[di], dstRow[di+1], dstRow[di+2], dstRow[di+3], dstRow[di+4], dstRow[di+5], dstRow[di+6], dstRow[di+7] = byte(pixel.R>>8), byte(pixel.R), byte(pixel.G>>8), byte(pixel.G), byte(pixel.B>>8), byte(pixel.B), byte(pixel.A>>8), byte(pixel.A)
			}
		}
	}
	return nil
}

// decodeTIFFBaselineJPEGSIMD 优先通过gfxgo SIMD解码TIFF内嵌Baseline JPEG块，遇不支持或错误码流返回false回退标准库
// 入参: out 目标图像, stream 已规范化的JPEG块, region 存储矩形, tiled 是否采用图块组织, photo TIFF颜色标识
// 返回: bool 是否已由SIMD路径接管处理, error 布局或MCU对齐错误
func (d *tiffDirectory) decodeTIFFBaselineJPEGSIMD(out *rasterImage, stream tiffJPEGTable, region image.Rectangle, tiled bool, photo uint32) (bool, error) {
	return d.decodeTIFFBaselineJPEGSIMDContext(context.Background(), out, stream, region, tiled, photo)
}

// decodeTIFFBaselineJPEGSIMDContext 在取消检查下优先通过gfxgo SIMD解码TIFF内嵌Baseline JPEG块
// 入参: ctx 取消上下文, out 目标图像, stream 已规范化的JPEG块, region 存储矩形, tiled 是否采用图块组织, photo TIFF颜色标识
// 返回: bool 是否已由SIMD路径接管处理, error 布局、MCU对齐或取消错误
func (d *tiffDirectory) decodeTIFFBaselineJPEGSIMDContext(ctx context.Context, out *rasterImage, stream tiffJPEGTable, region image.Rectangle, tiled bool, photo uint32) (bool, error) {
	if err := checkContext(ctx); err != nil {
		return true, err
	}
	ratio, horizontal, vertical, ok := tiffJPEGBaselineLayout(stream, photo)
	if !ok {
		return false, nil
	}
	hasJFIF, hasAdobe, adobeTransform, compIDs, hasSOF := scanTIFFJPEGColorMarkers(stream.data)
	if !hasSOF {
		compIDs = [3]byte{stream.identities[0], stream.identities[1], stream.identities[2]}
	}
	if photo == 5 {
		ct := gfxgo.JPEGColorTransformNone
		if hasAdobe {
			if adobeTransform != 0 && adobeTransform != 2 {
				return false, nil
			}
			ct = gfxgo.JPEGColorTransformAuto
		}
		cmyk, err := gfxgo.DecodeJPEGCMYKPooledContext(ctx, stream.data, gfxgo.JPEGDecodeOptions{ColorTransform: ct})
		if err != nil {
			if ctxErr := checkContext(ctx); ctxErr != nil {
				return true, ctxErr
			}
			return false, nil
		}
		defer cmyk.Release()
		if cmyk.Width != region.Dx() || cmyk.Height != region.Dy() {
			return true, fmt.Errorf("%w: TIFF JPEG block dimensions", ErrInvalid)
		}
		if tiled {
			if region.Dx()%8 != 0 || region.Dy()%8 != 0 {
				return true, fmt.Errorf("%w: TIFF JPEG tile MCU alignment", ErrInvalid)
			}
		} else {
			stripRows, err := d.number(278, ^uint32(0), true)
			if err != nil {
				return true, err
			}
			if outHeight := out.bounds().Dy(); outHeight > 0 && stripRows < uint32(outHeight) && stripRows%8 != 0 {
				return true, fmt.Errorf("%w: TIFF JPEG strip MCU alignment", ErrInvalid)
			}
		}
		visible := region.Intersect(out.bounds())
		visW, visH := visible.Dx(), visible.Dy()
		outW := out.bounds().Dx()
		for y := range visH {
			srcRow := cmyk.Data[y*cmyk.Stride : y*cmyk.Stride+visW*4]
			dstBase := ((region.Min.Y+y)*outW + region.Min.X) * 4
			for x := range visW {
				si, di := x*4, dstBase+x*4
				out.native.values[di] = 65535 - uint16(srcRow[si])*257
				out.native.values[di+1] = 65535 - uint16(srcRow[si+1])*257
				out.native.values[di+2] = 65535 - uint16(srcRow[si+2])*257
				out.native.values[di+3] = 65535 - uint16(srcRow[si+3])*257
			}
		}
		return true, nil
	}
	opts := gfxgo.JPEGDecodeOptions{}
	if photo == 2 {
		if hasJFIF || (hasAdobe && adobeTransform != 0) {
			return false, nil
		}
		opts.ColorTransform = gfxgo.JPEGColorTransformNone
	} else if photo == 6 {
		if !hasJFIF && ((hasAdobe && adobeTransform == 0) || (compIDs[0] == 'R' && compIDs[1] == 'G' && compIDs[2] == 'B')) {
			return false, nil
		}
		opts.ColorTransform = gfxgo.JPEGColorTransformAuto
	}
	directSingleYCbCr := out.pixels == nil && out.native == nil && photo == 6 && region.Min == (image.Point{})
	var surf *gfxgo.Surface
	var err error
	if directSingleYCbCr {
		surf, err = gfxgo.DecodeJPEGToSurfaceContext(ctx, stream.data, opts)
	} else {
		surf, err = gfxgo.DecodeJPEGToSurfacePooledContext(ctx, stream.data, opts)
	}
	if err != nil {
		if ctxErr := checkContext(ctx); ctxErr != nil {
			return true, ctxErr
		}
		return false, nil
	}
	if !directSingleYCbCr {
		defer surf.Release()
	}
	if surf.Width != region.Dx() || surf.Height != region.Dy() {
		return true, fmt.Errorf("%w: TIFF JPEG block dimensions", ErrInvalid)
	}
	if photo <= 1 && surf.Format != gfxgo.PixelGray8 || photo >= 2 && surf.Format != gfxgo.PixelRGBA8Premul {
		return false, nil
	}
	if photo == 6 {
		if err := d.jpegSubsampling(ratio); err != nil {
			return true, err
		}
	}
	if tiled {
		if region.Dx()%(8*horizontal) != 0 || region.Dy()%int(8*vertical) != 0 {
			return true, fmt.Errorf("%w: TIFF JPEG tile MCU alignment", ErrInvalid)
		}
	} else {
		stripRows, err := d.number(278, ^uint32(0), true)
		if err != nil {
			return true, err
		}
		if outHeight := out.bounds().Dy(); outHeight > 0 && stripRows < uint32(outHeight) && stripRows%(8*vertical) != 0 {
			return true, fmt.Errorf("%w: TIFF JPEG strip MCU alignment", ErrInvalid)
		}
	}
	if directSingleYCbCr {
		out.pixels = &image.NRGBA{Pix: surf.Data, Stride: surf.Stride, Rect: region}
		return true, nil
	}
	if out.pixels == nil && out.native == nil && photo == 6 {
		out.pixels = image.NewNRGBA64(region)
	}
	visible := region.Intersect(out.bounds())
	visW, visH := visible.Dx(), visible.Dy()
	switch dst := out.pixels.(type) {
	case *image.Gray:
		for y := range visH {
			srcRow := surf.Data[y*surf.Stride : y*surf.Stride+visW]
			dstOff := dst.PixOffset(region.Min.X, region.Min.Y+y)
			dstRow := dst.Pix[dstOff : dstOff+visW]
			if photo == 0 {
				for x := range visW {
					dstRow[x] = 255 - srcRow[x]
				}
			} else {
				copy(dstRow, srcRow)
			}
		}
	case *image.NRGBA:
		for y := range visH {
			dstOff := dst.PixOffset(region.Min.X, region.Min.Y+y)
			dstRow := dst.Pix[dstOff : dstOff+visW*4]
			if surf.Format == gfxgo.PixelGray8 {
				srcRow := surf.Data[y*surf.Stride : y*surf.Stride+visW]
				for x := range visW {
					v := srcRow[x]
					if photo == 0 {
						v = 255 - v
					}
					di := x * 4
					dstRow[di], dstRow[di+1], dstRow[di+2], dstRow[di+3] = v, v, v, 255
				}
			} else {
				srcRow := surf.Data[y*surf.Stride : y*surf.Stride+visW*4]
				copy(dstRow, srcRow)
			}
		}
	case *image.NRGBA64:
		for y := range visH {
			dstOff := dst.PixOffset(region.Min.X, region.Min.Y+y)
			dstRow := dst.Pix[dstOff : dstOff+visW*8]
			if surf.Format == gfxgo.PixelGray8 {
				srcRow := surf.Data[y*surf.Stride : y*surf.Stride+visW]
				for x := range visW {
					v := srcRow[x]
					if photo == 0 {
						v = 255 - v
					}
					di := x * 8
					dstRow[di], dstRow[di+1], dstRow[di+2], dstRow[di+3], dstRow[di+4], dstRow[di+5], dstRow[di+6], dstRow[di+7] = v, v, v, v, v, v, 255, 255
				}
			} else {
				srcRow := surf.Data[y*surf.Stride : y*surf.Stride+visW*4]
				for x := range visW {
					si, di := x*4, x*8
					r, g, b := srcRow[si], srcRow[si+1], srcRow[si+2]
					dstRow[di], dstRow[di+1], dstRow[di+2], dstRow[di+3], dstRow[di+4], dstRow[di+5], dstRow[di+6], dstRow[di+7] = r, r, g, g, b, b, 255, 255
				}
			}
		}
	}
	return true, nil
}

// jpegSubsampling 核对TIFF声明的色度抽样与条带码流，不依赖图像扩展名或JFIF提示
// 入参: ratio 已解码的JPEG抽样布局
// 返回: error 字段、布局或能力错误
func (d *tiffDirectory) jpegSubsampling(ratio image.YCbCrSubsampleRatio) error {
	x, y := uint32(2), uint32(2)
	if d.entry[530] != nil {
		field, _, err := d.field(530, 2, false)
		if err != nil {
			return err
		}
		x, y = uint32(d.order.Uint16(field)), uint32(d.order.Uint16(field[2:]))
	}
	var expected image.YCbCrSubsampleRatio
	switch {
	case x == 1 && y == 1:
		expected = image.YCbCrSubsampleRatio444
	case x == 2 && y == 1:
		expected = image.YCbCrSubsampleRatio422
	case x == 2 && y == 2:
		expected = image.YCbCrSubsampleRatio420
	case x == 1 && y == 2:
		expected = image.YCbCrSubsampleRatio440
	case x == 4 && y == 1:
		expected = image.YCbCrSubsampleRatio411
	case x == 4 && y == 2:
		expected = image.YCbCrSubsampleRatio410
	default:
		return fmt.Errorf("%w: TIFF YCbCr subsampling", ErrUnsupported)
	}
	if expected != ratio {
		return fmt.Errorf("%w: TIFF JPEG subsampling mismatch", ErrInvalid)
	}
	return nil
}

// jpegExtraBlock 在取消检查下解码附加样本，完成全部分量后统一应用TIFF透明度解释
// 入参: ctx 取消上下文, out 目标图像, stream 完整JPEG流, region 存储矩形, tiled 是否采用图块, photo TIFF颜色解释, bits 样本位数, maxPixels 像素容量上限
// 返回: error 码流、布局、容量或取消错误
func (d *tiffDirectory) jpegExtraBlock(ctx context.Context, out *rasterImage, stream tiffJPEGTable, region image.Rectangle, tiled bool, photo, bits uint32, maxPixels uint64) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	for c := range stream.components {
		if stream.sampling[c] != 0x11 {
			return fmt.Errorf("%w: TIFF JPEG extra sample sampling", ErrInvalid)
		}
	}
	if stream.process != 0xc3 {
		if tiled && (region.Dx()%8 != 0 || region.Dy()%8 != 0) {
			return fmt.Errorf("%w: TIFF JPEG tile MCU alignment", ErrInvalid)
		}
		rows, err := d.number(278, ^uint32(0), true)
		if err != nil {
			return err
		}
		if !tiled && rows < uint32(out.bounds().Dy()) && rows%8 != 0 {
			return fmt.Errorf("%w: TIFF JPEG strip MCU alignment", ErrInvalid)
		}
	}
	raw, err := tiffJPEGSampleBufferWithLimit(region, stream.components, maxPixels)
	if err != nil {
		return err
	}
	if stream.process == 0xc3 {
		err = decodeTIFFLosslessJPEG(ctx, raw, stream, raw.bounds(), photo)
	} else {
		err = decodeTIFFJPEGPlanes(ctx, raw.native, stream)
	}
	if err != nil {
		return err
	}
	alpha, err := d.number(338, 0, false)
	if err != nil {
		return err
	}
	format := tiffPixelFormat{photo: photo, bits: bits, channels: uint32(stream.components), alpha: alpha}
	format.writeJPEGSamples(out, raw.native, region)
	return nil
}

// writeJPEGSamples 写入十六位原始样本，透明度和ICC颜色分量保持分离
// 入参: out 目标图像, raw 块内分量, region 块在目标图像中的位置
func (f *tiffPixelFormat) writeJPEGSamples(out *rasterImage, raw *imageComponents, region image.Rectangle) {
	visible := region.Intersect(out.bounds())
	visW, visH := visible.Dx(), visible.Dy()
	ch := raw.channels
	if out.native != nil {
		stride := out.native.channels
		if out.native.alpha {
			stride++
		}
		outW := out.native.bounds.Dx()
		for y := range visH {
			srcBase := y * raw.bounds.Dx() * ch
			dstBase := ((visible.Min.Y+y)*outW + visible.Min.X) * stride
			for x := range visW {
				si, di := srcBase+x*ch, dstBase+x*stride
				alpha := raw.values[si+ch-1]
				for c := range out.native.channels {
					v := raw.values[si+c]
					if f.alpha == 1 {
						v = imageUnassociateSample(v, alpha)
					}
					out.native.values[di+c] = v
				}
				if out.native.alpha {
					out.native.values[di+out.native.channels] = alpha
				}
			}
		}
		return
	}
	switch dst := out.pixels.(type) {
	case *image.NRGBA:
		for y := range visH {
			srcBase := y * raw.bounds.Dx() * ch
			dstOff := dst.PixOffset(visible.Min.X, visible.Min.Y+y)
			dstRow := dst.Pix[dstOff : dstOff+visW*4]
			for x := range visW {
				si, di := srcBase+x*ch, x*4
				r := uint8(raw.values[si] >> 8)
				if f.photo == 0 {
					r = 255 - r
				}
				g, b, a := r, r, uint8(255)
				if f.photo == 2 {
					g, b = uint8(raw.values[si+1]>>8), uint8(raw.values[si+2]>>8)
				}
				if f.alpha != 0 {
					a = uint8(raw.values[si+ch-1] >> 8)
				}
				dstRow[di], dstRow[di+1], dstRow[di+2], dstRow[di+3] = r, g, b, a
			}
		}
	case *image.NRGBA64:
		for y := range visH {
			srcBase := y * raw.bounds.Dx() * ch
			dstOff := dst.PixOffset(visible.Min.X, visible.Min.Y+y)
			dstRow := dst.Pix[dstOff : dstOff+visW*8]
			for x := range visW {
				si, di := srcBase+x*ch, x*8
				var sample [4]uint16
				copy(sample[:ch], raw.values[si:si+ch])
				if f.alpha == 1 {
					for c := range ch - 1 {
						sample[c] = imageUnassociateSample(sample[c], sample[ch-1])
					}
				}
				if f.photo == 0 {
					sample[0] = 65535 - sample[0]
				}
				r, g, b, a := sample[0], sample[0], sample[0], uint16(65535)
				if f.photo == 2 {
					g, b = sample[1], sample[2]
				}
				if f.alpha != 0 {
					a = sample[ch-1]
					if f.alpha == 1 && a == 0 {
						r, g, b = 0, 0, 0
					}
				}
				dstRow[di], dstRow[di+1], dstRow[di+2], dstRow[di+3], dstRow[di+4], dstRow[di+5], dstRow[di+6], dstRow[di+7] = byte(r>>8), byte(r), byte(g>>8), byte(g), byte(b>>8), byte(b), byte(a>>8), byte(a)
			}
		}
	}
}

// symbol 读取并转写规范霍夫曼码，不改变系数或预测差值
// 入参: b 源位流, h 当前码表
// 返回: byte 符号, error 截断或码字错误
func (w *tiffJPEGEntropyWriter) symbol(b *losslessBits, h *losslessHuffman) (byte, error) {
	code := uint32(0)
	for n := range 16 {
		bit, err := b.bits(1)
		if err != nil {
			return 0, err
		}
		w.put(bit, 1)
		code = code<<1 | bit
		if code >= h.first[n] && code-h.first[n] < h.count[n] {
			return h.symbols[h.index[n]+int(code-h.first[n])], nil
		}
	}
	return 0, fmt.Errorf("%w: TIFF JPEG Huffman code", ErrInvalid)
}

// copy 转写指定数量的系数附加位
// 入参: b 源位流, count 位数
// 返回: error 截断或填充错误
func (w *tiffJPEGEntropyWriter) copy(b *losslessBits, count uint) error {
	value, err := b.bits(count)
	if err == nil {
		w.put(value, count)
	}
	return err
}

// put 写入高位优先的熵编码位，并对FF字节填充零
// 入参: value 位值, count 位数
func (w *tiffJPEGEntropyWriter) put(value uint32, count uint) {
	w.word = w.word<<count | value
	w.count += count
	for w.count >= 8 {
		w.count -= 8
		value := byte(w.word >> w.count)
		w.data = append(w.data, value)
		if value == 255 {
			w.data = append(w.data, 0)
		}
	}
}

// finish 用全一填充位结束当前熵编码段
func (w *tiffJPEGEntropyWriter) finish() {
	if w.count != 0 {
		count := 8 - w.count
		w.put(1<<count-1, count)
	}
}

// legacyExtraJPEG 校验多扫描交换流与TIFF逐分量定义，避免将五分量重建为非法单扫描
// 入参: width 宽度, height 高度, channels 分量数, bits 样本精度
// 返回: tiffLegacyExtraJPEG 完整交换流解码状态, error 字段、扫描或能力错误
func (d *tiffDirectory) legacyExtraJPEG(width, height, channels, bits uint32) (tiffLegacyExtraJPEG, error) {
	var result tiffLegacyExtraJPEG
	process, err := d.number(512, 0, false)
	if err != nil {
		return result, err
	}
	if d.entry[512] == nil || process != 1 && process != 14 || process == 1 && bits != 8 || channels != 5 {
		return result, fmt.Errorf("%w: TIFF multiscan JPEG process", ErrInvalid)
	}
	source, err := d.legacyInterchange()
	if err != nil {
		return result, err
	}
	if source == nil {
		return result, fmt.Errorf("%w: TIFF multiscan JPEG requires interchange scan definitions", ErrUnsupported)
	}
	if uint64(len(source)) > max(uint64(rasterMaxWork), uint64(len(d.data)))/5 {
		return result, fmt.Errorf("%w: TIFF multiscan interchange work", ErrLimit)
	}
	stream, err := normalizeTIFFJPEG(source, false, tiffJPEGTable{})
	if err != nil {
		return result, err
	}
	want := byte(0xc0)
	if process == 14 {
		want = 0xc3
	}
	if stream.process != want || stream.components != int(channels) || uint32(stream.precision) != bits || uint32(stream.width) != width || uint32(stream.height) != height {
		return result, fmt.Errorf("%w: TIFF multiscan JPEG interchange frame", ErrInvalid)
	}
	var definitions [3][5][]byte
	var predictors, points [5]uint32
	for kind, tag := range []uint16{519, 520, 521} {
		if process == 14 && tag != 520 {
			continue
		}
		if d.entry[tag] == nil || d.order.Uint16(d.entry[tag][2:]) != 4 {
			return result, fmt.Errorf("%w: TIFF multiscan JPEG table offsets", ErrInvalid)
		}
		field, _, err := d.field(tag, 5, true)
		if err != nil {
			return result, err
		}
		for c := range 5 {
			offset := uint64(d.order.Uint32(field[c*4:]))
			size := uint64(64)
			if tag != 519 {
				if offset > uint64(len(d.data)) || uint64(len(d.data))-offset < 16 {
					return result, fmt.Errorf("%w: TIFF multiscan Huffman offset", ErrInvalid)
				}
				size = 16
				for _, n := range d.data[offset : offset+16] {
					size += uint64(n)
				}
			}
			if offset > uint64(len(d.data)) || size > uint64(len(d.data))-offset {
				return result, fmt.Errorf("%w: TIFF multiscan JPEG table range", ErrInvalid)
			}
			definitions[kind][c] = d.data[offset : offset+size]
		}
	}
	if process == 14 {
		field, _, err := d.field(517, 5, false)
		if err != nil {
			return result, err
		}
		for c := range 5 {
			predictors[c] = uint32(d.order.Uint16(field[c*2:]))
		}
		if d.entry[518] != nil {
			field, _, err = d.field(518, 5, false)
			if err != nil {
				return result, err
			}
			for c := range 5 {
				points[c] = uint32(d.order.Uint16(field[c*2:]))
			}
		}
	}
	restart, err := d.number(515, 0, false)
	if err != nil {
		return result, err
	}
	if err := validateTIFFLegacyExtraScans(stream, definitions, predictors, points, uint16(restart)); err != nil {
		return result, err
	}
	entropy, err := extractTIFFLegacyExtraEntropy(source)
	if err != nil {
		return result, err
	}
	result.entropy = entropy
	result.stream = stream
	return result, nil
}

// jpegTables 读取可选共享码表，不将TIFF字段的字节序应用到JPEG数据
// 返回: tiffJPEGTable 共享码表, error 字段或码流错误
func (d *tiffDirectory) jpegTables() (tiffJPEGTable, error) {
	data, err := d.byteField(347, max(uint64(rasterMaxWork), uint64(len(d.data))))
	if err != nil {
		return tiffJPEGTable{}, err
	}
	if data == nil {
		return tiffJPEGTable{}, nil
	}
	value, err := normalizeTIFFJPEG(data, true, tiffJPEGTable{})
	if err != nil {
		return tiffJPEGTable{}, err
	}
	value.data = value.data[2 : len(value.data)-2]
	return value, nil
}

// legacyLosslessJPEG 校验无损JPEG的逐分量预测、点变换和霍夫曼表，不采用DCT码表
// 入参: width 图像宽度, height 图像高度, photo TIFF颜色解释, channels 分量数, bits 样本精度
// 返回: tiffLegacyJPEG 解码参数, error 字段或能力错误
func (d *tiffDirectory) legacyLosslessJPEG(width, height, photo, channels, bits uint32) (tiffLegacyJPEG, error) {
	l := tiffLegacyJPEG{channels: int(channels), lossless: true, bits: bits, tables: []byte{0xff, 0xd8}}
	if channels < 1 || channels > 4 || bits < 2 || bits > 16 {
		return l, fmt.Errorf("%w: TIFF lossless JPEG sample layout", ErrInvalid)
	}
	if photo == 6 {
		return l, fmt.Errorf("%w: TIFF lossless JPEG YCbCr sampling", ErrUnsupported)
	}
	restart, err := d.number(515, 0, false)
	if err != nil {
		return l, err
	}
	l.restart = uint16(restart)
	predictors, _, err := d.field(517, l.channels, false)
	if err != nil {
		return l, err
	}
	var points []byte
	if d.entry[518] != nil {
		points, _, err = d.field(518, l.channels, false)
		if err != nil {
			return l, err
		}
	}
	if d.entry[520] == nil || d.order.Uint16(d.entry[520][2:]) != 4 {
		return l, fmt.Errorf("%w: TIFF lossless JPEG Huffman offset field", ErrInvalid)
	}
	offsets, _, err := d.field(520, l.channels, true)
	if err != nil {
		return l, err
	}
	var definitions [4][]byte
	for c := range l.channels {
		l.sampling[c], l.scanOrder[c], l.dc[c] = 0x11, byte(c), byte(c)
		l.predictor[c] = uint32(d.order.Uint16(predictors[c*2:]))
		if points != nil {
			l.point[c] = uint32(d.order.Uint16(points[c*2:]))
		}
		if l.predictor[c] < 1 || l.predictor[c] > 7 || l.point[c] >= bits {
			return l, fmt.Errorf("%w: TIFF lossless JPEG prediction parameters", ErrInvalid)
		}
		offset := uint64(d.order.Uint32(offsets[c*4:]))
		if offset > uint64(len(d.data)) || uint64(len(d.data))-offset < 16 {
			return l, fmt.Errorf("%w: TIFF lossless JPEG Huffman offset", ErrInvalid)
		}
		size := uint64(16)
		for _, count := range d.data[offset : offset+16] {
			size += uint64(count)
		}
		if size > 33 || size > uint64(len(d.data))-offset {
			return l, fmt.Errorf("%w: TIFF lossless JPEG Huffman range", ErrInvalid)
		}
		definitions[c] = d.data[offset : offset+size]
		l.huffman[c], err = readLosslessHuffman(definitions[c])
		if err != nil {
			return l, err
		}
		payload := append([]byte{byte(c)}, definitions[c]...)
		l.tables = appendTIFFJPEGMarker(l.tables, 0xc4, payload)
	}
	interchange, err := d.legacyInterchange()
	if err != nil || interchange == nil {
		return l, err
	}
	stream, err := normalizeTIFFJPEG(interchange, false, tiffJPEGTable{})
	if err != nil {
		return l, err
	}
	if stream.process != 0xc3 || stream.components != l.channels || !bytes.Equal(stream.sampling[:l.channels], l.sampling[:l.channels]) {
		return l, fmt.Errorf("%w: TIFF lossless JPEG interchange frame", ErrInvalid)
	}
	h, err := readTIFFLegacyHeader(stream.data)
	if err != nil {
		return l, err
	}
	if len(h.frame) != 6+3*l.channels || uint32(h.frame[0]) != bits || uint32(binary.BigEndian.Uint16(h.frame[1:])) != height || uint32(binary.BigEndian.Uint16(h.frame[3:])) != width || len(h.scan) != 4+2*l.channels || int(h.scan[0]) != l.channels || h.scan[len(h.scan)-2] != 0 || h.scan[len(h.scan)-1]>>4 != 0 || h.restart != l.restart {
		return l, fmt.Errorf("%w: TIFF lossless JPEG interchange dimensions or scan", ErrInvalid)
	}
	var seen [4]bool
	for scanIndex := range l.channels {
		identity := h.scan[1+scanIndex*2]
		component := -1
		for c := range l.channels {
			if h.frame[6+c*3] == identity {
				component = c
				break
			}
		}
		selector := h.scan[2+scanIndex*2]
		if component < 0 || seen[component] || selector&15 != 0 || selector>>4 > 3 {
			return l, fmt.Errorf("%w: TIFF lossless JPEG interchange component", ErrInvalid)
		}
		seen[component] = true
		if h.frame[8+component*3] != 0 || uint32(h.scan[len(h.scan)-3]) != l.predictor[component] || uint32(h.scan[len(h.scan)-1]) != l.point[component] || !bytes.Equal(h.huffman[selector>>4], definitions[component]) {
			return l, fmt.Errorf("%w: conflicting TIFF lossless JPEG interchange definitions", ErrInvalid)
		}
		l.scanOrder[scanIndex] = byte(component)
	}
	l.interchange = true
	return l, nil
}

// losslessBlockDecode 在取消检查下复用两行样本解码TIFF独立块或JPEG分量扫描
// 入参: ctx 取消上下文, out 目标图像, data 熵编码字节, region 存储矩形, photo TIFF颜色解释, components JPEG目标通道，nil表示TIFF块
// 返回: error 熵编码、样本、资源或取消错误
func (l *tiffLegacyJPEG) losslessBlockDecode(ctx context.Context, out *rasterImage, data []byte, region image.Rectangle, photo uint32, components []int) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	width, height := region.Dx(), region.Dy()
	if width < 1 || height < 1 || width > 65535 || height > 65535 {
		return fmt.Errorf("%w: lossless JPEG dimensions", ErrLimit)
	}
	const losslessMaxSamples = uint64(1) << 30
	if uint64(width)*uint64(height)*uint64(l.channels) > losslessMaxSamples || uint64(len(data)) > min(uint64(^uint(0)>>1), losslessMaxSamples) {
		return fmt.Errorf("%w: lossless JPEG decoding budget", ErrLimit)
	}
	rows := make([]uint16, width*l.channels*2)
	previous, current := rows[:width*l.channels], rows[width*l.channels:]
	b := losslessBits{data: data}
	restartMCU, lastRestart := 0, -1
	visible := region.Intersect(out.bounds())
	maximum := uint32((1 << l.bits) - 1)
	scale := uint32(65535) / maximum
	if scale*maximum != 65535 {
		scale = 0
	}
	for y := range height {
		if y&15 == 0 {
			if err := checkContext(ctx); err != nil {
				return err
			}
		}
		for x := range width {
			mcu := y*width + x
			if mcu != 0 && l.restart != 0 && mcu%int(l.restart) == 0 {
				var err error
				lastRestart, err = b.restart(lastRestart)
				if err != nil {
					return err
				}
				if l.strictRestart && lastRestart != (mcu/int(l.restart)-1)&7 {
					return fmt.Errorf("%w: TIFF lossless JPEG initial restart", ErrInvalid)
				}
				restartMCU = mcu
			}
			since := mcu - restartMCU
			var sample [4]uint16
			for scanIndex := range l.channels {
				c := int(l.scanOrder[scanIndex])
				at := x*l.channels + c
				prediction := 1 << (l.bits - l.point[c] - 1)
				if since > 0 && since < width {
					if x != 0 {
						prediction = int(current[at-l.channels])
					}
				} else if since >= width {
					prediction = int(previous[at])
					if x != 0 && since > width {
						prediction = losslessPrediction(l.predictor[c], int(current[at-l.channels]), int(previous[at]), int(previous[at-l.channels]))
					}
				}
				difference, err := b.difference(&l.huffman[c])
				if err != nil {
					return err
				}
				value := uint16(prediction + difference)
				if uint32(value) > (1<<(l.bits-l.point[c]))-1 {
					return fmt.Errorf("%w: lossless JPEG sample range", ErrInvalid)
				}
				current[at] = value
				expanded := uint32(value) << l.point[c]
				if scale == 0 {
					sample[c] = uint16(expanded * 65535 / maximum)
				} else {
					sample[c] = uint16(expanded * scale)
				}
			}
			if x >= visible.Dx() || y >= visible.Dy() {
				continue
			}
			targetX, targetY := region.Min.X+x, region.Min.Y+y
			if components != nil {
				if out.native != nil {
					at := (targetY*out.bounds().Dx() + targetX) * out.native.channels
					for c, component := range components {
						out.native.values[at+component] = sample[c]
					}
					continue
				}
				switch pixels := out.pixels.(type) {
				case *image.Gray:
					v := sample[0]
					if photo == 0 {
						v = 65535 - v
					}
					pixels.Pix[pixels.PixOffset(targetX, targetY)] = byte(v >> 8)
				case *image.Gray16:
					v := sample[0]
					if photo == 0 {
						v = 65535 - v
					}
					at := pixels.PixOffset(targetX, targetY)
					pixels.Pix[at], pixels.Pix[at+1] = byte(v>>8), byte(v)
				case *image.NRGBA:
					at := pixels.PixOffset(targetX, targetY)
					if out.channels == 1 {
						v := sample[0]
						if photo == 0 {
							v = 65535 - v
						}
						b := byte(v >> 8)
						pixels.Pix[at], pixels.Pix[at+1], pixels.Pix[at+2] = b, b, b
					} else {
						for c, component := range components {
							pixels.Pix[at+component] = byte(sample[c] >> 8)
						}
					}
					pixels.Pix[at+3] = 255
				case *image.NRGBA64:
					at := pixels.PixOffset(targetX, targetY)
					if out.channels == 1 {
						if photo == 0 {
							sample[0] = 65535 - sample[0]
						}
						for c := range 3 {
							binary.BigEndian.PutUint16(pixels.Pix[at+c*2:], sample[0])
						}
					} else {
						for c, component := range components {
							binary.BigEndian.PutUint16(pixels.Pix[at+component*2:], sample[c])
						}
					}
					pixels.Pix[at+6], pixels.Pix[at+7] = 255, 255
				}
			} else if out.native != nil {
				at := (targetY*out.bounds().Dx() + targetX) * l.channels
				copy(out.native.values[at:at+l.channels], sample[:l.channels])
			} else {
				if photo == 0 {
					sample[0] = 65535 - sample[0]
				}
				if photo <= 1 {
					sample[1], sample[2] = sample[0], sample[0]
				}
				switch pixels := out.pixels.(type) {
				case *image.Gray:
					pixels.Pix[pixels.PixOffset(targetX, targetY)] = byte(sample[0] >> 8)
				case *image.Gray16:
					at := pixels.PixOffset(targetX, targetY)
					pixels.Pix[at], pixels.Pix[at+1] = byte(sample[0]>>8), byte(sample[0])
				case *image.NRGBA:
					at := pixels.PixOffset(targetX, targetY)
					pixels.Pix[at], pixels.Pix[at+1], pixels.Pix[at+2], pixels.Pix[at+3] = byte(sample[0]>>8), byte(sample[1]>>8), byte(sample[2]>>8), 255
				case *image.NRGBA64:
					at := pixels.PixOffset(targetX, targetY)
					pixels.Pix[at], pixels.Pix[at+1], pixels.Pix[at+2], pixels.Pix[at+3], pixels.Pix[at+4], pixels.Pix[at+5], pixels.Pix[at+6], pixels.Pix[at+7] = byte(sample[0]>>8), byte(sample[0]), byte(sample[1]>>8), byte(sample[1]), byte(sample[2]>>8), byte(sample[2]), 255, 255
				}
			}
		}
		previous, current = current, previous
	}
	if err := b.align(); err != nil {
		return err
	}
	if b.pos != len(data) {
		return fmt.Errorf("%w: lossless JPEG trailing entropy", ErrInvalid)
	}
	return nil
}

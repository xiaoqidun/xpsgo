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
	"bytes"
	"cmp"
	"context"
	"encoding/binary"
	"encoding/hex"
	"encoding/xml"
	"errors"
	"fmt"
	"maps"
	"math"
	"math/bits"
	"net/url"
	"path"
	"slices"
	"sort"
	"strconv"
	"strings"
	"unicode/utf16"
	"unicode/utf8"
)

// fontChecksumBlock 限定每次区间查询的边缘扫描量，必须是四的倍数
const fontChecksumBlock = 256

// FontEmbeddingUnknown 等常量表示OpenType OS/2表字体嵌入许可等级枚举
const (
	// FontEmbeddingUnknown 表示未知字体嵌入许可
	FontEmbeddingUnknown FontEmbeddingPermission = iota
	// FontEmbeddingInstallable 表示可安装嵌入许可
	FontEmbeddingInstallable
	// FontEmbeddingRestricted 表示受限禁止嵌入与编辑许可
	FontEmbeddingRestricted
	// FontEmbeddingPreviewPrint 表示仅允许预览与打印嵌入许可
	FontEmbeddingPreviewPrint
	// FontEmbeddingEditable 表示允许可编辑嵌入许可
	FontEmbeddingEditable
)

// fontGlyphClusterMax 限制单次字形簇解算允许展开的最大字形数量
const fontGlyphClusterMax = 1 << 20

// cffMaxDictEntries 等常量限制CFF字体字典条目数与浮点操作数编码长度上限
const (
	// cffMaxDictEntries 限制单个CFF字典允许的最大条目数
	cffMaxDictEntries = 1 << 16
	// cffMaxRealBytes 限制单个CFF浮点操作数编码的最大字节数
	cffMaxRealBytes = 4096
)

// cffStandardEncoding 保存CFF标准编码的字符码到SID映射表
var cffStandardEncoding = [256]uint16{
	0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
	0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
	1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
	17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
	33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
	49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
	65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
	81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 0,
	0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
	0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
	0, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110,
	0, 111, 112, 113, 114, 0, 115, 116, 117, 118, 119, 120, 121, 122, 0, 123,
	0, 124, 125, 126, 127, 128, 129, 130, 131, 0, 132, 133, 0, 134, 135, 136,
	137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
	0, 138, 0, 139, 0, 0, 0, 0, 140, 141, 142, 143, 0, 0, 0, 0,
	0, 144, 0, 0, 0, 145, 0, 0, 146, 147, 148, 149, 0, 0, 0, 0,
}

// cffExpertEncoding 保存CFF专家编码的字符码到SID映射表
var cffExpertEncoding = [256]uint16{
	0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
	0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
	1, 229, 230, 0, 231, 232, 233, 234, 235, 236, 237, 238, 13, 14, 15, 99,
	239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 27, 28, 249, 250, 251, 252,
	0, 253, 254, 255, 256, 257, 0, 0, 0, 258, 0, 0, 259, 260, 261, 262,
	0, 0, 263, 264, 265, 0, 266, 109, 110, 267, 268, 269, 0, 270, 271, 272,
	273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288,
	289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 0,
	0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
	0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
	0, 304, 305, 306, 0, 0, 307, 308, 309, 310, 311, 0, 312, 0, 0, 313,
	0, 0, 314, 315, 0, 0, 316, 317, 318, 0, 0, 0, 158, 155, 163, 319,
	320, 321, 322, 323, 324, 325, 0, 0, 326, 150, 164, 169, 327, 328, 329, 330,
	331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346,
	347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362,
	363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378,
}

// cffExpertCharset 保存CFF专家字符集按GID顺序排列的SID映射表
var cffExpertCharset = [...]uint16{
	0, 1, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 13, 14, 15, 99,
	239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 27, 28, 249, 250, 251, 252,
	253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 109, 110,
	267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282,
	283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298,
	299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314,
	315, 316, 317, 318, 158, 155, 163, 319, 320, 321, 322, 323, 324, 325, 326, 150,
	164, 169, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340,
	341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356,
	357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372,
	373, 374, 375, 376, 377, 378,
}

// cffExpertSubsetCharset 保存CFF专家子集字符集按GID顺序排列的SID映射表
var cffExpertSubsetCharset = [...]uint16{
	0, 1, 231, 232, 235, 236, 237, 238, 13, 14, 15, 99, 239, 240, 241, 242,
	243, 244, 245, 246, 247, 248, 27, 28, 249, 250, 251, 253, 254, 255, 256, 257,
	258, 259, 260, 261, 262, 263, 264, 265, 266, 109, 110, 267, 268, 269, 270, 272,
	300, 301, 302, 305, 314, 315, 158, 155, 163, 320, 321, 322, 323, 324, 325, 326,
	150, 164, 169, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339,
	340, 341, 342, 343, 344, 345, 346,
}

// fontTable 保存字体表相对于完整字体部件的范围及校验和
type fontTable struct {
	offset   uint32
	length   uint32
	checksum uint32
}

// fontIssue 记录可安全读取但不符合字体封装规范的问题
type fontIssue struct {
	table   string
	message string
}

// fontFace 保存单个字体面的只读表视图，不接管输入数据
type fontFace struct {
	data       []byte
	offset     uint32
	tables     map[string]fontTable
	cff        bool
	collection bool
	issues     []fontIssue
}

// fontChecksums 保存按字节位置模四分块累加的只读字体校验和前缀
type fontChecksums struct {
	data   []byte
	prefix [][4]uint32
}

// fontCacheKey 区分包内字体部件及集合索引，部件键按OPC规则忽略大小写
type fontCacheKey struct {
	part  string
	index uint32
}

// fontCache 保存单次处理的字体数据、字体面预算与可选跨页共享阅读器字体缓存引用
type fontCache struct {
	pkg       *packageReader
	reader    *Reader
	ctx       context.Context
	locked    bool
	data      map[string][]byte
	faces     map[fontCacheKey]*fontSource
	remaining int64
	maxFaces  int
	created   map[fontCacheKey]bool
	checksums map[string]fontChecksums
}

// FontEmbeddingPermission 表示OpenType字体OS/2表声明的嵌入许可级别
type FontEmbeddingPermission uint8

// FontResource 保存已解混淆的只读字体程序、名称、格式、样式、度量及嵌入权限元数据
// Data为独立字节副本，与内部解析状态隔离；Ascender与Descender采用hhea设计单位
// EmbeddingPermission保留OS/2原始fsType位掩码，Permission表示许可级别，受限状态由IsRestricted提供
type FontResource struct {
	Part                string
	CollectionIndex     uint32
	HasCollectionIndex  bool
	Obfuscated          bool
	IsCollection        bool
	IsCFF               bool
	FamilyName          string
	SubfamilyName       string
	FullName            string
	PostScriptName      string
	Data                []byte
	UnitsPerEm          uint16
	Ascender            int16
	Descender           int16
	TypoAscender        int16
	TypoDescender       int16
	GlyphCount          int
	Weight              uint16
	Italic              bool
	FixedWidth          bool
	Serif               bool
	FontBBox            Rect
	EmbeddingPermission uint16
	Permission          FontEmbeddingPermission
	source              *fontSource
}

// fontResourceNameSet 保存从name表提取的各类字体名称
type fontResourceNameSet struct {
	family     string
	subfamily  string
	full       string
	postScript string
}

// fontResourceStyleInfo 保存从head、OS/2及post表提取的只读字体样式与包围盒元数据
type fontResourceStyleInfo struct {
	weight        uint16
	italic        bool
	fixedWidth    bool
	serif         bool
	fontBBox      Rect
	typoAscender  int16
	typoDescender int16
}

// fontMetrics 保存未缩放的字体设计度量及原始权限信息，不执行嵌入权限策略
type fontMetrics struct {
	unitsPerEm uint16
	numGlyphs  uint16
	hhea       fontMetricHeader
	vhea       *fontMetricHeader
	hmtx       []byte
	vmtx       []byte
	os2        *fontOS2Metrics
	vorg       []byte
}

// fontMetricHeader 保存横向或竖向度量头的公共字段
type fontMetricHeader struct {
	ascender    int16
	descender   int16
	longMetrics uint16
}

// fontOS2Metrics 保存OS/2版本、原始权限标志及排版度量
type fontOS2Metrics struct {
	version       uint16
	fsType        uint16
	typoAscender  int16
	typoDescender int16
}

// glyphRun 保存未重排的字形定位结果及设计单位粗体扩张半径
type glyphRun struct {
	glyphs     []positionedGlyph
	rtl        bool
	sideways   bool
	bold       bool
	italic     bool
	boldRadius float64
}

// positionedGlyph 保存字形编号、UTF-16簇范围、局部原点、竖排原点及设计单位到局部坐标的变换矩阵
type positionedGlyph struct {
	gid             uint16
	cluster         int
	clusterStart    int
	clusterEnd      int
	explicitIndex   bool
	explicitAdvance bool
	nominal         Point
	origin          Point
	verticalOrigin  Point
	advance         float64
	matrix          Matrix
}

// FontUsage 保存一个字体面的实际字形编号，包含.notdef，列表按编号递增且无重复
// 不展开复合字形依赖，依赖闭包由裁剪后端处理；Part保持包内原始部件名
type FontUsage struct {
	Part            string
	CollectionIndex uint32
	Glyphs          []uint16
}

// ResolvedGlyphItem 保存单个已解算字形相对于Glyphs原点的编号、局部偏移、步进、竖排原点与变换矩阵
type ResolvedGlyphItem struct {
	GlyphID        uint16
	Origin         Point
	DeltaX         float64
	DeltaY         float64
	Advance        float64
	VerticalOrigin Point
	Transform      Matrix
	IsRTL          bool
	IsSideways     bool
}

// ResolvedGlyphCluster 保存按ECMA-388 5.1解算的单个字形簇的码点区间、UTF-8字节区间、逻辑文本与字形定位结果
type ResolvedGlyphCluster struct {
	RuneStart      int
	RuneCount      int
	UTF8Start      int
	UTF8End        int
	Text           string
	GlyphStart     int
	GlyphCount     int
	GlyphIDs       []uint16
	Glyphs         []ResolvedGlyphItem
	Origin         Point
	DeltaX         float64
	DeltaY         float64
	VerticalOrigin Point
	IsRTL          bool
	IsSideways     bool
}

// fontUsageCollector 汇总全部原始固定布局标记，包括未选兼容分支和未引用字典
type fontUsageCollector struct {
	reader   *Reader
	fonts    fontCache
	usage    map[fontCacheKey]map[uint16]bool
	implicit map[fontCacheKey]map[rune]uint16
	work     int
	context  context.Context
}

// fontUsageAltState 跟踪单遍FontUsage扫描中的AlternateContent结构校验状态
type fontUsageAltState struct {
	depth         int
	contentDepths []int
	choices       int
	fallbackSeen  bool
	isRoot        bool
	selected      bool
	branchActive  bool
	branchDepths  []int
	rootElements  int
}

// fontUsageMCEChecker 在单遍词元扫描中补充校验MCE控制结构、根元素约束与属性合法性
type fontUsageMCEChecker struct {
	tracker *resourceMarkupScopeTracker
	alts    []fontUsageAltState
	depth   int
}

// cffOperand 保存CFF字典数值及其是否采用实数编码
type cffOperand struct {
	value float64
	real  bool
}

// cffEntry 保存字典操作符及按原顺序排列的操作数
type cffEntry struct {
	operator uint16
	operands []cffOperand
}

// cffDict 保留CFF字典的条目顺序，不在词法解析时忽略未知操作符
type cffDict []cffEntry

// cffSet 保存CFF1字体集的固定索引区及顶层字典，字节视图在使用期间不得修改
type cffSet struct {
	data       []byte
	names      [][]byte
	top        []cffDict
	strings    [][]byte
	globalSubr [][]byte
}

// cffPrivate 保存私有字典、局部子程序及字形宽度默认值
type cffPrivate struct {
	dict         cffDict
	localSubr    [][]byte
	defaultWidth float64
	nominalWidth float64
	randomSeed   int32
}

// cffCharset 保存包含隐式.notdef的GID到SID或CID映射及唯一反查表
type cffCharset struct {
	values  []uint16
	byValue map[uint16]uint16
	cid     bool
}

// type2Context 保存当前字体字典的只读子程序、宽度参数及执行与几何构建预算
type type2Context struct {
	globalSubr    [][]byte
	localSubr     [][]byte
	defaultWidth  float64
	nominalWidth  float64
	randomSeed    int32
	maxOperations int
	context       context.Context
	work          *int
	geometryStep  func(int) error
}

// type2Glyph 保存未应用FontMatrix且y向上的非零填充轮廓及字形宽度
type type2Glyph struct {
	geometry Geometry
	width    float64
	seac     *type2Seac
}

// type2Seac 保存StandardEncoding中的组合字符编号，不是当前字体编码或GID
type type2Seac struct {
	offset Point
	base   uint8
	accent uint8
}

// cffType2OperandMeta 记录Type2操作数在源字节码中的切片来源，供子程序重编号追踪复用
type cffType2OperandMeta struct {
	tag     uint64
	start   int
	end     int
	literal bool
}

// cffType2Callbacks 定义共享Type2执行内核对轮廓构建或子程序追踪的回调钩子
type cffType2Callbacks struct {
	spend      func(count int) error
	onCallSubr func(isGlobal bool, index int, meta cffType2OperandMeta) (uint64, error)
	onWidth    func(delta float64) error
	onPath     func(op byte, args []float64) error
	onFlex     func(op byte, args []float64) error
	onEndChar  func(args []float64) error
}

// cffType2Engine 封装Type2字形程序的共享字节码解码、操作数栈、暂存区、提示与子程序调度内核
type cffType2Engine struct {
	globalSubr    [][]byte
	localSubr     [][]byte
	stack         [48]float64
	meta          [48]cffType2OperandMeta
	n             int
	transient     [32]float64
	transientMeta [32]cffType2OperandMeta
	initialized   uint32
	widthSeen     bool
	stems         int
	stage         int
	randomState   uint32
	randomUsed    bool
	strictHints   bool
	callbacks     cffType2Callbacks
}

// type2Interpreter 保存一个字形跨子程序共享的轮廓构建状态并复用共享Type2内核
type type2Interpreter struct {
	context   type2Context
	glyph     type2Glyph
	point     Point
	remaining int
	engine    cffType2Engine
}

// ExtractFontFace 从单面SFNT或TTC/OTC字体集合中无损提取指定索引的独立单面TTF/OTF字节
// 集合提取时跳过失效的DSIG表，按OpenType规范重排表目录、四字节零填充对齐并重算全部表校验和及head校验和调整值
// 容忍打印流子集字体缺失cmap、OS/2、post、name等非轮廓必需表，且不受OS/2 NoSubsetting标志阻断
// 入参: data 原始单面SFNT或TTC/OTC集合字节, collectionIndex 零基字体面索引，单面字体必须为0
// 返回: []byte 独立单面SFNT深拷贝字节, error 封装、索引、表目录或不支持格式错误
func ExtractFontFace(data []byte, collectionIndex uint32) ([]byte, error) {
	face, err := parseFontFace(data, collectionIndex)
	if err != nil {
		return nil, err
	}
	if !face.collection {
		return bytes.Clone(data), nil
	}
	tags := slices.Sorted(maps.Keys(face.tables))
	tags = slices.DeleteFunc(tags, func(tag string) bool { return tag == "DSIG" })
	return assembleSFNT(nil, face, tags, nil, 0, 12)
}

// ParseFontURI 分离包内字体URI与TrueType Collection的零基字体索引，拒绝外部地址、查询与空片段
// 入参: fontURI XML解码后的相对URI或包内绝对路径
// 返回: string 保留转义的部件URI, uint32 集合索引，省略时为零, bool 是否显式指定索引, error 错误信息
func ParseFontURI(fontURI string) (partURI string, collectionIndex uint32, hasCollectionIndex bool, err error) {
	if len(fontURI) > 0 && !(len(fontURI) >= 2 && fontURI[0] == '/' && fontURI[1] == '/') {
		hash := -1
		fast := true
		firstSegment := true
		for i := range len(fontURI) {
			c := fontURI[i]
			if c == '#' {
				if hash >= 0 {
					fast = false
					break
				}
				hash = i
				firstSegment = false
				continue
			}
			if hash < 0 {
				if opcPathByteTable[c] == 0 {
					fast = false
					break
				}
				if c == '/' {
					firstSegment = false
				} else if c == ':' && firstSegment {
					fast = false
					break
				}
			} else if c < '0' || c > '9' {
				fast = false
				break
			}
		}
		if fast {
			part := fontURI
			if hash >= 0 {
				part = fontURI[:hash]
			}
			if len(part) > 0 && part[len(part)-1] != '/' {
				if hash < 0 {
					return part, 0, false, nil
				}
				frag := fontURI[hash+1:]
				if !linkPageNumber(frag) {
					return "", 0, false, fmt.Errorf("%w: font collection index must be a nonnegative decimal integer", ErrInvalid)
				}
				index, parseErr := strconv.ParseUint(frag, 10, 32)
				if parseErr != nil {
					return "", 0, false, fmt.Errorf("%w: font collection index out of range: %w", ErrInvalid, parseErr)
				}
				return part, uint32(index), true, nil
			}
		}
	}
	for _, r := range fontURI {
		if r <= ' ' || r == '\\' || r == 0x7f {
			return "", 0, false, fmt.Errorf("%w: invalid whitespace or character in font URI", ErrInvalid)
		}
	}
	u, err := url.Parse(fontURI)
	if err != nil {
		return "", 0, false, fmt.Errorf("%w: invalid font URI: %w", ErrInvalid, err)
	}
	if u.Scheme != "" || u.Host != "" || u.User != nil || u.Opaque != "" || u.RawQuery != "" || u.ForceQuery || u.Path == "" || strings.HasSuffix(u.Path, "/") {
		return "", 0, false, fmt.Errorf("%w: font URI must reference a package part", ErrInvalid)
	}
	partURI, _, hasCollectionIndex = strings.Cut(fontURI, "#")
	if !hasCollectionIndex {
		return partURI, 0, false, nil
	}
	if !linkPageNumber(u.Fragment) {
		return "", 0, false, fmt.Errorf("%w: font collection index must be a nonnegative decimal integer", ErrInvalid)
	}
	index, err := strconv.ParseUint(u.Fragment, 10, 32)
	if err != nil {
		return "", 0, false, fmt.Errorf("%w: font collection index out of range: %w", ErrInvalid, err)
	}
	return partURI, uint32(index), true, nil
}

// FontObfuscationKey 从字体部件GUID名称生成16字节混淆XOR密钥，不限制GUID版本
// 入参: fontURI 末段为8-4-4-4-12十六进制GUID的字体URI，可附扩展名及集合索引
// 返回: [16]byte 规范字节顺序的XOR密钥, error 错误信息
func FontObfuscationKey(fontURI string) ([16]byte, error) {
	var key [16]byte
	partURI, _, _, err := ParseFontURI(fontURI)
	if err != nil {
		return key, err
	}
	var name string
	if strings.IndexByte(partURI, '%') < 0 {
		name = partURI[strings.LastIndexByte(partURI, '/')+1:]
	} else {
		u, err := url.Parse(partURI)
		if err != nil {
			return key, fmt.Errorf("%w: invalid font part URI: %w", ErrInvalid, err)
		}
		name = path.Base(u.Path)
	}
	if len(name) > 36 {
		if name[36] != '.' || len(name) == 37 {
			return key, fmt.Errorf("%w: invalid GUID font extension", ErrInvalid)
		}
		name = name[:36]
	}
	if len(name) != 36 || name[8] != '-' || name[13] != '-' || name[18] != '-' || name[23] != '-' {
		return key, fmt.Errorf("%w: font part name must contain an 8-4-4-4-12 GUID", ErrInvalid)
	}
	var raw [16]byte
	var compact [32]byte
	copy(compact[0:8], name[0:8])
	copy(compact[8:12], name[9:13])
	copy(compact[12:16], name[14:18])
	copy(compact[16:20], name[19:23])
	copy(compact[20:32], name[24:36])
	if _, err := hex.Decode(raw[:], compact[:]); err != nil {
		return key, fmt.Errorf("%w: invalid font GUID: %w", ErrInvalid, err)
	}
	for i := range key {
		key[i] = raw[len(raw)-1-i]
	}
	return key, nil
}

// ObfuscateFont 混淆字体数据的前32字节并返回独立副本，不修改输入数据
// 入参: fontURI 含GUID名称的字体URI, data 至少包含32字节的字体数据
// 返回: []byte 独立的混淆数据副本, error 错误信息
func ObfuscateFont(fontURI string, data []byte) ([]byte, error) {
	return xorFontHeader(fontURI, data)
}

// DeobfuscateFont 解除字体数据前32字节的混淆并返回独立副本，不修改输入数据
// 入参: fontURI 含GUID名称的字体URI, data 至少包含32字节的混淆字体数据
// 返回: []byte 独立的解混淆数据副本, error 错误信息
func DeobfuscateFont(fontURI string, data []byte) ([]byte, error) {
	return xorFontHeader(fontURI, data)
}

// ResolveGlyphClusters 严格按ECMA-388 5.1解析Glyphs的ClusterMap、已去转义文本与Indices并输出结构化字形簇
// 视Glyphs.Text为已按ECMA-388 [M5.7]完成前导{}去转义的逻辑Unicode文本，正确处理UTF-16代理对，各字形Origin为相对Glyphs.Origin的局部偏移
// 入参: ctx 取消Context，nil采用Background, glyphs 待解算字形元素, font 关联字体资源
// 返回: []ResolvedGlyphCluster 按逻辑顺序排列的结构化字形簇, error 参数、字体、度量、结构、资源或取消错误
func ResolveGlyphClusters(ctx context.Context, glyphs *Glyphs, font *FontResource) ([]ResolvedGlyphCluster, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if glyphs == nil || font == nil || font.source == nil || font.source.metrics == nil || font.UnitsPerEm == 0 {
		return nil, fmt.Errorf("%w: glyphs or font resource is unavailable", ErrInvalid)
	}
	run, err := font.source.resolveGlyphRun(ctx, glyphs)
	if err != nil {
		return nil, err
	}
	direction := 1.0
	if run.rtl {
		direction = -1
	}
	buildItem := func(p positionedGlyph) ResolvedGlyphItem {
		return ResolvedGlyphItem{
			GlyphID:        p.gid,
			Origin:         Point{X: p.origin.X - glyphs.Origin.X, Y: p.origin.Y - glyphs.Origin.Y},
			DeltaX:         direction * p.advance,
			DeltaY:         0,
			Advance:        p.advance,
			VerticalOrigin: p.verticalOrigin,
			Transform:      p.matrix,
			IsRTL:          run.rtl,
			IsSideways:     run.sideways,
		}
	}
	var clusters []ResolvedGlyphCluster
	text := glyphs.Text
	runePos, utf8Pos, glyphPos := 0, 0, 0
	for _, cluster := range glyphs.Indices {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		runeStart, utf8Start := runePos, utf8Pos
		if glyphs.Text != "" {
			for remaining := cluster.CodeUnitCount; remaining > 0; {
				r, size := utf8.DecodeRuneInString(text[utf8Pos:])
				width := 1
				if r > 0xffff {
					width = 2
				}
				remaining -= width
				utf8Pos += size
				runePos++
			}
		}
		glyphStart := glyphPos
		glyphCount := len(cluster.Glyphs)
		glyphPos += glyphCount
		ids := make([]uint16, glyphCount)
		items := make([]ResolvedGlyphItem, glyphCount)
		deltaX := 0.0
		for i := range glyphCount {
			item := buildItem(run.glyphs[glyphStart+i])
			ids[i] = item.GlyphID
			items[i] = item
			deltaX += item.DeltaX
		}
		entry := ResolvedGlyphCluster{
			RuneStart:      runeStart,
			RuneCount:      runePos - runeStart,
			UTF8Start:      utf8Start,
			UTF8End:        utf8Pos,
			Text:           text[utf8Start:utf8Pos],
			GlyphStart:     glyphStart,
			GlyphCount:     glyphCount,
			GlyphIDs:       ids,
			Glyphs:         items,
			Origin:         items[0].Origin,
			VerticalOrigin: items[0].VerticalOrigin,
			DeltaX:         deltaX,
			IsRTL:          run.rtl,
			IsSideways:     run.sideways,
		}
		clusters = append(clusters, entry)
	}
	for utf8Pos < len(text) {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		_, size := utf8.DecodeRuneInString(text[utf8Pos:])
		item := buildItem(run.glyphs[glyphPos])
		clusters = append(clusters, ResolvedGlyphCluster{
			RuneStart:      runePos,
			RuneCount:      1,
			UTF8Start:      utf8Pos,
			UTF8End:        utf8Pos + size,
			Text:           text[utf8Pos : utf8Pos+size],
			GlyphStart:     glyphPos,
			GlyphCount:     1,
			GlyphIDs:       []uint16{item.GlyphID},
			Glyphs:         []ResolvedGlyphItem{item},
			Origin:         item.Origin,
			DeltaX:         item.DeltaX,
			VerticalOrigin: item.VerticalOrigin,
			IsRTL:          run.rtl,
			IsSideways:     run.sideways,
		})
		runePos++
		utf8Pos += size
		glyphPos++
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	font.source.flushCmapWarnings()
	return clusters, nil
}

// fontCopyRangeWithPrefix 按可选前32字节覆盖视图拷贝任意小区间字节，避免为头部解混淆复制整份字体
// 入参: dst 目标切片, data 原始字体字节, prefix 可选前32字节覆盖指针, offset 起始偏移
func fontCopyRangeWithPrefix(dst, data []byte, prefix *[32]byte, offset uint64) {
	if prefix == nil || offset >= 32 {
		copy(dst, data[offset:])
		return
	}
	head := min(len(dst), int(32-offset))
	copy(dst[:head], prefix[offset:offset+uint64(head)])
	if head < len(dst) {
		copy(dst[head:], data[32:])
	}
}

// parseFontFace 校验字体目录并返回只读字体面，不修改输入切片
// 入参: data 已解除混淆的完整字体数据, index 字体面索引
// 返回: *fontFace 字体面, error 封装或范围错误
func parseFontFace(data []byte, index uint32) (*fontFace, error) {
	return parseFontFaceWithPrefix(data, nil, index)
}

// parseFontFaceWithPrefix 按可选前32字节解混淆覆盖视图校验字体目录并返回只读字体面，避免大字体全量拷贝
// 入参: data 原始字体数据, prefix 可选前32字节覆盖指针，nil表示直接读data, index 字体面索引
// 返回: *fontFace 字体面, error 封装或范围错误
func parseFontFaceWithPrefix(data []byte, prefix *[32]byte, index uint32) (*fontFace, error) {
	offset, headerEnd, collection, err := fontFaceOffsetWithPrefix(data, prefix, index)
	if err != nil {
		return nil, err
	}
	var headerBuf [12]byte
	var header []byte
	if prefix != nil && uint64(offset) < 32 {
		fontCopyRangeWithPrefix(headerBuf[:], data, prefix, uint64(offset))
		header = headerBuf[:]
	} else {
		header = data[offset : uint64(offset)+12]
	}
	version := binary.BigEndian.Uint32(header)
	if version != 0x00010000 && version != 0x4f54544f && version != 0x74727565 {
		return nil, fmt.Errorf("%w: font outline format %#x", ErrUnsupported, version)
	}
	count := uint64(binary.BigEndian.Uint16(header[4:]))
	directoryEnd := uint64(offset) + 12 + count*16
	if count == 0 || directoryEnd > uint64(len(data)) {
		return nil, fmt.Errorf("%w: truncated or empty font table directory", ErrInvalid)
	}
	face := &fontFace{data: data, offset: offset, tables: make(map[string]fontTable, count), cff: version == 0x4f54544f, collection: collection}
	selector := bits.Len64(count) - 1
	search := uint64(16) << selector
	if search > 65535 || count*16-search > 65535 || uint64(binary.BigEndian.Uint16(header[6:])) != search || int(binary.BigEndian.Uint16(header[8:])) != selector || uint64(binary.BigEndian.Uint16(header[10:])) != count*16-search {
		face.issues = append(face.issues, fontIssue{message: "incorrect table directory search fields"})
	}
	if offset%4 != 0 {
		face.issues = append(face.issues, fontIssue{message: "font directory is not four-byte aligned"})
	}
	previous := ""
	needFullCopy := false
	var recordBuf [16]byte
	for i := uint64(0); i < count; i++ {
		position := uint64(offset) + 12 + i*16
		var record []byte
		if prefix != nil && position < 32 {
			fontCopyRangeWithPrefix(recordBuf[:], data, prefix, position)
			record = recordBuf[:]
		} else {
			record = data[position : position+16]
		}
		tag := string(record[:4])
		for _, c := range record[:4] {
			if c < 32 || c > 126 {
				return nil, fmt.Errorf("%w: invalid font table tag %q", ErrInvalid, tag)
			}
		}
		if _, exists := face.tables[tag]; exists {
			return nil, fmt.Errorf("%w: duplicate font table %q", ErrInvalid, tag)
		}
		table := fontTable{checksum: binary.BigEndian.Uint32(record[4:]), offset: binary.BigEndian.Uint32(record[8:]), length: binary.BigEndian.Uint32(record[12:])}
		start, end := uint64(table.offset), uint64(table.offset)+uint64(table.length)
		if end > uint64(len(data)) || table.length != 0 && (start < headerEnd || start < directoryEnd && end > uint64(offset)) {
			return nil, fmt.Errorf("%w: invalid range for font table %q", ErrInvalid, tag)
		}
		if prefix != nil && table.length != 0 && start < 32 {
			needFullCopy = true
		}
		if tag < previous {
			face.issues = append(face.issues, fontIssue{table: tag, message: "table directory is not sorted by tag"})
		}
		previous = tag
		if table.offset%4 != 0 {
			face.issues = append(face.issues, fontIssue{table: tag, message: "table is not four-byte aligned"})
		}
		face.tables[tag] = table
	}
	if needFullCopy {
		full := make([]byte, len(data))
		copy(full[:32], prefix[:])
		copy(full[32:], data[32:])
		face.data = full
	}
	return face, nil
}

// fontFaceOffset 校验字体封装头并定位指定字体面的目录
// 入参: data 完整字体部件数据, index 字体面索引
// 返回: uint32 字体面偏移, uint64 集合头结束位置, bool 是否为集合, error 封装错误
func fontFaceOffset(data []byte, index uint32) (uint32, uint64, bool, error) {
	return fontFaceOffsetWithPrefix(data, nil, index)
}

// fontFaceOffsetWithPrefix 按可选前32字节覆盖视图校验字体封装头并定位指定字体面目录
// 入参: data 完整字体部件数据, prefix 可选前32字节覆盖指针, index 字体面索引
// 返回: uint32 字体面偏移, uint64 集合头结束位置, bool 是否为集合, error 封装错误
func fontFaceOffsetWithPrefix(data []byte, prefix *[32]byte, index uint32) (uint32, uint64, bool, error) {
	if len(data) < 12 {
		return 0, 0, false, fmt.Errorf("%w: truncated font header", ErrInvalid)
	}
	head := data[:12]
	if prefix != nil {
		head = prefix[:12]
	}
	if string(head[:4]) != "ttcf" {
		if index != 0 {
			return 0, 0, false, fmt.Errorf("%w: face index %d in a standalone font", ErrInvalid, index)
		}
		return 0, 0, false, nil
	}
	version := binary.BigEndian.Uint32(head[4:])
	if version != 0x00010000 && version != 0x00020000 {
		return 0, 0, false, fmt.Errorf("%w: font collection version %#x", ErrUnsupported, version)
	}
	count := uint64(binary.BigEndian.Uint32(head[8:]))
	end := uint64(12) + count*4
	if version == 0x00020000 {
		end += 12
	}
	if count == 0 || uint64(index) >= count || end > uint64(len(data)) {
		return 0, 0, false, fmt.Errorf("%w: invalid font collection count or face index", ErrInvalid)
	}
	if version == 0x00020000 {
		var dsigBuf [12]byte
		var dsig []byte
		if prefix != nil && end-12 < 32 {
			fontCopyRangeWithPrefix(dsigBuf[:], data, prefix, end-12)
			dsig = dsigBuf[:]
		} else {
			dsig = data[end-12 : end]
		}
		tag := binary.BigEndian.Uint32(dsig)
		length := uint64(binary.BigEndian.Uint32(dsig[4:]))
		position := uint64(binary.BigEndian.Uint32(dsig[8:]))
		if tag == 0 && (length != 0 || position != 0) || tag != 0 && (tag != 0x44534947 || length == 0 || position < end || position+length > uint64(len(data))) {
			return 0, 0, false, fmt.Errorf("%w: invalid font collection signature range", ErrInvalid)
		}
	}
	position := uint64(12) + uint64(index)*4
	var offset uint32
	if prefix != nil && position < 32 {
		var offBuf [4]byte
		fontCopyRangeWithPrefix(offBuf[:], data, prefix, position)
		offset = binary.BigEndian.Uint32(offBuf[:])
	} else {
		offset = binary.BigEndian.Uint32(data[position:])
	}
	if uint64(offset) < end || uint64(offset)+12 > uint64(len(data)) {
		return 0, 0, false, fmt.Errorf("%w: invalid font face offset", ErrInvalid)
	}
	return offset, end, true, nil
}

// newFontChecksums 按预计扫描量按需构建分块校验和前缀索引
// 入参: data 只读字体数据, work 所有有效表及独立字体整文件校验的总字节数
// 返回: fontChecksums 本次校验专用的求和视图
func newFontChecksums(data []byte, work uint64) fontChecksums {
	s := fontChecksums{data: data}
	if work <= 2*uint64(len(data)) {
		return s
	}
	s.prefix = make([][4]uint32, len(data)/fontChecksumBlock+1)
	var sum [4]uint32
	for block := 1; block < len(s.prefix); block++ {
		for i := (block - 1) * fontChecksumBlock; i < block*fontChecksumBlock; i += 4 {
			sum[0] += uint32(data[i])
			sum[1] += uint32(data[i+1])
			sum[2] += uint32(data[i+2])
			sum[3] += uint32(data[i+3])
		}
		s.prefix[block] = sum
	}
	return s
}

// fontChecksum 按大端四字节求和，最后不足四字节时补零
// 入参: data 待计算数据
// 返回: uint32 模二的三十二次方校验和
func fontChecksum(data []byte) uint32 {
	var sum uint32
	for len(data) >= 4 {
		sum += binary.BigEndian.Uint32(data)
		data = data[4:]
	}
	for i, value := range data {
		sum += uint32(value) << (24 - uint(i)*8)
	}
	return sum
}

// fontEmbeddingRights 按OS/2版本校验并解析生效的字体嵌入许可与限制位
// 入参: metrics 已解析的OS/2表
// 返回: uint16 生效的嵌入许可和限制位, error 保留位或互斥规则错误
func fontEmbeddingRights(metrics *fontOS2Metrics) (uint16, error) {
	rights := metrics.fsType
	if metrics.version <= 1 {
		rights &= 0xf
	}
	if rights&0xfcf1 != 0 {
		return 0, fmt.Errorf("%w: reserved font embedding flags", ErrInvalid)
	}
	permission := rights & 0xe
	if metrics.version >= 3 && bits.OnesCount16(permission) > 1 {
		return 0, fmt.Errorf("%w: mutually exclusive font embedding levels", ErrInvalid)
	}
	if permission&8 != 0 {
		permission = 8
	} else if permission&4 != 0 {
		permission = 4
	}
	return rights&0x300 | permission, nil
}

// buildFontResource 汇总已解析字体面、度量、名称、样式与嵌入权限构造FontResource
// 入参: part 部件URI, collectionIndex 集合索引, hasCollectionIndex 是否显式指定索引, obfuscated 是否原为混淆字体, face 已解析字体面, source 已解析字体源, data 独立字体字节, names 名称集合, style 样式信息, fsType 原始fsType标志, permission 嵌入许可级别
// 返回: *FontResource 构造完成的字体资源
func buildFontResource(part string, collectionIndex uint32, hasCollectionIndex, obfuscated bool, face *fontFace, source *fontSource, data []byte, names fontResourceNameSet, style fontResourceStyleInfo, fsType uint16, permission FontEmbeddingPermission) *FontResource {
	return &FontResource{
		Part:                part,
		CollectionIndex:     collectionIndex,
		HasCollectionIndex:  hasCollectionIndex,
		Obfuscated:          obfuscated,
		IsCollection:        face.collection,
		IsCFF:               face.cff,
		FamilyName:          names.family,
		SubfamilyName:       names.subfamily,
		FullName:            names.full,
		PostScriptName:      names.postScript,
		Data:                data,
		UnitsPerEm:          source.metrics.unitsPerEm,
		Ascender:            source.metrics.hhea.ascender,
		Descender:           source.metrics.hhea.descender,
		TypoAscender:        style.typoAscender,
		TypoDescender:       style.typoDescender,
		GlyphCount:          int(source.metrics.numGlyphs),
		Weight:              style.weight,
		Italic:              style.italic,
		FixedWidth:          style.fixedWidth,
		Serif:               style.serif,
		FontBBox:            style.fontBBox,
		EmbeddingPermission: fsType,
		Permission:          permission,
		source:              source,
	}
}

// assembleSFNT 按已筛选并排序的表标识列表装配独立单面SFNT二进制，四字节零填充对齐并重算表校验和与head整文件校验和调整值
// 入参: ctx 可选取消Context, face 原字体面, tags 按ASCII升序排列的目标表标识, replacements 可选替换或新增表数据, maxBytes 可选输出字节上限，非正数时不额外限制, minHeadLen head表最小允许长度
// 返回: []byte 独立单面SFNT字节, error 表缺失、截断、预算或取消错误
func assembleSFNT(ctx context.Context, face *fontFace, tags []string, replacements map[string][]byte, maxBytes int64, minHeadLen int) ([]byte, error) {
	count := len(tags)
	if count == 0 {
		return nil, fmt.Errorf("%w: empty font table directory", ErrInvalid)
	}
	if count > 4095 {
		return nil, fmt.Errorf("%w: font table directory range", ErrLimit)
	}
	total := uint64(12 + count*16)
	hasHead := false
	for _, tag := range tags {
		var length uint64
		if replacement, present := replacements[tag]; present {
			length = uint64(len(replacement))
		} else {
			length = uint64(face.tables[tag].length)
		}
		if tag == "head" {
			if length < uint64(minHeadLen) {
				return nil, fmt.Errorf("%w: truncated head table", ErrInvalid)
			}
			hasHead = true
		}
		total += (length + 3) &^ uint64(3)
		if maxBytes > 0 && total > uint64(maxBytes) || total > uint64(int(^uint(0)>>1)) || total > uint64(^uint32(0)) {
			return nil, fmt.Errorf("%w: font output size budget", ErrLimit)
		}
	}
	if !hasHead {
		return nil, fmt.Errorf("%w: missing font table \"head\"", ErrInvalid)
	}
	output := make([]byte, int(total))
	copy(output[:4], face.data[face.offset:uint64(face.offset)+4])
	binary.BigEndian.PutUint16(output[4:], uint16(count))
	selector := bits.Len(uint(count)) - 1
	search := 16 << selector
	binary.BigEndian.PutUint16(output[6:], uint16(search))
	binary.BigEndian.PutUint16(output[8:], uint16(selector))
	binary.BigEndian.PutUint16(output[10:], uint16(count*16-search))
	position, headOffset := 12+count*16, -1
	var totalSum uint32
	for index, tag := range tags {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		raw, present := replacements[tag]
		if !present {
			var err error
			raw, err = face.table(tag)
			if err != nil {
				return nil, err
			}
		}
		copy(output[position:], raw)
		if tag == "head" {
			headOffset = position
			clear(output[position+8 : position+12])
		}
		tableSum := fontChecksum(output[position : position+len(raw)])
		totalSum += tableSum
		record := output[12+index*16 : 12+(index+1)*16]
		copy(record, tag)
		binary.BigEndian.PutUint32(record[4:], tableSum)
		binary.BigEndian.PutUint32(record[8:], uint32(position))
		binary.BigEndian.PutUint32(record[12:], uint32(len(raw)))
		position += (len(raw) + 3) &^ 3
	}
	totalSum += fontChecksum(output[:12+count*16])
	binary.BigEndian.PutUint32(output[headOffset+8:], 0xb1b0afba-totalSum)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return output, nil
}

// fontResourceEmbedding 提取OS/2原始fsType标志并归类嵌入许可级别及受限状态
// 入参: os2 已解析的OS/2度量，无OS/2表时为nil
// 返回: uint16 原始fsType标志, FontEmbeddingPermission 许可级别, bool 是否禁止编辑、子集化或矢量轮廓嵌入
func fontResourceEmbedding(os2 *fontOS2Metrics) (uint16, FontEmbeddingPermission, bool) {
	if os2 == nil {
		return 0, FontEmbeddingInstallable, false
	}
	rights, err := fontEmbeddingRights(os2)
	if err != nil || rights&0x202 != 0 {
		return os2.fsType, FontEmbeddingRestricted, true
	}
	switch rights & 0xe {
	case 4:
		return os2.fsType, FontEmbeddingPreviewPrint, true
	case 8:
		return os2.fsType, FontEmbeddingEditable, rights&0x100 != 0
	default:
		return os2.fsType, FontEmbeddingInstallable, rights&0x100 != 0
	}
}

// fontIsBitmapOnly 判断字体面是否为含位图表且不含可缩放轮廓表的纯位图字体
// 入参: face 已解析的字体面
// 返回: bool 是否为纯位图字体
func fontIsBitmapOnly(face *fontFace) bool {
	if face == nil || face.cff {
		return false
	}
	_, hasGlyf := face.tables["glyf"]
	_, hasLoca := face.tables["loca"]
	_, hasCFF := face.tables["CFF "]
	_, hasCFF2 := face.tables["CFF2"]
	if hasGlyf || hasLoca || hasCFF || hasCFF2 {
		return false
	}
	_, hasEBLC := face.tables["EBLC"]
	_, hasEBDT := face.tables["EBDT"]
	_, hasCBLC := face.tables["CBLC"]
	_, hasCBDT := face.tables["CBDT"]
	_, hasSbix := face.tables["sbix"]
	return hasEBLC || hasEBDT || hasCBLC || hasCBDT || hasSbix
}

// fontFaceForResource 获取字体资源关联的只读字体面，无内部源时尝试解析Data字段
// 入参: f 字体资源
// 返回: *fontFace 字体面，不可用时返回nil
func fontFaceForResource(f *FontResource) *fontFace {
	if f == nil {
		return nil
	}
	if f.source != nil && f.source.face != nil {
		return f.source.face
	}
	if len(f.Data) == 0 {
		return nil
	}
	face, err := parseFontFace(f.Data, f.CollectionIndex)
	if err != nil {
		return nil
	}
	return face
}

// fontResourceStyle 从head、OS/2与post表提取字体字重、斜体、等宽、衬线、设计包围盒及排版升降部元数据
// 入参: face 已解析的字体面, metrics 已解析的字体度量
// 返回: fontResourceStyleInfo 字体样式与包围盒信息
func fontResourceStyle(face *fontFace, metrics *fontMetrics) fontResourceStyleInfo {
	var style fontResourceStyleInfo
	if face == nil {
		return style
	}
	if head, err := face.table("head"); err == nil && len(head) >= 54 {
		xMin := int16(binary.BigEndian.Uint16(head[36:]))
		yMin := int16(binary.BigEndian.Uint16(head[38:]))
		xMax := int16(binary.BigEndian.Uint16(head[40:]))
		yMax := int16(binary.BigEndian.Uint16(head[42:]))
		style.fontBBox = Rect{
			X:      float64(xMin),
			Y:      float64(yMin),
			Width:  float64(int32(xMax) - int32(xMin)),
			Height: float64(int32(yMax) - int32(yMin)),
		}
		if binary.BigEndian.Uint16(head[44:])&0x0002 != 0 {
			style.italic = true
		}
	}
	if os2, err := face.table("OS/2"); err == nil && len(os2) >= 78 {
		style.weight = binary.BigEndian.Uint16(os2[4:])
		if binary.BigEndian.Uint16(os2[62:])&0x0001 != 0 {
			style.italic = true
		}
		if classID := os2[30]; (classID >= 1 && classID <= 5) || classID == 7 {
			style.serif = true
		}
	}
	if metrics != nil && metrics.os2 != nil {
		style.typoAscender = metrics.os2.typoAscender
		style.typoDescender = metrics.os2.typoDescender
	}
	if post, err := face.table("post"); err == nil && len(post) >= 16 {
		style.fixedWidth = binary.BigEndian.Uint32(post[12:]) != 0
	}
	return style
}

// parseFontResourceNames 从SFNT名称表提取家族名、子族名、全名与PostScript名称，表缺失或损坏时返回零值
// 入参: face 已解析的字体面
// 返回: fontResourceNameSet 字体名称集合
func parseFontResourceNames(face *fontFace) fontResourceNameSet {
	if face == nil {
		return fontResourceNameSet{}
	}
	data, err := face.table("name")
	if err != nil || len(data) < 6 {
		return fontResourceNameSet{}
	}
	format := binary.BigEndian.Uint16(data)
	if format != 0 && format != 1 {
		return fontResourceNameSet{}
	}
	count := int(binary.BigEndian.Uint16(data[2:]))
	storage := int(binary.BigEndian.Uint16(data[4:]))
	end := 6 + 12*count
	headerEnd := end
	if format == 1 {
		if end+2 > len(data) {
			return fontResourceNameSet{}
		}
		headerEnd = end + 2 + 4*int(binary.BigEndian.Uint16(data[end:]))
	}
	if headerEnd > len(data) || storage < headerEnd || storage > len(data) {
		return fontResourceNameSet{}
	}
	var family, typoFamily, subfamily, typoSubfamily, fullName, postScript string
	familyRank, typoRank, subRank, typoSubRank, fullRank, psRank := 0, 0, 0, 0, 0, 0
	for offset := 6; offset < end; offset += 12 {
		platform := binary.BigEndian.Uint16(data[offset:])
		encoding := binary.BigEndian.Uint16(data[offset+2:])
		language := binary.BigEndian.Uint16(data[offset+4:])
		nameID := binary.BigEndian.Uint16(data[offset+6:])
		if nameID != 1 && nameID != 2 && nameID != 4 && nameID != 6 && nameID != 16 && nameID != 17 {
			continue
		}
		length := int(binary.BigEndian.Uint16(data[offset+8:]))
		start := int(binary.BigEndian.Uint16(data[offset+10:]))
		if start > len(data)-storage || length > len(data)-storage-start {
			continue
		}
		text, rank := decodeFontNameRecord(platform, encoding, language, data[storage+start:storage+start+length])
		if rank == 0 || text == "" {
			continue
		}
		switch nameID {
		case 1:
			if rank > familyRank {
				family, familyRank = text, rank
			}
		case 2:
			if rank > subRank {
				subfamily, subRank = text, rank
			}
		case 4:
			if rank > fullRank {
				fullName, fullRank = text, rank
			}
		case 6:
			if rank > psRank {
				postScript, psRank = text, rank
			}
		case 16:
			if rank > typoRank {
				typoFamily, typoRank = text, rank
			}
		case 17:
			if rank > typoSubRank {
				typoSubfamily, typoSubRank = text, rank
			}
		}
	}
	resolvedFamily := typoFamily
	resolvedSubfamily := typoSubfamily
	if resolvedFamily != "" {
		if resolvedSubfamily == "" {
			resolvedSubfamily = subfamily
		}
	} else {
		resolvedFamily = family
		resolvedSubfamily = subfamily
	}
	return fontResourceNameSet{
		family:     resolvedFamily,
		subfamily:  resolvedSubfamily,
		full:       fullName,
		postScript: postScript,
	}
}

// decodeFontNameRecord 按平台与编码解码单条OpenType名称记录并返回匹配优先级
// 入参: platform 平台标识, encoding 编码标识, language 语言标识, raw 原始字节切片
// 返回: string 解码后的非空名称, int 优先级分值，不支持的编码返回0
func decodeFontNameRecord(platform, encoding, language uint16, raw []byte) (string, int) {
	if len(raw) == 0 {
		return "", 0
	}
	switch platform {
	case 3:
		if encoding != 0 && encoding != 1 && encoding != 10 || len(raw)%2 != 0 {
			return "", 0
		}
		rank := 3
		if language == 0x0409 {
			rank = 4
		}
		return decodeFontNameUTF16BE(raw), rank
	case 0:
		if len(raw)%2 != 0 {
			return "", 0
		}
		return decodeFontNameUTF16BE(raw), 2
	case 1:
		if encoding != 0 {
			return "", 0
		}
		var b strings.Builder
		b.Grow(len(raw))
		for _, c := range raw {
			if c == 0 {
				continue
			}
			if c < 0x80 {
				b.WriteByte(c)
			} else {
				b.WriteRune(fontCmapMacRoman[c-0x80])
			}
		}
		rank := 1
		if language == 0 {
			rank = 2
		}
		return strings.TrimSpace(b.String()), rank
	default:
		return "", 0
	}
}

// decodeFontNameUTF16BE 将大端UTF-16名称字节解码为清理空字符后的UTF-8字符串
// 入参: raw 偶数长度的UTF-16BE字节切片
// 返回: string 解码并去首尾空白后的字符串
func decodeFontNameUTF16BE(raw []byte) string {
	units := make([]uint16, len(raw)/2)
	for i := range units {
		units[i] = binary.BigEndian.Uint16(raw[2*i:])
	}
	var b strings.Builder
	for _, r := range utf16.Decode(units) {
		if r == 0 {
			continue
		}
		b.WriteRune(r)
	}
	return strings.TrimSpace(b.String())
}

// xorFontHeader 实现两次相同密钥的字体头部XOR运算并返回独立副本
// 入参: fontURI 字体URI, data 原始数据
// 返回: []byte 转换后的独立副本, error 错误信息
func xorFontHeader(fontURI string, data []byte) ([]byte, error) {
	if len(data) < 32 {
		return nil, fmt.Errorf("%w: font data must contain at least 32 bytes", ErrInvalid)
	}
	key, err := FontObfuscationKey(fontURI)
	if err != nil {
		return nil, err
	}
	result := make([]byte, len(data))
	copy(result, data)
	for i := range 32 {
		result[i] ^= key[i&15]
	}
	return result, nil
}

// xorFontHeaderInPlace 原地对调用方独占字体缓冲的前32字节执行XOR混淆或解混淆
// 入参: fontURI 含GUID名称的字体URI, data 至少包含32字节的独占字体数据
// 返回: error 长度或GUID解析错误
func xorFontHeaderInPlace(fontURI string, data []byte) error {
	if len(data) < 32 {
		return fmt.Errorf("%w: font data must contain at least 32 bytes", ErrInvalid)
	}
	key, err := FontObfuscationKey(fontURI)
	if err != nil {
		return err
	}
	for i := range 32 {
		data[i] ^= key[i&15]
	}
	return nil
}

// xorFontHeaderPrefix 仅在栈上计算字体前32字节的XOR结果，彻底避免大字体整文件拷贝
// 入参: fontURI 含GUID名称的字体URI, data 至少包含32字节的字体数据
// 返回: [32]byte XOR后的前32字节, error 长度或GUID解析错误
func xorFontHeaderPrefix(fontURI string, data []byte) ([32]byte, error) {
	var prefix [32]byte
	if len(data) < 32 {
		return prefix, fmt.Errorf("%w: font data must contain at least 32 bytes", ErrInvalid)
	}
	key, err := FontObfuscationKey(fontURI)
	if err != nil {
		return prefix, err
	}
	copy(prefix[:], data[:32])
	for i := range 32 {
		prefix[i] ^= key[i&15]
	}
	return prefix, nil
}

// validateCreatedFontMetadata 校验生产者字体的必需表、基础度量及名称表结构，不解码轮廓或字符映射
// 入参: face 已定位的只读字体面
// 返回: error 缺表、结构错误或尚未支持的元数据格式
func validateCreatedFontMetadata(face *fontFace) error {
	_, err := validateFontSubsetMetrics(face, nil, false)
	return err
}

// validateFontSubsetMetrics 校验字体子集化或生产者所需的度量与元数据表，allowMissingCmap为真时允许缺失非轮廓元数据表
// 入参: face 已定位的只读字体面, os2 可选已解析OS/2度量，nil时内部解析, allowMissingCmap 是否允许缺失cmap及附属非轮廓元数据表
// 返回: *fontMetrics 已校验基础字体度量, error 缺表、结构错误或尚未支持的元数据格式
func validateFontSubsetMetrics(face *fontFace, os2 *fontOS2Metrics, allowMissingCmap bool) (*fontMetrics, error) {
	if face == nil {
		return nil, fmt.Errorf("%w: missing font face", ErrInvalid)
	}
	for _, table := range []struct {
		tag     string
		minimum int
	}{{"head", 54}, {"hhea", 36}, {"hmtx", 4}, {"maxp", 6}} {
		if _, err := fontMetricsTable(face, table.tag, table.minimum); err != nil {
			return nil, err
		}
	}
	if _, hasCmap := face.tables["cmap"]; hasCmap || !allowMissingCmap {
		cmap, err := fontMetricsTable(face, "cmap", 4)
		if err != nil {
			return nil, err
		}
		if binary.BigEndian.Uint16(cmap) != 0 {
			return nil, fmt.Errorf("%w: cmap metadata version", ErrUnsupported)
		}
		count := int(binary.BigEndian.Uint16(cmap[2:]))
		end := 4 + 8*count
		if count == 0 || end > len(cmap) {
			return nil, fmt.Errorf("%w: cmap encoding records", ErrInvalid)
		}
		for offset := 4; offset < end; offset += 8 {
			start := uint64(binary.BigEndian.Uint32(cmap[offset+4:]))
			if start < uint64(end) || start+2 > uint64(len(cmap)) {
				return nil, fmt.Errorf("%w: cmap encoding offset", ErrInvalid)
			}
		}
	}
	if _, hasOS2 := face.tables["OS/2"]; hasOS2 || !allowMissingCmap {
		if _, err := fontMetricsTable(face, "OS/2", 2); err != nil {
			return nil, err
		}
	}
	metrics, err := parseFontMetricsWithOS2(face, os2)
	if err != nil {
		return nil, err
	}
	if _, hasName := face.tables["name"]; hasName || !allowMissingCmap {
		name, err := fontMetricsTable(face, "name", 6)
		if err != nil {
			return nil, err
		}
		if err := validateCreatedFontNames(name); err != nil {
			return nil, err
		}
	}
	if _, hasPost := face.tables["post"]; hasPost || !allowMissingCmap {
		post, err := fontMetricsTable(face, "post", 32)
		if err != nil {
			return nil, err
		}
		if err := validateCreatedFontPost(post, metrics.numGlyphs, face.cff); err != nil {
			return nil, err
		}
	}
	return metrics, nil
}

// validateCreatedFontNames 校验格式0或1名称记录的排序、语言标签表及字符串范围，允许记录共用字符串
// 入参: data 完整name表
// 返回: error 截断、排序、范围或格式错误
func validateCreatedFontNames(data []byte) error {
	if len(data) < 6 {
		return fmt.Errorf("%w: truncated name header", ErrInvalid)
	}
	format := binary.BigEndian.Uint16(data)
	if format != 0 && format != 1 {
		return fmt.Errorf("%w: name table format", ErrUnsupported)
	}
	end := 6 + 12*int(binary.BigEndian.Uint16(data[2:]))
	storage := int(binary.BigEndian.Uint16(data[4:]))
	headerEnd, langTags := end, 0
	if format == 1 {
		if end+2 > len(data) {
			return fmt.Errorf("%w: truncated name language tag count", ErrInvalid)
		}
		langTags = int(binary.BigEndian.Uint16(data[end:]))
		headerEnd = end + 2 + 4*langTags
	}
	if headerEnd > len(data) || storage < headerEnd || storage > len(data) {
		return fmt.Errorf("%w: name records or string storage", ErrInvalid)
	}
	for offset := 6; offset < end; offset += 12 {
		if offset > 6 && bytes.Compare(data[offset-12:offset-4], data[offset:offset+8]) > 0 {
			return fmt.Errorf("%w: name record ordering", ErrInvalid)
		}
		if format == 1 {
			if language := binary.BigEndian.Uint16(data[offset+4:]); language >= 0x8000 && int(language-0x8000) >= langTags {
				return fmt.Errorf("%w: name language tag index", ErrInvalid)
			}
		}
		length := int(binary.BigEndian.Uint16(data[offset+8:]))
		start := int(binary.BigEndian.Uint16(data[offset+10:]))
		if start > len(data)-storage || length > len(data)-storage-start {
			return fmt.Errorf("%w: name string range", ErrInvalid)
		}
	}
	if format == 1 {
		for offset := end + 2; offset < headerEnd; offset += 4 {
			length := int(binary.BigEndian.Uint16(data[offset:]))
			start := int(binary.BigEndian.Uint16(data[offset+2:]))
			if start > len(data)-storage || length > len(data)-storage-start {
				return fmt.Errorf("%w: name language tag string range", ErrInvalid)
			}
		}
	}
	return nil
}

// validateCreatedFontPost 校验post表的格式版本、字形数、名称索引及自定义名称范围
// 入参: data 完整post表, glyphs maxp声明的字形数, cff 是否使用CFF轮廓
// 返回: error 截断、索引、字形数量或格式错误
func validateCreatedFontPost(data []byte, glyphs uint16, cff bool) error {
	if len(data) < 32 {
		return fmt.Errorf("%w: truncated post header", ErrInvalid)
	}
	version := binary.BigEndian.Uint32(data)
	switch version {
	case 0x00010000, 0x00020000, 0x00025000, 0x00030000:
	default:
		return fmt.Errorf("%w: post table format %#x", ErrUnsupported, version)
	}
	if cff && version != 0x00030000 {
		return fmt.Errorf("%w: CFF requires post format 3", ErrInvalid)
	}
	if version == 0x00010000 || version == 0x00030000 {
		if len(data) != 32 || version == 0x00010000 && glyphs != 258 {
			return fmt.Errorf("%w: post header-only format or glyph count", ErrInvalid)
		}
		return nil
	}
	if len(data) < 34 || binary.BigEndian.Uint16(data[32:]) != glyphs {
		return fmt.Errorf("%w: post glyph count", ErrInvalid)
	}
	if version == 0x00025000 {
		if len(data) != 34+int(glyphs) {
			return fmt.Errorf("%w: post format 2.5 offsets", ErrInvalid)
		}
		for i, offset := range data[34:] {
			index := i + int(int8(offset))
			if index < 0 || index >= 258 {
				return fmt.Errorf("%w: post format 2.5 standard name index", ErrInvalid)
			}
		}
		return nil
	}
	end := 34 + 2*int(glyphs)
	if end > len(data) {
		return fmt.Errorf("%w: truncated post name indices", ErrInvalid)
	}
	required := 0
	for offset := 34; offset < end; offset += 2 {
		index := int(binary.BigEndian.Uint16(data[offset:]))
		if index >= 32768 {
			return fmt.Errorf("%w: reserved post name index", ErrInvalid)
		}
		required = max(required, index-257)
	}
	names := 0
	for offset := end; offset < len(data); names++ {
		length := int(data[offset])
		offset++
		if length > len(data)-offset {
			return fmt.Errorf("%w: truncated post custom name", ErrInvalid)
		}
		offset += length
	}
	if names < required {
		return fmt.Errorf("%w: post custom name index exceeds string array", ErrInvalid)
	}
	return nil
}

// parseFontMetrics 解析字体共用度量及兼容版本扩展，输入字体数据在使用期间不得修改
// 入参: face 已完成目录范围校验的字体面
// 返回: *fontMetrics 字体度量, error 表结构或版本错误
func parseFontMetrics(face *fontFace) (*fontMetrics, error) {
	return parseFontMetricsWithOS2(face, nil)
}

// parseFontMetricsWithOS2 解析字体共用度量，支持复用调用方已解析的OS/2度量避免重复解码
// 入参: face 已完成目录范围校验的字体面, os2 可选已解析OS/2度量，nil时按需解析
// 返回: *fontMetrics 字体度量, error 表结构或版本错误
func parseFontMetricsWithOS2(face *fontFace, os2 *fontOS2Metrics) (*fontMetrics, error) {
	head, err := fontMetricsTable(face, "head", 54)
	if err != nil {
		return nil, err
	}
	if binary.BigEndian.Uint32(head)>>16 != 1 {
		return nil, fmt.Errorf("%w: head version", ErrUnsupported)
	}
	if binary.BigEndian.Uint32(head[12:]) != 0x5f0f3cf5 {
		return nil, fmt.Errorf("%w: head magic number", ErrInvalid)
	}
	m := &fontMetrics{
		unitsPerEm: binary.BigEndian.Uint16(head[18:]),
	}
	if m.unitsPerEm < 16 || m.unitsPerEm > 16384 {
		return nil, fmt.Errorf("%w: head unitsPerEm %d", ErrInvalid, m.unitsPerEm)
	}
	maxp, err := fontMetricsTable(face, "maxp", 6)
	if err != nil {
		return nil, err
	}
	version := binary.BigEndian.Uint32(maxp)
	major := version >> 16
	if major > 1 || major == 0 && version < 0x00005000 {
		return nil, fmt.Errorf("%w: maxp version %#x", ErrUnsupported, version)
	}
	if face.cff && major != 0 || !face.cff && major == 0 && !fontIsBitmapOnly(face) || major == 1 && len(maxp) < 32 {
		return nil, fmt.Errorf("%w: maxp format or length", ErrInvalid)
	}
	m.numGlyphs = binary.BigEndian.Uint16(maxp[4:])
	if m.numGlyphs == 0 {
		return nil, fmt.Errorf("%w: maxp has no glyphs", ErrInvalid)
	}
	m.hhea, m.hmtx, err = parseFontMetricAxis(face, "hhea", "hmtx", m.numGlyphs)
	if err != nil {
		return nil, err
	}
	_, hasVhea := face.tables["vhea"]
	_, hasVmtx := face.tables["vmtx"]
	if hasVhea != hasVmtx {
		return nil, fmt.Errorf("%w: vhea and vmtx must occur together", ErrInvalid)
	}
	if hasVhea {
		var header fontMetricHeader
		header, m.vmtx, err = parseFontMetricAxis(face, "vhea", "vmtx", m.numGlyphs)
		if err != nil {
			return nil, err
		}
		m.vhea = &header
	}
	if os2 != nil {
		m.os2 = os2
	} else if _, exists := face.tables["OS/2"]; exists {
		m.os2, err = parseFontOS2Metrics(face)
		if err != nil {
			return nil, err
		}
	}
	if _, exists := face.tables["VORG"]; face.cff && exists {
		m.vorg, err = parseFontVerticalOrigins(face, m.numGlyphs)
		if err != nil {
			return nil, err
		}
	}
	return m, nil
}

// fontMetricsTable 读取满足最小长度要求的度量表
// 入参: face 字体面, tag 表标识, minimum 最小字节数
// 返回: []byte 只读表数据, error 缺表或截断错误
func fontMetricsTable(face *fontFace, tag string, minimum int) ([]byte, error) {
	data, err := face.table(tag)
	if err != nil {
		return nil, err
	}
	if len(data) < minimum {
		return nil, fmt.Errorf("%w: truncated %s table", ErrInvalid, tag)
	}
	return data, nil
}

// parseFontMetricAxis 解析横竖度量头及压缩度量数组
// 入参: face 字体面, headerTag 度量头标识, metricsTag 度量数组标识, glyphs 字形总数
// 返回: fontMetricHeader 度量头, []byte 只读度量数组, error 表结构错误
func parseFontMetricAxis(face *fontFace, headerTag, metricsTag string, glyphs uint16) (fontMetricHeader, []byte, error) {
	var h fontMetricHeader
	data, err := fontMetricsTable(face, headerTag, 36)
	if err != nil {
		return h, nil, err
	}
	version := binary.BigEndian.Uint32(data)
	if version>>16 != 1 {
		return h, nil, fmt.Errorf("%w: %s version %#x", ErrUnsupported, headerTag, version)
	}
	if binary.BigEndian.Uint16(data[32:]) != 0 {
		return h, nil, fmt.Errorf("%w: %s metricDataFormat", ErrUnsupported, headerTag)
	}
	h.ascender = int16(binary.BigEndian.Uint16(data[4:]))
	h.descender = int16(binary.BigEndian.Uint16(data[6:]))
	h.longMetrics = binary.BigEndian.Uint16(data[34:])
	if h.longMetrics == 0 || h.longMetrics > glyphs {
		return h, nil, fmt.Errorf("%w: %s long metric count %d", ErrInvalid, headerTag, h.longMetrics)
	}
	minimum := 4*int(h.longMetrics) + 2*(int(glyphs)-int(h.longMetrics))
	metrics, err := fontMetricsTable(face, metricsTag, minimum)
	return h, metrics, err
}

// parseFontOS2Metrics 解析OS/2公共字段及兼容扩展，保留原始版本与全部fsType位且不裁决渲染权限
// 入参: face 字体面
// 返回: *fontOS2Metrics 权限与排版度量, error 版本或截断错误
func parseFontOS2Metrics(face *fontFace) (*fontOS2Metrics, error) {
	data, err := fontMetricsTable(face, "OS/2", 2)
	if err != nil {
		return nil, err
	}
	version := binary.BigEndian.Uint16(data)
	minimum := 96
	if version == 0 {
		minimum = 78
	} else if version == 1 {
		minimum = 86
	}
	if len(data) < minimum {
		return nil, fmt.Errorf("%w: truncated OS/2 version %d", ErrInvalid, version)
	}
	return &fontOS2Metrics{
		version:       version,
		fsType:        binary.BigEndian.Uint16(data[8:]),
		typoAscender:  int16(binary.BigEndian.Uint16(data[68:])),
		typoDescender: int16(binary.BigEndian.Uint16(data[70:])),
	}, nil
}

// parseFontVerticalOrigins 校验CFF垂直起点表的版本、范围及严格递增的字形索引
// 入参: face 字体面, glyphs 字形总数
// 返回: []byte 只读VORG数据, error 版本或表结构错误
func parseFontVerticalOrigins(face *fontFace, glyphs uint16) ([]byte, error) {
	data, err := fontMetricsTable(face, "VORG", 8)
	if err != nil {
		return nil, err
	}
	if binary.BigEndian.Uint16(data) != 1 {
		return nil, fmt.Errorf("%w: VORG version", ErrUnsupported)
	}
	count := int(binary.BigEndian.Uint16(data[6:]))
	if len(data) < 8+4*count {
		return nil, fmt.Errorf("%w: truncated VORG records", ErrInvalid)
	}
	var previous uint16
	for i := 0; i < count; i++ {
		gid := binary.BigEndian.Uint16(data[8+4*i:])
		if gid >= glyphs || i > 0 && gid <= previous {
			return nil, fmt.Errorf("%w: VORG glyph index %d", ErrInvalid, gid)
		}
		previous = gid
	}
	return data, nil
}

// fontMetricAt 从长记录及尾部边距数组读取已校验的单个度量
// 入参: data 度量数组, count 长记录数, gid 字形索引
// 返回: uint16 步进距离, int16 边距
func fontMetricAt(data []byte, count, gid uint16) (uint16, int16) {
	i, n := int(gid), int(count)
	if i < n {
		return binary.BigEndian.Uint16(data[4*i:]), int16(binary.BigEndian.Uint16(data[4*i+2:]))
	}
	return binary.BigEndian.Uint16(data[4*(n-1):]), int16(binary.BigEndian.Uint16(data[4*n+2*(i-n):]))
}

// resolveGlyphRunWithStep 在每个字形定位前检查调用方预算或取消信号，不改变既有字形顺序与度量
// 入参: glyphs 字形元素, metrics 字体度量, lookup Unicode查询, yMax 字形顶部查询, maxGlyphs 字形上限, step 单步检查，nil不附加检查
// 返回: *glyphRun 完整定位结果, error 结构、回调、资源或取消错误
func resolveGlyphRunWithStep(glyphs *Glyphs, metrics *fontMetrics, lookup func(rune) (uint16, error), yMax func(uint16) (float64, error), maxGlyphs int, step func() error) (*glyphRun, error) {
	count, err := glyphRunCount(glyphs, maxGlyphs)
	if err != nil {
		return nil, err
	}
	run := &glyphRun{}
	if err := resolveGlyphRunInto(run, glyphs, metrics, lookup, yMax, count, step); err != nil {
		return nil, err
	}
	return run, nil
}

// resolveGlyphRunInto 复用调用方提供的glyphRun及其切片缓冲执行字形定位，count须已通过glyphRunCount校验
// 入参: run 复用目标结果, glyphs 已校验字形元素, metrics 字体度量, lookup Unicode查询, yMax 字形顶部查询, count 已确认字形数, step 单步检查，nil不附加检查
// 返回: error 结构、回调、资源或取消错误
func resolveGlyphRunInto(run *glyphRun, glyphs *Glyphs, metrics *fontMetrics, lookup func(rune) (uint16, error), yMax func(uint16) (float64, error), count int, step func() error) error {
	if metrics == nil || metrics.unitsPerEm < 16 || metrics.unitsPerEm > 16384 || metrics.numGlyphs == 0 {
		return fmt.Errorf("%w: invalid glyph run font metrics", ErrInvalid)
	}
	buf := run.glyphs[:0]
	*run = glyphRun{rtl: glyphs.BidiLevel&1 != 0, sideways: glyphs.IsSideways}
	switch glyphs.StyleSimulations {
	case "", "None":
	case "BoldSimulation":
		run.bold = true
	case "ItalicSimulation":
		run.italic = true
	case "BoldItalicSimulation":
		run.bold, run.italic = true, true
	default:
		return fmt.Errorf("%w: unknown glyph style simulation", ErrInvalid)
	}
	if run.bold {
		run.boldRadius = float64(metrics.unitsPerEm) / 100
	}
	if cap(buf) < count {
		buf = make([]positionedGlyph, 0, count)
	}
	run.glyphs = buf
	scale, metricScale := glyphs.FontRenderingEmSize/float64(metrics.unitsPerEm), glyphs.FontRenderingEmSize/100
	direction := 1.0
	if run.rtl {
		direction = -1
	}
	total, compensation := 0.0, 0.0
	text := glyphs.Text
	hasText := text != ""
	units, clusterIndex := 0, 0
	for _, cluster := range glyphs.Indices {
		start, end := -1, -1
		var first rune
		if hasText {
			start = units
			first, _ = utf8.DecodeRuneInString(text)
			for remaining := cluster.CodeUnitCount; remaining > 0; {
				r, size := utf8.DecodeRuneInString(text)
				width := 1
				if r > 0xffff {
					width = 2
				}
				remaining -= width
				units += width
				text = text[size:]
			}
			end = units
		}
		for _, entry := range cluster.Glyphs {
			if step != nil {
				if err := step(); err != nil {
					return err
				}
			}
			gid, err := glyphRunIndex(entry, first, metrics.numGlyphs, lookup)
			if err != nil {
				return err
			}
			position := positionedGlyph{gid: gid, cluster: clusterIndex, clusterStart: start, clusterEnd: end, explicitIndex: entry.HasIndex, explicitAdvance: entry.HasAdvanceWidth}
			position.nominal = Point{X: glyphs.Origin.X + direction*total, Y: glyphs.Origin.Y}
			position.origin = position.nominal
			if entry.HasUOffset {
				position.origin.X += direction * entry.UOffset * metricScale
			}
			if entry.HasVOffset {
				position.origin.Y -= entry.VOffset * metricScale
			}
			if err := run.placeGlyph(&position, entry, metrics, scale, metricScale, yMax); err != nil {
				return err
			}
			adjusted := position.advance - compensation
			next := total + adjusted
			compensation = (next - total) - adjusted
			total = next
			endX := glyphs.Origin.X + direction*total
			if !finite6(total, compensation, endX, position.nominal.X, position.origin.X, position.origin.Y) {
				return fmt.Errorf("%w: glyph run position overflow", ErrInvalid)
			}
			run.glyphs = append(run.glyphs, position)
		}
		clusterIndex++
	}
	for _, r := range text {
		if step != nil {
			if err := step(); err != nil {
				return err
			}
		}
		gid, err := glyphRunIndex(GlyphIndex{}, r, metrics.numGlyphs, lookup)
		if err != nil {
			return err
		}
		position := positionedGlyph{gid: gid, cluster: clusterIndex, clusterStart: units, clusterEnd: units + 1}
		position.nominal = Point{X: glyphs.Origin.X + direction*total, Y: glyphs.Origin.Y}
		position.origin = position.nominal
		if err := run.placeGlyph(&position, GlyphIndex{}, metrics, scale, metricScale, yMax); err != nil {
			return err
		}
		adjusted := position.advance - compensation
		next := total + adjusted
		compensation = (next - total) - adjusted
		total = next
		endX := glyphs.Origin.X + direction*total
		if !finite6(total, compensation, endX, position.nominal.X, position.origin.X, position.origin.Y) {
			return fmt.Errorf("%w: glyph run position overflow", ErrInvalid)
		}
		run.glyphs = append(run.glyphs, position)
		units++
		clusterIndex++
	}
	return nil
}

// walkGlyphRun 遍历已校验的字形簇和剩余文本，统一渲染与字体使用汇总的UTF-16范围
// 入参: glyphs 已通过glyphRunCount的字形序列, visit 字形条目及字符、文本范围和簇序号的访问函数
// 返回: error 访问错误
func walkGlyphRun(glyphs *Glyphs, visit func(GlyphIndex, rune, int, int, int) error) error {
	text := glyphs.Text
	units, clusterIndex := 0, 0
	for _, cluster := range glyphs.Indices {
		start, end := -1, -1
		var first rune
		if glyphs.Text != "" {
			start = units
			first, _ = utf8.DecodeRuneInString(text)
			for remaining := cluster.CodeUnitCount; remaining > 0; {
				r, size := utf8.DecodeRuneInString(text)
				width := 1
				if r > 0xffff {
					width = 2
				}
				remaining -= width
				units += width
				text = text[size:]
			}
			end = units
		}
		for _, entry := range cluster.Glyphs {
			if err := visit(entry, first, start, end, clusterIndex); err != nil {
				return err
			}
		}
		clusterIndex++
	}
	for _, r := range text {
		if err := visit(GlyphIndex{}, r, units, units+1, clusterIndex); err != nil {
			return err
		}
		units++
		clusterIndex++
	}
	return nil
}

// glyphRunIndex 按显式编号或字体Unicode映射选择字形，不进行重塑形或系统字体替换
// 入参: entry 字形条目, character Unicode字符, glyphs 字体字形总数, lookup 字体字符查询
// 返回: uint16 字形编号, error 查询能力或字形范围错误
func glyphRunIndex(entry GlyphIndex, character rune, glyphs uint16, lookup func(rune) (uint16, error)) (uint16, error) {
	gid := entry.Index
	if !entry.HasIndex {
		if lookup == nil {
			return 0, fmt.Errorf("%w: Unicode glyph lookup is unavailable", ErrUnsupported)
		}
		var err error
		gid, err = lookup(character)
		if err != nil {
			return 0, fmt.Errorf("glyph lookup: %w", err)
		}
	}
	if gid >= glyphs {
		return 0, fmt.Errorf("%w: glyph index %d exceeds font glyph count", ErrInvalid, gid)
	}
	return gid, nil
}

// glyphRunCountFast 在可信已校验内部Glyphs上直接复用缓存计数，否则执行完整glyphRunCount校验
// 入参: glyphs 字形元素, limit 最大输出字形数, trusted 是否为内部独占未暴露修改的页面元素
// 返回: int 输出字形数量, error 结构、代理对或资源错误
func glyphRunCountFast(glyphs *Glyphs, limit int, trusted bool) (int, error) {
	if trusted && glyphs != nil && glyphs.validated && glyphs.glyphCount > 0 {
		if limit <= 0 {
			return 0, fmt.Errorf("%w: glyph run limit must be positive", ErrLimit)
		}
		if glyphs.glyphCount > limit {
			return 0, fmt.Errorf("%w: glyph run exceeds %d glyphs", ErrLimit, limit)
		}
		return glyphs.glyphCount, nil
	}
	return glyphRunCount(glyphs, limit)
}

// glyphRunCount 校验已解码文本及簇结构，在任何字体回调与输出分配之前确定字形数量
// 入参: glyphs 字形元素, limit 最大输出字形数
// 返回: int 输出字形数量, error 结构、代理对或资源错误
func glyphRunCount(glyphs *Glyphs, limit int) (int, error) {
	if limit <= 0 {
		return 0, fmt.Errorf("%w: glyph run limit must be positive", ErrLimit)
	}
	if glyphs == nil || !finite3(glyphs.FontRenderingEmSize, glyphs.Origin.X, glyphs.Origin.Y) || glyphs.FontRenderingEmSize < 0 || glyphs.BidiLevel < 0 || glyphs.BidiLevel > 61 || glyphs.IsSideways && glyphs.BidiLevel&1 != 0 {
		return 0, fmt.Errorf("%w: invalid glyph run parameters", ErrInvalid)
	}
	if !utf8.ValidString(glyphs.Text) {
		return 0, fmt.Errorf("%w: glyph text is not UTF-8", ErrInvalid)
	}
	remaining, count := glyphs.Text, 0
	for _, cluster := range glyphs.Indices {
		if cluster.CodeUnitCount <= 0 || len(cluster.Glyphs) == 0 || !cluster.HasMapping && (cluster.CodeUnitCount != 1 || len(cluster.Glyphs) != 1 || cluster.HasGlyphCount) || !cluster.HasGlyphCount && len(cluster.Glyphs) != 1 {
			return 0, fmt.Errorf("%w: invalid glyph cluster structure", ErrInvalid)
		}
		if len(cluster.Glyphs) > limit-count {
			return 0, fmt.Errorf("%w: glyph run exceeds %d glyphs", ErrLimit, limit)
		}
		count += len(cluster.Glyphs)
		for _, entry := range cluster.Glyphs {
			if !entry.HasIndex && (glyphs.Text == "" || len(cluster.Glyphs) != 1) || entry.HasAdvanceWidth && (!finite1(entry.AdvanceWidth) || entry.AdvanceWidth < 0) || entry.HasUOffset && !finite1(entry.UOffset) || entry.HasVOffset && !finite1(entry.VOffset) {
				return 0, fmt.Errorf("%w: invalid glyph entry", ErrInvalid)
			}
		}
		if glyphs.Text == "" {
			continue
		}
		scalars := 0
		for units := cluster.CodeUnitCount; units > 0; {
			if remaining == "" {
				return 0, fmt.Errorf("%w: glyph cluster exceeds UTF16 text", ErrInvalid)
			}
			r, size := utf8.DecodeRuneInString(remaining)
			width := 1
			if r > 0xffff {
				width = 2
				if !cluster.HasMapping || units < 2 {
					return 0, fmt.Errorf("%w: supplementary character requires an unsplit explicit cluster", ErrInvalid)
				}
			}
			units -= width
			remaining = remaining[size:]
			scalars++
		}
		if len(cluster.Glyphs) == 1 && !cluster.Glyphs[0].HasIndex && scalars != 1 {
			return 0, fmt.Errorf("%w: cluster glyph index requires a single Unicode scalar", ErrInvalid)
		}
	}
	for _, r := range remaining {
		if r > 0xffff {
			return 0, fmt.Errorf("%w: supplementary character lacks an explicit cluster", ErrInvalid)
		}
		if count == limit {
			return 0, fmt.Errorf("%w: glyph run exceeds %d glyphs", ErrLimit, limit)
		}
		count++
	}
	if count == 0 {
		return 0, fmt.Errorf("%w: glyph run has neither text nor glyph indices", ErrInvalid)
	}
	return count, nil
}

// collectFontUsage 单遍扫描固定布局及资源字典中的字体与字形使用，按需同步收集隐式cmap查表码点映射
// 入参: ctx 已规范化取消Context, r 只读阅读器, options 累计资源上限，nil采用阅读器上限, collectImplicit 是否收集隐式码点映射
// 返回: []FontUsage 按部件名和字体面索引排列的使用结果, map[string]map[uint32]map[rune]uint16 可选小写部件键到各面隐式码点映射, error 标记、字体、资源或取消错误
func collectFontUsage(ctx context.Context, r *Reader, options *OptimizationOptions, collectImplicit bool) ([]FontUsage, map[string]map[uint32]map[rune]uint16, error) {
	if err := r.readLock(); err != nil {
		return nil, nil, err
	}
	defer r.mu.RUnlock()
	configuration := OptimizationOptions{MaxBytes: r.limits.MaxPackageBytes, MaxWork: r.limits.MaxXMLNodes}
	if options != nil {
		if options.MaxBytes != 0 {
			configuration.MaxBytes = options.MaxBytes
		}
		if options.MaxWork != 0 {
			configuration.MaxWork = options.MaxWork
		}
	}
	if configuration.MaxBytes < 1 || configuration.MaxWork < 1 {
		return nil, nil, fmt.Errorf("%w: font usage limits", ErrInvalid)
	}
	collect, flush := newWarningBuffer(r.pkg.warning)
	pkg := *r.pkg
	pkg.warning = collect
	c := fontUsageCollector{reader: r, fonts: fontCache{pkg: &pkg, reader: r, ctx: ctx, locked: true, data: make(map[string][]byte), faces: make(map[fontCacheKey]*fontSource), remaining: configuration.MaxBytes, maxFaces: r.limits.MaxPartCount}, usage: make(map[fontCacheKey]map[uint16]bool), work: configuration.MaxWork, context: ctx}
	if collectImplicit {
		c.implicit = make(map[fontCacheKey]map[rune]uint16)
	}
	sigDefs, err := r.signatureDefinitionParts(ctx)
	if err != nil {
		return nil, nil, err
	}
	for _, key := range slices.Sorted(maps.Keys(r.pkg.parts)) {
		if err := c.charge(1); err != nil {
			return nil, nil, err
		}
		part := r.pkg.parts[key].name
		if key == strings.ToLower(opcTypesName) || opcRelationshipName(part) || sigDefs[key] {
			continue
		}
		media, err := r.pkg.contentType(part)
		if err != nil {
			return nil, nil, err
		}
		model, err := resourceModelMedia(media)
		if err != nil {
			return nil, nil, &PartError{Part: part, Err: err}
		}
		if model {
			return nil, nil, &PartError{Part: part, Err: fmt.Errorf("%w: font usage in opaque X3D content", ErrUnsupported)}
		}
		markup, err := fontUsageMarkup(media)
		if err != nil {
			return nil, nil, &PartError{Part: part, Err: err}
		}
		if !markup {
			continue
		}
		limit := min(signaturePartByteLimit(part, opcMediaTypeBase(media), r.limits), c.fonts.remaining)
		data, err := r.pkg.readItemsContext(ctx, key, limit)
		if err != nil {
			return nil, nil, err
		}
		c.fonts.remaining -= int64(len(data))
		checker := fontUsageMCEChecker{tracker: newResourceMarkupScopeTracker(r.format, r.format == FormatOpenXPS, ctx).withRelaxStructure(r.warning != nil)}
		_, err = decodeXMLVisit(data, r.limits, func(token xml.Token, node *xmlElement) error {
			if _, start := token.(xml.StartElement); start {
				if err := c.charge(1); err != nil {
					return err
				}
			}
			skip, err := checker.visit(token, node)
			if err != nil {
				return err
			}
			if skip {
				return nil
			}
			if _, start := token.(xml.StartElement); !start {
				return nil
			}
			return c.element(part, node)
		})
		if err != nil {
			return nil, nil, &PartError{Part: part, Err: err}
		}
	}
	var result []FontUsage
	for key, indices := range c.usage {
		result = append(result, FontUsage{Part: r.pkg.parts[key.part].name, CollectionIndex: key.index, Glyphs: slices.Sorted(maps.Keys(indices))})
	}
	slices.SortFunc(result, func(a, b FontUsage) int {
		if compared := strings.Compare(a.Part, b.Part); compared != 0 {
			return compared
		}
		if a.CollectionIndex < b.CollectionIndex {
			return -1
		}
		if a.CollectionIndex > b.CollectionIndex {
			return 1
		}
		return 0
	})
	var implicitByPart map[string]map[uint32]map[rune]uint16
	if len(c.implicit) != 0 {
		implicitByPart = make(map[string]map[uint32]map[rune]uint16, len(c.implicit))
		for fontKey, runeMap := range c.implicit {
			if implicitByPart[fontKey.part] == nil {
				implicitByPart[fontKey.part] = make(map[uint32]map[rune]uint16)
			}
			implicitByPart[fontKey.part][fontKey.index] = runeMap
		}
	}
	if err := checkContext(ctx); err != nil {
		return nil, nil, err
	}
	flush()
	return result, implicitByPart, nil
}

// fontUsageElement 判断已支持的固定布局元素，不因命名空间已知就忽略未知元素的字形依赖
// 入参: name 元素本地名称
// 返回: bool 是否理解元素类型
func fontUsageElement(name string) bool {
	if resourceKind(name) != "" {
		return true
	}
	if owner, property, present := strings.Cut(name, "."); present && resourcePropertyKind(owner, property) != "" {
		return true
	}
	switch name {
	case "FixedPage", "FixedDocument", "FixedDocumentSequence", "DocumentReference", "PageContent", "PageContent.LinkTargets", "LinkTarget", "FixedPage.Resources", "Canvas.Resources", "ResourceDictionary", "GradientStop", "LinearGradientBrush.GradientStops", "RadialGradientBrush.GradientStops", "PathFigure", "PolyLineSegment", "PolyBezierSegment", "PolyQuadraticBezierSegment", "ArcSegment":
		return true
	}
	return false
}

// fontUsageMarkup 区分字体标记和已知非布局元数据，拒绝猜测自定义XML的字体语义
// 入参: media 部件内容类型
// 返回: bool 是否含布局标记, error 未理解XML部件错误
func fontUsageMarkup(media string) (bool, error) {
	for _, kind := range []string{"fixedpage", "fixeddocument", "fixeddocumentsequence", "documentstructure", "storyfragments"} {
		if matchStandardContentType(FormatOpenXPS, media, fixedContentType(kind)) {
			return true, nil
		}
	}
	if matchStandardContentType(FormatOpenXPS, media, resourceDictionaryContentType) {
		return true, nil
	}
	for _, known := range []string{opcCoreType, opcSignatureType, printTicketType, "application/vnd.ms-printing.printcapabilities+xml", fixedContentType("signaturedefinitions"), fixedContentType("discard-control")} {
		if matchStandardContentType(FormatOpenXPS, media, known) {
			return false, nil
		}
	}
	base := strings.ToLower(opcMediaTypeBase(media))
	if strings.HasSuffix(base, "+xml") || base == "application/xml" || base == "text/xml" {
		return false, fmt.Errorf("%w: font usage in custom XML content type %q", ErrUnsupported, media)
	}
	return false, nil
}

// parseCFFSet 读取CFF1文件头及按固定顺序排列的四个索引，兼容同一主版本的扩展头
// 入参: data 完整CFF数据
// 返回: *cffSet 字体集索引, error 版本、范围或顶层字典错误
func parseCFFSet(data []byte) (*cffSet, error) {
	if len(data) < 4 {
		return nil, fmt.Errorf("%w: truncated CFF header", ErrInvalid)
	}
	if data[0] != 1 {
		return nil, fmt.Errorf("%w: CFF major version %d", ErrUnsupported, data[0])
	}
	if data[2] < 4 || int(data[2]) > len(data) || data[3] < 1 || data[3] > 4 {
		return nil, fmt.Errorf("%w: invalid CFF header size or offset size", ErrInvalid)
	}
	set := &cffSet{data: data}
	var top [][]byte
	var err error
	position := uint32(data[2])
	for _, target := range []*[][]byte{&set.names, &top, &set.strings, &set.globalSubr} {
		*target, position, err = parseCFFIndex(data, position)
		if err != nil {
			return nil, err
		}
	}
	if len(set.names) == 0 || len(set.names) != len(top) {
		return nil, fmt.Errorf("%w: CFF Name and Top DICT counts must match and be nonzero", ErrInvalid)
	}
	set.top = make([]cffDict, len(top))
	remaining := cffMaxDictEntries
	for i, dict := range top {
		set.top[i], err = parseCFFDictLimit(dict, remaining)
		if err != nil {
			return nil, fmt.Errorf("CFF Top DICT %d: %w", i, err)
		}
		remaining -= len(set.top[i])
	}
	return set, nil
}

// parseCFFIndex 解析CFF1的变长对象索引，返回与输入共享存储的只读对象
// 入参: data 完整CFF数据, offset 索引相对于数据起点的偏移
// 返回: [][]byte 对象视图, uint32 索引结束偏移, error 索引范围或格式错误
func parseCFFIndex(data []byte, offset uint32) ([][]byte, uint32, error) {
	start := uint64(offset)
	if start+2 > uint64(len(data)) {
		return nil, 0, fmt.Errorf("%w: truncated CFF INDEX count", ErrInvalid)
	}
	count := uint64(binary.BigEndian.Uint16(data[start:]))
	if count == 0 {
		if start+2 > math.MaxUint32 {
			return nil, 0, fmt.Errorf("%w: CFF INDEX exceeds offset range", ErrLimit)
		}
		return nil, uint32(start + 2), nil
	}
	if start+3 > uint64(len(data)) {
		return nil, 0, fmt.Errorf("%w: truncated CFF INDEX offset size", ErrInvalid)
	}
	size := uint64(data[start+2])
	base := start + 3 + (count+1)*size
	if size < 1 || size > 4 || base > uint64(len(data)) {
		return nil, 0, fmt.Errorf("%w: invalid CFF INDEX offset array", ErrInvalid)
	}
	first := uint64(cffOffset(data[start+3 : start+3+size]))
	last := uint64(cffOffset(data[base-size : base]))
	if first != 1 || last < first || base+last-1 > uint64(len(data)) {
		return nil, 0, fmt.Errorf("%w: invalid CFF INDEX object range", ErrInvalid)
	}
	end := base + last - 1
	if end > math.MaxUint32 {
		return nil, 0, fmt.Errorf("%w: CFF INDEX exceeds offset range", ErrLimit)
	}
	objects := make([][]byte, int(count))
	previous := first
	for i := uint64(0); i < count; i++ {
		position := start + 3 + (i+1)*size
		next := uint64(cffOffset(data[position : position+size]))
		if next < previous || next > last {
			return nil, 0, fmt.Errorf("%w: unordered CFF INDEX offsets", ErrInvalid)
		}
		objects[i] = data[base+previous-1 : base+next-1]
		previous = next
	}
	return objects, uint32(end), nil
}

// cffOffset 读取已完成长度校验的一至四字节大端偏移
// 入参: data 偏移字节
// 返回: uint32 偏移值
func cffOffset(data []byte) uint32 {
	var value uint32
	for _, b := range data {
		value = value<<8 | uint32(b)
	}
	return value
}

// parseCFFDict 解析CFF1字典的操作符与数值，保留条目顺序及数值编码类型
// 入参: data 字典字节
// 返回: cffDict 字典条目, error 非法编码、截断或操作数过多错误
func parseCFFDict(data []byte) (cffDict, error) {
	return parseCFFDictLimit(data, cffMaxDictEntries)
}

// parseCFFDictLimit 在共享条目预算内解析字典，限制字体集的累计内存占用
// 入参: data 字典字节, limit 剩余条目数
// 返回: cffDict 字典条目, error 编码错误或资源上限错误
func parseCFFDictLimit(data []byte, limit int) (cffDict, error) {
	var dict cffDict
	var stack []cffOperand
	for position := 0; position < len(data); {
		b := data[position]
		if b <= 21 {
			if len(dict) >= limit {
				return nil, fmt.Errorf("%w: CFF DICT entry count", ErrLimit)
			}
			operator := uint16(b)
			position++
			if b == 12 {
				if position == len(data) {
					return nil, fmt.Errorf("%w: truncated CFF DICT operator", ErrInvalid)
				}
				operator = 0x0c00 | uint16(data[position])
				position++
			}
			dict = append(dict, cffEntry{operator: operator, operands: stack})
			stack = nil
			continue
		}
		operand, next, err := cffNumber(data, position)
		if err != nil {
			return nil, err
		}
		if len(stack) == 48 {
			return nil, fmt.Errorf("%w: CFF DICT operand stack exceeds 48", ErrInvalid)
		}
		stack = append(stack, operand)
		position = next
	}
	if len(stack) != 0 {
		return nil, fmt.Errorf("%w: CFF DICT operands without operator", ErrInvalid)
	}
	return dict, nil
}

// cffNumber 解析字典整数或实数，不接受Type2专用的定点数编码
// 入参: data 字典字节, position 数值起点
// 返回: cffOperand 数值, int 数值结束位置, error 编码或范围错误
func cffNumber(data []byte, position int) (cffOperand, int, error) {
	if position < 0 || position >= len(data) {
		return cffOperand{}, 0, fmt.Errorf("%w: truncated CFF DICT number", ErrInvalid)
	}
	b := data[position]
	position++
	size := 0
	switch {
	case b >= 32 && b <= 246:
		return cffOperand{value: float64(int(b) - 139)}, position, nil
	case b >= 247 && b <= 254:
		size = 1
	case b == 28:
		size = 2
	case b == 29:
		size = 4
	case b == 30:
		value, next, err := cffReal(data, position)
		return cffOperand{value: value, real: true}, next, err
	default:
		return cffOperand{}, 0, fmt.Errorf("%w: reserved CFF DICT byte %d", ErrInvalid, b)
	}
	if len(data)-position < size {
		return cffOperand{}, 0, fmt.Errorf("%w: truncated CFF DICT integer", ErrInvalid)
	}
	var value int32
	switch {
	case b >= 247 && b <= 250:
		value = (int32(b)-247)*256 + int32(data[position]) + 108
	case b >= 251 && b <= 254:
		value = -(int32(b)-251)*256 - int32(data[position]) - 108
	case b == 28:
		value = int32(int16(binary.BigEndian.Uint16(data[position:])))
	case b == 29:
		value = int32(binary.BigEndian.Uint32(data[position:]))
	}
	return cffOperand{value: float64(value)}, position + size, nil
}

// cffReal 解析最高有效半字节优先的十进制实数及指数
// 入参: data 字典字节, position 实数首个编码字节的位置
// 返回: float64 有限实数, int 数值结束位置, error 非法词法或截断错误
func cffReal(data []byte, position int) (float64, int, error) {
	var text []byte
	start := position
	for position < len(data) {
		if position-start >= cffMaxRealBytes {
			return 0, 0, fmt.Errorf("%w: CFF DICT real length", ErrLimit)
		}
		b := data[position]
		position++
		for i, nibble := range [2]byte{b >> 4, b & 15} {
			switch {
			case nibble < 10:
				text = append(text, '0'+nibble)
			case nibble == 10:
				text = append(text, '.')
			case nibble == 11:
				text = append(text, 'E')
			case nibble == 12:
				text = append(text, 'E', '-')
			case nibble == 14:
				text = append(text, '-')
			case nibble == 15:
				if i == 0 && b&15 != 15 {
					return 0, 0, fmt.Errorf("%w: invalid CFF DICT real padding", ErrInvalid)
				}
				value, err := strconv.ParseFloat(string(text), 64)
				if err != nil || math.IsInf(value, 0) || math.IsNaN(value) {
					return 0, 0, fmt.Errorf("%w: invalid CFF DICT real", ErrInvalid)
				}
				return value, position, nil
			default:
				return 0, 0, fmt.Errorf("%w: reserved CFF DICT real nibble", ErrInvalid)
			}
		}
	}
	return 0, 0, fmt.Errorf("%w: unterminated CFF DICT real", ErrInvalid)
}

// cffInteger 读取单个整数字典操作数并检查取值范围
// 入参: operands 操作数列表, minimum 最小值, maximum 最大值
// 返回: int64 整数, error 数量、类型或范围错误
func cffInteger(operands []cffOperand, minimum, maximum int64) (int64, error) {
	if len(operands) != 1 || operands[0].real || !finite1(operands[0].value) || operands[0].value < float64(minimum) || operands[0].value > float64(maximum) || math.Trunc(operands[0].value) != operands[0].value {
		return 0, fmt.Errorf("%w: invalid CFF integer operand", ErrInvalid)
	}
	return int64(operands[0].value), nil
}

// parseCFFPrivate 读取私有字典及相对于字典起点定位的局部子程序
// 入参: data 完整CFF数据, offset 私有字典起点, size 私有字典字节数
// 返回: cffPrivate 私有字典信息, error 范围、类型或子程序索引错误
func parseCFFPrivate(data []byte, offset, size uint32) (cffPrivate, error) {
	var result cffPrivate
	end := uint64(offset) + uint64(size)
	if end > uint64(len(data)) {
		return result, fmt.Errorf("%w: CFF Private DICT exceeds input", ErrInvalid)
	}
	dict, err := parseCFFDict(data[offset:end])
	if err != nil {
		return result, err
	}
	result.dict = dict
	for _, field := range []struct {
		operator uint16
		target   *float64
	}{{20, &result.defaultWidth}, {21, &result.nominalWidth}} {
		if values, present := dict.value(field.operator); present {
			if len(values) != 1 {
				return result, fmt.Errorf("%w: CFF width operand count", ErrInvalid)
			}
			*field.target = values[0].value
		}
	}
	if values, present := dict.value(0x0c13); present {
		seed, err := cffInteger(values, math.MinInt32, math.MaxInt32)
		if err != nil {
			return result, err
		}
		result.randomSeed = int32(seed)
	}
	if values, present := dict.value(19); present {
		relative, err := cffInteger(values, 0, math.MaxUint32)
		if err != nil {
			return result, err
		}
		position := uint64(offset) + uint64(relative)
		if position > math.MaxUint32 {
			return result, fmt.Errorf("%w: CFF local subroutine offset overflow", ErrInvalid)
		}
		result.localSubr, _, err = parseCFFIndex(data, uint32(position))
		if err != nil {
			return result, err
		}
	}
	return result, nil
}

// parseCFFFDSelect 解析CID字体的格式0或格式3字体字典选择表
// 入参: data 完整CFF数据, offset 选择表偏移, glyphs 字形数量, fonts 字体字典数量
// 返回: []uint8 每个字形对应的字体字典索引, error 结构或范围错误
func parseCFFFDSelect(data []byte, offset uint32, glyphs, fonts int) ([]uint8, error) {
	if uint64(offset) >= uint64(len(data)) || glyphs <= 0 || glyphs > 65535 || fonts <= 0 || fonts > 65535 {
		return nil, fmt.Errorf("%w: invalid CFF FDSelect input", ErrInvalid)
	}
	d := data[offset:]
	switch d[0] {
	case 0:
		if len(d)-1 < glyphs {
			return nil, fmt.Errorf("%w: truncated CFF FDSelect format 0", ErrInvalid)
		}
		for _, fd := range d[1 : 1+glyphs] {
			if int(fd) >= fonts {
				return nil, fmt.Errorf("%w: CFF font dictionary index %d", ErrInvalid, fd)
			}
		}
		return d[1 : 1+glyphs], nil
	case 3:
		if len(d) < 5 {
			return nil, fmt.Errorf("%w: truncated CFF FDSelect format 3", ErrInvalid)
		}
		count := int(binary.BigEndian.Uint16(d[1:]))
		if count == 0 || count > glyphs || len(d) < 5+3*count || binary.BigEndian.Uint16(d[3:]) != 0 || int(binary.BigEndian.Uint16(d[3+3*count:])) != glyphs {
			return nil, fmt.Errorf("%w: invalid CFF FDSelect ranges", ErrInvalid)
		}
		result := make([]uint8, glyphs)
		for i := 0; i < count; i++ {
			position := 3 + 3*i
			first := int(binary.BigEndian.Uint16(d[position:]))
			fd := d[position+2]
			next := int(binary.BigEndian.Uint16(d[position+3:]))
			if first >= next || next > glyphs || int(fd) >= fonts {
				return nil, fmt.Errorf("%w: invalid CFF FDSelect range or dictionary index", ErrInvalid)
			}
			for gid := first; gid < next; gid++ {
				result[gid] = fd
			}
		}
		return result, nil
	default:
		return nil, fmt.Errorf("%w: CFF FDSelect format %d", ErrUnsupported, d[0])
	}
}

// parseCFFCharset 解析CFF1字符集并建立GID与SID或CID的双向映射
// 入参: data 完整CFF数据, offset 预定义字符集编号或数据偏移, glyphs 字形数量, strings 自定义字符串数量, cid 是否为CID字体
// 返回: *cffCharset 字符集映射, error 格式、数量、标识范围或重复错误
func parseCFFCharset(data []byte, offset uint32, glyphs int, strings int, cid bool) (*cffCharset, error) {
	if glyphs < 1 || glyphs > 65535 || strings < 0 || strings > 65535 {
		return nil, fmt.Errorf("%w: invalid CFF charset glyph or string count", ErrInvalid)
	}
	maxValue := min(64999, 390+strings)
	if cid {
		maxValue = 65535
	}
	if glyphs > maxValue+1 {
		return nil, fmt.Errorf("%w: CFF charset exceeds available identifiers", ErrInvalid)
	}
	var predefined []uint16
	if offset <= 2 {
		if cid {
			return nil, fmt.Errorf("%w: CID font cannot use a predefined charset", ErrInvalid)
		}
		switch offset {
		case 0:
			if glyphs > 229 {
				return nil, fmt.Errorf("%w: ISOAdobe charset has only 229 glyphs", ErrInvalid)
			}
		case 1:
			predefined = cffExpertCharset[:]
		case 2:
			predefined = cffExpertSubsetCharset[:]
		}
		if predefined != nil && glyphs > len(predefined) {
			return nil, fmt.Errorf("%w: CFF predefined charset is too short", ErrInvalid)
		}
	} else if uint64(offset) >= uint64(len(data)) {
		return nil, fmt.Errorf("%w: CFF charset offset is outside data", ErrInvalid)
	}
	var format byte
	position := uint64(offset)
	if offset > 2 {
		format = data[position]
		position++
		if format > 2 {
			return nil, fmt.Errorf("%w: CFF charset format %d", ErrUnsupported, format)
		}
		if format == 0 && uint64(glyphs-1)*2 > uint64(len(data))-position {
			return nil, fmt.Errorf("%w: truncated CFF charset", ErrInvalid)
		}
	}
	charset := &cffCharset{values: make([]uint16, glyphs), byValue: make(map[uint16]uint16, glyphs), cid: cid}
	charset.byValue[0] = 0
	for gid := 1; gid < glyphs; {
		first, count := gid, 1
		if offset <= 2 {
			if predefined != nil {
				first = int(predefined[gid])
			}
		} else {
			entrySize := uint64(2)
			if format != 0 {
				entrySize += uint64(format)
			}
			if entrySize > uint64(len(data))-position {
				return nil, fmt.Errorf("%w: truncated CFF charset range", ErrInvalid)
			}
			first = int(binary.BigEndian.Uint16(data[position:]))
			position += 2
			if format == 1 {
				count += int(data[position])
				position++
			} else if format == 2 {
				count += int(binary.BigEndian.Uint16(data[position:]))
				position += 2
			}
		}
		if count > glyphs-gid || first+count-1 > maxValue {
			return nil, fmt.Errorf("%w: CFF charset range exceeds glyph or identifier bounds", ErrInvalid)
		}
		for value := first; value < first+count; value++ {
			if _, exists := charset.byValue[uint16(value)]; exists {
				return nil, fmt.Errorf("%w: duplicate CFF charset identifier %d", ErrInvalid, value)
			}
			charset.values[gid] = uint16(value)
			charset.byValue[uint16(value)] = uint16(gid)
			gid++
		}
	}
	return charset, nil
}

// parseCFFEncoding 解析CFF1单字节编码表，零值表示未编码字形
// 入参: data 完整CFF数据, offset 预定义编码编号或数据偏移, charset 已解析的具名字符集
// 返回: *[256]uint16 字符码到GID映射, error 格式、重复编码或字形引用错误
func parseCFFEncoding(data []byte, offset uint32, charset *cffCharset) (*[256]uint16, error) {
	encoding, _, err := parseCFFEncodingRecord(data, offset, charset)
	return encoding, err
}

// parseCFFEncodingRecord 验证编码映射并返回其原始数据，预定义编码不占用表内数据
// 入参: data 完整CFF数据, offset 编码偏移或预定义编号, charset 字符集
// 返回: *[256]uint16 字符码到字形编号, []byte 显式编码数据, error 编码或映射错误
func parseCFFEncodingRecord(data []byte, offset uint32, charset *cffCharset) (*[256]uint16, []byte, error) {
	if charset == nil || charset.cid || len(charset.values) == 0 || len(charset.values) > 65535 {
		return nil, nil, fmt.Errorf("%w: CFF encoding requires a name-keyed charset", ErrInvalid)
	}
	encoding := new([256]uint16)
	if offset <= 1 {
		sids := &cffStandardEncoding
		if offset == 1 {
			sids = &cffExpertEncoding
		}
		for code, sid := range sids {
			if sid != 0 {
				encoding[code], _ = charset.glyph(sid)
			}
		}
		return encoding, nil, nil
	}
	position := uint64(offset)
	if position+2 > uint64(len(data)) {
		return nil, nil, fmt.Errorf("%w: truncated CFF encoding header", ErrInvalid)
	}
	format, count := data[position], int(data[position+1])
	position += 2
	if format&0x7f > 1 {
		return nil, nil, fmt.Errorf("%w: CFF encoding format %d", ErrUnsupported, format&0x7f)
	}
	gid := 1
	for i := 0; i < count; i++ {
		entrySize := uint64(1 + (format & 1))
		if entrySize > uint64(len(data))-position {
			return nil, nil, fmt.Errorf("%w: truncated CFF encoding range", ErrInvalid)
		}
		first, length := int(data[position]), 1
		position++
		if format&1 != 0 {
			length += int(data[position])
			position++
		}
		if first+length > 256 || length > len(charset.values)-gid {
			return nil, nil, fmt.Errorf("%w: CFF encoding range exceeds code or glyph bounds", ErrInvalid)
		}
		for code := first; code < first+length; code++ {
			if encoding[code] != 0 {
				return nil, nil, fmt.Errorf("%w: duplicate CFF encoding code %d", ErrInvalid, code)
			}
			encoding[code] = uint16(gid)
			gid++
		}
	}
	if format&0x80 != 0 {
		if position >= uint64(len(data)) {
			return nil, nil, fmt.Errorf("%w: missing CFF encoding supplement count", ErrInvalid)
		}
		supplements := int(data[position])
		position++
		if uint64(supplements)*3 > uint64(len(data))-position {
			return nil, nil, fmt.Errorf("%w: truncated CFF encoding supplements", ErrInvalid)
		}
		for i := 0; i < supplements; i++ {
			code := data[position]
			sid := binary.BigEndian.Uint16(data[position+1:])
			position += 3
			mapped, ok := charset.glyph(sid)
			if !ok || mapped == 0 || int(mapped) >= len(charset.values) || encoding[code] != 0 {
				return nil, nil, fmt.Errorf("%w: CFF supplement references invalid glyph", ErrInvalid)
			}
			encoding[code] = mapped
		}
	}
	return encoding, data[offset:position], nil
}

// cffStandardSID 查找StandardEncoding中指定单字节字符码对应的SID
// 入参: code 单字节字符码
// 返回: uint16 字符串标识，未定义字符码返回零
func cffStandardSID(code byte) uint16 {
	return cffStandardEncoding[code]
}

// cffType2SubrBias 按CFF规范根据子程序表长度计算调用偏置
// 入参: count 子程序表条目数量
// 返回: int 子程序调用偏置值
func cffType2SubrBias(count int) int {
	if count >= 33900 {
		return 32768
	}
	if count >= 1240 {
		return 1131
	}
	return 107
}

// parseType2 执行CFF1的Type2字形程序并生成设计单位轮廓，不执行hint网格调整或FontMatrix变换
// 入参: data 字形charstring, context 当前字体字典Type2执行Context
// 返回: *type2Glyph 完整轮廓及待外部解析的seac, error 数据、能力或执行限制错误
func parseType2(data []byte, context type2Context) (*type2Glyph, error) {
	if context.maxOperations < 0 || !finite2(context.defaultWidth, context.nominalWidth) {
		return nil, fmt.Errorf("%w: invalid Type2 context", ErrInvalid)
	}
	if len(context.globalSubr) > 65536 || len(context.localSubr) > 65536 {
		return nil, fmt.Errorf("%w: Type2 subroutine count", ErrLimit)
	}
	budget := context.maxOperations
	if budget == 0 {
		budget = 1 << 20
	}
	seed := uint32(0x6d2b79f5)
	if context.randomSeed != 0 {
		seed = uint32(context.randomSeed)
	}
	p := &type2Interpreter{context: context, remaining: budget}
	p.glyph.width = context.defaultWidth
	p.glyph.geometry.FillRule = GeometryNonZero
	p.engine = cffType2Engine{
		globalSubr:  context.globalSubr,
		localSubr:   context.localSubr,
		randomState: seed,
		strictHints: true,
		callbacks: cffType2Callbacks{
			spend:     p.spend,
			onWidth:   p.setWidth,
			onPath:    p.path,
			onFlex:    p.flex,
			onEndChar: p.endChar,
		},
	}
	ended, err := p.engine.execute(data, 0, 0)
	if err != nil {
		return nil, err
	}
	if !ended {
		return nil, fmt.Errorf("%w: Type2 missing endchar", ErrInvalid)
	}
	return &p.glyph, nil
}

// type2Number 解码Type2整数、shortint及有符号16.16定点数
// 入参: first 首字节, data 后续字节
// 返回: float64 数值, int 后续消耗字节数, error 截断错误
func type2Number(first byte, data []byte) (float64, int, error) {
	count := 0
	switch {
	case first == 28:
		count = 2
	case first == 255:
		count = 4
	case first >= 247:
		count = 1
	}
	if len(data) < count {
		return 0, 0, fmt.Errorf("%w: truncated Type2 number", ErrInvalid)
	}
	switch {
	case first == 28:
		return float64(int16(binary.BigEndian.Uint16(data))), count, nil
	case first == 255:
		return float64(int32(binary.BigEndian.Uint32(data))) / 65536, count, nil
	case first >= 251:
		return float64(-256*(int(first)-251) - int(data[0]) - 108), count, nil
	case first >= 247:
		return float64(256*(int(first)-247) + int(data[0]) + 108), count, nil
	default:
		return float64(int(first) - 139), 0, nil
	}
}

// type2Integer 检查可安全转换为有界int的整数值
// 入参: value 数值, minimum 下界, maximum 上界
// 返回: bool 是否为范围内的有限整数
func type2Integer(value float64, minimum, maximum int) bool {
	return finite1(value) && value >= float64(minimum) && value <= float64(maximum) && math.Trunc(value) == value
}

// type2Arguments 生成操作数数量或位置错误
// 入参: op 操作符编号
// 返回: error 可识别的无效数据错误
func type2Arguments(op byte) error {
	return fmt.Errorf("%w: Type2 operator %d operands or placement", ErrInvalid, op)
}

// String 返回字体嵌入许可级别的文本表示
// 返回: string 嵌入许可名称
func (p FontEmbeddingPermission) String() string {
	switch p {
	case FontEmbeddingUnknown:
		return "Unknown"
	case FontEmbeddingInstallable:
		return "Installable"
	case FontEmbeddingRestricted:
		return "Restricted"
	case FontEmbeddingPreviewPrint:
		return "PreviewPrint"
	case FontEmbeddingEditable:
		return "Editable"
	default:
		return fmt.Sprintf("FontEmbeddingPermission(%d)", p)
	}
}

// Font 按包内字体URI读取并解析字体资源，支持ODTTF自动解混淆、TTC集合索引及跨页只读字体缓存复用
// 入参: ctx 取消Context，nil采用Background, fontURI 相对或包根字体URI，可附#index集合索引
// 返回: *FontResource 独立只读字体资源, error URI、读取、格式、权限或取消错误
func (r *Reader) Font(ctx context.Context, fontURI string) (*FontResource, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if err := r.readLock(); err != nil {
		return nil, err
	}
	maxPartBytes := r.pkg.limits.MaxPartBytes
	r.mu.RUnlock()
	partURI, collectionIndex, hasCollectionIndex, err := ParseFontURI(strings.Trim(fontURI, " \t\r\n"))
	if err != nil {
		return nil, err
	}
	part, err := resolvePart("/", partURI)
	if err != nil {
		return nil, err
	}
	source, obfuscated, err := r.loadCachedFontSource(ctx, part, collectionIndex, maxPartBytes)
	if err != nil {
		return nil, err
	}
	face := source.face
	fsType, permission, _ := fontResourceEmbedding(source.metrics.os2)
	names := parseFontResourceNames(face)
	style := fontResourceStyle(face, source.metrics)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return buildFontResource(part, collectionIndex, hasCollectionIndex, obfuscated, face, source, bytes.Clone(face.data), names, style, fsType, permission), nil
}

// FontUsage 汇总所有固定布局及资源字典中的字体与字形使用，遇到未支持保留标记或外部字体时返回错误
// 遍历期间检查ctx取消信号及options资源上限，返回按部件名和字体面索引排序的独立结果
// 入参: ctx 取消Context，nil采用Background, options 累计资源上限，nil采用阅读器上限
// 返回: []FontUsage 按部件名和字体面索引排列的独立结果，失败为nil, error 标记、字体、资源或取消错误
func (r *Reader) FontUsage(ctx context.Context, options *OptimizationOptions) ([]FontUsage, error) {
	usage, _, err := collectFontUsage(normalizeContext(ctx), r, options, false)
	return usage, err
}

// StandaloneData 提取当前字体资源可直接嵌入的独立单面非混淆TTF/OTF字节
// 入参: ctx 取消Context，nil采用Background
// 返回: []byte 独立单面SFNT深拷贝字节, error 空资源、提取或取消错误
func (f *FontResource) StandaloneData(ctx context.Context) ([]byte, error) {
	ctx = normalizeContext(ctx)
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if f == nil || len(f.Data) == 0 {
		return nil, fmt.Errorf("%w: empty font resource", ErrInvalid)
	}
	output, err := ExtractFontFace(f.Data, f.CollectionIndex)
	if err != nil {
		return nil, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return output, nil
}

// IsRestricted 报告字体是否禁止编辑、禁止子集化或禁止矢量轮廓嵌入
// 返回: bool 是否受限，nil资源返回false
func (f *FontResource) IsRestricted() bool {
	if f == nil {
		return false
	}
	if f.source != nil && f.source.metrics != nil {
		_, _, restricted := fontResourceEmbedding(f.source.metrics.os2)
		return restricted
	}
	if f.Permission == FontEmbeddingRestricted || f.Permission == FontEmbeddingPreviewPrint {
		return true
	}
	return f.EmbeddingPermission&0x302 != 0
}

// HasCmap 报告字体面是否包含cmap字符映射表
// 返回: bool 是否包含cmap表，nil或空资源返回false
func (f *FontResource) HasCmap() bool {
	face := fontFaceForResource(f)
	if face == nil {
		return false
	}
	_, ok := face.tables["cmap"]
	return ok
}

// IsBitmapOnly 报告字体面是否为仅含嵌入位图表且无矢量轮廓表的纯位图字体
// 返回: bool 是否为纯位图字体，nil或空资源返回false
func (f *FontResource) IsBitmapOnly() bool {
	return fontIsBitmapOnly(fontFaceForResource(f))
}

// CanEmbedPreviewPrint 报告字体是否允许以预览与打印、可编辑或可安装许可嵌入矢量轮廓
// 返回: bool 是否允许预览打印级别及以上嵌入，仅受限、仅位图嵌入或未知资源返回false
func (f *FontResource) CanEmbedPreviewPrint() bool {
	if f == nil {
		return false
	}
	if f.source != nil && f.source.metrics != nil {
		if f.source.metrics.os2 == nil {
			return true
		}
		rights, err := fontEmbeddingRights(f.source.metrics.os2)
		return err == nil && rights&0x0202 == 0
	}
	switch f.Permission {
	case FontEmbeddingInstallable, FontEmbeddingEditable, FontEmbeddingPreviewPrint:
		return f.EmbeddingPermission&0x0202 == 0
	default:
		return false
	}
}

// CanSubset 报告字体是否同时允许嵌入矢量轮廓且未声明NoSubsetting限制
// 返回: bool 是否允许子集化嵌入，受限、禁止子集化或未知资源返回false
func (f *FontResource) CanSubset() bool {
	if !f.CanEmbedPreviewPrint() {
		return false
	}
	if f.source != nil && f.source.metrics != nil && f.source.metrics.os2 != nil {
		rights, err := fontEmbeddingRights(f.source.metrics.os2)
		return err == nil && rights&0x0100 == 0
	}
	return f.EmbeddingPermission&0x0100 == 0
}

// BitmapEmbeddingOnly 报告字体OS/2表是否声明了仅位图嵌入限制位
// 返回: bool 是否设置了仅位图嵌入标志，nil资源返回false
func (f *FontResource) BitmapEmbeddingOnly() bool {
	if f == nil {
		return false
	}
	if f.source != nil && f.source.metrics != nil && f.source.metrics.os2 != nil {
		rights, err := fontEmbeddingRights(f.source.metrics.os2)
		if err == nil {
			return rights&0x0200 != 0
		}
	}
	return f.EmbeddingPermission&0x0200 != 0
}

// GlyphOutline 提取指定字形在设计单位下的矢量轮廓几何，纵轴向上且已按水平原点归一化
// 入参: glyph 字形编号
// 返回: *Geometry 独立轮廓几何, error 索引、格式或不支持的轮廓类型错误
func (f *FontResource) GlyphOutline(glyph uint16) (*Geometry, error) {
	if f == nil || f.source == nil {
		return nil, fmt.Errorf("%w: empty font resource", ErrInvalid)
	}
	outline, err := f.source.glyphOutline(glyph)
	if err != nil {
		return nil, err
	}
	return &outline, nil
}

// GlyphBoldOutline 提取指定字形在设计单位下经粗体向量扩张后的闭合矢量轮廓几何
// radius小于等于0时默认采用ECMA-388规范的1%em半径
// 入参: gid 字形编号, radius 设计单位扩张半径，小于等于0时采用UnitsPerEm的1%
// 返回: *Geometry 独立加粗矢量轮廓几何, error 空资源、参数、字形、轮廓或预算错误
func (f *FontResource) GlyphBoldOutline(gid uint16, radius float64) (*Geometry, error) {
	if f == nil || f.source == nil || f.source.metrics == nil || f.UnitsPerEm == 0 {
		return nil, fmt.Errorf("%w: empty font resource", ErrInvalid)
	}
	if !finite1(radius) {
		return nil, fmt.Errorf("%w: invalid bold radius", ErrInvalid)
	}
	if radius <= 0 {
		radius = float64(f.UnitsPerEm) * 0.01
	}
	outline, err := f.source.glyphBoldOutline(gid, radius)
	if err != nil {
		return nil, err
	}
	return &outline, nil
}

// GlyphBitmapOutline 将位图字体指定字形的像素行程按UnitsPerEm设计单位坐标系导出为闭合矢量几何
// ppem为0时按方向优先选择最大分辨率strike，否则按精确EBLC、EBSC代用与最近欧氏距离依次回退选择
// 入参: gid 字形编号, ppem 请求的像素字号，0表示选择最大默认strike, vertical 是否按竖排方向选择strike与度量
// 返回: *Geometry 设计单位闭合矢量几何，空字形返回空Geometry, error 空资源、越界、缺位图表或解码错误
func (f *FontResource) GlyphBitmapOutline(gid uint16, ppem uint16, vertical bool) (*Geometry, error) {
	if f == nil || f.source == nil || f.source.face == nil || f.source.metrics == nil || f.UnitsPerEm == 0 {
		return nil, fmt.Errorf("%w: empty font resource", ErrInvalid)
	}
	return f.source.glyphBitmapOutline(gid, ppem, vertical)
}

// GlyphRunes 通过源字体cmap反向映射查找映射到指定字形编号的升序去重Unicode码点列表
// 入参: gid 字形编号
// 返回: []rune 升序去重的独立Unicode码点切片，无cmap、gid为0或无映射时返回nil
func (f *FontResource) GlyphRunes(gid uint16) []rune {
	if f == nil || f.source == nil {
		return nil
	}
	runes := f.source.glyphRunes(gid)
	if f.source.cmapReady.Load() && f.source.cmapErr == nil {
		f.source.flushCmapWarnings()
	}
	return runes
}

// GlyphAdvance 返回指定字形以em为单位归一化的水平步进宽度
// 入参: glyph 字形编号
// 返回: float64 归一化水平步进宽度，即原始设计步进除以UnitsPerEm, error 空资源或字形越界错误
func (f *FontResource) GlyphAdvance(glyph uint16) (float64, error) {
	if f == nil || f.source == nil || f.source.metrics == nil || f.UnitsPerEm == 0 {
		return 0, fmt.Errorf("%w: empty font resource", ErrInvalid)
	}
	advance, _, err := f.source.metrics.horizontal(glyph)
	if err != nil {
		return 0, err
	}
	return float64(advance) / float64(f.UnitsPerEm), nil
}

// GlyphVerticalAdvance 返回指定字形以em为单位归一化的竖向步进高度，缺vmtx表时回退至OS/2或hhea升降部之和
// 入参: glyph 字形编号
// 返回: float64 归一化竖向步进高度，即原始设计步进除以UnitsPerEm, error 空资源、字形越界或无效度量错误
func (f *FontResource) GlyphVerticalAdvance(glyph uint16) (float64, error) {
	if f == nil || f.source == nil || f.source.metrics == nil || f.UnitsPerEm == 0 {
		return 0, fmt.Errorf("%w: empty font resource", ErrInvalid)
	}
	advance, err := f.source.metrics.verticalAdvance(glyph)
	if err != nil {
		return 0, err
	}
	return float64(advance) / float64(f.UnitsPerEm), nil
}

// RuneGlyph 按字体选定的cmap表查找Unicode码点对应的非零字形编号
// 入参: r Unicode码点
// 返回: uint16 字形编号, bool 是否命中有效非零字形
func (f *FontResource) RuneGlyph(r rune) (uint16, bool) {
	if f == nil || f.source == nil {
		return 0, false
	}
	gid, err := f.source.glyphIndex(r)
	if err != nil {
		return 0, false
	}
	f.source.flushCmapWarnings()
	if gid == 0 {
		return 0, false
	}
	return gid, true
}

// RuneVariationGlyph 按字体cmap Format 14变体序列子表查找Unicode码点与变体选择符对应的字形编号，支持默认与非默认UVS
// 入参: r 基础Unicode码点, variationSelector 变体选择符Unicode码点
// 返回: uint16 命中的字形编号, bool 是否命中有效非零UVS字形
func (f *FontResource) RuneVariationGlyph(r, variationSelector rune) (uint16, bool) {
	if f == nil || f.source == nil {
		return 0, false
	}
	gid, found, err := f.source.variationGlyphIndex(r, variationSelector)
	if err != nil {
		return 0, false
	}
	f.source.flushCmapWarnings()
	if !found || gid == 0 {
		return 0, false
	}
	return gid, true
}

// readFontFaceLimit 按实际解压数据限制字体读取，不仅依赖ZIP声明的部件长度
// 入参: part 字体部件URI, index 字体面索引, maximum 本次读取上限
// 返回: *fontFace 已解除混淆的字体面, error 字体、封装或预算错误
func (p *packageReader) readFontFaceLimit(part string, index uint32, maximum int64) (*fontFace, error) {
	return p.readFontFaceLimitContext(nil, part, index, maximum)
}

// readFontFaceLimitContext 在取消Context保护下按实际解压数据限制字体读取，不仅依赖ZIP声明的部件长度
// 入参: ctx 可选取消Context, part 字体部件URI, index 字体面索引, maximum 本次读取上限
// 返回: *fontFace 已解除混淆的字体面, error 字体、封装、取消或预算错误
func (p *packageReader) readFontFaceLimitContext(ctx context.Context, part string, index uint32, maximum int64) (*fontFace, error) {
	face, _, err := p.readFontFaceInfo(ctx, part, index, maximum)
	return face, err
}

// readFontFaceInfo 合并内容类型与部件规范化查表，按实际解压上限读取并解除混淆字体面
// 入参: ctx 可选取消Context, part 字体部件URI, index 字体面索引, maximum 本次读取上限
// 返回: *fontFace 已解除混淆的字体面, bool 原部件是否为ODTTF混淆字体, error 字体、封装、取消或预算错误
func (p *packageReader) readFontFaceInfo(ctx context.Context, part string, index uint32, maximum int64) (*fontFace, bool, error) {
	canonical, err := opcPartName(part)
	if err != nil {
		return nil, false, &PartError{Part: part, Err: err}
	}
	media, err := p.contentType(canonical)
	if err != nil {
		return nil, false, &PartError{Part: part, Err: err}
	}
	if !requiredResourceMedia(requiredFont, media) {
		return nil, false, &PartError{Part: part, Err: fmt.Errorf("%w: unexpected font content type %q", ErrInvalid, media)}
	}
	data, err := p.readItemsContext(ctx, strings.ToLower(canonical), min(maximum, p.limits.MaxPartBytes))
	if err != nil {
		return nil, false, &PartError{Part: part, Err: err}
	}
	obfuscated := matchStandardContentType(FormatOpenXPS, media, "application/vnd.ms-package.obfuscated-opentype")
	if obfuscated {
		if len(data) < 32 {
			return nil, false, &PartError{Part: part, Err: fmt.Errorf("%w: truncated obfuscated font", ErrInvalid)}
		}
		key, err := FontObfuscationKey(part)
		if err != nil {
			return nil, false, &PartError{Part: part, Err: err}
		}
		for i := range 32 {
			data[i] ^= key[i%len(key)]
		}
	}
	face, err := parseFontFace(data, index)
	if err != nil {
		return nil, false, &PartError{Part: part, Err: err}
	}
	return face, obfuscated, nil
}

// table 返回指定字体表的只读数据，缺表或越界时返回错误
// 入参: tag 四字节字体表标识
// 返回: []byte 字体表视图, error 表范围或缺失错误
func (f *fontFace) table(tag string) ([]byte, error) {
	if f == nil {
		return nil, fmt.Errorf("%w: missing font face", ErrInvalid)
	}
	table, ok := f.tables[tag]
	if !ok {
		return nil, fmt.Errorf("%w: missing font table %q", ErrInvalid, tag)
	}
	end := uint64(table.offset) + uint64(table.length)
	if end > uint64(len(f.data)) {
		return nil, fmt.Errorf("%w: font table %q exceeds input", ErrInvalid, tag)
	}
	return f.data[table.offset:end], nil
}

// validateDirectory 核对目录、表校验和、尾部填充及表范围重叠，不验证表内容或数字签名
// 返回: []fontIssue 按表标识稳定排序的封装问题
func (f *fontFace) validateDirectory() []fontIssue {
	var work uint64
	if !f.collection {
		work = uint64(len(f.data))
	}
	for _, table := range f.tables {
		if uint64(table.offset)+uint64(table.length) <= uint64(len(f.data)) {
			work += uint64(table.length)
		}
	}
	return f.validateDirectoryChecksums(newFontChecksums(f.data, work))
}

// validateDirectoryChecksums 共用同一字体资源的校验和索引，目录、范围和填充仍逐字体面核对
// 入参: checksums 当前字体资源的只读求和视图
// 返回: []fontIssue 按表标识排序的封装问题
func (f *fontFace) validateDirectoryChecksums(checksums fontChecksums) []fontIssue {
	issues := append([]fontIssue(nil), f.issues...)
	tags := make([]string, 0, len(f.tables))
	for tag := range f.tables {
		tags = append(tags, tag)
	}
	slices.Sort(tags)
	for _, tag := range tags {
		table := f.tables[tag]
		data, err := f.table(tag)
		if err != nil {
			issues = append(issues, fontIssue{table: tag, message: err.Error()})
			continue
		}
		checksum := checksums.rangeSum(int(table.offset), int(uint64(table.offset)+uint64(table.length)))
		if tag == "head" && len(data) >= 12 {
			checksum -= binary.BigEndian.Uint32(data[8:])
		}
		if checksum != table.checksum {
			issues = append(issues, fontIssue{table: tag, message: "table checksum mismatch"})
		}
		end := uint64(table.offset) + uint64(table.length)
		padded := (end + 3) &^ uint64(3)
		if padded > uint64(len(f.data)) {
			issues = append(issues, fontIssue{table: tag, message: "missing table padding"})
		} else {
			for _, value := range f.data[end:padded] {
				if value != 0 {
					issues = append(issues, fontIssue{table: tag, message: "nonzero table padding"})
					break
				}
			}
		}
	}
	slices.SortFunc(tags, func(a, b string) int {
		left, right := f.tables[a].offset, f.tables[b].offset
		if left < right {
			return -1
		}
		if left > right {
			return 1
		}
		return cmp.Compare(a, b)
	})
	end := uint64(0)
	for _, tag := range tags {
		table := f.tables[tag]
		if table.length == 0 {
			continue
		}
		if uint64(table.offset) < end {
			issues = append(issues, fontIssue{table: tag, message: "overlapping font tables"})
		}
		end = max(end, uint64(table.offset)+uint64(table.length))
	}
	if !f.collection && checksums.rangeSum(0, len(f.data)) != 0xb1b0afba {
		issues = append(issues, fontIssue{message: "font checksum adjustment mismatch"})
	}
	slices.SortStableFunc(issues, func(a, b fontIssue) int {
		if a.table < b.table {
			return -1
		}
		if a.table > b.table {
			return 1
		}
		return 0
	})
	return issues
}

// lanes 返回结束位置之前按绝对字节位置模四累加的前缀值
// 入参: end 已校验且不超过输入长度的结束位置
// 返回: [4]uint32 四路模二的三十二次方字节和
func (s fontChecksums) lanes(end int) [4]uint32 {
	block := end / fontChecksumBlock
	sum := s.prefix[block]
	for i := block * fontChecksumBlock; i < end; i++ {
		sum[i&3] += uint32(s.data[i])
	}
	return sum
}

// rangeSum 计算已校验半开区间的校验和，尾部只作逻辑补零
// 入参: start 相对完整字体部件的区间起点, end 相对完整字体部件的区间终点
// 返回: uint32 以区间起点为四字节边界的校验和
func (s fontChecksums) rangeSum(start, end int) uint32 {
	if len(s.prefix) == 0 || start/fontChecksumBlock == end/fontChecksumBlock {
		return fontChecksum(s.data[start:end])
	}
	left, right := s.lanes(start), s.lanes(end)
	var sum uint32
	for i := range 4 {
		lane := (start + i) & 3
		sum += (right[lane] - left[lane]) << uint(24-8*i)
	}
	return sum
}

// validateCreated 校验生产者字体封装和元数据，共享集合校验索引，每个字体面仅检查一次
// 入参: key 字体部件及集合索引, face 本次缓存中的只读字体面
// 返回: error 封装、元数据或格式能力错误
func (c *fontCache) validateCreated(key fontCacheKey, face *fontFace) error {
	if c.created[key] {
		return nil
	}
	if err := validateCreatedFontMetadata(face); err != nil {
		return err
	}
	checksums, reused := c.checksums[key.part]
	if !reused {
		checksums = fontChecksums{data: face.data}
	} else if face.collection && len(checksums.prefix) == 0 {
		checksums = newFontChecksums(face.data, 2*uint64(len(face.data))+1)
	}
	if issues := face.validateDirectoryChecksums(checksums); len(issues) != 0 {
		return fmt.Errorf("%w: producer font directory %s: %s", ErrInvalid, issues[0].table, issues[0].message)
	}
	if c.checksums == nil {
		c.checksums = make(map[string]fontChecksums)
	}
	if c.created == nil {
		c.created = make(map[fontCacheKey]bool)
	}
	c.checksums[key.part], c.created[key] = checksums, true
	return nil
}

// load 按字体预算加载并缓存解混淆后的只读字体访问器，优先复用Reader跨页共享LRU字体缓存并严格执行本次预算
// 入参: glyphs 已解析并绑定字体部件的字形元素
// 返回: *fontSource 只读字体访问器, error 字体或资源预算错误
func (c *fontCache) load(glyphs *Glyphs) (*fontSource, error) {
	part, err := opcPartName(glyphs.FontPart)
	if err != nil {
		return nil, err
	}
	key := fontCacheKey{strings.ToLower(part), glyphs.CollectionIndex}
	if face := c.faces[key]; face != nil {
		return face, nil
	}
	if len(c.faces) >= c.maxFaces {
		return nil, fmt.Errorf("%w: font face budget", ErrLimit)
	}
	if c.reader != nil && c.reader.fontCache != nil && c.pkg != nil && c.pkg.beforeRead == nil && c.pkg.open == nil && c.pkg.cache == nil {
		_, charged := c.data[key.part]
		limit := int64(-1)
		if !charged {
			if c.remaining < 0 {
				return nil, &PartError{Part: part, Err: fmt.Errorf("%w: font byte budget", ErrLimit)}
			}
			limit = c.remaining
		}
		source, _, loadErr := c.reader.loadCachedFontSourceMode(normalizeContext(c.ctx), part, key.index, limit, c.locked)
		if loadErr != nil {
			if problem, ok := loadErr.(*PartError); ok && strings.EqualFold(problem.Part, part) {
				return nil, loadErr
			}
			return nil, &PartError{Part: part, Err: loadErr}
		}
		if !charged {
			c.remaining -= int64(len(source.face.data))
			c.data[key.part] = source.face.data
		}
		c.faces[key] = source
		return source, nil
	}
	var face *fontFace
	if data, ok := c.data[key.part]; ok {
		face, err = parseFontFace(data, key.index)
	} else {
		var size uint64
		size, err = c.pkg.partSize(key.part)
		if err != nil {
			return nil, &PartError{Part: part, Err: err}
		}
		if c.remaining < 0 || size > uint64(c.remaining) {
			return nil, &PartError{Part: part, Err: fmt.Errorf("%w: font byte budget", ErrLimit)}
		}
		face, err = c.pkg.readFontFaceLimit(part, key.index, c.remaining)
		if err == nil {
			c.remaining -= int64(len(face.data))
			c.data[key.part] = face.data
		}
	}
	if err != nil {
		if problem, ok := err.(*PartError); ok && strings.EqualFold(problem.Part, part) {
			return nil, err
		}
		return nil, &PartError{Part: part, Err: err}
	}
	source, err := newFontSourceWithWarning(face, part, c.pkg.warning)
	if err != nil {
		return nil, &PartError{Part: part, Err: err}
	}
	c.faces[key] = source
	return source, nil
}

// replayWarnings 将本次操作经跨页共享字体缓存触发的延迟cmap非标准警告回放至本次警告回调
func (c *fontCache) replayWarnings() {
	if c == nil || c.pkg == nil || c.pkg.warning == nil {
		return
	}
	for _, src := range c.faces {
		if src != nil {
			src.replayCmapWarnings(c.pkg.warning)
		}
	}
}

// horizontal 返回指定字形的原始横向步进宽度及左侧边距
// 入参: gid 字形索引
// 返回: uint16 横向步进宽度, int16 左侧边距, error 字形范围错误
func (m *fontMetrics) horizontal(gid uint16) (advance uint16, bearing int16, err error) {
	if m == nil || gid >= m.numGlyphs {
		return 0, 0, fmt.Errorf("%w: horizontal glyph index %d", ErrInvalid, gid)
	}
	advance, bearing = fontMetricAt(m.hmtx, m.hhea.longMetrics, gid)
	return advance, bearing, nil
}

// vertical 返回指定字形的原始竖向步进高度及顶部边距，不合成缺失的vmtx
// 入参: gid 字形索引
// 返回: uint16 竖向步进高度, int16 顶部边距, error 缺表或字形范围错误
func (m *fontMetrics) vertical(gid uint16) (advance uint16, bearing int16, err error) {
	if m == nil || gid >= m.numGlyphs || m.vhea == nil {
		return 0, 0, fmt.Errorf("%w: missing vertical metrics or invalid glyph index %d", ErrInvalid, gid)
	}
	advance, bearing = fontMetricAt(m.vmtx, m.vhea.longMetrics, gid)
	return advance, bearing, nil
}

// needsGlyphYMax 判断垂直起点是否需要调用方提供字形顶部，CFF需提供实际曲线极值
// 返回: bool 是否需要字形顶部
func (m *fontMetrics) needsGlyphYMax() bool {
	return m != nil && m.vhea != nil && m.vorg == nil
}

// verticalOrigin 计算未旋转字形的竖向顶部起点
// 入参: gid 字形索引, glyphYMax 字体设计单位的字形顶部，仅needsGlyphYMax为真时使用
// 返回: Point 未缩放且未旋转的顶部起点, error 字形范围或非有限坐标错误
func (m *fontMetrics) verticalOrigin(gid uint16, glyphYMax float64) (Point, error) {
	advance, _, err := m.horizontal(gid)
	if err != nil {
		return Point{}, err
	}
	origin := Point{X: float64(advance) / 2}
	switch {
	case m.vorg != nil:
		origin.Y = float64(int16(binary.BigEndian.Uint16(m.vorg[4:])))
		count := int(binary.BigEndian.Uint16(m.vorg[6:]))
		i := sort.Search(count, func(i int) bool { return binary.BigEndian.Uint16(m.vorg[8+4*i:]) >= gid })
		if i < count && binary.BigEndian.Uint16(m.vorg[8+4*i:]) == gid {
			origin.Y = float64(int16(binary.BigEndian.Uint16(m.vorg[10+4*i:])))
		}
	case m.vhea != nil:
		_, bearing, err := m.vertical(gid)
		if err != nil {
			return Point{}, err
		}
		origin.Y = glyphYMax + float64(bearing)
	case m.os2 != nil && (m.os2.typoAscender != 0 || m.os2.typoDescender != 0):
		origin.Y = float64(m.os2.typoAscender)
	default:
		origin.Y = float64(m.hhea.ascender)
	}
	if math.IsNaN(origin.Y) || math.IsInf(origin.Y, 0) {
		return Point{}, fmt.Errorf("%w: non-finite vertical origin", ErrInvalid)
	}
	return origin, nil
}

// verticalAdvance 计算默认竖向步进高度，优先采用vmtx，否则采用非零OS/2排版上下行高度，若OS/2缺失或sTypoAscender与sTypoDescender均为零则回退hhea且不计行间距
// 入参: gid 字形索引
// 返回: uint16 字体设计单位的步进高度, error 字形范围或负步进高度错误
func (m *fontMetrics) verticalAdvance(gid uint16) (uint16, error) {
	if m == nil || gid >= m.numGlyphs {
		return 0, fmt.Errorf("%w: vertical glyph index %d", ErrInvalid, gid)
	}
	if m.vhea != nil {
		advance, _, err := m.vertical(gid)
		return advance, err
	}
	ascender, descender := int32(m.hhea.ascender), int32(m.hhea.descender)
	if m.os2 != nil && (m.os2.typoAscender != 0 || m.os2.typoDescender != 0) {
		ascender, descender = int32(m.os2.typoAscender), int32(m.os2.typoDescender)
	}
	if descender < 0 {
		descender = -descender
	}
	advance := ascender + descender
	if advance < 0 {
		return 0, fmt.Errorf("%w: negative default vertical advance", ErrInvalid)
	}
	return uint16(advance), nil
}

// placeGlyph 计算单字形的逻辑步进和仿射矩阵，不生成或修改字体轮廓
// 入参: p 待填充的定位记录, entry 原始字形条目, metrics 已校验的度量, scale 设计单位缩放, metricScale 百分之一em缩放, yMax 字形顶部查询
// 返回: error 度量、回调或数值溢出错误
func (run *glyphRun) placeGlyph(p *positionedGlyph, entry GlyphIndex, metrics *fontMetrics, scale, metricScale float64, yMax func(uint16) (float64, error)) error {
	var anchor Point
	if run.sideways {
		var top float64
		if metrics.needsGlyphYMax() {
			if yMax == nil {
				return fmt.Errorf("%w: sideways glyph bounds are unavailable", ErrUnsupported)
			}
			var err error
			top, err = yMax(p.gid)
			if err != nil {
				return fmt.Errorf("glyph bounds: %w", err)
			}
		}
		var err error
		anchor, err = metrics.verticalOrigin(p.gid, top)
		if err != nil {
			return err
		}
		p.verticalOrigin = Point{X: anchor.X * scale, Y: anchor.Y * scale}
	} else if run.rtl {
		width, _, err := metrics.horizontal(p.gid)
		if err != nil {
			return err
		}
		anchor.X = float64(width)
	}
	if entry.HasAdvanceWidth {
		p.advance = entry.AdvanceWidth * metricScale
	} else {
		var advance uint16
		var err error
		if run.sideways {
			advance, err = metrics.verticalAdvance(p.gid)
		} else {
			advance, _, err = metrics.horizontal(p.gid)
		}
		if err != nil {
			return err
		}
		p.advance = float64(advance) * scale
		if run.bold {
			p.advance += 2 * metricScale
		}
	}
	shear := 0.0
	if run.italic {
		shear = math.Tan(math.Pi / 9)
	}
	m := Matrix{A: scale, C: scale * shear, D: -scale}
	if run.sideways {
		m = Matrix{A: scale * shear, B: -scale, C: -scale}
	}
	m.E = p.origin.X - (m.A*anchor.X + m.C*anchor.Y)
	m.F = p.origin.Y - (m.B*anchor.X + m.D*anchor.Y)
	if !(finite6(p.advance, p.verticalOrigin.X, p.verticalOrigin.Y, m.A, m.B, m.C) && finite3(m.D, m.E, m.F)) {
		return fmt.Errorf("%w: glyph transform or advance overflow", ErrInvalid)
	}
	p.matrix = m
	return nil
}

// charge 在每个读取、节点或字形选择步骤前检查累计工作上限和取消信号
// 入参: count 本次工作量
// 返回: error 工作预算或取消错误
func (c *fontUsageCollector) charge(count int) error {
	if err := checkContext(c.context); err != nil {
		return err
	}
	if count > c.work {
		return fmt.Errorf("%w: font usage work budget", ErrLimit)
	}
	c.work -= count
	return nil
}

// element 校验Glyphs原始属性并汇总字形，不过滤兼容分支或不可见内容
// 入参: part 标记所属部件, node 原始节点
// 返回: error 未理解标记或字形选择错误
func (c *fontUsageCollector) element(part string, node *xmlElement) error {
	namespace := formatNamespace(c.reader.format)
	if node.Name != (xml.Name{Space: namespace, Local: "Glyphs"}) {
		return nil
	}
	keyNS := namespace + "/resourcedictionary-key"
	for _, attr := range node.Attr {
		if attr.Name.Space != "" && attr.Name.Space != xmlnsNamespace && attr.Name.Space != namespace && attr.Name.Space != keyNS && attr.Name.Space != mcNamespace && attr.Name.Space != xmlNamespace {
			return fmt.Errorf("%w: ignorable extension attribute %s", ErrUnsupported, attr.Name.Local)
		}
	}
	value := *node
	value.Children = nil
	value.Attr = slices.DeleteFunc(slices.Clone(node.Attr), func(attr xml.Attr) bool { return attr.Name.Space == mcNamespace })
	attrs, err := visualAttributes(&value, c.reader.format)
	if err != nil {
		return err
	}
	if err := validateGlyphAttributes(attrs, c.reader.format); err != nil {
		return err
	}
	uri, face, present, err := ParseFontURI(strings.Trim(attrs["FontUri"], " \t\r\n"))
	if err != nil {
		return err
	}
	fontPart, err := resolvePart(part, uri)
	if err != nil {
		return err
	}
	unescaped, err := UnescapeUnicodeString(attrs["UnicodeString"])
	if err != nil {
		return err
	}
	glyphs := NewGlyphs("", 0, unescaped)
	glyphs.FontPart, glyphs.CollectionIndex, glyphs.HasCollectionIndex = fontPart, face, present
	glyphs.FontRenderingEmSize, _ = xmlNumber(attrs["FontRenderingEmSize"])
	glyphs.Indices, _ = ParseGlyphIndices(attrs["Indices"])
	count, err := glyphRunCount(glyphs, c.work)
	if err != nil {
		return err
	}
	font, err := c.fonts.load(glyphs)
	if err != nil {
		return err
	}
	key := fontCacheKey{part: strings.ToLower(fontPart), index: face}
	indices := c.usage[key]
	if indices == nil {
		indices = map[uint16]bool{0: true}
		c.usage[key] = indices
	}
	if err := c.charge(count); err != nil {
		return err
	}
	return walkGlyphRun(glyphs, func(entry GlyphIndex, character rune, start, end, cluster int) error {
		if err := checkContext(c.context); err != nil {
			return err
		}
		gid, err := glyphRunIndex(entry, character, font.metrics.numGlyphs, font.glyphIndex)
		if err != nil {
			return err
		}
		indices[gid] = true
		if c.implicit != nil && !entry.HasIndex && gid != 0 {
			if c.implicit[key] == nil {
				c.implicit[key] = make(map[rune]uint16)
			}
			c.implicit[key][character] = gid
		}
		return nil
	})
}

// visit 在单遍XML词元遍历中同步执行MCE作用域追踪、AlternateContent结构校验与属性合法性检验
// 入参: token 当前XML词元, node 当前元素节点
// 返回: bool 是否跳过Glyphs收集, error MCE结构、属性或未支持命名空间错误
func (m *fontUsageMCEChecker) visit(token xml.Token, node *xmlElement) (bool, error) {
	if _, end := token.(xml.EndElement); end {
		if m.tracker.ignoredDepth == 0 && len(m.alts) != 0 {
			top := &m.alts[len(m.alts)-1]
			if m.depth == top.depth {
				choices, isRoot, rootElements := top.choices, top.isRoot, top.rootElements
				m.alts = m.alts[:len(m.alts)-1]
				m.depth--
				_, _, err := m.tracker.visit(token, node)
				if err != nil {
					return false, err
				}
				if choices == 0 {
					return false, fmt.Errorf("%w: AlternateContent requires a Choice", ErrInvalid)
				}
				if isRoot && rootElements != 1 {
					return false, fmt.Errorf("%w: AlternateContent root must expand to one element", ErrInvalid)
				}
				return true, nil
			}
			if len(top.contentDepths) != 0 && m.depth == top.contentDepths[len(top.contentDepths)-1] {
				top.contentDepths = top.contentDepths[:len(top.contentDepths)-1]
			}
			if top.branchActive && len(top.branchDepths) != 0 && m.depth == top.branchDepths[len(top.branchDepths)-1] {
				top.branchDepths = top.branchDepths[:len(top.branchDepths)-1]
				if len(top.branchDepths) == 0 {
					top.branchActive = false
				}
			}
		}
		m.depth--
		_, _, err := m.tracker.visit(token, node)
		return true, err
	}
	if data, ok := token.(xml.CharData); ok {
		if m.tracker.ignoredDepth == 0 && len(m.alts) != 0 {
			top := &m.alts[len(m.alts)-1]
			if m.depth == top.contentDepths[len(top.contentDepths)-1] && len(compatibilityWords(string(data))) != 0 {
				return false, fmt.Errorf("%w: text directly inside AlternateContent", ErrInvalid)
			}
		}
		_, _, err := m.tracker.visit(token, node)
		return true, err
	}
	if _, start := token.(xml.StartElement); !start {
		_, _, err := m.tracker.visit(token, node)
		return true, err
	}
	parentDepth := m.depth
	wasIgnored := m.tracker.ignoredDepth > 0
	skip, scope, err := m.tracker.visit(token, node)
	if err != nil {
		return false, err
	}
	m.depth++
	if wasIgnored {
		return skip, nil
	}
	if m.depth == 1 && node.Name != (xml.Name{Space: mcNamespace, Local: "AlternateContent"}) && skip {
		return false, fmt.Errorf("%w: root element removed by MCE", ErrInvalid)
	}
	if len(m.alts) != 0 {
		top := &m.alts[len(m.alts)-1]
		if parentDepth == top.contentDepths[len(top.contentDepths)-1] {
			if node.Name.Space == mcNamespace && (node.Name.Local == "Choice" || node.Name.Local == "Fallback") {
				if top.fallbackSeen {
					return false, fmt.Errorf("%w: misplaced %s inside AlternateContent", ErrInvalid, node.Name.Local)
				}
				if err := compatibilityNoXMLContext(node); err != nil {
					return false, err
				}
				if err := m.tracker.processor.validateAttributes(node, scope, true); err != nil {
					return false, err
				}
				if node.Name.Local == "Choice" {
					top.choices++
				} else {
					top.fallbackSeen = true
				}
				if top.isRoot && !top.selected {
					top.selected = true
					top.branchActive = true
					top.branchDepths = []int{m.depth}
				}
				return true, nil
			}
			if skip && m.tracker.ignoredDepth == 0 {
				top.contentDepths = append(top.contentDepths, m.depth)
				return true, nil
			}
			return false, fmt.Errorf("%w: unexpected child %s inside AlternateContent", ErrInvalid, node.Name.Local)
		}
		if top.isRoot && top.branchActive && parentDepth == top.branchDepths[len(top.branchDepths)-1] {
			if skip && m.tracker.ignoredDepth == 0 {
				top.branchDepths = append(top.branchDepths, m.depth)
			} else if !skip {
				top.rootElements++
			}
		}
	}
	if node.Name.Space == mcNamespace {
		if node.Name.Local != "AlternateContent" {
			return false, fmt.Errorf("%w: unexpected MCE element %s", ErrInvalid, node.Name.Local)
		}
		if err := compatibilityNoXMLContext(node); err != nil {
			return false, err
		}
		if err := m.tracker.processor.validateAttributes(node, scope, true); err != nil {
			return false, err
		}
		m.alts = append(m.alts, fontUsageAltState{depth: m.depth, contentDepths: []int{m.depth}, isRoot: m.depth == 1})
		return true, nil
	}
	if !skip {
		if err := m.tracker.processor.validateAttributes(node, scope, false); err != nil {
			return false, err
		}
	}
	return skip, nil
}

// resolveGlyphRun 结合字形顶部缓存与取消检查解算Glyphs排布，纯位图字体按位图度量回退，其余不支持轮廓yMax时回退零值
// 入参: ctx 取消Context, glyphs 字形元素
// 返回: *glyphRun 已排布字形序列, error 解算或取消错误
func (s *fontSource) resolveGlyphRun(ctx context.Context, glyphs *Glyphs) (*glyphRun, error) {
	yMaxCache := make(map[uint16]float64)
	yMax := func(gid uint16) (float64, error) {
		if v, ok := yMaxCache[gid]; ok {
			return v, nil
		}
		v, err := s.glyphYMax(gid)
		if err != nil {
			if errors.Is(err, ErrUnsupported) {
				if s.face != nil && s.face.tables["EBLC"] != (fontTable{}) {
					if bv, bErr := s.bitmapGlyphYMax(gid); bErr == nil {
						yMaxCache[gid] = bv
						return bv, nil
					} else if !errors.Is(bErr, ErrUnsupported) {
						return 0, bErr
					}
				}
				yMaxCache[gid] = 0
				return 0, nil
			}
			return 0, err
		}
		yMaxCache[gid] = v
		return v, nil
	}
	return resolveGlyphRunWithStep(glyphs, s.metrics, s.glyphIndex, yMax, fontGlyphClusterMax, func() error { return checkContext(ctx) })
}

// value 查找字典最后一次声明的指定操作符，不改变原始条目
// 入参: operator 操作符编码，双字节操作符以前缀0x0c00表示
// 返回: []cffOperand 操作数, bool 是否存在
func (d cffDict) value(operator uint16) ([]cffOperand, bool) {
	for i := len(d) - 1; i >= 0; i-- {
		if d[i].operator == operator {
			return d[i].operands, true
		}
	}
	return nil, false
}

// glyph 反查SID或CID对应的字形，标识零对应隐式.notdef
// 入参: value 字符串标识或CID
// 返回: uint16 字形编号, bool 标识是否存在
func (charset *cffCharset) glyph(value uint16) (uint16, bool) {
	if charset == nil {
		return 0, false
	}
	gid, ok := charset.byValue[value]
	return gid, ok
}

// spend 扣减共享Type2执行内核的预算计数
// 入参: count 执行单元数量
// 返回: error 预算或取消错误
func (e *cffType2Engine) spend(count int) error {
	if e.callbacks.spend != nil {
		return e.callbacks.spend(count)
	}
	return nil
}

// push 将有限数及其源码位置元数据压入规范限定的48项参数栈
// 入参: value 数值, meta 操作数字面来源元数据
// 返回: error 栈上限或非有限数值错误
func (e *cffType2Engine) push(value float64, meta cffType2OperandMeta) error {
	if !finite1(value) {
		return fmt.Errorf("%w: non-finite Type2 arithmetic", ErrInvalid)
	}
	if e.n == len(e.stack) {
		return fmt.Errorf("%w: Type2 operand stack", ErrLimit)
	}
	e.stack[e.n] = value
	e.meta[e.n] = meta
	e.n++
	return nil
}

// consumeWidth 在第一个允许携带宽度的清栈操作处提取可选宽度增量
// 入参: op 操作符编号，0表示转义dotsection
// 返回: error 宽度回调错误
func (e *cffType2Engine) consumeWidth(op byte) error {
	if e.widthSeen {
		return nil
	}
	e.widthSeen = true
	present := false
	switch op {
	case 0:
		present = e.n == 1
	case 1, 3, 18, 23, 19, 20:
		present = e.n%2 == 1
	case 4, 22:
		present = e.n == 2
	case 21:
		present = e.n == 3
	case 14:
		present = e.n == 1 || e.n == 5
	}
	if present {
		delta := e.stack[0]
		copy(e.stack[:], e.stack[1:e.n])
		copy(e.meta[:], e.meta[1:e.n])
		e.n--
		if e.callbacks.onWidth != nil {
			if err := e.callbacks.onWidth(delta); err != nil {
				return err
			}
		}
	}
	return nil
}

// hint 处理有序stem声明及掩码字节，允许hstem或vstem与hintmask或cntrmask组合
// 入参: op 提示操作符, data 紧随操作符的字节
// 返回: int 掩码字节数, error 提示结构或限制错误
func (e *cffType2Engine) hint(op byte, data []byte) (int, error) {
	if err := e.consumeWidth(op); err != nil {
		return 0, err
	}
	stage := 0
	switch op {
	case 1:
		stage = 1
	case 18:
		stage = 2
	case 3:
		stage = 3
	case 23:
		stage = 4
	case 20:
		stage = 5
	case 19:
		stage = 6
	}
	mask := op == 19 || op == 20
	if e.n%2 != 0 || !mask && (e.n == 0 || e.stage > stage) || mask && e.n != 0 && e.stage >= 5 || op == 20 && e.stage > 5 {
		return 0, type2Arguments(op)
	}
	e.stems += e.n / 2
	e.n = 0
	if e.stems > 96 {
		return 0, fmt.Errorf("%w: Type2 stem count", ErrLimit)
	}
	e.stage = max(e.stage, stage)
	if !mask {
		return 0, nil
	}
	count := (e.stems + 7) / 8
	if count == 0 || len(data) < count {
		return 0, fmt.Errorf("%w: Type2 mask without stems or truncated mask", ErrInvalid)
	}
	if e.strictHints {
		if unused := (8 - e.stems%8) % 8; data[count-1]&byte((1<<unused)-1) != 0 {
			return 0, fmt.Errorf("%w: nonzero Type2 mask padding", ErrInvalid)
		}
	}
	if err := e.spend(count); err != nil {
		return 0, err
	}
	return count, nil
}

// escape 执行Type2转义算术、逻辑、栈、存储、dotsection及flex操作
// 入参: op 转义操作符编号
// 返回: error 操作数、能力或限制错误
func (e *cffType2Engine) escape(op byte) error {
	if op >= 34 && op <= 37 {
		args := e.stack[:e.n]
		e.n = 0
		e.stage = 7
		if e.callbacks.onFlex != nil {
			return e.callbacks.onFlex(op, args)
		}
		return nil
	}
	if op == 0 {
		if err := e.consumeWidth(0); err != nil {
			return err
		}
		args := e.stack[:e.n]
		e.n = 0
		if len(args) != 0 {
			return type2Arguments(op)
		}
		return nil
	}
	if op == 23 {
		e.randomUsed = true
		x := e.randomState
		x ^= x << 13
		x ^= x >> 17
		x ^= x << 5
		e.randomState = x
		return e.push((float64(x)+1)/4294967296, cffType2OperandMeta{})
	}
	need := 0
	switch op {
	case 5, 9, 14, 18, 21, 26, 27, 29:
		need = 1
	case 3, 4, 10, 11, 12, 15, 20, 24, 28, 30:
		need = 2
	case 22:
		need = 4
	default:
		return fmt.Errorf("%w: undefined Type2 escaped operator %d", ErrUnsupported, op)
	}
	if e.n < need {
		return type2Arguments(op)
	}
	a := e.stack[e.n-need : e.n]
	m := e.meta[e.n-need : e.n]
	switch op {
	case 27:
		return e.push(a[0], m[0])
	case 28:
		a[0], a[1] = a[1], a[0]
		m[0], m[1] = m[1], m[0]
		return nil
	case 29:
		index := a[0]
		e.n--
		if !finite1(index) || math.Trunc(index) != index {
			return type2Arguments(op)
		}
		index = max(index, 0)
		if !type2Integer(index, 0, e.n-1) {
			return type2Arguments(op)
		}
		slot := e.n - 1 - int(index)
		return e.push(e.stack[slot], e.meta[slot])
	case 30:
		count, shift := a[0], a[1]
		e.n -= 2
		if !type2Integer(count, 0, e.n) || math.Trunc(shift) != shift {
			return type2Arguments(op)
		}
		if count != 0 {
			n := int(count)
			j := int(math.Mod(shift, count))
			if j < 0 {
				j += n
			}
			var copyStack [48]float64
			var copyMeta [48]cffType2OperandMeta
			copy(copyStack[:], e.stack[e.n-n:e.n])
			copy(copyMeta[:], e.meta[e.n-n:e.n])
			for i := 0; i < n; i++ {
				e.stack[e.n-n+(i+j)%n] = copyStack[i]
				e.meta[e.n-n+(i+j)%n] = copyMeta[i]
			}
		}
		return nil
	}
	e.n -= need
	value := 0.0
	var outMeta cffType2OperandMeta
	switch op {
	case 3:
		if a[0] != 0 && a[1] != 0 {
			value = 1
		}
	case 4:
		if a[0] != 0 || a[1] != 0 {
			value = 1
		}
	case 5:
		if a[0] == 0 {
			value = 1
		}
	case 9:
		value = math.Abs(a[0])
	case 10:
		value = a[0] + a[1]
	case 11:
		value = a[0] - a[1]
	case 12:
		value = a[0] / a[1]
	case 14:
		value = -a[0]
	case 15:
		if a[0] == a[1] {
			value = 1
		}
	case 18:
		return nil
	case 20:
		if !type2Integer(a[1], 0, 31) {
			return type2Arguments(op)
		}
		index := uint32(a[1])
		e.transient[index] = a[0]
		e.transientMeta[index] = m[0]
		e.initialized |= 1 << index
		return nil
	case 21:
		if !type2Integer(a[0], 0, 31) || e.initialized&(1<<uint32(a[0])) == 0 {
			return fmt.Errorf("%w: Type2 uninitialized or invalid transient index", ErrInvalid)
		}
		idx := uint32(a[0])
		value = e.transient[idx]
		outMeta = e.transientMeta[idx]
	case 22:
		value, outMeta = a[1], m[1]
		if a[2] <= a[3] {
			value, outMeta = a[0], m[0]
		}
	case 24:
		value = a[0] * a[1]
	case 26:
		value = math.Sqrt(a[0])
	}
	return e.push(value, outMeta)
}

// execute 执行一段Type2 charstring或子程序，endchar终止整个字形而return仅返回当前调用
// 入参: data 当前字节码, progTag 当前程序标识供调用点元数据透传, depth 子程序嵌套层数
// 返回: bool 是否已执行endchar, error 执行错误
func (e *cffType2Engine) execute(data []byte, progTag uint64, depth int) (bool, error) {
	if len(data) > 65535 || depth > 10 {
		return false, fmt.Errorf("%w: Type2 charstring length or subroutine depth", ErrLimit)
	}
	for pc := 0; pc < len(data); {
		if err := e.spend(1); err != nil {
			return false, err
		}
		start := pc
		op := data[pc]
		pc++
		if op >= 32 || op == 28 {
			value, consumed, err := type2Number(op, data[pc:])
			if err != nil {
				return false, err
			}
			pc += consumed
			if err := e.push(value, cffType2OperandMeta{tag: progTag, start: start, end: pc, literal: true}); err != nil {
				return false, err
			}
			continue
		}
		switch op {
		case 10, 29:
			if e.n == 0 {
				return false, type2Arguments(op)
			}
			e.n--
			isGlobal := op == 29
			subr := e.localSubr
			if isGlobal {
				subr = e.globalSubr
			}
			operand := e.stack[e.n]
			meta := e.meta[e.n]
			index := operand + float64(cffType2SubrBias(len(subr)))
			if math.Trunc(operand) != operand || !type2Integer(index, 0, len(subr)-1) {
				return false, fmt.Errorf("%w: Type2 subroutine index", ErrInvalid)
			}
			subrIndex := int(index)
			childTag := progTag
			if e.callbacks.onCallSubr != nil {
				var err error
				childTag, err = e.callbacks.onCallSubr(isGlobal, subrIndex, meta)
				if err != nil {
					return false, err
				}
			}
			ended, err := e.execute(subr[subrIndex], childTag, depth+1)
			if err != nil {
				return false, err
			}
			if ended {
				return true, nil
			}
		case 11:
			if depth == 0 {
				return false, fmt.Errorf("%w: Type2 misplaced return", ErrInvalid)
			}
			return false, nil
		case 12:
			if pc == len(data) {
				return false, fmt.Errorf("%w: truncated Type2 escape", ErrInvalid)
			}
			escape := data[pc]
			pc++
			if err := e.escape(escape); err != nil {
				return false, err
			}
		case 14:
			if err := e.consumeWidth(op); err != nil {
				return false, err
			}
			args := e.stack[:e.n]
			e.n = 0
			if e.callbacks.onEndChar != nil {
				if err := e.callbacks.onEndChar(args); err != nil {
					return false, err
				}
			}
			return true, nil
		case 1, 3, 18, 23, 19, 20:
			consumed, err := e.hint(op, data[pc:])
			if err != nil {
				return false, err
			}
			pc += consumed
		case 4, 5, 6, 7, 8, 21, 22, 24, 25, 26, 27, 30, 31:
			if op == 4 || op == 21 || op == 22 {
				if err := e.consumeWidth(op); err != nil {
					return false, err
				}
			}
			args := e.stack[:e.n]
			e.n = 0
			e.stage = 7
			if e.callbacks.onPath != nil {
				if err := e.callbacks.onPath(op, args); err != nil {
					return false, err
				}
			}
		default:
			return false, fmt.Errorf("%w: undefined Type2 operator %d", ErrUnsupported, op)
		}
	}
	return false, fmt.Errorf("%w: unterminated Type2 program", ErrInvalid)
}

// spend 在执行或读取掩码前扣减共享预算
// 入参: count 执行单元数量
// 返回: error 预算耗尽错误
func (p *type2Interpreter) spend(count int) error {
	if err := checkContext(p.context.context); err != nil {
		return err
	}
	if count > p.remaining {
		return fmt.Errorf("%w: Type2 operation budget", ErrLimit)
	}
	if p.context.work != nil {
		if count > *p.context.work {
			return fmt.Errorf("%w: Type2 cumulative operation budget", ErrLimit)
		}
		*p.context.work -= count
	}
	p.remaining -= count
	return nil
}

// setWidth 记录首处提取到的字形宽度增量并检查有限性
// 入参: delta 相对于nominalWidthX的增量
// 返回: error 非有限宽度错误
func (p *type2Interpreter) setWidth(delta float64) error {
	p.glyph.width = p.context.nominalWidth + delta
	if !finite1(p.glyph.width) {
		return fmt.Errorf("%w: non-finite Type2 width", ErrInvalid)
	}
	return nil
}

// endChar 校验endchar剩余操作数并记录可选StandardEncoding组合字形信息
// 入参: a 清栈后的endchar操作数
// 返回: error 参数数量或seac字符码错误
func (p *type2Interpreter) endChar(a []float64) error {
	if len(a) != 0 && len(a) != 4 {
		return type2Arguments(14)
	}
	if len(a) == 4 {
		if !type2Integer(a[2], 0, 255) || !type2Integer(a[3], 0, 255) {
			return fmt.Errorf("%w: Type2 seac character code", ErrInvalid)
		}
		p.glyph.seac = &type2Seac{offset: Point{a[0], a[1]}, base: uint8(a[2]), accent: uint8(a[3])}
	}
	return nil
}

// move 创建自动闭合的非零填充子路径，后续移动仍相对于上一实际终点
// 入参: dx 横向增量, dy 纵向增量
// 返回: error 坐标、预算或取消错误
func (p *type2Interpreter) move(dx, dy float64) error {
	p.point.X += dx
	p.point.Y += dy
	if !finite2(p.point.X, p.point.Y) {
		return fmt.Errorf("%w: non-finite Type2 point", ErrInvalid)
	}
	if p.context.geometryStep != nil {
		if err := p.context.geometryStep(0); err != nil {
			return err
		}
	}
	p.glyph.geometry.Figures = append(p.glyph.geometry.Figures, GeometryFigure{StartPoint: p.point, IsClosed: true, IsFilled: true})
	return nil
}

// line 追加使用绝对终点保存的相对直线
// 入参: dx 横向增量, dy 纵向增量
// 返回: error 路径、坐标、预算或取消错误
func (p *type2Interpreter) line(dx, dy float64) error {
	if len(p.glyph.geometry.Figures) == 0 {
		return fmt.Errorf("%w: Type2 line before moveto", ErrInvalid)
	}
	p.point.X += dx
	p.point.Y += dy
	if !finite2(p.point.X, p.point.Y) {
		return fmt.Errorf("%w: non-finite Type2 line", ErrInvalid)
	}
	if p.context.geometryStep != nil {
		if err := p.context.geometryStep(1); err != nil {
			return err
		}
	}
	f := &p.glyph.geometry.Figures[len(p.glyph.geometry.Figures)-1]
	f.Segments = append(f.Segments, GeometrySegment{Kind: GeometryLine, Point: p.point, IsStroked: true})
	return nil
}

// curve 将连续相对增量转换为绝对三次曲线控制点及终点
// 入参: dx1 第一横向增量, dy1 第一纵向增量, dx2 第二横向增量, dy2 第二纵向增量, dx3 终点横向增量, dy3 终点纵向增量
// 返回: error 路径、坐标、预算或取消错误
func (p *type2Interpreter) curve(dx1, dy1, dx2, dy2, dx3, dy3 float64) error {
	if len(p.glyph.geometry.Figures) == 0 {
		return fmt.Errorf("%w: Type2 curve before moveto", ErrInvalid)
	}
	a := Point{p.point.X + dx1, p.point.Y + dy1}
	b := Point{a.X + dx2, a.Y + dy2}
	p.point = Point{b.X + dx3, b.Y + dy3}
	if !finite6(a.X, a.Y, b.X, b.Y, p.point.X, p.point.Y) {
		return fmt.Errorf("%w: non-finite Type2 curve", ErrInvalid)
	}
	if p.context.geometryStep != nil {
		if err := p.context.geometryStep(1); err != nil {
			return err
		}
	}
	f := &p.glyph.geometry.Figures[len(p.glyph.geometry.Figures)-1]
	f.Segments = append(f.Segments, GeometrySegment{Kind: GeometryCubic, Control1: a, Control2: b, Point: p.point, IsStroked: true})
	return nil
}

// path 执行全部单字节路径命令并消费已清栈操作数
// 入参: op 路径操作符, a 路径操作数列表
// 返回: error 参数、路径或坐标错误
func (p *type2Interpreter) path(op byte, a []float64) error {
	if op != 4 && op != 21 && op != 22 && len(p.glyph.geometry.Figures) == 0 {
		return type2Arguments(op)
	}
	n := len(a)
	switch op {
	case 4, 22:
		if n != 1 {
			return type2Arguments(op)
		}
		if op == 4 {
			return p.move(0, a[0])
		}
		return p.move(a[0], 0)
	case 21:
		if n != 2 {
			return type2Arguments(op)
		}
		return p.move(a[0], a[1])
	case 5:
		if n < 2 || n%2 != 0 {
			return type2Arguments(op)
		}
		for i := 0; i < n; i += 2 {
			if err := p.line(a[i], a[i+1]); err != nil {
				return err
			}
		}
	case 6, 7:
		if n == 0 {
			return type2Arguments(op)
		}
		for i, value := range a {
			dx, dy := value, 0.0
			if (i%2 == 0) == (op == 7) {
				dx, dy = 0, value
			}
			if err := p.line(dx, dy); err != nil {
				return err
			}
		}
	case 8, 24:
		curves := n
		if op == 24 {
			curves -= 2
		}
		if curves < 6 || curves%6 != 0 {
			return type2Arguments(op)
		}
		for i := 0; i < curves; i += 6 {
			if err := p.curve(a[i], a[i+1], a[i+2], a[i+3], a[i+4], a[i+5]); err != nil {
				return err
			}
		}
		if op == 24 {
			return p.line(a[n-2], a[n-1])
		}
	case 25:
		if n < 8 || (n-6)%2 != 0 {
			return type2Arguments(op)
		}
		for i := 0; i < n-6; i += 2 {
			if err := p.line(a[i], a[i+1]); err != nil {
				return err
			}
		}
		return p.curve(a[n-6], a[n-5], a[n-4], a[n-3], a[n-2], a[n-1])
	case 26, 27, 30, 31:
		if n < 4 || n%4 > 1 {
			return type2Arguments(op)
		}
		odd := 0.0
		if (op == 26 || op == 27) && n%4 == 1 {
			odd, a = a[0], a[1:]
		}
		horizontal := op == 27 || op == 31
		for len(a) >= 4 {
			var dx1, dy1, dx3, dy3 float64
			if op == 26 || op == 27 {
				dx1, dy1, dx3, dy3 = odd, a[0], 0, a[3]
				if horizontal {
					dx1, dy1, dx3, dy3 = a[0], odd, a[3], 0
				}
				odd = 0
			} else {
				if horizontal {
					dx1, dy3 = a[0], a[3]
					if len(a) == 5 {
						dx3 = a[4]
					}
				} else {
					dy1, dx3 = a[0], a[3]
					if len(a) == 5 {
						dy3 = a[4]
					}
				}
				horizontal = !horizontal
			}
			if err := p.curve(dx1, dy1, a[1], a[2], dx3, dy3); err != nil {
				return err
			}
			a = a[4:]
		}
	}
	return nil
}

// flex 将四种flex命令展开为两条原始三次曲线，不应用设备像素拉直提示
// 入参: op 转义操作符编号, a flex操作数列表
// 返回: error 参数或路径错误
func (p *type2Interpreter) flex(op byte, a []float64) error {
	var d [12]float64
	switch op {
	case 34:
		if len(a) != 7 {
			return type2Arguments(op)
		}
		d = [12]float64{a[0], 0, a[1], a[2], a[3], 0, a[4], 0, a[5], -a[2], a[6], 0}
	case 35:
		if len(a) != 13 {
			return type2Arguments(op)
		}
		copy(d[:], a[:12])
	case 36:
		if len(a) != 9 {
			return type2Arguments(op)
		}
		d = [12]float64{a[0], a[1], a[2], a[3], a[4], 0, a[5], 0, a[6], a[7], a[8], -(a[1] + a[3] + a[7])}
	case 37:
		if len(a) != 11 {
			return type2Arguments(op)
		}
		copy(d[:10], a[:10])
		dx, dy := a[0]+a[2]+a[4]+a[6]+a[8], a[1]+a[3]+a[5]+a[7]+a[9]
		if math.Abs(dx) > math.Abs(dy) {
			d[10], d[11] = a[10], -dy
		} else {
			d[10], d[11] = -dx, a[10]
		}
	}
	if err := p.curve(d[0], d[1], d[2], d[3], d[4], d[5]); err != nil {
		return err
	}
	return p.curve(d[6], d[7], d[8], d[9], d[10], d[11])
}

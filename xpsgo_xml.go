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
	"bufio"
	"bytes"
	"cmp"
	"context"
	"encoding/binary"
	"encoding/xml"
	"errors"
	"fmt"
	"io"
	"maps"
	"math"
	"math/bits"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync"
	"unicode"
	"unicode/utf16"
	"unicode/utf8"
	"unsafe"
)

// xpsNamespace 等常量定义XPS、OpenXPS、XML及标记兼容性命名空间与专用媒体类型
const (
	xpsNamespace                = "http://schemas.microsoft.com/xps/2005/06"
	xpsKeyNamespace             = xpsNamespace + "/resourcedictionary-key"
	openXPSNamespace            = "http://schemas.openxps.org/oxps/v1.0"
	openXPSKeyNamespace         = openXPSNamespace + "/resourcedictionary-key"
	xmlNamespace                = "http://www.w3.org/XML/1998/namespace"
	xmlnsNamespace              = "http://www.w3.org/2000/xmlns/"
	mcNamespace                 = "http://schemas.openxmlformats.org/markup-compatibility/2006"
	xpsSignatureDefinitionsType = "application/xml"
	xmlSWARLo01                 = uint64(0x0101010101010101)
	xmlSWARLo20                 = uint64(0x2020202020202020)
	xmlSWARHi80                 = uint64(0x8080808080808080)
	flatXMLMaxPoolBytes         = 8 << 20
	flatAttrInDecodeBuf         = uint32(1 << 0)
	flatAttrIsXMLNS             = uint32(1 << 1)
	flatAttrDefaultXMLNS        = uint32(1 << 2)
	flatNodeHasText             = uint32(1 << 0)
	flatNodeTextInDecodeBuf     = uint32(1 << 1)
	fastXMLStreamBufSize        = 64 << 10
)

// flatNSEmpty 等常量定义无指针扁平XML表的编译期静态命名空间URI编号
const (
	flatNSEmpty uint16 = iota
	flatNSXPS
	flatNSOpenXPS
	flatNSXPSKey
	flatNSOpenXPSKey
	flatNSXML
	flatNSXMLNS
	flatNSMC
	flatNSOPCRels
	flatNSOPCTypes
	flatNSDynamicBase
)

// flatNameEmpty 等常量定义无指针扁平XML表的编译期高频元素名与属性名编号
const (
	flatNameEmpty uint16 = iota
	flatNameFixedPage
	flatNameCanvas
	flatNamePath
	flatNameGlyphs
	flatNameSolidColorBrush
	flatNameImageBrush
	flatNameLinearGradientBrush
	flatNameRadialGradientBrush
	flatNameVisualBrush
	flatNameGradientStop
	flatNameMatrixTransform
	flatNamePathGeometry
	flatNamePathFigure
	flatNamePolyLineSegment
	flatNamePolyBezierSegment
	flatNamePolyQuadraticBezierSegment
	flatNameArcSegment
	flatNameResourceDictionary
	flatNameFixedPageResources
	flatNameCanvasResources
	flatNameCanvasRenderTransform
	flatNameCanvasClip
	flatNameCanvasOpacityMask
	flatNamePathData
	flatNamePathFill
	flatNamePathStroke
	flatNamePathClip
	flatNamePathRenderTransform
	flatNamePathOpacityMask
	flatNameGlyphsFill
	flatNameGlyphsClip
	flatNameGlyphsRenderTransform
	flatNameGlyphsOpacityMask
	flatNameFixedDocumentSequence
	flatNameDocumentReference
	flatNameFixedDocument
	flatNamePageContent
	flatNamePageContentLinkTargets
	flatNameLinkTarget
	flatNameRelationships
	flatNameRelationship
	flatNameTypes
	flatNameDefault
	flatNameOverride
	flatNameFontUri
	flatNameFontRenderingEmSize
	flatNameOriginX
	flatNameOriginY
	flatNameUnicodeString
	flatNameIndices
	flatNameFill
	flatNameStroke
	flatNameStrokeThickness
	flatNameStrokeDashArray
	flatNameStrokeDashOffset
	flatNameStrokeDashCap
	flatNameStrokeStartLineCap
	flatNameStrokeEndLineCap
	flatNameStrokeLineJoin
	flatNameStrokeMiterLimit
	flatNameData
	flatNameClip
	flatNameRenderTransform
	flatNameOpacity
	flatNameOpacityMask
	flatNameName
	flatNameBidiLevel
	flatNameIsSideways
	flatNameStyleSimulations
	flatNameCaretStops
	flatNameDeviceFontName
	flatNameWidth
	flatNameHeight
	flatNameContentBox
	flatNameBleedBox
	flatNameColor
	flatNameOffset
	flatNameImageSource
	flatNameViewbox
	flatNameViewport
	flatNameViewboxUnits
	flatNameViewportUnits
	flatNameTileMode
	flatNameTransform
	flatNameMatrix
	flatNameStartPoint
	flatNameEndPoint
	flatNamePoints
	flatNamePoint
	flatNameSize
	flatNameRotationAngle
	flatNameIsLargeArc
	flatNameSweepDirection
	flatNameIsClosed
	flatNameIsFilled
	flatNameIsStroked
	flatNameFigures
	flatNameFillRule
	flatNameKey
	flatNameSource
	flatNameTarget
	flatNameTargetMode
	flatNameType
	flatNameId
	flatNameExtension
	flatNamePartName
	flatNameContentType
	flatNameXML
	flatNameXMLNS
	flatNameLang
	flatNameX
	flatNameR
	flatNameMC
	flatNameIgnorable
	flatNameFixedPageNavigateUri
	flatNameRenderOptionsEdgeMode
	flatNameAutomationPropertiesName
	flatNameAutomationPropertiesHelpText
	flatNameSnapsToDevicePixels
	flatNameColorInterpolationMode
	flatNameSpreadMethod
	flatNameCenter
	flatNameGradientOrigin
	flatNameRadiusX
	flatNameRadiusY
	flatNameMappingMode
	flatNameVisual
	flatNameDynamicBase
)

// xmlDateTimePattern 匹配XML Schema dateTime词法结构，数值范围由xmlDateValue校验
var xmlDateTimePattern = regexp.MustCompile(`^-?([0-9]{4,})-([0-9]{2})-([0-9]{2})T([0-9]{2}):([0-9]{2}):([0-9]{2})(?:\.([0-9]+))?(Z|[+-][0-9]{2}:[0-9]{2})?$`)

// xmlW3CDTFPattern 严格匹配W3CDTF六种标准日期时间粒度，不含负年份或无时间时区
var xmlW3CDTFPattern = regexp.MustCompile(`^([0-9]{4})(?:-([0-9]{2})(?:-([0-9]{2})(?:T([0-9]{2}):([0-9]{2})(?::([0-9]{2})(?:\.([0-9]+))?)?(Z|[+-][0-9]{2}:[0-9]{2}))?)?)?$`)

// canonicalLineFeeds 规范化注释和处理指令中的字面换行，不解释实体或字符引用
var canonicalLineFeeds = strings.NewReplacer("\r\n", "\n", "\r", "\n")

// emptyXMLAttrs 共享零长度非nil属性切片，保持与标准库xml.Decoder的reflect.DeepEqual完全一致且零分配
var emptyXMLAttrs = []xml.Attr{}

// fastXMLScratchPool 池化快速UTF-8 XML解析器的临时栈帧、属性暂存与实体解码缓冲
var fastXMLScratchPool sync.Pool

// flatXMLDocPool 池化全标量无指针扁平XML文档表，Reset仅截断切片长度零clear
var flatXMLDocPool sync.Pool

// xmlBufioReaderPool 池化前向XML解码器的64KiB缓冲读取器，消除每次stream/scan调用的64KiB堆分配
var xmlBufioReaderPool = sync.Pool{New: func() any { return bufio.NewReaderSize(nil, streamBufferBytes) }}

// flatStaticResourcePrefix 等字节字面量供无指针扁平XML解析器零分配检测资源引用与属性后缀
var (
	flatStaticResourcePrefix = []byte("{StaticResource")
	flatResourcesSuffix      = []byte(".Resources")
)

// flatStaticNSNames 将静态命名空间编号直接映射为编译期常量字符串
var flatStaticNSNames = [flatNSDynamicBase]string{
	flatNSEmpty:      "",
	flatNSXPS:        xpsNamespace,
	flatNSOpenXPS:    openXPSNamespace,
	flatNSXPSKey:     xpsKeyNamespace,
	flatNSOpenXPSKey: openXPSKeyNamespace,
	flatNSXML:        xmlNamespace,
	flatNSXMLNS:      xmlnsNamespace,
	flatNSMC:         mcNamespace,
	flatNSOPCRels:    opcRelsNS,
	flatNSOPCTypes:   opcTypesNS,
}

// flatStaticNameStrings 将静态名称编号直接映射为编译期常量字符串
var flatStaticNameStrings = [flatNameDynamicBase]string{
	flatNameEmpty:                        "",
	flatNameFixedPage:                    "FixedPage",
	flatNameCanvas:                       "Canvas",
	flatNamePath:                         "Path",
	flatNameGlyphs:                       "Glyphs",
	flatNameSolidColorBrush:              "SolidColorBrush",
	flatNameImageBrush:                   "ImageBrush",
	flatNameLinearGradientBrush:          "LinearGradientBrush",
	flatNameRadialGradientBrush:          "RadialGradientBrush",
	flatNameVisualBrush:                  "VisualBrush",
	flatNameGradientStop:                 "GradientStop",
	flatNameMatrixTransform:              "MatrixTransform",
	flatNamePathGeometry:                 "PathGeometry",
	flatNamePathFigure:                   "PathFigure",
	flatNamePolyLineSegment:              "PolyLineSegment",
	flatNamePolyBezierSegment:            "PolyBezierSegment",
	flatNamePolyQuadraticBezierSegment:   "PolyQuadraticBezierSegment",
	flatNameArcSegment:                   "ArcSegment",
	flatNameResourceDictionary:           "ResourceDictionary",
	flatNameFixedPageResources:           "FixedPage.Resources",
	flatNameCanvasResources:              "Canvas.Resources",
	flatNameCanvasRenderTransform:        "Canvas.RenderTransform",
	flatNameCanvasClip:                   "Canvas.Clip",
	flatNameCanvasOpacityMask:            "Canvas.OpacityMask",
	flatNamePathData:                     "Path.Data",
	flatNamePathFill:                     "Path.Fill",
	flatNamePathStroke:                   "Path.Stroke",
	flatNamePathClip:                     "Path.Clip",
	flatNamePathRenderTransform:          "Path.RenderTransform",
	flatNamePathOpacityMask:              "Path.OpacityMask",
	flatNameGlyphsFill:                   "Glyphs.Fill",
	flatNameGlyphsClip:                   "Glyphs.Clip",
	flatNameGlyphsRenderTransform:        "Glyphs.RenderTransform",
	flatNameGlyphsOpacityMask:            "Glyphs.OpacityMask",
	flatNameFixedDocumentSequence:        "FixedDocumentSequence",
	flatNameDocumentReference:            "DocumentReference",
	flatNameFixedDocument:                "FixedDocument",
	flatNamePageContent:                  "PageContent",
	flatNamePageContentLinkTargets:       "PageContent.LinkTargets",
	flatNameLinkTarget:                   "LinkTarget",
	flatNameRelationships:                "Relationships",
	flatNameRelationship:                 "Relationship",
	flatNameTypes:                        "Types",
	flatNameDefault:                      "Default",
	flatNameOverride:                     "Override",
	flatNameFontUri:                      "FontUri",
	flatNameFontRenderingEmSize:          "FontRenderingEmSize",
	flatNameOriginX:                      "OriginX",
	flatNameOriginY:                      "OriginY",
	flatNameUnicodeString:                "UnicodeString",
	flatNameIndices:                      "Indices",
	flatNameFill:                         "Fill",
	flatNameStroke:                       "Stroke",
	flatNameStrokeThickness:              "StrokeThickness",
	flatNameStrokeDashArray:              "StrokeDashArray",
	flatNameStrokeDashOffset:             "StrokeDashOffset",
	flatNameStrokeDashCap:                "StrokeDashCap",
	flatNameStrokeStartLineCap:           "StrokeStartLineCap",
	flatNameStrokeEndLineCap:             "StrokeEndLineCap",
	flatNameStrokeLineJoin:               "StrokeLineJoin",
	flatNameStrokeMiterLimit:             "StrokeMiterLimit",
	flatNameData:                         "Data",
	flatNameClip:                         "Clip",
	flatNameRenderTransform:              "RenderTransform",
	flatNameOpacity:                      "Opacity",
	flatNameOpacityMask:                  "OpacityMask",
	flatNameName:                         "Name",
	flatNameBidiLevel:                    "BidiLevel",
	flatNameIsSideways:                   "IsSideways",
	flatNameStyleSimulations:             "StyleSimulations",
	flatNameCaretStops:                   "CaretStops",
	flatNameDeviceFontName:               "DeviceFontName",
	flatNameWidth:                        "Width",
	flatNameHeight:                       "Height",
	flatNameContentBox:                   "ContentBox",
	flatNameBleedBox:                     "BleedBox",
	flatNameColor:                        "Color",
	flatNameOffset:                       "Offset",
	flatNameImageSource:                  "ImageSource",
	flatNameViewbox:                      "Viewbox",
	flatNameViewport:                     "Viewport",
	flatNameViewboxUnits:                 "ViewboxUnits",
	flatNameViewportUnits:                "ViewportUnits",
	flatNameTileMode:                     "TileMode",
	flatNameTransform:                    "Transform",
	flatNameMatrix:                       "Matrix",
	flatNameStartPoint:                   "StartPoint",
	flatNameEndPoint:                     "EndPoint",
	flatNamePoints:                       "Points",
	flatNamePoint:                        "Point",
	flatNameSize:                         "Size",
	flatNameRotationAngle:                "RotationAngle",
	flatNameIsLargeArc:                   "IsLargeArc",
	flatNameSweepDirection:               "SweepDirection",
	flatNameIsClosed:                     "IsClosed",
	flatNameIsFilled:                     "IsFilled",
	flatNameIsStroked:                    "IsStroked",
	flatNameFigures:                      "Figures",
	flatNameFillRule:                     "FillRule",
	flatNameKey:                          "Key",
	flatNameSource:                       "Source",
	flatNameTarget:                       "Target",
	flatNameTargetMode:                   "TargetMode",
	flatNameType:                         "Type",
	flatNameId:                           "Id",
	flatNameExtension:                    "Extension",
	flatNamePartName:                     "PartName",
	flatNameContentType:                  "ContentType",
	flatNameXML:                          "xml",
	flatNameXMLNS:                        "xmlns",
	flatNameLang:                         "lang",
	flatNameX:                            "x",
	flatNameR:                            "r",
	flatNameMC:                           "mc",
	flatNameIgnorable:                    "Ignorable",
	flatNameFixedPageNavigateUri:         "FixedPage.NavigateUri",
	flatNameRenderOptionsEdgeMode:        "RenderOptions.EdgeMode",
	flatNameAutomationPropertiesName:     "AutomationProperties.Name",
	flatNameAutomationPropertiesHelpText: "AutomationProperties.HelpText",
	flatNameSnapsToDevicePixels:          "SnapsToDevicePixels",
	flatNameColorInterpolationMode:       "ColorInterpolationMode",
	flatNameSpreadMethod:                 "SpreadMethod",
	flatNameCenter:                       "Center",
	flatNameGradientOrigin:               "GradientOrigin",
	flatNameRadiusX:                      "RadiusX",
	flatNameRadiusY:                      "RadiusY",
	flatNameMappingMode:                  "MappingMode",
	flatNameVisual:                       "Visual",
}

// xmlCommentPrefix 等只读字节字面量供快速UTF-8 XML扫描器零分配匹配标记定界符
var (
	xmlCommentPrefix   = []byte("<!--")
	xmlCommentSuffix   = []byte("-->")
	xmlCommentDashDash = []byte("--")
	xmlCDATAPrefix     = []byte("<![CDATA[")
	xmlCDATASuffix     = []byte("]]>")
	xmlPISuffix        = []byte("?>")
)

// pow10Exact 保存IEEE-754双精度浮点可精确无舍入表示的10^0至10^22静态表，支撑Clinger定理0-ULP快速浮点解析
var pow10Exact = [23]float64{
	1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7,
	1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15,
	1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22,
}

// xmlFourthEditionNameStart 定义W3C XML 1.0第四版附录B非ASCII合法NCName起始字符区间表
var xmlFourthEditionNameStart = &unicode.RangeTable{
	R16: []unicode.Range16{
		{0x00C0, 0x00D6, 1},
		{0x00D8, 0x00F6, 1},
		{0x00F8, 0x00FF, 1},
		{0x0100, 0x0131, 1},
		{0x0134, 0x013E, 1},
		{0x0141, 0x0148, 1},
		{0x014A, 0x017E, 1},
		{0x0180, 0x01C3, 1},
		{0x01CD, 0x01F0, 1},
		{0x01F4, 0x01F5, 1},
		{0x01FA, 0x0217, 1},
		{0x0250, 0x02A8, 1},
		{0x02BB, 0x02C1, 1},
		{0x0386, 0x0386, 1},
		{0x0388, 0x038A, 1},
		{0x038C, 0x038C, 1},
		{0x038E, 0x03A1, 1},
		{0x03A3, 0x03CE, 1},
		{0x03D0, 0x03D6, 1},
		{0x03DA, 0x03E0, 2},
		{0x03E2, 0x03F3, 1},
		{0x0401, 0x040C, 1},
		{0x040E, 0x044F, 1},
		{0x0451, 0x045C, 1},
		{0x045E, 0x0481, 1},
		{0x0490, 0x04C4, 1},
		{0x04C7, 0x04C8, 1},
		{0x04CB, 0x04CC, 1},
		{0x04D0, 0x04EB, 1},
		{0x04EE, 0x04F5, 1},
		{0x04F8, 0x04F9, 1},
		{0x0531, 0x0556, 1},
		{0x0559, 0x0559, 1},
		{0x0561, 0x0586, 1},
		{0x05D0, 0x05EA, 1},
		{0x05F0, 0x05F2, 1},
		{0x0621, 0x063A, 1},
		{0x0641, 0x064A, 1},
		{0x0671, 0x06B7, 1},
		{0x06BA, 0x06BE, 1},
		{0x06C0, 0x06CE, 1},
		{0x06D0, 0x06D3, 1},
		{0x06D5, 0x06D5, 1},
		{0x06E5, 0x06E6, 1},
		{0x0905, 0x0939, 1},
		{0x093D, 0x093D, 1},
		{0x0958, 0x0961, 1},
		{0x0985, 0x098C, 1},
		{0x098F, 0x0990, 1},
		{0x0993, 0x09A8, 1},
		{0x09AA, 0x09B0, 1},
		{0x09B2, 0x09B2, 1},
		{0x09B6, 0x09B9, 1},
		{0x09DC, 0x09DD, 1},
		{0x09DF, 0x09E1, 1},
		{0x09F0, 0x09F1, 1},
		{0x0A05, 0x0A0A, 1},
		{0x0A0F, 0x0A10, 1},
		{0x0A13, 0x0A28, 1},
		{0x0A2A, 0x0A30, 1},
		{0x0A32, 0x0A33, 1},
		{0x0A35, 0x0A36, 1},
		{0x0A38, 0x0A39, 1},
		{0x0A59, 0x0A5C, 1},
		{0x0A5E, 0x0A5E, 1},
		{0x0A72, 0x0A74, 1},
		{0x0A85, 0x0A8B, 1},
		{0x0A8D, 0x0A8D, 1},
		{0x0A8F, 0x0A91, 1},
		{0x0A93, 0x0AA8, 1},
		{0x0AAA, 0x0AB0, 1},
		{0x0AB2, 0x0AB3, 1},
		{0x0AB5, 0x0AB9, 1},
		{0x0ABD, 0x0AE0, 0x23},
		{0x0B05, 0x0B0C, 1},
		{0x0B0F, 0x0B10, 1},
		{0x0B13, 0x0B28, 1},
		{0x0B2A, 0x0B30, 1},
		{0x0B32, 0x0B33, 1},
		{0x0B36, 0x0B39, 1},
		{0x0B3D, 0x0B3D, 1},
		{0x0B5C, 0x0B5D, 1},
		{0x0B5F, 0x0B61, 1},
		{0x0B85, 0x0B8A, 1},
		{0x0B8E, 0x0B90, 1},
		{0x0B92, 0x0B95, 1},
		{0x0B99, 0x0B9A, 1},
		{0x0B9C, 0x0B9C, 1},
		{0x0B9E, 0x0B9F, 1},
		{0x0BA3, 0x0BA4, 1},
		{0x0BA8, 0x0BAA, 1},
		{0x0BAE, 0x0BB5, 1},
		{0x0BB7, 0x0BB9, 1},
		{0x0C05, 0x0C0C, 1},
		{0x0C0E, 0x0C10, 1},
		{0x0C12, 0x0C28, 1},
		{0x0C2A, 0x0C33, 1},
		{0x0C35, 0x0C39, 1},
		{0x0C60, 0x0C61, 1},
		{0x0C85, 0x0C8C, 1},
		{0x0C8E, 0x0C90, 1},
		{0x0C92, 0x0CA8, 1},
		{0x0CAA, 0x0CB3, 1},
		{0x0CB5, 0x0CB9, 1},
		{0x0CDE, 0x0CDE, 1},
		{0x0CE0, 0x0CE1, 1},
		{0x0D05, 0x0D0C, 1},
		{0x0D0E, 0x0D10, 1},
		{0x0D12, 0x0D28, 1},
		{0x0D2A, 0x0D39, 1},
		{0x0D60, 0x0D61, 1},
		{0x0E01, 0x0E2E, 1},
		{0x0E30, 0x0E30, 1},
		{0x0E32, 0x0E33, 1},
		{0x0E40, 0x0E45, 1},
		{0x0E81, 0x0E82, 1},
		{0x0E84, 0x0E84, 1},
		{0x0E87, 0x0E88, 1},
		{0x0E8A, 0x0E8D, 3},
		{0x0E94, 0x0E97, 1},
		{0x0E99, 0x0E9F, 1},
		{0x0EA1, 0x0EA3, 1},
		{0x0EA5, 0x0EA7, 2},
		{0x0EAA, 0x0EAB, 1},
		{0x0EAD, 0x0EAE, 1},
		{0x0EB0, 0x0EB0, 1},
		{0x0EB2, 0x0EB3, 1},
		{0x0EBD, 0x0EBD, 1},
		{0x0EC0, 0x0EC4, 1},
		{0x0F40, 0x0F47, 1},
		{0x0F49, 0x0F69, 1},
		{0x10A0, 0x10C5, 1},
		{0x10D0, 0x10F6, 1},
		{0x1100, 0x1100, 1},
		{0x1102, 0x1103, 1},
		{0x1105, 0x1107, 1},
		{0x1109, 0x1109, 1},
		{0x110B, 0x110C, 1},
		{0x110E, 0x1112, 1},
		{0x113C, 0x1140, 2},
		{0x114C, 0x1150, 2},
		{0x1154, 0x1155, 1},
		{0x1159, 0x1159, 1},
		{0x115F, 0x1161, 1},
		{0x1163, 0x1169, 2},
		{0x116D, 0x116E, 1},
		{0x1172, 0x1173, 1},
		{0x1175, 0x119E, 0x119E - 0x1175},
		{0x11A8, 0x11AB, 0x11AB - 0x11A8},
		{0x11AE, 0x11AF, 1},
		{0x11B7, 0x11B8, 1},
		{0x11BA, 0x11BA, 1},
		{0x11BC, 0x11C2, 1},
		{0x11EB, 0x11F0, 0x11F0 - 0x11EB},
		{0x11F9, 0x11F9, 1},
		{0x1E00, 0x1E9B, 1},
		{0x1EA0, 0x1EF9, 1},
		{0x1F00, 0x1F15, 1},
		{0x1F18, 0x1F1D, 1},
		{0x1F20, 0x1F45, 1},
		{0x1F48, 0x1F4D, 1},
		{0x1F50, 0x1F57, 1},
		{0x1F59, 0x1F5B, 0x1F5B - 0x1F59},
		{0x1F5D, 0x1F5D, 1},
		{0x1F5F, 0x1F7D, 1},
		{0x1F80, 0x1FB4, 1},
		{0x1FB6, 0x1FBC, 1},
		{0x1FBE, 0x1FBE, 1},
		{0x1FC2, 0x1FC4, 1},
		{0x1FC6, 0x1FCC, 1},
		{0x1FD0, 0x1FD3, 1},
		{0x1FD6, 0x1FDB, 1},
		{0x1FE0, 0x1FEC, 1},
		{0x1FF2, 0x1FF4, 1},
		{0x1FF6, 0x1FFC, 1},
		{0x2126, 0x2126, 1},
		{0x212A, 0x212B, 1},
		{0x212E, 0x212E, 1},
		{0x2180, 0x2182, 1},
		{0x3007, 0x3007, 1},
		{0x3021, 0x3029, 1},
		{0x3041, 0x3094, 1},
		{0x30A1, 0x30FA, 1},
		{0x3105, 0x312C, 1},
		{0x4E00, 0x9FA5, 1},
		{0xAC00, 0xD7A3, 1},
	},
}

// xmlFourthEditionNameExtra 定义W3C XML 1.0第四版附录B非ASCII合法NCName后续扩展字符区间表
var xmlFourthEditionNameExtra = &unicode.RangeTable{
	R16: []unicode.Range16{
		{0x00B7, 0x00B7, 1},
		{0x02D0, 0x02D1, 1},
		{0x0300, 0x0345, 1},
		{0x0360, 0x0361, 1},
		{0x0387, 0x0387, 1},
		{0x0483, 0x0486, 1},
		{0x0591, 0x05A1, 1},
		{0x05A3, 0x05B9, 1},
		{0x05BB, 0x05BD, 1},
		{0x05BF, 0x05BF, 1},
		{0x05C1, 0x05C2, 1},
		{0x05C4, 0x0640, 0x0640 - 0x05C4},
		{0x064B, 0x0652, 1},
		{0x0660, 0x0669, 1},
		{0x0670, 0x0670, 1},
		{0x06D6, 0x06DC, 1},
		{0x06DD, 0x06DF, 1},
		{0x06E0, 0x06E4, 1},
		{0x06E7, 0x06E8, 1},
		{0x06EA, 0x06ED, 1},
		{0x06F0, 0x06F9, 1},
		{0x0901, 0x0903, 1},
		{0x093C, 0x093C, 1},
		{0x093E, 0x094C, 1},
		{0x094D, 0x094D, 1},
		{0x0951, 0x0954, 1},
		{0x0962, 0x0963, 1},
		{0x0966, 0x096F, 1},
		{0x0981, 0x0983, 1},
		{0x09BC, 0x09BC, 1},
		{0x09BE, 0x09BF, 1},
		{0x09C0, 0x09C4, 1},
		{0x09C7, 0x09C8, 1},
		{0x09CB, 0x09CD, 1},
		{0x09D7, 0x09D7, 1},
		{0x09E2, 0x09E3, 1},
		{0x09E6, 0x09EF, 1},
		{0x0A02, 0x0A3C, 0x3A},
		{0x0A3E, 0x0A3F, 1},
		{0x0A40, 0x0A42, 1},
		{0x0A47, 0x0A48, 1},
		{0x0A4B, 0x0A4D, 1},
		{0x0A66, 0x0A6F, 1},
		{0x0A70, 0x0A71, 1},
		{0x0A81, 0x0A83, 1},
		{0x0ABC, 0x0ABC, 1},
		{0x0ABE, 0x0AC5, 1},
		{0x0AC7, 0x0AC9, 1},
		{0x0ACB, 0x0ACD, 1},
		{0x0AE6, 0x0AEF, 1},
		{0x0B01, 0x0B03, 1},
		{0x0B3C, 0x0B3C, 1},
		{0x0B3E, 0x0B43, 1},
		{0x0B47, 0x0B48, 1},
		{0x0B4B, 0x0B4D, 1},
		{0x0B56, 0x0B57, 1},
		{0x0B66, 0x0B6F, 1},
		{0x0B82, 0x0B83, 1},
		{0x0BBE, 0x0BC2, 1},
		{0x0BC6, 0x0BC8, 1},
		{0x0BCA, 0x0BCD, 1},
		{0x0BD7, 0x0BD7, 1},
		{0x0BE7, 0x0BEF, 1},
		{0x0C01, 0x0C03, 1},
		{0x0C3E, 0x0C44, 1},
		{0x0C46, 0x0C48, 1},
		{0x0C4A, 0x0C4D, 1},
		{0x0C55, 0x0C56, 1},
		{0x0C66, 0x0C6F, 1},
		{0x0C82, 0x0C83, 1},
		{0x0CBE, 0x0CC4, 1},
		{0x0CC6, 0x0CC8, 1},
		{0x0CCA, 0x0CCD, 1},
		{0x0CD5, 0x0CD6, 1},
		{0x0CE6, 0x0CEF, 1},
		{0x0D02, 0x0D03, 1},
		{0x0D3E, 0x0D43, 1},
		{0x0D46, 0x0D48, 1},
		{0x0D4A, 0x0D4D, 1},
		{0x0D57, 0x0D57, 1},
		{0x0D66, 0x0D6F, 1},
		{0x0E31, 0x0E31, 1},
		{0x0E34, 0x0E3A, 1},
		{0x0E46, 0x0E46, 1},
		{0x0E47, 0x0E4E, 1},
		{0x0E50, 0x0E59, 1},
		{0x0EB1, 0x0EB1, 1},
		{0x0EB4, 0x0EB9, 1},
		{0x0EBB, 0x0EBC, 1},
		{0x0EC6, 0x0EC6, 1},
		{0x0EC8, 0x0ECD, 1},
		{0x0ED0, 0x0ED9, 1},
		{0x0F18, 0x0F19, 1},
		{0x0F20, 0x0F29, 1},
		{0x0F35, 0x0F39, 2},
		{0x0F3E, 0x0F3F, 1},
		{0x0F71, 0x0F84, 1},
		{0x0F86, 0x0F8B, 1},
		{0x0F90, 0x0F95, 1},
		{0x0F97, 0x0F97, 1},
		{0x0F99, 0x0FAD, 1},
		{0x0FB1, 0x0FB7, 1},
		{0x0FB9, 0x0FB9, 1},
		{0x20D0, 0x20DC, 1},
		{0x20E1, 0x3005, 0x3005 - 0x20E1},
		{0x302A, 0x302F, 1},
		{0x3031, 0x3035, 1},
		{0x3099, 0x309A, 1},
		{0x309D, 0x309E, 1},
		{0x30FC, 0x30FE, 1},
	},
}

// xmlDecodedMeta 保存单棵已解码XML树的根节点元信息，避免在每个子节点常驻占用空间
type xmlDecodedMeta struct {
	hasMCE       bool
	hasResources bool
	hasNames     bool
	hasNonWSText bool
	namespaces   []string
}

// flatXMLNode 为纯整数40字节无指针XML节点，采用左孩子右兄弟链表消除Children切片分配
type flatXMLNode struct {
	spaceID    uint16
	localID    uint16
	flags      uint32
	firstAttr  uint32
	attrCount  uint32
	firstChild int32
	nextSib    int32
	childCount uint32
	textOff    uint32
	textLen    uint32
	nsScope    int32
}

// flatXMLAttr 为纯整数16字节无指针XML属性，通过偏移与标志位零拷贝指向源UTF-8或解码缓冲
type flatXMLAttr struct {
	spaceID uint16
	localID uint16
	flags   uint32
	valOff  uint32
	valLen  uint32
}

// flatXMLSpan 为纯整数8字节无指针字节区间描述符
type flatXMLSpan struct {
	off uint32
	len uint32
}

// flatXMLNSBinding 为纯整数8字节无指针命名空间作用域链节点，免除逐层复制map
type flatXMLNSBinding struct {
	prev     int32
	prefixID uint16
	nsID     uint16
}

// flatXMLStackFrame 为纯整数无指针XML解析栈帧，记录当前节点、末孩子与分段文本位置
type flatXMLStackFrame struct {
	nodeIdx    int32
	lastChild  int32
	rawSpaceID uint16
	rawLocalID uint16
	scopeSize  uint16
	_          uint16
	textStart  uint32
	textLen    uint32
	flags      uint32
}

// flatXMLDoc 保存单份只读XML文档的全部无指针扁平表、解码缓冲与元数据标志，池化Reset仅[:0]零clear
type flatXMLDoc struct {
	src          []byte
	zipBufHolder *[]byte
	nodes        []flatXMLNode
	attrs        []flatXMLAttr
	decodeBuf    []byte
	nsBindings   []flatXMLNSBinding
	dynNameBuf   []byte
	dynNames     []flatXMLSpan
	dynNSBuf     []byte
	dynNS        []flatXMLSpan
	seenNS       []uint16
	stack        []flatXMLStackFrame
	attrSeen     []uint32
	root         int32
	hasMCE       bool
	hasResources bool
	hasNames     bool
	hasNonWSText bool
}

// xmlStackFrame 保存XML树解析期间的当前元素、原始限定名与分段文本拼接缓冲
type xmlStackFrame struct {
	node    *xmlElement
	rawName xml.Name
	textBuf []byte
	hasText bool
}

// fastXMLScratch 保存单次快速UTF-8 XML解析可复用的临时工作缓冲
type fastXMLScratch struct {
	stack       []xmlStackFrame
	attrScratch []xml.Attr
	decodeBuf   []byte
	streamBuf   []byte
	seen        map[xml.Name]bool
}

// fastXMLSource 为快速UTF-8 XML解析器提供纯内存切片与滑动流式读取统一的字节窗口视图
type fastXMLSource struct {
	reader   io.Reader
	buf      []byte
	pos      int
	end      int
	baseOff  int64
	consumed int64
	limit    int64
	eof      bool
	readErr  error
	ctx      context.Context
}

// xmlElement 保存已解析的元素、属性及命名空间作用域
type xmlElement struct {
	Name                xml.Name
	Attr                []xml.Attr
	Children            []*xmlElement
	Text                string
	Namespaces          map[string]string
	PreservedElements   []*xmlElement
	PreservedAttributes []xml.Attr
	namespaceOwner      *xmlElement
	decoded             *xmlDecodedMeta
}

// xmlTokenVisitor 接收已校验的XML词元及所属元素，起始词元保留原始前缀和规范化后的属性值
type xmlTokenVisitor func(xml.Token, *xmlElement) error

// xmlTokenSpanVisitor 接收已校验词元及其UTF-8原始数据范围，用于保留原标记的定点修改
type xmlTokenSpanVisitor func(xml.Token, *xmlElement, int64, int64) error

// xmlContent 保存单个子元素或非元素词元，不以聚合文本替代混合内容顺序
type xmlContent struct {
	element *xmlElement
	token   xml.Token
}

// xmlContentReader 按需保存XML元素内容顺序，不增加普通XML模型的字段
type xmlContentReader struct {
	context context.Context
	limit   int
	count   int
	nodes   map[*xmlElement][]xmlContent
	stack   []*xmlElement
}

// xmlAttributeRange 保存已校验起始标签中属性值的UTF-8半开范围，不含引号
type xmlAttributeRange struct {
	start int
	end   int
}

// xmlValueReplacement 保存单个属性值替换，不改写属性名、引号或其他标记
type xmlValueReplacement struct {
	start int
	end   int
	data  []byte
}

// xmlAttributeRewrite 为指定节点属性提供新语义值，changed为false时保留原始字节
type xmlAttributeRewrite func(*xmlElement, xml.Attr) (value string, changed bool, err error)

// xmlRewriteBuffer 限制属性转义缓冲区容量，并在写入时响应取消
type xmlRewriteBuffer struct {
	bytes.Buffer
	maximum int64
	context context.Context
}

// xmlTokenInput 为XML校验器提供当前词元的UTF-8原文视图，流式输入仅保留预读未提交字节
type xmlTokenInput struct {
	reader io.ByteReader
	data   []byte
	buffer []byte
	base   int64
}

// xmlUTF8Stream 按字符校验并转换UTF编码，保留跨读取的代理对及UTF-8字节
type xmlUTF8Stream struct {
	reader   *bufio.Reader
	context  context.Context
	encoding string
	pending  [4]byte
	position int
	count    int
	limit    int64
	consumed int64
}

// compatibilityScope 保存按命名空间URI解析的可忽略、内容处理及保留规则
type compatibilityScope struct {
	ignorable          map[string]bool
	process            map[xml.Name]bool
	preserveElements   map[xml.Name]bool
	preserveAttributes map[xml.Name]bool
}

// compatibilityProcessor 保存调用方声明理解的命名空间集合
type compatibilityProcessor struct {
	understood         map[string]bool
	content            map[*xmlElement][]xmlContent
	includePreserved   bool
	ignorePreservation bool
	context            context.Context
	namespaceCopies    map[*xmlElement]map[string]string
}

// compatibilityFragment 保存移除兼容性包装后得到的元素、保留扩展及聚合文本
type compatibilityFragment struct {
	elements  []*xmlElement
	preserved []*xmlElement
	text      string
	ordered   []xmlContent
}

// compatibilitySelection 保存候选分支的结构状态及首个可用分支
type compatibilitySelection struct {
	choices   int
	fallback  bool
	selected  *xmlElement
	scope     compatibilityScope
	preserved []*xmlElement
}

// canonicalXMLOptions 指定C14N1.0、Exclusive C14N1.0或C14N1.1处理方式，selectElement仅选择一个完整子树
type canonicalXMLOptions struct {
	limits        Limits
	maxBytes      int64
	comments      bool
	exclusive     bool
	version11     bool
	inclusive     map[string]bool
	context       context.Context
	selectElement func(*xmlElement, []xml.Name) bool
}

// canonicalAttribute 保存原始QName、展开名称及规范化后的属性值
type canonicalAttribute struct {
	raw   xml.Name
	name  xml.Name
	value string
}

// canonicalWriter 保存规范化输出的命名空间、祖先及选定子树状态
type canonicalWriter struct {
	options       canonicalXMLOptions
	output        packageOutput
	ancestors     []*xmlElement
	path          []xml.Name
	rendered      []map[string]string
	selected      bool
	selectedDepth int
	rootPassed    bool
	nodes         int
}

// decodeXML 解析UTF编码的XML并限制深度与节点数量
// 入参: data XML数据, limits 资源上限
// 返回: *xmlElement 根元素, error 错误信息
func decodeXML(data []byte, limits Limits) (*xmlElement, error) {
	return decodeXMLVisit(data, limits, nil)
}

// decodeXMLVisit 共用XML校验及命名空间处理，按文档顺序访问词元及解析中的元素
// 入参: data XML数据, limits 资源上限, visit 可选词元访问函数
// 返回: *xmlElement 根元素, error 解析、校验或访问错误
func decodeXMLVisit(data []byte, limits Limits, visit xmlTokenVisitor) (*xmlElement, error) {
	if visit == nil {
		return decodeXMLVisitSpan(data, limits, nil)
	}
	return decodeXMLVisitSpan(data, limits, func(token xml.Token, node *xmlElement, _, _ int64) error { return visit(token, node) })
}

// decodeXMLContext 在取消检查下解码内存XML字节，优先使用单遍UTF-8校验与零反射快速扫描
// 入参: data 原始XML字节, limits 资源上限, ctx 取消Context
// 返回: *xmlElement 根元素, error 编码、XML、预算或取消错误
func decodeXMLContext(data []byte, limits Limits, ctx context.Context) (*xmlElement, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	decoded, encoding, validated, err := xmlSplitEncodingAndBOM(data, limits.MaxPartBytes)
	if err != nil {
		return nil, err
	}
	if root, ok, ferr := parseFastUTF8XML(decoded, encoding, limits, ctx); ok || ferr != nil {
		if ferr != nil {
			return nil, ferr
		}
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		return root, nil
	}
	if !validated {
		if err := validateUTF8XMLBytes(decoded); err != nil {
			return nil, err
		}
	}
	var visit xmlTokenSpanVisitor
	if ctx != nil && ctx.Done() != nil {
		visit = func(_ xml.Token, _ *xmlElement, _, _ int64) error {
			return checkContext(ctx)
		}
	}
	return parseXMLTokens(&xmlTokenInput{reader: bytes.NewReader(decoded), data: decoded}, encoding, limits, visit, true)
}

// decodeXMLVisitSpan 沿用XML校验及命名空间处理，同时提供词元在解码后原始UTF-8中的范围
// 入参: data XML数据, limits 资源上限, visit 可选范围访问函数
// 返回: *xmlElement 根元素, error XML、资源或访问错误
func decodeXMLVisitSpan(data []byte, limits Limits, visit xmlTokenSpanVisitor) (*xmlElement, error) {
	decoded, encoding, validated, err := xmlSplitEncodingAndBOM(data, limits.MaxPartBytes)
	if err != nil {
		return nil, err
	}
	if root, ok, ferr := parseFastUTF8XMLWithOptions(decoded, encoding, limits, nil, visit, true); ok || ferr != nil {
		return root, ferr
	}
	if !validated {
		if err := validateUTF8XMLBytes(decoded); err != nil {
			return nil, err
		}
	}
	return parseXMLTokens(&xmlTokenInput{reader: bytes.NewReader(decoded), data: decoded}, encoding, limits, visit, true)
}

// isASCIINCNameStart 判断ASCII字节是否为XML NCName合法起始字符
// 入参: b 待检查字节
// 返回: bool 是否合法起始字符
func isASCIINCNameStart(b byte) bool {
	return b >= 'A' && b <= 'Z' || b >= 'a' && b <= 'z' || b == '_'
}

// isASCIINCNameChar 判断ASCII字节是否为XML NCName合法后续字符
// 入参: b 待检查字节
// 返回: bool 是否合法后续字符
func isASCIINCNameChar(b byte) bool {
	return b >= 'A' && b <= 'Z' || b >= 'a' && b <= 'z' || b >= '0' && b <= '9' || b == '_' || b == '-' || b == '.'
}

// xmlValidChar 判断Unicode标量值是否属于XML 1.0允许的字符集合
// 入参: r Unicode码点
// 返回: bool 是否合法XML 1.0字符
func xmlValidChar(r rune) bool {
	return r == 0x9 || r == 0xA || r == 0xD || r >= 0x20 && r <= 0xD7FF || r >= 0xE000 && r <= 0xFFFD || r >= 0x10000 && r <= 0x10FFFF
}

// formatKeyNamespace 返回文档格式对应的资源字典键命名空间常量，避免热路径运行时拼接分配
// 入参: format 文档格式
// 返回: string 资源字典键命名空间，未知格式返回空字符串
func formatKeyNamespace(format Format) string {
	switch format {
	case FormatXPS:
		return xpsKeyNamespace
	case FormatOpenXPS:
		return openXPSKeyNamespace
	default:
		return ""
	}
}

// fastXMLHashBytes 计算短字节切片的32位FNV-1a哈希值，供页内字符串直接映射去重表索引
// 入参: b 短字节切片
// 返回: uint32 哈希值
func fastXMLHashBytes(b []byte) uint32 {
	var h uint32 = 2166136261
	for _, c := range b {
		h ^= uint32(c)
		h *= 16777619
	}
	return h
}

// internFastXMLShort 使用页内固定槽直接映射缓存去重短字符串，避免同类属性值重复堆分配
// 入参: b 待转换字节切片, local 页内直接映射缓存
// 返回: string 去重后的字符串
func internFastXMLShort(b []byte, local *[128]string) string {
	if len(b) == 0 {
		return ""
	}
	if len(b) > 128 {
		return string(b)
	}
	slot := fastXMLHashBytes(b) & 127
	if s := local[slot]; len(s) == len(b) && s == string(b) {
		return s
	}
	s := string(b)
	local[slot] = s
	return s
}

// internFastXMLName 将XPS、OpenXPS、OPC及XML高频标准元素名与属性名零分配匹配为编译期常量字符串
// 入参: b 名称字节切片, local 页内直接映射缓存
// 返回: string 驻留后的名称字符串
func internFastXMLName(b []byte, local *[128]string) string {
	switch string(b) {
	case "FixedPage":
		return "FixedPage"
	case "Canvas":
		return "Canvas"
	case "Path":
		return "Path"
	case "Glyphs":
		return "Glyphs"
	case "SolidColorBrush":
		return "SolidColorBrush"
	case "ImageBrush":
		return "ImageBrush"
	case "LinearGradientBrush":
		return "LinearGradientBrush"
	case "RadialGradientBrush":
		return "RadialGradientBrush"
	case "VisualBrush":
		return "VisualBrush"
	case "GradientStop":
		return "GradientStop"
	case "MatrixTransform":
		return "MatrixTransform"
	case "PathGeometry":
		return "PathGeometry"
	case "PathFigure":
		return "PathFigure"
	case "PolyLineSegment":
		return "PolyLineSegment"
	case "PolyBezierSegment":
		return "PolyBezierSegment"
	case "PolyQuadraticBezierSegment":
		return "PolyQuadraticBezierSegment"
	case "ArcSegment":
		return "ArcSegment"
	case "ResourceDictionary":
		return "ResourceDictionary"
	case "FixedPage.Resources":
		return "FixedPage.Resources"
	case "Canvas.Resources":
		return "Canvas.Resources"
	case "Canvas.RenderTransform":
		return "Canvas.RenderTransform"
	case "Canvas.Clip":
		return "Canvas.Clip"
	case "Canvas.OpacityMask":
		return "Canvas.OpacityMask"
	case "Path.Data":
		return "Path.Data"
	case "Path.Fill":
		return "Path.Fill"
	case "Path.Stroke":
		return "Path.Stroke"
	case "Path.Clip":
		return "Path.Clip"
	case "Path.RenderTransform":
		return "Path.RenderTransform"
	case "Path.OpacityMask":
		return "Path.OpacityMask"
	case "Glyphs.Fill":
		return "Glyphs.Fill"
	case "Glyphs.Clip":
		return "Glyphs.Clip"
	case "Glyphs.RenderTransform":
		return "Glyphs.RenderTransform"
	case "Glyphs.OpacityMask":
		return "Glyphs.OpacityMask"
	case "FixedDocumentSequence":
		return "FixedDocumentSequence"
	case "DocumentReference":
		return "DocumentReference"
	case "FixedDocument":
		return "FixedDocument"
	case "PageContent":
		return "PageContent"
	case "PageContent.LinkTargets":
		return "PageContent.LinkTargets"
	case "LinkTarget":
		return "LinkTarget"
	case "Relationships":
		return "Relationships"
	case "Relationship":
		return "Relationship"
	case "Types":
		return "Types"
	case "Default":
		return "Default"
	case "Override":
		return "Override"
	case "FontUri":
		return "FontUri"
	case "FontRenderingEmSize":
		return "FontRenderingEmSize"
	case "OriginX":
		return "OriginX"
	case "OriginY":
		return "OriginY"
	case "UnicodeString":
		return "UnicodeString"
	case "Indices":
		return "Indices"
	case "Fill":
		return "Fill"
	case "Stroke":
		return "Stroke"
	case "StrokeThickness":
		return "StrokeThickness"
	case "StrokeDashArray":
		return "StrokeDashArray"
	case "StrokeDashOffset":
		return "StrokeDashOffset"
	case "StrokeDashCap":
		return "StrokeDashCap"
	case "StrokeStartLineCap":
		return "StrokeStartLineCap"
	case "StrokeEndLineCap":
		return "StrokeEndLineCap"
	case "StrokeLineJoin":
		return "StrokeLineJoin"
	case "StrokeMiterLimit":
		return "StrokeMiterLimit"
	case "Data":
		return "Data"
	case "Clip":
		return "Clip"
	case "RenderTransform":
		return "RenderTransform"
	case "Opacity":
		return "Opacity"
	case "OpacityMask":
		return "OpacityMask"
	case "Name":
		return "Name"
	case "BidiLevel":
		return "BidiLevel"
	case "IsSideways":
		return "IsSideways"
	case "StyleSimulations":
		return "StyleSimulations"
	case "CaretStops":
		return "CaretStops"
	case "DeviceFontName":
		return "DeviceFontName"
	case "Width":
		return "Width"
	case "Height":
		return "Height"
	case "ContentBox":
		return "ContentBox"
	case "BleedBox":
		return "BleedBox"
	case "Color":
		return "Color"
	case "Offset":
		return "Offset"
	case "ImageSource":
		return "ImageSource"
	case "Viewbox":
		return "Viewbox"
	case "Viewport":
		return "Viewport"
	case "ViewboxUnits":
		return "ViewboxUnits"
	case "ViewportUnits":
		return "ViewportUnits"
	case "TileMode":
		return "TileMode"
	case "Transform":
		return "Transform"
	case "Matrix":
		return "Matrix"
	case "StartPoint":
		return "StartPoint"
	case "EndPoint":
		return "EndPoint"
	case "Points":
		return "Points"
	case "Point":
		return "Point"
	case "Size":
		return "Size"
	case "RotationAngle":
		return "RotationAngle"
	case "IsLargeArc":
		return "IsLargeArc"
	case "SweepDirection":
		return "SweepDirection"
	case "IsClosed":
		return "IsClosed"
	case "IsFilled":
		return "IsFilled"
	case "IsStroked":
		return "IsStroked"
	case "Figures":
		return "Figures"
	case "FillRule":
		return "FillRule"
	case "Key":
		return "Key"
	case "Source":
		return "Source"
	case "Target":
		return "Target"
	case "TargetMode":
		return "TargetMode"
	case "Type":
		return "Type"
	case "Id":
		return "Id"
	case "Extension":
		return "Extension"
	case "PartName":
		return "PartName"
	case "ContentType":
		return "ContentType"
	case "xml":
		return "xml"
	case "xmlns":
		return "xmlns"
	case "lang":
		return "lang"
	case "x":
		return "x"
	case "r":
		return "r"
	case "mc":
		return "mc"
	case "Ignorable":
		return "Ignorable"
	case "FixedPage.NavigateUri":
		return "FixedPage.NavigateUri"
	case "RenderOptions.EdgeMode":
		return "RenderOptions.EdgeMode"
	case "AutomationProperties.Name":
		return "AutomationProperties.Name"
	case "AutomationProperties.HelpText":
		return "AutomationProperties.HelpText"
	case "SnapsToDevicePixels":
		return "SnapsToDevicePixels"
	case "ColorInterpolationMode":
		return "ColorInterpolationMode"
	case "SpreadMethod":
		return "SpreadMethod"
	case "Center":
		return "Center"
	case "GradientOrigin":
		return "GradientOrigin"
	case "RadiusX":
		return "RadiusX"
	case "RadiusY":
		return "RadiusY"
	case "MappingMode":
		return "MappingMode"
	case "Visual":
		return "Visual"
	}
	return internFastXMLShort(b, local)
}

// internFastXMLAttrValue 将高频固定布局属性值与标准命名空间零分配匹配为编译期常量，其余短值走页内去重缓存
// 入参: b 已解码属性值字节, local 页内直接映射缓存
// 返回: string 驻留后的属性值
func internFastXMLAttrValue(b []byte, local *[128]string) string {
	switch string(b) {
	case "":
		return ""
	case "0":
		return "0"
	case "1":
		return "1"
	case "true":
		return "true"
	case "false":
		return "false"
	case "#FF000000":
		return "#FF000000"
	case "#ff000000":
		return "#ff000000"
	case "#000000":
		return "#000000"
	case "#FFFFFF":
		return "#FFFFFF"
	case "#FFFFFFFF":
		return "#FFFFFFFF"
	case "#ffffffff":
		return "#ffffffff"
	case "Absolute":
		return "Absolute"
	case "None":
		return "None"
	case "Tile":
		return "Tile"
	case "Flat":
		return "Flat"
	case "Round":
		return "Round"
	case "Square":
		return "Square"
	case "Triangle":
		return "Triangle"
	case "Miter":
		return "Miter"
	case "Bevel":
		return "Bevel"
	case "EvenOdd":
		return "EvenOdd"
	case "NonZero":
		return "NonZero"
	case "BoldSimulation":
		return "BoldSimulation"
	case "ItalicSimulation":
		return "ItalicSimulation"
	case "BoldItalicSimulation":
		return "BoldItalicSimulation"
	case "Aliased":
		return "Aliased"
	case "Pad":
		return "Pad"
	case "Reflect":
		return "Reflect"
	case "Repeat":
		return "Repeat"
	case "SRgbLinearInterpolation":
		return "SRgbLinearInterpolation"
	case "ScRgbLinearInterpolation":
		return "ScRgbLinearInterpolation"
	case "en-US":
		return "en-US"
	case "en":
		return "en"
	case "zh-CN":
		return "zh-CN"
	case "und":
		return "und"
	case xpsNamespace:
		return xpsNamespace
	case openXPSNamespace:
		return openXPSNamespace
	case xpsKeyNamespace:
		return xpsKeyNamespace
	case openXPSKeyNamespace:
		return openXPSKeyNamespace
	case xmlNamespace:
		return xmlNamespace
	case mcNamespace:
		return mcNamespace
	}
	return internFastXMLShort(b, local)
}

// internFastXMLText 零分配驻留常见缩进空白文本，短文本走页内直接映射去重缓存
// 入参: b 已解码文本字节, local 页内直接映射缓存
// 返回: string 驻留后的文本字符串
func internFastXMLText(b []byte, local *[128]string) string {
	switch string(b) {
	case "":
		return ""
	case " ":
		return " "
	case "  ":
		return "  "
	case "\n":
		return "\n"
	case "\n ":
		return "\n "
	case "\n  ":
		return "\n  "
	case "\n   ":
		return "\n   "
	case "\n    ":
		return "\n    "
	case "\n      ":
		return "\n      "
	case "\n\t":
		return "\n\t"
	case "\n\t\t":
		return "\n\t\t"
	case "\t":
		return "\t"
	}
	return internFastXMLShort(b, local)
}

// acquireFastXMLScratch 从对象池借用快速XML解析工作缓冲
// 返回: *fastXMLScratch 可复用工作缓冲
func acquireFastXMLScratch() *fastXMLScratch {
	if pooled := fastXMLScratchPool.Get(); pooled != nil {
		return pooled.(*fastXMLScratch)
	}
	return &fastXMLScratch{stack: make([]xmlStackFrame, 0, 32), attrScratch: make([]xml.Attr, 0, 16)}
}

// releaseFastXMLScratch 清空引用指针后将快速XML工作缓冲安全归还对象池
// 入参: scratch 工作缓冲指针
func releaseFastXMLScratch(scratch *fastXMLScratch) {
	for i := range scratch.stack {
		scratch.stack[i].node = nil
		scratch.stack[i].rawName = xml.Name{}
		if cap(scratch.stack[i].textBuf) > 16<<10 {
			scratch.stack[i].textBuf = nil
		} else {
			scratch.stack[i].textBuf = scratch.stack[i].textBuf[:0]
		}
		scratch.stack[i].hasText = false
	}
	scratch.stack = scratch.stack[:0]
	for i := range scratch.attrScratch {
		scratch.attrScratch[i] = xml.Attr{}
	}
	scratch.attrScratch = scratch.attrScratch[:0]
	if cap(scratch.decodeBuf) > 64<<10 {
		scratch.decodeBuf = nil
	} else {
		scratch.decodeBuf = scratch.decodeBuf[:0]
	}
	if cap(scratch.streamBuf) > 128<<10 {
		scratch.streamBuf = nil
	}
	if scratch.seen != nil {
		if len(scratch.seen) > 128 {
			scratch.seen = nil
		} else {
			clear(scratch.seen)
		}
	}
	fastXMLScratchPool.Put(scratch)
}

// parseFastXMLEntityBytes 解码从&开始的单个XML预定义实体或十进制/十六进制字符引用
// 入参: data 原始UTF-8字节切片, pos '&'字节偏移
// 返回: rune 解码后的Unicode字符, int 分号之后的字节偏移, error 非法实体或字符错误
func parseFastXMLEntityBytes(data []byte, pos int) (rune, int, error) {
	end := bytes.IndexByte(data[pos+1:], ';')
	if end < 0 {
		return 0, pos, fmt.Errorf("%w: unterminated XML entity", ErrInvalid)
	}
	body := data[pos+1 : pos+1+end]
	next := pos + 2 + end
	if len(body) == 0 {
		return 0, pos, fmt.Errorf("%w: empty XML entity", ErrInvalid)
	}
	if body[0] == '#' {
		if len(body) < 2 {
			return 0, pos, fmt.Errorf("%w: empty XML character reference", ErrInvalid)
		}
		var val uint32
		if body[1] == 'x' {
			if len(body) < 3 {
				return 0, pos, fmt.Errorf("%w: empty XML hex character reference", ErrInvalid)
			}
			for i := 2; i < len(body); i++ {
				c := body[i]
				var d uint32
				switch {
				case c >= '0' && c <= '9':
					d = uint32(c - '0')
				case c >= 'a' && c <= 'f':
					d = uint32(c-'a') + 10
				case c >= 'A' && c <= 'F':
					d = uint32(c-'A') + 10
				default:
					return 0, pos, fmt.Errorf("%w: invalid XML hex character reference", ErrInvalid)
				}
				if val <= 0x10ffff {
					val = val*16 + d
				}
			}
		} else {
			for i := 1; i < len(body); i++ {
				c := body[i]
				if c < '0' || c > '9' {
					return 0, pos, fmt.Errorf("%w: invalid XML decimal character reference", ErrInvalid)
				}
				if val <= 0x10ffff {
					val = val*10 + uint32(c-'0')
				}
			}
		}
		r := rune(val)
		if val > 0x10ffff || !xmlValidChar(r) {
			return 0, pos, fmt.Errorf("%w: forbidden XML character reference", ErrInvalid)
		}
		return r, next, nil
	}
	switch string(body) {
	case "lt":
		return '<', next, nil
	case "gt":
		return '>', next, nil
	case "amp":
		return '&', next, nil
	case "quot":
		return '"', next, nil
	case "apos":
		return '\'', next, nil
	default:
		return 0, pos, fmt.Errorf("%w: unknown XML entity &%s;", ErrInvalid, body)
	}
}

// scanFastXMLAttrRaw 单遍64位SWAR同步执行属性值UTF-8合法性、XML 1.0禁止字符、未转义<拦截与解码需求探测
// 入参: raw 引号内原始属性值字节
// 返回: bool 是否需要实体或空白规范化解码, error 编码、控制字符或未转义<错误
func scanFastXMLAttrRaw(raw []byte) (bool, error) {
	needDecode := false
	n := len(raw)
	i := 0
	for i+8 <= n {
		w := binary.LittleEndian.Uint64(raw[i:])
		xLt := w ^ 0x3C3C3C3C3C3C3C3C
		xAmp := w ^ 0x2626262626262626
		mask := (w | (w - xmlSWARLo20) | ((xLt - xmlSWARLo01) & ^xLt) | ((xAmp - xmlSWARLo01) & ^xAmp)) & xmlSWARHi80
		if mask == 0 {
			i += 8
			continue
		}
		i += bits.TrailingZeros64(mask) >> 3
		c := raw[i]
		if c < utf8.RuneSelf {
			if c == '<' {
				return false, fmt.Errorf("%w: unescaped < in XML attribute", ErrInvalid)
			}
			if c == '&' || c == '\t' || c == '\r' || c == '\n' {
				needDecode = true
				i++
				continue
			}
			if c < 0x20 {
				return false, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, c)
			}
			i++
			continue
		}
		r, size := utf8.DecodeRune(raw[i:])
		if r == utf8.RuneError && size == 1 {
			return false, fmt.Errorf("%w: invalid UTF-8", ErrInvalid)
		}
		if r == 0xfffe || r == 0xffff {
			return false, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, r)
		}
		i += size
	}
	for i < n {
		c := raw[i]
		if c < utf8.RuneSelf {
			if c == '<' {
				return false, fmt.Errorf("%w: unescaped < in XML attribute", ErrInvalid)
			}
			if c == '&' || c == '\t' || c == '\r' || c == '\n' {
				needDecode = true
				i++
				continue
			}
			if c < 0x20 {
				return false, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, c)
			}
			i++
			continue
		}
		r, size := utf8.DecodeRune(raw[i:])
		if r == utf8.RuneError && size == 1 {
			return false, fmt.Errorf("%w: invalid UTF-8", ErrInvalid)
		}
		if r == 0xfffe || r == 0xffff {
			return false, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, r)
		}
		i += size
	}
	return needDecode, nil
}

// scanFastXMLTextRaw 单遍64位SWAR同步执行元素文本UTF-8合法性、XML 1.0禁止字符、]]>拦截与解码需求探测
// 入参: raw 原始文本字节
// 返回: bool 是否需要实体或换行规范化解码, error 编码、控制字符或裸露]]>错误
func scanFastXMLTextRaw(raw []byte) (bool, error) {
	needDecode := false
	n := len(raw)
	i := 0
	for i+8 <= n {
		w := binary.LittleEndian.Uint64(raw[i:])
		xAmp := w ^ 0x2626262626262626
		xBrk := w ^ 0x5D5D5D5D5D5D5D5D
		mask := (w | (w - xmlSWARLo20) | ((xAmp - xmlSWARLo01) & ^xAmp) | ((xBrk - xmlSWARLo01) & ^xBrk)) & xmlSWARHi80
		if mask == 0 {
			i += 8
			continue
		}
		i += bits.TrailingZeros64(mask) >> 3
		c := raw[i]
		if c < utf8.RuneSelf {
			if c == '&' || c == '\r' {
				needDecode = true
				i++
				continue
			}
			if c == ']' {
				if i+2 < n && raw[i+1] == ']' && raw[i+2] == '>' {
					return false, fmt.Errorf("%w: forbidden ]]> in XML character data", ErrInvalid)
				}
				i++
				continue
			}
			if c < 0x20 && c != '\t' && c != '\n' {
				return false, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, c)
			}
			i++
			continue
		}
		r, size := utf8.DecodeRune(raw[i:])
		if r == utf8.RuneError && size == 1 {
			return false, fmt.Errorf("%w: invalid UTF-8", ErrInvalid)
		}
		if r == 0xfffe || r == 0xffff {
			return false, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, r)
		}
		i += size
	}
	for i < n {
		c := raw[i]
		if c < utf8.RuneSelf {
			if c == '&' || c == '\r' {
				needDecode = true
				i++
				continue
			}
			if c == ']' {
				if i+2 < n && raw[i+1] == ']' && raw[i+2] == '>' {
					return false, fmt.Errorf("%w: forbidden ]]> in XML character data", ErrInvalid)
				}
				i++
				continue
			}
			if c < 0x20 && c != '\t' && c != '\n' {
				return false, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, c)
			}
			i++
			continue
		}
		r, size := utf8.DecodeRune(raw[i:])
		if r == utf8.RuneError && size == 1 {
			return false, fmt.Errorf("%w: invalid UTF-8", ErrInvalid)
		}
		if r == 0xfffe || r == 0xffff {
			return false, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, r)
		}
		i += size
	}
	return needDecode, nil
}

// decodeFastXMLCDATABytes 单遍SWAR校验CDATA字节UTF-8与XML字符合法性并执行换行规范化
// 入参: raw CDATA内部原始字节, buf 复用字节缓冲
// 返回: []byte 规范化字节视图, []byte 更新后的复用缓冲, error 编码或禁止字符错误
func decodeFastXMLCDATABytes(raw, buf []byte) ([]byte, []byte, error) {
	needNorm := false
	n := len(raw)
	i := 0
	for i+8 <= n {
		w := binary.LittleEndian.Uint64(raw[i:])
		if mask := (w | (w - xmlSWARLo20)) & xmlSWARHi80; mask == 0 {
			i += 8
			continue
		} else {
			i += bits.TrailingZeros64(mask) >> 3
		}
		c := raw[i]
		if c < utf8.RuneSelf {
			if c == '\r' {
				needNorm = true
				i++
				continue
			}
			if c != '\t' && c != '\n' {
				return nil, buf, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, c)
			}
			i++
			continue
		}
		r, size := utf8.DecodeRune(raw[i:])
		if r == utf8.RuneError && size == 1 {
			return nil, buf, fmt.Errorf("%w: invalid UTF-8", ErrInvalid)
		}
		if r == 0xfffe || r == 0xffff {
			return nil, buf, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, r)
		}
		i += size
	}
	for i < n {
		c := raw[i]
		if c < utf8.RuneSelf {
			if c == '\r' {
				needNorm = true
				i++
				continue
			}
			if c < 0x20 && c != '\t' && c != '\n' {
				return nil, buf, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, c)
			}
			i++
			continue
		}
		r, size := utf8.DecodeRune(raw[i:])
		if r == utf8.RuneError && size == 1 {
			return nil, buf, fmt.Errorf("%w: invalid UTF-8", ErrInvalid)
		}
		if r == 0xfffe || r == 0xffff {
			return nil, buf, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, r)
		}
		i += size
	}
	if !needNorm {
		return raw, buf, nil
	}
	buf = buf[:0]
	for j := 0; j < n; {
		c := raw[j]
		if c == '\r' {
			if j+1 < n && raw[j+1] == '\n' {
				j++
			}
			buf = append(buf, '\n')
			j++
			continue
		}
		buf = append(buf, c)
		j++
	}
	return buf, buf, nil
}

// decodeFastXMLAttrBytes 单遍融合UTF-8校验、XML 1.0属性值空白规范化与实体解码并驻留常见字符串
// 入参: raw 引号内的原始属性值字节, buf 复用字节缓冲, local 页内去重缓存
// 返回: string 规范化解码后的属性值, []byte 复用缓冲, error 编码、语法或实体错误
func decodeFastXMLAttrBytes(raw, buf []byte, local *[128]string) (string, []byte, error) {
	needDecode, err := scanFastXMLAttrRaw(raw)
	if err != nil {
		return "", buf, err
	}
	if !needDecode {
		return internFastXMLAttrValue(raw, local), buf, nil
	}
	buf = buf[:0]
	for i := 0; i < len(raw); {
		c := raw[i]
		switch c {
		case '&':
			r, next, err := parseFastXMLEntityBytes(raw, i)
			if err != nil {
				return "", buf, err
			}
			buf = utf8.AppendRune(buf, r)
			i = next
		case '\r':
			if i+1 < len(raw) && raw[i+1] == '\n' {
				i++
			}
			buf = append(buf, ' ')
			i++
		case '\t', '\n':
			buf = append(buf, ' ')
			i++
		default:
			buf = append(buf, c)
			i++
		}
	}
	return internFastXMLAttrValue(buf, local), buf, nil
}

// decodeFastXMLTextBytes 单遍融合UTF-8校验、XML换行规范化、实体及字符引用解码，拒绝裸露]]>序列
// 入参: raw 原始文本字节, buf 复用字节缓冲
// 返回: []byte 解码后的字节视图, []byte 更新后的复用缓冲, error 编码、语法或实体错误
func decodeFastXMLTextBytes(raw, buf []byte) ([]byte, []byte, error) {
	needDecode, err := scanFastXMLTextRaw(raw)
	if err != nil {
		return nil, buf, err
	}
	if !needDecode {
		return raw, buf, nil
	}
	buf = buf[:0]
	for i := 0; i < len(raw); {
		c := raw[i]
		switch c {
		case '&':
			r, next, err := parseFastXMLEntityBytes(raw, i)
			if err != nil {
				return nil, buf, err
			}
			buf = utf8.AppendRune(buf, r)
			i = next
		case '\r':
			if i+1 < len(raw) && raw[i+1] == '\n' {
				i++
			}
			buf = append(buf, '\n')
			i++
		default:
			buf = append(buf, c)
			i++
		}
	}
	return buf, buf, nil
}

// isFastXMLNameStartRune 判断Unicode码点是否符合XML 1.0第四版非ASCII名称首字符规则
// 入参: r 已解码Unicode码点
// 返回: bool 是否合法名称首字符
func isFastXMLNameStartRune(r rune) bool {
	return unicode.Is(xmlFourthEditionNameStart, r)
}

// isFastXMLNameCharRune 判断Unicode码点是否符合XML 1.0第四版非ASCII名称后续字符规则
// 入参: r 已解码Unicode码点
// 返回: bool 是否合法名称后续字符
func isFastXMLNameCharRune(r rune) bool {
	return unicode.Is(xmlFourthEditionNameStart, r) || unicode.Is(xmlFourthEditionNameExtra, r)
}

// scanFastXMLQNameBytes 零分配扫描纯ASCII限定名称切片，遇到非ASCII名称时返回fallback=true供调用方决定回退或Unicode扫描
// 入参: data 完整UTF-8 XML字节, pos 起始偏移
// 返回: []byte 前缀字节, []byte 本地名字节, int 结束偏移, bool 是否需回退通用解码器, error 名称语法错误
func scanFastXMLQNameBytes(data []byte, pos int) ([]byte, []byte, int, bool, error) {
	n := len(data)
	if pos >= n {
		return nil, nil, pos, false, fmt.Errorf("%w: unexpected EOF in XML name", ErrInvalid)
	}
	if data[pos] >= utf8.RuneSelf {
		return nil, nil, pos, true, nil
	}
	if !isASCIINCNameStart(data[pos]) {
		return nil, nil, pos, false, fmt.Errorf("%w: invalid XML name start", ErrInvalid)
	}
	start := pos
	colon := -1
	pos++
	for pos < n {
		c := data[pos]
		if c >= utf8.RuneSelf {
			return nil, nil, pos, true, nil
		}
		if isASCIINCNameChar(c) {
			pos++
			continue
		}
		if c == ':' {
			if colon >= 0 {
				return nil, nil, pos, false, fmt.Errorf("%w: multiple colons in XML name", ErrInvalid)
			}
			colon = pos
			pos++
			if pos >= n {
				return nil, nil, pos, false, fmt.Errorf("%w: empty XML local name", ErrInvalid)
			}
			if data[pos] >= utf8.RuneSelf {
				return nil, nil, pos, true, nil
			}
			if !isASCIINCNameStart(data[pos]) {
				return nil, nil, pos, false, fmt.Errorf("%w: invalid XML local name start", ErrInvalid)
			}
			pos++
			continue
		}
		break
	}
	if colon >= 0 {
		return data[start:colon], data[colon+1 : pos], pos, false, nil
	}
	return nil, data[start:pos], pos, false, nil
}

// fastXMLSafeCut 计算滑动流式文本、注释或CDATA的安全消费终点，防止多字节UTF-8、CRLF、实体或定界符跨块断裂
// 入参: buf 滑动缓冲, pos 当前起点, end 当前有效终点, reserveTail 尾部保留定界符字节数, avoidEntity 是否避开末尾未闭合实体
// 返回: int 可安全消费的字节终点（不小于pos）
func fastXMLSafeCut(buf []byte, pos, end, reserveTail int, avoidEntity bool) int {
	cut := end - reserveTail
	if cut <= pos {
		return pos
	}
	if buf[cut-1] == '\r' {
		cut--
		if cut <= pos {
			return pos
		}
	}
	back := min(cut-pos, 3)
	for k := 1; k <= back; k++ {
		b := buf[cut-k]
		if b < utf8.RuneSelf {
			break
		}
		if b&0xC0 == 0xC0 {
			want := 2
			if b >= 0xF0 {
				want = 4
			} else if b >= 0xE0 {
				want = 3
			}
			if k < want {
				cut -= k
			}
			break
		}
	}
	if cut <= pos {
		return pos
	}
	if avoidEntity {
		for cut > pos && buf[cut-1] == ']' {
			cut--
		}
		for j := cut - 1; j >= pos; j-- {
			b := buf[j]
			if b == ';' || b == '<' || b == ' ' || b == '\t' || b == '\n' || b == '\r' {
				break
			}
			if b == '&' {
				cut = j
				break
			}
		}
	} else if reserveTail == 4 {
		for cut > pos && buf[cut-1] == '-' {
			cut--
		}
	}
	return cut
}

// appendFastXMLFrameText 将已校验解码的字符数据或CDATA段追加至当前元素栈帧并更新非空白标记
// 入参: frame 当前元素栈帧, decodedBytes 已解码字节, local 页内短字符串驻留表, hasNonWS 是否有非空白文本标志指针
func appendFastXMLFrameText(frame *xmlStackFrame, decodedBytes []byte, local *[128]string, hasNonWS *bool) {
	if len(decodedBytes) == 0 {
		return
	}
	if !*hasNonWS && !xmlWhitespaceBytes(decodedBytes) {
		*hasNonWS = true
	}
	if !frame.hasText {
		frame.node.Text = internFastXMLText(decodedBytes, local)
		frame.hasText = true
		return
	}
	if len(frame.textBuf) == 0 && frame.node.Text != "" {
		frame.textBuf = append(frame.textBuf, frame.node.Text...)
		frame.node.Text = ""
	}
	frame.textBuf = append(frame.textBuf, decodedBytes...)
}

// parseFastUTF8XML 使用单遍SWAR UTF-8校验、零反射扫描、字符串驻留与节点/属性块Arena快速解析内存UTF-8 XML
// 入参: decoded 已去除BOM的UTF-8字节, encoding 原始编码名, limits 深度/节点/命名空间上限, ctx 可选取消Context
// parseFastUTF8XML 针对完整UTF-8内存切片执行单遍零反射快速XML树构建
// 入参: decoded 已去BOM的UTF-8字节, encoding 原编码名, limits XML复杂度上限, ctx 可选取消Context
// 返回: *xmlElement 完整XML树, bool 是否由快速路径处理完成, error XML或资源预算错误
func parseFastUTF8XML(decoded []byte, encoding string, limits Limits, ctx context.Context) (*xmlElement, bool, error) {
	return parseFastUTF8XMLWithOptions(decoded, encoding, limits, ctx, nil, true)
}

// parseFastUTF8XMLWithOptions 针对完整UTF-8内存切片执行零反射单遍解析，支持词元范围回调及流式不建树模式
// 入参: decoded 已去BOM的UTF-8字节, encoding 原编码名, limits XML复杂度上限, ctx 可选取消Context, visit 可选词元范围回调, tree 是否构建完整子树
// 返回: *xmlElement 根元素, bool 是否由快速路径处理完成, error XML、预算或回调错误
func parseFastUTF8XMLWithOptions(decoded []byte, encoding string, limits Limits, ctx context.Context, visit xmlTokenSpanVisitor, tree bool) (*xmlElement, bool, error) {
	scratch := acquireFastXMLScratch()
	defer releaseFastXMLScratch(scratch)
	src := fastXMLSource{buf: decoded, end: len(decoded), eof: true, ctx: ctx}
	root, err := parseFastUTF8XMLSource(&src, scratch, encoding, limits, ctx, len(decoded), visit, tree)
	return root, true, err
}

// parseFastUTF8XMLStream 使用64KiB可滑动流式缓冲与单遍SWAR UTF-8校验直接解析任意规模UTF-8 XML流，支持词元推送与不建树扫描模式
// 入参: reader 已探测编码并去除BOM的缓冲流, bom 已消耗BOM字节数, maximum 原始流字节上限, encoding 原编码名, limits XML复杂度上限, ctx 取消Context, visit 可选词元范围回调, tree 是否保留完整树
// 返回: *xmlElement 根元素, error 编码、XML、预算、IO、回调或取消错误
func parseFastUTF8XMLStream(reader *bufio.Reader, bom int, maximum int64, encoding string, limits Limits, ctx context.Context, visit xmlTokenSpanVisitor, tree bool) (*xmlElement, error) {
	if int64(bom) > maximum {
		return nil, fmt.Errorf("%w: forward XML byte budget", ErrLimit)
	}
	scratch := acquireFastXMLScratch()
	defer releaseFastXMLScratch(scratch)
	buffered := reader.Buffered()
	if int64(bom)+int64(buffered) > maximum {
		return nil, fmt.Errorf("%w: forward XML byte budget", ErrLimit)
	}
	bufSize := max(fastXMLStreamBufSize, buffered)
	if cap(scratch.streamBuf) >= bufSize {
		scratch.streamBuf = scratch.streamBuf[:bufSize]
	} else {
		scratch.streamBuf = make([]byte, bufSize)
	}
	if buffered > 0 {
		if _, err := io.ReadFull(reader, scratch.streamBuf[:buffered]); err != nil {
			return nil, err
		}
	}
	src := fastXMLSource{
		reader:   reader,
		buf:      scratch.streamBuf,
		end:      buffered,
		consumed: int64(bom) + int64(buffered),
		limit:    maximum,
		ctx:      ctx,
	}
	root, err := parseFastUTF8XMLSource(&src, scratch, encoding, limits, ctx, buffered, visit, tree)
	if cap(src.buf) <= 128<<10 {
		scratch.streamBuf = src.buf
	}
	return root, err
}

// normalizeFastXMLWhitespaceCR 将根外合法空白中的CRLF与CR统一规范化为LF供词元回调使用
// 入参: raw 已确认全为空白的字节切片, buf 复用缓冲
// 返回: []byte 规范化后的字节视图, []byte 更新后的复用缓冲
func normalizeFastXMLWhitespaceCR(raw, buf []byte) ([]byte, []byte) {
	if bytes.IndexByte(raw, '\r') < 0 {
		return raw, buf
	}
	buf = buf[:0]
	for i := 0; i < len(raw); i++ {
		if raw[i] == '\r' {
			if i+1 < len(raw) && raw[i+1] == '\n' {
				i++
			}
			buf = append(buf, '\n')
			continue
		}
		buf = append(buf, raw[i])
	}
	return buf, buf
}

// parseFastUTF8XMLSource 共用内存切片与滑动流式缓冲执行单遍UTF-8校验、CDATA/Unicode支持与零反射XML树或词元流解析
// 入参: src 统一字节源, scratch 池化工作缓冲, encoding 原始编码名, limits 深度/节点/命名空间上限, ctx 可选取消Context, hintBytes 初始节点Arena估算字节数, visit 可选词元范围回调, tree 是否构建完整树
// 返回: *xmlElement 根元素, error 编码、XML、预算、IO、回调或取消错误
func parseFastUTF8XMLSource(src *fastXMLSource, scratch *fastXMLScratch, encoding string, limits Limits, ctx context.Context, hintBytes int, visit xmlTokenSpanVisitor, tree bool) (*xmlElement, error) {
	namespaceLimit := limits.MaxXMLBindings
	if namespaceLimit == 0 {
		namespaceLimit = DefaultLimits().MaxXMLBindings
	}
	if namespaceLimit < 1 {
		return nil, fmt.Errorf("%w: XML namespace binding limit", ErrInvalid)
	}
	hasVisit := visit != nil
	hasCancel := ctx != nil && ctx.Done() != nil
	namespaceWork := 0
	var root *xmlElement
	var decodedNS []string
	decodedHasMCE := false
	decodedHasResources := false
	decodedHasNames := false
	decodedHasNonWSText := false
	recordNS := func(space string) {
		if !tree {
			return
		}
		if space == mcNamespace {
			decodedHasMCE = true
			return
		}
		if space == xmlNamespace {
			return
		}
		for _, existing := range decodedNS {
			if existing == space {
				return
			}
		}
		decodedNS = append(decodedNS, space)
	}
	var localIntern [128]string
	var nodeArena []xmlElement
	var scanNodes []xmlElement
	allocNode := func(depth int) *xmlElement {
		if !tree && !hasVisit && depth > 0 {
			for len(scanNodes) <= depth {
				scanNodes = append(scanNodes, xmlElement{})
			}
			n := &scanNodes[depth]
			*n = xmlElement{}
			return n
		}
		if len(nodeArena) == cap(nodeArena) {
			nextCap := min(max(16, hintBytes/160), 256)
			if cap(nodeArena) > 0 {
				nextCap = min(cap(nodeArena)*2, 256)
			}
			nodeArena = make([]xmlElement, 0, nextCap)
		}
		idx := len(nodeArena)
		nodeArena = nodeArena[:idx+1]
		return &nodeArena[idx]
	}
	var attrArena []xml.Attr
	var rawAttrArena []xml.Attr
	var tokBytesArena []byte
	var tokAccum []byte
	copyTokBytes := func(b []byte) []byte {
		if len(b) == 0 {
			return nil
		}
		if len(b) > 4096 {
			return bytes.Clone(b)
		}
		if len(tokBytesArena)+len(b) > cap(tokBytesArena) {
			tokBytesArena = make([]byte, 0, 4096)
		}
		base := len(tokBytesArena)
		tokBytesArena = append(tokBytesArena, b...)
		return tokBytesArena[base : base+len(b) : base+len(b)]
	}
	count := 0
	started := false
	processedBytes := 0
	nextCheck := 0
	for {
		if src.pos >= src.end {
			if src.eof {
				break
			}
			if err := src.fill(1); err != nil {
				return nil, err
			}
			if src.pos >= src.end {
				break
			}
		}
		if hasCancel && processedBytes >= nextCheck {
			nextCheck = processedBytes + 4096
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
		}
		if src.buf[src.pos] != '<' {
			if !hasVisit {
				lt := bytes.IndexByte(src.buf[src.pos:src.end], '<')
				var chunk []byte
				if lt >= 0 {
					chunk = src.buf[src.pos : src.pos+lt]
					src.pos += lt
				} else if src.eof {
					if src.readErr != nil {
						return nil, src.readErr
					}
					chunk = src.buf[src.pos:src.end]
					src.pos = src.end
				} else if len(scratch.stack) == 0 {
					chunk = src.buf[src.pos:src.end]
					src.pos = src.end
				} else {
					cut := fastXMLSafeCut(src.buf, src.pos, src.end, 2, true)
					if cut == src.pos {
						if err := src.fill(src.end - src.pos + 1); err != nil {
							return nil, err
						}
						continue
					}
					chunk = src.buf[src.pos:cut]
					src.pos = cut
				}
				processedBytes += len(chunk)
				if len(scratch.stack) == 0 {
					if !xmlWhitespaceBytes(chunk) {
						return nil, fmt.Errorf("%w: text outside XML root", ErrInvalid)
					}
				} else {
					decodedBytes, nextBuf, err := decodeFastXMLTextBytes(chunk, scratch.decodeBuf)
					scratch.decodeBuf = nextBuf
					if err != nil {
						return nil, err
					}
					if tree {
						appendFastXMLFrameText(&scratch.stack[len(scratch.stack)-1], decodedBytes, &localIntern, &decodedHasNonWSText)
					}
				}
				started = true
				continue
			}
			tokStart := src.offset()
			lt := bytes.IndexByte(src.buf[src.pos:src.end], '<')
			if lt >= 0 || src.eof {
				var chunk []byte
				if lt >= 0 {
					chunk = src.buf[src.pos : src.pos+lt]
					src.pos += lt
				} else {
					if src.readErr != nil {
						return nil, src.readErr
					}
					chunk = src.buf[src.pos:src.end]
					src.pos = src.end
				}
				processedBytes += len(chunk)
				var tokData []byte
				var curNode *xmlElement
				if len(scratch.stack) == 0 {
					if !xmlWhitespaceBytes(chunk) {
						return nil, fmt.Errorf("%w: text outside XML root", ErrInvalid)
					}
					norm, nextBuf := normalizeFastXMLWhitespaceCR(chunk, scratch.decodeBuf)
					scratch.decodeBuf = nextBuf
					tokData = copyTokBytes(norm)
				} else {
					curNode = scratch.stack[len(scratch.stack)-1].node
					decodedBytes, nextBuf, err := decodeFastXMLTextBytes(chunk, scratch.decodeBuf)
					scratch.decodeBuf = nextBuf
					if err != nil {
						return nil, err
					}
					if tree {
						appendFastXMLFrameText(&scratch.stack[len(scratch.stack)-1], decodedBytes, &localIntern, &decodedHasNonWSText)
					}
					tokData = copyTokBytes(decodedBytes)
				}
				if hasCancel {
					if err := checkContext(ctx); err != nil {
						return nil, err
					}
				}
				if err := visit(xml.CharData(tokData), curNode, tokStart, src.offset()); err != nil {
					return nil, err
				}
				started = true
				continue
			}
			tokAccum = tokAccum[:0]
			outside := len(scratch.stack) == 0
			for {
				lt = bytes.IndexByte(src.buf[src.pos:src.end], '<')
				var chunk []byte
				done := false
				if lt >= 0 {
					chunk = src.buf[src.pos : src.pos+lt]
					src.pos += lt
					done = true
				} else if src.eof {
					if src.readErr != nil {
						return nil, src.readErr
					}
					chunk = src.buf[src.pos:src.end]
					src.pos = src.end
					done = true
				} else {
					safeMargin := 2
					if outside {
						safeMargin = 1
					}
					cut := fastXMLSafeCut(src.buf, src.pos, src.end, safeMargin, !outside)
					if cut == src.pos {
						if err := src.fill(src.end - src.pos + 1); err != nil {
							return nil, err
						}
						continue
					}
					chunk = src.buf[src.pos:cut]
					src.pos = cut
				}
				processedBytes += len(chunk)
				if outside {
					if !xmlWhitespaceBytes(chunk) {
						return nil, fmt.Errorf("%w: text outside XML root", ErrInvalid)
					}
					norm, nextBuf := normalizeFastXMLWhitespaceCR(chunk, scratch.decodeBuf)
					scratch.decodeBuf = nextBuf
					tokAccum = append(tokAccum, norm...)
				} else {
					decodedBytes, nextBuf, err := decodeFastXMLTextBytes(chunk, scratch.decodeBuf)
					scratch.decodeBuf = nextBuf
					if err != nil {
						return nil, err
					}
					if tree {
						appendFastXMLFrameText(&scratch.stack[len(scratch.stack)-1], decodedBytes, &localIntern, &decodedHasNonWSText)
					}
					tokAccum = append(tokAccum, decodedBytes...)
				}
				if done {
					break
				}
				if err := src.fill(src.end - src.pos + 1); err != nil {
					return nil, err
				}
			}
			var curNode *xmlElement
			if !outside {
				curNode = scratch.stack[len(scratch.stack)-1].node
			}
			if hasCancel {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
			}
			if err := visit(xml.CharData(copyTokBytes(tokAccum)), curNode, tokStart, src.offset()); err != nil {
				return nil, err
			}
			started = true
			continue
		}
		if src.end-src.pos < 2 {
			if err := src.fill(2); err != nil {
				return nil, err
			}
			if src.end-src.pos < 2 {
				return nil, fmt.Errorf("%w: unexpected EOF after <", ErrInvalid)
			}
		}
		switch src.buf[src.pos+1] {
		case '!':
			if src.end-src.pos < 9 && !src.eof {
				if err := src.fill(9); err != nil {
					return nil, err
				}
			}
			if bytes.HasPrefix(src.buf[src.pos:src.end], xmlCommentPrefix) {
				tokStart := src.offset()
				src.pos += 4
				if hasVisit {
					tokAccum = tokAccum[:0]
				}
				var singleBody []byte
				multiChunk := false
				for {
					end := bytes.Index(src.buf[src.pos:src.end], xmlCommentSuffix)
					if end >= 0 {
						body := src.buf[src.pos : src.pos+end]
						if bytes.Contains(body, xmlCommentDashDash) || len(body) > 0 && body[len(body)-1] == '-' || !xmlValidBytes(body) {
							return nil, fmt.Errorf("%w: invalid XML comment", ErrInvalid)
						}
						if hasVisit {
							if multiChunk {
								tokAccum = append(tokAccum, body...)
							} else {
								singleBody = body
							}
						}
						processedBytes += end + 7
						src.pos += end + 3
						break
					}
					if src.eof {
						if src.readErr != nil {
							return nil, src.readErr
						}
						return nil, fmt.Errorf("%w: unclosed XML comment", ErrInvalid)
					}
					cut := fastXMLSafeCut(src.buf, src.pos, src.end, 4, false)
					if cut > src.pos {
						seg := src.buf[src.pos:cut]
						if bytes.Contains(seg, xmlCommentDashDash) || !xmlValidBytes(seg) {
							return nil, fmt.Errorf("%w: invalid XML comment", ErrInvalid)
						}
						if hasVisit {
							tokAccum = append(tokAccum, seg...)
							multiChunk = true
						}
						processedBytes += len(seg)
						src.pos = cut
					}
					if err := src.fill(src.end - src.pos + 1); err != nil {
						return nil, err
					}
				}
				if hasVisit {
					var curNode *xmlElement
					if len(scratch.stack) > 0 {
						curNode = scratch.stack[len(scratch.stack)-1].node
					}
					commentBody := singleBody
					if multiChunk {
						commentBody = tokAccum
					}
					if hasCancel {
						if err := checkContext(ctx); err != nil {
							return nil, err
						}
					}
					if err := visit(xml.Comment(copyTokBytes(commentBody)), curNode, tokStart, src.offset()); err != nil {
						return nil, err
					}
				}
				started = true
				continue
			}
			if bytes.HasPrefix(src.buf[src.pos:src.end], xmlCDATAPrefix) {
				if len(scratch.stack) == 0 {
					return nil, fmt.Errorf("%w: text outside XML root", ErrInvalid)
				}
				tokStart := src.offset()
				src.pos += 9
				frame := &scratch.stack[len(scratch.stack)-1]
				if hasVisit {
					tokAccum = tokAccum[:0]
				}
				var singleCDATA []byte
				multiChunk := false
				for {
					end := bytes.Index(src.buf[src.pos:src.end], xmlCDATASuffix)
					if end >= 0 {
						decodedBytes, nextBuf, err := decodeFastXMLCDATABytes(src.buf[src.pos:src.pos+end], scratch.decodeBuf)
						scratch.decodeBuf = nextBuf
						if err != nil {
							return nil, err
						}
						if tree {
							appendFastXMLFrameText(frame, decodedBytes, &localIntern, &decodedHasNonWSText)
						}
						if hasVisit {
							if multiChunk {
								tokAccum = append(tokAccum, decodedBytes...)
							} else {
								singleCDATA = decodedBytes
							}
						}
						processedBytes += end + 12
						src.pos += end + 3
						break
					}
					if src.eof {
						if src.readErr != nil {
							return nil, src.readErr
						}
						return nil, fmt.Errorf("%w: unclosed XML CDATA", ErrInvalid)
					}
					cut := fastXMLSafeCut(src.buf, src.pos, src.end, 3, false)
					if cut > src.pos {
						decodedBytes, nextBuf, err := decodeFastXMLCDATABytes(src.buf[src.pos:cut], scratch.decodeBuf)
						scratch.decodeBuf = nextBuf
						if err != nil {
							return nil, err
						}
						if tree {
							appendFastXMLFrameText(frame, decodedBytes, &localIntern, &decodedHasNonWSText)
						}
						if hasVisit {
							tokAccum = append(tokAccum, decodedBytes...)
							multiChunk = true
						}
						processedBytes += cut - src.pos
						src.pos = cut
					}
					if err := src.fill(src.end - src.pos + 1); err != nil {
						return nil, err
					}
				}
				if hasVisit {
					cdataBody := singleCDATA
					if multiChunk {
						cdataBody = tokAccum
					}
					if hasCancel {
						if err := checkContext(ctx); err != nil {
							return nil, err
						}
					}
					if err := visit(xml.CharData(copyTokBytes(cdataBody)), frame.node, tokStart, src.offset()); err != nil {
						return nil, err
					}
				}
				started = true
				continue
			}
			return nil, fmt.Errorf("%w: XML document type declarations are forbidden", ErrInvalid)
		case '?':
			piStart := src.pos
			searchFrom := src.pos + 2
			end := -1
			for {
				if idx := bytes.Index(src.buf[searchFrom:src.end], xmlPISuffix); idx >= 0 {
					end = (searchFrom - piStart - 2) + idx
					break
				}
				if src.eof {
					if src.readErr != nil {
						return nil, src.readErr
					}
					return nil, fmt.Errorf("%w: unclosed XML processing instruction", ErrInvalid)
				}
				searchFrom = max(piStart+2, src.end-1)
				shift, err := src.fillFrom(piStart, (src.end-piStart)+1)
				piStart -= shift
				searchFrom -= shift
				if err != nil {
					return nil, err
				}
			}
			tokStart := src.baseOff + int64(piStart)
			piRaw := src.buf[piStart : piStart+2+end+2]
			inner := src.buf[piStart+2 : piStart+2+end]
			if !xmlValidBytes(inner) {
				return nil, fmt.Errorf("%w: invalid XML processing instruction", ErrInvalid)
			}
			tEnd := 0
			for tEnd < len(inner) && !xmlSpace(inner[tEnd]) {
				tEnd++
			}
			target := string(inner[:tEnd])
			if !xmlNCName(target) {
				return nil, fmt.Errorf("%w: invalid XML processing instruction", ErrInvalid)
			}
			sep := 2 + len(target)
			if sep >= len(piRaw) || !xmlSpace(piRaw[sep]) && !bytes.Equal(piRaw[sep:], xmlPISuffix) {
				return nil, fmt.Errorf("%w: invalid XML processing instruction", ErrInvalid)
			}
			inst := bytes.TrimLeft(inner[tEnd:], " \t\r\n")
			if strings.EqualFold(target, "xml") {
				if started || target != "xml" {
					return nil, fmt.Errorf("%w: misplaced XML declaration", ErrInvalid)
				}
				if err := xmlDeclaration(inst, encoding); err != nil {
					return nil, err
				}
			}
			processedBytes += 2 + end + 2
			src.pos = piStart + 2 + end + 2
			if hasVisit {
				var curNode *xmlElement
				if len(scratch.stack) > 0 {
					curNode = scratch.stack[len(scratch.stack)-1].node
				}
				if hasCancel {
					if err := checkContext(ctx); err != nil {
						return nil, err
					}
				}
				if err := visit(xml.ProcInst{Target: target, Inst: copyTokBytes(inst)}, curNode, tokStart, src.offset()); err != nil {
					return nil, err
				}
			}
			started = true
			continue
		case '/':
			tokStart := src.offset()
			src.pos += 2
			endSp, endLoc, err := src.scanQName()
			if err != nil {
				return nil, err
			}
			if len(scratch.stack) == 0 {
				return nil, fmt.Errorf("%w: mismatched XML end element", ErrInvalid)
			}
			topIdx := len(scratch.stack) - 1
			top := &scratch.stack[topIdx]
			if len(top.rawName.Space) != len(endSp) || top.rawName.Space != string(endSp) || len(top.rawName.Local) != len(endLoc) || top.rawName.Local != string(endLoc) {
				return nil, fmt.Errorf("%w: mismatched XML end element", ErrInvalid)
			}
			if _, err := src.skipSpaces(); err != nil {
				return nil, err
			}
			if src.pos >= src.end || src.buf[src.pos] != '>' {
				if src.readErr != nil {
					return nil, src.readErr
				}
				return nil, fmt.Errorf("%w: unclosed XML end tag", ErrInvalid)
			}
			src.pos++
			endNode := top.node
			endRawName := top.rawName
			if tree && len(top.textBuf) != 0 {
				top.node.Text = internFastXMLText(top.textBuf, &localIntern)
				if cap(top.textBuf) > 16<<10 {
					top.textBuf = nil
				} else {
					top.textBuf = top.textBuf[:0]
				}
			}
			top.node = nil
			top.rawName = xml.Name{}
			top.hasText = false
			scratch.stack = scratch.stack[:topIdx]
			processedBytes += len(endSp) + len(endLoc) + 3
			if hasVisit {
				if hasCancel {
					if err := checkContext(ctx); err != nil {
						return nil, err
					}
				}
				if err := visit(xml.EndElement{Name: endRawName}, endNode, tokStart, src.offset()); err != nil {
					return nil, err
				}
			}
			started = true
			continue
		}
		tokStart := src.offset()
		src.pos++
		rawSp, rawLoc, err := src.scanQName()
		if err != nil {
			return nil, err
		}
		rawName := xml.Name{Local: internFastXMLName(rawLoc, &localIntern)}
		if len(rawSp) > 0 {
			rawName.Space = internFastXMLName(rawSp, &localIntern)
		}
		processedBytes += len(rawSp) + len(rawLoc) + 2
		if tree && !decodedHasResources && (rawName.Local == "ResourceDictionary" || rawName.Local == "FixedPage.Resources" || rawName.Local == "Canvas.Resources" || strings.HasSuffix(rawName.Local, ".Resources")) {
			decodedHasResources = true
		}
		scratch.attrScratch = scratch.attrScratch[:0]
		selfClosing := false
		for {
			hadWS, wsErr := src.skipSpaces()
			if wsErr != nil {
				return nil, wsErr
			}
			if src.pos >= src.end {
				if src.readErr != nil {
					return nil, src.readErr
				}
				return nil, fmt.Errorf("%w: incomplete start tag", ErrInvalid)
			}
			if src.buf[src.pos] == '>' {
				src.pos++
				break
			}
			if src.buf[src.pos] == '/' {
				if src.end-src.pos < 2 {
					if err := src.fill(2); err != nil {
						return nil, err
					}
				}
				if src.end-src.pos < 2 || src.buf[src.pos+1] != '>' {
					return nil, fmt.Errorf("%w: malformed empty XML element", ErrInvalid)
				}
				selfClosing = true
				src.pos += 2
				break
			}
			if !hadWS {
				return nil, fmt.Errorf("%w: missing whitespace between XML attributes", ErrInvalid)
			}
			attrSp, attrLoc, attrErr := src.scanQName()
			if attrErr != nil {
				return nil, attrErr
			}
			attrName := xml.Name{Local: internFastXMLName(attrLoc, &localIntern)}
			if len(attrSp) > 0 {
				attrName.Space = internFastXMLName(attrSp, &localIntern)
			}
			if _, wsErr := src.skipSpaces(); wsErr != nil {
				return nil, wsErr
			}
			if src.pos >= src.end || src.buf[src.pos] != '=' {
				if src.readErr != nil {
					return nil, src.readErr
				}
				return nil, fmt.Errorf("%w: missing XML attribute assignment", ErrInvalid)
			}
			src.pos++
			if _, wsErr := src.skipSpaces(); wsErr != nil {
				return nil, wsErr
			}
			if src.pos >= src.end || src.buf[src.pos] != '"' && src.buf[src.pos] != '\'' {
				if src.readErr != nil {
					return nil, src.readErr
				}
				return nil, fmt.Errorf("%w: unquoted XML attribute", ErrInvalid)
			}
			quote := src.buf[src.pos]
			src.pos++
			valStart := src.pos
			searchFrom := valStart
			valEnd := -1
			for {
				if qIdx := bytes.IndexByte(src.buf[searchFrom:src.end], quote); qIdx >= 0 {
					valEnd = searchFrom + qIdx
					break
				}
				if src.eof {
					if src.readErr != nil {
						return nil, src.readErr
					}
					return nil, fmt.Errorf("%w: incomplete XML attribute", ErrInvalid)
				}
				searchFrom = src.end
				shift, fErr := src.fillFrom(valStart, (src.end-valStart)+1)
				valStart -= shift
				searchFrom -= shift
				if fErr != nil {
					return nil, fErr
				}
			}
			src.pos = valEnd + 1
			val, nextBuf, valErr := decodeFastXMLAttrBytes(src.buf[valStart:valEnd], scratch.decodeBuf, &localIntern)
			scratch.decodeBuf = nextBuf
			if valErr != nil {
				return nil, valErr
			}
			processedBytes += (valEnd - valStart) + len(attrSp) + len(attrLoc) + 4
			if tree {
				if !decodedHasNames && attrName.Local == "Name" && attrName.Space == "" {
					decodedHasNames = true
				}
				if !decodedHasResources {
					if attrName.Local == "Key" || attrName.Local == "Visual" || attrName.Local == "OpacityMask" {
						decodedHasResources = true
					} else if len(val) >= 15 && strings.HasPrefix(strings.TrimLeft(val, " \t\r\n"), "{StaticResource") {
						decodedHasResources = true
					}
				}
			}
			scratch.attrScratch = append(scratch.attrScratch, xml.Attr{Name: attrName, Value: val})
		}
		tokEnd := src.offset()
		count++
		if count > limits.MaxXMLNodes || len(scratch.stack) >= limits.MaxXMLDepth {
			return nil, fmt.Errorf("%w: XML complexity", ErrLimit)
		}
		node := allocNode(len(scratch.stack))
		var rawAttrs []xml.Attr
		if len(scratch.attrScratch) > 0 {
			need := len(scratch.attrScratch)
			if !tree && !hasVisit && len(scratch.stack) > 0 {
				node.Attr = scratch.attrScratch
			} else {
				if len(attrArena)+need > cap(attrArena) {
					nextCap := max(need, min(max(32, hintBytes/64), 512))
					if cap(attrArena) > 0 {
						nextCap = max(need, min(cap(attrArena)*2, 512))
					}
					attrArena = make([]xml.Attr, 0, nextCap)
				}
				base := len(attrArena)
				attrArena = attrArena[:base+need]
				copy(attrArena[base:], scratch.attrScratch)
				node.Attr = attrArena[base : base+need : base+need]
			}
			if hasVisit {
				if len(rawAttrArena)+need > cap(rawAttrArena) {
					nextCap := max(need, min(max(32, hintBytes/64), 512))
					if cap(rawAttrArena) > 0 {
						nextCap = max(need, min(cap(rawAttrArena)*2, 512))
					}
					rawAttrArena = make([]xml.Attr, 0, nextCap)
				}
				rBase := len(rawAttrArena)
				rawAttrArena = rawAttrArena[:rBase+need]
				copy(rawAttrArena[rBase:], scratch.attrScratch)
				rawAttrs = rawAttrArena[rBase : rBase+need : rBase+need]
			}
		} else {
			node.Attr = emptyXMLAttrs
		}
		if len(scratch.stack) > 0 {
			parent := scratch.stack[len(scratch.stack)-1].node
			node.Namespaces = parent.Namespaces
			node.namespaceOwner = parent.namespaceOwner
			if tree {
				parent.Children = append(parent.Children, node)
			}
		} else if root != nil {
			return nil, fmt.Errorf("%w: multiple XML roots", ErrInvalid)
		} else {
			node.Namespaces = map[string]string{"xml": xmlNamespace}
			node.namespaceOwner = node
			namespaceWork++
			root = node
		}
		useMap := len(node.Attr) > 12
		if useMap {
			if scratch.seen == nil {
				scratch.seen = make(map[xml.Name]bool, len(node.Attr))
			} else {
				clear(scratch.seen)
			}
		}
		declarations := false
		for i, attr := range node.Attr {
			if useMap {
				if scratch.seen[attr.Name] {
					return nil, fmt.Errorf("%w: duplicate XML attribute %s", ErrInvalid, attr.Name.Local)
				}
				scratch.seen[attr.Name] = true
			} else {
				for j := range i {
					if node.Attr[j].Name == attr.Name {
						return nil, fmt.Errorf("%w: duplicate XML attribute %s", ErrInvalid, attr.Name.Local)
					}
				}
			}
			if attr.Name.Space == "xmlns" || attr.Name.Space == "" && attr.Name.Local == "xmlns" {
				if !declarations && len(scratch.stack) > 0 {
					parent := node.Namespaces
					if len(parent) > namespaceLimit-namespaceWork {
						return nil, fmt.Errorf("%w: XML namespace copy budget", ErrLimit)
					}
					namespaceWork += len(parent)
					node.Namespaces = make(map[string]string, len(parent)+1)
					node.namespaceOwner = node
					maps.Copy(node.Namespaces, parent)
				}
				declarations = true
				prefix := attr.Name.Local
				if attr.Name.Space == "" {
					prefix = ""
				}
				if _, exists := node.Namespaces[prefix]; !exists {
					if namespaceWork == namespaceLimit {
						return nil, fmt.Errorf("%w: XML namespace binding budget", ErrLimit)
					}
					namespaceWork++
				}
				if err := xmlBindNamespace(node.Namespaces, prefix, attr.Value); err != nil {
					return nil, err
				}
				if attr.Value != "" {
					recordNS(attr.Value)
				}
			}
		}
		node.Name, err = xmlExpandedName(node.Namespaces, rawName, true)
		if err != nil {
			return nil, err
		}
		recordNS(node.Name.Space)
		if useMap {
			clear(scratch.seen)
		}
		for i, attr := range node.Attr {
			if attr.Name.Space == "xmlns" {
				node.Attr[i].Name.Space = xmlnsNamespace
				continue
			}
			if attr.Name.Space == "" && attr.Name.Local == "xmlns" {
				continue
			}
			expanded, err := xmlExpandedName(node.Namespaces, attr.Name, false)
			if err != nil {
				return nil, err
			}
			if useMap {
				if scratch.seen[expanded] {
					return nil, fmt.Errorf("%w: duplicate expanded attribute %s", ErrInvalid, expanded.Local)
				}
				scratch.seen[expanded] = true
			} else {
				for j := range i {
					prev := node.Attr[j].Name
					if prev.Space == xmlnsNamespace || prev.Space == "" && prev.Local == "xmlns" {
						continue
					}
					if prev == expanded {
						return nil, fmt.Errorf("%w: duplicate expanded attribute %s", ErrInvalid, expanded.Local)
					}
				}
			}
			node.Attr[i].Name = expanded
			if expanded.Space != "" {
				recordNS(expanded.Space)
			}
		}
		if hasVisit {
			if hasCancel {
				if err := checkContext(ctx); err != nil {
					return nil, err
				}
			}
			if err := visit(xml.StartElement{Name: rawName, Attr: rawAttrs}, node, tokStart, tokEnd); err != nil {
				return nil, err
			}
			if selfClosing {
				if hasCancel {
					if err := checkContext(ctx); err != nil {
						return nil, err
					}
				}
				if err := visit(xml.EndElement{Name: rawName}, node, tokEnd, tokEnd); err != nil {
					return nil, err
				}
			}
		}
		if !selfClosing {
			nextIdx := len(scratch.stack)
			if nextIdx < cap(scratch.stack) {
				scratch.stack = scratch.stack[:nextIdx+1]
				scratch.stack[nextIdx].node = node
				scratch.stack[nextIdx].rawName = rawName
				scratch.stack[nextIdx].textBuf = scratch.stack[nextIdx].textBuf[:0]
				scratch.stack[nextIdx].hasText = false
			} else {
				scratch.stack = append(scratch.stack, xmlStackFrame{node: node, rawName: rawName})
			}
		}
		started = true
	}
	if src.readErr != nil {
		return nil, src.readErr
	}
	if hasCancel {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
	}
	if root == nil {
		return nil, fmt.Errorf("%w: empty XML", ErrInvalid)
	}
	if len(scratch.stack) != 0 {
		return nil, fmt.Errorf("%w: unclosed XML element", ErrInvalid)
	}
	if tree {
		root.decoded = &xmlDecodedMeta{
			hasMCE:       decodedHasMCE,
			hasResources: decodedHasResources,
			hasNames:     decodedHasNames,
			hasNonWSText: decodedHasNonWSText,
			namespaces:   decodedNS,
		}
	}
	return root, nil
}

// xmlSplitEncodingAndBOM 识别编码并去除BOM；UTF-8推迟字符合法性校验至词法单遍扫描，UTF-16单遍转码校验
// 入参: data 原始XML数据, maxBytes 转换后UTF-8字节上限，零表示不限制
// 返回: []byte UTF-8数据, string 编码名称, bool 是否已完成全量UTF-8合法性校验, error 编码、非法字符或资源上限错误
func xmlSplitEncodingAndBOM(data []byte, maxBytes int64) ([]byte, string, bool, error) {
	encoding, bom := xmlInputEncoding(data)
	if encoding == "utf-8" {
		decoded := data[bom:]
		if maxBytes > 0 && int64(len(decoded)) > maxBytes {
			return nil, "", false, fmt.Errorf("%w: decoded XML exceeds MaxPartBytes", ErrLimit)
		}
		return decoded, encoding, false, nil
	}
	decoded, enc, err := xmlDecodedUTF8WithLimit(data, maxBytes)
	if err != nil {
		return nil, "", false, err
	}
	return decoded, enc, true, nil
}

// xmlDecodedUTF8 校验输入编码与字节序标记并转换为合法XML字符的UTF-8字节
// 入参: data 原始XML数据
// 返回: []byte UTF-8数据, string 编码名称, error 编码或非法字符错误
func xmlDecodedUTF8(data []byte) ([]byte, string, error) {
	return xmlDecodedUTF8WithLimit(data, 0)
}

// xmlDecodedUTF8WithLimit 在可选字节上限约束下校验输入编码并单遍转换为合法XML字符的UTF-8字节
// 入参: data 原始XML数据, maxBytes 转换后UTF-8字节上限，零表示不限制
// 返回: []byte UTF-8数据, string 编码名称, error 编码、非法字符或资源上限错误
func xmlDecodedUTF8WithLimit(data []byte, maxBytes int64) ([]byte, string, error) {
	encoding, bom := xmlInputEncoding(data)
	if encoding == "utf-8" {
		decoded := data[bom:]
		if maxBytes > 0 && int64(len(decoded)) > maxBytes {
			return nil, "", fmt.Errorf("%w: decoded XML exceeds MaxPartBytes", ErrLimit)
		}
		if err := validateUTF8XMLBytes(decoded); err != nil {
			return nil, "", err
		}
		return decoded, encoding, nil
	}
	if bom == 0 {
		return nil, "", fmt.Errorf("%w: UTF-16 requires a byte order mark", ErrInvalid)
	}
	if (len(data)-bom)%2 != 0 {
		return nil, "", fmt.Errorf("%w: truncated UTF-16", ErrInvalid)
	}
	little := encoding == "utf-16le"
	output := make([]byte, 0, len(data))
	var high rune
	for i := bom; i < len(data); i += 2 {
		value := rune(data[i])<<8 | rune(data[i+1])
		if little {
			value = rune(data[i+1])<<8 | rune(data[i])
		}
		if high != 0 {
			if value < 0xdc00 || value > 0xdfff {
				return nil, "", fmt.Errorf("%w: invalid UTF-16 surrogate", ErrInvalid)
			}
			value = 0x10000 + (high-0xd800)*0x400 + value - 0xdc00
			high = 0
		} else if value >= 0xd800 && value <= 0xdbff {
			high = value
			continue
		} else if value >= 0xdc00 && value <= 0xdfff {
			return nil, "", fmt.Errorf("%w: invalid UTF-16 surrogate", ErrInvalid)
		}
		if value < 0x20 && value != '\t' && value != '\r' && value != '\n' || value == 0xfffe || value == 0xffff {
			return nil, "", fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, value)
		}
		output = utf8.AppendRune(output, value)
		if maxBytes > 0 && int64(len(output)) > maxBytes {
			return nil, "", fmt.Errorf("%w: decoded XML exceeds MaxPartBytes", ErrLimit)
		}
	}
	if high != 0 {
		return nil, "", fmt.Errorf("%w: incomplete UTF-16 surrogate", ErrInvalid)
	}
	return output, encoding, nil
}

// parseXMLTokens 共用完整及前向输入的词元、命名空间、属性规范化和复杂度校验
// 入参: input 已转换UTF-8的输入, encoding 原编码, limits 资源上限, visit 可选范围访问函数, tree 是否保留完整树
// 返回: *xmlElement 根元素，词元模式不保留子元素及文本，失败为nil, error XML、资源、输入或访问错误
func parseXMLTokens(input *xmlTokenInput, encoding string, limits Limits, visit xmlTokenSpanVisitor, tree bool) (*xmlElement, error) {
	namespaceLimit := limits.MaxXMLBindings
	if namespaceLimit == 0 {
		namespaceLimit = DefaultLimits().MaxXMLBindings
	}
	if namespaceLimit < 1 {
		return nil, fmt.Errorf("%w: XML namespace binding limit", ErrInvalid)
	}
	namespaceWork := 0
	d := xml.NewDecoder(input)
	d.CharsetReader = func(charset string, input io.Reader) (io.Reader, error) {
		if encoding != "utf-8" && strings.EqualFold(charset, "utf-16") {
			return input, nil
		}
		if encoding == "utf-8" && strings.EqualFold(charset, "utf-16") {
			return nil, fmt.Errorf("%w: XML encoding declaration differs from input", ErrInvalid)
		}
		return nil, fmt.Errorf("%w: XML encoding %q", ErrUnsupported, charset)
	}
	var root *xmlElement
	var stack []xmlStackFrame
	var decodedNS []string
	decodedHasMCE := false
	decodedHasResources := false
	decodedHasNames := false
	decodedHasNonWSText := false
	recordNS := func(space string) {
		if space == mcNamespace {
			decodedHasMCE = true
			return
		}
		if space == xmlNamespace {
			return
		}
		for _, existing := range decodedNS {
			if existing == space {
				return
			}
		}
		decodedNS = append(decodedNS, space)
	}
	count := 0
	started := false
	for {
		start := d.InputOffset()
		token, err := d.RawToken()
		if err == io.EOF {
			break
		}
		if err != nil {
			if errors.Is(err, ErrLimit) || errors.Is(err, ErrUnsupported) || errors.Is(err, ErrInvalid) || errors.Is(err, ErrClosed) || errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
				return nil, err
			}
			return nil, fmt.Errorf("%w: %w", ErrInvalid, err)
		}
		event := token
		var current *xmlElement
		switch token := token.(type) {
		case xml.StartElement:
			fixed, err := normalizeXMLStart(input.span(start, d.InputOffset()))
			if err != nil {
				return nil, err
			}
			if fixed != nil {
				reparsed, err := xml.NewDecoder(bytes.NewReader(fixed)).RawToken()
				if err != nil {
					return nil, fmt.Errorf("%w: invalid normalized start tag", ErrInvalid)
				}
				token = reparsed.(xml.StartElement)
			}
			count++
			if count > limits.MaxXMLNodes || len(stack) >= limits.MaxXMLDepth {
				return nil, fmt.Errorf("%w: XML complexity", ErrLimit)
			}
			if visit != nil {
				event = xml.CopyToken(token)
			}
			node := &xmlElement{Attr: token.Attr}
			current = node
			if len(stack) > 0 {
				parent := stack[len(stack)-1].node
				node.Namespaces = parent.Namespaces
				node.namespaceOwner = parent.namespaceOwner
				if tree {
					parent.Children = append(parent.Children, node)
				}
			} else if root != nil {
				return nil, fmt.Errorf("%w: multiple XML roots", ErrInvalid)
			} else {
				node.Namespaces = map[string]string{"xml": xmlNamespace}
				node.namespaceOwner = node
				namespaceWork++
				root = node
			}
			var seen map[xml.Name]bool
			useMap := len(node.Attr) > 12
			if useMap {
				seen = make(map[xml.Name]bool, len(node.Attr))
			}
			declarations := false
			for i, attr := range node.Attr {
				if useMap {
					if seen[attr.Name] {
						return nil, fmt.Errorf("%w: duplicate XML attribute %s", ErrInvalid, attr.Name.Local)
					}
					seen[attr.Name] = true
				} else {
					for j := range i {
						if node.Attr[j].Name == attr.Name {
							return nil, fmt.Errorf("%w: duplicate XML attribute %s", ErrInvalid, attr.Name.Local)
						}
					}
				}
				if attr.Name.Space == "xmlns" || attr.Name.Space == "" && attr.Name.Local == "xmlns" {
					if !declarations && len(stack) > 0 {
						parent := node.Namespaces
						if len(parent) > namespaceLimit-namespaceWork {
							return nil, fmt.Errorf("%w: XML namespace copy budget", ErrLimit)
						}
						namespaceWork += len(parent)
						node.Namespaces = make(map[string]string, len(parent)+1)
						node.namespaceOwner = node
						maps.Copy(node.Namespaces, parent)
					}
					declarations = true
					prefix := attr.Name.Local
					if attr.Name.Space == "" {
						prefix = ""
					}
					if _, exists := node.Namespaces[prefix]; !exists {
						if namespaceWork == namespaceLimit {
							return nil, fmt.Errorf("%w: XML namespace binding budget", ErrLimit)
						}
						namespaceWork++
					}
					if err := xmlBindNamespace(node.Namespaces, prefix, attr.Value); err != nil {
						return nil, err
					}
					if attr.Value != "" {
						recordNS(attr.Value)
					}
				}
			}
			node.Name, err = xmlExpandedName(node.Namespaces, token.Name, true)
			if err != nil {
				return nil, err
			}
			recordNS(node.Name.Space)
			if !decodedHasResources && (node.Name.Local == "FixedPage.Resources" || node.Name.Local == "Canvas.Resources" || node.Name.Local == "ResourceDictionary" || strings.HasSuffix(node.Name.Local, ".Resources")) {
				decodedHasResources = true
			}
			if useMap {
				clear(seen)
			}
			for i, attr := range node.Attr {
				if attr.Name.Space == "xmlns" {
					node.Attr[i].Name.Space = xmlnsNamespace
					continue
				}
				if attr.Name.Space == "" && attr.Name.Local == "xmlns" {
					continue
				}
				name, err := xmlExpandedName(node.Namespaces, attr.Name, false)
				if err != nil {
					return nil, err
				}
				if useMap {
					if seen[name] {
						return nil, fmt.Errorf("%w: duplicate expanded attribute %s", ErrInvalid, name.Local)
					}
					seen[name] = true
				} else {
					for j := range i {
						prev := node.Attr[j].Name
						if prev.Space == xmlnsNamespace || prev.Space == "" && prev.Local == "xmlns" {
							continue
						}
						if prev == name {
							return nil, fmt.Errorf("%w: duplicate expanded attribute %s", ErrInvalid, name.Local)
						}
					}
				}
				node.Attr[i].Name = name
				if !decodedHasNames && name.Space == "" && name.Local == "Name" {
					decodedHasNames = true
				}
				if !decodedHasResources {
					if name.Local == "Key" || name.Local == "Visual" || name.Local == "OpacityMask" {
						decodedHasResources = true
					} else if len(attr.Value) >= 15 && strings.HasPrefix(strings.TrimLeft(attr.Value, " \t\r\n"), "{StaticResource") {
						decodedHasResources = true
					}
				}
				if name.Space != "" {
					recordNS(name.Space)
				}
			}
			stack = append(stack, xmlStackFrame{node: node, rawName: token.Name})
		case xml.EndElement:
			if len(stack) == 0 || stack[len(stack)-1].rawName != token.Name {
				return nil, fmt.Errorf("%w: mismatched XML end element", ErrInvalid)
			}
			top := &stack[len(stack)-1]
			node := top.node
			current = node
			if len(top.textBuf) != 0 {
				node.Text = string(top.textBuf)
				top.textBuf = nil
			}
			top.node = nil
			stack = stack[:len(stack)-1]
		case xml.CharData:
			if len(stack) == 0 {
				if !xmlWhitespaceBytes(input.span(start, d.InputOffset())) {
					return nil, fmt.Errorf("%w: text outside XML root", ErrInvalid)
				}
			} else if tree {
				top := &stack[len(stack)-1]
				top.textBuf = append(top.textBuf, token...)
				if !decodedHasNonWSText && !xmlWhitespaceBytes(token) {
					decodedHasNonWSText = true
				}
			}
		case xml.Directive:
			return nil, fmt.Errorf("%w: XML document type declarations are forbidden", ErrInvalid)
		case xml.ProcInst:
			raw := input.span(start, d.InputOffset())
			separator := 2 + len(token.Target)
			if !xmlNCName(token.Target) || separator >= len(raw) || !xmlSpace(raw[separator]) && string(raw[separator:]) != "?>" {
				return nil, fmt.Errorf("%w: invalid XML processing instruction", ErrInvalid)
			}
			if strings.EqualFold(token.Target, "xml") {
				if started || token.Target != "xml" {
					return nil, fmt.Errorf("%w: misplaced XML declaration", ErrInvalid)
				}
				if err := xmlDeclaration(token.Inst, encoding); err != nil {
					return nil, err
				}
			}
		}
		if visit != nil {
			if current == nil && len(stack) > 0 {
				current = stack[len(stack)-1].node
			}
			if err := visit(event, current, start, d.InputOffset()); err != nil {
				return nil, err
			}
		}
		started = true
		input.discard(d.InputOffset())
	}
	if root == nil {
		return nil, fmt.Errorf("%w: empty XML", ErrInvalid)
	}
	if len(stack) != 0 {
		return nil, fmt.Errorf("%w: unclosed XML element", ErrInvalid)
	}
	if tree {
		root.decoded = &xmlDecodedMeta{
			hasMCE:       decodedHasMCE,
			hasResources: decodedHasResources,
			hasNames:     decodedHasNames,
			hasNonWSText: decodedHasNonWSText,
			namespaces:   decodedNS,
		}
	}
	return root, nil
}

// xmlBindNamespace 检查并设置命名空间绑定
// 入参: scope 命名空间作用域, prefix 前缀, namespace 命名空间URI
// 返回: error 错误信息
func xmlBindNamespace(scope map[string]string, prefix, namespace string) error {
	if err := xmlNamespaceBinding(prefix, namespace); err != nil {
		return err
	}
	scope[prefix] = namespace
	return nil
}

// xmlNamespaceBinding 校验命名空间前缀、保留名称及取消默认绑定的规则，不改写URI
// 入参: prefix 前缀, namespace 命名空间URI
// 返回: error 绑定错误
func xmlNamespaceBinding(prefix, namespace string) error {
	if prefix == "xmlns" || namespace == xmlnsNamespace || prefix == "xml" && namespace != xmlNamespace || prefix != "xml" && namespace == xmlNamespace || prefix != "" && namespace == "" {
		return fmt.Errorf("%w: illegal namespace binding %q", ErrInvalid, prefix)
	}
	if prefix != "" && !xmlNCName(prefix) {
		return fmt.Errorf("%w: invalid namespace prefix %q", ErrInvalid, prefix)
	}
	return nil
}

// xmlNamespaceOutput 校验新生成的命名空间声明，不将非法URI转义为另一个标识
// 入参: prefix 前缀，空值表示默认命名空间, namespace 声明值，空值仅用于取消默认绑定
// 返回: error 绑定或URI语法错误
func xmlNamespaceOutput(prefix, namespace string) error {
	if err := xmlNamespaceBinding(prefix, namespace); err != nil {
		return err
	}
	if !uriReference(namespace) {
		return fmt.Errorf("%w: invalid output namespace URI %q", ErrInvalid, namespace)
	}
	return nil
}

// xmlNamespaceTreeOutput 校验已解析XML中的全部声明，不改变未使用或继承的命名空间标识
// 入参: node 已解析节点, ctx 取消Context
// 返回: error 绑定、URI或取消错误
func xmlNamespaceTreeOutput(node *xmlElement, ctx context.Context) error {
	if err := checkContext(ctx); err != nil {
		return err
	}
	for _, attribute := range node.Attr {
		if attribute.Name.Space == xmlnsNamespace {
			if err := xmlNamespaceOutput(attribute.Name.Local, attribute.Value); err != nil {
				return err
			}
		} else if attribute.Name == (xml.Name{Local: "xmlns"}) {
			if err := xmlNamespaceOutput("", attribute.Value); err != nil {
				return err
			}
		}
	}
	for _, child := range node.Children {
		if err := xmlNamespaceTreeOutput(child, ctx); err != nil {
			return err
		}
	}
	return nil
}

// xmlExpandedName 将限定名称展开为命名空间URI和本地名称
// 入参: scope 命名空间作用域, name 限定名称, element 是否为元素
// 返回: xml.Name 展开名称, error 错误信息
func xmlExpandedName(scope map[string]string, name xml.Name, element bool) (xml.Name, error) {
	if !xmlNCName(name.Local) {
		return xml.Name{}, fmt.Errorf("%w: invalid XML name %q", ErrInvalid, name.Local)
	}
	if name.Space == "" && !element {
		return name, nil
	}
	namespace, ok := scope[name.Space]
	if name.Space != "" && (!ok || name.Space == "xmlns") {
		return xml.Name{}, fmt.Errorf("%w: undeclared namespace prefix %q", ErrInvalid, name.Space)
	}
	return xml.Name{Space: namespace, Local: name.Local}, nil
}

// xmlInputEncoding 识别XML字节序及字节序标记长度
// 入参: data XML数据
// 返回: string 编码名称, int 字节序标记长度
func xmlInputEncoding(data []byte) (string, int) {
	if bytes.HasPrefix(data, []byte{0xff, 0xfe}) {
		return "utf-16le", 2
	}
	if bytes.HasPrefix(data, []byte{0xfe, 0xff}) {
		return "utf-16be", 2
	}
	if bytes.HasPrefix(data, []byte{'<', 0}) {
		return "utf-16le", 0
	}
	if bytes.HasPrefix(data, []byte{0, '<'}) {
		return "utf-16be", 0
	}
	if bytes.HasPrefix(data, []byte{0xef, 0xbb, 0xbf}) {
		return "utf-8", 3
	}
	return "utf-8", 0
}

// xmlDeclaration 核对XML声明的版本、编码和独立性属性
// 入参: text 声明内容, encoding 实际编码
// 返回: error 错误信息
func xmlDeclaration(text []byte, encoding string) error {
	if bytes.ContainsAny(text, "&<>") {
		return fmt.Errorf("%w: invalid XML declaration syntax", ErrInvalid)
	}
	markup := []byte("<declaration " + string(text) + "/>")
	if _, err := normalizeXMLStart(markup); err != nil {
		return err
	}
	d := xml.NewDecoder(bytes.NewReader(markup))
	token, err := d.Token()
	if err != nil {
		return fmt.Errorf("%w: XML declaration", ErrInvalid)
	}
	element, ok := token.(xml.StartElement)
	if !ok || len(element.Attr) == 0 || element.Attr[0].Name != (xml.Name{Local: "version"}) || element.Attr[0].Value != "1.0" {
		return fmt.Errorf("%w: XML version declaration", ErrInvalid)
	}
	declared, standalone := false, false
	for _, attr := range element.Attr[1:] {
		if attr.Name.Space != "" {
			return fmt.Errorf("%w: XML declaration attribute", ErrInvalid)
		}
		switch attr.Name.Local {
		case "encoding":
			if declared || standalone {
				return fmt.Errorf("%w: XML declaration order", ErrInvalid)
			}
			value := strings.ToLower(attr.Value)
			if !(value == "utf-8" && encoding == "utf-8") && !(value == "utf-16" && encoding != "utf-8") {
				return fmt.Errorf("%w: XML encoding declaration differs from input", ErrInvalid)
			}
			declared = true
		case "standalone":
			if standalone || attr.Value != "yes" && attr.Value != "no" {
				return fmt.Errorf("%w: XML standalone declaration", ErrInvalid)
			}
			standalone = true
		default:
			return fmt.Errorf("%w: unknown XML declaration attribute", ErrInvalid)
		}
	}
	return nil
}

// xmlWhitespaceBytes 检查字节切片是否只包含XML定义的空白字符
// 入参: text 待检查字节切片
// 返回: bool 是否全部为空白
func xmlWhitespaceBytes(text []byte) bool {
	for _, b := range text {
		if !xmlSpace(b) {
			return false
		}
	}
	return true
}

// xmlWhitespace 检查文本是否只包含XML定义的空白字符
// 入参: text 待检查文本
// 返回: bool 是否全部为空白
func xmlWhitespace(text string) bool {
	for i := range len(text) {
		if !xmlSpace(text[i]) {
			return false
		}
	}
	return true
}

// xmlSpace 检查单个字节是否为XML空白字符
// 入参: value 待检查字节
// 返回: bool 是否为空白
func xmlSpace(value byte) bool {
	return value == ' ' || value == '\t' || value == '\r' || value == '\n'
}

// normalizeXMLStart 校验起始标签的属性分隔并规范化字面空白，保留字符引用
// 入参: data 完整起始标签
// 返回: []byte 规范化后的标签，无须转换时为nil, error 错误信息
func normalizeXMLStart(data []byte) ([]byte, error) {
	i := 1
	for i < len(data) && !xmlSpace(data[i]) && data[i] != '>' && data[i] != '/' {
		i++
	}
	var output []byte
	last := 0
	for i < len(data) {
		before := i
		for i < len(data) && xmlSpace(data[i]) {
			i++
		}
		if i >= len(data) {
			return nil, fmt.Errorf("%w: incomplete start tag", ErrInvalid)
		}
		if data[i] == '>' || data[i] == '/' {
			if output != nil {
				output = append(output, data[last:]...)
			}
			return output, nil
		}
		if i == before {
			return nil, fmt.Errorf("%w: missing whitespace between XML attributes", ErrInvalid)
		}
		for i < len(data) && !xmlSpace(data[i]) && data[i] != '=' {
			i++
		}
		for i < len(data) && xmlSpace(data[i]) {
			i++
		}
		if i >= len(data) || data[i] != '=' {
			return nil, fmt.Errorf("%w: missing XML attribute assignment", ErrInvalid)
		}
		i++
		for i < len(data) && xmlSpace(data[i]) {
			i++
		}
		if i >= len(data) || data[i] != '\'' && data[i] != '"' {
			return nil, fmt.Errorf("%w: unquoted XML attribute", ErrInvalid)
		}
		quote := data[i]
		i++
		start := i
		for i < len(data) && data[i] != quote {
			i++
		}
		if i >= len(data) {
			return nil, fmt.Errorf("%w: incomplete XML attribute", ErrInvalid)
		}
		value := data[start:i]
		if bytes.ContainsAny(value, "\t\r\n") {
			output = append(output, data[last:start]...)
			for j := 0; j < len(value); j++ {
				ch := value[j]
				if ch == '\r' {
					if j+1 < len(value) && value[j+1] == '\n' {
						j++
					}
					ch = ' '
				} else if ch == '\t' || ch == '\n' {
					ch = ' '
				}
				output = append(output, ch)
			}
			last = i
		}
		i++
	}
	return nil, fmt.Errorf("%w: incomplete start tag", ErrInvalid)
}

// xmlUTF8 将XML的UTF-16编码转换为UTF-8并检查字符序列
// 入参: data XML数据
// 返回: []byte UTF-8数据, error 错误信息
func xmlUTF8(data []byte) ([]byte, error) {
	return xmlUTF8WithLimit(data, 0)
}

// xmlUTF8WithLimit 在可选字节上限约束下将XML的UTF-16编码转换为UTF-8并检查字符序列
// 入参: data XML数据, maxBytes 转换后UTF-8字节上限，零表示不限制
// 返回: []byte UTF-8数据, error 编码或资源上限错误
func xmlUTF8WithLimit(data []byte, maxBytes int64) ([]byte, error) {
	little, wide, start := false, false, 0
	if len(data) >= 2 {
		switch {
		case data[0] == 0xff && data[1] == 0xfe:
			little, wide, start = true, true, 2
		case data[0] == 0xfe && data[1] == 0xff:
			wide, start = true, 2
		case data[0] == '<' && data[1] == 0:
			little, wide = true, true
		case data[0] == 0 && data[1] == '<':
			wide = true
		}
	}
	if !wide {
		data = bytes.TrimPrefix(data, []byte{0xef, 0xbb, 0xbf})
		if maxBytes > 0 && int64(len(data)) > maxBytes {
			return nil, fmt.Errorf("%w: decoded XML exceeds MaxPartBytes", ErrLimit)
		}
		if !utf8.Valid(data) {
			return nil, fmt.Errorf("%w: invalid UTF-8", ErrInvalid)
		}
		return data, nil
	}
	if (len(data)-start)%2 != 0 {
		return nil, fmt.Errorf("%w: truncated UTF-16", ErrInvalid)
	}
	output := make([]byte, 0, len(data))
	var high rune
	for i := start; i < len(data); i += 2 {
		value := rune(data[i])<<8 | rune(data[i+1])
		if little {
			value = rune(data[i+1])<<8 | rune(data[i])
		}
		if high != 0 {
			if value < 0xdc00 || value > 0xdfff {
				return nil, fmt.Errorf("%w: invalid UTF-16 surrogate", ErrInvalid)
			}
			value = 0x10000 + (high-0xd800)*0x400 + value - 0xdc00
			high = 0
		} else if value >= 0xd800 && value <= 0xdbff {
			high = value
			continue
		} else if value >= 0xdc00 && value <= 0xdfff {
			return nil, fmt.Errorf("%w: invalid UTF-16 surrogate", ErrInvalid)
		}
		output = utf8.AppendRune(output, value)
		if maxBytes > 0 && int64(len(output)) > maxBytes {
			return nil, fmt.Errorf("%w: decoded XML exceeds MaxPartBytes", ErrLimit)
		}
	}
	if high != 0 {
		return nil, fmt.Errorf("%w: incomplete UTF-16 surrogate", ErrInvalid)
	}
	return output, nil
}

// formatNamespace 返回格式使用的页面命名空间
// 入参: format 文档格式
// 返回: string 命名空间
func formatNamespace(format Format) string {
	if format == FormatXPS {
		return xpsNamespace
	}
	if format == FormatOpenXPS {
		return openXPSNamespace
	}
	return ""
}

// fixedContentType 返回XPS和OpenXPS共用的固定布局部件媒体类型，格式由主关系及XML命名空间识别
// 入参: kind 部件种类
// 返回: string 媒体类型
func fixedContentType(kind string) string {
	return "application/vnd.ms-package.xps-" + kind + "+xml"
}

// signatureDefinitionsContentType 返回指定方言下SignatureDefinitions部件的标准内容类型
// 入参: format 文档格式
// 返回: string 媒体类型
func signatureDefinitionsContentType(format Format) string {
	if format == FormatXPS {
		return xpsSignatureDefinitionsType
	}
	return fixedContentType("signaturedefinitions")
}

// matchSignatureDefinitionsContentType 判断媒体类型是否匹配指定方言的SignatureDefinitions标准内容类型
// 入参: format 文档格式, media 部件媒体类型
// 返回: bool 是否匹配
func matchSignatureDefinitionsContentType(format Format, media string) bool {
	return matchStandardContentType(format, media, signatureDefinitionsContentType(format))
}

// parseDecimalFloat64Fast 按Clinger(1990)定理对已通过词法检查的十进制实数执行单遍0-ULP精确快速解析，超界时返回false供回退strconv.ParseFloat
// 入参: s 不含首尾空白且符合标准十进制实数词法的字符串
// 返回: float64 精确0-ULP双精度浮点值, bool 是否命中快速精确路径
func parseDecimalFloat64Fast(s string) (float64, bool) {
	n := len(s)
	if n == 0 {
		return 0, false
	}
	i := 0
	neg := false
	if s[i] == '+' || s[i] == '-' {
		neg = s[i] == '-'
		i++
	}
	var mant uint64
	sigDigits := 0
	exp10 := 0
	hasDigits := false
	for i < n {
		c := s[i]
		if c < '0' || c > '9' {
			break
		}
		hasDigits = true
		d := uint64(c - '0')
		if sigDigits == 0 {
			if d != 0 {
				mant = d
				sigDigits = 1
			}
		} else if sigDigits < 15 {
			mant = mant*10 + d
			sigDigits++
		} else if d == 0 {
			exp10++
		} else {
			return 0, false
		}
		i++
	}
	if i < n && s[i] == '.' {
		i++
		for i < n {
			c := s[i]
			if c < '0' || c > '9' {
				break
			}
			hasDigits = true
			d := uint64(c - '0')
			if sigDigits == 0 {
				if d != 0 {
					mant = d
					sigDigits = 1
				}
				exp10--
			} else if sigDigits < 15 {
				mant = mant*10 + d
				sigDigits++
				exp10--
			} else if d != 0 {
				return 0, false
			}
			i++
		}
	}
	if !hasDigits {
		return 0, false
	}
	if i < n && (s[i] == 'e' || s[i] == 'E') {
		i++
		expNeg := false
		if i < n && (s[i] == '+' || s[i] == '-') {
			expNeg = s[i] == '-'
			i++
		}
		expStart := i
		expVal := 0
		for i < n {
			c := s[i]
			if c < '0' || c > '9' {
				break
			}
			expVal = expVal*10 + int(c-'0')
			if expVal >= 10000 {
				return 0, false
			}
			i++
		}
		if i == expStart {
			return 0, false
		}
		if expNeg {
			exp10 -= expVal
		} else {
			exp10 += expVal
		}
	}
	if i != n {
		return 0, false
	}
	if mant == 0 {
		if neg {
			return math.Copysign(0, -1), true
		}
		return 0, true
	}
	if exp10 == 0 {
		v := float64(mant)
		if neg {
			return -v, true
		}
		return v, true
	}
	if exp10 > 0 && exp10 <= 22 {
		v := float64(mant) * pow10Exact[exp10]
		if neg {
			return -v, true
		}
		return v, true
	}
	if exp10 < 0 && exp10 >= -22 {
		v := float64(mant) / pow10Exact[-exp10]
		if neg {
			return -v, true
		}
		return v, true
	}
	return 0, false
}

// parseDecimalFloat64Slow 在快速路径未命中时解析已通过词法校验的十进制实数，对超长输入归一化指数以避免strconv.ParseFloat的10000指数截断
// 入参: s 不含首尾空白且已通过十进制实数词法校验的字符串
// 返回: float64 精确0-ULP双精度浮点值, error 溢出等解析错误
func parseDecimalFloat64Slow(s string) (float64, error) {
	if len(s) <= 800 {
		return strconv.ParseFloat(s, 64)
	}
	const maxExpCap int64 = 1 << 50
	n := len(s)
	i := 0
	neg := false
	if i < n && (s[i] == '+' || s[i] == '-') {
		neg = s[i] == '-'
		i++
	}
	var sig [801]byte
	sigLen := 0
	hasNonZero := false
	sticky := false
	var sciExp int64
	for i < n && s[i] >= '0' && s[i] <= '9' {
		c := s[i]
		if !hasNonZero {
			if c != '0' {
				hasNonZero = true
				sig[0] = c
				sigLen = 1
			}
		} else {
			sciExp++
			if sigLen < 800 {
				sig[sigLen] = c
				sigLen++
			} else if c != '0' {
				sticky = true
			}
		}
		i++
	}
	if i < n && s[i] == '.' {
		i++
		for i < n && s[i] >= '0' && s[i] <= '9' {
			c := s[i]
			if !hasNonZero {
				sciExp--
				if c != '0' {
					hasNonZero = true
					sig[0] = c
					sigLen = 1
				}
			} else if sigLen < 800 {
				sig[sigLen] = c
				sigLen++
			} else if c != '0' {
				sticky = true
			}
			i++
		}
	}
	if i < n && (s[i] == 'e' || s[i] == 'E') {
		i++
		expNeg := false
		if i < n && (s[i] == '+' || s[i] == '-') {
			expNeg = s[i] == '-'
			i++
		}
		var expVal int64
		for i < n && s[i] >= '0' && s[i] <= '9' {
			if expVal < maxExpCap {
				expVal = expVal*10 + int64(s[i]-'0')
			}
			i++
		}
		if expNeg {
			sciExp -= expVal
		} else {
			sciExp += expVal
		}
	}
	if !hasNonZero || sciExp < -325 {
		if neg {
			return math.Copysign(0, -1), nil
		}
		return 0, nil
	}
	if sciExp > 309 {
		if neg {
			return math.Inf(-1), strconv.ErrRange
		}
		return math.Inf(1), strconv.ErrRange
	}
	if sticky {
		sig[sigLen] = '1'
		sigLen++
	}
	var buf [832]byte
	out := buf[:0]
	if neg {
		out = append(out, '-')
	}
	out = append(out, sig[:sigLen]...)
	out = append(out, 'e')
	out = strconv.AppendInt(out, sciExp-int64(sigLen-1), 10)
	return strconv.ParseFloat(string(out), 64)
}

// xmlNumber 解析XML Schema实数词法，支持尾随小数点，单遍完成词法校验与Clinger 0-ULP精确解析
// 入参: text 属性文本
// 返回: float64 数值, error 错误信息
func xmlNumber(text string) (float64, error) {
	text = strings.Trim(text, " \t\r\n")
	n := len(text)
	if n == 0 {
		return 0, fmt.Errorf("%w: empty number", ErrInvalid)
	}
	i := 0
	neg := false
	if text[i] == '+' || text[i] == '-' {
		neg = text[i] == '-'
		i++
	}
	var mant uint64
	sigDigits := 0
	exp10 := 0
	fastOK := true
	intStart := i
	for i < n && text[i] >= '0' && text[i] <= '9' {
		d := uint64(text[i] - '0')
		if fastOK {
			if sigDigits == 0 {
				if d != 0 {
					mant = d
					sigDigits = 1
				}
			} else if sigDigits < 15 {
				mant = mant*10 + d
				sigDigits++
			} else if d == 0 {
				exp10++
			} else {
				fastOK = false
			}
		}
		i++
	}
	intDigits := i - intStart
	fracDigits := 0
	if i < n && text[i] == '.' {
		i++
		fracStart := i
		for i < n && text[i] >= '0' && text[i] <= '9' {
			d := uint64(text[i] - '0')
			if fastOK {
				if sigDigits == 0 {
					if d != 0 {
						mant = d
						sigDigits = 1
					}
					exp10--
				} else if sigDigits < 15 {
					mant = mant*10 + d
					sigDigits++
					exp10--
				} else if d != 0 {
					fastOK = false
				}
			}
			i++
		}
		fracDigits = i - fracStart
	}
	if intDigits == 0 && fracDigits == 0 {
		return 0, fmt.Errorf("%w: invalid number %q", ErrInvalid, text)
	}
	if i < n && (text[i] == 'e' || text[i] == 'E') {
		i++
		expNeg := false
		if i < n && (text[i] == '+' || text[i] == '-') {
			expNeg = text[i] == '-'
			i++
		}
		expStart := i
		expVal := 0
		for i < n && text[i] >= '0' && text[i] <= '9' {
			if expVal < 10000 {
				expVal = expVal*10 + int(text[i]-'0')
			}
			if expVal >= 10000 {
				fastOK = false
			}
			i++
		}
		if i == expStart {
			return 0, fmt.Errorf("%w: invalid exponent in %q", ErrInvalid, text)
		}
		if expNeg {
			exp10 -= expVal
		} else {
			exp10 += expVal
		}
	}
	if i != n {
		return 0, fmt.Errorf("%w: invalid number %q", ErrInvalid, text)
	}
	if fastOK {
		if mant == 0 {
			if neg {
				return math.Copysign(0, -1), nil
			}
			return 0, nil
		}
		if exp10 == 0 {
			v := float64(mant)
			if neg {
				return -v, nil
			}
			return v, nil
		}
		if exp10 > 0 && exp10 <= 22 {
			v := float64(mant) * pow10Exact[exp10]
			if neg {
				return -v, nil
			}
			return v, nil
		}
		if exp10 < 0 && exp10 >= -22 {
			v := float64(mant) / pow10Exact[-exp10]
			if neg {
				return -v, nil
			}
			return v, nil
		}
	}
	value, err := parseDecimalFloat64Slow(text)
	if err != nil || math.IsNaN(value) || math.IsInf(value, 0) {
		return 0, fmt.Errorf("%w: invalid number %q", ErrInvalid, text)
	}
	return value, nil
}

// xmlNCName 校验XML 1.0第四版NCName，纯ASCII走字节快路径，非ASCII走零分配Unicode区间表校验，不执行空白规范化
// 入参: value 待校验名称
// 返回: bool 是否为合法名称
func xmlNCName(value string) bool {
	if value == "" {
		return false
	}
	ascii := true
	for i := 0; i < len(value); i++ {
		c := value[i]
		if c >= 0x80 {
			ascii = false
			break
		}
		start := c == '_' || c >= 'A' && c <= 'Z' || c >= 'a' && c <= 'z'
		if !start && (i == 0 || !(c == '-' || c == '.' || c >= '0' && c <= '9')) {
			return false
		}
	}
	if ascii {
		return true
	}
	for i := 0; i < len(value); {
		r, size := utf8.DecodeRuneInString(value[i:])
		if r == utf8.RuneError && size == 1 {
			return false
		}
		if r < utf8.RuneSelf {
			c := byte(r)
			start := c == '_' || c >= 'A' && c <= 'Z' || c >= 'a' && c <= 'z'
			if !start && (i == 0 || !(c == '-' || c == '.' || c >= '0' && c <= '9')) {
				return false
			}
		} else if i == 0 {
			if !unicode.Is(xmlFourthEditionNameStart, r) {
				return false
			}
		} else if !unicode.Is(xmlFourthEditionNameStart, r) && !unicode.Is(xmlFourthEditionNameExtra, r) {
			return false
		}
		i += size
	}
	return true
}

// xmlTextValid 单遍64位SWAR校验UTF-8合法性及XML 1.0允许字符集合，不让转义函数静默替换非法输入
// 入参: value 待编码文字
// 返回: bool 是否为合法UTF-8及XML文字
func xmlTextValid(value string) bool {
	n := len(value)
	i := 0
	for i+8 <= n {
		w := uint64(value[i]) | uint64(value[i+1])<<8 | uint64(value[i+2])<<16 | uint64(value[i+3])<<24 |
			uint64(value[i+4])<<32 | uint64(value[i+5])<<40 | uint64(value[i+6])<<48 | uint64(value[i+7])<<56
		if mask := (w | (w - xmlSWARLo20)) & xmlSWARHi80; mask == 0 {
			i += 8
			continue
		} else {
			i += bits.TrailingZeros64(mask) >> 3
		}
		b := value[i]
		if b < utf8.RuneSelf {
			if b != '\t' && b != '\r' && b != '\n' {
				return false
			}
			i++
			continue
		}
		r, size := utf8.DecodeRuneInString(value[i:])
		if r == utf8.RuneError && size == 1 || r == 0xfffe || r == 0xffff {
			return false
		}
		i += size
	}
	for i < n {
		b := value[i]
		if b < utf8.RuneSelf {
			if b < 0x20 && b != '\t' && b != '\r' && b != '\n' {
				return false
			}
			i++
			continue
		}
		r, size := utf8.DecodeRuneInString(value[i:])
		if r == utf8.RuneError && size == 1 || r == 0xfffe || r == 0xffff {
			return false
		}
		i += size
	}
	return true
}

// xmlValidBytes 单遍64位SWAR零分配检查字节切片是否为有效UTF-8且全部码点均属于XML 1.0允许字符范围
// 入参: data 待校验字节切片
// 返回: bool 是否为合法UTF-8及XML 1.0字符序列
func xmlValidBytes(data []byte) bool {
	n := len(data)
	i := 0
	for i+8 <= n {
		w := binary.LittleEndian.Uint64(data[i:])
		if mask := (w | (w - xmlSWARLo20)) & xmlSWARHi80; mask == 0 {
			i += 8
			continue
		} else {
			i += bits.TrailingZeros64(mask) >> 3
		}
		b := data[i]
		if b < utf8.RuneSelf {
			if b != '\t' && b != '\r' && b != '\n' {
				return false
			}
			i++
			continue
		}
		r, size := utf8.DecodeRune(data[i:])
		if r == utf8.RuneError && size == 1 || r == 0xfffe || r == 0xffff {
			return false
		}
		i += size
	}
	for i < n {
		b := data[i]
		if b < utf8.RuneSelf {
			if b < 0x20 && b != '\t' && b != '\r' && b != '\n' {
				return false
			}
			i++
			continue
		}
		r, size := utf8.DecodeRune(data[i:])
		if r == utf8.RuneError && size == 1 || r == 0xfffe || r == 0xffff {
			return false
		}
		i += size
	}
	return true
}

// xmlDateValue 校验W3CDTF或XML Schema dateTime词法与公历约束，不用time.Time的年份或精度范围缩小合法声明
// 入参: value 已去除首尾XML空白的日期, full 为true时必须为xs:dateTime，否则严格校验W3CDTF
// 返回: bool 是否为合法声明
func xmlDateValue(value string, full bool) bool {
	pattern := xmlW3CDTFPattern
	if full {
		pattern = xmlDateTimePattern
	}
	fields := pattern.FindStringSubmatch(value)
	if fields == nil || fields[1] == "0000" || full && len(fields[1]) > 4 && fields[1][0] == '0' {
		return false
	}
	if zone := fields[8]; zone != "" && zone != "Z" {
		hour, minute := xmlDatePair(zone[1:3]), xmlDatePair(zone[4:6])
		if hour > 14 || minute > 59 || hour == 14 && minute != 0 {
			return false
		}
	}
	if fields[2] != "" {
		month := xmlDatePair(fields[2])
		if month < 1 || month > 12 {
			return false
		}
		if fields[3] != "" {
			maximum := [12]int{31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31}[month-1]
			if month == 2 {
				year := 0
				for _, digit := range fields[1] {
					year = (year*10 + int(digit-'0')) % 400
				}
				if year%4 == 0 && (year%100 != 0 || year == 0) {
					maximum++
				}
			}
			day := xmlDatePair(fields[3])
			if day < 1 || day > maximum {
				return false
			}
		}
	}
	if fields[4] != "" {
		hour, minute := xmlDatePair(fields[4]), xmlDatePair(fields[5])
		second := 0
		if fields[6] != "" {
			second = xmlDatePair(fields[6])
		}
		if !full {
			return hour <= 23 && minute <= 59 && second <= 59
		}
		if hour > 24 || minute > 59 || second > 59 || hour == 24 && (minute != 0 || second != 0 || strings.Trim(fields[7], "0") != "") {
			return false
		}
	}
	return true
}

// xmlDatePair 读取已由日期模式确认的两位十进制数
// 入参: value 两位ASCII数字
// 返回: int 数值
func xmlDatePair(value string) int {
	return int(value[0]-'0')*10 + int(value[1]-'0')
}

// restoreXMLEncoding 按已校验原XML的编码输出UTF-8修改结果，保留编码声明及字节序标记
// 入参: original 原XML, data UTF-8结果, maximum 字节上限, ctx 取消Context
// 返回: []byte 原编码结果, error 预算或取消错误
func restoreXMLEncoding(original, data []byte, maximum int64, ctx context.Context) ([]byte, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	encoding, bom := xmlInputEncoding(original)
	if encoding == "utf-8" {
		if int64(len(data))+int64(bom) > maximum {
			return nil, fmt.Errorf("%w: encoded XML byte budget", ErrLimit)
		}
		if bom == 0 {
			return data, nil
		}
		return append(append([]byte(nil), original[:bom]...), data...), nil
	}
	output := append(make([]byte, 0, len(original)), original[:bom]...)
	nextCheck := 0
	for index, character := range string(data) {
		if index >= nextCheck {
			nextCheck = index + 2048
			if err := checkContext(ctx); err != nil {
				return nil, err
			}
		}
		units := [2]rune{character}
		count := 1
		if character > 0xffff {
			units[0], units[1] = utf16.EncodeRune(character)
			count = 2
		}
		if int64(len(output))+int64(count*2) > maximum {
			return nil, fmt.Errorf("%w: encoded XML byte budget", ErrLimit)
		}
		for _, value := range units[:count] {
			if encoding == "utf-16le" {
				output = append(output, byte(value), byte(value>>8))
			} else {
				output = append(output, byte(value>>8), byte(value))
			}
		}
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return output, nil
}

// decodeXMLContent 共用XML校验并保存内容顺序，失败不返回树或部分词元
// 入参: data 原始XML字节, limits 输入及复杂度上限, ctx 取消Context
// 返回: *xmlElement 根元素, *xmlContentReader 内容索引, error 解析、预算或取消错误
func decodeXMLContent(data []byte, limits Limits, ctx context.Context) (*xmlElement, *xmlContentReader, error) {
	if err := checkContext(ctx); err != nil {
		return nil, nil, err
	}
	r := &xmlContentReader{context: ctx, limit: limits.MaxXMLNodes, nodes: make(map[*xmlElement][]xmlContent)}
	root, err := decodeXMLVisit(data, limits, r.visit)
	if err != nil {
		return nil, nil, err
	}
	return root, r, nil
}

// rewriteXMLAttributes 在可选命名空间白名单与词元作用域过滤下定点改写XML属性，跳过被忽略或保留扩展子树并保留原编码
// 入参: original 原始XML, limits 资源上限, ctx 取消Context, namespaces 允许的原URI到目标URI映射, filter 可选词元级跳过回调, rewrite 属性改写回调
// 返回: []byte 原编码XML, bool 是否实际修改, error XML、绑定、作用域、资源或取消错误
func rewriteXMLAttributes(original []byte, limits Limits, ctx context.Context, namespaces map[string]string, filter func(xml.Token, *xmlElement) (bool, error), rewrite xmlAttributeRewrite) ([]byte, bool, error) {
	if err := checkContext(ctx); err != nil {
		return nil, false, err
	}
	if rewrite == nil {
		return nil, false, fmt.Errorf("%w: missing XML attribute rewriter", ErrInvalid)
	}
	maximum := min(limits.MaxPartBytes, limits.MaxPackageBytes)
	if maximum < 1 {
		return nil, false, fmt.Errorf("%w: XML attribute rewrite byte limit", ErrInvalid)
	}
	maximum = min(maximum, int64(int(^uint(0)>>1)))
	if int64(len(original)) > maximum {
		return nil, false, fmt.Errorf("%w: XML attribute rewrite input budget", ErrLimit)
	}
	input, encoding, err := xmlDecodedUTF8(original)
	if err != nil {
		return nil, false, err
	}
	var changes []xmlValueReplacement
	outputSize := int64(len(input))
	intermediateLimit := maximum
	if encoding != "utf-8" {
		intermediateLimit += min(maximum/2, int64(math.MaxInt)-maximum)
	}
	var replacementBytes int64
	_, err = parseXMLTokens(&xmlTokenInput{reader: bytes.NewReader(input), data: input}, encoding, limits, func(token xml.Token, node *xmlElement, start, end int64) error {
		if err := checkContext(ctx); err != nil {
			return err
		}
		if filter != nil {
			skip, err := filter(token, node)
			if err != nil {
				return err
			}
			if skip {
				return nil
			}
		}
		if _, present := token.(xml.StartElement); !present {
			return nil
		}
		ranges, err := xmlStartAttributeRanges(input[start:end])
		if err != nil {
			return err
		}
		if len(ranges) != len(node.Attr) {
			return fmt.Errorf("%w: XML attribute range count", ErrInvalid)
		}
		for index, attribute := range node.Attr {
			value, changed, err := rewrite(node, attribute)
			if err != nil {
				return err
			}
			if !changed || value == attribute.Value {
				continue
			}
			if attribute.Name.Space == xmlnsNamespace || attribute.Name == (xml.Name{Local: "xmlns"}) {
				if target, allowed := namespaces[attribute.Value]; !allowed || target != value {
					return fmt.Errorf("%w: XML namespace rewrite is not permitted", ErrInvalid)
				}
			}
			if int64(len(value)) > intermediateLimit-replacementBytes {
				return fmt.Errorf("%w: XML attribute replacement byte budget", ErrLimit)
			}
			if !xmlTextValid(value) {
				return fmt.Errorf("%w: XML attribute replacement text", ErrInvalid)
			}
			escaped := xmlRewriteBuffer{maximum: intermediateLimit - replacementBytes, context: ctx}
			if err := xml.EscapeText(&escaped, []byte(value)); err != nil {
				return err
			}
			span := ranges[index]
			outputSize += int64(escaped.Len() - (span.end - span.start))
			replacementBytes += int64(escaped.Len())
			changes = append(changes, xmlValueReplacement{start: int(start) + span.start, end: int(start) + span.end, data: escaped.Bytes()})
		}
		return nil
	}, true)
	if err != nil {
		return nil, false, err
	}
	if len(changes) == 0 {
		output := bytes.Clone(original)
		if err := checkContext(ctx); err != nil {
			return nil, false, err
		}
		return output, false, nil
	}
	if outputSize > intermediateLimit {
		return nil, false, fmt.Errorf("%w: XML attribute rewrite output budget", ErrLimit)
	}
	output := make([]byte, 0, int(outputSize))
	position := 0
	for _, change := range changes {
		if err := checkContext(ctx); err != nil {
			return nil, false, err
		}
		output = append(output, input[position:change.start]...)
		output = append(output, change.data...)
		position = change.end
	}
	output = append(output, input[position:]...)
	output, err = restoreXMLEncoding(original, output, maximum, ctx)
	if err != nil {
		return nil, false, err
	}
	if _, err := decodeXMLVisit(output, limits, func(_ xml.Token, _ *xmlElement) error { return checkContext(ctx) }); err != nil {
		return nil, false, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, false, err
	}
	return output, true, nil
}

// xmlStartAttributeFullRanges 从已校验的起始标签同步提取每个属性的完整声明范围与引号内值范围，识别两种引号及自闭合标记
// 入参: tag 一个完整起始标签
// 返回: []xmlAttributeRange 含前导空白的完整属性范围, []xmlAttributeRange 引号内值范围, error 标签范围或词法错误
func xmlStartAttributeFullRanges(tag []byte) ([]xmlAttributeRange, []xmlAttributeRange, error) {
	if len(tag) < 3 || tag[0] != '<' {
		return nil, nil, fmt.Errorf("%w: XML start tag range", ErrInvalid)
	}
	position := 1
	for position < len(tag) && !xmlSpace(tag[position]) && tag[position] != '/' && tag[position] != '>' {
		position++
	}
	var fulls, values []xmlAttributeRange
	for position < len(tag) {
		wsStart := position
		for position < len(tag) && xmlSpace(tag[position]) {
			position++
		}
		if position == len(tag) {
			break
		}
		if tag[position] == '/' || tag[position] == '>' {
			return fulls, values, nil
		}
		if wsStart == position {
			return nil, nil, fmt.Errorf("%w: XML attribute delimiter", ErrInvalid)
		}
		for position < len(tag) && !xmlSpace(tag[position]) && tag[position] != '=' {
			position++
		}
		for position < len(tag) && xmlSpace(tag[position]) {
			position++
		}
		if position == len(tag) || tag[position] != '=' {
			break
		}
		position++
		for position < len(tag) && xmlSpace(tag[position]) {
			position++
		}
		if position == len(tag) || tag[position] != '\'' && tag[position] != '"' {
			break
		}
		quote := tag[position]
		position++
		start := position
		for position < len(tag) && tag[position] != quote {
			position++
		}
		if position == len(tag) {
			break
		}
		end := position
		position++
		fulls = append(fulls, xmlAttributeRange{start: wsStart, end: position})
		values = append(values, xmlAttributeRange{start: start, end: end})
	}
	return nil, nil, fmt.Errorf("%w: XML attribute range", ErrInvalid)
}

// xmlStartAttributeRanges 从已校验的起始标签提取属性值范围，识别两种引号及自闭合标记
// 入参: tag 一个完整起始标签
// 返回: []xmlAttributeRange 按属性顺序排列的范围, error 标签范围错误
func xmlStartAttributeRanges(tag []byte) ([]xmlAttributeRange, error) {
	_, values, err := xmlStartAttributeFullRanges(tag)
	return values, err
}

// decodeXMLReader 从前向流解码并校验XML树，按需向回调流式交付已校验词元范围
// 入参: input 原始XML输入, limits 资源上限, ctx 取消Context, visit 可选范围访问函数
// 返回: *xmlElement 完整根元素，失败为nil, error 编码、XML、输入、预算、访问或取消错误
func decodeXMLReader(input io.Reader, limits Limits, ctx context.Context, visit xmlTokenSpanVisitor) (*xmlElement, error) {
	return decodeXMLInput(input, limits, ctx, visit, true)
}

// scanXMLReader 校验前向XML并交付词元，不保留已处理的子元素和文本
// 入参: input 原始XML输入, limits 资源上限, ctx 取消Context, visit 可选范围访问函数
// 返回: error 编码、XML、输入、预算、访问或取消错误
func scanXMLReader(input io.Reader, limits Limits, ctx context.Context, visit xmlTokenSpanVisitor) error {
	_, err := decodeXMLInput(input, limits, ctx, visit, false)
	return err
}

// acquireXMLBufioReader 从对象池借用64KiB缓冲读取器并绑定输入流
// 入参: input 底层输入流
// 返回: *bufio.Reader 绑定后的缓冲读取器
func acquireXMLBufioReader(input io.Reader) *bufio.Reader {
	r := xmlBufioReaderPool.Get().(*bufio.Reader)
	r.Reset(input)
	return r
}

// releaseXMLBufioReader 解除底层流引用并将缓冲读取器安全归还对象池
// 入参: r 待归还缓冲读取器
func releaseXMLBufioReader(r *bufio.Reader) {
	if r == nil {
		return
	}
	r.Reset(nil)
	xmlBufioReaderPool.Put(r)
}

// decodeXMLInput 共用前向编码转换及XML校验，按用途选择完整树或仅词元处理
// 入参: input 原始XML输入, limits 资源上限, ctx 取消Context, visit 可选范围访问函数, tree 是否保留完整树
// 返回: *xmlElement 根元素，词元模式不保留子元素及文本，失败为nil, error 编码、XML、输入、预算、访问或取消错误
func decodeXMLInput(input io.Reader, limits Limits, ctx context.Context, visit xmlTokenSpanVisitor, tree bool) (*xmlElement, error) {
	if input == nil || limits.MaxPartBytes < 1 || limits.MaxPackageBytes < 1 || limits.MaxXMLDepth < 1 || limits.MaxXMLNodes < 1 {
		return nil, fmt.Errorf("%w: forward XML parameters", ErrInvalid)
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	maximum := min(limits.MaxPartBytes, limits.MaxPackageBytes)
	probe := int64(math.MaxInt64)
	if maximum <= math.MaxInt64-4 {
		probe = maximum + 4
	}
	reader := acquireXMLBufioReader(io.LimitReader(input, probe))
	defer releaseXMLBufioReader(reader)
	prefix, err := reader.Peek(4)
	if err != nil && err != io.EOF {
		return nil, err
	}
	encoding, bom := xmlInputEncoding(prefix)
	if encoding != "utf-8" && bom == 0 {
		return nil, fmt.Errorf("%w: UTF-16 requires a byte order mark", ErrInvalid)
	}
	if bom != 0 {
		if _, err := reader.Discard(bom); err != nil {
			return nil, err
		}
	}
	if encoding == "utf-8" {
		root, err := parseFastUTF8XMLStream(reader, bom, maximum, encoding, limits, ctx, visit, tree)
		if err != nil {
			return nil, err
		}
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		return root, nil
	}
	stream := &xmlUTF8Stream{reader: reader, context: ctx, encoding: encoding, limit: maximum, consumed: int64(bom)}
	if stream.consumed > maximum {
		return nil, fmt.Errorf("%w: forward XML byte budget", ErrLimit)
	}
	var visitor xmlTokenSpanVisitor
	if visit != nil {
		visitor = func(token xml.Token, node *xmlElement, start, end int64) error {
			if err := checkContext(ctx); err != nil {
				return err
			}
			return visit(token, node, start, end)
		}
	}
	root, err := parseXMLTokens(&xmlTokenInput{reader: stream}, encoding, limits, visitor, tree)
	if err != nil {
		return nil, err
	}
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	return root, nil
}

// validateUTF8XMLBytes 单遍64位SWAR校验UTF-8合法性及XML 1.0禁止控制字符与非字符码点
// 入参: data 待校验UTF-8字节切片
// 返回: error 非法UTF-8或禁止XML字符错误
func validateUTF8XMLBytes(data []byte) error {
	n := len(data)
	i := 0
	for i+8 <= n {
		w := binary.LittleEndian.Uint64(data[i:])
		if mask := (w | (w - xmlSWARLo20)) & xmlSWARHi80; mask == 0 {
			i += 8
			continue
		} else {
			i += bits.TrailingZeros64(mask) >> 3
		}
		b := data[i]
		if b < utf8.RuneSelf {
			if b != '\t' && b != '\r' && b != '\n' {
				return fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, b)
			}
			i++
			continue
		}
		c, size := utf8.DecodeRune(data[i:])
		if c == utf8.RuneError && size == 1 {
			return fmt.Errorf("%w: invalid UTF-8", ErrInvalid)
		}
		if c == 0xfffe || c == 0xffff {
			return fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, c)
		}
		i += size
	}
	for i < n {
		b := data[i]
		if b < utf8.RuneSelf {
			if b < 0x20 && b != '\t' && b != '\r' && b != '\n' {
				return fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, b)
			}
			i++
			continue
		}
		c, size := utf8.DecodeRune(data[i:])
		if c == utf8.RuneError && size == 1 {
			return fmt.Errorf("%w: invalid UTF-8", ErrInvalid)
		}
		if c == 0xfffe || c == 0xffff {
			return fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, c)
		}
		i += size
	}
	return nil
}

// preprocessXMLContext 在兼容性处理步骤检查取消信号，无MCE且命名空间全部受理解时原树零克隆直返
// 入参: root 原始元素树, understood 明确理解的命名空间, ctx 取消Context
// 返回: *xmlElement 唯一过滤根元素, error 兼容性或取消错误
func preprocessXMLContext(root *xmlElement, understood []string, ctx context.Context) (*xmlElement, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if root != nil && root.decoded != nil && !root.decoded.hasMCE && len(root.PreservedElements) == 0 && len(root.PreservedAttributes) == 0 {
		allUnderstood := true
		for _, ns := range root.decoded.namespaces {
			if !slices.Contains(understood, ns) {
				allUnderstood = false
				break
			}
		}
		if allUnderstood {
			return root, nil
		}
	}
	p := compatibilityProcessor{understood: map[string]bool{mcNamespace: true, xmlNamespace: true}, context: ctx}
	for _, namespace := range understood {
		p.understood[namespace] = true
	}
	fragment, err := p.element(root, compatibilityScope{})
	if err != nil {
		return nil, err
	}
	if len(fragment.elements) != 1 || len(compatibilityWords(fragment.text)) != 0 {
		return nil, fmt.Errorf("%w: MCE preprocessing must retain exactly one root element", ErrInvalid)
	}
	return fragment.elements[0], nil
}

// preprocessXMLContentContext 在兼容性处理步骤保留元素与保留扩展的文档相对顺序，供XML重写透传使用
// 入参: data 原始XML字节, understood 明确理解的命名空间, limits 资源上限, ctx 取消Context
// 返回: *xmlElement 唯一过滤根元素, map[*xmlElement][]xmlContent 含保留扩展的有序内容索引, error 解码、兼容性或取消错误
func preprocessXMLContentContext(data []byte, understood []string, limits Limits, ctx context.Context) (*xmlElement, map[*xmlElement][]xmlContent, error) {
	root, content, err := decodeXMLContent(data, limits, ctx)
	if err != nil {
		return nil, nil, err
	}
	p := compatibilityProcessor{understood: map[string]bool{mcNamespace: true, xmlNamespace: true}, content: content.nodes, includePreserved: true, context: ctx}
	for _, namespace := range understood {
		p.understood[namespace] = true
	}
	fragment, err := p.element(root, compatibilityScope{})
	if err != nil {
		return nil, nil, err
	}
	if len(fragment.elements) != 1 || len(compatibilityWords(fragment.text)) != 0 {
		return nil, nil, fmt.Errorf("%w: MCE preprocessing must retain exactly one root element", ErrInvalid)
	}
	return fragment.elements[0], content.nodes, nil
}

// cloneXMLElement 深拷贝被MCE保留的未知扩展元素子树，避免输出与原始树共享可变状态
// 入参: node 原始元素, ctx 取消Context
// 返回: *xmlElement 独立元素副本, error 取消错误
func cloneXMLElement(node *xmlElement, ctx context.Context) (*xmlElement, error) {
	if err := checkContext(ctx); err != nil {
		return nil, err
	}
	if node == nil {
		return nil, nil
	}
	cloned := &xmlElement{
		Name:                node.Name,
		Attr:                slices.Clone(node.Attr),
		Text:                node.Text,
		Namespaces:          maps.Clone(node.Namespaces),
		PreservedAttributes: slices.Clone(node.PreservedAttributes),
	}
	if len(node.Children) != 0 {
		cloned.Children = make([]*xmlElement, len(node.Children))
		for i, child := range node.Children {
			copyChild, err := cloneXMLElement(child, ctx)
			if err != nil {
				return nil, err
			}
			cloned.Children[i] = copyChild
		}
	}
	if len(node.PreservedElements) != 0 {
		cloned.PreservedElements = make([]*xmlElement, len(node.PreservedElements))
		for i, item := range node.PreservedElements {
			copyItem, err := cloneXMLElement(item, ctx)
			if err != nil {
				return nil, err
			}
			cloned.PreservedElements[i] = copyItem
		}
	}
	return cloned, nil
}

// compatibilityPrefixes 将当前元素上的前缀列表解析为命名空间URI
// 入参: node 提供命名空间作用域的元素, value XML空白分隔的前缀列表
// 返回: []string 命名空间URI列表, error 未声明前缀或词法错误
func compatibilityPrefixes(node *xmlElement, value string) ([]string, error) {
	var result []string
	for _, prefix := range compatibilityWords(value) {
		uri, ok := node.Namespaces[prefix]
		if !xmlNCName(prefix) || !ok || uri == "" || prefix == "xmlns" {
			return nil, fmt.Errorf("%w: invalid or undeclared MCE prefix %q", ErrInvalid, prefix)
		}
		result = append(result, uri)
	}
	return result, nil
}

// compatibilityQName 解析元素或属性规则中的带前缀QName及命名空间通配符，禁止无前缀默认命名空间绑定
// 入参: node 提供命名空间作用域的元素, value 单个限定名
// 返回: xml.Name 展开名称，星号仅允许作为带前缀名称的本地部分, error 错误信息
func compatibilityQName(node *xmlElement, value string) (xml.Name, error) {
	prefix, local, qualified := strings.Cut(value, ":")
	if !qualified || !xmlNCName(prefix) || local != "*" && !xmlNCName(local) {
		return xml.Name{}, fmt.Errorf("%w: invalid MCE QName %q", ErrInvalid, value)
	}
	uri, ok := node.Namespaces[prefix]
	if !ok || uri == "" || prefix == "xmlns" {
		return xml.Name{}, fmt.Errorf("%w: undeclared MCE QName prefix %q", ErrInvalid, prefix)
	}
	return xml.Name{Space: uri, Local: local}, nil
}

// compatibilityWords 按第一版MCE规则分割XML空白，不接受其他Unicode空白作为分隔符
// 入参: value 属性值或待检查文本
// 返回: []string 去除XML空白后的词项
func compatibilityWords(value string) []string {
	return strings.FieldsFunc(value, func(r rune) bool { return r == ' ' || r == '\t' || r == '\r' || r == '\n' })
}

// compatibilityNoXMLContext 检查移除兼容性包装时禁止出现的xml:lang或xml:space属性
// 入参: node 将被移除的元素
// 返回: error 存在xml:lang或xml:space时的结构错误
func compatibilityNoXMLContext(node *xmlElement) error {
	for _, name := range []string{"lang", "space"} {
		if _, ok := node.attributeNS(xmlNamespace, name); ok {
			return fmt.Errorf("%w: xml:%s on MCE or ProcessContent wrapper", ErrInvalid, name)
		}
	}
	return nil
}

// canonicalXML 按C14N1.0、Exclusive C14N1.0或C14N1.1生成文档或单个子树的UTF-8字节，遵循OPC输入限制并拒绝DTD与相对命名空间
// 入参: data XML原始字节, options 输入、算法、输出及取消选项
// 返回: []byte 独立规范化数据, error 解析、选择、命名空间或预算错误，失败无部分结果
func canonicalXML(data []byte, options canonicalXMLOptions) ([]byte, error) {
	options.limits = mergeLimits(DefaultLimits(), options.limits)
	if err := validateLimits(options.limits); err != nil {
		return nil, err
	}
	limit := min(options.limits.MaxPartBytes, options.limits.MaxPackageBytes)
	if int64(len(data)) > limit {
		return nil, fmt.Errorf("%w: canonical XML input bytes", ErrLimit)
	}
	if options.maxBytes == 0 {
		options.maxBytes = limit
	}
	if options.maxBytes < 0 {
		return nil, fmt.Errorf("%w: canonical XML output limit", ErrInvalid)
	}
	if err := checkContext(options.context); err != nil {
		return nil, err
	}
	var output bytes.Buffer
	w := canonicalWriter{options: options, output: packageOutput{writer: &output, context: options.context, limit: min(limit, options.maxBytes)}}
	if _, err := decodeXMLVisit(data, options.limits, w.token); err != nil {
		return nil, err
	}
	if options.selectElement != nil && !w.selected {
		return nil, fmt.Errorf("%w: canonical element not found", ErrInvalid)
	}
	if err := checkContext(options.context); err != nil {
		return nil, err
	}
	return output.Bytes(), nil
}

// canonicalXMLElement 基于已构建的元素树与祖先链直接执行C14N1.0、Exclusive C14N1.0或C14N1.1规范化，避免中间序列化与重解
// 入参: ancestors 目标元素之前的祖先链, target 待规范化的子树根元素, options 算法、预算及取消选项
// 返回: []byte 独立规范化数据, error 结构、命名空间、预算或取消错误，失败无部分结果
func canonicalXMLElement(ancestors []*xmlElement, target *xmlElement, options canonicalXMLOptions) ([]byte, error) {
	options.limits = mergeLimits(DefaultLimits(), options.limits)
	if err := validateLimits(options.limits); err != nil {
		return nil, err
	}
	limit := min(options.limits.MaxPartBytes, options.limits.MaxPackageBytes)
	if options.maxBytes == 0 {
		options.maxBytes = limit
	}
	if options.maxBytes < 0 {
		return nil, fmt.Errorf("%w: canonical XML output limit", ErrInvalid)
	}
	if target == nil {
		return nil, fmt.Errorf("%w: canonical element not found", ErrInvalid)
	}
	if err := checkContext(options.context); err != nil {
		return nil, err
	}
	var output bytes.Buffer
	w := canonicalWriter{options: options, output: packageOutput{writer: &output, context: options.context, limit: min(limit, options.maxBytes)}}
	inherited := map[string]string{"xml": xmlNamespace}
	depth := 0
	for _, ancestor := range ancestors {
		if err := checkContext(options.context); err != nil {
			return nil, err
		}
		if ancestor == nil {
			return nil, fmt.Errorf("%w: nil canonical ancestor", ErrInvalid)
		}
		depth++
		if depth > options.limits.MaxXMLDepth {
			return nil, fmt.Errorf("%w: canonical XML depth", ErrLimit)
		}
		ns, _, err := canonicalElementScope(inherited, ancestor.Attr)
		if err != nil {
			return nil, err
		}
		w.ancestors = append(w.ancestors, &xmlElement{Name: ancestor.Name, Attr: ancestor.Attr, Namespaces: ns})
		inherited = ns
	}
	var walk func(*xmlElement, map[string]string, int, bool) error
	walk = func(node *xmlElement, parentNS map[string]string, level int, selected bool) error {
		if err := checkContext(options.context); err != nil {
			return err
		}
		if node == nil {
			return fmt.Errorf("%w: nil canonical element", ErrInvalid)
		}
		if level > options.limits.MaxXMLDepth {
			return fmt.Errorf("%w: canonical XML depth", ErrLimit)
		}
		w.nodes++
		if w.nodes > options.limits.MaxXMLNodes {
			return fmt.Errorf("%w: canonical XML token count", ErrLimit)
		}
		ns, rawAttrs, err := canonicalElementScope(parentNS, node.Attr)
		if err != nil {
			return err
		}
		rawName := xml.Name{Local: node.Name.Local}
		if node.Name.Space != "" && ns[""] != node.Name.Space {
			for key, uri := range ns {
				if key != "" && uri == node.Name.Space && (rawName.Space == "" || key < rawName.Space) {
					rawName.Space = key
				}
			}
			if rawName.Space == "" {
				return fmt.Errorf("%w: undeclared canonical element namespace %q", ErrInvalid, node.Name.Space)
			}
		}
		elem := &xmlElement{Name: node.Name, Attr: node.Attr, Namespaces: ns}
		if err := w.start(xml.StartElement{Name: rawName, Attr: rawAttrs}, elem, selected); err != nil {
			return err
		}
		w.ancestors = append(w.ancestors, elem)
		if node.Text != "" {
			w.nodes++
			if w.nodes > options.limits.MaxXMLNodes {
				return fmt.Errorf("%w: canonical XML token count", ErrLimit)
			}
			if err := w.escaped(node.Text, false); err != nil {
				return err
			}
		}
		for _, child := range node.Children {
			if err := walk(child, ns, level+1, false); err != nil {
				return err
			}
		}
		if err := w.write("</" + canonicalQName(rawName) + ">"); err != nil {
			return err
		}
		w.rendered = w.rendered[:len(w.rendered)-1]
		w.ancestors = w.ancestors[:len(w.ancestors)-1]
		return nil
	}
	if err := walk(target, inherited, depth+1, true); err != nil {
		return nil, err
	}
	if err := checkContext(options.context); err != nil {
		return nil, err
	}
	return output.Bytes(), nil
}

// canonicalElementScope 基于祖先命名空间与当前元素声明计算有效作用域并生成原始前缀形式属性
// 入参: inherited 祖先命名空间映射, attrs 当前元素属性列表
// 返回: map[string]string 有效命名空间映射, []xml.Attr 原始前缀属性列表, error 非法、相对或未声明命名空间错误
func canonicalElementScope(inherited map[string]string, attrs []xml.Attr) (map[string]string, []xml.Attr, error) {
	ns := inherited
	cloned := false
	for _, attr := range attrs {
		isDefault := attr.Name == (xml.Name{Local: "xmlns"})
		isPrefixed := attr.Name.Space == "xmlns" || attr.Name.Space == xmlnsNamespace
		if !isDefault && !isPrefixed {
			continue
		}
		if attr.Value != "" {
			uri, err := opcURI(attr.Value)
			if err != nil || uri.Scheme == "" {
				return nil, nil, fmt.Errorf("%w: relative or invalid canonical namespace", ErrInvalid)
			}
		}
		if !cloned {
			ns = maps.Clone(inherited)
			cloned = true
		}
		prefix := ""
		if isPrefixed {
			prefix = attr.Name.Local
		}
		if err := xmlNamespaceBinding(prefix, attr.Value); err != nil {
			return nil, nil, err
		}
		ns[prefix] = attr.Value
	}
	rawAttrs := make([]xml.Attr, 0, len(attrs))
	for _, attr := range attrs {
		if attr.Name == (xml.Name{Local: "xmlns"}) {
			rawAttrs = append(rawAttrs, attr)
			continue
		}
		if attr.Name.Space == "xmlns" || attr.Name.Space == xmlnsNamespace {
			rawAttrs = append(rawAttrs, xml.Attr{Name: xml.Name{Space: "xmlns", Local: attr.Name.Local}, Value: attr.Value})
			continue
		}
		if attr.Name.Space == "" {
			rawAttrs = append(rawAttrs, attr)
			continue
		}
		if attr.Name.Space == xmlNamespace {
			rawAttrs = append(rawAttrs, xml.Attr{Name: xml.Name{Space: "xml", Local: attr.Name.Local}, Value: attr.Value})
			continue
		}
		prefix := ""
		for key, uri := range ns {
			if key != "" && uri == attr.Name.Space && (prefix == "" || key < prefix) {
				prefix = key
			}
		}
		if prefix == "" {
			return nil, nil, fmt.Errorf("%w: undeclared canonical attribute namespace %q", ErrInvalid, attr.Name.Space)
		}
		rawAttrs = append(rawAttrs, xml.Attr{Name: xml.Name{Space: prefix, Local: attr.Name.Local}, Value: attr.Value})
	}
	return ns, rawAttrs, nil
}

// canonicalQName 返回原始前缀对应的QName，不选择别名或生成新前缀
// 入参: name 原始XML名称，Space字段为前缀
// 返回: string QName
func canonicalQName(name xml.Name) string {
	if name.Space == "" {
		return name.Local
	}
	return name.Space + ":" + name.Local
}

// bytesViewString 返回仅限当前函数瞬时只读解析的零拷贝string视图，严禁逃逸至长期结构或返回值
// 入参: b 源字节切片
// 返回: string 零拷贝只读视图
func bytesViewString(b []byte) string {
	if len(b) == 0 {
		return ""
	}
	return unsafe.String(unsafe.SliceData(b), len(b))
}

// formatFlatNSID 返回文档格式对应的静态页面命名空间编号
// 入参: format 文档格式
// 返回: uint16 静态命名空间编号
func formatFlatNSID(format Format) uint16 {
	switch format {
	case FormatXPS:
		return flatNSXPS
	case FormatOpenXPS:
		return flatNSOpenXPS
	default:
		return flatNSEmpty
	}
}

// formatFlatKeyNSID 返回文档格式对应的静态资源字典键命名空间编号
// 入参: format 文档格式
// 返回: uint16 静态命名空间编号
func formatFlatKeyNSID(format Format) uint16 {
	switch format {
	case FormatXPS:
		return flatNSXPSKey
	case FormatOpenXPS:
		return flatNSOpenXPSKey
	default:
		return flatNSEmpty
	}
}

// flatStaticNSID 将高频标准命名空间URI零分配映射为静态编号，未命中返回0
// 入参: b 命名空间URI字节切片
// 返回: uint16 静态命名空间编号，未命中返回flatNSEmpty
func flatStaticNSID(b []byte) uint16 {
	switch string(b) {
	case xpsNamespace:
		return flatNSXPS
	case openXPSNamespace:
		return flatNSOpenXPS
	case xpsKeyNamespace:
		return flatNSXPSKey
	case openXPSKeyNamespace:
		return flatNSOpenXPSKey
	case xmlNamespace:
		return flatNSXML
	case xmlnsNamespace:
		return flatNSXMLNS
	case mcNamespace:
		return flatNSMC
	case opcRelsNS:
		return flatNSOPCRels
	case opcTypesNS:
		return flatNSOPCTypes
	}
	return flatNSEmpty
}

// flatStaticNameID 将XPS、OpenXPS、OPC及XML高频标准名称零分配映射为静态编号，未命中返回0
// 入参: b 名称字节切片
// 返回: uint16 静态名称编号，未命中返回flatNameEmpty
func flatStaticNameID(b []byte) uint16 {
	switch string(b) {
	case "FixedPage":
		return flatNameFixedPage
	case "Canvas":
		return flatNameCanvas
	case "Path":
		return flatNamePath
	case "Glyphs":
		return flatNameGlyphs
	case "SolidColorBrush":
		return flatNameSolidColorBrush
	case "ImageBrush":
		return flatNameImageBrush
	case "LinearGradientBrush":
		return flatNameLinearGradientBrush
	case "RadialGradientBrush":
		return flatNameRadialGradientBrush
	case "VisualBrush":
		return flatNameVisualBrush
	case "GradientStop":
		return flatNameGradientStop
	case "MatrixTransform":
		return flatNameMatrixTransform
	case "PathGeometry":
		return flatNamePathGeometry
	case "PathFigure":
		return flatNamePathFigure
	case "PolyLineSegment":
		return flatNamePolyLineSegment
	case "PolyBezierSegment":
		return flatNamePolyBezierSegment
	case "PolyQuadraticBezierSegment":
		return flatNamePolyQuadraticBezierSegment
	case "ArcSegment":
		return flatNameArcSegment
	case "ResourceDictionary":
		return flatNameResourceDictionary
	case "FixedPage.Resources":
		return flatNameFixedPageResources
	case "Canvas.Resources":
		return flatNameCanvasResources
	case "Canvas.RenderTransform":
		return flatNameCanvasRenderTransform
	case "Canvas.Clip":
		return flatNameCanvasClip
	case "Canvas.OpacityMask":
		return flatNameCanvasOpacityMask
	case "Path.Data":
		return flatNamePathData
	case "Path.Fill":
		return flatNamePathFill
	case "Path.Stroke":
		return flatNamePathStroke
	case "Path.Clip":
		return flatNamePathClip
	case "Path.RenderTransform":
		return flatNamePathRenderTransform
	case "Path.OpacityMask":
		return flatNamePathOpacityMask
	case "Glyphs.Fill":
		return flatNameGlyphsFill
	case "Glyphs.Clip":
		return flatNameGlyphsClip
	case "Glyphs.RenderTransform":
		return flatNameGlyphsRenderTransform
	case "Glyphs.OpacityMask":
		return flatNameGlyphsOpacityMask
	case "FixedDocumentSequence":
		return flatNameFixedDocumentSequence
	case "DocumentReference":
		return flatNameDocumentReference
	case "FixedDocument":
		return flatNameFixedDocument
	case "PageContent":
		return flatNamePageContent
	case "PageContent.LinkTargets":
		return flatNamePageContentLinkTargets
	case "LinkTarget":
		return flatNameLinkTarget
	case "Relationships":
		return flatNameRelationships
	case "Relationship":
		return flatNameRelationship
	case "Types":
		return flatNameTypes
	case "Default":
		return flatNameDefault
	case "Override":
		return flatNameOverride
	case "FontUri":
		return flatNameFontUri
	case "FontRenderingEmSize":
		return flatNameFontRenderingEmSize
	case "OriginX":
		return flatNameOriginX
	case "OriginY":
		return flatNameOriginY
	case "UnicodeString":
		return flatNameUnicodeString
	case "Indices":
		return flatNameIndices
	case "Fill":
		return flatNameFill
	case "Stroke":
		return flatNameStroke
	case "StrokeThickness":
		return flatNameStrokeThickness
	case "StrokeDashArray":
		return flatNameStrokeDashArray
	case "StrokeDashOffset":
		return flatNameStrokeDashOffset
	case "StrokeDashCap":
		return flatNameStrokeDashCap
	case "StrokeStartLineCap":
		return flatNameStrokeStartLineCap
	case "StrokeEndLineCap":
		return flatNameStrokeEndLineCap
	case "StrokeLineJoin":
		return flatNameStrokeLineJoin
	case "StrokeMiterLimit":
		return flatNameStrokeMiterLimit
	case "Data":
		return flatNameData
	case "Clip":
		return flatNameClip
	case "RenderTransform":
		return flatNameRenderTransform
	case "Opacity":
		return flatNameOpacity
	case "OpacityMask":
		return flatNameOpacityMask
	case "Name":
		return flatNameName
	case "BidiLevel":
		return flatNameBidiLevel
	case "IsSideways":
		return flatNameIsSideways
	case "StyleSimulations":
		return flatNameStyleSimulations
	case "CaretStops":
		return flatNameCaretStops
	case "DeviceFontName":
		return flatNameDeviceFontName
	case "Width":
		return flatNameWidth
	case "Height":
		return flatNameHeight
	case "ContentBox":
		return flatNameContentBox
	case "BleedBox":
		return flatNameBleedBox
	case "Color":
		return flatNameColor
	case "Offset":
		return flatNameOffset
	case "ImageSource":
		return flatNameImageSource
	case "Viewbox":
		return flatNameViewbox
	case "Viewport":
		return flatNameViewport
	case "ViewboxUnits":
		return flatNameViewboxUnits
	case "ViewportUnits":
		return flatNameViewportUnits
	case "TileMode":
		return flatNameTileMode
	case "Transform":
		return flatNameTransform
	case "Matrix":
		return flatNameMatrix
	case "StartPoint":
		return flatNameStartPoint
	case "EndPoint":
		return flatNameEndPoint
	case "Points":
		return flatNamePoints
	case "Point":
		return flatNamePoint
	case "Size":
		return flatNameSize
	case "RotationAngle":
		return flatNameRotationAngle
	case "IsLargeArc":
		return flatNameIsLargeArc
	case "SweepDirection":
		return flatNameSweepDirection
	case "IsClosed":
		return flatNameIsClosed
	case "IsFilled":
		return flatNameIsFilled
	case "IsStroked":
		return flatNameIsStroked
	case "Figures":
		return flatNameFigures
	case "FillRule":
		return flatNameFillRule
	case "Key":
		return flatNameKey
	case "Source":
		return flatNameSource
	case "Target":
		return flatNameTarget
	case "TargetMode":
		return flatNameTargetMode
	case "Type":
		return flatNameType
	case "Id":
		return flatNameId
	case "Extension":
		return flatNameExtension
	case "PartName":
		return flatNamePartName
	case "ContentType":
		return flatNameContentType
	case "xml":
		return flatNameXML
	case "xmlns":
		return flatNameXMLNS
	case "lang":
		return flatNameLang
	case "x":
		return flatNameX
	case "r":
		return flatNameR
	case "mc":
		return flatNameMC
	case "Ignorable":
		return flatNameIgnorable
	case "FixedPage.NavigateUri":
		return flatNameFixedPageNavigateUri
	case "RenderOptions.EdgeMode":
		return flatNameRenderOptionsEdgeMode
	case "AutomationProperties.Name":
		return flatNameAutomationPropertiesName
	case "AutomationProperties.HelpText":
		return flatNameAutomationPropertiesHelpText
	case "SnapsToDevicePixels":
		return flatNameSnapsToDevicePixels
	case "ColorInterpolationMode":
		return flatNameColorInterpolationMode
	case "SpreadMethod":
		return flatNameSpreadMethod
	case "Center":
		return flatNameCenter
	case "GradientOrigin":
		return flatNameGradientOrigin
	case "RadiusX":
		return flatNameRadiusX
	case "RadiusY":
		return flatNameRadiusY
	case "MappingMode":
		return flatNameMappingMode
	case "Visual":
		return flatNameVisual
	}
	return flatNameEmpty
}

// internFlatAttrConst 将高频固定布局属性值与标准命名空间零分配匹配为编译期常量，未命中返回独立string拷贝
// 入参: b 属性值字节切片
// 返回: string 独立安全字符串
func internFlatAttrConst(b []byte) string {
	switch string(b) {
	case "":
		return ""
	case "0":
		return "0"
	case "1":
		return "1"
	case "true":
		return "true"
	case "false":
		return "false"
	case "#FF000000":
		return "#FF000000"
	case "#ff000000":
		return "#ff000000"
	case "#000000":
		return "#000000"
	case "#FFFFFF":
		return "#FFFFFF"
	case "#FFFFFFFF":
		return "#FFFFFFFF"
	case "#ffffffff":
		return "#ffffffff"
	case "Absolute":
		return "Absolute"
	case "None":
		return "None"
	case "Tile":
		return "Tile"
	case "Flat":
		return "Flat"
	case "Round":
		return "Round"
	case "Square":
		return "Square"
	case "Triangle":
		return "Triangle"
	case "Miter":
		return "Miter"
	case "Bevel":
		return "Bevel"
	case "EvenOdd":
		return "EvenOdd"
	case "NonZero":
		return "NonZero"
	case "BoldSimulation":
		return "BoldSimulation"
	case "ItalicSimulation":
		return "ItalicSimulation"
	case "BoldItalicSimulation":
		return "BoldItalicSimulation"
	case "Aliased":
		return "Aliased"
	case "Pad":
		return "Pad"
	case "Reflect":
		return "Reflect"
	case "Repeat":
		return "Repeat"
	case "SRgbLinearInterpolation":
		return "SRgbLinearInterpolation"
	case "ScRgbLinearInterpolation":
		return "ScRgbLinearInterpolation"
	case "en-US":
		return "en-US"
	case "en":
		return "en"
	case "zh-CN":
		return "zh-CN"
	case "und":
		return "und"
	case xpsNamespace:
		return xpsNamespace
	case openXPSNamespace:
		return openXPSNamespace
	case xpsKeyNamespace:
		return xpsKeyNamespace
	case openXPSKeyNamespace:
		return openXPSKeyNamespace
	case xmlNamespace:
		return xmlNamespace
	case mcNamespace:
		return mcNamespace
	}
	return string(b)
}

// acquireFlatXMLDoc 从对象池借用已重置的无指针扁平XML文档表
// 返回: *flatXMLDoc 可用扁平文档实例
func acquireFlatXMLDoc() *flatXMLDoc {
	if pooled := flatXMLDocPool.Get(); pooled != nil {
		return pooled.(*flatXMLDoc)
	}
	return &flatXMLDoc{root: -1}
}

// releaseFlatXMLDoc 释放关联ZIP读取缓冲并按8MB上限决定归还池化，无指针切片仅[:0]零clear
// 入参: doc 待归还扁平文档句柄，nil时忽略
func releaseFlatXMLDoc(doc *flatXMLDoc) {
	if doc == nil {
		return
	}
	if doc.zipBufHolder != nil {
		releasePackageZIPReadBuf(doc.zipBufHolder)
		doc.zipBufHolder = nil
	}
	doc.src = nil
	totalBytes := cap(doc.nodes)*40 + cap(doc.attrs)*16 + cap(doc.decodeBuf) +
		cap(doc.nsBindings)*8 + cap(doc.dynNameBuf) + cap(doc.dynNames)*8 +
		cap(doc.dynNSBuf) + cap(doc.dynNS)*8 + cap(doc.seenNS)*2 +
		cap(doc.stack)*28 + cap(doc.attrSeen)*4
	if totalBytes > flatXMLMaxPoolBytes {
		return
	}
	doc.nodes = doc.nodes[:0]
	doc.attrs = doc.attrs[:0]
	doc.decodeBuf = doc.decodeBuf[:0]
	doc.nsBindings = doc.nsBindings[:0]
	doc.dynNameBuf = doc.dynNameBuf[:0]
	doc.dynNames = doc.dynNames[:0]
	doc.dynNSBuf = doc.dynNSBuf[:0]
	doc.dynNS = doc.dynNS[:0]
	doc.seenNS = doc.seenNS[:0]
	doc.stack = doc.stack[:0]
	doc.attrSeen = doc.attrSeen[:0]
	doc.root = -1
	doc.hasMCE = false
	doc.hasResources = false
	doc.hasNames = false
	doc.hasNonWSText = false
	flatXMLDocPool.Put(doc)
}

// decodeXMLFlatContext 使用单遍融合SWAR UTF-8校验与全标量无指针扁平表解码只读内存XML，遇非ASCII名称或CDATA时返回ok=false供回退
// 入参: data 原始XML字节, limits 资源上限, ctx 取消Context
// 返回: *flatXMLDoc 池化扁平XML文档, bool 是否命中快速扁平路径, error 编码、XML、预算或取消错误
func decodeXMLFlatContext(data []byte, limits Limits, ctx context.Context) (*flatXMLDoc, bool, error) {
	if err := checkContext(ctx); err != nil {
		return nil, true, err
	}
	decoded, encoding, _, err := xmlSplitEncodingAndBOM(data, limits.MaxPartBytes)
	if err != nil {
		return nil, true, err
	}
	doc := acquireFlatXMLDoc()
	ok, ferr := parseFlatUTF8XML(decoded, encoding, limits, ctx, doc)
	if !ok {
		releaseFlatXMLDoc(doc)
		return nil, false, nil
	}
	if ferr != nil {
		releaseFlatXMLDoc(doc)
		return nil, true, ferr
	}
	if err := checkContext(ctx); err != nil {
		releaseFlatXMLDoc(doc)
		return nil, true, err
	}
	return doc, true, nil
}

// parseFlatUTF8XML 将已去BOM的UTF-8 XML单遍解析至全标量无指针flatXMLDoc，严格执行XML 1.0命名空间、属性唯一性、实体解码与空白规范化
// 入参: decoded 已去BOM的UTF-8字节, encoding 原编码名, limits 深度/节点/命名空间上限, ctx 可选取消Context, doc 目标扁平文档
// 返回: bool 是否由扁平解析器处理完成（false表示须回退通用解码器）, error XML或资源预算错误
func parseFlatUTF8XML(decoded []byte, encoding string, limits Limits, ctx context.Context, doc *flatXMLDoc) (bool, error) {
	if len(decoded) > math.MaxInt32 {
		return false, nil
	}
	namespaceLimit := limits.MaxXMLBindings
	if namespaceLimit == 0 {
		namespaceLimit = DefaultLimits().MaxXMLBindings
	}
	if namespaceLimit < 1 {
		return true, fmt.Errorf("%w: XML namespace binding limit", ErrInvalid)
	}
	doc.src = decoded
	doc.root = -1
	n := len(decoded)
	pos := 0
	namespaceWork := 0
	count := 0
	started := false
	nextCheck := 0
	for pos < n {
		if ctx != nil && pos >= nextCheck {
			nextCheck = pos + 4096
			if err := checkContext(ctx); err != nil {
				return true, err
			}
		}
		if decoded[pos] != '<' {
			textStart := pos
			lt := bytes.IndexByte(decoded[pos:], '<')
			if lt < 0 {
				pos = n
			} else {
				pos += lt
			}
			chunk := decoded[textStart:pos]
			if len(doc.stack) == 0 {
				if !xmlWhitespaceBytes(chunk) {
					return true, fmt.Errorf("%w: text outside XML root", ErrInvalid)
				}
			} else {
				needDecode, textErr := scanFastXMLTextRaw(chunk)
				if textErr != nil {
					return true, textErr
				}
				frame := &doc.stack[len(doc.stack)-1]
				if frame.flags&flatNodeHasText == 0 {
					if !needDecode {
						if !doc.hasNonWSText && !xmlWhitespaceBytes(chunk) {
							doc.hasNonWSText = true
						}
						frame.textStart = uint32(textStart)
						frame.textLen = uint32(len(chunk))
						frame.flags |= flatNodeHasText
					} else {
						decOff := len(doc.decodeBuf)
						for i := 0; i < len(chunk); {
							c := chunk[i]
							switch c {
							case '&':
								r, next, err := parseFastXMLEntityBytes(chunk, i)
								if err != nil {
									return true, err
								}
								doc.decodeBuf = utf8.AppendRune(doc.decodeBuf, r)
								i = next
							case '\r':
								if i+1 < len(chunk) && chunk[i+1] == '\n' {
									i++
								}
								doc.decodeBuf = append(doc.decodeBuf, '\n')
								i++
							default:
								doc.decodeBuf = append(doc.decodeBuf, c)
								i++
							}
						}
						if len(doc.decodeBuf) > math.MaxInt32 {
							return false, nil
						}
						if !doc.hasNonWSText && !xmlWhitespaceBytes(doc.decodeBuf[decOff:]) {
							doc.hasNonWSText = true
						}
						frame.textStart = uint32(decOff)
						frame.textLen = uint32(len(doc.decodeBuf) - decOff)
						frame.flags |= flatNodeHasText | flatNodeTextInDecodeBuf
					}
				} else {
					if frame.flags&flatNodeTextInDecodeBuf == 0 {
						newOff := len(doc.decodeBuf)
						doc.decodeBuf = append(doc.decodeBuf, decoded[frame.textStart:frame.textStart+frame.textLen]...)
						frame.textStart = uint32(newOff)
						frame.flags |= flatNodeTextInDecodeBuf
					} else if int(frame.textStart+frame.textLen) != len(doc.decodeBuf) {
						newOff := len(doc.decodeBuf)
						doc.decodeBuf = append(doc.decodeBuf, doc.decodeBuf[frame.textStart:frame.textStart+frame.textLen]...)
						frame.textStart = uint32(newOff)
					}
					addOff := len(doc.decodeBuf)
					if !needDecode {
						doc.decodeBuf = append(doc.decodeBuf, chunk...)
					} else {
						for i := 0; i < len(chunk); {
							c := chunk[i]
							switch c {
							case '&':
								r, next, err := parseFastXMLEntityBytes(chunk, i)
								if err != nil {
									return true, err
								}
								doc.decodeBuf = utf8.AppendRune(doc.decodeBuf, r)
								i = next
							case '\r':
								if i+1 < len(chunk) && chunk[i+1] == '\n' {
									i++
								}
								doc.decodeBuf = append(doc.decodeBuf, '\n')
								i++
							default:
								doc.decodeBuf = append(doc.decodeBuf, c)
								i++
							}
						}
					}
					if len(doc.decodeBuf) > math.MaxInt32 {
						return false, nil
					}
					if !doc.hasNonWSText && !xmlWhitespaceBytes(doc.decodeBuf[addOff:]) {
						doc.hasNonWSText = true
					}
					frame.textLen = uint32(len(doc.decodeBuf)) - frame.textStart
				}
			}
			started = true
			continue
		}
		if pos+1 >= n {
			return true, fmt.Errorf("%w: unexpected EOF after <", ErrInvalid)
		}
		switch decoded[pos+1] {
		case '!':
			if bytes.HasPrefix(decoded[pos:], xmlCommentPrefix) {
				end := bytes.Index(decoded[pos+4:], xmlCommentSuffix)
				if end < 0 {
					return true, fmt.Errorf("%w: unclosed XML comment", ErrInvalid)
				}
				body := decoded[pos+4 : pos+4+end]
				if bytes.Contains(body, xmlCommentDashDash) || len(body) > 0 && body[len(body)-1] == '-' || !xmlValidBytes(body) {
					return true, fmt.Errorf("%w: invalid XML comment", ErrInvalid)
				}
				pos += 4 + end + 3
				started = true
				continue
			}
			if bytes.HasPrefix(decoded[pos:], xmlCDATAPrefix) {
				return false, nil
			}
			return true, fmt.Errorf("%w: XML document type declarations are forbidden", ErrInvalid)
		case '?':
			end := bytes.Index(decoded[pos+2:], xmlPISuffix)
			if end < 0 {
				return true, fmt.Errorf("%w: unclosed XML processing instruction", ErrInvalid)
			}
			piRaw := decoded[pos : pos+2+end+2]
			inner := decoded[pos+2 : pos+2+end]
			if !xmlValidBytes(inner) {
				return true, fmt.Errorf("%w: invalid XML processing instruction", ErrInvalid)
			}
			tEnd := 0
			for tEnd < len(inner) && !xmlSpace(inner[tEnd]) {
				tEnd++
			}
			target := string(inner[:tEnd])
			if !xmlNCName(target) {
				return true, fmt.Errorf("%w: invalid XML processing instruction", ErrInvalid)
			}
			sep := 2 + len(target)
			if sep >= len(piRaw) || !xmlSpace(piRaw[sep]) && !bytes.Equal(piRaw[sep:], xmlPISuffix) {
				return true, fmt.Errorf("%w: invalid XML processing instruction", ErrInvalid)
			}
			if strings.EqualFold(target, "xml") {
				if started || target != "xml" {
					return true, fmt.Errorf("%w: misplaced XML declaration", ErrInvalid)
				}
				inst := bytes.TrimLeft(inner[tEnd:], " \t\r\n")
				if err := xmlDeclaration(inst, encoding); err != nil {
					return true, err
				}
			}
			pos += 2 + end + 2
			started = true
			continue
		case '/':
			pos += 2
			endSp, endLoc, nextPos, fallback, err := scanFastXMLQNameBytes(decoded, pos)
			if fallback {
				return false, nil
			}
			if err != nil {
				return true, err
			}
			pos = nextPos
			for pos < n && xmlSpace(decoded[pos]) {
				pos++
			}
			if pos >= n || decoded[pos] != '>' {
				return true, fmt.Errorf("%w: unclosed XML end tag", ErrInvalid)
			}
			pos++
			if len(doc.stack) == 0 {
				return true, fmt.Errorf("%w: mismatched XML end element", ErrInvalid)
			}
			topIdx := len(doc.stack) - 1
			top := doc.stack[topIdx]
			endSpID, okSp := doc.internName(endSp)
			endLocID, okLoc := doc.internName(endLoc)
			if !okSp || !okLoc {
				return false, nil
			}
			if top.rawSpaceID != endSpID || top.rawLocalID != endLocID {
				return true, fmt.Errorf("%w: mismatched XML end element", ErrInvalid)
			}
			if top.flags&flatNodeHasText != 0 {
				nd := &doc.nodes[top.nodeIdx]
				nd.textOff = top.textStart
				nd.textLen = top.textLen
				nd.flags = top.flags
			}
			doc.stack = doc.stack[:topIdx]
			started = true
			continue
		}
		pos++
		rawSp, rawLoc, nextPos, fallback, err := scanFastXMLQNameBytes(decoded, pos)
		if fallback {
			return false, nil
		}
		if err != nil {
			return true, err
		}
		rawLocID, okLoc := doc.internName(rawLoc)
		rawSpID, okSp := doc.internName(rawSp)
		if !okLoc || !okSp {
			return false, nil
		}
		if !doc.hasResources && (rawLocID == flatNameResourceDictionary || rawLocID == flatNameFixedPageResources || rawLocID == flatNameCanvasResources || bytes.HasSuffix(rawLoc, flatResourcesSuffix)) {
			doc.hasResources = true
		}
		pos = nextPos
		firstAttr := uint32(len(doc.attrs))
		selfClosing := false
		for {
			wsStart := pos
			for pos < n && xmlSpace(decoded[pos]) {
				pos++
			}
			if pos >= n {
				return true, fmt.Errorf("%w: incomplete start tag", ErrInvalid)
			}
			if decoded[pos] == '>' {
				pos++
				break
			}
			if decoded[pos] == '/' {
				if pos+1 >= n || decoded[pos+1] != '>' {
					return true, fmt.Errorf("%w: malformed empty XML element", ErrInvalid)
				}
				selfClosing = true
				pos += 2
				break
			}
			if pos == wsStart {
				return true, fmt.Errorf("%w: missing whitespace between XML attributes", ErrInvalid)
			}
			attrSp, attrLoc, afterName, attrFallback, attrErr := scanFastXMLQNameBytes(decoded, pos)
			if attrFallback {
				return false, nil
			}
			if attrErr != nil {
				return true, attrErr
			}
			attrLocID, okALoc := doc.internName(attrLoc)
			attrSpID, okASp := doc.internName(attrSp)
			if !okALoc || !okASp {
				return false, nil
			}
			pos = afterName
			for pos < n && xmlSpace(decoded[pos]) {
				pos++
			}
			if pos >= n || decoded[pos] != '=' {
				return true, fmt.Errorf("%w: missing XML attribute assignment", ErrInvalid)
			}
			pos++
			for pos < n && xmlSpace(decoded[pos]) {
				pos++
			}
			if pos >= n || decoded[pos] != '"' && decoded[pos] != '\'' {
				return true, fmt.Errorf("%w: unquoted XML attribute", ErrInvalid)
			}
			quote := decoded[pos]
			pos++
			valStart := pos
			qIdx := bytes.IndexByte(decoded[pos:], quote)
			if qIdx < 0 {
				return true, fmt.Errorf("%w: incomplete XML attribute", ErrInvalid)
			}
			valEnd := pos + qIdx
			pos = valEnd + 1
			rawVal := decoded[valStart:valEnd]
			needDecode, attrValErr := scanFastXMLAttrRaw(rawVal)
			if attrValErr != nil {
				return true, attrValErr
			}
			var valOff, valLen, attrFlags uint32
			var valBytes []byte
			if !needDecode {
				valOff = uint32(valStart)
				valLen = uint32(valEnd - valStart)
				valBytes = rawVal
			} else {
				decStart := len(doc.decodeBuf)
				for i := 0; i < len(rawVal); {
					c := rawVal[i]
					switch c {
					case '&':
						r, next, eErr := parseFastXMLEntityBytes(rawVal, i)
						if eErr != nil {
							return true, eErr
						}
						doc.decodeBuf = utf8.AppendRune(doc.decodeBuf, r)
						i = next
					case '\r':
						if i+1 < len(rawVal) && rawVal[i+1] == '\n' {
							i++
						}
						doc.decodeBuf = append(doc.decodeBuf, ' ')
						i++
					case '\t', '\n':
						doc.decodeBuf = append(doc.decodeBuf, ' ')
						i++
					default:
						doc.decodeBuf = append(doc.decodeBuf, c)
						i++
					}
				}
				if len(doc.decodeBuf) > math.MaxInt32 {
					return false, nil
				}
				valOff = uint32(decStart)
				valLen = uint32(len(doc.decodeBuf) - decStart)
				attrFlags = flatAttrInDecodeBuf
				valBytes = doc.decodeBuf[decStart:]
			}
			if !doc.hasNames && attrLocID == flatNameName && attrSpID == flatNameEmpty {
				doc.hasNames = true
			}
			if !doc.hasResources {
				if attrLocID == flatNameKey || attrLocID == flatNameVisual || attrLocID == flatNameOpacityMask {
					doc.hasResources = true
				} else if len(valBytes) >= 15 && bytes.HasPrefix(bytes.TrimLeft(valBytes, " \t\r\n"), flatStaticResourcePrefix) {
					doc.hasResources = true
				}
			}
			doc.attrs = append(doc.attrs, flatXMLAttr{
				spaceID: attrSpID,
				localID: attrLocID,
				flags:   attrFlags,
				valOff:  valOff,
				valLen:  valLen,
			})
		}
		count++
		if count > limits.MaxXMLNodes || len(doc.stack) >= limits.MaxXMLDepth {
			return true, fmt.Errorf("%w: XML complexity", ErrLimit)
		}
		attrCount := uint32(len(doc.attrs)) - firstAttr
		var curScope int32
		var scopeSize int
		if len(doc.stack) > 0 {
			parentFrame := &doc.stack[len(doc.stack)-1]
			curScope = doc.nodes[parentFrame.nodeIdx].nsScope
			scopeSize = int(parentFrame.scopeSize)
		} else if doc.root >= 0 {
			return true, fmt.Errorf("%w: multiple XML roots", ErrInvalid)
		} else {
			doc.nsBindings = append(doc.nsBindings, flatXMLNSBinding{prev: -1, prefixID: flatNameXML, nsID: flatNSXML})
			curScope = int32(len(doc.nsBindings) - 1)
			scopeSize = 1
			namespaceWork++
		}
		nodeAttrs := doc.attrs[firstAttr : firstAttr+attrCount]
		useSortSeen := attrCount > 12
		if useSortSeen {
			doc.attrSeen = doc.attrSeen[:0]
			for _, a := range nodeAttrs {
				doc.attrSeen = append(doc.attrSeen, uint32(a.spaceID)<<16|uint32(a.localID))
			}
			slices.Sort(doc.attrSeen)
			for i := 1; i < len(doc.attrSeen); i++ {
				if doc.attrSeen[i] == doc.attrSeen[i-1] {
					dupLoc := uint16(doc.attrSeen[i])
					return true, fmt.Errorf("%w: duplicate XML attribute %s", ErrInvalid, doc.nameString(dupLoc))
				}
			}
		}
		declarations := false
		for i := range nodeAttrs {
			a := nodeAttrs[i]
			if !useSortSeen {
				for j := range i {
					if nodeAttrs[j].spaceID == a.spaceID && nodeAttrs[j].localID == a.localID {
						return true, fmt.Errorf("%w: duplicate XML attribute %s", ErrInvalid, doc.nameString(a.localID))
					}
				}
			}
			if a.spaceID == flatNameXMLNS || a.spaceID == flatNameEmpty && a.localID == flatNameXMLNS {
				if !declarations && len(doc.stack) > 0 {
					if scopeSize > namespaceLimit-namespaceWork {
						return true, fmt.Errorf("%w: XML namespace copy budget", ErrLimit)
					}
					namespaceWork += scopeSize
				}
				declarations = true
				prefixID := a.localID
				if a.spaceID == flatNameEmpty {
					prefixID = flatNameEmpty
				}
				nsBytes := doc.attrBytes(a)
				nsID, okNS := doc.internNS(nsBytes)
				if !okNS {
					return false, nil
				}
				if prefixID == flatNameXMLNS || nsID == flatNSXMLNS || prefixID == flatNameXML && nsID != flatNSXML || prefixID != flatNameXML && nsID == flatNSXML || prefixID != flatNameEmpty && nsID == flatNSEmpty {
					return true, fmt.Errorf("%w: illegal namespace binding %q", ErrInvalid, doc.nameString(prefixID))
				}
				if _, exists := doc.lookupNS(curScope, prefixID); !exists {
					if namespaceWork == namespaceLimit {
						return true, fmt.Errorf("%w: XML namespace binding budget", ErrLimit)
					}
					namespaceWork++
					scopeSize++
				}
				doc.nsBindings = append(doc.nsBindings, flatXMLNSBinding{prev: curScope, prefixID: prefixID, nsID: nsID})
				curScope = int32(len(doc.nsBindings) - 1)
				if nsID != flatNSEmpty {
					doc.recordNS(nsID)
				}
			}
		}
		var elemSpaceID uint16
		if rawSpID != flatNameEmpty {
			nsID, found := doc.lookupNS(curScope, rawSpID)
			if !found || rawSpID == flatNameXMLNS {
				return true, fmt.Errorf("%w: undeclared namespace prefix %q", ErrInvalid, doc.nameString(rawSpID))
			}
			elemSpaceID = nsID
		} else {
			elemSpaceID, _ = doc.lookupNS(curScope, flatNameEmpty)
		}
		doc.recordNS(elemSpaceID)
		if useSortSeen {
			doc.attrSeen = doc.attrSeen[:0]
		}
		for i := range nodeAttrs {
			a := &nodeAttrs[i]
			if a.spaceID == flatNameXMLNS {
				a.spaceID = flatNSXMLNS
				a.flags |= flatAttrIsXMLNS
				continue
			}
			if a.spaceID == flatNameEmpty && a.localID == flatNameXMLNS {
				a.flags |= flatAttrIsXMLNS | flatAttrDefaultXMLNS
				continue
			}
			var expSpaceID uint16
			if a.spaceID != flatNameEmpty {
				nsID, found := doc.lookupNS(curScope, a.spaceID)
				if !found || a.spaceID == flatNameXMLNS {
					return true, fmt.Errorf("%w: undeclared namespace prefix %q", ErrInvalid, doc.nameString(a.spaceID))
				}
				expSpaceID = nsID
			}
			a.spaceID = expSpaceID
			if useSortSeen {
				doc.attrSeen = append(doc.attrSeen, uint32(expSpaceID)<<16|uint32(a.localID))
			} else {
				for j := range i {
					prev := nodeAttrs[j]
					if prev.flags&flatAttrIsXMLNS != 0 {
						continue
					}
					if prev.spaceID == expSpaceID && prev.localID == a.localID {
						return true, fmt.Errorf("%w: duplicate expanded attribute %s", ErrInvalid, doc.nameString(a.localID))
					}
				}
			}
			if expSpaceID != flatNSEmpty {
				doc.recordNS(expSpaceID)
			}
		}
		if useSortSeen && len(doc.attrSeen) > 1 {
			slices.Sort(doc.attrSeen)
			for i := 1; i < len(doc.attrSeen); i++ {
				if doc.attrSeen[i] == doc.attrSeen[i-1] {
					dupLoc := uint16(doc.attrSeen[i])
					return true, fmt.Errorf("%w: duplicate expanded attribute %s", ErrInvalid, doc.nameString(dupLoc))
				}
			}
		}
		nodeIdx := int32(len(doc.nodes))
		doc.nodes = append(doc.nodes, flatXMLNode{
			spaceID:    elemSpaceID,
			localID:    rawLocID,
			firstAttr:  firstAttr,
			attrCount:  attrCount,
			firstChild: -1,
			nextSib:    -1,
			nsScope:    curScope,
		})
		if len(doc.stack) > 0 {
			parentFrame := &doc.stack[len(doc.stack)-1]
			parentNode := &doc.nodes[parentFrame.nodeIdx]
			if parentFrame.lastChild < 0 {
				parentNode.firstChild = nodeIdx
			} else {
				doc.nodes[parentFrame.lastChild].nextSib = nodeIdx
			}
			parentFrame.lastChild = nodeIdx
			parentNode.childCount++
		} else {
			doc.root = nodeIdx
		}
		if !selfClosing {
			if scopeSize > math.MaxUint16 {
				return false, nil
			}
			doc.stack = append(doc.stack, flatXMLStackFrame{
				nodeIdx:    nodeIdx,
				lastChild:  -1,
				rawSpaceID: rawSpID,
				rawLocalID: rawLocID,
				scopeSize:  uint16(scopeSize),
			})
		}
		started = true
	}
	if doc.root < 0 {
		return true, fmt.Errorf("%w: empty XML", ErrInvalid)
	}
	if len(doc.stack) != 0 {
		return true, fmt.Errorf("%w: unclosed XML element", ErrInvalid)
	}
	return true, nil
}

// Write 在扩展属性转义缓冲区前检查剩余字节与取消状态
// 入参: data 转义片段
// 返回: int 已写入字节数, error 资源或取消错误
func (b *xmlRewriteBuffer) Write(data []byte) (int, error) {
	if err := checkContext(b.context); err != nil {
		return 0, err
	}
	if int64(len(data)) > b.maximum-int64(b.Len()) {
		return 0, fmt.Errorf("%w: XML attribute escape byte budget", ErrLimit)
	}
	if len(data) > b.Available() {
		capacity := int(b.maximum)
		if int64(b.Cap()) <= b.maximum/2 {
			capacity = max(b.Len()+len(data), b.Cap()*2)
		}
		buffer := make([]byte, b.Len(), capacity)
		copy(buffer, b.Bytes())
		b.Buffer = *bytes.NewBuffer(buffer)
	}
	return b.Buffer.Write(data)
}

// Read 为标准库XML解码器提供批量字节读取能力，彻底消除逐字节虚函数调用与Context检查
// 入参: output 接收缓冲
// 返回: int 已读字节数, error 输入、编码或结束信息
func (s *xmlTokenInput) Read(output []byte) (int, error) {
	if len(output) == 0 {
		return 0, nil
	}
	if r, ok := s.reader.(io.Reader); ok {
		n, err := r.Read(output)
		if n > 0 && s.data == nil {
			s.buffer = append(s.buffer, output[:n]...)
		}
		return n, err
	}
	for index := range output {
		value, err := s.ReadByte()
		if err != nil {
			return index, err
		}
		output[index] = value
	}
	return len(output), nil
}

// ReadByte 保存前向词元的原始字节，完整字节输入不额外复制
// 返回: byte UTF-8字节, error 输入或结束信息
func (s *xmlTokenInput) ReadByte() (byte, error) {
	value, err := s.reader.ReadByte()
	if err == nil && s.data == nil {
		s.buffer = append(s.buffer, value)
	}
	return value, err
}

// Read 批量校验并输出UTF-8字节块，在纯ASCII与多字节UTF-8路径下绕过逐字节包装
// 入参: output 接收缓冲
// 返回: int 已写入字节数, error 输入、编码、预算、取消或结束信息
func (s *xmlUTF8Stream) Read(output []byte) (int, error) {
	if len(output) == 0 {
		return 0, nil
	}
	if err := checkContext(s.context); err != nil {
		return 0, err
	}
	written := 0
	for s.position < s.count && written < len(output) {
		output[written] = s.pending[s.position]
		s.position++
		written++
	}
	if written == len(output) {
		return written, nil
	}
	if s.encoding == "utf-8" {
		rem := len(output) - written
		avail := s.reader.Buffered()
		if avail == 0 {
			if _, err := s.reader.Peek(1); err != nil && err != io.EOF {
				return written, err
			}
			avail = s.reader.Buffered()
		}
		if avail > 0 {
			take := min(rem, avail)
			if int64(take) > s.limit-s.consumed {
				take = int(s.limit - s.consumed)
				if take <= 0 {
					if written > 0 {
						return written, nil
					}
					return 0, fmt.Errorf("%w: forward XML byte budget", ErrLimit)
				}
			}
			peeked, _ := s.reader.Peek(take)
			validLen := 0
			for validLen+8 <= len(peeked) {
				w := binary.LittleEndian.Uint64(peeked[validLen:])
				if mask := (w | (w - xmlSWARLo20)) & xmlSWARHi80; mask == 0 {
					validLen += 8
					continue
				} else {
					validLen += bits.TrailingZeros64(mask) >> 3
				}
				b := peeked[validLen]
				if b < utf8.RuneSelf {
					if b != '\t' && b != '\r' && b != '\n' {
						if validLen > 0 {
							copy(output[written:], peeked[:validLen])
							_, _ = s.reader.Discard(validLen)
							s.consumed += int64(validLen)
							return written + validLen, nil
						}
						if written > 0 {
							return written, nil
						}
						return 0, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, b)
					}
					validLen++
					continue
				}
				if !utf8.FullRune(peeked[validLen:]) {
					break
				}
				c, size := utf8.DecodeRune(peeked[validLen:])
				if c == utf8.RuneError && size == 1 {
					if validLen > 0 {
						copy(output[written:], peeked[:validLen])
						_, _ = s.reader.Discard(validLen)
						s.consumed += int64(validLen)
						return written + validLen, nil
					}
					if written > 0 {
						return written, nil
					}
					return 0, fmt.Errorf("%w: invalid UTF-8", ErrInvalid)
				}
				if c == 0xfffe || c == 0xffff {
					if validLen > 0 {
						copy(output[written:], peeked[:validLen])
						_, _ = s.reader.Discard(validLen)
						s.consumed += int64(validLen)
						return written + validLen, nil
					}
					if written > 0 {
						return written, nil
					}
					return 0, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, c)
				}
				validLen += size
			}
			for validLen < len(peeked) {
				b := peeked[validLen]
				if b < utf8.RuneSelf {
					if b < 0x20 && b != '\t' && b != '\r' && b != '\n' {
						if validLen > 0 {
							copy(output[written:], peeked[:validLen])
							_, _ = s.reader.Discard(validLen)
							s.consumed += int64(validLen)
							return written + validLen, nil
						}
						if written > 0 {
							return written, nil
						}
						return 0, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, b)
					}
					validLen++
					continue
				}
				if !utf8.FullRune(peeked[validLen:]) {
					break
				}
				c, size := utf8.DecodeRune(peeked[validLen:])
				if c == utf8.RuneError && size == 1 {
					if validLen > 0 {
						copy(output[written:], peeked[:validLen])
						_, _ = s.reader.Discard(validLen)
						s.consumed += int64(validLen)
						return written + validLen, nil
					}
					if written > 0 {
						return written, nil
					}
					return 0, fmt.Errorf("%w: invalid UTF-8", ErrInvalid)
				}
				if c == 0xfffe || c == 0xffff {
					if validLen > 0 {
						copy(output[written:], peeked[:validLen])
						_, _ = s.reader.Discard(validLen)
						s.consumed += int64(validLen)
						return written + validLen, nil
					}
					if written > 0 {
						return written, nil
					}
					return 0, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, c)
				}
				validLen += size
			}
			if validLen > 0 {
				copy(output[written:], peeked[:validLen])
				_, _ = s.reader.Discard(validLen)
				s.consumed += int64(validLen)
				return written + validLen, nil
			}
		}
	}
	for written < len(output) {
		if written&4095 == 0 {
			if err := checkContext(s.context); err != nil {
				return written, err
			}
		}
		if s.position == s.count {
			character, err := s.readRune()
			if err != nil {
				if written > 0 && err == io.EOF {
					return written, nil
				}
				return written, err
			}
			if character < 0x20 && character != '\t' && character != '\r' && character != '\n' || character == 0xfffe || character == 0xffff {
				return written, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, character)
			}
			s.position, s.count = 0, utf8.EncodeRune(s.pending[:], character)
		}
		for s.position < s.count && written < len(output) {
			output[written] = s.pending[s.position]
			s.position++
			written++
		}
	}
	return written, nil
}

// ReadByte 转换一个完整Unicode字符后逐字节输出UTF-8，拒绝非法编码和XML禁止字符
// 返回: byte 已校验UTF-8字节, error 输入、编码、预算、取消或结束信息
func (s *xmlUTF8Stream) ReadByte() (byte, error) {
	if s.consumed&4095 == 0 {
		if err := checkContext(s.context); err != nil {
			return 0, err
		}
	}
	if s.position == s.count {
		if s.encoding == "utf-8" {
			value, err := s.reader.ReadByte()
			if err != nil {
				return 0, err
			}
			s.consumed++
			if s.consumed > s.limit {
				return 0, fmt.Errorf("%w: forward XML byte budget", ErrLimit)
			}
			if value < utf8.RuneSelf {
				if value < 0x20 && value != '\t' && value != '\r' && value != '\n' {
					return 0, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, value)
				}
				return value, nil
			}
			if err := s.reader.UnreadByte(); err != nil {
				return 0, err
			}
			s.consumed--
		}
		character, err := s.readRune()
		if err != nil {
			return 0, err
		}
		if character < 0x20 && character != '\t' && character != '\r' && character != '\n' || character == 0xfffe || character == 0xffff {
			return 0, fmt.Errorf("%w: forbidden XML character U+%04X", ErrInvalid, character)
		}
		s.position, s.count = 0, utf8.EncodeRune(s.pending[:], character)
	}
	value := s.pending[s.position]
	s.position++
	return value, nil
}

// attribute 查找未限定命名空间的属性
// 入参: name 属性名称
// 返回: string 属性值, bool 是否存在
func (e *xmlElement) attribute(name string) (string, bool) {
	return e.attributeNS("", name)
}

// attributeNS 按展开名称查找属性
// 入参: namespace 命名空间, name 属性名称
// 返回: string 属性值, bool 是否存在
func (e *xmlElement) attributeNS(namespace, name string) (string, bool) {
	for _, attr := range e.Attr {
		if attr.Name.Space == namespace && attr.Name.Local == name {
			return attr.Value, true
		}
	}
	return "", false
}

// visit 记录子元素与文本、注释、处理指令的原始顺序，不保存XML声明或输入缓冲的共享视图
// 入参: token 已校验词元, node 当前词元所属元素
// 返回: error 复杂度或取消错误
func (r *xmlContentReader) visit(token xml.Token, node *xmlElement) error {
	if err := checkContext(r.context); err != nil {
		return err
	}
	if _, end := token.(xml.EndElement); !end {
		r.count++
		if r.count > r.limit {
			return fmt.Errorf("%w: ordered XML token count", ErrLimit)
		}
	}
	switch token := token.(type) {
	case xml.StartElement:
		if len(r.stack) != 0 {
			parent := r.stack[len(r.stack)-1]
			r.nodes[parent] = append(r.nodes[parent], xmlContent{element: node})
		}
		r.nodes[node] = nil
		r.stack = append(r.stack, node)
	case xml.EndElement:
		r.stack = r.stack[:len(r.stack)-1]
	case xml.ProcInst:
		if token.Target == "xml" {
			return nil
		}
		r.append(node, xml.CopyToken(token))
	case xml.CharData, xml.Comment:
		r.append(node, xml.CopyToken(token))
	}
	return nil
}

// append 将非元素词元加入所属元素的内容列表，忽略根外词元并保持相对位置
// 入参: node 所属元素，根外词元为nil, token 独立词元
func (r *xmlContentReader) append(node *xmlElement, token xml.Token) {
	if node != nil {
		r.nodes[node] = append(r.nodes[node], xmlContent{token: token})
	}
}

// span 返回当前词元已经确认的UTF-8原文，仅供同步校验使用
// 入参: start, end 解码器确认的字节范围
// 返回: []byte 原始词元
func (s *xmlTokenInput) span(start, end int64) []byte {
	if s.data != nil {
		return s.data[start:end]
	}
	return s.buffer[start-s.base : end-s.base]
}

// discard 丢弃已经提交的词元原文，保留解码器预读并待下次使用的字节
// 入参: end 已经提交的UTF-8范围末尾
func (s *xmlTokenInput) discard(end int64) {
	if s.data != nil {
		return
	}
	offset := int(end - s.base)
	if offset >= len(s.buffer) {
		s.buffer = s.buffer[:0]
		s.base = end
		return
	}
	remaining := copy(s.buffer, s.buffer[offset:])
	s.buffer = s.buffer[:remaining]
	s.base = end
}

// readRune 读取原编码中的完整字符，不把分片结束处的半个字符当作替代字符
// 返回: rune Unicode字符, error 输入、代理对、编码、预算或结束信息
func (s *xmlUTF8Stream) readRune() (rune, error) {
	if s.encoding == "utf-8" {
		character, count, err := s.reader.ReadRune()
		s.consumed += int64(count)
		if s.consumed > s.limit {
			return 0, fmt.Errorf("%w: forward XML byte budget", ErrLimit)
		}
		if err != nil {
			return 0, err
		}
		if character == utf8.RuneError && count == 1 {
			return 0, fmt.Errorf("%w: invalid UTF-8", ErrInvalid)
		}
		return character, nil
	}
	first, err := s.readUnit()
	if err != nil {
		return 0, err
	}
	if first >= 0xdc00 && first <= 0xdfff {
		return 0, fmt.Errorf("%w: unmatched UTF-16 low surrogate", ErrInvalid)
	}
	if first < 0xd800 || first > 0xdbff {
		return rune(first), nil
	}
	second, err := s.readUnit()
	if err != nil {
		if errors.Is(err, ErrLimit) || errors.Is(err, ErrClosed) || errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
			return 0, err
		}
		return 0, fmt.Errorf("%w: UTF-16 surrogate pair: %w", ErrInvalid, err)
	}
	if second < 0xdc00 || second > 0xdfff {
		return 0, fmt.Errorf("%w: invalid UTF-16 surrogate pair", ErrInvalid)
	}
	return utf16.DecodeRune(rune(first), rune(second)), nil
}

// readUnit 读取一个原始UTF-16编码单元并检查实际输入预算
// 返回: uint16 编码单元, error 输入、截断、预算或结束信息
func (s *xmlUTF8Stream) readUnit() (uint16, error) {
	b0, err := s.reader.ReadByte()
	if err != nil {
		return 0, err
	}
	s.consumed++
	if s.consumed > s.limit {
		return 0, fmt.Errorf("%w: forward XML byte budget", ErrLimit)
	}
	b1, err := s.reader.ReadByte()
	if err != nil {
		if err == io.EOF {
			return 0, io.ErrUnexpectedEOF
		}
		return 0, err
	}
	s.consumed++
	if s.consumed > s.limit {
		return 0, fmt.Errorf("%w: forward XML byte budget", ErrLimit)
	}
	if s.encoding == "utf-16le" {
		return uint16(b0) | uint16(b1)<<8, nil
	}
	return uint16(b0)<<8 | uint16(b1), nil
}

// element 处理单个元素并移除不参与消费的包装
// 入参: node 当前元素, inherited 祖先兼容性作用域
// 返回: compatibilityFragment 过滤后的片段, error 错误信息
func (p *compatibilityProcessor) element(node *xmlElement, inherited compatibilityScope) (compatibilityFragment, error) {
	if err := checkContext(p.context); err != nil {
		return compatibilityFragment{}, err
	}
	if node == nil {
		return compatibilityFragment{}, fmt.Errorf("%w: nil XML element", ErrInvalid)
	}
	scope, err := p.rulesChecked(node, inherited, !p.ignorePreservation)
	if err != nil {
		return compatibilityFragment{}, err
	}
	if !p.understood[node.Name.Space] {
		if !scope.ignorable[node.Name.Space] {
			return compatibilityFragment{}, fmt.Errorf("%w: element namespace %q", ErrUnsupported, node.Name.Space)
		}
		if scope.processes(node.Name) {
			if p.ignorePreservation {
				if value, ok := node.attributeNS(mcNamespace, "MustUnderstand"); ok {
					if err := p.checkMustUnderstand(node, value); err != nil {
						return compatibilityFragment{}, err
					}
				}
			}
			if err := compatibilityNoXMLContext(node); err != nil {
				return compatibilityFragment{}, err
			}
			if err := p.validateAttributes(node, scope, false); err != nil {
				return compatibilityFragment{}, err
			}
			return p.contents(node, scope)
		}
		if !p.ignorePreservation && scope.preservesElement(node.Name) {
			preserved, err := p.preserveElement(node, scope)
			if err != nil {
				return compatibilityFragment{}, err
			}
			result := compatibilityFragment{preserved: []*xmlElement{preserved}}
			if p.content != nil && p.includePreserved {
				result.ordered = []xmlContent{{element: preserved}}
			}
			return result, nil
		}
		return compatibilityFragment{}, nil
	}
	if p.ignorePreservation {
		if value, ok := node.attributeNS(mcNamespace, "MustUnderstand"); ok {
			if err := p.checkMustUnderstand(node, value); err != nil {
				return compatibilityFragment{}, err
			}
		}
	}
	if node.Name.Space == mcNamespace {
		if node.Name.Local != "AlternateContent" {
			return compatibilityFragment{}, fmt.Errorf("%w: unexpected MCE element %s", ErrInvalid, node.Name.Local)
		}
		return p.alternate(node, scope)
	}
	attrs, preservedAttrs, err := p.attributesWithPreserved(node, scope)
	if err != nil {
		return compatibilityFragment{}, err
	}
	if len(node.PreservedAttributes) != 0 {
		mergedAttrs := make([]xml.Attr, 0, len(node.PreservedAttributes)+len(preservedAttrs))
		mergedAttrs = append(mergedAttrs, node.PreservedAttributes...)
		mergedAttrs = append(mergedAttrs, preservedAttrs...)
		preservedAttrs = mergedAttrs
	}
	content, err := p.contents(node, scope)
	if err != nil {
		return compatibilityFragment{}, err
	}
	var preservedElements []*xmlElement
	if len(node.PreservedElements) != 0 || len(content.preserved) != 0 {
		preservedElements = make([]*xmlElement, 0, len(node.PreservedElements)+len(content.preserved))
		for _, item := range node.PreservedElements {
			clonedItem, err := cloneXMLElement(item, p.context)
			if err != nil {
				return compatibilityFragment{}, err
			}
			preservedElements = append(preservedElements, clonedItem)
		}
		preservedElements = append(preservedElements, content.preserved...)
	}
	cloned := &xmlElement{
		Name:                node.Name,
		Attr:                attrs,
		Children:            content.elements,
		Text:                content.text,
		Namespaces:          p.namespaceScope(node),
		PreservedElements:   preservedElements,
		PreservedAttributes: preservedAttrs,
	}
	result := compatibilityFragment{elements: []*xmlElement{cloned}}
	if p.content != nil {
		p.content[cloned] = content.ordered
		result.ordered = []xmlContent{{element: cloned}}
	}
	return result, nil
}

// preserveElement 校验命中PreserveElements的元素属性及内部后代MustUnderstand与属性规则，返回独立深拷贝
// 入参: node 命中的保留元素, scope 已解析的当前兼容性作用域
// 返回: *xmlElement 校验并深拷贝后的保留元素, error 兼容性或取消错误
func (p *compatibilityProcessor) preserveElement(node *xmlElement, scope compatibilityScope) (*xmlElement, error) {
	if err := checkContext(p.context); err != nil {
		return nil, err
	}
	if err := p.validateAttributes(node, scope, false); err != nil {
		return nil, err
	}
	return p.clonePreservedSubtree(node, scope)
}

// clonePreservedSubtree 递归校验保留子树内部的MustUnderstand与属性规则并构造独立副本，同步映射有序内容索引
// 入参: node 当前保留子树节点, scope 当前作用域
// 返回: *xmlElement 独立副本, error 兼容性或取消错误
func (p *compatibilityProcessor) clonePreservedSubtree(node *xmlElement, scope compatibilityScope) (*xmlElement, error) {
	return p.clonePreservedChildren(node, func(child *xmlElement) (*xmlElement, error) {
		return p.preserveDescendant(child, scope)
	})
}

// clonePreservedRaw 深拷贝保留子树内无需评估后代规则的节点，并在启用有序内容索引时同步映射
// 入参: node 原始节点
// 返回: *xmlElement 独立副本, error 取消错误
func (p *compatibilityProcessor) clonePreservedRaw(node *xmlElement) (*xmlElement, error) {
	return p.clonePreservedChildren(node, p.clonePreservedRaw)
}

// clonePreservedChildren 按指定子节点克隆函数构造保留节点副本，并在启用有序内容索引时同步映射
// 入参: node 原始节点, cloneChild 子节点克隆函数
// 返回: *xmlElement 独立副本, error 兼容性或取消错误
func (p *compatibilityProcessor) clonePreservedChildren(node *xmlElement, cloneChild func(*xmlElement) (*xmlElement, error)) (*xmlElement, error) {
	if err := checkContext(p.context); err != nil {
		return nil, err
	}
	if node == nil {
		return nil, nil
	}
	cloned := &xmlElement{
		Name:                node.Name,
		Attr:                slices.Clone(node.Attr),
		Text:                node.Text,
		Namespaces:          maps.Clone(node.Namespaces),
		PreservedAttributes: slices.Clone(node.PreservedAttributes),
	}
	childMap := make(map[*xmlElement]*xmlElement, len(node.Children)+len(node.PreservedElements))
	if len(node.Children) != 0 {
		cloned.Children = make([]*xmlElement, len(node.Children))
		for i, child := range node.Children {
			copyChild, err := cloneChild(child)
			if err != nil {
				return nil, err
			}
			cloned.Children[i] = copyChild
			childMap[child] = copyChild
		}
	}
	if len(node.PreservedElements) != 0 {
		cloned.PreservedElements = make([]*xmlElement, len(node.PreservedElements))
		for i, item := range node.PreservedElements {
			copyItem, err := cloneChild(item)
			if err != nil {
				return nil, err
			}
			cloned.PreservedElements[i] = copyItem
			childMap[item] = copyItem
		}
	}
	if p.content != nil && p.includePreserved {
		if items, ok := p.content[node]; ok {
			mapped := make([]xmlContent, 0, len(items))
			for _, item := range items {
				if item.element != nil {
					if copyChild, exists := childMap[item.element]; exists {
						mapped = append(mapped, xmlContent{element: copyChild})
					}
					continue
				}
				mapped = append(mapped, item)
			}
			p.content[cloned] = mapped
		}
	}
	return cloned, nil
}

// preserveDescendant 校验保留元素内部单个后代节点的MCE规则、控制属性及属性命名空间，返回深拷贝
// 入参: node 后代元素, inherited 祖先兼容性作用域
// 返回: *xmlElement 独立后代副本, error 兼容性或取消错误
func (p *compatibilityProcessor) preserveDescendant(node *xmlElement, inherited compatibilityScope) (*xmlElement, error) {
	if err := checkContext(p.context); err != nil {
		return nil, err
	}
	if node == nil {
		return nil, fmt.Errorf("%w: nil XML element", ErrInvalid)
	}
	isControl := node.Name.Space == mcNamespace
	isBranch := isControl && (node.Name.Local == "Choice" || node.Name.Local == "Fallback")
	scope, err := p.rulesChecked(node, inherited, !isBranch)
	if err != nil {
		return nil, err
	}
	if isControl && node.Name.Local != "AlternateContent" && !isBranch {
		return nil, fmt.Errorf("%w: unexpected MCE element %s", ErrInvalid, node.Name.Local)
	}
	allowSelfSpace := !isControl && !p.understood[node.Name.Space] && node.Name.Space != ""
	if err := p.validateAttributesMode(node, scope, isControl, allowSelfSpace); err != nil {
		return nil, err
	}
	if isControl && node.Name.Local == "AlternateContent" {
		if len(compatibilityWords(node.Text)) != 0 {
			return nil, fmt.Errorf("%w: text directly inside AlternateContent", ErrInvalid)
		}
		var selection compatibilitySelection
		for _, child := range node.Children {
			if err := p.alternative(child, scope, &selection); err != nil {
				return nil, err
			}
		}
		if selection.choices == 0 {
			return nil, fmt.Errorf("%w: AlternateContent requires a Choice", ErrInvalid)
		}
		return p.clonePreservedAlternate(node, scope, selection.selected, selection.scope)
	}
	return p.clonePreservedSubtree(node, scope)
}

// clonePreservedAlternate 克隆保留子树中的AlternateContent结构，仅对选中分支评估后代规则并对未选分支纯深拷贝
// 入参: node AlternateContent或其ProcessContent包装元素, scope 当前作用域, selected 选中分支元素, selectedScope 选中分支作用域
// 返回: *xmlElement 独立副本, error 兼容性或取消错误
func (p *compatibilityProcessor) clonePreservedAlternate(node *xmlElement, scope compatibilityScope, selected *xmlElement, selectedScope compatibilityScope) (*xmlElement, error) {
	return p.clonePreservedChildren(node, func(child *xmlElement) (*xmlElement, error) {
		if child == selected {
			return p.clonePreservedSubtree(child, selectedScope)
		}
		if child != nil && !p.understood[child.Name.Space] {
			childScope, err := p.rulesChecked(child, scope, false)
			if err != nil {
				return nil, err
			}
			if childScope.ignorable[child.Name.Space] && childScope.processes(child.Name) {
				return p.clonePreservedAlternate(child, childScope, selected, selectedScope)
			}
		}
		return p.clonePreservedRaw(child)
	})
}

// namespaceScope 为解析器标识的只读作用域创建独立副本，避免每个节点重复复制全部绑定
// 入参: node 原始节点，解析完成后不得修改其命名空间作用域
// 返回: map[string]string 本次处理的只读作用域，手工构造节点仍逐节点复制
func (p *compatibilityProcessor) namespaceScope(node *xmlElement) map[string]string {
	if node.namespaceOwner == nil {
		return maps.Clone(node.Namespaces)
	}
	if p.namespaceCopies == nil {
		p.namespaceCopies = make(map[*xmlElement]map[string]string)
	}
	if scope, present := p.namespaceCopies[node.namespaceOwner]; present {
		return scope
	}
	scope := maps.Clone(node.Namespaces)
	p.namespaceCopies[node.namespaceOwner] = scope
	return scope
}

// contents 处理子元素并保留当前数据模型中的聚合文本
// 入参: node 内容所属元素, scope 当前兼容性作用域
// 返回: compatibilityFragment 已处理内容, error 错误信息
func (p *compatibilityProcessor) contents(node *xmlElement, scope compatibilityScope) (compatibilityFragment, error) {
	if p.content != nil {
		return p.orderedContents(node, scope)
	}
	var result compatibilityFragment
	var text strings.Builder
	text.WriteString(node.Text)
	for _, child := range node.Children {
		fragment, err := p.element(child, scope)
		if err != nil {
			return compatibilityFragment{}, err
		}
		result.elements = append(result.elements, fragment.elements...)
		result.preserved = append(result.preserved, fragment.preserved...)
		text.WriteString(fragment.text)
	}
	result.text = text.String()
	return result, nil
}

// rules 校验当前元素的兼容性属性并构造不会修改祖先的作用域
// 入参: node 当前元素, inherited 祖先兼容性作用域
// 返回: compatibilityScope 当前作用域, error 错误信息
func (p *compatibilityProcessor) rules(node *xmlElement, inherited compatibilityScope) (compatibilityScope, error) {
	return p.rulesChecked(node, inherited, true)
}

// rulesChecked 按需校验MustUnderstand并按写时复制构造不修改祖先的作用域，消除无用克隆分配
// 入参: node 当前元素, inherited 祖先兼容性作用域, checkMustUnderstand 是否立即校验MustUnderstand
// 返回: compatibilityScope 当前作用域, error 错误信息
func (p *compatibilityProcessor) rulesChecked(node *xmlElement, inherited compatibilityScope, checkMustUnderstand bool) (compatibilityScope, error) {
	scope := inherited
	var local map[string]bool
	processCloned, preserveElemCloned, preserveAttrCloned := false, false, false
	resetRule := func(rules map[xml.Name]bool, cloned *bool) map[xml.Name]bool {
		for name := range rules {
			if local[name.Space] {
				if !*cloned {
					rules = maps.Clone(rules)
					*cloned = true
				}
				delete(rules, name)
			}
		}
		return rules
	}
	if value, ok := node.attributeNS(mcNamespace, "Ignorable"); ok {
		uris, err := compatibilityPrefixes(node, value)
		if err != nil {
			return scope, err
		}
		if len(uris) > 0 {
			local = make(map[string]bool, len(uris))
			scope.ignorable = maps.Clone(inherited.ignorable)
			if scope.ignorable == nil {
				scope.ignorable = make(map[string]bool, len(uris))
			}
			for _, uri := range uris {
				local[uri] = true
				scope.ignorable[uri] = true
			}
			scope.process = resetRule(scope.process, &processCloned)
			scope.preserveElements = resetRule(scope.preserveElements, &preserveElemCloned)
			scope.preserveAttributes = resetRule(scope.preserveAttributes, &preserveAttrCloned)
		}
	}
	for _, attr := range node.Attr {
		if attr.Name.Space != mcNamespace {
			continue
		}
		switch attr.Name.Local {
		case "Ignorable":
		case "MustUnderstand":
			if checkMustUnderstand {
				if err := p.checkMustUnderstand(node, attr.Value); err != nil {
					return scope, err
				}
			}
		case "ProcessContent", "PreserveElements", "PreserveAttributes":
			for _, word := range compatibilityWords(attr.Value) {
				name, err := compatibilityQName(node, word)
				if err != nil {
					return scope, err
				}
				if !local[name.Space] {
					return scope, fmt.Errorf("%w: %s name %q requires Ignorable on the same element", ErrInvalid, attr.Name.Local, word)
				}
				switch attr.Name.Local {
				case "ProcessContent":
					if !processCloned {
						scope.process = maps.Clone(scope.process)
						if scope.process == nil {
							scope.process = make(map[xml.Name]bool)
						}
						processCloned = true
					}
					scope.process[name] = true
				case "PreserveElements":
					if p.ignorePreservation {
						continue
					}
					if !preserveElemCloned {
						scope.preserveElements = maps.Clone(scope.preserveElements)
						if scope.preserveElements == nil {
							scope.preserveElements = make(map[xml.Name]bool)
						}
						preserveElemCloned = true
					}
					scope.preserveElements[name] = true
				case "PreserveAttributes":
					if p.ignorePreservation {
						continue
					}
					if !preserveAttrCloned {
						scope.preserveAttributes = maps.Clone(scope.preserveAttributes)
						if scope.preserveAttributes == nil {
							scope.preserveAttributes = make(map[xml.Name]bool)
						}
						preserveAttrCloned = true
					}
					scope.preserveAttributes[name] = true
				}
			}
		default:
			return scope, fmt.Errorf("%w: unknown MCE attribute %s", ErrInvalid, attr.Name.Local)
		}
	}
	return scope, nil
}

// checkMustUnderstand 校验MustUnderstand属性中的前缀列表是否全部属于已理解命名空间
// 入参: node 当前元素, value 前缀列表文本
// 返回: error 未声明前缀或未理解命名空间错误
func (p *compatibilityProcessor) checkMustUnderstand(node *xmlElement, value string) error {
	uris, err := compatibilityPrefixes(node, value)
	if err != nil {
		return err
	}
	for _, uri := range uris {
		if !p.understood[uri] {
			return fmt.Errorf("%w: MustUnderstand namespace %q", ErrUnsupported, uri)
		}
	}
	return nil
}

// processes 判断展开名称是否命中内容处理规则
// 入参: name 元素展开名称
// 返回: bool 是否处理被忽略元素的内容
func (s compatibilityScope) processes(name xml.Name) bool {
	return s.process[name] || s.process[xml.Name{Space: name.Space, Local: "*"}]
}

// preservesElement 判断被忽略元素是否命中保留规则
// 入参: name 元素展开名称
// 返回: bool 是否保留该扩展元素
func (s compatibilityScope) preservesElement(name xml.Name) bool {
	return s.preserveElements[name] || s.preserveElements[xml.Name{Space: name.Space, Local: "*"}]
}

// preservesAttribute 判断被忽略属性是否命中保留规则
// 入参: name 属性展开名称
// 返回: bool 是否保留该扩展属性
func (s compatibilityScope) preservesAttribute(name xml.Name) bool {
	return s.preserveAttributes[name] || s.preserveAttributes[xml.Name{Space: name.Space, Local: "*"}]
}

// validateAttributes 零分配校验属性命名空间与MCE控制元素属性规则
// 入参: node 当前元素, scope 当前兼容性作用域, control 是否为MCE控制元素
// 返回: error 错误信息
func (p *compatibilityProcessor) validateAttributes(node *xmlElement, scope compatibilityScope, control bool) error {
	return p.validateAttributesMode(node, scope, control, false)
}

// validateAttributesMode 按可选扩展自身命名空间放行模式校验元素属性规则
// 入参: node 当前元素, scope 当前兼容性作用域, control 是否为MCE控制元素, allowSelfSpace 是否放行元素自身命名空间属性
// 返回: error 错误信息
func (p *compatibilityProcessor) validateAttributesMode(node *xmlElement, scope compatibilityScope, control, allowSelfSpace bool) error {
	if control {
		if err := compatibilityNoXMLContext(node); err != nil {
			return err
		}
	}
	for _, attr := range node.Attr {
		if attr.Name.Space == xmlnsNamespace || attr.Name.Space == "" && attr.Name.Local == "xmlns" || attr.Name.Space == mcNamespace {
			continue
		}
		if attr.Name.Space == "" {
			if control && (node.Name.Local != "Choice" || attr.Name.Local != "Requires") {
				return fmt.Errorf("%w: unqualified attribute %s on MCE %s", ErrInvalid, attr.Name.Local, node.Name.Local)
			}
		} else if control {
			if !scope.ignorable[attr.Name.Space] {
				if attr.Name.Space == xmlNamespace || p.understood[attr.Name.Space] {
					return fmt.Errorf("%w: attribute {%s}%s on MCE %s", ErrInvalid, attr.Name.Space, attr.Name.Local, node.Name.Local)
				}
				return fmt.Errorf("%w: attribute namespace %q", ErrUnsupported, attr.Name.Space)
			}
		} else if !p.understood[attr.Name.Space] && !scope.ignorable[attr.Name.Space] && (!allowSelfSpace || attr.Name.Space != node.Name.Space) {
			return fmt.Errorf("%w: attribute namespace %q", ErrUnsupported, attr.Name.Space)
		}
	}
	return nil
}

// attributesWithPreserved 校验属性命名空间并分别返回消费属性副本与命中的保留扩展属性副本
// 入参: node 当前元素, scope 当前兼容性作用域
// 返回: []xml.Attr 消费属性副本, []xml.Attr 保留扩展属性副本, error 错误信息
func (p *compatibilityProcessor) attributesWithPreserved(node *xmlElement, scope compatibilityScope) ([]xml.Attr, []xml.Attr, error) {
	var result []xml.Attr
	var preserved []xml.Attr
	for _, attr := range node.Attr {
		if attr.Name.Space == xmlnsNamespace || attr.Name.Space == "" && attr.Name.Local == "xmlns" {
			result = append(result, attr)
			continue
		}
		if attr.Name.Space == mcNamespace {
			continue
		}
		if attr.Name.Space != "" && !p.understood[attr.Name.Space] {
			if scope.ignorable[attr.Name.Space] {
				if !p.ignorePreservation && scope.preservesAttribute(attr.Name) {
					preserved = append(preserved, attr)
				}
				continue
			}
			return nil, nil, fmt.Errorf("%w: attribute namespace %q", ErrUnsupported, attr.Name.Space)
		}
		result = append(result, attr)
	}
	return result, preserved, nil
}

// alternate 校验候选分支并处理首个可用选择或回退内容
// 入参: node AlternateContent元素, scope 当前兼容性作用域
// 返回: compatibilityFragment 被选择的内容，无可用分支时为空, error 错误信息
func (p *compatibilityProcessor) alternate(node *xmlElement, scope compatibilityScope) (compatibilityFragment, error) {
	if err := p.validateAttributes(node, scope, true); err != nil {
		return compatibilityFragment{}, err
	}
	if len(compatibilityWords(node.Text)) != 0 {
		return compatibilityFragment{}, fmt.Errorf("%w: text directly inside AlternateContent", ErrInvalid)
	}
	var selection compatibilitySelection
	for _, child := range node.Children {
		if err := p.alternative(child, scope, &selection); err != nil {
			return compatibilityFragment{}, err
		}
	}
	if selection.choices == 0 {
		return compatibilityFragment{}, fmt.Errorf("%w: AlternateContent requires a Choice", ErrInvalid)
	}
	var result compatibilityFragment
	if selection.selected != nil {
		var err error
		result, err = p.contents(selection.selected, selection.scope)
		if err != nil {
			return compatibilityFragment{}, err
		}
	}
	if len(selection.preserved) != 0 {
		preserved := make([]*xmlElement, 0, len(selection.preserved)+len(result.preserved))
		preserved = append(preserved, selection.preserved...)
		preserved = append(preserved, result.preserved...)
		result.preserved = preserved
		if p.content != nil && p.includePreserved {
			ordered := make([]xmlContent, 0, len(selection.preserved)+len(result.ordered))
			for _, item := range selection.preserved {
				ordered = append(ordered, xmlContent{element: item})
			}
			ordered = append(ordered, result.ordered...)
			result.ordered = ordered
		}
	}
	return result, nil
}

// alternative 校验候选分支的属性与顺序，仅对选中分支校验MustUnderstand且不解释未选分支内部内容
// 入参: node 当前候选或可忽略包装, inherited 祖先作用域, selection 选择状态
// 返回: error 错误信息
func (p *compatibilityProcessor) alternative(node *xmlElement, inherited compatibilityScope, selection *compatibilitySelection) error {
	if node == nil {
		return fmt.Errorf("%w: nil AlternateContent child", ErrInvalid)
	}
	branch := node.Name.Space == mcNamespace && (node.Name.Local == "Choice" || node.Name.Local == "Fallback")
	scope, err := p.rulesChecked(node, inherited, !branch)
	if err != nil {
		return err
	}
	if !p.understood[node.Name.Space] {
		if !scope.ignorable[node.Name.Space] {
			return fmt.Errorf("%w: AlternateContent child namespace %q", ErrUnsupported, node.Name.Space)
		}
		if !scope.processes(node.Name) {
			if !p.ignorePreservation && scope.preservesElement(node.Name) {
				preserved, err := p.preserveElement(node, scope)
				if err != nil {
					return err
				}
				selection.preserved = append(selection.preserved, preserved)
			}
			return nil
		}
		if err := compatibilityNoXMLContext(node); err != nil {
			return err
		}
		if err := p.validateAttributes(node, scope, false); err != nil {
			return err
		}
		if len(compatibilityWords(node.Text)) != 0 {
			return fmt.Errorf("%w: processed text directly inside AlternateContent", ErrInvalid)
		}
		for _, child := range node.Children {
			if err := p.alternative(child, scope, selection); err != nil {
				return err
			}
		}
		return nil
	}
	if !branch {
		return fmt.Errorf("%w: unexpected AlternateContent child %s", ErrInvalid, node.Name.Local)
	}
	selectable, err := p.checkAlternateBranch(node, scope, &selection.choices, &selection.fallback)
	if err != nil {
		return err
	}
	if selection.selected == nil && selectable {
		if value, ok := node.attributeNS(mcNamespace, "MustUnderstand"); ok {
			if err := p.checkMustUnderstand(node, value); err != nil {
				return err
			}
		}
		selection.selected = node
		selection.scope = scope
	}
	return nil
}

// checkAlternateBranch 校验AlternateContent的Choice或Fallback分支属性顺序及Requires命名空间集合
// 入参: node Choice或Fallback元素, scope 当前作用域, choices Choice计数指针, sawFallback Fallback状态指针
// 返回: bool 当前分支是否可选, error 分支顺序、属性或前缀错误
func (p *compatibilityProcessor) checkAlternateBranch(node *xmlElement, scope compatibilityScope, choices *int, sawFallback *bool) (bool, error) {
	if err := p.validateAttributes(node, scope, true); err != nil {
		return false, err
	}
	selectable := true
	if node.Name.Local == "Choice" {
		if *sawFallback {
			return false, fmt.Errorf("%w: Choice follows Fallback", ErrInvalid)
		}
		*choices++
		requires, ok := node.attributeNS("", "Requires")
		if !ok {
			return false, fmt.Errorf("%w: Choice requires an unqualified Requires attribute", ErrInvalid)
		}
		uris, err := compatibilityPrefixes(node, requires)
		if err != nil {
			return false, err
		}
		if len(uris) == 0 {
			return false, fmt.Errorf("%w: empty Choice Requires", ErrInvalid)
		}
		for _, uri := range uris {
			if !p.understood[uri] {
				selectable = false
			}
		}
	} else {
		if *sawFallback || *choices == 0 {
			return false, fmt.Errorf("%w: Fallback must occur once after all Choices", ErrInvalid)
		}
		*sawFallback = true
	}
	return selectable, nil
}

// orderedContents 在内容索引启用时保留MCE过滤后的词元顺序，不把包装中的文本移到其他元素前后
// 入参: node 当前元素, scope 当前兼容性作用域
// 返回: compatibilityFragment 过滤后的有序内容, error 索引或兼容性错误
func (p *compatibilityProcessor) orderedContents(node *xmlElement, scope compatibilityScope) (compatibilityFragment, error) {
	items, present := p.content[node]
	if !present {
		return compatibilityFragment{}, fmt.Errorf("%w: missing ordered XML content", ErrInvalid)
	}
	var result compatibilityFragment
	var text strings.Builder
	for _, item := range items {
		if err := checkContext(p.context); err != nil {
			return compatibilityFragment{}, err
		}
		if item.element == nil {
			result.ordered = append(result.ordered, item)
			if data, ok := item.token.(xml.CharData); ok {
				text.Write(data)
			}
			continue
		}
		fragment, err := p.element(item.element, scope)
		if err != nil {
			return compatibilityFragment{}, err
		}
		result.elements = append(result.elements, fragment.elements...)
		result.preserved = append(result.preserved, fragment.preserved...)
		result.ordered = append(result.ordered, fragment.ordered...)
		text.WriteString(fragment.text)
	}
	result.text = text.String()
	return result, nil
}

// token 按已校验词元输出C14N1.0、Exclusive C14N1.0或C14N1.1，不将显示层的属性默认值或MCE改写用于摘要
// 入参: token 保留原始前缀的词元, node 当前元素或词元所属元素
// 返回: error 选择、命名空间、取消或输出错误
func (w *canonicalWriter) token(token xml.Token, node *xmlElement) error {
	if err := checkContext(w.options.context); err != nil {
		return err
	}
	if _, end := token.(xml.EndElement); !end {
		w.nodes++
		if w.nodes > w.options.limits.MaxXMLNodes {
			return fmt.Errorf("%w: canonical XML token count", ErrLimit)
		}
	}
	switch token := token.(type) {
	case xml.StartElement:
		for _, attr := range token.Attr {
			if attr.Name.Space != "xmlns" && attr.Name != (xml.Name{Local: "xmlns"}) {
				continue
			}
			namespace := attr.Value
			if namespace != "" {
				uri, err := opcURI(namespace)
				if err != nil || uri.Scheme == "" {
					return fmt.Errorf("%w: relative or invalid canonical namespace", ErrInvalid)
				}
			}
		}
		w.path = append(w.path, node.Name)
		selected := w.options.selectElement != nil && w.options.selectElement(node, w.path)
		if selected {
			if w.selected {
				return fmt.Errorf("%w: multiple canonical elements", ErrInvalid)
			}
			w.selected, w.selectedDepth = true, len(w.path)
		}
		if w.options.selectElement == nil || w.selectedDepth != 0 {
			if err := w.start(token, node, selected); err != nil {
				return err
			}
		}
		w.ancestors = append(w.ancestors, node)
	case xml.EndElement:
		if w.options.selectElement == nil || w.selectedDepth != 0 {
			if err := w.write("</" + canonicalQName(token.Name) + ">"); err != nil {
				return err
			}
			w.rendered = w.rendered[:len(w.rendered)-1]
		}
		if len(w.path) == w.selectedDepth {
			w.selectedDepth = 0
		}
		if len(w.path) == 1 {
			w.rootPassed = true
		}
		w.path = w.path[:len(w.path)-1]
		w.ancestors = w.ancestors[:len(w.ancestors)-1]
	case xml.CharData:
		if len(w.path) != 0 && (w.options.selectElement == nil || w.selectedDepth != 0) {
			return w.escaped(string(token), false)
		}
	case xml.Comment:
		if w.options.comments && (w.options.selectElement == nil || w.selectedDepth != 0) {
			return w.misc("<!--" + canonicalLineFeeds.Replace(string(token)) + "-->")
		}
	case xml.ProcInst:
		if token.Target != "xml" && (w.options.selectElement == nil || w.selectedDepth != 0) {
			value := "<?" + token.Target
			if len(token.Inst) != 0 {
				value += " " + canonicalLineFeeds.Replace(string(token.Inst))
			}
			return w.misc(value + "?>")
		}
	}
	return nil
}

// start 按C14N1.0、Exclusive C14N1.0或C14N1.1规则输出起始标签、命名空间声明及排序属性
// 入参: token 起始词元, node 当前元素, selected 是否为选定子树根
// 返回: error 名称、URI合并或输出错误
func (w *canonicalWriter) start(token xml.StartElement, node *xmlElement, selected bool) error {
	if err := w.write("<" + canonicalQName(token.Name)); err != nil {
		return err
	}
	var parent map[string]string
	if len(w.rendered) != 0 {
		parent = w.rendered[len(w.rendered)-1]
	}
	var prefixes []string
	var nextRendered map[string]string
	if w.options.exclusive {
		visiblyUtilized := map[string]bool{token.Name.Space: true}
		for _, attr := range token.Attr {
			if attr.Name.Space != "" && attr.Name.Space != "xmlns" && attr.Name.Space != "xml" {
				visiblyUtilized[attr.Name.Space] = true
			}
		}
		nextRendered = make(map[string]string, len(parent)+len(node.Namespaces))
		maps.Copy(nextRendered, parent)
		if visiblyUtilized[""] || w.options.inclusive[""] {
			defaultNS := node.Namespaces[""]
			if defaultNS != parent[""] {
				prefixes = append(prefixes, "")
				nextRendered[""] = defaultNS
			}
		}
		for prefix, namespace := range node.Namespaces {
			if prefix == "" || prefix == "xml" {
				continue
			}
			if (visiblyUtilized[prefix] || w.options.inclusive[prefix]) && namespace != parent[prefix] {
				prefixes = append(prefixes, prefix)
				nextRendered[prefix] = namespace
			}
		}
	} else {
		nextRendered = node.Namespaces
		if parent[""] != "" && node.Namespaces[""] == "" {
			prefixes = append(prefixes, "")
		}
		for prefix, namespace := range node.Namespaces {
			if prefix == "" && namespace == "" {
				continue
			}
			if prefix != "xml" && namespace != parent[prefix] {
				prefixes = append(prefixes, prefix)
			}
		}
	}
	slices.Sort(prefixes)
	for _, prefix := range prefixes {
		name := xml.Name{Local: "xmlns"}
		if prefix != "" {
			name = xml.Name{Space: "xmlns", Local: prefix}
		}
		if err := w.attribute(name, nextRendered[prefix]); err != nil {
			return err
		}
	}
	var attributes []canonicalAttribute
	inherited := make(map[string]string)
	ancestorBase, hasBase := "", false
	if selected && !w.options.exclusive {
		for _, ancestor := range w.ancestors {
			for _, attr := range ancestor.Attr {
				if attr.Name.Space != xmlNamespace {
					continue
				}
				if !w.options.version11 {
					inherited[attr.Name.Local] = attr.Value
					continue
				}
				switch attr.Name.Local {
				case "lang", "space":
					inherited[attr.Name.Local] = attr.Value
				case "base":
					var err error
					ancestorBase, err = c14n11JoinURI(ancestorBase, attr.Value)
					if err != nil {
						return err
					}
					hasBase = true
				}
			}
		}
	}
	for _, attr := range token.Attr {
		if attr.Name.Space == "xmlns" || attr.Name == (xml.Name{Local: "xmlns"}) {
			continue
		}
		name, err := xmlExpandedName(node.Namespaces, attr.Name, false)
		if err != nil {
			return err
		}
		value := attr.Value
		if selected && !w.options.exclusive && w.options.version11 && name == (xml.Name{Space: xmlNamespace, Local: "base"}) && hasBase {
			value, err = c14n11JoinURI(ancestorBase, value)
			if err != nil {
				return err
			}
			hasBase = false
			if value == "" {
				continue
			}
		}
		attributes = append(attributes, canonicalAttribute{attr.Name, name, value})
		if name.Space == xmlNamespace {
			delete(inherited, name.Local)
		}
	}
	if selected && !w.options.exclusive && w.options.version11 && hasBase && ancestorBase != "" {
		attributes = append(attributes, canonicalAttribute{xml.Name{Space: "xml", Local: "base"}, xml.Name{Space: xmlNamespace, Local: "base"}, ancestorBase})
	}
	for local, value := range inherited {
		attributes = append(attributes, canonicalAttribute{xml.Name{Space: "xml", Local: local}, xml.Name{Space: xmlNamespace, Local: local}, value})
	}
	slices.SortFunc(attributes, func(a, b canonicalAttribute) int {
		if order := cmp.Compare(a.name.Space, b.name.Space); order != 0 {
			return order
		}
		return cmp.Compare(a.name.Local, b.name.Local)
	})
	for _, attr := range attributes {
		if err := w.attribute(attr.raw, attr.value); err != nil {
			return err
		}
	}
	w.rendered = append(w.rendered, nextRendered)
	return w.write(">")
}

// attribute 以双引号及C14N字符引用输出单个属性或命名空间声明
// 入参: name 原始QName, value 已完成XML输入规范化的值
// 返回: error 输出错误
func (w *canonicalWriter) attribute(name xml.Name, value string) error {
	if err := w.write(" " + canonicalQName(name) + "=\""); err != nil {
		return err
	}
	if err := w.escaped(value, true); err != nil {
		return err
	}
	return w.write("\"")
}

// escaped 按C14N规则逐段转义，输出超限前不分配完整扩张字符串
// 入参: value XML解析后的内容, attribute 是否为属性值
// 返回: error 输出或取消错误
func (w *canonicalWriter) escaped(value string, attribute bool) error {
	start := 0
	for i := range len(value) {
		escape := ""
		switch value[i] {
		case '&':
			escape = "&amp;"
		case '<':
			escape = "&lt;"
		case '>':
			if !attribute {
				escape = "&gt;"
			}
		case '"':
			if attribute {
				escape = "&quot;"
			}
		case '\t':
			if attribute {
				escape = "&#x9;"
			}
		case '\n':
			if attribute {
				escape = "&#xA;"
			}
		case '\r':
			escape = "&#xD;"
		}
		if escape != "" {
			if err := w.write(value[start:i]); err != nil {
				return err
			}
			if err := w.write(escape); err != nil {
				return err
			}
			start = i + 1
		}
	}
	return w.write(value[start:])
}

// misc 按处理指令或注释相对文档根的位置添加规范化换行
// 入参: value 完整标记
// 返回: error 输出错误
func (w *canonicalWriter) misc(value string) error {
	if len(w.path) == 0 && w.rootPassed {
		if err := w.write("\n"); err != nil {
			return err
		}
	}
	if err := w.write(value); err != nil {
		return err
	}
	if len(w.path) == 0 && !w.rootPassed {
		return w.write("\n")
	}
	return nil
}

// write 在统一输出预算及取消检查下写入规范化片段
// 入参: value 输出片段
// 返回: error 输出错误
func (w *canonicalWriter) write(value string) error {
	_, err := io.WriteString(&w.output, value)
	return err
}

// internName 将元素或属性名字节映射为静态或文档内动态编号，动态编号超16位上限时返回false触发回退
// 入参: b 名称字节切片
// 返回: uint16 名称编号, bool 是否在16位编号容量内
func (d *flatXMLDoc) internName(b []byte) (uint16, bool) {
	if len(b) == 0 {
		return flatNameEmpty, true
	}
	if id := flatStaticNameID(b); id != flatNameEmpty {
		return id, true
	}
	for i, sp := range d.dynNames {
		if int(sp.len) == len(b) && bytes.Equal(d.dynNameBuf[sp.off:sp.off+sp.len], b) {
			return flatNameDynamicBase + uint16(i), true
		}
	}
	idx := int(flatNameDynamicBase) + len(d.dynNames)
	if idx >= 0xffff || len(d.dynNameBuf)+len(b) > math.MaxInt32 {
		return 0, false
	}
	off := uint32(len(d.dynNameBuf))
	d.dynNameBuf = append(d.dynNameBuf, b...)
	d.dynNames = append(d.dynNames, flatXMLSpan{off: off, len: uint32(len(b))})
	return uint16(idx), true
}

// internNS 将命名空间URI字节映射为静态或文档内动态编号，动态编号超16位上限时返回false触发回退
// 入参: b 命名空间URI字节切片
// 返回: uint16 命名空间编号, bool 是否在16位编号容量内
func (d *flatXMLDoc) internNS(b []byte) (uint16, bool) {
	if len(b) == 0 {
		return flatNSEmpty, true
	}
	if id := flatStaticNSID(b); id != flatNSEmpty {
		return id, true
	}
	for i, sp := range d.dynNS {
		if int(sp.len) == len(b) && bytes.Equal(d.dynNSBuf[sp.off:sp.off+sp.len], b) {
			return flatNSDynamicBase + uint16(i), true
		}
	}
	idx := int(flatNSDynamicBase) + len(d.dynNS)
	if idx >= 0xffff || len(d.dynNSBuf)+len(b) > math.MaxInt32 {
		return 0, false
	}
	off := uint32(len(d.dynNSBuf))
	d.dynNSBuf = append(d.dynNSBuf, b...)
	d.dynNS = append(d.dynNS, flatXMLSpan{off: off, len: uint32(len(b))})
	return uint16(idx), true
}

// nameString 将名称编号还原为独立安全的字符串
// 入参: id 名称编号
// 返回: string 名称字符串
func (d *flatXMLDoc) nameString(id uint16) string {
	if id < flatNameDynamicBase {
		return flatStaticNameStrings[id]
	}
	sp := d.dynNames[id-flatNameDynamicBase]
	return string(d.dynNameBuf[sp.off : sp.off+sp.len])
}

// nsString 将命名空间编号还原为独立安全的URI字符串
// 入参: id 命名空间编号
// 返回: string 命名空间URI字符串
func (d *flatXMLDoc) nsString(id uint16) string {
	if id < flatNSDynamicBase {
		return flatStaticNSNames[id]
	}
	sp := d.dynNS[id-flatNSDynamicBase]
	return string(d.dynNSBuf[sp.off : sp.off+sp.len])
}

// attrBytes 零拷贝返回属性规范化解码后的只读字节视图
// 入参: a 扁平属性记录
// 返回: []byte 属性值字节切片
func (d *flatXMLDoc) attrBytes(a flatXMLAttr) []byte {
	if a.valLen == 0 {
		return nil
	}
	if a.flags&flatAttrInDecodeBuf != 0 {
		return d.decodeBuf[a.valOff : a.valOff+a.valLen]
	}
	return d.src[a.valOff : a.valOff+a.valLen]
}

// attrView 返回仅限当前函数瞬时只读解析的非逃逸属性值string视图
// 入参: a 扁平属性记录
// 返回: string 非逃逸只读视图
func (d *flatXMLDoc) attrView(a flatXMLAttr) string {
	return bytesViewString(d.attrBytes(a))
}

// attrString 返回可安全逃逸存储的独立属性值字符串，高频固定布局常量零分配返回
// 入参: a 扁平属性记录
// 返回: string 独立属性值字符串
func (d *flatXMLDoc) attrString(a flatXMLAttr) string {
	return internFlatAttrConst(d.attrBytes(a))
}

// nodeTextBytes 零拷贝返回节点解码后的文本字节切片
// 入参: n 扁平节点指针
// 返回: []byte 文本字节切片
func (d *flatXMLDoc) nodeTextBytes(n *flatXMLNode) []byte {
	if n.textLen == 0 {
		return nil
	}
	if n.flags&flatNodeTextInDecodeBuf != 0 {
		return d.decodeBuf[n.textOff : n.textOff+n.textLen]
	}
	return d.src[n.textOff : n.textOff+n.textLen]
}

// findAttr 按展开后的静态命名空间编号与名称编号查找节点属性
// 入参: nodeIdx 节点索引, spaceID 命名空间编号, localID 本地名编号
// 返回: flatXMLAttr 匹配属性, bool 是否存在
func (d *flatXMLDoc) findAttr(nodeIdx int32, spaceID, localID uint16) (flatXMLAttr, bool) {
	node := &d.nodes[nodeIdx]
	end := node.firstAttr + node.attrCount
	for i := node.firstAttr; i < end; i++ {
		a := d.attrs[i]
		if a.spaceID == spaceID && a.localID == localID {
			return a, true
		}
	}
	return flatXMLAttr{}, false
}

// recordNS 记录文档中出现的命名空间并标记是否包含MCE扩展命名空间
// 入参: nsID 命名空间编号
func (d *flatXMLDoc) recordNS(nsID uint16) {
	if nsID == flatNSMC {
		d.hasMCE = true
		return
	}
	if nsID == flatNSXML {
		return
	}
	for _, existing := range d.seenNS {
		if existing == nsID {
			return
		}
	}
	d.seenNS = append(d.seenNS, nsID)
}

// namespacesUnderstood 检查文档出现的全部命名空间编号是否均属于给定的一至两个允许命名空间
// 入参: ns1 主命名空间编号, ns2 辅助命名空间编号（无辅助时传与ns1相同值）
// 返回: bool 是否全部受理解
func (d *flatXMLDoc) namespacesUnderstood(ns1, ns2 uint16) bool {
	for _, item := range d.seenNS {
		if item != ns1 && item != ns2 {
			return false
		}
	}
	return true
}

// lookupNS 沿无指针命名空间作用域链查找前缀对应的命名空间URI编号
// 入参: scope 作用域链头索引, prefixID 前缀名称编号（0表示默认命名空间）
// 返回: uint16 命名空间编号, bool 是否已声明
func (d *flatXMLDoc) lookupNS(scope int32, prefixID uint16) (uint16, bool) {
	for cur := scope; cur >= 0; cur = d.nsBindings[cur].prev {
		b := d.nsBindings[cur]
		if b.prefixID == prefixID {
			return b.nsID, true
		}
	}
	return flatNSEmpty, false
}

// buildScopeMap 从无指针命名空间作用域链还原Go字符串映射，供按需转换为xmlElement树时复用
// 入参: scope 作用域链头索引
// 返回: map[string]string 前缀到URI的命名空间作用域映射
func (d *flatXMLDoc) buildScopeMap(scope int32) map[string]string {
	m := make(map[string]string, 4)
	for cur := scope; cur >= 0; cur = d.nsBindings[cur].prev {
		b := d.nsBindings[cur]
		prefix := d.nameString(b.prefixID)
		if _, exists := m[prefix]; !exists {
			m[prefix] = d.nsString(b.nsID)
		}
	}
	return m
}

// toXMLElement 按需将已解析的无指针扁平XML文档转换为完整xmlElement树，供含MCE或资源字典路径复用而无需重扫字节
// 入参: ctx 取消Context
// 返回: *xmlElement 完整XML树根节点, error 取消错误
func (d *flatXMLDoc) toXMLElement(ctx context.Context) (*xmlElement, error) {
	if d.root < 0 {
		return nil, fmt.Errorf("%w: empty XML", ErrInvalid)
	}
	scopes := make(map[int32]*xmlElement, 4)
	var convert func(idx int32, parent *xmlElement) (*xmlElement, error)
	convert = func(idx int32, parent *xmlElement) (*xmlElement, error) {
		if err := checkContext(ctx); err != nil {
			return nil, err
		}
		fn := &d.nodes[idx]
		node := &xmlElement{
			Name: xml.Name{Space: d.nsString(fn.spaceID), Local: d.nameString(fn.localID)},
		}
		if fn.attrCount > 0 {
			attrs := make([]xml.Attr, fn.attrCount)
			for i := range fn.attrCount {
				a := d.attrs[fn.firstAttr+i]
				attrs[i] = xml.Attr{
					Name:  xml.Name{Space: d.nsString(a.spaceID), Local: d.nameString(a.localID)},
					Value: d.attrString(a),
				}
			}
			node.Attr = attrs
		} else {
			node.Attr = emptyXMLAttrs
		}
		if fn.textLen > 0 {
			node.Text = string(d.nodeTextBytes(fn))
		}
		if owner := scopes[fn.nsScope]; owner != nil {
			node.Namespaces = owner.Namespaces
			node.namespaceOwner = owner
		} else {
			node.Namespaces = d.buildScopeMap(fn.nsScope)
			node.namespaceOwner = node
			scopes[fn.nsScope] = node
		}
		if fn.childCount > 0 {
			node.Children = make([]*xmlElement, 0, fn.childCount)
			for c := fn.firstChild; c >= 0; c = d.nodes[c].nextSib {
				childElem, err := convert(c, node)
				if err != nil {
					return nil, err
				}
				node.Children = append(node.Children, childElem)
			}
		}
		return node, nil
	}
	root, err := convert(d.root, nil)
	if err != nil {
		return nil, err
	}
	nsList := make([]string, len(d.seenNS))
	for i, id := range d.seenNS {
		nsList[i] = d.nsString(id)
	}
	root.decoded = &xmlDecodedMeta{
		hasMCE:       d.hasMCE,
		hasResources: d.hasResources,
		hasNames:     d.hasNames,
		hasNonWSText: d.hasNonWSText,
		namespaces:   nsList,
	}
	return root, nil
}

// nodeToXMLElement 将无指针扁平文档中的单个局部子树转换为xmlElement，供复杂内联画刷或几何元素复用标准解析器
// 入参: idx 子树根节点索引
// 返回: *xmlElement 独立局部子树
func (d *flatXMLDoc) nodeToXMLElement(idx int32) *xmlElement {
	fn := &d.nodes[idx]
	node := &xmlElement{
		Name: xml.Name{Space: d.nsString(fn.spaceID), Local: d.nameString(fn.localID)},
	}
	if fn.attrCount > 0 {
		attrs := make([]xml.Attr, fn.attrCount)
		for i := range fn.attrCount {
			a := d.attrs[fn.firstAttr+i]
			attrs[i] = xml.Attr{
				Name:  xml.Name{Space: d.nsString(a.spaceID), Local: d.nameString(a.localID)},
				Value: d.attrString(a),
			}
		}
		node.Attr = attrs
	} else {
		node.Attr = emptyXMLAttrs
	}
	if fn.textLen > 0 {
		node.Text = string(d.nodeTextBytes(fn))
	}
	if fn.childCount > 0 {
		node.Children = make([]*xmlElement, 0, fn.childCount)
		for c := fn.firstChild; c >= 0; c = d.nodes[c].nextSib {
			node.Children = append(node.Children, d.nodeToXMLElement(c))
		}
	}
	return node
}

// offset 返回当前游标在去BOM后的原始UTF-8字节流中的精确绝对偏移
// 返回: int64 绝对字节偏移
func (s *fastXMLSource) offset() int64 {
	return s.baseOff + int64(s.pos)
}

// fill 滑动缓冲并从底层流补充至少minNeed字节（以s.pos为保留起点）
// 入参: minNeed 相对s.pos所需的最小可读字节数
// 返回: error 字节预算、取消或底层IO错误
func (s *fastXMLSource) fill(minNeed int) error {
	_, err := s.fillFrom(s.pos, minNeed)
	return err
}

// fillFrom 以keepFrom为滑动压缩起点补充底层流字节，确保s.end-keepFrom不少于minAvail或到达EOF，返回压缩位移量
// 入参: keepFrom 需保留连续前缀的起始偏移, minAvail 相对keepFrom所需的最小字节数
// 返回: int 滑动压缩向左搬移的字节位移, error 字节预算、取消或底层IO错误
func (s *fastXMLSource) fillFrom(keepFrom, minAvail int) (int, error) {
	if s.end-keepFrom >= minAvail {
		return 0, nil
	}
	if s.eof {
		return 0, s.readErr
	}
	shift := 0
	if keepFrom > 0 && (len(s.buf)-keepFrom < minAvail || keepFrom >= len(s.buf)/2) {
		rem := s.end - keepFrom
		if rem > 0 {
			copy(s.buf[:rem], s.buf[keepFrom:s.end])
		}
		shift = keepFrom
		s.baseOff += int64(keepFrom)
		s.pos -= shift
		s.end = rem
		keepFrom = 0
	}
	if len(s.buf)-keepFrom < minAvail {
		if keepFrom > 0 {
			rem := s.end - keepFrom
			if rem > 0 {
				copy(s.buf[:rem], s.buf[keepFrom:s.end])
			}
			shift += keepFrom
			s.baseOff += int64(keepFrom)
			s.pos -= keepFrom
			s.end = rem
			keepFrom = 0
		}
		newCap := max(len(s.buf)*2, minAvail)
		if s.limit > 0 {
			maxCap := int(min(s.limit+16, int64(math.MaxInt)))
			if newCap > maxCap {
				newCap = max(maxCap, minAvail)
			}
		}
		grown := make([]byte, newCap)
		copy(grown, s.buf[:s.end])
		s.buf = grown
	}
	emptyReads := 0
	for s.end-keepFrom < minAvail && !s.eof {
		if err := checkContext(s.ctx); err != nil {
			return shift, err
		}
		avail := len(s.buf) - s.end
		if s.limit > 0 {
			remBudget := s.limit - s.consumed + 1
			if remBudget <= 0 {
				return shift, fmt.Errorf("%w: forward XML byte budget", ErrLimit)
			}
			if int64(avail) > remBudget {
				avail = int(remBudget)
			}
		}
		n, err := s.reader.Read(s.buf[s.end : s.end+avail])
		if n > 0 {
			s.consumed += int64(n)
			s.end += n
			if s.limit > 0 && s.consumed > s.limit {
				return shift, fmt.Errorf("%w: forward XML byte budget", ErrLimit)
			}
		}
		if err != nil {
			s.eof = true
			if err != io.EOF {
				s.readErr = err
				if s.end-keepFrom < minAvail {
					return shift, err
				}
			}
			break
		}
		if n == 0 {
			emptyReads++
			if emptyReads >= 100 {
				return shift, io.ErrNoProgress
			}
		} else {
			emptyReads = 0
		}
	}
	return shift, nil
}

// scanQName 在滑动窗口或内存切片中零回退扫描完整ASCII及Unicode限定名称
// 返回: []byte 前缀字节, []byte 本地名字节, error 名称语法、编码或底层IO错误
func (s *fastXMLSource) scanQName() ([]byte, []byte, error) {
	if s.pos >= s.end {
		if err := s.fill(1); err != nil {
			return nil, nil, err
		}
		if s.pos >= s.end {
			return nil, nil, fmt.Errorf("%w: unexpected EOF in XML name", ErrInvalid)
		}
	}
	start := s.pos
	colon := -1
	pos := start
	if s.buf[pos] < utf8.RuneSelf {
		if !isASCIINCNameStart(s.buf[pos]) {
			return nil, nil, fmt.Errorf("%w: invalid XML name start", ErrInvalid)
		}
		pos++
	} else {
		shift, err := s.fillFrom(start, (pos-start)+4)
		start -= shift
		pos -= shift
		if err != nil {
			return nil, nil, err
		}
		r, size := utf8.DecodeRune(s.buf[pos:s.end])
		if r == utf8.RuneError && size == 1 {
			return nil, nil, fmt.Errorf("%w: invalid UTF-8", ErrInvalid)
		}
		if !isFastXMLNameStartRune(r) {
			return nil, nil, fmt.Errorf("%w: invalid XML name start", ErrInvalid)
		}
		pos += size
	}
	for {
		if pos >= s.end {
			if s.eof {
				break
			}
			shift, err := s.fillFrom(start, (pos-start)+1)
			start -= shift
			pos -= shift
			if colon >= 0 {
				colon -= shift
			}
			if err != nil {
				return nil, nil, err
			}
			if pos >= s.end {
				break
			}
		}
		c := s.buf[pos]
		if c < utf8.RuneSelf {
			if isASCIINCNameChar(c) {
				pos++
				continue
			}
			if c == ':' {
				if colon >= 0 {
					return nil, nil, fmt.Errorf("%w: multiple colons in XML name", ErrInvalid)
				}
				colon = pos
				pos++
				if pos >= s.end {
					if !s.eof {
						shift, err := s.fillFrom(start, (pos-start)+4)
						start -= shift
						pos -= shift
						colon -= shift
						if err != nil {
							return nil, nil, err
						}
					}
					if pos >= s.end {
						return nil, nil, fmt.Errorf("%w: empty XML local name", ErrInvalid)
					}
				}
				if s.buf[pos] < utf8.RuneSelf {
					if !isASCIINCNameStart(s.buf[pos]) {
						return nil, nil, fmt.Errorf("%w: invalid XML local name start", ErrInvalid)
					}
					pos++
				} else {
					if s.end-pos < 4 && !s.eof {
						shift, err := s.fillFrom(start, (pos-start)+4)
						start -= shift
						pos -= shift
						colon -= shift
						if err != nil {
							return nil, nil, err
						}
					}
					r, size := utf8.DecodeRune(s.buf[pos:s.end])
					if r == utf8.RuneError && size == 1 {
						return nil, nil, fmt.Errorf("%w: invalid UTF-8", ErrInvalid)
					}
					if !isFastXMLNameStartRune(r) {
						return nil, nil, fmt.Errorf("%w: invalid XML local name start", ErrInvalid)
					}
					pos += size
				}
				continue
			}
			break
		}
		if s.end-pos < 4 && !s.eof {
			shift, err := s.fillFrom(start, (pos-start)+4)
			start -= shift
			pos -= shift
			if colon >= 0 {
				colon -= shift
			}
			if err != nil {
				return nil, nil, err
			}
		}
		r, size := utf8.DecodeRune(s.buf[pos:s.end])
		if r == utf8.RuneError && size == 1 {
			return nil, nil, fmt.Errorf("%w: invalid UTF-8", ErrInvalid)
		}
		if !isFastXMLNameCharRune(r) {
			break
		}
		pos += size
	}
	s.pos = pos
	if colon >= 0 {
		return s.buf[start:colon], s.buf[colon+1 : pos], nil
	}
	return nil, s.buf[start:pos], nil
}

// skipSpaces 跳过滑动缓冲或内存切片中的连续XML空白字符并返回是否至少跳过了一个空白字符
// 返回: bool 是否至少跳过一个空白字节, error 取消、预算或底层IO错误
func (s *fastXMLSource) skipSpaces() (bool, error) {
	skipped := false
	for {
		for s.pos < s.end && xmlSpace(s.buf[s.pos]) {
			s.pos++
			skipped = true
		}
		if s.pos < s.end || s.eof {
			return skipped, nil
		}
		if err := s.fill(1); err != nil {
			return skipped, err
		}
	}
}

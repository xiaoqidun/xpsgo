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
	"cmp"
	"context"
	"crypto/sha256"
	"encoding/binary"
	"encoding/xml"
	"errors"
	"fmt"
	"maps"
	"math"
	"net/url"
	"slices"
	"strconv"
	"strings"
)

// compositionExecution 将一次规划落实为独立包，候选结果通过完整校验后才交还调用方
type compositionExecution struct {
	plan              *compositionPlan
	names             *compositionNames
	navigation        *compositionNavigation
	output            *Package
	protected         []map[string]bool
	targets           map[compositionExecutionPart]string
	relationshipsDone map[compositionRelationshipKey]bool
	queue             []compositionExecutionPart
	generated         map[compositionPartKey][]byte
	originals         map[compositionPartKey]packagePart
	tickets           map[string][]string
	stories           *compositionStories
	storyParts        map[string]string
	storyQueue        []compositionStoryPending
	documents         [][]compositionOrigin
	signatures        *compositionSignatures
	requests          []compositionPartKey
	hints             []compositionSignatureHint
	owners            map[string]compositionOrigin
	localPages        []map[compositionPageKey]int
	rawDocs           map[int]bool
	docParts          map[compositionOrigin][]int
	rawSequence       int
	dedupResources    map[compositionResourceDigest]string
	digestCache       map[compositionOrigin]compositionResourceDigest
	pageTransformed   map[int]bool
	pageGeometries    map[int]compositionPageGeometry
}

// compositionResourceDigest 以规范内容类型与内容SHA-256摘要唯一标识可跨源复用的静态二进制资源
type compositionResourceDigest struct {
	media string
	hash  [32]byte
}

// compositionExecutionPart 保存输出部件的实际页面归属及派生主序列角色
type compositionExecutionPart struct {
	compositionPartKey
	owner           string
	primarySequence bool
}

// compositionOrigin 标识一次输出关联所来自的原包及原拥有部件
type compositionOrigin struct {
	source int
	part   string
}

// compositionRelationshipKey 区分同址资源的页面归属、派生角色及故事投影
type compositionRelationshipKey struct {
	owner   compositionExecutionPart
	target  string
	project bool
	story   string
}

// compositionSignatureHint 保存受保护原文中的位置身份，不将可选提示变成资源依赖
type compositionSignatureHint struct {
	source int
	part   string
}

// compositionStoryPending 保存待改写的目录，输出硬依赖规划完成后再解析导航
type compositionStoryPending struct {
	key    compositionPartKey
	target string
	index  int
}

// compositionFontReport 记录存在受限字体关系的原始文档集合
type compositionFontReport struct {
	restricted map[string]bool
}

// compositionFontMarkup 保存原始各已知分支的字体、字典和页面引用，不依据当前消费分支裁剪
type compositionFontMarkup struct {
	fonts        []Glyphs
	dictionaries []string
	pages        []string
	documents    []string
}

// compositionFontPage 区分同一页面部件在不同原始文档中的实际使用位置
type compositionFontPage struct {
	document string
	page     string
}

// compositionFontCheck 在单个只读快照内共享字体解混淆数据、字体面许可和标记解析结果
type compositionFontCheck struct {
	source    *compositionSource
	budget    *compositionBudget
	pkg       *packageReader
	markup    map[string]*compositionFontMarkup
	data      map[string][]byte
	faces     map[fontCacheKey]*fontOS2Metrics
	relations map[string]map[string]bool
}

// compositionLinkScope 保存原包中可寻址布局的范围，不随输出页序改变
type compositionLinkScope struct {
	kind  createdNavigationKind
	first int
	count int
}

// compositionDestination 保留原地址的确定身份，未知片段仍按原范围首页处理
type compositionDestination struct {
	part     string
	page     int
	name     string
	external bool
	scoped   bool
	uri      string
}

// compositionLinkIndex 缓存原包的首个命名声明，选页后不把已知或未知地址重新绑定到另一页面
type compositionLinkIndex struct {
	source *compositionSource
	scopes map[string]compositionLinkScope
	names  map[string]map[string]int
	budget *compositionBudget
}

// compositionMarkupOptions 提供原始布局标记的输出位置、名称映射及资源与导航改写回调
type compositionMarkupOptions struct {
	format             Format
	destination        string
	owner              string
	names              map[string]string
	index              *compositionIndex
	source             *compositionSource
	resource           func(string) (string, error)
	navigation         func(string, string) (string, bool, error)
	navigationOptional func(string, string) (string, bool, bool, error)
	budget             *compositionBudget
}

// compositionMCEIdentifierConfig 配置分支感知MCE互斥标识收集器的宿主提取及校验规则
type compositionMCEIdentifierConfig struct {
	processor  compatibilityProcessor
	budget     *compositionBudget
	duplicate  string
	misplaced  string
	altText    string
	needChoice string
	unknownNS  string
	isResource func(*xmlElement) bool
	extract    func(*xmlElement, bool) (string, bool, error)
}

// compositionPageGeometry 保存单页裁剪、旋转与缩放后的目标尺寸、裁剪框和总仿射矩阵
type compositionPageGeometry struct {
	newWidth  float64
	newHeight float64
	crop      Rect
	matrix    Matrix
}

// compositionNames 保存各输出页面的元素名称映射及跨方言同源去重移除的LinkTarget集合
type compositionNames struct {
	pages          []map[string]string
	droppedTargets []map[string]bool
	budget         *compositionBudget
}

// compositionNameCollector 汇总原始页面和文档的名称，不过滤已知MCE分支
type compositionNameCollector struct {
	budget *compositionBudget
	format Format
	mce    compatibilityProcessor
	source *compositionSource
	retain bool
}

// compositionNamePage 保存一个页面的原名称集合及其禁止改名状态
type compositionNamePage struct {
	names map[string]bool
	fixed bool
}

// compositionNavigation 按源地址绑定及输出名称索引改写导航，不把缺失页面重绑到保留页
type compositionNavigation struct {
	plan    *compositionPlan
	pages   []map[string]string
	sources []*compositionLinkIndex
	output  *compositionLinkIndex
}

// compositionPrintText 保存Value字符数据在原XML的UTF-8视图中的范围
type compositionPrintText struct {
	start int
	end   int
}

// compositionProtectionGraph 复核快照中的原文硬依赖闭包
type compositionProtectionGraph struct {
	source *compositionSource
	budget *compositionBudget
	parts  map[string]bool
	queue  []string
	roots  map[string]bool
}

// executeCompositionPlan 按组合规划构建独立输出包并完成全量校验，不修改源快照
// 入参: plan 独立组合规划, names 对应的页面名称映射, rootSource 包级元数据来源
// 返回: *Package 可独立写出的候选包，失败为nil, error 结构、许可、支持范围、预算或取消错误
func executeCompositionPlan(plan *compositionPlan, names *compositionNames, rootSource int) (*Package, error) {
	if names.budget != plan.budget || len(names.pages) != len(plan.pages) || len(plan.indices) != len(plan.sources) || rootSource < 0 || rootSource >= len(plan.sources) || plan.indices[rootSource] == nil {
		return nil, fmt.Errorf("%w: composition execution input", ErrInvalid)
	}
	if err := plan.budget.step(len(plan.sources)); err != nil {
		return nil, err
	}
	if plan.mixed {
		return nil, fmt.Errorf("%w: composition dialect conversion", ErrUnsupported)
	}
	x := &compositionExecution{plan: plan, names: names, protected: make([]map[string]bool, len(plan.sources)), targets: make(map[compositionExecutionPart]string), generated: make(map[compositionPartKey][]byte), originals: make(map[compositionPartKey]packagePart), tickets: make(map[string][]string), storyParts: make(map[string]string), owners: make(map[string]compositionOrigin), rawDocs: make(map[int]bool), docParts: make(map[compositionOrigin][]int)}
	if plan.deduplicateResources {
		x.dedupResources = make(map[compositionResourceDigest]string)
		x.digestCache = make(map[compositionOrigin]compositionResourceDigest)
	}
	if len(plan.transforms) == len(plan.pages) {
		x.pageTransformed = make(map[int]bool)
		for i, tr := range plan.transforms {
			if tr.rotate != 0 || tr.cropBox != nil || tr.targetWidth > 0 || tr.targetHeight > 0 {
				x.pageTransformed[i] = true
			}
		}
	}
	for source, value := range plan.sources {
		if plan.indices[source] == nil {
			continue
		}
		var report *compositionFontReport
		if source < len(plan.fonts) {
			report = plan.fonts[source]
		}
		var err error
		if report == nil {
			report, err = validateCompositionFonts(value, plan.budget)
			if err != nil {
				return nil, err
			}
		}
		for part := range report.restricted {
			if !value.restricted[part] {
				return nil, fmt.Errorf("%w: composition protection root is absent", ErrRestricted)
			}
		}
		if source < len(plan.protected) && plan.protected[source] != nil {
			x.protected[source] = plan.protected[source]
		} else {
			x.protected[source], err = compositionProtection(value, plan.budget)
			if err != nil {
				return nil, err
			}
		}
		for part := range x.protected[source] {
			if err := plan.budget.step(1); err != nil {
				return nil, err
			}
			if !opcRelationshipName(part) && plan.fixed[compositionPartKey{source, part, -1, -1}] != value.parts[part].name {
				return nil, fmt.Errorf("%w: composition protected identity was not reserved", ErrRestricted)
			}
		}
	}
	var err error
	x.signatures, err = newCompositionSignatures(plan, x.protected)
	if err != nil {
		return nil, err
	}
	x.navigation, err = newCompositionNavigation(plan, names.pages, names.droppedTargets)
	if err != nil {
		return nil, err
	}
	x.stories, err = newCompositionStories(plan, names)
	if err != nil {
		return nil, err
	}
	x.output, err = NewPackage(plan.format, &PackageOptions{Limits: plan.budget.limits, MaxImagePixels: plan.maxImagePixels, Warning: plan.warning})
	if err != nil {
		return nil, err
	}
	p := x.output
	clear(p.names)
	clear(p.parents)
	clear(p.layout)
	p.sequence, p.pageCount = plan.sequence, len(plan.pages)
	p.original, p.originalRels = make(map[string]packagePart), make(map[string][]Relationship)
	p.documents = make([]Document, len(x.navigation.output.source.documents))
	for docIdx, doc := range x.navigation.output.source.documents {
		doc.Pages = slices.Clone(doc.Pages)
		p.documents[docIdx] = doc
	}
	if len(x.pageTransformed) != 0 {
		x.pageGeometries = make(map[int]compositionPageGeometry, len(x.pageTransformed))
		for i := range plan.pages {
			if !x.pageTransformed[i] {
				continue
			}
			instance := plan.pages[i]
			src := plan.sources[instance.source]
			pagePart := src.parts[strings.ToLower(src.pages[instance.index].Part)]
			origW, origH, err := readCompositionPageDimensions(pagePart, src, src.format, plan.budget.limits, plan.budget.context)
			if err != nil {
				return nil, &PartError{Part: pagePart.name, Err: err}
			}
			geom, err := computeCompositionPageGeometry(origW, origH, plan.transforms[i])
			if err != nil {
				return nil, err
			}
			x.pageGeometries[i] = geom
			p.documents[instance.document].Pages[instance.position].Width = geom.newWidth
			p.documents[instance.document].Pages[instance.position].Height = geom.newHeight
			x.navigation.output.source.documents[instance.document].Pages[instance.position].Width = geom.newWidth
			x.navigation.output.source.documents[instance.document].Pages[instance.position].Height = geom.newHeight
		}
	}
	x.documents = make([][]compositionOrigin, len(plan.documents))
	x.localPages = make([]map[compositionPageKey]int, len(plan.documents))
	p.registerName(p.sequence)
	p.registerName("/_rels/.rels")
	p.layout[strings.ToLower(p.sequence)] = true
	for _, document := range p.documents {
		p.registerName(document.Part)
		p.layout[strings.ToLower(document.Part)] = true
		for _, page := range document.Pages {
			p.registerName(page.Part)
			p.layout[strings.ToLower(page.Part)] = true
		}
	}
	seenDocuments := make([]map[compositionOrigin]bool, len(plan.documents))
	for i, instance := range plan.pages {
		key := compositionPartKey{instance.source, strings.ToLower(plan.sources[instance.source].pages[instance.index].Part), instance.document, i}
		if err := x.schedule(key, instance.reference.Part); err != nil {
			return nil, err
		}
		original, _, err := plan.documentPage(instance.source, instance.index)
		if err != nil {
			return nil, err
		}
		origin := compositionOrigin{instance.source, plan.sources[instance.source].documents[original].Part}
		if seenDocuments[instance.document] == nil {
			seenDocuments[instance.document] = make(map[compositionOrigin]bool)
			x.localPages[instance.document] = make(map[compositionPageKey]int)
		}
		pageKey := compositionPageKey{instance.source, instance.index}
		if _, exists := x.localPages[instance.document][pageKey]; !exists {
			x.localPages[instance.document][pageKey] = i
		}
		if !seenDocuments[instance.document][origin] {
			seenDocuments[instance.document][origin] = true
			x.documents[instance.document] = append(x.documents[instance.document], origin)
		}
	}
	for index, document := range plan.documents {
		if document.complete && document.source >= 0 && document.original >= 0 {
			source := plan.sources[document.source]
			part := strings.ToLower(source.documents[document.original].Part)
			if source.retained[part] {
				identity := true
				for _, page := range document.pages {
					if len(names.droppedTargets[page]) != 0 || x.pageTransformed[page] {
						identity = false
						break
					}
					for original, target := range names.pages[page] {
						if err := plan.budget.step(1); err != nil {
							return nil, err
						}
						if original != target {
							identity = false
							break
						}
					}
					if !identity {
						break
					}
				}
				if identity {
					x.rawDocs[index] = true
					origin := compositionOrigin{document.source, part}
					x.docParts[origin] = append(x.docParts[origin], index)
					if err := x.schedule(compositionPartKey{document.source, part, index, -1}, document.part); err != nil {
						return nil, err
					}
				} else if source.sourceFormat == FormatOpenXPS && plan.format == FormatXPS {
					data, err := normalizeCompositionDocumentLinkTargets(source.parts[part], document, plan, names, x.pageGeometries)
					if err != nil {
						return nil, err
					}
					if err := x.put(source.parts[part], document.part, data); err != nil {
						return nil, err
					}
				}
			}
		}
	}
	if err := x.prepareSequence(); err != nil {
		return nil, err
	}
	for source, parts := range x.protected {
		for part := range parts {
			if opcRelationshipName(part) {
				continue
			}
			if _, err := x.resource(compositionPartKey{source, part, -1, -1}, part); err != nil {
				return nil, err
			}
		}
	}
	if err := x.projectStories(); err != nil {
		return nil, err
	}
	if err := x.mainRelationships(rootSource); err != nil {
		return nil, err
	}
	for position := 0; position < len(x.queue); position++ {
		if err := x.prepare(x.queue[position]); err != nil {
			return nil, err
		}
	}
	if err := x.finishStories(); err != nil {
		return nil, err
	}
	for position := 0; position < len(x.queue); position++ {
		if err := x.part(x.queue[position]); err != nil {
			return nil, err
		}
	}
	for _, key := range x.requests {
		if err := x.signature(key); err != nil {
			return nil, err
		}
	}
	if err := x.validateTickets(); err != nil {
		return nil, err
	}
	view, err := p.reader(plan.budget.context)
	if err != nil {
		return nil, err
	}
	defer view.Close()
	if err := x.validateSignatureHints(view.pkg); err != nil {
		return nil, err
	}
	for source, parts := range x.protected {
		for key := range parts {
			if err := plan.budget.step(1); err != nil {
				return nil, err
			}
			original := plan.sources[source].parts[key]
			data, err := view.pkg.readItemsContext(plan.budget.context, key, view.pkg.limits.MaxPartBytes)
			if err != nil {
				return nil, err
			}
			media, err := view.pkg.contentType(original.name)
			if err != nil || !strings.EqualFold(media, original.media) || view.pkg.names[key] != original.name || !bytes.Equal(data, original.data) {
				return nil, fmt.Errorf("%w: composition changed protected part %s", ErrRestricted, original.name)
			}
			p.protected[key] = true
		}
	}
	if err := plan.budget.step(0); err != nil {
		return nil, err
	}
	return p, nil
}

// compositionDeduplicableMedia 判断内容类型是否属于支持内容摘要去重的静态二进制资源
// 入参: media 部件内容类型
// 返回: bool 是否为图像、ICC色彩配置或字体二进制资源
func compositionDeduplicableMedia(media string) bool {
	return requiredResourceMedia(requiredImage, media) || requiredResourceMedia(requiredProfile, media) || requiredResourceMedia(requiredFont, media)
}

// filterCompositionRootRelationshipsRecords 单遍解码并过滤包根关系中的签名与释放提示关联，返回有效关系切片与修改标记
// 入参: value 原包根关系, format 包格式, budget 共享预算
// 返回: []Relationship 过滤后的有效关系, bool 是否触发过滤编辑, error XML、关系、预算或取消错误
func filterCompositionRootRelationshipsRecords(value packagePart, format Format, budget *compositionBudget) ([]Relationship, bool, error) {
	if int64(len(value.data)) > min(budget.limits.MaxMetadataBytes, budget.limits.MaxPartBytes, budget.limits.MaxPackageBytes) {
		return nil, false, fmt.Errorf("%w: composition relationship capacity", ErrLimit)
	}
	if err := budget.scan(int64(len(value.data))); err != nil {
		return nil, false, err
	}
	discardType := formatNamespace(format) + "/discard-control"
	edited := false
	root, err := decodeXMLVisit(value.data, budget.limits, func(token xml.Token, node *xmlElement) error {
		if node == nil {
			return budget.step(1)
		}
		if err := budget.step(len(node.Attr) + 1); err != nil {
			return err
		}
		if _, start := token.(xml.StartElement); start && node.Name == (xml.Name{Space: opcRelsNS, Local: "Relationship"}) {
			kind, _ := node.attribute("Type")
			edited = edited || kind == opcSignatureOriginRel || kind == discardType
		}
		return nil
	})
	if err != nil {
		return nil, false, err
	}
	relations, err := parseCompositionRelationshipRoot("/", root, budget.context)
	if err != nil {
		return nil, false, err
	}
	var kept []Relationship
	for _, relation := range relations {
		if err := budget.step(1); err != nil {
			return nil, false, err
		}
		if relation.Type != opcSignatureOriginRel && relation.Type != discardType {
			kept = append(kept, relation)
		}
	}
	return kept, edited, nil
}

// rewriteCompositionScopeURI 只迁移完整作用域的部件URI，名称片段及其原转义保持不变
// 入参: destination 输出引用基准, value 原导航URI, target 完整输出作用域URI, budget 共享预算
// 返回: string 输出URI, bool 是否改变, error URI、容量、预算或取消错误
func rewriteCompositionScopeURI(destination, value, target string, budget *compositionBudget) (string, bool, error) {
	if budget == nil {
		return "", false, fmt.Errorf("%w: missing composition scope budget", ErrInvalid)
	}
	if err := budget.step(1); err != nil {
		return "", false, err
	}
	if err := budget.scan(int64(len(value)) + int64(len(target)) + int64(len(destination))); err != nil {
		return "", false, err
	}
	normalized := structureURI(value)
	uri, err := url.Parse(normalized)
	if err != nil || linkExternal(normalized) || uri.RawQuery != "" || uri.ForceQuery {
		return "", false, fmt.Errorf("%w: composition document-scope URI", ErrInvalid)
	}
	resolved := destination
	if uri.Path != "" {
		resolved, err = resolvePart(destination, uri.EscapedPath())
	}
	if err == nil && strings.EqualFold(resolved, target) {
		return value, false, nil
	}
	fragment := uri.EscapedFragment()
	maximum := min(budget.limits.MaxPartBytes, budget.limits.MaxPackageBytes)
	size := int64(len(target))
	if fragment != "" {
		if int64(len(fragment))+1 > maximum-size {
			return "", false, fmt.Errorf("%w: composition document-scope URI bytes", ErrLimit)
		}
		size += int64(len(fragment)) + 1
	}
	if size > maximum {
		return "", false, fmt.Errorf("%w: composition document-scope URI bytes", ErrLimit)
	}
	if err := budget.step(0); err != nil {
		return "", false, err
	}
	if fragment != "" {
		target += "#" + fragment
	}
	return target, target != value, nil
}

// compositionLayoutMedia 识别具有页面地址作用域的固定布局类型
// 入参: media 部件内容类型
// 返回: bool 是否为序列、文档或页面
func compositionLayoutMedia(media string) bool {
	return strings.EqualFold(media, fixedContentType("fixedpage")) || strings.EqualFold(media, fixedContentType("fixeddocument")) || strings.EqualFold(media, fixedContentType("fixeddocumentsequence"))
}

// compositionRelationshipElement 限定可保留关系标记的语义，不接受未知属性中的潜在引用
// 入参: node 原始关系节点, budget 共享预算
// 返回: error 扩展、工作量或取消错误
func compositionRelationshipElement(node *xmlElement, budget *compositionBudget) error {
	if err := budget.step(len(node.Attr) + 1); err != nil {
		return err
	}
	return resourceRelationshipNode(node)
}

// printSettingsConflict 检查两份同级已解析打印设置是否在共享关键字上存在相互矛盾的值
// 入参: left, right 同级打印设置, budget 共享预算
// 返回: bool 是否存在同级冲突, error 预算或取消错误
func printSettingsConflict(left, right *PrintSettings, budget *compositionBudget) (bool, error) {
	if err := checkContext(budget.context); err != nil {
		return false, err
	}
	if left.Version != right.Version {
		return true, nil
	}
	return printSettingListsConflict(left.Elements, right.Elements, budget)
}

// printSettingListsConflict 对比同级设置元素切片，仅允许正交互补或完全语义等价的重叠项，同时检出同前缀族作用域关键字冲突
// 入参: left, right 同级元素切片, budget 共享预算
// 返回: bool 是否存在冲突, error 预算或取消错误
func printSettingListsConflict(left, right []PrintSetting, budget *compositionBudget) (bool, error) {
	type key struct {
		kind PrintSettingKind
		name xml.Name
	}
	canonicalName := func(name xml.Name) xml.Name {
		if printFrameworkSpace(name.Space) {
			name.Space = printFrameworkNS
		}
		return name
	}
	byKey := make(map[key][]PrintSetting, len(left))
	leftFamilies := make(map[printPrefixKey]xml.Name, len(left))
	for _, item := range left {
		if err := budget.step(1); err != nil {
			return false, err
		}
		k := key{item.Kind, canonicalName(item.Name)}
		byKey[k] = append(byKey[k], item)
		if familyKey, _, ok := printPrefixFamily(item); ok {
			leftFamilies[familyKey] = canonicalName(item.Name)
		}
	}
	rightByKey := make(map[key][]PrintSetting, len(right))
	for _, item := range right {
		if err := budget.step(1); err != nil {
			return false, err
		}
		if familyKey, _, ok := printPrefixFamily(item); ok {
			if prevName, exists := leftFamilies[familyKey]; exists && prevName != canonicalName(item.Name) {
				return true, nil
			}
		}
		k := key{item.Kind, canonicalName(item.Name)}
		rightByKey[k] = append(rightByKey[k], item)
	}
	for k, rightItems := range rightByKey {
		leftItems, overlap := byKey[k]
		if !overlap {
			continue
		}
		if len(leftItems) != len(rightItems) {
			return true, nil
		}
		for i := range leftItems {
			equal, err := printSettingEqual(leftItems[i], rightItems[i], budget)
			if err != nil {
				return false, err
			}
			if !equal {
				return true, nil
			}
		}
	}
	return false, nil
}

// printSettingEqual 递归判断两个PrintSetting节点是否语义等价，QName按展开名、数值按精确数值比较且不依赖子节点顺序
// 入参: a, b 待比较节点, budget 共享预算
// 返回: bool 是否语义等价, error 预算或取消错误
func printSettingEqual(a, b PrintSetting, budget *compositionBudget) (bool, error) {
	if err := budget.step(1); err != nil {
		return false, err
	}
	nameA, nameB := a.Name, b.Name
	if printFrameworkSpace(nameA.Space) {
		nameA.Space = printFrameworkNS
	}
	if printFrameworkSpace(nameB.Space) {
		nameB.Space = printFrameworkNS
	}
	if a.Kind != b.Kind || nameA != nameB || a.Constraint != b.Constraint || a.HasDefault != b.HasDefault || a.Default != b.Default {
		return false, nil
	}
	if (a.Value == nil) != (b.Value == nil) {
		return false, nil
	}
	if a.Value != nil {
		typeA, typeB := a.Value.Type, b.Value.Type
		if typeA == (xml.Name{}) {
			typeA = xml.Name{Space: printValueNS, Local: "string"}
		}
		if typeB == (xml.Name{}) {
			typeB = xml.Name{Space: printValueNS, Local: "string"}
		}
		if typeA != typeB {
			return false, nil
		}
		if typeA.Space == printValueNS {
			switch typeA.Local {
			case "QName":
				if a.Value.QName != (xml.Name{}) || b.Value.QName != (xml.Name{}) {
					if a.Value.QName != b.Value.QName {
						return false, nil
					}
				} else if strings.Trim(a.Value.Text, " \t\r\n") != strings.Trim(b.Value.Text, " \t\r\n") {
					return false, nil
				}
			case "integer", "decimal":
				left := strings.Trim(a.Value.Text, " \t\r\n")
				right := strings.Trim(b.Value.Text, " \t\r\n")
				if left == "" || right == "" {
					if left != right {
						return false, nil
					}
				} else {
					if typeA.Local == "integer" && (!printInteger(left) || !printInteger(right)) {
						return false, nil
					}
					cfg := printSettingsConfig{PrintSettingsOptions: DefaultPrintSettingsOptions(), context: budget.context}
					numA, err := printParameterNumber(left, cfg)
					if err != nil {
						if errors.Is(err, ErrInvalid) {
							return false, nil
						}
						return false, err
					}
					numB, err := printParameterNumber(right, cfg)
					if err != nil {
						if errors.Is(err, ErrInvalid) {
							return false, nil
						}
						return false, err
					}
					if numA.Cmp(numB) != 0 {
						return false, nil
					}
				}
			default:
				if a.Value.Text != b.Value.Text || a.Value.QName != b.Value.QName {
					return false, nil
				}
			}
		} else if a.Value.Text != b.Value.Text || a.Value.QName != b.Value.QName {
			return false, nil
		}
	}
	if len(a.Children) != len(b.Children) {
		return false, nil
	}
	used := make([]bool, len(b.Children))
	for _, childA := range a.Children {
		matched := false
		for j, childB := range b.Children {
			if used[j] {
				continue
			}
			equal, err := printSettingEqual(childA, childB, budget)
			if err != nil {
				return false, err
			}
			if equal {
				used[j], matched = true, true
				break
			}
		}
		if !matched {
			return false, nil
		}
	}
	return true, nil
}

// compositionRelationshipRecords 按原关系部件自身的兼容性作用域读取有效关联，单遍解码不消费未选分支
// 入参: source 关系源部件, value 原始关系XML, budget 共享预算
// 返回: []Relationship 有效关系, error XML、关系、预算或取消错误
func compositionRelationshipRecords(source string, value packagePart, budget *compositionBudget) ([]Relationship, error) {
	if int64(len(value.data)) > min(budget.limits.MaxMetadataBytes, budget.limits.MaxPartBytes, budget.limits.MaxPackageBytes) {
		return nil, fmt.Errorf("%w: composition relationship capacity", ErrLimit)
	}
	if err := budget.scan(int64(len(value.data))); err != nil {
		return nil, err
	}
	root, err := decodeXMLVisit(value.data, budget.limits, func(_ xml.Token, node *xmlElement) error {
		if node == nil {
			return budget.step(1)
		}
		return budget.step(len(node.Attr) + 1)
	})
	if err != nil {
		return nil, err
	}
	return parseCompositionRelationshipRoot(source, root, budget.context)
}

// compositionRelationshipMarkup 编辑关系时仅输出有效记录，未修改时保留原文，编码沿用原部件
// 入参: value 原始关系XML，无原件时为空, records 输出关系, edited 是否修改关系或解析基址, budget 共享预算
// 返回: []byte 关系XML，未修改时借用原字节, error 容量、结构或取消错误
func compositionRelationshipMarkup(value packagePart, records []Relationship, edited bool, budget *compositionBudget) ([]byte, error) {
	if err := budget.step(len(records) + 1); err != nil {
		return nil, err
	}
	if !edited && value.data != nil {
		return value.data, nil
	}
	data, err := createdRelationshipMarkup(records, budget.limits, budget.context)
	if err != nil {
		return nil, err
	}
	if err := budget.scan(int64(len(data))); err != nil {
		return nil, err
	}
	if value.data == nil {
		return data, nil
	}
	maximum := min(budget.limits.MaxMetadataBytes, budget.limits.MaxPartBytes, budget.limits.MaxPackageBytes)
	return restoreXMLEncoding(value.data, data, maximum, budget.context)
}

// validateCompositionFonts 预检组合涉及字体面的嵌入许可及文档受限关系，登记需整文档保留的受限文档
// 入参: source 独立源快照, budget 多源共享的扫描、工作和取消预算
// 返回: *compositionFontReport 需整文档保留的文档键，失败为nil, error 许可、闭包、能力或预算错误
func validateCompositionFonts(source *compositionSource, budget *compositionBudget) (*compositionFontReport, error) {
	if source == nil || budget == nil || formatNamespace(source.format) == "" {
		return nil, fmt.Errorf("%w: composition font input", ErrInvalid)
	}
	if len(source.parts) > budget.limits.MaxPartCount {
		return nil, fmt.Errorf("%w: composition font snapshot part count", ErrLimit)
	}
	if len(source.pages) > budget.limits.MaxPageCount || len(source.documents) > budget.limits.MaxPageCount {
		return nil, fmt.Errorf("%w: composition font source index", ErrLimit)
	}
	if err := budget.step(len(source.parts)); err != nil {
		return nil, err
	}
	c := &compositionFontCheck{source: source, budget: budget, pkg: &packageReader{parts: make(map[string][]*zip.File), names: make(map[string]string), data: make(map[string][]byte), defaults: make(map[string]string), overrides: make(map[string]string), limits: budget.limits, warning: source.warning}, markup: make(map[string]*compositionFontMarkup), data: make(map[string][]byte), faces: make(map[fontCacheKey]*fontOS2Metrics), relations: make(map[string]map[string]bool)}
	selected := make(map[string]bool)
	pending := make(map[compositionFontPage]bool)
	for index, active := range source.selected {
		if err := budget.step(1); err != nil {
			return nil, err
		}
		if !active {
			continue
		}
		if index < 0 || index >= len(source.pages) {
			return nil, fmt.Errorf("%w: composition font page index", ErrInvalid)
		}
		part, err := c.part(source.pages[index].Part, fixedContentType("fixedpage"))
		if err != nil {
			return nil, err
		}
		selected[strings.ToLower(part.name)] = true
	}
	first := 0
	for _, document := range source.documents {
		if err := budget.step(1); err != nil {
			return nil, err
		}
		if len(document.Pages) > len(source.pages)-first {
			return nil, fmt.Errorf("%w: composition font document index", ErrInvalid)
		}
		for offset, page := range document.Pages {
			if err := budget.step(1); err != nil {
				return nil, err
			}
			if !strings.EqualFold(page.Part, source.pages[first+offset].Part) {
				return nil, fmt.Errorf("%w: composition font page owner index", ErrInvalid)
			}
			if source.selected[first+offset] {
				pending[compositionFontPage{strings.ToLower(document.Part), strings.ToLower(page.Part)}] = true
			}
		}
		first += len(document.Pages)
	}
	if first != len(source.pages) {
		return nil, fmt.Errorf("%w: incomplete composition font page index", ErrInvalid)
	}
	report := &compositionFontReport{restricted: make(map[string]bool)}
	owned := make(map[string]bool)
	auxiliaryOwned := make(map[string]bool)
	wholeDocuments := make(map[string]bool)
	auxiliaryDocuments := make(map[string]bool)
	for _, key := range slices.Sorted(maps.Keys(source.parts)) {
		if err := budget.step(1); err != nil {
			return nil, err
		}
		part := source.parts[key]
		if !strings.EqualFold(part.media, fixedContentType("fixeddocumentsequence")) || !source.retained[key] && !source.auxiliary[key] {
			continue
		}
		refs, err := c.parse(part, false)
		if err != nil {
			return nil, err
		}
		for _, name := range refs.documents {
			document, err := c.part(name, fixedContentType("fixeddocument"))
			if err != nil {
				return nil, err
			}
			wholeDocuments[strings.ToLower(document.name)] = true
			if source.auxiliary[key] {
				auxiliaryDocuments[strings.ToLower(document.name)] = true
			}
		}
	}
	for _, key := range slices.Sorted(maps.Keys(source.parts)) {
		if err := budget.step(1); err != nil {
			return nil, err
		}
		part := source.parts[key]
		if !strings.EqualFold(part.media, fixedContentType("fixeddocument")) {
			continue
		}
		part, err := c.part(part.name, fixedContentType("fixeddocument"))
		if err != nil {
			return nil, err
		}
		restricted, err := c.document(part)
		if err != nil {
			return nil, err
		}
		if len(restricted) != 0 {
			report.restricted[key] = true
		}
		whole := wholeDocuments[key] || source.retained[key] || source.auxiliary[key] || len(restricted) != 0
		refs, err := c.parse(part, whole)
		if err != nil {
			return nil, err
		}
		visited := make(map[string]bool)
		for _, name := range refs.pages {
			if err := budget.step(1); err != nil {
				return nil, err
			}
			pageKey := strings.ToLower(name)
			use := compositionFontPage{key, pageKey}
			if !whole && !pending[use] {
				continue
			}
			page, err := c.part(name, fixedContentType("fixedpage"))
			if err != nil {
				return nil, err
			}
			if err := c.page(page, restricted, visited); err != nil {
				return nil, &PartError{Part: part.name, Err: err}
			}
			owned[pageKey] = true
			delete(pending, use)
			if source.auxiliary[key] || auxiliaryDocuments[key] {
				auxiliaryOwned[pageKey] = true
			}
		}
	}
	for _, key := range slices.Sorted(maps.Keys(source.parts)) {
		if err := budget.step(1); err != nil {
			return nil, err
		}
		part := source.parts[key]
		if !strings.EqualFold(part.media, fixedContentType("fixedpage")) {
			continue
		}
		if selected[key] && !owned[key] {
			return nil, &PartError{Part: part.name, Err: fmt.Errorf("%w: selected page lacks document closure", ErrInvalid)}
		}
		if !source.auxiliary[key] || auxiliaryOwned[key] {
			if !source.retained[key] || owned[key] {
				continue
			}
		}
		if err := c.page(part, nil, make(map[string]bool)); err != nil {
			return nil, err
		}
	}
	if len(pending) != 0 {
		return nil, fmt.Errorf("%w: selected page lacks original document context", ErrInvalid)
	}
	if err := budget.step(0); err != nil {
		return nil, err
	}
	return report, nil
}

// newCompositionLinkIndex 建立原序列、文档和页面的地址范围，不读取字形或改变源标记
// 入参: source 独立源快照, budget 累计预算
// 返回: *compositionLinkIndex 原始地址索引，失败为nil, error 源结构、预算或取消错误
func newCompositionLinkIndex(source *compositionSource, budget *compositionBudget) (*compositionLinkIndex, error) {
	if source == nil || budget == nil {
		return nil, fmt.Errorf("%w: incomplete composition link source", ErrInvalid)
	}
	boundaries, err := newCompositionSourceIndex(source, budget)
	if err != nil {
		return nil, err
	}
	result := &compositionLinkIndex{source: source, scopes: make(map[string]compositionLinkScope), names: make(map[string]map[string]int), budget: budget}
	add := func(part string, scope compositionLinkScope) error {
		if err := budget.step(1); err != nil {
			return err
		}
		name, err := opcPartName(part)
		if err != nil {
			return err
		}
		key := strings.ToLower(name)
		if _, exists := result.scopes[key]; exists {
			return fmt.Errorf("%w: duplicate composition layout identity", ErrInvalid)
		}
		result.scopes[key] = scope
		return nil
	}
	if err := add(source.sequence, compositionLinkScope{kind: createdNavigationSequence, count: len(source.pages)}); err != nil {
		return nil, err
	}
	for index, document := range source.documents {
		if err := add(document.Part, compositionLinkScope{kind: createdNavigationDocument, first: boundaries.starts[index], count: len(document.Pages)}); err != nil {
			return nil, err
		}
		for position, page := range document.Pages {
			global := boundaries.starts[index] + position
			if !strings.EqualFold(page.Part, source.pages[global].Part) {
				return nil, fmt.Errorf("%w: inconsistent composition link index", ErrInvalid)
			}
			if err := add(page.Part, compositionLinkScope{kind: createdNavigationPage, first: global, count: 1}); err != nil {
				return nil, err
			}
		}
	}
	if err := budget.step(0); err != nil {
		return nil, err
	}
	return result, nil
}

// rewriteCompositionMarkup 改写固定布局和资源字典属性，保留已知兼容分支与原始编码，不修改源部件
// 入参: value 原部件, options 输出配置与共享预算
// 返回: []byte 独立的原编码结果，失败为nil, error XML、引用、支持范围、预算或取消错误
func rewriteCompositionMarkup(value packagePart, options compositionMarkupOptions) ([]byte, error) {
	if options.format != FormatXPS && options.format != FormatOpenXPS {
		return nil, fmt.Errorf("%w: composition markup options", ErrInvalid)
	}
	budget := options.budget
	if err := budget.step(1); err != nil {
		return nil, err
	}
	maximum := min(budget.limits.MaxPartBytes, budget.limits.MaxPackageBytes, int64(math.MaxInt))
	if int64(len(value.data)) > maximum {
		return nil, fmt.Errorf("%w: composition markup input size", ErrLimit)
	}
	for _, uri := range []string{value.name, options.destination, options.owner} {
		if err := budget.scan(int64(len(uri))); err != nil {
			return nil, err
		}
	}
	source, err := opcPartName(value.name)
	if err != nil {
		return nil, err
	}
	destination, err := opcPartName(options.destination)
	if err != nil {
		return nil, err
	}
	owner := options.owner
	if owner != "" {
		owner, err = opcPartName(owner)
		if err != nil {
			return nil, err
		}
	}
	local := ""
	for _, kind := range []struct{ media, root string }{
		{fixedContentType("fixedpage"), "FixedPage"},
		{fixedContentType("fixeddocument"), "FixedDocument"},
		{fixedContentType("fixeddocumentsequence"), "FixedDocumentSequence"},
		{resourceDictionaryContentType, "ResourceDictionary"},
	} {
		if strings.EqualFold(value.media, kind.media) {
			local = kind.root
			break
		}
	}
	if local == "" {
		return nil, fmt.Errorf("%w: composition markup content type %q", ErrUnsupported, value.media)
	}
	namespace := formatNamespace(options.format)
	var processed *xmlElement
	if compositionIndexRoot(value.media) != "" {
		index := options.index
		if index != nil && !index.matches(value, options.format) {
			return nil, fmt.Errorf("%w: composition index source mismatch", ErrInvalid)
		}
		if index == nil || budget.limits.MaxXMLNodes < index.limits.MaxXMLNodes || budget.limits.MaxXMLDepth < index.limits.MaxXMLDepth || budget.limits.MaxXMLBindings < index.limits.MaxXMLBindings {
			index, err = newCompositionIndex(value, options.format, budget)
			if err != nil {
				return nil, err
			}
		}
		if err := index.inspect(true, budget); err != nil {
			return nil, err
		}
		processed = index.active
	} else {
		if options.index != nil {
			return nil, fmt.Errorf("%w: composition index proof for non-index markup", ErrInvalid)
		}
		if err := budget.scan(int64(len(value.data))); err != nil {
			return nil, err
		}
		relaxStructure := budget.warning != nil || (options.source != nil && options.source.warning != nil)
		tracker := newResourceMarkupScopeTracker(options.format, options.format == FormatOpenXPS, budget.context).withRelaxStructure(relaxStructure)
		visit := func(token xml.Token, node *xmlElement) error {
			if err := budget.step(1); err != nil {
				return err
			}
			skip, scope, err := tracker.visit(token, node)
			if err != nil {
				return err
			}
			if _, start := token.(xml.StartElement); !start {
				return nil
			}
			if skip {
				return nil
			}
			if matchStructureNamespace(node.Name.Space, options.format, relaxStructure) || node.Name.Space == mcNamespace && !slices.Contains([]string{"AlternateContent", "Choice", "Fallback"}, node.Name.Local) {
				return fmt.Errorf("%w: composition markup element %s", ErrUnsupported, node.Name.Local)
			}
			if err := budget.step(len(node.Attr)); err != nil {
				return err
			}
			if options.format == FormatOpenXPS && node.Name.Space == openXPS3DNamespace {
				return nil
			}
			for _, attr := range node.Attr {
				if attr.Name.Space != "" && scope.ignorable[attr.Name.Space] {
					continue
				}
				if !compositionMarkupAttribute(node, attr, options.format) {
					return fmt.Errorf("%w: composition markup attribute {%s}%s", ErrUnsupported, attr.Name.Space, attr.Name.Local)
				}
			}
			return nil
		}
		var root *xmlElement
		if cached := options.source.cachedXML(value, budget.limits); cached != nil {
			root = cached
			err = visitXMLElementTree(cached, visit)
		} else {
			root, err = decodeXMLVisit(value.data, budget.limits, visit)
		}
		if err != nil {
			return nil, err
		}
		processed, err = preprocessXMLContext(root, compositionLayoutUnderstoodNamespaces(options.format), budget.context)
		if err != nil {
			return nil, err
		}
	}
	if processed.Name != (xml.Name{Space: namespace, Local: local}) {
		return nil, fmt.Errorf("%w: composition markup root", ErrInvalid)
	}
	aliases := make(map[string]string)
	resolve := func(uri string) (string, error) {
		if err := budget.step(1); err != nil {
			return "", err
		}
		if err := budget.scan(int64(len(uri))); err != nil {
			return "", err
		}
		part, err := resolvePart(source, uri)
		if err != nil {
			return "", err
		}
		key := strings.ToLower(part)
		if target, present := aliases[key]; present {
			return target, nil
		}
		if options.resource == nil {
			return "", fmt.Errorf("%w: missing composition resource callback", ErrInvalid)
		}
		target, err := options.resource(part)
		if err != nil {
			return "", err
		}
		if err := budget.scan(int64(len(target))); err != nil {
			return "", err
		}
		if int64(len(target)) > maximum {
			return "", fmt.Errorf("%w: composition resource mapping size", ErrLimit)
		}
		target, err = opcPartName(target)
		if err != nil {
			return "", err
		}
		aliases[key] = target
		return target, nil
	}
	collector := newCompositionNameCollector(options.format, options.source, budget)
	if err := budget.scan(int64(len(value.data))); err != nil {
		return nil, err
	}
	relaxRewrite := budget.warning != nil || (options.source != nil && options.source.warning != nil)
	var rewriteTracker *resourceMarkupScopeTracker
	if compositionIndexRoot(value.media) != "" {
		rewriteTracker = newResourceMarkupIgnoreTracker(options.format, options.format == FormatOpenXPS, budget.context).withRelaxStructure(relaxRewrite)
	} else {
		rewriteTracker = newResourceMarkupScopeTracker(options.format, options.format == FormatOpenXPS, budget.context).withRelaxStructure(relaxRewrite)
	}
	filter := func(token xml.Token, node *xmlElement) (bool, error) {
		skip, _, err := rewriteTracker.visit(token, node)
		return skip, err
	}
	rewriteAttr := func(node *xmlElement, attr xml.Attr) (string, bool, bool, error) {
		if err := budget.step(1); err != nil {
			return "", false, false, err
		}
		if err := budget.scan(int64(len(attr.Value))); err != nil {
			return "", false, false, err
		}
		isModel := options.format == FormatOpenXPS && node.Name.Space == openXPS3DNamespace
		if (node.Name.Space != namespace && !isModel) || attr.Name.Space != "" {
			return attr.Value, false, false, nil
		}
		if attr.Name.Local == "Name" && slices.Contains([]string{"FixedPage", "Canvas", "Path", "Glyphs"}, node.Name.Local) {
			name, err := collector.name(attr.Value, false)
			if err != nil || options.names == nil {
				return attr.Value, false, false, err
			}
			target, present := options.names[name]
			if !present {
				return "", false, false, fmt.Errorf("%w: composition Name mapping for %q", ErrInvalid, name)
			}
			normalized, err := collector.name(target, false)
			if err != nil || normalized != target {
				if err == nil {
					err = fmt.Errorf("%w: noncanonical composition Name mapping", ErrInvalid)
				}
				return "", false, false, err
			}
			return target, name != target, false, nil
		}
		if resourceIdentityAttribute(node, attr, options.format) {
			base := source
			if local == "ResourceDictionary" {
				base = owner
				if base == "" {
					if !linkExternal(structureURI(attr.Value)) {
						return "", false, false, fmt.Errorf("%w: composition dictionary navigation owner", ErrUnsupported)
					}
					base = source
				}
			}
			if options.navigationOptional != nil {
				target, changed, strip, err := options.navigationOptional(base, attr.Value)
				if err != nil {
					return "", false, false, err
				}
				if strip {
					return "", true, true, nil
				}
				if err := budget.scan(int64(len(target))); err != nil {
					return "", false, false, err
				}
				return target, changed, false, nil
			}
			if options.navigation == nil {
				return "", false, false, fmt.Errorf("%w: missing composition navigation callback", ErrInvalid)
			}
			target, changed, err := options.navigation(base, attr.Value)
			if err != nil {
				return "", false, false, err
			}
			if err := budget.scan(int64(len(target))); err != nil {
				return "", false, false, err
			}
			return target, changed, false, nil
		}
		if attr.Name.Local == "Source" && (node.Name.Local == "PageContent" || node.Name.Local == "DocumentReference") {
			if node.Name.Local == "PageContent" && local != "FixedDocument" || node.Name.Local == "DocumentReference" && local != "FixedDocumentSequence" {
				return "", false, false, fmt.Errorf("%w: composition layout reference outside its index", ErrUnsupported)
			}
			target, err := resolve(attr.Value)
			if err != nil {
				return "", false, false, err
			}
			original, err := resolvePart(destination, attr.Value)
			if err == nil && strings.EqualFold(original, target) {
				return attr.Value, false, false, nil
			}
			target, err = relativePart(destination, target)
			if err != nil {
				return "", false, false, err
			}
			if int64(len(target)) > maximum {
				return "", false, false, fmt.Errorf("%w: composition layout reference size", ErrLimit)
			}
			if err := budget.scan(int64(len(target))); err != nil {
				return "", false, false, err
			}
			return target, target != attr.Value, false, nil
		}
		references, err := resourceAttributeReferences(node, attr)
		if err != nil {
			return "", false, false, err
		}
		for _, reference := range references {
			if _, err := resolve(reference.uri); err != nil {
				return "", false, false, err
			}
		}
		if len(references) == 0 {
			return attr.Value, false, false, nil
		}
		target, changed, err := compositionResourceAttribute(source, destination, node, attr, aliases, budget, false)
		return target, changed, false, err
	}
	if options.navigationOptional == nil {
		return rewriteExtractMarkup(value.data, budget.limits, budget.context, filter, func(node *xmlElement, attr xml.Attr) (string, bool, error) {
			target, changed, _, err := rewriteAttr(node, attr)
			return target, changed, err
		})
	}
	return rewriteCompositionMarkupWithStrip(value.data, maximum, budget, filter, rewriteAttr)
}

// compositionMarkupAttribute 识别布局结构和资源属性，不把未知属性中的潜在引用当作普通文字
// 入参: node 所属元素, attribute 原属性, format 文档格式
// 返回: bool 是否已理解属性的引用语义
func compositionMarkupAttribute(node *xmlElement, attribute xml.Attr, format Format) bool {
	if dictionaryKnownAttribute(node, attribute, format) {
		return true
	}
	if node.Name.Space != formatNamespace(format) || attribute.Name.Space != "" {
		return false
	}
	switch node.Name.Local {
	case "FixedPage":
		return slices.Contains([]string{"Width", "Height", "ContentBox", "BleedBox", "Name"}, attribute.Name.Local)
	case "DocumentReference":
		return attribute.Name.Local == "Source"
	case "PageContent":
		return slices.Contains([]string{"Source", "Width", "Height"}, attribute.Name.Local)
	case "LinkTarget":
		return attribute.Name.Local == "Name"
	}
	return false
}

// newCompositionNames 协调同一输出文档中的元素名称，优先保留受保护原件再处理名称冲突
// 入参: plan 已建立页面身份和保护范围的组合规划
// 返回: *compositionNames 独立映射，失败为nil, error 名称、许可、预算或取消错误
func newCompositionNames(plan *compositionPlan) (*compositionNames, error) {
	if plan == nil || plan.budget == nil || formatNamespace(plan.format) == "" {
		return nil, fmt.Errorf("%w: incomplete composition name plan", ErrInvalid)
	}
	b := plan.budget
	if err := b.step(0); err != nil {
		return nil, err
	}
	if len(plan.pages) > b.limits.MaxPageCount {
		return nil, fmt.Errorf("%w: composition name page count", ErrLimit)
	}
	if err := b.step(len(plan.pages)); err != nil {
		return nil, err
	}
	result := &compositionNames{pages: make([]map[string]string, len(plan.pages)), droppedTargets: make([]map[string]bool, len(plan.pages)), budget: b}
	pages := make([]compositionNamePage, len(plan.pages))
	visualNames := make([]map[string]bool, len(plan.pages))
	pageOwners := make([]int, len(plan.pages))
	pageCache := make(map[compositionPartKey]map[string]bool)
	visualCache := make(map[compositionPartKey]map[string]bool)
	documentCache := make(map[compositionPartKey]map[string]map[string]bool)
	for index, instance := range plan.pages {
		if err := b.step(1); err != nil {
			return nil, err
		}
		if instance.source < 0 || instance.source >= len(plan.sources) || plan.sources[instance.source] == nil || instance.document < 0 || instance.document >= len(plan.documents) {
			return nil, fmt.Errorf("%w: composition name page identity", ErrInvalid)
		}
		source := plan.sources[instance.source]
		if instance.index < 0 || instance.index >= len(source.pages) || formatNamespace(source.format) == "" || instance.source >= len(plan.indices) || plan.indices[instance.source] == nil {
			return nil, fmt.Errorf("%w: composition name source identity", ErrInvalid)
		}
		owner, _, err := plan.documentPage(instance.source, instance.index)
		if err != nil {
			return nil, err
		}
		pageOwners[index] = owner
		original := source.pages[instance.index]
		output := plan.documents[instance.document]
		sameDialect := source.sourceFormat == FormatUnknown || source.sourceFormat == plan.format
		retain := output.complete && output.source == instance.source && output.original == owner && source.format == plan.format && sameDialect
		pageKey := compositionPartKey{source: instance.source, part: strings.ToLower(original.Part), page: instance.index, document: -1}
		if retain {
			pageKey.document = owner
		}
		names, exists := pageCache[pageKey]
		if !exists {
			collector := newCompositionNameCollector(source.format, source, b)
			collector.retain = retain
			documentKey := compositionPartKey{source: instance.source, part: strings.ToLower(source.documents[owner].Part), document: -1, page: -1}
			if !collector.retain {
				documentKey.page = 0
			}
			targets, exists := documentCache[documentKey]
			if !exists {
				part, exists := source.parts[documentKey.part]
				if !exists {
					return nil, fmt.Errorf("%w: composition name document is absent", ErrInvalid)
				}
				targets, err = collector.document(part)
				if err != nil {
					return nil, &PartError{Part: part.name, Err: err}
				}
				documentCache[documentKey] = targets
			}
			part, exists := source.parts[strings.ToLower(original.Part)]
			if !exists {
				return nil, fmt.Errorf("%w: composition name page is absent", ErrInvalid)
			}
			pageOnly, err := collector.page(part)
			if err != nil {
				return nil, &PartError{Part: part.name, Err: err}
			}
			visualCache[pageKey] = pageOnly
			names = maps.Clone(pageOnly)
			for name := range targets[strings.ToLower(original.Part)] {
				if err := b.step(1); err != nil {
					return nil, err
				}
				names[name] = true
			}
			for _, name := range original.LinkTargets {
				value, err := collector.name(name, true)
				if err != nil {
					return nil, err
				}
				names[value] = true
			}
			pageCache[pageKey] = names
		}
		visualNames[index] = visualCache[pageKey]
		fixed := false
		for _, part := range []string{original.Part, source.documents[owner].Part, source.sequence} {
			if err := b.step(1); err != nil {
				return nil, err
			}
			_, protected := plan.fixed[compositionPartKey{source: instance.source, part: strings.ToLower(part), document: -1, page: -1}]
			fixed = fixed || protected
		}
		pages[index] = compositionNamePage{names: maps.Clone(names), fixed: fixed}
	}
	visited := make([]bool, len(plan.pages))
	for document, instance := range plan.documents {
		preserve := false
		if instance.complete && instance.source >= 0 && instance.source < len(plan.sources) && instance.original >= 0 && instance.original < len(plan.sources[instance.source].documents) {
			source := plan.sources[instance.source]
			part := strings.ToLower(source.documents[instance.original].Part)
			_, preserve = plan.fixed[compositionPartKey{source: instance.source, part: part, document: -1, page: -1}]
			preserve = preserve || source.retained[part]
			sameDialect := source.sourceFormat == FormatUnknown || source.sourceFormat == plan.format
			preserve = preserve && source.format == plan.format && sameDialect
		}
		if plan.format == FormatXPS {
			type originTargetKey struct {
				source   int
				origDoc  int
				targetID string
			}
			firstOrigPage := make(map[originTargetKey]int)
			for _, page := range instance.pages {
				pi := plan.pages[page]
				src := plan.sources[pi.source]
				if src.sourceFormat != FormatOpenXPS {
					continue
				}
				for _, targetName := range pi.reference.LinkTargets {
					k := originTargetKey{source: pi.source, origDoc: pageOwners[page], targetID: targetName}
					if prev, ok := firstOrigPage[k]; !ok || pi.index < prev {
						firstOrigPage[k] = pi.index
					}
				}
			}
			for _, page := range instance.pages {
				pi := plan.pages[page]
				src := plan.sources[pi.source]
				if src.sourceFormat != FormatOpenXPS {
					continue
				}
				for _, targetName := range pi.reference.LinkTargets {
					k := originTargetKey{source: pi.source, origDoc: pageOwners[page], targetID: targetName}
					if minIdx, ok := firstOrigPage[k]; ok && pi.index > minIdx {
						if result.droppedTargets[page] == nil {
							result.droppedTargets[page] = make(map[string]bool)
						}
						result.droppedTargets[page][targetName] = true
						if !visualNames[page][targetName] {
							delete(pages[page].names, targetName)
						}
					}
				}
			}
		}
		if err := result.document(plan.format, document, instance.pages, pages, plan.pages, visited, preserve); err != nil {
			return nil, err
		}
	}
	for _, present := range visited {
		if !present {
			return nil, fmt.Errorf("%w: unassigned composition name page", ErrInvalid)
		}
	}
	if err := b.step(0); err != nil {
		return nil, err
	}
	return result, nil
}

// newCompositionNameCollector 建立仅理解固定布局和MCE名称语义的收集器
// 入参: format 源格式, source 可选源快照, budget 共享预算
// 返回: compositionNameCollector 名称收集器
func newCompositionNameCollector(format Format, source *compositionSource, budget *compositionBudget) compositionNameCollector {
	namespace := formatNamespace(format)
	understood := map[string]bool{namespace: true, namespace + "/resourcedictionary-key": true, mcNamespace: true, xmlNamespace: true}
	for _, uri := range structureNamespaces(format, budget.warning != nil || (source != nil && source.warning != nil)) {
		understood[uri] = true
	}
	if format == FormatOpenXPS {
		understood[openXPS3DNamespace] = true
	}
	return compositionNameCollector{budget: budget, source: source, format: format, retain: true, mce: compatibilityProcessor{understood: understood, context: budget.context}}
}

// newCompositionNavigation 独立保存名称映射与跨方言去重表并构造输出地址索引，尚未写出的资源仅登记地址身份
// 入参: plan 输出规划, names 各页面实例的原名称到输出名称映射, dropped 各页面因跨方言同源去重移除的原LinkTarget集合
// 返回: *compositionNavigation 地址改写器，失败为nil, error 名称、索引、预算或取消错误
func newCompositionNavigation(plan *compositionPlan, names []map[string]string, dropped []map[string]bool) (*compositionNavigation, error) {
	if len(names) != len(plan.pages) {
		return nil, fmt.Errorf("%w: incomplete composition navigation names", ErrInvalid)
	}
	if err := plan.budget.step(len(names) + len(plan.sources)); err != nil {
		return nil, err
	}
	c := &compositionNavigation{plan: plan, pages: make([]map[string]string, len(names)), sources: make([]*compositionLinkIndex, len(plan.sources))}
	output := &compositionSource{format: plan.format, sequence: plan.sequence, documents: make([]Document, len(plan.documents)), pages: make([]PageReference, len(plan.pages)), parts: make(map[string]packagePart)}
	for i, mapping := range names {
		if err := plan.budget.step(len(mapping)); err != nil {
			return nil, err
		}
		c.pages[i] = make(map[string]string, len(mapping))
		for original, target := range mapping {
			if err := plan.budget.scan(int64(len(original)) + int64(len(target))); err != nil {
				return nil, err
			}
			if !fixedNamePattern(original) || !fixedNamePattern(target) || plan.format == FormatXPS && !xmlNCName(target) {
				return nil, fmt.Errorf("%w: composition navigation name", ErrInvalid)
			}
			c.pages[i][original] = target
		}
		page := plan.pages[i].reference
		mappedTargets := make([]string, 0, len(page.LinkTargets))
		seenTargets := make(map[string]bool, len(page.LinkTargets))
		for _, name := range plan.pages[i].reference.LinkTargets {
			if err := plan.budget.step(1); err != nil {
				return nil, err
			}
			if i < len(dropped) && dropped[i][name] {
				continue
			}
			target, exists := c.pages[i][name]
			if !exists {
				return nil, fmt.Errorf("%w: missing composition advertised name", ErrInvalid)
			}
			if !seenTargets[target] {
				seenTargets[target] = true
				mappedTargets = append(mappedTargets, target)
			}
		}
		page.LinkTargets = mappedTargets
		output.pages[i] = page
	}
	for i, document := range plan.documents {
		if err := plan.budget.step(len(document.pages) + 1); err != nil {
			return nil, err
		}
		output.documents[i] = Document{Part: document.part, Pages: make([]PageReference, len(document.pages))}
		for j, page := range document.pages {
			output.documents[i].Pages[j] = output.pages[page]
		}
	}
	var err error
	c.output, err = newCompositionLinkIndex(output, plan.budget)
	if err != nil {
		return nil, err
	}
	for i, source := range plan.sources {
		if plan.indices[i] == nil {
			continue
		}
		c.sources[i], err = newCompositionLinkIndex(source, plan.budget)
		if err != nil {
			return nil, err
		}
	}
	if err := plan.budget.step(0); err != nil {
		return nil, err
	}
	return c, nil
}

// compositionNavigationFragment 在转义合法名称前检查精确字节数，避免URI扩展超过输出预算
// 入参: name 已校验的固定布局名称, budget 累计预算
// 返回: string 已转义片段, error 字节预算或取消错误
func compositionNavigationFragment(name string, budget *compositionBudget) (string, error) {
	if err := budget.scan(int64(len(name))); err != nil {
		return "", err
	}
	maximum := min(budget.limits.MaxPartBytes, budget.limits.MaxPackageBytes, int64(math.MaxInt))
	var size int64
	for i := range len(name) {
		count := int64(1)
		if !opcUnreserved(name[i]) {
			count = 3
		}
		if count > maximum-size {
			return "", fmt.Errorf("%w: composition navigation fragment size", ErrLimit)
		}
		size += count
	}
	if err := budget.scan(size); err != nil {
		return "", err
	}
	result := url.PathEscape(name)
	if err := budget.step(0); err != nil {
		return "", err
	}
	return result, nil
}

// rewriteCompositionPrintResources 按原模型路径改写标准票据与能力文档的包内资源URI，保留其余原文与原编码
// 入参: part 原部件, mapping 原小写规范部件名到目标规范包根URI的映射, budget 共享累计预算
// 返回: []byte 独立结果，失败为nil, bool 是否修改, error 格式、映射、资源或取消错误
func rewriteCompositionPrintResources(part packagePart, mapping map[string]string, budget *compositionBudget) ([]byte, bool, error) {
	if budget == nil {
		return nil, false, fmt.Errorf("%w: missing composition budget", ErrInvalid)
	}
	if err := budget.step(0); err != nil {
		return nil, false, err
	}
	known, capabilities := printResourceMedia(part.media)
	if !known {
		return nil, false, fmt.Errorf("%w: opaque print document media", ErrUnsupported)
	}
	maximum := min(budget.limits.MaxMetadataBytes, budget.limits.MaxPartBytes, budget.limits.MaxPackageBytes, int64(math.MaxInt))
	if int64(len(part.data)) > maximum {
		return nil, false, fmt.Errorf("%w: print resource rewrite input", ErrLimit)
	}
	if err := budget.scan(int64(len(part.data))); err != nil {
		return nil, false, err
	}
	text := make(map[*xmlElement][]compositionPrintText)
	var version uint32
	root, err := decodeXMLVisitSpan(part.data, budget.limits, func(token xml.Token, node *xmlElement, start, end int64) error {
		if err := budget.step(1); err != nil {
			return err
		}
		switch token.(type) {
		case xml.StartElement:
			if version == 0 {
				if node.Name.Space == printFramework2NS {
					version = 2
				} else if node.Name.Space == printFrameworkNS {
					version = 1
				}
			}
			return compositionPrintRepresentable(node, version, capabilities)
		case xml.CharData:
			if node != nil && compositionPrintValueNode(node, version) {
				text[node] = append(text[node], compositionPrintText{start: int(start), end: int(end)})
			}
		}
		return nil
	})
	if err != nil {
		return nil, false, err
	}
	options, err := printSettingsOptions(budget.context, &PrintSettingsOptions{Limits: budget.limits})
	if err != nil {
		return nil, false, err
	}
	model, err := parsePrintDocument(root, options, capabilities)
	if err != nil {
		return nil, false, err
	}
	references, err := collectPrintResourceReferences(budget.context, printResourceDocument{model: model, capabilities: capabilities, part: part.name}, &options.PrintSettingsOptions)
	if err != nil {
		return nil, false, err
	}
	targets := make(map[*xmlElement]string)
	var changes []xmlValueReplacement
	intermediate := maximum
	if encoding, _ := xmlInputEncoding(part.data); encoding != "utf-8" {
		intermediate += min(maximum/2, int64(math.MaxInt)-maximum)
	}
	var replacementBytes int64
	for _, reference := range references {
		if err := budget.step(1 + len(reference.path)); err != nil {
			return nil, false, err
		}
		if err := budget.scan(int64(len(reference.uri))); err != nil {
			return nil, false, err
		}
		target, exists := mapping[strings.ToLower(reference.uri)]
		if !exists {
			return nil, false, fmt.Errorf("%w: missing print resource mapping for %s", ErrUnsupported, reference.uri)
		}
		if int64(len(target)) > maximum {
			return nil, false, fmt.Errorf("%w: print resource target length", ErrLimit)
		}
		if err := budget.scan(int64(len(target))); err != nil {
			return nil, false, err
		}
		canonical, err := opcPartName(target)
		if err != nil {
			return nil, false, err
		}
		if canonical != target {
			return nil, false, fmt.Errorf("%w: noncanonical print resource target", ErrInvalid)
		}
		node, err := resolveCompositionPrintValueNode(root, reference.path, version, capabilities)
		if err != nil {
			return nil, false, err
		}
		originalURI, originalError := opcPartName(node.Text)
		if !compositionPrintValueNode(node, version) || originalError != nil || originalURI != reference.uri {
			return nil, false, fmt.Errorf("%w: print resource rewrite value", ErrInvalid)
		}
		if previous, exists := targets[node]; exists {
			if previous != target {
				return nil, false, fmt.Errorf("%w: conflicting print resource mappings", ErrInvalid)
			}
			continue
		}
		targets[node] = target
		if reference.uri == target {
			continue
		}
		spans := text[node]
		if len(spans) == 0 {
			return nil, false, fmt.Errorf("%w: print resource text range", ErrUnsupported)
		}
		escaped := xmlRewriteBuffer{maximum: intermediate - replacementBytes, context: budget.context}
		if err := xml.EscapeText(&escaped, []byte(target)); err != nil {
			return nil, false, err
		}
		replacementBytes += int64(escaped.Len())
		for i, span := range spans {
			if err := budget.step(1); err != nil {
				return nil, false, err
			}
			change := xmlValueReplacement{start: span.start, end: span.end}
			if i == 0 {
				change.data = escaped.Bytes()
			}
			changes = append(changes, change)
		}
	}
	if len(changes) == 0 {
		if err := budget.scan(int64(len(part.data))); err != nil {
			return nil, false, err
		}
		output := bytes.Clone(part.data)
		if err := budget.step(0); err != nil {
			return nil, false, err
		}
		return output, false, nil
	}
	return compositionPrintReplace(part.data, changes, maximum, intermediate, budget)
}

// compositionPrintValueNode 判断XML节点是否为标准v1显式Value或v2可承载内联文本值的属性与参数节点
// 入参: node 已展开名称的节点, version 框架版本号
// 返回: bool 是否可承载标准打印资源URI文本
func compositionPrintValueNode(node *xmlElement, version uint32) bool {
	if version != 2 {
		return printSettingKind(node.Name) == PrintSettingValue
	}
	kind, psf2, err := printSettingKindForVersion(node, version)
	return err == nil && psf2 && (kind == PrintSettingProperty || kind == PrintSettingScoredProperty || kind == PrintSettingParameterInit)
}

// resolveCompositionPrintValueNode 将模型路径映射回原始打印XML节点，补偿PSF2的selectiontype与内联文本合成子节点偏移
// 入参: root 原始打印XML根, path 模型子元素索引路径, version 框架版本号, capabilities 是否为能力文档
// 返回: *xmlElement 原始XML值节点, error 路径越界或结构不匹配错误
func resolveCompositionPrintValueNode(root *xmlElement, path []int, version uint32, capabilities bool) (*xmlElement, error) {
	node := root
	for step, idx := range path {
		if step == 0 {
			if idx < 0 || idx >= len(node.Children) {
				return nil, fmt.Errorf("%w: print resource rewrite path", ErrInvalid)
			}
			node = node.Children[idx]
			continue
		}
		kind, psf2, err := printSettingKindForVersion(node, version)
		if err != nil {
			return nil, err
		}
		synthetic := 0
		if psf2 {
			if capabilities && kind == PrintSettingFeature {
				if _, hasSel := node.attributeNS(printFramework2NS, "selectiontype"); hasSel {
					if idx == 0 {
						return nil, fmt.Errorf("%w: print resource rewrite path", ErrInvalid)
					}
					synthetic++
				}
			}
			inlineCapable := kind == PrintSettingProperty || kind == PrintSettingScoredProperty || kind == PrintSettingParameterInit
			_, hasXSIType := node.attributeNS(xsiNamespace, "type")
			if inlineCapable && (len(node.Children) == 0 || hasXSIType || !xmlWhitespace(node.Text)) {
				if idx == synthetic {
					if step == len(path)-1 {
						return node, nil
					}
					return nil, fmt.Errorf("%w: print resource rewrite path", ErrInvalid)
				}
				synthetic++
			}
		}
		xmlIdx := idx - synthetic
		if xmlIdx < 0 || xmlIdx >= len(node.Children) {
			return nil, fmt.Errorf("%w: print resource rewrite path", ErrInvalid)
		}
		node = node.Children[xmlIdx]
	}
	return node, nil
}

// compositionPrintRepresentable 校验打印文档节点是否可由标准Print Schema v1或v2模型表示，拒绝未知XML扩展与属性
// 入参: node 已展开名称的节点, version 框架版本号, capabilities 是否为能力文档
// 返回: error 未支持的元素、属性或非法psftype错误
func compositionPrintRepresentable(node *xmlElement, version uint32, capabilities bool) error {
	expectedRootNS := printFrameworkNS
	if version == 2 {
		expectedRootNS = printFramework2NS
	}
	if node.Name.Space == expectedRootNS && (node.Name.Local == "PrintTicket" || node.Name.Local == "PrintCapabilities") {
		for _, attribute := range node.Attr {
			if attribute.Name.Space == xmlnsNamespace || attribute.Name == (xml.Name{Local: "xmlns"}) {
				continue
			}
			if attribute.Name.Space != "" || attribute.Name.Local != "version" {
				return fmt.Errorf("%w: print resource XML attribute {%s}%s", ErrUnsupported, attribute.Name.Space, attribute.Name.Local)
			}
		}
		return nil
	}
	if version == 0 {
		return fmt.Errorf("%w: print resource XML extension {%s}%s", ErrUnsupported, node.Name.Space, node.Name.Local)
	}
	kind, psf2, err := printSettingKindForVersion(node, version)
	if err != nil {
		return err
	}
	if kind == PrintSettingUnknown {
		return fmt.Errorf("%w: print resource XML extension {%s}%s", ErrUnsupported, node.Name.Space, node.Name.Local)
	}
	inlineCapable := psf2 && (kind == PrintSettingProperty || kind == PrintSettingScoredProperty || kind == PrintSettingParameterInit)
	for _, attribute := range node.Attr {
		if attribute.Name.Space == xmlnsNamespace || attribute.Name == (xml.Name{Local: "xmlns"}) {
			continue
		}
		allowed := false
		if psf2 {
			switch {
			case attribute.Name == (xml.Name{Space: printFramework2NS, Local: "psftype"}):
				allowed = true
			case inlineCapable && attribute.Name == (xml.Name{Space: xsiNamespace, Local: "type"}):
				allowed = true
			case capabilities && kind == PrintSettingOption && attribute.Name == (xml.Name{Space: printFramework2NS, Local: "default"}):
				allowed = true
			case capabilities && kind == PrintSettingOption && (attribute.Name == (xml.Name{Local: "constrained"}) || attribute.Name == (xml.Name{Space: printFramework2NS, Local: "constrained"})):
				allowed = true
			case capabilities && kind == PrintSettingFeature && attribute.Name == (xml.Name{Space: printFramework2NS, Local: "selectiontype"}):
				allowed = true
			}
		} else {
			allowed = kind == PrintSettingValue && attribute.Name == (xml.Name{Space: xsiNamespace, Local: "type"})
			if attribute.Name.Space == "" {
				if kind != PrintSettingValue {
					allowed = attribute.Name.Local == "name" || capabilities && kind == PrintSettingOption && attribute.Name.Local == "constrained"
				}
			}
		}
		if !allowed {
			return fmt.Errorf("%w: print resource XML attribute {%s}%s", ErrUnsupported, attribute.Name.Space, attribute.Name.Local)
		}
	}
	return nil
}

// compositionPrintReplace 按互不重叠的字符范围替换数据并恢复原编码
// 入参: original 原数据, changes UTF-8范围及替换值, maximum 原编码上限, intermediate UTF-8上限, budget 共享预算
// 返回: []byte 独立结果，失败为nil, bool 是否修改, error 范围、编码、资源或取消错误
func compositionPrintReplace(original []byte, changes []xmlValueReplacement, maximum, intermediate int64, budget *compositionBudget) ([]byte, bool, error) {
	if err := budget.scan(int64(len(original))); err != nil {
		return nil, false, err
	}
	input, err := xmlUTF8(original)
	if err != nil {
		return nil, false, err
	}
	output, err := applyCompositionXMLSpans(original, input, changes, maximum, intermediate, true, budget)
	if err != nil {
		return nil, false, err
	}
	return output, true, nil
}

// compositionProtection 从受限文档根扫描原始布局、关系及标准票据，返回须保持原身份和原文的部件集合
// 入参: source 独立源快照, budget 共享工作及扫描预算
// 返回: map[string]bool 原URI、媒体类型及原文的保护集合，失败为nil, error 缺失依赖、未支持语义、预算或取消错误
func compositionProtection(source *compositionSource, budget *compositionBudget) (map[string]bool, error) {
	if source == nil || budget == nil || formatNamespace(source.format) == "" {
		return nil, fmt.Errorf("%w: composition protection input", ErrInvalid)
	}
	if err := budget.step(len(source.restricted)); err != nil {
		return nil, err
	}
	g := &compositionProtectionGraph{source: source, budget: budget, parts: make(map[string]bool), roots: make(map[string]bool)}
	for _, key := range slices.Sorted(maps.Keys(source.restricted)) {
		if !source.restricted[key] {
			continue
		}
		if err := g.add(key, fixedContentType("fixeddocument")); err != nil {
			return nil, err
		}
		g.roots[strings.ToLower(key)] = false
	}
	for index := 0; index < len(g.queue); index++ {
		part := source.parts[g.queue[index]]
		if err := g.markup(part); err != nil {
			return nil, &PartError{Part: part.name, Err: err}
		}
		if err := g.relationships(part); err != nil {
			return nil, err
		}
	}
	for root, found := range g.roots {
		if err := budget.step(1); err != nil {
			return nil, err
		}
		if !found {
			return nil, &PartError{Part: root, Err: fmt.Errorf("%w: protection root lacks original restricted font relationship", ErrInvalid)}
		}
	}
	if err := budget.step(0); err != nil {
		return nil, err
	}
	return g.parts, nil
}

// compositionResourceAttribute 将资源引用绑定到输出位置，格式转换时统一采用部件相对路径
// 入参: source 原定义部件, destination 输出定义部件, node 所属元素, attribute 原属性, aliases 资源映射，转换时nil表示原身份, budget 累计预算, convert 是否转换引用形式
// 返回: string 输出属性值, bool 是否改变, error 引用、映射、预算或取消错误
func compositionResourceAttribute(source, destination string, node *xmlElement, attribute xml.Attr, aliases map[string]string, budget *compositionBudget, convert bool) (string, bool, error) {
	if err := budget.step(1); err != nil {
		return "", false, err
	}
	maximum := min(budget.limits.MaxPartBytes, budget.limits.MaxPackageBytes, int64(math.MaxInt))
	if int64(len(attribute.Value)) > maximum {
		return "", false, fmt.Errorf("%w: composition resource attribute size", ErrLimit)
	}
	for _, value := range []string{source, destination, attribute.Value} {
		if err := budget.scan(int64(len(value))); err != nil {
			return "", false, err
		}
	}
	var err error
	source, err = opcPartName(source)
	if err != nil {
		return "", false, err
	}
	destination, err = opcPartName(destination)
	if err != nil {
		return "", false, err
	}
	references, err := resourceAttributeReferences(node, attribute)
	if err != nil {
		return "", false, err
	}
	targets := make([]string, len(references))
	var removed, replacements int64
	changed := false
	for i, reference := range references {
		if err := budget.step(1); err != nil {
			return "", false, err
		}
		part, err := resolvePart(source, reference.uri)
		if err != nil {
			return "", false, err
		}
		target, exists := aliases[strings.ToLower(part)]
		if convert && aliases == nil {
			target, exists = part, true
		}
		if !exists {
			return "", false, fmt.Errorf("%w: composition resource mapping for %s", ErrInvalid, part)
		}
		if err := budget.scan(int64(len(target))); err != nil {
			return "", false, err
		}
		target, err = opcPartName(target)
		if err != nil {
			return "", false, err
		}
		resolved, err := resolvePart(destination, reference.uri)
		if !convert && err == nil && strings.EqualFold(resolved, target) {
			continue
		}
		target, err = relativePart(destination, target)
		if err != nil {
			return "", false, err
		}
		if target == reference.uri {
			continue
		}
		if int64(len(target)) > maximum-replacements {
			return "", false, fmt.Errorf("%w: composition resource replacement size", ErrLimit)
		}
		if err := budget.scan(int64(len(target))); err != nil {
			return "", false, err
		}
		removed += int64(reference.end - reference.start)
		replacements += int64(len(target))
		targets[i], changed = target, true
	}
	size := int64(len(attribute.Value)) - removed
	if replacements > maximum-size {
		return "", false, fmt.Errorf("%w: composition resource replacement size", ErrLimit)
	}
	size += replacements
	if err := budget.step(0); err != nil {
		return "", false, err
	}
	if !changed {
		return attribute.Value, false, nil
	}
	var output strings.Builder
	output.Grow(int(size))
	position := 0
	for i, target := range targets {
		if target == "" {
			continue
		}
		output.WriteString(attribute.Value[position:references[i].start])
		output.WriteString(target)
		position = references[i].end
	}
	output.WriteString(attribute.Value[position:])
	return output.String(), true, nil
}

// compositionLayoutUnderstoodNamespaces 返回固定布局及资源字典在指定方言下的标准理解命名空间列表
// 入参: format 文档方言
// 返回: []string 理解的命名空间列表
func compositionLayoutUnderstoodNamespaces(format Format) []string {
	namespace := formatNamespace(format)
	if format == FormatOpenXPS {
		return []string{namespace, namespace + "/resourcedictionary-key", openXPS3DNamespace}
	}
	return []string{namespace, namespace + "/resourcedictionary-key"}
}

// visitXMLElementTree 按StartElement、CharData、EndElement顺序遍历已解析只读XML树，复现decodeXMLVisit回调事件
// 入参: root 只读元素树根, visit 词元级回调
// 返回: error 回调返回的首个错误
func visitXMLElementTree(root *xmlElement, visit func(xml.Token, *xmlElement) error) error {
	if root == nil {
		return nil
	}
	if err := visit(xml.StartElement{Name: root.Name, Attr: root.Attr}, root); err != nil {
		return err
	}
	if root.Text != "" {
		if err := visit(xml.CharData(root.Text), root); err != nil {
			return err
		}
	}
	for _, child := range root.Children {
		if err := visitXMLElementTree(child, visit); err != nil {
			return err
		}
	}
	return visit(xml.EndElement{Name: root.Name}, root)
}

// collectCompositionMCEIdentifiers 在分支感知MCE作用域下收集宿主标识，未选分支不评估MustUnderstand或未知扩展，仅检查互斥与同分支重复
// 入参: node 原始XML节点, cfg 收集器规则与提取回调, resource 是否位于资源字典内, unselected 是否位于未选分支内, seen 当前并存标识集合, inherited 祖先MCE作用域
// 返回: error 重复声明、结构、兼容、预算或取消错误
func collectCompositionMCEIdentifiers(node *xmlElement, cfg compositionMCEIdentifierConfig, resource, unselected bool, seen map[string]bool, inherited compatibilityScope) error {
	if err := cfg.budget.step(1); err != nil {
		return err
	}
	if unselected {
		scope, err := cfg.processor.rulesChecked(node, inherited, false)
		if err != nil {
			scope = inherited
		}
		if !cfg.processor.understood[node.Name.Space] {
			if scope.ignorable[node.Name.Space] && !scope.processes(node.Name) {
				return nil
			}
			for _, child := range node.Children {
				if err := collectCompositionMCEIdentifiers(child, cfg, resource, true, seen, scope); err != nil {
					return err
				}
			}
			return nil
		}
		if node.Name.Space == mcNamespace && node.Name.Local == "AlternateContent" {
			union := make(map[string]bool)
			var visitBranches func(*xmlElement, compatibilityScope) error
			visitBranches = func(parent *xmlElement, parentScope compatibilityScope) error {
				for _, child := range parent.Children {
					childScope, scopeErr := cfg.processor.rulesChecked(child, parentScope, false)
					if scopeErr != nil {
						childScope = parentScope
					}
					if child.Name.Space == mcNamespace && (child.Name.Local == "Choice" || child.Name.Local == "Fallback") {
						local := make(map[string]bool)
						for _, grand := range child.Children {
							if err := collectCompositionMCEIdentifiers(grand, cfg, resource, true, local, childScope); err != nil {
								return err
							}
						}
						for id := range local {
							if err := cfg.budget.step(1); err != nil {
								return err
							}
							union[id] = true
						}
						continue
					}
					if !cfg.processor.understood[child.Name.Space] && childScope.ignorable[child.Name.Space] && !childScope.processes(child.Name) {
						continue
					}
					if err := visitBranches(child, childScope); err != nil {
						return err
					}
				}
				return nil
			}
			if err := visitBranches(node, scope); err != nil {
				return err
			}
			for id := range union {
				if err := cfg.budget.step(1); err != nil {
					return err
				}
				if seen[id] {
					return fmt.Errorf("%w: %s %q", ErrInvalid, cfg.duplicate, id)
				}
				seen[id] = true
			}
			return nil
		}
		if id, present, err := cfg.extract(node, resource); err != nil {
			return err
		} else if present {
			if seen[id] {
				return fmt.Errorf("%w: %s %q", ErrInvalid, cfg.duplicate, id)
			}
			seen[id] = true
		}
		if cfg.isResource != nil && cfg.isResource(node) {
			resource = true
		}
		for _, child := range node.Children {
			if err := collectCompositionMCEIdentifiers(child, cfg, resource, true, seen, scope); err != nil {
				return err
			}
		}
		return nil
	}
	scope, err := cfg.processor.rulesChecked(node, inherited, true)
	if err != nil {
		return err
	}
	control := node.Name.Space == mcNamespace && node.Name.Local == "AlternateContent"
	if err := cfg.processor.validateAttributes(node, scope, control); err != nil {
		return err
	}
	if !cfg.processor.understood[node.Name.Space] {
		if !scope.ignorable[node.Name.Space] {
			return fmt.Errorf("%w: %s %q", ErrUnsupported, cfg.unknownNS, node.Name.Space)
		}
		if !scope.processes(node.Name) {
			return nil
		}
		if err := compatibilityNoXMLContext(node); err != nil {
			return err
		}
		for _, child := range node.Children {
			if err := collectCompositionMCEIdentifiers(child, cfg, resource, false, seen, scope); err != nil {
				return err
			}
		}
		return nil
	}
	if node.Name.Space == mcNamespace {
		if node.Name.Local == "AlternateContent" {
			if len(compatibilityWords(node.Text)) != 0 {
				return fmt.Errorf("%w: %s", ErrInvalid, cfg.altText)
			}
			var selection compatibilitySelection
			for _, child := range node.Children {
				if err := cfg.processor.alternative(child, scope, &selection); err != nil {
					return err
				}
			}
			if selection.choices == 0 {
				return fmt.Errorf("%w: %s", ErrInvalid, cfg.needChoice)
			}
			union := make(map[string]bool)
			var visitBranches func(*xmlElement, compatibilityScope) error
			visitBranches = func(parent *xmlElement, parentScope compatibilityScope) error {
				for _, child := range parent.Children {
					if child.Name.Space == mcNamespace && (child.Name.Local == "Choice" || child.Name.Local == "Fallback") {
						local := make(map[string]bool)
						if child == selection.selected {
							for _, grand := range child.Children {
								if err := collectCompositionMCEIdentifiers(grand, cfg, resource, false, local, selection.scope); err != nil {
									return err
								}
							}
						} else {
							branchScope, scopeErr := cfg.processor.rulesChecked(child, parentScope, false)
							if scopeErr != nil {
								branchScope = parentScope
							}
							for _, grand := range child.Children {
								if err := collectCompositionMCEIdentifiers(grand, cfg, resource, true, local, branchScope); err != nil {
									return err
								}
							}
						}
						for id := range local {
							if err := cfg.budget.step(1); err != nil {
								return err
							}
							union[id] = true
						}
						continue
					}
					if !cfg.processor.understood[child.Name.Space] {
						childScope, scopeErr := cfg.processor.rulesChecked(child, parentScope, false)
						if scopeErr != nil {
							return scopeErr
						}
						if childScope.ignorable[child.Name.Space] && childScope.processes(child.Name) {
							if err := visitBranches(child, childScope); err != nil {
								return err
							}
						}
					}
				}
				return nil
			}
			if err := visitBranches(node, scope); err != nil {
				return err
			}
			for id := range union {
				if err := cfg.budget.step(1); err != nil {
					return err
				}
				if seen[id] {
					return fmt.Errorf("%w: %s %q", ErrInvalid, cfg.duplicate, id)
				}
				seen[id] = true
			}
			return nil
		}
		return fmt.Errorf("%w: %s", ErrInvalid, cfg.misplaced)
	}
	if id, present, err := cfg.extract(node, resource); err != nil {
		return err
	} else if present {
		if seen[id] {
			return fmt.Errorf("%w: %s %q", ErrInvalid, cfg.duplicate, id)
		}
		seen[id] = true
	}
	if cfg.isResource != nil && cfg.isResource(node) {
		resource = true
	}
	for _, child := range node.Children {
		if err := collectCompositionMCEIdentifiers(child, cfg, resource, false, seen, scope); err != nil {
			return err
		}
	}
	return nil
}

// applyCompositionXMLSpans 将互不重叠的UTF-8区间替换应用到原始XML并恢复原编码，同时执行容量与扫描预算校验
// 入参: original 原始编码XML, input 已解码UTF-8字节, changes 替换区间列表, maximum 原编码上限, intermediate UTF-8中间上限, sortChanges 是否按起点排序, budget 共享预算
// 返回: []byte 恢复原编码后的独立结果, error 范围重叠、容量、编码、预算或取消错误
func applyCompositionXMLSpans(original, input []byte, changes []xmlValueReplacement, maximum, intermediate int64, sortChanges bool, budget *compositionBudget) ([]byte, error) {
	if sortChanges {
		slices.SortFunc(changes, func(a, b xmlValueReplacement) int {
			if order := cmp.Compare(a.start, b.start); order != 0 {
				return order
			}
			return cmp.Compare(a.end, b.end)
		})
	}
	outputSize := int64(len(input))
	position := 0
	for _, change := range changes {
		if err := budget.step(1); err != nil {
			return nil, err
		}
		if change.start < position || change.end < change.start || change.end > len(input) {
			return nil, fmt.Errorf("%w: overlapping composition XML edits", ErrInvalid)
		}
		outputSize += int64(len(change.data)) - int64(change.end-change.start)
		position = change.end
	}
	if outputSize < 0 || outputSize > intermediate {
		return nil, fmt.Errorf("%w: composition XML rewrite output bytes", ErrLimit)
	}
	if err := budget.scan(outputSize); err != nil {
		return nil, err
	}
	output := make([]byte, 0, int(outputSize))
	position = 0
	for _, change := range changes {
		if err := budget.step(1); err != nil {
			return nil, err
		}
		output = append(output, input[position:change.start]...)
		output = append(output, change.data...)
		position = change.end
	}
	output = append(output, input[position:]...)
	output, err := restoreXMLEncoding(original, output, maximum, budget.context)
	if err != nil {
		return nil, err
	}
	if err := budget.scan(int64(len(output))); err != nil {
		return nil, err
	}
	return output, nil
}

// rewriteCompositionMarkupWithStrip 按词元作用域定点改写或完整剥离属性，保持原编码与未修改词法
// 入参: original 原XML字节, maximum 原编码上限, budget 共享预算, filter 词元跳过回调, rewrite 返回新值、是否修改与是否剥离的回调
// 返回: []byte 原编码结果, error XML、容量、预算或取消错误
func rewriteCompositionMarkupWithStrip(original []byte, maximum int64, budget *compositionBudget, filter func(xml.Token, *xmlElement) (bool, error), rewrite func(*xmlElement, xml.Attr) (string, bool, bool, error)) ([]byte, error) {
	input, encoding, err := xmlDecodedUTF8(original)
	if err != nil {
		return nil, err
	}
	intermediate := maximum
	if encoding != "utf-8" {
		intermediate += min(maximum/2, int64(math.MaxInt)-maximum)
	}
	var changes []xmlValueReplacement
	var replacementBytes int64
	_, err = parseXMLTokens(&xmlTokenInput{reader: bytes.NewReader(input), data: input}, encoding, budget.limits, func(token xml.Token, node *xmlElement, start, end int64) error {
		if err := checkContext(budget.context); err != nil {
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
		fulls, values, err := xmlStartAttributeFullRanges(input[start:end])
		if err != nil {
			return err
		}
		if len(values) != len(node.Attr) {
			return fmt.Errorf("%w: XML attribute range count", ErrInvalid)
		}
		for index, attribute := range node.Attr {
			value, changed, strip, err := rewrite(node, attribute)
			if err != nil {
				return err
			}
			if !changed && !strip {
				continue
			}
			if strip {
				span := fulls[index]
				changes = append(changes, xmlValueReplacement{start: int(start) + span.start, end: int(start) + span.end})
				continue
			}
			if value == attribute.Value {
				continue
			}
			if int64(len(value)) > intermediate-replacementBytes {
				return fmt.Errorf("%w: XML attribute replacement byte budget", ErrLimit)
			}
			if !xmlTextValid(value) {
				return fmt.Errorf("%w: XML attribute replacement text", ErrInvalid)
			}
			escaped := xmlRewriteBuffer{maximum: intermediate - replacementBytes, context: budget.context}
			if err := xml.EscapeText(&escaped, []byte(value)); err != nil {
				return err
			}
			span := values[index]
			replacementBytes += int64(escaped.Len())
			changes = append(changes, xmlValueReplacement{start: int(start) + span.start, end: int(start) + span.end, data: escaped.Bytes()})
		}
		return nil
	}, true)
	if err != nil {
		return nil, err
	}
	if len(changes) == 0 {
		return bytes.Clone(original), checkContext(budget.context)
	}
	output, err := applyCompositionXMLSpans(original, input, changes, maximum, intermediate, true, budget)
	if err != nil {
		return nil, err
	}
	return output, nil
}

// computeCompositionPageGeometry 计算单页裁剪、顺时针旋转与目标尺寸等比缩放居中的目标宽高与总仿射矩阵
// 入参: origW 原页面宽度, origH 原页面高度, transform 已校验单页几何配置
// 返回: compositionPageGeometry 完整几何变换方案, error 尺寸非正或数值溢出错误
func computeCompositionPageGeometry(origW, origH float64, transform compositionPageTransform) (compositionPageGeometry, error) {
	if !finite1(origW) || !finite1(origH) || origW < 1 || origH < 1 {
		return compositionPageGeometry{}, fmt.Errorf("%w: composition page dimensions", ErrInvalid)
	}
	crop := Rect{X: 0, Y: 0, Width: origW, Height: origH}
	if transform.cropBox != nil {
		crop = *transform.cropBox
	}
	mCrop := Matrix{A: 1, D: 1, E: -crop.X, F: -crop.Y}
	rw, rh := crop.Width, crop.Height
	mRot := Matrix{A: 1, D: 1}
	switch transform.rotate {
	case 90:
		rw, rh = crop.Height, crop.Width
		mRot = Matrix{B: 1, C: -1, E: crop.Height}
	case 180:
		mRot = Matrix{A: -1, D: -1, E: crop.Width, F: crop.Height}
	case 270:
		rw, rh = crop.Height, crop.Width
		mRot = Matrix{B: -1, C: 1, F: crop.Width}
	}
	newW, newH := rw, rh
	scale, tx, ty := 1.0, 0.0, 0.0
	switch {
	case transform.targetWidth > 0 && transform.targetHeight > 0:
		scale = min(transform.targetWidth/rw, transform.targetHeight/rh)
		newW, newH = transform.targetWidth, transform.targetHeight
		tx = (newW - rw*scale) / 2
		ty = (newH - rh*scale) / 2
	case transform.targetWidth > 0:
		scale = transform.targetWidth / rw
		newW, newH = transform.targetWidth, rh*scale
	case transform.targetHeight > 0:
		scale = transform.targetHeight / rh
		newW, newH = rw*scale, transform.targetHeight
	}
	mScale := Matrix{A: scale, D: scale, E: tx, F: ty}
	total := mScale.Mul(mRot.Mul(mCrop))
	if !finite1(newW) || !finite1(newH) || newW < 1 || newH < 1 || !finite1(scale) || scale <= 0 || !geometryFillMatrixFinite(total) {
		return compositionPageGeometry{}, fmt.Errorf("%w: composition page transform range", ErrInvalid)
	}
	return compositionPageGeometry{newWidth: newW, newHeight: newH, crop: crop, matrix: total}, nil
}

// transformCompositionBox 将原ContentBox或BleedBox经页面几何方案映射为符合XPS边界约束的新矩形
// 入参: box 原区域矩形, geom 页面几何方案, bleed 是否为BleedBox
// 返回: Rect 变换并规范化后的目标矩形
func transformCompositionBox(box Rect, geom compositionPageGeometry, bleed bool) Rect {
	x0, y0, x1, y1 := box.X, box.Y, box.X+box.Width, box.Y+box.Height
	if !bleed {
		x0 = max(x0, geom.crop.X)
		y0 = max(y0, geom.crop.Y)
		x1 = min(x1, geom.crop.X+geom.crop.Width)
		y1 = min(y1, geom.crop.Y+geom.crop.Height)
		if x1 <= x0 || y1 <= y0 {
			return Rect{Width: geom.newWidth, Height: geom.newHeight}
		}
	}
	corners := [4]Point{{x0, y0}, {x1, y0}, {x0, y1}, {x1, y1}}
	minX, maxX := math.Inf(1), math.Inf(-1)
	minY, maxY := math.Inf(1), math.Inf(-1)
	for _, pt := range corners {
		nx := geom.matrix.A*pt.X + geom.matrix.C*pt.Y + geom.matrix.E
		ny := geom.matrix.B*pt.X + geom.matrix.D*pt.Y + geom.matrix.F
		minX, maxX = min(minX, nx), max(maxX, nx)
		minY, maxY = min(minY, ny), max(maxY, ny)
	}
	if bleed {
		minX = min(minX, 0)
		minY = min(minY, 0)
		maxX = max(maxX, geom.newWidth)
		maxY = max(maxY, geom.newHeight)
		return Rect{X: minX, Y: minY, Width: maxX - minX, Height: maxY - minY}
	}
	minX = max(minX, 0)
	minY = max(minY, 0)
	maxX = min(maxX, geom.newWidth)
	maxY = min(maxY, geom.newHeight)
	if maxX <= minX || maxY <= minY {
		return Rect{Width: geom.newWidth, Height: geom.newHeight}
	}
	return Rect{X: minX, Y: minY, Width: maxX - minX, Height: maxY - minY}
}

// readCompositionPageDimensions 从只读缓存或原始XML读取FixedPage的Width与Height属性
// 入参: part 原FixedPage部件, source 所属源快照, format 文档方言, limits 资源上限, ctx 取消Context
// 返回: float64 原宽度, float64 原高度, error 解析或属性错误
func readCompositionPageDimensions(part packagePart, source *compositionSource, format Format, limits Limits, ctx context.Context) (float64, float64, error) {
	root := source.cachedXML(part, limits)
	if root == nil {
		var err error
		root, err = decodeXMLVisit(part.data, limits, func(_ xml.Token, _ *xmlElement) error { return checkContext(ctx) })
		if err != nil {
			return 0, 0, err
		}
	}
	processed, err := preprocessXMLContext(root, compositionLayoutUnderstoodNamespaces(format), ctx)
	if err != nil {
		return 0, 0, err
	}
	if processed.Name != (xml.Name{Space: formatNamespace(format), Local: "FixedPage"}) {
		return 0, 0, fmt.Errorf("%w: composition transform page root", ErrInvalid)
	}
	rawW, okW := processed.attribute("Width")
	rawH, okH := processed.attribute("Height")
	if !okW || !okH {
		return 0, 0, fmt.Errorf("%w: missing FixedPage dimensions", ErrInvalid)
	}
	w, err := xmlNumber(rawW)
	if err != nil || w < 1 {
		return 0, 0, fmt.Errorf("%w: invalid FixedPage Width", ErrInvalid)
	}
	h, err := xmlNumber(rawH)
	if err != nil || h < 1 {
		return 0, 0, fmt.Errorf("%w: invalid FixedPage Height", ErrInvalid)
	}
	return w, h, nil
}

// transformCompositionPageMarkup 对FixedPage执行单页裁剪、旋转与缩放变换，更新页面属性并外包带Clip和RenderTransform的Canvas，保留FixedPage.Resources与原编码
// 入参: original 原FixedPage字节, format 文档方言, transform 单页几何配置, maximum 原编码上限, budget 共享预算
// 返回: []byte 变换后的原编码FixedPage, error 几何、XML、容量或取消错误
func transformCompositionPageMarkup(original []byte, format Format, transform compositionPageTransform, maximum int64, budget *compositionBudget) ([]byte, error) {
	input, encoding, err := xmlDecodedUTF8(original)
	if err != nil {
		return nil, err
	}
	intermediate := maximum
	if encoding != "utf-8" {
		intermediate += min(maximum/2, int64(math.MaxInt)-maximum)
	}
	namespace := formatNamespace(format)
	type pageSpan struct {
		node         *xmlElement
		start        int
		startEnd     int
		endStart     int
		resourcesEnd int
		selfClosing  bool
		prefix       string
		hasBody      bool
	}
	var pages []*pageSpan
	var current *pageSpan
	depth := 0
	pageDepth := 0
	resDepth := 0
	wrapDepth := 0
	wrapSawRes := false
	wrapSawOther := false
	tracker := newResourceMarkupIgnoreTracker(format, format == FormatOpenXPS, budget.context).withRelaxStructure(true)
	_, err = parseXMLTokens(&xmlTokenInput{reader: bytes.NewReader(input), data: input}, encoding, budget.limits, func(token xml.Token, node *xmlElement, start, end int64) error {
		if err := budget.step(1); err != nil {
			return err
		}
		skip, _, err := tracker.visit(token, node)
		if err != nil {
			return err
		}
		switch token.(type) {
		case xml.StartElement:
			depth++
			if tracker.ignoredDepth > 0 {
				return nil
			}
			if current == nil {
				if !skip && node.Name == (xml.Name{Space: namespace, Local: "FixedPage"}) {
					tag := input[start:end]
					prefix := ""
					nameEnd := 1
					for nameEnd < len(tag) && tag[nameEnd] != ' ' && tag[nameEnd] != '\t' && tag[nameEnd] != '\r' && tag[nameEnd] != '\n' && tag[nameEnd] != '>' && tag[nameEnd] != '/' {
						nameEnd++
					}
					if colon := bytes.IndexByte(tag[1:nameEnd], ':'); colon >= 0 {
						prefix = string(tag[1 : 1+colon+1])
					}
					selfClosing := len(tag) >= 2 && tag[len(tag)-2] == '/' && tag[len(tag)-1] == '>'
					current = &pageSpan{node: node, start: int(start), startEnd: int(end), selfClosing: selfClosing, prefix: prefix}
					pageDepth = depth
					resDepth = 0
					wrapDepth = 0
					pages = append(pages, current)
				}
			} else if resDepth == 0 {
				if wrapDepth == 0 {
					if skip || node.Name == (xml.Name{Space: mcNamespace, Local: "AlternateContent"}) {
						wrapDepth, wrapSawRes, wrapSawOther = depth, false, false
					} else if node.Name == (xml.Name{Space: namespace, Local: "FixedPage.Resources"}) {
						if current.hasBody {
							return fmt.Errorf("%w: FixedPage.Resources after page body", ErrInvalid)
						}
						resDepth = depth
					} else if node.Name.Space == namespace {
						current.hasBody = true
					}
				} else if depth > wrapDepth {
					if !skip && node.Name.Space != mcNamespace {
						if node.Name == (xml.Name{Space: namespace, Local: "FixedPage.Resources"}) {
							wrapSawRes = true
							resDepth = depth
						} else {
							wrapSawOther = true
						}
					}
				}
			}
		case xml.EndElement:
			if current != nil {
				if resDepth != 0 && depth == resDepth {
					if wrapDepth == 0 {
						current.resourcesEnd = int(end)
					}
					resDepth = 0
				} else if wrapDepth != 0 && depth == wrapDepth {
					if wrapSawRes && wrapSawOther {
						return fmt.Errorf("%w: mixed FixedPage.Resources and body in AlternateContent", ErrUnsupported)
					}
					if wrapSawRes && current.hasBody {
						return fmt.Errorf("%w: FixedPage.Resources after page body", ErrInvalid)
					}
					if wrapSawRes {
						current.resourcesEnd = int(end)
					} else if wrapSawOther {
						current.hasBody = true
					}
					wrapDepth = 0
				} else if depth == pageDepth {
					current.endStart = int(start)
					current = nil
					pageDepth = 0
					resDepth = 0
					wrapDepth = 0
				}
			}
			depth--
		}
		return nil
	}, true)
	if err != nil {
		return nil, err
	}
	if len(pages) == 0 {
		return nil, fmt.Errorf("%w: missing FixedPage for geometry transform", ErrInvalid)
	}
	var changes []xmlValueReplacement
	for _, page := range pages {
		rawW, okW := page.node.attribute("Width")
		rawH, okH := page.node.attribute("Height")
		if !okW || !okH {
			return nil, fmt.Errorf("%w: missing FixedPage dimensions", ErrInvalid)
		}
		origW, errW := xmlNumber(rawW)
		origH, errH := xmlNumber(rawH)
		if errW != nil || errH != nil {
			return nil, fmt.Errorf("%w: invalid FixedPage dimensions", ErrInvalid)
		}
		geom, err := computeCompositionPageGeometry(origW, origH, transform)
		if err != nil {
			return nil, err
		}
		valRanges, err := xmlStartAttributeRanges(input[page.start:page.startEnd])
		if err != nil || len(valRanges) != len(page.node.Attr) {
			return nil, fmt.Errorf("%w: FixedPage attribute ranges", ErrInvalid)
		}
		for idx, attr := range page.node.Attr {
			if attr.Name.Space != "" {
				continue
			}
			var updated string
			replace := false
			switch attr.Name.Local {
			case "Width":
				updated, replace = encodeNumber(geom.newWidth), true
			case "Height":
				updated, replace = encodeNumber(geom.newHeight), true
			case "ContentBox":
				box, boxErr := parsePageBox(attr.Value, false)
				if boxErr != nil {
					return nil, boxErr
				}
				updated, replace = encodeRect(transformCompositionBox(box, geom, false)), true
			case "BleedBox":
				box, boxErr := parsePageBox(attr.Value, true)
				if boxErr != nil {
					return nil, boxErr
				}
				updated, replace = encodeRect(transformCompositionBox(box, geom, true)), true
			}
			if replace && updated != attr.Value {
				span := valRanges[idx]
				changes = append(changes, xmlValueReplacement{start: page.start + span.start, end: page.start + span.end, data: []byte(updated)})
			}
		}
		if !page.selfClosing && page.hasBody {
			bodyStart := page.startEnd
			if page.resourcesEnd > bodyStart {
				bodyStart = page.resourcesEnd
			}
			bodyEnd := page.endStart
			if bodyEnd > bodyStart {
				clip := "M " + encodeNumber(geom.crop.X) + "," + encodeNumber(geom.crop.Y) + " H " + encodeNumber(geom.crop.X+geom.crop.Width) + " V " + encodeNumber(geom.crop.Y+geom.crop.Height) + " H " + encodeNumber(geom.crop.X) + " Z"
				openTag := "<" + page.prefix + "Canvas Clip=\"" + clip + "\" RenderTransform=\"" + encodeMatrix(geom.matrix) + "\">"
				closeTag := "</" + page.prefix + "Canvas>"
				changes = append(changes, xmlValueReplacement{start: bodyStart, end: bodyStart, data: []byte(openTag)})
				changes = append(changes, xmlValueReplacement{start: bodyEnd, end: bodyEnd, data: []byte(closeTag)})
			}
		}
	}
	if len(changes) == 0 {
		return bytes.Clone(original), nil
	}
	output, err := applyCompositionXMLSpans(original, input, changes, maximum, intermediate, true, budget)
	if err != nil {
		return nil, err
	}
	return output, nil
}

// schedule 登记已分配名称的部件实例，避免重复展开同一输出归属
// 入参: key 源身份及输出归属, target 已分配输出URI
// 返回: error 身份冲突、工作量或取消错误
func (x *compositionExecution) schedule(key compositionPartKey, target string) error {
	return x.schedulePart(x.instance(key), target)
}

// instance 补充页面部件的原始身份，非页面资源缺省不绑定页面
// 入参: key 基本输出归属
// 返回: compositionExecutionPart 实际部件归属
func (x *compositionExecution) instance(key compositionPartKey) compositionExecutionPart {
	item := compositionExecutionPart{compositionPartKey: key}
	if part := x.plan.sources[key.source].parts[key.part]; strings.EqualFold(part.media, fixedContentType("fixedpage")) {
		item.owner = part.name
	}
	return item
}

// schedulePart 按实际原页面归属登记字典副本，避免共享资源URI混淆相对导航
// 入参: item 源身份及所属原页面, target 输出URI
// 返回: error 身份冲突、工作量或取消错误
func (x *compositionExecution) schedulePart(item compositionExecutionPart, target string) error {
	if err := x.plan.budget.step(1); err != nil {
		return err
	}
	if previous, exists := x.targets[item]; exists {
		if previous != target {
			return fmt.Errorf("%w: inconsistent composition target", ErrInvalid)
		}
		return nil
	}
	origin := compositionOrigin{item.source, item.part}
	if previous, exists := x.owners[strings.ToLower(target)]; exists && previous != origin {
		return fmt.Errorf("%w: composition aliases different source identities", ErrInvalid)
	}
	x.owners[strings.ToLower(target)] = origin
	x.targets[item] = target
	x.queue = append(x.queue, item)
	return nil
}

// resource 将资源绑定到实际输出实例，字典按页面归属分配，二进制资源按来源共享
// 入参: owner 引用所在实例, part 原资源规范URI
// 返回: string 输出URI, error 缺失、布局边界、名称、预算或取消错误
func (x *compositionExecution) resource(owner compositionPartKey, part string) (string, error) {
	return x.resourceFor(x.instance(owner), part)
}

// resourceFor 将硬依赖绑定到实际页面归属，非主页面的远程字典使用独立实例
// 入参: owner 引用所在部件及原页面, part 原资源规范URI
// 返回: string 输出URI, error 缺失、布局边界、名称、预算或取消错误
func (x *compositionExecution) resourceFor(owner compositionExecutionPart, part string) (string, error) {
	return x.resourceTarget(owner, part, true)
}

// resourceTarget 绑定资源，关系保留检查仅查询原身份是否可用，不占用候选资源的输出额度
// 入参: owner 引用归属, part 原资源URI, schedule 是否分配身份并登记待输出资源
// 返回: string 输出URI，试探需迁移时为空, error 引用、名称、预算或取消错误
func (x *compositionExecution) resourceTarget(owner compositionExecutionPart, part string, schedule bool) (string, error) {
	if err := x.plan.budget.step(1); err != nil {
		return "", err
	}
	source := x.plan.sources[owner.source]
	key := compositionPartKey{owner.source, strings.ToLower(part), -1, -1}
	value, exists := source.parts[key.part]
	if !exists {
		return "", &PartError{Part: part, Err: fmt.Errorf("%w: composition resource is absent", ErrInvalid)}
	}
	if strings.EqualFold(value.media, resourceDictionaryContentType) {
		key.document, key.page = owner.document, owner.page
	}
	if strings.EqualFold(value.media, fixedContentType("fixeddocument")) {
		if name, exists := x.rawDocumentTarget(owner.source, part, owner.document); exists {
			return name, nil
		}
	}
	pagePart := strings.EqualFold(value.media, fixedContentType("fixedpage"))
	if pagePart {
		original := x.originalPage(owner.source, part)
		if original >= 0 && (owner.document >= 0 || !source.auxiliary[key.part] && !source.retained[key.part]) {
			if owner.document >= 0 && owner.page < 0 && x.rawDocs[owner.document] {
				if i, exists := x.localPages[owner.document][compositionPageKey{owner.source, original}]; exists {
					return x.plan.pages[i].reference.Part, nil
				}
			}
			i, err := x.plan.target(owner.source, original, owner.page)
			if err == nil && i >= 0 {
				return x.plan.pages[i].reference.Part, nil
			}
		}
		if !source.auxiliary[key.part] && !source.retained[key.part] {
			return "", fmt.Errorf("%w: composition hard reference to unselected layout", ErrUnsupported)
		}
		if owner.document >= 0 && x.rawDocs[owner.document] {
			key.document = owner.document
		}
	}
	item := x.instance(key)
	if strings.EqualFold(value.media, resourceDictionaryContentType) {
		item.owner = owner.owner
	}
	if name, exists := x.targets[item]; exists {
		return name, nil
	}
	var dedupDigest compositionResourceDigest
	dedupEligible := false
	if x.plan.deduplicateResources && key.document < 0 && key.page < 0 {
		var err error
		dedupDigest, dedupEligible, err = x.resourceDigest(key.source, key.part, value)
		if err != nil {
			return "", err
		}
		if dedupEligible && !x.protected[key.source][key.part] {
			if existing, hit := x.dedupResources[dedupDigest]; hit {
				return existing, nil
			}
		}
	}
	var name string
	var err error
	if strings.EqualFold(value.media, resourceDictionaryContentType) && key.page < 0 && item.owner != "" {
		if fixed := x.plan.fixed[compositionPartKey{key.source, key.part, -1, -1}]; fixed != "" {
			name = fixed
		} else if schedule {
			name, err = x.plan.allocate(value.name, compositionHasRelationships(source, key.part), false)
		} else if x.plan.resourceNameAvailable(value.name, compositionHasRelationships(source, key.part)) {
			name = value.name
		}
	} else {
		name, err = x.plan.resourceIdentity(key.source, value.name, key.document, key.page, schedule)
	}
	if err != nil {
		return "", err
	}
	if schedule {
		if err := x.schedulePart(item, name); err != nil {
			return "", err
		}
		if dedupEligible {
			if _, exists := x.dedupResources[dedupDigest]; !exists {
				x.dedupResources[dedupDigest] = name
			}
		}
	}
	return name, nil
}

// resourceDigest 为无差异关系的图像、ICC配置及普通或解混淆字体计算跨源复用内容摘要
// 入参: source 源快照序号, key 小写部件键, value 原部件字节与媒体类型
// 返回: compositionResourceDigest 规范媒体类型与SHA-256摘要, bool 是否允许跨源摘要去重, error 解混淆或扫描预算错误
func (x *compositionExecution) resourceDigest(source int, key string, value packagePart) (compositionResourceDigest, bool, error) {
	if !compositionDeduplicableMedia(value.media) || compositionHasRelationships(x.plan.sources[source], key) {
		return compositionResourceDigest{}, false, nil
	}
	origin := compositionOrigin{source: source, part: key}
	if cached, hit := x.digestCache[origin]; hit {
		return cached, true, nil
	}
	if err := x.plan.budget.scan(int64(len(value.data))); err != nil {
		return compositionResourceDigest{}, false, err
	}
	payload := value.data
	if strings.EqualFold(value.media, "application/vnd.ms-package.obfuscated-opentype") {
		decoded, err := DeobfuscateFont(value.name, value.data)
		if err != nil {
			return compositionResourceDigest{}, false, nil
		}
		payload = decoded
	}
	digest := compositionResourceDigest{media: strings.ToLower(value.media), hash: sha256.Sum256(payload)}
	x.digestCache[origin] = digest
	return digest, true, nil
}

// originalPage 查询源索引中的部件身份，不以同名的其他包页面补齐引用
// 入参: source 源序号, part 原URI
// 返回: int 原全局页号，不存在为-1
func (x *compositionExecution) originalPage(source int, part string) int {
	if scope, exists := x.navigation.sources[source].scopes[strings.ToLower(part)]; exists && scope.kind == createdNavigationPage {
		return scope.first
	}
	return -1
}

// put 存入不可变快照或新生成字节，不重复复制大资源，记录原始数据以保留物理条目信息
// 入参: original 原部件, target 输出URI, data 输出数据
// 返回: error 冲突、保护、容量或取消错误
func (x *compositionExecution) put(original packagePart, target string, data []byte) error {
	if err := x.plan.budget.step(1); err != nil {
		return err
	}
	p, key := x.output, strings.ToLower(target)
	if prior, exists := p.parts[key]; exists {
		if prior.name != target || !strings.EqualFold(prior.media, original.media) || !bytes.Equal(prior.data, data) {
			return fmt.Errorf("%w: composition shared part differs by context", ErrRestricted)
		}
		return nil
	}
	if int64(len(data)) > p.limits.MaxPartBytes || int64(len(data)) > p.limits.MaxPackageBytes-p.total || len(p.names) >= p.limits.MaxPartCount-1 && !p.names[key] {
		return fmt.Errorf("%w: composition output capacity", ErrLimit)
	}
	value := original
	value.name, value.data = target, data
	if !bytes.Equal(original.data, data) {
		value.items = nil
	}
	p.parts[key], p.original[key] = value, original
	p.registerName(target)
	p.total += int64(len(data))
	return nil
}

// part 改写布局与资源字节，复用准备阶段确定的附属关系
// 入参: item 已登记实例
// 返回: error 标记、引用、保护、容量或取消错误
func (x *compositionExecution) part(item compositionExecutionPart) error {
	if err := x.plan.budget.step(1); err != nil {
		return err
	}
	key := item.compositionPartKey
	source := x.plan.sources[key.source]
	value, target := source.parts[key.part], x.targets[item]
	if original, exists := x.originals[key]; exists {
		value = original
	}
	data, generated := x.generated[key]
	if !generated {
		data = value.data
		if source.isSignatureDefinitionsPart(key.part, value.media) {
			x.requests = append(x.requests, key)
			return x.relationships(target, []compositionOrigin{{key.source, value.name}}, item, false, "")
		}
		if known, _ := printResourceMedia(value.media); known {
			aliases := make(map[string]string)
			for _, reference := range source.printResources[key.part] {
				name, err := x.resourceFor(item, reference.uri)
				if err != nil {
					return err
				}
				aliases[strings.ToLower(reference.uri)] = name
			}
			var err error
			data, _, err = rewriteCompositionPrintResources(value, aliases, x.plan.budget)
			if err != nil {
				return err
			}
		} else {
			markup, err := fontUsageMarkup(value.media)
			if err != nil {
				return err
			}
			if markup {
				var index *compositionIndex
				if compositionIndexRoot(value.media) != "" {
					index, err = source.indexPart(value, x.plan.budget)
					if err != nil {
						return err
					}
					if err := index.inspect(true, x.plan.budget); err != nil {
						return err
					}
				}
				var names map[string]string
				owner := item.owner
				if key.page >= 0 {
					names = x.names.pages[key.page]
					owner = source.pages[x.plan.pages[key.page].index].Part
				}
				resolveDestination := func() (string, error) {
					if key.page >= 0 && strings.EqualFold(value.media, resourceDictionaryContentType) {
						return x.plan.pages[key.page].reference.Part, nil
					}
					if strings.EqualFold(value.media, resourceDictionaryContentType) && item.owner != "" {
						page := x.instance(compositionPartKey{key.source, strings.ToLower(item.owner), key.document, -1})
						if output, exists := x.targets[page]; exists {
							return output, nil
						}
						return "", fmt.Errorf("%w: composition dictionary output page", ErrUnsupported)
					}
					return target, nil
				}
				opts := compositionMarkupOptions{
					format:      source.format,
					destination: target,
					owner:       owner,
					names:       names,
					index:       index,
					source:      source,
					budget:      x.plan.budget,
					resource: func(part string) (string, error) {
						return x.resourceFor(item, part)
					},
					navigation: func(base, uri string) (string, bool, error) {
						destination, err := resolveDestination()
						if err != nil {
							return "", false, err
						}
						return x.navigate(item, base, destination, uri)
					},
				}
				if x.plan.stripDanglingNavigateUri {
					opts.navigationOptional = func(base, uri string) (string, bool, bool, error) {
						destination, err := resolveDestination()
						if err != nil {
							return "", false, false, err
						}
						return x.navigateOptional(item, base, destination, uri, true)
					}
				}
				data, err = rewriteCompositionMarkup(value, opts)
				if err != nil {
					return err
				}
				if key.page >= 0 && x.pageTransformed[key.page] && strings.EqualFold(value.media, fixedContentType("fixedpage")) {
					if x.protected[key.source][key.part] {
						return fmt.Errorf("%w: composition protected page transform", ErrRestricted)
					}
					maximum := min(x.plan.budget.limits.MaxPartBytes, x.plan.budget.limits.MaxPackageBytes, int64(math.MaxInt))
					data, err = transformCompositionPageMarkup(data, source.format, x.plan.transforms[key.page], maximum, x.plan.budget)
					if err != nil {
						return err
					}
				}
			}
		}
	}
	if x.protected[key.source][key.part] && !x.derivedSequence(item, target) && (value.name != target || !bytes.Equal(value.data, data)) {
		return fmt.Errorf("%w: composition protected markup rewrite", ErrRestricted)
	}
	if err := x.put(value, target, data); err != nil {
		return err
	}
	if _, synthetic := x.originals[key]; synthetic {
		return nil
	}
	return x.relationships(target, []compositionOrigin{{key.source, value.name}}, item, x.projectsStories(item), x.storyParts[strings.ToLower(target)])
}

// navigate 先按原作用域绑定链接，再迁移地址，不附带未选页面修复失效链接
// 入参: key 引用归属, base 原基准, target 输出基准, uri 原URI
// 返回: string 输出URI, bool 是否改变, error 引用、未支持作用域、预算或取消错误
func (x *compositionExecution) navigate(key compositionExecutionPart, base, target, uri string) (string, bool, error) {
	result, changed, _, err := x.navigateOptional(key, base, target, uri, false)
	return result, changed, err
}

// navigateOptional 迁移导航地址，开启allowOmitted时将指向未选中页面的内部布局导航标记为可剥离/剪枝
// 入参: key 引用归属, base 原基准, target 输出基准, uri 原URI, allowOmitted 是否允许将指向未选中页面的内部布局链接标记为省略
// 返回: string 输出URI, bool 是否改变, bool 是否指向未选中布局而省略, error 引用、未支持作用域、预算或取消错误
func (x *compositionExecution) navigateOptional(key compositionExecutionPart, base, target, uri string, allowOmitted bool) (string, bool, bool, error) {
	if value, handled, err := x.navigateRawScope(key, base, target, uri); handled || err != nil {
		return value, value != uri, false, err
	}
	binding, err := x.navigation.sources[key.source].resolve(base, uri)
	if err != nil {
		return "", false, false, err
	}
	if binding.external {
		return uri, false, false, nil
	}
	if document, exists := x.rawDocumentTarget(key.source, binding.part, key.document); exists {
		result, changed, err := rewriteCompositionScopeURI(target, uri, document, x.plan.budget)
		return result, changed, false, err
	}
	aliases := make(map[string]string)
	if binding.page < 0 && !binding.scoped {
		value := x.plan.sources[key.source].parts[strings.ToLower(binding.part)]
		if compositionLayoutMedia(value.media) {
			name := x.targets[x.instance(compositionPartKey{key.source, strings.ToLower(binding.part), key.document, -1})]
			if name == "" {
				name = x.targets[x.instance(compositionPartKey{key.source, strings.ToLower(binding.part), -1, -1})]
			}
			if name == "" {
				if allowOmitted {
					return "", false, true, nil
				}
				return "", false, false, fmt.Errorf("%w: unmaterialized auxiliary composition navigation", ErrUnsupported)
			}
			aliases[strings.ToLower(binding.part)] = name
		} else {
			name, err := x.resourceFor(key, binding.part)
			if err != nil {
				return "", false, false, err
			}
			aliases[strings.ToLower(binding.part)] = name
		}
	}
	current := key.page
	if current < 0 && key.document >= 0 && binding.scoped && binding.page >= 0 {
		if page, exists := x.localPages[key.document][compositionPageKey{key.source, binding.page}]; exists {
			current = page
		}
	}
	if allowOmitted && binding.scoped {
		if binding.page < 0 {
			return "", false, true, nil
		}
		mappedPage, targetErr := x.plan.target(key.source, binding.page, current)
		if targetErr != nil {
			return "", false, false, targetErr
		}
		if mappedPage < 0 {
			return "", false, true, nil
		}
	}
	result, changed, err := x.navigation.rewrite(key.source, base, target, uri, current, aliases)
	return result, changed, false, err
}

// prepareSequence 为单一来源的完整原序输出保留原始序列标记，不用消费后的索引替换其他兼容分支
// 返回: error 名称登记、预算或取消错误
func (x *compositionExecution) prepareSequence() error {
	selected := -1
	for source, index := range x.plan.indices {
		if err := x.plan.budget.step(1); err != nil {
			return err
		}
		if index == nil {
			continue
		}
		if selected >= 0 {
			return nil
		}
		selected = source
	}
	if selected < 0 {
		return nil
	}
	source := x.plan.sources[selected]
	key := compositionPartKey{selected, strings.ToLower(source.sequence), -1, -1}
	if !source.retained[key.part] || len(source.documents) != len(x.plan.documents) {
		return nil
	}
	for index, document := range x.plan.documents {
		if err := x.plan.budget.step(1); err != nil {
			return err
		}
		if document.source != selected || document.original != index || !document.complete || !x.rawDocs[index] {
			return nil
		}
	}
	x.rawSequence = selected + 1
	item := x.sequenceInstance(selected)
	if !item.primarySequence {
		x.plan.resources[key] = x.plan.sequence
	}
	return x.schedulePart(item, x.plan.sequence)
}

// sequenceInstance 区分新主入口与必须保留的原序列，资源引用仍绑定原始身份
// 入参: source 原包序号
// 返回: compositionExecutionPart 主序列的实际输出角色
func (x *compositionExecution) sequenceInstance(source int) compositionExecutionPart {
	value := x.plan.sources[source]
	item := x.instance(compositionPartKey{source, strings.ToLower(value.sequence), -1, -1})
	item.primarySequence = x.rawSequence == source+1 && x.protected[source][item.part] && value.sequence != x.plan.sequence
	return item
}

// derivedSequence 仅允许新主序列改写自己的地址，原受保护序列及其关系仍须原样验证
// 入参: item 输出实例, target 输出URI
// 返回: bool 是否为本次规划明确生成的派生主入口
func (x *compositionExecution) derivedSequence(item compositionExecutionPart, target string) bool {
	return item.primarySequence && target == x.plan.sequence
}

// rootRelationships 迁移元数据来源的有效包级关系，未修改时保留原始XML
// 入参: source 元数据来源索引
// 返回: error 关系、引用、预算或取消错误
func (x *compositionExecution) rootRelationships(source int) error {
	value := x.plan.sources[source]
	original := value.rootRelationships
	owner := x.instance(compositionPartKey{source, "/", -1, -1})
	if original.name == "" {
		return x.relationships("/", []compositionOrigin{{source, "/"}}, owner, false, "")
	}
	b := x.plan.budget
	relations, edited, err := filterCompositionRootRelationshipsRecords(original, value.format, b)
	if err != nil {
		return err
	}
	for index := range relations {
		if err := b.step(1); err != nil {
			return err
		}
		relation := &relations[index]
		if relation.TargetMode == TargetModeExternal {
			continue
		}
		target, err := resolvePart("/", relation.Target)
		if err != nil {
			return err
		}
		name := x.plan.sequence
		if relation.Type != formatNamespace(value.format)+"/fixedrepresentation" {
			name, err = x.resourceFor(owner, target)
			if err != nil {
				return err
			}
		}
		if !strings.EqualFold(name, target) {
			relation.Target, edited = name, true
		}
	}
	if !edited {
		edited, err = x.retainRelationshipTargets(compositionOrigin{source, "/"}, owner, original, false, "")
		if err != nil {
			return err
		}
	}
	data, err := compositionRelationshipMarkup(original, relations, edited, b)
	if err != nil {
		return err
	}
	if err := x.put(original, original.name, data); err != nil {
		return err
	}
	var explicit []Relationship
	for _, relation := range relations {
		if !x.output.modelRelationship(relation) {
			explicit = append(explicit, relation)
		}
	}
	x.output.relations["/"], x.output.originalRels["/"] = explicit, relations
	x.output.dirty[strings.ToLower(original.name)] = true
	x.output.dirtyRels["/"] = false
	return nil
}

// rawDocumentTarget 为完整原文档保留所有分支的名称作用域，不将未选分支的名称提前降为当前首页
// 入参: source 原包序号, part 原文档URI, current 当前输出文档，非文档场景为-1
// 返回: string 输出文档URI, bool 是否具有完整原文作用域
func (x *compositionExecution) rawDocumentTarget(source int, part string, current int) (string, bool) {
	instances := x.docParts[compositionOrigin{source, strings.ToLower(part)}]
	if len(instances) == 0 {
		return "", false
	}
	if current >= 0 && x.rawDocs[current] {
		instance := x.plan.documents[current]
		if instance.source == source && strings.EqualFold(x.plan.sources[source].documents[instance.original].Part, part) {
			return instance.part, true
		}
	}
	return x.plan.documents[instances[0]].part, true
}

// navigateRawScope 保持完整布局的原始片段语义，仅使用已由硬依赖规划登记的辅助作用域
// 入参: item 输出实例, base 原导航基准, target 输出导航基准, value 原URI
// 返回: string 输出URI, bool 是否已处理, error 地址、预算或取消错误
func (x *compositionExecution) navigateRawScope(item compositionExecutionPart, base, target, value string) (string, bool, error) {
	b := x.plan.budget
	if err := b.step(1); err != nil {
		return "", false, err
	}
	if err := b.scan(int64(len(base)) + int64(len(value))); err != nil {
		return "", false, err
	}
	normalized := structureURI(value)
	if linkExternal(normalized) {
		return "", false, nil
	}
	uri, err := url.Parse(normalized)
	if err != nil || uri.RawQuery != "" || uri.ForceQuery {
		return "", false, nil
	}
	part, err := opcPartName(base)
	if err != nil {
		return "", false, err
	}
	source := x.plan.sources[item.source]
	if _, exists := source.parts[strings.ToLower(part)]; !exists {
		return "", false, fmt.Errorf("%w: composition link source is absent", ErrInvalid)
	}
	if uri.Path != "" {
		part, err = resolvePart(part, uri.EscapedPath())
		if err != nil {
			return "", false, err
		}
	}
	original := source.parts[strings.ToLower(part)]
	if !strings.EqualFold(original.media, fixedContentType("fixeddocument")) && !strings.EqualFold(original.media, fixedContentType("fixeddocumentsequence")) {
		return "", false, nil
	}
	name, exists := x.rawDocumentTarget(item.source, part, item.document)
	if !exists {
		key := compositionPartKey{item.source, strings.ToLower(part), item.document, -1}
		name = x.targets[x.instance(key)]
		if name == "" {
			key.document = -1
			name = x.targets[x.instance(key)]
		}
	}
	if name == "" {
		return "", false, nil
	}
	if err := validateLinkFragment(original.media, uri.Fragment, true); err != nil {
		return "", false, err
	}
	result, _, err := rewriteCompositionScopeURI(target, value, name, b)
	return result, true, err
}

// signature 在硬依赖布局全部落实后投影请求标识及位置，不保留或生成真实签名字节
// 入参: key 请求部件实例
// 返回: error 模式、标识、位置、原文保护、容量或取消错误
func (x *compositionExecution) signature(key compositionPartKey) error {
	if err := x.plan.budget.step(1); err != nil {
		return err
	}
	value := x.plan.sources[key.source].parts[key.part]
	target := x.targets[x.instance(key)]
	data, err := rewriteCompositionSignatureMarkup(value, compositionSignatureMarkupOptions{format: x.plan.sources[key.source].format, part: target, budget: x.plan.budget, id: func(id string) (string, error) {
		return x.signatures.target(key.source, value.name, id)
	}, spotTransform: func(uri string) (string, *Matrix, bool, error) {
		return x.signatureSpot(key, value.name, target, uri)
	}})
	if err != nil {
		return err
	}
	if x.protected[key.source][key.part] && (value.name != target || !bytes.Equal(value.data, data)) {
		return fmt.Errorf("%w: composition protected signature request rewrite", ErrRestricted)
	}
	return x.put(value, target, data)
}

// signatureSpot 映射签署请求页面位置，按舍弃策略省略未选普通位置，受保护请求保留原文并透传单页仿射变换
// 入参: key 请求身份, original 原部件URI, destination 输出部件URI, value 原PageURI
// 返回: string 输出位置, *Matrix 目标页仿射矩阵，未变换为nil, bool 是否保留SpotLocation, error 未支持URI、预算或取消错误
func (x *compositionExecution) signatureSpot(key compositionPartKey, original, destination, value string) (string, *Matrix, bool, error) {
	b := x.plan.budget
	if err := b.step(1); err != nil {
		return "", nil, false, err
	}
	if err := b.scan(int64(len(value))); err != nil {
		return "", nil, false, err
	}
	normalized := structureURI(value)
	if linkExternal(normalized) {
		return value, nil, true, nil
	}
	uri, err := url.Parse(normalized)
	if err != nil || uri.RawQuery != "" || uri.ForceQuery || uri.Fragment != "" || uri.RawFragment != "" {
		return "", nil, false, fmt.Errorf("%w: opaque composition signature location", ErrUnsupported)
	}
	part := original
	if uri.Path != "" {
		part, err = resolvePart(original, uri.EscapedPath())
		if err != nil {
			return "", nil, false, fmt.Errorf("%w: non-package composition signature location", ErrUnsupported)
		}
	}
	partKey := strings.ToLower(part)
	target := ""
	var matrix *Matrix
	if page := x.originalPage(key.source, part); page >= 0 {
		index, err := x.plan.target(key.source, page, -1)
		if err != nil {
			return "", nil, false, err
		}
		if index >= 0 {
			target = x.plan.pages[index].reference.Part
			if geom, transformed := x.pageGeometries[index]; transformed {
				m := geom.matrix
				matrix = &m
			}
		}
	}
	if target == "" {
		if value, exists := x.plan.sources[key.source].parts[partKey]; exists && strings.EqualFold(value.media, fixedContentType("fixedpage")) {
			target = x.targets[x.instance(compositionPartKey{key.source, partKey, -1, -1})]
		}
	}
	if target == "" {
		if x.protected[key.source][key.part] {
			x.hints = append(x.hints, compositionSignatureHint{key.source, partKey})
			return value, nil, true, nil
		}
		if !x.plan.discardSignatureLocations {
			return "", nil, false, fmt.Errorf("%w: composition omits a signature location", ErrUnsupported)
		}
		return "", nil, false, nil
	}
	resolved, err := resolvePart(destination, uri.EscapedPath())
	if uri.Path == "" {
		resolved, err = destination, nil
	}
	if err == nil && strings.EqualFold(resolved, target) {
		return value, matrix, true, nil
	}
	if err := b.scan(int64(len(target))); err != nil {
		return "", nil, false, err
	}
	return target, matrix, true, nil
}

// validateSignatureHints 防止保持原文的可选位置因另一个来源复用URI而意外指向其内容
// 入参: pkg 实际生成的包索引
// 返回: error 保护冲突、预算或取消错误
func (x *compositionExecution) validateSignatureHints(pkg *packageReader) error {
	for _, hint := range x.hints {
		if err := x.plan.budget.step(1); err != nil {
			return err
		}
		if _, present := pkg.parts[hint.part]; !present {
			continue
		}
		if x.owners[hint.part] != (compositionOrigin{hint.source, hint.part}) {
			return fmt.Errorf("%w: protected signature hint rebound to another source", ErrRestricted)
		}
	}
	return nil
}

// prepare 在改写导航前登记实际输出闭包，避免部件排列顺序影响辅助布局的可寻址性
// 入参: item 已登记的输出实例
// 返回: error 引用、标记、预算或取消错误
func (x *compositionExecution) prepare(item compositionExecutionPart) error {
	if err := x.plan.budget.step(1); err != nil {
		return err
	}
	key, source := item.compositionPartKey, x.plan.sources[item.source]
	if _, synthetic := x.originals[key]; synthetic {
		return nil
	}
	value := source.parts[key.part]
	if _, generated := x.generated[key]; !generated && !source.isSignatureDefinitionsPart(key.part, value.media) {
		if known, _ := printResourceMedia(value.media); known {
			for _, reference := range source.printResources[key.part] {
				if _, err := x.resourceFor(item, reference.uri); err != nil {
					return err
				}
			}
		} else if markup, err := fontUsageMarkup(value.media); err != nil {
			return err
		} else if markup {
			if err := x.prepareMarkup(item, value); err != nil {
				return err
			}
		}
	}
	return x.prepareRelationships(item, value.name)
}

// prepareMarkup 解析全部已知兼容分支中的硬引用，导航仅登记已有的非布局资源
// 入参: item 输出实例及实际页面归属, value 原始布局部件
// 返回: error 标记、依赖、预算或取消错误
func (x *compositionExecution) prepareMarkup(item compositionExecutionPart, value packagePart) error {
	b := x.plan.budget
	if err := b.scan(int64(len(value.data))); err != nil {
		return err
	}
	source := x.plan.sources[item.source]
	format := source.format
	relaxStructure := b.warning != nil || source.warning != nil
	var tracker *resourceMarkupScopeTracker
	if compositionIndexRoot(value.media) != "" {
		tracker = newResourceMarkupIgnoreTracker(format, format == FormatOpenXPS, b.context).withRelaxStructure(relaxStructure)
	} else {
		tracker = newResourceMarkupScopeTracker(format, format == FormatOpenXPS, b.context).withRelaxStructure(relaxStructure)
	}
	visit := func(token xml.Token, node *xmlElement) error {
		if err := b.step(1); err != nil {
			return err
		}
		skip, _, err := tracker.visit(token, node)
		if err != nil {
			return err
		}
		if _, start := token.(xml.StartElement); !start || skip {
			return nil
		}
		if node.Name.Space != formatNamespace(format) && !(format == FormatOpenXPS && node.Name.Space == openXPS3DNamespace) && !matchStructureNamespace(node.Name.Space, format, relaxStructure) {
			return nil
		}
		for _, attr := range node.Attr {
			if err := b.step(1); err != nil {
				return err
			}
			if resourceIdentityAttributeWithCompatibility(node, attr, format, relaxStructure) {
				base := value.name
				if strings.EqualFold(value.media, resourceDictionaryContentType) && item.owner != "" {
					base = item.owner
				}
				if err := x.prepareNavigation(item, base, attr.Value); err != nil {
					return err
				}
				continue
			}
			if attr.Name == (xml.Name{Local: "Source"}) && (node.Name.Local == "PageContent" || node.Name.Local == "DocumentReference") {
				part, err := resolvePart(value.name, attr.Value)
				if err != nil {
					return err
				}
				if _, err := x.resourceFor(item, part); err != nil {
					return err
				}
				continue
			}
			references, err := resourceAttributeReferences(node, attr)
			if err != nil {
				return err
			}
			for _, reference := range references {
				part, err := resolvePart(value.name, reference.uri)
				if err != nil {
					return err
				}
				if _, err := x.resourceFor(item, part); err != nil {
					return err
				}
			}
		}
		return nil
	}
	if cached := source.cachedXML(value, b.limits); cached != nil {
		return visitXMLElementTree(cached, visit)
	}
	_, err := decodeXMLVisit(value.data, b.limits, visit)
	return err
}

// prepareRelationships 先确定关系输出视图，仅为原样保留的关系展开全部兼容分支
// 入参: item 输出实例, owner 原关系拥有部件
// 返回: error 关系、依赖、预算或取消错误
func (x *compositionExecution) prepareRelationships(item compositionExecutionPart, owner string) error {
	target := x.targets[item]
	return x.relationships(target, []compositionOrigin{{item.source, owner}}, item, x.projectsStories(item), x.storyParts[strings.ToLower(target)])
}

// prepareNavigation 登记非布局导航资源的硬依赖，不以导航为理由复制额外页面或文档
// 入参: item 输出实例, base 原导航基准, value 原导航声明
// 返回: error 地址、依赖、预算或取消错误
func (x *compositionExecution) prepareNavigation(item compositionExecutionPart, base, value string) error {
	b := x.plan.budget
	if err := b.scan(int64(len(base)) + int64(len(value))); err != nil {
		return err
	}
	value = structureURI(value)
	if linkExternal(value) {
		return b.step(1)
	}
	uri, err := url.Parse(value)
	if err != nil {
		return fmt.Errorf("%w: composition navigation URI", ErrInvalid)
	}
	if uri.RawQuery != "" || uri.ForceQuery {
		return fmt.Errorf("%w: query in composition navigation", ErrUnsupported)
	}
	part := base
	if uri.Path != "" {
		part, err = resolvePart(base, uri.EscapedPath())
		if err != nil {
			return err
		}
	}
	valuePart, exists := x.plan.sources[item.source].parts[strings.ToLower(part)]
	if !exists || compositionLayoutMedia(valuePart.media) {
		return b.step(1)
	}
	_, err = x.resourceFor(item, part)
	return err
}

// projectsStories 判断实例是否属于本次投影的主文档或页面，不改变辅助原文的故事关联
// 入参: item 输出实例
// 返回: bool 是否使用投影后的故事部件
func (x *compositionExecution) projectsStories(item compositionExecutionPart) bool {
	if item.page >= 0 {
		return true
	}
	if item.document < 0 || !x.rawDocs[item.document] {
		return false
	}
	document := x.plan.documents[item.document]
	return item.source == document.source && strings.EqualFold(item.part, x.plan.sources[document.source].documents[document.original].Part)
}

// mainRelationships 合并主层级的实际关联，不将包级元数据或票据静默取自任意来源
// 入参: rootSource 包级元数据来源
// 返回: error 扩展、票据、引用、预算或取消错误
func (x *compositionExecution) mainRelationships(rootSource int) error {
	if err := x.rootRelationships(rootSource); err != nil {
		return err
	}
	var sequence []compositionOrigin
	for source, index := range x.plan.indices {
		if index == nil {
			continue
		}
		value := x.plan.sources[source]
		if x.rawSequence != source+1 {
			index, err := value.indexPart(value.parts[strings.ToLower(value.sequence)], x.plan.budget)
			if err != nil {
				return err
			}
			if err := index.inspect(false, x.plan.budget); err != nil {
				return err
			}
		}
		sequence = append(sequence, compositionOrigin{source, value.sequence})
	}
	if err := x.relationships(x.plan.sequence, sequence, x.sequenceInstance(rootSource), false, ""); err != nil {
		return err
	}
	for index, document := range x.plan.documents {
		origins := x.documents[index]
		for _, origin := range origins {
			if !x.rawDocs[index] && !x.protected[origin.source][strings.ToLower(origin.part)] {
				source := x.plan.sources[origin.source]
				view, err := source.indexPart(source.parts[strings.ToLower(origin.part)], x.plan.budget)
				if err != nil {
					return err
				}
				if err := view.inspect(false, x.plan.budget); err != nil {
					return err
				}
			}
		}
		owner := compositionPartKey{origins[0].source, strings.ToLower(origins[0].part), index, -1}
		if err := x.relationships(document.part, origins, x.instance(owner), true, x.storyParts[strings.ToLower(document.part)]); err != nil {
			return err
		}
	}
	return nil
}

// relationships 按来源作用域迁移有效关联，修改时不保留OPC规定忽略的内容
// 入参: target 输出拥有部件, origins 原关联来源, owner 输出归属, project 是否替换故事关联, story 生成的结构或片段URI
// 返回: error 关系、投影、保护、预算或取消错误
func (x *compositionExecution) relationships(target string, origins []compositionOrigin, owner compositionExecutionPart, project bool, story string) error {
	b := x.plan.budget
	if err := b.step(len(origins)); err != nil {
		return err
	}
	key := strings.ToLower(target)
	instance := compositionRelationshipKey{owner, key, project, story}
	if x.relationshipsDone[instance] {
		return nil
	}
	var relations, previous []Relationship
	var original packagePart
	var firstTicket compositionOrigin
	firstTicketTarget := ""
	hasTicketRelation := false
	var firstThumbOrigin compositionOrigin
	var firstThumbPart packagePart
	hasThumbRelation := false
	hasRaw := false
	storyAssigned := false
	for _, origin := range origins {
		source := x.plan.sources[origin.source]
		context := owner
		context.source = origin.source
		if context.page >= 0 && x.plan.pages[context.page].source != origin.source {
			return fmt.Errorf("%w: composition relationship page context", ErrInvalid)
		}
		relKey := strings.ToLower(createdRelationshipPart(origin.part))
		value, raw := source.parts[relKey]
		hasRaw = hasRaw || raw
		records := source.relationships[strings.ToLower(origin.part)]
		if raw {
			if cached, hit := source.parsedRels[relKey]; hit {
				records = cached
			} else {
				var err error
				records, err = compositionRelationshipRecords(origin.part, value, b)
				if err != nil {
					return err
				}
			}
		}
		if len(origins) == 1 {
			original, previous = value, records
		}
		var tickets []string
		for _, relation := range records {
			if err := b.step(1); err != nil {
				return err
			}
			if origin.part == "/" && relation.Type == formatNamespace(source.format)+"/fixedrepresentation" {
				continue
			}
			ticket := relation.Type == formatNamespace(source.format)+"/printticket"
			if ticket && relation.TargetMode != TargetModeInternal {
				return fmt.Errorf("%w: external composition ticket", ErrInvalid)
			}
			thumb := len(origins) > 1 && relation.Type == thumbnailRelationship
			if thumb && relation.TargetMode != TargetModeInternal {
				return fmt.Errorf("%w: external composition thumbnail", ErrInvalid)
			}
			mapped := relation
			projected := project && (relation.Type == formatNamespace(source.format)+"/documentstructure" || relation.Type == formatNamespace(source.format)+"/storyfragments")
			if projected {
				if story == "" || storyAssigned {
					continue
				}
				mapped.Target, mapped.TargetMode = story, TargetModeInternal
				storyAssigned = true
			} else if relation.TargetMode == TargetModeInternal {
				part, err := resolvePart(origin.part, relation.Target)
				if err != nil {
					return err
				}
				if thumb {
					partKey := strings.ToLower(part)
					cand, present := source.parts[partKey]
					if !present {
						return &PartError{Part: part, Err: fmt.Errorf("%w: missing composition thumbnail", ErrInvalid)}
					}
					if hasThumbRelation {
						equal, err := x.sameRawThumbnail(firstThumbOrigin, firstThumbPart, compositionOrigin{origin.source, part}, cand)
						if err != nil {
							return err
						}
						if !equal {
							return fmt.Errorf("%w: conflicting composition document thumbnails", ErrUnsupported)
						}
						continue
					}
					firstThumbOrigin = compositionOrigin{origin.source, part}
					firstThumbPart = cand
					hasThumbRelation = true
				}
				if ticket && len(origins) > 1 && firstTicketTarget != "" {
					equal, err := x.sameRawTicket(firstTicket, compositionOrigin{origin.source, part})
					if err != nil {
						return err
					}
					if equal {
						tickets = append(tickets, firstTicketTarget)
						continue
					}
				}
				mapped.Target, err = x.resourceFor(context, part)
				if err != nil {
					return err
				}
				if ticket && len(origins) > 1 && firstTicketTarget == "" {
					firstTicket = compositionOrigin{origin.source, part}
					firstTicketTarget = mapped.Target
				}
			}
			if mapped.TargetMode == TargetModeInternal {
				if resolved, err := resolvePart(target, relation.Target); err == nil && strings.EqualFold(resolved, mapped.Target) {
					mapped.Target = relation.Target
				}
			}
			if ticket {
				part, err := resolvePart(target, mapped.Target)
				if err != nil {
					return err
				}
				tickets = append(tickets, part)
				if len(origins) > 1 {
					if hasTicketRelation {
						continue
					}
					hasTicketRelation = true
				}
			}
			relations = append(relations, mapped)
		}
		if target != "/" && len(origins) > 1 {
			if len(tickets) == 0 {
				tickets = append(tickets, "")
			}
			x.tickets[key] = append(x.tickets[key], tickets...)
		}
	}
	if project && story != "" && !storyAssigned {
		kind := "documentstructure"
		if owner.page >= 0 {
			kind = "storyfragments"
		}
		next := createdRelationshipIDs(relations)
		relations = append(relations, Relationship{ID: next(), Type: formatNamespace(x.plan.format) + "/" + kind, Target: story, TargetMode: TargetModeInternal})
	}
	if len(relations) == 0 && !hasRaw {
		return nil
	}
	edited := len(origins) != 1 || origins[0].part != target || !slices.Equal(previous, relations)
	if !edited && original.name != "" {
		var err error
		edited, err = x.retainRelationshipTargets(origins[0], owner, original, project, story)
		if err != nil {
			return err
		}
	}
	if len(origins) > 1 {
		next := createdRelationshipIDs(nil)
		for index := range relations {
			relations[index].ID = next()
		}
	}
	part := createdRelationshipPart(target)
	data, err := compositionRelationshipMarkup(original, relations, edited, b)
	if err != nil {
		return err
	}
	if len(origins) == 1 && x.protected[origins[0].source][strings.ToLower(original.name)] && !x.derivedSequence(owner, target) && (original.name != part || !bytes.Equal(original.data, data)) {
		return fmt.Errorf("%w: composition protected relationship rewrite", ErrRestricted)
	}
	if original.name == "" {
		original = packagePart{name: part, media: opcRelsType}
	}
	if err := x.put(original, part, data); err != nil {
		return err
	}
	parsed := relations
	if !edited && original.data != nil && len(origins) == 1 {
		parsed = slices.Clone(previous)
	}
	var explicit []Relationship
	for _, relation := range parsed {
		if !x.output.modelRelationship(relation) {
			explicit = append(explicit, relation)
		}
	}
	x.output.relations[key], x.output.originalRels[key] = explicit, parsed
	x.output.dirty[strings.ToLower(part)] = true
	x.output.dirtyRels[key] = false
	if x.relationshipsDone == nil {
		x.relationshipsDone = make(map[compositionRelationshipKey]bool)
	}
	x.relationshipsDone[instance] = true
	return nil
}

// sameRawThumbnail 比较合并作用域中多源缩略图部件的媒体类型、字节内容及关系是否存在差异
// 入参: left 首个缩略图来源, leftPart 首个缩略图部件, right 后续缩略图来源, rightPart 后续缩略图部件
// 返回: bool 两份缩略图是否完全等价可去重, error 扫描预算或取消错误
func (x *compositionExecution) sameRawThumbnail(left compositionOrigin, leftPart packagePart, right compositionOrigin, rightPart packagePart) (bool, error) {
	if !strings.EqualFold(leftPart.media, rightPart.media) || len(leftPart.data) != len(rightPart.data) {
		return false, nil
	}
	if left.source == right.source && strings.EqualFold(left.part, right.part) {
		return true, nil
	}
	if compositionHasRelationships(x.plan.sources[left.source], left.part) || compositionHasRelationships(x.plan.sources[right.source], right.part) {
		return false, nil
	}
	if err := x.plan.budget.scan(int64(len(leftPart.data))); err != nil {
		return false, err
	}
	if err := x.plan.budget.scan(int64(len(rightPart.data))); err != nil {
		return false, err
	}
	return bytes.Equal(leftPart.data, rightPart.data), nil
}

// sameRawTicket 比较原快照中无附属资源与关系的打印票据字节，一致时跳过冗余调度
// 入参: left 首个已调度票据的原定位, right 待合并票据的原定位
// 返回: bool 原快照是否字节等价且无需独立迁移, error 扫描预算或取消错误
func (x *compositionExecution) sameRawTicket(left, right compositionOrigin) (bool, error) {
	if left.part == "" || right.part == "" {
		return false, nil
	}
	sourceLeft, sourceRight := x.plan.sources[left.source], x.plan.sources[right.source]
	keyLeft, keyRight := strings.ToLower(left.part), strings.ToLower(right.part)
	if x.protected[right.source][keyRight] {
		return false, nil
	}
	if len(sourceLeft.printResources[keyLeft]) != 0 || len(sourceRight.printResources[keyRight]) != 0 {
		return false, nil
	}
	if compositionHasRelationships(sourceLeft, keyLeft) || compositionHasRelationships(sourceRight, keyRight) {
		return false, nil
	}
	partLeft, okLeft := sourceLeft.parts[keyLeft]
	partRight, okRight := sourceRight.parts[keyRight]
	if !okLeft || !okRight || !strings.EqualFold(partLeft.media, partRight.media) || len(partLeft.data) != len(partRight.data) {
		return false, nil
	}
	if left.source == right.source && keyLeft == keyRight {
		return true, nil
	}
	if err := x.plan.budget.scan(int64(len(partLeft.data))); err != nil {
		return false, err
	}
	if err := x.plan.budget.scan(int64(len(partRight.data))); err != nil {
		return false, err
	}
	return bytes.Equal(partLeft.data, partRight.data), nil
}

// validateTickets 在预算内比较迁移后的票据及缺省状态，同级无冲突标准票据合并并清理孤儿旧票据
// 返回: error 层级冲突、缺失、保护、预算或取消错误
func (x *compositionExecution) validateTickets() error {
	var classes map[string]*compositionTicketClass
	var orphans map[string]bool
	for _, scope := range slices.Sorted(maps.Keys(x.tickets)) {
		if err := checkContext(x.plan.budget.context); err != nil {
			return err
		}
		tickets := x.tickets[scope]
		if len(tickets) < 2 {
			continue
		}
		active := make([]string, 0, len(tickets))
		for index, ticket := range tickets {
			if index > 0 {
				if err := x.plan.budget.step(1); err != nil {
					return err
				}
			}
			if ticket != "" {
				active = append(active, ticket)
			}
		}
		if len(active) == 0 {
			continue
		}
		firstKey := strings.ToLower(active[0])
		first, exists := x.output.parts[firstKey]
		if !exists {
			return fmt.Errorf("%w: conflicting composition print-ticket scopes", ErrUnsupported)
		}
		if len(active) == 1 {
			continue
		}
		needsMerge := false
		hasScopeRels := len(x.output.originalRels[scope]) != 0 || len(x.output.relations[scope]) != 0
		var sameCopies []string
		for _, ticket := range active[1:] {
			key := strings.ToLower(ticket)
			value, present := x.output.parts[key]
			if !present || !strings.EqualFold(first.media, value.media) {
				return fmt.Errorf("%w: conflicting composition print-ticket scopes", ErrUnsupported)
			}
			if firstKey == key {
				continue
			}
			if len(first.data) != len(value.data) {
				needsMerge = true
				continue
			}
			a, b := classes[firstKey], classes[key]
			if a != nil {
				a = a.root()
			}
			if b != nil {
				b = b.root()
			}
			if a != nil && a == b {
				if hasScopeRels {
					sameCopies = append(sameCopies, key)
				}
				continue
			}
			if err := x.plan.budget.scan(int64(len(first.data))); err != nil {
				return err
			}
			if err := x.plan.budget.scan(int64(len(value.data))); err != nil {
				return err
			}
			if !bytes.Equal(first.data, value.data) {
				needsMerge = true
				continue
			}
			relsEqual, err := x.equalTicketRelationships(firstKey, key)
			if err != nil {
				return err
			}
			if !relsEqual {
				return fmt.Errorf("%w: conflicting composition print-ticket relationships", ErrUnsupported)
			}
			if hasScopeRels {
				sameCopies = append(sameCopies, key)
			}
			if classes == nil {
				classes = make(map[string]*compositionTicketClass)
			}
			switch {
			case a == nil && b == nil:
				a = &compositionTicketClass{}
				classes[firstKey], classes[key] = a, a
			case a == nil:
				classes[firstKey] = b
			case b == nil:
				classes[key] = a
			default:
				a.join(b)
			}
		}
		if needsMerge {
			replaced, err := x.mergeScopeTickets(scope, active, first.media)
			if err != nil {
				return err
			}
			if len(replaced) != 0 {
				if orphans == nil {
					orphans = make(map[string]bool, len(replaced))
				}
				for _, key := range replaced {
					orphans[key] = true
				}
			}
		} else if len(sameCopies) != 0 {
			if orphans == nil {
				orphans = make(map[string]bool, len(sameCopies))
			}
			for _, key := range sameCopies {
				orphans[key] = true
			}
		}
	}
	if len(orphans) != 0 {
		return x.cleanupOrphanTickets(orphans)
	}
	return checkContext(x.plan.budget.context)
}

// ticketRelationships 返回输出包中指定票据部件的规范关系列表及是否存在关系部件
// 入参: key 小写票据部件键
// 返回: []Relationship 有效关系列表, bool 是否存在非空关系或关系部件
func (x *compositionExecution) ticketRelationships(key string) ([]Relationship, bool) {
	if rels := x.output.originalRels[key]; len(rels) != 0 {
		return rels, true
	}
	if rels := x.output.relations[key]; len(rels) != 0 {
		return rels, true
	}
	if part, exists := x.output.parts[key]; exists {
		if _, relExists := x.output.parts[strings.ToLower(createdRelationshipPart(part.name))]; relExists {
			return nil, true
		}
	}
	return nil, false
}

// equalTicketRelationships 校验两份同字节打印票据的伴生关系是否语义等价，避免静默丢弃关系差异
// 入参: leftKey 保留票据小写键, rightKey 冗余票据小写键
// 返回: bool 两份票据关系是否完全等价, error 解析、预算或取消错误
func (x *compositionExecution) equalTicketRelationships(leftKey, rightKey string) (bool, error) {
	leftRels, leftHas := x.ticketRelationships(leftKey)
	rightRels, rightHas := x.ticketRelationships(rightKey)
	if !leftHas && !rightHas {
		return true, nil
	}
	if len(leftRels) != len(rightRels) {
		return false, nil
	}
	if len(leftRels) == 0 {
		return leftHas == rightHas, nil
	}
	leftPart, okLeft := x.output.parts[leftKey]
	rightPart, okRight := x.output.parts[rightKey]
	if !okLeft || !okRight {
		return false, nil
	}
	type normRel struct {
		typ      string
		mode     TargetMode
		target   string
		resolved string
	}
	normalize := func(owner string, rels []Relationship) ([]normRel, error) {
		out := make([]normRel, len(rels))
		for i, rel := range rels {
			mode := rel.TargetMode
			if mode == "" {
				mode = TargetModeInternal
			}
			item := normRel{typ: rel.Type, mode: mode, target: rel.Target}
			if mode == TargetModeInternal {
				resolved, err := resolvePart(owner, rel.Target)
				if err != nil {
					return nil, err
				}
				item.resolved = strings.ToLower(resolved)
			}
			out[i] = item
		}
		slices.SortFunc(out, func(a, b normRel) int {
			if v := strings.Compare(a.typ, b.typ); v != 0 {
				return v
			}
			if v := strings.Compare(string(a.mode), string(b.mode)); v != 0 {
				return v
			}
			if v := strings.Compare(a.resolved, b.resolved); v != 0 {
				return v
			}
			return strings.Compare(a.target, b.target)
		})
		return out, nil
	}
	leftNorm, err := normalize(leftPart.name, leftRels)
	if err != nil {
		return false, err
	}
	rightNorm, err := normalize(rightPart.name, rightRels)
	if err != nil {
		return false, err
	}
	for i := range leftNorm {
		l, r := leftNorm[i], rightNorm[i]
		if l.typ != r.typ || l.mode != r.mode {
			return false, nil
		}
		if l.mode != TargetModeInternal {
			if l.target != r.target {
				return false, nil
			}
			continue
		}
		if l.resolved == r.resolved {
			continue
		}
		lp, lok := x.output.parts[l.resolved]
		rp, rok := x.output.parts[r.resolved]
		if !lok || !rok || !strings.EqualFold(lp.media, rp.media) || len(lp.data) != len(rp.data) {
			return false, nil
		}
		if _, lh := x.ticketRelationships(l.resolved); lh {
			return false, nil
		}
		if _, rh := x.ticketRelationships(r.resolved); rh {
			return false, nil
		}
		if err := x.plan.budget.scan(int64(len(lp.data))); err != nil {
			return false, err
		}
		if err := x.plan.budget.scan(int64(len(rp.data))); err != nil {
			return false, err
		}
		if !bytes.Equal(lp.data, rp.data) {
			return false, nil
		}
	}
	return true, nil
}

// mergeScopeTickets 对同级无冲突标准打印票据执行语义合并，同级设置值冲突显式报错，返回被替换的旧票据键
// 入参: scope 小写作用域部件键, tickets 同级全部已迁移票据部件名, media 共享票据媒体类型
// 返回: []string 被替换的旧票据小写键列表, error 格式不支持、受限、冲突、预算或取消错误
func (x *compositionExecution) mergeScopeTickets(scope string, tickets []string, media string) ([]string, error) {
	if err := checkContext(x.plan.budget.context); err != nil {
		return nil, err
	}
	if known, capabilities := printResourceMedia(media); !known || capabilities {
		return nil, fmt.Errorf("%w: conflicting composition print-ticket scopes", ErrUnsupported)
	}
	sourceName := ""
	level := PrintScopeUnknown
	if x.output.sequence != "" && strings.EqualFold(x.output.sequence, scope) {
		sourceName, level = x.output.sequence, PrintScopeJob
	} else {
		for _, doc := range x.output.documents {
			if strings.EqualFold(doc.Part, scope) {
				sourceName, level = doc.Part, PrintScopeDocument
				break
			}
			for _, page := range doc.Pages {
				if strings.EqualFold(page.Part, scope) {
					sourceName, level = page.Part, PrintScopePage
					break
				}
			}
			if sourceName != "" {
				break
			}
		}
	}
	options := &PrintSettingsOptions{Limits: x.plan.budget.limits, Scope: level}
	var merged *PrintSettings
	seen := make(map[string]bool, len(tickets))
	var replaced []string
	for _, ticket := range tickets {
		if err := x.plan.budget.step(1); err != nil {
			return nil, err
		}
		key := strings.ToLower(ticket)
		part, present := x.output.parts[key]
		if !present || !strings.EqualFold(part.media, media) {
			return nil, fmt.Errorf("%w: conflicting composition print-ticket scopes", ErrUnsupported)
		}
		if seen[key] {
			continue
		}
		seen[key] = true
		if rels, _ := x.ticketRelationships(key); len(rels) != 0 {
			return nil, fmt.Errorf("%w: cannot merge print tickets with relationships", ErrUnsupported)
		}
		replaced = append(replaced, key)
		parsed, err := ParsePrintSettings(x.plan.budget.context, part.data, options)
		if err != nil {
			if errors.Is(err, ErrLimit) || errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
				return nil, err
			}
			return nil, fmt.Errorf("%w: conflicting composition print-ticket scopes", ErrUnsupported)
		}
		if merged == nil {
			merged = parsed
			continue
		}
		conflict, err := printSettingsConflict(merged, parsed, x.plan.budget)
		if err != nil {
			return nil, err
		}
		if conflict {
			return nil, fmt.Errorf("%w: conflicting composition print-ticket scopes", ErrUnsupported)
		}
		merged, err = MergePrintSettings(x.plan.budget.context, merged, parsed, options)
		if err != nil {
			if errors.Is(err, ErrLimit) || errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
				return nil, err
			}
			return nil, fmt.Errorf("%w: conflicting composition print-ticket scopes", ErrUnsupported)
		}
	}
	if sourceName == "" {
		return nil, fmt.Errorf("%w: conflicting composition print-ticket scopes", ErrUnsupported)
	}
	relPartKey := strings.ToLower(createdRelationshipPart(sourceName))
	for _, parts := range x.protected {
		if parts[relPartKey] {
			return nil, fmt.Errorf("%w: protected print ticket relationship", ErrRestricted)
		}
	}
	var buffer bytes.Buffer
	if _, err := EncodePrintSettings(x.plan.budget.context, &buffer, merged, options); err != nil {
		return nil, err
	}
	first := x.output.parts[strings.ToLower(tickets[0])]
	dir := first.name[:strings.LastIndexByte(first.name, '/')+1]
	if dir == "" {
		dir = "/"
	}
	pattern := dir + "PrintTicket_%d.xml"
	partName, err := x.output.newName(pattern, nil)
	if err != nil {
		return nil, err
	}
	if err := x.output.store(partName, media, buffer.Bytes()); err != nil {
		return nil, err
	}
	x.output.commitName(pattern, partName)
	kind := formatNamespace(x.plan.format) + "/printticket"
	relations := slices.Clone(x.output.originalRels[scope])
	if len(relations) == 0 {
		relations = slices.Clone(x.output.relations[scope])
	}
	updated := false
	for index := range relations {
		if relations[index].Type == kind {
			relations[index].Target, relations[index].TargetMode = partName, TargetModeInternal
			updated = true
			break
		}
	}
	if !updated {
		nextID := createdRelationshipIDs(relations)
		relations = append(relations, Relationship{ID: nextID(), Type: kind, Target: partName, TargetMode: TargetModeInternal})
	}
	relData, err := createdRelationshipMarkup(relations, x.plan.budget.limits, x.plan.budget.context)
	if err != nil {
		return nil, err
	}
	if err := x.output.setRelationshipMarkup(sourceName, relData, x.plan.budget.context); err != nil {
		return nil, err
	}
	x.output.originalRels[scope] = relations
	return replaced, nil
}

// cleanupOrphanTickets 清理票据合并替换后不再被输出包任意关系引用且不受保护的孤儿旧票据及其关系部件
// 入参: orphans 候选孤儿票据小写键集合
// 返回: error 取消或预算错误
func (x *compositionExecution) cleanupOrphanTickets(orphans map[string]bool) error {
	protected := make(map[string]bool)
	for _, parts := range x.protected {
		for key := range parts {
			protected[key] = true
		}
	}
	for len(orphans) != 0 {
		referenced := make(map[string]bool)
		collect := func(sourceKey string, rels []Relationship) error {
			if orphans[sourceKey] {
				return nil
			}
			sourceName := x.output.sourcePartName(sourceKey)
			if sourceName == "" {
				sourceName = "/"
			}
			for _, rel := range rels {
				if err := checkContext(x.plan.budget.context); err != nil {
					return err
				}
				if rel.TargetMode != "" && rel.TargetMode != TargetModeInternal {
					continue
				}
				target, err := resolvePart(sourceName, rel.Target)
				if err == nil {
					referenced[strings.ToLower(target)] = true
				}
			}
			return nil
		}
		for _, sourceKey := range slices.Sorted(maps.Keys(x.output.originalRels)) {
			if err := collect(sourceKey, x.output.originalRels[sourceKey]); err != nil {
				return err
			}
		}
		for _, sourceKey := range slices.Sorted(maps.Keys(x.output.relations)) {
			if err := collect(sourceKey, x.output.relations[sourceKey]); err != nil {
				return err
			}
		}
		var nextOrphans map[string]bool
		for _, key := range slices.Sorted(maps.Keys(orphans)) {
			if err := checkContext(x.plan.budget.context); err != nil {
				return err
			}
			if referenced[key] || protected[key] {
				continue
			}
			part, exists := x.output.parts[key]
			if !exists {
				continue
			}
			if rels, _ := x.ticketRelationships(key); len(rels) != 0 {
				for _, rel := range rels {
					if rel.TargetMode != "" && rel.TargetMode != TargetModeInternal {
						continue
					}
					if target, err := resolvePart(part.name, rel.Target); err == nil {
						targetKey := strings.ToLower(target)
						if !orphans[targetKey] && !protected[targetKey] {
							if nextOrphans == nil {
								nextOrphans = make(map[string]bool)
							}
							nextOrphans[targetKey] = true
						}
					}
				}
			}
			relKey := strings.ToLower(createdRelationshipPart(part.name))
			x.output.removePart(part.name)
			delete(x.output.originalRels, key)
			delete(x.output.original, key)
			delete(x.output.original, relKey)
		}
		orphans = nextOrphans
	}
	return checkContext(x.plan.budget.context)
}

// structureRelationships 将各原结构的关联迁移到合并结构，共享原结构只登记一次
// 入参: document 输出文档序号, target 合并后的结构部件URI
// 返回: error 原关联、资源迁移、标记合并、预算或取消错误
func (x *compositionExecution) structureRelationships(document int, target string) error {
	var origins []compositionOrigin
	seen := make(map[compositionOrigin]bool)
	for _, owner := range x.documents[document] {
		if err := x.plan.budget.step(1); err != nil {
			return err
		}
		source := x.plan.sources[owner.source]
		for _, relation := range source.relationships[strings.ToLower(owner.part)] {
			if err := x.plan.budget.step(1); err != nil {
				return err
			}
			if relation.Type != formatNamespace(source.format)+"/documentstructure" {
				continue
			}
			part, err := resolvePart(owner.part, relation.Target)
			if err != nil {
				return err
			}
			if _, exists := source.parts[strings.ToLower(createdRelationshipPart(part))]; !exists {
				continue
			}
			origin := compositionOrigin{owner.source, strings.ToLower(part)}
			if !seen[origin] {
				seen[origin] = true
				origins = append(origins, compositionOrigin{owner.source, part})
			}
		}
	}
	if len(origins) == 0 {
		return nil
	}
	owner := compositionPartKey{origins[0].source, strings.ToLower(origins[0].part), document, -1}
	return x.relationships(target, origins, x.instance(owner), false, "")
}

// retainRelationshipTargets 为原样透传的关系保留各分支闭包，目标身份改变时改用有效视图输出
// 入参: origin 原关系来源, owner 输出归属, value 原始关系XML, project 是否投影故事关联, story 输出故事部件
// 返回: bool 是否存在需要改写的目标, error 引用、资源、预算或取消错误
func (x *compositionExecution) retainRelationshipTargets(origin compositionOrigin, owner compositionExecutionPart, value packagePart, project bool, story string) (bool, error) {
	b := x.plan.budget
	for _, schedule := range []bool{false, true} {
		changed, err := x.relationshipTargets(origin, owner, value, project, story, schedule)
		if err != nil || changed {
			return changed, err
		}
	}
	return false, b.step(1)
}

// relationshipTargets 检查各分支目标身份，确认原文可保留后才分配资源及验证保留标记
// 入参: origin 原关系来源, owner 输出归属, value 原始XML, project 是否投影故事, story 输出故事URI, schedule 是否展开资源闭包
// 返回: bool 是否需要改写, error 标记、引用、资源、预算或取消错误
func (x *compositionExecution) relationshipTargets(origin compositionOrigin, owner compositionExecutionPart, value packagePart, project bool, story string, schedule bool) (bool, error) {
	b := x.plan.budget
	if err := b.scan(int64(len(value.data))); err != nil {
		return false, err
	}
	changed := false
	_, err := decodeXMLVisit(value.data, b.limits, func(token xml.Token, node *xmlElement) error {
		if err := b.step(1); err != nil {
			return err
		}
		if _, start := token.(xml.StartElement); !start {
			return nil
		}
		if schedule {
			if err := compositionRelationshipElement(node, b); err != nil {
				return err
			}
		}
		if changed || node.Name != (xml.Name{Space: opcRelsNS, Local: "Relationship"}) {
			return nil
		}
		if mode, _ := node.attribute("TargetMode"); TargetMode(mode) == TargetModeExternal {
			return nil
		}
		kind, _ := node.attribute("Type")
		uri, _ := node.attribute("Target")
		part, err := resolvePart(origin.part, uri)
		if err != nil {
			return err
		}
		if origin.part == "/" && kind == formatNamespace(x.plan.format)+"/fixedrepresentation" {
			if !strings.EqualFold(part, x.plan.sources[origin.source].sequence) {
				return fmt.Errorf("%w: unchanged composition has an alternative start part", ErrUnsupported)
			}
			return nil
		}
		if project && (kind == formatNamespace(x.plan.format)+"/documentstructure" || kind == formatNamespace(x.plan.format)+"/storyfragments") {
			changed = changed || story == "" || !strings.EqualFold(story, part)
			return nil
		}
		name, err := x.resourceTarget(owner, part, schedule)
		if err != nil {
			return err
		}
		changed = changed || !strings.EqualFold(name, part)
		return nil
	})
	return changed, err
}

// projectStories 登记投影后的目录、片段及导航依赖，地址改写留待硬依赖规划完成
// 返回: error 模型、关联、保护、名称、预算或取消错误
func (x *compositionExecution) projectStories() error {
	for index, value := range x.stories.documents {
		if err := x.plan.budget.step(1); err != nil {
			return err
		}
		if value == nil {
			continue
		}
		document := x.plan.documents[index]
		instance := x.plan.pages[document.pages[0]]
		key := compositionPartKey{instance.source, strings.ToLower(value.Part), index, -1}
		if value.Part == "" {
			target, err := x.plan.allocate(document.part[:strings.LastIndexByte(document.part, '/')+1]+"Structure.struct", false, false)
			if err != nil {
				return err
			}
			key.part = strings.ToLower(target)
			x.originals[key] = packagePart{name: target, media: fixedContentType("documentstructure")}
			x.plan.resources[key] = target
		}
		if _, generated := x.originals[key]; !generated {
			found := false
			for _, origin := range x.documents[index] {
				source := x.plan.sources[origin.source]
				for _, relation := range source.relationships[strings.ToLower(origin.part)] {
					if err := x.plan.budget.step(1); err != nil {
						return err
					}
					if relation.Type != formatNamespace(source.format)+"/documentstructure" {
						continue
					}
					part, err := resolvePart(origin.part, relation.Target)
					if err != nil {
						return err
					}
					if strings.EqualFold(part, value.Part) {
						key.source, found = origin.source, true
					}
				}
			}
			if !found {
				return fmt.Errorf("%w: projected composition structure association", ErrInvalid)
			}
		}
		if _, exists := x.plan.sources[key.source].parts[key.part]; !exists && x.originals[key].name == "" {
			return fmt.Errorf("%w: projected composition structure origin", ErrInvalid)
		}
		target := x.plan.resources[key]
		if target == "" {
			var err error
			target, err = x.plan.resource(key.source, value.Part, index, -1)
			if err != nil {
				return err
			}
		}
		if value.Outline != nil {
			if len(value.Outline.Entries) != len(x.stories.outlines[index]) {
				return fmt.Errorf("%w: composition outline provenance", ErrInvalid)
			}
			for i, origin := range x.stories.outlines[index] {
				context := compositionPartKey{origin.source, strings.ToLower(origin.part), index, -1}
				entry := &value.Outline.Entries[i]
				if err := x.prepareNavigation(x.instance(context), origin.part, entry.Target); err != nil {
					return err
				}
			}
		}
		if x.stories.keepDocuments[index] {
			original := x.plan.sources[key.source].parts[key.part]
			if err := x.plan.budget.scan(int64(len(original.data))); err != nil {
				return err
			}
			if _, err := decodeXMLVisit(original.data, x.plan.budget.limits, func(token xml.Token, node *xmlElement) error {
				if err := x.plan.budget.step(1); err != nil {
					return err
				}
				if _, start := token.(xml.StartElement); start && matchStructureNamespace(node.Name.Space, x.plan.format, x.plan.warning != nil || x.plan.sources[key.source].warning != nil) && node.Name.Local == "OutlineEntry" {
					if uri, exists := node.attribute("OutlineTarget"); exists {
						return x.prepareNavigation(x.instance(key), original.name, uri)
					}
				}
				return nil
			}); err != nil {
				return err
			}
		}
		x.storyQueue = append(x.storyQueue, compositionStoryPending{key, target, index})
		x.generated[key] = nil
		if x.protected[key.source][key.part] {
			x.generated[compositionPartKey{key.source, key.part, -1, -1}] = nil
		}
		x.storyParts[strings.ToLower(document.part)] = target
		if err := x.schedule(key, target); err != nil {
			return err
		}
		if value.Part == "" {
			if err := x.structureRelationships(index, target); err != nil {
				return err
			}
		}
	}
	for index, value := range x.stories.fragments {
		if err := x.plan.budget.step(1); err != nil {
			return err
		}
		if value == nil {
			continue
		}
		instance := x.plan.pages[index]
		key := compositionPartKey{instance.source, strings.ToLower(value.Part), instance.document, index}
		target, err := x.plan.resource(key.source, value.Part, key.document, key.page)
		if err != nil {
			return err
		}
		var data []byte
		if x.stories.keepFragments[index] {
			data = x.plan.sources[key.source].parts[key.part].data
		} else {
			data, err = createdStoryFragments(value, x.plan.format, x.plan.budget.limits, x.plan.budget.context)
			if err != nil {
				return err
			}
		}
		x.generated[key] = data
		if x.protected[key.source][key.part] {
			x.generated[compositionPartKey{key.source, key.part, -1, -1}] = data
		}
		x.storyParts[strings.ToLower(instance.reference.Part)] = target
		if err := x.schedule(key, target); err != nil {
			return err
		}
	}
	return nil
}

// finishStories 在依赖闭包确定后改写目录导航，支持按开关剪除指向未选中页面的目录条目并省略空DocumentOutline
// 返回: error 目录、导航、保护、预算或取消错误
func (x *compositionExecution) finishStories() error {
	for _, pending := range x.storyQueue {
		key, target, index := pending.key, pending.target, pending.index
		value := x.stories.documents[index]
		pruned := false
		if value.Outline != nil {
			kept := make([]OutlineEntry, 0, len(value.Outline.Entries))
			for i, origin := range x.stories.outlines[index] {
				context := compositionPartKey{origin.source, strings.ToLower(origin.part), index, -1}
				entry := value.Outline.Entries[i]
				uri, changed, dropped, err := x.navigateOptional(x.instance(context), origin.part, target, entry.Target, x.plan.pruneUnselectedOutlines)
				if err != nil {
					return err
				}
				if dropped {
					if x.protected[origin.source][strings.ToLower(origin.part)] {
						return fmt.Errorf("%w: protected composition outline prune", ErrRestricted)
					}
					pruned = true
					continue
				}
				if changed && x.protected[origin.source][strings.ToLower(origin.part)] {
					return fmt.Errorf("%w: protected composition outline rewrite", ErrRestricted)
				}
				entry.Target = uri
				kept = append(kept, entry)
			}
			if pruned && len(kept) == 0 {
				value.Outline = nil
			} else {
				value.Outline.Entries = kept
			}
		}
		var data []byte
		var err error
		if x.stories.keepDocuments[index] && !pruned {
			original := x.plan.sources[key.source].parts[key.part]
			relaxStructure := x.plan.warning != nil || x.plan.sources[key.source].warning != nil
			rewriteTracker := newResourceMarkupScopeTracker(x.plan.format, x.plan.format == FormatOpenXPS, x.plan.budget.context).withRelaxStructure(relaxStructure)
			data, err = rewriteExtractMarkup(original.data, x.plan.budget.limits, x.plan.budget.context, func(token xml.Token, node *xmlElement) (bool, error) {
				skip, _, err := rewriteTracker.visit(token, node)
				return skip, err
			}, func(node *xmlElement, attr xml.Attr) (string, bool, error) {
				if matchStructureNamespace(node.Name.Space, x.plan.format, relaxStructure) && node.Name.Local == "OutlineEntry" && attr.Name == (xml.Name{Local: "OutlineTarget"}) {
					return x.navigate(x.instance(key), original.name, target, attr.Value)
				}
				return attr.Value, false, x.plan.budget.step(1)
			})
			if err != nil {
				return err
			}
		} else {
			data, err = createdDocumentStructure(value, x.plan.format, x.plan.budget.limits, x.plan.budget.context)
			if err != nil {
				return err
			}
		}
		x.generated[key] = data
		if x.protected[key.source][key.part] {
			x.generated[compositionPartKey{key.source, key.part, -1, -1}] = data
		}
	}
	return nil
}

// part 复核快照部件的身份和类型，不读取外部资源或修改原始字节
// 入参: name 包内部件URI, media 预期媒体类型，空值不限
// 返回: packagePart 原始部件, error 闭包、类型或预算错误
func (c *compositionFontCheck) part(name, media string) (packagePart, error) {
	if err := c.budget.step(1); err != nil {
		return packagePart{}, err
	}
	if err := c.budget.scan(int64(len(name))); err != nil {
		return packagePart{}, err
	}
	canonical, err := opcPartName(name)
	if err != nil {
		return packagePart{}, err
	}
	part, present := c.source.parts[strings.ToLower(canonical)]
	if !present || !strings.EqualFold(part.name, canonical) || part.media == "" {
		return packagePart{}, &PartError{Part: name, Err: fmt.Errorf("%w: missing composition font dependency", ErrInvalid)}
	}
	if media != "" && !strings.EqualFold(part.media, media) {
		return packagePart{}, &PartError{Part: name, Err: fmt.Errorf("%w: composition font dependency type", ErrInvalid)}
	}
	if int64(len(part.data)) > c.budget.limits.MaxPartBytes {
		return packagePart{}, fmt.Errorf("%w: composition font part bytes", ErrLimit)
	}
	return part, nil
}

// parse 按原始标记展开全部已知分支，字典和VisualBrush中的Glyphs采用其定义部件解析字体URI
// 入参: part 页面、文档、文档序列或远程字典, whole 是否要求完整文档的潜在闭包
// 返回: *compositionFontMarkup 只读引用缓存, error 标记、闭包、能力或预算错误
func (c *compositionFontCheck) parse(part packagePart, whole bool) (*compositionFontMarkup, error) {
	key := strings.ToLower(part.name)
	retain := c.source.retained[key] || c.source.auxiliary[key] || whole
	cacheKey := key
	if retain {
		cacheKey += "\x00retained"
	}
	if result := c.markup[cacheKey]; result != nil {
		return result, c.budget.step(0)
	}
	var index *compositionIndex
	var indexRoot *xmlElement
	if compositionIndexRoot(part.media) != "" {
		var err error
		index, err = c.source.indexPart(part, c.budget)
		if err != nil {
			return nil, err
		}
		if err := index.inspect(retain, c.budget); err != nil {
			return nil, err
		}
		indexRoot = index.active
		if retain {
			indexRoot = index.raw
		}
	}
	if int64(len(part.data)) > c.budget.limits.MaxPartBytes {
		return nil, fmt.Errorf("%w: composition font markup bytes", ErrLimit)
	}
	if index == nil {
		if err := c.budget.scan(int64(len(part.data))); err != nil {
			return nil, err
		}
	}
	result := &compositionFontMarkup{}
	relaxStructure := c.budget.warning != nil || c.source.warning != nil
	selectAlt := false
	if index == nil {
		var err error
		definition := c.source.sigDefs[strings.ToLower(part.name)] || matchSignatureDefinitionsContentType(c.source.format, part.media)
		selectAlt, err = compositionCanProjectTargetChoices(part, c.source.format, c.source.targetFormat, definition, relaxStructure, c.budget)
		if err != nil {
			return nil, &PartError{Part: part.name, Err: err}
		}
	}
	tracker := newResourceMarkupScopeTrackerWithAlternate(c.source.format, c.source.format == FormatOpenXPS, selectAlt, c.budget.context).withRelaxStructure(relaxStructure)
	visit := func(token xml.Token, node *xmlElement) error {
		if err := c.budget.step(1); err != nil {
			return err
		}
		if index == nil {
			skip, _, err := tracker.visit(token, node)
			if err != nil {
				return err
			}
			if _, start := token.(xml.StartElement); !start {
				return nil
			}
			if err := c.budget.step(len(node.Attr)); err != nil {
				return err
			}
			if skip {
				return nil
			}
		} else {
			if _, start := token.(xml.StartElement); !start {
				return nil
			}
			if node.Name.Space == mcNamespace && !slices.Contains([]string{"AlternateContent", "Choice", "Fallback"}, node.Name.Local) {
				return fmt.Errorf("%w: composition font compatibility element", ErrUnsupported)
			}
			if err := c.budget.step(len(node.Attr)); err != nil {
				return err
			}
		}
		for _, attr := range node.Attr {
			if attr.Name.Space == mcNamespace && !slices.Contains([]string{"Ignorable", "MustUnderstand", "ProcessContent", "PreserveElements", "PreserveAttributes"}, attr.Name.Local) {
				return fmt.Errorf("%w: composition font compatibility attribute", ErrUnsupported)
			}
			if err := c.budget.scan(int64(len(attr.Value))); err != nil {
				return err
			}
		}
		if node.Name.Space != formatNamespace(c.source.format) {
			return nil
		}
		switch node.Name.Local {
		case "Glyphs":
			value, present := node.attribute("FontUri")
			if !present {
				return fmt.Errorf("%w: composition glyph font URI", ErrInvalid)
			}
			uri, face, present, err := ParseFontURI(strings.Trim(value, " \t\r\n"))
			if err != nil {
				return err
			}
			name, err := resolvePart(part.name, uri)
			if err != nil {
				return err
			}
			result.fonts = append(result.fonts, Glyphs{FontPart: name, CollectionIndex: face, HasCollectionIndex: present})
		case "PageContent", "DocumentReference", "ResourceDictionary":
			uri, present := node.attribute("Source")
			if !present && node.Name.Local == "ResourceDictionary" {
				return nil
			}
			if !present || strings.TrimSpace(uri) == "" {
				return fmt.Errorf("%w: composition font markup Source", ErrInvalid)
			}
			name, err := resolvePart(part.name, uri)
			if err != nil {
				return err
			}
			if node.Name.Local == "PageContent" {
				result.pages = append(result.pages, name)
			} else if node.Name.Local == "DocumentReference" {
				result.documents = append(result.documents, name)
			} else {
				result.dictionaries = append(result.dictionaries, name)
			}
		}
		return nil
	}
	var root *xmlElement
	var err error
	if index != nil {
		err = index.visit(indexRoot, visit)
		root = index.active
	} else if cached := c.source.cachedXML(part, c.budget.limits); cached != nil {
		root = cached
		err = visitXMLElementTree(cached, visit)
	} else {
		root, err = decodeXMLVisit(part.data, c.budget.limits, visit)
	}
	if err != nil {
		return nil, &PartError{Part: part.name, Err: err}
	}
	expected := "ResourceDictionary"
	if strings.EqualFold(part.media, fixedContentType("fixedpage")) {
		expected = "FixedPage"
	} else if strings.EqualFold(part.media, fixedContentType("fixeddocument")) {
		expected = "FixedDocument"
	} else if strings.EqualFold(part.media, fixedContentType("fixeddocumentsequence")) {
		expected = "FixedDocumentSequence"
	}
	if root.Name != (xml.Name{Space: formatNamespace(c.source.format), Local: expected}) {
		return nil, &PartError{Part: part.name, Err: fmt.Errorf("%w: composition font markup root", ErrInvalid)}
	}
	c.markup[cacheKey] = result
	return result, nil
}

// document 从原始关系各已知分支提取当前文档的受限字体部件集合
// 入参: document 文档部件
// 返回: map[string]bool 受限字体部件键, error 关系、闭包、能力或预算错误
func (c *compositionFontCheck) document(document packagePart) (map[string]bool, error) {
	key := strings.ToLower(document.name)
	if result, present := c.relations[key]; present {
		return result, c.budget.step(0)
	}
	result := make(map[string]bool)
	name := createdRelationshipPart(document.name)
	part, present := c.source.parts[strings.ToLower(name)]
	if !present {
		if _, indexed := c.source.relationships[key]; indexed || c.source.restricted[key] {
			return nil, &PartError{Part: name, Err: fmt.Errorf("%w: missing composition font relationships", ErrInvalid)}
		}
		c.relations[key] = result
		return result, nil
	}
	part, err := c.part(name, opcRelsType)
	if err != nil {
		return nil, err
	}
	if int64(len(part.data)) > c.budget.limits.MaxMetadataBytes {
		return nil, fmt.Errorf("%w: composition font relationship bytes", ErrLimit)
	}
	if err := c.budget.scan(int64(len(part.data))); err != nil {
		return nil, err
	}
	root, err := decodeXMLVisit(part.data, c.budget.limits, func(token xml.Token, node *xmlElement) error {
		if err := c.budget.step(1); err != nil {
			return err
		}
		if _, start := token.(xml.StartElement); !start {
			return nil
		}
		if err := resourceRelationshipNode(node); err != nil {
			return err
		}
		if err := c.budget.step(len(node.Attr)); err != nil {
			return err
		}
		for _, attr := range node.Attr {
			if err := c.budget.scan(int64(len(attr.Value))); err != nil {
				return err
			}
		}
		if node.Name != (xml.Name{Space: opcRelsNS, Local: "Relationship"}) {
			return nil
		}
		attrs, err := opcMetadataAttributes(node, opcRelsNS)
		if err != nil {
			return err
		}
		relation, err := parseRelationship(document.name, xml.StartElement{Name: node.Name, Attr: node.Attr}, attrs, make(map[string]bool))
		if err != nil || relation.Type != formatNamespace(c.source.format)+"/restricted-font" {
			return err
		}
		if relation.TargetMode != TargetModeInternal {
			return fmt.Errorf("%w: external composition restricted font", ErrInvalid)
		}
		target, err := resolvePart(document.name, relation.Target)
		if err != nil {
			return err
		}
		font, err := c.part(target, "")
		if err != nil {
			return err
		}
		if !requiredResourceMedia(requiredFont, font.media) {
			return fmt.Errorf("%w: composition restricted font content type", ErrInvalid)
		}
		result[strings.ToLower(target)] = true
		return nil
	})
	if err != nil {
		return nil, &PartError{Part: name, Err: err}
	}
	if root.Name != (xml.Name{Space: opcRelsNS, Local: "Relationships"}) {
		return nil, fmt.Errorf("%w: composition font relationship root", ErrInvalid)
	}
	c.relations[key] = result
	return result, nil
}

// page 按文档归属遍历页面及远程字典，校验全部使用字体面的嵌入许可
// 入参: page 页面部件, restricted 所属文档的受限字体，nil表示无文档归属, visited 当前文档已检查的标记
// 返回: error 字体许可、资源闭包、能力或预算错误
func (c *compositionFontCheck) page(page packagePart, restricted map[string]bool, visited map[string]bool) error {
	queue := []packagePart{page}
	for position := 0; position < len(queue); position++ {
		if err := c.budget.step(1); err != nil {
			return err
		}
		part := queue[position]
		key := strings.ToLower(part.name)
		if visited[key] {
			continue
		}
		visited[key] = true
		refs, err := c.parse(part, false)
		if err != nil {
			return err
		}
		for _, glyphs := range refs.fonts {
			if err := c.budget.step(1); err != nil {
				return err
			}
			metrics, err := c.font(glyphs)
			if err != nil {
				return err
			}
			rights, err := fontEmbeddingRights(metrics)
			if err != nil {
				return &PartError{Part: glyphs.FontPart, Err: err}
			}
			if rights&4 != 0 && restricted == nil {
				return &PartError{Part: page.name, Err: fmt.Errorf("%w: preview and print auxiliary page lacks document context", ErrUnsupported)}
			}
			if rights&4 != 0 && !restricted[strings.ToLower(glyphs.FontPart)] {
				return &PartError{Part: glyphs.FontPart, Err: fmt.Errorf("%w: preview and print font lacks document restricted font relationship", ErrRestricted)}
			}
		}
		for _, name := range refs.dictionaries {
			part, err := c.part(name, resourceDictionaryContentType)
			if err != nil {
				return err
			}
			if !visited[strings.ToLower(part.name)] {
				queue = append(queue, part)
			}
		}
	}
	return nil
}

// font 检查实际使用字体面的生产者嵌入许可，复用已解混淆字体数据与集合字体面缓存
// 入参: glyphs 已解析的字体部件和集合索引
// 返回: *fontOS2Metrics 原始许可位, error 封装、许可、能力或预算错误
func (c *compositionFontCheck) font(glyphs Glyphs) (*fontOS2Metrics, error) {
	key := fontCacheKey{part: strings.ToLower(glyphs.FontPart), index: glyphs.CollectionIndex}
	if metrics := c.faces[key]; metrics != nil {
		return metrics, c.budget.step(0)
	}
	if len(c.faces) >= c.budget.limits.MaxPartCount {
		return nil, fmt.Errorf("%w: composition font face count", ErrLimit)
	}
	part, err := c.part(glyphs.FontPart, "")
	if err != nil {
		return nil, err
	}
	if !requiredResourceMedia(requiredFont, part.media) {
		return nil, &PartError{Part: part.name, Err: fmt.Errorf("%w: composition font content type", ErrInvalid)}
	}
	var face *fontFace
	if data, present := c.data[key.part]; present {
		face, err = parseFontFace(data, key.index)
	} else {
		if err := c.budget.scan(int64(len(part.data))); err != nil {
			return nil, err
		}
		createdPut(c.pkg, part.name, part.media, part.data)
		face, err = c.pkg.readFontFaceLimitContext(c.budget.context, part.name, key.index, c.budget.limits.MaxPartBytes)
		if err == nil {
			c.data[key.part] = face.data
		}
	}
	if err != nil {
		return nil, err
	}
	if err := c.budget.step(len(face.tables)); err != nil {
		return nil, err
	}
	if _, present := face.tables["OS/2"]; !present {
		return nil, &PartError{Part: part.name, Err: fmt.Errorf("%w: composition font lacks embedding rights", ErrUnsupported)}
	}
	metrics, err := parseFontOS2Metrics(face)
	if err != nil {
		return nil, &PartError{Part: part.name, Err: err}
	}
	rights, err := fontEmbeddingRights(metrics)
	if err != nil {
		return nil, &PartError{Part: part.name, Err: err}
	}
	if rights&2 != 0 {
		return nil, &PartError{Part: part.name, Err: fmt.Errorf("%w: composition font embedding requires owner permission", ErrRestricted)}
	}
	if rights&0x30c != 0 && !strings.EqualFold(part.media, "application/vnd.ms-package.obfuscated-opentype") {
		return nil, &PartError{Part: part.name, Err: fmt.Errorf("%w: composition font requires obfuscation", ErrRestricted)}
	}
	if rights&0x200 != 0 {
		if fontFaceHasVectorOutline(face) {
			return nil, &PartError{Part: part.name, Err: fmt.Errorf("%w: bitmap-only composition font contains outlines", ErrRestricted)}
		}
		maxp, err := fontMetricsTable(face, "maxp", 6)
		if err != nil {
			return nil, &PartError{Part: part.name, Err: err}
		}
		bitmaps, err := parseFontBitmapsWithWork(face, uint32(binary.BigEndian.Uint16(maxp[4:])), func(work uint64) error {
			if work > uint64(c.budget.work) {
				return fmt.Errorf("%w: composition font bitmap work", ErrLimit)
			}
			return c.budget.step(int(work))
		})
		if err != nil {
			return nil, &PartError{Part: part.name, Err: err}
		}
		characters := false
		if bitmaps != nil {
			for _, strike := range bitmaps.strikes {
				characters = characters || len(strike.entries) != 0
			}
		}
		if !characters {
			return nil, &PartError{Part: part.name, Err: fmt.Errorf("%w: bitmap-only composition font lacks bitmaps", ErrRestricted)}
		}
	}
	if err := c.budget.step(0); err != nil {
		return nil, err
	}
	c.faces[key] = metrics
	return metrics, nil
}

// resolve 按原包身份绑定导航链接，解析序列数字片段、文档命名片段及非布局资源身份
// 入参: source 原始地址基准，字典导航由调用方传入所属页面, target 原始URI声明
// 返回: compositionDestination 已绑定地址, error URI、源身份、地址作用域、预算或取消错误
func (c *compositionLinkIndex) resolve(source, target string) (result compositionDestination, err error) {
	if err := c.budget.step(1); err != nil {
		return compositionDestination{}, err
	}
	defer func() {
		if err == nil {
			if late := c.budget.step(0); late != nil {
				result, err = compositionDestination{}, late
			}
		}
	}()
	if err := c.budget.scan(int64(len(source))); err != nil {
		return compositionDestination{}, err
	}
	if err := c.budget.scan(int64(len(target))); err != nil {
		return compositionDestination{}, err
	}
	base, err := opcPartName(source)
	if err != nil {
		return compositionDestination{}, err
	}
	baseKey := strings.ToLower(base)
	if _, layout := c.scopes[baseKey]; !layout {
		if _, exists := c.source.parts[baseKey]; !exists {
			return compositionDestination{}, fmt.Errorf("%w: composition link source is absent", ErrInvalid)
		}
	}
	value := structureURI(target)
	result = compositionDestination{page: -1, uri: value}
	if linkExternal(value) {
		result.external = true
		return result, nil
	}
	uri, err := url.Parse(value)
	if err != nil {
		return compositionDestination{}, fmt.Errorf("%w: composition navigation URI", ErrInvalid)
	}
	if uri.RawQuery != "" || uri.ForceQuery {
		return compositionDestination{}, fmt.Errorf("%w: query in composition navigation", ErrUnsupported)
	}
	part := base
	if uri.Path != "" {
		part, err = resolvePart(base, uri.EscapedPath())
		if err != nil {
			return compositionDestination{}, err
		}
	}
	result.part = part
	key := strings.ToLower(part)
	scope, exists := c.scopes[key]
	if !exists {
		part, exists := c.source.parts[key]
		if !exists {
			return compositionDestination{}, fmt.Errorf("%w: composition link target is absent", ErrInvalid)
		}
		if err := validateLinkFragment(part.media, uri.Fragment, false); err != nil {
			return compositionDestination{}, err
		}
		return result, nil
	}
	result.scoped = true
	if scope.count == 0 {
		media := fixedContentType("fixeddocument")
		if scope.kind == createdNavigationSequence {
			media = fixedContentType("fixeddocumentsequence")
		} else if scope.kind == createdNavigationPage {
			media = fixedContentType("fixedpage")
		}
		if err := validateLinkFragment(media, uri.Fragment, true); err != nil {
			return compositionDestination{}, err
		}
		return result, nil
	}
	result.page = scope.first
	if uri.Fragment == "" {
		return result, nil
	}
	if linkPageNumber(uri.Fragment) {
		if scope.kind != createdNavigationSequence {
			return compositionDestination{}, fmt.Errorf("%w: M9.8 composition page address must target the fixed document sequence", ErrInvalid)
		}
		number, err := strconv.ParseUint(uri.Fragment, 10, 64)
		if err == nil && number > 0 && number <= uint64(len(c.source.pages)) {
			result.page = int(number) - 1
		}
		return result, nil
	}
	if scope.kind == createdNavigationPage {
		return compositionDestination{}, fmt.Errorf("%w: M9.4 composition named address must target a fixed document or sequence", ErrInvalid)
	}
	page, declared, err := c.named(key, uri.Fragment, scope)
	if err != nil {
		return compositionDestination{}, err
	}
	result.page = page
	if declared {
		result.name = uri.Fragment
	}
	return result, nil
}

// named 缓存每个原始范围内首个声明，不按输出顺序或实际字形名称改变声明优先级
// 入参: key 原范围部件的小写URI, name 已解码的命名片段, scope 原始页面范围
// 返回: int 原包全局页号, bool 名称是否声明, error 预算或取消错误
func (c *compositionLinkIndex) named(key, name string, scope compositionLinkScope) (int, bool, error) {
	index, exists := c.names[key]
	if !exists {
		index = make(map[string]int)
		for page := scope.first; page < scope.first+scope.count; page++ {
			if err := c.budget.step(1); err != nil {
				return 0, false, err
			}
			for _, declared := range c.source.pages[page].LinkTargets {
				if err := c.budget.step(1); err != nil {
					return 0, false, err
				}
				if _, present := index[declared]; !present {
					index[declared] = page
				}
			}
		}
		if err := c.budget.step(0); err != nil {
			return 0, false, err
		}
		c.names[key] = index
	}
	if page, declared := index[name]; declared {
		return page, true, nil
	}
	return scope.first, false, nil
}

// target 查询已收集的原名称，不推断缺失地址，也不验证LinkTarget的可寻址范围
// 入参: page 输出全局页面实例序号, name 按源类型规范化的原名称
// 返回: string 输出名称, error 索引、缺失映射、预算或取消错误
func (n *compositionNames) target(page int, name string) (string, error) {
	if n == nil || n.budget == nil {
		return "", fmt.Errorf("%w: missing composition names", ErrInvalid)
	}
	if err := n.budget.step(1); err != nil {
		return "", err
	}
	if err := n.budget.scan(int64(len(name))); err != nil {
		return "", err
	}
	if page < 0 || page >= len(n.pages) {
		return "", fmt.Errorf("%w: composition name page index", ErrInvalid)
	}
	value, exists := n.pages[page][name]
	if !exists {
		return "", fmt.Errorf("%w: missing composition name mapping", ErrInvalid)
	}
	if err := n.budget.step(0); err != nil {
		return "", err
	}
	return value, nil
}

// document 预留全部原名称，避免生成的名称占用后续页面的原名称
// 入参: format 输出格式, document 输出文档序号, order 页面实例顺序, pages 原名称及保护状态, instances 全部页面身份, visited 页面归属检查表, preserve 是否按完整原文档保留名称
// 返回: error 归属、名称、许可、预算或取消错误
func (n *compositionNames) document(format Format, document int, order []int, pages []compositionNamePage, instances []compositionPageInstance, visited []bool, preserve bool) error {
	reserved := make(map[string]bool)
	claimed := make(map[string]bool)
	names := make(map[int][]string)
	for _, page := range order {
		if err := n.budget.step(1); err != nil {
			return err
		}
		if page < 0 || page >= len(pages) || visited[page] || instances[page].document != document {
			return fmt.Errorf("%w: composition name document pages", ErrInvalid)
		}
		visited[page] = true
		if err := n.budget.step(len(pages[page].names)); err != nil {
			return err
		}
		n.pages[page] = make(map[string]string, len(pages[page].names))
		for name := range pages[page].names {
			if err := n.budget.scan(int64(len(name))); err != nil {
				return err
			}
			reserved[name] = true
			names[page] = append(names[page], name)
		}
		var sortError error
		slices.SortFunc(names[page], func(a, b string) int {
			if sortError == nil {
				sortError = n.budget.step(1)
			}
			if sortError == nil {
				sortError = n.budget.scan(int64(len(a)) + int64(len(b)))
			}
			if sortError != nil {
				return 0
			}
			return strings.Compare(a, b)
		})
		if sortError != nil {
			return sortError
		}
	}
	counter := 0
	for _, protected := range []bool{true, false} {
		for _, page := range order {
			if err := n.budget.step(1); err != nil {
				return err
			}
			if pages[page].fixed != protected {
				continue
			}
			for _, name := range names[page] {
				if err := n.budget.step(1); err != nil {
					return err
				}
				value := name
				compatible := format == FormatOpenXPS || xmlNCName(name)
				if claimed[name] && !preserve || !compatible {
					if protected {
						return fmt.Errorf("%w: protected composition Name collision or type conversion", ErrRestricted)
					}
					prefix := name
					if !compatible {
						prefix = "Name"
					}
					for {
						if err := n.budget.step(1); err != nil {
							return err
						}
						if counter == math.MaxInt {
							return fmt.Errorf("%w: composition name counter", ErrLimit)
						}
						counter++
						suffix := "_" + strconv.Itoa(counter)
						if int64(len(prefix)) > n.budget.limits.MaxPartBytes-int64(len(suffix)) {
							return fmt.Errorf("%w: composition name length", ErrLimit)
						}
						if err := n.budget.scan(int64(len(prefix)) + int64(len(suffix))); err != nil {
							return err
						}
						value = prefix + suffix
						if !reserved[value] && !claimed[value] {
							break
						}
					}
				}
				claimed[value] = true
				n.pages[page][name] = value
			}
		}
	}
	return nil
}

// root 校验原始部件并计入扫描预算，不以过滤后的树替代保留标记
// 入参: part 原部件, local 预期根元素名称
// 返回: *xmlElement 原始元素树, error XML、支持范围、预算或取消错误
func (c *compositionNameCollector) root(part packagePart, local string) (*xmlElement, error) {
	if compositionIndexRoot(part.media) != "" {
		var index *compositionIndex
		var err error
		if c.source != nil {
			index, err = c.source.indexPart(part, c.budget)
		} else {
			index, err = newCompositionIndex(part, c.format, c.budget)
		}
		if err != nil {
			return nil, err
		}
		if err := index.inspect(c.retain, c.budget); err != nil {
			return nil, err
		}
		if c.retain {
			return index.raw, nil
		}
		return index.active, nil
	}
	if int64(len(part.data)) > c.budget.limits.MaxPartBytes {
		return nil, fmt.Errorf("%w: composition name XML size", ErrLimit)
	}
	if err := c.budget.scan(int64(len(part.data))); err != nil {
		return nil, err
	}
	nodes := 0
	tracker := newResourceMarkupScopeTracker(c.format, c.format == FormatOpenXPS, c.budget.context).withRelaxStructure(c.budget.warning != nil || (c.source != nil && c.source.warning != nil))
	visit := func(token xml.Token, node *xmlElement) error {
		if err := c.budget.step(1); err != nil {
			return err
		}
		_, _, err := tracker.visit(token, node)
		if err != nil {
			return err
		}
		if _, start := token.(xml.StartElement); start {
			nodes++
			if err := c.budget.step(len(node.Attr)); err != nil {
				return err
			}
		}
		return nil
	}
	var root *xmlElement
	var err error
	if cached := c.source.cachedXML(part, c.budget.limits); cached != nil {
		root = cached
		err = visitXMLElementTree(cached, visit)
	} else {
		root, err = decodeXMLVisit(part.data, c.budget.limits, visit)
	}
	if err != nil {
		return nil, err
	}
	if err := c.budget.step(nodes); err != nil {
		return nil, err
	}
	processed, err := preprocessXMLContext(root, compositionLayoutUnderstoodNamespaces(c.format), c.budget.context)
	if err != nil {
		return nil, err
	}
	if processed.Name != (xml.Name{Space: formatNamespace(c.format), Local: local}) {
		return nil, fmt.Errorf("%w: composition name root element", ErrInvalid)
	}
	return root, nil
}

// name 按原格式的Name类型规范化并校验名称，OpenXPS的LinkTarget不套用xs:ID
// 入参: value 原属性值, target 是否为LinkTarget声明
// 返回: string 规范化名称, error 名称、预算或取消错误
func (c *compositionNameCollector) name(value string, target bool) (string, error) {
	if err := c.budget.step(1); err != nil {
		return "", err
	}
	if err := c.budget.scan(int64(len(value))); err != nil {
		return "", err
	}
	identifier := !target || c.format != FormatOpenXPS && (c.source == nil || c.source.sourceFormat != FormatOpenXPS)
	if identifier {
		value = strings.Trim(value, " \t\r\n")
	}
	if !fixedNamePattern(value) || identifier && !xmlNCName(value) {
		return "", fmt.Errorf("%w: composition Name %q", ErrInvalid, value)
	}
	return value, nil
}

// page 收集页面中的实际名称，互斥分支合并，能够同时出现的同名标识返回错误
// 入参: part 原FixedPage部件
// 返回: map[string]bool 原名称集合, error 名称、XML、预算或取消错误
func (c *compositionNameCollector) page(part packagePart) (map[string]bool, error) {
	root, err := c.root(part, "FixedPage")
	if err != nil {
		return nil, err
	}
	result := make(map[string]bool)
	if err := c.visual(root, false, result, compatibilityScope{}); err != nil {
		return nil, err
	}
	return result, nil
}

// visual 通过分支感知MCE收集器遍历页面标识，未选分支不评估MustUnderstand或未知扩展，仅合并互斥名称
// 入参: node 原始节点, resource 是否位于资源字典内, seen 可同时存在的名称, inherited 祖先MCE规则
// 返回: error 重复声明、资源名称、MCE、预算或取消错误
func (c *compositionNameCollector) visual(node *xmlElement, resource bool, seen map[string]bool, inherited compatibilityScope) error {
	namespace := formatNamespace(c.format)
	return collectCompositionMCEIdentifiers(node, compositionMCEIdentifierConfig{
		processor:  c.mce,
		budget:     c.budget,
		duplicate:  "duplicate composition page Name",
		misplaced:  "misplaced composition MCE branch",
		altText:    "text inside composition AlternateContent",
		needChoice: "composition AlternateContent requires Choice",
		unknownNS:  "composition page element namespace",
		isResource: func(elem *xmlElement) bool {
			return elem.Name.Space == namespace && elem.Name.Local == "ResourceDictionary"
		},
		extract: func(elem *xmlElement, inResource bool) (string, bool, error) {
			if elem.Name.Space != namespace || !slices.Contains([]string{"FixedPage", "Canvas", "Path", "Glyphs"}, elem.Name.Local) {
				return "", false, nil
			}
			raw, present := elem.attribute("Name")
			if !present {
				return "", false, nil
			}
			value, err := c.name(raw, false)
			if err != nil {
				return "", false, err
			}
			if inResource {
				return "", false, fmt.Errorf("%w: duplicate or resource composition Name %q", ErrInvalid, value)
			}
			return value, true, nil
		},
	}, resource, false, seen, inherited)
}

// document 收集原文档所有保留分支中声明的页面地址，不把未声明的页面元素自动变为链接目标
// 入参: part 原FixedDocument部件
// 返回: map[string]map[string]bool 原页面小写URI到声明名称的集合, error XML、地址、名称或预算错误
func (c *compositionNameCollector) document(part packagePart) (map[string]map[string]bool, error) {
	root, err := c.root(part, "FixedDocument")
	if err != nil {
		return nil, err
	}
	result := make(map[string]map[string]bool)
	var visit func(*xmlElement, string, bool) error
	visit = func(node *xmlElement, page string, targets bool) error {
		if err := c.budget.step(1); err != nil {
			return err
		}
		if node.Name.Space == formatNamespace(c.format) {
			switch node.Name.Local {
			case "PageContent":
				value, exists := node.attribute("Source")
				if !exists {
					return fmt.Errorf("%w: composition PageContent Source", ErrInvalid)
				}
				if err := c.budget.scan(int64(len(value))); err != nil {
					return err
				}
				resolved, err := resolvePart(part.name, value)
				if err != nil {
					return err
				}
				page, targets = strings.ToLower(resolved), false
			case "PageContent.LinkTargets":
				targets = true
			case "LinkTarget":
				value, exists := node.attribute("Name")
				if page == "" || !targets || !exists {
					return fmt.Errorf("%w: composition LinkTarget declaration", ErrInvalid)
				}
				name, err := c.name(value, true)
				if err != nil {
					return err
				}
				if result[page] == nil {
					result[page] = make(map[string]bool)
				}
				result[page][name] = true
			}
		}
		for _, child := range node.Children {
			if err := visit(child, page, targets); err != nil {
				return err
			}
		}
		return nil
	}
	if err := visit(root, "", false); err != nil {
		return nil, err
	}
	return result, nil
}

// rewrite 将原始导航绑定映射到输出页面或资源，目标绑定未变时保留原URI
// 入参: source 源快照序号, original 原地址基准, destination 输出地址基准, value 原始导航, current 当前页面实例，非页面为-1, resources 当前作用域的资源映射
// 返回: string 输出URI, bool 是否修改, error 缺失目标、名称、地址、预算或取消错误
func (c *compositionNavigation) rewrite(source int, original, destination, value string, current int, resources map[string]string) (string, bool, error) {
	if c == nil || c.plan == nil || source < 0 || source >= len(c.sources) || c.sources[source] == nil || current < -1 || current >= len(c.plan.pages) || current >= 0 && c.plan.pages[current].source != source {
		return "", false, fmt.Errorf("%w: composition navigation context", ErrInvalid)
	}
	b := c.plan.budget
	if err := b.scan(int64(len(destination))); err != nil {
		return "", false, err
	}
	destination, err := opcPartName(destination)
	if err != nil {
		return "", false, err
	}
	binding, err := c.sources[source].resolve(original, value)
	if err != nil {
		return "", false, err
	}
	if binding.external {
		return value, false, nil
	}
	uri, err := url.Parse(binding.uri)
	if err != nil {
		return "", false, err
	}
	target, fragment, name, page := "", "", "", -1
	if binding.scoped {
		if binding.page < 0 {
			return "", false, fmt.Errorf("%w: composition navigation targets an empty original scope", ErrUnsupported)
		}
		page, err = c.plan.target(source, binding.page, current)
		if err != nil {
			return "", false, err
		}
		if page < 0 {
			return "", false, fmt.Errorf("%w: composition navigation targets an omitted page", ErrUnsupported)
		}
		instance := c.plan.pages[page]
		target = instance.reference.Part
		scope := c.sources[source].scopes[strings.ToLower(binding.part)]
		switch {
		case binding.name != "":
			var exists bool
			name, exists = c.pages[page][binding.name]
			if !exists {
				return "", false, fmt.Errorf("%w: composition navigation target name", ErrInvalid)
			}
			fragment, err = compositionNavigationFragment(name, b)
			if err != nil {
				return "", false, err
			}
			target = c.plan.documents[instance.document].part
		case linkPageNumber(uri.Fragment):
			target, fragment = c.plan.sequence, strconv.Itoa(page+1)
		case uri.Fragment == "" && scope.kind == createdNavigationDocument && instance.position == 0:
			target = c.plan.documents[instance.document].part
		case uri.Fragment == "" && scope.kind == createdNavigationSequence && page == 0:
			target = c.plan.sequence
		}
	} else {
		var exists bool
		target, exists = resources[strings.ToLower(binding.part)]
		if !exists {
			return "", false, fmt.Errorf("%w: composition navigation resource mapping", ErrUnsupported)
		}
		if err := b.scan(int64(len(target))); err != nil {
			return "", false, err
		}
		target, err = opcPartName(target)
		if err != nil {
			return "", false, err
		}
		if _, layout := c.output.scopes[strings.ToLower(target)]; layout {
			return "", false, fmt.Errorf("%w: composition resource navigation maps to primary layout", ErrInvalid)
		}
		fragment = uri.EscapedFragment()
	}
	maximum := min(b.limits.MaxPartBytes, b.limits.MaxPackageBytes, int64(math.MaxInt))
	size := int64(len(target))
	if fragment != "" {
		if int64(len(fragment))+1 > maximum-size {
			return "", false, fmt.Errorf("%w: composition navigation URI size", ErrLimit)
		}
		size += int64(len(fragment)) + 1
	}
	if size > maximum {
		return "", false, fmt.Errorf("%w: composition navigation URI size", ErrLimit)
	}
	for _, part := range []string{destination, target} {
		key := strings.ToLower(part)
		if _, exists := c.output.source.parts[key]; !exists {
			if err := b.step(1); err != nil {
				return "", false, err
			}
			if len(c.output.source.parts) >= b.limits.MaxPartCount {
				return "", false, fmt.Errorf("%w: composition navigation part count", ErrLimit)
			}
			c.output.source.parts[key] = packagePart{name: part}
		}
	}
	actual, err := c.output.resolve(destination, value)
	if err != nil && errors.Is(err, ErrLimit) {
		return "", false, err
	}
	if late := b.step(0); late != nil {
		return "", false, late
	}
	if err == nil && (binding.scoped && actual.scoped && actual.page == page && actual.name == name || !binding.scoped && !actual.scoped && strings.EqualFold(actual.part, target)) {
		return value, false, nil
	}
	result := target
	if fragment != "" {
		result += "#" + fragment
	}
	if err := b.scan(int64(len(result))); err != nil {
		return "", false, err
	}
	return result, result != value, nil
}

// printResources 解析标准打印票据或能力文档的包内资源定位，保留原字节及模型路径
// 入参: part 已独立读取的标准元数据
// 返回: error Framework、资源、媒体类型、预算或取消错误
func (s *compositionCapture) printResources(part packagePart) error {
	known, capabilities := printResourceMedia(part.media)
	if !known {
		return nil
	}
	key := strings.ToLower(part.name)
	references, cached := s.source.printResources[key]
	if cached && !s.source.retained[key] {
		return nil
	}
	if !cached {
		if err := s.budget.scan(int64(len(part.data))); err != nil {
			return err
		}
		options := &PrintSettingsOptions{Limits: s.budget.limits}
		var model *PrintSettings
		var err error
		if capabilities {
			var value *PrintCapabilities
			value, err = ParsePrintCapabilities(s.budget.context, part.data, options)
			if err == nil {
				model = &PrintSettings{Version: value.Version, Elements: value.Elements}
			}
		} else {
			model, err = ParsePrintSettings(s.budget.context, part.data, options)
		}
		if err != nil {
			return err
		}
		var charge func([]PrintSetting) error
		charge = func(settings []PrintSetting) error {
			if err := s.budget.step(len(settings)); err != nil {
				return err
			}
			for _, setting := range settings {
				if err := charge(setting.Children); err != nil {
					return err
				}
			}
			return nil
		}
		if err := charge(model.Elements); err != nil {
			return err
		}
		references, err = collectPrintResourceReferences(s.budget.context, printResourceDocument{model: model, capabilities: capabilities, part: part.name}, options)
		if err != nil {
			return err
		}
	}
	for _, reference := range references {
		if err := s.budget.step(1); err != nil {
			return err
		}
		if err := s.budget.scan(int64(len(reference.uri))); err != nil {
			return err
		}
		if reference.kind == printResourceProfile {
			media, err := s.reader.pkg.contentType(reference.uri)
			if err != nil {
				return err
			}
			if !requiredResourceMedia(requiredProfile, media) {
				return &PartError{Part: reference.uri, Err: fmt.Errorf("%w: print color profile content type", ErrInvalid)}
			}
			if err := s.dependency(part.name, reference.uri, ""); err != nil {
				return err
			}
			key := strings.ToLower(reference.uri)
			if s.profiles[key] {
				continue
			}
			value, err := s.load(reference.uri)
			if err != nil {
				return err
			}
			if _, err := parseICCProfile(value.data); err != nil {
				return &PartError{Part: reference.uri, Err: err}
			}
			s.profiles[key] = true
		} else if reference.kind == printResourceContent {
			if err := s.auxiliaryResource(reference.uri, ""); err != nil {
				return err
			}
			if s.source.retained[key] {
				if err := s.retain(reference.uri, ""); err != nil {
					return err
				}
			}
		} else {
			return fmt.Errorf("%w: unclassified print resource", ErrInvalid)
		}
	}
	if err := s.budget.step(0); err != nil {
		return err
	}
	s.source.printResources[key] = references
	return nil
}

// auxiliaryResource 跟随显式横幅、封面或错误页内容，辅助布局不加入选定的阅读页序
// 入参: part 包根部件URI, required 子布局要求的类型，空值不限定内容种类
// 返回: error 来源、类型、引用、预算或取消错误
func (s *compositionCapture) auxiliaryResource(part, required string) error {
	if err := s.budget.step(1); err != nil {
		return err
	}
	media, err := s.reader.pkg.contentType(part)
	if err != nil {
		return err
	}
	if required != "" && !strings.EqualFold(media, fixedContentType(required)) {
		return &PartError{Part: part, Err: fmt.Errorf("%w: auxiliary layout content type", ErrInvalid)}
	}
	role := createdNavigationOther
	for _, entry := range []struct {
		name string
		kind createdNavigationKind
	}{
		{"fixedpage", createdNavigationPage},
		{"fixeddocument", createdNavigationDocument},
		{"fixeddocumentsequence", createdNavigationSequence},
	} {
		if strings.EqualFold(media, fixedContentType(entry.name)) {
			role = entry.kind
			break
		}
	}
	if role != createdNavigationOther {
		key := strings.ToLower(part)
		promoted := !s.source.auxiliary[key]
		s.source.auxiliary[key], s.layout[key], s.roles.parts[key] = true, true, role
		if _, loaded := s.source.parts[key]; promoted && loaded && role != createdNavigationPage {
			s.queue = append(s.queue, compositionSourcePart{part: s.reader.pkg.names[key]})
		}
	}
	return s.add(part, "")
}

// add 校验硬依赖的快照身份及预期媒体类型，同一部件只入队一次
// 入参: name 规范部件URI, media 要求的媒体类型，空值不限定
// 返回: error 快照缺失、类型、身份或预算错误
func (g *compositionProtectionGraph) add(name, media string) error {
	if err := g.budget.step(1); err != nil {
		return err
	}
	if err := g.budget.scan(int64(len(name))); err != nil {
		return err
	}
	canonical, err := opcPartName(name)
	if err != nil {
		return err
	}
	key := strings.ToLower(canonical)
	part, exists := g.source.parts[key]
	if !exists {
		return &PartError{Part: canonical, Err: fmt.Errorf("%w: missing protected snapshot dependency", ErrInvalid)}
	}
	actual, err := opcPartName(part.name)
	if err != nil || !strings.EqualFold(actual, canonical) || part.media == "" || opcRelationshipName(actual) || strings.EqualFold(actual, opcTypesName) {
		return fmt.Errorf("%w: protected snapshot identity", ErrInvalid)
	}
	if media != "" && !strings.EqualFold(media, part.media) {
		return &PartError{Part: part.name, Err: fmt.Errorf("%w: protected dependency content type", ErrInvalid)}
	}
	if int64(len(part.data)) > g.budget.limits.MaxPartBytes {
		return fmt.Errorf("%w: protected snapshot part bytes", ErrLimit)
	}
	if !g.parts[key] {
		if len(g.parts) >= g.budget.limits.MaxPartCount {
			return fmt.Errorf("%w: protected snapshot part count", ErrLimit)
		}
		g.parts[key] = true
		g.queue = append(g.queue, key)
	}
	return nil
}

// markup 按原标记语义展开全部已知保留分支，不从导航或消费页号推断硬依赖
// 入参: part 已确认身份的快照部件
// 返回: error XML、未支持语义、缺失依赖或预算错误
func (g *compositionProtectionGraph) markup(part packagePart) error {
	knownPrint, capabilities := printResourceMedia(part.media)
	layout, err := fontUsageMarkup(part.media)
	definition := g.source.isSignatureDefinitionsPart(strings.ToLower(part.name), part.media)
	if err != nil && !knownPrint && !definition {
		return err
	}
	if !layout && !knownPrint && !definition {
		if compositionXML(part.media) {
			return fmt.Errorf("%w: protected XML dependency semantics", ErrUnsupported)
		}
		return g.budget.step(0)
	}
	limit := g.budget.limits.MaxPartBytes
	if !layout {
		limit = min(limit, g.budget.limits.MaxMetadataBytes)
	}
	if int64(len(part.data)) > limit {
		return fmt.Errorf("%w: protected markup bytes", ErrLimit)
	}
	var index *compositionIndex
	if compositionIndexRoot(part.media) != "" {
		index, err = g.source.indexPart(part, g.budget)
		if err != nil {
			return err
		}
		if err := index.inspect(true, g.budget); err != nil {
			return err
		}
	} else {
		if err := g.budget.scan(int64(len(part.data))); err != nil {
			return err
		}
	}
	nodes := 0
	var printVersion uint32
	tracker := newResourceMarkupScopeTracker(g.source.format, g.source.format == FormatOpenXPS, g.budget.context).withRelaxStructure(g.budget.warning != nil || g.source.warning != nil)
	visit := func(token xml.Token, node *xmlElement) error {
		if err := g.budget.step(1); err != nil {
			return err
		}
		if !knownPrint && !definition && index == nil {
			skip, _, err := tracker.visit(token, node)
			if err != nil {
				if errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
					return err
				}
				if errors.Is(err, ErrInvalid) || errors.Is(err, ErrLimit) || errors.Is(err, ErrUnsupported) {
					return fmt.Errorf("protected markup semantics: %w", err)
				}
				return fmt.Errorf("%w: protected markup semantics: %w", ErrUnsupported, err)
			}
			if _, start := token.(xml.StartElement); !start {
				return nil
			}
			nodes++
			if err := g.attributes(node); err != nil {
				return err
			}
			if skip {
				return nil
			}
		} else {
			if _, start := token.(xml.StartElement); !start {
				return nil
			}
			nodes++
			if err := g.attributes(node); err != nil {
				return err
			}
			if knownPrint {
				if printVersion == 0 {
					if node.Name.Space == printFramework2NS {
						printVersion = 2
					} else if node.Name.Space == printFrameworkNS {
						printVersion = 1
					}
				}
				return compositionPrintRepresentable(node, printVersion, capabilities)
			}
			if definition {
				return g.definition(node)
			}
		}
		for _, attr := range node.Attr {
			if node.Name.Space == formatNamespace(g.source.format) && attr.Name == (xml.Name{Local: "Source"}) {
				kind := ""
				if node.Name.Local == "PageContent" {
					kind = "fixedpage"
				} else if node.Name.Local == "DocumentReference" {
					kind = "fixeddocument"
				}
				if kind != "" {
					target, err := resolvePart(part.name, attr.Value)
					if err != nil {
						return err
					}
					if err := g.add(target, fixedContentType(kind)); err != nil {
						return err
					}
				}
			}
			references, err := resourceAttributeReferences(node, attr)
			if err != nil {
				return err
			}
			for _, ref := range references {
				target, err := resolvePart(part.name, ref.uri)
				if err != nil {
					return err
				}
				if err := g.add(target, ""); err != nil {
					return err
				}
				if !requiredResourceMedia(ref.kind, g.source.parts[strings.ToLower(target)].media) {
					return fmt.Errorf("%w: protected resource content type", ErrInvalid)
				}
			}
		}
		return nil
	}
	var root *xmlElement
	if index != nil {
		root = index.raw
		err = index.visit(root, visit)
	} else if cached := g.source.cachedXML(part, g.budget.limits); cached != nil {
		root = cached
		err = visitXMLElementTree(cached, visit)
	} else {
		root, err = decodeXMLVisit(part.data, g.budget.limits, visit)
	}
	if err != nil || !knownPrint {
		return err
	}
	if err := g.budget.step(nodes); err != nil {
		return err
	}
	options := printSettingsConfig{PrintSettingsOptions: PrintSettingsOptions{Limits: g.budget.limits}, context: g.budget.context}
	model, err := parsePrintDocument(root, options, capabilities)
	if err != nil {
		return err
	}
	if err := g.budget.step(nodes); err != nil {
		return err
	}
	refs, err := collectPrintResourceReferences(g.budget.context, printResourceDocument{model: model, capabilities: capabilities, part: part.name}, &options.PrintSettingsOptions)
	if err != nil {
		return err
	}
	for _, ref := range refs {
		if err := g.add(ref.uri, ""); err != nil {
			return err
		}
		if ref.kind == printResourceProfile && !requiredResourceMedia(requiredProfile, g.source.parts[strings.ToLower(ref.uri)].media) {
			return fmt.Errorf("%w: protected print profile content type", ErrInvalid)
		}
		if ref.kind != printResourceContent && ref.kind != printResourceProfile {
			return fmt.Errorf("%w: protected print resource kind", ErrUnsupported)
		}
	}
	return nil
}

// relationships 从关系原文展开各已知分支的内部边，不以消费后的关系缓存代替原文
// 入参: source 已确认身份的关系源部件
// 返回: error 关系原文缺失、未支持语义、目标或预算错误
func (g *compositionProtectionGraph) relationships(source packagePart) error {
	name := createdRelationshipPart(source.name)
	key := strings.ToLower(name)
	part, exists := g.source.parts[key]
	if !exists {
		if _, indexed := g.source.relationships[strings.ToLower(source.name)]; indexed {
			return &PartError{Part: name, Err: fmt.Errorf("%w: missing protected relationship markup", ErrInvalid)}
		}
		return g.budget.step(0)
	}
	if !strings.EqualFold(part.name, name) || !strings.EqualFold(part.media, opcRelsType) {
		return fmt.Errorf("%w: protected relationship identity", ErrInvalid)
	}
	if len(g.parts) >= g.budget.limits.MaxPartCount || int64(len(part.data)) > min(g.budget.limits.MaxMetadataBytes, g.budget.limits.MaxPartBytes) {
		return fmt.Errorf("%w: protected relationship size", ErrLimit)
	}
	g.parts[key] = true
	if err := g.budget.scan(int64(len(part.data))); err != nil {
		return err
	}
	_, err := decodeXMLVisit(part.data, g.budget.limits, func(token xml.Token, node *xmlElement) error {
		if err := g.budget.step(1); err != nil {
			return err
		}
		if _, start := token.(xml.StartElement); !start {
			return nil
		}
		if err := g.attributes(node); err != nil {
			return err
		}
		if err := resourceRelationshipNode(node); err != nil {
			return err
		}
		if node.Name != (xml.Name{Space: opcRelsNS, Local: "Relationship"}) {
			return nil
		}
		attributes, err := opcMetadataAttributes(node, opcRelsNS)
		if err != nil {
			return err
		}
		relation, err := parseRelationship(source.name, xml.StartElement{Name: node.Name, Attr: node.Attr}, attributes, make(map[string]bool))
		if err != nil {
			return err
		}
		if relation.Type == formatNamespace(g.source.format)+"/restricted-font" {
			if !strings.EqualFold(source.media, fixedContentType("fixeddocument")) || relation.TargetMode != TargetModeInternal {
				return fmt.Errorf("%w: protected restricted font relationship", ErrInvalid)
			}
			if _, root := g.roots[strings.ToLower(source.name)]; root {
				g.roots[strings.ToLower(source.name)] = true
			}
		}
		if relation.TargetMode == TargetModeExternal {
			return nil
		}
		target, err := resolvePart(source.name, relation.Target)
		if err != nil {
			return err
		}
		if err := g.add(target, ""); err != nil {
			return err
		}
		if relation.Type == formatNamespace(g.source.format)+"/printticket" {
			if known, _ := printResourceMedia(g.source.parts[strings.ToLower(target)].media); !known {
				return fmt.Errorf("%w: protected custom print ticket dependencies", ErrUnsupported)
			}
		}
		if relation.Type == formatNamespace(g.source.format)+"/restricted-font" && !requiredResourceMedia(requiredFont, g.source.parts[strings.ToLower(target)].media) {
			return fmt.Errorf("%w: protected restricted font content type", ErrInvalid)
		}
		return nil
	})
	if err != nil {
		return &PartError{Part: name, Err: err}
	}
	return nil
}

// attributes 累计原始属性的工作和扫描字节，不依赖各语法解析器的局部计数代替共享预算
// 入参: node 原始节点
// 返回: error 预算或取消错误
func (g *compositionProtectionGraph) attributes(node *xmlElement) error {
	if err := g.budget.step(len(node.Attr)); err != nil {
		return err
	}
	for _, attribute := range node.Attr {
		if attribute.Name.Space == mcNamespace && !slices.Contains([]string{"Ignorable", "MustUnderstand", "ProcessContent", "PreserveElements", "PreserveAttributes"}, attribute.Name.Local) {
			return fmt.Errorf("%w: protected compatibility attribute", ErrUnsupported)
		}
		if err := g.budget.scan(int64(len(attribute.Value))); err != nil {
			return err
		}
	}
	if node.Name.Space == mcNamespace && !slices.Contains([]string{"AlternateContent", "Choice", "Fallback"}, node.Name.Local) {
		return fmt.Errorf("%w: protected compatibility element", ErrUnsupported)
	}
	return nil
}

// definition 识别签署请求中的已知非资源字段，不跟随可选页面位置或猜测扩展语义
// 入参: node 原始请求节点
// 返回: error 未支持元素、属性或兼容分支错误
func (g *compositionProtectionGraph) definition(node *xmlElement) error {
	namespace := formatNamespace(g.source.format) + "/signature-definitions"
	if node.Name.Space == mcNamespace {
		if !slices.Contains([]string{"AlternateContent", "Choice", "Fallback"}, node.Name.Local) {
			return fmt.Errorf("%w: protected signature compatibility element", ErrUnsupported)
		}
		if node.Name.Local == "Choice" {
			value, _ := node.attribute("Requires")
			for _, prefix := range compatibilityWords(value) {
				if node.Namespaces[prefix] != namespace {
					return fmt.Errorf("%w: protected signature compatibility requirement", ErrUnsupported)
				}
			}
		}
	} else if node.Name.Space != namespace || !slices.Contains([]string{"SignatureDefinitions", "SignatureDefinition", "SpotLocation", "Intent", "SignBy", "SigningLocation"}, node.Name.Local) {
		return fmt.Errorf("%w: protected signature definition element", ErrUnsupported)
	}
	for _, attr := range node.Attr {
		if attr.Name.Space == xmlnsNamespace || attr.Name == (xml.Name{Local: "xmlns"}) || attr.Name.Space == mcNamespace || attr.Name == (xml.Name{Space: xmlNamespace, Local: "lang"}) {
			continue
		}
		allowed := node.Name.Space == mcNamespace && node.Name.Local == "Choice" && attr.Name == (xml.Name{Local: "Requires"})
		allowed = allowed || node.Name.Local == "SignatureDefinition" && attr.Name.Space == "" && slices.Contains([]string{"SpotID", "SignerName"}, attr.Name.Local)
		allowed = allowed || node.Name.Local == "SpotLocation" && attr.Name.Space == "" && slices.Contains([]string{"PageURI", "StartX", "StartY"}, attr.Name.Local)
		if !allowed {
			return fmt.Errorf("%w: protected signature definition attribute", ErrUnsupported)
		}
	}
	return nil
}

// cachedXML 按不可变切片底层地址与上限兼容性查询部件的已解码只读XML树，绝不修改源快照
// 入参: part 目标原始部件, limits 当前调用方资源上限
// 返回: *xmlElement 只读XML根，未命中或上限更严格时返回nil
func (s *compositionSource) cachedXML(part packagePart, limits Limits) *xmlElement {
	if s == nil || len(s.parsedXML) == 0 || len(part.data) == 0 {
		return nil
	}
	entry := s.parsedXML[strings.ToLower(part.name)]
	if entry == nil || entry.raw == nil || len(entry.data) != len(part.data) || &entry.data[0] != &part.data[0] {
		return nil
	}
	if limits.MaxXMLNodes < entry.limits.MaxXMLNodes || limits.MaxXMLDepth < entry.limits.MaxXMLDepth || limits.MaxXMLBindings < entry.limits.MaxXMLBindings {
		return nil
	}
	return entry.raw
}

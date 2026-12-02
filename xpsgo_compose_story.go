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
	"cmp"
	"context"
	"encoding/xml"
	"fmt"
	"maps"
	"math"
	"slices"
	"strconv"
	"strings"
)

// compositionStories 保存独立的故事投影，保留标记要求写出方沿用原部件而非重编码模型
type compositionStories struct {
	documents     []*DocumentStructure
	fragments     []*StoryFragments
	outlines      [][]compositionStoryOrigin
	keepDocuments []bool
	keepFragments []bool
}

// compositionStoryOrigin 保存目录条目的原始URI基准
type compositionStoryOrigin struct {
	source int
	part   string
}

// compositionStoryDocument 区分不同源包及同一包内的固定文档
type compositionStoryDocument struct {
	source   int
	document int
}

// compositionStoryInput 缓存一个原文档的标准模型及其选中页面，不推断未捕获页面的内容
type compositionStoryInput struct {
	structure         *DocumentStructure
	fragments         map[int]*StoryFragments
	locations         map[contentFragmentKey][]int
	extended          bool
	extendedFragments map[int]bool
	crossDialect      bool
	crossFragments    map[int]bool
}

// compositionStoryProjector 按输出文档协调故事身份，并共享组合预算
type compositionStoryProjector struct {
	plan    *compositionPlan
	names   *compositionNames
	result  *compositionStories
	inputs  map[compositionStoryDocument]*compositionStoryInput
	visuals map[compositionPageKey]map[string]bool
}

// compositionStoryNames 在一个故事作用域预留原名并分配副本名称
type compositionStoryNames struct {
	reserved map[string]bool
	used     map[string]bool
	next     int
}

// compositionStoryOccurrence 记录投影引用的原声明位置及输出片段位置
type compositionStoryOccurrence struct {
	ordinal  int
	page     int
	fragment int
}

// compositionStoryBoundary 保存片段两端的断点及必须保持续接的边界
type compositionStoryBoundary struct {
	breaks [2]bool
	joined [2]bool
}

// compositionSignatureKey 区分不同来源中的签署请求部件，同一原件的多个文档关联共用身份
type compositionSignatureKey struct {
	source int
	part   string
}

// compositionSignaturePart 保存原始各已知分支的请求标识及受保护状态
type compositionSignaturePart struct {
	key       compositionSignatureKey
	names     []string
	protected bool
}

// compositionSignatures 协调新包中的全局SpotID，不继承或伪造原包的真实数字签名
type compositionSignatures struct {
	parts  map[compositionSignatureKey]map[string]string
	budget *compositionBudget
}

// compositionSignatureMarkupOptions 提供签署标识与可选页面位置及仿射变换改写回调，非空变换同步改写StartX/StartY坐标，空回调保留原值
type compositionSignatureMarkupOptions struct {
	format        Format
	part          string
	budget        *compositionBudget
	id            func(string) (string, error)
	spotTransform func(string) (string, *Matrix, bool, error)
}

// newCompositionStories 投影作者声明的故事与片段，不分配部件URI或修改快照和规划
// 入参: plan 页面组合规划, names 与规划对应的页面名称映射
// 返回: *compositionStories 独立投影，失败为nil, error 关联、许可、支持范围、预算或取消错误
func newCompositionStories(plan *compositionPlan, names *compositionNames) (*compositionStories, error) {
	if plan == nil || plan.budget == nil || names == nil || names.budget != plan.budget || len(names.pages) != len(plan.pages) {
		return nil, fmt.Errorf("%w: composition story input", ErrInvalid)
	}
	if err := plan.budget.step(len(plan.documents) + len(plan.pages)); err != nil {
		return nil, err
	}
	g := &compositionStoryProjector{plan: plan, names: names, inputs: make(map[compositionStoryDocument]*compositionStoryInput), visuals: make(map[compositionPageKey]map[string]bool), result: &compositionStories{documents: make([]*DocumentStructure, len(plan.documents)), fragments: make([]*StoryFragments, len(plan.pages)), outlines: make([][]compositionStoryOrigin, len(plan.documents)), keepDocuments: make([]bool, len(plan.documents)), keepFragments: make([]bool, len(plan.pages))}}
	for document := range plan.documents {
		if err := g.document(document); err != nil {
			return nil, err
		}
	}
	if err := plan.budget.step(0); err != nil {
		return nil, err
	}
	return g.result, nil
}

// root 从实际关系和原始字节读取结构，兼容性过滤不会被误作原文完整保留
// 入参: source 源包序号, owner 所属部件, kind 关系类型, local 预期根元素名
// 返回: string 原部件URI, *xmlElement 标准消费树, bool 是否含模型不能保留的标记, error 关联或解析错误
func (g *compositionStoryProjector) root(source int, owner, kind, local string) (string, *xmlElement, bool, error) {
	s := g.plan.sources[source]
	part := ""
	for _, relation := range s.relationships[strings.ToLower(owner)] {
		if err := g.plan.budget.step(1); err != nil {
			return "", nil, false, err
		}
		if err := g.plan.budget.scan(int64(len(relation.Type)) + int64(len(relation.Target)) + int64(len(relation.TargetMode))); err != nil {
			return "", nil, false, err
		}
		if relation.Type != formatNamespace(s.format)+"/"+kind {
			continue
		}
		if relation.TargetMode != TargetModeInternal {
			return "", nil, false, fmt.Errorf("%w: external composition story", ErrInvalid)
		}
		target, err := resolvePart(owner, relation.Target)
		if err != nil {
			return "", nil, false, err
		}
		if part != "" && !strings.EqualFold(part, target) {
			return "", nil, false, fmt.Errorf("%w: multiple composition story targets", ErrInvalid)
		}
		part = target
	}
	if part == "" {
		return "", nil, false, nil
	}
	value, exists := s.parts[strings.ToLower(part)]
	if !exists || !strings.EqualFold(value.name, part) || !strings.EqualFold(value.media, fixedContentType(kind)) {
		return "", nil, false, &PartError{Part: part, Err: fmt.Errorf("%w: composition story part or content type", ErrInvalid)}
	}
	if int64(len(value.data)) > g.plan.budget.limits.MaxPartBytes {
		return "", nil, false, fmt.Errorf("%w: composition story XML bytes", ErrLimit)
	}
	if err := g.plan.budget.scan(int64(len(value.data))); err != nil {
		return "", nil, false, err
	}
	warn := s.warning
	if g.plan.explicitWarning || warn == nil {
		warn = g.plan.warning
	}
	relax := warn != nil
	extended := false
	root, err := decodeXMLVisit(value.data, g.plan.budget.limits, func(token xml.Token, node *xmlElement) error {
		if err := g.plan.budget.step(1); err != nil {
			return err
		}
		if _, start := token.(xml.StartElement); start {
			if err := g.plan.budget.step(len(node.Attr) + 1); err != nil {
				return err
			}
			if !matchStructureNamespace(node.Name.Space, s.format, relax) {
				extended = true
			}
			for _, attr := range node.Attr {
				if attr.Name.Space != "" && attr.Name.Space != xmlnsNamespace && attr.Name.Space != xmlNamespace {
					extended = true
				}
			}
		}
		return nil
	})
	if err == nil {
		root, err = preprocessXMLContext(root, structureNamespaces(s.format, relax), g.plan.budget.context)
	}
	if err != nil {
		return "", nil, false, &PartError{Part: part, Err: err}
	}
	if !matchStructureNamespace(root.Name.Space, s.format, relax) || root.Name.Local != local {
		return "", nil, false, &PartError{Part: part, Err: fmt.Errorf("%w: composition story root", ErrInvalid)}
	}
	if root.Name.Space != structureNamespace(s.format) {
		emitWarning(warn, Diagnostic{Part: part, Element: root.Name.Local, Message: fmt.Sprintf("cross-dialect structure namespace %q used in %s document", root.Name.Space, s.format)})
	}
	return part, root, extended, nil
}

// input 建立原文档的故事索引，缺少片段不会被替换为空片段
// 入参: key 原包及原文档身份
// 返回: *compositionStoryInput 缓存模型, error 结构、引用、预算或取消错误
func (g *compositionStoryProjector) input(key compositionStoryDocument) (*compositionStoryInput, error) {
	if value, exists := g.inputs[key]; exists {
		return value, nil
	}
	s := g.plan.sources[key.source]
	document := s.documents[key.document]
	value := &compositionStoryInput{fragments: make(map[int]*StoryFragments), locations: make(map[contentFragmentKey][]int), extendedFragments: make(map[int]bool), crossFragments: make(map[int]bool)}
	part, root, extended, err := g.root(key.source, document.Part, "documentstructure", "DocumentStructure")
	if err != nil {
		return nil, err
	}
	value.extended = extended
	known := make(map[string]bool)
	if root != nil {
		value.crossDialect = root.Name.Space != structureNamespace(g.plan.format)
		value.structure, err = parseDocumentStructure(root, root.Name.Space, len(document.Pages))
		if err != nil {
			return nil, &PartError{Part: part, Err: err}
		}
		value.structure.Part = part
		for _, story := range value.structure.Stories {
			known[story.Name] = true
		}
	}
	first := g.plan.indices[key.source].starts[key.document]
	fragmentNames := make(map[contentFragmentKey]bool)
	for local, page := range document.Pages {
		if err := g.plan.budget.step(1); err != nil {
			return nil, err
		}
		if !s.selected[first+local] {
			continue
		}
		part, root, extended, err := g.root(key.source, page.Part, "storyfragments", "StoryFragments")
		if err != nil {
			return nil, err
		}
		value.extendedFragments[first+local] = extended
		if root == nil {
			continue
		}
		value.crossFragments[first+local] = root.Name.Space != structureNamespace(g.plan.format)
		fragments, err := parseStoryFragments(root, root.Name.Space, g.plan.budget.limits.MaxXMLDepth)
		if err != nil {
			return nil, &PartError{Part: part, Err: err}
		}
		fragments.Part, value.fragments[first+local] = part, fragments
		for index, fragment := range fragments.Fragments {
			if err := g.plan.budget.step(1); err != nil {
				return nil, err
			}
			if fragment.StoryName == nil {
				continue
			}
			if !known[*fragment.StoryName] {
				return nil, &PartError{Part: part, Err: fmt.Errorf("%w: undefined composition story %q", ErrInvalid, *fragment.StoryName)}
			}
			location := contentFragmentKey{page: local, story: *fragment.StoryName}
			value.locations[location] = append(value.locations[location], index)
			if fragment.FragmentName != nil {
				location.named, location.name = true, *fragment.FragmentName
				value.locations[location] = append(value.locations[location], index)
				location.page = -1
				if fragmentNames[location] {
					return nil, fmt.Errorf("%w: duplicate composition fragment name", ErrInvalid)
				}
				fragmentNames[location] = true
			}
		}
	}
	if value.structure != nil {
		for _, story := range value.structure.Stories {
			for _, reference := range story.Fragments {
				if err := g.plan.budget.step(1); err != nil {
					return nil, err
				}
				if !s.selected[first+reference.PageNumber-1] {
					continue
				}
				location := compositionStoryLocation(story.Name, reference)
				if len(value.locations[location]) != 1 {
					return nil, &PartError{Part: value.structure.Part, Err: fmt.Errorf("%w: missing or ambiguous composition fragment", ErrInvalid)}
				}
			}
		}
	}
	g.inputs[key] = value
	return value, nil
}

// compositionStoryLocation 保留引用名称的省略状态，不把空字符串当作缺省名
// 入参: story 故事名, reference 原片段引用
// 返回: contentFragmentKey 文档内片段定位键
func compositionStoryLocation(story string, reference StoryFragmentReference) contentFragmentKey {
	key := contentFragmentKey{page: reference.PageNumber - 1, story: story}
	if reference.FragmentName != nil {
		key.named, key.name = true, *reference.FragmentName
	}
	return key
}

// allocate 先保留原名称的首次使用，再为重复身份选择不占用其他原名的名称
// 入参: original 原名称, budget 共享预算
// 返回: string 当前身份的独立名称, error 预算或取消错误
func (n *compositionStoryNames) allocate(original string, budget *compositionBudget) (string, error) {
	if err := budget.step(1); err != nil {
		return "", err
	}
	if err := budget.scan(int64(len(original))); err != nil {
		return "", err
	}
	if !n.used[original] {
		n.used[original] = true
		return original, nil
	}
	for {
		if err := budget.step(1); err != nil {
			return "", err
		}
		if n.next == math.MaxInt {
			return "", fmt.Errorf("%w: composition story name count", ErrLimit)
		}
		n.next++
		name := original + "_" + strconv.Itoa(n.next)
		if err := budget.scan(int64(len(name))); err != nil {
			return "", err
		}
		if !n.reserved[name] && !n.used[name] {
			n.used[name] = true
			return name, nil
		}
	}
}

// document 将各原文档作为独立故事域投影到一个输出文档，不按页面位置重排原故事
// 入参: index 输出文档序号
// 返回: error 原结构、投影、许可、预算或取消错误
func (g *compositionStoryProjector) document(index int) error {
	destination := g.plan.documents[index]
	var order []compositionStoryDocument
	inputs := make(map[compositionStoryDocument]*compositionStoryInput)
	pages := make(map[compositionStoryDocument]map[int][]int)
	outputs := make(map[compositionStoryDocument][]int)
	identity := destination.complete && g.plan.sources[destination.source].format == g.plan.format
	protected := false
	extended := false
	for _, output := range destination.pages {
		if err := g.plan.budget.step(1); err != nil {
			return err
		}
		instance := g.plan.pages[output]
		document, _, err := g.plan.documentPage(instance.source, instance.index)
		if err != nil {
			return err
		}
		key := compositionStoryDocument{source: instance.source, document: document}
		if _, exists := inputs[key]; !exists {
			input, err := g.input(key)
			if err != nil {
				return err
			}
			inputs[key], pages[key] = input, make(map[int][]int)
			order = append(order, key)
		}
		if structure := inputs[key].structure; structure != nil {
			protected = protected || g.fixed(key.source, structure.Part)
		}
		if fragments := inputs[key].fragments[instance.index]; fragments != nil {
			protected = protected || g.fixed(key.source, fragments.Part)
		}
		pages[key][instance.index] = append(pages[key][instance.index], output)
		outputs[key] = append(outputs[key], output)
		extended = extended || inputs[key].extended || inputs[key].extendedFragments[instance.index]
		for original, name := range g.names.pages[output] {
			if err := g.plan.budget.step(1); err != nil {
				return err
			}
			identity = identity && original == name
		}
		source := g.plan.sources[key.source]
		protected = protected || source.restricted[strings.ToLower(source.documents[key.document].Part)] || g.fixed(key.source, source.documents[key.document].Part) || g.fixed(key.source, source.pages[instance.index].Part)
	}
	if protected && !identity {
		return fmt.Errorf("%w: protected composition story projection", ErrRestricted)
	}
	if extended && !identity {
		return fmt.Errorf("%w: composition story retained XML requires original document", ErrUnsupported)
	}
	storyNames := &compositionStoryNames{reserved: make(map[string]bool), used: make(map[string]bool)}
	for _, key := range order {
		if structure := inputs[key].structure; structure != nil {
			for _, story := range structure.Stories {
				if err := g.plan.budget.step(1); err != nil {
					return err
				}
				if err := g.plan.budget.scan(int64(len(story.Name))); err != nil {
					return err
				}
				storyNames.reserved[story.Name] = true
			}
		}
	}
	for _, key := range order {
		if err := g.project(index, key, inputs[key], pages[key], outputs[key], storyNames); err != nil {
			return err
		}
	}
	if identity && len(order) == 1 {
		input := inputs[order[0]]
		unchanged := equalDocumentStructure(input.structure, g.result.documents[index])
		for _, output := range destination.pages {
			original := input.fragments[g.plan.pages[output].index]
			unchanged = unchanged && equalStoryFragments(original, g.result.fragments[output])
		}
		if protected && !unchanged {
			return fmt.Errorf("%w: protected composition story changed", ErrRestricted)
		}
		if extended && !unchanged {
			return fmt.Errorf("%w: composition story extension rewrite", ErrUnsupported)
		}
		if unchanged {
			keepDoc := input.structure != nil
			if keepDoc && g.plan.warning == nil && input.crossDialect {
				if g.fixed(order[0].source, input.structure.Part) {
					return fmt.Errorf("%w: protected composition story changed", ErrRestricted)
				}
				if input.extended {
					return fmt.Errorf("%w: composition story extension rewrite", ErrUnsupported)
				}
				keepDoc = false
			}
			g.result.keepDocuments[index] = keepDoc
			for _, output := range destination.pages {
				keepFrag := g.result.fragments[output] != nil
				origPage := g.plan.pages[output].index
				if keepFrag && g.plan.warning == nil && input.crossFragments[origPage] {
					if g.fixed(order[0].source, g.result.fragments[output].Part) {
						return fmt.Errorf("%w: protected composition story changed", ErrRestricted)
					}
					if input.extendedFragments[origPage] {
						return fmt.Errorf("%w: composition story extension rewrite", ErrUnsupported)
					}
					keepFrag = false
				}
				g.result.keepFragments[output] = keepFrag
			}
		}
	}
	return nil
}

// fixed 检查部件是否属于组合规划要求保留原文的保护集合
// 入参: source 源包序号, part 原部件URI
// 返回: bool 是否固定
func (g *compositionStoryProjector) fixed(source int, part string) bool {
	_, found := g.plan.fixed[compositionPartKey{source: source, part: strings.ToLower(part), document: -1, page: -1}]
	return found
}

// project 复制原结构与选中片段，显式片段名仅在所属故事中协调
// 入参: document 输出文档序号, key 原文档身份, input 原模型, pages 原页到输出实例, outputs 本来源的输出页序, allocator 故事名称分配器
// 返回: error 复制、引用、许可、预算或取消错误
func (g *compositionStoryProjector) project(document int, key compositionStoryDocument, input *compositionStoryInput, pages map[int][]int, outputs []int, allocator *compositionStoryNames) error {
	mapping := make(map[string]string)
	fragmentNames := make(map[string]*compositionStoryNames)
	if input.structure != nil {
		for _, story := range input.structure.Stories {
			name, err := allocator.allocate(story.Name, g.plan.budget)
			if err != nil {
				return err
			}
			mapping[story.Name] = name
			fragmentNames[story.Name] = &compositionStoryNames{reserved: make(map[string]bool), used: make(map[string]bool)}
		}
	}
	for _, page := range outputs {
		instance := g.plan.pages[page]
		if instance.source != key.source || len(pages[instance.index]) == 0 {
			continue
		}
		if fragments := input.fragments[instance.index]; fragments != nil {
			for _, fragment := range fragments.Fragments {
				if err := g.plan.budget.step(1); err != nil {
					return err
				}
				if fragment.StoryName != nil && fragment.FragmentName != nil {
					fragmentNames[*fragment.StoryName].reserved[*fragment.FragmentName] = true
				}
			}
		}
	}
	for _, page := range outputs {
		instance := g.plan.pages[page]
		if instance.source != key.source || len(pages[instance.index]) == 0 || input.fragments[instance.index] == nil {
			continue
		}
		original := input.fragments[instance.index]
		result := &StoryFragments{Part: original.Part}
		for _, fragment := range original.Fragments {
			if err := g.plan.budget.step(1); err != nil {
				return err
			}
			clone := fragment
			clone.StoryName, clone.FragmentName = compositionStoryString(fragment.StoryName), compositionStoryString(fragment.FragmentName)
			if fragment.StoryName != nil {
				name := mapping[*fragment.StoryName]
				clone.StoryName = &name
				if fragment.FragmentName != nil {
					name, err := fragmentNames[*fragment.StoryName].allocate(*fragment.FragmentName, g.plan.budget)
					if err != nil {
						return err
					}
					clone.FragmentName = &name
				}
			}
			var err error
			clone.Content, err = g.content(page, fragment.Content, 0)
			if err != nil {
				return err
			}
			result.Fragments = append(result.Fragments, clone)
		}
		if g.fixed(key.source, original.Part) && !equalStoryFragments(original, result) {
			return fmt.Errorf("%w: protected composition fragments changed", ErrRestricted)
		}
		g.result.fragments[page] = result
	}
	if input.structure == nil {
		return nil
	}
	result := g.result.documents[document]
	if result == nil {
		result = &DocumentStructure{Part: input.structure.Part}
		g.result.documents[document] = result
	} else {
		result.Part = ""
	}
	if outline := input.structure.Outline; outline != nil {
		if result.Outline == nil {
			result.Outline = &DocumentOutline{Language: outline.Language}
		}
		for _, entry := range outline.Entries {
			if err := g.plan.budget.step(1); err != nil {
				return err
			}
			entry.Language = compositionStoryString(entry.Language)
			if entry.Language == nil && outline.Language != result.Outline.Language {
				language := outline.Language
				entry.Language = &language
			}
			result.Outline.Entries = append(result.Outline.Entries, entry)
			g.result.outlines[document] = append(g.result.outlines[document], compositionStoryOrigin{source: key.source, part: input.structure.Part})
		}
	}
	first := g.plan.indices[key.source].starts[key.document]
	for _, story := range input.structure.Stories {
		projected := Story{Name: mapping[story.Name]}
		var occurrences []compositionStoryOccurrence
		for ordinal, reference := range story.Fragments {
			if err := g.plan.budget.step(1); err != nil {
				return err
			}
			for _, page := range pages[first+reference.PageNumber-1] {
				if err := g.plan.budget.step(1); err != nil {
					return err
				}
				indices := input.locations[compositionStoryLocation(story.Name, reference)]
				if len(indices) != 1 {
					return fmt.Errorf("%w: composition story reference binding", ErrInvalid)
				}
				fragment := indices[0]
				position := g.plan.pages[page].position + 1
				if int64(position) > int64(1<<31-1) {
					return fmt.Errorf("%w: composition story page number", ErrLimit)
				}
				ref := StoryFragmentReference{PageNumber: position}
				if reference.FragmentName != nil {
					ref.FragmentName = compositionStoryString(g.result.fragments[page].Fragments[fragment].FragmentName)
				}
				projected.Fragments = append(projected.Fragments, ref)
				occurrences = append(occurrences, compositionStoryOccurrence{ordinal: ordinal, page: page, fragment: fragment})
			}
		}
		if err := g.breaks(occurrences, len(story.Fragments)); err != nil {
			return err
		}
		if len(projected.Fragments) != 0 {
			result.Stories = append(result.Stories, projected)
		} else {
			for _, page := range outputs {
				if err := g.plan.budget.step(1); err != nil {
					return err
				}
				instance := g.plan.pages[page]
				if instance.source != key.source || len(pages[instance.index]) == 0 || g.result.fragments[page] == nil {
					continue
				}
				for _, fragment := range g.result.fragments[page].Fragments {
					if fragment.StoryName != nil && *fragment.StoryName == projected.Name {
						return fmt.Errorf("%w: retained fragment has no projected story reference", ErrUnsupported)
					}
				}
			}
		}
	}
	if g.fixed(key.source, input.structure.Part) && !equalDocumentStructure(input.structure, result) {
		return fmt.Errorf("%w: protected composition structure changed", ErrRestricted)
	}
	return nil
}

// breaks 按相邻引用协调共享片段的断点，保留原有续接并隔断选页产生的新邻接
// 入参: occurrences 作者顺序展开的引用, count 原引用数
// 返回: error 续接约束无法同时满足、预算或取消错误
func (g *compositionStoryProjector) breaks(occurrences []compositionStoryOccurrence, count int) error {
	states := make(map[[2]int]compositionStoryBoundary)
	for _, occurrence := range occurrences {
		if err := g.plan.budget.step(1); err != nil {
			return err
		}
		fragment := &g.result.fragments[occurrence.page].Fragments[occurrence.fragment]
		states[[2]int{occurrence.page, occurrence.fragment}] = compositionStoryBoundary{breaks: [2]bool{fragment.BreakBefore, fragment.BreakAfter}}
	}
	for index := 1; index < len(occurrences); index++ {
		if err := g.plan.budget.step(1); err != nil {
			return err
		}
		previous, current := occurrences[index-1], occurrences[index]
		left, right := [2]int{previous.page, previous.fragment}, [2]int{current.page, current.fragment}
		if previous.ordinal+1 == current.ordinal && !states[left].breaks[1] && !states[right].breaks[0] {
			state := states[left]
			state.joined[1] = true
			states[left] = state
			state = states[right]
			state.joined[0] = true
			states[right] = state
		}
	}
	for index, occurrence := range occurrences {
		if err := g.plan.budget.step(1); err != nil {
			return err
		}
		key := [2]int{occurrence.page, occurrence.fragment}
		state := states[key]
		if index == 0 && occurrence.ordinal != 0 && !state.joined[0] {
			state.breaks[0] = true
		}
		if index == len(occurrences)-1 && occurrence.ordinal != count-1 && !state.joined[1] {
			state.breaks[1] = true
		}
		states[key] = state
		if index == 0 {
			continue
		}
		previous := occurrences[index-1]
		left := [2]int{previous.page, previous.fragment}
		if previous.ordinal+1 == occurrence.ordinal && !states[left].breaks[1] && !states[key].breaks[0] {
			continue
		}
		state = states[left]
		if !state.joined[1] {
			state.breaks[1] = true
		}
		states[left] = state
		state = states[key]
		if !state.joined[0] {
			state.breaks[0] = true
		}
		states[key] = state
		if !states[left].breaks[1] && !states[key].breaks[0] {
			return fmt.Errorf("%w: one composition fragment requires incompatible continuation boundaries", ErrUnsupported)
		}
	}
	for key, state := range states {
		if err := g.plan.budget.step(1); err != nil {
			return err
		}
		fragment := &g.result.fragments[key[0]].Fragments[key[1]]
		fragment.BreakBefore, fragment.BreakAfter = state.breaks[0], state.breaks[1]
	}
	return nil
}

// content 复制语义树并重映视觉名称，不删除空单元格或改变列表与表格层次
// 入参: page 输出页面实例, source 原语义节点, depth 当前深度
// 返回: []ContentStructure 独立语义树, error 名称、深度、预算或取消错误
func (g *compositionStoryProjector) content(page int, source []ContentStructure, depth int) ([]ContentStructure, error) {
	if depth >= g.plan.budget.limits.MaxXMLDepth {
		return nil, fmt.Errorf("%w: composition story depth", ErrLimit)
	}
	var result []ContentStructure
	for _, node := range source {
		if err := g.plan.budget.step(1); err != nil {
			return nil, err
		}
		clone := node
		var err error
		if node.Kind == StructureNamedElement {
			if err := g.visual(page, node.NameReference); err != nil {
				return nil, err
			}
			clone.NameReference, err = g.names.target(page, node.NameReference)
			if err != nil {
				return nil, err
			}
		}
		if node.Marker != nil {
			if err := g.visual(page, *node.Marker); err != nil {
				return nil, err
			}
			marker, err := g.names.target(page, *node.Marker)
			if err != nil {
				return nil, err
			}
			clone.Marker = &marker
		}
		if len(node.Children) != 0 {
			clone.Children, err = g.content(page, node.Children, depth+1)
			if err != nil {
				return nil, err
			}
		}
		result = append(result, clone)
	}
	return result, nil
}

// visual 核对消费分支中的实际视觉名称是否存在于命名元素集合
// 入参: page 输出页面实例, name 原视觉名称
// 返回: error 名称、页面、预算或取消错误
func (g *compositionStoryProjector) visual(page int, name string) error {
	instance := g.plan.pages[page]
	key := compositionPageKey{source: instance.source, index: instance.index}
	names, exists := g.visuals[key]
	if !exists {
		source := g.plan.sources[key.source]
		part, found := source.parts[strings.ToLower(source.pages[key.index].Part)]
		if !found {
			return fmt.Errorf("%w: missing composition story page", ErrInvalid)
		}
		if int64(len(part.data)) > g.plan.budget.limits.MaxPartBytes {
			return fmt.Errorf("%w: composition story page bytes", ErrLimit)
		}
		if err := g.plan.budget.scan(int64(len(part.data))); err != nil {
			return err
		}
		var root *xmlElement
		var err error
		if cached := source.cachedXML(part, g.plan.budget.limits); cached != nil {
			root = cached
			err = visitXMLElementTree(cached, func(_ xml.Token, _ *xmlElement) error { return g.plan.budget.step(1) })
		} else {
			root, err = decodeXMLVisit(part.data, g.plan.budget.limits, func(_ xml.Token, _ *xmlElement) error {
				return g.plan.budget.step(1)
			})
		}
		if err == nil {
			root, err = preprocessXMLContext(root, compositionLayoutUnderstoodNamespaces(source.format), g.plan.budget.context)
		}
		if err != nil {
			return err
		}
		if root.Name != (xml.Name{Space: formatNamespace(source.format), Local: "FixedPage"}) {
			return fmt.Errorf("%w: composition story page root", ErrInvalid)
		}
		names = make(map[string]bool)
		var visit func(*xmlElement) error
		visit = func(node *xmlElement) error {
			if err := g.plan.budget.step(1); err != nil {
				return err
			}
			if node.Name.Space == formatNamespace(source.format) {
				switch node.Name.Local {
				case "FixedPage", "Canvas", "Path", "Glyphs":
					if name, present := node.attribute("Name"); present {
						names[strings.Trim(name, " \t\r\n")] = true
					}
				}
			}
			for _, child := range node.Children {
				if err := visit(child); err != nil {
					return err
				}
			}
			return nil
		}
		if err := visit(root); err != nil {
			return err
		}
		g.visuals[key] = names
	}
	if !names[name] {
		return fmt.Errorf("%w: missing composition story visual %q", ErrInvalid, name)
	}
	return g.plan.budget.step(1)
}

// compositionStoryString 复制可选字符串，保留省略与空值的区别
// 入参: value 原可选值
// 返回: *string 独立指针，省略时为nil
func compositionStoryString(value *string) *string {
	if value == nil {
		return nil
	}
	copy := *value
	return &copy
}

// equalOptionalPtr 比较可选指针，保留nil与零值的区别
// 入参: a, b 可选指针, eq 值等价比较函数
// 返回: bool 是否完全等价
func equalOptionalPtr[T any](a, b *T, eq func(T, T) bool) bool {
	if a == nil || b == nil {
		return a == b
	}
	return eq(*a, *b)
}

// equalOptionalSlice 比较可选切片，区分nil与空切片
// 入参: a, b 切片, eq 元素等价比较函数
// 返回: bool 是否完全等价
func equalOptionalSlice[T any](a, b []T, eq func(T, T) bool) bool {
	return (a == nil) == (b == nil) && slices.EqualFunc(a, b, eq)
}

// equalOptionalString 比较可选字符串，保留nil与空值的区别
// 入参: a, b 可选字符串指针
// 返回: bool 是否完全等价
func equalOptionalString(a, b *string) bool {
	return equalOptionalPtr(a, b, func(x, y string) bool { return x == y })
}

// equalDocumentStructure 深度比较文档结构模型，区分nil与空切片
// 入参: a, b 文档结构指针
// 返回: bool 是否完全等价
func equalDocumentStructure(a, b *DocumentStructure) bool {
	return equalOptionalPtr(a, b, func(x, y DocumentStructure) bool {
		return x.Part == y.Part && equalOptionalPtr(x.Outline, y.Outline, func(o1, o2 DocumentOutline) bool {
			return o1.Language == o2.Language && equalOptionalSlice(o1.Entries, o2.Entries, func(e1, e2 OutlineEntry) bool {
				return e1.Level == e2.Level && e1.Target == e2.Target && e1.Description == e2.Description && equalOptionalString(e1.Language, e2.Language)
			})
		}) && equalOptionalSlice(x.Stories, y.Stories, func(s1, s2 Story) bool {
			return s1.Name == s2.Name && equalOptionalSlice(s1.Fragments, s2.Fragments, func(f1, f2 StoryFragmentReference) bool {
				return f1.PageNumber == f2.PageNumber && equalOptionalString(f1.FragmentName, f2.FragmentName)
			})
		})
	})
}

// equalStoryFragments 深度比较页面故事片段集合，区分nil与空切片
// 入参: a, b 片段集合指针
// 返回: bool 是否完全等价
func equalStoryFragments(a, b *StoryFragments) bool {
	return equalOptionalPtr(a, b, func(x, y StoryFragments) bool {
		return x.Part == y.Part && equalOptionalSlice(x.Fragments, y.Fragments, func(f1, f2 StoryFragment) bool {
			return equalOptionalString(f1.StoryName, f2.StoryName) && equalOptionalString(f1.FragmentName, f2.FragmentName) && f1.Type == f2.Type && f1.BreakBefore == f2.BreakBefore && f1.BreakAfter == f2.BreakAfter && equalContentStructures(f1.Content, f2.Content)
		})
	})
}

// equalContentStructures 深度比较语义结构节点切片，区分nil与空切片
// 入参: a, b 语义节点切片
// 返回: bool 是否完全等价
func equalContentStructures(a, b []ContentStructure) bool {
	return equalOptionalSlice(a, b, func(left, right ContentStructure) bool {
		return left.Kind == right.Kind && left.NameReference == right.NameReference && equalOptionalString(left.Marker, right.Marker) && left.RowSpan == right.RowSpan && left.ColumnSpan == right.ColumnSpan && equalContentStructures(left.Children, right.Children)
	})
}

// newCompositionSignatures 预留全部原始标识后协调冲突，优先保持受保护请求原文
// 入参: plan 页面组合规划, protected 各源需保持原文的部件集合
// 返回: *compositionSignatures 标识映射，失败为nil, error 模式、原标识、许可、预算或取消错误
func newCompositionSignatures(plan *compositionPlan, protected []map[string]bool) (*compositionSignatures, error) {
	if plan == nil || plan.budget == nil || len(plan.indices) != len(plan.sources) || len(protected) != len(plan.sources) {
		return nil, fmt.Errorf("%w: composition signature input", ErrInvalid)
	}
	b := plan.budget
	if err := b.step(len(plan.sources)); err != nil {
		return nil, err
	}
	result := &compositionSignatures{parts: make(map[compositionSignatureKey]map[string]string), budget: b}
	reserved := make(map[string]bool)
	var parts []compositionSignaturePart
	for source, value := range plan.sources {
		if plan.indices[source] == nil {
			continue
		}
		active := make(map[string]bool)
		for _, owner := range slices.Sorted(maps.Keys(value.relationships)) {
			relations := value.relationships[owner]
			if err := b.step(len(relations) + 1); err != nil {
				return nil, err
			}
			if !strings.EqualFold(value.parts[owner].media, fixedContentType("fixeddocument")) {
				continue
			}
			for _, relation := range relations {
				if relation.Type == formatNamespace(value.format)+"/signature-definitions" && relation.TargetMode == TargetModeInternal {
					part, err := resolvePart(owner, relation.Target)
					if err != nil {
						return nil, err
					}
					active[strings.ToLower(part)] = true
				}
			}
		}
		sigDefs := value.signatureDefinitionParts()
		seen := make(map[string]string)
		for _, part := range slices.Sorted(maps.Keys(value.parts)) {
			raw := value.parts[part]
			if err := b.step(1); err != nil {
				return nil, err
			}
			if !sigDefs[part] {
				continue
			}
			if err := b.scan(int64(len(raw.data))); err != nil {
				return nil, err
			}
			definitions, err := readSignatureDefinitions(raw.data, formatNamespace(value.format)+"/signature-definitions", b.limits, b.context)
			if err != nil {
				return nil, &PartError{Part: raw.name, Err: err}
			}
			if err := b.step(len(definitions)); err != nil {
				return nil, err
			}
			if active[part] {
				for _, definition := range definitions {
					if previous, exists := seen[definition.ID]; exists && previous != part {
						return nil, fmt.Errorf("%w: duplicate original signature SpotID %q", ErrInvalid, definition.ID)
					}
					seen[definition.ID] = part
				}
			}
			ids, err := compositionSignatureNames(raw, value, b)
			if err != nil {
				return nil, err
			}
			key := compositionSignatureKey{source, part}
			result.parts[key] = make(map[string]string, len(ids))
			parts = append(parts, compositionSignaturePart{key: key, names: ids, protected: protected[source][part]})
			for _, name := range ids {
				reserved[name] = true
			}
		}
	}
	var sortError error
	slices.SortFunc(parts, func(a, c compositionSignaturePart) int {
		if sortError == nil {
			sortError = b.step(1)
		}
		if sortError == nil {
			sortError = b.scan(int64(len(a.key.part)) + int64(len(c.key.part)))
		}
		if order := cmp.Compare(a.key.source, c.key.source); order != 0 {
			return order
		}
		return strings.Compare(a.key.part, c.key.part)
	})
	if sortError != nil {
		return nil, sortError
	}
	claimed := make(map[string]bool)
	owners := make(map[string]int)
	counter := 0
	for _, fixed := range []bool{true, false} {
		for _, part := range parts {
			if err := b.step(1); err != nil {
				return nil, err
			}
			if part.protected != fixed {
				continue
			}
			for _, original := range part.names {
				if err := b.step(1); err != nil {
					return nil, err
				}
				name := original
				if claimed[name] && fixed && owners[name] != part.key.source {
					return nil, fmt.Errorf("%w: protected signature SpotID collision", ErrRestricted)
				}
				for claimed[name] && !fixed {
					if err := b.step(1); err != nil {
						return nil, err
					}
					if counter == math.MaxInt {
						return nil, fmt.Errorf("%w: composition signature name counter", ErrLimit)
					}
					counter++
					suffix := "_" + strconv.Itoa(counter)
					maximum := min(b.limits.MaxPartBytes, b.limits.MaxMetadataBytes, b.limits.MaxPackageBytes)
					if int64(len(original)) > maximum-int64(len(suffix)) {
						return nil, fmt.Errorf("%w: composition signature name bytes", ErrLimit)
					}
					name = original + suffix
					if reserved[name] {
						name = original
					}
				}
				if !claimed[name] {
					owners[name] = part.key.source
				}
				claimed[name] = true
				result.parts[part.key][original] = name
			}
		}
	}
	if err := b.step(0); err != nil {
		return nil, err
	}
	return result, nil
}

// compositionSignatureNames 收集签署请求各已知原始分支中的全部SpotID，自动跳过非ProcessContent的Ignorable扩展子树
// 入参: part 原请求部件, source 源快照, budget 共享预算
// 返回: []string 稳定排序的原始标识, error 模式、扩展、标识、预算或取消错误
func compositionSignatureNames(part packagePart, source *compositionSource, budget *compositionBudget) ([]string, error) {
	if err := budget.scan(int64(len(part.data))); err != nil {
		return nil, err
	}
	namespace := formatNamespace(source.format) + "/signature-definitions"
	tracker := newCompositionSignatureIgnoreTracker(namespace, budget.context)
	validator := compositionProtectionGraph{source: source, budget: budget}
	names := make(map[string]bool)
	_, err := decodeXMLVisit(part.data, budget.limits, func(token xml.Token, node *xmlElement) error {
		if err := budget.step(1); err != nil {
			return err
		}
		skip, scope, err := tracker.visit(token, node)
		if err != nil {
			return err
		}
		if _, start := token.(xml.StartElement); !start || skip {
			return nil
		}
		if err := validator.attributes(node); err != nil {
			return err
		}
		if err := compositionSignatureValidateNode(node, namespace, scope); err != nil {
			return err
		}
		if node.Name == (xml.Name{Space: namespace, Local: "SignatureDefinition"}) {
			value, exists := node.attribute("SpotID")
			if err := budget.scan(int64(len(value))); err != nil {
				return err
			}
			value = strings.Trim(value, " \t\r\n")
			if !exists || !xmlNCName(value) {
				return fmt.Errorf("%w: preserved signature SpotID", ErrInvalid)
			}
			names[value] = true
		}
		return nil
	})
	if err != nil {
		return nil, &PartError{Part: part.name, Err: err}
	}
	if err := budget.step(len(names)); err != nil {
		return nil, err
	}
	result := slices.Collect(maps.Keys(names))
	var sortError error
	slices.SortFunc(result, func(a, b string) int {
		if sortError == nil {
			sortError = budget.step(1)
		}
		if sortError == nil {
			sortError = budget.scan(int64(len(a)) + int64(len(b)))
		}
		return strings.Compare(a, b)
	})
	if sortError != nil {
		return nil, sortError
	}
	return result, nil
}

// newCompositionSignatureIgnoreTracker 创建签署定义专用词元级MCE忽略跟踪器，跳过非ProcessContent的Ignorable子树
// 入参: namespace 签署定义目标命名空间, ctx 取消Context
// 返回: *resourceMarkupScopeTracker 仅处理Ignorable与ProcessContent的词元跟踪器
func newCompositionSignatureIgnoreTracker(namespace string, ctx context.Context) *resourceMarkupScopeTracker {
	understood := map[string]bool{namespace: true, mcNamespace: true, xmlNamespace: true}
	return &resourceMarkupScopeTracker{ignoreOnly: true, processor: compatibilityProcessor{understood: understood, context: ctx}}
}

// compositionSignatureValidateNode 在MCE忽略作用域下校验签署请求节点及属性，放行声明可忽略的扩展属性
// 入参: node 原始请求节点, namespace 签署定义命名空间, scope 当前生效MCE作用域
// 返回: error 未支持元素、属性或兼容分支错误
func compositionSignatureValidateNode(node *xmlElement, namespace string, scope compatibilityScope) error {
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
		if attr.Name.Space != "" && scope.ignorable[attr.Name.Space] {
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

// target 查询原请求标识的输出映射，不在写出过程中临时生成未协调的全局ID
// 入参: source 源序号, part 原请求URI, id 按xs:ID规范化的原标识
// 返回: string 输出标识, error 映射、预算或取消错误
func (s *compositionSignatures) target(source int, part, id string) (string, error) {
	if s == nil || s.budget == nil {
		return "", fmt.Errorf("%w: missing composition signature map", ErrInvalid)
	}
	if err := s.budget.step(1); err != nil {
		return "", err
	}
	if err := s.budget.scan(int64(len(part)) + int64(len(id))); err != nil {
		return "", err
	}
	canonical, err := opcPartName(part)
	if err != nil {
		return "", err
	}
	value, exists := s.parts[compositionSignatureKey{source, strings.ToLower(canonical)}][id]
	if !exists {
		return "", fmt.Errorf("%w: missing composition signature ID mapping", ErrInvalid)
	}
	return value, nil
}

// rewriteCompositionSignatureMarkup 定点改写签署请求标识与页面位置，并在提供页面仿射变换时同步改写StartX/StartY坐标，保留兼容分支、原编码及其他字节
// 入参: value 原请求部件, options 输出位置、共享预算及改写回调
// 返回: []byte 独立的原编码结果，失败为nil, error 模式、扩展、回调、预算或取消错误
func rewriteCompositionSignatureMarkup(value packagePart, options compositionSignatureMarkupOptions) ([]byte, error) {
	if options.format != FormatXPS && options.format != FormatOpenXPS {
		return nil, fmt.Errorf("%w: composition signature markup options", ErrInvalid)
	}
	b := options.budget
	if err := b.step(1); err != nil {
		return nil, err
	}
	if !matchSignatureDefinitionsContentType(options.format, value.media) {
		return nil, fmt.Errorf("%w: composition signature content type", ErrUnsupported)
	}
	if err := b.scan(int64(len(options.part))); err != nil {
		return nil, err
	}
	if _, err := opcPartName(options.part); err != nil {
		return nil, err
	}
	maximum := min(b.limits.MaxMetadataBytes, b.limits.MaxPartBytes, b.limits.MaxPackageBytes, int64(math.MaxInt))
	if int64(len(value.data)) > maximum {
		return nil, fmt.Errorf("%w: composition signature input bytes", ErrLimit)
	}
	if err := b.scan(int64(len(value.data))); err != nil {
		return nil, err
	}
	namespace := formatNamespace(options.format) + "/signature-definitions"
	if _, err := readSignatureDefinitions(value.data, namespace, b.limits, b.context); err != nil {
		return nil, err
	}
	if err := b.scan(int64(len(value.data))); err != nil {
		return nil, err
	}
	input, err := xmlUTF8(value.data)
	if err != nil {
		return nil, err
	}
	tracker := newCompositionSignatureIgnoreTracker(namespace, b.context)
	g := compositionProtectionGraph{source: &compositionSource{format: options.format}, budget: b}
	var changes []xmlValueReplacement
	var identities map[*xmlElement]string
	omitted := make(map[*xmlElement]int)
	nodes := 0
	intermediateLimit := maximum
	if encoding, _ := xmlInputEncoding(value.data); encoding != "utf-8" {
		intermediateLimit += min(maximum/2, int64(math.MaxInt)-maximum)
	}
	var replacementBytes int64
	root, err := decodeXMLVisitSpan(value.data, b.limits, func(token xml.Token, node *xmlElement, start, end int64) error {
		if err := b.step(1); err != nil {
			return err
		}
		skip, scope, err := tracker.visit(token, node)
		if err != nil {
			return err
		}
		if _, endElement := token.(xml.EndElement); endElement {
			if position, present := omitted[node]; present {
				changes = append(changes, xmlValueReplacement{start: position, end: int(end)})
				delete(omitted, node)
			}
			return nil
		}
		if _, startElement := token.(xml.StartElement); !startElement || skip {
			return nil
		}
		nodes++
		if err := g.attributes(node); err != nil {
			return err
		}
		if err := compositionSignatureValidateNode(node, namespace, scope); err != nil {
			return err
		}
		if node.Name.Space != namespace || node.Name.Local != "SignatureDefinition" && node.Name.Local != "SpotLocation" {
			return nil
		}
		attribute := "SpotID"
		var startX, startY float64
		var rawX, rawY string
		if node.Name.Local == "SpotLocation" {
			attribute = "PageURI"
			rawX, _ = node.attribute("StartX")
			startX, err = signatureDefinitionDouble(rawX)
			if err != nil {
				return err
			}
			rawY, _ = node.attribute("StartY")
			startY, err = signatureDefinitionDouble(rawY)
			if err != nil {
				return err
			}
		}
		raw, present := node.attribute(attribute)
		if !present {
			return fmt.Errorf("%w: missing composition signature %s", ErrInvalid, attribute)
		}
		normalized := structureURI(raw)
		target := normalized
		var spotMatrix *Matrix
		if attribute == "SpotID" {
			if !xmlNCName(normalized) {
				return fmt.Errorf("%w: composition signature source ID", ErrInvalid)
			}
			if options.id != nil {
				target, err = options.id(normalized)
				if err != nil {
					return err
				}
			}
		} else if options.spotTransform != nil {
			var keep bool
			target, spotMatrix, keep, err = options.spotTransform(normalized)
			if err != nil {
				return err
			}
			if !keep {
				omitted[node] = int(start)
				return nil
			}
		}
		if err := b.scan(int64(len(target))); err != nil {
			return err
		}
		if attribute == "SpotID" {
			if !xmlNCName(target) || strings.Trim(target, " \t\r\n") != target {
				return fmt.Errorf("%w: composition signature replacement ID", ErrInvalid)
			}
			if target != normalized {
				if identities == nil {
					identities = make(map[*xmlElement]string)
				}
				identities[node] = target
			}
		}
		if !xmlTextValid(target) {
			return fmt.Errorf("%w: composition signature replacement text", ErrInvalid)
		}
		var newX, newY string
		var replaceX, replaceY bool
		if spotMatrix != nil {
			if !geometryFinite(startX, startY) {
				return fmt.Errorf("%w: non-finite composition signature coordinates", ErrInvalid)
			}
			tx := spotMatrix.A*startX + spotMatrix.C*startY + spotMatrix.E
			ty := spotMatrix.B*startX + spotMatrix.D*startY + spotMatrix.F
			if !geometryFinite(tx, ty) {
				return fmt.Errorf("%w: non-finite transformed composition signature coordinates", ErrInvalid)
			}
			newX = encodeSignatureDefinitionDouble(tx)
			newY = encodeSignatureDefinitionDouble(ty)
			replaceX = newX != rawX
			replaceY = newY != rawY
		}
		replaceMain := target != normalized
		if !replaceMain && !replaceX && !replaceY {
			return nil
		}
		ranges, err := xmlStartAttributeRanges(input[start:end])
		if err != nil || len(ranges) != len(node.Attr) {
			return fmt.Errorf("%w: composition signature attribute ranges", ErrInvalid)
		}
		for index, attr := range node.Attr {
			var replacement string
			var match bool
			switch {
			case replaceMain && attr.Name == (xml.Name{Local: attribute}):
				replacement, match = target, true
			case replaceX && attr.Name == (xml.Name{Local: "StartX"}):
				replacement, match = newX, true
			case replaceY && attr.Name == (xml.Name{Local: "StartY"}):
				replacement, match = newY, true
			}
			if !match {
				continue
			}
			if int64(len(replacement)) > intermediateLimit-replacementBytes {
				return fmt.Errorf("%w: composition signature replacement bytes", ErrLimit)
			}
			escaped := xmlRewriteBuffer{maximum: intermediateLimit - replacementBytes, context: b.context}
			if err := xml.EscapeText(&escaped, []byte(replacement)); err != nil {
				return err
			}
			span := ranges[index]
			changes = append(changes, xmlValueReplacement{start: int(start) + span.start, end: int(start) + span.end, data: escaped.Bytes()})
			replacementBytes += int64(escaped.Len())
		}
		return nil
	})
	if err != nil {
		return nil, err
	}
	if err := b.step(nodes); err != nil {
		return nil, err
	}
	processor := compatibilityProcessor{understood: map[string]bool{namespace: true, mcNamespace: true, xmlNamespace: true}, context: b.context}
	mappings := []map[*xmlElement]string{nil}
	if len(identities) != 0 {
		mappings = append(mappings, identities)
	}
	for _, mapped := range mappings {
		if err := compositionSignatureMarkupIDs(root, processor, compatibilityScope{}, make(map[string]bool), mapped, b); err != nil {
			return nil, err
		}
	}
	if len(changes) == 0 {
		return bytes.Clone(value.data), b.step(0)
	}
	output, err := applyCompositionXMLSpans(value.data, input, changes, maximum, intermediateLimit, false, b)
	if err != nil {
		return nil, err
	}
	return output, nil
}

// compositionSignatureMarkupIDs 通过分支感知MCE收集器校验可同时出现的签署标识，未选分支与Ignorable子树不误报冲突或MustUnderstand
// 入参: node 原始节点, processor 兼容处理器, inherited 祖先规则, seen 当前标识集合, mapped 可选新标识, budget 共享预算
// 返回: error 重复标识、兼容结构、预算或取消错误
func compositionSignatureMarkupIDs(node *xmlElement, processor compatibilityProcessor, inherited compatibilityScope, seen map[string]bool, mapped map[*xmlElement]string, budget *compositionBudget) error {
	return collectCompositionMCEIdentifiers(node, compositionMCEIdentifierConfig{
		processor:  processor,
		budget:     budget,
		duplicate:  "duplicate composition signature ID",
		misplaced:  "misplaced composition signature compatibility branch",
		altText:    "composition signature compatibility text",
		needChoice: "composition signature compatibility requires Choice",
		unknownNS:  "composition signature element namespace",
		extract: func(elem *xmlElement, _ bool) (string, bool, error) {
			if elem.Name.Local != "SignatureDefinition" || elem.Name.Space == mcNamespace || !processor.understood[elem.Name.Space] {
				return "", false, nil
			}
			raw, _ := elem.attribute("SpotID")
			id := structureURI(raw)
			if value, present := mapped[elem]; present {
				id = value
			}
			return id, true, nil
		},
	}, false, false, seen, inherited)
}

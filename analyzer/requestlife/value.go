package requestlife

import (
	"go/constant"
	"go/types"
	"maps"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

const anyIndex = "[*]/"

// A value records borrows and storage aliases separately. Copying a struct
// copies its fields, whereas copying a slice still aliases the backing array.
type location struct {
	base       ssa.Value
	path       string
	low, limit int64 // backing indices; limit encodes the upper bound plus one, zero when open
}

type leaf struct {
	sources origins
	refs    map[location]struct{}
}

type value map[string]leaf

func (v value) include(path string, l leaf) {
	if len(l.sources)+len(l.refs) == 0 || strings.Count(path, "/") > 8 {
		return
	}
	n := v[path]
	if len(l.sources) > 0 {
		if n.sources == nil {
			n.sources = origins{}
		}
		maps.Copy(n.sources, l.sources)
	}
	if len(l.refs) > 0 {
		if n.refs == nil {
			n.refs = map[location]struct{}{}
		}
		maps.Copy(n.refs, l.refs)
	}
	v[path] = n
}

func (v value) add(other value) {
	for k, l := range other {
		v.include(k, l)
	}
}

func sourceValue(s origins) value {
	v := value{}
	v.include("", leaf{sources: s})
	return v
}

func reference(base ssa.Value) value {
	return value{"": {refs: map[location]struct{}{{base: base}: {}}}}
}

func fieldKey(index int) string { return "." + strconv.Itoa(index) + "/" }

func elementKey(key ssa.Value) string {
	if c, ok := key.(*ssa.Const); ok && c.Value != nil {
		if c.Value.Kind() == constant.Int {
			if n, ok := constant.Int64Val(c.Value); ok {
				return indexKey(n)
			}
		}
		return "[" + strings.ReplaceAll(strconv.QuoteToASCII(c.Value.ExactString()), "/", "\\x2f") + "]/"
	}
	return anyIndex
}

func indexKey(i int64) string { return "[" + strconv.FormatInt(i, 10) + "]/" }

func sliceIndex(path string) (index int64, rest string, ok bool) { //nolint:nonamedreturns // Name the parsed index and remaining member path.
	head, rest, ok := strings.Cut(path, "/")
	if !ok || len(head) < 3 || head[0] != '[' || head[len(head)-1] != ']' {
		return 0, "", false
	}
	i, err := strconv.ParseInt(head[1:len(head)-1], 10, 64)
	return i, rest, err == nil
}

func (loc location) view(v value) value {
	v = selectPath(v, loc.path)
	if loc.low == 0 && loc.limit == 0 {
		return v
	}
	out := value{}
	for path, l := range v {
		if i, rest, ok := sliceIndex(path); ok {
			if i >= loc.low && (loc.limit == 0 || i < loc.limit-1) {
				out.include(indexKey(i-loc.low)+rest, l)
			}
		} else {
			out.include(path, l)
		}
	}
	return out
}

func reslice(v value, x *ssa.Slice) value {
	bound := func(x ssa.Value) (int64, bool) {
		if x == nil {
			return 0, true
		}
		if c, ok := x.(*ssa.Const); ok && c.Value != nil && c.Value.Kind() == constant.Int {
			return constant.Int64Val(c.Value)
		}
		return 0, false
	}
	low, knownLow := bound(x.Low)
	high, knownHigh := bound(x.High)
	if !knownLow || !knownHigh {
		return sourceValue(v[""].sources)
	}
	limit := int64(0)
	if x.High != nil {
		limit = high + 1
	}
	out := value{}
	out.add((location{low: low, limit: limit}).view(v))
	delete(out, "")
	out.add(sourceValue(v[""].sources))
	for loc := range v[""].refs {
		if limit > 0 {
			loc.limit = loc.low + limit
		}
		loc.low += low
		out.include("", leaf{refs: map[location]struct{}{loc: {}}})
	}
	return out
}

// project selects one field or element. An unknown index can alias any
// element, but a write to one known index never contaminates its neighbors.
func project(v value, key string) value {
	out := value{}
	for path, l := range v {
		i := strings.Index(path, "/")
		if i < 0 {
			continue
		}
		part := path[:i+1]
		if part == key || (part[0] == '[' && key[0] == '[' && (part == anyIndex || key == anyIndex)) {
			out.include(path[i+1:], l)
		}
	}
	return out
}

type frame struct {
	values   map[ssa.Value]value
	memory   map[ssa.Value]value
	deferred []*ssa.Defer
}

func newFrame() *frame { return &frame{values: map[ssa.Value]value{}, memory: map[ssa.Value]value{}} }

// Entries are immutable after insertion, so the maps can share their values.
func (f *frame) fork() *frame {
	return &frame{values: maps.Clone(f.values), memory: maps.Clone(f.memory), deferred: slices.Clone(f.deferred)}
}

func (f *frame) get(x ssa.Value) value {
	if _, ok := x.(*ssa.Global); ok {
		return reference(x)
	}
	return f.values[x]
}

func (f *frame) load(v value) value {
	out := value{}
	for loc := range v[""].refs {
		out.add(loc.view(f.memory[loc.base]))
	}
	return out
}

func (f *frame) store(dst, src value) { f.write(dst, src, true) }

func (f *frame) write(dst, src value, overwrite bool) {
	refs := dst[""].refs
	for loc := range refs {
		old := f.memory[loc.base]
		next := value{}
		strong := overwrite && len(refs) == 1 && !strings.Contains(loc.path, anyIndex)
		for path, l := range old {
			inView := strings.HasPrefix(path, loc.path)
			if inView && (loc.low != 0 || loc.limit != 0) {
				i, _, ok := sliceIndex(strings.TrimPrefix(path, loc.path))
				inView = ok && i >= loc.low && (loc.limit == 0 || i < loc.limit-1)
			}
			if !strong || !inView {
				next.include(path, l)
			}
		}
		for path, l := range src {
			if i, rest, ok := sliceIndex(path); ok && loc.low != 0 {
				path = indexKey(i+loc.low) + rest
			}
			next.include(loc.path+path, l)
		}
		f.memory[loc.base] = next
	}
}

// A destination can outlive the handler even when the published pointer
// preceded the borrow. Follow the current contents of this frame's globals,
// so replacing a global pointer also severs that path.
func (f *frame) globallyReachable(target location) bool {
	seen := make(map[location]bool)
	var reaches func(value) bool
	reaches = func(v value) bool {
		for _, member := range v {
			for loc := range member.refs {
				if relative, inside := strings.CutPrefix(target.path, loc.path); inside && loc.base == target.base {
					if loc.low == 0 && loc.limit == 0 {
						return true
					}
					if i, _, indexed := sliceIndex(relative); indexed && i >= loc.low && (loc.limit == 0 || i < loc.limit-1) {
						return true
					}
				}
				if !seen[loc] {
					seen[loc] = true
					if reaches(loc.view(f.memory[loc.base])) {
						return true
					}
				}
			}
		}
		return false
	}
	for base, v := range f.memory {
		if _, global := base.(*ssa.Global); global && reaches(v) {
			return true
		}
	}
	return false
}

func subaddress(v value, key string) value {
	out := value{}
	for loc := range v[""].refs {
		if strings.Count(loc.path, "/") >= 8 {
			continue
		}
		part := key
		if loc.low != 0 {
			if i, rest, ok := sliceIndex(key); ok {
				part = indexKey(i+loc.low) + rest
			}
		}
		loc.low, loc.limit = 0, 0
		loc.path += part
		out.include("", leaf{refs: map[location]struct{}{loc: {}}})
	}
	return out
}

// shape snapshots reachable sources by member so a helper returning a whole
// struct cannot make an unrelated field appear request-backed.
func (f *frame) shape(v value) value {
	out := value{}
	visiting := map[location]bool{}
	var walk func(value, string)
	walk = func(v value, prefix string) {
		for path, l := range v {
			full := prefix + path
			if strings.Count(full, "/") > 8 {
				continue
			}
			out.include(full, leaf{sources: l.sources})
			for loc := range l.refs {
				if !visiting[loc] {
					visiting[loc] = true
					walk(loc.view(f.memory[loc.base]), full)
					delete(visiting, loc)
				}
			}
		}
	}
	walk(v, "")
	return out
}

func allSources(v value) origins {
	out := origins{}
	for _, l := range v {
		maps.Copy(out, l.sources)
	}
	return out
}

func (f *frame) sources(v value) origins { return allSources(f.shape(v)) }

// A selected member of an as-yet unknown argument is a requirement on the
// caller. For a concrete request view the member shares its source.
func selected(os origins, key string) origins {
	out := origins{}
	for o := range os {
		if o.param >= 0 && o.label == "" {
			o.selector += key
			if strings.Count(o.selector, "/") > 8 {
				continue
			}
		}
		out[o] = struct{}{}
	}
	return out
}

func selectPath(v value, path string) value {
	for path != "" {
		i := strings.IndexByte(path, '/') + 1
		key := path[:i]
		child := project(v, key)
		child.add(sourceValue(selected(v[""].sources, key)))
		v = child
		path = path[i:]
	}
	return v
}

func canBorrow(t types.Type) bool {
	if _, ok := types.Unalias(t).(*types.TypeParam); ok {
		return true
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return u.Info()&types.IsString != 0 || u.Kind() == types.UnsafePointer
	case *types.Struct:
		for field := range u.Fields() {
			if canBorrow(field.Type()) {
				return true
			}
		}
		return false
	case *types.Array:
		return canBorrow(u.Elem())
	}
	return true
}

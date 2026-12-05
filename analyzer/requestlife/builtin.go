package requestlife

import (
	"go/constant"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

func elementBorrows(t types.Type) bool {
	switch t := t.Underlying().(type) {
	case *types.Slice:
		return canBorrow(t.Elem())
	case *types.Map:
		return canBorrow(t.Key()) || canBorrow(t.Elem())
	}
	return false
}

func (a *analysisState) builtin(f *frame, name string, c *ssa.CallCommon, pos token.Pos) {
	switch name {
	case "clear":
		f.store(f.get(c.Args[0]), nil)
	case "delete":
		dst := f.get(c.Args[0])
		key := elementKey(c.Args[1])
		f.store(subaddress(dst, key), nil)
		f.store(subaddress(dst, "keys/"+key), nil)
	case "copy":
		if !elementBorrows(c.Args[0].Type()) {
			return
		}
		dst, src := c.Args[0], c.Args[1]
		n, _ := sliceSize(dst)
		m, _ := sliceSize(src)
		if n == 0 || m == 0 {
			return
		}
		data := f.sliceElements(src)
		dstRef := f.get(dst)
		if n >= 0 && m >= 0 {
			count := min(n, m)
			data = (location{limit: count + 1}).view(data)
			dstRef = sliceRange(dstRef, 0, count)
			f.store(dstRef, data)
		} else {
			// Either operand can still bound the copied prefix.
			if upper := max(n, m); upper >= 0 {
				data = (location{limit: upper + 1}).view(data)
			}
			f.write(dstRef, data, false)
		}
		a.publishElements(f, dstRef, data, pos, "copied into externally held storage")
	}
}

// sliceSize returns statically known length and capacity, or -1 for each
// unknown bound. Variadic append operands normally lower to slices of arrays.
func sliceSize(v ssa.Value) (length, capacity int64) { //nolint:nonamedreturns // Both results are independent slice bounds.
	bound := func(v ssa.Value, fallback int64) int64 {
		if v == nil {
			return fallback
		}
		if c, ok := v.(*ssa.Const); ok && c.Value != nil && c.Value.Kind() == constant.Int {
			if n, valid := constant.Int64Val(c.Value); valid {
				return n
			}
		}
		return -1
	}
	switch x := v.(type) {
	case *ssa.Const:
		if x.IsNil() {
			return 0, 0
		}
	case *ssa.MakeSlice:
		return bound(x.Len, -1), bound(x.Cap, -1)
	case *ssa.Slice:
		n, capacity := sliceSize(x.X)
		low := bound(x.Low, 0)
		if low < 0 {
			return -1, -1
		}
		return max(-1, bound(x.High, n)-low), max(-1, bound(x.Max, capacity)-low)
	}
	t := v.Type().Underlying()
	if p, ok := t.(*types.Pointer); ok {
		t = p.Elem().Underlying()
	}
	if arr, ok := t.(*types.Array); ok {
		return arr.Len(), arr.Len()
	}
	return -1, -1
}

func (f *frame) sliceElements(src ssa.Value) value {
	v := f.get(src)
	out := f.load(v)
	for path, l := range v {
		if path != "" {
			out.include(path, l)
		}
	}
	if elementBorrows(src.Type()) {
		out.include(anyIndex, leaf{sources: v[""].sources})
	}
	return out
}

func sliceRange(v value, start, length int64) value {
	out := sourceValue(v[""].sources)
	for loc := range v[""].refs {
		loc.low += start
		loc.limit = loc.low + length + 1
		out.include("", leaf{refs: map[location]struct{}{loc: {}}})
	}
	return out
}

func (a *analysisState) publishElements(f *frame, dst, elements value, pos token.Pos, message string) {
	for path, l := range elements {
		a.publish(f, subaddress(dst, path), pos, f.sources(value{"": l}), message)
	}
}

func (a *analysisState) appended(f *frame, x *ssa.Call) value {
	dst := x.Call.Args[0]
	old := f.get(dst)
	if len(x.Call.Args) < 2 {
		return old
	}
	src := x.Call.Args[1]
	n, capacity := sliceSize(dst)
	m, _ := sliceSize(src)
	if m == 0 {
		return old
	}
	added := f.sliceElements(src)
	if n >= 0 && m >= 0 && capacity-n >= m && len(old[""].refs) > 0 {
		tail := sliceRange(old, n, m)
		a.publishElements(f, tail, added, x.Pos(), "appended to externally held storage")
		f.store(tail, added)
		return sliceRange(old, 0, n+m)
	}

	// Keep copied members at their new indices. In particular, appending a
	// borrowed value does not change an owned element in the original prefix.
	elements := f.sliceElements(dst)
	for path, l := range added {
		i, rest, indexed := sliceIndex(path)
		switch {
		case n == 0:
			elements.include(path, l)
		case n >= 0 && indexed:
			elements.include(indexKey(n+i)+rest, l)
		default:
			// The result can retain these members, but their indices are unknown.
			elements.include("tail/"+path, l)
		}
	}
	f.memory[x] = elements
	out := reference(x)
	if capacity < 0 || n < 0 || m < 0 || capacity-n >= m {
		out.add(sourceValue(old[""].sources))
	}
	return out
}

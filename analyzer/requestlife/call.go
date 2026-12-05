package requestlife

import (
	"go/token"
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"
)

const cloneMethod = "Clone"

func acquired(inputs origins, pos token.Pos, label string, conditional bool) origins {
	out := origins{}
	for o := range inputs {
		o.pos, o.label = pos, label
		o.conditional = o.conditional || conditional
		out[o] = struct{}{}
	}
	return out
}

// substitute maps the callee's formal parameters (followed by its closure
// bindings) back to the actual arguments at this specific call.
func (a *analysisState) substitute(os origins, args []value, actuals []ssa.Value, pos token.Pos) value {
	out := value{}
	for o := range os {
		guard, possible := a.callGuard(o.guard, actuals)
		if !possible {
			continue
		}
		path := o.resultPath
		o.resultPath = ""
		if o.param < 0 {
			if !o.pos.IsValid() {
				o.pos = pos
			}
			o.guard = guard
			out.include(path, leaf{sources: origins{o: {}}})
			continue
		}
		if o.param >= len(args) {
			continue
		}
		v := selectPath(args[o.param], o.selector)
		if o.label != "" {
			from := o.pos
			if !from.IsValid() {
				from = pos
			}
			v = sourceValue(acquired(allSources(v), from, o.label, o.conditional))
		}
		for part, l := range v {
			resolved := origins{}
			addGuarded(resolved, l.sources, guard)
			out.include(path+part, leaf{sources: resolved})
		}
	}
	return out
}

func (a *analysisState) call(f *frame, c *ssa.CallCommon, pos token.Pos) value {
	if builtin, ok := c.Value.(*ssa.Builtin); ok {
		return builtinResult(f, builtin.Name(), c)
	}
	recv := f.sources(f.get(borrowedReceiver(c)))
	if i := retainedCallback(c); i >= 0 {
		a.retain(pos, f.sources(f.get(c.Args[i])), "captured by a callback that can outlive the handler")
	}
	if label, conditional := borrowedResult(c); label != "" {
		v := sourceValue(acquired(recv, pos, label, conditional))
		results := c.Signature().Results()
		if results.Len() == 1 {
			return v
		}
		out := value{}
		for i := range results.Len() {
			if canBorrow(results.At(i).Type()) {
				out.add(tupleField(i, v))
			}
		}
		return out
	}
	pkg, receiver, method := ownershipMethod(c)
	if dst, paths, conditional := boundFields(c); len(paths) > 0 {
		os := sourceValue(acquired(recv, pos, "fiber.Bind."+method, conditional))
		for _, path := range paths {
			f.store(subaddress(f.get(dst), path), os)
		}
		return nil
	}
	if input, ctx := appCopyInput(c); input != nil {
		v := f.get(input)
		if ctx == nil {
			return v
		}
		if len(f.sources(f.get(ctx))) != 0 {
			os := origins{}
			for o := range f.sources(v) {
				o.conditional = true
				os[o] = struct{}{}
			}
			return sourceValue(os)
		}
	}
	switch pkg {
	case ownershipFiber, ownershipFastHTTP:
		return nil // Only the inventoried API results have an ownership contract.
	case "strings", "bytes":
		if receiver == "" && method == cloneMethod {
			return nil
		}
	case "maps", "slices":
		if receiver == "" && method == cloneMethod && len(c.Args) == 1 {
			v := f.get(c.Args[0])
			out := f.load(v)
			for k, l := range v {
				if k != "" {
					out.include(k, l)
				}
			}
			// The container is new. For strings and reference-bearing elements
			// the copied elements may themselves still reference request data.
			if elementBorrows(c.Args[0].Type()) {
				out.include(anyIndex, leaf{sources: v[""].sources})
			}
			return out
		}
	case "context":
		if method == "WithValue" && len(c.Args) == 3 {
			os := origins{}
			for _, arg := range c.Args {
				maps.Copy(os, f.sources(f.get(arg)))
			}
			return sourceValue(os)
		}
	}
	callee := c.StaticCallee()
	if callee == nil {
		return nil
	}
	s := a.lookup(callee)
	actuals := c.Args
	if closure, ok := c.Value.(*ssa.MakeClosure); ok {
		actuals = slices.Concat(actuals, closure.Bindings)
	}
	args := make([]value, len(actuals))
	for i, arg := range actuals {
		args[i] = f.shape(f.get(arg))
	}
	for k, os := range s.sinks {
		at := k.pos
		if !at.IsValid() {
			at = pos
		}
		resolved := allSources(a.substitute(os, args, actuals, pos))
		if k.target == 0 {
			a.retain(at, resolved, k.message)
		} else if k.target <= len(c.Args) {
			a.publish(f.get(c.Args[k.target-1]), at, resolved, k.message)
		}
	}
	out := value{}
	for i, os := range s.results {
		v := a.substitute(os, args, actuals, pos)
		if len(s.results) == 1 {
			return v
		}
		out.add(tupleField(i, v))
	}
	return out
}

func elementBorrows(t types.Type) bool {
	switch t := t.Underlying().(type) {
	case *types.Slice:
		return canBorrow(t.Elem())
	case *types.Map:
		return canBorrow(t.Key()) || canBorrow(t.Elem())
	}
	return false
}

func builtinResult(f *frame, name string, c *ssa.CallCommon) value {
	switch name {
	case "clear":
		f.store(f.get(c.Args[0]), nil)
	case "delete":
		dst := f.get(c.Args[0])
		key := elementKey(c.Args[1])
		f.store(subaddress(dst, key), nil)
		f.store(subaddress(dst, "keys/"+key), nil)
	case "copy":
		if elementBorrows(c.Args[0].Type()) {
			f.store(subaddress(f.get(c.Args[0]), anyIndex), sourceValue(f.sources(f.get(c.Args[1]))))
		}
	}
	if name != "append" || len(c.Args) == 0 {
		return nil
	}
	v := value{}
	v.add(f.get(c.Args[0]))
	if elementBorrows(c.Args[0].Type()) {
		for _, arg := range c.Args[1:] {
			v.include(anyIndex, leaf{sources: f.sources(f.get(arg))})
		}
	}
	return v
}

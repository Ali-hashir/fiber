package requestlife

import (
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"
)

type analysisState struct {
	fn         *ssa.Function
	lookup     func(*ssa.Function) summary
	conditions map[ssa.Value]bool
	reclaimed  map[*ssa.Go]ssa.Value
	receives   map[*ssa.MakeChan]map[*ssa.UnOp]ssa.Value
	guard      boolGuard
	result     summary
}

type pathState struct {
	block, prev *ssa.BasicBlock
	frame       *frame
	conditions  map[ssa.Value]bool
}

func sameValue(a, b value) bool {
	return maps.EqualFunc(a, b, func(x, y leaf) bool { return maps.Equal(x.sources, y.sources) && maps.Equal(x.refs, y.refs) })
}

func samePath(a, b pathState) bool {
	return slices.Equal(a.frame.deferred, b.frame.deferred) && a.prev == b.prev && maps.Equal(a.conditions, b.conditions) && maps.EqualFunc(a.frame.values, b.frame.values, sameValue) && maps.EqualFunc(a.frame.memory, b.frame.memory, sameValue)
}

func analyze(fn *ssa.Function, lookup func(*ssa.Function) summary) summary {
	a := analysisState{fn: fn, lookup: lookup, result: summary{results: make([]origins, fn.Signature.Results().Len()), sinks: map[sink]origins{}}}
	if len(fn.Blocks) == 0 {
		return a.result
	}
	f := newFrame()
	for i, p := range fn.Params {
		if !canBorrow(p.Type()) {
			continue
		}
		os := origins{{param: i}: {}}
		if fiberContext(p.Type()) && len(fn.Params) == 1 && fn.Signature.Results().Len() == 1 && types.Identical(fn.Signature.Results().At(0).Type(), types.Universe.Lookup("error").Type()) {
			os[origin{param: -1, pos: p.Pos(), label: "Fiber context"}] = struct{}{}
		}
		f.values[p] = sourceValue(os)
		if isReference(p.Type()) {
			f.values[p].add(reference(p))
		}
	}
	for i, v := range fn.FreeVars {
		o := sourceValue(origins{{param: len(fn.Params) + i}: {}})
		f.values[v] = o
	}
	queue := []pathState{{block: fn.Blocks[0], frame: f, conditions: map[ssa.Value]bool{}}}
	seen := map[*ssa.BasicBlock][]pathState{}
	for len(queue) > 0 {
		p := queue[0]
		queue = queue[1:]
		prev := seen[p.block]
		// Dropping excess paths can miss a finding, but never invents a path
		// by combining mutually exclusive states. Loops usually stabilize
		// after one back edge as scalar values have no provenance.
		if len(prev) >= 32 || slices.ContainsFunc(prev, func(q pathState) bool { return samePath(q, p) }) {
			continue
		}
		seen[p.block] = append(prev, p)
		f = p.frame.fork()
		conditions := maps.Clone(p.conditions)
		a.conditions = conditions
		a.guard = formalGuard(fn, conditions)
		// Evaluate phi operands simultaneously against the incoming frame.
		for _, ins := range p.block.Instrs {
			if phi, ok := ins.(*ssa.Phi); ok {
				if k := slices.Index(p.block.Preds, p.prev); k >= 0 {
					f.values[phi] = p.frame.get(phi.Edges[k])
				}
			}
		}
		for _, ins := range p.block.Instrs {
			if v, ok := ins.(ssa.Value); ok {
				delete(conditions, v)
				// A loop can evaluate the same SSA definition on a later iteration.
				if len(prev) != 0 {
					for predicate := range conditions {
						if operand, _, _ := constantTest(predicate); operand == v {
							delete(conditions, predicate)
						}
					}
				}
			}
			a.step(f, ins)
		}
		for i, next := range p.block.Succs {
			facts := conditions
			if last, ok := p.block.Instrs[len(p.block.Instrs)-1].(*ssa.If); ok {
				cond, truth := boolTerm(last.Cond, i == 0)
				if b := boolLiteral(cond); b != 0 && b != truthByte(truth) {
					continue
				}
				if !compatibleBranch(conditions, cond, truth) {
					continue
				}
				facts = maps.Clone(conditions)
				facts[cond] = truth
			}
			queue = append(queue, pathState{next, p.block, f, facts})
		}
	}
	return a.result
}

// constantTest recognizes scalar comparisons against a literal. The SSA operand
// distinguishes a repeated test of the same value from two independent calls.
func constantTest(cond ssa.Value) (operand ssa.Value, literal constant.Value, equality bool) { //nolint:nonamedreturns // Identify the two operands and comparison sense.
	op, ok := cond.(*ssa.BinOp)
	if !ok || op.Op != token.EQL && op.Op != token.NEQ {
		return nil, nil, false
	}
	for _, pair := range [...][2]ssa.Value{{op.X, op.Y}, {op.Y, op.X}} {
		if literal, ok := pair[1].(*ssa.Const); ok && literal.Value != nil {
			return pair[0], literal.Value, op.Op == token.EQL
		}
	}
	return nil, nil, false
}

func compatibleBranch(facts map[ssa.Value]bool, cond ssa.Value, truth bool) bool {
	if previous, ok := facts[cond]; ok {
		return previous == truth
	}
	operand, literal, equality := constantTest(cond)
	if operand == nil {
		return true
	}
	equal := truth == equality
	for other, outcome := range facts {
		x, k, eq := constantTest(other)
		if x != operand {
			continue
		}
		previouslyEqual := outcome == eq
		if constant.Compare(literal, token.EQL, k) {
			if equal != previouslyEqual {
				return false
			}
		} else if equal && previouslyEqual {
			return false
		}
	}
	return true
}

func isReference(t types.Type) bool {
	switch t.Underlying().(type) {
	case *types.Pointer, *types.Map, *types.Chan, *types.Slice:
		return true
	}
	return false
}

func (a *analysisState) retain(pos token.Pos, os origins, message string) {
	a.record(sink{pos: pos, message: message}, os)
}

func (a *analysisState) record(k sink, os origins) {
	if !k.pos.IsValid() || len(os) == 0 {
		return
	}
	if a.result.sinks[k] == nil {
		a.result.sinks[k] = origins{}
	}
	addGuarded(a.result.sinks[k], os, a.guard)
}

// Publication through a parameter is an effect until a caller supplies
// evidence that the destination is external. A local pointer or channel does
// not itself let its contents outlive the handler.
func (a *analysisState) publish(f *frame, dst value, pos token.Pos, os origins, message string) {
	if len(os) == 0 {
		return
	}
	for loc := range dst[""].refs {
		if f.globallyReachable(loc) {
			a.retain(pos, os, message)
			continue
		}
		switch p := loc.base.(type) {
		case *ssa.Global:
			a.retain(pos, os, message)
		case *ssa.Parameter:
			if i := slices.Index(a.fn.Params, p); i >= 0 {
				a.record(sink{pos: pos, message: message, target: i + 1}, os)
			}
		}
	}
}

func globalName(v value) string {
	for loc := range v[""].refs {
		if g, ok := loc.base.(*ssa.Global); ok {
			return g.Name()
		}
	}
	return ""
}

func (a *analysisState) step(f *frame, ins ssa.Instruction) {
	get := f.get
	switch x := ins.(type) {
	case *ssa.Alloc:
		f.values[x] = reference(x)
		delete(f.memory, x)
	case *ssa.MakeSlice:
		f.values[x] = reference(x)
		delete(f.memory, x)
	case *ssa.MakeMap:
		f.values[x] = reference(x)
		delete(f.memory, x)
	case *ssa.MakeChan:
		f.values[x] = reference(x)
		delete(f.memory, x)
	case *ssa.Phi: // Already selected from the incoming edge.
	case *ssa.ChangeType:
		f.values[x] = get(x.X)
	case *ssa.ChangeInterface:
		f.values[x] = get(x.X)
	case *ssa.MakeInterface:
		f.values[x] = get(x.X)
	case *ssa.SliceToArrayPointer:
		f.values[x] = get(x.X)
	case *ssa.Convert:
		// Go's string-to-byte-slice and byte-slice-to-string conversions
		// copy. Named representations of the same kind preserve storage.
		if types.Identical(x.Type().Underlying(), x.X.Type().Underlying()) {
			f.values[x] = get(x.X)
		}
	case *ssa.TypeAssert:
		if canBorrow(x.AssertedType) {
			v := get(x.X)
			if x.CommaOk {
				v = tupleField(0, v)
			}
			f.values[x] = v
		}
	case *ssa.MakeClosure:
		v := value{}
		for i, b := range x.Bindings {
			v.add(tupleField(i, get(b)))
		}
		f.values[x] = v
	case *ssa.Slice:
		f.values[x] = reslice(get(x.X), x)
	case *ssa.FieldAddr:
		f.values[x] = addressOfPart(get(x.X), fieldKey(x.Field))
	case *ssa.IndexAddr:
		f.values[x] = addressOfPart(get(x.X), elementKey(x.Index))
	case *ssa.Field:
		f.values[x] = readPart(f, get(x.X), fieldKey(x.Field), x.Type())
	case *ssa.Index:
		f.values[x] = readPart(f, get(x.X), elementKey(x.Index), x.Type())
	case *ssa.Range:
		f.values[x] = get(x.X)
	case *ssa.Next:
		it, ok := x.Iter.(*ssa.Range)
		if !ok {
			return
		}
		m, ok := it.X.Type().Underlying().(*types.Map)
		if !ok {
			return
		} // Iterating over a string yields scalar offsets and runes.
		v := get(x.Iter)
		elems := readPart(f, v, anyIndex, m.Elem())
		out := tupleField(2, elems)
		if canBorrow(m.Key()) {
			keys := project(f.load(v), "keys/")
			keys.add(project(v, "keys/"))
			keys.add(sourceValue(v[""].sources))
			out.add(tupleField(1, sourceValue(f.sources(keys))))
		}
		f.values[x] = out
	case *ssa.Lookup:
		m, ok := x.X.Type().Underlying().(*types.Map)
		if !ok {
			return
		}
		v := readPart(f, get(x.X), elementKey(x.Index), m.Elem())
		if x.CommaOk {
			v = tupleField(0, v)
		}
		f.values[x] = v
	case *ssa.Extract:
		f.values[x] = project(get(x.Tuple), fieldKey(x.Index))
	case *ssa.UnOp:
		v := get(x.X)
		switch x.Op { //nolint:exhaustive // Only dereference and channel receive preserve a borrow.
		case token.MUL:
			if !canBorrow(x.Type()) {
				return
			}
			r := f.load(v)
			r.add(sourceValue(v[""].sources))
			if isReference(x.Type()) {
				for loc := range v[""].refs {
					_, global := loc.base.(*ssa.Global)
					_, initialized := f.memory[loc.base]
					if global && !initialized {
						r.include("", leaf{refs: map[location]struct{}{loc: {}}})
					}
				}
			}
			f.values[x] = r
		case token.ARROW:
			r := f.get(a.receive(x))
			if x.CommaOk {
				r = tupleField(0, r)
			}
			f.values[x] = r
		}
	case *ssa.Store:
		dst := get(x.Addr)
		message := "assigned through externally held storage"
		if name := globalName(dst); name != "" {
			message = "assigned to package variable " + name
		}
		a.publish(f, dst, x.Pos(), f.sources(get(x.Val)), message)
		f.store(dst, get(x.Val))
	case *ssa.MapUpdate:
		dst := get(x.Map)
		os := f.sources(get(x.Key))
		maps.Copy(os, f.sources(get(x.Value)))
		a.publish(f, dst, x.Pos(), os, "stored in an external map")
		key := elementKey(x.Key)
		f.store(subaddress(dst, key), get(x.Value))
		f.store(subaddress(dst, "keys/"+key), get(x.Key))
	case *ssa.Send:
		a.send(f, x.Pos(), get(x.Chan), get(x.X))
	case *ssa.Select:
		for _, state := range x.States {
			if state.Dir == types.SendOnly {
				a.send(f, state.Pos, get(state.Chan), get(state.Send))
			}
		}
	case *ssa.Go:
		// A managed worker can still publish data of its own.
		a.call(f.fork(), &x.Call, x.Pos())
		if !joinedClosure(x) {
			a.async(f, x)
		}
	case *ssa.Defer:
		// Go evaluates arguments now, but a closure reads captured storage
		// when the deferred call executes. SSA retains the evaluated operands.
		if !slices.Contains(f.deferred, x) {
			f.deferred = append(f.deferred, x)
		}
	case *ssa.RunDefers, *ssa.Panic:
		for _, call := range slices.Backward(f.deferred) {
			a.call(f, &call.Call, call.Pos())
		}
		f.deferred = nil
	case *ssa.Call:
		if builtin, ok := x.Call.Value.(*ssa.Builtin); ok && builtin.Name() == "append" {
			f.values[x] = a.appended(f, x)
			return
		}
		if groupMethod(&x.Call) == "Go" {
			callback := x.Call.Args[len(x.Call.Args)-1]
			// Waiting protects the callback's lifetime, but does not undo a
			// publication the callback makes while it is running.
			a.call(f.fork(), &ssa.CallCommon{Value: callback}, x.Pos())
			if !waitsForGroup(x, borrowedReceiver(&x.Call), nil) {
				a.retain(x.Pos(), f.sources(get(callback)), "captured by a goroutine")
			}
		}
		result := a.call(f, &x.Call, x.Pos())
		pkg, _, name := ownershipMethod(&x.Call)
		if (pkg == "maps" || pkg == "slices") && name == cloneMethod {
			f.values[x] = reference(x)
			f.memory[x] = result
		} else {
			f.values[x] = result
		}
	case *ssa.Return:
		for i, v := range x.Results {
			if a.result.results[i] == nil {
				a.result.results[i] = origins{}
			}
			for path, l := range f.shape(get(v)) {
				members := origins{}
				for o := range l.sources {
					o.resultPath = path
					members[o] = struct{}{}
				}
				addGuarded(a.result.results[i], members, a.guard)
			}
		}
	}
}

func tupleField(n int, v value) value {
	out := value{}
	for k, l := range v {
		out.include(fieldKey(n)+k, l)
	}
	return out
}

func addressOfPart(v value, key string) value {
	out := subaddress(v, key)
	out.add(sourceValue(selected(v[""].sources, key)))
	return out
}

func readPart(f *frame, v value, key string, t types.Type) value {
	if !canBorrow(t) {
		return nil
	}
	out := project(v, key)
	out.add(project(f.load(v), key))
	out.add(sourceValue(selected(v[""].sources, key)))
	return out
}

// Match a receive only when the channel's entire lifetime is a straight-line
// sequence of local operations. A shared channel may have other consumers.
func (a *analysisState) receive(at *ssa.UnOp) ssa.Value {
	q, ok := at.X.(*ssa.MakeChan)
	if !ok || q.Block() != at.Block() {
		return nil
	}
	if cache, ok := a.receives[q]; ok {
		return cache[at]
	}
	if a.receives == nil {
		a.receives = make(map[*ssa.MakeChan]map[*ssa.UnOp]ssa.Value)
	}
	a.receives[q] = localReceives(q)
	return a.receives[q][at]
}

func localReceives(q *ssa.MakeChan) map[*ssa.UnOp]ssa.Value {
	const closeBuiltin = "close"
	size, ok := q.Size.(*ssa.Const)
	if !ok || size.Value == nil {
		return nil
	}
	capacity, ok := constant.Int64Val(size.Value)
	if !ok {
		return nil
	}
	for _, use := range *q.Referrers() {
		if use.Block() != q.Block() {
			return nil
		}
		switch u := use.(type) {
		case *ssa.Send:
			if u.Chan != q || u.X == q {
				return nil
			}
		case *ssa.UnOp:
			if u.Op != token.ARROW {
				return nil
			}
		case *ssa.Call:
			b, ok := u.Call.Value.(*ssa.Builtin)
			if !ok || b.Name() != closeBuiltin && b.Name() != "len" && b.Name() != "cap" {
				return nil
			}
		case *ssa.DebugRef:
		default:
			return nil
		}
	}
	matched := make(map[*ssa.UnOp]ssa.Value)
	var queue []ssa.Value
	closed := false
	for _, ins := range q.Block().Instrs {
		switch x := ins.(type) {
		case *ssa.Send:
			if x.Chan == q {
				if closed || int64(len(queue)) >= capacity {
					return matched // No later receive can execute.
				}
				queue = append(queue, x.X)
			}
		case *ssa.UnOp:
			if x.Op == token.ARROW && x.X == q {
				if len(queue) == 0 {
					return matched // Blocks, or reads only zero values after close.
				}
				matched[x] = queue[0]
				queue = queue[1:]
			}
		case *ssa.Call:
			if b, ok := x.Call.Value.(*ssa.Builtin); ok && b.Name() == closeBuiltin && x.Call.Args[0] == q {
				closed = true
			}
		}
	}
	return matched
}

func (a *analysisState) send(f *frame, pos token.Pos, ch, v value) {
	a.publish(f, ch, pos, f.sources(v), "sent on an external channel")
	f.store(ch, v)
}

func (a *analysisState) async(f *frame, start *ssa.Go) {
	call := &start.Call
	payload := f.sources(f.get(call.Value))
	if len(payload) != 0 {
		protected, checked := a.reclaimed[start]
		if !checked {
			if a.reclaimed == nil {
				a.reclaimed = make(map[*ssa.Go]ssa.Value)
			}
			protected = reclaimedBinding(start)
			a.reclaimed[start] = protected
		}
		if protected != nil {
			// The completion protocol covers this context only. A second
			// context or separately captured request buffer still escapes.
			if closure, ok := call.Value.(*ssa.MakeClosure); ok {
				payload = origins{}
				for _, binding := range closure.Bindings {
					if binding != protected {
						maps.Copy(payload, f.sources(f.get(binding)))
					}
				}
			}
		}
	}
	for _, arg := range call.Args {
		maps.Copy(payload, f.sources(f.get(arg)))
	}
	a.retain(start.Pos(), payload, "passed to a goroutine")
}

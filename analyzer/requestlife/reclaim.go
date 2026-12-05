package requestlife

import (
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

const rawRequestType = "RequestCtx"

// reclaimedBinding returns the one captured Fiber context covered by the
// worker's completion protocol. Other captures and the worker's own escape
// effects still need ordinary analysis.
func reclaimedBinding(start *ssa.Go) ssa.Value {
	worker, ok := start.Call.Value.(*ssa.MakeClosure)
	fn := start.Call.StaticCallee()
	if !ok || fn == nil {
		return nil
	}
	closure, deferred := completionDefer(start)
	done := completionChannel(start, closure, deferred)
	if done == nil {
		return nil
	}
	for i, binding := range worker.Bindings {
		cell, ok := binding.(*ssa.Alloc)
		if !ok || !singleOwner(cell, worker, fn.FreeVars[i]) {
			continue
		}
		budget := 4096 // shared across the worker, the caller, and all helper invocations
		proof := reclaimProof{owner: cell, done: done, pkg: start.Parent().Pkg, budget: &budget}
		callback := reclaimProof{owner: fn.FreeVars[i], pkg: proof.pkg, budget: &budget, worker: true}
		// A worker must not itself recycle the context early.
		if _, ok := callback.walk(fn.Blocks[0], 0, 0); !ok {
			continue
		}
		if beforeInstruction(start, proof.alreadyManaged) {
			continue
		}
		block := start.Block()
		proof.requireSafe = true
		if _, ok := proof.walk(block, slices.Index(block.Instrs, ssa.Instruction(start))+1, 0); ok {
			return cell
		}
	}
	return nil
}

// Both sides must keep referring to the same handler parameter, even if a
// second context with the same type is in scope.
func singleOwner(cell *ssa.Alloc, worker *ssa.MakeClosure, free *ssa.FreeVar) bool {
	writes := 0
	for _, use := range *cell.Referrers() {
		switch x := use.(type) {
		case *ssa.Store:
			p, ok := x.Val.(*ssa.Parameter)
			if !ok || !fiberContext(p.Type()) || x.Addr != cell {
				return false
			}
			writes++
		case *ssa.UnOp:
			if x.Op != token.MUL {
				return false
			}
		case *ssa.MakeClosure:
			if x != worker {
				return false
			}
		default:
			return false
		}
	}
	return writes == 1 && readonlyCell(free)
}

func readonlyCell(v *ssa.FreeVar) bool {
	for _, ref := range *v.Referrers() {
		switch x := ref.(type) {
		case *ssa.UnOp:
			if x.Op != token.MUL {
				return false
			}
		case *ssa.MakeClosure:
			fn, ok := x.Fn.(*ssa.Function)
			if !ok {
				return false
			}
			for i, b := range x.Bindings {
				if b == v && !readonlyCell(fn.FreeVars[i]) {
					return false
				}
			}
		default:
			return false
		}
	}
	return true
}

type reclaimState uint8

const (
	workerJoined reclaimState = 1 << iota
	fiberHeld
	transportHeld
)

func (s reclaimState) safe() bool {
	return s&workerJoined != 0 || s&(fiberHeld|transportHeld) == fiberHeld|transportHeld
}

type reclaimProof struct {
	owner, done, raw ssa.Value
	pkg              *ssa.Package
	budget           *int
	depth            int
	requireSafe      bool
	worker           bool
}

// match permits the load of a validated, write-once closure cell or a
// receive-only channel conversion. It never treats another ctx as an alias
// merely because its request-data provenance looks the same.
func matches(v, target ssa.Value) bool {
	if target == nil || v == nil {
		return false
	}
	if v == target {
		return true
	}
	switch x := v.(type) {
	case *ssa.ChangeInterface:
		return matches(x.X, target)
	case *ssa.TypeAssert:
		return !x.CommaOk && matches(x.X, target)
	case *ssa.UnOp:
		return x.Op == token.MUL && x.X == target
	case *ssa.ChangeType:
		return matches(x.X, target)
	}
	return false
}

func (p *reclaimProof) rawCtx(v ssa.Value) bool {
	if matches(v, p.raw) {
		return true
	}
	call, ok := v.(*ssa.Call)
	if !ok {
		return false
	}
	pkg, _, method := ownershipMethod(&call.Call)
	return pkg == ownershipFiber && method == rawRequestType && matches(borrowedReceiver(&call.Call), p.owner)
}

// forceRelease can invalidate a handoff even if deferred before the goroutine.
func (p *reclaimProof) forceRelease(c *ssa.CallCommon) bool {
	pkg, _, method := ownershipMethod(c)
	if pkg != ownershipFiber {
		return false
	}
	switch method {
	case "ForceRelease":
		return true
	case "Reset":
		return matches(borrowedReceiver(c), p.owner)
	case "ReleaseCtx":
		v := c.Args[len(c.Args)-1]
		fresh, ok := v.(*ssa.Call)
		if !ok {
			return true
		}
		originPkg, originRecv, originName := ownershipMethod(&fresh.Call)
		return originPkg != ownershipFiber || originRecv != fiberAppType || originName != "AcquireCtx"
	}
	return false
}

// A previously armed latch may release the ctx even after Abandon. Also
// reject a deferred release installed before this new worker began.
func (p *reclaimProof) alreadyManaged(ins ssa.Instruction) bool {
	call, ok := ins.(ssa.CallInstruction)
	if !ok {
		return false
	}
	c := call.Common()
	pkg, _, method := ownershipMethod(c)
	if pkg == ownershipFiber && method == "ScheduleReclaim" && matches(borrowedReceiver(c), p.owner) {
		return true
	}
	switch ins.(type) {
	case *ssa.Defer, *ssa.Go:
		return p.forceRelease(c) || p.takesOwner(c)
	}
	return false
}

type reclaimPath struct {
	block     *ssa.BasicBlock
	selection *ssa.Select
	offset    int
	arm       int
	state     reclaimState
}

// Enumerate exact selected arms. A select which also listens to a timer
// establishes completion only on the receive from the worker. At a helper
// boundary keep just the guarantees shared by every normal return.
func (p *reclaimProof) walk(entry *ssa.BasicBlock, offset int, initial reclaimState) (reclaimState, bool) {
	result := workerJoined | fiberHeld | transportHeld
	queue := []reclaimPath{{block: entry, offset: offset, state: initial}}
	seen := map[reclaimPath]bool{}
	for len(queue) > 0 {
		path := queue[len(queue)-1]
		queue = queue[:len(queue)-1]
		if seen[path] {
			continue
		}
		*p.budget -= len(path.block.Instrs) - path.offset + 1
		if *p.budget < 0 {
			return 0, false
		}
		seen[path] = true
		for i := path.offset; i < len(path.block.Instrs); i++ {
			switch x := path.block.Instrs[i].(type) {
			case *ssa.UnOp:
				if x.Op == token.ARROW && matches(x.X, p.done) {
					path.state |= workerJoined
				}
			case *ssa.Select:
				if !slices.ContainsFunc(x.States, func(s *ssa.SelectState) bool { return s.Dir == types.RecvOnly && matches(s.Chan, p.done) }) {
					continue
				}
				for j, s := range x.States {
					next := path
					next.selection, next.arm, next.offset = x, j, i+1
					if s.Dir == types.RecvOnly && matches(s.Chan, p.done) {
						next.state |= workerJoined
					}
					queue = append(queue, next)
				}
				if !x.Blocking {
					path.selection, path.arm, path.offset = x, -1, i+1
					queue = append(queue, path)
				}
				goto nextPath
			case *ssa.Call:
				state, ok := p.call(&x.Call, path.state)
				if !ok {
					return 0, false
				}
				path.state = state
			case *ssa.Go:
				// An inner worker may release the object, but its actions can
				// never establish an ordered handoff for the enclosing one.
				if _, ok := p.call(&x.Call, path.state); !ok {
					return 0, false
				}
			case *ssa.Defer:
				if _, ok := p.call(&x.Call, path.state); !ok || p.takesOwner(&x.Call) {
					return 0, false
				}
			case *ssa.Store:
				if p.rawCtx(x.Addr) || p.rawCtx(x.Val) {
					return 0, false
				}
			case *ssa.Panic:
				if !path.state.safe() {
					return 0, false
				}
			case *ssa.Return:
				if slices.ContainsFunc(x.Results, p.rawCtx) {
					return 0, false
				}
				result &= path.state
				// Different paths can discharge the obligation differently.
				if p.requireSafe && !path.state.safe() {
					return 0, false
				}
			case *ssa.If:
				for j, succ := range path.block.Succs {
					next := path
					if !p.branch(&next, x.Cond, j == 0) {
						continue
					}
					next.block, next.offset = succ, 0
					queue = append(queue, next)
				}
				goto nextPath
			}
		}
		for _, succ := range path.block.Succs {
			next := path
			next.block, next.offset = succ, 0
			queue = append(queue, next)
		}
	nextPath:
	}
	return result, true
}

func (p *reclaimProof) branch(path *reclaimPath, cond ssa.Value, truth bool) bool {
	test, ok := cond.(*ssa.BinOp)
	if !ok || test.Op != token.EQL && test.Op != token.NEQ {
		return true
	}
	equal := truth == (test.Op == token.EQL)
	lit, ok := test.Y.(*ssa.Const)
	if !ok {
		return true
	}
	if x, ok := test.X.(*ssa.Extract); ok && x.Index == 0 && x.Tuple == path.selection && lit.Value != nil && lit.Value.Kind() == constant.Int {
		index, valid := constant.Int64Val(lit.Value)
		return valid && (int64(path.arm) == index) == equal
	}
	if result, ok := test.X.(*ssa.Call); ok && lit.IsNil() {
		pkg, recv, method := ownershipMethod(&result.Call)
		if pkg == ownershipFastHTTP && recv == rawRequestType && method == "LastTimeoutErrorResponse" && p.rawCtx(borrowedReceiver(&result.Call)) {
			if equal {
				path.state &^= transportHeld
			} else {
				path.state |= transportHeld
			}
		}
	}
	return true
}

func (p *reclaimProof) takesOwner(c *ssa.CallCommon) bool {
	participates := func(v ssa.Value) bool {
		return v != nil && (v == p.owner || matches(v, p.owner) || p.rawCtx(v))
	}
	if closure, ok := c.Value.(*ssa.MakeClosure); ok && slices.ContainsFunc(closure.Bindings, participates) {
		return true
	}
	return slices.ContainsFunc(c.Args, participates) || (c.IsInvoke() && participates(c.Value))
}

func (p *reclaimProof) call(c *ssa.CallCommon, state reclaimState) (reclaimState, bool) {
	if state&workerJoined != 0 {
		return state, true
	}
	if p.forceRelease(c) {
		return 0, false
	}
	pkg, recv, method := ownershipMethod(c)
	receiver := borrowedReceiver(c)
	if pkg == ownershipFiber && matches(receiver, p.owner) {
		switch method {
		case "Abandon":
			return state | fiberHeld, true
		case "ScheduleReclaim":
			if !c.IsInvoke() || len(c.Args) != 2 || !matches(c.Args[0], p.done) {
				return 0, false
			}
			return state | fiberHeld, true
		case rawRequestType, "App":
			return state, true
		}
		// An ordinary synchronous worker may read its own context.
		if p.worker {
			if label, _ := borrowedResult(c); label != "" {
				return state, true
			}
		}
	}
	if pkg == ownershipFastHTTP && recv == rawRequestType && p.rawCtx(receiver) {
		switch method {
		case "TimeoutError", "TimeoutErrorWithCode", "TimeoutErrorWithResponse":
			return state | transportHeld, true
		case "LastTimeoutErrorResponse", "Conn", "RemoteAddr":
			return state, true
		default:
			return 0, false
		}
	}
	callee := c.StaticCallee()
	if callee == nil || callee.Pkg != p.pkg || len(callee.Blocks) == 0 {
		// The worker may synchronously invoke the supplied Fiber handler.
		// Other opaque calls taking this context or its transport could
		// release it or overwrite the transport's timeout response.
		sig := c.Signature()
		handler := p.worker && callee == nil && !c.IsInvoke() && len(c.Args) == 1 &&
			fiberContext(c.Args[0].Type()) && sig.Results().Len() == 1 &&
			types.Identical(sig.Results().At(0).Type(), types.Universe.Lookup("error").Type())
		return state, handler || !p.takesOwner(c)
	}
	if p.depth >= 7 || len(c.Args) != len(callee.Params) {
		return 0, false
	}
	child := reclaimProof{pkg: p.pkg, depth: p.depth + 1, budget: p.budget, worker: p.worker}
	bind := func(arg, formal ssa.Value) bool {
		var slot *ssa.Value
		switch {
		case matches(arg, p.owner):
			slot = &child.owner
		case matches(arg, p.done):
			slot = &child.done
		case p.rawCtx(arg):
			slot = &child.raw
		default:
			return true
		}
		if *slot != nil {
			return false
		}
		*slot = formal
		return true
	}
	for i, arg := range c.Args {
		if !bind(arg, callee.Params[i]) {
			return 0, false
		}
	}
	if closure, ok := c.Value.(*ssa.MakeClosure); ok {
		for i, arg := range closure.Bindings {
			if !bind(arg, callee.FreeVars[i]) {
				return 0, false
			}
		}
	}
	return child.walk(callee.Blocks[0], 0, state)
}

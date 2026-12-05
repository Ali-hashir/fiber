package requestlife

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

func groupMethod(c *ssa.CallCommon) string {
	pkg, recv, method := ownershipMethod(c)
	if pkg == "sync" && recv == "WaitGroup" {
		return method
	}
	return ""
}

// waitsForGroup proves a join on a local group. For a manual launch, the
// worker owns the matching Done and a single Add(1) precedes the launch.
func waitsForGroup(start ssa.Instruction, group ssa.Value, worker *ssa.MakeClosure) bool {
	cell, ok := group.(*ssa.Alloc)
	if !ok {
		return false
	}
	added, deferredWait := false, false
	for _, use := range *cell.Referrers() {
		if use == worker {
			continue
		}
		call, ok := use.(ssa.CallInstruction)
		if !ok || borrowedReceiver(call.Common()) != cell {
			return false
		}
		switch groupMethod(call.Common()) {
		case "Go":
		case "Wait":
			if _, ok := call.(*ssa.Defer); ok && dominates(call, start) {
				deferredWait = true
			}
		case "Add":
			delta, ok := call.Common().Args[1].(*ssa.Const)
			_, direct := call.(*ssa.Call)
			if worker == nil || added || !direct || !ok || delta.Int64() != 1 || !dominates(call, start) {
				return false
			}
			// One Add outside a loop cannot account for every iteration's
			// worker. In the same block, each execution performs both.
			if call.Block() != start.Block() && launchRepeats(start) {
				return false
			}
			added = true
		default:
			// An independent Done or reassignment can release another worker.
			return false
		}
	}
	if worker != nil && !added {
		return false
	}
	return deferredWait || waitsOnAllReturns(start, cell, func(ins ssa.Instruction) bool {
		call, ok := ins.(ssa.CallInstruction)
		if !ok || groupMethod(call.Common()) != "Wait" || borrowedReceiver(call.Common()) != cell {
			return false
		}
		_, async := call.(*ssa.Go)
		return !async
	})
}

func dominates(earlier, later ssa.Instruction) bool {
	if earlier.Block() != later.Block() {
		return earlier.Block().Dominates(later.Block())
	}
	instrs := earlier.Block().Instrs
	return slices.Index(instrs, earlier) < slices.Index(instrs, later)
}

// Visit only paths that have not waited yet. A loop back edge can run
// another task in the same group; only an exit bypassing the wait matters.
func waitsOnAllReturns(start, allocation ssa.Instruction, match func(ssa.Instruction) bool) bool {
	entry := start.Block()
	next := []*ssa.BasicBlock{entry}
	seen := map[*ssa.BasicBlock]bool{}
	matched := false
	offset := slices.Index(entry.Instrs, start) + 1
	for len(next) > 0 {
		block := next[len(next)-1]
		next = next[:len(next)-1]
		instrs := block.Instrs[offset:]
		offset = 0
		joined := false
		for _, ins := range instrs {
			// A fresh group in the next iteration cannot join this worker.
			if ins == allocation {
				return false
			}
			if match(ins) {
				joined, matched = true, true
				break
			}
			if call, ok := ins.(*ssa.Call); ok {
				pkg, _, name := ownershipMethod(&call.Call)
				if pkg == "runtime" && name == "Goexit" {
					return false
				}
			}
		}
		if joined {
			continue
		}
		if len(block.Succs) == 0 {
			return false
		}
		for _, succ := range block.Succs {
			if !seen[succ] {
				seen[succ] = true
				next = append(next, succ)
			}
		}
	}
	return matched
}

// A private done channel and a WaitGroup both rely on the worker registering
// its completion defer first, so it runs after all other deferred work.
func joinedClosure(start *ssa.Go) bool {
	worker, done := completionDefer(start)
	if done == nil {
		return false
	}
	if groupMethod(&done.Call) == "Done" {
		free, ok := borrowedReceiver(&done.Call).(*ssa.FreeVar)
		if !ok || len(*free.Referrers()) != 1 {
			return false
		}
		fn := start.Call.StaticCallee()
		return waitsForGroup(start, worker.Bindings[slices.Index(fn.FreeVars, free)], worker)
	}
	cell := completionChannel(start, worker, done)
	return cell != nil && waitsOnAllReturns(start, cell, func(ins ssa.Instruction) bool {
		receive, ok := ins.(*ssa.UnOp)
		return ok && receive.Op == token.ARROW && matches(receive.X, cell)
	})
}

func completionDefer(start *ssa.Go) (*ssa.MakeClosure, *ssa.Defer) {
	worker, ok := start.Call.Value.(*ssa.MakeClosure)
	fn := start.Call.StaticCallee()
	if !ok || fn == nil || len(fn.Blocks) == 0 || len(*worker.Referrers()) != 1 {
		return nil, nil
	}
	for _, ins := range fn.Blocks[0].Instrs {
		if d, ok := ins.(*ssa.Defer); ok {
			return worker, d
		}
	}
	return nil, nil
}

func completionChannel(start *ssa.Go, worker *ssa.MakeClosure, done *ssa.Defer) *ssa.Alloc {
	if done == nil {
		return nil
	}
	closeFn, ok := done.Call.Value.(*ssa.Builtin)
	if !ok || closeFn.Name() != "close" || launchRepeats(start) {
		return nil
	}
	load, ok := done.Call.Args[0].(*ssa.UnOp)
	if !ok || load.Op != token.MUL || len(*load.Referrers()) != 1 {
		return nil
	}
	free, ok := load.X.(*ssa.FreeVar)
	if !ok || len(*free.Referrers()) != 1 {
		return nil
	}
	cell, ok := worker.Bindings[slices.Index(free.Parent().FreeVars, free)].(*ssa.Alloc)
	if ok && privateCompletion(cell, worker) {
		return cell
	}
	return nil
}

func launchRepeats(start ssa.Instruction) bool {
	return beforeInstruction(start, func(ins ssa.Instruction) bool { return ins == start })
}

// beforeInstruction follows predecessor edges, including back edges: seeing
// the launch itself means several workers might reuse one completion signal.
func beforeInstruction(start ssa.Instruction, visit func(ssa.Instruction) bool) bool {
	block := start.Block()
	if slices.ContainsFunc(block.Instrs[:slices.Index(block.Instrs, start)], visit) {
		return true
	}
	pending := slices.Clone(block.Preds)
	seen := map[*ssa.BasicBlock]bool{}
	for len(pending) > 0 {
		b := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		if !seen[b] {
			seen[b] = true
			if slices.ContainsFunc(b.Instrs, visit) {
				return true
			}
			pending = append(pending, b.Preds...)
		}
	}
	return false
}

func privateCompletion(cell *ssa.Alloc, worker *ssa.MakeClosure) bool {
	writes := 0
	for _, use := range *cell.Referrers() {
		switch x := use.(type) {
		case *ssa.Store:
			ch, ok := x.Val.(*ssa.MakeChan)
			if !ok || x.Addr != cell || len(*ch.Referrers()) != 1 {
				return false
			}
			writes++
		case *ssa.MakeClosure:
			if x != worker {
				return false
			}
		case *ssa.UnOp:
			if x.Op != token.MUL {
				return false
			}
			for _, use := range *x.Referrers() {
				switch u := use.(type) {
				case *ssa.UnOp:
					if u.Op != token.ARROW {
						return false
					}
				case *ssa.Select:
					for _, arm := range u.States {
						if arm.Chan == x && arm.Dir != types.RecvOnly || arm.Send == x {
							return false
						}
					}
				case *ssa.ChangeType:
					ch, ok := u.Type().Underlying().(*types.Chan)
					if !ok || ch.Dir() != types.RecvOnly {
						return false
					}
				default:
					return false
				}
			}
		default:
			return false
		}
	}
	return writes == 1
}

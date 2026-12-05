package requestlife

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// waitsForGroup recognizes the structured WaitGroup.Go/Wait idiom. Waiting
// on another group, or returning along a branch that bypasses Wait, does not
// bound the task's lifetime.
func waitsForGroup(start *ssa.Call) bool {
	group := borrowedReceiver(&start.Call)
	return waitsOnAllReturns(start, func(ins ssa.Instruction) bool {
		call, ok := ins.(*ssa.Call)
		if !ok {
			return false
		}
		pkg, recv, method := ownershipMethod(&call.Call)
		return pkg == "sync" && recv == "WaitGroup" && method == "Wait" && borrowedReceiver(&call.Call) == group
	})
}

func waitsOnAllReturns(start ssa.Instruction, match func(ssa.Instruction) bool) bool {
	proven := map[*ssa.BasicBlock]bool{}
	active := map[*ssa.BasicBlock]bool{}
	var waits func(*ssa.BasicBlock, int) bool
	waits = func(b *ssa.BasicBlock, offset int) bool {
		if offset == 0 && proven[b] {
			return true
		}
		if active[b] {
			return false
		}
		active[b] = true
		defer delete(active, b)
		if slices.ContainsFunc(b.Instrs[offset:], match) {
			if offset == 0 {
				proven[b] = true
			}
			return true
		}
		for _, next := range b.Succs {
			if !waits(next, 0) {
				return false
			}
		}
		ok := len(b.Succs) > 0
		if offset == 0 {
			proven[b] = ok
		}
		return ok
	}
	block := start.Block()
	return waits(block, slices.Index(block.Instrs, start)+1)
}

// joinedClosure proves the private done-channel idiom. The callback defers
// close before other defers, and the caller receives on every return path.
// Neither side can hand the channel to another sender.
func joinedClosure(start *ssa.Go) bool {
	cell := completionCell(start)
	return cell != nil && waitsOnAllReturns(start, func(ins ssa.Instruction) bool {
		receive, ok := ins.(*ssa.UnOp)
		return ok && receive.Op == token.ARROW && matches(receive.X, cell)
	})
}

func completionCell(start *ssa.Go) *ssa.Alloc {
	worker, ok := start.Call.Value.(*ssa.MakeClosure)
	fn := start.Call.StaticCallee()
	if !ok || fn == nil || len(fn.Blocks) == 0 || len(*worker.Referrers()) != 1 || beforeInstruction(start, func(ins ssa.Instruction) bool { return ins == start }) {
		return nil
	}
	for _, ins := range fn.Blocks[0].Instrs {
		d, ok := ins.(*ssa.Defer)
		if !ok {
			continue
		}
		closeFn, ok := d.Call.Value.(*ssa.Builtin)
		if !ok || closeFn.Name() != "close" {
			return nil
		}
		load, ok := d.Call.Args[0].(*ssa.UnOp)
		if !ok || load.Op != token.MUL || len(*load.Referrers()) != 1 {
			return nil
		}
		free, ok := load.X.(*ssa.FreeVar)
		if !ok || len(*free.Referrers()) != 1 {
			return nil
		}
		cell, ok := worker.Bindings[slices.Index(fn.FreeVars, free)].(*ssa.Alloc)
		if ok && privateCompletion(cell, worker) {
			return cell
		}
		return nil
	}
	return nil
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

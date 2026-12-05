package requestlife

import (
	"go/token"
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
	closure, ok := start.Call.Value.(*ssa.MakeClosure)
	if !ok {
		return false
	}
	fn := start.Call.StaticCallee()
	if fn == nil || len(fn.Blocks) == 0 {
		return false
	}
	for _, ins := range fn.Blocks[0].Instrs {
		d, ok := ins.(*ssa.Defer)
		if !ok {
			continue
		}
		b, ok := d.Call.Value.(*ssa.Builtin)
		if !ok || b.Name() != "close" {
			return false
		}
		closed, ok := d.Call.Args[0].(*ssa.UnOp)
		if !ok || closed.Op != token.MUL {
			return false
		}
		free, ok := closed.X.(*ssa.FreeVar)
		if !ok || len(*free.Referrers()) != 1 || len(*closed.Referrers()) != 1 {
			return false
		}
		n := slices.Index(fn.FreeVars, free)
		if n < 0 {
			return false
		}
		cell, ok := closure.Bindings[n].(*ssa.Alloc)
		if !ok || !privateChannel(cell, closure) {
			return false
		}
		return waitsOnAllReturns(start, func(ins ssa.Instruction) bool {
			receive, ok := ins.(*ssa.UnOp)
			if !ok || receive.Op != token.ARROW {
				return false
			}
			load, ok := receive.X.(*ssa.UnOp)
			return ok && load.Op == token.MUL && load.X == cell
		})
	}
	return false
}

func privateChannel(cell *ssa.Alloc, closure *ssa.MakeClosure) bool {
	initialized := false
	for _, ref := range *cell.Referrers() {
		switch x := ref.(type) {
		case *ssa.Store:
			ch, ok := x.Val.(*ssa.MakeChan)
			if !ok || x.Addr != cell || initialized || len(*ch.Referrers()) != 1 {
				return false
			}
			initialized = true
		case *ssa.UnOp:
			for _, use := range *x.Referrers() {
				recv, ok := use.(*ssa.UnOp)
				if !ok || recv.Op != token.ARROW {
					return false
				}
			}
		case *ssa.MakeClosure:
			if x != closure {
				return false
			}
		default:
			return false
		}
	}
	return initialized
}

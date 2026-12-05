package requestlife

import (
	"go/constant"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

const routeMethod = "Route"

// handlerConfigs records local registrations. A true value means every
// observed registration uses an app whose Immutable setting is provably false.
// An unknown router still establishes the handler lifetime for pooled handles.
func handlerConfigs(funcs []*ssa.Function) map[*ssa.Function]bool {
	type registration struct {
		handler *ssa.Function
		router  ssa.Value
	}
	var registrations []registration
	routeInputs := make(map[*ssa.Parameter][]ssa.Value)
	for _, fn := range funcs {
		for _, block := range fn.Blocks {
			for _, inst := range block.Instrs {
				call, ok := inst.(ssa.CallInstruction)
				if !ok {
					continue
				}
				common := call.Common()
				method := routerMethod(common)
				if method == "" {
					continue
				}
				router := borrowedReceiver(common)
				for _, arg := range common.Args {
					for _, callback := range registrationFunctions(arg) {
						if len(callback.Params) == 0 {
							continue
						}
						param := callback.Params[0]
						switch {
						case method == routeMethod:
							if exclusivelyRouteCallback(arg) {
								routeInputs[param] = append(routeInputs[param], router)
							}
						case fiberContext(param.Type()):
							registrations = append(registrations, registration{callback, router})
						}
					}
				}
			}
		}
	}
	handlers := make(map[*ssa.Function]bool)
	for _, r := range registrations {
		mutable, seen := handlers[r.handler]
		if !seen || mutable {
			handlers[r.handler] = knownMutableRouter(r.router, routeInputs, make(map[ssa.Value]bool))
		}
	}
	return handlers
}

// Only inherit policy through a Route callback if all uses of that function
// value install it as a route builder. An independently called named builder
// can receive routers from other apps.
func exclusivelyRouteCallback(v ssa.Value) bool {
	refs := v.Referrers()
	if refs == nil {
		return false
	}
	for _, use := range *refs {
		if _, ok := use.(*ssa.DebugRef); ok {
			continue
		}
		call, ok := use.(ssa.CallInstruction)
		if !ok || routerMethod(call.Common()) != routeMethod {
			return false
		}
	}
	return true
}

func routerMethod(common *ssa.CallCommon) string {
	pkg, recv, method := ownershipMethod(common)
	if pkg != ownershipFiber {
		return ""
	}
	switch recv {
	case fiberAppType, "Router", "Group", "Register", "Registering", "domainRouter", "domainRegistering":
		switch method {
		case "Get", "Head", "Post", "Put", "Delete", "Connect", "Options", "Trace", "Patch", queryMethod,
			"Add", allMethod, "Use", "Group", "Domain", routeMethod, "RouteChain", "Name":
			return method
		}
	}
	return ""
}

// registrationFunctions unwraps callback values in a registration expression,
// including the fresh array SSA constructs for a variadic middleware list.
func registrationFunctions(v ssa.Value) []*ssa.Function {
	switch v := v.(type) {
	case *ssa.Function:
		return []*ssa.Function{v}
	case *ssa.MakeClosure:
		if fn, ok := v.Fn.(*ssa.Function); ok {
			return []*ssa.Function{fn}
		}
	case *ssa.MakeInterface:
		return registrationFunctions(v.X)
	case *ssa.ChangeType:
		return registrationFunctions(v.X)
	case *ssa.Slice:
		if stores, ok := literalElements(v); ok {
			var funcs []*ssa.Function
			for _, store := range stores {
				switch store.Val.(type) {
				case *ssa.MakeInterface, *ssa.MakeClosure, *ssa.Function:
					funcs = append(funcs, registrationFunctions(store.Val)...)
				}
			}
			return funcs
		}
	}
	return nil
}

// literalElements accepts a newly assembled slice that goes directly into a
// single call. Refuse shared storage, reslicing and addresses passed elsewhere.
func literalElements(slice *ssa.Slice) ([]*ssa.Store, bool) {
	array, ok := slice.X.(*ssa.Alloc)
	if !ok || slice.Low != nil || slice.High != nil || slice.Max != nil {
		return nil, false
	}
	var calls int
	for _, ref := range *slice.Referrers() {
		switch ref.(type) {
		case ssa.CallInstruction:
			calls++
		case *ssa.DebugRef:
		default:
			return nil, false
		}
	}
	if calls != 1 {
		return nil, false
	}
	var stores []*ssa.Store
	for _, ref := range *array.Referrers() {
		if ref == slice {
			continue
		}
		switch addr := ref.(type) {
		case *ssa.IndexAddr:
			for _, use := range *addr.Referrers() {
				store, ok := use.(*ssa.Store)
				if !ok || store.Addr != addr || store.Block() != slice.Block() {
					return nil, false
				}
				stores = append(stores, store)
			}
		case *ssa.DebugRef:
		default:
			return nil, false
		}
	}
	return stores, true
}

func knownMutableRouter(v ssa.Value, inputs map[*ssa.Parameter][]ssa.Value, visiting map[ssa.Value]bool) bool {
	if visiting[v] {
		return false
	}
	visiting[v] = true
	defer delete(visiting, v)
	var alternatives []ssa.Value
	switch v := v.(type) {
	case *ssa.Call:
		pkg, recv, method := ownershipMethod(&v.Call)
		if pkg == ownershipFiber && recv == "" && method == "New" {
			return newMutableApp(v.Call.Args[0])
		}
		if routerMethod(&v.Call) != "" {
			return knownMutableRouter(borrowedReceiver(&v.Call), inputs, visiting)
		}
	case *ssa.Phi:
		alternatives = v.Edges
	case *ssa.Parameter:
		alternatives = inputs[v]
	case *ssa.MakeInterface:
		return knownMutableRouter(v.X, inputs, visiting)
	case *ssa.ChangeInterface:
		return knownMutableRouter(v.X, inputs, visiting)
	}
	for _, input := range alternatives {
		if !knownMutableRouter(input, inputs, visiting) {
			return false
		}
	}
	return len(alternatives) > 0
}

func newMutableApp(configs ssa.Value) bool {
	if nilSlice, ok := configs.(*ssa.Const); ok && nilSlice.IsNil() {
		return true // fiber.New()
	}
	slice, ok := configs.(*ssa.Slice)
	if !ok {
		return false
	}
	stores, ok := literalElements(slice)
	if !ok {
		return false
	}
	for _, store := range stores {
		addr, ok := store.Addr.(*ssa.IndexAddr)
		if !ok {
			return false
		}
		index, ok := addr.Index.(*ssa.Const)
		if !ok {
			return false
		}
		if constant.Sign(index.Value) == 0 && !mutableConfig(store.Val) {
			return false // New uses only the first supplied config.
		}
	}
	return true
}

// A zero-initialized local Config can have other options set independently.
// Any whole-struct assignment or escape of the Immutable field makes its
// value unknown. Considering every write also handles conditional updates.
func mutableConfig(config ssa.Value) bool {
	if zero, ok := config.(*ssa.Const); ok {
		return zero.Value == nil
	}
	load, ok := config.(*ssa.UnOp)
	if !ok || load.Op != token.MUL {
		return false
	}
	local, ok := load.X.(*ssa.Alloc)
	if !ok {
		return false
	}
	fields, ok := config.Type().Underlying().(*types.Struct)
	if !ok {
		return false
	}
	for _, ref := range *local.Referrers() {
		switch ref := ref.(type) {
		case *ssa.FieldAddr:
			if fields.Field(ref.Field).Name() != "Immutable" {
				continue
			}
			for _, use := range *ref.Referrers() {
				store, ok := use.(*ssa.Store)
				if !ok || store.Addr != ref {
					return false
				}
				val, ok := store.Val.(*ssa.Const)
				if !ok || val.Value == nil || constant.BoolVal(val.Value) {
					return false
				}
			}
		case *ssa.UnOp:
			if ref.Op != token.MUL {
				return false
			}
		case *ssa.DebugRef:
		default:
			return false
		}
	}
	return true
}

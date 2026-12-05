// Package requestlife checks for Fiber request data retained beyond a handler.
package requestlife

import (
	"errors"
	"go/build"
	"go/types"
	"maps"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"
)

// Analyzer reports request-backed values published to longer-lived storage or work.
var Analyzer = &analysis.Analyzer{
	Name:      "requestlife",
	Doc:       "report Fiber request data retained beyond the lifetime of the handler",
	Requires:  []*analysis.Analyzer{buildssa.Analyzer},
	FactTypes: []analysis.Fact{new(flowFact)},
	Run:       run,
}

var errMissingSSA = errors.New("requestlife requires the buildssa result")

func run(pass *analysis.Pass) (any, error) { return nil, checkPackage(pass) }

func checkPackage(pass *analysis.Pass) error {
	// Standard-library functions used as copy or scheduling primitives have
	// explicit semantics in the interpreter. Other stdlib calls are opaque.
	if len(pass.Files) == 0 || strings.HasPrefix(pass.Fset.PositionFor(pass.Files[0].Pos(), false).Filename,
		filepath.Join(build.Default.GOROOT, "src")+string(filepath.Separator)) {
		return nil
	}
	ir, ok := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
	if !ok {
		return errMissingSSA
	}
	// Only the application and dependencies using Fiber can introduce these
	// sources. Application helpers may be pure Go and still retain a formal.
	framework := pass.Pkg.Path() == ownershipFiber
	importsFiber := slices.ContainsFunc(pass.Pkg.Imports(), func(p *types.Package) bool {
		return p.Path() == ownershipFiber
	})
	m := pass.Module
	workspace := m == nil || m.Main || m.Version == "" || m.Replace != nil && m.Replace.Version == ""
	if !workspace && !framework && !importsFiber {
		return nil
	}
	handlers := handlerConfigs(ir.SrcFuncs)
	// A registered method value has a synthetic wrapper that binds its
	// receiver. SrcFuncs only includes the method declaration.
	roots := slices.Collect(maps.Keys(handlers))
	for _, fn := range ir.SrcFuncs {
		// Fiber's API is modeled directly at call sites. An application's
		// exported functions need facts even when no local handler calls them.
		obj := fn.Object()
		if (!framework && obj != nil && obj.Exported()) ||
			slices.ContainsFunc(fn.Params, func(p *ssa.Parameter) bool { return fiberContext(p.Type()) }) {
			roots = append(roots, fn)
		}
	}
	summaries := solve(pass, ir, roots)
	findings := make(map[sink]origins)
	for fn, s := range summaries {
		if obj, ok := fn.Object().(*types.Func); ok && !framework && fn.Pkg == ir.Pkg && obj.Exported() && obj.Pkg() == pass.Pkg {
			if fact := s.fact(); len(fact.Flows) != 0 {
				pass.ExportObjectFact(obj, fact)
			}
		}
		for dest, os := range s.sinks {
			if dest.target != 0 {
				continue
			}
			for o := range os {
				if o.param >= 0 || o.conditional && !handlers[fn] {
					continue
				}
				if findings[dest] == nil {
					findings[dest] = make(origins)
				}
				findings[dest][o] = struct{}{}
			}
		}
	}
	reportFindings(pass, findings)
	return nil
}

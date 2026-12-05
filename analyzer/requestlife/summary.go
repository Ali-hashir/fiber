package requestlife

import (
	"cmp"
	"errors"
	"go/ast"
	"go/build"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"path/filepath"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ast/astutil"
	"golang.org/x/tools/go/ssa"
)

// A formal origin uses SSA parameter order (receiver first), followed by
// closure free variables in binding order. A concrete origin has param -1.
type origin struct {
	label       string
	selector    string
	resultPath  string
	guard       boolGuard
	pos         token.Pos
	param       int
	conditional bool
}

type origins map[origin]struct{}

// A byte per boolean formal keeps guards comparable and serializable. Zero
// means unconstrained. A short-circuit branch may constrain several formals.
type boolGuard string

func (g boolGuard) with(index int, b byte) (boolGuard, bool) {
	if index < len(g) && g[index] != 0 {
		return g, g[index] == b
	}
	updated := make([]byte, max(len(g), index+1))
	copy(updated, g)
	updated[index] = b
	return boolGuard(updated), true
}

func addGuarded(dst, src origins, guard boolGuard) {
	if guard == "" {
		maps.Copy(dst, src)
		return
	}
	for o := range src {
		compatible := true
		for i := range len(guard) {
			if guard[i] != 0 {
				o.guard, compatible = o.guard.with(i, guard[i])
				if !compatible {
					break
				}
			}
		}
		if compatible {
			dst[o] = struct{}{}
		}
	}
}

// truthByte uses the first letter of Go's boolean literals. Zero is reserved
// for unknown values in both guards and literal lookups.
func truthByte(b bool) byte { return strconv.FormatBool(b)[0] }

func boolLiteral(v ssa.Value) byte {
	c, ok := v.(*ssa.Const)
	if !ok || c.Value == nil || c.Value.Kind() != constant.Bool {
		return 0
	}
	return truthByte(constant.BoolVal(c.Value))
}

// boolTerm normalizes !x, x == false, and their equivalents to a truth
// requirement on x. SSA commonly leaves these in the branch condition.
func boolTerm(v ssa.Value, truth bool) (ssa.Value, bool) {
	switch term := v.(type) {
	case *ssa.UnOp:
		if term.Op == token.NOT {
			return boolTerm(term.X, !truth)
		}
	case *ssa.BinOp:
		if term.Op == token.EQL || term.Op == token.NEQ {
			other, literal := term.X, boolLiteral(term.Y)
			if literal == 0 {
				other, literal = term.Y, boolLiteral(term.X)
			}
			if literal != 0 {
				if term.Op == token.NEQ {
					truth = !truth
				}
				if literal == 'f' {
					truth = !truth
				}
				return boolTerm(other, truth)
			}
		}
	}
	return v, truth
}

func formalGuard(fn *ssa.Function, conditions map[ssa.Value]bool) boolGuard {
	var result boolGuard
	for value, truth := range conditions {
		if p, ok := value.(*ssa.Parameter); ok {
			if i := slices.Index(fn.Params, p); i >= 0 {
				result, _ = result.with(i, truthByte(truth)) // each formal occurs once in conditions
			}
		}
	}
	return result
}

// At a call, evaluate the callee's conditions using this caller's literals
// and branch facts. Conditions on forwarded parameters remain in the caller's
// summary, including when the helper was imported from another package.
func (a *analysisState) callGuard(g boolGuard, actuals []ssa.Value) (boolGuard, bool) {
	var caller boolGuard
	required := make(map[ssa.Value]bool)
	for i := range min(len(g), len(actuals)) {
		if g[i] == 0 {
			continue
		}
		arg, want := boolTerm(actuals[i], g[i] == 't')
		if prior, ok := required[arg]; ok && prior != want {
			return "", false
		}
		required[arg] = want
		known := boolLiteral(arg)
		if prior, ok := a.conditions[arg]; ok {
			known = truthByte(prior)
		}
		if known != 0 {
			if known != truthByte(want) {
				return "", false
			}
		} else if p, ok := arg.(*ssa.Parameter); ok {
			if j := slices.Index(a.fn.Params, p); j >= 0 {
				var compatible bool
				if caller, compatible = caller.with(j, truthByte(want)); !compatible {
					return "", false
				}
			}
		}
	}
	return caller, true
}

type sink struct {
	message string
	pos     token.Pos
	target  int // zero for known external storage, otherwise 1 + its formal index
}

type summary struct {
	sinks   map[sink]origins
	results []origins
}

// A fact contains only package-independent information. The importing call
// site supplies a position for a source or sink that lives in another file set.
type flowFact struct {
	Flows []factFlow
}

type factFlow struct {
	Sink        string
	Label       string
	Selector    string
	ResultPath  string
	Guard       boolGuard
	Result      int // -1 for a sink
	Target      int
	Param       int
	Conditional bool
}

func (*flowFact) AFact()         {}
func (*flowFact) String() string { return "request lifetime flows" }

func (s summary) fact() *flowFact {
	unique := make(map[factFlow]struct{})
	add := func(result int, dest sink, os origins) {
		for o := range os {
			unique[factFlow{
				Sink: dest.message, Label: o.label, Guard: o.guard, Result: result, Target: dest.target,
				Param: o.param, Selector: o.selector, ResultPath: o.resultPath, Conditional: o.conditional,
			}] = struct{}{}
		}
	}
	for i, os := range s.results {
		add(i, sink{}, os)
	}
	for dest, os := range s.sinks {
		add(-1, dest, os)
	}
	flows := slices.Collect(maps.Keys(unique))
	slices.SortFunc(flows, func(a, b factFlow) int {
		// Keep the fact encoding reproducible across analyzer processes.
		return cmp.Or(cmp.Compare(a.Result, b.Result), strings.Compare(a.Sink, b.Sink),
			cmp.Compare(a.Target, b.Target), cmp.Compare(a.Param, b.Param), strings.Compare(a.Label, b.Label),
			strings.Compare(a.Selector, b.Selector), strings.Compare(a.ResultPath, b.ResultPath),
			cmp.Compare(a.Guard, b.Guard), cmp.Compare(truthByte(a.Conditional), truthByte(b.Conditional)))
	})
	return &flowFact{Flows: flows}
}

func (f *flowFact) summary(results int) summary {
	s := summary{results: make([]origins, results), sinks: make(map[sink]origins)}
	for _, flow := range f.Flows {
		o := origin{param: flow.Param, label: flow.Label, guard: flow.Guard, selector: flow.Selector, resultPath: flow.ResultPath, conditional: flow.Conditional}
		switch {
		case flow.Result < 0:
			dest := sink{message: flow.Sink, target: flow.Target}
			if s.sinks[dest] == nil {
				s.sinks[dest] = make(origins)
			}
			s.sinks[dest][o] = struct{}{}
		case flow.Result < len(s.results):
			if s.results[flow.Result] == nil {
				s.results[flow.Result] = make(origins)
			}
			s.results[flow.Result][o] = struct{}{}
		}
	}
	return s
}

// joinSummary adds newly established paths. A recursive call can introduce
// only origins and sink positions already present somewhere in the program.
func joinSummary(dst *summary, src summary) bool {
	changed := false
	merge := func(old, additions origins) origins {
		if len(additions) == 0 {
			return old
		}
		if old == nil {
			old = make(origins)
		}
		n := len(old)
		maps.Copy(old, additions)
		changed = changed || len(old) != n
		return old
	}
	for len(dst.results) < len(src.results) {
		dst.results = append(dst.results, nil)
	}
	for i, os := range src.results {
		dst.results[i] = merge(dst.results[i], os)
	}
	if len(src.sinks) > 0 && dst.sinks == nil {
		dst.sinks = make(map[sink]origins)
	}
	for key, os := range src.sinks {
		dst.sinks[key] = merge(dst.sinks[key], os)
	}
	return changed
}

// solve discovers local callees when the interpreter requests their summaries.
// A changed summary invalidates just its callers, including recursive edges.
func solve(pass *analysis.Pass, ir *buildssa.SSA, roots []*ssa.Function) map[*ssa.Function]*summary {
	local := make(map[*ssa.Function]*summary)
	imported := make(map[*ssa.Function]summary)
	callers := make(map[*ssa.Function]map[*ssa.Function]bool)
	pending := make(map[*ssa.Function]bool)
	var queue []*ssa.Function
	enqueue := func(fn *ssa.Function) {
		if !pending[fn] {
			queue = append(queue, fn)
			pending[fn] = true
		}
		if local[fn] == nil {
			local[fn] = new(summary)
		}
	}
	for _, fn := range roots {
		enqueue(fn)
	}
	for len(queue) != 0 {
		fn := queue[0]
		queue = queue[1:]
		delete(pending, fn)
		lookup := func(callee *ssa.Function) summary {
			if callee == nil {
				return summary{}
			}
			if generic := callee.Origin(); generic != nil {
				callee = generic
			}
			// Synthetic wrappers for method values and promoted methods have
			// no owning package. Their bodies adapt parameters and captures.
			if (callee.Pkg == ir.Pkg || callee.Pkg == nil) && len(callee.Blocks) > 0 {
				if callers[callee] == nil {
					callers[callee] = make(map[*ssa.Function]bool)
				}
				callers[callee][fn] = true
				if local[callee] == nil {
					enqueue(callee)
				}
				return *local[callee]
			}
			if cached, ok := imported[callee]; ok {
				return cached
			}
			var fact flowFact
			var result summary
			if obj, ok := callee.Object().(*types.Func); ok && obj.Pkg() != pass.Pkg && pass.ImportObjectFact(obj.Origin(), &fact) {
				result = fact.summary(callee.Signature.Results().Len())
			}
			imported[callee] = result
			return result
		}
		out := analyze(fn, lookup)
		if joinSummary(local[fn], out) {
			for caller := range callers[fn] {
				enqueue(caller)
			}
		}
	}
	return local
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
	var roots []*ssa.Function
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

type rangeKind uint8

type span struct{ start, end token.Pos }

const (
	sourceRange rangeKind = iota
	sinkRange
)

// rangeAt converts an SSA position (often punctuation) into the actual
// syntactic operation. It accepts only files owned by this analysis pass.
func rangeAt(files []*ast.File, pos token.Pos, kind rangeKind) span {
	for _, file := range files {
		if pos < file.Pos() || pos >= file.End() {
			continue
		}
		path, _ := astutil.PathEnclosingInterval(file, pos, pos)
		for _, node := range path {
			switch node.(type) {
			case *ast.CallExpr:
				return span{node.Pos(), node.End()}
			case *ast.Ident:
				if kind == sourceRange {
					return span{node.Pos(), node.End()}
				}
			case *ast.AssignStmt, *ast.SendStmt, *ast.GoStmt, *ast.DeferStmt:
				if kind == sinkRange {
					return span{node.Pos(), node.End()}
				}
			}
		}
		return span{pos, pos + 1}
	}
	return span{}
}

func reportFindings(pass *analysis.Pass, findings map[sink]origins) {
	comparePos := func(a, b token.Pos) int {
		left := pass.Fset.PositionFor(a, false)
		right := pass.Fset.PositionFor(b, false)
		return cmp.Or(strings.Compare(left.Filename, right.Filename), cmp.Compare(left.Offset, right.Offset))
	}
	keys := slices.Collect(maps.Keys(findings))
	slices.SortFunc(keys, func(a, b sink) int {
		return cmp.Or(comparePos(a.pos, b.pos), strings.Compare(a.message, b.message))
	})
	for _, key := range keys {
		primary := rangeAt(pass.Files, key.pos, sinkRange)
		if !primary.start.IsValid() {
			continue
		}
		d := analysis.Diagnostic{Pos: primary.start, End: primary.end, Message: "request-backed value " + key.message}
		related := make(map[analysis.RelatedInformation]struct{})
		for o := range findings[key] {
			source := rangeAt(pass.Files, o.pos, sourceRange)
			if source.start.IsValid() {
				info := analysis.RelatedInformation{Pos: source.start, End: source.end, Message: "request-backed value obtained from " + o.label}
				related[info] = struct{}{}
			}
		}
		d.Related = slices.Collect(maps.Keys(related))
		slices.SortFunc(d.Related, func(a, b analysis.RelatedInformation) int {
			return cmp.Or(comparePos(a.Pos, b.Pos), comparePos(a.End, b.End), strings.Compare(a.Message, b.Message))
		})
		pass.Report(d)
	}
}

package requestlife

import (
	"cmp"
	"go/ast"
	"go/token"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/ast/astutil"
)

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

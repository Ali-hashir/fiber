package requestlife_test

import (
	"bytes"
	"go/token"
	"os"
	"path/filepath"
	"testing"

	"github.com/gofiber/fiber/v3/analyzer/requestlife"
	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"
)

func Test_RequestLifetime(t *testing.T) {
	t.Parallel()
	// Module mode loads the actual Fiber API alongside the cross-package fixtures.
	testdata := analysistest.TestData()
	root := filepath.Join(testdata, "..", "..", "..")
	results := analysistest.Run(t, root, requestlife.Analyzer, "./analyzer/requestlife/testdata/cases")
	if len(results) != 1 || results[0].Action == nil {
		t.Fatalf("expected one result for the consumer package, got %d", len(results))
	}
	act := results[0].Action
	t.Run("timeout middleware", func(t *testing.T) {
		t.Parallel()
		for _, dep := range act.Deps {
			if dep.Analyzer != requestlife.Analyzer || dep.Package.PkgPath != "github.com/gofiber/fiber/v3/middleware/timeout" {
				continue
			}
			for _, diagnostic := range dep.Diagnostics {
				t.Errorf("%s: %s", dep.Package.Fset.Position(diagnostic.Pos), diagnostic.Message)
			}
			return
		}
		t.Fatal("consumer fixture did not exercise the timeout middleware")
	})
	dir := filepath.Join(testdata, "cases")
	var previous token.Position
	for _, diagnostic := range act.Diagnostics {
		pos := act.Package.Fset.Position(diagnostic.Pos)
		if pos.Filename < previous.Filename || (pos.Filename == previous.Filename && pos.Offset < previous.Offset) {
			t.Errorf("diagnostics out of source order: %v before %v", previous, pos)
		}
		previous = pos
		if len(diagnostic.Related) == 0 {
			t.Errorf("missing request source for %v", pos)
		}
		for _, related := range diagnostic.Related {
			start, end := act.Package.Fset.Position(related.Pos), act.Package.Fset.Position(related.End)
			if filepath.Dir(start.Filename) != dir || start.Filename != end.Filename || start.Offset >= end.Offset {
				t.Errorf("expected an origin range in the reporting package for %v, got %v to %v", pos, start, end)
			}
		}
	}
	for _, tc := range []struct {
		name, file, escape, origin string
	}{
		{"assignment", "flows.go", "saved = id", `c.Params("sku")`},
		{"imported accessor", "flows.go", "saved = borrowed", "helpers.Values(c)"},
		{"goroutine", "async.go", "go observe(id)", `c.Params("id")`},
		{"trimmed header", "textviews.go", "saved = strings.TrimSpace(token)", `c.Get("Authorization")`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			checkRanges(t, act.Package.Fset, act.Diagnostics, filepath.Join(dir, tc.file), tc.escape, tc.origin)
		})
	}
}

// checkRanges locates both operations in the fixture so moving code preserves the assertions.
func checkRanges(t *testing.T, fs *token.FileSet, diagnostics []analysis.Diagnostic, file, escape, origin string) {
	t.Helper()
	source, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	escapeOffset, originOffset := bytes.Index(source, []byte(escape)), bytes.Index(source, []byte(origin))
	if escapeOffset < 0 || originOffset < 0 {
		t.Fatalf("missing range fixture for %q or %q in %s", escape, origin, file)
	}
	var found int
	for _, diagnostic := range diagnostics {
		start, end := fs.Position(diagnostic.Pos), fs.Position(diagnostic.End)
		if start.Filename != file || start.Offset != escapeOffset {
			continue
		}
		found++
		if end.Filename != file || end.Offset != escapeOffset+len(escape) {
			t.Errorf("expected the diagnostic to highlight %q, got %v to %v", escape, start, end)
		}
		if len(diagnostic.Related) != 1 {
			t.Errorf("expected one origin for %q, got %d", escape, len(diagnostic.Related))
			continue
		}
		related := diagnostic.Related[0]
		start, end = fs.Position(related.Pos), fs.Position(related.End)
		if start.Filename != file || end.Filename != file || start.Offset != originOffset || end.Offset != originOffset+len(origin) || related.Message == "" {
			t.Errorf("expected a labeled origin at %q, got %v to %v (%q)", origin, start, end, related.Message)
		}
	}
	if found != 1 {
		t.Errorf("expected one diagnostic starting at %q, got %d", escape, found)
	}
}

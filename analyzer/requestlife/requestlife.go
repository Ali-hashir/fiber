// Package requestlife checks for Fiber request data retained beyond a handler.
package requestlife

import (
	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/buildssa"
)

// Analyzer reports request-backed values published to longer-lived storage or work.
var Analyzer = &analysis.Analyzer{
	Name:      "requestlife",
	Doc:       "report Fiber request data retained beyond the lifetime of the handler",
	Requires:  []*analysis.Analyzer{buildssa.Analyzer},
	FactTypes: []analysis.Fact{new(flowFact)},
	Run:       run,
}

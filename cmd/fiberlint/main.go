// Command fiberlint checks Fiber handlers for request lifetime errors.
package main

import (
	"github.com/gofiber/fiber/v3/analyzer/requestlife"
	"golang.org/x/tools/go/analysis/unitchecker"
)

func main() {
	unitchecker.Main(requestlife.Analyzer)
}

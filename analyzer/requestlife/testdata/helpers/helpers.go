// Package helpers exercises analysis facts across a real import boundary.
package helpers

import (
	"strings"

	"github.com/gofiber/fiber/v3"
)

var last string

func Values(c fiber.Ctx) (string, string) {
	value := c.Params("id")
	return strings.Clone(value), value
}

func Retain(value string) { last = value }

func Deliver(ch chan<- string, value string) { ch <- value }

type Record struct{ Name string }

func Store(record *Record, value string) { record.Name = value }

func Identity[T any](value T) T { return value }

func Callback(value string) func() { return func() { println(value) } }

func Walk(value string, depth int) string {
	if depth <= 0 {
		return value
	}
	return walkNext(value, depth-1)
}

func walkNext(value string, depth int) string { return Walk(value, depth) }

type Pair struct {
	First, Second string
}

func First(p Pair) string     { return p.First }
func PairOf(a, b string) Pair { return Pair{a, b} }

func When(enabled bool, v string) {
	if enabled {
		last = v
	}
}

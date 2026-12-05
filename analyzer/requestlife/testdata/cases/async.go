package cases

import (
	"bufio"
	"strings"
	"sync"

	"github.com/gofiber/fiber/v3"
)

var (
	outbox = make(chan string, 8)
	later  func()
)

func observe(value string) { println(value) }

func async(c fiber.Ctx) error {
	id := c.Params("id")
	observe(id)
	defer observe(id)
	func() { observe(id) }()
	local := make(chan string, 1)
	local <- id
	observe(<-local)
	outbox <- id   // want "^request-backed"
	go observe(id) // want "^request-backed"
	go observe(strings.Clone(id))
	go func() { observe(c.Query("key")) }() // want "^request-backed"
	later = func() { observe(id) }          // want "^request-backed"

	done := make(chan struct{})
	go func() {
		defer close(done)
		observe(id)
	}()
	<-done

	var joined sync.WaitGroup
	joined.Go(func() { observe(id) })
	joined.Wait()
	var detached sync.WaitGroup
	detached.Go(func() { observe(id) })                              // want "^request-backed"
	joined.Wait()                                                    // Waiting on the other group leaves detached running.
	return c.SendStreamWriter(func(_ *bufio.Writer) { observe(id) }) // want "^request-backed"
}

func deferred(c fiber.Ctx) error {
	value := c.Get("X-Before")
	defer func() { saved = value }()
	value = strings.Clone(value)

	changed := "owned"
	defer func() { saved = changed }() // want "^request-backed"
	changed = c.Get("X-After")
	return nil
}

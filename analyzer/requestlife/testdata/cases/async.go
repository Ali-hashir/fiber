package cases

import (
	"bufio"
	"runtime"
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

func waitGroupWorkers(c fiber.Ctx) error {
	var joined sync.WaitGroup
	joined.Go(func() {
		stored = c.Request() // want "request-backed value assigned to package variable stored"
	})
	joined.Wait()

	var deferred sync.WaitGroup
	defer deferred.Wait()
	deferred.Go(func() { _ = c.Request() })

	var batch sync.WaitGroup
	for range len(c.Path()) {
		batch.Go(func() { _ = c.Request() })
	}
	batch.Wait()

	var manual sync.WaitGroup
	manual.Add(1)
	go func() {
		defer manual.Done()
		_ = c.Request()
	}()
	manual.Wait()

	var each sync.WaitGroup
	for range len(c.Path()) {
		each.Add(1)
		go func() {
			defer each.Done()
			_ = c.Request()
		}()
	}
	each.Wait()

	var early sync.WaitGroup
	early.Add(1)
	go func() { // want "request-backed value passed to a goroutine"
		early.Done()
		_ = c.Request()
	}()
	early.Wait()
	return nil
}

func singleAddForManyWorkers(c fiber.Ctx) error {
	var group sync.WaitGroup
	group.Add(1)
	for range len(c.Path()) {
		go func() { // want "request-backed value passed to a goroutine"
			defer group.Done()
			_ = c.Request()
		}()
	}
	group.Wait()
	return nil
}

func waitInAnotherIteration(c fiber.Ctx) error {
	for i := range len(c.Path()) {
		var group sync.WaitGroup
		if i > 0 {
			group.Wait()
		}
		group.Go(func() { _ = c.Request() }) // want "request-backed value captured by a goroutine"
	}
	return nil
}

func exitsBeforeJoining(c fiber.Ctx) error {
	var group sync.WaitGroup
	group.Go(func() { _ = c.Request() }) // want "request-backed value captured by a goroutine"
	if c.IsAbandoned() {
		runtime.Goexit()
	}
	group.Wait()
	return nil
}

package cases

import (
	"github.com/gofiber/fiber/v3"
	"github.com/gofiber/fiber/v3/middleware/timeout"
	"github.com/valyala/fasthttp"
)

func timeoutRoutes(app *fiber.App) {
	app.Get("/timeout", timeout.New(func(c fiber.Ctx) error {
		// The timeout's completion signal covers only the handler that returns here.
		go func() { _ = c.Path() }() // want "request-backed value passed to a goroutine"
		return nil
	}))
}

func reclaimOnDeadline(c fiber.Ctx, done <-chan struct{}) {
	c.RequestCtx().TimeoutErrorWithResponse(new(fasthttp.Response))
	c.ScheduleReclaim(done, nil)
}

func managedCompletion(c fiber.Ctx) error {
	deadline := c.Context().Done()
	finished := make(chan struct{})
	go func() {
		defer close(finished)
		stored = c.Request() // want "request-backed value assigned to package variable stored"
	}()
	select {
	case <-finished:
	case <-deadline:
		reclaimOnDeadline(c, finished)
	}
	return nil
}

func wrongCompletion(c fiber.Ctx) error {
	deadline := c.Context().Done()
	finished := make(chan struct{})
	other := make(chan struct{})
	close(other)
	go func() { // want "request-backed value passed to a goroutine"
		defer close(finished)
		_ = c.Path()
	}()
	select {
	case <-finished:
	case <-deadline:
		reclaimOnDeadline(c, other)
	}
	return nil
}

func unprotectedTransport(c fiber.Ctx) error {
	finished := make(chan struct{})
	go func() { // want "request-backed value passed to a goroutine"
		defer close(finished)
		_ = c.RequestCtx().Path()
	}()
	// The Fiber wrapper survives, but fasthttp can still recycle the raw request.
	c.ScheduleReclaim(finished, nil)
	return nil
}

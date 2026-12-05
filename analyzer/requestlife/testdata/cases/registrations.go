package cases

import (
	"net"

	"github.com/gofiber/fiber/v3"
	"github.com/valyala/fasthttp"
)

type controller struct{}

func (*controller) handler(c fiber.Ctx) error {
	saved = c.Query("q") // want "^request-backed"
	stored = c.Request() // want "^request-backed"
	return nil
}

func (controller) immutable(c fiber.Ctx) error {
	saved = c.Query("q")
	stored = c.Request() // want "^request-backed"
	return nil
}

func methodRoutes() {
	h := &controller{}
	fiber.New().Get("/search", h.handler)
	fiber.New(fiber.Config{Immutable: true}).Group("/api").Get("/search", h.immutable)
}

func hijackRegistration(c fiber.Ctx) error {
	handler := func(net.Conn) { println(c.Request()) }
	var temporary fasthttp.RequestCtx
	temporary.HijackSetNoResponse(true)
	temporary.Hijack(handler)
	_ = temporary.Hijacked()
	c.RequestCtx().Hijack(handler) // want "^request-backed"
	var shared fasthttp.RequestCtx
	stored = &shared
	shared.Hijack(handler) // want "^request-backed"
	var publishedLater fasthttp.RequestCtx
	publishedLater.Hijack(handler)
	stored = &publishedLater // want "^request-backed"
	var cleared fasthttp.RequestCtx
	cleared.Hijack(handler)
	cleared.Hijack(nil)
	stored = &cleared
	return nil
}

func retainIterators(c fiber.Ctx) error {
	stored = c.Request().Header.All()         // want "^request-backed"
	stored = c.Response().Header.Cookies()    // want "^request-backed"
	stored = c.RequestCtx().QueryArgs().All() // want "^request-backed"
	var own fasthttp.Request
	stored = own.Header.All()
	return nil
}

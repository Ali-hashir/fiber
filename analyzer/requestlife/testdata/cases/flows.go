package cases

import (
	"bytes"
	"context"
	"strings"

	web "github.com/gofiber/fiber/v3"
	"github.com/gofiber/fiber/v3/analyzer/requestlife/testdata/helpers"
)

var (
	saved           string
	payload         []byte
	stored          any
	number          int
	background      context.Context
	permanentRecord helpers.Record
)

type request = web.Ctx

func routes() {
	app := web.New()
	app.Get("/items/:sku", direct)
	app.Get("/helpers/:id", fromHelpers)
	app.Get("/branches", branches)
	app.Get("/containers", containers)
	app.Get("/copy", copyAndPublish)
	app.Get("/async/:id", async)
	app.Get("/defer", deferred)
	app.Get("/projections", projections)
	app.Get("/bind", bind)
	app.Get("/views", views)
	app.Get("/unknown", lookalikes)
	immutable := web.New(web.Config{Immutable: true})
	immutable.Get("/immutable/:id", func(c web.Ctx) error {
		saved = c.Params("id")
		payload = c.BodyRaw()
		stored = c.Request() // want "^request-backed"
		var query struct{ Name string }
		if err := c.Bind().Query(&query); err != nil {
			return err
		}
		saved = query.Name // want "^request-backed"
		return nil
	})
}

func direct(c request) error {
	id := c.Params("sku")
	saved = id // want "^request-backed"
	saved = strings.Clone(id)
	payload = bytes.Clone(c.BodyRaw())
	payload = append([]byte(nil), c.BodyRaw()...)
	payload = []byte(id)
	saved = string(c.BodyRaw())
	number = len(c.BodyRaw())
	background = c.Context()
	return c.SendString(id)
}

func local(value string) string { return value }

func fromHelpers(c web.Ctx) error {
	owned, borrowed := helpers.Values(c)
	saved = owned
	saved = borrowed                        // want "^request-backed"
	helpers.Retain(local(c.Get("X-Trace"))) // want "^request-backed"
	helpers.Retain(local(strings.Clone(c.Get("X-Trace"))))
	saved = helpers.Identity(c.Query("filter")) // want "^request-backed"
	saved = helpers.Identity("constant")
	saved = helpers.Walk(c.Query("name"), 2)      // want "^request-backed"
	later = helpers.Callback(c.Query("callback")) // want "^request-backed"
	helpers.Callback(c.Query("now"))()
	saved = web.Query[string](c, "lang") // want "^request-backed"
	number = web.Query[int](c, "page")
	id := c.Get("X-Trace")
	localQueue := make(chan string, 1)
	helpers.Deliver(localQueue, id)
	observe(<-localQueue)
	helpers.Deliver(outbox, id) // want "^request-backed"
	var localRecord helpers.Record
	helpers.Store(&localRecord, id)
	observe(localRecord.Name)
	helpers.Store(&permanentRecord, id) // want "^request-backed"
	return nil
}

func branches(c web.Ctx) error {
	publish := c.Query("publish") != ""
	value := "constant"
	if publish {
		value = c.Get("X-Trace")
	}
	saved = value // want "^request-backed"
	if !publish {
		saved = value
	}
	mode := c.Query("mode")
	modeValue := ""
	if mode == "borrow" {
		modeValue = c.Get("X-Mode")
	}
	if mode == "publish" {
		saved = modeValue
	}
	if mode == "borrow" {
		saved = modeValue // want "^request-backed"
	}
	value = "reset"
	saved = value
	return nil
}

type other struct{}

func (other) Params(string) string { return "mine" }
func (other) BodyRaw() []byte      { return []byte("mine") }

func lookalikes(_ web.Ctx) error {
	saved = other{}.Params("id")
	payload = other{}.BodyRaw()
	return nil
}

func configurable(cfg web.Config) {
	app := web.New(cfg)
	app.Get("/configured/:id", func(c web.Ctx) error {
		saved = c.Params("id")
		stored = c.RequestCtx() // want "^request-backed"
		return nil
	})
}

func projections(c web.Ctx) error {
	borrowed := c.Query("merchant")
	p := helpers.PairOf("cash", borrowed)
	saved = p.First
	saved = p.Second // want "^request-backed"
	saved = helpers.First(p)
	saved = helpers.First(helpers.Pair{First: borrowed}) // want "^request-backed"
	helpers.When(false, borrowed)
	helpers.When(true, borrowed) // want "^request-backed"
	values := []string{borrowed, "cash", borrowed}
	tail := values[1:]
	saved = tail[0]
	saved = tail[1] // want "^request-backed"
	tail[1] = "reset"
	saved = values[2]
	for key, value := range map[string]string{borrowed: "cash"} {
		saved = key // want "^request-backed"
		saved = value
	}
	return nil
}

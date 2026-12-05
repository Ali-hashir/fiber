package cases

import (
	"bytes"
	"maps"

	"github.com/gofiber/fiber/v3"
	"github.com/valyala/fasthttp"
)

type record struct {
	data  []byte
	label string
}

type embedded struct{ fiber.Ctx }

var (
	index   = map[string]string{}
	records record
)

func containers(c fiber.Ctx) error {
	raw := c.BodyRaw()
	item := record{data: raw, label: "owned"}
	saved = item.label
	records = item // want "^request-backed"
	copyOfItem := item
	item.data = bytes.Clone(raw)
	records = item
	payload = copyOfItem.data // want "^request-backed"

	lookup := map[string]string{"name": c.Query("name")}
	stored = maps.Clone(lookup)     // want "^request-backed"
	index["label"] = lookup["name"] // want "^request-backed"
	lookup["name"] = "new"
	saved = lookup["name"]
	keys := map[string]bool{c.Query("tag"): true}
	stored = keys                      // want "^request-backed"
	stored = []any{c.Cookies("token")} // want "^request-backed"
	return nil
}

func views(c fiber.Ctx) error {
	stored = c.Req()                        // want "^request-backed"
	stored = c.Response()                   // want "^request-backed"
	payload = c.Request().URI().Path()      // want "^request-backed"
	saved = c.GetReqHeaders()["X-Trace"][0] // want "^request-backed"
	saved = c.Req().Get("X-Trace")          // want "^request-backed"
	wrapper := embedded{Ctx: c}
	saved = wrapper.Query("name") // want "^request-backed"
	var independent fasthttp.Request
	payload = independent.URI().Path()
	return nil
}

func bind(c fiber.Ctx) error {
	var fields struct {
		Name string `query:"name"`
		Age  int    `query:"age"`
	}
	if err := c.Bind().Query(&fields); err != nil {
		return err
	}
	saved = fields.Name // want "^request-backed"
	number = fields.Age
	return nil
}

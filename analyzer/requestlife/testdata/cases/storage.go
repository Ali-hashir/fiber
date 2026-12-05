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

var publishedRecord *record
var fieldsFromQuery struct{ Name string }
var externalStrings = make([]string, 2)
var shared []string

func copyAndPublish(c fiber.Ctx) error {
	raw := c.BodyRaw()
	id := c.Query("id")
	dst := make([]string, 1)
	copy(dst, []string{"owned", id})
	saved = dst[0]
	copy(dst, []string{id})
	saved = dst[0] // want "^request-backed"
	copy(dst, []string{"reset"})
	saved = dst[0]
	items := make([]record, 1)
	copy(items, []record{{data: raw, label: "owned"}})
	saved = items[0].label
	payload = items[0].data // want "^request-backed"

	values := append([]string{"owned"}, id)
	saved = values[0]
	saved = values[1] // want "^request-backed"

	spare := make([]string, 1, 2)
	reused := append(spare, id)
	saved = spare[:2][1] // want "^request-backed"
	reused[1] = "reset"
	saved = spare[:2][1]
	copy(externalStrings, []string{id}) // want "^request-backed"
	copy(externalStrings[:0], []string{id})

	empty := make([]string, 0, 2)
	shared = empty[:1:1]
	_ = append(empty, "owned", id)
	_ = append(empty, id) // want "^request-backed"

	q := make(chan string, 2)
	q <- "owned"
	q <- id
	saved = <-q
	saved = <-q // want "^request-backed"
	q <- "owned"
	saved = <-q

	item := new(record)
	publishedRecord = item
	item.data = raw // want "^request-backed"
	alias := publishedRecord
	publishedRecord = nil
	item.data = raw
	alias.data = raw
	return c.Bind().Query(&fieldsFromQuery) // want "^request-backed"
}

package consumer

import (
	"strings"

	"github.com/gofiber/fiber/v3"
)

var retained, copied string

func routes() {
	fiber.New().Get("/:id", func(c fiber.Ctx) error {
		id := c.Params("id")
		copied = strings.Clone(id)
		retained = id
		return nil
	})
}

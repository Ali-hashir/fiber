package cases

import (
	"bytes"
	"strings"

	"github.com/gofiber/fiber/v3"
)

func registerTextViews() {
	fiber.New().Get("/view", func(c fiber.Ctx) error {
		header := c.Get("Authorization")
		token, found := strings.CutPrefix(header, "Bearer ")
		if found {
			saved = strings.TrimSpace(token) // want "^request-backed"
		}
		body := c.BodyRaw()
		payload = bytes.TrimSuffix(body, []byte("\n")) // want "^request-backed"

		// Only the text being trimmed can supply the returned storage.
		stored = found
		saved = strings.TrimPrefix("owned", header)
		payload = bytes.TrimSuffix([]byte("owned"), body)
		saved = strings.Clone(strings.TrimSpace(header))
		payload = bytes.TrimSpace(bytes.Clone(body))
		return nil
	})
}

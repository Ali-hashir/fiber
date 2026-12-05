package main

import (
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

func Test_FiberlintVettool(t *testing.T) {
	t.Parallel()
	name := "fiberlint"
	if runtime.GOOS == "windows" {
		name += ".exe"
	}
	tool := filepath.Join(t.TempDir(), name)
	output, err := exec.CommandContext(t.Context(), "go", "build", "-o", tool, ".").CombinedOutput()
	require.NoError(t, err, "%s", output)

	output, err = exec.CommandContext(t.Context(), "go", "vet", "-vettool="+tool, "./testdata/consumer").CombinedOutput()
	var exit *exec.ExitError
	require.ErrorAs(t, err, &exit, "%s", output)
	require.Equal(t, 1, exit.ExitCode(), "%s", output)
	report := string(output)
	require.Equal(t, 1, strings.Count(report, ": request-backed value "), "%s", report)
	require.Contains(t, report, "request-backed value assigned to package variable retained")
	require.Contains(t, report, "request-backed value obtained from fiber.Ctx.Params")
}

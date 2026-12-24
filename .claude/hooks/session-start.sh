#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
#
# SessionStart hook: make a Claude-on-web session build-ready. `cargo xtask setup`
# installs the pinned Lean toolchain (scripts/setup_lean.sh); cargo itself installs
# the pinned Rust toolchain on first use. If Lean cannot be installed, `xtask` skips
# the Lean steps and the rest still runs.
set -uo pipefail

# Only provision in the remote (web / CI-agent) environment; a local checkout
# already has whatever the developer installed.
if [ "${CLAUDE_CODE_REMOTE:-}" != "true" ]; then
  exit 0
fi

cd "${CLAUDE_PROJECT_DIR:-.}" || exit 0

if command -v cargo >/dev/null 2>&1; then
  cargo run -q -p xtask -- setup \
    || echo "topomalloc: 'xtask setup' reported issues; continuing (CI re-provisions)."
else
  echo "topomalloc: cargo not found — Rust toolchain unavailable in this session." >&2
fi

echo "topomalloc: session ready — run 'cargo xtask ci' to build, lint, and test."

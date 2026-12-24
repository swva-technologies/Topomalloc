<!-- SPDX-License-Identifier: MIT -->
# `.claude/` — Claude Code on the web configuration

| File | Charter |
|------|---------|
| `hooks/session-start.sh` | SessionStart hook: runs `cargo xtask setup`, which installs the pinned Lean toolchain. Does nothing outside the remote environment (`$CLAUDE_CODE_REMOTE`). |
| `settings.json` | Registers the hook. |

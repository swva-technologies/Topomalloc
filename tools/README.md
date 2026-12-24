<!-- SPDX-License-Identifier: MIT -->
# `tools/` — build-time tools

| Tool | Purpose |
|------|---------|
| `size-class-gen` | Validates the golden `size-classes.json` and emits the Lean table that the proofs in `lean/CadaTable/` are about. `cargo xtask gen --check` fails if the two differ. |

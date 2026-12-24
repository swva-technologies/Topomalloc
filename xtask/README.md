<!-- SPDX-License-Identifier: MIT -->
# `xtask/` — the build and CI driver (D3)

`cargo xtask` is the entry point that developers and CI both use. It drives `cargo`,
`lake`, the size-class generator, the emulated target run, and the format, lint and license-header gates. It
has no dependencies, so it builds before anything else is fetched. Run
`cargo xtask help` for the commands.

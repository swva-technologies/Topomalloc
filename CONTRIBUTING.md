<!-- SPDX-License-Identifier: MIT -->
# Contributing to Cada

The rules are in [`CLAUDE.md`](CLAUDE.md) and
[`docs/CONVENTIONS.md`](docs/CONVENTIONS.md); they bind people and agents alike.
The current work and its order are in
[`planning/ALLOC_CORES.md`](planning/ALLOC_CORES.md).

## Commands

CI and developers run the same commands.

```sh
cargo xtask setup           # install the pinned Lean toolchain
cargo xtask ci              # the exact sequence CI runs
cargo xtask lean            # build the Lean libraries, run `lake exe check` and the audits
cargo xtask gen [--check]   # regenerate or verify the size-class table
cargo xtask test
cargo xtask image           # run the cores on an emulated Cortex-A76 and count instructions
cargo xtask fmt --check
cargo xtask lint
```

`rust-toolchain.toml` and `lean-toolchain` pin exact versions. The crates do
not build without Lean. Without `qemu-system-aarch64` the emulated run is skipped with a
notice; CI always runs it.

## Pull requests

- Develop on a branch and open a pull request against `main`. Fill in the template.
- Bump the version (see `CLAUDE.md`).
- Every CI job must be green.

To report a vulnerability, see [`SECURITY.md`](SECURITY.md).

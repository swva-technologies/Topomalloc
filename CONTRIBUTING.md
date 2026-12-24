<!-- SPDX-License-Identifier: MIT -->
# Contributing to TopoMalloc

The rules are in [`CLAUDE.md`](CLAUDE.md) and
[`docs/CONVENTIONS.md`](docs/CONVENTIONS.md); they bind people and agents alike.
The current work and its order are in
[`planning/ALLOC_CORES.md`](planning/ALLOC_CORES.md).

## Commands

CI and developers run the same commands.

```sh
cargo xtask setup           # install the pinned Lean toolchain
cargo xtask ci              # the exact sequence CI runs
cargo xtask lean            # build the Lean libraries, run `lake exe check` and the AllocCore audit
cargo xtask gen [--check]   # regenerate or verify the size-class table
cargo xtask test
cargo xtask fmt --check
cargo xtask lint
```

`rust-toolchain.toml` and `lean-toolchain` pin exact versions. Without Lean, the Lean
steps are skipped locally with a notice; CI always runs them.

## Pull requests

- Develop on a branch and open a pull request against `main`. Fill in the template.
- Bump the version (see `CLAUDE.md`).
- Every CI job must be green.

To report a vulnerability, see [`SECURITY.md`](SECURITY.md).

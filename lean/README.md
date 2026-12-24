<!-- SPDX-License-Identifier: MIT -->
# `lean/` — specifications and proofs

Two libraries, built with the toolchain in `../lean-toolchain`. Neither imports the
other, and neither contains `sorry`, `axiom` or `native_decide`.

## `Cada` — the proved cores for Odo

The block tree, slot pool and region heap that Odo will link. Read
`CadaAudit/Surface.lean` first; the design is in
[`planning/ALLOC_CORES.md`](../planning/ALLOC_CORES.md).

| Path | Charter |
|------|---------|
| `Cada/Spec/` | executable specifications |
| `Cada/Theorems/` | their proofs |
| `Cada/Core/` | the code that runs, on machine words, with the proofs of its invariants |
| `Cada/Refinement/` | proofs that the running code does what the specification says |
| `CadaAudit/Surface.lean` | every promised statement, checked against its proof |
| `CadaAudit/Examples.lean` | small runs, checked at build time |
| `CadaAudit/Audit.lean` | fails the build on another axiom, another import, or a file nothing imports |
| `CadaAudit/Compiled.lean` | fails the build if a core compiles to anything but word arithmetic, loads and stores |

## `CadaTable` — the size-class table

| Path | Charter |
|------|---------|
| `CadaTable/Generated/SizeClasses.lean` | the generated table: 72 classes up to 32 KiB |
| `CadaTable/SizeClass.lean` | table predicates, and the spacing, layout and coverage lemmas |
| `CadaTable/Theorems/SizeClass.lean` | coverage, minimality and spacing for the generated table |
| `CadaTable/Range.lean` | byte ranges, for the layout lemmas |
| `Check.lean` | `lake exe check` |

The table is too large for the kernel to reduce, so its theorems take the evaluated
checks (`coversAllB` and the others) as hypotheses. `lake exe check` evaluates them,
so those theorems also rest on Lean's compiler.

## Building

```sh
cargo xtask setup      # installs the pinned toolchain
cargo xtask lean       # lake build, lake exe check, and the audits
```

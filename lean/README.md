<!-- SPDX-License-Identifier: MIT -->
# `lean/` — specifications and proofs

Two libraries, built with the toolchain in `../lean-toolchain`. Neither imports the
other, and neither contains `sorry`, `axiom` or `native_decide`.

## `AllocCore` — the proved cores for Odo

The block tree, slot pool and region heap that Odo will link. Read
`AllocCoreAudit/Surface.lean` first; the design is in
[`planning/ALLOC_CORES.md`](../planning/ALLOC_CORES.md).

| Path | Charter |
|------|---------|
| `AllocCore/Spec/` | executable specifications |
| `AllocCore/Theorems/` | their proofs |
| `AllocCoreAudit/Surface.lean` | every promised statement, checked against its proof |
| `AllocCoreAudit/Examples.lean` | small runs, checked at build time |
| `AllocCoreAudit/Audit.lean` | fails the build on another axiom, another import, or a file nothing imports |

## `TopoMalloc` — the size-class table

| Path | Charter |
|------|---------|
| `TopoMalloc/Generated/SizeClasses.lean` | the generated table: 72 classes up to 32 KiB |
| `TopoMalloc/SizeClass.lean` | table predicates, and the spacing, layout and coverage lemmas |
| `TopoMalloc/Theorems/SizeClass.lean` | coverage, minimality and spacing for the generated table |
| `TopoMalloc/Range.lean` | byte ranges, for the layout lemmas |
| `Check.lean` | `lake exe check` |

The table is too large for the kernel to reduce, so its theorems take the evaluated
checks (`coversAllB` and the others) as hypotheses. `lake exe check` evaluates them,
so those theorems also rest on Lean's compiler.

## Building

```sh
cargo xtask setup      # installs the pinned toolchain
cargo xtask lean       # lake build, lake exe check, and the AllocCore audit
```

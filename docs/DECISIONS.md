<!-- SPDX-License-Identifier: MIT -->
# Decisions in force

The full record of the retired Linux allocator, including D1, D2, D4 and D6 to D8,
is in [`dev_history/linux_allocator/`](dev_history/linux_allocator/). Those
decisions ended with it. Numbers are never reused.

| ID | Decision | Outcome |
|----|----------|---------|
| D3 | Build orchestration | `cargo xtask` drives both `cargo` and `lake` |
| D5 | Licensing | everything in the repository is MIT |
| D9 | Direction | proved allocator cores for Odo; the Linux allocator is retired |
| D10 | Name | Cada, short for cadastre |
| D11 | Linking a core | compiled alone, without Lean's runtime, over the caller's words |

## D3 — Build orchestration

`cargo xtask` is the single entry point. CI calls the same subcommands, so no build
logic lives only in YAML.

`lean-toolchain` pins `leanprover/lean4:v4.37.1`, the version seLe4n is moving to, and
Odo after it, so that Odo can import this repository's theorems beside seLe4n's.
[`scripts/setup_lean.sh`](../scripts/setup_lean.sh) downloads it from GitHub
releases and verifies its SHA-256, because `elan`'s release host is unreachable
from some sandboxes.

## D5 — Licensing

The new code is kernel-independent and MIT. The GPL-3.0-or-later parts were the
seLe4n backend, the seLe4n bridge model and the vendored seLe4n ABI. All three are
gone, so the split license is too. New code must not link or copy seLe4n's code.

## D9 — Proved cores for Odo; the Linux allocator is retired

Decided by the maintainer on 2026-12-24.

Odo, a virtual machine monitor for seLe4n, needs a block tree, a slot pool and a
region heap, each proved. They are written in Lean, compiled to C and linked into
Rust, so the code that runs is the code that is proved. They live in their own Lake
library, `Cada`, which imports only Lean's core and `Std`. The design, order of
work and open obligations are in
[`planning/ALLOC_CORES.md`](../planning/ALLOC_CORES.md).

Odo needs none of the Linux allocator, so it was removed in 0.5.0, together with
everything only it used: the C ABI, the POSIX and seLe4n backends, RSEQ, NUMA
routing, fork handling, hugepage placement, profiling, the test harnesses, and the
Lean model and seLe4n bridge that described it. Commit `bd318a8` (version 0.4.5) is
the last with that code.

The size-class generator and its proofs stay. The region heap does not use them,
because it needs exact 8-byte steps.

## D10 — The name

Decided by the maintainer on 2026-12-24, before anything pinned a commit: the
project is **Cada**, short for *cadastre*, the register of who owns which parcel of
land. The Lean library `AllocCore` became `Cada`, its audit `CadaAudit`, and the
size-class library `TopoMalloc` became `CadaTable`. Statements and proofs did not
change. A published Rust crate would need a prefixed name such as `cada-pool`,
because `cada` is taken on crates.io. `docs/dev_history/` and `planning/SPEC.md`
describe the old allocator and keep the old name.

## D11 — How a running core is linked

Odo's pilot (its VM2.8) confirmed that Lean compiled to C can be linked into Rust
without Lean's runtime. The cores here do the same, and keep state as well:

- A core's state is 64-bit words the caller owns. Lean sees them as a `Mem`, C as a
  bare `uint64_t *`. Two one-line C definitions, a load and a store, connect the two
  and are trusted. Both take a proof that the index is in bounds.
- A store happens in place. That is right only if no second reference to the old
  contents exists. Lean's compiler makes one only by changing a reference count, which
  needs its runtime, so such a core does not link. The audit of the compiled form
  refuses it too.
- Two gates enforce this. `crates/build/core.rs` links each core by itself and
  fails on any undefined symbol or any data. `lean/CadaAudit/Compiled.lean` reads the
  form Lean turns into C, and refuses four planted functions on every run.
- An exported function owns its arguments, so one that only reads them would have to
  release them. `cada_tree_fits` reads two memories and changes neither. It has no
  `@[export]`, so Lean lets it borrow both. `cada_tree_splits`, `cada_tree_divided` and
  `cada_tree_most_divided` are the same. `cada_tree_rebuild` changes the tree but only
  reads the list of leaves, so it has no `@[export]` either. For each, `crates/build/core.rs` gives the symbol that
  Lean chose its C name. The build fails if that symbol or its type changes.
- From Lean 4.37 the compiler refuses a function that takes an argument no compiled code
  can compute, even one that only a proof reads. So a core takes a proof that some
  capacity exists (`Indexed`, `HasSlot`), never the capacity itself.
- Lean may move a constant into a module initialiser, which a linked core never runs,
  so the core would read 0. Both gates refuse that as well.
- The region heap is built on the block tree. Its modules import the tree's core and the
  proof of it, so the import audit lets a core import a refinement. `cada-heap` depends on
  `cada-tree`, whose crate links the tree's core once. The check that the heap stands alone
  includes the parts of the tree that it calls.
- The Rust crates also compute each core's size as a constant function, so that a caller can
  size an array with it. Only the pool has a compiled size function, and its `start` relies on
  that one alone, so a wrong constant could only make `start` refuse. A test compares the two
  for every capacity.
- Cores may multiply and divide 64-bit words, which the heap needs for slot numbers. Lean
  compiles a product to C's `*`, and a quotient to a test for zero and C's `/`.

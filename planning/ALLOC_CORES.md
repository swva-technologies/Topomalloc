<!-- SPDX-License-Identifier: MIT -->
# Proved allocator cores for Odo

**Status (2026-12-24, v0.4.5):** specifications written and every statement below
proved. No running core exists yet. This is the current direction of the
repository; [`plans/`](plans/README.md) describes the Linux allocator, which is
frozen and due to be retired in a separate pull request.

## Purpose

[Odo](https://github.com/swva-technologies/odo) is a virtual machine monitor for
the seLe4n microkernel (first board: Raspberry Pi 5, Cortex-A76). It needs two
small proved primitives and one composition of them, not a general `malloc`:

| Core | Odo's use | When it runs |
|------|-----------|--------------|
| Block tree | which domain owns which physical block | boot, VM create, VM destroy |
| Pool | fixed slots in memory a domain already owns | guest exits and I/O |
| Region heap | one per process, in one fixed region | setup and control work only |

Topomalloc supplies the mechanism. Odo supplies the policy: reserves per domain,
capabilities and every seLe4n system call. Nothing here depends on seLe4n.

## Decisions

- **The running code is the proved code.** Each core is written in Lean as a
  specification, a core and a refinement proof, then compiled to C and linked
  into Rust. There is no separate Rust version with a Lean model beside it.
- **Own Lake library.** `AllocCore` imports `Init` and `Std` only, so the RSEQ
  axioms of the `TopoMalloc` model are not reachable from it. License MIT.
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom` or
  `native_decide`.
- **Lean 4.28.0**, the version Odo and seLe4n use. Odo's final plan has one
  theorem from a VM's isolation down to the kernel, which imports this library
  beside seLe4n's, so the versions must stay equal.
- **Offsets and log2 sizes, never pointers.** Bookkeeping is out of band, in
  memory the caller supplies. Capacities are fixed at start. Exhaustion is an
  explicit error, and no input panics.
- **The specifications are executable**, so `lean/AllocCoreAudit/Examples.lean`
  runs them, but they use lists and unbounded numbers. They are not the cores.
- **The size-class generator is not reused.** The region heap has 512 classes in
  exact 8-byte steps. Lean's runtime rounds a small object to 8 bytes and clears
  only its last word, so a class any larger would expose unset bytes to code that
  compares whole objects. The 72-class table is coarser than that.
- **Freeze.** No new work on NUMA routing, Linux RSEQ, fork handling, transparent
  hugepages, placement learning, or the seLe4n backend and resource server.
- **The Linux allocator is retired** (maintainer, 2026-12-24). Its removal is a separate
  pull request. The last version is tagged first, and the size-class generator
  and its proofs stay.

## Where things are

| Path | Holds |
|------|-------|
| `lean/AllocCore/Spec/` | the definitions: `Block`, `BlockTree`, `Pool`, `Heap` |
| `lean/AllocCore/Theorems/` | the proofs |
| `lean/AllocCoreAudit/Surface.lean` | **start here:** every promised statement in one file, checked against its proof |
| `lean/AllocCoreAudit/Examples.lean` | small runs, checked at build time |
| `lean/AllocCoreAudit/Audit.lean` | fails the build on another axiom, another import, a proof imported by a specification, or a file nothing imports |

`Core/` and `Refinement/` join them with the running cores. `cargo xtask lean`
builds and audits all of it.

## What is proved

Names are in the namespaces `AllocCore.BlockTree`, `AllocCore.Pool` and
`AllocCore.Heap`.

### Block tree

| Required | Theorem |
|----------|---------|
| Live blocks are disjoint, aligned and inside their root | `live_pairwise`, `live_geometry` |
| Split, merge, take and release conserve bytes | `bytes_conserved`, `commit_spec` |
| An uncommitted or failed step changes nothing | `drive_spec`, `drive_finishes`, `exec_refused` |
| `take` refuses only when no free block of that order exists, counting merges | `take_ok_iff`, `plan_refuses_iff`, `found_iff_available` |
| `place` succeeds exactly when demand fits at every order | `place_ok_iff`, `place_spec`, `place_optimal` |
| Ties go to the lowest offset (not in the brief) | `plan_lowest` |
| Steps are bounded by the configuration | `drive_finishes` |
| A caller can join it to a kernel model | `drive_simulates` |

`drive` takes the kernel as a function `κ → Step → κ × Bool` over any state `κ`.
`drive_simulates` carries any relation between `κ` and the tree through a whole
`take`, provided each single step preserves it. That single-step fact is what Odo
proves from seLe4n's theorems.

### Pool

| Required | Theorem |
|----------|---------|
| A live slot is never handed out twice | `take_exclusive`, `handles_never_repeat` |
| Free plus live plus retired equals capacity | `counts_conserved` |
| A stale handle is always refused | `stale_refused` |
| `take` refuses only when no slot is free | `take_refuses_iff`, `takeMany_refuses_iff` |
| A slot retires rather than wrap its generation | `no_retirement_before`, `plain_never_retires` |
| A handle is 64 bits: 16 of index, 48 of generation | `encode_lt`, `decode_encode` |

### Region heap

| Required | Theorem |
|----------|---------|
| Live allocations are disjoint, large enough and inside the region | `live_pairwise`, `live_inside`, `alloc_spec` |
| They are aligned | `alloc_spec`, `address_aligned` |
| A bad free is refused and changes nothing | `free_accepts_iff`, `exec_refused` |
| An allocation within its class budget succeeds | `alloc_within_budget` |
| Small sizes round to exactly 8 bytes | `alloc_small_exact` |

Every operation is a total function, and `exec_refused` and `exec_invariant` in
each namespace cover every request, valid or not.

## Conditions the statements carry

None of the required statements was false. These are the conditions under which
they hold, which the brief did not spell out.

1. **`place` also needs every demand to be at least the smallest block.** A smaller
   one is refused as `badOrder`. `place_optimal` adds that `place` succeeds
   whenever any arrangement exists.
2. **Roots are listed by increasing offset, and merging stays inside a root.** Any
   other order is refused as `badConfig`. Two adjacent roots never become one larger
   block, so list each reserve as the largest power-of-two roots it holds.
3. **Alignment is proved for offsets.** An address is aligned only if the region's
   base is. The heap's configuration states the base alignment (`alignOrder`) and
   refuses any larger request.
4. **A bad free means an offset that is not live.** If an old offset has been
   handed out again it is live again, and freeing it by the old name succeeds.
   `free` takes no generation, so no allocator with this interface can tell.
5. **A tagged slot retires after 2^48 releases.** A theorem that a tagged pool is
   never exhausted needs a bound on releases; `no_retirement_before` takes one.
   The heap's slabs are plain pools and never retire, so budgets do not erode.
6. **Handles must not outlive their pool.** A pool started again over the same
   memory counts from generation 0.
7. **`take_many(k)` may return fewer than `k`.** It returns what is free up to `k`
   and refuses only when nothing is. This was a choice; all-or-nothing is a small
   change.
8. **One `take` can need many kernel calls.** With lazy merging the bound is
   `max(maxOrder - k, 2^(k - minOrder) - 1) + 1`. Rebuilding 1 GiB from 2 MiB
   blocks can take 511 merges. If the kernel refuses part way, the splits and
   merges it accepted remain, and no live block has changed.

## Order of work

| # | Work | Waits for | Odo's row |
|---|------|-----------|-----------|
| 1 | Specifications and theorem statements | done, in review | Y1, Lake part |
| 2 | Pool: core, refinement, Rust face, tests, allocation gate | Odo's VM2.8 | Y1 crates, Y2 |
| 3 | Block tree: the same | 2 | Y3 |
| 4 | Region heap: the same | 2 and 3 | Y4 |
| 5 | Instructions per call on AArch64, beside the same operation in plain Rust | each core | |
| 6 | Hand back to Odo | 5 | |

Odo's VM2.8 confirms how a Lean core is linked into Rust. No running core is
written before that.

### Owed by the running cores

- A refinement proof from each core to its specification here.
- A bound on machine work per call. The bounds above count tree steps, not
  instructions.
- A gate that reads zero Lean allocations per call and fails on a planted one.
- Rust faces: `no_std`, no `alloc`, no external crates (dev-dependencies too), Rust
  1.94.1, `aarch64-unknown-none-softfloat`. `unsafe` only at calls into the linked
  core. An owned slot is a non-`Copy` type, so a double release does not compile.
- The heap is a value passed by reference, never a `GlobalAlloc` or a global.

### Hand-back

A commit to pin, the C ABI and Rust API, theorem names, bookkeeping bytes per
configuration, measurements, and anything left unproved or trusted. No speed is
claimed without a number.

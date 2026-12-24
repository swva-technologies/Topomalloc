<!-- SPDX-License-Identifier: MIT -->
# Proved allocator cores for Odo

**Status (2026-12-24, v0.6.2):** specifications written and every statement below
proved. The pool and the block tree run: each is proved to match its specification and
linked into Rust. The region heap has no running core yet. The Linux allocator that this repository used
to hold was retired in 0.5.0 (decision D9).

## Purpose

[Odo](https://github.com/swva-technologies/odo) is a virtual machine monitor for
the seLe4n microkernel (first board: Raspberry Pi 5, Cortex-A76). It needs two
small proved primitives and one composition of them, not a general `malloc`:

| Core | Odo's use | When it runs |
|------|-----------|--------------|
| Block tree | which domain owns which physical block | boot, VM create, VM destroy |
| Pool | fixed slots in memory a domain already owns | guest exits and I/O |
| Region heap | one per process, in one fixed region | setup and control work only |

Cada supplies the mechanism. Odo supplies the policy: reserves per domain,
capabilities and every seLe4n system call. Nothing here depends on seLe4n.

## Decisions

- **The running code is the proved code.** Each core is written in Lean as a
  specification, a core and a refinement proof, then compiled to C and linked
  into Rust. There is no separate Rust version with a Lean model beside it.
- **Own Lake library.** `Cada` imports `Init` and `Std` only, never seLe4n and
  never the `CadaTable` size-class library. License MIT.
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom` or
  `native_decide`.
- **Lean 4.28.0**, the version Odo and seLe4n use. Odo's final plan has one
  theorem from a VM's isolation down to the kernel, which imports this library
  beside seLe4n's, so the versions must stay equal.
- **Offsets and log2 sizes, never pointers.** Bookkeeping is out of band, in
  memory the caller supplies. Capacities are fixed at start. Exhaustion is an
  explicit error, and no input panics.
- **The specifications are executable**, so `lean/CadaAudit/Examples.lean`
  runs them, but they use lists and unbounded numbers. They are not the cores.
- **The size-class generator is not reused.** The region heap has 512 classes in
  exact 8-byte steps. Lean's runtime rounds a small object to 8 bytes and clears
  only its last word, so a class any larger would expose unset bytes to code that
  compares whole objects. The 72-class table is coarser than that.
- **The Linux allocator is retired** (maintainer, 2026-12-24). Commit `bd318a8` is the
  last with its code. The size-class generator and its proofs stay.

## Where things are

| Path | Holds |
|------|-------|
| `lean/Cada/Spec/` | the definitions: `Block`, `BlockTree`, `Pool`, `Heap` |
| `lean/Cada/Theorems/` | the proofs |
| `lean/Cada/Core/` | the code that runs |
| `lean/Cada/Refinement/` | proofs that it does what the specification says |
| `lean/CadaAudit/Surface.lean` | **start here:** every promised statement in one file, checked against its proof |
| `lean/CadaAudit/Examples.lean` | small runs, checked at build time |
| `lean/CadaAudit/Audit.lean` | fails the build on another axiom, another import, a proof imported by a specification, or a file nothing imports |
| `lean/CadaAudit/Compiled.lean` | fails the build if a core compiles to an allocation, a reference count or a call out |
| `crates/cada-pool`, `crates/cada-tree` | the Rust faces of the pool and the block tree |
| `crates/build` | the build they share, which links each core by itself |
| `crates/cada-image` | the test program: replay and instruction counts |

`cargo xtask lean` builds and audits the Lean side, `cargo xtask test` and
`cargo xtask image` the linked code.

## What is proved

Names are in the namespaces `Cada.BlockTree`, `Cada.Pool` and
`Cada.Heap`.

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

### The pool that runs

The running pool is `Cada.Core.Pool`. Names below are in `Cada.Core.Pool` too; the
proofs are in `lean/Cada/Refinement/Pool.lean`.

| Fact | Theorem |
|------|---------|
| Each call changes the state and answers as the specification does, on every argument | `take_eq`, `takeMany_eq`, `resolve_eq`, `releaseHandle_eq` |
| So does any sequence of calls | `run_eq` |
| Starting works over any large enough memory, for exactly the possible shapes | `start_eq`, `poolWords_valid`, `toNat_poolWords` |
| A handle given back is refused for ever | `released_handle_stale` |
| No access leaves the pool's memory | by type: `Mem.get` and `Mem.set` take the proof |
| The words always hold a well-formed pool | by type: `Pool.wf` |

`run_eq` carries every theorem about the specification's pool to the running one;
`released_handle_stale` is an example of its use.

**C ABI.** Each call takes the pool's memory and returns the same pointer. Its status
is in word 0 (0 done, 1 exhausted, 2 stale) and its answer in word 1.

| Function | Answer |
|----------|--------|
| `cada_pool_words(capacity, batch)` | returns the words of memory needed, or 0 if there is no such pool |
| `cada_pool_start(capacity, batch, memory)` | |
| `cada_pool_take(pool)` | the handle |
| `cada_pool_take_many(pool, most)` | how many; their handles are in the last `batch` words |
| `cada_pool_resolve(pool, handle)` | the slot's index |
| `cada_pool_release_handle(pool, handle)` | |

**Rust.** `cada_pool::Pool<'a, T>`: `words`, `start`, `take`, `take_many`, `release`,
`resolve`, `release_handle`. `T` names the pool, so another pool's slot does not fit.

**Bookkeeping.** `8 * (21 + capacity + ceil(capacity / 64) + batch)` bytes, all in the
caller's memory. The compiled core is 2,156 bytes of code and no data.

| Slots | Batch | Bytes |
|------:|------:|------:|
| 64 | 8 | 752 |
| 1,024 | 32 | 8,744 |
| 8,192 | 32 | 66,984 |
| 65,536 | 64 | 533,160 |

**Work per call.** `take`, `resolve` and `release_handle` contain no loop.
`take_many(k)` loops at most `min(k, batch)` times and `start` once per word.

**Instructions per call.** Measured by `cargo xtask image` on QEMU's Cortex-A76, on a
pool of 8,192 slots with the lower half taken, averaged over 1,000 calls (100 for
`take_many`). The second column is the same layout and algorithm written directly in
Rust. These are instruction counts, not times; nothing has run on the board.

| Call | Compiled from Lean | Written in Rust |
|------|-------------------:|----------------:|
| `take` | 52.1 | 42.0 |
| `resolve` | 16.0 | 18.0 |
| `release` | 31.1 | 34.1 |
| `release`, refused as stale | 17.0 | 21.0 |
| `take_many`, 32 slots | 1,689.7 | 1,816.1 |

A `take` costs more because the core checks each of the processor's three
trailing-zero counts instead of trusting it. The other rows are lower because the Rust
version checks its array bounds at run time and the core has proved them. CI fails if a
call costs over 16 instructions more than the Rust version, the budget Odo's pilot uses.

**Trusted, beyond Lean's kernel and the three axioms.**

- Lean's compiler, the C compiler, the Rust compiler and the linker.
- `Mem.get` and `Mem.set`: one C load and one C store.
- The Rust face's `unsafe` calls: that the memory is the pool's alone and is as long as
  `cada_pool_words` said. A C assertion checks each function's type.

The processor's trailing-zero count is **not** trusted. The proofs take it to be any
number at all, and the core falls back to its own search if it is wrong.

As a test of what is trusted, 2,492 calls answered by the executable specification are
replayed against the linked core on the host and on the emulated target.

### The block tree that runs

The running tree is `Cada.Core.BlockTree`. Names below are in `Cada.Core.BlockTree` too;
the proofs are in `lean/Cada/Refinement/BlockTree.lean`.

| Fact | Theorem |
|------|---------|
| Planning and committing change the state and answer as the specification does, on every argument | `plan_eq`, `commit_eq` |
| So does any sequence of them | `run_eq` |
| `take` does what the specification's does, and changes nothing when it refuses | `take_eq` |
| Starting accepts exactly the valid configurations that are within the limits below and fit the memory | `start_eq` |
| On a fresh tree, `place` succeeds exactly when the specification's does, with the same blocks and state | `place_eq`, `place_refuses_unfit` |
| No access leaves the tree's memory | by type: `Mem.get` and `Mem.set` take the proof |
| The words always hold a well-formed tree | by type: `BlockTree.wf` |

**Limits.** At most 65,536 roots, orders to 63, and at most 30 orders from the smallest
block to a root. `start` refuses anything else. The specification has none of these
limits.

**C ABI.** Each call takes the tree's memory and returns the same pointer. Its status is
in word 0: 0 done, 1 bad configuration, 2 order too small, 3 exhausted, 4 not free, 5 not
live, 6 too little memory or demands that overlap the trees. The steps are 0 take, 1 split, 2 merge, 3 release; `commit`
reads any other number as release.

| Function | Answer |
|----------|--------|
| `cada_tree_start(min_order, roots, words, memory)` | with status 6, word 1 is the number of words needed at least |
| `cada_tree_plan(tree, order)` | words 1 to 3: the step's number, offset and order |
| `cada_tree_commit(tree, step, offset, order)` | |
| `cada_tree_take(tree, order)` | words 2 and 3: the block's offset and order |
| `cada_tree_place(words, at, demands, tree)` | the offset of block `i`, in word `at + 2i + 1` |

Before `cada_tree_start`, the caller writes the offset of root `r` in word `6 + 3r` and
its order in word `7 + 3r`. The memory has at least 6 words. Before `cada_tree_place`, on
a tree that has just started, it writes the order of demand `i` in word `at + 2i`, after
the trees. If the call is refused, some demands may have been served, so start again.

**Rust.** `cada_tree::BlockTree<'a, T>`: `words`, `start`, `plan`, `commit`, `take`,
`release`, `place`. Committing a take returns a `Block<T>`, which is not `Copy`. `place`
starts a tree with a list of blocks already taken, in any order, and returns no tree if it
is refused.

**Bookkeeping.** `8 * (6 + 3 * roots + sum of 2^(levels + 1))` bytes, where a root's
`levels` is its order less the smallest block's. `place` needs 16 more bytes for each
block it places. The compiled core is 2,152 bytes of
code and no data.

| Roots | Smallest block | Bytes |
|-------|----------------|------:|
| 1 of 1 GiB | 2 MiB | 8,264 |
| 1 of 8 GiB | 2 MiB | 65,608 |
| 4 of 1 GiB | 64 KiB | 1,048,720 |
| 1 of 1 GiB | 4 KiB | 4,194,376 |

**Work per call.** `plan` reads each root at most twice and then walks down at most 30
levels. `commit` reads each root at most once and then walks up at most 30 levels.
`take` repeats both once for each step it needs (condition 8 below). `place` passes over
the demands 65 times and takes once for each. `start` works once
over the words.

**Instructions per call.** Measured as for the pool, on four roots of 1 GiB with 64 KiB
blocks, so 14 levels. Half of the first root is taken in smallest blocks, and the other
roots whole. The first `take` row finds a block of its order free. The last one starts
from an undivided half and includes the splits.

| Call | Compiled from Lean | Written in Rust |
|------|-------------------:|----------------:|
| `plan` | 272.0 | 342.0 |
| `plan`, for a merge | 219.0 | 391.0 |
| `commit` of a take | 329.0 | 456.0 |
| `commit` of a split | 330.0 | 464.0 |
| `commit` of a merge | 339.0 | 463.0 |
| `release` | 340.0 | 465.0 |
| `take`, with a block of its order free | 623.0 | 838.0 |
| `take`, with the splits it needs | 1,178.3 | 1,596.8 |

The Rust version is higher because it checks its array bounds at run time and the core
has proved them. It is safe Rust with the same layout and algorithm, not the fastest
Rust possible.

What is trusted is what the pool trusts. 6,696 calls, among them 100 placements, answered by the specification are
replayed on the host and on the emulated target.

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
   The heap's slabs are plain pools and never retire, so budgets do not erode. The
   running pool is tagged only; plain pools come with the heap's core.
6. **Handles must not outlive their pool.** A pool started again over the same
   memory counts from generation 0.
7. **`take_many(k)` may return fewer than `k`.** It returns what is free up to `k`
   and refuses only when nothing is. This was a choice; all-or-nothing is a small
   change. One call also takes no more than the batch limit fixed at start.
8. **One `take` can need many kernel calls.** With lazy merging the bound is
   `max(maxOrder - k, 2^(k - minOrder) - 1) + 1`. Rebuilding 1 GiB from 2 MiB
   blocks can take 511 merges. If the kernel refuses part way, the splits and
   merges it accepted remain, and no live block has changed.

## Order of work

| # | Work | Waits for | Odo's row |
|---|------|-----------|-----------|
| 1 | Specifications and theorem statements | done | Y1, Lake part |
| 2 | Pool: core, refinement, Rust face, tests, allocation gate | done | Y1 crates, Y2 |
| 3 | Block tree: the same | done | Y3 |
| 4 | Region heap: the same | next | Y4 |
| 5 | Instructions per call on AArch64, beside the same operation in plain Rust | pool and block tree done; the heap's core | |
| 6 | Hand back to Odo | 5 | |

Odo's VM2.8 confirmed how a Lean core is linked into Rust; see decision D11.

### Owed by each running core

The pool and the block tree meet these. The region heap still owes them.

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

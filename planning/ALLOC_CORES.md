<!-- SPDX-License-Identifier: MIT -->
# Proved allocator cores for Odo

**Status (2026-12-26, v0.15.3):** specifications written and every statement below
proved. All three cores run: each is proved to match its specification and linked into
Rust. Odo can pin them. Seventeen calls, a choice of generations and a name for each pool beyond
the first brief are done too, for what Odo's plan needs. The Linux allocator that this repository used to hold was
retired in 0.5.0 (decision D9).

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
- **Lean 4.37.1**, the version seLe4n is moving to, and Odo after it. Odo's final
  plan has one theorem from a VM's isolation down to the kernel, which imports this
  library beside seLe4n's, so the versions must stay equal.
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
| `lean/Cada/Spec/` | the definitions: `Block`, `BlockTree`, `Rebuild`, `Cheapest`, `Pool`, `PoolTicket`, `Heap` |
| `lean/Cada/Theorems/` | the proofs |
| `lean/Cada/Core/` | the code that runs |
| `lean/Cada/Refinement/` | proofs that it does what the specification says |
| `lean/CadaAudit/Surface.lean` | **start here:** every promised statement in one file, checked against its proof |
| `lean/CadaAudit/Examples.lean` | small runs, checked at build time |
| `lean/CadaAudit/Audit.lean` | fails the build on another axiom, another import, a proof imported by a specification, or a file nothing imports |
| `lean/CadaAudit/Compiled.lean` | fails the build if a core compiles to an allocation, a reference count or a call out |
| `crates/cada-pool`, `crates/cada-tree`, `crates/cada-heap` | the Rust faces of the cores |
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
| `fits` says yes exactly when a whole list of blocks could be handed out now, in any arrangement (not in the brief) | `fits_ok_iff` |
| After a yes, taking the list largest first is never refused by the allocator, and a refusal by the kernel loses nothing (not in the brief) | `fits_drive`, `fits_takeAll` |
| Idle merges are found whenever there is one, end, and with nothing live restore the tree as it started (not in the brief) | `nextMerge_step`, `nextMerge_none`, `nextMerge_restores` |
| Every block there is, whole or divided, is aligned and inside its root, and any two are nested or disjoint (not in the brief) | `blocks_nested`, `blocks_geometry`, `blocks_length` |
| A split adds one divided block and a merge removes one; their number has a fixed limit (not in the brief) | `commit_blocks`, `commit_nodes`, `nodes_le` |
| `splits` is the exact number of splits that taking a list needs, in any order and with no merge (not in the brief) | `splits_drive`, `splits_takeAll`, `splits_perm` |
| `splits` refuses only when the free blocks are not enough as they are; with no merge left, that is only when `fits` says no (not in the brief) | `splits_isOk`, `splits_of_merged` |
| A step that `take` planned and the kernel accepted leaves what `take` will find (not in the brief) | `take_after`, `drive_more` |
| `fits` says yes exactly when taking the list largest first succeeds (not in the brief) | `takeAll_iff_fits` |
| At start no block is divided (not in the brief) | `started_blocks` |
| `fromBlocks` accepts a list of blocks, held and free, exactly when they are aligned, inside the roots, no smaller than the smallest block, do not overlap and cover the roots (not in the brief) | `fromBlocks_accepts_iff` |
| The tree it makes has exactly those blocks, live where the list says held (not in the brief) | `fromBlocks_spec` |
| The leaves of any tree, in any order, give that tree back (not in the brief) | `fromBlocks_leaves`, `eq_of_leaves` |
| `cheapest` names the block of an order that takes the fewest merges, and refuses exactly when `plan` does (not in the brief) | `cheapest_spec`, `cheapest_refuses_iff` |
| No steps without a release make a free block of that order with fewer merges (not in the brief) | `cheapest_least` |
| `stepAt` leads to one chosen block, whenever no byte of it is live, with exactly the merges it needs; a loop with it ends within the bound of `take` (not in the brief) | `stepAt_isOk_iff`, `stepAt_progress`, `cheapest_drive`, `driveAt_simulates` |

`drive` takes the kernel as a function `κ → Step → κ × Bool` over any state `κ`.
`drive_simulates` carries any relation between `κ` and the tree through a whole
`take`, provided each single step preserves it. That single-step fact is what Odo
proves from seLe4n's theorems.

`fits` counts bytes in wholly free regions, for each order that is wanted. A take of order
`o` uses exactly `2^o` of them at every order up to `o`, whichever block it picks
(`roomBytes_take`). So the answer depends only on what is live, and it stays right through
any splits and merges (`fits_congr`).

`plan` promises the lowest wholly free region when merges are needed (`plan_lowest`), so it
cannot also promise the fewest merges. `cheapest` and `stepAt` are separate calls, and `plan`,
`take` and their theorems are as they were. A caller that has the kernel make each step chooses
for each request: ask `cheapest` for a block, then `stepAt` for each step towards it.

In seLe4n a divided block costs kernel objects and slots, which `fits` does not count.
`splits` gives the number of divided blocks a list adds, so a caller can check its own
supplies before the first step. A caller that instead sets supplies aside for
`Config.maxNodes` divided blocks at start can never run out. If `fits` says yes and
`splits` refuses, make idle merges until it does not.

### Pool

| Required | Theorem |
|----------|---------|
| A live slot is never handed out twice | `take_exclusive`, `handles_never_repeat` |
| Free plus live plus closed plus retired equals capacity. Without calls of `close` no slot is closed, and the brief's free plus live plus retired equals capacity | `counts_conserved`, `never_closed`, `counts_without_close` |
| A stale handle is always refused | `stale_refused` |
| Emptying a pool ends every handle issued before, for ever (not in the brief) | `releaseAll_refuses`, `releaseAll_spec` |
| A pool issues only generations of the range it started with and refuses all others, so it refuses the handles of an earlier life whose range was another (not in the brief) | `held_in_range`, `out_of_range_refused`, `earlier_life_refused` |
| `take` refuses only when no slot is free | `take_refuses_iff`, `takeMany_refuses_iff` |
| `take_run` takes consecutive slots, all or none, and refuses only when no group of 64 has so many free side by side (not in the brief) | `takeRun_spec`, `takeRun_refuses_iff` |
| `release_many` does what giving back each of its handles alone does, in turn, and answers how many came back (not in the brief) | `releaseEach_eq` |
| A slot can be given back in two steps: `close` ends its handle and `reuse` lets it be taken again. In between it is never handed out, whatever is called (not in the brief) | `close_accepts_iff`, `close_exact`, `closed_refuses`, `closed_stays`, `closed_not_taken`, `reuse_accepts_iff`, `reuse_exact`, `reuse_refused` |
| The two steps together do what one release does (not in the brief) | `close_reuse` |
| `next_used` finds the first slot from an index on that is held or closed (not in the brief) | `nextUsed_spec` |
| Each call changes the number of held and of closed slots by what it answers (not in the brief) | `exec_counts` |
| `take` succeeds as long as held and closed slots do not fill the pool and there were fewer releases than a slot has generations (not in the brief) | `take_succeeds`, `freeCount_before` |
| A pool can have a name. It refuses every ticket with another name, for ever, and is otherwise the same pool (not in the brief) | `Named.other_name_refused`, `Named.accepted_by_one`, `Named.resolves_iff`, `Named.released_refused`, `Named.run_pool` |
| A slot retires rather than wrap its generation | `no_retirement_before`, `plain_never_retires` |
| A handle is 64 bits: 16 of index, 48 of generation | `encode_lt`, `decode_encode` |

### The pool that runs

The running pool is `Cada.Core.Pool`. Names below are in `Cada.Core.Pool` too; the
proofs are in `lean/Cada/Refinement/Pool.lean`.

| Fact | Theorem |
|------|---------|
| Each call changes the state and answers as the specification does, on every argument | `take_eq`, `takeMany_eq`, `takeRun_eq`, `resolve_eq`, `releaseHandle_eq`, `releaseMany_eq`, `close_eq`, `reuse_eq`, `nextUsed_eq`, `releaseAll_eq` |
| Writing handles in the batch's words disturbs nothing, and `cada_pool_release_many` gives back what they name | `write_spec`, `write_releaseMany_eq` |
| `cada_pool_next_used` finds the first slot from any index on that is held or closed, or none, and changes nothing | `nextUsed_first` |
| So does any sequence of calls | `run_eq` |
| Starting works over any large enough memory, for exactly the possible shapes | `start_eq`, `poolWords_valid`, `toNat_poolWords` |
| A handle given back is refused for ever, also when everything is given back at once | `released_handle_stale`, `releaseAll_handle_stale` |
| So is a handle that was closed, and its slot is not taken before `reuse` is given that handle | `closed_handle_stale` |
| So is each handle with a generation outside the pool's range | `out_of_range_stale` |
| The calls that take a ticket do as the specification of a pool with a name says, and so does any sequence with them. No call changes the name | `named_call_eq`, `named_run_eq`, `name_run` |
| A ticket with a name other than the one given at start is refused for ever, and no slot changes | `other_name_stale` |
| Each call changes the number of held and of closed slots by what it answers, and `take` never refuses while they do not fill the pool | `call_counts`, `take_never_refuses` |
| No access leaves the pool's memory | by type: `Mem.get` and `Mem.set` take the proof |
| The words always hold a well-formed pool | by type: `Pool.wf` |

`run_eq` carries every theorem about the specification's pool to the running one;
`released_handle_stale` is an example of its use. `named_run_eq` does the same when some calls
take a ticket.

**C ABI.** Each call takes the pool's memory and returns the same pointer. Its status
is in word 0 (0 done, 1 exhausted or none, 2 stale, 3 no such run, 4 found a closed slot) and its answer in word 1.

| Function | Answer |
|----------|--------|
| `cada_pool_words(capacity, batch)` | returns the words of memory needed, or 0 if there is no such pool |
| `cada_pool_start(capacity, batch, first, last, name, memory)` | `first` and `last` are the range of generations: `first <= last < 2^48`. `name` is any word |
| `cada_pool_take(pool)` | the handle |
| `cada_pool_take_many(pool, most)` | how many; their handles are in the last `batch` words |
| `cada_pool_take_run(pool, length)` | how many; their handles are where `cada_pool_take_many` puts them. A length of 0, over 64 or over the batch limit has status 3 |
| `cada_pool_resolve(pool, handle)` | the slot's index |
| `cada_pool_release_handle(pool, handle)` | |
| `cada_pool_release_many(pool, count)` | how many came back. The caller writes `count` handles in the last `batch` words first. More than `batch` counts as `batch`; never refused |
| `cada_pool_close(pool, handle)` | |
| `cada_pool_reuse(pool, handle)` | status 2 if no slot is closed under the handle |
| `cada_pool_resolve_ticket(pool, name, handle)`, and `release_ticket`, `close_ticket` and `reuse_ticket` in the same way | as the call with the handle. Status 2 if `name` is not the pool's |
| `cada_pool_next_used(pool, start)` | the handle of the first slot from `start` on that is held (status 0) or closed (status 4); status 1 if there is none |
| `cada_pool_release_all(pool)` | never refused. A closed slot stays closed |

**Rust.** `cada_pool::Pool<'a, T>`: `words`, `start`, `start_in` (with a range of
`Generations`), `start_named`, `take`, `take_many`, `take_run`, `release`, `resolve`, `release_handle`, `release_many`,
`release_handles`, `close`, `close_handle`, `reuse`, `reuse_handle`, `next_used`, `release_all`,
`ticket`, `resolve_ticket`, `release_ticket`, `close_ticket`, `reuse_ticket`. `words` is a
constant function, so it can be the length of an array. `T` names the pool, so another pool's slot does not fit.

**Bookkeeping.** `8 * (22 + capacity + ceil(capacity / 64) + batch)` bytes, all in the
caller's memory. The compiled core is 4,776 bytes of code and no data.

| Slots | Batch | Bytes |
|------:|------:|------:|
| 64 | 8 | 760 |
| 1,024 | 32 | 8,752 |
| 8,192 | 32 | 66,992 |
| 65,536 | 64 | 533,168 |

**Work per call.** `take`, `resolve`, `release_handle`, `close` and `reuse` contain no loop,
with a handle or with a ticket.
`take_many(k)` takes at most `min(k, batch)` slots, one step for each and one more for each
leaf word it uses up. `release_many(k)` loops `min(k, batch)` times. Both keep a copy of one
leaf word of the index and write the index only when they go to another. `take_run(k)` passes over the leaf words of
the index once, `ceil(capacity / 64)` of them with at most 6 steps for each, and then loops `k`
times. `release_all` loops once per slot and `start` once per word.

`next_used` reads the slot it starts from. If that is not held or closed, it reads the leaf
words from there on, one for each group of 64 slots. A set bit there is a free slot, so a bit
that is not set is a slot that is held, closed or retired, and the slot's own word says which.
So a call takes at most `ceil(capacity / 64)` steps, and one more for each retired slot that it
passes. The index has no bit that sets retired slots apart, because every call that retires
or takes a slot would pay to keep it.

**Instructions per call.** Measured by `cargo xtask image` on QEMU's Cortex-A76, on a
pool of 8,192 slots with the lower half taken, averaged over 1,000 calls (100 for
`take_many`, 10 for `take_run`, one for `release_many`). The second column is the same layout and algorithm written
directly in Rust. These are instruction counts, not times; nothing has run on the board.

| Call | Compiled from Lean | Written in Rust |
|------|-------------------:|----------------:|
| `take` | 51.1 | 45.1 |
| `take`, from a pool of 4,096 slots | 39.1 | 38.1 |
| `resolve` | 16.0 | 18.0 |
| `release` | 33.1 | 37.1 |
| `release`, refused as stale | 17.0 | 21.0 |
| `take_many`, 32 slots | 854.6 | 972.2 |
| `release_many`, 32 slots | 975.0 | 1,028.0 |
| `take_run`, 16 slots | 1,625.4 | 1,863.9 |
| `take_run`, refused, for each group of 64 | 8.5 | 10.4 |
| `release_all`, for each slot of the pool | 21.1 | 22.1 |
| `close` | 19.0 | 21.0 |
| `reuse` | 35.1 | 39.1 |
| `resolve_ticket` | 27.0 | 27.0 |
| `resolve_ticket`, refused for its name | 15.0 | 16.0 |
| `release_ticket` | 44.1 | 48.1 |
| `close_ticket` | 30.0 | 32.0 |
| `reuse_ticket` | 46.1 | 50.1 |

A ticket's name costs 5 instructions in the core: a load, a compare, a branch, a move and a
jump to the call with the handle. The other 6 in those rows are the test program's.

Finding every slot in use in a pool of 4,096 slots takes one call of `next_used` for each, and
one that finds no more. These are the instructions of all the calls together, with the code
around them. In the second row the slot is the last, and in the third there is one in each
group of 64. Until 0.14.0 the core read the slots one by one.

| Slots in use | Before | Compiled from Lean | Written in Rust |
|-------------:|-------:|-------------------:|----------------:|
| 0 | 28,698 | 615 | 676 |
| 1 | 28,713 | 645 | 701 |
| 64 | 29,847 | 3,543 | 3,285 |
| 4,096 | 102,423 | 81,943 | 110,613 |

The rows of `take_run` include passing over the groups before the run, which are full. The
row of a refusal is one call divided by the 128 groups, all full. The `release_all` row is one
call divided by 8,192 slots, all held. The rows of the three batch calls include the Rust code
around the call, which changes by a few instructions with the test program. 0.15.0 moved the
pool's words by one, and left the instructions of every earlier call the same but for the
addresses in them.

A `take` looks in the first middle word of the index before the top word, so it skips the top
word in a pool of at most 4,096 slots, and in a larger one whose first 4,096 slots are not
all taken. To give 32 slots back one call at a time costs 1,109.0, so `release_many` saves
little: most of the work is to check each handle and end its slot.

A `take` costs more because the core checks each of the processor's three
trailing-zero counts instead of trusting it. The other rows are lower because the Rust
version checks its array bounds at run time and the core has proved them. CI fails if a
call costs over 16 instructions more than the Rust version, the budget Odo's pilot uses.

**Trusted, beyond Lean's kernel and the three axioms.**

- Lean's compiler, the C compiler, the Rust compiler and the linker.
- `Mem.get` and `Mem.set`: one C load and one C store.
- The Rust face's `unsafe` calls: that the memory is the pool's alone and is as long as
  `cada_pool_words` said, and that the range of generations is one. A C assertion checks each function's type.

The processor's trailing-zero count is **not** trusted. The proofs take it to be any
number at all, and the core falls back to its own search if it is wrong.

As a test of what is trusted, 3,632 calls answered by the executable specification are
replayed against the linked core on the host and on the emulated target.

### The block tree that runs

The running tree is `Cada.Core.BlockTree`. Names below are in `Cada.Core.BlockTree` too;
the proofs are in `lean/Cada/Refinement/BlockTree.lean`, and in `Carve.lean`, `Division.lean`, `Rebuild.lean` and `Cheapest.lean` beside it.

| Fact | Theorem |
|------|---------|
| Planning and committing change the state and answer as the specification does, on every argument | `plan_eq`, `commit_eq`, `planMerge_eq` |
| `fits` answers as the specification does, for every list with the counts it is given | `fits_eq` |
| `splits`, the count of divided blocks and its limit `Config.maxNodes` answer as the specification does | `splits_eq`, `divided_eq`, `mostDivided_eq` |
| The block with the fewest merges, and the steps towards a chosen block, are the specification's, on every argument | `cheapest_eq`, `stepAt_eq` |
| Any sequence of plans and commits matches too | `run_eq` |
| Every step that the specification accepts is one that `commit` can be given | `commit_is_call` |
| `take` does what the specification's does, and changes nothing when it refuses. Its one pass leaves what every split and the take would, one after the other | `take_eq`, `carveAt_eq` |
| Starting accepts exactly the valid configurations that are within the limits below and fit the memory | `start_eq` |
| On a fresh tree, `place` succeeds exactly when the specification's does, with the same blocks and state | `place_eq`, `place_refuses_unfit` |
| On a fresh tree, `cada_tree_rebuild` accepts the same lists as `fromBlocks`, leaves the same tree and refuses for the same reason; the leaves of any tree give it back | `rebuild_eq`, `rebuild_restores` |
| No access leaves the tree's memory | by type: `Mem.get` and `Mem.set` take the proof |
| The words always hold a well-formed tree | by type: `BlockTree.wf` |

**Limits.** At most 65,536 roots, orders to 63, and at most 30 orders from the smallest
block to a root. `start` refuses anything else. The specification has none of these
limits.

**C ABI.** Each call but the four that only read the tree takes the tree's memory and returns the same
pointer. Its status is in word 0: 0 done, 1 bad configuration, 2 order too small, 3 exhausted, 4 not free, 5 not
live, 6 too little memory or demands that overlap the trees, 7 leaves that do not cover the roots. The steps are 0 take, 1 split, 2 merge, 3 release; `commit`
reads any other number as release.

| Function | Answer |
|----------|--------|
| `cada_tree_start(min_order, roots, words, memory)` | with status 6, word 1 is the number of words needed at least |
| `cada_tree_plan(tree, order)` | words 1 to 3: the step's number, offset and order |
| `cada_tree_commit(tree, step, offset, order)` | |
| `cada_tree_take(tree, order)` | words 2 and 3: the block's offset and order |
| `cada_tree_place(words, at, demands, tree)` | the offset of block `i`, in word `at + 2i + 1` |
| `cada_tree_fits(tree, wanted)` | returns the status, and writes nothing; `wanted` is 64 words, the number of blocks of each order |
| `cada_tree_plan_merge(tree)` | as `cada_tree_plan`; status 3 if there is no merge |
| `cada_tree_cheapest(tree, order)` | words 1 to 3: the number of merges, the block's offset and order |
| `cada_tree_plan_at(tree, offset, order)` | as `cada_tree_plan`; status 4 if the block cannot be taken |
| `cada_tree_splits(tree, wanted)` | returns the number of splits, or `2^63` plus the status, and writes nothing; `wanted` is as for `cada_tree_fits` |
| `cada_tree_divided(tree)` | returns how many blocks are divided, and writes nothing |
| `cada_tree_most_divided(tree)` | returns the most that can ever be divided, and writes nothing |
| `cada_tree_rebuild(leaves, words, tree)` | status 0, 4 if a leaf does not fit, or 7; `words` holds the leaves and is only read |

Before `cada_tree_start`, the caller writes the offset of root `r` in word `6 + 3r` and
its order in word `7 + 3r`. The memory has at least 6 words. Before `cada_tree_place`, on
a tree that has just started, it writes the order of demand `i` in word `at + 2i`, after
the trees. If the call is refused, some demands may have been served, so start again. `cada_tree_rebuild` also needs a tree that has just
started, and a new start after a refusal. Leaf `i` is its offset in word `2i` and twice its
order in word `2i + 1`, plus 1 if it is held.

**Rust.** `cada_tree::BlockTree<'a, T>`: `words`, `start`, `plan`, `commit`, `take`,
`release`, `place`, `fits`, `plan_merge`, `cheapest`, `plan_at`, `splits`, `divided`, `most_divided`, `from_blocks`. Committing
a take returns a `Block<T>`, which is not `Copy`. `place` starts a tree with a list of blocks already taken, in any order, and returns no tree if it
is refused. `from_blocks` makes a tree from a list of `Leaf`, in any order, and gives a
`Block<T>` for each one that is held. It checks that the list is a tree but not that the
list is true: who holds a block is for the caller to know, from the kernel.

**Bookkeeping.** `8 * (6 + 3 * roots + sum of 2^(levels + 1))` bytes, where a root's
`levels` is its order less the smallest block's. `place` needs 16 more bytes for each
block it places. `from_blocks` needs no more. The compiled core is 5,756 bytes of
code and no data.

| Roots | Smallest block | Bytes |
|-------|----------------|------:|
| 1 of 1 GiB | 2 MiB | 8,264 |
| 1 of 8 GiB | 2 MiB | 65,608 |
| 4 of 1 GiB | 64 KiB | 1,048,720 |
| 1 of 1 GiB | 4 KiB | 4,194,376 |

**Work per call.** `plan` reads each root at most twice and then walks down at most 30
levels. `commit` reads each root at most once and then walks up at most 30 levels.
`take` plans once, and then makes all the splits it needs in one walk down and one up, as
`commit` makes one. Only when it needs merges does it repeat both, once for each (condition 9
below). `place` passes over the demands 65 times and takes once for each. `from_blocks` passes over the list twice. For
each block it makes one `commit` for every order between the block and the largest root, most
of them refused, one more to take it, and one more to give it back if it is free. `start` works once
over the words. `fits` walks over the trees once for each order that is wanted, and
`plan_merge` at most once. `splits` walks once for each order that is wanted or divided on
the way, and `divided` once. `most_divided` reads each root once. A walk uses no stack. `fits` skips every part without a free
block large enough to count, and `plan_merge` every part without one above the smallest
size. `splits` skips every part without a free block of the order, and `divided` every part
that is whole.
`cheapest` does what `plan` does. If that is a merge, it walks over the trees once, skips every
part without a wholly free block of the order, and counts the divided blocks in each such
block. A count ends when it is as high as the lowest so far, and the walk ends at a block that needs one
merge. `plan_at` reads each root at most once and then walks down at most 30 levels.

**Instructions per call.** Measured as for the pool, on four roots of 1 GiB with 64 KiB
blocks, so 14 levels. Half of the first root is taken in smallest blocks, and the other
roots whole. The first `take` row finds a block of its order free. The last one starts
from an undivided half and includes the splits. It costs no more, because the splits write few
words and the walks up and down are the same.

| Call | Compiled from Lean | Written in Rust |
|------|-------------------:|----------------:|
| `plan` | 267.0 | 342.0 |
| `plan`, for a merge | 217.0 | 391.0 |
| `commit` of a take | 332.0 | 457.0 |
| `commit` of a split | 333.0 | 464.0 |
| `commit` of a merge | 340.0 | 462.0 |
| `release` | 343.0 | 467.0 |
| `take`, with a block of its order free | 618.0 | 840.0 |
| `take`, with the splits it needs | 614.4 | 799.9 |
| `take`, for each merge it needs | 579.5 | 839.6 |
| `plan_merge` | 323.0 | 324.0 |
| `fits`, for 3 orders | 959.0 | 1,277.0 |
| `fits`, for each separate free block | 99.1 | 70.2 |
| `splits`, for 3 orders | 1,967.0 | 2,536.0 |
| `splits`, for each separate free block | 81.1 | 58.2 |
| `divided`, for each divided block | 41.0 | 26.0 |
| `most_divided`, for 4 roots | 33.0 | 68.0 |
| `from_blocks`, for each smallest block | 1,089.7 | 1,877.4 |
| `cheapest`, with a block of its order free | 293.0 | 381.0 |
| `cheapest`, for each merge it counts | 44.2 | 28.3 |
| `cheapest`, for each region of 3 merges | 142.2 | 92.3 |
| `plan_at`, for a merge | 99.0 | 240.0 |
| `plan_at`, for a split | 91.0 | 225.0 |

Each row for a separate free block is one call on a tree with 4,096 smallest blocks free, no two of them side by
side, divided by 4,096. The `divided` row is one call on the same tree. `splits` for 3 orders is
measured with every merge made. These three rows and `plan_merge` have a budget of 32 instructions over
the Rust version instead of 16: the core's walk takes one step for each move up or
down, and none of these calls is on a path that a guest waits for. The `from_blocks` row is one
call for a root of 64 MiB that is all in its 1,024 smallest blocks, one in 16 of them free,
divided by 1,024. It includes starting the tree.
The last four rows use that root with all of it free. `cheapest` for the whole root counts
1,023 merges, and for blocks of 256 KiB it compares 256 regions of 3 merges each. These two rows
are one call each, divided by those numbers. Their budgets are 32 and 128 instructions over the
Rust version, for one and for four turns of the walk.

The Rust version is higher because it checks its array bounds at run time and the core
has proved them. It is safe Rust with the same layout and algorithm, not the fastest
Rust possible.

What is trusted is what the pool trusts. 9,974 calls, among them 100 placements and 234 rebuilds, answered by the specification are
replayed on the host and on the emulated target.

### Region heap

| Required | Theorem |
|----------|---------|
| Live allocations are disjoint, large enough and inside the region | `live_pairwise`, `live_inside`, `alloc_spec` |
| They are aligned | `alloc_spec`, `address_aligned` |
| A bad free is refused and changes nothing | `free_accepts_iff`, `exec_refused` |
| An allocation within its class budget succeeds | `alloc_within_budget` |
| Small sizes round to exactly 8 bytes | `alloc_small_exact` |

### The region heap that runs

The running heap is `Cada.Core.Heap`. Names below are in `Cada.Core.Heap` too; the proofs
are in `lean/Cada/Refinement/Heap.lean`.

| Fact | Theorem |
|------|---------|
| Each call takes a heap that stands for a state to one that stands for the state after the specification's step, and answers what it answers, on every argument | `alloc_eq`, `free_eq`, `usableSize_eq` |
| So does any sequence of calls | `run_eq` |
| Starting does what the specification does, or says why not | `start_eq` |
| No access leaves the heap's memory | by type: `Mem.get` and `Mem.set` take the proof |
| The words always hold a well-formed heap | by type: `Heap.wf` |

`Heap.Stands h s` says that the memory `h` stands for the specification's state `s`. The
other two cores have a function from the words to the state. Here it is a relation,
because the words do not record the order of the slabs, on which no answer depends.
`Repr.inv` gives the specification's invariant for every state that a heap stands for, so
every theorem in the table above holds of the running heap.

**Limits.** Those of the block tree, pages of at least 512 bytes, and an alignment order of
at most 63. `start` refuses anything else.

**C ABI.** Each call takes the heap's memory and returns the same pointer. Its status is in
word 0: 0 done, 1 bad configuration, 2 bad alignment, 3 exhausted, 5 not live, 6 too little
memory, 7 budgets that do not fit.

| Function | Answer |
|----------|--------|
| `cada_heap_start(align_order, words, tree)` | |
| `cada_heap_alloc(heap, size, align)` | words 2 and 3: the offset and the usable size |
| `cada_heap_free(heap, offset)` | |
| `cada_heap_usable_size(heap, offset)` | word 3: the usable size |

Before `cada_heap_start`, the caller starts a block tree with `cada_tree_start` over the
same `words` of memory, and makes no other call on it. The tree's words end at word `e`.
Then it writes, for each class `c` of 512, the order of its slabs in word `e + 1 + 5c` and
its budget in word `e + 3 + 5c`.

**Rust.** `cada_heap::Heap<'a>`: `start`, `alloc`, `free`, `usable_size`, and
`Config::words`. `start` asks the caller for a slab order and a budget for each small size.
The crate depends on `cada-tree`, whose core it calls, and on nothing else.

**For Lean's runtime.** From Lean 4.37, compiled code asks for a small object with
`lean_alloc_small_object_core(size)`, which is `alloc(size, 8)` and then a store of `size`
in the object's `m_cs_sz` field, and gives it back with `mi_free(pointer)`, which is
`free(offset)`. The runtime reads the size from that field, so it does not need
`usable_size`. Odo turns offsets into addresses.

**Bookkeeping.** With `e` words of tree and pages of `2^p` bytes, the heap needs
`8 * (e + 2561 + (e / 2) * (5 + 2^(p - 9)))` bytes, the tree's included. The compiled core
is 5,204 bytes of code and no data, with the parts of the block tree that it calls.

| Region | Page | Bytes |
|--------|------|------:|
| 1 MiB | 4 KiB | 51,696 |
| 4 MiB | 4 KiB | 143,856 |
| 16 MiB | 4 KiB | 512,496 |
| 16 MiB | 16 KiB | 341,232 |
| 64 MiB | 4 KiB | 1,987,056 |

**Work per call.** A small `alloc` reads the slab's bits until it finds a free slot, at
most 1,024 words, and never searches a second slab. When its class has no slab with a free
slot, it first takes a block and sets up at most 1,024 words. A large `alloc` is one `take`
of the block tree. `free` and `usable_size` read each root at most once and at most 31
nodes above the page. `free` then gives back at most one block. `start` works once over
the words that it needs, passes over the classes 64 times, and takes a block for each slab
of a budget.

**Instructions per call.** Measured as for the pool, on a region of 16 MiB in pages of
4 KiB with slabs of one page. Slabs of 64-byte objects are kept by a budget, so those rows
make and end no slab. Objects of 2,048 bytes come two to a slab.

| Call | Compiled from Lean | Written in Rust |
|------|-------------------:|----------------:|
| `alloc` of 64 bytes, with a slab | 148.1 | 108.4 |
| `free` of 64 bytes, its slab kept | 186.2 | 182.8 |
| `usable_size` of 64 bytes | 164.0 | 139.0 |
| `free`, refused | 145.0 | 123.0 |
| `alloc` of 2,048 bytes, half need a slab | 477.2 | 532.4 |
| `free` of 2,048 bytes, half end a slab | 336.5 | 407.5 |
| `alloc` of 8,192 bytes | 628.5 | 734.5 |
| `free` of 8,192 bytes | 419.0 | 505.0 |

The core costs more where little work is done: each call finds again where the tree's words
end, which the Rust version keeps in a field, and answers in memory. CI allows the heap 48
instructions over the Rust version, not the 16 of the other two, because the heap serves
setup and control work only.

What is trusted is what the pool trusts, and that the caller of `cada_heap_start` passes a
block tree that has just started; `cada_heap::Heap::start` does so. 5,336 calls answered by
the specification are replayed on the host and on the emulated target.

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
5. **A tagged slot retires after 2^48 releases,** or as many as its pool's range of
   generations has. A theorem that a tagged pool is
   never exhausted needs a bound on releases; `no_retirement_before` takes one.
   The heap's slabs are plain pools and never retire, so budgets do not erode. The
   running pool is tagged only. The running heap keeps its slabs' slots itself, as one bit
   each.
6. **Handles outlive their pool only if the next one is told.** A pool started again
   counts from generation 0 unless it is given a range. To empty a pool whose handles may
   still arrive, call `release_all`: the generations go on. A process that lost the pool's
   memory starts one with a range that no earlier life used. The caller must see to that,
   for example with a count of lives kept by whoever restarts it: 2^16 lives leave 2^32
   generations to each.
7. **`take_many(k)` may return fewer than `k`.** It returns what is free up to `k`
   and refuses only when nothing is. This was a choice; all-or-nothing is a small
   change. One call also takes no more than the batch limit fixed at start.
8. **A yes from `fits` holds for blocks taken largest first**, and while nothing else is
   taken. In another order an early small block can spoil room that a large one needs.
9. **One `take` can need many kernel calls.** With lazy merging the bound is
   `max(maxOrder - k, 2^(k - minOrder) - 1) + 1`. Rebuilding 1 GiB from 2 MiB
   blocks can take 511 merges. If the kernel refuses part way, the splits and
   merges it accepted remain, and no live block has changed. `cheapest` and `plan_at` find the region
   with the fewest merges, which may be one where `take` would make 511, but the bound is the same: there may be only one region.
10. **`splits` is a count of divided blocks, not of kernel objects.** What each costs in
    objects and slots is the caller's to say, and so is when a merge gives them back.
11. **`take_run` finds only runs inside a group of 64 slots,** 0 to 63, 64 to 127 and so on, and
    only up to the batch limit. Slots taken one at a time leave gaps, so free slots do not
    promise a run. A pool used only for runs of one length `n` keeps `floor(64 / n)` of them
    in each full group.
12. **The pool cannot know when a closed slot is safe to use again.** `reuse` is the caller's
    word that nothing outside, such as a device, still uses it. A closed slot counts against
    the capacity until then, `release_all` does not free it, and `release` frees at once, as
    before.
13. **A pool cannot know what names other pools have.** `other_name_stale` speaks of a name that
    differs from the pool's own. That no two pools, and no two lives of one, have the same name
    is for whoever starts them to see to. A name is not a secret,
    and a ticket is two numbers that can be guessed. So give each client that is not trusted a
    pool of its own.
14. **`take_never_refuses` needs a bound on releases.** Held and closed slots do not count those
    whose generations ran out. Before there were as many releases as a slot has generations,
    2^48 for the whole range, there are none.

## Order of work

| # | Work | Waits for | Odo's row |
|---|------|-----------|-----------|
| 1 | Specifications and theorem statements | done | Y1, Lake part |
| 2 | Pool: core, refinement, Rust face, tests, allocation gate | done | Y1 crates, Y2 |
| 3 | Block tree: the same | done | Y3 |
| 4 | Region heap: the same | done | Y4 |
| 5 | Instructions per call on AArch64, beside the same operation in plain Rust | done | |
| 6 | Hand back to Odo | done, at commit `fc3292a` | |
| 7 | Empty a pool in place, keeping old handles refused | done | MM4 |
| 8 | Block tree: say before any kernel call whether a list of blocks fits | done | MM2.2, MM6.3 |
| 9 | Block tree: name merges to make in idle time | done | MM2.4, MM6.4 |
| 10 | Block tree: say how many blocks a list divides, and how many are divided | done | the kernel objects a grant uses |
| 11 | Pool: start with a chosen range of generations | done | MM4.1 |
| 12 | Pool: take consecutive slots | done | slots that one retype fills |
| 13 | Block tree: prove the limit on divided blocks for the code that runs | done | Y8, for MM6.3 |
| 14 | Pool: take batches a word at a time, and give back in batches | done | |
| 15 | Pool: give a slot back in two steps, and find the slots that are out | done | device work in flight when a client goes away |
| 16 | Pool: pass over 64 free slots at a time when looking for slots that are out | done | MM4.3, MM4.5 |
| 17 | Pool: check a pool's name in the core, say how each call changes the counts, and make every size a constant function. Block tree: lemmas that Odo had proved for itself | done | tickets, request tables |
| 18 | Block tree: make a tree again from its list of blocks | done | Y9, for MM6.5 |
| 19 | Block tree: find the region that takes the fewest merges, and lead to a chosen block | done | kernel calls for a large grant |
| 20 | Block tree: make all the splits of a `take` in one pass | done | |

`plan_at` also hands out a block at an address the caller picks. A range that must go to one
owner, such as a window that a device can reach, can still be a root or a tree of its own.

Odo's VM2.8 confirmed how a Lean core is linked into Rust; see decision D11.

### What each running core must have

All three meet these.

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

-- SPDX-License-Identifier: MIT
import AllocCore.Spec.Block
import AllocCore.Spec.BlockTree
import AllocCore.Spec.Pool
import AllocCore.Spec.Heap
import AllocCore.Theorems.Tree
import AllocCore.Theorems.BlockTree
import AllocCore.Theorems.Placement
import AllocCore.Theorems.Pool
import AllocCore.Theorems.Heap

/-!
# Proved allocator cores

Three allocators that work in offsets and log2 sizes, know nothing of any
kernel, and share two primitives: a block tree (a buddy allocator), a slot pool
(an occupancy bitmap), and a region heap made of the two.

`Spec` says what each must do, as executable definitions. `Theorems` proves the
promised properties of those definitions. The running cores and their proofs of
refinement come later; `planning/ALLOC_CORES.md` has the order.

Read `AllocCoreAudit/Surface.lean` first: it restates every promised theorem.
-/

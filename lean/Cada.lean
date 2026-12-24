-- SPDX-License-Identifier: MIT
import Cada.Spec.Block
import Cada.Spec.BlockTree
import Cada.Spec.Pool
import Cada.Spec.Heap
import Cada.Theorems.Tree
import Cada.Theorems.BlockTree
import Cada.Theorems.Placement
import Cada.Theorems.Pool
import Cada.Theorems.Heap

/-!
# Proved allocator cores

Three allocators that work in offsets and log2 sizes, know nothing of any
kernel, and share two primitives: a block tree (a buddy allocator), a slot pool
(an occupancy bitmap), and a region heap made of the two.

`Spec` says what each must do, as executable definitions. `Theorems` proves the
promised properties of those definitions. The running cores and their proofs of
refinement come later; `planning/ALLOC_CORES.md` has the order.

Read `CadaAudit/Surface.lean` first: it restates every promised theorem.
-/

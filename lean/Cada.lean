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
import Cada.Core.Memory
import Cada.Core.Word
import Cada.Core.Index
import Cada.Core.IndexUpdate
import Cada.Core.Pool
import Cada.Core.PoolStart
import Cada.Refinement.Pool

/-!
# Proved allocator cores

Three allocators that work in offsets and log2 sizes, know nothing of any
kernel, and share two primitives: a block tree (a buddy allocator), a slot pool
(an occupancy bitmap), and a region heap made of the two.

`Spec` says what each must do, as executable definitions. `Theorems` proves the
promised properties of those definitions. `Core` is the code that runs, compiled to
C, and `Refinement` proves that it does what `Spec` says. The pool has a core; the
block tree and the heap come next, in the order `planning/ALLOC_CORES.md` gives.

Read `CadaAudit/Surface.lean` first: it restates every promised theorem.
-/

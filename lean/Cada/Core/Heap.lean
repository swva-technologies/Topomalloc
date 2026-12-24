-- SPDX-License-Identifier: MIT
import Cada.Core.HeapReserve

/-!
# Region heap: the calls

The compiled interface. Each call finds the heap's words behind the block tree's,
does its work in place and leaves a heap, on every argument.
-/

namespace Cada.Core.Heap

open Cada.Core.BlockTree
open Cada.Heap (State)

/-- The memory of a heap: a block tree, and words after it that stand for some state. -/
structure Heap where
  /-- The words, with the block tree in front. -/
  tree : BlockTree
  /-- They are a heap's. -/
  wf : ∃ s, Repr tree.mem (treesEnd tree).toNat s ∧ Reserves tree.mem (treesEnd tree).toNat s

/-- The heap's words stand for this state of the specification. -/
def Heap.Stands (h : Heap) (s : State) : Prop :=
  Repr h.tree.mem (treesEnd h.tree).toNat s ∧ Reserves h.tree.mem (treesEnd h.tree).toNat s

/-- The heap's words stay where they were. -/
theorem end_same {m : Mem} {e : UInt64} {s : State} (r : Repr m e.toNat s) (w : Wf m) :
    treesEnd ⟨m, w⟩ = e :=
  UInt64.toNat_inj.mp ((treesEnd_eq ⟨m, w⟩ r.space.word).trans r.space.ends.symm)

/-- What a call must show of the memory it leaves. -/
theorem after_wf {m : Mem} {e : UInt64} (h : ∃ s, Repr m e.toNat s ∧ Reserves m e.toNat s)
    (w : Wf m) : ∃ s, Repr m (treesEnd ⟨m, w⟩).toNat s ∧ Reserves m (treesEnd ⟨m, w⟩).toNat s :=
  h.elim fun s r => ⟨s, by rw [end_same r.1]; exact r⟩

theorem after_stands {m : Mem} {e : UInt64} {s : State}
    (r : Repr m e.toNat s ∧ Reserves m e.toNat s) (w : Wf m) :
    (⟨⟨m, w⟩, after_wf ⟨s, r⟩ w⟩ : Heap).Stands s := by
  unfold Heap.Stands
  simp only
  rw [end_same r.1]; exact r

/-- What each call leaves, in the form that `Heap` asks for. -/
theorem kept_of {m m' : Mem} {e : Nat} {s : State} {req : Cada.Heap.Request}
    (r : Repr m e s) (hr : Reserves m e s) (h : Repr m' e (Cada.Heap.exec s req).1)
    (k : RowsKept m m' e) : Repr m' e (Cada.Heap.exec s req).1 ∧
      Reserves m' e (Cada.Heap.exec s req).1 :=
  ⟨h, hr.kept k (Cada.Heap.exec_invariant r.inv req).2⟩

/-- Starts a heap over the region of a block tree that has just been started.

The caller has written the order of each class's slab, and its budget, in words 0 and 2
of the class. Answers with status 0; 1 for a configuration that is not valid, has pages
under 512 bytes or an alignment over `2 ^ 63`; 6 for too little memory; or 7 if the
budgets do not fit the region. -/
@[export cada_heap_start]
def start (ao len : UInt64) (s : Fresh len) : Mem := startHeap ao len s

/-- Allocates. Answers with the offset in word 2 and the usable size in word 3, or
with status 2 for a bad alignment or 3 for want of room. -/
@[export cada_heap_alloc]
def alloc (h : Heap) (size align : UInt64) : Heap :=
  have hw := h.wf.elim fun s r => (⟨s, r.1⟩ : ∃ s, Repr _ _ s)
  let e := treesEnd h.tree
  have k := h.wf.elim fun _ r =>
    have a := allocMem_spec r.1 size align
    (⟨_, kept_of r.1 r.2 a.1 a.2.2⟩ : ∃ s, Repr _ _ s ∧ Reserves _ _ s)
  have w := k.elim fun _ r => r.1.space.tree
  ⟨⟨allocMem h.tree.mem e size align hw, w⟩, after_wf k w⟩

/-- Frees the allocation that starts at an offset, or answers with status 5. -/
@[export cada_heap_free]
def free (h : Heap) (off : UInt64) : Heap :=
  have hw := h.wf.elim fun s r => (⟨s, r.1⟩ : ∃ s, Repr _ _ s)
  let e := treesEnd h.tree
  have k := h.wf.elim fun _ r =>
    have a := freeMem_spec r.1 r.2 off
    (⟨_, kept_of r.1 r.2 a.1 a.2.2⟩ : ∃ s, Repr _ _ s ∧ Reserves _ _ s)
  have w := k.elim fun _ r => r.1.space.tree
  ⟨⟨freeMem h.tree.mem e off hw, w⟩, after_wf k w⟩

/-- Answers with the usable size, in word 3, of the allocation that starts at an
offset, or with status 5. -/
@[export cada_heap_usable_size]
def usableSize (h : Heap) (off : UInt64) : Heap :=
  have hw := h.wf.elim fun s r => (⟨s, r.1⟩ : ∃ s, Repr _ _ s)
  let e := treesEnd h.tree
  have k := h.wf.elim fun _ r =>
    have a := sizeMem_spec r.1 off
    (⟨_, kept_of r.1 r.2 a.1 a.2.2⟩ : ∃ s, Repr _ _ s ∧ Reserves _ _ s)
  have w := k.elim fun _ r => r.1.space.tree
  ⟨⟨sizeMem h.tree.mem e off hw, w⟩, after_wf k w⟩

end Cada.Core.Heap

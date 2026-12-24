-- SPDX-License-Identifier: MIT
import Cada.Core.Heap

/-!
# Region heap: the core meets its specification

`Stands h s` says that the heap `h` in memory stands for the specification's state
`s`. It is a relation because the memory does not record the order of slabs that no
answer depends on. Each theorem here says that a compiled call takes a heap that
stands for a state to one that stands for the state after the specification's step,
and gives the specification's answer: `alloc_eq`, `free_eq` and `usableSize_eq`.
`start_eq` is about the first state, and `run_eq` about any sequence of calls.
-/

namespace Cada.Core.Heap

open Cada.Core.BlockTree
open Cada.Heap (State Config Request Reply)

/-- The configuration in the caller's words, with the region of the block tree. -/
noncomputable def configIn (ao len : UInt64) (s : Fresh len) : Config :=
  configAt s.tree.mem (treesEnd s.tree).toNat ao.toNat

/-- The words a heap over this region needs. -/
noncomputable def wordsOf {len : UInt64} (s : Fresh len) : Nat :=
  heapWords (treesEnd s.tree).toNat (s.tree.mem.read 4).toNat

/-! ## Start -/

/-- What starting a heap answers, and what it leaves. The core refuses only what the
specification does, what is over its limits, and what does not fit in memory. -/
theorem start_eq (ao len : UInt64) (s : Fresh len) :
    let cfg := configIn ao len s
    let m := start ao len s
    (m.read 0 = 0 ∧ ∃ h : Heap, h.tree.mem = m ∧ ∃ st, Cada.Heap.start cfg = .ok st ∧ h.Stands st) ∨
    (m.read 0 = 1 ∧ ¬ (cfg.Valid ∧ 9 ≤ cfg.region.minOrder ∧ cfg.alignOrder ≤ 63)) ∨
    (m.read 0 = 6 ∧ len.toNat < wordsOf s) ∨
    (m.read 0 = 7 ∧ Cada.Heap.start cfg = .error .budgetsDoNotFit) := by
  intro cfg m
  rcases startHeap_spec ao len s with ⟨h0, st, h1, h2⟩ | h
  · exact .inl ⟨h0, _, rfl, st, h1, after_stands h2 h2.1.space.tree⟩
  · exact .inr h

/-! ## Each call -/

theorem alloc_eq {h : Heap} {s : State} (hs : h.Stands s) (size align : UInt64) :
    let x := Cada.Heap.exec s (.alloc size.toNat align.toNat)
    (alloc h size align).Stands x.1 ∧ allocReply (alloc h size align).tree.mem = x.2 := by
  have a := allocMem_spec hs.1 size align
  exact ⟨after_stands (kept_of hs.1 hs.2 a.1 a.2.2) a.1.space.tree, a.2.1⟩

theorem free_eq {h : Heap} {s : State} (hs : h.Stands s) (off : UInt64) :
    let x := Cada.Heap.exec s (.free off.toNat)
    (free h off).Stands x.1 ∧ freeReply (free h off).tree.mem = x.2 := by
  have a := freeMem_spec hs.1 hs.2 off
  exact ⟨after_stands (kept_of hs.1 hs.2 a.1 a.2.2) a.1.space.tree, a.2.1⟩

theorem usableSize_eq {h : Heap} {s : State} (hs : h.Stands s) (off : UInt64) :
    let x := Cada.Heap.exec s (.usableSize off.toNat)
    (usableSize h off).Stands x.1 ∧ sizeReply (usableSize h off).tree.mem = x.2 := by
  have a := sizeMem_spec hs.1 off
  exact ⟨after_stands (kept_of hs.1 hs.2 a.1 a.2.2) a.1.space.tree, a.2.1⟩

/-! ## Any sequence of calls -/

/-- One call of the compiled interface, with the arguments it takes. -/
inductive Call where
  /-- `cada_heap_alloc`. -/
  | alloc (size align : UInt64)
  /-- `cada_heap_free`. -/
  | free (off : UInt64)
  /-- `cada_heap_usable_size`. -/
  | usableSize (off : UInt64)

/-- Runs a call. -/
def Call.run (h : Heap) : Call → Heap
  | .alloc size align => Heap.alloc h size align
  | .free off => Heap.free h off
  | .usableSize off => Heap.usableSize h off

/-- The specification's request. -/
def Call.request : Call → Request
  | .alloc size align => .alloc size.toNat align.toNat
  | .free off => .free off.toNat
  | .usableSize off => .usableSize off.toNat

/-- What a call answered. -/
noncomputable def Call.reply (h : Heap) : Call → Reply
  | .alloc .. => allocReply h.tree.mem
  | .free _ => freeReply h.tree.mem
  | .usableSize _ => sizeReply h.tree.mem

/-- Every call does what the specification's does. -/
theorem call_eq {h : Heap} {s : State} (hs : h.Stands s) (c : Call) :
    (c.run h).Stands (Cada.Heap.exec s c.request).1 ∧
      c.reply (c.run h) = (Cada.Heap.exec s c.request).2 := by
  cases c with
  | alloc size align => exact alloc_eq hs size align
  | free off => exact free_eq hs off
  | usableSize off => exact usableSize_eq hs off

/-- So does any sequence of calls. -/
theorem run_eq {h : Heap} {s : State} (hs : h.Stands s) (cs : List Call) :
    (cs.foldl Call.run h).Stands
      (cs.foldl (fun s c => (Cada.Heap.exec s c.request).1) s) := by
  induction cs generalizing h s with
  | nil => exact hs
  | cons c cs ih => exact ih (call_eq hs c).1

end Cada.Core.Heap

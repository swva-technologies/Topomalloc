-- SPDX-License-Identifier: MIT
/-!
# Memory the caller supplies

A core keeps its state in 64-bit words that belong to its caller. In the model
that memory is an array. In the compiled code it is a bare `uint64_t *` with no
header in front of it, and `Mem.get` and `Mem.set` are one load and one store.

These two `extern` definitions are trusted: nothing proves that the C text does
what the Lean definition beside it says. Two facts make them right.

* **Bounds.** Both take a proof that the index is inside the memory, so an
  access outside it does not elaborate.
* **One owner.** A store in place is right only if nothing else still uses the
  old contents. Lean's compiler shares a value by calling its reference counter,
  whose cold path is in Lean's runtime. A core is linked with no runtime, so one
  that shares its memory does not link.

Compiled code must not look inside a `Mem` in any other way. The audit refuses a
core whose compiled form calls anything but these two, machine-word arithmetic
and other core functions.
-/

namespace Cada.Core

/-- The words a core works on. -/
structure Mem where
  /-- Their contents, in the model only. -/
  words : Array UInt64

namespace Mem

/-- How many words there are. -/
noncomputable def size (m : Mem) : Nat := m.words.size

/-- Word `j`, for specifications: 0 outside the memory. -/
noncomputable def read (m : Mem) (j : Nat) : UInt64 := m.words.getD j 0

/-- Loads word `i`. -/
@[extern c inline "((uint64_t const *)#1)[#2]"]
def get (m : @& Mem) (i : UInt64) (h : i.toNat < m.size) : UInt64 := m.words[i.toNat]'h

/-- Stores `v` at word `i`. -/
@[extern c inline "(((uint64_t *)#1)[#2] = #3, #1)"]
def set (m : Mem) (i v : UInt64) (h : i.toNat < m.size) : Mem := ⟨m.words.set i.toNat v h⟩

@[simp] theorem get_eq (m : Mem) (i : UInt64) (h : i.toNat < m.size) :
    m.get i h = m.read i.toNat := by
  have h' : i.toNat < m.words.size := h
  unfold get read
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h']; rfl

@[simp] theorem size_set (m : Mem) (i v : UInt64) (h : i.toNat < m.size) :
    (m.set i v h).size = m.size := Array.size_set h

@[simp] theorem read_set (m : Mem) (i v : UInt64) (h : i.toNat < m.size) (j : Nat) :
    (m.set i v h).read j = if j = i.toNat then v else m.read j := by
  have h' : i.toNat < m.words.size := h
  show (m.words.set i.toNat v h').getD j 0 = if j = i.toNat then v else m.words.getD j 0
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_set h', Array.getD_eq_getD_getElem?]
  by_cases e : j = i.toNat
  · subst e; simp
  · rw [ite_eq_right (fun x => e x.symm), ite_eq_right e]

end Mem

end Cada.Core

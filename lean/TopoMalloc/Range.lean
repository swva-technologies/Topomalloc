-- SPDX-License-Identifier: MIT
/-
Byte ranges, for the slab layout lemmas of the size-class table. The fields are
literal `Nat`, because `omega` does not see through type aliases.
-/
namespace TopoMalloc

/-- A half-open byte range `[base, base + len)`. `base` is a byte address, `len`
a byte count. -/
structure Range where
  base : Nat
  len : Nat
  deriving Repr, DecidableEq

namespace Range

/-- One past the last byte of the range. -/
def stop (r : Range) : Nat := r.base + r.len

/-- Two ranges are disjoint when one ends at or before the other begins. -/
def Disjoint (a b : Range) : Prop := a.stop ≤ b.base ∨ b.stop ≤ a.base

instance (a b : Range) : Decidable (Disjoint a b) := by unfold Disjoint stop; infer_instance

/-- Two adjacent ranges sharing a cut point are disjoint. -/
theorem disjoint_of_adjacent {a b : Range} (h : a.stop ≤ b.base) : Disjoint a b :=
  Or.inl h

end Range

end TopoMalloc

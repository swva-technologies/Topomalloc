-- SPDX-License-Identifier: MIT
/-!
# Blocks

The one geometric object the allocator cores share: a power-of-two block,
named by an offset and a log2 size. There are no pointers here; the caller
adds a base address outside the core.
-/

namespace AllocCore

/-- The block `[offset, offset + 2 ^ order)`. -/
structure Block where
  /-- First byte. -/
  offset : Nat
  /-- Log2 of the size in bytes. -/
  order : Nat
  deriving DecidableEq, Repr

namespace Block

/-- Size in bytes. -/
def size (b : Block) : Nat := 2 ^ b.order

/-- One past the last byte. -/
def stop (b : Block) : Nat := b.offset + b.size

/-- The two blocks share no byte. -/
def Disjoint (a b : Block) : Prop := a.stop ≤ b.offset ∨ b.stop ≤ a.offset

/-- Every byte of `a` comes before every byte of `b`. -/
def Before (a b : Block) : Prop := a.stop ≤ b.offset

/-- The offset is a multiple of the size. -/
def Aligned (b : Block) : Prop := b.offset % b.size = 0

/-- Every byte of `a` is a byte of `b`. -/
def Inside (a b : Block) : Prop := b.offset ≤ a.offset ∧ a.stop ≤ b.stop

instance (a b : Block) : Decidable (a.Disjoint b) := inferInstanceAs (Decidable (_ ∨ _))
instance (a b : Block) : Decidable (a.Before b) := inferInstanceAs (Decidable (_ ≤ _))
instance (b : Block) : Decidable b.Aligned := inferInstanceAs (Decidable (_ = _))
instance (a b : Block) : Decidable (a.Inside b) := inferInstanceAs (Decidable (_ ∧ _))

/-- The lower half. Meaningful for a block of order at least 1. -/
def lower (b : Block) : Block := ⟨b.offset, b.order - 1⟩

/-- The upper half. Meaningful for a block of order at least 1. -/
def upper (b : Block) : Block := ⟨b.offset + 2 ^ (b.order - 1), b.order - 1⟩

end Block

/-- Total size of a list of blocks. -/
def bytes (bs : List Block) : Nat := (bs.map Block.size).sum

end AllocCore

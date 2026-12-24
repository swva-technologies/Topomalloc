-- SPDX-License-Identifier: MIT
import Cada.Core.Word
import Cada.Spec.BlockTree

/-!
# The word of a tree node

The block tree's core keeps one word for each node a root can be divided into.
A node's *level* is its order less the smallest order, from 0 to 30. The word
says what the node is and sums up what is below it:

| Bits | Content |
|---|---|
| `0 … 30` | bit `b`: a free block of level `b` lies here |
| `31 … 61` | bit `31 + b`: a wholly free region of level `b`, divided or not, lies here |
| `62 … 63` | 0 not a node now, 1 a free block, 2 a live block, 3 divided |

`nodeWord` gives the word of any tree, and the theorems say what its bits mean.
-/

namespace Cada.Core

/-! ## Bits of word operations -/

theorem bit_or (x y : UInt64) (b : Nat) : bit (x ||| y) b = (bit x b || bit y b) := by
  simp [bit, UInt64.toNat_or, Nat.testBit_or]

theorem bit_and (x y : UInt64) (b : Nat) : bit (x &&& y) b = (bit x b && bit y b) := by
  simp [bit, UInt64.toNat_and, Nat.testBit_and]

theorem bit_shl {x c : UInt64} (hc : c.toNat < 64) {b : Nat} (hb : b < 64) :
    bit (x <<< c) b = (decide (c.toNat ≤ b) && bit x (b - c.toNat)) := by
  rw [bit, bit, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hc, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft]
  simp [hb]

theorem bit_shr {x c : UInt64} (hc : c.toNat < 64) (b : Nat) :
    bit (x >>> c) b = bit x (c.toNat + b) := by
  simp [bit, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hc, Nat.testBit_shiftRight]

theorem bit_ge {x : UInt64} {b : Nat} (hb : 64 ≤ b) : bit x b = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) hb))

theorem eq_of_bit {x y : UInt64} (h : ∀ b < 64, bit x b = bit y b) : x = y := by
  refine UInt64.toNat_inj.mp (Nat.eq_of_testBit_eq fun b => ?_)
  rcases Nat.lt_or_ge b 64 with hb | hb
  · exact h b hb
  · exact (bit_ge (x := x) hb).trans (bit_ge (x := y) hb).symm

theorem bit_one (b : Nat) : bit 1 b = decide (b = 0) := by
  rw [show (1 : UInt64) = single 0 by decide, bit_single (by decide)]; simp [eq_comm]

/-- A word with its low `w` bits set. -/
theorem bit_mask {x : UInt64} {w : Nat} (h : x.toNat = 2 ^ w - 1) (b : Nat) :
    bit x b = decide (b < w) := by simp [bit, h, Nat.testBit_two_pow_sub_one]

/-! ## The word -/

namespace BlockTree

open Cada.BlockTree (Tree)

/-- The word of a free block of level `l`. -/
@[inline] def freeWord (l : UInt64) : UInt64 := 0x4000000000000000 ||| ((0x80000001 : UInt64) <<< l)

/-- The word of a node of level `l` with these words in its halves. A region of
level `l` is wholly free when both halves are. -/
@[inline] def join (x y l : UInt64) : UInt64 :=
  0xc000000000000000 ||| ((x ||| y) &&& 0x3fffffffffffffff) |||
    ((((x &&& y) >>> (30 + l)) &&& 1) <<< (31 + l))

/-- What a node is: see the table above. -/
@[inline] def tag (w : UInt64) : UInt64 := w >>> (62 : UInt64)

/-- The word a tree has at its top node, of level `l`. -/
noncomputable def nodeWord : (l : Nat) → Tree → UInt64
  | l, .free => freeWord (.ofNat l)
  | _, .live => 0x8000000000000000
  | l, .node x y => join (nodeWord (l - 1) x) (nodeWord (l - 1) y) (.ofNat l)

/-- A free block of level `b` lies in the tree. -/
noncomputable def hasFree (l b : Nat) : Tree → Bool
  | .free => decide (b = l)
  | .live => false
  | .node x y => hasFree (l - 1) b x || hasFree (l - 1) b y

/-- A wholly free region of level `b` lies in the tree. -/
noncomputable def hasRegion (l b : Nat) : Tree → Bool
  | .free => decide (b = l)
  | .live => false
  | .node x y => hasRegion (l - 1) b x || hasRegion (l - 1) b y ||
      (decide (b = l) && (x.isFree && y.isFree))

theorem hasRegion_le {b : Nat} (t : Tree) : ∀ {l : Nat}, hasRegion l b t = true → b ≤ l := by
  induction t with
  | free => intro l h; simp [hasRegion] at h; omega
  | live => intro l h; simp [hasRegion] at h
  | node x y hx hy =>
    intro l h
    simp only [hasRegion, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · have := hx h; omega
    · have := hy h; omega
    · omega

theorem hasFree_le {b : Nat} (t : Tree) : ∀ {l : Nat}, hasFree l b t = true → b ≤ l := by
  induction t with
  | free => intro l h; simp [hasFree] at h; omega
  | live => intro l h; simp [hasFree] at h
  | node x y hx hy =>
    intro l h
    simp only [hasFree, Bool.or_eq_true] at h
    rcases h with h | h
    · have := hx h; omega
    · have := hy h; omega

/-- A tree's top bit says that all of it is free. -/
theorem hasRegion_top {l : Nat} {t : Tree} (h : t.WellFormed 0 l) :
    hasRegion l l t = t.isFree := by
  cases t with
  | free => simp [hasRegion, Tree.isFree]
  | live => simp [hasRegion, Tree.isFree]
  | node x y =>
    have hl : 0 < l := h.1
    have hx : hasRegion (l - 1) l x = false := by
      rw [Bool.eq_false_iff]; intro h; have := hasRegion_le x h; omega
    have hy : hasRegion (l - 1) l y = false := by
      rw [Bool.eq_false_iff]; intro h; have := hasRegion_le y h; omega
    simp [hasRegion, hx, hy, Tree.isFree]

theorem bit_const_tag (b : Nat) : bit 0xc000000000000000 b = decide (b = 62 ∨ b = 63) := by
  have : (0xc000000000000000 : UInt64) = single 62 ||| single 63 := by decide
  rw [this, bit_or, bit_single (by decide), bit_single (by decide)]
  simp [eq_comm]

theorem bit_freeWord {l : UInt64} (hl : l.toNat ≤ 30) {b : Nat} (hb : b < 64) :
    bit (freeWord l) b = decide (b = l.toNat ∨ b = 31 + l.toNat ∨ b = 62) := by
  have e1 : (0x4000000000000000 : UInt64) = single 62 := by decide
  have e2 : (0x80000001 : UInt64) = single 0 ||| single 31 := by decide
  rw [freeWord, bit_or, bit_shl (by omega) hb, e1, e2, bit_or, bit_single (by decide),
    bit_single (by decide), bit_single (by decide)]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt64.reduceToNat]
  omega

theorem bit_liveWord (b : Nat) : bit 0x8000000000000000 b = decide (b = 63) := by
  have : (0x8000000000000000 : UInt64) = single 63 := by decide
  rw [this, bit_single (by decide)]; simp [eq_comm]

theorem bit_join {x y l : UInt64} (hl : l.toNat ≤ 30) {b : Nat} (hb : b < 64) :
    bit (join x y l) b = (decide (b = 62 ∨ b = 63) || (bit x b || bit y b) && decide (b < 62) ||
      decide (b = 31 + l.toNat) && (bit x (30 + l.toNat) && bit y (30 + l.toNat))) := by
  have e1 : (30 + l).toNat = 30 + l.toNat := by rw [UInt64.toNat_add]; simp; omega
  have e2 : (31 + l).toNat = 31 + l.toNat := by rw [UInt64.toNat_add]; simp; omega
  rw [join, bit_or, bit_or, bit_const_tag, bit_and, bit_or, bit_mask (x := 0x3fffffffffffffff) (w := 62) (by decide),
    bit_shl (by omega) hb, bit_and, bit_one, bit_shr (by omega), bit_and, e1, e2]
  congr 1
  by_cases h : b = 31 + l.toNat
  · subst h; simp
  · by_cases h' : 31 + l.toNat ≤ b
    · have : ¬ b - (31 + l.toNat) = 0 := by omega
      simp [h, this]
    · simp [h, h']

/-- The low bits of a node's word are the free blocks below it, and the next
ones the wholly free regions. -/
theorem bit_nodeWord (t : Tree) : ∀ {l : Nat}, l ≤ 30 → t.WellFormed 0 l → ∀ b ≤ 30,
    bit (nodeWord l t) b = hasFree l b t ∧ bit (nodeWord l t) (31 + b) = hasRegion l b t := by
  induction t with
  | free =>
    intro l hl _ b hb
    have e : (UInt64.ofNat l).toNat = l := by simp; omega
    simp only [nodeWord, hasFree, hasRegion]
    rw [bit_freeWord (by omega) (by omega), bit_freeWord (by omega) (by omega), e]
    exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
  | live =>
    intro l _ _ b hb
    simp only [nodeWord, hasFree, hasRegion, bit_liveWord]
    exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
  | node x y hx hy =>
    intro l hl hw b hb
    obtain ⟨h0, wx, wy⟩ := hw
    have e : (UInt64.ofNat l).toNat = l := by simp; omega
    have ix := hx (by omega) wx
    have iy := hy (by omega) wy
    simp only [nodeWord, hasFree, hasRegion]
    rw [bit_join (by omega) (by omega), bit_join (by omega) (by omega), e]
    refine ⟨?_, ?_⟩
    · rw [(ix b hb).1, (iy b hb).1]
      simp only [show ¬ (b = 62 ∨ b = 63) by omega, show b < 62 by omega,
        show ¬ b = 31 + l by omega]
      simp
    · have e30 : 30 + l = 31 + (l - 1) := by omega
      rw [(ix b hb).2, (iy b hb).2, e30, (ix (l - 1) (by omega)).2, (iy (l - 1) (by omega)).2,
        hasRegion_top wx, hasRegion_top wy]
      simp only [show ¬ (31 + b = 62 ∨ 31 + b = 63) by omega, show 31 + b < 62 by omega]
      simp

theorem toNat_tag (w : UInt64) : (tag w).toNat = (bit w 62).toNat + 2 * (bit w 63).toNat := by
  have h := w.toNat_lt
  have e : (tag w).toNat = w.toNat / 2 ^ 62 := by
    simp [tag, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rw [e, bit, bit, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have : w.toNat / 2 ^ 63 = w.toNat / 2 ^ 62 / 2 := by rw [Nat.div_div_eq_div_mul]
  rw [this]
  generalize hq : w.toNat / 2 ^ 62 = q
  have hq' : q < 4 := by omega
  match q, hq' with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- The number `tag` gives a tree's top node. -/
noncomputable def treeTag : Tree → Nat
  | .free => 1
  | .live => 2
  | .node _ _ => 3

theorem tag_nodeWord {l : Nat} (hl : l ≤ 30) (t : Tree) : (tag (nodeWord l t)).toNat = treeTag t := by
  have e : (UInt64.ofNat l).toNat = l := by simp; omega
  rw [toNat_tag]
  cases t with
  | free =>
    rw [nodeWord, bit_freeWord (by omega) (by omega), bit_freeWord (by omega) (by omega), e]
    rw [decide_eq_true (by omega), decide_eq_false (by omega)]; rfl
  | live => rw [nodeWord, bit_liveWord, bit_liveWord]; rfl
  | node x y =>
    rw [nodeWord, bit_join (by omega) (by omega), bit_join (by omega) (by omega)]; rfl

end BlockTree
end Cada.Core

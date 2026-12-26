-- SPDX-License-Identifier: MIT
import Cada.Core.TreePlan

/-!
# Block tree: a walk over a whole tree

Some questions need more than one path from the top. The cores that answer them pass
over a tree in order of offset, in a loop: down to a lower half, and from a
node that is done across to the upper half beside it or up to its parent. The node's
number says where the walk is, so it needs no stack.

`RestFrom` is what such a walk still has to do once a node is done, and `walkLeft` is why
the walk ends. `Rest` is for a walk from the top of the tree.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree)

/-- What is left when node `j`, of level `k` and offset `y`, is done, in a walk from node `i`,
of level `l` and offset `x`: `f` of every upper half beside the way from node `j` to node
`i`, joined by `op`. -/
inductive RestFrom {α : Type} (i : Nat) (m : Mem) (a l mn x : Nat) (f : Nat → Nat → Tree → α)
    (op : α → α → α) (e : α) : Nat → Nat → Nat → α → Prop
  /-- Nothing is left at the node where the walk began. -/
  | top : RestFrom i m a l mn x f op e i l x e
  /-- After a lower half, the upper half and what is left after both. -/
  | lower {j k y n v} (h : RestFrom i m a l mn x f op e j (k + 1) y n) (hv : Holds m a (2 * j + 1) k v) :
    RestFrom i m a l mn x f op e (2 * j) k y (op (f k (y + 2 ^ (k + mn)) v) n)
  /-- After an upper half, what is left after both. -/
  | upper {j k y n} (h : RestFrom i m a l mn x f op e j (k + 1) y n) :
    RestFrom i m a l mn x f op e (2 * j + 1) k (y + 2 ^ (k + mn)) n

/-- What is left in a walk from the top of the tree. -/
abbrev Rest {α : Type} := @RestFrom α 1

variable {α : Type} {i : Nat} {m : Mem} {a l mn x : Nat} {f : Nat → Nat → Tree → α} {op : α → α → α} {e : α}

/-- A node's offset, from its number. -/
theorem Rest.place {j k y : Nat} {n : α} (h : Rest m a l mn x f op e j k y n) :
    k ≤ l ∧ y + 2 ^ (l + mn) = x + j * 2 ^ (k + mn) ∧ 2 ^ (l - k) ≤ j := by
  have pw : ∀ k, 2 ^ (k + 1 + mn) = 2 * 2 ^ (k + mn) := fun k => by
    rw [show k + 1 + mn = k + mn + 1 by omega, Nat.pow_succ]; omega
  have ps : ∀ k, k + 1 ≤ l → 2 ^ (l - k) = 2 * 2 ^ (l - (k + 1)) := fun k hk => by
    rw [show l - k = l - (k + 1) + 1 by omega, Nat.pow_succ]; omega
  induction h with
  | top => exact ⟨Nat.le_refl _, by omega, by simp⟩
  | @lower j k y n v _ _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [pw] at h2
    refine ⟨by omega, ?_, by rw [ps k h1]; omega⟩
    rw [Nat.mul_comm 2 j, Nat.mul_assoc]; exact h2
  | @upper j k y n _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [pw] at h2
    refine ⟨by omega, ?_, by rw [ps k h1]; omega⟩
    rw [Nat.add_mul, Nat.mul_comm 2 j, Nat.mul_assoc]; omega

theorem RestFrom.level {j k y : Nat} {n : α} (h : RestFrom i m a l mn x f op e j k y n) :
    k ≤ l := by
  induction h with
  | top => exact Nat.le_refl _
  | lower _ _ ih => omega
  | upper _ ih => omega

/-- Where the walk began nothing is left. -/
theorem RestFrom.done {j k y : Nat} {n : α} (h : RestFrom i m a l mn x f op e j k y n)
    (hk : l ≤ k) : n = e := by
  cases h with
  | top => rfl
  | lower h _ => have := h.level; omega
  | upper h => have := h.level; omega

/-- From a lower half the walk goes on in the upper half. -/
theorem RestFrom.across {j k y : Nat} {n : α} (h : RestFrom i m a l mn x f op e j k y n) (hk : k < l)
    (hj : j % 2 = 0) : ∃ v n', Holds m a (j + 1) k v ∧
      RestFrom i m a l mn x f op e (j + 1) k (y + 2 ^ (k + mn)) n' ∧
      n = op (f k (y + 2 ^ (k + mn)) v) n' := by
  cases h with
  | top => omega
  | lower h hv => exact ⟨_, _, hv, .upper h, rfl⟩
  | upper h => omega

/-- From an upper half it goes up. -/
theorem RestFrom.up {j k y : Nat} {n : α} (h : RestFrom i m a l mn x f op e j k y n) (hk : k < l)
    (hj : ¬ j % 2 = 0) : ∃ y', RestFrom i m a l mn x f op e (j / 2) (k + 1) y' n := by
  cases h with
  | top => omega
  | lower h hv => omega
  | @upper j k y n h => exact ⟨y, by rw [show (2 * j + 1) / 2 = j by omega]; exact h⟩

/-! ## Why it ends -/

/-- What a walk has left: what is after the node, or from the node on if it is not done
yet. The second part orders the steps that stay at one offset. -/
noncomputable def walkLeft (l j k : Nat) : Bool → Nat × Nat
  | false => (2 ^ (l + 1) - j * 2 ^ k, k)
  | true => (2 ^ (l + 1) - (j + 1) * 2 ^ k, l + 1 + (l - k))

theorem walkLeft_done {l j k : Nat} (h : InTree j k l) :
    Prod.Lex (· < ·) (· < ·) (walkLeft l j k true) (walkLeft l j k false) := by
  have h1 := Nat.mul_le_mul_right (2 ^ k) (Nat.succ_le_of_lt h.2)
  rw [← Nat.pow_add, show l - k + 1 + k = l + 1 by have := h.1; omega, Nat.succ_mul] at h1
  have := Nat.two_pow_pos k
  refine .left _ _ ?_
  rw [Nat.add_mul]; omega

theorem walkLeft_down {l j k : Nat} (hk : 0 < k) :
    Prod.Lex (· < ·) (· < ·) (walkLeft l (2 * j) (k - 1) false) (walkLeft l j k false) := by
  have e : 2 * j * 2 ^ (k - 1) = j * 2 ^ k := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm 2 j, Nat.mul_assoc, Nat.mul_comm 2]
  unfold walkLeft
  rw [e]
  exact .right _ (by omega)

theorem walkLeft_across {l j k : Nat} (hk : k < l) :
    Prod.Lex (· < ·) (· < ·) (walkLeft l (j + 1) k false) (walkLeft l j k true) :=
  .right _ (by omega)

theorem walkLeft_up {l j k : Nat} (hk : k < l) (hj : ¬ j % 2 = 0) :
    Prod.Lex (· < ·) (· < ·) (walkLeft l (j / 2) (k + 1) true) (walkLeft l j k true) := by
  have e : (j / 2 + 1) * 2 ^ (k + 1) = (j + 1) * 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc]; congr 1; omega
  unfold walkLeft
  rw [e]
  exact .right _ (by omega)

/-! ## The steps, on words -/

theorem toNat_even (j : UInt64) : j &&& 1 = 0 ↔ j.toNat % 2 = 0 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and]
  show j.toNat &&& 1 = 0 ↔ _
  rw [Nat.and_one_is_mod]

theorem InTree.across {j k l : UInt64} (h : InTree j.toNat k.toNat l.toNat) (hk : k < l)
    (hj : j &&& 1 = 0) : (j + 1).toNat = j.toNat + 1 ∧
      InTree (j + 1).toNat k.toNat l.toNat := by
  have hk' : k.toNat < l.toNat := hk
  have hj := (toNat_even j).mp hj
  have h2 := h.2
  rw [Nat.pow_succ] at h2
  have := j.toNat_lt
  have e : (j + 1).toNat = j.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  refine ⟨e, h.1, ?_⟩
  rw [e, Nat.pow_succ]; omega

/-- Some wholly free block of level `t` or more lies below a node with this word. -/
@[inline] def someRegion (w t : UInt64) : Bool := (w <<< 2) >>> (33 + t) ≠ 0

theorem someRegion_eq {w t : UInt64} (ht : t.toNat ≤ 30) :
    someRegion w t = true ↔ ∃ b, t.toNat ≤ b ∧ b ≤ 30 ∧ bit w (31 + b) = true := by
  have e : (33 + t).toNat = 33 + t.toNat := by rw [UInt64.toNat_add]; simp; omega
  unfold someRegion
  rw [decide_eq_true_eq, ne_zero_iff_bit]
  constructor
  · rintro ⟨b, hb, h⟩
    rw [bit_shr (by omega), e] at h
    rcases Nat.lt_or_ge (33 + t.toNat + b) 64 with hl | hl
    · rw [bit_shl (by decide) hl] at h
      simp only [UInt64.reduceToNat, Bool.and_eq_true] at h
      exact ⟨t.toNat + b, by omega, by omega, by
        rw [show 31 + (t.toNat + b) = 33 + t.toNat + b - 2 by omega]; exact h.2⟩
    · rw [bit_ge hl] at h; cases h
  · rintro ⟨b, h1, h2, h3⟩
    refine ⟨b - t.toNat, by omega, ?_⟩
    rw [bit_shr (by omega), e, bit_shl (by decide) (by omega)]
    simp only [UInt64.reduceToNat, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by
      rw [show 33 + t.toNat + (b - t.toNat) - 2 = 31 + b by omega]; exact h3⟩

end Cada.Core.BlockTree

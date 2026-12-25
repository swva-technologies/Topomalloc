-- SPDX-License-Identifier: MIT
import Cada.Core.Memory
import Cada.Core.NodeWord

/-!
# A tree in memory

A root of level `L` has `2 ^ (L + 1)` words, numbered as in a binary heap: its
top node is word 1, and the halves of node `i` are nodes `2 i` and `2 i + 1`.
`Holds m a i l t` says that the words below node `i`, of level `l`, are those of
the tree `t`, where `a` is the address of word 0. Words that are no node now are 0.

`Focus` names one node of a tree, and what is around it. It connects a node's
number, its offset and the specification's `Tree.update`.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree)

/-- Every word strictly below node `i` is 0. -/
def Blank (m : Mem) (a i l : Nat) : Prop :=
  ∀ d, 0 < d → d ≤ l → ∀ j, j / 2 ^ d = i → m.read (a + j) = 0

/-- Node `j` is node `i`, of level `l`, or below it. -/
def Under (i l j : Nat) : Prop := ∃ d ≤ l, j / 2 ^ d = i

/-- The words from node `i` down are those of a tree. -/
def Holds (m : Mem) (a : Nat) : (i l : Nat) → Tree → Prop
  | i, l, .free => m.read (a + i) = nodeWord l .free ∧ Blank m a i l
  | i, l, .live => m.read (a + i) = nodeWord l .live ∧ Blank m a i l
  | i, l, .node x y => m.read (a + i) = nodeWord l (.node x y) ∧ 0 < l ∧
      Holds m a (2 * i) (l - 1) x ∧ Holds m a (2 * i + 1) (l - 1) y

theorem Holds.top {m : Mem} {a i l : Nat} {t : Tree} (h : Holds m a i l t) :
    m.read (a + i) = nodeWord l t := by
  cases t <;> exact h.1

theorem Holds.fits {m : Mem} {a : Nat} {t : Tree} :
    ∀ {i l : Nat}, Holds m a i l t → t.WellFormed 0 l := by
  induction t with
  | free => intros; exact Nat.zero_le _
  | live => intros; exact Nat.zero_le _
  | node x y hx hy => intro i l h; exact ⟨h.2.1, hx h.2.2.1, hy h.2.2.2⟩

theorem div_two_pow_succ (j d : Nat) : j / 2 ^ (d + 1) = j / 2 ^ d / 2 := by
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul]

theorem Under.self (i l : Nat) : Under i l i := ⟨0, Nat.zero_le _, by simp⟩

theorem Under.half {i l j : Nat} (h : Under (2 * i) l j ∨ Under (2 * i + 1) l j) :
    Under i (l + 1) j := by
  rcases h with ⟨d, hd, e⟩ | ⟨d, hd, e⟩ <;>
    exact ⟨d + 1, by omega, by rw [div_two_pow_succ, e]; omega⟩

theorem div_two_pow_le (j d e : Nat) (h : d ≤ e) : j / 2 ^ e ≤ j / 2 ^ d :=
  Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) h) (Nat.two_pow_pos _)

theorem Under.ge {i l j : Nat} (h : Under i l j) : i ≤ j := by
  obtain ⟨d, _, rfl⟩ := h; exact Nat.div_le_self ..

/-- Nodes below one half are not below the other. -/
theorem Under.disjoint {i l j : Nat} (hi : 0 < i) (h1 : Under (2 * i) l j)
    (h2 : Under (2 * i + 1) l j) : False := by
  obtain ⟨d, _, e⟩ := h1
  obtain ⟨d', _, e'⟩ := h2
  rcases Nat.lt_trichotomy d d' with h | h | h
  · have := div_two_pow_le j (d + 1) d' h
    rw [div_two_pow_succ, e] at this; omega
  · subst h; omega
  · have := div_two_pow_le j (d' + 1) d h
    rw [div_two_pow_succ, e'] at this; omega

theorem Under.not_half {i l : Nat} (hi : 0 < i) :
    ¬ Under (2 * i) l i ∧ ¬ Under (2 * i + 1) l i :=
  ⟨fun h => by have := h.ge; omega, fun h => by have := h.ge; omega⟩

/-- Only the words from node `i` down matter. -/
theorem Holds.frame {m m' : Mem} {a : Nat} {t : Tree} : ∀ {i l : Nat}, Holds m a i l t →
    (∀ j, Under i l j → m'.read (a + j) = m.read (a + j)) → Holds m' a i l t := by
  induction t with
  | free | live =>
    intro i l h hr
    exact ⟨by rw [hr i (.self ..)]; exact h.1, fun d h0 hd j e => by
      rw [hr j ⟨d, hd, e⟩]; exact h.2 d h0 hd j e⟩
  | node x y hx hy =>
    intro i l h hr
    obtain ⟨h1, h2, h3, h4⟩ := h
    have e : l = l - 1 + 1 := by omega
    exact ⟨by rw [hr i (.self ..)]; exact h1, h2,
      hx h3 fun j hj => hr j (by rw [e]; exact .half (.inl hj)),
      hy h4 fun j hj => hr j (by rw [e]; exact .half (.inr hj))⟩

/-- The tree in memory. -/
noncomputable def treeAt (m : Mem) (a : Nat) : (l i : Nat) → Tree
  | 0, i => if (tag (m.read (a + i))).toNat = 2 then .live else .free
  | l + 1, i =>
    if (tag (m.read (a + i))).toNat = 3 then
      .node (treeAt m a l (2 * i)) (treeAt m a l (2 * i + 1))
    else if (tag (m.read (a + i))).toNat = 2 then .live else .free

theorem Holds.treeAt_eq {m : Mem} {a : Nat} {t : Tree} : ∀ {i l : Nat}, l ≤ 30 →
    Holds m a i l t → treeAt m a l i = t := by
  induction t with
  | free | live =>
    intro i l hl h
    cases l <;> simp [treeAt, h.top, tag_nodeWord hl, treeTag]
  | node x y hx hy =>
    intro i l hl h
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by have := h.2.1; omega⟩
    have h1 := hx (by omega) h.2.2.1
    have h2 := hy (by omega) h.2.2.2
    rw [Nat.add_sub_cancel] at h1 h2
    simp [treeAt, h.top, tag_nodeWord hl, treeTag, h1, h2]

/-! ## One node of a tree -/

/-- `Focus m i l x t j k y s c`: in the tree `t` of node `i`, level `l` and offset
`x`, node `j` has level `k`, offset `y` and tree `s`, and `c` puts another tree
in its place. `m` is the smallest order. -/
inductive Focus (m : Nat) : Nat → Nat → Nat → Tree → Nat → Nat → Nat → Tree → (Tree → Tree) → Prop
  /-- The node itself. -/
  | here (i l x t) : Focus m i l x t i l x t id
  /-- In the lower half. -/
  | lower {i l x a j k y s c} (b) (h : Focus m (2 * i) l x a j k y s c) :
    Focus m i (l + 1) x (.node a b) j k y s (fun v => .node (c v) b)
  /-- In the upper half. -/
  | upper {i l x b j k y s c} (a) (h : Focus m (2 * i + 1) l (x + 2 ^ (l + m)) b j k y s c) :
    Focus m i (l + 1) x (.node a b) j k y s (fun v => .node a (c v))

variable {m₀ : Nat}

theorem Focus.eq {i l x t j k y s c} (h : Focus m₀ i l x t j k y s c) : t = c s := by
  induction h with
  | here => rfl
  | lower b h ih => simp [← ih]
  | upper a h ih => simp [← ih]

theorem Focus.level {i l x t j k y s c} (h : Focus m₀ i l x t j k y s c) : k ≤ l := by
  induction h with
  | here => exact Nat.le_refl _
  | lower _ _ ih => omega
  | upper _ _ ih => omega

/-- The offset of a node, from its number. -/
theorem Focus.place {i l x t j k y s c} (h : Focus m₀ i l x t j k y s c) :
    ∃ n < 2 ^ (l - k), j = i * 2 ^ (l - k) + n ∧ y = x + n * 2 ^ (k + m₀) := by
  induction h with
  | here => exact ⟨0, by simp, by simp, by simp⟩
  | @lower i l x a j k y s c b h ih =>
    obtain ⟨n, h1, h2, h3⟩ := ih
    have := h.level
    have e : l + 1 - k = l - k + 1 := by omega
    refine ⟨n, by rw [e, Nat.pow_succ]; omega, ?_, h3⟩
    rw [h2, e, Nat.pow_succ, Nat.mul_comm 2 i, Nat.mul_assoc, Nat.mul_comm 2]
  | @upper i l x b j k y s c a h ih =>
    obtain ⟨n, h1, h2, h3⟩ := ih
    have := h.level
    have e : l + 1 - k = l - k + 1 := by omega
    refine ⟨2 ^ (l - k) + n, by rw [e, Nat.pow_succ]; omega, ?_, ?_⟩
    · rw [h2, e, Nat.pow_succ, Nat.add_mul, Nat.mul_comm 2 i, Nat.mul_assoc, Nat.mul_comm 2]; omega
    · rw [h3, Nat.add_mul, ← Nat.pow_add, show l - k + (k + m₀) = l + m₀ by omega]; omega

theorem Focus.index {i l x t j k y s c} (h : Focus m₀ i l x t j k y s c) :
    j / 2 ^ (l - k) = i := by
  obtain ⟨n, h1, h2, _⟩ := h.place
  rw [h2, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt h1]; rfl

theorem Focus.range {i l x t j k y s c} (h : Focus m₀ i l x t j k y s c) :
    x ≤ y ∧ y + 2 ^ (k + m₀) ≤ x + 2 ^ (l + m₀) := by
  obtain ⟨n, h1, _, h3⟩ := h.place
  have := h.level
  have e : 2 ^ (l + m₀) = 2 ^ (l - k) * 2 ^ (k + m₀) := by rw [← Nat.pow_add]; congr 1; omega
  have h4 := Nat.mul_le_mul_right (2 ^ (k + m₀)) (Nat.succ_le_of_lt h1)
  rw [Nat.succ_mul] at h4
  omega

theorem Focus.holds {m : Mem} {a : Nat} {i l x t j k y s c} (h : Focus m₀ i l x t j k y s c)
    (hm : Holds m a i l t) : Holds m a j k s := by
  induction h with
  | here => exact hm
  | lower b h ih => exact ih hm.2.2.1
  | upper a h ih => exact ih hm.2.2.2

/-- The specification's update at the node. -/
theorem Focus.update {i l x t j k y s c} (h : Focus m₀ i l x t j k y s c)
    (f : Tree → Option Tree) : t.update ⟨y, k + m₀⟩ f x (l + m₀) = (f s).map c := by
  induction h with
  | here => unfold Tree.update; simp
  | @lower i l x a j k y s c b h ih =>
    have := h.level; have := h.range; have := Nat.two_pow_pos (k + m₀)
    have e : l + 1 + m₀ - 1 = l + m₀ := by omega
    unfold Tree.update
    rw [ite_eq_right (by simp; omega)]
    simp only [e]
    rw [ite_eq_left (by omega), ih, Option.map_map]; rfl
  | @upper i l x b j k y s c a h ih =>
    have := h.level; have := h.range
    have e : l + 1 + m₀ - 1 = l + m₀ := by omega
    unfold Tree.update
    rw [ite_eq_right (by simp; omega)]
    simp only [e]
    rw [ite_eq_right (by omega), ih, Option.map_map]; rfl

/-- Where the specification updates a tree, there is a node. -/
theorem Focus.of_update {f : Tree → Option Tree} {b : Block} (t : Tree) :
    ∀ {i l x : Nat} {t' : Tree}, t.WellFormed m₀ (l + m₀) → t.update b f x (l + m₀) = some t' →
    ∃ j k s c, k + m₀ = b.order ∧ Focus m₀ i l x t j k b.offset s c := by
  induction t with
  | free | live =>
    intro i l x t' _ h
    unfold Tree.update at h
    split at h
    next e => obtain ⟨rfl, e⟩ := e; exact ⟨_, _, _, _, e, .here ..⟩
    next => simp at h
  | node u v hu hv =>
    intro i l x t' hw h
    unfold Tree.update at h
    split at h
    next e => obtain ⟨rfl, e⟩ := e; exact ⟨_, _, _, _, e, .here ..⟩
    next =>
      obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by have := hw.1; omega⟩
      have e : n + 1 + m₀ - 1 = n + m₀ := by omega
      obtain ⟨_, w1, w2⟩ := hw
      simp only [e] at h w1 w2
      split at h
      · obtain ⟨r, hr, _⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨j, k, s, c, h1, h2⟩ := hu w1 hr
        exact ⟨j, k, s, _, h1, h2.lower v⟩
      · obtain ⟨r, hr, _⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨j, k, s, c, h1, h2⟩ := hv w2 hr
        exact ⟨j, k, s, _, h1, h2.upper u⟩

/-- A word that is not 0 is a node. -/
theorem Focus.of_word {m : Mem} {a : Nat} (t : Tree) : ∀ {i l x j k : Nat}, Holds m a i l t →
    k ≤ l → j / 2 ^ (l - k) = i → m.read (a + j) ≠ 0 →
    ∃ y s c, Focus m₀ i l x t j k y s c := by
  induction t with
  | free | live =>
    intro i l x j k hm hk hj hne
    rcases Nat.lt_or_ge k l with h | h
    · exact absurd (hm.2 (l - k) (by omega) (by omega) j hj) hne
    · obtain rfl : k = l := by omega
      rw [Nat.sub_self, Nat.pow_zero, Nat.div_one] at hj
      subst hj; exact ⟨_, _, _, .here ..⟩
  | node u v hu hv =>
    intro i l x j k hm hk hj hne
    rcases Nat.lt_or_ge k l with h | h
    · obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
      rw [show n + 1 - k = n - k + 1 by omega, div_two_pow_succ] at hj
      obtain ⟨_, _, h3, h4⟩ := hm
      rw [Nat.add_sub_cancel] at h3 h4
      rcases Nat.mod_two_eq_zero_or_one (j / 2 ^ (n - k)) with e | e
      · obtain ⟨y, s, c, h⟩ := hu (l := n) (k := k) (j := j) (x := x) h3 (by omega) (by omega) hne
        exact ⟨y, s, _, h.lower v⟩
      · obtain ⟨y, s, c, h⟩ := hv (l := n) (k := k) (j := j) (x := x + 2 ^ (n + m₀)) h4 (by omega) (by omega) hne
        exact ⟨y, s, _, h.upper u⟩
    · obtain rfl : k = l := by omega
      rw [Nat.sub_self, Nat.pow_zero, Nat.div_one] at hj
      subst hj; exact ⟨_, _, _, .here ..⟩

/-- A node that is not the top is half of another. -/
theorem Focus.parent {i l x t j k y s c} (h : Focus m₀ i l x t j k y s c) (hk : k < l) :
    ∃ y' u v c', Focus m₀ i l x t (j / 2) (k + 1) y' (.node u v) c' ∧
      (j = 2 * (j / 2) ∧ s = u ∧ c = (fun w => c' (.node w v)) ∨
        j = 2 * (j / 2) + 1 ∧ s = v ∧ c = (fun w => c' (.node u w))) := by
  induction h with
  | here => omega
  | @lower i l x a j k y s c b h ih =>
    rcases Nat.lt_or_ge k l with h' | h'
    · obtain ⟨y', u, v, c', h1, h2⟩ := ih h'
      refine ⟨y', u, v, _, h1.lower b, ?_⟩
      rcases h2 with ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩
      · exact .inl ⟨e1, e2, rfl⟩
      · exact .inr ⟨e1, e2, rfl⟩
    · cases h with
      | here =>
        refine ⟨x, a, b, id, ?_, .inl ⟨by omega, rfl, rfl⟩⟩
        rw [show 2 * i / 2 = i by omega]; exact .here ..
      | lower _ h => have := h.level; omega
      | upper _ h => have := h.level; omega
  | @upper i l x b j k y s c a h ih =>
    rcases Nat.lt_or_ge k l with h' | h'
    · obtain ⟨y', u, v, c', h1, h2⟩ := ih h'
      refine ⟨y', u, v, _, h1.upper a, ?_⟩
      rcases h2 with ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩
      · exact .inl ⟨e1, e2, rfl⟩
      · exact .inr ⟨e1, e2, rfl⟩
    · cases h with
      | here =>
        refine ⟨x, a, b, id, ?_, .inr ⟨by omega, rfl, rfl⟩⟩
        rw [show (2 * i + 1) / 2 = i by omega]; exact .here ..
      | lower _ h => have := h.level; omega
      | upper _ h => have := h.level; omega

end Cada.Core.BlockTree

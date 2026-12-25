-- SPDX-License-Identifier: MIT
import Cada.Core.TreeShape

/-!
# Changing one node of a tree in memory

`edit` makes one step's change to the words of a node and its halves, and
`refresh` brings the words above it up to date. `apply_edit` and `refresh_spec`
say that together they do to the tree what the specification's step does.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree Step)

theorem Under.lt {l i : Nat} (h : Under 1 l i) : 1 ≤ i ∧ i < 2 ^ (l + 1) := by
  obtain ⟨d, hd, e⟩ := h
  have h1 := Nat.two_pow_pos d
  have h2 : i < 2 * 2 ^ d := by
    have := Nat.lt_mul_div_succ i h1; rw [e] at this; omega
  have h3 : 2 ^ d ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hd
  refine ⟨?_, by rw [Nat.pow_succ]; omega⟩
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp at e
  · exact h

/-- Nodes below a node of the tree are in the tree. -/
theorem Under.trans {l i j k : Nat} (hk : k ≤ l) (hj : j / 2 ^ (l - k) = 1) (h : Under j k i) :
    Under 1 l i := by
  obtain ⟨d, hd, e⟩ := h
  refine ⟨d + (l - k), by omega, ?_⟩
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, e, hj]

/-- Two memories that differ only from node `j` down. -/
def OnlyBelow (m m' : Mem) (a j k : Nat) : Prop :=
  m'.size = m.size ∧ ∀ q, (∀ i, Under j k i → q ≠ a + i) → m'.read q = m.read q

/-- The words of a tree fit in memory and in the range of a word. -/
structure Room (m : Mem) (a l : Nat) : Prop where
  /-- In memory. -/
  size : a + 2 ^ (l + 1) ≤ m.size
  /-- In the range of a word. -/
  word : a + 2 ^ (l + 1) ≤ 2 ^ 64
  /-- A root has at most 31 levels. -/
  level : l ≤ 30

/-- Node `j` of level `k` is in a tree of level `l`. -/
def InTree (j k l : Nat) : Prop := k ≤ l ∧ j < 2 ^ (l - k + 1)

theorem InTree.halves {j k l : Nat} (h : InTree j k l) (hk : 0 < k) :
    InTree (2 * j) (k - 1) l ∧ InTree (2 * j + 1) (k - 1) l := by
  obtain ⟨h1, h2⟩ := h
  have e : l - (k - 1) + 1 = l - k + 1 + 1 := by omega
  unfold InTree
  rw [e, Nat.pow_succ]; omega

theorem InTree.lt {j k l : Nat} (h : InTree j k l) : j < 2 ^ (l + 1) :=
  Nat.lt_of_lt_of_le h.2 (Nat.pow_le_pow_right (by decide) (by omega))

theorem Focus.inTree {m₀ l x t j k y s c} (h : Focus m₀ 1 l x t j k y s c) : InTree j k l := by
  obtain ⟨n, h1, h2, _⟩ := h.place
  exact ⟨h.level, by rw [Nat.pow_succ]; omega⟩

/-- Address of node `j`. -/
theorem Room.addr {m : Mem} {a l : Nat} (h : Room m a l) {A J : UInt64} {j : Nat}
    (ha : A.toNat = a) (hJ : J.toNat = j) (hj : j < 2 ^ (l + 1)) :
    (A + J).toNat = a + j ∧ a + j < m.size := by
  have := h.size; have := h.word
  exact ⟨by rw [UInt64.toNat_add]; omega, by omega⟩

theorem toNat_double {j : UInt64} (h : j.toNat < 2 ^ 32) :
    (j + j).toNat = 2 * j.toNat ∧ (j + j + 1).toNat = 2 * j.toNat + 1 := by
  have : (j + j).toNat = 2 * j.toNat := by rw [UInt64.toNat_add]; omega
  exact ⟨this, by rw [UInt64.toNat_add, this]; simp; omega⟩

theorem InTree.small {j k l : Nat} (h : InTree j k l) (hl : l ≤ 30) : j < 2 ^ 31 :=
  Nat.lt_of_lt_of_le h.lt (Nat.pow_le_pow_right (by decide) (by omega))

/-! ## The words above a node -/

theorem InTree.up {j k l : UInt64} (h : InTree j.toNat k.toNat l.toNat) (hk : k < l) :
    (k + 1).toNat = k.toNat + 1 ∧ (j >>> (1 : UInt64)).toNat = j.toNat / 2 ∧
      InTree (j.toNat / 2) (k.toNat + 1) l.toNat := by
  have hk' : k.toNat < l.toNat := hk
  have := l.toNat_lt
  refine ⟨by rw [UInt64.toNat_add]; simp; omega, by simp [Nat.shiftRight_eq_div_pow], hk', ?_⟩
  have h2 := h.2
  rw [Nat.pow_succ] at h2
  rw [show l.toNat - (k.toNat + 1) + 1 = l.toNat - k.toNat by omega]; omega

/-- Computes the word of every node above `j` again, from the bottom up. -/
def refresh (m : Mem) (a j k l : UInt64) (h : Room m a.toNat l.toNat)
    (hj : InTree j.toNat k.toNat l.toNat) : Mem :=
  if hk : k < l then
    have hu := hj.up hk
    have hp : (j >>> (1 : UInt64)).toNat < 2 ^ 32 := by have := hu.2.2.small h.level; omega
    have hh := hu.2.2.halves (by omega)
    have h0 := (h.addr rfl hu.2.1 hu.2.2.lt)
    have h1 := (h.addr rfl ((toNat_double hp).1.trans (by rw [hu.2.1])) hh.1.lt)
    have h2 := (h.addr rfl ((toNat_double hp).2.trans (by rw [hu.2.1])) hh.2.lt)
    refresh
      (m.set (a + j >>> (1 : UInt64))
        (join (m.get (a + (j >>> (1 : UInt64) + j >>> (1 : UInt64))) (by omega))
          (m.get (a + (j >>> (1 : UInt64) + j >>> (1 : UInt64) + 1)) (by omega)) (k + 1))
        (by omega))
      a (j >>> (1 : UInt64)) (k + 1) l ⟨by rw [Mem.size_set]; exact h.size, h.word, h.level⟩
      (by rw [hu.1, hu.2.1]; exact hu.2.2)
  else m
termination_by l.toNat - k.toNat
decreasing_by
  have hk' : k.toNat < l.toNat := hk
  rw [(hj.up hk).1]; omega

@[simp] theorem refresh_size (m : Mem) (a j k l : UInt64) (h : Room m a.toNat l.toNat)
    (hj : InTree j.toNat k.toNat l.toNat) : (refresh m a j k l h hj).size = m.size := by
  induction m, j, k, h, hj using refresh.induct (a := a) (l := l) with
  | case1 m j k h hj hk _ _ _ _ _ _ ih => rw [refresh, dite_eq_left hk, ih, Mem.size_set]
  | case2 m j k h hj hk => rw [refresh, dite_eq_right hk]

/-- `refresh` finishes the replacement of a node's tree. -/
theorem refresh_spec {m₀ x : Nat} {t : Tree} {m0 : Mem} (m : Mem) (a j k l : UInt64)
    (h : Room m a.toNat l.toNat) (hj : InTree j.toNat k.toNat l.toNat)
    (hm : Holds m0 a.toNat 1 l.toNat t) : ∀ {y s s' c},
    Focus m₀ 1 l.toNat x t j.toNat k.toNat y s c → OnlyBelow m0 m a.toNat j.toNat k.toNat →
    Holds m a.toNat j.toNat k.toNat s' →
    Holds (refresh m a j k l h hj) a.toNat 1 l.toNat (c s') ∧
      OnlyBelow m0 (refresh m a j k l h hj) a.toNat 1 l.toNat := by
  induction m, j, k, h, hj using refresh.induct (a := a) (l := l) with
  | case1 m j k h hj hk hu hp hh h0 h1 h2 ih =>
    intro y s s' c hf ho hs
    have hk' : k.toNat < l.toNat := hk
    obtain ⟨y', u, v, c', hf', hc⟩ := hf.parent hk'
    rw [refresh, dite_eq_left hk]
    have hpar := hf'.holds hm
    obtain ⟨-, -, hu1, hv1⟩ := hpar
    rw [Nat.add_sub_cancel] at hu1 hv1
    have hpos : 0 < j.toNat / 2 := by
      have := hf'.index
      rcases Nat.eq_zero_or_pos (j.toNat / 2) with e | e
      · rw [e] at this; simp at this
      · exact e
    have ek : UInt64.ofNat (k.toNat + 1) = k + 1 := by
      apply UInt64.toNat_inj.mp; rw [hu.1]; simp; have := h.level; omega
    -- the two halves as they are now
    have key : ∃ u' v', c s' = c' (.node u' v') ∧ Holds m a.toNat (2 * (j.toNat / 2)) k.toNat u' ∧
        Holds m a.toNat (2 * (j.toNat / 2) + 1) k.toNat v' := by
      rcases hc with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · refine ⟨s', v, rfl, by rw [← e]; exact hs, hv1.frame fun i hi => ho.2 _ fun i' hi' => ?_⟩
        intro e'
        obtain rfl : i = i' := by omega
        rw [e] at hi'; exact Under.disjoint hpos hi' hi
      · refine ⟨u, s', rfl, hu1.frame fun i hi => ho.2 _ fun i' hi' => ?_, by rw [← e]; exact hs⟩
        intro e'
        obtain rfl : i = i' := by omega
        rw [e] at hi'; exact Under.disjoint hpos hi hi'
    obtain ⟨u', v', ec, hu', hv'⟩ := key
    rw [ec]
    have rd : ∀ q, (m.set (a + j >>> (1 : UInt64))
        (join (m.get (a + (j >>> (1 : UInt64) + j >>> (1 : UInt64))) (by omega))
          (m.get (a + (j >>> (1 : UInt64) + j >>> (1 : UInt64) + 1)) (by omega)) (k + 1))
        (by omega)).read q
        = if q = a.toNat + j.toNat / 2 then nodeWord (k.toNat + 1) (.node u' v') else m.read q := by
      intro q
      rw [Mem.read_set, h0.1, Mem.get_eq, Mem.get_eq, h1.1, h2.1, hu'.top, hv'.top, nodeWord, ek]
      rfl
    have hf'' := hf'
    rw [← hu.1, ← hu.2.1] at hf''
    refine ih hf'' ?_ ?_
    · refine ⟨by rw [Mem.size_set]; exact ho.1, fun q hq => ?_⟩
      rw [hu.1, hu.2.1] at hq
      rw [rd, ite_eq_right (hq _ (.self ..))]
      refine ho.2 q fun i hi => hq i (.half ?_)
      rcases hc with ⟨e, _⟩ | ⟨e, _⟩
      · exact .inl (by rw [← e]; exact hi)
      · exact .inr (by rw [← e]; exact hi)
    · rw [hu.1, hu.2.1]
      refine ⟨by rw [rd, ite_eq_left rfl], by omega, ?_, ?_⟩
      · rw [Nat.add_sub_cancel]
        refine hu'.frame fun i hi => ?_
        rw [rd, ite_eq_right]; intro e
        obtain rfl : i = j.toNat / 2 := by omega
        exact (Under.not_half hpos).1 hi
      · rw [Nat.add_sub_cancel]
        refine hv'.frame fun i hi => ?_
        rw [rd, ite_eq_right]; intro e
        obtain rfl : i = j.toNat / 2 := by omega
        exact (Under.not_half hpos).2 hi
  | case2 m j k h hj hk =>
    intro y s s' c hf ho hs
    have hk' : ¬ k.toNat < l.toNat := hk
    have hl := hf.level
    have ek : k.toNat = l.toNat := by omega
    rw [refresh, dite_eq_right hk]
    have ej := hf.index
    rw [ek, Nat.sub_self, Nat.pow_zero, Nat.div_one] at ej
    rw [ek, ej] at hs ho hf
    generalize l.toNat = n at hf hs ho
    cases hf with
    | here => exact ⟨hs, ho⟩
    | lower _ h => have := h.level; omega
    | upper _ h => have := h.level; omega

/-! ## The change itself -/

/-- The step a kind's number names. -/
noncomputable def stepOf (kind : UInt64) (b : Block) : Step :=
  if kind = 0 then .take b else if kind = 1 then .split b else if kind = 2 then .merge b
  else .release b

theorem InTree.halfAddrs {m : Mem} {a j k l : UInt64} (h : Room m a.toNat l.toNat)
    (hj : InTree j.toNat k.toNat l.toNat) (hk : k ≠ 0) :
    ((a + (j + j)).toNat = a.toNat + 2 * j.toNat ∧ a.toNat + 2 * j.toNat < m.size) ∧
    ((a + (j + j + 1)).toNat = a.toNat + (2 * j.toNat + 1) ∧
      a.toNat + (2 * j.toNat + 1) < m.size) := by
  have h0 : 0 < k.toNat := by
    rcases Nat.eq_zero_or_pos k.toNat with e | e
    · exact absurd (UInt64.toNat_inj.mp (by simpa using e)) hk
    · exact e
  have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
  have hh := hj.halves h0
  exact ⟨h.addr rfl (toNat_double hp).1 hh.1.lt, h.addr rfl (toNat_double hp).2 hh.2.lt⟩

/-- Whether node `j` is what this kind of step needs. -/
@[inline] def fits (m : Mem) (a j k l kind : UInt64) (h : Room m a.toNat l.toNat)
    (hj : InTree j.toNat k.toNat l.toNat) : Bool :=
  have h0 := h.addr rfl rfl hj.lt
  let t := tag (m.get (a + j) (by omega))
  if kind = 0 then t = 1
  else if kind = 1 then t = 1 && k ≠ 0
  else if kind = 2 then
    if hk : k = 0 then false
    else
      have hh := hj.halfAddrs h hk
      t = 3 && (tag (m.get (a + (j + j)) (by omega)) = 1 &&
        tag (m.get (a + (j + j + 1)) (by omega)) = 1)
  else t = 2

/-- Makes the change to node `j` and its halves. -/
@[inline] def edit (m : Mem) (a j k l kind : UInt64) (h : Room m a.toNat l.toNat)
    (hj : InTree j.toNat k.toNat l.toNat) : Mem :=
  have h0 := h.addr rfl rfl hj.lt
  if kind = 0 then m.set (a + j) 0x8000000000000000 (by omega)
  else if hk : k = 0 then m.set (a + j) (freeWord k) (by omega)
  else
    have hh := hj.halfAddrs h hk
    if kind = 1 then
      let w := freeWord (k - 1)
      ((m.set (a + (j + j)) w (by omega)).set (a + (j + j + 1)) w (by simp; omega)).set
        (a + j) (join w w k) (by simp; omega)
    else if kind = 2 then
      ((m.set (a + (j + j)) 0 (by omega)).set (a + (j + j + 1)) 0 (by simp; omega)).set
        (a + j) (freeWord k) (by simp; omega)
    else m.set (a + j) (freeWord k) (by omega)

@[simp] theorem edit_size (m : Mem) (a j k l kind : UInt64) (h : Room m a.toNat l.toNat)
    (hj : InTree j.toNat k.toNat l.toNat) : (edit m a j k l kind h hj).size = m.size := by
  unfold edit
  repeat' split
  all_goals simp

theorem tag_eq {l : Nat} (hl : l ≤ 30) (t : Tree) (n : UInt64) :
    tag (nodeWord l t) = n ↔ treeTag t = n.toNat := by
  rw [← UInt64.toNat_inj, tag_nodeWord hl]

theorem edit_spec {m₀ : Nat} {s : Tree} {b : Block} (m : Mem) (a j k l kind : UInt64)
    (h : Room m a.toNat l.toNat) (hj : InTree j.toNat k.toNat l.toNat) (hj0 : 0 < j.toNat)
    (hb : b.order = k.toNat + m₀) (hs : Holds m a.toNat j.toNat k.toNat s) :
    match (stepOf kind b).apply m₀ s with
    | none => fits m a j k l kind h hj = false
    | some s' => fits m a j k l kind h hj = true ∧
      Holds (edit m a j k l kind h hj) a.toNat j.toNat k.toNat s' ∧
      OnlyBelow m (edit m a j k l kind h hj) a.toNat j.toNat k.toNat := by
  have h0 := h.addr rfl rfl hj.lt
  have hl : k.toNat ≤ 30 := Nat.le_trans hj.1 h.level
  have hw := hs.top
  have ek : UInt64.ofNat k.toNat = k := by simp
  -- one word written over a leaf
  have leaf : ∀ (s s' : Tree) (w : UInt64), Holds m a.toNat j.toNat k.toNat s →
      (s = .free ∨ s = .live) → (s' = .free ∨ s' = .live) → w = nodeWord k.toNat s' →
      Holds (m.set (a + j) w (by omega)) a.toNat j.toNat k.toNat s' ∧
      OnlyBelow m (m.set (a + j) w (by omega)) a.toNat j.toNat k.toNat := by
    intro s s' w hs hc hc' hw
    have hbl : Blank m a.toNat j.toNat k.toNat := by
      rcases hc with rfl | rfl <;> exact hs.2
    have hb' : Blank (m.set (a + j) w (by omega)) a.toNat j.toNat k.toNat := by
      intro d hd0 hd i hi
      rw [Mem.read_set, h0.1, ite_eq_right, hbl d hd0 hd i hi]
      intro e
      obtain rfl : i = j.toNat := by omega
      have := Nat.div_lt_self hj0 (Nat.one_lt_two_pow (by omega : d ≠ 0)); omega
    refine ⟨?_, by simp, fun q hq => by rw [Mem.read_set, h0.1, ite_eq_right (hq _ (.self ..))]⟩
    rcases hc' with rfl | rfl <;> exact ⟨by rw [Mem.read_set, h0.1, ite_eq_left rfl, hw], hb'⟩
  have n10 : ¬ (1 : UInt64) = 0 := by decide
  have n20 : ¬ (2 : UInt64) = 0 := by decide
  have n21 : ¬ (2 : UInt64) = 1 := by decide
  unfold stepOf
  by_cases k0 : kind = 0
  · simp only [k0, ite_true, fits, edit, Mem.get_eq, h0.1, hw, tag_eq hl]
    cases s with
    | free => exact ⟨rfl, leaf _ .live _ hs (.inl rfl) (.inr rfl) rfl⟩
    | live => rfl
    | node u v => rfl
  by_cases k1 : kind = 1
  · simp only [k1, n10, ite_true, ite_false, fits, edit, Mem.get_eq, h0.1, hw, tag_eq hl]
    cases s with
    | free =>
      simp only [Step.apply]
      by_cases hk : k = 0
      · rw [ite_eq_right (by rw [hk] at hb; simp at hb; omega)]; simp [hk]
      · have hk0 : 0 < k.toNat := by
          rcases Nat.eq_zero_or_pos k.toNat with e | e
          · exact absurd (UInt64.toNat_inj.mp (by simpa using e)) hk
          · exact e
        have hh := hj.halfAddrs h hk
        have ek1 : (k - 1).toNat = k.toNat - 1 := by
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; rfl
        have ew : freeWord (k - 1) = nodeWord (k.toNat - 1) .free := by
          rw [nodeWord, ← ek1]; simp
        rw [ite_eq_left (by omega)]
        simp only [hk, dite_eq_right, not_false_eq_true]
        refine ⟨by simp [treeTag, hk], ⟨?_, hk0, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, by simp, fun q hq => ?_⟩
        · simp only [Mem.read_set, h0.1, ite_eq_left, nodeWord, ek]; rw [← ek1]; simp
        · simp only [Mem.read_set, h0.1, hh.1.1, hh.2.1]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left trivial, ew]
        · intro d hd0 hd i hi
          have hu : Under j.toNat k.toNat i := ⟨d + 1, by omega, by rw [div_two_pow_succ, hi]; omega⟩
          have hn : i ≠ j.toNat ∧ i ≠ 2 * j.toNat ∧ i ≠ 2 * j.toNat + 1 := by
            have := Nat.div_lt_self (n := i) (by
              rcases Nat.eq_zero_or_pos i with rfl | e
              · simp at hi; omega
              · exact e) (Nat.one_lt_two_pow (by omega : d ≠ 0))
            have : 2 * (i / 2 ^ d) ≤ i := by
              have := Nat.div_mul_le_self i (2 ^ d)
              have h2 : 2 ≤ 2 ^ d := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) hd0
              have := Nat.mul_le_mul_left (i / 2 ^ d) h2
              omega
            omega
          simp only [Mem.read_set, h0.1, hh.1.1, hh.2.1]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          exact hs.2 (d + 1) (by omega) (by omega) i (by rw [div_two_pow_succ, hi]; omega)
        · simp only [Mem.read_set, h0.1, hh.1.1, hh.2.1]
          rw [ite_eq_right (by omega), ite_eq_left trivial, ew]
        · intro d hd0 hd i hi
          have hn : i ≠ j.toNat ∧ i ≠ 2 * j.toNat ∧ i ≠ 2 * j.toNat + 1 := by
            have : 2 * (i / 2 ^ d) ≤ i := by
              have := Nat.div_mul_le_self i (2 ^ d)
              have h2 : 2 ≤ 2 ^ d := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) hd0
              have := Nat.mul_le_mul_left (i / 2 ^ d) h2
              omega
            omega
          simp only [Mem.read_set, h0.1, hh.1.1, hh.2.1]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          exact hs.2 (d + 1) (by omega) (by omega) i (by rw [div_two_pow_succ, hi]; omega)
        · have h1 := hq _ (.self ..)
          have h2 := hq (2 * j.toNat) ⟨1, by omega, by omega⟩
          have h3 := hq (2 * j.toNat + 1) ⟨1, by omega, by omega⟩
          simp only [Mem.read_set, h0.1, hh.1.1, hh.2.1]
          rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega)]
    | live => simp [Step.apply, treeTag]
    | node u v => simp [Step.apply, treeTag]
  by_cases k2 : kind = 2
  · simp only [k2, n20, n21, ite_true, ite_false, fits, edit, Mem.get_eq, h0.1, hw, tag_eq hl]
    cases s with
    | free => by_cases hk : k = 0 <;> simp [Step.apply, treeTag, hk]
    | live => by_cases hk : k = 0 <;> simp [Step.apply, treeTag, hk]
    | node u v =>
      obtain ⟨-, hk0, hu, hv⟩ := hs
      have hk : k ≠ 0 := by rintro rfl; simp at hk0
      have hh := hj.halfAddrs h hk
      have hl' : k.toNat - 1 ≤ 30 := by omega
      simp only [hk, dite_eq_right, not_false_eq_true, hh.1.1, hh.2.1, hu.top, hv.top, tag_eq hl']
      cases u with
      | live => simp [Step.apply, treeTag]
      | node _ _ => simp [Step.apply, treeTag]
      | free =>
        cases v with
        | live => simp [Step.apply, treeTag]
        | node _ _ => simp [Step.apply, treeTag]
        | free =>
          refine ⟨by simp [treeTag], ⟨?_, ?_⟩, by simp, fun q hq => ?_⟩
          · simp [Mem.read_set, h0.1, nodeWord]
          · intro d hd0 hd i hi
            simp only [Mem.read_set, h0.1, hh.1.1, hh.2.1]
            have h1 : i ≠ j.toNat := by
              rintro rfl
              have := Nat.div_lt_self hj0 (Nat.one_lt_two_pow (by omega : d ≠ 0)); omega
            rw [ite_eq_right (by omega)]
            split
            · rfl
            split
            · rfl
            obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
            rw [div_two_pow_succ] at hi
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simp at hi; omega
            rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ n) with e | e
            · exact hu.2 n hn (by omega) i (by omega)
            · exact hv.2 n hn (by omega) i (by omega)
          · have h1 := hq _ (.self ..)
            have h2 := hq (2 * j.toNat) ⟨1, by omega, by omega⟩
            have h3 := hq (2 * j.toNat + 1) ⟨1, by omega, by omega⟩
            simp only [Mem.read_set, h0.1, hh.1.1, hh.2.1]
            rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [k0, k1, k2, ite_false, fits, edit, Mem.get_eq, h0.1, hw, tag_eq hl]
    cases s with
    | free => rfl
    | node u v => rfl
    | live =>
      have := leaf _ .free (freeWord k) hs (.inr rfl) (.inl rfl) (by rw [nodeWord, ek])
      refine ⟨rfl, ?_⟩
      split <;> exact this

end Cada.Core.BlockTree

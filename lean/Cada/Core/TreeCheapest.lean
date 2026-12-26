-- SPDX-License-Identifier: MIT
import Cada.Core.TreeMerge
import Cada.Theorems.Cheapest

/-!
# Block tree: the block that needs the fewest merges

`cheapest` asks `plan` first. Only if that answers with a merge does it look at every wholly
free block of the order asked for. It counts the divided blocks inside each and keeps the
least so far. It gives a count up once it reaches the least so far, and ends the search at a
block that needs one merge, because none needs fewer. It changes nothing but the answer
words.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree State fewer)

/-! ## Counting inside one block -/

/-- Counts the divided blocks from node `j` on, and `acc`, inside the node of level `t` where
the count began, but no further than `lim`. If `up`, node `j` is counted already. -/
def countIn (m : Mem) (a l t lim : UInt64) (h : Room m a.toNat l.toNat) (ht : t.toNat ≤ l.toNat)
    (j k acc : UInt64) (up : Bool) (hj : InTree j.toNat k.toNat l.toNat) : UInt64 :=
  if hup : up = true then
    if hk : k < t then
      have hkl : k < l := Nat.lt_of_lt_of_le hk ht
      have hu := hj.up hkl
      if he : j &&& 1 = 0 then countIn m a l t lim h ht (j + 1) k acc false (hj.across hkl he).2
      else countIn m a l t lim h ht (j >>> (1 : UInt64)) (k + 1) acc true
        (by rw [hu.1, hu.2.1]; exact hu.2.2)
    else acc
  else
    let w := m.get (a + j) (by have := h.addr rfl rfl hj.lt; omega)
    if hk : 0 < k ∧ tag w = 3 then
      have hk' : 0 < k.toNat := hk.1
      if acc + 1 < lim then
        countIn m a l t lim h ht (j + j) (k - 1) (acc + 1) false (hj.halves' h.level hk').1
      else lim
    else countIn m a l t lim h ht j k acc true hj
termination_by walkLeft l.toNat j.toNat k.toNat up
decreasing_by
  · subst hup
    rw [(hj.across hkl he).1]; exact walkLeft_across hkl
  · subst hup
    rw [hu.1, hu.2.1]
    exact walkLeft_up hkl (fun e => he ((toNat_even j).mpr e))
  · rw [Bool.not_eq_true] at hup; subst hup
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    rw [(toNat_double hp).1, pred_toNat hk']; exact walkLeft_down hk'
  · rw [Bool.not_eq_true] at hup; subst hup; exact walkLeft_done hj

/-- What `countIn` still has to count, if it began at node `i`. -/
abbrev CountLeft (m : Mem) (a t i : Nat) (j k n : Nat) : Prop :=
  ∃ y, RestFrom i m a t 0 0 (fun _ _ s => s.nodes) (· + ·) 0 j k y n

theorem countIn_spec {m : Mem} {i : Nat} (a l t lim : UInt64) (h : Room m a.toNat l.toNat)
    (ht : t.toNat ≤ l.toNat) (j k acc : UInt64) (up : Bool)
    (hj : InTree j.toNat k.toNat l.toNat) (hlim : lim.toNat < 2 ^ 32) : ∀ {n : Nat},
    CountLeft m a.toNat t.toNat i j.toNat k.toNat n → acc.toNat ≤ lim.toNat →
    (up = true →
      (countIn m a l t lim h ht j k acc up hj).toNat = min (acc.toNat + n) lim.toNat) ∧
    (up = false → ∀ s, Holds m a.toNat j.toNat k.toNat s →
      (countIn m a l t lim h ht j k acc up hj).toNat =
        min (acc.toNat + s.nodes + n) lim.toNat) := by
  induction j, k, acc, up, hj using countIn.induct (m := m) (a := a) (l := l) (t := t)
    (lim := lim) (h := h) (ht := ht) with
  | case1 j k acc hj hk hkl hu he ih =>
    intro n ⟨y, hr⟩ hb
    refine ⟨fun _ => ?_, fun h' => by cases h'⟩
    obtain ⟨v, n', hv, hr', rfl⟩ := hr.across hk ((toNat_even j).mp he)
    have e := (hj.across hkl he).1
    rw [← e] at hv hr'
    rw [countIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_left he,
      (ih ⟨_, hr'⟩ hb).2 rfl v hv, Nat.add_assoc]
  | case2 j k acc hj hk hkl hu he ih =>
    intro n ⟨y, hr⟩ hb
    refine ⟨fun _ => ?_, fun h' => by cases h'⟩
    obtain ⟨y', hr'⟩ := hr.up hk (fun e => he ((toNat_even j).mpr e))
    rw [← hu.1, ← hu.2.1] at hr'
    rw [countIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_right he]
    exact (ih ⟨_, hr'⟩ hb).1 rfl
  | case3 j k acc hj hk =>
    intro n ⟨y, hr⟩ hb
    refine ⟨fun _ => ?_, fun h' => by cases h'⟩
    have := hr.done (Nat.le_of_not_lt hk)
    rw [countIn, dite_eq_left rfl, dite_eq_right hk, this]; omega
  | case4 j k acc up hj hup w hk hk' hlt ih =>
    intro n ⟨y, hr⟩ hb
    refine ⟨fun h' => absurd h' hup, fun _ s hm => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    have hw := hk.2
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top, tag_eq hl] at hw
    cases s with
    | free => simp [treeTag] at hw
    | live => simp [treeTag] at hw
    | node u v =>
      obtain ⟨-, -, hu, hv⟩ := hm
      have ek : k.toNat - 1 + 1 = k.toNat := by omega
      rw [← ek] at hr
      have hl' := hr.lower (k := k.toNat - 1) hv
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hl'
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hu
      have hlt' : (acc + 1).toNat < lim.toNat := hlt
      have e2 : (acc + 1).toNat = acc.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have := (ih ⟨_, hl'⟩ (Nat.le_of_lt hlt')).2 rfl u hu
      rw [countIn, dite_eq_right hup]
      refine (dite_eq_left hk).symm ▸ (ite_eq_left hlt).symm ▸ this.trans ?_
      simp only [Tree.nodes, e2]; omega
  | case5 j k acc up hj hup w hk hk' hlt =>
    intro n _ hb
    refine ⟨fun h' => absurd h' hup, fun _ s hm => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have hw := hk.2
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top, tag_eq hl] at hw
    cases s with
    | free => simp [treeTag] at hw
    | live => simp [treeTag] at hw
    | node u v =>
      have e2 : (acc + 1).toNat = acc.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have hlt' : ¬ (acc + 1).toNat < lim.toNat := hlt
      rw [countIn, dite_eq_right hup]
      refine (dite_eq_left hk).symm ▸ (ite_eq_right hlt).symm ▸ ?_
      simp only [Tree.nodes]; omega
  | case6 j k acc up hj hup w hk ih =>
    intro n hr hb
    refine ⟨fun h' => absurd h' hup, fun _ s hm => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have hz : s.nodes = 0 := by
      cases s with
      | free | live => rfl
      | node u v =>
        refine absurd ⟨show 0 < k.toNat from hm.2.1, ?_⟩ hk
        simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top, tag_eq hl]; rfl
    rw [hz, countIn, dite_eq_right hup]
    exact (dite_eq_right hk).symm ▸ (ih hr hb).1 rfl

/-! ## Over the wholly free blocks of one tree -/

/-- The least so far and what is found from node `j` on: a node of level `t`, and above it the
number of divided blocks inside it. If `up`, node `j` is done already. -/
def cheapIn (m : Mem) (a l t : UInt64) (h : Room m a.toNat l.toNat) (ht : t.toNat ≤ l.toNat)
    (j k best : UInt64) (up : Bool) (hj : InTree j.toNat k.toNat l.toNat) : UInt64 :=
  if hup : up = true then
    if hk : k < l then
      have hu := hj.up hk
      if he : j &&& 1 = 0 then cheapIn m a l t h ht (j + 1) k best false (hj.across hk he).2
      else cheapIn m a l t h ht (j >>> (1 : UInt64)) (k + 1) best true
        (by rw [hu.1, hu.2.1]; exact hu.2.2)
    else best
  else
    if hr : test (m.get (a + j) (by have := h.addr rfl rfl hj.lt; omega)) (31 + t) = true then
      if hk : t < k then
        have hk' : 0 < k.toNat := by have : t.toNat < k.toNat := hk; omega
        cheapIn m a l t h ht (j + j) (k - 1) best false (hj.halves' h.level hk').1
      else
        let c := countIn m a l t (packedHigh best) h ht j k 0 false hj
        if c < packedHigh best then
          if c ≤ 1 then pack j c else cheapIn m a l t h ht j k (pack j c) true hj
        else cheapIn m a l t h ht j k best true hj
    else cheapIn m a l t h ht j k best true hj
termination_by walkLeft l.toNat j.toNat k.toNat up
decreasing_by
  · subst hup
    rw [(hj.across hk he).1]; exact walkLeft_across hk
  · subst hup
    rw [hu.1, hu.2.1]
    exact walkLeft_up hk (fun e => he ((toNat_even j).mpr e))
  · rw [Bool.not_eq_true] at hup; subst hup
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    rw [(toNat_double hp).1, pred_toNat hk']; exact walkLeft_down hk'
  all_goals rw [Bool.not_eq_true] at hup; subst hup; exact walkLeft_done hj

/-- What `cheapIn` still has to look at. -/
abbrev CheapLeft (m : Mem) (a l mn x t : Nat) : Nat → Nat → Nat → List (Block × Nat) → Prop :=
  Rest m a l mn x (fun k y s => s.freeable (t + mn) y (k + mn)) (· ++ ·) []

/-- The count in the word is that of the least so far. -/
def Counts (w : UInt64) : Option (Block × Nat) → Prop
  | none => (packedHigh w).toNat = 2 ^ 32 - 1
  | some x => (packedHigh w).toNat = x.2 ∧ x.2 < 2 ^ 32 - 1

/-- The word names this block, in a root of level `l` at `x`, with its count. -/
def Names (l mn x t : Nat) (w : UInt64) (p : Block × Nat) : Prop :=
  Counts w (some p) ∧ 2 ^ (l - t) ≤ (packedLow w).toNat ∧
    (packedLow w).toNat < 2 ^ (l - t + 1) ∧ p.1.order = t + mn ∧
    p.1.offset + 2 ^ (l + mn) = x + (packedLow w).toNat * 2 ^ (t + mn)

/-- The word is the old one and nothing in the list is less, or it names the least. -/
def Better (l mn x t : Nat) (old w : UInt64) (acc : Option (Block × Nat))
    (found : List (Block × Nat)) : Prop :=
  (w = old ∧ found.foldl fewer acc = acc) ∨
    ∃ p, found.foldl fewer acc = some p ∧ Names l mn x t w p ∧
      (packedHigh w).toNat < (packedHigh old).toNat

/-- Nothing is less than one merge. -/
theorem fewer_one {l : List (Block × Nat)} {p : Block × Nat} (hp : p.2 ≤ 1)
    (h : ∀ q ∈ l, 1 ≤ q.2) : l.foldl fewer (some p) = some p := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have := h q (List.mem_cons_self ..)
    rw [List.foldl_cons, show fewer (some p) q = some p by
      simp only [fewer]; exact ite_eq_right (by omega)]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- One more block, with fewer merges than the least so far, or not. -/
theorem Counts.fewer {w : UInt64} {acc : Option (Block × Nat)} (h : Counts w acc)
    {p : Block × Nat} (hp : p.2 < 2 ^ 32 - 1) :
    fewer acc p = if p.2 < (packedHigh w).toNat then some p else acc := by
  cases acc with
  | none => simp only [Counts] at h; rw [h, ite_eq_left hp]; rfl
  | some q => simp only [Counts] at h; rw [h.1]; rfl

/-- A tree has no wholly free block of a level that its word does not show. -/
theorem freeable_none {mn t : Nat} (s : Tree) : ∀ {y k : Nat}, s.WellFormed 0 k →
    hasRegion k t s = false → s.freeable (t + mn) y (k + mn) = [] := by
  induction s with
  | free | live =>
    intro y k _ h
    unfold Tree.freeable
    by_cases hk : k = t
    · subst hk; simp [hasRegion, Tree.isFree] at h ⊢
    · rw [ite_eq_right (by omega)]
  | node u v hu hv =>
    intro y k hw h
    by_cases hk : k = t
    · subst hk
      rw [hasRegion_top hw] at h
      unfold Tree.freeable; simp [h]
    · have h0 := hw.1
      simp only [hasRegion, Bool.or_eq_false_iff] at h
      unfold Tree.freeable
      rw [ite_eq_right (by omega), show k + mn - 1 = k - 1 + mn by omega]
      simp only [hu hw.2.1 h.1.1, hv hw.2.2 h.1.2]; rfl

theorem nodes_small {k : Nat} {s : Tree} (hw : s.WellFormed 0 k) (hk : k ≤ 30) :
    s.nodes < 2 ^ 32 - 1 := by
  have := Tree.nodes_lt s hw
  have : 2 ^ (k - 0) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- What the walk does at a wholly free block of the level asked for. -/
theorem at_region {m : Mem} {mn x : Nat} (a l t : UInt64) (h : Room m a.toNat l.toNat)
    (ht : t.toNat ≤ l.toNat) (j k best : UInt64) (hj : InTree j.toNat k.toNat l.toNat)
    (htk : t.toNat ≤ k.toNat) {y : Nat} {n : List (Block × Nat)} {acc : Option (Block × Nat)}
    (hr : CheapLeft m a.toNat l.toNat mn x t.toNat j.toNat k.toNat y n) (hb : Counts best acc)
    {s : Tree} (hm : Holds m a.toNat j.toNat k.toNat s)
    (hg : test (m.get (a + j) (by have := h.addr rfl rfl hj.lt; omega)) (31 + t) = true)
    (hk : ¬ t < k) :
    let c := countIn m a l t (packedHigh best) h ht j k 0 false hj
    s.freeable (t.toNat + mn) y (k.toNat + mn) = [(⟨y, k.toNat + mn⟩, s.nodes)] ∧
      (c < packedHigh best → c.toNat = s.nodes) ∧
      (c < packedHigh best → Names l.toNat mn x t.toNat (pack j c) (⟨y, k.toNat + mn⟩, s.nodes) ∧
        (packedHigh (pack j c)).toNat < (packedHigh best).toNat) ∧
      (¬ c < packedHigh best → ¬ s.nodes < (packedHigh best).toNat) := by
  intro c
  have hl30 := h.level
  have hl : k.toNat ≤ 30 := by have := hj.1; omega
  have hkt : ¬ t.toNat < k.toNat := hk
  have etk : k.toNat = t.toNat := by omega
  have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
  have hlim : (packedHigh best).toNat < 2 ^ 32 := by
    cases acc with
    | none => simp only [Counts] at hb; omega
    | some q => simp only [Counts] at hb; omega
  have hn := nodes_small hm.fits hl
  have eq : (31 + t).toNat = 31 + t.toNat := by rw [UInt64.toNat_add]; simp; omega
  rw [test_eq (by omega), eq] at hg
  simp only [Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top] at hg
  rw [(bit_nodeWord s hl hm.fits t.toNat (by omega)).2, ← etk, hasRegion_top hm.fits] at hg
  have ec : c.toNat = min s.nodes (packedHigh best).toNat := by
    have := (countIn_spec (i := j.toNat) a l t (packedHigh best) h ht j k 0 false hj hlim
      ⟨0, by rw [etk]; exact .top⟩ (Nat.zero_le _)).2 rfl s hm
    simpa using this
  have hc : c < packedHigh best ↔ c.toNat < (packedHigh best).toNat := Iff.rfl
  rw [hc]
  refine ⟨by unfold Tree.freeable; rw [ite_eq_left (by omega), ite_eq_left hg],
    fun h => by omega, fun h => ?_, fun h => by omega⟩
  obtain ⟨p1, p2, -⟩ := pack_spec hp (k := c) (by omega)
  obtain ⟨q1, q2, q3⟩ := hr.place
  refine ⟨⟨⟨by rw [p1]; simp only; omega, hn⟩, by rw [p2, ← etk]; exact q3,
    by rw [p2, ← etk]; exact hj.2,
    by simp only; omega, by rw [p2, ← etk]; exact q2⟩, by rw [p1]; exact h⟩

theorem cheapIn_spec {m : Mem} {mn x : Nat} (a l t : UInt64) (h : Room m a.toNat l.toNat)
    (ht : t.toNat ≤ l.toNat) (j k best : UInt64) (up : Bool)
    (hj : InTree j.toNat k.toNat l.toNat) (htk : t.toNat ≤ k.toNat) :
    ∀ {y : Nat} {n : List (Block × Nat)} {acc : Option (Block × Nat)},
    CheapLeft m a.toNat l.toNat mn x t.toNat j.toNat k.toNat y n → Counts best acc →
    (∀ q ∈ n, 1 ≤ q.2) →
    (up = true →
      Better l.toNat mn x t.toNat best (cheapIn m a l t h ht j k best up hj) acc n) ∧
    (up = false → ∀ s, Holds m a.toNat j.toNat k.toNat s →
      (∀ q ∈ s.freeable (t.toNat + mn) y (k.toNat + mn), 1 ≤ q.2) →
      Better l.toNat mn x t.toNat best (cheapIn m a l t h ht j k best up hj) acc
        (s.freeable (t.toNat + mn) y (k.toNat + mn) ++ n)) := by
  have hl30 := h.level
  have eq : (31 + t).toNat = 31 + t.toNat := by rw [UInt64.toNat_add]; simp; omega
  induction j, k, best, up, hj using cheapIn.induct (m := m) (a := a) (l := l) (t := t)
    (h := h) (ht := ht) with
  | case1 j k best hj hk hu he ih =>
    intro y n acc hr hb hn
    refine ⟨fun _ => ?_, fun h' => by cases h'⟩
    obtain ⟨v, n', hv, hr', rfl⟩ := hr.across hk ((toNat_even j).mp he)
    have e := (hj.across hk he).1
    rw [← e] at hv hr'
    rw [cheapIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_left he]
    exact (ih htk hr' hb fun q hq => hn q (List.mem_append_right _ hq)).2 rfl v hv
      fun q hq => hn q (List.mem_append_left _ hq)
  | case2 j k best hj hk hu he ih =>
    intro y n acc hr hb hn
    refine ⟨fun _ => ?_, fun h' => by cases h'⟩
    obtain ⟨y', hr'⟩ := hr.up hk (fun e => he ((toNat_even j).mpr e))
    rw [← hu.1, ← hu.2.1] at hr'
    rw [cheapIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_right he]
    exact (ih (by rw [hu.1]; omega) hr' hb hn).1 rfl
  | case3 j k best hj hk =>
    intro y n acc hr hb hn
    refine ⟨fun _ => ?_, fun h' => by cases h'⟩
    have := hr.done (Nat.le_of_not_lt hk)
    rw [cheapIn, dite_eq_left rfl, dite_eq_right hk, this]; exact .inl ⟨rfl, rfl⟩
  | case4 j k best up hj hup hg hk hk' ih =>
    intro y n acc hr hb hn
    refine ⟨fun h' => absurd h' hup, fun _ s hm hs => ?_⟩
    have hl : k.toNat ≤ 30 := by have := hj.1; omega
    have hkt : t.toNat < k.toNat := hk
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    have hg' := hg
    rw [test_eq (by omega), eq] at hg'
    simp only [Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top] at hg'
    rw [(bit_nodeWord s hl hm.fits t.toNat (by omega)).2] at hg'
    cases s with
    | free => simp [hasRegion] at hg'; omega
    | live => simp [hasRegion] at hg'
    | node u v =>
      obtain ⟨-, -, hu, hv⟩ := hm
      have ek : k.toNat - 1 + 1 = k.toNat := by omega
      rw [← ek] at hr
      have hl' := hr.lower (k := k.toNat - 1) hv
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hl'
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hu
      rw [cheapIn, dite_eq_right hup, dite_eq_left hg, dite_eq_left hk]
      have es : (Tree.node u v).freeable (t.toNat + mn) y (k.toNat + mn) =
          u.freeable (t.toNat + mn) y (k.toNat - 1 + mn) ++
            v.freeable (t.toNat + mn) (y + 2 ^ (k.toNat - 1 + mn)) (k.toNat - 1 + mn) := by
        rw [Tree.freeable, ite_eq_right (by omega),
          show k.toNat + mn - 1 = k.toNat - 1 + mn by omega]
      rw [es] at hs ⊢
      have := (ih (by rw [pred_toNat hk']; omega) hl' hb fun q hq => by
        rcases List.mem_append.mp hq with hq | hq
        · rw [pred_toNat hk'] at hq; exact hs q (List.mem_append_right _ hq)
        · exact hn q hq).2 rfl u hu
      rw [pred_toNat hk'] at this
      rw [List.append_assoc]
      exact this fun q hq => hs q (List.mem_append_left _ hq)
  | case5 j k best up hj hup hg hk c hc h1 =>
    intro y n acc hr hb hn
    refine ⟨fun h' => absurd h' hup, fun _ s hm hs => ?_⟩
    have hl : k.toNat ≤ 30 := by have := hj.1; omega
    obtain ⟨e1, e2, e3, e4⟩ := at_region a l t h ht j k best hj htk hr hb hm hg hk
    have hc' : c.toNat = s.nodes := e2 hc
    have h1' : c.toNat ≤ 1 := h1
    have hlt : c.toNat < (packedHigh best).toNat := hc
    have hsm := nodes_small hm.fits hl
    rw [cheapIn, dite_eq_right hup, dite_eq_left hg, dite_eq_right hk]
    refine (ite_eq_left hc).symm ▸ (ite_eq_left h1).symm ▸ .inr ⟨_, ?_, e3 hc⟩
    rw [e1, List.singleton_append, List.foldl_cons, hb.fewer (by simp only; omega),
      ite_eq_left (by simp only; omega)]
    exact fewer_one (by simp only; omega) hn
  | case6 j k best up hj hup hg hk c hc h1 ih =>
    intro y n acc hr hb hn
    refine ⟨fun h' => absurd h' hup, fun _ s hm hs => ?_⟩
    have hl : k.toNat ≤ 30 := by have := hj.1; omega
    obtain ⟨e1, e2, e3, e4⟩ := at_region a l t h ht j k best hj htk hr hb hm hg hk
    have hc' : c.toNat = s.nodes := e2 hc
    have hlt : c.toNat < (packedHigh best).toNat := hc
    have hsm := nodes_small hm.fits hl
    obtain ⟨e5, e6⟩ := e3 hc
    rw [cheapIn, dite_eq_right hup, dite_eq_left hg, dite_eq_right hk]
    refine (ite_eq_left hc).symm ▸ (ite_eq_right h1).symm ▸ ?_
    rw [e1, List.singleton_append]
    have hf : fewer acc (⟨y, k.toNat + mn⟩, s.nodes) = some (⟨y, k.toNat + mn⟩, s.nodes) := by
      rw [hb.fewer (by simp only; omega), ite_eq_left (by simp only; omega)]
    unfold Better
    rw [List.foldl_cons, hf]
    rcases (ih htk hr e5.1 hn).1 rfl with ⟨g1, g2⟩ | ⟨p, g1, g2, g3⟩
    · exact .inr ⟨_, g2, by rw [g1]; exact e5, by rw [g1]; exact e6⟩
    · exact .inr ⟨p, g1, g2, Nat.lt_trans g3 e6⟩
  | case7 j k best up hj hup hg hk c hc ih =>
    intro y n acc hr hb hn
    refine ⟨fun h' => absurd h' hup, fun _ s hm hs => ?_⟩
    have hl : k.toNat ≤ 30 := by have := hj.1; omega
    obtain ⟨e1, e2, e3, e4⟩ := at_region a l t h ht j k best hj htk hr hb hm hg hk
    have hlt : ¬ s.nodes < (packedHigh best).toNat := e4 hc
    rw [cheapIn, dite_eq_right hup, dite_eq_left hg, dite_eq_right hk]
    refine (ite_eq_right hc).symm ▸ ?_
    unfold Better
    rw [e1, List.singleton_append, List.foldl_cons, hb.fewer (nodes_small hm.fits hl),
      ite_eq_right hlt]
    exact (ih htk hr hb hn).1 rfl
  | case8 j k best up hj hup hg ih =>
    intro y n acc hr hb hn
    refine ⟨fun h' => absurd h' hup, fun _ s hm _ => ?_⟩
    have hl : k.toNat ≤ 30 := by have := hj.1; omega
    have hg' := hg
    rw [test_eq (by omega), eq] at hg'
    simp only [Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top, Bool.not_eq_true] at hg'
    rw [(bit_nodeWord s hl hm.fits t.toNat (by omega)).2] at hg'
    rw [freeable_none s hm.fits hg', cheapIn, dite_eq_right hup, dite_eq_right hg]
    exact (ih htk hr hb hn).1 rfl

/-! ## Over the roots -/

/-- Answers with the least so far, in root `br`, and what is found in the roots from `r` on.
With no least so far, `br` is no root. -/
def cheapFrom (m : Mem) (h : Wf m) (t r best br : UInt64) : Mem :=
  have hs : 5 < m.size := by have := h.table; omega
  if hr : r < m.get 5 (by simpa using hs) ∧ 1 < packedHigh best then
    have hr' : r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr.1
    have ha := h.row hr'
    have hm := h.room _ hr'
    if ht : t ≤ m.get (row r + 1) (by omega) then
      let w := cheapIn m (m.get (row r + 2) (by omega)) (m.get (row r + 1) (by omega)) t
        (by simp only [Mem.get_eq, ha.2.1, ha.2.2.1]; exact hm) ht 1 (m.get (row r + 1) (by omega))
        best false ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩
      if w = best then cheapFrom m h t (r + 1) best br else cheapFrom m h t (r + 1) w r
    else cheapFrom m h t (r + 1) best br
  else if hb : br < m.get 5 (by simpa using hs) then
    have hb' : br.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hb
    have ha := h.row hb'
    answer m (by omega) (packedHigh best)
      (nodeOffset (m.get (row br) (by omega)) (m.get (row br + 1) (by omega)) (packedLow best) t
        (m.get 4 (by simp; omega))) (t + m.get 4 (by simp; omega))
  else status m (by omega) 3
termination_by (count m) - r.toNat
decreasing_by
  all_goals
    have := h.few
    rw [UInt64.toNat_add]; simp; omega

/-- The wholly free blocks of level `t` in the roots from `r` on. -/
noncomputable def freeableFrom (m : Mem) (t r : Nat) : List (Block × Nat) :=
  (List.range' r (count m - r)).flatMap fun s =>
    (treeOf m s).freeable (t + minOf m) (offsetOf m s) (levelOf m s + minOf m)

theorem freeableFrom_step {m : Mem} {t r : Nat} (h : r < count m) : freeableFrom m t r =
    (treeOf m r).freeable (t + minOf m) (offsetOf m r) (levelOf m r + minOf m) ++
      freeableFrom m t (r + 1) := by
  unfold freeableFrom
  rw [show count m - r = count m - (r + 1) + 1 by omega, List.range'_succ, List.flatMap_cons]

/-- The word and the root name the least so far. -/
def Least (m : Mem) (t : Nat) (best br : UInt64) : Option (Block × Nat) → Prop
  | none => Counts best none ∧ ¬ br.toNat < count m
  | some p => br.toNat < count m ∧ t ≤ levelOf m br.toNat ∧
      Names (levelOf m br.toNat) (minOf m) (offsetOf m br.toNat) t best p

theorem Least.counts {m : Mem} {t : Nat} {best br : UInt64} {acc : Option (Block × Nat)}
    (h : Least m t best br acc) : Counts best acc := by
  cases acc with
  | none => exact h.1
  | some p => exact h.2.2.1

/-- The answer is the least of what was found, or that there is nothing. -/
theorem cheapFrom_spec {m : Mem} (h : Wf m) (t r best br : UInt64) :
    ∀ {acc : Option (Block × Nat)}, Least m t.toNat best br acc →
    (∀ q ∈ freeableFrom m t.toNat r.toNat, 1 ≤ q.2) →
    have hs : 4 ≤ m.size := by have := h.table; omega
    match (freeableFrom m t.toNat r.toNat).foldl fewer acc with
    | some (b, n) => ∃ c y o : UInt64, cheapFrom m h t r best br = answer m hs c y o ∧
        c.toNat = n ∧ b = ⟨y.toNat, o.toNat⟩
    | none => cheapFrom m h t r best br = status m hs 3 := by
  -- the answer once the search is over
  have over : ∀ (r best br : UInt64) (acc : Option (Block × Nat)), Least m t.toNat best br acc →
      ¬ (r < m.get 5 (by have := h.table; simp; omega) ∧ 1 < packedHigh best) →
      have hs : 4 ≤ m.size := by have := h.table; omega
      match acc with
      | some (b, n) => ∃ c y o : UInt64, cheapFrom m h t r best br = answer m hs c y o ∧
          c.toNat = n ∧ b = ⟨y.toNat, o.toNat⟩
      | none => cheapFrom m h t r best br = status m hs 3 := by
    intro r best br acc hl hr hs
    cases acc with
    | none =>
      have hb : ¬ br < m.get 5 (by have := h.table; simp; omega) := by
        simpa [count, UInt64.lt_iff_toNat_lt] using hl.2
      rw [cheapFrom, dite_eq_right hr, dite_eq_right hb]
    | some p =>
      obtain ⟨⟨bo, bk⟩, n⟩ := p
      obtain ⟨hb', htl, hc, h1, h2, h3, h4⟩ := hl
      have hb : br < m.get 5 (by have := h.table; simp; omega) := by
        simpa [count, UInt64.lt_iff_toNat_lt] using hb'
      have ha := h.row hb'
      refine ⟨_, _, _, by rw [cheapFrom, dite_eq_right hr, dite_eq_left hb], hc.1, ?_⟩
      have hlow := h.below hb'
      have e4 : (m.get 4 (by have := h.table; simp; omega)).toNat = minOf m := by
        rw [Mem.get_eq]; rfl
      have ex : (m.get (row br) (by omega)).toNat = offsetOf m br.toNat := by
        rw [Mem.get_eq, ha.1]; rfl
      have el : (m.get (row br + 1) (by omega)).toNat = levelOf m br.toNat := by
        rw [Mem.get_eq, ha.2.1]; rfl
      simp only at h3 h4
      have hbo : bo < 2 ^ 64 := by
        have g1 := Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos (t.toNat + minOf m))
        rw [← Nat.pow_add, show levelOf m br.toNat - t.toNat + 1 + (t.toNat + minOf m) =
          levelOf m br.toNat + minOf m + 1 by omega, Nat.pow_succ] at g1
        omega
      obtain ⟨g3, g4⟩ := nodeOffset_eq (x := m.get (row br) (by omega))
        (l := m.get (row br + 1) (by omega)) (j := packedLow best) (k := t)
        (mn := m.get 4 (by have := h.table; simp; omega)) (y := bo)
        (by rw [el]; exact (h.room _ hb').level) (by rw [el, e4]; exact h.order _ hb')
        (by rw [el]; exact htl) (by rw [el]; exact h1) (by rw [el, e4, ex]; exact h4) hbo
      simp only [Block.mk.injEq]
      exact ⟨g3.symm, by rw [g4, e4]; exact h3⟩
  have few := h.few
  -- the search is over when there are no more roots, or nothing can be less
  have stop : ∀ (r best br : UInt64) (acc : Option (Block × Nat)), Least m t.toNat best br acc →
      ¬ (r < m.get 5 (by have := h.table; simp; omega) ∧ 1 < packedHigh best) →
      (∀ q ∈ freeableFrom m t.toNat r.toNat, 1 ≤ q.2) →
      (freeableFrom m t.toNat r.toNat).foldl fewer acc = acc := by
    intro r best br acc hl hr hn
    by_cases hr' : r.toNat < count m
    · have hb : ¬ 1 < (packedHigh best).toNat := fun hb =>
        hr ⟨by simpa [count, UInt64.lt_iff_toNat_lt] using hr', hb⟩
      have hc := hl.counts
      cases acc with
      | none => simp only [Counts] at hc; omega
      | some p => simp only [Counts] at hc; exact fewer_one (by omega) hn
    · unfold freeableFrom
      rw [show count m - r.toNat = 0 by omega]; rfl
  -- what one tree adds
  have one : ∀ (r best br : UInt64) (hr' : r.toNat < count m) (acc : Option (Block × Nat)),
      Least m t.toNat best br acc → (∀ q ∈ freeableFrom m t.toNat r.toNat, 1 ≤ q.2) →
      ∀ (w : UInt64) (ht : t ≤ m.get (row r + 1) (by have := h.row hr'; omega)),
      w = cheapIn m (m.get (row r + 2) (by have := h.row hr'; omega))
        (m.get (row r + 1) (by have := h.row hr'; omega)) t
        (by have ha := h.row hr'; simp only [Mem.get_eq, ha.2.1, ha.2.2.1]; exact h.room _ hr')
        ht 1 (m.get (row r + 1) (by have := h.row hr'; omega)) best false
        ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩ →
      Better (levelOf m r.toNat) (minOf m) (offsetOf m r.toNat) t.toNat best w acc
        ((treeOf m r.toNat).freeable (t.toNat + minOf m) (offsetOf m r.toNat)
          (levelOf m r.toNat + minOf m)) := by
    rintro r best br hr' acc hl hn w ht rfl
    have ha := h.row hr'
    have el : (m.get (row r + 1) (by omega)).toNat = levelOf m r.toNat := by
      rw [Mem.get_eq, ha.2.1]; rfl
    have ea : (m.get (row r + 2) (by omega)).toNat = baseOf m r.toNat := by
      rw [Mem.get_eq, ha.2.2.1]; rfl
    have := (cheapIn_spec (mn := minOf m) (x := offsetOf m r.toNat)
      (m.get (row r + 2) (by omega)) (m.get (row r + 1) (by omega)) t
      (by rw [el, ea]; exact h.room _ hr') ht 1 (m.get (row r + 1) (by omega)) best false
      ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩ ht .top hl.counts (by simp)).2 rfl
      (treeOf m r.toNat) (by rw [el, ea]; exact h.holds _ hr') (by
        rw [el]; intro q hq
        exact hn q (by rw [freeableFrom_step hr']; exact List.mem_append_left _ hq))
    rw [List.append_nil] at this
    simp only [el] at this
    exact this
  have next : ∀ r : UInt64, r.toNat < count m → (r + 1).toNat = r.toNat + 1 := by
    intro r hr; rw [UInt64.toNat_add]; simp; omega
  induction r, best, br using cheapFrom.induct (m := m) (h := h) (t := t) with
  | case1 r best br hs' hr hr' ha hm ht w hw ih =>
    intro acc hl hn hs
    rw [freeableFrom_step hr', List.foldl_append]
    have hn' : ∀ q ∈ freeableFrom m t.toNat (r + 1).toNat, 1 ≤ q.2 := by
      rw [next r hr']
      exact fun q hq => hn q (by rw [freeableFrom_step hr']; exact List.mem_append_right _ hq)
    have e : cheapFrom m h t r best br = cheapFrom m h t (r + 1) best br := by
      rw [cheapFrom, dite_eq_left hr, dite_eq_left ht]; exact ite_eq_left hw
    rcases one r best br hr' acc hl hn w ht rfl with ⟨-, g⟩ | ⟨p, -, -, g⟩
    · rw [g, e, ← next r hr']; exact ih hl hn'
    · rw [hw] at g; omega
  | case2 r best br hs' hr hr' ha hm ht w hw ih =>
    intro acc hl hn hs
    rw [freeableFrom_step hr', List.foldl_append]
    have hn' : ∀ q ∈ freeableFrom m t.toNat (r + 1).toNat, 1 ≤ q.2 := by
      rw [next r hr']
      exact fun q hq => hn q (by rw [freeableFrom_step hr']; exact List.mem_append_right _ hq)
    have e : cheapFrom m h t r best br = cheapFrom m h t (r + 1) w r := by
      rw [cheapFrom, dite_eq_left hr, dite_eq_left ht]; exact ite_eq_right hw
    rcases one r best br hr' acc hl hn w ht rfl with ⟨g, -⟩ | ⟨p, g1, g2, -⟩
    · exact absurd g hw
    · rw [g1, e, ← next r hr']
      have ht' : t.toNat ≤ levelOf m r.toNat := by
        have : t.toNat ≤ (m.get (row r + 1) (by omega)).toNat := ht
        rw [Mem.get_eq, ha.2.1] at this; exact this
      exact ih (acc := some p) ⟨hr', ht', g2⟩ hn'
  | case3 r best br hs' hr hr' ha hm ht ih =>
    intro acc hl hn hs
    rw [freeableFrom_step hr', List.foldl_append]
    have hn' : ∀ q ∈ freeableFrom m t.toNat (r + 1).toNat, 1 ≤ q.2 := by
      rw [next r hr']
      exact fun q hq => hn q (by rw [freeableFrom_step hr']; exact List.mem_append_right _ hq)
    have e : cheapFrom m h t r best br = cheapFrom m h t (r + 1) best br := by
      rw [cheapFrom, dite_eq_left hr]; exact dite_eq_right ht
    have ht' : ¬ t.toNat ≤ levelOf m r.toNat := by
      have : ¬ t.toNat ≤ (m.get (row r + 1) (by omega)).toNat := ht
      rw [Mem.get_eq, ha.2.1] at this; exact this
    rw [freeable_none _ (h.holds _ hr').fits (by
      rw [Bool.eq_false_iff]; intro hg; exact ht' (hasRegion_le _ hg)), e, ← next r hr']
    exact ih hl hn'
  | case4 r best br hs' hr hb hb' ha =>
    intro acc hl hn hs
    rw [stop r best br acc hl hr hn]; exact over r best br acc hl hr
  | case5 r best br hs' hr hb =>
    intro acc hl hn hs
    rw [stop r best br acc hl hr hn]; exact over r best br acc hl hr

theorem cheapFrom_quiet {m : Mem} (h : Wf m) (t r best br : UInt64) :
    Quiet m (cheapFrom m h t r best br) := by
  induction r, best, br using cheapFrom.induct (m := m) (h := h) (t := t) with
  | case1 r best br hs' hr hr' ha hm ht w hw ih =>
    rw [cheapFrom, dite_eq_left hr, dite_eq_left ht]; exact (ite_eq_left hw).symm ▸ ih
  | case2 r best br hs' hr hr' ha hm ht w hw ih =>
    rw [cheapFrom, dite_eq_left hr, dite_eq_left ht]; exact (ite_eq_right hw).symm ▸ ih
  | case3 r best br hs' hr hr' ha hm ht ih =>
    rw [cheapFrom, dite_eq_left hr]; exact (dite_eq_right ht).symm ▸ ih
  | case4 r best br hs' hr hb hb' ha =>
    rw [cheapFrom, dite_eq_right hr, dite_eq_left hb]; exact answer_quiet ..
  | case5 r best br hs' hr hb =>
    rw [cheapFrom, dite_eq_right hr, dite_eq_right hb]; exact status_quiet ..

/-- In memory, after a plan that found a step: the block that takes the fewest merges. If the
step is no merge, that is the first part of the free block it names, and takes none. -/
@[inline] def cheapMem (m : Mem) (h : Wf m) (o : UInt64) : Mem :=
  have hs : 5 < m.size := by have := h.table; omega
  if m.get 1 (by simp; omega) < 2 then
    answer m (by omega) 0 (m.get 2 (by simp; omega)) o
  else cheapFrom m h (o - m.get 4 (by simp; omega)) 0 0xffffffffffffffff (m.get 5 (by simp; omega))

theorem cheapMem_quiet {m : Mem} (h : Wf m) (o : UInt64) : Quiet m (cheapMem m h o) := by
  unfold cheapMem
  simp only
  split
  · exact answer_quiet ..
  · exact cheapFrom_quiet ..

/-- The block of order `o` that can be made free with the fewest merges, and how many. -/
@[export cada_tree_cheapest]
def cheapest (p : BlockTree) (o : UInt64) : BlockTree :=
  let q := plan p o
  if q.mem.get 0 (by have := q.wf.table; simp; omega) = 0 then
    ⟨cheapMem q.mem q.wf o, (q.wf.quiet (cheapMem_quiet q.wf o)).1⟩
  else q

end Cada.Core.BlockTree

-- SPDX-License-Identifier: MIT
import Cada.Core.BlockTree

/-!
# Block tree: starting one

The caller writes each root's offset and order into the table, then calls
`start`. `survey` reads the table and says how much memory the trees need, or 0 if
the roots are not ones the core can manage. `lay` then writes a tree with one free
block for each root. A refused start leaves no block tree, only a status.

The core takes any configuration the specification allows, within three limits:
at most 65,536 roots, orders below 64, and no root more than 30 orders above the
smallest block.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree State Config)

-- Lean would move constants into its module initialiser, which never runs in a
-- linked core.
set_option compiler.extract_closed false

/-- The order of root `r`, as the caller wrote it. -/
noncomputable def orderIn (m : Mem) (r : Nat) : Nat := (m.read (7 + 3 * r)).toNat

/-- Where the tree of root `r` goes. -/
noncomputable def placeOf (m : Mem) (mn n : Nat) : Nat → Nat
  | 0 => 6 + 3 * n
  | r + 1 => placeOf m mn n r + 2 ^ (orderIn m r - mn + 1)

/-- Root `r` is one the core can manage. -/
def RootOk (m : Mem) (mn r : Nat) : Prop :=
  mn ≤ orderIn m r ∧ orderIn m r ≤ 63 ∧ orderIn m r - mn ≤ 30 ∧
    2 ^ orderIn m r ∣ offsetOf m r ∧
    (0 < r → offsetOf m (r - 1) + 2 ^ orderIn m (r - 1) ≤ offsetOf m r)

theorem dvd_iff_shift {x o : UInt64} (ho : o.toNat ≤ 63) :
    (x >>> o) <<< o = x ↔ 2 ^ o.toNat ∣ x.toNat := by
  rw [← UInt64.toNat_inj, UInt64.toNat_shiftLeft, toNat_shr (by omega),
    Nat.mod_eq_of_lt (show o.toNat < 64 by omega), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) x.toNat_lt)]
  exact ⟨fun h => ⟨_, by rw [Nat.mul_comm]; exact h.symm⟩, Nat.div_mul_cancel⟩

/-- An aligned root ends inside the range of a word. -/
theorem root_below {x o : Nat} (hx : x < 2 ^ 64) (ho : o ≤ 63) (h : 2 ^ o ∣ x) :
    x + 2 ^ o ≤ 2 ^ 64 := by
  obtain ⟨c, rfl⟩ := h
  have e : 2 ^ 64 = 2 ^ o * 2 ^ (64 - o) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e] at hx ⊢
  have := Nat.lt_of_mul_lt_mul_left hx
  have := Nat.mul_le_mul_left (2 ^ o) (Nat.succ_le_of_lt this)
  rw [Nat.mul_succ] at this; exact this

/-- The end of the memory the roots from `r` on need, or 0 if one of them cannot
be managed. `at_` is where the tree of root `r` goes, and `last` the last byte of
the root before. -/
def survey (m : Mem) (mn n r at_ last : UInt64) (h : 6 + 3 * n.toNat ≤ m.size)
    (hn : n.toNat ≤ 65536) : UInt64 :=
  if hr : r < n then
    have hr' : r.toNat < n.toNat := hr
    have e : (row r).toNat = 6 + 3 * r.toNat := by
      unfold row; simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
    have e' : (row r + 1).toNat = 7 + 3 * r.toNat := by rw [UInt64.toNat_add, e]; simp; omega
    let x := m.get (row r) (by omega)
    let o := m.get (row r + 1) (by omega)
    if (mn ≤ o ∧ o ≤ 63) ∧ (o - mn ≤ 30 ∧ (x >>> o) <<< o = x) ∧ (r = 0 ∨ last < x) then
      survey m mn n (r + 1) (at_ + single (o - mn + 1)) (x + (single o - 1)) h hn
    else 0
  else at_
termination_by n.toNat - r.toNat
decreasing_by rw [UInt64.toNat_add]; simp; omega

theorem placeOf_le (m : Mem) (mn n : Nat) : ∀ r, (∀ s < r, orderIn m s - mn ≤ 30) →
    6 + 3 * n ≤ placeOf m mn n r ∧ placeOf m mn n r ≤ 6 + 3 * n + r * 2 ^ 31 := by
  intro r
  induction r with
  | zero => intro _; simp [placeOf]
  | succ r ih =>
    intro h
    have := ih fun s hs => h s (by omega)
    have h2 : 2 ^ (orderIn m r - mn + 1) ≤ 2 ^ 31 :=
      Nat.pow_le_pow_right (by decide) (by have := h r (by omega); omega)
    have := Nat.two_pow_pos (orderIn m r - mn)
    simp only [placeOf]; omega

theorem survey_spec {m : Mem} {mn n : UInt64} (h : 6 + 3 * n.toNat ≤ m.size)
    (hn : n.toNat ≤ 65536) (r at_ last : UInt64) : r.toNat ≤ n.toNat →
    (∀ s < r.toNat, RootOk m mn.toNat s) → at_.toNat = placeOf m mn.toNat n.toNat r.toNat →
    (0 < r.toNat → last.toNat + 1 = offsetOf m (r.toNat - 1) + 2 ^ orderIn m (r.toNat - 1)) →
    (survey m mn n r at_ last h hn = 0 ∧ ∃ s < n.toNat, ¬ RootOk m mn.toNat s) ∨
    (survey m mn n r at_ last h hn).toNat = placeOf m mn.toNat n.toNat n.toNat ∧
      ∀ s < n.toNat, RootOk m mn.toNat s := by
  induction r, at_, last using survey.induct (m := m) (mn := mn) (n := n) (h := h) (hn := hn) with
  | case1 r at_ last hr hr' e e' x o hc ih =>
    intro hrn hall hat hlast
    rw [survey, dite_eq_left hr, ite_eq_left hc]
    have er : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have ex : x.toNat = offsetOf m r.toNat := by simp only [x, Mem.get_eq, e]; rfl
    have eo : o.toNat = orderIn m r.toNat := by simp only [o, Mem.get_eq, e']; rfl
    obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, c5⟩ := hc
    have c1' : mn.toNat ≤ o.toNat := c1
    have c2' : o.toNat ≤ 63 := c2
    have em : (o - mn).toNat = o.toNat - mn.toNat := toNat_sub c1
    have c3' : (o - mn).toNat ≤ 30 := c3
    have c4' := (dvd_iff_shift c2').mp c4
    have hb := root_below x.toNat_lt c2' c4'
    have hp := Nat.two_pow_pos o.toNat
    have hok : RootOk m mn.toNat r.toNat := by
      refine ⟨by omega, by omega, by omega, by rw [← eo, ← ex]; exact c4', fun h0 => ?_⟩
      rcases c5 with rfl | c5
      · simp at h0
      · have c5' : last.toNat < x.toNat := c5
        have := hlast h0; omega
    have hbd := placeOf_le m mn.toNat n.toNat r.toNat fun s hs => (hall s hs).2.2.1
    have e1 : (o - mn + 1).toNat = o.toNat - mn.toNat + 1 := by
      rw [UInt64.toNat_add, em]; simp; omega
    have h2 : 2 ^ (o.toNat - mn.toNat + 1) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    refine ih (by omega) (fun s hs => ?_) ?_ (fun _ => ?_)
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (er ▸ hs)) with h' | h'
      · rw [h']; exact hok
      · exact hall s h'
    · rw [er, UInt64.toNat_add, toNat_single (by omega), e1, hat]
      simp only [placeOf]
      have := Nat.two_pow_pos (o.toNat - mn.toNat)
      rw [← eo]; omega
    · rw [er, Nat.add_sub_cancel, ← ex, ← eo, UInt64.toNat_add, toNat_single_sub_one (by omega)]
      omega
  | case2 r at_ last hr hr' e e' x o hc =>
    intro hrn hall hat hlast
    rw [survey, dite_eq_left hr, ite_eq_right hc]
    refine .inl ⟨rfl, r.toNat, hr', fun hok => hc ?_⟩
    have ex : x.toNat = offsetOf m r.toNat := by simp only [x, Mem.get_eq, e]; rfl
    have eo : o.toNat = orderIn m r.toNat := by simp only [o, Mem.get_eq, e']; rfl
    obtain ⟨o1, o2, o3, o4, o5⟩ := hok
    have c1 : mn ≤ o := by rw [UInt64.le_iff_toNat_le]; omega
    refine ⟨⟨c1, by rw [UInt64.le_iff_toNat_le]; simp; omega⟩,
      ⟨by rw [UInt64.le_iff_toNat_le, toNat_sub c1]; simp; omega,
        (dvd_iff_shift (by omega)).mpr (by rw [eo, ex]; exact o4)⟩, ?_⟩
    rcases Nat.eq_zero_or_pos r.toNat with h0 | h0
    · exact .inl (UInt64.toNat_inj.mp (by simpa using h0))
    · refine .inr ?_
      rw [UInt64.lt_iff_toNat_lt]
      have := hlast h0; have := o5 h0; omega
  | case3 r at_ last hr =>
    intro hrn hall hat hlast
    have hr' : ¬ r.toNat < n.toNat := hr
    have er : r.toNat = n.toNat := by omega
    rw [survey, dite_eq_right hr]
    rw [er] at hat hall
    exact .inr ⟨hat, hall⟩

/-! ## Writing the trees -/

/-- Writes 0 to the words from `at_` up to `stop`. -/
def wipe (m : Mem) (at_ stop : UInt64) (h : stop.toNat ≤ m.size) : Mem :=
  if hk : at_ < stop then
    have hk' : at_.toNat < stop.toNat := hk
    wipe (m.set at_ 0 (by omega)) (at_ + 1) stop (by rw [Mem.size_set]; exact h)
  else m
termination_by stop.toNat - at_.toNat
decreasing_by have := stop.toNat_lt; rw [UInt64.toNat_add]; simp; omega

theorem wipe_spec (m : Mem) (at_ stop : UInt64) (h : stop.toNat ≤ m.size) :
    (wipe m at_ stop h).size = m.size ∧ ∀ q, (wipe m at_ stop h).read q =
      if at_.toNat ≤ q ∧ q < stop.toNat then 0 else m.read q := by
  induction m, at_, h using wipe.induct (stop := stop) with
  | case1 m at_ h hk hk' ih =>
    have := stop.toNat_lt
    have e : (at_ + 1).toNat = at_.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [wipe, dite_eq_left hk]
    refine ⟨by rw [ih.1, Mem.size_set], fun q => ?_⟩
    rw [ih.2, Mem.read_set, e]
    by_cases h1 : q = at_.toNat
    · subst h1; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
    · by_cases h2 : at_.toNat + 1 ≤ q ∧ q < stop.toNat
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (by omega)]
  | case2 m at_ h hk =>
    have hk' : ¬ at_.toNat < stop.toNat := hk
    rw [wipe, dite_eq_right hk]
    exact ⟨rfl, fun q => by rw [ite_eq_right (by omega)]⟩

/-- What is known while the trees are written: `m0` is the caller's memory, and
the first `r` roots are done. -/
structure Laid (m0 m : Mem) (mn n r : Nat) : Prop where
  /-- The size has not changed. -/
  size : m.size = m0.size
  /-- The words before the table have not. -/
  head : ∀ q < 6, m.read q = m0.read q
  /-- Nor has any root's offset. -/
  offset : ∀ s < n, m.read (6 + 3 * s) = m0.read (6 + 3 * s)
  /-- Roots to come are as the caller wrote them. -/
  rest : ∀ s < n, r ≤ s → m.read (7 + 3 * s) = m0.read (7 + 3 * s)
  /-- The level of each root that is done. -/
  level : ∀ s < r, levelOf m s = orderIn m0 s - mn
  /-- The address of its tree. -/
  base : ∀ s < r, baseOf m s = placeOf m0 mn n s
  /-- Its tree is one free block. -/
  holds : ∀ s < r, Holds m (placeOf m0 mn n s) 1 (orderIn m0 s - mn) .free

theorem placeOf_mono (m : Mem) (mn n : Nat) {r s : Nat} (h : r < s) :
    placeOf m mn n r + 2 ^ (orderIn m r - mn + 1) ≤ placeOf m mn n s := by
  induction s with
  | zero => omega
  | succ s ih =>
    simp only [placeOf]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | e
    · subst e; exact Nat.le_refl _
    · have := ih e; have := Nat.two_pow_pos (orderIn m s - mn); omega

/-- What `lay` needs: the roots can be managed and their trees fit. -/
structure Fit (m : Mem) (mn n : UInt64) : Prop where
  /-- Root numbers are small. -/
  few : n.toNat ≤ 65536
  /-- Every root can be managed. -/
  roots : ∀ s < n.toNat, RootOk m mn.toNat s
  /-- The trees fit. -/
  room : placeOf m mn.toNat n.toNat n.toNat ≤ m.size

/-- One root: its level, the address of its tree, and the tree. -/
@[inline] def layOne (m : Mem) (r l at_ stop : UInt64) (h1 : (row r + 1).toNat < m.size)
    (h2 : (row r + 2).toNat < m.size) (h3 : stop.toNat ≤ m.size) (h4 : (at_ + 1).toNat < m.size) :
    Mem :=
  (wipe ((m.set (row r + 1) l h1).set (row r + 2) at_ (by simpa using h2)) at_ stop
    (by simpa using h3)).set (at_ + 1) (freeWord l) (by rw [(wipe_spec ..).1]; simpa using h4)

theorem Laid.next {m0 m : Mem} {mn n r l at_ stop : UInt64} (hf : Fit m0 mn n)
    (hl : Laid m0 m mn.toNat n.toNat r.toNat) (hr : r.toNat < n.toNat)
    (h1 : (row r + 1).toNat = 7 + 3 * r.toNat) (h2 : (row r + 2).toNat = 8 + 3 * r.toNat)
    (el : l.toNat = orderIn m0 r.toNat - mn.toNat)
    (ea : at_.toNat = placeOf m0 mn.toNat n.toNat r.toNat)
    (es : stop.toNat = at_.toNat + 2 ^ (l.toNat + 1)) (e1 : (at_ + 1).toNat = at_.toNat + 1)
    (b1 b2 b3 b4) : Laid m0 (layOne m r l at_ stop b1 b2 b3 b4) mn.toNat n.toNat (r.toNat + 1) := by
  have hbase := placeOf_le m0 mn.toNat n.toNat r.toNat fun s hs => (hf.roots s (by omega)).2.2.1
  have hl30 := (hf.roots _ hr).2.2.1
  have h2p : 2 ≤ 2 ^ (l.toNat + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos l.toNat; omega
  have rd : ∀ q, (layOne m r l at_ stop b1 b2 b3 b4).read q =
      if q = at_.toNat + 1 then freeWord l
      else if at_.toNat ≤ q ∧ q < stop.toNat then 0
      else if q = 8 + 3 * r.toNat then at_
      else if q = 7 + 3 * r.toNat then l else m.read q := by
    intro q
    simp only [layOne, Mem.read_set, (wipe_spec ..).2, h1, h2, e1]
  have low : ∀ q, q < 6 + 3 * n.toNat → q ≠ 8 + 3 * r.toNat → q ≠ 7 + 3 * r.toNat →
      (layOne m r l at_ stop b1 b2 b3 b4).read q = m.read q := by
    intro q q1 q2 q3
    rw [rd, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right q2, ite_eq_right q3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [layOne, Mem.size_set, (wipe_spec ..).1]; exact hl.size
  · intro q hq; rw [low q (by omega) (by omega) (by omega)]; exact hl.head q hq
  · intro s hs; rw [low _ (by omega) (by omega) (by omega)]; exact hl.offset s hs
  · intro s hs hrs; rw [low _ (by omega) (by omega) (by omega)]; exact hl.rest s hs (by omega)
  · intro s hs
    unfold levelOf
    by_cases e : s = r.toNat
    · subst e; rw [rd, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl, el]
    · rw [low _ (by omega) (by omega) (by omega)]; exact hl.level s (by omega)
  · intro s hs
    unfold baseOf
    by_cases e : s = r.toNat
    · subst e; rw [rd, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ea]
    · rw [low _ (by omega) (by omega) (by omega)]; exact hl.base s (by omega)
  · intro s hs
    by_cases e : s = r.toNat
    · subst e
      rw [← ea, ← el]
      refine ⟨?_, fun d hd0 hd j hj => ?_⟩
      · rw [rd, ite_eq_left rfl, nodeWord]; simp
      · have hj' := Under.lt ⟨d, hd, hj⟩
        have hj1 : j ≠ 1 := by
          rintro rfl
          have := Nat.div_lt_self (n := 1) (by decide) (Nat.one_lt_two_pow (by omega : d ≠ 0)); omega
        rw [rd, ite_eq_right (by omega), ite_eq_left (by omega)]
    · refine (hl.holds s (by omega)).frame fun j hj => ?_
      have hj' := hj.lt
      have hsb := placeOf_le m0 mn.toNat n.toNat s fun s' hs' => (hf.roots s' (by omega)).2.2.1
      have := placeOf_mono m0 mn.toNat n.toNat (r := s) (s := r.toNat) (by omega)
      rw [rd, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]

/-- Where `lay` stands before root `r`. -/
def Laying (m0 m : Mem) (mn n r at_ : UInt64) : Prop :=
  Fit m0 mn n ∧ Laid m0 m mn.toNat n.toNat r.toNat ∧ r.toNat ≤ n.toNat ∧
    at_.toNat = placeOf m0 mn.toNat n.toNat r.toNat ∧ m0.size < 2 ^ 64

/-- The addresses that `lay` uses for root `r`. -/
theorem Laying.facts {m0 m : Mem} {mn n r at_ : UInt64} (h : Laying m0 m mn n r at_)
    (hr : r.toNat < n.toNat) :
    (row r + 1).toNat = 7 + 3 * r.toNat ∧ (row r + 2).toNat = 8 + 3 * r.toNat ∧
      8 + 3 * r.toNat < m.size ∧
      ((m.read (7 + 3 * r.toNat)) - mn).toNat = orderIn m0 r.toNat - mn.toNat ∧
      (at_ + single (m.read (7 + 3 * r.toNat) - mn + 1)).toNat =
        at_.toNat + 2 ^ ((m.read (7 + 3 * r.toNat) - mn).toNat + 1) ∧
      (at_ + single (m.read (7 + 3 * r.toNat) - mn + 1)).toNat ≤ m.size ∧
      (at_ + 1).toNat = at_.toNat + 1 ∧ at_.toNat + 1 < m.size := by
  obtain ⟨hf, hl, -, ha, hz⟩ := h
  have := hf.few; have hrm := hf.room; have hs := hl.size
  have hok := hf.roots _ hr
  have hbase := placeOf_le m0 mn.toNat n.toNat r.toNat fun s hs => (hf.roots s (by omega)).2.2.1
  have e0 : (row r).toNat = 6 + 3 * r.toNat := by
    unfold row; simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have hnx : placeOf m0 mn.toNat n.toNat r.toNat + 2 ^ (orderIn m0 r.toNat - mn.toNat + 1) ≤
      m0.size := Nat.le_trans (placeOf_mono m0 mn.toNat n.toNat hr) hrm
  have eo : (m.read (7 + 3 * r.toNat)).toNat = orderIn m0 r.toNat := by
    rw [hl.rest _ hr (Nat.le_refl _)]; rfl
  have el : (m.read (7 + 3 * r.toNat) - mn).toNat = orderIn m0 r.toNat - mn.toNat := by
    rw [toNat_sub (by rw [UInt64.le_iff_toNat_le, eo]; exact hok.1), eo]
  have h30 := hok.2.2.1
  have e1 : (m.read (7 + 3 * r.toNat) - mn + 1).toNat = orderIn m0 r.toNat - mn.toNat + 1 := by
    rw [UInt64.toNat_add, el]; simp; omega
  have es : (at_ + single (m.read (7 + 3 * r.toNat) - mn + 1)).toNat =
      at_.toNat + 2 ^ (orderIn m0 r.toNat - mn.toNat + 1) := by
    have := Nat.two_pow_pos (orderIn m0 r.toNat - mn.toNat)
    rw [UInt64.toNat_add, toNat_single (by omega), e1]; omega
  have h2p : 2 ≤ 2 ^ (orderIn m0 r.toNat - mn.toNat + 1) := by
    rw [Nat.pow_succ]; have := Nat.two_pow_pos (orderIn m0 r.toNat - mn.toNat); omega
  have ea : (at_ + 1).toNat = at_.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  refine ⟨by rw [UInt64.toNat_add, e0]; simp; omega, by rw [UInt64.toNat_add, e0]; simp; omega,
    by omega, el, by rw [es, el], by omega, ea, by omega⟩

/-- The same without the caller's memory. -/
theorem Laying.addrs {m0 m : Mem} {mn n r at_ : UInt64} (h : Laying m0 m mn n r at_)
    (hr : r.toNat < n.toNat) :
    (row r + 1).toNat = 7 + 3 * r.toNat ∧ (row r + 2).toNat = 8 + 3 * r.toNat ∧
      8 + 3 * r.toNat < m.size ∧
      (at_ + single (m.read (7 + 3 * r.toNat) - mn + 1)).toNat =
        at_.toNat + 2 ^ ((m.read (7 + 3 * r.toNat) - mn).toNat + 1) ∧
      (at_ + single (m.read (7 + 3 * r.toNat) - mn + 1)).toNat ≤ m.size ∧
      (at_ + 1).toNat = at_.toNat + 1 ∧ at_.toNat + 1 < m.size :=
  have f := h.facts hr
  ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.2⟩

/-- Writes the trees of the roots from `r` on, the next one at `at_`. -/
def lay (m : Mem) (mn n r at_ : UInt64) (h : ∃ m0, Laying m0 m mn n r at_) : Mem :=
  if hr : r < n then
    have hr' : r.toNat < n.toNat := hr
    have f := h.elim fun _ h => h.addrs hr'
    let l := m.get (row r + 1) (by omega) - mn
    have el : l = m.read (7 + 3 * r.toNat) - mn := by simp only [l, Mem.get_eq, f.1]
    lay (layOne m r l at_ (at_ + single (l + 1)) (by omega) (by omega) (by rw [el]; omega) (by omega))
      mn n (r + 1) (at_ + single (l + 1)) (by
        obtain ⟨m0, h⟩ := h
        have hfew := h.1.few
        have er : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
        refine ⟨m0, h.1, ?_, by omega, ?_, h.2.2.2.2⟩
        · rw [er]
          exact h.2.1.next h.1 hr' f.1 f.2.1 (by rw [el]; exact (h.facts hr').2.2.2.1)
            h.2.2.2.1 (by rw [el]; exact f.2.2.2.1) f.2.2.2.2.2.1 ..
        · rw [er, el, f.2.2.2.1, (h.facts hr').2.2.2.1, h.2.2.2.1]; rfl)
  else m
termination_by n.toNat - r.toNat
decreasing_by have := n.toNat_lt; rw [UInt64.toNat_add]; simp; omega

theorem lay_spec {mn n : UInt64} {m0 : Mem} (m : Mem) (r at_ : UInt64)
    (h : ∃ m0, Laying m0 m mn n r at_) : Laying m0 m mn n r at_ →
    Laid m0 (lay m mn n r at_ h) mn.toNat n.toNat n.toNat := by
  induction m, r, at_, h using lay.induct (mn := mn) (n := n) with
  | case1 m r at_ h hr hr' f l el ih =>
    intro hl
    rw [lay, dite_eq_left hr]
    have hfew := hl.1.few
    have er : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    refine ih ⟨hl.1, ?_, by omega, ?_, hl.2.2.2.2⟩
    · rw [er]
      exact hl.2.1.next hl.1 hr' f.1 f.2.1
        (by rw [el]; exact (hl.facts hr').2.2.2.1) hl.2.2.2.1
        (by rw [el]; exact f.2.2.2.1) f.2.2.2.2.2.1 ..
    · rw [er, el, f.2.2.2.1, (hl.facts hr').2.2.2.1, hl.2.2.2.1]; rfl
  | case2 m r at_ h hr =>
    intro hl
    have hr' : ¬ r.toNat < n.toNat := hr
    rw [lay, dite_eq_right hr]
    have : r.toNat = n.toNat := by have := hl.2.2.1; omega
    rw [← this]; exact this ▸ hl.2.1

/-! ## Starting -/

/-- Memory with room for the words before the table, and how much of it may be
used. -/
structure Roots (len : UInt64) where
  /-- The memory. -/
  mem : Mem
  /-- It has at least this many words. -/
  room : len.toNat ≤ mem.size
  /-- An array's size is the size of something in memory. -/
  small : mem.size < 2 ^ 64
  /-- There are at least the words before the table. -/
  head : 6 ≤ len.toNat

/-- The configuration the caller wrote. -/
noncomputable def configIn (m : Mem) (mn n : UInt64) : Config :=
  ⟨mn.toNat, (List.range n.toNat).map fun r => ⟨offsetOf m r, orderIn m r⟩⟩

/-- Refuses to start for want of memory, and says how much is needed at least. -/
@[inline] def tooLittle (m : Mem) (h : 6 ≤ m.size) (need : UInt64) : Mem :=
  (m.set 1 need (by simp; omega)).set 0 6 (by simp; omega)

/-- Starts a block tree, in memory. -/
def startMem (mn n len : UInt64) (s : Roots len) : Mem :=
  have hs := s.room; have hh := s.head
  let table := 6 + (n + n + n)
  if h1 : n ≤ 65536 then
    have h1' : n.toNat ≤ 65536 := h1
    have et : table.toNat = 6 + 3 * n.toNat := by
      simp only [table, UInt64.toNat_add, UInt64.reduceToNat]; omega
    if h2 : table ≤ len then
      have h2' : table.toNat ≤ len.toNat := h2
      let need := survey s.mem mn n 0 table 0 (by omega) h1'
      if h3 : need = 0 then status s.mem (by omega) 1
      else if h4 : need ≤ len then
        have h4' : need.toNat ≤ len.toNat := h4
        have hl : Laying s.mem s.mem mn n 0 table := by
          have := survey_spec (m := s.mem) (mn := mn) (n := n) (by omega) h1' 0 table 0 (by simp)
            (fun s h => absurd h (by simp)) (by simp [et, placeOf]) (fun h => absurd h (by simp))
          rcases this with h | h
          · exact absurd h.1 h3
          · have h5 : need.toNat = placeOf s.mem mn.toNat n.toNat n.toNat := h.1
            refine ⟨⟨h1', h.2, by omega⟩, ⟨rfl, fun _ _ => rfl, fun _ _ => rfl,
              fun _ _ _ => rfl, ?_, ?_, ?_⟩, by simp, by simp [et, placeOf], s.small⟩ <;>
              exact fun _ h => absurd h (by simp)
        have e := (lay_spec (m0 := s.mem) s.mem 0 table ⟨_, hl⟩ hl).size
        (((lay s.mem mn n 0 table ⟨_, hl⟩).set 4 mn (by simp; omega)).set 5 n (by simp; omega)).set
          0 0 (by simp; omega)
      else tooLittle s.mem (by omega) need
    else tooLittle s.mem (by omega) table
  else status s.mem (by omega) 1

/-- What the core needs of a configuration beyond what the specification does. -/
def Supported (c : Config) : Prop :=
  c.roots.length ≤ 65536 ∧ ∀ r ∈ c.roots, r.order ≤ 63 ∧ r.order - c.minOrder ≤ 30

/-- Words a configuration needs: the table and the trees. -/
noncomputable def wordsOf (c : Config) : Nat :=
  6 + 3 * c.roots.length + (c.roots.map fun r => 2 ^ (r.order - c.minOrder + 1)).sum

theorem placeOf_sum (m : Mem) (mn n : Nat) : ∀ r, placeOf m mn n r = 6 + 3 * n +
    ((List.range r).map fun s => 2 ^ (orderIn m s - mn + 1)).sum := by
  intro r
  induction r with
  | zero => simp [placeOf]
  | succ r ih => simp only [placeOf, ih, List.range_succ, List.map_append, List.sum_append_nat]; simp; omega

theorem wordsOf_configIn (m : Mem) (mn n : UInt64) :
    wordsOf (configIn m mn n) = placeOf m mn.toNat n.toNat n.toNat := by
  rw [placeOf_sum]; simp [wordsOf, configIn, Function.comp_def]

/-- The roots the core can manage are those the specification allows, within its
limits. -/
theorem rootOk_iff {m : Mem} {mn n : UInt64} (hn : n.toNat ≤ 65536) :
    (∀ s < n.toNat, RootOk m mn.toNat s) ↔
      (configIn m mn n).Valid ∧ Supported (configIn m mn n) := by
  constructor
  · intro h
    have hstop : ∀ r s, r < s → s < n.toNat → offsetOf m r + 2 ^ orderIn m r ≤ offsetOf m s := by
      intro r s hrs
      induction s with
      | zero => omega
      | succ s ih =>
        intro hs
        have h1 := (h (s + 1) hs).2.2.2.2 (by omega)
        rw [Nat.add_sub_cancel] at h1
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hrs) with e | e
        · subst e; exact h1
        · have := ih e (by omega); have := Nat.two_pow_pos (orderIn m s); omega
    refine ⟨⟨?_, ?_⟩, by simpa [configIn] using hn, ?_⟩
    · intro b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      obtain ⟨h1, h2, _, h4, _⟩ := h r (List.mem_range.mp hr)
      exact ⟨Nat.mod_eq_zero_of_dvd h4, h1,
        root_below (m.read (6 + 3 * r)).toNat_lt h2 h4⟩
    · simp only [configIn, List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro r s _ hs hrs
      exact hstop r s hrs (List.mem_range.mp hs)
    · intro b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      obtain ⟨_, h2, h3, _⟩ := h r (List.mem_range.mp hr)
      exact ⟨h2, h3⟩
  · rintro ⟨⟨h1, h2⟩, _, h3⟩ s hs
    have hm : (⟨offsetOf m s, orderIn m s⟩ : Block) ∈ (configIn m mn n).roots :=
      List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩
    obtain ⟨a1, a2, _⟩ := h1 _ hm
    obtain ⟨b1, b2⟩ := h3 _ hm
    refine ⟨a2, b1, b2, Nat.dvd_of_mod_eq_zero a1, fun h0 => ?_⟩
    rw [List.pairwise_iff_getElem] at h2
    have := h2 (s - 1) s (by simp [configIn]; omega) (by simpa [configIn] using hs) (by omega)
    simpa [configIn, Block.Before, Block.stop, Block.size] using this

/-- What `startMem` leaves behind. -/
theorem startMem_spec (mn n len : UInt64) (s : Roots len) :
    let c := configIn s.mem mn n
    ((startMem mn n len s).read 0 = 0 ∧ c.Valid ∧ Supported c ∧ wordsOf c ≤ len.toNat ∧
        Wf (startMem mn n len s) ∧ stateOf (startMem mn n len s) = ⟨c.minOrder, c.roots.map (·, .free)⟩) ∨
      ((startMem mn n len s).read 0 = 1 ∧ ¬ (c.Valid ∧ Supported c)) ∨
      ((startMem mn n len s).read 0 = 6 ∧ len.toNat < wordsOf c ∧
        ((startMem mn n len s).read 1).toNat ≤ wordsOf c ∧
        len.toNat < ((startMem mn n len s).read 1).toNat) := by
  intro c
  have hs := s.room; have hh := s.head; have hz := s.small
  by_cases h1 : n ≤ 65536
  rotate_left
  · refine .inr (.inl ⟨by unfold startMem; simp only; rw [dite_eq_right h1, read_status], ?_⟩)
    rintro ⟨_, h2, _⟩
    exact h1 (by rw [UInt64.le_iff_toNat_le]; simpa [c, configIn] using h2)
  have h1' : n.toNat ≤ 65536 := h1
  have et : (6 + (n + n + n)).toNat = 6 + 3 * n.toNat := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have hw : wordsOf c = placeOf s.mem mn.toNat n.toNat n.toNat := wordsOf_configIn ..
  by_cases h2 : 6 + (n + n + n) ≤ len
  rotate_left
  · have h2' : ¬ (6 + (n + n + n)).toNat ≤ len.toNat := h2
    have hle : 6 + 3 * n.toNat ≤ wordsOf c := by rw [hw, placeOf_sum]; omega
    refine .inr (.inr ?_)
    have e : startMem mn n len s = tooLittle s.mem (by omega) (6 + (n + n + n)) := by
      unfold startMem; simp only; rw [dite_eq_left h1, dite_eq_right h2]
    rw [e]
    refine ⟨by simp [tooLittle, Mem.read_set], by omega, ?_, ?_⟩ <;>
      simp only [tooLittle, Mem.read_set, UInt64.reduceToNat] <;>
      rw [ite_eq_right (by decide), ite_eq_left trivial, et] <;> omega
  have h2' : (6 + (n + n + n)).toNat ≤ len.toNat := h2
  have sv := survey_spec (m := s.mem) (mn := mn) (n := n) (by omega) h1' 0 (6 + (n + n + n)) 0
    (by simp) (fun s h => absurd h (by simp)) (by simp [et, placeOf]) (fun h => absurd h (by simp))
  rcases sv with ⟨h3, r, hr, hbad⟩ | ⟨h3, hok⟩
  · refine .inr (.inl ⟨?_, fun hc => hbad ((rootOk_iff h1').mpr hc r hr)⟩)
    unfold startMem; simp only
    rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, read_status]
  have h30 : ¬ survey s.mem mn n 0 (6 + (n + n + n)) 0 (by omega) h1' = 0 := by
    intro e; rw [e, placeOf_sum] at h3; simp at h3; omega
  by_cases h4 : survey s.mem mn n 0 (6 + (n + n + n)) 0 (by omega) h1' ≤ len
  rotate_left
  · have h4' : ¬ (survey s.mem mn n 0 (6 + (n + n + n)) 0 (by omega) h1').toNat ≤ len.toNat := h4
    refine .inr (.inr ?_)
    have e : startMem mn n len s = tooLittle s.mem (by omega)
        (survey s.mem mn n 0 (6 + (n + n + n)) 0 (by omega) h1') := by
      unfold startMem; simp only; rw [dite_eq_left h1, dite_eq_left h2, dite_eq_right h30,
        dite_eq_right h4]
    rw [e]
    refine ⟨by simp [tooLittle, Mem.read_set], by omega, ?_, ?_⟩ <;>
      simp only [tooLittle, Mem.read_set, UInt64.reduceToNat] <;>
      rw [ite_eq_right (by decide), ite_eq_left trivial] <;> omega
  have h4' : (survey s.mem mn n 0 (6 + (n + n + n)) 0 (by omega) h1').toNat ≤ len.toNat := h4
  have hf : Fit s.mem mn n := ⟨h1', hok, by omega⟩
  have hl : Laying s.mem s.mem mn n 0 (6 + (n + n + n)) := by
    refine ⟨hf, ⟨rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => rfl, ?_, ?_, ?_⟩, by simp, by simp [et, placeOf], s.small⟩ <;>
      exact fun _ h => absurd h (by simp)
  have L := lay_spec (m0 := s.mem) s.mem 0 (6 + (n + n + n)) ⟨_, hl⟩ hl
  obtain ⟨m, hm⟩ : ∃ m, m = startMem mn n len s := ⟨_, rfl⟩
  have e := hm
  unfold startMem at e; simp only at e
  rw [dite_eq_left h1, dite_eq_left h2, dite_eq_right h30, dite_eq_left h4] at e
  rw [← hm]
  have es : m.size = s.mem.size := by rw [e]; simpa using L.size
  have r0 : m.read 0 = 0 := by rw [e]; simp [Mem.read_set]
  have r4 : m.read 4 = mn := by rw [e]; simp [Mem.read_set]
  have r5 : m.read 5 = n := by rw [e]; simp [Mem.read_set]
  have rq : ∀ q, 6 ≤ q → m.read q = (lay s.mem mn n 0 (6 + (n + n + n)) ⟨_, hl⟩).read q := by
    intro q hq; rw [e]; simp only [Mem.read_set, UInt64.reduceToNat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  clear e hm
  have en : count m = n.toNat := by unfold count; rw [r5]
  have em : minOf m = mn.toNat := by unfold minOf; rw [r4]
  have eo : ∀ r < n.toNat, offsetOf m r = offsetOf s.mem r := by
    intro r hr; unfold offsetOf; rw [rq _ (by omega), L.offset r hr]
  have el : ∀ r < n.toNat, levelOf m r = orderIn s.mem r - mn.toNat := by
    intro r hr; rw [← L.level r hr]; unfold levelOf; rw [rq _ (by omega)]
  have eb : ∀ r < n.toNat, baseOf m r = placeOf s.mem mn.toNat n.toNat r := by
    intro r hr; rw [← L.base r hr]; unfold baseOf; rw [rq _ (by omega)]
  have low : ∀ r < n.toNat, 6 + 3 * n.toNat ≤ placeOf s.mem mn.toNat n.toNat r := fun r hr =>
    (placeOf_le s.mem mn.toNat n.toNat r fun q hq => (hok q (by omega)).2.2.1).1
  have eh : ∀ r < n.toNat, Holds m (baseOf m r) 1 (levelOf m r) .free := by
    intro r hr
    rw [eb r hr, el r hr]
    exact (L.holds r hr).frame fun j _ => rq _ (by have := low r hr; omega)
  have etr : ∀ r < n.toNat, treeOf m r = .free := fun r hr =>
    (eh r hr).treeAt_eq (by rw [el r hr]; exact (hok r hr).2.2.1)
  have ert : ∀ r < n.toNat, rootOf m r = ⟨offsetOf s.mem r, orderIn s.mem r⟩ := by
    intro r hr; unfold rootOf; rw [eo r hr, el r hr, em]
    congr 1; have := (hok r hr).1; omega
  have est : stateOf m = ⟨c.minOrder, c.roots.map (·, .free)⟩ := by
    simp only [stateOf, en, em, c, configIn, List.map_map]
    congr 1
    exact List.map_congr_left fun r hr => by
      have hr := List.mem_range.mp hr
      simp [ert r hr, etr r hr]
  have hv := (rootOk_iff h1').mp hok
  refine .inl ⟨r0, hv.1, hv.2, by omega, ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, est⟩
  · intro r hr; rw [en] at hr; rw [el r hr, em]; have := hok r hr; unfold RootOk at this; omega
  · intro r hr; rw [en] at hr
    have h5 := placeOf_mono s.mem mn.toNat n.toNat hr
    have h6 := (hok r hr).2.2.1
    rw [eb r hr, el r hr]
    exact ⟨by omega, by omega, h6⟩
  · intro r hr; rw [en] at hr; rw [en, eb r hr]; exact low r hr
  · intro r q hrq hq; rw [en] at hq
    rw [eb r (by omega), el r (by omega), eb q hq]; exact placeOf_mono _ _ _ hrq
  · intro r hr; rw [en] at hr; rw [etr r hr]; exact eh r hr
  · have : (stateOf m).config = c := by
      rw [est]; simp [State.config, Function.comp_def]
    rw [this]; exact hv.1

/-- Starts a block tree over the roots in the table. The memory holds one exactly
when the status is 0; see `startMem_spec`. -/
@[export cada_tree_start]
def start (mn n len : UInt64) (s : Roots len) : Mem := startMem mn n len s

end Cada.Core.BlockTree

-- SPDX-License-Identifier: MIT
import Cada.Core.HeapFree

/-!
# Region heap: an empty heap

The caller starts a block tree, writes the order of each class's slab and its budget
in the class's words, and calls `start`. This module checks that configuration and
sets up a heap with no slab. `HeapReserve` then takes the slabs that are in reserve.
-/

namespace Cada.Core.Heap

open Cada.Core.BlockTree
open Cada.Heap (Slab State Config classSize)

/-! ## Room for the heap's words -/

/-- The words of a heap whose tree ends at `e`, with pages of order `mn`. -/
noncomputable def heapWords (e mn : Nat) : Nat := e + 2561 + 5 * (e / 2) + e / 2 * 2 ^ (mn - 9)

/-- The heap's words fit in `len`. No step overflows. -/
def FitsIn (len e mn : UInt64) : Prop :=
  let n := e >>> (1 : UInt64)
  let r := len - e - 2561
  let q := r - (n <<< (2 : UInt64))
  e ≤ len ∧ 2561 ≤ len - e ∧ n ≤ r >>> (2 : UInt64) ∧ n ≤ q ∧ n ≤ (q - n) >>> (mn - 9)

@[inline] instance (len e mn : UInt64) : Decidable (FitsIn len e mn) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem fitsIn_iff {len e mn : UInt64} (h9 : 9 ≤ mn.toNat) (h63 : mn.toNat ≤ 63) :
    FitsIn len e mn ↔ heapWords e.toNat mn.toNat ≤ len.toNat := by
  have em : (mn - 9).toNat = mn.toNat - 9 :=
    toNat_sub (by rw [UInt64.le_iff_toNat_le]; exact h9)
  have eh : (e >>> (1 : UInt64)).toNat = e.toNat / 2 := by rw [toNat_shr (by decide)]; rfl
  have hp := Nat.two_pow_pos (mn.toNat - 9)
  unfold FitsIn heapWords
  simp only [UInt64.le_iff_toNat_le]
  by_cases h1 : e.toNat ≤ len.toNat
  rotate_left
  · exact ⟨fun h => absurd h.1 h1, fun h => by omega⟩
  have e1 : (len - e).toNat = len.toNat - e.toNat := toNat_sub h1
  by_cases h2 : 2561 ≤ len.toNat - e.toNat
  rotate_left
  · constructor
    · intro h; have := h.2.1; rw [e1] at this; exact absurd this h2
    · intro h; omega
  have e2 : (len - e - 2561).toNat = len.toNat - e.toNat - 2561 := by
    rw [toNat_sub (by rw [UInt64.le_iff_toNat_le, e1]; exact h2), e1]; rfl
  by_cases h3 : e.toNat / 2 ≤ (len.toNat - e.toNat - 2561) / 4
  rotate_left
  · constructor
    · intro h; have := h.2.2.1
      rw [eh, toNat_shr (by decide), e2] at this; exact absurd this h3
    · intro h; omega
  have e3 : ((e >>> (1 : UInt64)) <<< (2 : UInt64) : UInt64).toNat = 4 * (e.toNat / 2) := by
    rw [UInt64.toNat_shiftLeft, eh]
    simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]
    have := len.toNat_lt
    omega
  have e4 : (len - e - 2561 - ((e >>> (1 : UInt64)) <<< (2 : UInt64))).toNat =
      len.toNat - e.toNat - 2561 - 4 * (e.toNat / 2) := by
    rw [toNat_sub (by rw [UInt64.le_iff_toNat_le, e2, e3]; omega), e2, e3]
  by_cases h4 : e.toNat / 2 ≤ len.toNat - e.toNat - 2561 - 4 * (e.toNat / 2)
  rotate_left
  · constructor
    · intro h; have := h.2.2.2.1; rw [eh, e4] at this; exact absurd this h4
    · intro h; omega
  have e5 : (len - e - 2561 - ((e >>> (1 : UInt64)) <<< (2 : UInt64)) - (e >>> (1 : UInt64))).toNat =
      len.toNat - e.toNat - 2561 - 4 * (e.toNat / 2) - e.toNat / 2 := by
    rw [toNat_sub (by rw [UInt64.le_iff_toNat_le, eh, e4]; exact h4), e4, eh]
  rw [e1, eh, toNat_shr (by decide), e2, e4, toNat_shr (by omega), e5, em]
  constructor
  · intro h
    have := (Nat.le_div_iff_mul_le hp).mp h.2.2.2.2; omega
  · intro h
    exact ⟨h1, h2, h3, h4, (Nat.le_div_iff_mul_le hp).mpr (by omega)⟩

/-! ## The classes -/

/-- The part of a valid configuration that is about class `c`. -/
def RowValid (m : Mem) (e c : Nat) : Prop := minOf m ≤ (rowOf m e c 0).toNat ∧
  0 < 2 ^ (rowOf m e c 0).toNat / classSize c ∧ 2 ^ (rowOf m e c 0).toNat / classSize c ≤ 65536

theorem order_small {k c : Nat} (hc : c < 512) (h : 2 ^ k / classSize c ≤ 65536) : k ≤ 28 := by
  refine Nat.le_of_not_lt fun hk => ?_
  have h1 : 2 ^ 29 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have h2 : 2 ^ 29 / classSize c ≤ 2 ^ k / classSize c := Nat.div_le_div_right h1
  have h3 : 2 ^ 29 / 4096 ≤ 2 ^ 29 / classSize c := Nat.div_le_div_left
    (by unfold classSize Cada.Heap.smallStep; omega) (Cada.Heap.classSize_pos c)
  omega

/-- `b / n`, rounded up. -/
@[inline] def ceilDiv (b n : UInt64) : UInt64 :=
  let q := b / n
  if q * n = b then q else q + 1

theorem toNat_ceilDiv {b n : UInt64} (h : 0 < n.toNat) :
    (ceilDiv b n).toNat = (b.toNat + n.toNat - 1) / n.toNat := by
  have hb := b.toNat_lt
  have h1 : (b / n * n).toNat = b.toNat / n.toNat * n.toNat := by
    rw [UInt64.toNat_mul, UInt64.toNat_div]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) hb)
  have h2 := Nat.div_add_mod b.toNat n.toNat
  have h3 := Nat.mod_lt b.toNat h
  rw [Nat.mul_comm] at h2
  unfold ceilDiv
  simp only
  split
  next he =>
    have he := congrArg UInt64.toNat he
    rw [h1] at he
    rw [UInt64.toNat_div]
    symm
    refine Nat.div_eq_of_lt_le ?_ ?_
    · omega
    · rw [Nat.succ_mul]; omega
  next he =>
    have he : b.toNat / n.toNat * n.toNat ≠ b.toNat := fun x => he (UInt64.toNat_inj.mp (by rw [h1, x]))
    have h4 : 1 < n.toNat := by
      refine Nat.lt_of_not_le fun h => he ?_
      rw [show n.toNat = 1 by omega]; simp
    have h5 : b.toNat / n.toNat ≤ b.toNat / 2 := Nat.div_le_div_left h4 (by decide)
    have e1 : (b / n + 1).toNat = b.toNat / n.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_div]; simp; omega
    rw [e1]
    symm
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul, Nat.succ_mul]; omega

/-- Stores what a class starts with: its slots, its reserve, no slab and no list. -/
@[inline] def setClass (m : Mem) (e c n r : UInt64) (h : Space m e.toNat) (hc : c.toNat < 512) :
    Mem :=
  let m1 := setRow m e c 1 n h hc (by decide)
  have h1 := (h.low (setRow_spec h hc (by decide) n).1).1
  let m2 := setRow m1 e c 2 r h1 hc (by decide)
  have h2 := (h1.low (setRow_spec h1 hc (by decide) r).1).1
  let m3 := setRow m2 e c 3 0 h2 hc (by decide)
  have h3 := (h2.low (setRow_spec h2 hc (by decide) 0).1).1
  setRow m3 e c 4 0 h3 hc (by decide)

theorem setClass_spec {m : Mem} {e c n r : UInt64} (h : Space m e.toNat) (hc : c.toNat < 512) :
    let m' := setClass m e c n r h hc
    Low m m' e.toNat ∧ (∀ c' < 512, c' ≠ c.toNat → ∀ f < 5, rowOf m' e.toNat c' f =
      rowOf m e.toNat c' f) ∧ rowOf m' e.toNat c.toNat 0 = rowOf m e.toNat c.toNat 0 ∧
      rowOf m' e.toNat c.toNat 1 = n ∧ rowOf m' e.toNat c.toNat 2 = r ∧
      rowOf m' e.toNat c.toNat 3 = 0 ∧ rowOf m' e.toNat c.toNat 4 = 0 ∧
      ∀ q, e.toNat + 2561 ≤ q → m'.read q = m.read q := by
  obtain ⟨a1, a2, _, a3⟩ := setRow_spec h hc (f := 1) (by decide) n
  have h1 := (h.low a1).1
  obtain ⟨b1, b2, _, b3⟩ := setRow_spec h1 hc (f := 2) (by decide) r
  have h2 := (h1.low b1).1
  obtain ⟨c1, c2, _, c3⟩ := setRow_spec h2 hc (f := 3) (by decide) 0
  have h3 := (h2.low c1).1
  obtain ⟨d1, d2, _, d3⟩ := setRow_spec h3 hc (f := 4) (by decide) 0
  have key : ∀ c' f, c' < 512 → f < 5 → rowOf (setClass m e c n r h hc) e.toNat c' f =
      if c' = c.toNat ∧ f = 4 then 0 else if c' = c.toNat ∧ f = 3 then 0 else
      if c' = c.toNat ∧ f = 2 then r else if c' = c.toNat ∧ f = 1 then n else
        rowOf m e.toNat c' f := by
    intro c' f hc' hf
    simp only [setClass]
    rw [d2 c' f hc' hf, c2 c' f hc' hf, b2 c' f hc' hf, a2 c' f hc' hf]; rfl
  refine ⟨((a1.trans b1).trans c1).trans d1, fun c' hc' hn f hf => ?_, ?_, ?_, ?_, ?_, ?_,
    fun q hq => (d3 q hq).trans ((c3 q hq).trans ((b3 q hq).trans (a3 q hq)))⟩
  · rw [key c' f hc' hf]; simp [hn]
  all_goals rw [key _ _ hc (by decide)]; simp

/-- Checks each class from `c` on, and stores what it starts with. -/
def setClasses (m : Mem) (e c : UInt64) (h : Space m e.toNat) : Mem :=
  have h4 : 4 < m.size := by have := h.six; have := h.size; omega
  if hc : c < 512 then
    let o := getRow m e c 0 h (UInt64.lt_iff_toNat_lt.mp hc) (by decide)
    if m.get 4 h4 ≤ o ∧ o ≤ 28 then
      let n := single o / sizeOf c
      if n ≠ 0 ∧ n ≤ 65536 then
        let r := ceilDiv (getRow m e c 2 h (UInt64.lt_iff_toNat_lt.mp hc) (by decide)) n
        setClasses (setClass m e c n r h (UInt64.lt_iff_toNat_lt.mp hc)) e (c + 1)
          (h.low (setClass_spec h (UInt64.lt_iff_toNat_lt.mp hc)).1).1
      else status m (by omega) 1
    else status m (by omega) 1
  else status m (by omega) 0
termination_by 512 - c.toNat
decreasing_by
  have hc' : c.toNat < 512 := hc
  rw [UInt64.toNat_add]; simp; omega

theorem setClasses_spec {m : Mem} {e c : UInt64} (h : Space m e.toNat) :
    let m' := setClasses m e c h
    (m'.read 0 = 0 ∧ Low m m' e.toNat ∧ (∀ q, e.toNat + 2561 ≤ q → m'.read q = m.read q) ∧
      (∀ c' < 512, c' < c.toNat → ∀ f < 5, rowOf m' e.toNat c' f = rowOf m e.toNat c' f) ∧
      ∀ c' < 512, c.toNat ≤ c' → RowValid m e.toNat c' ∧
        rowOf m' e.toNat c' 0 = rowOf m e.toNat c' 0 ∧
        (rowOf m' e.toNat c' 1).toNat = 2 ^ (rowOf m e.toNat c' 0).toNat / classSize c' ∧
        (rowOf m' e.toNat c' 2).toNat = ((rowOf m e.toNat c' 2).toNat +
          2 ^ (rowOf m e.toNat c' 0).toNat / classSize c' - 1) /
            (2 ^ (rowOf m e.toNat c' 0).toNat / classSize c') ∧
        rowOf m' e.toNat c' 3 = 0 ∧ rowOf m' e.toNat c' 4 = 0) ∨
    (m'.read 0 = 1 ∧ ∃ c' < 512, ¬ RowValid m e.toNat c') := by
  induction m, c, h using setClasses.induct (e := e) with
  | case1 m c h h4 hc o ho n hn r ih =>
    have hc' : c.toNat < 512 := hc
    have eo : o.toNat = (rowOf m e.toNat c.toNat 0).toNat := by simp only [o, getRow_eq]; rfl
    have ho1 : minOf m ≤ o.toNat := by have := ho.1; rw [Mem.get_eq] at this; exact this
    have ho2 : o.toNat ≤ 28 := ho.2
    have en : n.toNat = 2 ^ (rowOf m e.toNat c.toNat 0).toNat / classSize c.toNat := by
      simp only [n]; rw [UInt64.toNat_div, toNat_single (by omega), toNat_sizeOf hc', eo]
    have hn1 : 0 < n.toNat := Nat.pos_of_ne_zero fun x => hn.1 (eq_zero_iff.mpr x)
    have hn2 : n.toNat ≤ 65536 := hn.2
    have hv : RowValid m e.toNat c.toNat := ⟨by rw [← eo]; exact ho1, by rw [← en]; exact hn1,
      by rw [← en]; exact hn2⟩
    have er : r.toNat = ((rowOf m e.toNat c.toNat 2).toNat + n.toNat - 1) / n.toNat := by
      simp only [r]; rw [toNat_ceilDiv hn1, getRow_eq]; rfl
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := setClass_spec (n := n) (r := r) h hc'
    have e1 : (c + 1).toNat = c.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have mm : minOf (setClass m e c n r h hc') = minOf m := (h.low s1).2.2.2.1
    have rv : ∀ c' < 512, RowValid (setClass m e c n r h hc') e.toNat c' ↔
        RowValid m e.toNat c' := by
      intro c' h1
      unfold RowValid
      by_cases h2 : c' = c.toNat
      · subst h2; rw [s3, mm]
      · rw [s2 c' h1 h2 0 (by decide), mm]
    have em : setClasses m e c h = setClasses (setClass m e c n r h hc') e (c + 1)
        (h.low s1).1 := by
      rw [setClasses, dite_eq_left hc]; exact (ite_eq_left ho).trans (ite_eq_left hn)
    rw [em]
    rw [e1] at ih
    rcases ih with ⟨i1, i2, i5, i3, i4⟩ | ⟨i1, c', h1, i2⟩
    · refine .inl ⟨i1, s1.trans i2, fun q hq => (i5 q hq).trans (s8 q hq), fun c' h1 h2 f hf => ?_, fun c' h1 h2 => ?_⟩
      · rw [i3 c' h1 (by omega) f hf, s2 c' h1 (by omega) f hf]
      · by_cases h3 : c' = c.toNat
        · subst h3
          have i3 := i3 c.toNat h1 (by omega)
          refine ⟨hv, by rw [i3 0 (by decide), s3], by rw [i3 1 (by decide), s4, en],
            by rw [i3 2 (by decide), s5, er, en], by rw [i3 3 (by decide), s6],
            by rw [i3 4 (by decide), s7]⟩
        · have i4 := i4 c' h1 (by omega)
          rw [rv c' h1, s2 c' h1 h3 0 (by decide), s2 c' h1 h3 2 (by decide)] at i4
          exact i4
    · exact .inr ⟨i1, c', h1, fun x => i2 ((rv c' h1).mpr x)⟩
  | case2 m c h h4 hc o ho n hn =>
    have hc' : c.toNat < 512 := hc
    have eo : o.toNat = (rowOf m e.toNat c.toNat 0).toNat := by simp only [o, getRow_eq]; rfl
    have ho2 : o.toNat ≤ 28 := ho.2
    have en : n.toNat = 2 ^ (rowOf m e.toNat c.toNat 0).toNat / classSize c.toNat := by
      simp only [n]; rw [UInt64.toNat_div, toNat_single (by omega), toNat_sizeOf hc', eo]
    have em : setClasses m e c h = status m (by omega) 1 := by
      rw [setClasses, dite_eq_left hc]; exact (ite_eq_left ho).trans (ite_eq_right hn)
    rw [em]
    refine .inr ⟨read_status .., _, hc', fun x => hn ⟨fun h0 => ?_, ?_⟩⟩
    · have := x.2.1; rw [← en, h0] at this; exact absurd this (by decide)
    · have := x.2.2; rw [← en] at this; exact this
  | case3 m c h h4 hc o ho =>
    have hc' : c.toNat < 512 := hc
    have eo : o.toNat = (rowOf m e.toNat c.toNat 0).toNat := by simp only [o, getRow_eq]; rfl
    have em : setClasses m e c h = status m (by omega) 1 := by
      rw [setClasses, dite_eq_left hc]; exact ite_eq_right ho
    rw [em]
    refine .inr ⟨read_status .., _, hc', fun x => ho ⟨?_, ?_⟩⟩
    · rw [Mem.get_eq]; have := x.1; rw [← eo] at this; exact this
    · have := order_small hc' x.2.2; rw [← eo] at this; exact this
  | case4 m c h h4 hc =>
    have hc' : ¬ c.toNat < 512 := hc
    have em : setClasses m e c h = status m (by omega) 0 := by rw [setClasses, dite_eq_right hc]
    have hq := status_quiet (m := m) (by omega) 0
    rw [em]
    refine .inl ⟨read_status .., .of_quiet _ hq,
      fun q hx => hq.2 q (by have := h.six; omega), fun c' _ _ f _ => ?_, fun c' _ _ => by omega⟩
    exact hq.2 _ (by have := h.six; omega)

theorem setClasses_size {m : Mem} {e c : UInt64} (h : Space m e.toNat) :
    (setClasses m e c h).size = m.size := by
  induction m, c, h using setClasses.induct (e := e) with
  | case1 m c h h4 hc o ho n hn r ih =>
    rw [setClasses, dite_eq_left hc]
    refine (congrArg Mem.size ((ite_eq_left ho).trans (ite_eq_left hn))).trans (ih.trans ?_)
    exact (setClass_spec h hc).1.size
  | case2 m c h h4 hc o ho n hn =>
    rw [setClasses, dite_eq_left hc]
    exact (congrArg Mem.size ((ite_eq_left ho).trans (ite_eq_right hn))).trans (status_quiet _ 1).1
  | case3 m c h h4 hc o ho =>
    rw [setClasses, dite_eq_left hc]
    exact (congrArg Mem.size (ite_eq_right ho)).trans (status_quiet _ 1).1
  | case4 m c h h4 hc => rw [setClasses, dite_eq_right hc]; exact (status_quiet _ 0).1

/-! ## The pages -/

/-- Clears the links of each page from `g` to `n`. -/
def clearLinks (m : Mem) (e g n : UInt64) (h : Space m e.toNat) (hn : n.toNat ≤ e.toNat / 2) :
    Mem :=
  if hg : g < n then
    have hg' : g.toNat < e.toNat / 2 := Nat.lt_of_lt_of_le hg hn
    let m1 := setRec m e g 3 0 h hg' (by decide)
    have h1 := (h.low (setRec_spec h hg' (by decide) 0).1).1
    let m2 := setRec m1 e g 4 0 h1 hg' (by decide)
    clearLinks m2 e (g + 1) n (h1.low (setRec_spec h1 hg' (by decide) 0).1).1 hn
  else m
termination_by n.toNat - g.toNat
decreasing_by
  have hg' : g.toNat < n.toNat := hg
  have := n.toNat_lt
  rw [UInt64.toNat_add]; simp; omega

theorem clearLinks_spec {m : Mem} {e g n : UInt64} (h : Space m e.toNat)
    (hn : n.toNat ≤ e.toNat / 2) : let m' := clearLinks m e g n h hn
    Low m m' e.toNat ∧ (∀ c f, c < 512 → f < 5 → rowOf m' e.toNat c f = rowOf m e.toNat c f) ∧
      ∀ x < n.toNat, recOf m' e.toNat x 3 = (if g.toNat ≤ x then 0 else recOf m e.toNat x 3) ∧
        recOf m' e.toNat x 4 = if g.toNat ≤ x then 0 else recOf m e.toNat x 4 := by
  induction m, g, h using clearLinks.induct (e := e) (n := n) (hn := hn) with
  | case1 m g h hg hg' m1 h1 m2 ih =>
    have hg2 : g.toNat < n.toNat := hg
    have := n.toNat_lt
    have e1 : (g + 1).toNat = g.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    obtain ⟨a1, a2, a3, _⟩ := setRec_spec h hg' (f := 3) (by decide) 0
    obtain ⟨b1, b2, b3, _⟩ := setRec_spec h1 hg' (f := 4) (by decide) 0
    obtain ⟨i1, i2, i3⟩ := ih
    have em : clearLinks m e g n h hn = clearLinks m2 e (g + 1) n (h1.low b1).1 hn := by
      rw [clearLinks, dite_eq_left hg]
    rw [em]
    refine ⟨(a1.trans b1).trans i1, fun c f hc hf => ?_, fun x hx => ?_⟩
    · rw [i2 c f hc hf]; exact (b2 c f hc hf).trans (a2 c f hc hf)
    · obtain ⟨j1, j2⟩ := i3 x hx
      rw [j1, j2, e1]
      have k3 : recOf m2 e.toNat x 3 = if x = g.toNat then 0 else recOf m e.toNat x 3 := by
        show recOf (setRec ..) _ _ _ = _
        rw [b3 x 3 (by decide), ite_eq_right (by simp)]
        show recOf (setRec ..) _ _ _ = _
        rw [a3 x 3 (by decide)]; simp
      have k4 : recOf m2 e.toNat x 4 = if x = g.toNat then 0 else recOf m e.toNat x 4 := by
        show recOf (setRec ..) _ _ _ = _
        rw [b3 x 4 (by decide)]
        by_cases hx : x = g.toNat
        · rw [ite_eq_left ⟨hx, rfl⟩, ite_eq_left hx]
        · rw [ite_eq_right (fun h => hx h.1), ite_eq_right hx]
          show recOf (setRec ..) _ _ _ = _
          rw [a3 x 4 (by decide), ite_eq_right (by simp)]
      rw [k3, k4]
      by_cases h5 : g.toNat ≤ x
      · by_cases h6 : x = g.toNat
        · simp [h6]
        · rw [ite_eq_left (by omega), ite_eq_left h5, ite_eq_left (by omega),
            ite_eq_left h5]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right (by omega), ite_eq_right h5, ite_eq_right (by omega), ite_eq_right h5,
          ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact ⟨rfl, rfl⟩
  | case2 m g h hg =>
    have hg2 : ¬ g.toNat < n.toNat := hg
    have em : clearLinks m e g n h hn = m := by rw [clearLinks, dite_eq_right hg]
    rw [em]
    exact ⟨.refl .., fun _ _ _ _ => rfl, fun x hx => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩⟩

/-! ## An empty heap -/

/-- The configuration the caller wrote. -/
noncomputable def configAt (m : Mem) (e ao : Nat) : Config where
  region := (stateOf m).config
  alignOrder := ao
  slabOrder c := (rowOf m e c 0).toNat
  budget c := (rowOf m e c 2).toNat

/-- A configuration with nothing in reserve. -/
noncomputable def bare (cfg : Config) : Config := { cfg with budget := fun _ => 0 }

theorem bare_reserved {cfg : Config} (h : cfg.Valid) {c : Nat} (hc : c < 512) :
    (bare cfg).reserved c = 0 := by
  have h1 : 0 < cfg.slots c := (h.2 c hc).2.1
  show (0 + cfg.slots c - 1) / cfg.slots c = 0
  exact Nat.div_eq_of_lt (by omega)

/-- Stores the region's alignment. -/
@[inline] def setAlign (m : Mem) (e ao : UInt64) (h : Space m e.toNat) : Mem :=
  m.set e ao (by have := h.size; omega)

theorem setAlign_spec {m : Mem} {e ao : UInt64} (h : Space m e.toNat) :
    let m' := setAlign m e ao h
    Space m' e.toNat ∧ stateOf m' = stateOf m ∧ minOf m' = minOf m ∧ m'.read e.toNat = ao ∧
      ∀ q, q ≠ e.toNat → m'.read q = m.read q := by
  intro m'
  have hs := h.size
  have ht := h.trees
  have hd : Demands m e.toNat 0 := ⟨by omega, e.toNat_lt, ht.1, ht.2⟩
  obtain ⟨w1, w2, w3⟩ := h.tree.write hd e ao (Nat.le_refl _) (by omega)
  have hr : ∀ q, q ≠ e.toNat → m'.read q = m.read q := by
    intro q hq; simp only [m', setAlign]; rw [Mem.read_set, ite_eq_right hq]
  have hm : minOf m' = minOf m := by unfold minOf; rw [hr 4 (by have := h.six; omega)]
  have hz : m'.size = m.size := by simp [m', setAlign]
  refine ⟨⟨w1, ?_, by rw [hm]; exact h.page, by rw [hm, hz]; exact hs, by rw [hz]; exact h.word⟩,
    w2, hm, by simp [m', setAlign, Mem.read_set], hr⟩
  show _ = endOf (m.set e ao _)
  rw [endOf_same w3]; exact h.ends

theorem half_eq (e : UInt64) : (e >>> (1 : UInt64)).toNat = e.toNat / 2 := by
  rw [toNat_shr (by decide)]; rfl

/-- Stores the alignment, clears the links, and checks the classes. -/
def emptyHeap (m : Mem) (e ao : UInt64) (h : Space m e.toNat) : Mem :=
  have h1 := (setAlign_spec (ao := ao) h).1
  have hn : (e >>> (1 : UInt64)).toNat ≤ e.toNat / 2 := by rw [half_eq]; exact Nat.le_refl _
  setClasses (clearLinks (setAlign m e ao h) e 0 (e >>> (1 : UInt64)) h1 hn) e 0
    (h1.low (clearLinks_spec h1 hn).1).1

theorem emptyHeap_size {m : Mem} {e ao : UInt64} (h : Space m e.toNat) :
    (emptyHeap m e ao h).size = m.size := by
  unfold emptyHeap
  simp only
  rw [setClasses_size, (clearLinks_spec _ _).1.size]; simp [setAlign]

theorem emptyHeap_spec {m : Mem} {e ao : UInt64} (h : Space m e.toNat)
    (hl : (stateOf m).live = []) (ha : ao.toNat ≤ 63) : let m' := emptyHeap m e ao h
    let cfg := configAt m e.toNat ao.toNat
    (m'.read 0 = 0 ∧ cfg.Valid ∧ Repr m' e.toNat ⟨bare cfg, stateOf m, [], []⟩ ∧
      ∀ c < 512, (rowOf m' e.toNat c 2).toNat = cfg.reserved c) ∨
    (m'.read 0 = 1 ∧ ¬ cfg.Valid) := by
  intro m' cfg
  obtain ⟨a1, a2, a3, a4, a5⟩ := setAlign_spec (ao := ao) h
  have hn : (e >>> (1 : UInt64)).toNat ≤ e.toNat / 2 := by rw [half_eq]; exact Nat.le_refl _
  obtain ⟨b1, b2, b3⟩ := clearLinks_spec (g := 0) a1 hn
  have h2 := a1.low b1
  have hs := setClasses_spec (c := 0) h2.1
  have em : m' = setClasses (clearLinks (setAlign m e ao h) e 0 (e >>> (1 : UInt64)) a1 hn) e 0
    h2.1 := rfl
  rw [← em] at hs
  have hrow : ∀ c < 512, ∀ f < 5, rowOf (clearLinks (setAlign m e ao h) e 0
      (e >>> (1 : UInt64)) a1 hn) e.toNat c f = rowOf m e.toNat c f := by
    intro c hc f hf
    rw [b2 c f hc hf]; exact a5 _ (by omega)
  have hmin : minOf (clearLinks (setAlign m e ao h) e 0 (e >>> (1 : UInt64)) a1 hn) = minOf m :=
    h2.2.2.2.1.trans a3
  have hv : cfg.Valid ↔ ∀ c < 512, RowValid (clearLinks (setAlign m e ao h) e 0
      (e >>> (1 : UInt64)) a1 hn) e.toNat c := by
    constructor
    · intro hv c hc
      have := hv.2 c hc
      unfold RowValid; rw [hrow c hc 0 (by decide), hmin]; exact this
    · intro hv
      refine ⟨h.tree.valid, fun c hc => ?_⟩
      have := hv c hc
      unfold RowValid at this; rw [hrow c hc 0 (by decide), hmin] at this; exact this
  rcases hs with ⟨s1, s2, s5, _, s4⟩ | ⟨s1, c, hc, s2⟩
  · have hvv := hv.mpr fun c hc => (s4 c hc (by simp)).1
    have hsp := h2.1.low s2
    refine .inl ⟨s1, hvv, ?_, fun c hc => ?_⟩
    · -- no page has a link
      have hlinks : ∀ x < e.toNat / 2, nextOf m' e.toNat x = 0 ∧ prevOf m' e.toNat x = 0 := by
        intro x hx
        obtain ⟨t3, t4⟩ := b3 x (by rw [half_eq]; exact hx)
        rw [ite_eq_left (by simp)] at t3 t4
        unfold nextOf prevOf recOf
        rw [s5 _ (by omega), s5 _ (by omega)]
        exact ⟨congrArg _ t4, congrArg _ t3⟩
      have hhead : ∀ c < 512, headOf m' e.toNat c = 0 := by
        intro c hc; unfold headOf; rw [(s4 c hc (by simp)).2.2.2.2.2]; rfl
      have hbig : 0 < e.toNat / 2 := by have := h.six; omega
      have htree : (stateOf m).Invariant := h.tree.invariant
      refine ⟨hsp.1, ⟨fun c hc => by rw [hhead c hc]; exact hbig,
        fun g hg => by rw [(hlinks g hg).2]; exact hbig,
        fun g hg => by rw [(hlinks g hg).1]; exact hbig⟩, ?_, hsp.2.1.trans (h2.2.1.trans a2), ?_,
        fun c hc => ?_, fun _ h => (List.not_mem_nil h).elim,
        fun _ h => (List.not_mem_nil h).elim⟩
      · refine ⟨hvv, htree, rfl, by rw [hl]; exact .refl _,
          fun _ h => (List.not_mem_nil h).elim, fun c hc => ?_⟩
        rw [bare_reserved hvv hc]; exact Nat.zero_le _
      · rw [s2.low _ (by have := h.six; omega) (Nat.le_refl _),
          b1.low _ (by have := h.six; omega) (Nat.le_refl _), a4]
        exact ⟨rfl, ha⟩
      · obtain ⟨_, t1, t2, _, t3, _⟩ := s4 c hc (by simp)
        rw [hrow c hc 0 (by decide)] at t1 t2
        exact ⟨congrArg _ t1, t2, by rw [t3]; rfl, hhead c hc⟩
    · obtain ⟨_, _, _, t, _⟩ := s4 c hc (by simp)
      rw [t, hrow c hc 0 (by decide), hrow c hc 2 (by decide)]; rfl
  · exact .inr ⟨s1, fun x => s2 (hv.mp x c hc)⟩

end Cada.Core.Heap

-- SPDX-License-Identifier: MIT
import Cada.Core.BlockTree

/-!
# Block tree: planning a step

`plan` names the next step towards a free block of some order, and changes
nothing but the answer words. It reads what is free from the top word of each
root, picks the root, and walks down one path. The theorems here say where a walk
ends, in terms of the specification's `freeBlocks`, `region` and `firstMerge`.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree Step State)

/-- Whether bit `q` is set. -/
@[inline] def test (w q : UInt64) : Bool := (w >>> q) &&& 1 ≠ 0

theorem test_eq {w q : UInt64} (hq : q.toNat < 64) : test w q = bit w q.toNat := by
  have : ((w >>> q) &&& 1 ≠ 0) ↔ bit w q.toNat = true := by
    rw [ne_zero_iff_bit]
    constructor
    · rintro ⟨b, _, h⟩
      rw [bit_and, bit_one, bit_shr hq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, rfl⟩ := h; exact h1
    · intro h
      exact ⟨0, by decide, by rw [bit_and, bit_one, bit_shr hq]; simpa using h⟩
  unfold test
  rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact this

/-! ## Over the roots -/

/-- The word at the top of a root's tree. -/
noncomputable def topOf (m : Mem) (r : Nat) : UInt64 := m.read (baseOf m r + 1)

theorem Wf.top {m : Mem} (h : Wf m) {r : UInt64} (hr : r.toNat < count m) :
    (m.read (8 + 3 * r.toNat) + 1).toNat = baseOf m r.toNat + 1 ∧
      baseOf m r.toNat + 1 < m.size := by
  have hm := h.room _ hr
  exact hm.addr (j := 1) rfl rfl (Nat.one_lt_two_pow (by omega))

/-- Everything free in any root from `r` on, and `acc`. -/
def gather (m : Mem) (h : Wf m) (r acc : UInt64) : UInt64 :=
  if hr : r < m.get 5 (by have := h.table; simp; omega) then
    have hr' : r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have ha := h.row hr'
    have ht := h.top hr'
    gather m h (r + 1) (acc ||| m.get (m.get (row r + 2) (by omega) + 1)
      (by rw [Mem.get_eq, ha.2.2.1]; omega))
  else acc
termination_by (count m) - r.toNat
decreasing_by
  have := h.few
  rw [UInt64.toNat_add]; simp; omega

theorem bit_gather {m : Mem} (h : Wf m) (r acc : UInt64) (b : Nat) :
    bit (gather m h r acc) b = true ↔
      bit acc b = true ∨ ∃ s, r.toNat ≤ s ∧ s < count m ∧ bit (topOf m s) b = true := by
  induction r, acc using gather.induct (m := m) (h := h) with
  | case1 r acc hr hr' ha ht ih =>
    have := h.few
    have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [gather, dite_eq_left hr, ih, bit_or, e]
    simp only [Mem.get_eq, ha.2.2.1, ht.1, Bool.or_eq_true]
    constructor
    · rintro ((h1 | h1) | ⟨s, h1, h2, h3⟩)
      · exact .inl h1
      · exact .inr ⟨_, Nat.le_refl _, hr', h1⟩
      · exact .inr ⟨s, by omega, h2, h3⟩
    · rintro (h1 | ⟨s, h1, h2, h3⟩)
      · exact .inl (.inl h1)
      · rcases Nat.eq_or_lt_of_le h1 with e' | e'
        · subst e'; exact .inl (.inr h3)
        · exact .inr ⟨s, by omega, h2, h3⟩
  | case2 r acc hr =>
    have hr' : ¬ r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    rw [gather, dite_eq_right hr]
    exact ⟨.inl, fun h' => h'.resolve_right fun ⟨s, h1, h2, _⟩ => by omega⟩

/-- The first root from `r` on whose top word has bit `q`, or the number of
roots. -/
def firstWith (m : Mem) (h : Wf m) (q r : UInt64) : UInt64 :=
  if hr : r < m.get 5 (by have := h.table; simp; omega) then
    have hr' : r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have ha := h.row hr'
    have ht := h.top hr'
    if test (m.get (m.get (row r + 2) (by omega) + 1) (by rw [Mem.get_eq, ha.2.2.1]; omega)) q
    then r else firstWith m h q (r + 1)
  else r
termination_by (count m) - r.toNat
decreasing_by
  have := h.few
  rw [UInt64.toNat_add]; simp; omega

theorem firstWith_spec {m : Mem} (h : Wf m) {q : UInt64} (hq : q.toNat < 64) (r : UInt64) :
    ((firstWith m h q r).toNat < count m →
      bit (topOf m (firstWith m h q r).toNat) q.toNat = true) ∧
    ∀ s, r.toNat ≤ s → s < (firstWith m h q r).toNat → s < count m →
      bit (topOf m s) q.toNat = false := by
  induction r using firstWith.induct (m := m) (h := h) (q := q) with
  | case1 r hr hr' ha ht hc =>
    rw [firstWith, dite_eq_left hr, ite_eq_left hc]
    rw [test_eq hq] at hc
    simp only [Mem.get_eq, ha.2.2.1, ht.1] at hc
    exact ⟨fun _ => hc, fun s h1 h2 => by omega⟩
  | case2 r hr hr' ha ht hc ih =>
    have := h.few
    have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [firstWith, dite_eq_left hr, ite_eq_right hc]
    rw [test_eq hq] at hc
    simp only [Mem.get_eq, ha.2.2.1, ht.1, Bool.not_eq_true] at hc
    refine ⟨ih.1, fun s h1 h2 h3 => ?_⟩
    rcases Nat.eq_or_lt_of_le h1 with e' | e'
    · subst e'; exact hc
    · exact ih.2 s (by omega) h2 h3
  | case3 r hr =>
    have hr' : ¬ r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    rw [firstWith, dite_eq_right hr]
    exact ⟨fun h' => absurd h' hr', fun s h1 h2 => by omega⟩

/-! ## Down one tree -/

theorem pred_toNat {k : UInt64} (hk : 0 < k.toNat) : (k - 1).toNat = k.toNat - 1 := by
  rw [toNat_sub (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; rfl

theorem InTree.halves' {j k l : UInt64} (h : InTree j.toNat k.toNat l.toNat) (hl : l.toNat ≤ 30)
    (hk : 0 < k.toNat) : InTree (j + j).toNat (k - 1).toNat l.toNat ∧
      InTree (j + j + 1).toNat (k - 1).toNat l.toNat := by
  have hp : j.toNat < 2 ^ 32 := by have := h.small hl; omega
  rw [(toNat_double hp).1, (toNat_double hp).2, pred_toNat hk]; exact h.halves hk

theorem ne_zero_of_pos {k : UInt64} (hk : 0 < k.toNat) : k ≠ 0 := by rintro rfl; simp at hk

/-- Answers with the first merge below node `j`, which is divided and wholly free. -/
def mergeDown (m : Mem) (hs : 4 ≤ m.size) (a j k l x mn : UInt64) (h : Room m a.toNat l.toNat)
    (hj : InTree j.toNat k.toNat l.toNat) : Mem :=
  if hk : 0 < k then
    have hk' : 0 < k.toNat := hk
    have hh := hj.halfAddrs h (ne_zero_of_pos hk')
    have hh' := hj.halves' h.level hk'
    if tag (m.get (a + (j + j)) (by omega)) = 1 ∧ tag (m.get (a + (j + j + 1)) (by omega)) = 1
    then answer m hs 2 x (k + mn)
    else if tag (m.get (a + (j + j)) (by omega)) = 3 then mergeDown m hs a (j + j) (k - 1) l x mn h hh'.1
    else mergeDown m hs a (j + j + 1) (k - 1) l (x + single (k - 1 + mn)) mn h hh'.2
  else status m hs 3
termination_by k.toNat
decreasing_by all_goals (rw [pred_toNat hk']; omega)

/-- Walks down to the first node of level `t` below node `j` that bit `q` of the
words leads to, and answers with a step there: of this kind, or the first merge if
the kind is 2. -/
def descend (m : Mem) (hs : 4 ≤ m.size) (a j k l x mn q t kind : UInt64)
    (h : Room m a.toNat l.toNat) (hj : InTree j.toNat k.toNat l.toNat) : Mem :=
  if hk : t < k then
    have hk' : 0 < k.toNat := by have : t.toNat < k.toNat := hk; omega
    have hh := hj.halfAddrs h (ne_zero_of_pos hk')
    have hh' := hj.halves' h.level hk'
    if test (m.get (a + (j + j)) (by omega)) q then
      descend m hs a (j + j) (k - 1) l x mn q t kind h hh'.1
    else descend m hs a (j + j + 1) (k - 1) l (x + single (k - 1 + mn)) mn q t kind h hh'.2
  else if kind = 2 then mergeDown m hs a j k l x mn h hj
  else answer m hs kind x (k + mn)
termination_by k.toNat
decreasing_by all_goals (rw [pred_toNat hk']; omega)

/-- The offset of a node's upper half. -/
theorem upper_offset {x k mn : UInt64} (hk : 0 < k.toNat) (hl : k.toNat + mn.toNat ≤ 63)
    (hx : x.toNat + 2 ^ (k.toNat + mn.toNat) ≤ 2 ^ 64) :
    (x + single (k - 1 + mn)).toNat = x.toNat + 2 ^ (k.toNat - 1 + mn.toNat) ∧
      x.toNat + 2 ^ (k.toNat - 1 + mn.toNat) + 2 ^ (k.toNat - 1 + mn.toNat) ≤ 2 ^ 64 := by
  have e : (k - 1 + mn).toNat = k.toNat - 1 + mn.toNat := by
    rw [UInt64.toNat_add, pred_toNat hk]; omega
  have e2 : 2 ^ (k.toNat + mn.toNat) = 2 ^ (k.toNat - 1 + mn.toNat) + 2 ^ (k.toNat - 1 + mn.toNat) := by
    rw [show k.toNat + mn.toNat = k.toNat - 1 + mn.toNat + 1 by omega, Nat.pow_succ]; omega
  have := Nat.two_pow_pos (k.toNat - 1 + mn.toNat)
  refine ⟨?_, by omega⟩
  rw [UInt64.toNat_add, toNat_single (by omega), e]; omega

theorem isFree_not_live {t : Tree} (h : t.isFree = true) (h' : treeTag t ≠ 3) : t = .free := by
  cases t with
  | free => rfl
  | live => simp [Tree.isFree] at h
  | node u v => simp [treeTag] at h'

theorem mergeDown_spec {m : Mem} (hs : 4 ≤ m.size) (a j k l x mn : UInt64)
    (h : Room m a.toNat l.toNat) (hj : InTree j.toNat k.toNat l.toNat) : ∀ {s : Tree},
    Holds m a.toNat j.toNat k.toNat s → s.isFree = true → treeTag s = 3 →
    k.toNat + mn.toNat ≤ 63 → x.toNat + 2 ^ (k.toNat + mn.toNat) ≤ 2 ^ 64 →
    ∃ y o, mergeDown m hs a j k l x mn h hj = answer m hs 2 y o ∧
      s.firstMerge x.toNat (k.toNat + mn.toNat) = some ⟨y.toNat, o.toNat⟩ := by
  induction j, k, x, hj using mergeDown.induct (m := m) (a := a) (l := l) (mn := mn) (h := h) with
  | case1 j k x hj hk hk' hh hh' hc =>
    intro s hm hf ht hl hx
    cases s with
    | free => simp [treeTag] at ht
    | live => simp [treeTag] at ht
    | node v w =>
      obtain ⟨-, -, hv, hw⟩ := hm
      have hl' : k.toNat - 1 ≤ 30 := by have := h.level; have := hj.1; omega
      simp only [Tree.isFree, Bool.and_eq_true] at hf
      simp only [Mem.get_eq, hh.1.1, hh.2.1, hv.top, hw.top, tag_eq hl'] at hc
      obtain rfl := isFree_not_live hf.1 (by rw [hc.1]; decide)
      obtain rfl := isFree_not_live hf.2 (by rw [hc.2]; decide)
      refine ⟨x, k + mn, ?_, ?_⟩
      · rw [mergeDown, dite_eq_left hk, ite_eq_left]
        simp only [Mem.get_eq, hh.1.1, hh.2.1, hv.top, hw.top, tag_eq hl']; exact hc
      · simp only [Tree.firstMerge]; rw [UInt64.toNat_add]; congr 2; omega
  | case2 j k x hj hk hk' hh hh' hc hc2 ih =>
    intro s hm hf ht hl hx
    cases s with
    | free => simp [treeTag] at ht
    | live => simp [treeTag] at ht
    | node v w =>
      obtain ⟨-, -, hv, hw⟩ := hm
      have hl' : k.toNat - 1 ≤ 30 := by have := h.level; have := hj.1; omega
      have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
      have hu := upper_offset hk' hl hx
      simp only [Tree.isFree, Bool.and_eq_true] at hf
      simp only [Mem.get_eq, hh.1.1, hv.top, tag_eq hl'] at hc2
      obtain ⟨y, o, e1, e2⟩ := ih (s := v) (by rw [(toNat_double hp).1, pred_toNat hk']; exact hv)
        hf.1 hc2 (by rw [pred_toNat hk']; omega)
        (by rw [pred_toNat hk']; have := Nat.two_pow_pos (k.toNat - 1 + mn.toNat); omega)
      rw [pred_toNat hk', show k.toNat - 1 + mn.toNat = k.toNat + mn.toNat - 1 by omega] at e2
      refine ⟨y, o, ?_, ?_⟩
      · rw [mergeDown, dite_eq_left hk, ite_eq_right hc, ite_eq_left, e1]
        simp only [Mem.get_eq, hh.1.1, hv.top, tag_eq hl']; exact hc2
      · cases v with
        | free => simp [treeTag] at hc2
        | live => simp [treeTag] at hc2
        | node v1 v2 => simp only [Tree.firstMerge, e2, Option.some_or]
  | case3 j k x hj hk hk' hh hh' hc hc2 ih =>
    intro s hm hf ht hl hx
    cases s with
    | free => simp [treeTag] at ht
    | live => simp [treeTag] at ht
    | node v w =>
      obtain ⟨-, -, hv, hw⟩ := hm
      have hl' : k.toNat - 1 ≤ 30 := by have := h.level; have := hj.1; omega
      have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
      have hu := upper_offset hk' hl hx
      simp only [Tree.isFree, Bool.and_eq_true] at hf
      have hc3 := hc2
      simp only [Mem.get_eq, hh.1.1, hv.top, tag_eq hl'] at hc3
      obtain rfl := isFree_not_live hf.1 hc3
      have hw3 : treeTag w = 3 := by
        refine Decidable.byContradiction fun hn => ?_
        obtain rfl := isFree_not_live hf.2 hn
        refine hc ?_
        simp only [Mem.get_eq, hh.1.1, hh.2.1, hv.top, hw.top, tag_eq hl']; exact ⟨rfl, rfl⟩
      obtain ⟨y, o, e1, e2⟩ := ih (s := w) (by rw [(toNat_double hp).2, pred_toNat hk']; exact hw)
        hf.2 hw3 (by rw [pred_toNat hk']; omega) (by rw [pred_toNat hk', hu.1]; omega)
      rw [pred_toNat hk', hu.1, show k.toNat - 1 + mn.toNat = k.toNat + mn.toNat - 1 by omega] at e2
      refine ⟨y, o, ?_, ?_⟩
      · rw [mergeDown, dite_eq_left hk, ite_eq_right hc, ite_eq_right hc2, e1]
      · cases w with
        | free => simp [treeTag] at hw3
        | live => simp [treeTag] at hw3
        | node w1 w2 => simp only [Tree.firstMerge, Option.none_or, e2]
  | case4 j k x hj hk =>
    intro s hm hf ht hl hx
    cases s with
    | free => simp [treeTag] at ht
    | live => simp [treeTag] at ht
    | node v w => exact absurd hm.2.1 hk

/-- The first free block of level `t` in a tree. -/
noncomputable def firstFree (s : Tree) (x k t mn : Nat) : Option Block :=
  (s.freeBlocks x (k + mn)).find? fun b => b.order = t + mn

theorem firstFree_node {u v : Tree} {x k t mn : Nat} (hk : 0 < k) :
    firstFree (.node u v) x k t mn =
      (firstFree u x (k - 1) t mn).or (firstFree v (x + 2 ^ (k - 1 + mn)) (k - 1) t mn) := by
  unfold firstFree
  rw [Tree.freeBlocks, List.find?_append, show k + mn - 1 = k - 1 + mn by omega]

theorem firstFree_isSome {t mn : Nat} (s : Tree) : ∀ {x k : Nat}, s.WellFormed 0 k →
    (firstFree s x k t mn).isSome = hasFree k t s := by
  induction s with
  | free =>
    intro x k _
    by_cases h : t = k
    · subst h; simp [firstFree, Tree.freeBlocks, hasFree]
    · have : ¬ k = t := fun e => h e.symm
      simp [firstFree, Tree.freeBlocks, hasFree, h, this]
  | live => intro x k _; rfl
  | node u v hu hv =>
    intro x k hw
    rw [firstFree_node hw.1, Option.isSome_or, hu hw.2.1, hv hw.2.2]; rfl

theorem firstFree_top {s : Tree} {t : Nat} (hw : s.WellFormed 0 t)
    (h : hasFree t t s = true) : s = .free := by
  cases s with
  | free => rfl
  | live => simp [hasFree] at h
  | node u v =>
    have h0 := hw.1
    simp only [hasFree, Bool.or_eq_true] at h
    rcases h with h | h
    · have := hasFree_le u h; omega
    · have := hasFree_le v h; omega

theorem region_isSome {t mn : Nat} (s : Tree) : ∀ {x k : Nat}, s.WellFormed 0 k →
    (s.region (t + mn) x (k + mn)).isSome = hasRegion k t s := by
  induction s with
  | free =>
    intro x k _
    by_cases h : t = k
    · subst h; simp [Tree.region, hasRegion, Tree.isFree]
    · have : ¬ k = t := fun e => h e.symm
      simp [Tree.region, hasRegion, h, this]
  | live =>
    intro x k _
    by_cases h : k = t <;> simp [Tree.region, hasRegion, Tree.isFree, h]
  | node u v hu hv =>
    intro x k hw
    by_cases h : k = t
    · subst h
      rw [hasRegion_top hw, Tree.region, ite_eq_left rfl]
      cases (Tree.node u v).isFree <;> rfl
    · have h0 := hw.1
      rw [Tree.region, ite_eq_right (by omega), show k + mn - 1 = k - 1 + mn by omega,
        Option.isSome_or,
        hu hw.2.1, hv hw.2.2]
      simp [hasRegion, Ne.symm h]

/-- A walk along bit `t` ends at the first free block of level `t`. -/
theorem descend_free {m : Mem} (hs : 4 ≤ m.size) (a j k l x mn t kind : UInt64)
    (h : Room m a.toNat l.toNat) (hj : InTree j.toNat k.toNat l.toNat) (hkind : kind ≠ 2)
    (ht : t.toNat ≤ 30) : ∀ {s : Tree},
    Holds m a.toNat j.toNat k.toNat s → hasFree k.toNat t.toNat s = true →
    k.toNat + mn.toNat ≤ 63 → x.toNat + 2 ^ (k.toNat + mn.toNat) ≤ 2 ^ 64 →
    ∃ y o, descend m hs a j k l x mn t t kind h hj = answer m hs kind y o ∧
      firstFree s x.toNat k.toNat t.toNat mn.toNat = some ⟨y.toNat, o.toNat⟩ := by
  induction j, k, x, hj using descend.induct (m := m) (a := a) (l := l) (mn := mn) (h := h)
      (q := t) (t := t) (kind := kind) with
  | case1 j k x hj hk hk' hh hh' hc ih =>
    intro s hm hf hl hx
    have hkt : t.toNat < k.toNat := hk
    have hl' : k.toNat - 1 ≤ 30 := by have := h.level; have := hj.1; omega
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    have hu := upper_offset hk' hl hx
    rw [test_eq (by omega)] at hc
    cases s with
    | free => simp [hasFree] at hf; omega
    | live => simp [hasFree] at hf
    | node v w =>
      obtain ⟨-, -, hv, hw⟩ := hm
      simp only [Mem.get_eq, hh.1.1, hv.top, (bit_nodeWord v hl' hv.fits _ ht).1] at hc
      obtain ⟨y, o, e1, e2⟩ := ih (s := v) (by rw [(toNat_double hp).1, pred_toNat hk']; exact hv)
        (by rw [pred_toNat hk']; exact hc) (by rw [pred_toNat hk']; omega)
        (by rw [pred_toNat hk']; have := Nat.two_pow_pos (k.toNat - 1 + mn.toNat); omega)
      rw [pred_toNat hk'] at e2
      refine ⟨y, o, ?_, by rw [firstFree_node hk', e2, Option.some_or]⟩
      rw [descend, dite_eq_left hk, ite_eq_left, e1]
      rw [test_eq (by omega)]
      simp only [Mem.get_eq, hh.1.1, hv.top, (bit_nodeWord v hl' hv.fits _ ht).1]; exact hc
  | case2 j k x hj hk hk' hh hh' hc ih =>
    intro s hm hf hl hx
    have hkt : t.toNat < k.toNat := hk
    have hl' : k.toNat - 1 ≤ 30 := by have := h.level; have := hj.1; omega
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    have hu := upper_offset hk' hl hx
    have hc' := hc
    rw [test_eq (by omega)] at hc
    cases s with
    | free => simp [hasFree] at hf; omega
    | live => simp [hasFree] at hf
    | node v w =>
      obtain ⟨-, -, hv, hw⟩ := hm
      simp only [Mem.get_eq, hh.1.1, hv.top, (bit_nodeWord v hl' hv.fits _ ht).1,
        Bool.not_eq_true] at hc
      simp only [hasFree, hc, Bool.false_or] at hf
      obtain ⟨y, o, e1, e2⟩ := ih (s := w) (by rw [(toNat_double hp).2, pred_toNat hk']; exact hw)
        (by rw [pred_toNat hk']; exact hf) (by rw [pred_toNat hk']; omega)
        (by rw [pred_toNat hk', hu.1]; omega)
      rw [pred_toNat hk', hu.1] at e2
      have hn : firstFree v x.toNat (k.toNat - 1) t.toNat mn.toNat = none := by
        rw [← Option.not_isSome_iff_eq_none, firstFree_isSome v hv.fits, hc]; decide
      refine ⟨y, o, ?_, by rw [firstFree_node hk', hn, Option.none_or, e2]⟩
      rw [descend, dite_eq_left hk, ite_eq_right hc', e1]
  | case3 j k x hj hk => exact absurd (by assumption) hkind
  | case4 j k x hj hk _ =>
    intro s hm hf hl hx
    have hkt : ¬ t.toNat < k.toNat := hk
    have := hasFree_le s hf
    have e : t.toNat = k.toNat := by omega
    rw [e] at hf
    obtain rfl := firstFree_top hm.fits hf
    refine ⟨x, k + mn, by rw [descend, dite_eq_right hk, ite_eq_right hkind], ?_⟩
    have eo : (k + mn).toNat = k.toNat + mn.toNat := by rw [UInt64.toNat_add]; omega
    simp [firstFree, Tree.freeBlocks, e, eo]

/-- A walk along bit `31 + t` ends at the first merge in the first wholly free
region of level `t`, if no such region is one free block. -/
theorem descend_region {m : Mem} (hs : 4 ≤ m.size) (a j k l x mn q t : UInt64)
    (h : Room m a.toNat l.toNat) (hj : InTree j.toNat k.toNat l.toNat)
    (ht : t.toNat ≤ 30) (hq : q.toNat = 31 + t.toNat) : ∀ {s : Tree},
    Holds m a.toNat j.toNat k.toNat s → hasRegion k.toNat t.toNat s = true →
    hasFree k.toNat t.toNat s = false →
    k.toNat + mn.toNat ≤ 63 → x.toNat + 2 ^ (k.toNat + mn.toNat) ≤ 2 ^ 64 →
    ∃ y o r v, descend m hs a j k l x mn q t 2 h hj = answer m hs 2 y o ∧
      s.region (t.toNat + mn.toNat) x.toNat (k.toNat + mn.toNat) = some (r, v) ∧
      v.firstMerge r.offset r.order = some ⟨y.toNat, o.toNat⟩ := by
  induction j, k, x, hj using descend.induct (m := m) (a := a) (l := l) (mn := mn) (h := h)
      (q := q) (t := t) (kind := 2) with
  | case1 j k x hj hk hk' hh hh' hc ih =>
    intro s hm hf hn hl hx
    have hkt : t.toNat < k.toNat := hk
    have hl' : k.toNat - 1 ≤ 30 := by have := h.level; have := hj.1; omega
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    have hu := upper_offset hk' hl hx
    rw [test_eq (by omega), hq] at hc
    cases s with
    | free => simp [hasRegion] at hf; omega
    | live => simp [hasRegion] at hf
    | node v w =>
      obtain ⟨-, -, hv, hw⟩ := hm
      simp only [Mem.get_eq, hh.1.1, hv.top, (bit_nodeWord v hl' hv.fits _ ht).2] at hc
      simp only [hasFree, Bool.or_eq_false_iff] at hn
      obtain ⟨y, o, r, z, e1, e2, e3⟩ := ih (s := v)
        (by rw [(toNat_double hp).1, pred_toNat hk']; exact hv)
        (by rw [pred_toNat hk']; exact hc) (by rw [pred_toNat hk']; exact hn.1)
        (by rw [pred_toNat hk']; omega)
        (by rw [pred_toNat hk']; have := Nat.two_pow_pos (k.toNat - 1 + mn.toNat); omega)
      rw [pred_toNat hk'] at e2
      refine ⟨y, o, r, z, ?_, ?_, e3⟩
      · rw [descend, dite_eq_left hk, ite_eq_left, e1]
        rw [test_eq (by omega), hq]
        simp only [Mem.get_eq, hh.1.1, hv.top, (bit_nodeWord v hl' hv.fits _ ht).2]; exact hc
      · rw [Tree.region, ite_eq_right (by omega),
          show k.toNat + mn.toNat - 1 = k.toNat - 1 + mn.toNat by omega, e2, Option.some_or]
  | case2 j k x hj hk hk' hh hh' hc ih =>
    intro s hm hf hn hl hx
    have hkt : t.toNat < k.toNat := hk
    have hl' : k.toNat - 1 ≤ 30 := by have := h.level; have := hj.1; omega
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    have hu := upper_offset hk' hl hx
    have hc' := hc
    rw [test_eq (by omega), hq] at hc
    cases s with
    | free => simp [hasRegion] at hf; omega
    | live => simp [hasRegion] at hf
    | node v w =>
      obtain ⟨-, -, hv, hw⟩ := hm
      simp only [Mem.get_eq, hh.1.1, hv.top, (bit_nodeWord v hl' hv.fits _ ht).2,
        Bool.not_eq_true] at hc
      simp only [hasFree, Bool.or_eq_false_iff] at hn
      have hne : ¬ t.toNat = k.toNat := by omega
      simp only [hasRegion, hc, hne, decide_false, Bool.false_or, Bool.false_and,
        Bool.or_false] at hf
      obtain ⟨y, o, r, z, e1, e2, e3⟩ := ih (s := w)
        (by rw [(toNat_double hp).2, pred_toNat hk']; exact hw)
        (by rw [pred_toNat hk']; exact hf) (by rw [pred_toNat hk']; exact hn.2)
        (by rw [pred_toNat hk']; omega) (by rw [pred_toNat hk', hu.1]; omega)
      rw [pred_toNat hk', hu.1] at e2
      have hnone : v.region (t.toNat + mn.toNat) x.toNat (k.toNat - 1 + mn.toNat) = none := by
        rw [← Option.not_isSome_iff_eq_none, region_isSome v hv.fits, hc]; decide
      refine ⟨y, o, r, z, by rw [descend, dite_eq_left hk, ite_eq_right hc', e1], ?_, e3⟩
      rw [Tree.region, ite_eq_right (by omega),
        show k.toNat + mn.toNat - 1 = k.toNat - 1 + mn.toNat by omega, hnone, Option.none_or, e2]
  | case3 j k x hj hk =>
    intro s hm hf hn hl hx
    have hkt : ¬ t.toNat < k.toNat := hk
    have := hasRegion_le s hf
    have e : t.toNat = k.toNat := by omega
    rw [e] at hf hn
    rw [hasRegion_top hm.fits] at hf
    have h3 : treeTag s = 3 := by
      refine Decidable.byContradiction fun h3 => ?_
      obtain rfl := isFree_not_live hf h3
      simp [hasFree] at hn
    obtain ⟨y, o, e1, e2⟩ := mergeDown_spec hs a j k l x mn h hj hm hf h3 hl hx
    refine ⟨y, o, ⟨x.toNat, k.toNat + mn.toNat⟩, s,
      by rw [descend, dite_eq_right hk, ite_eq_left rfl, e1], ?_, e2⟩
    unfold Tree.region
    rw [ite_eq_left (by omega), ite_eq_left hf]
  | case4 j k x hj hk hc => exact absurd rfl hc

/-! ## The plan -/

/-- Walks down root `r`. -/
@[inline] def planIn (m : Mem) (h : Wf m) (r : UInt64) (hr : r.toNat < count m)
    (q t kind : UInt64) : Mem :=
  have ha := h.row hr
  have hm := h.room _ hr
  descend m (by omega) (m.get (row r + 2) (by omega)) 1 (m.get (row r + 1) (by omega))
    (m.get (row r + 1) (by omega)) (m.get (row r) (by omega)) (m.get 4 (by simp; omega)) q t kind
    (by simp only [Mem.get_eq, ha.2.1, ha.2.2.1]; exact hm)
    ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩

/-- Walks down root `r`, if there is such a root. -/
@[inline] def planAt (m : Mem) (h : Wf m) (r q t kind : UInt64) : Mem :=
  if hr : r < m.get 5 (by have := h.table; simp; omega) then
    planIn m h r (by simpa [count, UInt64.lt_iff_toNat_lt] using hr) q t kind
  else status m (by have := h.table; omega) 3

/-- The next step on a free block of level `b`, for one of level `t`. -/
@[inline] def planFree (m : Mem) (h : Wf m) (t b : UInt64) : Mem :=
  planAt m h (firstWith m h b 0) b b (if b = t then 0 else 1)

/-- The next step towards a free block of level `t`, when `u` says what is free in
all the roots together. -/
@[inline] def planLevel (m : Mem) (h : Wf m) (t u : UInt64) : Mem :=
  if t ≤ 30 then
    let f := ((u &&& 0x7fffffff) >>> t) <<< t
    if f ≠ 0 then planFree m h t (lowest f)
    else if test u (31 + t) then planAt m h (firstWith m h (31 + t) 0) (31 + t) t 2
    else status m (by have := h.table; omega) 3
  else status m (by have := h.table; omega) 3

/-- The next step towards a free block of order `o`, in memory. -/
def planMem (m : Mem) (h : Wf m) (o : UInt64) : Mem :=
  let mn := m.get 4 (by have := h.table; simp; omega)
  if mn ≤ o then planLevel m h (o - mn) (gather m h 0 0)
  else status m (by have := h.table; omega) 2

theorem Wf.top_eq {m : Mem} (h : Wf m) {r : Nat} (hr : r < count m) :
    topOf m r = nodeWord (levelOf m r) (treeOf m r) := (h.holds r hr).top

theorem Wf.below {m : Mem} (h : Wf m) {r : Nat} (hr : r < count m) :
    offsetOf m r + 2 ^ (levelOf m r + minOf m) ≤ 2 ^ 64 := by
  have := h.valid.1 (rootOf m r) (by
    simp only [State.config, stateOf, List.map_map]
    exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)
  exact this.2.2

theorem Wf.bits {m : Mem} (h : Wf m) {r b : Nat} (hr : r < count m) (hb : b ≤ 30) :
    bit (topOf m r) b = hasFree (levelOf m r) b (treeOf m r) ∧
      bit (topOf m r) (31 + b) = hasRegion (levelOf m r) b (treeOf m r) := by
  rw [h.top_eq hr]
  exact bit_nodeWord _ (h.room r hr).level (h.holds r hr).fits b hb

/-- What `planMem` answers, in terms of the roots: a step on the lowest smallest
free block that is large enough, a merge in the lowest wholly free region of that
order, or a refusal. -/
theorem planMem_cases {m : Mem} (h : Wf m) (o : UInt64) :
    have hs : 4 ≤ m.size := by have := h.table; omega
    (o.toNat < minOf m ∧ planMem m h o = status m hs 2) ∨
    ∃ t, o.toNat = t + minOf m ∧
      ((∃ b r y k, t ≤ b ∧ r < count m ∧
          (∀ s < count m, ∀ b', t ≤ b' → b' < b → hasFree (levelOf m s) b' (treeOf m s) = false) ∧
          (∀ s < r, hasFree (levelOf m s) b (treeOf m s) = false) ∧
          firstFree (treeOf m r) (offsetOf m r) (levelOf m r) b (minOf m) = some ⟨y.toNat, k.toNat⟩ ∧
          planMem m h o = answer m hs (if b = t then 0 else 1) y k) ∨
        (∀ s < count m, ∀ b, t ≤ b → hasFree (levelOf m s) b (treeOf m s) = false) ∧
          ((∃ r y k c v, r < count m ∧
              (∀ s < r, hasRegion (levelOf m s) t (treeOf m s) = false) ∧
              (treeOf m r).region (t + minOf m) (offsetOf m r) (levelOf m r + minOf m) = some (c, v) ∧
              v.firstMerge c.offset c.order = some ⟨y.toNat, k.toNat⟩ ∧
              planMem m h o = answer m hs 2 y k) ∨
            (∀ s < count m, hasRegion (levelOf m s) t (treeOf m s) = false) ∧
              planMem m h o = status m hs 3)) := by
  intro hs
  have en : (m.read 4).toNat = minOf m := rfl
  have ec : (m.read 5).toNat = count m := rfl
  have lv : ∀ s < count m, levelOf m s ≤ 30 := fun s h' => (h.room s h').level
  unfold planMem
  simp only [Mem.get_eq, UInt64.reduceToNat]
  by_cases h1 : m.read 4 ≤ o
  rotate_left
  · rw [ite_eq_right h1]
    have h1' : ¬ minOf m ≤ o.toNat := h1
    exact .inl ⟨by omega, rfl⟩
  rw [ite_eq_left h1]
  have h1' : minOf m ≤ o.toNat := h1
  have et : (o - m.read 4).toNat = o.toNat - minOf m := toNat_sub h1
  refine .inr ⟨o.toNat - minOf m, by omega, ?_⟩
  rw [← et]
  generalize o - m.read 4 = t
  unfold planLevel
  simp only
  by_cases h2 : t ≤ 30
  rotate_left
  · have h2' : ¬ t.toNat ≤ 30 := h2
    have none_free : ∀ s < count m, ∀ b, t.toNat ≤ b → hasFree (levelOf m s) b (treeOf m s) = false := by
      intro s h' b hb
      rw [Bool.eq_false_iff]; intro hf
      have := hasFree_le _ hf; have := lv s h'; omega
    rw [ite_eq_right h2]
    refine .inr ⟨none_free, .inr ⟨fun s h' => ?_, rfl⟩⟩
    rw [Bool.eq_false_iff]; intro hf
    have := hasRegion_le _ hf; have := lv s h'; omega
  have h2' : t.toNat ≤ 30 := h2
  rw [ite_eq_left h2]
  have bu : ∀ b, bit (gather m h 0 0) b = true ↔ ∃ s < count m, bit (topOf m s) b = true := by
    intro b
    rw [bit_gather]
    simp [bit]
  generalize gather m h 0 0 = u at bu
  have bf : ∀ b < 64, bit (((u &&& 0x7fffffff) >>> t) <<< t) b = true ↔
      t.toNat ≤ b ∧ b ≤ 30 ∧ ∃ s < count m, bit (topOf m s) b = true := by
    intro b hb
    rw [bit_shl (by omega) hb, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h3, h4⟩
      rw [bit_shr (by omega), show t.toNat + (b - t.toNat) = b by omega, bit_and,
        bit_mask (x := 0x7fffffff) (w := 31) (by decide), Bool.and_eq_true, decide_eq_true_eq, bu] at h4
      exact ⟨h3, by omega, h4.1⟩
    · rintro ⟨h3, h4, h5⟩
      refine ⟨h3, ?_⟩
      rw [bit_shr (by omega), show t.toNat + (b - t.toNat) = b by omega, bit_and,
        bit_mask (x := 0x7fffffff) (w := 31) (by decide), Bool.and_eq_true, decide_eq_true_eq, bu]
      exact ⟨h5, by omega⟩
  by_cases h3 : ((u &&& 0x7fffffff) >>> t) <<< t = 0
  rotate_left
  · -- some free block is large enough
    rw [ite_eq_left h3]
    unfold planFree
    obtain ⟨l1, l2, l3⟩ := lowest_spec h3
    generalize lowest (((u &&& 0x7fffffff) >>> t) <<< t) = b at l1 l2 l3
    obtain ⟨hb1, hb2, s0, hs0, hs0'⟩ := (bf _ l1).mp l2
    obtain ⟨f1, f2⟩ := firstWith_spec h l1 0
    generalize firstWith m h b 0 = r at f1 f2
    have hr : r.toNat < count m := by
      refine Nat.lt_of_not_le fun hn => ?_
      rw [f2 s0 (by simp) (by omega) hs0] at hs0'; cases hs0'
    unfold planAt
    simp only [Mem.get_eq, UInt64.reduceToNat]
    rw [dite_eq_left (show r < m.read 5 from hr)]
    have hk2 : (if b = t then (0 : UInt64) else 1) ≠ 2 := by split <;> decide
    have ha := h.row hr
    obtain ⟨y, k, e1, e2⟩ := descend_free hs (m.read (8 + 3 * r.toNat)) 1 (m.read (7 + 3 * r.toNat))
      (m.read (7 + 3 * r.toNat)) (m.read (6 + 3 * r.toNat)) (m.read 4) b
      (if b = t then (0 : UInt64) else 1) (h.room _ hr) ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩
      hk2 hb2 (h.holds _ hr) (by have := f1 hr; rw [(h.bits hr hb2).1] at this; exact this)
      (h.order _ hr) (h.below hr)
    refine .inl ⟨b.toNat, r.toNat, y, k, hb1, hr, ?_, ?_, e2, ?_⟩
    · intro s h' b' h4 h5
      rw [← (h.bits h' (by omega : b' ≤ 30)).1, Bool.eq_false_iff]; intro h6
      have := (bf b' (by omega)).mpr ⟨h4, by omega, s, h', h6⟩
      rw [l3 b' h5] at this; cases this
    · intro s h'
      rw [← (h.bits (by omega) hb2).1]
      exact f2 s (by simp) h' (by omega)
    · simp only [planIn, Mem.get_eq, ha.1, ha.2.1, ha.2.2.1, UInt64.reduceToNat]
      rw [e1]
      congr 1
      simp only [UInt64.toNat_inj]
  · -- no free block is
    rw [ite_eq_right (by simpa using h3)]
    have none_free : ∀ s < count m, ∀ b, t.toNat ≤ b → hasFree (levelOf m s) b (treeOf m s) = false := by
      intro s h' b hb
      rw [Bool.eq_false_iff]; intro hf
      have hb' := hasFree_le _ hf
      have := lv s h'
      rw [← (h.bits h' (by omega : b ≤ 30)).1] at hf
      have := (bf b (by omega)).mpr ⟨hb, by omega, s, h', hf⟩
      rw [h3] at this; simp [bit] at this
    refine .inr ⟨none_free, ?_⟩
    have eq : (31 + t).toNat = 31 + t.toNat := by rw [UInt64.toNat_add]; simp; omega
    rw [test_eq (by omega), eq]
    by_cases h4 : bit u (31 + t.toNat) = true
    · rw [ite_eq_left h4]
      obtain ⟨s0, hs0, hs0'⟩ := (bu _).mp h4
      obtain ⟨f1, f2⟩ := firstWith_spec h (q := 31 + t) (by omega) 0
      generalize firstWith m h (31 + t) 0 = r at f1 f2
      rw [eq] at f1 f2
      have hr : r.toNat < count m := by
        refine Nat.lt_of_not_le fun hn => ?_
        rw [f2 s0 (by simp) (by omega) hs0] at hs0'; cases hs0'
      unfold planAt
      simp only [Mem.get_eq, UInt64.reduceToNat]
      rw [dite_eq_left (show r < m.read 5 from hr)]
      have ha := h.row hr
      obtain ⟨y, k, c, v, e1, e2, e3⟩ := descend_region hs (m.read (8 + 3 * r.toNat)) 1
        (m.read (7 + 3 * r.toNat)) (m.read (7 + 3 * r.toNat)) (m.read (6 + 3 * r.toNat)) (m.read 4)
        (31 + t) t (h.room _ hr) ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩ h2' eq
        (h.holds _ hr) (by have := f1 hr; rw [(h.bits hr h2').2] at this; exact this)
        (none_free _ hr _ (Nat.le_refl _)) (h.order _ hr) (h.below hr)
      refine .inl ⟨r.toNat, y, k, c, v, hr, ?_, e2, e3, ?_⟩
      · intro s h'
        rw [← (h.bits (by omega) h2').2]
        exact f2 s (by simp) h' (by omega)
      · simp only [planIn, Mem.get_eq, ha.1, ha.2.1, ha.2.2.1, UInt64.reduceToNat]
        exact e1
    · rw [ite_eq_right h4]
      refine .inr ⟨fun s h' => ?_, rfl⟩
      rw [← (h.bits h' h2').2, Bool.eq_false_iff]
      exact fun h5 => h4 ((bu _).mpr ⟨s, h', h5⟩)

theorem planMem_quiet {m : Mem} (h : Wf m) (o : UInt64) : Quiet m (planMem m h o) := by
  rcases planMem_cases h o with ⟨_, e⟩ | ⟨t, _, ⟨b, r, y, k, _, _, _, _, _, e⟩ |
    ⟨_, ⟨r, y, k, c, v, _, _, _, _, e⟩ | ⟨_, e⟩⟩⟩ <;> rw [e]
  · exact status_quiet ..
  · exact answer_quiet ..
  · exact answer_quiet ..
  · exact status_quiet ..

/-- The next step towards a free block of order `o`. -/
@[export cada_tree_plan]
def plan (p : BlockTree) (o : UInt64) : BlockTree :=
  ⟨planMem p.mem p.wf o, (p.wf.quiet (planMem_quiet p.wf o)).1⟩

end Cada.Core.BlockTree

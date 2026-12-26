-- SPDX-License-Identifier: MIT
import Cada.Core.TreeFits
import Cada.Theorems.Division

/-!
# Block tree: what dividing costs

`splitsAll` says how many blocks must be divided to take a list of blocks. From the
smallest order up, it compares what is needed with the free blocks of that order. What is
missing must come from dividing half as many blocks of the next order. It counts the free
blocks of an order only when some are needed.

`dividedAll` counts the blocks that are divided now, and `mostDividedAll` the most that
can ever be.

The core only reads: it changes neither the tree nor the answer words.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree)

/-! ## The free blocks of one level in one tree -/

/-- How many free blocks of level `t` a tree of level `l` has. -/
noncomputable def leavesOf (t l : Nat) : Tree → Nat
  | .free => if l = t then 1 else 0
  | .live => 0
  | .node u v => leavesOf t (l - 1) u + leavesOf t (l - 1) v

theorem leavesOf_le {t : Nat} (s : Tree) : ∀ {l : Nat}, s.WellFormed 0 l →
    leavesOf t l s ≤ 2 ^ l := by
  induction s with
  | free => intro l _; have := Nat.two_pow_pos l; unfold leavesOf; split <;> omega
  | live => intro l _; exact Nat.zero_le _
  | node u v hu hv =>
    intro l ⟨h0, h1, h2⟩
    have := hu h1; have := hv h2
    rw [Cada.two_pow_pred (o := l) (by omega)]
    simp only [leavesOf]; omega

theorem leavesOf_zero {t : Nat} (s : Tree) : ∀ {l : Nat}, hasFree l t s = false →
    leavesOf t l s = 0 := by
  induction s with
  | free => intro l h; simp [hasFree] at h; simp [leavesOf]; omega
  | live => intros; rfl
  | node u v hu hv =>
    intro l h
    simp only [hasFree, Bool.or_eq_false_iff] at h
    simp only [leavesOf, hu h.1, hv h.2]

/-- It is the number of free blocks of that order in the specification. -/
theorem leavesOf_count {t mn : Nat} (s : Tree) : ∀ {x l : Nat}, s.WellFormed 0 l →
    ((s.freeBlocks x (l + mn)).map (·.order)).count (t + mn) = leavesOf t l s := by
  induction s with
  | free =>
    intro x l _
    simp only [Tree.freeBlocks, List.map_cons, List.map_nil, leavesOf, List.count_cons,
      List.count_nil, beq_iff_eq]
    split <;> split <;> omega
  | live => intros; rfl
  | node u v hu hv =>
    intro x l ⟨h0, h1, h2⟩
    simp only [Tree.freeBlocks, List.map_append, List.count_append, leavesOf,
      show l + mn - 1 = l - 1 + mn by omega, hu h1, hv h2]

/-- Counts the free blocks of level `t` from node `j` on, and `acc`. If `up`, node `j` is
counted already. -/
def leavesIn (m : Mem) (a l t : UInt64) (h : Room m a.toNat l.toNat) (j k acc : UInt64) (up : Bool)
    (hj : InTree j.toNat k.toNat l.toNat) : UInt64 :=
  if hup : up = true then
    if hk : k < l then
      have hu := hj.up hk
      if he : j &&& 1 = 0 then leavesIn m a l t h (j + 1) k acc false (hj.across hk he).2
      else leavesIn m a l t h (j >>> (1 : UInt64)) (k + 1) acc true
        (by rw [hu.1, hu.2.1]; exact hu.2.2)
    else acc
  else
    let w := m.get (a + j) (by have := h.addr rfl rfl hj.lt; omega)
    if hf : test w t = true then
      if hk : t < k then
        have hk' : 0 < k.toNat := by have : t.toNat < k.toNat := hk; omega
        leavesIn m a l t h (j + j) (k - 1) acc false (hj.halves' h.level hk').1
      else leavesIn m a l t h j k (acc + 1) true hj
    else leavesIn m a l t h j k acc true hj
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
  · rw [Bool.not_eq_true] at hup; subst hup; exact walkLeft_done hj
  · rw [Bool.not_eq_true] at hup; subst hup; exact walkLeft_done hj

/-- What `leavesIn` still has to count. -/
abbrev LeavesLeft (m : Mem) (a l t : Nat) (j k n : Nat) : Prop :=
  ∃ y, Rest m a l 0 0 (fun k _ s => leavesOf t k s) (· + ·) 0 j k y n

theorem leavesIn_spec {m : Mem} (a l t : UInt64) (h : Room m a.toNat l.toNat) (j k acc : UInt64)
    (up : Bool) (hj : InTree j.toNat k.toNat l.toNat) (ht : t.toNat ≤ k.toNat) : ∀ {n : Nat},
    LeavesLeft m a.toNat l.toNat t.toNat j.toNat k.toNat n →
    (up = true → acc.toNat + n < 2 ^ 64 →
      (leavesIn m a l t h j k acc up hj).toNat = acc.toNat + n) ∧
    (up = false → ∀ s, Holds m a.toNat j.toNat k.toNat s →
      acc.toNat + leavesOf t.toNat k.toNat s + n < 2 ^ 64 →
      (leavesIn m a l t h j k acc up hj).toNat =
        acc.toNat + leavesOf t.toNat k.toNat s + n) := by
  induction j, k, acc, up, hj using leavesIn.induct (m := m) (a := a) (l := l) (t := t)
    (h := h) with
  | case1 j k acc hj hk hu he ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    obtain ⟨v, n', hv, hr', rfl⟩ := hr.across hk ((toNat_even j).mp he)
    have e := (hj.across hk he).1
    rw [← e] at hv hr'
    rw [leavesIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_left he,
      (ih ht ⟨_, hr'⟩).2 rfl v hv (by omega)]
    omega
  | case2 j k acc hj hk hu he ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    obtain ⟨y', hr'⟩ := hr.up hk (fun e => he ((toNat_even j).mpr e))
    rw [← hu.1, ← hu.2.1] at hr'
    rw [leavesIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_right he]
    exact (ih (by rw [hu.1]; omega) ⟨_, hr'⟩).1 rfl hb
  | case3 j k acc hj hk =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    have := hr.done (Nat.le_of_not_lt hk)
    rw [leavesIn, dite_eq_left rfl, dite_eq_right hk, this]; rfl
  | case4 j k acc up hj hup w hf hk hk' ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun h' => absurd h' hup, fun _ s hm hb => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have htk : t.toNat < k.toNat := hk
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    have hf' := hf
    rw [test_eq (by omega)] at hf'
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top,
      (bit_nodeWord s hl hm.fits _ (Nat.le_trans ht hl)).1] at hf'
    cases s with
    | free => simp [hasFree] at hf'; omega
    | live => simp [hasFree] at hf'
    | node u v =>
      obtain ⟨-, -, hu, hv⟩ := hm
      simp only [leavesOf] at hb ⊢
      have ek : k.toNat - 1 + 1 = k.toNat := by omega
      rw [← ek] at hr
      have hl' := hr.lower (k := k.toNat - 1) hv
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hl'
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hu
      have := (ih (by rw [pred_toNat hk']; omega) ⟨_, hl'⟩).2 rfl u hu
        (by rw [pred_toNat hk']; omega)
      rw [leavesIn, dite_eq_right hup]
      refine (dite_eq_left hf).symm ▸ (dite_eq_left hk).symm ▸ this.trans ?_
      rw [pred_toNat hk']; omega
  | case5 j k acc up hj hup w hf hk ih =>
    intro n hr
    refine ⟨fun h' => absurd h' hup, fun _ s hm hb => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have hf' := hf
    rw [test_eq (by omega)] at hf'
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top,
      (bit_nodeWord s hl hm.fits _ (Nat.le_trans ht hl)).1] at hf'
    have hkt : k.toNat = t.toNat := Nat.le_antisymm (Nat.le_of_not_lt hk) ht
    cases s with
    | live => simp [hasFree] at hf'
    | node u v =>
      exfalso
      have h0 := hm.fits.1
      simp only [hasFree, Bool.or_eq_true] at hf'
      rcases hf' with h | h <;> (have := hasFree_le _ h; omega)
    | free =>
      have e1 : leavesOf t.toNat k.toNat .free = 1 := by simp [leavesOf, hkt]
      rw [e1] at hb ⊢
      have e2 : (acc + 1).toNat = acc.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      rw [leavesIn, dite_eq_right hup]
      exact (dite_eq_left hf).symm ▸ (dite_eq_right hk).symm ▸
        ((ih ht hr).1 rfl (by rw [e2]; exact hb)).trans (by rw [e2])
  | case6 j k acc up hj hup w hf ih =>
    intro n hr
    refine ⟨fun h' => absurd h' hup, fun _ s hm hb => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have hf' := hf
    rw [test_eq (by omega)] at hf'
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top,
      (bit_nodeWord s hl hm.fits _ (Nat.le_trans ht hl)).1, Bool.not_eq_true] at hf'
    rw [leavesOf_zero s hf'] at hb ⊢
    rw [leavesIn, dite_eq_right hup]
    exact (dite_eq_right hf).symm ▸ (ih ht hr).1 rfl hb

/-! ## The divided blocks of one tree -/

/-- Counts the divided blocks from node `j` on, and `acc`. If `up`, node `j` is counted
already. -/
def nodesIn (m : Mem) (a l : UInt64) (h : Room m a.toNat l.toNat) (j k acc : UInt64) (up : Bool)
    (hj : InTree j.toNat k.toNat l.toNat) : UInt64 :=
  if hup : up = true then
    if hk : k < l then
      have hu := hj.up hk
      if he : j &&& 1 = 0 then nodesIn m a l h (j + 1) k acc false (hj.across hk he).2
      else nodesIn m a l h (j >>> (1 : UInt64)) (k + 1) acc true
        (by rw [hu.1, hu.2.1]; exact hu.2.2)
    else acc
  else
    let w := m.get (a + j) (by have := h.addr rfl rfl hj.lt; omega)
    if hk : 0 < k ∧ tag w = 3 then
      have hk' : 0 < k.toNat := hk.1
      nodesIn m a l h (j + j) (k - 1) (acc + 1) false (hj.halves' h.level hk').1
    else nodesIn m a l h j k acc true hj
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
  · rw [Bool.not_eq_true] at hup; subst hup; exact walkLeft_done hj

/-- What `nodesIn` still has to count. -/
abbrev NodesLeft (m : Mem) (a l : Nat) (j k n : Nat) : Prop :=
  ∃ y, Rest m a l 0 0 (fun _ _ s => s.nodes) (· + ·) 0 j k y n

theorem nodesIn_spec {m : Mem} (a l : UInt64) (h : Room m a.toNat l.toNat) (j k acc : UInt64)
    (up : Bool) (hj : InTree j.toNat k.toNat l.toNat) : ∀ {n : Nat},
    NodesLeft m a.toNat l.toNat j.toNat k.toNat n →
    (up = true → acc.toNat + n < 2 ^ 64 → (nodesIn m a l h j k acc up hj).toNat = acc.toNat + n) ∧
    (up = false → ∀ s, Holds m a.toNat j.toNat k.toNat s → acc.toNat + s.nodes + n < 2 ^ 64 →
      (nodesIn m a l h j k acc up hj).toNat = acc.toNat + s.nodes + n) := by
  induction j, k, acc, up, hj using nodesIn.induct (m := m) (a := a) (l := l) (h := h) with
  | case1 j k acc hj hk hu he ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    obtain ⟨v, n', hv, hr', rfl⟩ := hr.across hk ((toNat_even j).mp he)
    have e := (hj.across hk he).1
    rw [← e] at hv hr'
    rw [nodesIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_left he,
      (ih ⟨_, hr'⟩).2 rfl v hv (by omega)]
    omega
  | case2 j k acc hj hk hu he ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    obtain ⟨y', hr'⟩ := hr.up hk (fun e => he ((toNat_even j).mpr e))
    rw [← hu.1, ← hu.2.1] at hr'
    rw [nodesIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_right he]
    exact (ih ⟨_, hr'⟩).1 rfl hb
  | case3 j k acc hj hk =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    have := hr.done (Nat.le_of_not_lt hk)
    rw [nodesIn, dite_eq_left rfl, dite_eq_right hk, this]; rfl
  | case4 j k acc up hj hup w hk hk' ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun h' => absurd h' hup, fun _ s hm hb => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    have ht := hk.2
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top, tag_eq hl] at ht
    cases s with
    | free => simp [treeTag] at ht
    | live => simp [treeTag] at ht
    | node u v =>
      obtain ⟨-, -, hu, hv⟩ := hm
      simp only [Tree.nodes] at hb ⊢
      have ek : k.toNat - 1 + 1 = k.toNat := by omega
      rw [← ek] at hr
      have hl' := hr.lower (k := k.toNat - 1) hv
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hl'
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hu
      have e2 : (acc + 1).toNat = acc.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have := (ih ⟨_, hl'⟩).2 rfl u hu (by rw [e2]; omega)
      rw [nodesIn, dite_eq_right hup]
      refine (dite_eq_left hk).symm ▸ this.trans ?_
      rw [e2]; omega
  | case5 j k acc up hj hup w hk ih =>
    intro n hr
    refine ⟨fun h' => absurd h' hup, fun _ s hm hb => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have hz : s.nodes = 0 := by
      cases s with
      | free | live => rfl
      | node u v =>
        refine absurd ⟨show 0 < k.toNat from hm.2.1, ?_⟩ hk
        simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top, tag_eq hl]; rfl
    rw [hz] at hb ⊢
    rw [nodesIn, dite_eq_right hup]
    exact (dite_eq_right hk).symm ▸ (ih hr).1 rfl hb

/-! ## All trees -/

/-- A sum over the roots from `r` on. -/
noncomputable def overRoots (m : Mem) (f : Nat → Nat) (r : Nat) : Nat :=
  ((List.range' r (count m - r)).map f).sum

theorem overRoots_step {m : Mem} {f : Nat → Nat} {r : Nat} (h : r < count m) :
    overRoots m f r = f r + overRoots m f (r + 1) := by
  unfold overRoots
  rw [show count m - r = count m - (r + 1) + 1 by omega, List.range'_succ, List.map_cons,
    List.sum_cons]

theorem overRoots_end {m : Mem} {f : Nat → Nat} {r : Nat} (h : count m ≤ r) :
    overRoots m f r = 0 := by
  unfold overRoots; rw [show count m - r = 0 by omega]; rfl

theorem overRoots_le {m : Mem} {f : Nat → Nat} (h : ∀ r < count m, f r ≤ 2 ^ 30) :
    ∀ (d r : Nat), count m - r = d → overRoots m f r ≤ d * 2 ^ 30 := by
  intro d
  induction d with
  | zero => intro r hd; rw [overRoots_end (by omega)]; exact Nat.zero_le _
  | succ d ih =>
    intro r hd
    have := ih (r + 1) (by omega)
    have := h r (by omega)
    rw [overRoots_step (by omega), Nat.succ_mul]; omega

/-- Counts the free blocks of level `t` in the roots from `r` on, and `acc`. -/
def leaves (m : Mem) (h : Wf m) (t r acc : UInt64) : UInt64 :=
  if hr : r < m.get 5 (by have := h.table; simp; omega) then
    have hr' : r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have ha := h.row hr'
    have hm := h.room _ hr'
    if t ≤ m.get (row r + 1) (by omega) then
      leaves m h t (r + 1) (leavesIn m (m.get (row r + 2) (by omega)) (m.get (row r + 1) (by omega))
        t (by simp only [Mem.get_eq, ha.2.1, ha.2.2.1]; exact hm) 1 (m.get (row r + 1) (by omega))
        acc false ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩)
    else leaves m h t (r + 1) acc
  else acc
termination_by (count m) - r.toNat
decreasing_by
  all_goals
    have := h.few
    rw [UInt64.toNat_add]; simp; omega

/-- The free blocks of level `t` in the roots from `r` on. -/
noncomputable def leavesFrom (m : Mem) (t r : Nat) : Nat :=
  overRoots m (fun s => leavesOf t (levelOf m s) (treeOf m s)) r

theorem leavesFrom_step {m : Mem} {t r : Nat} (h : r < count m) :
    leavesFrom m t r = leavesOf t (levelOf m r) (treeOf m r) + leavesFrom m t (r + 1) :=
  overRoots_step h

theorem leavesFrom_le {m : Mem} (h : Wf m) (t : Nat) : leavesFrom m t 0 ≤ 2 ^ 46 := by
  have := overRoots_le (m := m) (f := fun s => leavesOf t (levelOf m s) (treeOf m s))
    (fun r hr => Nat.le_trans (leavesOf_le _ (h.holds r hr).fits)
      (Nat.pow_le_pow_right (by decide) (h.room r hr).level)) _ 0 rfl
  have := h.few
  unfold leavesFrom; omega

theorem leaves_spec {m : Mem} (h : Wf m) (t r acc : UInt64)
    (hb : acc.toNat + leavesFrom m t.toNat r.toNat < 2 ^ 64) :
    (leaves m h t r acc).toNat = acc.toNat + leavesFrom m t.toNat r.toNat := by
  induction r, acc using leaves.induct (m := m) (h := h) (t := t) with
  | case1 r acc hr hr' ha hm hc ih =>
    have := h.few
    have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [leavesFrom_step hr'] at hb ⊢
    have el : (m.get (row r + 1) (by omega)).toNat = levelOf m r.toNat := by
      rw [Mem.get_eq, ha.2.1]; rfl
    have ea : (m.get (row r + 2) (by omega)).toNat = baseOf m r.toNat := by
      rw [Mem.get_eq, ha.2.2.1]; rfl
    have hs := (leavesIn_spec (m := m) (m.get (row r + 2) (by omega)) (m.get (row r + 1) (by omega))
      t (by rw [el, ea]; exact hm) 1 (m.get (row r + 1) (by omega)) acc false
      ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩ hc (n := 0) ⟨_, .top⟩).2 rfl (treeOf m r.toNat)
      (by rw [el, ea]; exact h.holds _ hr') (by rw [el]; omega)
    simp only [el, Nat.add_zero] at hs
    rw [leaves, dite_eq_left hr, ite_eq_left hc, ih (by rw [hs, e]; omega), hs, e]; omega
  | case2 r acc hr hr' ha hm hc ih =>
    have := h.few
    have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hc' : ¬ t.toNat ≤ levelOf m r.toNat := by
      intro h'; refine hc ?_
      rw [UInt64.le_iff_toNat_le, Mem.get_eq, ha.2.1]; exact h'
    have hz : leavesOf t.toNat (levelOf m r.toNat) (treeOf m r.toNat) = 0 :=
      leavesOf_zero _ (by rw [Bool.eq_false_iff]; intro hx; have := hasFree_le _ hx; omega)
    rw [leavesFrom_step hr', hz] at hb ⊢
    rw [leaves, dite_eq_left hr, ite_eq_right hc, ih (by rw [e]; omega), e]; omega
  | case3 r acc hr =>
    have hr' : ¬ r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    rw [leaves, dite_eq_right hr, leavesFrom, overRoots_end (by omega)]; rfl

/-- Counts the divided blocks in the roots from `r` on, and `acc`. -/
def dividedFrom (m : Mem) (h : Wf m) (r acc : UInt64) : UInt64 :=
  if hr : r < m.get 5 (by have := h.table; simp; omega) then
    have hr' : r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have ha := h.row hr'
    have hm := h.room _ hr'
    dividedFrom m h (r + 1) (nodesIn m (m.get (row r + 2) (by omega)) (m.get (row r + 1) (by omega))
      (by simp only [Mem.get_eq, ha.2.1, ha.2.2.1]; exact hm) 1 (m.get (row r + 1) (by omega)) acc
      false ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩)
  else acc
termination_by (count m) - r.toNat
decreasing_by
  have := h.few
  rw [UInt64.toNat_add]; simp; omega

theorem dividedFrom_spec {m : Mem} (h : Wf m) (r acc : UInt64)
    (hb : acc.toNat + overRoots m (fun s => (treeOf m s).nodes) r.toNat < 2 ^ 64) :
    (dividedFrom m h r acc).toNat =
      acc.toNat + overRoots m (fun s => (treeOf m s).nodes) r.toNat := by
  induction r, acc using dividedFrom.induct (m := m) (h := h) with
  | case1 r acc hr hr' ha hm ih =>
    have := h.few
    have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [overRoots_step hr'] at hb ⊢
    have el : (m.get (row r + 1) (by omega)).toNat = levelOf m r.toNat := by
      rw [Mem.get_eq, ha.2.1]; rfl
    have ea : (m.get (row r + 2) (by omega)).toNat = baseOf m r.toNat := by
      rw [Mem.get_eq, ha.2.2.1]; rfl
    have hs := (nodesIn_spec (m := m) (m.get (row r + 2) (by omega)) (m.get (row r + 1) (by omega))
      (by rw [el, ea]; exact hm) 1 (m.get (row r + 1) (by omega)) acc false
      ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩ (n := 0) ⟨_, .top⟩).2 rfl (treeOf m r.toNat)
      (by rw [el, ea]; exact h.holds _ hr') (by omega)
    simp only [Nat.add_zero] at hs
    rw [dividedFrom, dite_eq_left hr, ih (by rw [hs, e]; omega), hs, e]; omega
  | case2 r acc hr =>
    have hr' : ¬ r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    rw [dividedFrom, dite_eq_right hr, overRoots_end (by omega)]; rfl

/-- How many blocks are divided now.

It only reads, so it has no `@[export]`; `fitsAll` says why. Its C name is
`cada_tree_divided`. -/
def dividedAll (p : @& BlockTree) : UInt64 := dividedFrom p.mem p.wf 0 0

/-! ## The most that can be divided -/

/-- Adds up `2 ^ level - 1`, the divisions a root has room for, from root `r` on, and `acc`. -/
def mostFrom (m : Mem) (h : Wf m) (r acc : UInt64) : UInt64 :=
  if hr : r < m.get 5 (by have := h.table; simp; omega) then
    have ha := h.row (by simpa [count, UInt64.lt_iff_toNat_lt] using hr)
    mostFrom m h (r + 1) (acc + (single (m.get (row r + 1) (by omega)) - 1))
  else acc
termination_by (count m) - r.toNat
decreasing_by
  have hr' : r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
  have := h.few
  rw [UInt64.toNat_add]; simp; omega

theorem mostFrom_spec {m : Mem} (h : Wf m) (r acc : UInt64)
    (hb : acc.toNat + overRoots m (fun s => 2 ^ levelOf m s - 1) r.toNat < 2 ^ 64) :
    (mostFrom m h r acc).toNat =
      acc.toNat + overRoots m (fun s => 2 ^ levelOf m s - 1) r.toNat := by
  induction r, acc using mostFrom.induct (m := m) (h := h) with
  | case1 r acc hr ha ih =>
    have hr' : r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have := h.few
    have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [overRoots_step hr'] at hb ⊢
    have el : (m.get (row r + 1) (by omega)).toNat = levelOf m r.toNat := by
      rw [Mem.get_eq, ha.2.1]; rfl
    have hl := (h.room _ hr').level
    have hp := Nat.two_pow_pos (levelOf m r.toNat)
    have es : (single (m.get (row r + 1) (by omega)) - 1).toNat =
        2 ^ levelOf m r.toNat - 1 := by
      rw [toNat_single_sub_one (by omega), el]
    have ea : (acc + (single (m.get (row r + 1) (by omega)) - 1)).toNat =
        acc.toNat + (2 ^ levelOf m r.toNat - 1) := by
      rw [UInt64.toNat_add, es]; omega
    rw [mostFrom, dite_eq_left hr, ih (by rw [ea, e]; omega), ea, e]; omega
  | case2 r acc hr =>
    have hr' : ¬ r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    rw [mostFrom, dite_eq_right hr, overRoots_end (by omega)]; rfl

/-- The most blocks that can be divided at one time, however the tree is used.

It only reads, so it has no `@[export]`; `fitsAll` says why. Its C name is
`cada_tree_most_divided`. -/
def mostDividedAll (p : @& BlockTree) : UInt64 := mostFrom p.mem p.wf 0 0

/-! ## The splits a list needs -/

/-- Half of `n + s - f`, rounded up, where none of it overflows. -/
@[inline] def shortage (n s f : UInt64) : UInt64 :=
  let x := if f ≤ n then n - f else 0
  let y := if f ≤ n then s else if f - n ≤ s then s - (f - n) else 0
  (x >>> (1 : UInt64)) + (y >>> (1 : UInt64)) + ((x ||| y) &&& 1)

theorem toNat_shortage (n s f : UInt64) :
    (shortage n s f).toNat = (n.toNat + s.toNat - f.toNat + 1) / 2 := by
  have half : ∀ x y : UInt64, ((x >>> (1 : UInt64)) + (y >>> (1 : UInt64)) +
      ((x ||| y) &&& 1)).toNat = (x.toNat + y.toNat + 1) / 2 := by
    intro x y
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    have e1 : ∀ z : UInt64, (z >>> (1 : UInt64)).toNat = z.toNat / 2 := fun z => by
      simp [Nat.shiftRight_eq_div_pow]
    have e2 : ((x ||| y) &&& 1).toNat = if x.toNat % 2 = 1 ∨ y.toNat % 2 = 1 then 1 else 0 := by
      rw [UInt64.toNat_and, UInt64.toNat_or, show (1 : UInt64).toNat = 1 from rfl,
        Nat.and_one_is_mod]
      by_cases h : x.toNat % 2 = 1 ∨ y.toNat % 2 = 1
      · rw [ite_eq_left h]; exact Nat.or_mod_two_eq_one.mpr h
      · rw [ite_eq_right h]
        have := mt Nat.or_mod_two_eq_one.mp h; omega
    rw [UInt64.toNat_add, UInt64.toNat_add, e1, e1, e2]
    split <;> omega
  unfold shortage
  simp only
  rw [half]
  by_cases h : f ≤ n
  · have h' : f.toNat ≤ n.toNat := h
    rw [ite_eq_left h, ite_eq_left h, toNat_sub h]; omega
  · have h' : ¬ f.toNat ≤ n.toNat := h
    have e := toNat_sub (a := f) (b := n) (by show n.toNat ≤ f.toNat; omega)
    rw [ite_eq_right h, ite_eq_right h]
    by_cases h2 : f - n ≤ s
    · have h3 : (f - n).toNat ≤ s.toNat := h2
      rw [ite_eq_left h2, toNat_sub h2, e]; simp only [UInt64.toNat_zero]; omega
    · have h3 : ¬ (f - n).toNat ≤ s.toNat := h2
      rw [ite_eq_right h2]; simp only [UInt64.toNat_zero]; omega

/-- From order `k` up. `s` blocks of order `k` must be divided, and `acc` counts all from
the smallest order to this one. -/
def splitsFrom (m : Mem) (h : Wf m) (c : Wanted) (k s acc : UInt64) : UInt64 :=
  if hk : k < 64 then
    let n := c.mem.get k (by have := c.room; have : k.toNat < 64 := hk; omega)
    if n = 0 ∧ s = 0 then splitsFrom m h c (k + 1) 0 acc
    else
      let s' := shortage n s
        (leaves m h (k - m.get 4 (by have := h.table; simp; omega)) 0 0)
      splitsFrom m h c (k + 1) s' (acc + s')
  else if s = 0 then acc
  else 0x8000000000000003
termination_by 64 - k.toNat
decreasing_by
  all_goals
    have : k.toNat < 64 := hk
    rw [UInt64.toNat_add]; simp; omega

/-- How many blocks must be divided to take all the wanted blocks without a merge. An
answer of `2 ^ 63` or more is a refusal: `2 ^ 63 + 2` if one is below the smallest order,
`2 ^ 63 + 3` if splits alone are not enough.

It only reads, so it has no `@[export]`; `fitsAll` says why. Its C name is
`cada_tree_splits`. -/
def splitsAll (p : @& BlockTree) (c : @& Wanted) : UInt64 :=
  let mn := p.mem.get 4 (by have := p.wf.table; simp; omega)
  if noneBelow c mn 0 then splitsFrom p.mem p.wf c mn 0 0
  else 0x8000000000000002

end Cada.Core.BlockTree

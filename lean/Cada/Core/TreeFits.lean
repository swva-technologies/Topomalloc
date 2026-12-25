-- SPDX-License-Identifier: MIT
import Cada.Core.TreeWalk
import Cada.Theorems.Admission

/-!
# Block tree: admission

`fits` says whether blocks of many orders could all be taken now. The caller
gives one word for each order from 0 to 63: how many blocks of that order it wants.
The core only reads: it changes neither the tree nor the answer words.

From the largest order down, it compares what is wanted so far with the room there
is, both counted in blocks of the present order. It counts the room only at
orders that are wanted.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree)

/-! ## The room in one tree -/

/-- How many blocks of level `t` the wholly free regions of a tree of level `l` hold. -/
noncomputable def roomOf (t l : Nat) (s : Tree) : Nat :=
  if s.isFree then (if t ≤ l then 2 ^ (l - t) else 0)
  else match s with
    | .node u v => roomOf t (l - 1) u + roomOf t (l - 1) v
    | _ => 0

theorem roomOf_free {t l : Nat} {s : Tree} (hs : s.isFree = true) (h : t ≤ l) :
    roomOf t l s = 2 ^ (l - t) := by unfold roomOf; rw [ite_eq_left hs, ite_eq_left h]

theorem roomOf_le {t : Nat} (s : Tree) : ∀ {l : Nat}, s.WellFormed 0 l →
    roomOf t l s * 2 ^ t ≤ 2 ^ l := by
  have whole : ∀ (s : Tree) {l : Nat}, s.isFree = true → roomOf t l s * 2 ^ t ≤ 2 ^ l := by
    intro s l h
    unfold roomOf
    rw [ite_eq_left h]
    split
    · rw [← Nat.pow_add, Nat.sub_add_cancel (by assumption)]; exact Nat.le_refl _
    · simp
  induction s with
  | free => intro l _; exact whole _ rfl
  | live => intro l _; simp [roomOf, Tree.isFree]
  | node u v hu hv =>
    intro l ⟨h0, h1, h2⟩
    by_cases h : (Tree.node u v).isFree = true
    · exact whole _ h
    · unfold roomOf
      rw [ite_eq_right h, Nat.add_mul, Cada.two_pow_pred (o := l) (by omega)]
      exact Nat.add_le_add (hu h1) (hv h2)

/-- Without a region of level `t` or more there is no room. -/
theorem roomOf_zero {t : Nat} (s : Tree) : ∀ {l : Nat}, s.WellFormed 0 l →
    (∀ b, t ≤ b → hasRegion l b s = false) → roomOf t l s = 0 := by
  induction s with
  | free =>
    intro l _ h
    have : ¬ t ≤ l := fun hl => by have := h l hl; simp [hasRegion] at this
    simp [roomOf, Tree.isFree, this]
  | live => intro l _ _; simp [roomOf, Tree.isFree]
  | node u v hu hv =>
    intro l hw h
    have hf : ¬ (Tree.node u v).isFree = true ∨ ¬ t ≤ l := by
      by_cases hl : t ≤ l
      · left; rw [← hasRegion_top hw, h l hl]; decide
      · exact .inr hl
    unfold roomOf
    by_cases hf' : (Tree.node u v).isFree = true
    · rw [ite_eq_left hf', ite_eq_right (hf.resolve_left (not_not_intro hf'))]
    · rw [ite_eq_right hf']
      have hu' := hu hw.2.1 fun b hb => by
        have := h b hb; simp only [hasRegion, Bool.or_eq_false_iff] at this; exact this.1.1
      have hv' := hv hw.2.2 fun b hb => by
        have := h b hb; simp only [hasRegion, Bool.or_eq_false_iff] at this; exact this.1.2
      simp only [hu', hv']

/-- It is the specification's room, counted in blocks. -/
theorem roomOf_bytes {t mn : Nat} (s : Tree) : ∀ {x l : Nat}, s.WellFormed 0 l →
    bytes (s.regions (t + mn) x (l + mn)) = roomOf t l s * 2 ^ (t + mn) := by
  have whole : ∀ (s : Tree) {x l : Nat}, s.isFree = true →
      bytes (s.regions (t + mn) x (l + mn)) = roomOf t l s * 2 ^ (t + mn) := by
    intro s x l h
    unfold roomOf Tree.regions
    rw [ite_eq_left h, ite_eq_left h]
    by_cases hl : t ≤ l
    · rw [ite_eq_left hl, ite_eq_left (by omega), ← Nat.pow_add]
      simp only [bytes_cons, bytes_nil, Block.size, Nat.add_zero]
      congr 1; omega
    · rw [ite_eq_right hl, ite_eq_right (by omega)]; simp
  induction s with
  | free => intro x l _; exact whole _ rfl
  | live => intro x l _; simp [roomOf, Tree.regions, Tree.isFree]
  | node u v hu hv =>
    intro x l ⟨h0, h1, h2⟩
    by_cases h : (Tree.node u v).isFree = true
    · exact whole _ h
    · unfold roomOf Tree.regions
      rw [ite_eq_right h, ite_eq_right h, bytes_append, show l + mn - 1 = l - 1 + mn by omega,
        hu h1, hv h2,
        Nat.add_mul]

/-- Counts the blocks of level `t` that lie wholly free from node `j` on, and `acc`. If
`up`, node `j` is counted already. -/
def roomIn (m : Mem) (a l t : UInt64) (h : Room m a.toNat l.toNat) (j k acc : UInt64) (up : Bool)
    (hj : InTree j.toNat k.toNat l.toNat) : UInt64 :=
  if hup : up = true then
    if hk : k < l then
      have hu := hj.up hk
      if he : j &&& 1 = 0 then roomIn m a l t h (j + 1) k acc false (hj.across hk he).2
      else roomIn m a l t h (j >>> (1 : UInt64)) (k + 1) acc true
        (by rw [hu.1, hu.2.1]; exact hu.2.2)
    else acc
  else
    let w := m.get (a + j) (by have := h.addr rfl rfl hj.lt; omega)
    if test w (31 + k) then roomIn m a l t h j k (acc + single (k - t)) true hj
    else if hk : t < k ∧ someRegion w t = true then
      have hk' : 0 < k.toNat := by have : t.toNat < k.toNat := hk.1; omega
      roomIn m a l t h (j + j) (k - 1) acc false (hj.halves' h.level hk').1
    else roomIn m a l t h j k acc true hj
termination_by walkLeft l.toNat j.toNat k.toNat up
decreasing_by
  · subst hup
    rw [(hj.across hk he).1]; exact walkLeft_across hk
  · subst hup
    rw [hu.1, hu.2.1]
    exact walkLeft_up hk (fun e => he ((toNat_even j).mpr e))
  · rw [Bool.not_eq_true] at hup; subst hup; exact walkLeft_done hj
  · rw [Bool.not_eq_true] at hup; subst hup
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    rw [(toNat_double hp).1, pred_toNat hk']; exact walkLeft_down hk'
  · rw [Bool.not_eq_true] at hup; subst hup; exact walkLeft_done hj

/-- What `roomIn` still has to count. -/
abbrev RoomLeft (m : Mem) (a l t : Nat) (j k n : Nat) : Prop :=
  ∃ y, Rest m a l 0 0 (fun k _ s => roomOf t k s) (· + ·) 0 j k y n

theorem roomIn_spec {m : Mem} (a l t : UInt64) (h : Room m a.toNat l.toNat) (j k acc : UInt64)
    (up : Bool) (hj : InTree j.toNat k.toNat l.toNat) (ht : t.toNat ≤ k.toNat) : ∀ {n : Nat},
    RoomLeft m a.toNat l.toNat t.toNat j.toNat k.toNat n →
    (up = true → acc.toNat + n < 2 ^ 64 → (roomIn m a l t h j k acc up hj).toNat = acc.toNat + n) ∧
    (up = false → ∀ s, Holds m a.toNat j.toNat k.toNat s →
      acc.toNat + roomOf t.toNat k.toNat s + n < 2 ^ 64 →
      (roomIn m a l t h j k acc up hj).toNat = acc.toNat + roomOf t.toNat k.toNat s + n) := by
  induction j, k, acc, up, hj using roomIn.induct (m := m) (a := a) (l := l) (t := t) (h := h) with
  | case1 j k acc hj hk hu he ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    obtain ⟨v, n', hv, hr', rfl⟩ := hr.across hk ((toNat_even j).mp he)
    have e := (hj.across hk he).1
    rw [← e] at hv hr'
    rw [roomIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_left he,
      (ih ht ⟨_, hr'⟩).2 rfl v hv (by omega)]
    omega
  | case2 j k acc hj hk hu he ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    obtain ⟨y', hr'⟩ := hr.up hk (fun e => he ((toNat_even j).mpr e))
    rw [← hu.1, ← hu.2.1] at hr'
    rw [roomIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_right he]
    exact (ih (by rw [hu.1]; omega) ⟨_, hr'⟩).1 rfl hb
  | case3 j k acc hj hk =>
    intro n ⟨y, hr⟩
    refine ⟨fun _ hb => ?_, fun h' => by cases h'⟩
    have := hr.done (Nat.le_of_not_lt hk)
    rw [roomIn, dite_eq_left rfl, dite_eq_right hk, this]; rfl
  | case4 j k acc up hj hup w hc ih =>
    intro n hr
    refine ⟨fun h' => absurd h' hup, fun _ s hm hb => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have e31 : (31 + k).toNat = 31 + k.toNat := by rw [UInt64.toNat_add]; simp; omega
    have hc' := hc
    rw [test_eq (by omega), e31] at hc'
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top,
      (bit_nodeWord s hl hm.fits _ hl).2, hasRegion_top hm.fits] at hc'
    rw [roomOf_free hc' ht] at hb ⊢
    have e1 : (single (k - t)).toNat = 2 ^ (k.toNat - t.toNat) := by
      have := toNat_sub (a := k) (b := t) ht
      rw [toNat_single (by omega), this]
    have e2 : (acc + single (k - t)).toNat = acc.toNat + 2 ^ (k.toNat - t.toNat) := by
      rw [UInt64.toNat_add, e1]; omega
    rw [roomIn, dite_eq_right hup]
    exact (ite_eq_left hc).symm ▸ ((ih ht hr).1 rfl (by rw [e2]; exact hb)).trans (by rw [e2])
  | case5 j k acc up hj hup w hc hk hk' ih =>
    intro n ⟨y, hr⟩
    refine ⟨fun h' => absurd h' hup, fun _ s hm hb => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have htk : t.toNat < k.toNat := hk.1
    have e31 : (31 + k).toNat = 31 + k.toNat := by rw [UInt64.toNat_add]; simp; omega
    have hc' := hc
    rw [test_eq (by omega), e31] at hc'
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top,
      (bit_nodeWord s hl hm.fits _ hl).2, hasRegion_top hm.fits] at hc'
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    have hr1 := (someRegion_eq (by omega)).mp hk.2
    obtain ⟨b, hb1, hb2, hb3⟩ := hr1
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top,
      (bit_nodeWord s hl hm.fits _ hb2).2] at hb3
    cases s with
    | free => simp [Tree.isFree] at hc'
    | live => simp [hasRegion] at hb3
    | node u v =>
      obtain ⟨-, -, hu, hv⟩ := hm
      have er : roomOf t.toNat k.toNat (.node u v) =
          roomOf t.toNat (k.toNat - 1) u + roomOf t.toNat (k.toNat - 1) v := by
        conv => lhs; unfold roomOf
        rw [ite_eq_right hc']
      rw [er] at hb ⊢
      have ek : k.toNat - 1 + 1 = k.toNat := by omega
      rw [← ek] at hr
      have hl' := hr.lower (k := k.toNat - 1) hv
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hl'
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hu
      have := (ih (by rw [pred_toNat hk']; omega) ⟨_, hl'⟩).2 rfl u hu
        (by rw [pred_toNat hk']; omega)
      rw [roomIn, dite_eq_right hup]
      refine (ite_eq_right hc).symm ▸ (dite_eq_left hk).symm ▸ this.trans ?_
      rw [pred_toNat hk']; omega
  | case6 j k acc up hj hup w hc hk ih =>
    intro n hr
    refine ⟨fun h' => absurd h' hup, fun _ s hm hb => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have e31 : (31 + k).toNat = 31 + k.toNat := by rw [UInt64.toNat_add]; simp; omega
    have hc' := hc
    rw [test_eq (by omega), e31] at hc'
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top,
      (bit_nodeWord s hl hm.fits _ hl).2] at hc'
    have hz : roomOf t.toNat k.toNat s = 0 := by
      refine roomOf_zero s hm.fits fun b hb => ?_
      rw [Bool.eq_false_iff]
      intro hr
      have hbk := hasRegion_le s hr
      rcases Nat.eq_or_lt_of_le hbk with rfl | hlt
      · exact hc' hr
      · refine hk ⟨show t.toNat < k.toNat by omega, (someRegion_eq (by omega)).mpr
          ⟨b, hb, by omega, ?_⟩⟩
        simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top,
          (bit_nodeWord s hl hm.fits b (by omega)).2]
        exact hr
    rw [hz] at hb ⊢
    rw [roomIn, dite_eq_right hup]
    exact (ite_eq_right hc).symm ▸ (dite_eq_right hk).symm ▸ (ih ht hr).1 rfl hb

/-! ## The room in all trees -/

/-- Counts the blocks of level `t` in the wholly free regions of the roots from `r` on, and
`acc`. -/
def rooms (m : Mem) (h : Wf m) (t r acc : UInt64) : UInt64 :=
  if hr : r < m.get 5 (by have := h.table; simp; omega) then
    have hr' : r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have ha := h.row hr'
    have hm := h.room _ hr'
    if t ≤ m.get (row r + 1) (by omega) then
      rooms m h t (r + 1) (roomIn m (m.get (row r + 2) (by omega)) (m.get (row r + 1) (by omega)) t
        (by simp only [Mem.get_eq, ha.2.1, ha.2.2.1]; exact hm) 1 (m.get (row r + 1) (by omega)) acc
        false ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩)
    else rooms m h t (r + 1) acc
  else acc
termination_by (count m) - r.toNat
decreasing_by
  all_goals
    have := h.few
    rw [UInt64.toNat_add]; simp; omega

/-- The room in the roots from `r` on. -/
noncomputable def roomFrom (m : Mem) (t r : Nat) : Nat :=
  ((List.range' r (count m - r)).map fun s => roomOf t (levelOf m s) (treeOf m s)).sum

theorem roomFrom_step {m : Mem} {t r : Nat} (h : r < count m) :
    roomFrom m t r = roomOf t (levelOf m r) (treeOf m r) + roomFrom m t (r + 1) := by
  unfold roomFrom
  rw [show count m - r = count m - (r + 1) + 1 by omega, List.range'_succ, List.map_cons,
    List.sum_cons]

theorem roomFrom_end {m : Mem} {t r : Nat} (h : count m ≤ r) : roomFrom m t r = 0 := by
  unfold roomFrom; rw [show count m - r = 0 by omega]; rfl

theorem roomFrom_le {m : Mem} (h : Wf m) (t : Nat) : ∀ (d r : Nat), count m - r = d →
    roomFrom m t r * 2 ^ t ≤ d * 2 ^ 30 := by
  intro d
  induction d with
  | zero => intro r hd; rw [roomFrom_end (by omega)]; simp
  | succ d ih =>
    intro r hd
    have hr : r < count m := by omega
    have h1 := ih (r + 1) (by omega)
    have h2 := roomOf_le (t := t) _ (h.holds r hr).fits
    have h3 : 2 ^ levelOf m r ≤ 2 ^ 30 :=
      Nat.pow_le_pow_right (by decide) (h.room r hr).level
    rw [roomFrom_step hr, Nat.add_mul, Nat.succ_mul]; omega

theorem rooms_spec {m : Mem} (h : Wf m) (t r acc : UInt64)
    (hb : acc.toNat + roomFrom m t.toNat r.toNat < 2 ^ 64) :
    (rooms m h t r acc).toNat = acc.toNat + roomFrom m t.toNat r.toNat := by
  induction r, acc using rooms.induct (m := m) (h := h) (t := t) with
  | case1 r acc hr hr' ha hm hc ih =>
    have := h.few
    have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hc' : t.toNat ≤ levelOf m r.toNat := by
      have : t.toNat ≤ _ := hc
      rw [Mem.get_eq, ha.2.1] at this; exact this
    rw [roomFrom_step hr'] at hb ⊢
    have el : (m.get (row r + 1) (by omega)).toNat = levelOf m r.toNat := by
      rw [Mem.get_eq, ha.2.1]; rfl
    have ea : (m.get (row r + 2) (by omega)).toNat = baseOf m r.toNat := by
      rw [Mem.get_eq, ha.2.2.1]; rfl
    have hs := (roomIn_spec (m := m) (m.get (row r + 2) (by omega)) (m.get (row r + 1) (by omega)) t
      (by rw [el, ea]; exact hm) 1 (m.get (row r + 1) (by omega)) acc false
      ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩ hc (n := 0) ⟨_, .top⟩).2 rfl (treeOf m r.toNat)
      (by rw [el, ea]; exact h.holds _ hr') (by rw [el]; omega)
    simp only [el, Nat.add_zero] at hs
    rw [rooms, dite_eq_left hr, ite_eq_left hc, ih (by rw [hs, e]; omega), hs, e]; omega
  | case2 r acc hr hr' ha hm hc ih =>
    have := h.few
    have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hc' : ¬ t.toNat ≤ levelOf m r.toNat := by
      intro h'; refine hc ?_
      rw [UInt64.le_iff_toNat_le, Mem.get_eq, ha.2.1]; exact h'
    have hz : roomOf t.toNat (levelOf m r.toNat) (treeOf m r.toNat) = 0 :=
      roomOf_zero _ (h.holds _ hr').fits fun b hb => by
        rw [Bool.eq_false_iff]; intro hx; have := hasRegion_le _ hx; omega
    rw [roomFrom_step hr', hz] at hb ⊢
    rw [rooms, dite_eq_left hr, ite_eq_right hc, ih (by rw [e]; omega), e]; omega
  | case3 r acc hr =>
    have hr' : ¬ r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    rw [rooms, dite_eq_right hr, roomFrom_end (by omega)]; rfl

/-- The specification's room, counted in blocks. -/
theorem roomFrom_bytes {m : Mem} (h : Wf m) (t : Nat) :
    (stateOf m).roomBytes (t + minOf m) = roomFrom m t 0 * 2 ^ (t + minOf m) := by
  have key : ∀ rs : List Nat, (∀ r ∈ rs, r < count m) →
      bytes ((rs.map fun r => (rootOf m r, treeOf m r)).flatMap fun p =>
        p.2.regions (t + minOf m) p.1.offset p.1.order) =
      (rs.map fun s => roomOf t (levelOf m s) (treeOf m s)).sum * 2 ^ (t + minOf m) := by
    intro rs
    induction rs with
    | nil => intro _; simp
    | cons r rest ih =>
      intro hr
      rw [List.map_cons, List.flatMap_cons, bytes_append,
        ih fun s hs => hr s (List.mem_cons_of_mem _ hs), List.map_cons, List.sum_cons, Nat.add_mul]
      congr 1
      exact roomOf_bytes _ (h.holds r (hr r (List.mem_cons_self ..))).fits
  have := key (List.range (count m)) fun r hr => List.mem_range.mp hr
  unfold roomFrom
  rw [Nat.sub_zero, ← List.range_eq_range']
  exact this

/-! ## The answer -/

/-- One word for each order: how many blocks of it are wanted. -/
structure Wanted where
  /-- The words. -/
  mem : Mem
  /-- There is one for each order. -/
  room : 64 ≤ mem.size

/-- No block of an order below `mn`, from `k` on, is wanted. -/
def noneBelow (c : Wanted) (mn k : UInt64) : Bool :=
  if hk : k < 64 ∧ k < mn then
    if c.mem.get k (by have := c.room; have : k.toNat < 64 := hk.1; omega) = 0 then
      noneBelow c mn (k + 1)
    else false
  else true
termination_by 64 - k.toNat
decreasing_by
  have : k.toNat < 64 := hk.1
  rw [UInt64.toNat_add]; simp; omega

/-- Compares what is wanted with the room, from order `k` down. `need` is what is wanted
of larger orders, counted in blocks of order `k + 1`. -/
def fitsFrom (m : Mem) (h : Wf m) (c : Wanted) (k need : UInt64) (hk : k < 64) : UInt64 :=
  let mn := m.get 4 (by have := h.table; simp; omega)
  if mn ≤ k then
    let n := c.mem.get k (by have := c.room; have : k.toNat < 64 := hk; omega)
    if n = 0 then
      if h0 : 0 < k then
        fitsFrom m h c (k - 1) (need + need) (by
          have h1 : k.toNat < 64 := hk; have h2 : 0 < k.toNat := h0
          show (k - 1).toNat < 64; rw [pred_toNat h2]; omega)
      else 0
    else
      let r := rooms m h (k - mn) 0 0
      if n ≤ r ∧ need + need + n ≤ r then
        if h0 : 0 < k then
          fitsFrom m h c (k - 1) (need + need + n) (by
            have h1 : k.toNat < 64 := hk; have h2 : 0 < k.toNat := h0
            show (k - 1).toNat < 64; rw [pred_toNat h2]; omega)
        else 0
      else 3
  else 0
termination_by k.toNat
decreasing_by all_goals (have h2 : 0 < k.toNat := h0; rw [pred_toNat h2]; omega)

/-- Whether all the wanted blocks could be taken now: 0 yes, 2 one is below the smallest
order, 3 no.

It has no `@[export]`. Lean makes an exported function the owner of its arguments,
and one that only reads them would then have to release them, which needs Lean's
runtime. `crates/cada-tree/build.rs` gives this one its C name, `cada_tree_fits`. -/
def fitsAll (p : @& BlockTree) (c : @& Wanted) : UInt64 :=
  if noneBelow c (p.mem.get 4 (by have := p.wf.table; simp; omega)) 0 then
    fitsFrom p.mem p.wf c 63 0 (by decide)
  else 2

end Cada.Core.BlockTree

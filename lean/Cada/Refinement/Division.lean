-- SPDX-License-Identifier: MIT
import Cada.Core.TreeSplits
import Cada.Refinement.BlockTree

/-!
# Counting splits: the core does what the specification says

`divided_eq` and `mostDivided_eq`: the core's count of divided blocks, and of the most
that can ever be, are the specification's.

`splits_eq`: for every tree and every list of demands that the wanted counts describe, the
core gives the specification's number, or refuses for the same reason. The count is one
word, and `splits_small` shows that no true count reaches the words that mean a refusal.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree State Refusal)

/-! ## The counts -/

theorem nodes_overRoots (m : Mem) :
    (stateOf m).nodes = overRoots m (fun s => (treeOf m s).nodes) 0 := by
  unfold State.nodes stateOf overRoots
  rw [Nat.sub_zero, ← List.range_eq_range', List.map_map]; rfl

theorem maxNodes_overRoots (m : Mem) :
    (stateOf m).config.maxNodes = overRoots m (fun r => 2 ^ levelOf m r - 1) 0 := by
  unfold Cada.BlockTree.Config.maxNodes State.config stateOf overRoots
  rw [Nat.sub_zero, ← List.range_eq_range', List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp [rootOf]

theorem maxNodes_le {m : Mem} (h : Wf m) : (stateOf m).config.maxNodes ≤ 2 ^ 46 := by
  have e := maxNodes_overRoots m
  have := overRoots_le (m := m) (f := fun r => 2 ^ levelOf m r - 1) (fun r hr => by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (h.room r hr).level
    omega) _ 0 rfl
  have := h.few
  rw [e]; omega

/-- The core's count of divided blocks is the specification's. -/
theorem divided_eq (p : BlockTree) : (dividedAll p).toNat = p.state.nodes := by
  have h1 := Cada.BlockTree.nodes_le p.wf.invariant
  have h2 := maxNodes_le p.wf
  have h3 := nodes_overRoots p.mem
  have h4 := dividedFrom_spec p.wf 0 0 (by
    simp only [UInt64.toNat_zero]; rw [← h3]
    have : (stateOf p.mem).nodes ≤ (stateOf p.mem).config.maxNodes := h1
    omega)
  simp only [UInt64.toNat_zero, Nat.zero_add] at h4
  rw [dividedAll, h4, ← h3]; rfl

/-- The core's limit on divided blocks is the specification's. -/
theorem mostDivided_eq (p : BlockTree) : (mostDividedAll p).toNat = p.state.config.maxNodes := by
  have h1 := maxNodes_le p.wf
  have h2 := maxNodes_overRoots p.mem
  have h3 := mostFrom_spec p.wf 0 0 (by
    simp only [UInt64.toNat_zero]; rw [← h2]; omega)
  simp only [UInt64.toNat_zero, Nat.zero_add] at h3
  rw [mostDividedAll, h3, ← h2]; rfl

/-- The specification's free blocks of one order. -/
theorem freeAt_eq {m : Mem} (h : Wf m) (t : Nat) :
    (stateOf m).freeAt (t + minOf m) = leavesFrom m t 0 := by
  have key : ∀ rs : List Nat, (∀ r ∈ rs, r < count m) →
      ((((rs.map fun r => (rootOf m r, treeOf m r)).flatMap fun p =>
        p.2.freeBlocks p.1.offset p.1.order)).map (·.order)).count (t + minOf m) =
      (rs.map fun s => leavesOf t (levelOf m s) (treeOf m s)).sum := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons r rest ih =>
      intro hr
      rw [List.map_cons, List.flatMap_cons, List.map_append, List.count_append,
        ih fun s hs => hr s (List.mem_cons_of_mem _ hs), List.map_cons, List.sum_cons]
      congr 1
      exact leavesOf_count _ (h.holds r (hr r (List.mem_cons_self ..))).fits
  have := key (List.range (count m)) fun r hr => List.mem_range.mp hr
  unfold leavesFrom overRoots
  rw [Nat.sub_zero, ← List.range_eq_range']
  exact this

theorem Tallies.demandsOf {c : Wanted} {ds : List Cada.BlockTree.Demand} (ht : Tallies c ds)
    {k : Nat} (hk : k < 64) : (c.mem.read k).toNat = Cada.BlockTree.demandsOf ds k := by
  rw [ht.2 k hk]
  clear ht
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [Cada.BlockTree.demandsOf_cons, ← ih, List.filter_cons]
    by_cases h : d.order = k <;> simp [h]

theorem topOrder_le {m : Mem} (h : Wf m) {ds : List Cada.BlockTree.Demand}
    (hd : ∀ d ∈ ds, d.order < 64) : Cada.BlockTree.topOrder (stateOf m) ds ≤ 63 := by
  have h1 : (stateOf m).config.maxOrder ≤ 63 := by
    have : ∀ r ∈ (stateOf m).config.roots, r.order ≤ 63 := by
      intro r hr
      simp only [State.config, stateOf, List.map_map, List.mem_map, List.mem_range] at hr
      obtain ⟨i, hi, rfl⟩ := hr
      exact h.order i hi
    unfold Cada.BlockTree.Config.maxOrder
    revert this
    generalize (stateOf m).config.roots = rs
    intro this
    induction rs with
    | nil => exact Nat.zero_le _
    | cons r rs ih =>
      have := ih fun x hx => this x (List.mem_cons_of_mem _ hx)
      have := ‹∀ r' ∈ r :: rs, r'.order ≤ 63› r (List.mem_cons_self ..)
      simp only [List.foldr_cons]; omega
  unfold Cada.BlockTree.topOrder
  induction ds with
  | nil => exact h1
  | cons d ds ih =>
    have := ih fun x hx => hd x (List.mem_cons_of_mem _ hx)
    have := hd d (List.mem_cons_self ..)
    simp only [List.foldr_cons]; omega

/-- A count of splits is far below the words that mean a refusal. -/
theorem splits_small {m : Mem} (h : Wf m) {ds : List Cada.BlockTree.Demand} {n : Nat}
    (hn : Cada.BlockTree.splits (stateOf m) ds = .ok n) : n ≤ 2 ^ 46 := by
  obtain ⟨placed, s', h1, h2⟩ := Cada.BlockTree.splits_takeAll h.invariant hn
  obtain ⟨-, -, h3, h4, -⟩ := Cada.BlockTree.takeAll_ok h.invariant h1
  have h5 := Cada.BlockTree.nodes_le h3
  rw [h4] at h5
  have := maxNodes_le h
  omega

/-! ## The splits -/

/-- What `splitsAll` answers with one word. -/
noncomputable def splitsReply (w : UInt64) : Except Refusal Nat :=
  if w.toNat < 2 ^ 63 then .ok w.toNat else .error (refusalOf (w.toNat - 2 ^ 63))

theorem splitsReply_refused {n : Nat} {w : UInt64} (h : w.toNat = 2 ^ 63 + n) :
    splitsReply w = .error (refusalOf n) := by
  rw [splitsReply, ite_eq_right (by omega), h, Nat.add_sub_cancel_left]

theorem splitsFrom_spec {m : Mem} (h : Wf m) (c : Wanted) {ds : List Cada.BlockTree.Demand}
    (ht : Tallies c ds) (k s acc : UInt64) (hk : minOf m ≤ k.toNat) (hk' : k.toNat ≤ 64)
    (hs : s.toNat = Cada.BlockTree.splitsAt (stateOf m) ds k.toNat)
    (ha : acc.toNat = ((List.range (k.toNat + 1)).map
      (Cada.BlockTree.splitsAt (stateOf m) ds)).sum % 2 ^ 64) :
    (Cada.BlockTree.splitsAt (stateOf m) ds 64 = 0 ∧ (splitsFrom m h c k s acc).toNat =
      ((List.range 64).map (Cada.BlockTree.splitsAt (stateOf m) ds)).sum % 2 ^ 64) ∨
    (Cada.BlockTree.splitsAt (stateOf m) ds 64 ≠ 0 ∧
      splitsFrom m h c k s acc = 0x8000000000000003) := by
  have next : ∀ {k : UInt64}, k < 64 → (k + 1).toNat = k.toNat + 1 := fun {k} hk => by
    have : k.toNat < 64 := hk
    rw [UInt64.toNat_add]; simp; omega
  induction k, s, acc using splitsFrom.induct (m := m) (h := h) (c := c) with
  | case1 k s acc hlt n h0 ih =>
    have hlt' : k.toNat < 64 := hlt
    have hn0 := congrArg UInt64.toNat h0.1
    simp only [n, Mem.get_eq] at hn0
    rw [ht.demandsOf hlt'] at hn0
    have hs0 := congrArg UInt64.toNat h0.2
    rw [hs] at hs0
    have hz : Cada.BlockTree.splitsAt (stateOf m) ds (k.toNat + 1) = 0 := by
      simp only [UInt64.toNat_zero] at hn0 hs0
      simp only [Cada.BlockTree.splitsAt, hn0, hs0]; omega
    rw [splitsFrom, dite_eq_left hlt]
    refine (ite_eq_left h0).symm ▸ ih ?_ ?_ ?_ ?_
    · rw [next hlt]; omega
    · rw [next hlt]; omega
    · rw [next hlt, hz]; rfl
    · rw [next hlt, Cada.BlockTree.sum_range_succ, hz, Nat.add_zero]; exact ha
  | case2 k s acc hlt n h0 s' ih =>
    have hlt' : k.toNat < 64 := hlt
    have hkm : m.read 4 ≤ k := hk
    have et : (k - m.read 4).toNat = k.toNat - minOf m := toNat_sub hkm
    have hle := leavesFrom_le h (k.toNat - minOf m)
    have hl := leaves_spec h (k - m.read 4) 0 0 (by rw [et, UInt64.toNat_zero]; omega)
    rw [et, UInt64.toNat_zero, Nat.zero_add, ← freeAt_eq h,
      show k.toNat - minOf m + minOf m = k.toNat by omega] at hl
    have hs' : s'.toNat = Cada.BlockTree.splitsAt (stateOf m) ds (k.toNat + 1) := by
      simp only [s', n, toNat_shortage, Mem.get_eq, UInt64.reduceToNat, hl, hs, ht.demandsOf hlt']
      rfl
    rw [splitsFrom, dite_eq_left hlt]
    refine (ite_eq_right h0).symm ▸ ih ?_ ?_ ?_ ?_
    · rw [next hlt]; omega
    · rw [next hlt]; omega
    · rw [next hlt]; exact hs'
    · rw [next hlt, Cada.BlockTree.sum_range_succ, UInt64.toNat_add, ha, hs']; omega
  | case3 k acc hlt =>
    have hlt' : ¬ k.toNat < 64 := hlt
    have e : k.toNat = 64 := by omega
    rw [e] at hs
    rw [e, Cada.BlockTree.sum_range_succ, ← hs, UInt64.toNat_zero, Nat.add_zero] at ha
    refine .inl ⟨hs.symm, ?_⟩
    rw [splitsFrom, dite_eq_right hlt, ite_eq_left rfl, ha]
  | case4 k s acc hlt h0 =>
    have hlt' : ¬ k.toNat < 64 := hlt
    have e : k.toNat = 64 := by omega
    rw [e] at hs
    refine .inr ⟨fun hz => h0 (UInt64.toNat_inj.mp (by rw [hs, hz]; rfl)), ?_⟩
    rw [splitsFrom, dite_eq_right hlt, ite_eq_right h0]

/-- The core's answer is the specification's, for every list with the counts it is
given. -/
theorem splits_eq (p : BlockTree) (c : Wanted) {ds : List Cada.BlockTree.Demand}
    (ht : Tallies c ds) : Cada.BlockTree.splits p.state ds = splitsReply (splitsAll p c) := by
  have h := p.wf
  have hn := noneBelow_iff c (p.mem.get 4 (by have := h.table; simp; omega)) 0
  have e4 : (p.mem.get 4 (by have := h.table; simp; omega)).toNat = minOf p.mem := by
    rw [Mem.get_eq]; rfl
  rw [e4] at hn
  have hmo : p.state.minOrder = minOf p.mem := rfl
  have htop := topOrder_le h ht.1
  unfold splitsAll
  by_cases hb : noneBelow c (p.mem.get 4 (by have := h.table; simp; omega)) 0 = true
  · have hlow : ∀ d ∈ ds, minOf p.mem ≤ d.order := by
      intro d hd
      refine Nat.le_of_not_lt fun hlt => ?_
      have := hn.mp hb d.order (by simp) (ht.1 d hd) hlt
      rw [ht.2 _ (ht.1 d hd), List.length_eq_zero_iff, List.filter_eq_nil_iff] at this
      exact this d hd (by simp)
    -- nothing is wanted of the orders up to the smallest
    have hzero : ∀ k ≤ minOf p.mem, Cada.BlockTree.splitsAt (stateOf p.mem) ds k = 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hd : Cada.BlockTree.demandsOf ds k = 0 :=
          List.count_eq_zero.mpr fun hx => by
            obtain ⟨d, hd, e⟩ := List.mem_map.mp hx
            have := hlow d hd; omega
        simp only [Cada.BlockTree.splitsAt, hd, ih (by omega)]; omega
    have hsum : ∀ k ≤ minOf p.mem + 1, ((List.range k).map
        (Cada.BlockTree.splitsAt (stateOf p.mem) ds)).sum = 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [Cada.BlockTree.sum_range_succ, ih (by omega), hzero k (by omega)]
    rw [ite_eq_left hb]
    by_cases hm : minOf p.mem ≤ 64
    · have hstart := splitsFrom_spec h c ht (p.mem.get 4 (by have := h.table; simp; omega)) 0 0
        (by rw [e4]; exact Nat.le_refl _) (by rw [e4]; exact hm)
        (by rw [e4, hzero _ (Nat.le_refl _)]; rfl) (by rw [e4, hsum _ (Nat.le_refl _)]; rfl)
      rcases hstart with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · have hok : Cada.BlockTree.splits p.state ds = .ok ((List.range 64).map
            (Cada.BlockTree.splitsAt (stateOf p.mem) ds)).sum := (Cada.BlockTree.splits_ok h.invariant htop _).mpr ⟨hlow, r1, rfl⟩
        have := splits_small h hok
        rw [Nat.mod_eq_of_lt (by omega)] at r2
        rw [splitsReply, r2, ite_eq_left (by omega)]
        exact hok
      · rw [r2, splitsReply_refused (n := 3) (by decide)]
        have hno : ∀ n, Cada.BlockTree.splits p.state ds ≠ .ok n := fun n hn =>
          r1 ((Cada.BlockTree.splits_ok h.invariant htop n).mp hn).2.1
        unfold Cada.BlockTree.splits at hno ⊢
        rw [ite_eq_right (by
          simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, hmo]
          exact fun d hd => by have := hlow d hd; omega)] at hno ⊢
        refine ite_eq_right fun h' => ?_
        exact hno _ (ite_eq_left h')
    -- a tree with no roots may have a smallest order that no list can ask for
    · have hnil : ds = [] := List.eq_nil_iff_forall_not_mem.mpr fun d hd => by
        have := hlow d hd; have := ht.1 d hd; omega
      rw [splitsFrom, dite_eq_right (by
        intro hk
        have hk' : (p.mem.get 4 (by have := h.table; simp; omega)).toNat < 64 := hk
        omega), ite_eq_left rfl, hnil]
      exact Cada.BlockTree.splits_nil h.invariant
  · rw [ite_eq_right hb, splitsReply_refused (n := 2) (by decide)]
    have : ∃ d ∈ ds, d.order < minOf p.mem := by
      refine Classical.byContradiction fun hno => hb (hn.mpr fun i _ h1 h2 => ?_)
      rw [ht.2 i h1, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro d hd e
      exact hno ⟨d, hd, by simp only [decide_eq_true_eq] at e; omega⟩
    unfold Cada.BlockTree.splits
    exact ite_eq_left (by simpa [hmo] using this)

end Cada.Core.BlockTree

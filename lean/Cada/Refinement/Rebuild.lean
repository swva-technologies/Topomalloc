-- SPDX-License-Identifier: MIT
import Cada.Core.TreeRebuild
import Cada.Refinement.BlockTree
import Cada.Theorems.Rebuild

/-!
# A tree from its leaves: the core does what the specification says

`rebuild_eq`: on a tree that has just started, the core accepts a list of leaves exactly
when the specification's `fromBlocks` does, leaves the same tree, and refuses for the same
reason. `rebuild_restores` joins that to `fromBlocks_leaves`: the leaves of any tree give that
tree back.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (State Leaf Unfit Reply fromBlocks)

/-- The leaf that two words stand for. -/
def leafOf (off shape : UInt64) : Leaf := ⟨⟨off.toNat, shape.toNat / 2⟩, shape.toNat % 2 = 1⟩

/-- The leaves in the caller's words. -/
noncomputable def listed (m : Mem) (n : Nat) : List Leaf :=
  (List.range n).map fun i => leafOf (m.read (2 * i)) (m.read (2 * i + 1))

/-- The leaves from `i` on. -/
noncomputable def listedFrom (m : Mem) (n i : Nat) : List Leaf :=
  (List.range' i (n - i)).map fun i => leafOf (m.read (2 * i)) (m.read (2 * i + 1))

theorem listedFrom_step {m : Mem} {n i : Nat} (h : i < n) :
    listedFrom m n i = leafOf (m.read (2 * i)) (m.read (2 * i + 1)) :: listedFrom m n (i + 1) := by
  unfold listedFrom
  rw [show n - i = n - (i + 1) + 1 by omega, List.range'_succ, List.map_cons]

theorem listedFrom_end {m : Mem} {n i : Nat} (h : n ≤ i) : listedFrom m n i = [] := by
  unfold listedFrom; rw [show n - i = 0 by omega]; rfl

/-! ## One step -/

/-- What a commit did, by its status. -/
theorem commit_result (p : BlockTree) (kind off ord : UInt64) :
    let q := commit p kind off ord
    match Cada.BlockTree.commit p.state (stepOf kind ⟨off.toNat, ord.toNat⟩) with
    | .ok s => q.mem.read 0 = 0 ∧ q.state = s
    | .error _ => q.mem.read 0 ≠ 0 ∧ q.state = p.state := by
  intro q
  have h := commit_eq p kind off ord
  have z : (q.mem.read 0).toNat = 0 ↔ q.mem.read 0 = 0 :=
    ⟨fun h => UInt64.toNat_inj.mp h, fun h => by rw [h]; rfl⟩
  simp only [Cada.BlockTree.exec] at h
  split
  next s e =>
    rw [e] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine ⟨z.mp (Decidable.byContradiction fun hne => ?_), h1.symm⟩
    unfold BlockTree.commitReply at h2
    rw [ite_eq_right hne] at h2; cases h2
  next r e =>
    rw [e] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine ⟨fun h0 => ?_, h1.symm⟩
    unfold BlockTree.commitReply at h2
    rw [ite_eq_left (z.mpr h0)] at h2; cases h2

theorem commit_attempt (p : BlockTree) (kind off ord : UInt64) :
    (commit p kind off ord).state = p.state.attempt (stepOf kind ⟨off.toNat, ord.toNat⟩) := by
  have h := commit_result p kind off ord
  unfold State.attempt
  simp only at h
  split at h <;> simp_all

theorem cut_eq (p : BlockTree) (off ord k : UInt64) (hk : k.toNat < 64) :
    (cut p off ord k).state = Cada.BlockTree.cut p.state ⟨off.toNat, ord.toNat⟩ k.toNat := by
  induction p, k using cut.induct (off := off) (ord := ord) with
  | case1 p k hlt ih =>
    have hlt' : ord.toNat < k.toNat := hlt
    have hp : (k - 1).toNat = k.toNat - 1 := pred_toNat (by omega)
    rw [cut, ite_eq_left hlt, ih (by omega), commit_attempt, hp]
    obtain ⟨j, hj⟩ : ∃ j, k.toNat = j + 1 := ⟨k.toNat - 1, by omega⟩
    have e : ((off >>> k) <<< k).toNat = off.toNat / 2 ^ k.toNat * 2 ^ k.toNat := by
      rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hk, toNat_shr hk, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) off.toNat_lt)
    rw [e, hj, Nat.add_sub_cancel]
    conv => rhs; unfold Cada.BlockTree.cut
    rw [ite_eq_left (show ord.toNat < j + 1 by omega)]
    simp [stepOf, Block.above]
  | case2 p k hlt =>
    have hlt' : ¬ ord.toNat < k.toNat := hlt
    rw [cut, ite_eq_right hlt]
    cases hj : k.toNat with
    | zero => rfl
    | succ j =>
      unfold Cada.BlockTree.cut
      rw [ite_eq_right (show ¬ ord.toNat < j + 1 by omega)]

theorem maxOrder_eq (p : BlockTree) :
    (topFrom p.mem p.wf 0 0).toNat < 64 ∧
      (topFrom p.mem p.wf 0 0).toNat = p.state.config.maxOrder := by
  obtain ⟨h1, h2⟩ := topFrom_spec p.wf 0 0 (by decide)
  refine ⟨h1, h2.trans ?_⟩
  have key : ∀ (l : List Nat) (t : Nat), l.foldl max t = max t (l.foldr max 0) := by
    intro l
    induction l with
    | nil => intro t; simp
    | cons a l ih => intro t; simp only [List.foldl_cons, List.foldr_cons, ih]; omega
  rw [key, UInt64.toNat_zero, Nat.zero_max, Nat.sub_zero, ← List.range_eq_range']
  unfold Cada.BlockTree.Config.maxOrder State.config BlockTree.state stateOf
  simp only [List.map_map, List.foldr_map]
  rfl

/-! ## The loops -/

theorem shape_eq (w : UInt64) :
    (w >>> 1).toNat = w.toNat / 2 ∧ (w &&& 1 = 0 ↔ ¬ w.toNat % 2 = 1) := by
  refine ⟨by rw [toNat_shr (by decide)]; rfl, ?_⟩
  rw [← UInt64.toNat_inj, UInt64.toNat_and]
  simp only [UInt64.reduceToNat, Nat.and_one_is_mod]; omega

theorem freeFrom_eq (n : UInt64) (c : Leaves n) (p : BlockTree) (i : UInt64) :
    (freeFrom n c p i).mem.read 0 = 0 ∧ (freeFrom n c p i).state =
      Cada.BlockTree.freeLeaves p.state (listedFrom c.mem n.toNat i.toNat) := by
  induction p, i using freeFrom.induct (n := n) (c := c) with
  | case1 p i h ha w hw ih =>
    rw [freeFrom, dite_eq_left h]
    simp only
    rw [ite_eq_left hw]
    refine ⟨ih.1, ih.2.trans ?_⟩
    have ew : w = c.mem.read (2 * i.toNat + 1) := by simp only [w, Mem.get_eq, ha.2.1]
    rw [listedFrom_step (show i.toNat < n.toNat from h), commit_attempt, ha.2.2.2, (shape_eq _).1]
    conv => rhs; unfold Cada.BlockTree.freeLeaves
    have := (shape_eq w).2.mp hw
    rw [ew] at this
    simp [leafOf, this, Mem.get_eq, ha.1, ha.2.1, stepOf, w]
  | case2 p i h ha w hw ih =>
    rw [freeFrom, dite_eq_left h]
    simp only
    rw [ite_eq_right hw]
    refine ⟨ih.1, ih.2.trans ?_⟩
    have ew : w = c.mem.read (2 * i.toNat + 1) := by simp only [w, Mem.get_eq, ha.2.1]
    rw [listedFrom_step (show i.toNat < n.toNat from h), ha.2.2.2]
    conv => rhs; unfold Cada.BlockTree.freeLeaves
    have := mt (shape_eq w).2.mpr hw
    rw [ew] at this
    simp only [Decidable.not_not] at this
    simp [leafOf, this]
  | case3 p i h =>
    have h' : ¬ i.toNat < n.toNat := h
    rw [freeFrom, dite_eq_right h, listedFrom_end (by omega)]
    have hm : 4 ≤ p.mem.size := by have := p.wf.table; omega
    exact ⟨read_status hm 0, (p.wf.quiet (status_quiet hm 0)).2⟩

/-- A plan for a smallest block finds a step exactly when something is free. -/
theorem plan_finds (p : BlockTree) :
    let q := plan p (p.mem.read 4)
    (q.mem.read 0 = 0 ↔ p.state.free ≠ []) ∧ q.state = p.state := by
  intro q
  have hs : p.state.Invariant := p.wf.invariant
  have h := plan_eq p (p.mem.read 4)
  have z : (q.mem.read 0).toNat = 0 ↔ q.mem.read 0 = 0 :=
    ⟨fun h => UInt64.toNat_inj.mp h, fun h => by rw [h]; rfl⟩
  have em : (p.mem.read 4).toNat = p.state.minOrder := rfl
  rw [em] at h
  have key : (∃ step, Cada.BlockTree.plan p.state p.state.minOrder = .ok step) ↔
      p.state.free ≠ [] := by
    constructor
    · rintro ⟨step, e⟩ hf
      have hn : ¬ ∃ b : Block, b.order = p.state.minOrder ∧ p.state.Available b := by
        rintro ⟨b, -, -, ⟨r, hr, hi⟩, hd⟩
        have := b.size_pos
        obtain ⟨l, hl, h1, h2⟩ := Cada.BlockTree.leaf_at hs hr (x := b.offset) hi.1
          (Nat.lt_of_lt_of_le (by unfold Block.stop; omega) hi.2)
        rw [hf] at hl
        have := hd l (hl.resolve_right (by simp))
        unfold Block.Disjoint Block.stop at *; omega
      rw [(Cada.BlockTree.plan_refuses_iff hs _ .exhausted).mpr
        (.inr ⟨Nat.le_refl _, hn, rfl⟩)] at e
      cases e
    · intro hf
      unfold Cada.BlockTree.plan
      rw [ite_eq_right (Nat.lt_irrefl _)]
      cases e : Cada.BlockTree.bestFit p.state.minOrder p.state.free with
      | some b => exact ⟨_, rfl⟩
      | none =>
        obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hf
        exact absurd (Cada.BlockTree.free_geometry hs hf).2.2
          (Cada.BlockTree.bestFit_none.mp e f hf)
  rw [← key, ← z]
  simp only [Cada.BlockTree.exec] at h
  split at h
  next step e =>
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine ⟨⟨fun _ => ⟨step, e⟩, fun _ => Decidable.byContradiction fun hne => ?_⟩, h1.symm⟩
    unfold BlockTree.planReply at h2
    rw [ite_eq_right hne] at h2; cases h2
  next r e =>
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine ⟨⟨fun h0 => ?_, fun ⟨step, e'⟩ => ?_⟩, h1.symm⟩
    · unfold BlockTree.planReply at h2
      rw [ite_eq_left h0] at h2; cases h2
    · rw [e] at e'; cases e'

/-! ## The whole call -/

/-- What the core says of each result of the specification. -/
def Rebuilt (q : BlockTree) : Except Unfit State → Prop
  | .ok s => q.mem.read 0 = 0 ∧ q.state = s
  | .error .gap => q.mem.read 0 = 7
  | .error _ => q.mem.read 0 = 4

/-- A take that does not fit has status 4. -/
theorem take_status {p : BlockTree} {off ord : UInt64} (h : (commit p 0 off ord).mem.read 0 ≠ 0) :
    (commit p 0 off ord).mem.read 0 = 4 := by
  have h1 := commit_result p 0 off ord
  have h2 := (Prod.mk.inj (commit_eq p 0 off ord)).2
  simp only [stepOf, ite_true] at h1 h2
  cases e : Cada.BlockTree.commit p.state (.take ⟨off.toNat, ord.toNat⟩) with
  | ok s => rw [e] at h1; exact absurd h1.1 h
  | error r =>
    have hr : r = .notFree := by
      unfold Cada.BlockTree.commit at e
      split at e
      · cases e
      · exact (Except.error.inj e).symm
    subst hr
    simp only [e] at h2
    unfold BlockTree.commitReply at h2
    rw [ite_eq_right (show ¬ ((commit p 0 off ord).mem.read 0).toNat = 0 from
      fun h0 => h (UInt64.toNat_inj.mp h0))] at h2
    have h3 := Reply.refused.inj h2
    refine UInt64.toNat_inj.mp ?_
    unfold refusalOf at h3
    repeat' split at h3
    all_goals first | assumption | cases h3

theorem takeFrom_eq (n : UInt64) (c : Leaves n) (top : UInt64) (ht : top.toNat < 64)
    (p : BlockTree) (i : UInt64) (hc : p.state.config.maxOrder = top.toNat) :
    Rebuilt (takeFrom n c top p i)
      (match Cada.BlockTree.takeLeaves p.state (listedFrom c.mem n.toNat i.toNat) with
        | .error e => .error e
        | .ok s => if s.free = [] then .ok (Cada.BlockTree.freeLeaves s (listed c.mem n.toNat))
            else .error .gap) := by
  induction p, i using takeFrom.induct (n := n) (c := c) (top := top) with
  | case1 p i h ha off ord q hq ih =>
    have hr := commit_result (cut p off ord top) 0 off ord
    have hk := Cada.BlockTree.cut_keeps (show p.state.Invariant from p.wf.invariant) ⟨off.toNat, ord.toNat⟩ top.toNat
    simp only [stepOf, ite_true, cut_eq _ _ _ _ ht] at hr
    have hq0 : q.mem.read 0 = 0 := by simpa using hq
    rw [takeFrom, dite_eq_left h]
    simp only
    rw [ite_eq_left hq, listedFrom_step (show i.toNat < n.toNat from h)]
    unfold Cada.BlockTree.takeLeaves Cada.BlockTree.takeAt
    rw [hc]
    have el : (leafOf (c.mem.read (2 * i.toNat)) (c.mem.read (2 * i.toNat + 1))).block =
        ⟨off.toNat, ord.toNat⟩ := by
      simp [leafOf, off, ord, Mem.get_eq, ha.1, ha.2.1, (shape_eq _).1]
    rw [el]
    split at hr
    next s e =>
      obtain ⟨-, hs⟩ := hr
      have hs : q.state = s := hs
      rw [e]
      simp only
      rw [← hs, ← ha.2.2.2]
      refine ih ?_
      have := (Cada.BlockTree.commit_spec hk.1 e).2.1
      rw [hs, this, hk.2.1, hc]
    next r e => exact absurd hq0 hr.1
  | case2 p i h ha off ord q hq =>
    have hr := commit_result (cut p off ord top) 0 off ord
    simp only [stepOf, ite_true, cut_eq _ _ _ _ ht] at hr
    have hq0 : q.mem.read 0 ≠ 0 := by simpa using hq
    rw [takeFrom, dite_eq_left h]
    simp only
    rw [ite_eq_right hq, listedFrom_step (show i.toNat < n.toNat from h)]
    unfold Cada.BlockTree.takeLeaves Cada.BlockTree.takeAt
    rw [hc]
    have el : (leafOf (c.mem.read (2 * i.toNat)) (c.mem.read (2 * i.toNat + 1))).block =
        ⟨off.toNat, ord.toNat⟩ := by
      simp [leafOf, off, ord, Mem.get_eq, ha.1, ha.2.1, (shape_eq _).1]
    rw [el]
    split at hr
    next s e => exact absurd hr.1 hq0
    next r e => rw [e]; exact take_status hq0
  | case3 p i h q hs hq =>
    have h' : ¬ i.toNat < n.toNat := h
    have hp := plan_finds p
    have hq0 : q.mem.read 0 = 0 := by simpa using hq
    rw [takeFrom, dite_eq_right h]
    simp only
    rw [ite_eq_left hq, listedFrom_end (by omega)]
    unfold Cada.BlockTree.takeLeaves
    have e : plan p (p.mem.read 4) = q := by simp [q]
    simp only [e] at hp
    simp only
    rw [ite_eq_right (hp.1.mp hq0)]
    exact read_status hs 7
  | case4 p i h q hs hq =>
    have h' : ¬ i.toNat < n.toNat := h
    have hp := plan_finds p
    have hq0 : q.mem.read 0 ≠ 0 := by simpa using hq
    rw [takeFrom, dite_eq_right h]
    simp only
    rw [ite_eq_right hq, listedFrom_end (by omega)]
    unfold Cada.BlockTree.takeLeaves
    have e : plan p (p.mem.read 4) = q := by simp [q]
    simp only [e] at hp
    simp only
    rw [ite_eq_left (Decidable.byContradiction fun hf => hq0 (hp.1.mpr hf))]
    have hf := freeFrom_eq n c q 0
    rw [hp.2] at hf
    have e0 : listedFrom c.mem n.toNat (0 : UInt64).toNat = listed c.mem n.toNat := by
      simp [listedFrom, listed, List.range_eq_range']
    rw [e0] at hf
    exact hf

/-- **On a tree that has just started the core does what `fromBlocks` says:** it accepts the
same lists of leaves, leaves the same tree, and refuses for the same reason. -/
theorem rebuild_eq (n : UInt64) (c : Leaves n) (p : BlockTree) {cfg : Cada.BlockTree.Config}
    (hp : Cada.BlockTree.start cfg = .ok p.state) :
    Rebuilt (rebuildAll n c p) (fromBlocks cfg (listed c.mem n.toNat)) := by
  obtain ⟨h1, h2⟩ := maxOrder_eq p
  have h := takeFrom_eq n c _ h1 p 0 h2.symm
  have e0 : listedFrom c.mem n.toNat (0 : UInt64).toNat = listed c.mem n.toNat := by
    simp [listedFrom, listed, List.range_eq_range']
  rw [e0] at h
  unfold fromBlocks
  rw [hp]
  exact h

/-- **The leaves of a tree give that tree back.** Here `s` is any tree that can be reached, and
`p` a new one over the same roots. -/
theorem rebuild_restores (n : UInt64) (c : Leaves n) (p : BlockTree) {s : State}
    (hs : s.Invariant) (hp : Cada.BlockTree.start s.config = .ok p.state)
    (hl : (listed c.mem n.toNat).Perm s.leaves) :
    (rebuildAll n c p).mem.read 0 = 0 ∧ (rebuildAll n c p).state = s := by
  have h := rebuild_eq n c p hp
  rw [Cada.BlockTree.fromBlocks_leaves hs hl] at h
  exact h

end Cada.Core.BlockTree

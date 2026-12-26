-- SPDX-License-Identifier: MIT
import Cada.Core.TreeStart
import Cada.Core.TreeFits
import Cada.Core.TreeMerge
import Cada.Core.TreePlace
import Cada.Refinement.Carve
import Cada.Theorems.Placement

/-!
# The block tree's core does what its specification says

`stateOf` turns the core's words into a state of the specification, and
`planReply` and `commitReply` its answer words into a reply. The theorems say
that every call of the core, on every argument, does to that state and answers
what `Cada.BlockTree.exec` does.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree Step State Refusal Request Reply bestFit updateRoots)

/-- The specification's state that a block tree stands for. -/
noncomputable def BlockTree.state (p : BlockTree) : State := stateOf p.mem

/-- The refusal a status names. -/
noncomputable def refusalOf (n : Nat) : Refusal :=
  if n = 1 then .badConfig else if n = 2 then .badOrder else if n = 3 then .exhausted
  else if n = 4 then .notFree else .notLive

/-- What a plan answered. -/
noncomputable def BlockTree.planReply (p : BlockTree) : Reply :=
  if (p.mem.read 0).toNat = 0 then
    .next (stepOf (p.mem.read 1) ⟨(p.mem.read 2).toNat, (p.mem.read 3).toNat⟩)
  else .refused (refusalOf (p.mem.read 0).toNat)

/-- What a commit answered. -/
noncomputable def BlockTree.commitReply (p : BlockTree) : Reply :=
  if (p.mem.read 0).toNat = 0 then .done else .refused (refusalOf (p.mem.read 0).toNat)

/-! ## Lists of roots -/

theorem findSome_range {α : Type} {f : Nat → Option α} {n r : Nat} {v : α} (hr : r < n)
    (h : f r = some v) (hn : ∀ s < r, f s = none) : (List.range n).findSome? f = some v := by
  obtain ⟨d, rfl⟩ : ∃ d, n = r + (d + 1) := ⟨n - r - 1, by omega⟩
  rw [List.range_add, List.findSome?_append, List.findSome?_eq_none_iff.mpr, Option.none_or,
    List.range_succ_eq_map]
  · simp [h]
  · intro s hs; exact hn s (List.mem_range.mp hs)

theorem Wf.wellFormed {m : Mem} (h : Wf m) {r : Nat} (hr : r < count m) :
    (treeOf m r).WellFormed (minOf m) (levelOf m r + minOf m) :=
  wellFormed_shift _ (h.holds r hr).fits

/-- The specification's invariant holds. -/
theorem Wf.invariant {m : Mem} (h : Wf m) : (stateOf m).Invariant := by
  refine ⟨h.valid, fun p hp => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  exact h.wellFormed (List.mem_range.mp hr)

/-- No offset is in two roots. -/
theorem Wf.contains_unique {m : Mem} (h : Wf m) {r s off : Nat} (hr : r < count m)
    (hs : s < count m) (h1 : Contains m r off) (h2 : Contains m s off) : r = s := by
  have hp := h.valid.2
  simp only [State.config, stateOf, List.map_map, List.pairwise_map] at hp
  rw [List.pairwise_iff_getElem] at hp
  unfold Contains at h1 h2
  have key : ∀ a b, a < b → b < count m →
      offsetOf m a + 2 ^ (levelOf m a + minOf m) ≤ offsetOf m b := by
    intro a b hab hb
    have := hp a b (by simp; omega) (by simp; omega) hab
    simpa [Block.Before, Block.stop, Block.size, rootOf] using this
  rcases Nat.lt_trichotomy r s with h' | h' | h'
  · have := key r s h' hs; omega
  · exact h'
  · have := key s r h' hr; omega

/-! ## Commit -/

theorem refusal_eq (kind : UInt64) (b : Block) :
    (refusal kind).toNat ≠ 0 ∧ refusalOf (refusal kind).toNat =
      (match stepOf kind b with | .release _ => .notLive | _ => .notFree) := by
  unfold refusal stepOf
  by_cases h0 : kind = 0
  · subst h0; exact ⟨by decide, rfl⟩
  by_cases h1 : kind = 1
  · subst h1; exact ⟨by decide, rfl⟩
  by_cases h2 : kind = 2
  · subst h2; exact ⟨by decide, rfl⟩
  have : ¬ kind < 3 := by
    intro h
    have h' : kind.toNat < 3 := h
    have e0 : kind.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp (by simpa using e))
    have e1 : kind.toNat ≠ 1 := fun e => h1 (UInt64.toNat_inj.mp (by simpa using e))
    have e2 : kind.toNat ≠ 2 := fun e => h2 (UInt64.toNat_inj.mp (by simpa using e))
    omega
  simp only [this, h0, h1, h2, ite_false]
  exact ⟨by decide, rfl⟩

theorem stepOf_target (kind : UInt64) (b : Block) : (stepOf kind b).target = b := by
  unfold stepOf; repeat' split
  all_goals rfl

/-- `commit` does what the specification's does, on every argument. -/
theorem commit_eq (p : BlockTree) (kind off ord : UInt64) :
    Cada.BlockTree.exec p.state (.commit (stepOf kind ⟨off.toNat, ord.toNat⟩)) =
      ((commit p kind off ord).state, (commit p kind off ord).commitReply) := by
  have h := p.wf
  -- a refusal, once nothing can be updated
  have refuse : ∀ p' : BlockTree, Quiet p.mem p'.mem → p'.mem.read 0 = refusal kind →
      updateRoots ⟨off.toNat, ord.toNat⟩
        ((stepOf kind ⟨off.toNat, ord.toNat⟩).apply (minOf p.mem)) (stateOf p.mem).roots = none →
      Cada.BlockTree.exec p.state (.commit (stepOf kind ⟨off.toNat, ord.toNat⟩)) =
        (p'.state, p'.commitReply) := by
    intro p' hq hr hu
    obtain ⟨h1, h2⟩ := refusal_eq kind ⟨off.toNat, ord.toNat⟩
    have es : p'.state = p.state := (h.quiet hq).2
    have hu' : updateRoots (stepOf kind ⟨off.toNat, ord.toNat⟩).target
      ((stepOf kind ⟨off.toNat, ord.toNat⟩).apply p.state.minOrder) p.state.roots = none := by
      rw [stepOf_target]; exact hu
    simp only [Cada.BlockTree.exec, Cada.BlockTree.commit, hu', BlockTree.commitReply, hr, h1,
      ite_false, h2, es]
    generalize stepOf kind _ = step
    cases step <;> rfl
  have hf := findRoot_spec h off 0 (by simp)
  have hlen : (stateOf p.mem).roots.length = count p.mem := by simp [stateOf]
  have hget : ∀ r (hr : r < (stateOf p.mem).roots.length),
      (stateOf p.mem).roots[r] = (rootOf p.mem r, treeOf p.mem r) := by
    intro r hr; simp [stateOf]
  have out : ∀ r, r < count p.mem → ¬ Contains p.mem r off.toNat → ∀ f,
      (treeOf p.mem r).update ⟨off.toNat, ord.toNat⟩ f (rootOf p.mem r).offset
        (rootOf p.mem r).order = none := by
    intro r hr hn f
    exact update_outside (h.wellFormed hr) hn
  unfold commit
  simp only
  split
  next hr =>
    have hr' : (findRoot p.mem p.wf off 0).toNat < count p.mem := by
      simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have hc := hf.2.1 hr'
    have hm := commitIn_spec h _ hr' kind off ord hc
    have hu := updateRoots_at (target := ⟨off.toNat, ord.toNat⟩)
      (f := (stepOf kind ⟨off.toNat, ord.toNat⟩).apply (minOf p.mem)) (rs := (stateOf p.mem).roots)
      (r := (findRoot p.mem p.wf off 0).toNat) (by rw [hlen]; exact hr') (fun s hs hne => by
        rw [hget s hs]; rw [hlen] at hs
        exact out s hs (fun hc' => hne (h.contains_unique hs hr' hc' hc)) _)
    rw [hget] at hu
    unfold Made at hm
    split at hm
    next t ht =>
      have hu := hu.trans (congrArg (Option.map _) ht)
      have hu' := (show updateRoots (stepOf kind ⟨off.toNat, ord.toNat⟩).target
        ((stepOf kind ⟨off.toNat, ord.toNat⟩).apply p.state.minOrder) p.state.roots =
          updateRoots ⟨off.toNat, ord.toNat⟩ ((stepOf kind ⟨off.toNat, ord.toNat⟩).apply
            (minOf p.mem)) (stateOf p.mem).roots by rw [stepOf_target]; rfl).trans hu
      simp only [Cada.BlockTree.exec, Cada.BlockTree.commit, hu', BlockTree.commitReply, hm.2.1,
        ite_true]
      exact Prod.ext hm.2.2.symm rfl
    next ht =>
      have hu := hu.trans (congrArg (Option.map _) ht)
      exact refuse _ hm.1 hm.2 hu
  next hr =>
    have hr' : ¬ (findRoot p.mem p.wf off 0).toNat < count p.mem := by
      simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have hs : 4 ≤ p.mem.size := by have := h.table; omega
    refine refuse _ (status_quiet hs _) (read_status hs _) (updateRoots_none fun q hq => ?_)
    obtain ⟨r, hr1, rfl⟩ := List.mem_map.mp hq
    have hr2 := List.mem_range.mp hr1
    exact out r hr2 (hf.2.2 (by omega) r (by simp) hr2) _

/-! ## Plan -/

theorem bestFit_of_find {k o : Nat} (hk : k ≤ o) : ∀ {bs : List Block} {b : Block},
    (∀ c ∈ bs, k ≤ c.order → o ≤ c.order) → bs.find? (fun c => c.order = o) = some b →
    bestFit k bs = some b := by
  intro bs
  induction bs with
  | nil => intro b _ h; simp at h
  | cons c rest ih =>
    intro b hl hf
    rw [List.find?_cons] at hf
    have hl' : ∀ c ∈ rest, k ≤ c.order → o ≤ c.order := fun d hd => hl d (List.mem_cons_of_mem _ hd)
    split at hf
    next hc =>
      cases hf
      have hc : c.order = o := by simpa using hc
      unfold bestFit
      split
      next d hd =>
        obtain ⟨h1, h2, _⟩ := Cada.BlockTree.bestFit_some hd
        have := hl' d h1 h2
        rw [ite_eq_left ⟨by omega, by omega⟩]
      next => rw [ite_eq_left (by omega)]
    next hc =>
      have hc : ¬ c.order = o := by simpa using hc
      have hb : b.order = o := by simpa using List.find?_some hf
      unfold bestFit
      rw [ih hl' hf]
      simp only
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      have := hl c (List.mem_cons_self ..) h1; omega

theorem free_order {m₀ : Nat} (t : Tree) : ∀ {x o : Nat}, t.WellFormed m₀ o →
    ∀ b ∈ t.freeBlocks x o, m₀ ≤ b.order := by
  induction t with
  | free => intro x o h b hb; simp [Tree.freeBlocks] at hb; subst hb; exact h
  | live => intro x o h b hb; simp [Tree.freeBlocks] at hb
  | node u v hu hv =>
    intro x o h b hb
    simp only [Tree.freeBlocks, List.mem_append] at hb
    rcases hb with hb | hb
    · exact hu h.2.1 b hb
    · exact hv h.2.2 b hb

/-- A free block shows in its root's summary. -/
theorem Wf.hasFree_of_mem {m : Mem} (h : Wf m) {b : Block} (hb : b ∈ (stateOf m).free) :
    minOf m ≤ b.order ∧ ∃ r < count m,
      hasFree (levelOf m r) (b.order - minOf m) (treeOf m r) = true := by
  obtain ⟨p, hp, hb⟩ := Cada.BlockTree.mem_free.mp hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  have hr := List.mem_range.mp hr
  have ho := free_order _ (h.wellFormed hr) b hb
  refine ⟨ho, r, hr, ?_⟩
  rw [← firstFree_isSome (x := offsetOf m r) (mn := minOf m) _ (h.holds r hr).fits]
  unfold firstFree
  rw [List.find?_isSome]
  exact ⟨b, hb, by simp; omega⟩

/-- `plan` names the step the specification does, and changes nothing. -/
theorem plan_eq (p : BlockTree) (o : UInt64) :
    Cada.BlockTree.exec p.state (.plan o.toNat) = ((plan p o).state, (plan p o).planReply) := by
  have h := p.wf
  have hs : 4 ≤ p.mem.size := by have := h.table; omega
  have es : (plan p o).state = p.state := (h.quiet (planMem_quiet h o)).2
  have hm : p.state.minOrder = minOf p.mem := rfl
  have free_eq : ∀ q, p.state.free.find? q =
      (List.range (count p.mem)).findSome? fun r =>
        ((treeOf p.mem r).freeBlocks (offsetOf p.mem r) (levelOf p.mem r + minOf p.mem)).find? q := by
    intro q
    simp only [State.free, BlockTree.state, stateOf, List.find?_flatMap, List.findSome?_map]
    rfl
  have region_eq : ∀ k, p.state.region k = (List.range (count p.mem)).findSome? fun r =>
      (treeOf p.mem r).region k (offsetOf p.mem r) (levelOf p.mem r + minOf p.mem) := by
    intro k
    simp only [State.region, BlockTree.state, stateOf, List.findSome?_map]
    rfl
  have key : Cada.BlockTree.plan p.state o.toNat =
      match (plan p o).planReply with
      | .next step => .ok step
      | .refused r => .error r
      | .done => .error .badConfig := by
    have em : (plan p o).mem = planMem p.mem h o := rfl
    -- a list with no free block that large
    have no_fit : ∀ t, o.toNat = t + minOf p.mem → (∀ s < count p.mem, ∀ b, t ≤ b →
        hasFree (levelOf p.mem s) b (treeOf p.mem s) = false) → bestFit o.toNat p.state.free = none := by
      intro t ht hn
      rw [Cada.BlockTree.bestFit_none]
      intro c hc hk
      obtain ⟨h1, r, hr, h2⟩ := h.hasFree_of_mem hc
      rw [hn r hr _ (by omega)] at h2; cases h2
    rcases planMem_cases h o with ⟨h1, e⟩ | ⟨t, ht, ⟨b, r, y, k, h1, hr, h2, h3, h4, e⟩ |
      ⟨hn, ⟨r, y, k, c, v, hr, h2, h3, h4, e⟩ | ⟨h2, e⟩⟩⟩
    · have er : (plan p o).planReply = .refused .badOrder := by
        simp only [BlockTree.planReply, em, e, read_status]; rfl
      rw [er]; unfold Cada.BlockTree.plan
      rw [ite_eq_left (by rw [hm]; exact h1)]
    · have hbf : bestFit o.toNat p.state.free = some ⟨y.toNat, k.toNat⟩ := by
        refine bestFit_of_find (o := b + minOf p.mem) (by omega) (fun c hc hk => ?_) ?_
        · obtain ⟨h5, s, hs', h6⟩ := h.hasFree_of_mem hc
          refine Decidable.byContradiction fun hlt => ?_
          rw [h2 s hs' _ (by omega) (by omega)] at h6; cases h6
        · rw [free_eq]
          refine findSome_range hr h4 fun s hs' => ?_
          have := h3 s hs'
          rw [← firstFree_isSome (x := offsetOf p.mem s) (mn := minOf p.mem) _
            (h.holds s (by omega)).fits] at this
          exact Option.not_isSome_iff_eq_none.mp (by rw [firstFree] at this; simp [this])
      have hko : k.toNat = b + minOf p.mem := by
        have := List.find?_some h4; simpa using this
      have er : (plan p o).planReply =
          .next (stepOf (if b = t then 0 else 1) ⟨y.toNat, k.toNat⟩) := by
        simp [BlockTree.planReply, em, e, answer, Mem.read_set]
      rw [er]; unfold Cada.BlockTree.plan
      rw [ite_eq_right (by rw [hm]; omega), hbf]
      by_cases hbt : b = t
      · simp only; rw [ite_eq_left (by omega), ite_eq_left hbt]; rfl
      · simp only; rw [ite_eq_right (by omega), ite_eq_right hbt]; rfl
    · have er : (plan p o).planReply = .next (.merge ⟨y.toNat, k.toNat⟩) := by
        simp [BlockTree.planReply, em, e, answer, Mem.read_set, stepOf]
      have hreg : p.state.region o.toNat = some (c, v) := by
        rw [region_eq, ht]
        refine findSome_range hr h3 fun s hs' => ?_
        have := h2 s hs'
        rw [← region_isSome (x := offsetOf p.mem s) (mn := minOf p.mem) _
          (h.holds s (by omega)).fits] at this
        exact Option.not_isSome_iff_eq_none.mp (by simp [this])
      rw [er]; unfold Cada.BlockTree.plan
      rw [ite_eq_right (by rw [hm]; omega), no_fit t ht hn, hreg]
      simp only [Option.bind_some, h4]
    · have er : (plan p o).planReply = .refused .exhausted := by
        simp only [BlockTree.planReply, em, e, read_status]; rfl
      have hreg : p.state.region o.toNat = none := by
        rw [region_eq, ht, List.findSome?_eq_none_iff]
        intro s hs'
        have hs'' := List.mem_range.mp hs'
        have := h2 s hs''
        rw [← region_isSome (x := offsetOf p.mem s) (mn := minOf p.mem) _
          (h.holds s hs'').fits] at this
        exact Option.not_isSome_iff_eq_none.mp (by simp [this])
      rw [er]; unfold Cada.BlockTree.plan
      rw [ite_eq_right (by rw [hm]; omega), no_fit t ht hn, hreg]
      rfl
  have nd : (plan p o).planReply ≠ .done := by
    unfold BlockTree.planReply; split <;> simp
  unfold Cada.BlockTree.exec
  simp only [key, es]
  cases hr : (plan p o).planReply with
  | next step => rfl
  | refused r => rfl
  | done => exact absurd hr nd

/-! ## Take -/

/-- The block a take answered with, or why there is none. -/
noncomputable def BlockTree.takeReply (p : BlockTree) : Except Refusal Block :=
  if (p.mem.read 0).toNat = 0 then .ok ⟨(p.mem.read 2).toNat, (p.mem.read 3).toNat⟩
  else .error (refusalOf (p.mem.read 0).toNat)

theorem plan_cases (p : BlockTree) (o : UInt64) :
    (plan p o).state = p.state ∧
    (((plan p o).mem.read 0 = 0 ∧ Cada.BlockTree.plan p.state o.toNat =
        .ok (stepOf ((plan p o).mem.read 1)
          ⟨((plan p o).mem.read 2).toNat, ((plan p o).mem.read 3).toNat⟩)) ∨
      ((plan p o).mem.read 0 ≠ 0 ∧ Cada.BlockTree.plan p.state o.toNat =
        .error (refusalOf ((plan p o).mem.read 0).toNat))) := by
  have h := plan_eq p o
  have es : (plan p o).state = p.state := (p.wf.quiet (planMem_quiet p.wf o)).2
  refine ⟨es, ?_⟩
  by_cases h0 : (plan p o).mem.read 0 = 0
  · refine .inl ⟨h0, ?_⟩
    have hr : (plan p o).planReply = .next (stepOf ((plan p o).mem.read 1)
        ⟨((plan p o).mem.read 2).toNat, ((plan p o).mem.read 3).toNat⟩) := by
      unfold BlockTree.planReply; rw [ite_eq_left (by rw [h0]; rfl)]
    rw [hr] at h
    unfold Cada.BlockTree.exec at h
    cases hp : Cada.BlockTree.plan p.state o.toNat with
    | ok step => simp only [hp, Prod.mk.injEq, Reply.next.injEq] at h; rw [h.2]
    | error r => simp [hp] at h
  · refine .inr ⟨h0, ?_⟩
    have h0' : ¬ ((plan p o).mem.read 0).toNat = 0 :=
      fun e => h0 (UInt64.toNat_inj.mp (by simpa using e))
    have hr : (plan p o).planReply =
        .refused (refusalOf ((plan p o).mem.read 0).toNat) := by
      unfold BlockTree.planReply; rw [ite_eq_right h0']
    rw [hr] at h
    unfold Cada.BlockTree.exec at h
    cases hp : Cada.BlockTree.plan p.state o.toNat with
    | ok step => simp [hp] at h
    | error r => simp only [hp, Prod.mk.injEq, Reply.refused.injEq] at h; rw [h.2]

theorem commit_done {p : BlockTree} {kind off ord : UInt64} {s' : State}
    (h : Cada.BlockTree.commit p.state (stepOf kind ⟨off.toNat, ord.toNat⟩) = .ok s') :
    (commit p kind off ord).state = s' ∧ (commit p kind off ord).mem.read 0 = 0 := by
  have hc := commit_eq p kind off ord
  simp only [Cada.BlockTree.exec, h, Prod.mk.injEq] at hc
  refine ⟨hc.1.symm, ?_⟩
  have := hc.2
  unfold BlockTree.commitReply at this
  split at this
  next h0 => exact UInt64.toNat_inj.mp (by simpa using h0)
  next => cases this

theorem stepOf_take {kind : UInt64} {b b' : Block} : stepOf kind b = .take b' ↔ kind = 0 ∧ b = b' := by
  unfold stepOf
  by_cases h0 : kind = 0
  · simp [h0]
  · rw [ite_eq_right h0]; repeat' split
    all_goals simp [h0]

/-- With a free block that is large enough, `carveAt` ends where the specification's loop does:
it makes every split and the take. -/
theorem carveAt_eq (p : BlockTree) {off ord o : UInt64}
    (hb : bestFit o.toNat p.state.free = some ⟨off.toNat, ord.toNat⟩)
    (hm : p.state.minOrder ≤ o.toNat) {n : Nat} (hn : p.state.distance o.toNat < n) :
    let d := Cada.BlockTree.drive (fun _ _ => ((), true)) o.toNat n () p.state
    d.state = (carveAt p off ord o).state ∧
      d.result = .ok ⟨off.toNat, o.toNat⟩ ∧ (carveAt p off ord o).takeReply = .ok ⟨off.toNat, o.toNat⟩ := by
  have h := p.wf
  have hi : p.state.Invariant := h.invariant
  obtain ⟨g1, g2, -⟩ := Cada.BlockTree.bestFit_some hb
  simp only at g2
  have hd : p.state.distance o.toNat = ord.toNat - o.toNat := by
    unfold State.distance; rw [hb]
  have hf := findRoot_spec h off 0 (by simp)
  -- the block is in a root, and `findRoot` finds it
  have hr' : (findRoot p.mem h off 0).toNat < count p.mem := by
    obtain ⟨q, hq, hbq⟩ := Cada.BlockTree.mem_free.mp g1
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
    have hs := List.mem_range.mp hs
    obtain ⟨hw, hdv⟩ := hi.root hq
    have := Cada.BlockTree.Tree.free_within _ hw hdv _ hbq
    refine Decidable.byContradiction fun hge => hf.2.2 (by omega) s (by simp) hs ?_
    have := Nat.two_pow_pos ord.toNat
    simp only [Cada.BlockTree.Tree.Within, rootOf] at *
    exact ⟨by omega, by omega⟩
  have hc := hf.2.1 hr'
  have hlen : p.state.roots.length = count p.mem := by simp [BlockTree.state, stateOf]
  have hget : ∀ (hr : (findRoot p.mem h off 0).toNat < p.state.roots.length),
      p.state.roots[(findRoot p.mem h off 0).toNat] = (rootOf p.mem (findRoot p.mem h off 0).toNat,
        treeOf p.mem (findRoot p.mem h off 0).toNat) := by
    intro hr; simp [BlockTree.state, stateOf]
  obtain ⟨t, k1, k2, k3⟩ := drive_free (r := (findRoot p.mem h off 0).toNat)
    (n := ord.toNat - o.toNat) hi (by rw [hlen]; exact hr') (by simp only; omega) hb hm
    (by rw [hget]; exact hc) (fuel := n) (by omega)
  rw [hget] at k1 k2
  have hs := carveIn_spec h _ hr' off ord o hc
  have hs := hs.resolve_right fun g => g.1 ⟨hm, g2⟩
  unfold Carved at hs
  have k1 : (treeOf p.mem (findRoot p.mem h off 0).toNat).update ⟨off.toNat, ord.toNat⟩
    (carving (ord.toNat - o.toNat)) (offsetOf p.mem (findRoot p.mem h off 0).toNat)
    (levelOf p.mem (findRoot p.mem h off 0).toNat + minOf p.mem) = some t := k1
  rw [k1] at hs
  obtain ⟨-, r0, r2, r3, es⟩ := hs
  have hr : findRoot p.mem h off 0 < p.mem.get 5 (by have := h.table; simp; omega) := by
    simpa [count, UInt64.lt_iff_toNat_lt] using hr'
  have ec : (carveAt p off ord o).mem = carveIn p.mem h _ hr' off ord o hc := by
    unfold carveAt; simp only; rw [dite_eq_left hr]
  refine ⟨?_, k3, ?_⟩
  · rw [k2, show (carveAt p off ord o).state = stateOf (carveAt p off ord o).mem from rfl, ec, es]
    rfl
  · simp only [BlockTree.takeReply, ec, r0, r2, r3, UInt64.toNat_zero, ite_true]

/-- No plan is to release a block. -/
theorem plan_no_release {s : State} {k : Nat} {step : Step}
    (h : Cada.BlockTree.plan s k = .ok step) (b : Block) : step ≠ .release b := by
  rintro rfl
  unfold Cada.BlockTree.plan at h
  repeat' split at h
  all_goals simp at h

/-- A step whose kind has no bit 1 is on a free block, unless it is a release. -/
theorem stepOf_free {kind : UInt64} (h : kind &&& 2 = 0) {b : Block}
    (hr : ∀ c, stepOf kind b ≠ .release c) :
    stepOf kind b = .take b ∨ stepOf kind b = .split b := by
  unfold stepOf at *
  by_cases h0 : kind = 0
  · exact .inl (ite_eq_left h0)
  · by_cases h1 : kind = 1
    · exact .inr (by rw [ite_eq_right h0, ite_eq_left h1])
    · have h2 : ¬ kind = 2 := fun e => by rw [e] at h; exact absurd h (by decide)
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2] at hr
      exact absurd rfl (hr b)

/-- The loop is the specification's, with any number of steps that is enough. -/
theorem takeLoop_eq (p : BlockTree) (o fuel : UInt64) : ∀ {n : Nat},
    p.state.distance o.toNat < fuel.toNat → p.state.distance o.toNat < n →
    let d := Cada.BlockTree.drive (fun _ _ => ((), true)) o.toNat n () p.state
    d.state = (takeLoop p o fuel).state ∧
      d.result = (match (takeLoop p o fuel).takeReply with
        | .ok b => .ok b
        | .error r => .error (.refused r)) := by
  induction p, fuel using takeLoop.induct (o := o) with
  | case1 p fuel hf q hs =>
    rename_i h0 kind hk2 hk
    intro n h1 h2
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨es, hp⟩ := plan_cases p o
    simp only [Mem.get_eq, q, UInt64.reduceToNat] at h0
    have hp := (hp.resolve_right fun h => h.1 h0).2
    obtain ⟨s', hc, _⟩ := Cada.BlockTree.plan_progress (s := p.state) p.wf.invariant hp
    have hk' : (plan p o).mem.read 1 = 0 := by simpa [kind, q] using hk
    have hc' := hc
    rw [← es] at hc'
    obtain ⟨e1, e2⟩ := commit_done hc'
    have el : takeLoop p o fuel = commit (plan p o) ((plan p o).mem.read 1)
        ((plan p o).mem.read 2) ((plan p o).mem.read 3) := by
      rw [takeLoop, dite_eq_left hf]
      simp only [Mem.get_eq, UInt64.reduceToNat]
      rw [ite_eq_left h0, ite_eq_left (by rw [hk']; decide), ite_eq_left hk']
    have hst : stepOf ((plan p o).mem.read 1) ⟨((plan p o).mem.read 2).toNat,
        ((plan p o).mem.read 3).toNat⟩ = .take ⟨((plan p o).mem.read 2).toNat,
        ((plan p o).mem.read 3).toNat⟩ := stepOf_take.mpr ⟨hk', rfl⟩
    rw [el]
    simp only [BlockTree.takeReply, e1, e2, commit_answer _ _ _ _ (q := 2) (by omega) (by omega),
      commit_answer _ _ _ _ (q := 3) (by omega) (by omega)]
    rw [hst] at hp hc
    simp [Cada.BlockTree.drive, hp, hc]
  | case2 p fuel hf q hs =>
    rename_i h0 kind hk2 hk
    intro n h1 h2
    obtain ⟨es, hp⟩ := plan_cases p o
    simp only [Mem.get_eq, q, UInt64.reduceToNat] at h0
    have hp := (hp.resolve_right fun h => h.1 h0).2
    have hk' : ¬ (plan p o).mem.read 1 = 0 := by simpa [kind, q] using hk
    have hk2 : (plan p o).mem.read 1 &&& 2 = 0 := by simpa [kind, q] using hk2
    have el : takeLoop p o fuel = carveAt (plan p o) ((plan p o).mem.read 2)
        ((plan p o).mem.read 3) o := by
      rw [takeLoop, dite_eq_left hf]
      simp only [Mem.get_eq, UInt64.reduceToNat]
      rw [ite_eq_left h0, ite_eq_left hk2, ite_eq_right hk']
    obtain ⟨hm, hb⟩ := plan_free hp (stepOf_free hk2 (plan_no_release hp))
    rw [← es] at hm hb h2
    obtain ⟨g1, g2, g3⟩ := carveAt_eq (plan p o) hb hm h2
    rw [el, ← es, g3]
    exact ⟨g1, g2⟩
  | case3 p fuel hf q hs =>
    rename_i h0 kind off ord hk ih
    intro n h1 h2
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨es, hp⟩ := plan_cases p o
    simp only [Mem.get_eq, q, UInt64.reduceToNat] at h0
    have hp := (hp.resolve_right fun h => h.1 h0).2
    obtain ⟨s', hc, hd⟩ := Cada.BlockTree.plan_progress (s := p.state) p.wf.invariant hp
    have hk2 : ¬ (plan p o).mem.read 1 &&& 2 = 0 := by simpa [kind, q] using hk
    have hk' : ¬ (plan p o).mem.read 1 = 0 := fun e => hk2 (by rw [e]; decide)
    have hd := hd.resolve_left fun ⟨b, h, _⟩ => hk' (stepOf_take.mp h).1
    have hc' := hc
    rw [← es] at hc'
    obtain ⟨e1, e2⟩ := commit_done hc'
    generalize hr : commit q kind off ord = r at ih
    have er : r = commit (plan p o) ((plan p o).mem.read 1)
        ((plan p o).mem.read 2) ((plan p o).mem.read 3) := by rw [← hr]; simp [kind, off, ord, q]
    have el : takeLoop p o fuel = takeLoop r o (fuel - 1) := by
      rw [takeLoop, dite_eq_left hf, er]
      simp only [Mem.get_eq, UInt64.reduceToNat]
      rw [ite_eq_left h0, ite_eq_right hk2]
    have hf' : 0 < fuel.toNat := hf
    rw [← er] at e1
    have := ih (n := n) (by rw [e1, pred_toNat hf']; omega) (by rw [e1]; omega)
    rw [el]
    rw [e1] at this
    simp only [Cada.BlockTree.drive, hp, hc]
    generalize stepOf _ _ = step at hp hc hd
    cases step with
    | take b => exact absurd rfl (hd.2.2 b)
    | split b => exact this
    | merge b => exact this
    | release b => exact this
  | case4 p fuel hf q hs =>
    rename_i h0
    intro n h1 h2
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨es, hp⟩ := plan_cases p o
    simp only [Mem.get_eq, q, UInt64.reduceToNat] at h0
    have hp := (hp.resolve_left fun h => h0 h.1).2
    have el : takeLoop p o fuel = plan p o := by
      rw [takeLoop, dite_eq_left hf]
      simp only [Mem.get_eq, UInt64.reduceToNat]
      rw [ite_eq_right h0]
    have h0' : ¬ ((plan p o).mem.read 0).toNat = 0 :=
      fun e => h0 (UInt64.toNat_inj.mp (by simpa using e))
    rw [el]
    simp [Cada.BlockTree.drive, hp, es, BlockTree.takeReply, h0']
  | case5 p fuel hf =>
    intro n h1 _
    have hf' : ¬ 0 < fuel.toNat := hf
    omega

/-- No take needs more steps than the loop allows. -/
theorem distance_small (p : BlockTree) (k : Nat) : p.state.distance k < 2 ^ 32 := by
  have hi := p.wf.invariant
  unfold State.distance
  split
  · next b hb =>
    obtain ⟨-, ⟨r, hr, hins⟩, -⟩ :=
      Cada.BlockTree.free_geometry hi (Cada.BlockTree.bestFit_some hb).1
    have := Cada.BlockTree.Block.Inside.order_le hins
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hq
    have := p.wf.order i (List.mem_range.mp hi')
    simp only [rootOf] at *; omega
  · unfold State.mergesLeft
    split
    · next r v hv =>
      obtain ⟨h1, _, h3, _⟩ := Cada.BlockTree.State.region_some hi hv
      have h4 := Cada.BlockTree.Tree.nodes_lt v h3
      have hk : k - p.state.minOrder ≤ 30 := by
        obtain ⟨q, hq, hv⟩ := List.exists_of_findSome?_eq_some hv
        obtain ⟨i, hr, rfl⟩ := List.mem_map.mp hq
        have hr := List.mem_range.mp hr
        have hm : p.state.minOrder = minOf p.mem := rfl
        rcases Nat.lt_or_ge k (minOf p.mem) with hlt | hge
        · omega
        have hreg : hasRegion (levelOf p.mem i) (k - minOf p.mem) (treeOf p.mem i) = true := by
          rw [← region_isSome (x := offsetOf p.mem i) (mn := minOf p.mem) _ (p.wf.holds i hr).fits,
            Nat.sub_add_cancel hge]
          exact Option.isSome_iff_exists.mpr ⟨_, hv⟩
        have := hasRegion_le _ hreg
        have := (p.wf.room i hr).level
        omega
      have h5 : 2 ^ (k - p.state.minOrder) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk
      exact Nat.lt_of_lt_of_le h4 (Nat.le_trans h5 (by decide))
    · decide

/-- `take` does what the specification's does. A refused take changes nothing. -/
theorem take_eq (p : BlockTree) (o : UInt64) :
    match (take p o).takeReply with
    | .ok b => Cada.BlockTree.take p.state o.toNat = .ok (b, (take p o).state)
    | .error r => Cada.BlockTree.take p.state o.toNat = .error r ∧ (take p o).state = p.state := by
  have hi : p.state.Invariant := p.wf.invariant
  have hd := Cada.BlockTree.distance_lt hi o.toNat
  have h := takeLoop_eq p o 0x100000000 (distance_small p _) hd
  have ds := Cada.BlockTree.drive_spec (fun _ _ => ((), true)) o.toNat (x := ()) hi hd
  simp only at h
  unfold take Cada.BlockTree.take
  cases hr : (takeLoop p o 0x100000000).takeReply with
  | ok b => simp only [hr] at h; simp only [h.2, h.1]
  | error r =>
    simp only [hr] at h
    rw [h.2] at ds
    exact ⟨by simp only [h.2], by rw [← h.1]; exact ds.2.2.2.2⟩

/-! ## Start -/

/-- A started block tree is the specification's. The core refuses only what the
specification does, what is over its limits, and what does not fit in memory. -/
theorem start_eq (mn n len : UInt64) (s : Roots len) :
    let c := configIn s.mem mn n
    ((start mn n len s).read 0 = 0 ↔ c.Valid ∧ Supported c ∧ wordsOf c ≤ len.toNat) ∧
      ((start mn n len s).read 0 = 0 → ∃ p : BlockTree, p.mem = start mn n len s ∧
        Cada.BlockTree.start c = .ok p.state) := by
  intro c
  have h := startMem_spec mn n len s
  unfold start
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1⟩ | ⟨h0, h1, _⟩
  · refine ⟨⟨fun _ => ⟨h1, h2, h3⟩, fun _ => h0⟩, fun _ => ⟨⟨_, h4⟩, rfl, ?_⟩⟩
    unfold Cada.BlockTree.start
    rw [ite_eq_left h1]
    exact congrArg _ h5.symm
  · rw [h0]
    exact ⟨⟨fun h => absurd h (by decide), fun h => absurd ⟨h.1, h.2.1⟩ h1⟩,
      fun h => absurd h (by decide)⟩
  · rw [h0]
    refine ⟨⟨fun h => absurd h (by decide), fun h => ?_⟩, fun h => absurd h (by decide)⟩
    have h1' : len.toNat < wordsOf c := h1
    have := h.2.2; omega

/-! ## Merges in idle time -/

/-- What a plan of an idle merge answered. -/
noncomputable def BlockTree.planMergeReply (p : BlockTree) : Reply :=
  if (p.mem.read 0).toNat = 0 then
    .next (stepOf (p.mem.read 1) ⟨(p.mem.read 2).toNat, (p.mem.read 3).toNat⟩)
  else .done

/-- `planMerge` names the merge the specification names, or says there is none when
the specification does. -/
theorem planMerge_eq (p : BlockTree) : Cada.BlockTree.exec p.state .planMerge =
    ((planMerge p).state, (planMerge p).planMergeReply) := by
  have h := p.wf
  have hs : 4 ≤ p.mem.size := by have := h.table; omega
  have es : (planMerge p).state = p.state := (h.quiet (mergeFrom_quiet h 0)).2
  have en : Cada.BlockTree.nextMerge p.state = (List.range' 0 (count p.mem - 0)).findSome? fun r =>
      (treeOf p.mem r).firstMerge (offsetOf p.mem r) (levelOf p.mem r + minOf p.mem) := by
    rw [Nat.sub_zero, ← List.range_eq_range']
    simp only [Cada.BlockTree.nextMerge, BlockTree.state, stateOf, List.findSome?_map]
    rfl
  have hsp := mergeFrom_spec h 0
  simp only [UInt64.toNat_zero] at hsp
  rw [← en] at hsp
  rw [es]
  unfold Cada.BlockTree.exec BlockTree.planMergeReply
  cases hn : Cada.BlockTree.nextMerge p.state with
  | none =>
    rw [hn] at hsp
    have : (planMerge p).mem = status p.mem hs 3 := hsp
    simp only [this, read_status]; rfl
  | some b =>
    rw [hn] at hsp
    obtain ⟨y, o, e, rfl⟩ := hsp
    have : (planMerge p).mem = answer p.mem hs 2 y o := e
    simp [this, answer, Mem.read_set, stepOf]

/-! ## Any sequence of calls -/

/-- One call of the compiled interface, with the arguments it takes. -/
inductive Call where
  /-- `cada_tree_plan`. -/
  | plan (o : UInt64)
  /-- `cada_tree_commit`. -/
  | commit (kind off ord : UInt64)
  /-- `cada_tree_plan_merge`. -/
  | planMerge

/-- Runs a call. -/
def Call.run (p : BlockTree) : Call → BlockTree
  | .plan o => BlockTree.plan p o
  | .commit kind off ord => BlockTree.commit p kind off ord
  | .planMerge => BlockTree.planMerge p

/-- The specification's request. -/
noncomputable def Call.request : Call → Request
  | .plan o => .plan o.toNat
  | .commit kind off ord => .commit (stepOf kind ⟨off.toNat, ord.toNat⟩)
  | .planMerge => .planMerge

/-- Every accepted commit is a call of the compiled tree: its block's offset and
order fit in words. -/
theorem commit_is_call {s t : Cada.BlockTree.State} (hs : s.Invariant)
    {step : Cada.BlockTree.Step} (h : Cada.BlockTree.commit s step = .ok t) :
    ∃ c : Call, (Cada.BlockTree.exec s c.request).1 = t := by
  have fits : ∀ {b : Block}, (∃ r ∈ s.config.roots, b.Inside r) → b.offset + 2 ^ b.order ≤ 2 ^ 64 :=
    fun ⟨r, hr, hb⟩ => Nat.le_trans hb.2 (hs.1.1 r hr).2.2
  have word : ∀ {b : Block} {kind : UInt64}, b.offset + 2 ^ b.order ≤ 2 ^ 64 →
      stepOf kind b = step → ∃ c : Call,
        (Cada.BlockTree.exec s c.request).1 = t := by
    intro b kind hb hk
    have h1 : b.offset < 2 ^ 64 := by have := Nat.two_pow_pos b.order; omega
    have h2 : b.order < 2 ^ 64 := by
      have := Nat.lt_two_pow_self (n := b.order); omega
    refine ⟨.commit kind (.ofNat b.offset) (.ofNat b.order), ?_⟩
    simp only [Call.request, UInt64.toNat_ofNat_of_lt' h1, UInt64.toNat_ofNat_of_lt' h2, hk,
      Cada.BlockTree.exec, h]
  have hc := (Cada.BlockTree.commit_spec hs h).2.2
  cases step with
  | take b =>
    exact word (kind := 0) (fits (Cada.BlockTree.free_geometry hs
      (hc.2.symm.subset (List.mem_cons_self ..))).2.1) (by simp [stepOf])
  | split b =>
    obtain ⟨-, -, rest, hp, -⟩ := hc
    exact word (kind := 1) (fits (Cada.BlockTree.free_geometry hs
      (hp.symm.subset (List.mem_cons_self ..))).2.1) (by simp [stepOf])
  | merge b =>
    obtain ⟨hlt, -, rest, hp, -⟩ := hc
    have hu := fits (Cada.BlockTree.free_geometry hs (b := b.upper)
      (hp.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2.1
    refine word (b := b) (kind := 2) ?_ (by simp [stepOf])
    have : 2 ^ b.order = 2 ^ (b.order - 1) + 2 ^ (b.order - 1) := by
      rw [← Nat.two_mul, ← Nat.pow_succ']; congr 1; omega
    simp only [Block.upper] at hu
    omega
  | release b =>
    exact word (kind := 3) (fits (Cada.BlockTree.live_geometry hs
      (hc.1.symm.subset (List.mem_cons_self ..))).2.1) (by simp [stepOf])

/-- Any sequence of calls leaves the state the specification's would. -/
theorem run_eq (cs : List Call) (p : BlockTree) : (cs.foldl Call.run p).state =
    cs.foldl (fun s c => (Cada.BlockTree.exec s c.request).1) p.state := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    congr 1
    cases c with
    | plan o => exact (congrArg Prod.fst (plan_eq p o)).symm
    | commit kind off ord => exact (congrArg Prod.fst (commit_eq p kind off ord)).symm
    | planMerge => exact (congrArg Prod.fst (planMerge_eq p)).symm

/-! ## Placement -/

/-- The demands in the caller's words, each named by its place in the list. -/
noncomputable def demandsAt (m : Mem) (a n : Nat) : List Cada.BlockTree.Demand :=
  (List.range n).map fun i => ⟨i, (m.read (a + 2 * i)).toNat⟩

/-- The demands from `i` on. -/
noncomputable def demandsFrom (m : Mem) (a n i : Nat) : List Cada.BlockTree.Demand :=
  (List.range' i (n - i)).map fun i => ⟨i, (m.read (a + 2 * i)).toNat⟩

theorem demandsFrom_step {m : Mem} {a n i : Nat} (h : i < n) :
    demandsFrom m a n i = ⟨i, (m.read (a + 2 * i)).toNat⟩ :: demandsFrom m a n (i + 1) := by
  unfold demandsFrom
  rw [show n - i = n - (i + 1) + 1 by omega, List.range'_succ, List.map_cons]

theorem demandsFrom_end {m : Mem} {a n i : Nat} (h : n ≤ i) : demandsFrom m a n i = [] := by
  unfold demandsFrom; rw [show n - i = 0 by omega]; rfl

theorem demandsFrom_zero (m : Mem) (a n : Nat) : demandsFrom m a n 0 = demandsAt m a n := by
  unfold demandsFrom demandsAt; rw [Nat.sub_zero, List.range_eq_range']

theorem mem_demandsFrom {m : Mem} {a n i : Nat} {d : Cada.BlockTree.Demand}
    (h : d ∈ demandsFrom m a n i) :
    i ≤ d.tag ∧ d.tag < n ∧ d.order = (m.read (a + 2 * d.tag)).toNat := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  have := List.mem_range'_1.mp hj
  exact ⟨this.1, by simp only; omega, rfl⟩

theorem demandsFrom_congr {m m' : Mem} {a n i : Nat}
    (h : ∀ j < n, m'.read (a + 2 * j) = m.read (a + 2 * j)) :
    demandsFrom m' a n i = demandsFrom m a n i :=
  List.map_congr_left fun j hj => by
    have := List.mem_range'_1.mp hj
    rw [h j (by omega)]

theorem takeAll_append (s : State) (as bs : List Cada.BlockTree.Demand) :
    Cada.BlockTree.takeAll s (as ++ bs) =
      match Cada.BlockTree.takeAll s as with
      | .error r => .error r
      | .ok (placed, s') =>
        match Cada.BlockTree.takeAll s' bs with
        | .error r => .error r
        | .ok (placed', t) => .ok (placed ++ placed', t) := by
  induction as generalizing s with
  | nil =>
    simp only [List.nil_append, Cada.BlockTree.takeAll]
    rcases Cada.BlockTree.takeAll s bs with r | ⟨placed, s'⟩ <;> rfl
  | cons d as ih =>
    simp only [List.cons_append, Cada.BlockTree.takeAll]
    rcases Cada.BlockTree.take s d.order with r | ⟨b, s'⟩
    · rfl
    · simp only [ih]
      rcases Cada.BlockTree.takeAll s' as with r | ⟨placed, t⟩
      · rfl
      · simp only
        rcases Cada.BlockTree.takeAll t bs with r | ⟨placed', u⟩ <;> rfl

/-- What serving a list of demands has done: `q` is `p` after it. -/
def Served (a n : Nat) (p q : BlockTree) (ds : List Cada.BlockTree.Demand) : Prop :=
  (q.mem.read 0 = 0 ∧
    (∀ j < n, q.mem.read (a + 2 * j) = p.mem.read (a + 2 * j)) ∧
    (∀ j < n, (∀ d ∈ ds, d.tag ≠ j) → q.mem.read (a + 2 * j + 1) = p.mem.read (a + 2 * j + 1)) ∧
    ∃ placed, Cada.BlockTree.takeAll p.state ds = .ok (placed, q.state) ∧
      ∀ x ∈ placed, (q.mem.read (a + 2 * x.1.tag + 1)).toNat = x.2.offset) ∨
  (q.mem.read 0 ≠ 0 ∧ ∃ r, Cada.BlockTree.takeAll p.state ds = .error r)

theorem Served.nil {a n : Nat} {p : BlockTree} (h : p.mem.read 0 = 0) : Served a n p p [] :=
  .inl ⟨h, fun _ _ => rfl, fun _ _ _ => rfl, [], rfl, fun _ h => by cases h⟩

theorem Served.append {a n : Nat} {p q r : BlockTree} {ds es : List Cada.BlockTree.Demand}
    (hn : ∀ d ∈ ds, d.tag < n) (hd : ∀ d ∈ ds, ∀ e ∈ es, e.tag ≠ d.tag)
    (hp : p.state.Invariant) (h0 : q.mem.read 0 = 0) (h : Served a n p q ds)
    (h' : Served a n q r es) : Served a n p r (ds ++ es) := by
  obtain ⟨-, o1, f1, pl, t1, w1⟩ := h.resolve_right fun h => h.1 h0
  unfold Served
  rw [takeAll_append, t1]
  rcases h' with ⟨h2, o2, f2, pl', t2, w2⟩ | ⟨h2, e, t2⟩
  · refine .inl ⟨h2, fun j hj => (o2 j hj).trans (o1 j hj), fun j hj hf => ?_, pl ++ pl', ?_, ?_⟩
    · rw [f2 j hj fun d hd => hf d (List.mem_append_right _ hd),
        f1 j hj fun d hd => hf d (List.mem_append_left _ hd)]
    · simp only [t2]
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have hm : x.1 ∈ ds := by
          rw [← (Cada.BlockTree.takeAll_ok hp t1).1]; exact List.mem_map_of_mem hx
        rw [f2 _ (hn _ hm) fun e he => hd _ hm e he]; exact w1 x hx
      · exact w2 x hx
  · exact .inr ⟨h2, e, by simp only [t2]⟩

theorem Served.refused {a n : Nat} {p q : BlockTree} {ds es : List Cada.BlockTree.Demand}
    (h0 : q.mem.read 0 ≠ 0) (h : Served a n p q ds) : Served a n p q (ds ++ es) := by
  obtain ⟨-, r, t⟩ := h.resolve_left fun h => h0 h.1
  exact .inr ⟨h0, r, by rw [takeAll_append, t]⟩

/-- One demand served, and its offset recorded. -/
theorem note_spec (p : BlockTree) (a n k i : UInt64) (h : Demands p.mem a.toNat n.toNat)
    (hi : i < n) (h0 : (take p k).mem.read 0 = 0) :
    Served a.toNat n.toNat p (note (take p k) a n i (take_demands h k) hi) [⟨i.toNat, k.toNat⟩] ∧
      (note (take p k) a n i (take_demands h k) hi).mem.read 0 = 0 := by
  have hq := take_demands h k
  have ha := hq.addr hi
  have hw := (take p k).wf.write hq (a + (i + i) + 1)
    ((take p k).mem.get 2 (by simp; omega)) (by omega) (by omega)
  have e0 : (note (take p k) a n i hq hi).mem.read 0 = 0 := by
    simp only [note, Mem.read_set]; rw [ite_eq_right (by omega)]; exact h0
  have ho : ∀ q, a.toNat ≤ q → (take p k).mem.read q = p.mem.read q := fun q hq' =>
    (take_keeps p k).other q (by have := h.table; omega) (h.outside hq')
  refine ⟨.inl ⟨e0, fun j hj => ?_, fun j hj hf => ?_,
    [(⟨i.toNat, k.toNat⟩, ⟨((take p k).mem.read 2).toNat, ((take p k).mem.read 3).toNat⟩)],
    ?_, ?_⟩, e0⟩
  · simp only [note, Mem.read_set]; rw [ite_eq_right (by omega)]; exact ho _ (by omega)
  · have : i.toNat ≠ j := hf _ (List.mem_singleton.mpr rfl)
    simp only [note, Mem.read_set]; rw [ite_eq_right (by omega)]; exact ho _ (by omega)
  · have ht := take_eq p k
    have hr : (take p k).takeReply =
        .ok ⟨((take p k).mem.read 2).toNat, ((take p k).mem.read 3).toNat⟩ := by
      unfold BlockTree.takeReply; rw [ite_eq_left (by rw [h0]; rfl)]
    rw [hr] at ht
    simp only at ht
    have es : (note (take p k) a n i hq hi).state = (take p k).state := hw.2.1
    simp only [Cada.BlockTree.takeAll, ht, es]
  · intro x hx
    rw [List.mem_singleton.mp hx]
    simp only [note, Mem.read_set]
    rw [ite_eq_left (by omega), Mem.get_eq]; rfl

theorem serve_spec (p : BlockTree) (a n k i : UInt64) (h : Demands p.mem a.toNat n.toNat)
    (h0 : p.mem.read 0 = 0) : Served a.toNat n.toNat p (serve p a n k i h)
      ((demandsFrom p.mem a.toNat n.toNat i.toNat).filter fun d => d.order = k.toNat) := by
  induction p, i, h using serve.induct (a := a) (n := n) (k := k) with
  | case1 p i h hi ha hk q hq hz ih =>
    have hz' : (take p k).mem.read 0 = 0 := by simpa [q] using hz
    obtain ⟨s1, s2⟩ := note_spec p a n k i h hi hz'
    have hi' : i.toNat < n.toNat := hi
    have e : serve p a n k i h = serve (note q a n i hq hi) a n k (i + 1) (note_demands hq hi) := by
      rw [serve, dite_eq_left hi, ite_eq_left hk]
      exact ite_eq_left hz
    rw [Mem.get_eq, ha.1] at hk
    have hsame : demandsFrom (note q a n i hq hi).mem a.toNat n.toNat (i.toNat + 1) =
        demandsFrom p.mem a.toNat n.toNat (i.toNat + 1) :=
      demandsFrom_congr ((s1.resolve_right fun h => h.1 s2).2.1)
    have ih := ih s2
    rw [ha.2.2.2.2, hsame] at ih
    rw [e, demandsFrom_step hi', List.filter_cons, ite_eq_left (by simp [hk]), hk]
    refine Served.append (ds := [_]) ?_ ?_ p.wf.invariant s2 s1 ih
    · intro d hd; rw [List.mem_singleton.mp hd]; exact hi'
    · intro d hd e he
      rw [List.mem_singleton.mp hd]
      have := (mem_demandsFrom (List.mem_filter.mp he).1).1
      simp only; omega
  | case2 p i h hi ha hk q hq hz =>
    have hz' : (take p k).mem.read 0 ≠ 0 := by simpa [q] using hz
    have hi' : i.toNat < n.toNat := hi
    have e : serve p a n k i h = q := by
      rw [serve, dite_eq_left hi, ite_eq_left hk]
      exact ite_eq_right hz
    rw [Mem.get_eq, ha.1] at hk
    rw [e, demandsFrom_step hi', List.filter_cons, ite_eq_left (by simp [hk]), hk]
    have ht := take_eq p k
    have hr : (take p k).takeReply = .error (refusalOf ((take p k).mem.read 0).toNat) := by
      unfold BlockTree.takeReply
      rw [ite_eq_right fun e => hz' (UInt64.toNat_inj.mp (by simpa using e))]
    rw [hr] at ht
    exact .inr ⟨hz', refusalOf ((take p k).mem.read 0).toNat, by
      simp only [Cada.BlockTree.takeAll, ht.1]⟩
  | case3 p i h hi ha hk ih =>
    have hi' : i.toNat < n.toNat := hi
    have ih := ih h0
    rw [ha.2.2.2.2] at ih
    rw [serve, dite_eq_left hi, ite_eq_right hk, demandsFrom_step hi', List.filter_cons,
      ite_eq_right]
    · exact ih
    · rw [Mem.get_eq, ha.1] at hk
      simpa using fun e => hk (UInt64.toNat_inj.mp e)
  | case4 p i h hi =>
    have hi' : ¬ i.toNat < n.toNat := hi
    rw [serve, dite_eq_right hi, demandsFrom_end (by omega)]
    exact .nil h0

/-- The demands of order `k` or less, the largest first. -/
noncomputable def byOrder (ds : List Cada.BlockTree.Demand) : Nat → List Cada.BlockTree.Demand
  | 0 => ds.filter fun d => d.order = 0
  | k + 1 => (ds.filter fun d => d.order = k + 1) ++ byOrder ds k

theorem mem_byOrder {ds : List Cada.BlockTree.Demand} {d : Cada.BlockTree.Demand} {k : Nat}
    (h : d ∈ byOrder ds k) : d ∈ ds ∧ d.order ≤ k := by
  induction k with
  | zero =>
    have := List.mem_filter.mp h
    exact ⟨this.1, by simpa using this.2⟩
  | succ k ih =>
    rcases List.mem_append.mp h with h | h
    · have := List.mem_filter.mp h
      exact ⟨this.1, by simp at this; omega⟩
    · have := ih h; exact ⟨this.1, by omega⟩

theorem rounds_spec (p : BlockTree) (a n k : UInt64) (h : Demands p.mem a.toNat n.toNat)
    (h0 : p.mem.read 0 = 0) : Served a.toNat n.toNat p (rounds p a n k h)
      (byOrder (demandsAt p.mem a.toNat n.toNat) k.toNat) := by
  induction p, k, h using rounds.induct (a := a) (n := n) with
  | case1 p k h q hq hs hz hk ih =>
    have s1 := serve_spec p a n k 0 h h0
    rw [UInt64.toNat_zero, demandsFrom_zero] at s1
    have hz' : q.mem.read 0 = 0 := by simpa using hz
    have hk' : 0 < k.toNat := hk
    have e : rounds p a n k h = rounds q a n (k - 1) hq := by
      rw [rounds]; exact (ite_eq_left hz).trans (dite_eq_left hk)
    have hsame : demandsAt q.mem a.toNat n.toNat = demandsAt p.mem a.toNat n.toNat := by
      rw [← demandsFrom_zero, ← demandsFrom_zero]
      exact demandsFrom_congr (s1.resolve_right fun h => h.1 hz').2.1
    have ih := ih hz'
    rw [hsame, pred_toNat hk'] at ih
    obtain ⟨j, ej⟩ : ∃ j, k.toNat = j + 1 := ⟨k.toNat - 1, by omega⟩
    rw [ej] at s1 ih ⊢
    rw [e]
    refine Served.append ?_ ?_ p.wf.invariant hz' s1 ih
    · intro d hd
      rw [← demandsFrom_zero] at hd
      exact (mem_demandsFrom (List.mem_filter.mp hd).1).2.1
    · intro d hd e he et
      have hd := List.mem_filter.mp hd
      have he := mem_byOrder he
      rw [← demandsFrom_zero] at hd he
      have h1 := (mem_demandsFrom hd.1).2.2
      have h2 := (mem_demandsFrom he.1).2.2
      have h3 : d.order = j + 1 := by simpa using hd.2
      rw [et, ← h1] at h2
      have := he.2
      omega
  | case2 p k h q hq hs hz hk =>
    have s1 := serve_spec p a n k 0 h h0
    rw [UInt64.toNat_zero, demandsFrom_zero] at s1
    have hk' : k.toNat = 0 := by
      have : ¬ 0 < k.toNat := hk
      omega
    have e : rounds p a n k h = q := by rw [rounds]; exact (ite_eq_left hz).trans (dite_eq_right hk)
    rw [e]
    rw [hk'] at s1 ⊢
    exact s1
  | case3 p k h q hq hs hz =>
    have s1 := serve_spec p a n k 0 h h0
    rw [UInt64.toNat_zero, demandsFrom_zero] at s1
    have hz' : q.mem.read 0 ≠ 0 := by simpa using hz
    have e : rounds p a n k h = q := by rw [rounds]; exact ite_eq_right hz
    rw [e]
    rcases hk : k.toNat with _ | j
    · rw [hk] at s1; exact s1
    · rw [hk] at s1; exact s1.refused hz'

theorem split_top (k : Nat) (ds : List Cada.BlockTree.Demand)
    (hs : ds.Pairwise fun a b => b.order ≤ a.order) (h : ∀ d ∈ ds, d.order ≤ k + 1) :
    ds.filter (fun d => d.order = k + 1) ++ ds.filter (fun d => d.order ≤ k) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hs := List.pairwise_cons.mp hs
    have hd := h d (List.mem_cons_self ..)
    have ih := ih hs.2 fun e he => h e (List.mem_cons_of_mem _ he)
    rcases Nat.lt_or_ge d.order (k + 1) with h1 | h1
    · have e1 : ds.filter (fun d => d.order = k + 1) = [] :=
        List.filter_eq_nil_iff.mpr fun e he => by have := hs.1 e he; simp; omega
      rw [e1, List.nil_append] at ih
      rw [List.filter_cons, ite_eq_right (by simp; omega), e1, List.nil_append, List.filter_cons,
        ite_eq_left (by simp; omega), ih]
    · rw [List.filter_cons, ite_eq_left (by simp; omega), List.filter_cons,
        ite_eq_right (by simp; omega), List.cons_append, ih]

/-- Serving order by order is serving in sorted order. -/
theorem byOrder_sorted : ∀ (k : Nat) {ds : List Cada.BlockTree.Demand},
    ds.Pairwise (fun a b => b.order ≤ a.order) → (∀ d ∈ ds, d.order ≤ k) → byOrder ds k = ds := by
  intro k
  induction k with
  | zero =>
    intro ds _ h
    exact List.filter_eq_self.mpr fun d hd => by have := h d hd; simp; omega
  | succ k ih =>
    intro ds hs h
    have low : ∀ (j : Nat), j ≤ k → byOrder ds j = byOrder (ds.filter fun d => d.order ≤ k) j := by
      intro j
      induction j with
      | zero =>
        intro _; simp only [byOrder, List.filter_filter]
        exact List.filter_congr fun d _ => by rw [Bool.eq_iff_iff]; simp; omega
      | succ j ihj =>
        intro hj; simp only [byOrder, List.filter_filter, ihj (by omega)]
        exact congrArg (· ++ _) (List.filter_congr fun d _ => by
          rw [Bool.eq_iff_iff]; simp; omega)
    rw [byOrder, low k (Nat.le_refl k),
      ih (hs.filter _) (fun d hd => by simpa using (List.mem_filter.mp hd).2), split_top k ds hs h]

/-- Demands of one order keep their places when they are sorted. -/
theorem byOrder_mergeSort (ds : List Cada.BlockTree.Demand) (k : Nat) :
    byOrder (ds.mergeSort fun a b => decide (b.order ≤ a.order)) k = byOrder ds k := by
  have key : ∀ j, (ds.mergeSort fun a b => decide (b.order ≤ a.order)).filter
      (fun d => d.order = j) = ds.filter fun d => d.order = j := by
    intro j
    have h1 : (ds.filter fun d => d.order = j).Pairwise fun a b =>
        decide (b.order ≤ a.order) = true := by
      refine List.pairwise_iff_forall_sublist.mpr fun {x y} hs => ?_
      have hx := hs.subset (List.mem_cons_self ..)
      have hy := hs.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hx := (List.mem_filter.mp hx).2
      have hy := (List.mem_filter.mp hy).2
      simp at *; omega
    have h2 := List.sublist_mergeSort (le := fun a b : Cada.BlockTree.Demand =>
      decide (b.order ≤ a.order)) (by simp; omega) (by simp; omega) h1 List.filter_sublist
    have h3 := h2.filter fun d => decide (d.order = j)
    rw [List.filter_filter] at h3
    simp only [Bool.and_self] at h3
    refine (h3.eq_of_length ?_).symm
    exact ((List.mergeSort_perm ds _).filter _).length_eq.symm
  induction k with
  | zero => exact key 0
  | succ k ih => simp only [byOrder, key, ih]

theorem allSmall_iff (m : Mem) (a n i : UInt64) (h : Demands m a.toNat n.toNat) :
    allSmall m a n i h = true ↔ ∀ d ∈ demandsFrom m a.toNat n.toNat i.toNat, d.order ≤ 63 := by
  induction i using allSmall.induct (m := m) (a := a) (n := n) (h := h) with
  | case1 i hi ha hk ih =>
    have hi' : i.toNat < n.toNat := hi
    rw [allSmall, dite_eq_left hi, ite_eq_left hk, ih, ha.2.2.2.2, demandsFrom_step hi']
    rw [Mem.get_eq, ha.1] at hk
    have hk' : (m.read (a.toNat + 2 * i.toNat)).toNat ≤ 63 := hk
    simp [hk']
  | case2 i hi ha hk =>
    have hi' : i.toNat < n.toNat := hi
    rw [allSmall, dite_eq_left hi, ite_eq_right hk, demandsFrom_step hi']
    rw [Mem.get_eq, ha.1] at hk
    have hk' : ¬ (m.read (a.toNat + 2 * i.toNat)).toNat ≤ 63 := hk
    simp [hk']
  | case3 i hi =>
    have hi' : ¬ i.toNat < n.toNat := hi
    rw [allSmall, dite_eq_right hi, demandsFrom_end (by omega)]
    simp

/-- No block has an order over 63, so no larger demand is ever served. -/
theorem takeAll_small (p : BlockTree) {ds : List Cada.BlockTree.Demand}
    {placed : List (Cada.BlockTree.Demand × Block)} {s' : State}
    (h : Cada.BlockTree.takeAll p.state ds = .ok (placed, s')) : ∀ d ∈ ds, d.order ≤ 63 := by
  intro d hm
  have hi : p.state.Invariant := p.wf.invariant
  obtain ⟨h1, h2, h3, h4, h5⟩ := Cada.BlockTree.takeAll_ok hi h
  rw [← h1] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have hl : x.2 ∈ s'.live := h5.mem_iff.mpr (List.mem_append_left _ (List.mem_map_of_mem hx))
  obtain ⟨-, ⟨r, hr, hins⟩, -⟩ := Cada.BlockTree.live_geometry h3 hl
  rw [h4] at hr
  have ho := Cada.BlockTree.Block.Inside.order_le ⟨hins.1, hins.2⟩
  rw [(h2 x hx).1] at ho
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
  obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hy
  have := p.wf.order i (List.mem_range.mp hi')
  simp only [rootOf] at *; omega

/-- Demands that lie in a tree or past the end are refused before any is served. -/
theorem place_refuses_unfit (len a n : UInt64) (s : Tail len) (hf : ¬ fitsAt len a n s) :
    (place len a n s).mem.read 0 = 6 := by
  unfold place; simp only; rw [dite_eq_right hf]
  exact read_status (by have := s.tree.wf.table; omega) 6

/-- Boot-time placement. On a fresh tree, `place` does what the specification's
does: it succeeds exactly when that does, leaves the same state, and writes each
block's offset beside its demand. -/
theorem place_eq (len a n : UInt64) (s : Tail len) {c : Cada.BlockTree.Config}
    (hp : Cada.BlockTree.start c = .ok s.tree.state) (hf : fitsAt len a n s) :
    let ds := demandsAt s.tree.mem a.toNat n.toNat
    let q := place len a n s
    (q.mem.read 0 = 0 ∧ ∃ placed, Cada.BlockTree.place c ds = .ok (placed, q.state) ∧
        ∀ x ∈ placed, (q.mem.read (a.toNat + 2 * x.1.tag + 1)).toNat = x.2.offset) ∨
      (q.mem.read 0 ≠ 0 ∧ ∃ r, Cada.BlockTree.place c ds = .error r) := by
  intro ds q
  have hs : 4 ≤ s.tree.mem.size := by have := s.tree.wf.table; omega
  have hd := hf.demands
  have hq := status_quiet (m := s.tree.mem) hs 0
  have small := allSmall_iff s.tree.mem a n 0 hd
  rw [UInt64.toNat_zero, demandsFrom_zero] at small
  have hperm := List.mergeSort_perm ds fun a b => decide (b.order ≤ a.order)
  have hle : (ds.mergeSort fun a b => decide (b.order ≤ a.order)).Pairwise
      fun a b => b.order ≤ a.order :=
    (List.pairwise_mergeSort (le := fun a b : Cada.BlockTree.Demand => decide (b.order ≤ a.order))
      (by simp; omega) (by simp; omega) ds).imp fun h => by simpa using h
  unfold Cada.BlockTree.place
  rw [hp]
  simp only
  by_cases hk : allSmall s.tree.mem a n 0 hd = true
  · have eq : q = rounds ⟨status s.tree.mem hs 0, (s.tree.wf.quiet hq).1⟩ a n 63
        (hd.same hq.1 ((Keeps.of_quiet hq).places s.tree.wf)) := by
      simp only [q, place]; rw [dite_eq_left hf, ite_eq_left hk]
    have r := rounds_spec ⟨status s.tree.mem hs 0, (s.tree.wf.quiet hq).1⟩ a n 63
      (hd.same hq.1 ((Keeps.of_quiet hq).places s.tree.wf)) (read_status hs 0)
    rw [← eq] at r
    have e1 : demandsAt (status s.tree.mem hs 0) a.toNat n.toNat = ds := by
      rw [← demandsFrom_zero]
      exact (demandsFrom_congr fun j _ => hq.2 _ (by have := hd.table; omega)).trans
        (demandsFrom_zero ..)
    have e2 : (⟨status s.tree.mem hs 0, (s.tree.wf.quiet hq).1⟩ : BlockTree).state =
        s.tree.state := (s.tree.wf.quiet hq).2
    have e3 := byOrder_sorted 63 hle fun d h => small.mp hk d (hperm.mem_iff.mp h)
    rw [byOrder_mergeSort] at e3
    unfold Served at r
    simp only [e1, e2, UInt64.reduceToNat, e3] at r
    rcases r with ⟨r1, _, _, r2⟩ | r
    · exact .inl ⟨r1, r2⟩
    · exact .inr r
  · have eq : q.mem.read 0 = 3 := by
      simp only [q, place]; rw [dite_eq_left hf, ite_eq_right hk]; exact read_status hs 3
    refine .inr ⟨by rw [eq]; decide, ?_⟩
    rcases hr : Cada.BlockTree.takeAll s.tree.state
        (ds.mergeSort fun a b => decide (b.order ≤ a.order)) with r | ⟨placed, s'⟩
    · exact ⟨r, rfl⟩
    · exact absurd (small.mpr fun d h => takeAll_small s.tree hr d (hperm.mem_iff.mpr h)) hk

/-! ## Admission -/

/-- The words of `c` say how many of the demands there are of each order. -/
def Tallies (c : Wanted) (ds : List Cada.BlockTree.Demand) : Prop :=
  (∀ d ∈ ds, d.order < 64) ∧
    ∀ k < 64, (c.mem.read k).toNat = (ds.filter fun d => d.order = k).length

theorem demandBytes_step (k : Nat) (ds : List Cada.BlockTree.Demand) :
    Cada.BlockTree.demandBytes k ds =
      Cada.BlockTree.demandBytes (k + 1) ds + (ds.filter fun d => d.order = k).length * 2 ^ k := by
  induction ds with
  | nil => simp [Cada.BlockTree.demandBytes]
  | cons d ds ih =>
    rw [Cada.BlockTree.demandBytes_cons, Cada.BlockTree.demandBytes_cons, ih, List.filter_cons]
    rcases Nat.lt_trichotomy d.order k with h | h | h
    · simp [show ¬ k ≤ d.order by omega, show ¬ k + 1 ≤ d.order by omega,
        show ¬ d.order = k by omega]
    · subst h
      simp [show ¬ d.order + 1 ≤ d.order by omega, Nat.add_mul]; omega
    · simp [show k ≤ d.order by omega, show k + 1 ≤ d.order by omega,
        show ¬ d.order = k by omega]; omega

theorem noneBelow_iff (c : Wanted) (mn k : UInt64) : noneBelow c mn k = true ↔
    ∀ i, k.toNat ≤ i → i < 64 → i < mn.toNat → (c.mem.read i).toNat = 0 := by
  induction k using noneBelow.induct (c := c) (mn := mn) with
  | case1 k hk h0 ih =>
    have h1 : k.toNat < 64 := hk.1
    have e : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [noneBelow, dite_eq_left hk, ite_eq_left h0, ih, e]
    rw [Mem.get_eq] at h0
    constructor
    · intro h i h2 h3 h4
      rcases Nat.eq_or_lt_of_le h2 with rfl | h2
      · rw [h0]; rfl
      · exact h i h2 h3 h4
    · exact fun h i h2 => h i (by omega)
  | case2 k hk h0 =>
    rw [noneBelow, dite_eq_left hk, ite_eq_right h0]
    refine ⟨fun h => (nomatch h), fun h => absurd ?_ h0⟩
    rw [Mem.get_eq]
    exact UInt64.toNat_inj.mp (h _ (Nat.le_refl _) hk.1 hk.2)
  | case3 k hk =>
    rw [noneBelow, dite_eq_right hk]
    refine ⟨fun _ i h1 h2 h3 => (hk ⟨?_, ?_⟩).elim, fun _ => rfl⟩
    · show k.toNat < 64; omega
    · show k.toNat < mn.toNat; omega

/-- From order `k` down, `fitsFrom` finds every order at which too much is wanted. -/
theorem fitsFrom_spec {m : Mem} (h : Wf m) (c : Wanted) {ds : List Cada.BlockTree.Demand}
    (ht : Tallies c ds) (k need : UInt64) (hk : k < 64) :
    need.toNat * 2 ^ (k.toNat + 1) = Cada.BlockTree.demandBytes (k.toNat + 1) ds →
    need.toNat * 2 ^ (k.toNat + 1) ≤ 2 ^ (46 + minOf m) →
    (fitsFrom m h c k need hk = 0 ∧ ∀ d ∈ ds, minOf m ≤ d.order → d.order ≤ k.toNat →
        Cada.BlockTree.demandBytes d.order ds ≤ (stateOf m).roomBytes d.order) ∨
      (fitsFrom m h c k need hk = 3 ∧ ∃ d ∈ ds,
        ¬ Cada.BlockTree.demandBytes d.order ds ≤ (stateOf m).roomBytes d.order) := by
  -- what is wanted so far is small, so sums of it do not overflow
  have small : ∀ {k need : Nat}, minOf m ≤ k → need * 2 ^ (k + 1) ≤ 2 ^ (46 + minOf m) →
      need ≤ 2 ^ 45 := by
    intro k need h1 h2
    have h3 : 2 ^ (46 + minOf m) ≤ 2 ^ 45 * 2 ^ (k + 1) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h2 h3) (Nat.two_pow_pos _)
  have tally : ∀ {k : UInt64}, k < 64 → Cada.BlockTree.demandBytes k.toNat ds =
      Cada.BlockTree.demandBytes (k.toNat + 1) ds + (c.mem.read k.toNat).toNat * 2 ^ k.toNat := by
    intro k hk; rw [ht.2 k.toNat hk]; exact demandBytes_step ..
  have absent : ∀ {k : UInt64}, k < 64 → (c.mem.read k.toNat).toNat = 0 → ∀ d ∈ ds,
      d.order ≠ k.toNat := by
    intro k hk h0 d hd e
    rw [ht.2 k.toNat hk, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
    exact h0 d hd (by simpa using e)
  have twice : ∀ n k : Nat, (n + n) * 2 ^ k = n * 2 ^ (k + 1) := by
    intro n k; rw [Nat.pow_succ, Nat.mul_comm (2 ^ k), ← Nat.mul_assoc]; congr 1; omega
  -- what the room at this order is
  have room : ∀ {k : UInt64}, m.read 4 ≤ k →
      (rooms m h (k - m.read 4) 0 0).toNat * 2 ^ k.toNat = (stateOf m).roomBytes k.toNat ∧
        (stateOf m).roomBytes k.toNat ≤ 2 ^ (46 + minOf m) := by
    intro k hk
    have hk' : minOf m ≤ k.toNat := hk
    have et : (k - m.read 4).toNat = k.toNat - minOf m := toNat_sub hk
    have h1 := roomFrom_le h (k.toNat - minOf m) _ 0 rfl
    have h2 : (count m - 0) * 2 ^ 30 ≤ 2 ^ 46 := by have := h.few; omega
    have h3 := roomFrom_bytes h (k.toNat - minOf m)
    rw [show k.toNat - minOf m + minOf m = k.toNat by omega] at h3
    have h4 := Nat.le_mul_of_pos_right (roomFrom m (k.toNat - minOf m) 0)
      (Nat.two_pow_pos (k.toNat - minOf m))
    have h5 := rooms_spec h (k - m.read 4) 0 0 (by
      rw [et, UInt64.toNat_zero]; omega)
    rw [et, UInt64.toNat_zero, Nat.zero_add] at h5
    refine ⟨by rw [h5, h3], ?_⟩
    rw [h3, show 2 ^ k.toNat = 2 ^ (k.toNat - minOf m) * 2 ^ minOf m by
      rw [← Nat.pow_add]; congr 1; omega, ← Nat.mul_assoc, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_trans h1 h2)
  induction k, need, hk using fitsFrom.induct (m := m) (h := h) (c := c) with
  | case1 k need hk mn hmn n h0 hp ih =>
    intro h1 h2
    have hp' : 0 < k.toNat := hp
    simp only [mn, Mem.get_eq, UInt64.reduceToNat] at hmn
    simp only [n, Mem.get_eq] at h0
    have h0 := congrArg UInt64.toNat h0
    have hs := small (show minOf m ≤ k.toNat from hmn) h2
    have e1 : (k - 1).toNat + 1 = k.toNat := by rw [pred_toNat hp']; omega
    have e2 : (need + need).toNat = need.toNat + need.toNat := by rw [UInt64.toNat_add]; omega
    have hb := tally hk
    rw [h0] at hb
    simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero] at hb
    rw [e1, e2, twice, hb] at ih
    have eq : fitsFrom m h c k need hk = fitsFrom m h c (k - 1) (need + need)
        (by show (k - 1).toNat < 64; have : k.toNat < 64 := hk; omega) := by
      rw [fitsFrom]
      simp only [Mem.get_eq, UInt64.reduceToNat]
      rw [ite_eq_left hmn, ite_eq_left (UInt64.toNat_inj.mp h0), dite_eq_left hp]
    rw [eq]
    rcases ih h1 h2 with ⟨r1, r2⟩ | r
    · refine .inl ⟨r1, fun d hd h3 h4 => r2 d hd h3 ?_⟩
      have := absent hk h0 d hd; omega
    · exact .inr r
  | case2 k need hk mn hmn n h0 hp =>
    intro h1 h2
    have hp' : ¬ 0 < k.toNat := hp
    simp only [mn, Mem.get_eq, UInt64.reduceToNat] at hmn
    simp only [n, Mem.get_eq] at h0
    refine .inl ⟨?_, fun d hd h3 h4 => ?_⟩
    · rw [fitsFrom]
      simp only [Mem.get_eq, UInt64.reduceToNat]
      rw [ite_eq_left hmn, ite_eq_left h0, dite_eq_right hp]
    · have := absent hk (congrArg UInt64.toNat h0) d hd; omega
  | case3 k need hk mn hmn n h0 r hr hp ih =>
    intro h1 h2
    have hp' : 0 < k.toNat := hp
    simp only [mn, Mem.get_eq, UInt64.reduceToNat] at hmn
    simp only [n, Mem.get_eq] at h0
    simp only [r, n, mn, Mem.get_eq, UInt64.reduceToNat] at hr
    have hs := small (show minOf m ≤ k.toNat from hmn) h2
    obtain ⟨r1, r2⟩ := room hmn
    have hb := tally hk
    have e1 : (k - 1).toNat + 1 = k.toNat := by rw [pred_toNat hp']; omega
    have hr1 : (c.mem.read k.toNat).toNat ≤ (rooms m h (k - m.read 4) 0 0).toNat := hr.1
    have hr2 : (need + need + c.mem.read k.toNat).toNat ≤
        (rooms m h (k - m.read 4) 0 0).toNat := hr.2
    have hrs : (rooms m h (k - m.read 4) 0 0).toNat ≤ 2 ^ 46 := by
      rw [← r1] at r2
      refine Nat.le_of_mul_le_mul_right (Nat.le_trans r2 ?_) (Nat.two_pow_pos k.toNat)
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have : minOf m ≤ k.toNat := hmn; omega)
    have e2 : (need + need + c.mem.read k.toNat).toNat =
        need.toNat + need.toNat + (c.mem.read k.toNat).toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add]; omega
    have hm := Nat.mul_le_mul_right (2 ^ k.toNat) hr2
    simp only [n, Mem.get_eq] at ih
    rw [e1, e2, Nat.add_mul, twice, h1, ← hb] at ih
    rw [e2, r1, Nat.add_mul, twice, h1, ← hb] at hm
    have eq : fitsFrom m h c k need hk = fitsFrom m h c (k - 1) (need + need + c.mem.read k.toNat)
        (by show (k - 1).toNat < 64; have : k.toNat < 64 := hk; omega) := by
      rw [fitsFrom]
      simp only [Mem.get_eq, UInt64.reduceToNat]
      rw [ite_eq_left hmn, ite_eq_right h0, ite_eq_left hr, dite_eq_left hp]
    rw [eq]
    rcases ih rfl (Nat.le_trans hm r2) with ⟨s1, s2⟩ | s
    · refine .inl ⟨s1, fun d hd h3 h4 => ?_⟩
      rcases Nat.eq_or_lt_of_le h4 with h4 | h4
      · rw [h4]; exact hm
      · exact s2 d hd h3 (by omega)
    · exact .inr s
  | case4 k need hk mn hmn n h0 r hr hp =>
    intro h1 h2
    have hp' : ¬ 0 < k.toNat := hp
    simp only [mn, Mem.get_eq, UInt64.reduceToNat] at hmn
    simp only [n, Mem.get_eq] at h0
    simp only [r, n, mn, Mem.get_eq, UInt64.reduceToNat] at hr
    have hs := small (show minOf m ≤ k.toNat from hmn) h2
    obtain ⟨r1, r2⟩ := room hmn
    have hb := tally hk
    have hr1 : (c.mem.read k.toNat).toNat ≤ (rooms m h (k - m.read 4) 0 0).toNat := hr.1
    have hr2 : (need + need + c.mem.read k.toNat).toNat ≤
        (rooms m h (k - m.read 4) 0 0).toNat := hr.2
    have hrs : (rooms m h (k - m.read 4) 0 0).toNat ≤ 2 ^ 46 := by
      rw [← r1] at r2
      refine Nat.le_of_mul_le_mul_right (Nat.le_trans r2 ?_) (Nat.two_pow_pos k.toNat)
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have : minOf m ≤ k.toNat := hmn; omega)
    have e2 : (need + need + c.mem.read k.toNat).toNat =
        need.toNat + need.toNat + (c.mem.read k.toNat).toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add]; omega
    have hm := Nat.mul_le_mul_right (2 ^ k.toNat) hr2
    rw [e2, r1, Nat.add_mul, twice, h1, ← hb] at hm
    refine .inl ⟨?_, fun d hd h3 h4 => ?_⟩
    · rw [fitsFrom]
      simp only [Mem.get_eq, UInt64.reduceToNat]
      rw [ite_eq_left hmn, ite_eq_right h0, ite_eq_left hr, dite_eq_right hp]
    · rw [show d.order = k.toNat by omega]; exact hm
  | case5 k need hk mn hmn n h0 r hr =>
    intro h1 h2
    simp only [mn, Mem.get_eq, UInt64.reduceToNat] at hmn
    simp only [n, Mem.get_eq] at h0
    simp only [r, n, mn, Mem.get_eq, UInt64.reduceToNat] at hr
    have hs := small (show minOf m ≤ k.toNat from hmn) h2
    obtain ⟨r1, r2⟩ := room hmn
    have hb := tally hk
    refine .inr ⟨?_, ?_⟩
    · rw [fitsFrom]
      simp only [Mem.get_eq, UInt64.reduceToNat]
      rw [ite_eq_left hmn, ite_eq_right h0, ite_eq_right hr]
    · have hne : ds.filter (fun d => d.order = k.toNat) ≠ [] := by
        intro e
        refine h0 (UInt64.toNat_inj.mp ?_)
        rw [ht.2 k.toNat hk, e]; rfl
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hd, hk'⟩ := List.mem_filter.mp hd
      simp only [decide_eq_true_eq] at hk'
      refine ⟨d, hd, fun hle => hr ?_⟩
      have hrs : (rooms m h (k - m.read 4) 0 0).toNat ≤ 2 ^ 46 := by
        rw [← r1] at r2
        refine Nat.le_of_mul_le_mul_right (Nat.le_trans r2 ?_) (Nat.two_pow_pos k.toNat)
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by have : minOf m ≤ k.toNat := hmn; omega)
      rw [hk', hb, ← h1, ← twice, ← Nat.add_mul, ← r1] at hle
      have hle := Nat.le_of_mul_le_mul_right hle (Nat.two_pow_pos _)
      have e2 : (need + need + c.mem.read k.toNat).toNat =
          need.toNat + need.toNat + (c.mem.read k.toNat).toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_add]; omega
      exact ⟨show (c.mem.read k.toNat).toNat ≤ (rooms m h (k - m.read 4) 0 0).toNat by omega, by
        rw [UInt64.le_iff_toNat_le, e2]; exact hle⟩
  | case6 k need hk mn hmn =>
    intro h1 h2
    simp only [mn, Mem.get_eq, UInt64.reduceToNat] at hmn
    refine .inl ⟨?_, fun d hd h3 h4 => ?_⟩
    · rw [fitsFrom]
      simp only [Mem.get_eq, UInt64.reduceToNat]
      rw [ite_eq_right hmn]
    · exact absurd (show minOf m ≤ k.toNat by omega) hmn

/-- `cada_tree_fits` gives the specification's answer, for any list of demands with
those numbers of each order. -/
theorem fits_eq (p : BlockTree) (c : Wanted) {ds : List Cada.BlockTree.Demand} (ht : Tallies c ds) :
    Cada.BlockTree.fits p.state ds =
      if fitsAll p c = 0 then .ok () else .error (refusalOf (fitsAll p c).toNat) := by
  have h := p.wf
  have hn := noneBelow_iff c (p.mem.get 4 (by have := h.table; simp; omega)) 0
  have e4 : (p.mem.get 4 (by have := h.table; simp; omega)).toNat = minOf p.mem := by
    rw [Mem.get_eq]; rfl
  rw [e4] at hn
  have hmo : p.state.minOrder = minOf p.mem := rfl
  unfold fitsAll
  by_cases hb : noneBelow c (p.mem.get 4 (by have := h.table; simp; omega)) 0 = true
  · rw [ite_eq_left hb]
    have hlow : ∀ d ∈ ds, minOf p.mem ≤ d.order := by
      intro d hd
      refine Nat.le_of_not_lt fun hlt => ?_
      have := hn.mp hb d.order (by simp) (ht.1 d hd) hlt
      rw [ht.2 _ (ht.1 d hd), List.length_eq_zero_iff, List.filter_eq_nil_iff] at this
      exact this d hd (by simp)
    have h0 : Cada.BlockTree.demandBytes ((63 : UInt64).toNat + 1) ds = 0 := by
      have : ds.filter (fun d => decide ((63 : UInt64).toNat + 1 ≤ d.order)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro d hd
        have := ht.1 d hd
        simp only [UInt64.reduceToNat, decide_eq_true_eq]; omega
      unfold Cada.BlockTree.demandBytes
      rw [this]; rfl
    rcases fitsFrom_spec h c ht 63 0 (by decide) (by rw [h0]; simp) (by simp) with
      ⟨r1, r2⟩ | ⟨r1, d, hd, r2⟩
    · rw [r1, ite_eq_left rfl]
      exact Cada.BlockTree.fits_ok.mpr fun d hd => ⟨hlow d hd, r2 d hd (hlow d hd) (by
        have := ht.1 d hd; simp only [UInt64.reduceToNat]; omega)⟩
    · rw [r1, ite_eq_right (by decide)]
      unfold Cada.BlockTree.fits
      rw [ite_eq_right (by
          simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, hmo]
          exact fun d hd => by have := hlow d hd; omega),
        ite_eq_right (by
          simp only [List.all_eq_true, decide_eq_true_eq]
          exact fun h' => r2 (h' d hd))]
      rfl
  · rw [ite_eq_right hb, ite_eq_right (by decide)]
    have : ∃ d ∈ ds, d.order < minOf p.mem := by
      refine Classical.byContradiction fun hno => hb (hn.mpr fun i _ h1 h2 => ?_)
      rw [ht.2 i h1, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro d hd e
      exact hno ⟨d, hd, by simp only [decide_eq_true_eq] at e; omega⟩
    unfold Cada.BlockTree.fits
    rw [ite_eq_left (by simpa [hmo] using this)]
    rfl

end Cada.Core.BlockTree

-- SPDX-License-Identifier: MIT
import Cada.Core.TreeCheapest
import Cada.Core.TreeStep
import Cada.Refinement.BlockTree

/-!
# The cheapest block: the core does what its specification says

`cheapest_eq` and `stepAt_eq` say that the two calls answer what `Cada.BlockTree.cheapest` and
`Cada.BlockTree.stepAt` do, on every argument, and leave the tree as it was.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree Step State Refusal bestFit fewer)

/-- What `cheapest` answered: a block and a number of merges. -/
noncomputable def BlockTree.cheapestReply (p : BlockTree) : Except Refusal (Block × Nat) :=
  if (p.mem.read 0).toNat = 0 then
    .ok (⟨(p.mem.read 2).toNat, (p.mem.read 3).toNat⟩, (p.mem.read 1).toNat)
  else .error (refusalOf (p.mem.read 0).toNat)

/-- What `stepAt` answered. -/
noncomputable def BlockTree.stepReply (p : BlockTree) : Except Refusal Step :=
  if (p.mem.read 0).toNat = 0 then
    .ok (stepOf (p.mem.read 1) ⟨(p.mem.read 2).toNat, (p.mem.read 3).toNat⟩)
  else .error (refusalOf (p.mem.read 0).toNat)

theorem read_answer {m : Mem} (h : 4 ≤ m.size) (kind off ord : UInt64) :
    (answer m h kind off ord).read 0 = 0 ∧ (answer m h kind off ord).read 1 = kind ∧
      (answer m h kind off ord).read 2 = off ∧ (answer m h kind off ord).read 3 = ord := by
  simp [answer, Mem.read_set]

theorem freeable_eq (p : BlockTree) (t : Nat) :
    p.state.freeable (t + minOf p.mem) = freeableFrom p.mem t 0 := by
  unfold freeableFrom
  rw [Nat.sub_zero, ← List.range_eq_range']
  simp only [State.freeable, BlockTree.state, stateOf, List.flatMap_map]
  rfl

/-- `cheapest` names the block that the specification names, with the same number of merges,
or refuses as it does. -/
theorem cheapest_eq (p : BlockTree) (o : UInt64) : (cheapest p o).state = p.state ∧
    Cada.BlockTree.cheapest p.state o.toNat = (cheapest p o).cheapestReply := by
  obtain ⟨es, hp⟩ := plan_cases p o
  have hi : p.state.Invariant := p.wf.invariant
  unfold cheapest
  simp only [Mem.get_eq, UInt64.reduceToNat]
  rcases hp with ⟨h0, hp⟩ | ⟨h0, hp⟩
  · rw [ite_eq_left h0]
    refine ⟨((plan p o).wf.quiet (cheapMem_quiet _ o)).2.trans es, ?_⟩
    have hmin : p.state.minOrder ≤ o.toNat := Cada.BlockTree.plan_ok_min hi hp
    have hs : 4 ≤ (plan p o).mem.size := by have := (plan p o).wf.table; omega
    have hk : ¬ o.toNat < p.state.minOrder := by omega
    have hup := hp
    unfold Cada.BlockTree.plan at hup
    rw [ite_eq_right hk] at hup
    unfold Cada.BlockTree.cheapest BlockTree.cheapestReply cheapMem
    rw [ite_eq_right hk]
    simp only [Mem.get_eq, UInt64.reduceToNat]
    generalize hq : plan p o = q at *
    cases hb : bestFit o.toNat p.state.free with
    | some b =>
      -- a free block is large enough
      rw [hb] at hup
      simp only [Except.ok.injEq] at hup
      have hkind : q.mem.read 1 < 2 ∧ b.offset = (q.mem.read 2).toNat := by
        unfold stepOf at hup
        by_cases k0 : q.mem.read 1 = 0
        · rw [ite_eq_left k0] at hup
          split at hup
          · cases hup; exact ⟨by rw [k0]; decide, rfl⟩
          · cases hup
        · rw [ite_eq_right k0] at hup
          by_cases k1 : q.mem.read 1 = 1
          · rw [ite_eq_left k1] at hup
            split at hup
            · cases hup
            · cases hup; exact ⟨by rw [k1]; decide, rfl⟩
          · rw [ite_eq_right k1] at hup
            split at hup <;> split at hup <;> cases hup
      rw [ite_eq_left hkind.1]
      obtain ⟨r0, r1, r2, r3⟩ := read_answer hs 0 (q.mem.read 2) o
      simp only [r0, r1, r2, r3, hkind.2, UInt64.toNat_zero, ite_true]
    | none =>
      rw [hb] at hup
      have hkind : ¬ q.mem.read 1 < 2 := by
        intro hlt
        have hlt : (q.mem.read 1).toNat < 2 := hlt
        cases hr : (p.state.region o.toNat).bind
            fun (r, t) => t.firstMerge r.offset r.order with
        | none => simp only [hr] at hup; cases hup
        | some b =>
          simp only [hr, Except.ok.injEq] at hup
          unfold stepOf at hup
          rcases (by omega : (q.mem.read 1).toNat = 0 ∨ (q.mem.read 1).toNat = 1) with e | e
          · rw [ite_eq_left (UInt64.toNat_inj.mp e)] at hup; cases hup
          · have e : q.mem.read 1 = 1 := UInt64.toNat_inj.mp e
            rw [e, ite_eq_right (by decide), ite_eq_left rfl] at hup; cases hup
      rw [ite_eq_right hkind]
      have em : minOf q.mem = p.state.minOrder := congrArg State.minOrder es
      have e4 : (q.mem.read 4).toNat = minOf q.mem := rfl
      have et : (o - q.mem.read 4).toNat = o.toNat - minOf q.mem := toNat_sub (by
        rw [UInt64.le_iff_toNat_le, e4, em]; exact hmin)
      have ef : p.state.freeable o.toNat = freeableFrom q.mem (o - q.mem.read 4).toNat 0 := by
        rw [← freeable_eq, et, es]; congr 1; omega
      have hsp := cheapFrom_spec q.wf (o - q.mem.read 4) 0 0xffffffffffffffff (q.mem.read 5)
        (acc := none) ⟨by unfold Counts; decide, Nat.lt_irrefl _⟩ (by
          intro x hx
          rw [UInt64.toNat_zero, ← ef] at hx
          obtain ⟨b, n⟩ := x
          obtain ⟨g1, g2, v, g3, g4, g5⟩ := (Cada.BlockTree.mem_freeable hi).mp hx
          rcases Nat.eq_zero_or_pos n with h | h
          · subst h
            have hv : v = .free := by
              cases v with
              | free => rfl
              | live => simp [Tree.isFree] at g4
              | node l u => simp [Tree.nodes] at g5
            subst hv
            obtain ⟨w, hw, hin, he⟩ := State.around_some g3
            obtain ⟨hwf, hd⟩ := hi.root hw
            have := (Tree.around_spec w.2 hwf hd (Cada.BlockTree.within_of_inside g2 hin) he).2.2.2.2.2.1
              b (by simp [Tree.freeBlocks])
            exact absurd (Nat.le_of_eq g1.symm) (Cada.BlockTree.bestFit_none.mp hb b
              (Cada.BlockTree.mem_free.mpr ⟨w, hw, this⟩))
          · exact h)
      simp only [UInt64.toNat_zero, ← ef] at hsp
      cases hf : (p.state.freeable o.toNat).foldl fewer none with
      | none =>
        rw [hf] at hsp
        simp only [hsp, read_status]; rfl
      | some x =>
        obtain ⟨b, n⟩ := x
        rw [hf] at hsp
        obtain ⟨c, y, k, g1, rfl, rfl⟩ := hsp
        obtain ⟨r0, r1, r2, r3⟩ := read_answer hs c y k
        simp only [g1, r0, r1, r2, r3, UInt64.toNat_zero, ite_true]
  · rw [ite_eq_right h0]
    refine ⟨es, ?_⟩
    rw [(Cada.BlockTree.cheapest_refuses_iff hi o.toNat _).mpr hp, BlockTree.cheapestReply,
      ite_eq_right (c := ((plan p o).mem.read 0).toNat = 0)
        fun e => h0 (UInt64.toNat_inj.mp (by simpa using e))]

/-- `stepAt` answers with the step that the specification does, or refuses as it does. -/
theorem stepAt_eq (p : BlockTree) (off ord : UInt64) : (stepAt p off ord).state = p.state ∧
    Cada.BlockTree.stepAt p.state ⟨off.toNat, ord.toNat⟩ = (stepAt p off ord).stepReply := by
  have h := p.wf
  have hi : p.state.Invariant := h.invariant
  have hs : 4 ≤ p.mem.size := by have := h.table; omega
  have refused : ∀ q : BlockTree, q.mem.read 0 = 4 → q.stepReply = .error .notFree := by
    intro q e; unfold BlockTree.stepReply; rw [e]; rfl
  -- a step towards the block needs a root around it
  have inside : (∃ step, Cada.BlockTree.stepAt p.state ⟨off.toNat, ord.toNat⟩ = .ok step) →
      minOf p.mem ≤ ord.toNat ∧ (⟨off.toNat, ord.toNat⟩ : Block).Aligned ∧
        ∃ r < count p.mem, (⟨off.toNat, ord.toNat⟩ : Block).Inside (rootOf p.mem r) := by
    intro hst
    obtain ⟨⟨g1, ⟨r, hr, g2⟩, -⟩, g3⟩ := (Cada.BlockTree.stepAt_isOk_iff hi _).mp hst
    simp only [State.config, BlockTree.state, stateOf, List.map_map, List.mem_map,
      List.mem_range] at hr
    obtain ⟨r, hr, rfl⟩ := hr
    exact ⟨g3, g1, r, hr, g2⟩
  have none_of : (∀ step, Cada.BlockTree.stepAt p.state ⟨off.toNat, ord.toNat⟩ ≠ .ok step) →
      Cada.BlockTree.stepAt p.state ⟨off.toNat, ord.toNat⟩ = .error .notFree := by
    intro hno
    cases he : Cada.BlockTree.stepAt p.state ⟨off.toNat, ord.toNat⟩ with
    | ok step => exact absurd he (hno step)
    | error r => rw [Cada.BlockTree.stepAt_error he]
  have holds_off : ∀ r, (⟨off.toNat, ord.toNat⟩ : Block).Inside (rootOf p.mem r) →
      Contains p.mem r off.toNat := by
    intro r ⟨h1, h2⟩
    have := Nat.two_pow_pos ord.toNat
    simp only [Block.stop, Block.size, rootOf] at h1 h2
    exact ⟨h1, by omega⟩
  unfold stepAt
  have hf := findRoot_spec h off 0 (by simp)
  simp only
  split
  next hr =>
    have hr' : (findRoot p.mem h off 0).toNat < count p.mem := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    refine ⟨(h.quiet (stepIn_quiet h _ hr' off ord (hf.2.1 hr'))).2, ?_⟩
    rcases stepIn_spec h _ hr' off ord (hf.2.1 hr') with ⟨g1, g2⟩ | ⟨g1, g2, g3, g4⟩
    · rw [refused _ (by simp only [g2, read_status])]
      refine none_of fun step he => g1 ?_
      obtain ⟨i1, i2, s, hs', i3⟩ := inside ⟨step, he⟩
      obtain rfl := h.contains_unique hr' hs' (hf.2.1 hr') (holds_off s i3)
      exact ⟨i1, Cada.BlockTree.Block.Inside.order_le i3, i2⟩
    · have hx : p.state.around ⟨off.toNat, ord.toNat⟩ = some ((treeOf p.mem (findRoot p.mem h off 0).toNat).around
          ⟨off.toNat, ord.toNat⟩ (offsetOf p.mem (findRoot p.mem h off 0).toNat)
          (levelOf p.mem (findRoot p.mem h off 0).toNat + minOf p.mem)) :=
        State.around_eq hi (p := (rootOf p.mem (findRoot p.mem h off 0).toNat, treeOf p.mem (findRoot p.mem h off 0).toNat))
          (List.mem_map.mpr ⟨_, List.mem_range.mpr hr', rfl⟩) g3
      unfold Cada.BlockTree.stepAt BlockTree.stepReply
      rw [ite_eq_left ⟨g2, g1⟩, hx]
      generalize (treeOf p.mem (findRoot p.mem h off 0).toNat).around _ _ _ = x at g4
      obtain ⟨a, s⟩ := x
      rcases g4 with ⟨rfl, k, y, o, e, rfl, ek⟩ | ⟨i1, i2, y, o, e, i3⟩ | ⟨i1, e⟩
      · obtain ⟨r0, r1, r2, r3⟩ := read_answer hs k y o
        simp only [e, r0, r1, r2, r3, UInt64.toNat_zero, ite_true]
        rw [ek]
        split <;> rfl
      · obtain ⟨r0, r1, r2, r3⟩ := read_answer hs 2 y o
        simp only [e, r0, r1, r2, r3, UInt64.toNat_zero, ite_true]
        cases s with
        | free => exact absurd rfl i1
        | live => simp [Tree.isFree] at i2
        | node l u => simp only [i2, i3, ite_true]; rfl
      · simp only [e, read_status]
        cases s with
        | free => simp [Tree.isFree] at i1
        | live => rfl
        | node l u => simp only [i1]; rfl
  next hr =>
    have hr' : ¬ (findRoot p.mem h off 0).toNat < count p.mem := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    refine ⟨(h.quiet (status_quiet hs 4)).2, ?_⟩
    rw [refused _ (read_status hs 4)]
    refine none_of fun step he => ?_
    obtain ⟨-, -, s, hs', i3⟩ := inside ⟨step, he⟩
    exact hf.2.2 (Nat.le_of_not_lt hr') s (by simp) hs' (holds_off s i3)

end Cada.Core.BlockTree

-- SPDX-License-Identifier: MIT
import Cada.Core.TreeCarve
import Cada.Theorems.BlockTree

/-!
# All the splits of a take are one change

When a free block is large enough, `drive` splits the smallest such block, then its lower half,
and so on, and takes what is left. `drive_free` says that this replaces the tree of that block
by a carved one, and changes nothing else.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree Step State bestFit updateRoots)

/-! ## Lists of roots -/

theorem updateRoots_none {target : Block} {f : Tree → Option Tree} :
    ∀ {rs : List (Block × Tree)}, (∀ p ∈ rs, p.2.update target f p.1.offset p.1.order = none) →
    updateRoots target f rs = none := by
  intro rs
  induction rs with
  | nil => intro _; rfl
  | cons p rest ih =>
    intro h
    rw [updateRoots, h p (List.mem_cons_self ..), ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    rfl

/-- Only the root that contains the target can change. -/
theorem updateRoots_at {target : Block} {f : Tree → Option Tree} :
    ∀ {rs : List (Block × Tree)} {r : Nat} (hr : r < rs.length),
    (∀ s (hs : s < rs.length), s ≠ r → rs[s].2.update target f rs[s].1.offset rs[s].1.order = none) →
    updateRoots target f rs =
      (rs[r].2.update target f rs[r].1.offset rs[r].1.order).map fun t => rs.set r (rs[r].1, t) := by
  intro rs
  induction rs with
  | nil => intro r hr; simp at hr
  | cons p rest ih =>
    intro r hr h
    cases r with
    | zero =>
      simp only [updateRoots, List.getElem_cons_zero]
      cases hu : p.2.update target f p.1.offset p.1.order with
      | some t => simp
      | none =>
        rw [updateRoots_none]
        · rfl
        · intro q hq
          obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hq
          exact h (s + 1) (by simpa using hs) (by omega)
    | succ r =>
      have h0 := h 0 (by simp) (by omega)
      simp only [List.getElem_cons_zero] at h0
      simp only [updateRoots, h0, List.getElem_cons_succ]
      rw [ih (by simpa using hr) fun s hs hne => h (s + 1) (by simpa using hs) (by omega)]
      rw [Option.map_map]
      rfl

theorem update_outside {m₀ l x : Nat} {t : Tree} {b : Block} {f : Tree → Option Tree}
    (hw : t.WellFormed m₀ (l + m₀)) (h : ¬ (x ≤ b.offset ∧ b.offset < x + 2 ^ (l + m₀))) :
    t.update b f x (l + m₀) = none := by
  cases hu : t.update b f x (l + m₀) with
  | none => rfl
  | some t' =>
    obtain ⟨j, k, s, c, _, hf⟩ := Focus.of_update (i := 1) t hw hu
    have := hf.range; have := Nat.two_pow_pos (k + m₀)
    exact absurd ⟨by omega, by omega⟩ h

/-! ## One node -/

/-- Another tree in the place of a node. -/
theorem Focus.put {m₀ i l x t j k y s c} (h : Focus m₀ i l x t j k y s c) (v : Tree) :
    Focus m₀ i l x (c v) j k y v c := by
  induction h with
  | here => exact .here ..
  | lower b _ ih => exact ih.lower b
  | upper a _ ih => exact ih.upper a

/-- The lower half of a node. -/
theorem Focus.lowerHalf {m₀ i l x t j k y a b c} (h : Focus m₀ i l x t j (k + 1) y (.node a b) c) :
    Focus m₀ i l x t (2 * j) k y a (fun w => c (.node w b)) := by
  generalize hk : k + 1 = k' at h
  generalize hs : Tree.node a b = s at h
  induction h with
  | here => subst hk hs; exact .lower b (.here ..)
  | lower b' _ ih => exact (ih hk hs).lower b'
  | upper a' _ ih => exact (ih hk hs).upper a'

/-! ## The loop -/

/-- A plan on a free block is on the smallest that is large enough. -/
theorem plan_free {s : State} {k : Nat} {step : Step} {f : Block}
    (h : Cada.BlockTree.plan s k = .ok step) (hf : step = .take f ∨ step = .split f) :
    s.minOrder ≤ k ∧ bestFit k s.free = some f := by
  unfold Cada.BlockTree.plan at h
  split at h
  · cases h
  next hk =>
    refine ⟨by omega, ?_⟩
    split at h
    next b hb =>
      rw [hb]
      split at h <;> cases h <;> rcases hf with e | e <;> cases e <;> rfl
    next =>
      split at h <;> cases h
      rcases hf with e | e <;> cases e

/-- After a split of the smallest block that is large enough, its lower half is that. -/
theorem bestFit_split {s s' : State} (hs : s.Invariant) {k : Nat} {f : Block}
    (hb : bestFit k s.free = some f) (hk : k < f.order)
    (hc : Cada.BlockTree.commit s (.split f) = .ok s') :
    bestFit k s'.free = some f.lower := by
  obtain ⟨hs', -, -, -, rest, h1, h2⟩ := Cada.BlockTree.commit_spec hs hc
  obtain ⟨-, -, hmin⟩ := Cada.BlockTree.bestFit_some hb
  have hlo : f.lower ∈ s'.free := h2.symm.subset (List.mem_cons_self ..)
  have ho : f.lower.order = f.order - 1 := rfl
  cases hc : bestFit k s'.free with
  | none => exact absurd (by omega) (Cada.BlockTree.bestFit_none.mp hc _ hlo)
  | some b =>
    obtain ⟨g1, g2, g3⟩ := Cada.BlockTree.bestFit_some hc
    have g4 := g3 _ hlo (by omega)
    have g5 := h2.subset g1
    simp only [List.mem_cons] at g5
    rcases g5 with rfl | rfl | g5
    · rfl
    · have := Cada.BlockTree.bestFit_lowest (Cada.BlockTree.free_pairwise hs') hc _ hlo rfl
      have := Nat.two_pow_pos (f.order - 1)
      simp only [Block.lower, Block.upper] at *; omega
    · have := hmin b (h1.symm.subset (List.mem_cons_of_mem _ g5)) g2
      omega

/-- Only the root around a block can change. -/
theorem updateRoots_in {s : State} (hs : s.Invariant) {r : Nat} (hr : r < s.roots.length)
    {b : Block} (hin : s.roots[r].1.offset ≤ b.offset ∧ b.offset < s.roots[r].1.stop)
    (f : Tree → Option Tree) : updateRoots b f s.roots =
      (s.roots[r].2.update b f s.roots[r].1.offset s.roots[r].1.order).map
        fun t => s.roots.set r (s.roots[r].1, t) := by
  refine updateRoots_at hr fun i hi hne => ?_
  have hw := (hs.root (List.getElem_mem hi)).1
  have hp := List.pairwise_iff_getElem.mp (Cada.BlockTree.roots_pairwise hs)
  have hd : s.roots[i].1.stop ≤ s.roots[r].1.offset ∨ s.roots[r].1.stop ≤ s.roots[i].1.offset := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hp i r hi hr h; simp only [Block.Disjoint] at this; omega
    · have := hp r i hr hi h; simp only [Block.Disjoint] at this; omega
  have hm : s.minOrder ≤ s.roots[i].1.order := by
    have := hs.1.1 s.roots[i].1 (List.mem_map_of_mem (List.getElem_mem hi)); exact this.2.1
  obtain ⟨l, hl⟩ : ∃ l, s.roots[i].1.order = l + s.minOrder := ⟨_, (Nat.sub_add_cancel hm).symm⟩
  rw [hl] at hw ⊢
  refine update_outside hw fun h => ?_
  simp only [Block.stop, Block.size, hl] at hd hin; omega

/-- With a free block that is large enough, the loop ends with that block carved: it makes
every split and the take, and no more. -/
theorem drive_free {k : Nat} : ∀ {n : Nat} {s : State} {f : Block} {r : Nat} (_ : s.Invariant)
    (hr : r < s.roots.length), f.order = k + n → bestFit k s.free = some f → s.minOrder ≤ k →
    s.roots[r].1.offset ≤ f.offset ∧ f.offset < s.roots[r].1.stop → ∀ {fuel : Nat}, n < fuel →
    ∃ t, s.roots[r].2.update f (carving n) s.roots[r].1.offset s.roots[r].1.order = some t ∧
      (Cada.BlockTree.drive (fun _ _ => ((), true)) k fuel () s).state =
        { s with roots := s.roots.set r (s.roots[r].1, t) } ∧
      (Cada.BlockTree.drive (fun _ _ => ((), true)) k fuel () s).result = .ok ⟨f.offset, k⟩ := by
  intro n
  induction n with
  | zero =>
    intro s f r hs hr ho hb hm hin fuel hn
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨s', hc⟩ := (Cada.BlockTree.take_step_accepts_iff hs f).mpr (Cada.BlockTree.bestFit_some hb).1
    have hp : Cada.BlockTree.plan s k = .ok (.take f) := by
      unfold Cada.BlockTree.plan
      rw [ite_eq_right (by omega), hb]; simp [ho]
    have hu := updateRoots_in hs hr hin ((Step.take f).apply s.minOrder)
    have hc' := hc
    unfold Cada.BlockTree.commit at hc'
    rw [show (Step.take f).target = f from rfl, hu] at hc'
    have ec : carving 0 = (Step.take f).apply s.minOrder := by
      funext t; cases t <;> rfl
    cases ht : s.roots[r].2.update f ((Step.take f).apply s.minOrder) s.roots[r].1.offset
        s.roots[r].1.order with
    | none => rw [ht] at hc'; cases hc'
    | some t =>
      rw [ht] at hc'
      cases hc'
      refine ⟨t, by rw [ec, ht], ?_, ?_⟩ <;> simp only [Cada.BlockTree.drive, hp, hc]
      rw [show k = f.order from ho.symm]
  | succ n ih =>
    intro s f r hs hr ho hb hm hin fuel hn
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨s', hc⟩ := (Cada.BlockTree.split_accepts_iff hs f).mpr
      ⟨(Cada.BlockTree.bestFit_some hb).1, by omega⟩
    have hp : Cada.BlockTree.plan s k = .ok (.split f) := by
      unfold Cada.BlockTree.plan
      rw [ite_eq_right (by omega), hb]; simp only; rw [ite_eq_right (by omega)]
    obtain ⟨hs', hcfg, -⟩ := Cada.BlockTree.commit_spec hs hc
    have hb' := bestFit_split hs hb (by omega) hc
    have hu := updateRoots_in hs hr hin ((Step.split f).apply s.minOrder)
    have hc' := hc
    unfold Cada.BlockTree.commit at hc'
    rw [show (Step.split f).target = f from rfl, hu] at hc'
    -- the node that is split
    have hwf := (hs.root (List.getElem_mem hr)).1
    have hmr : s.minOrder ≤ s.roots[r].1.order :=
      (hs.1.1 s.roots[r].1 (List.mem_map_of_mem (List.getElem_mem hr))).2.1
    obtain ⟨l, hl⟩ : ∃ l, s.roots[r].1.order = l + s.minOrder := ⟨_, (Nat.sub_add_cancel hmr).symm⟩
    cases ht : s.roots[r].2.update f ((Step.split f).apply s.minOrder) s.roots[r].1.offset
        s.roots[r].1.order with
    | none => rw [ht] at hc'; cases hc'
    | some t1 =>
      rw [ht] at hc'
      have hc' := (Except.ok.inj hc').symm
      rw [hl] at hwf ht ⊢
      obtain ⟨j, kf, v, c, ek, hf⟩ := Focus.of_update (i := 1) _ hwf ht
      have h1 := hf.update ((Step.split f).apply s.minOrder)
      rw [ek] at h1
      have h1 := h1.symm.trans ht
      obtain rfl : v = .free := by
        cases v with
        | free => rfl
        | live | node _ _ => simp [Step.apply] at h1
      have hlt : s.minOrder < f.order := by omega
      simp only [Step.apply, hlt, ite_true, Option.map_some, Option.some.injEq] at h1
      have h2 := hf.update (carving (n + 1))
      rw [ek] at h2
      obtain ⟨kf, rfl⟩ : ∃ m, kf = m + 1 := ⟨kf - 1, by omega⟩
      have hr' : r < s'.roots.length := by rw [hc']; simpa using hr
      have er : s'.roots[r] = (s.roots[r].1, t1) := by simp [hc']
      obtain ⟨t, g1, g2, g3⟩ := ih (f := f.lower) (r := r) hs' hr'
        (by simp only [Block.lower]; omega) hb' (by rw [hc']; exact hm)
        (by rw [er]; exact hin) (fuel := fuel) (by omega)
      have h3 := (hf.put (.node .free .free)).lowerHalf.update (carving n)
      rw [h1, show kf + s.minOrder = f.order - 1 by omega] at h3
      simp only [er, hl] at g1
      have g1 := g1.symm.trans h3
      simp only [carving, Option.map_some, Option.some.injEq] at g1 h2
      refine ⟨t, by rw [h2, g1]; rfl, ?_, ?_⟩
      · simp only [Cada.BlockTree.drive, hp, hc]
        rw [g2, er, hc']; simp
      · simp only [Cada.BlockTree.drive, hp, hc]
        rw [g3]; rfl

end Cada.Core.BlockTree

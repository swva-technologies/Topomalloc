-- SPDX-License-Identifier: MIT
import Cada.Theorems.Tree

/-!
# Block tree: theorems

The properties `Cada.Spec.BlockTree` promises, over the whole state:
geometry, conservation, what each step does and when it is refused, that a
refusal is true, and that the caller's loop ends within the configuration's
bound.
-/

namespace Cada.BlockTree

open Tree

/-! ## From one tree to all roots -/

theorem updateRoots_context {target : Block} {f : Tree → Option Tree} {m : Nat} :
    ∀ {rs rs' : List (Block × Tree)}, updateRoots target f rs = some rs' →
    ∃ v v', f v = some v' ∧ rs'.map (·.1) = rs.map (·.1) ∧
      ((∀ p ∈ rs, p.2.WellFormed m p.1.order) → v.WellFormed m target.order ∧
        (v'.WellFormed m target.order → ∀ p ∈ rs', p.2.WellFormed m p.1.order)) ∧
      (∃ l₁ l₂, State.live ⟨m, rs⟩ = l₁ ++ v.liveBlocks target.offset target.order ++ l₂ ∧
        State.live ⟨m, rs'⟩ = l₁ ++ v'.liveBlocks target.offset target.order ++ l₂) ∧
      (∃ l₁ l₂, State.free ⟨m, rs⟩ = l₁ ++ v.freeBlocks target.offset target.order ++ l₂ ∧
        State.free ⟨m, rs'⟩ = l₁ ++ v'.freeBlocks target.offset target.order ++ l₂) := by
  intro rs
  induction rs with
  | nil => intro rs' h; simp [updateRoots] at h
  | cons p rest ih =>
    obtain ⟨r, t⟩ := p
    intro rs' h
    unfold updateRoots at h
    split at h
    · rename_i t' ht
      cases h
      obtain ⟨v, v', hf, hw, ⟨a, b, h1, h2⟩, ⟨c, d, h3, h4⟩⟩ := update_context (m := m) t ht
      refine ⟨v, v', hf, rfl, fun h => ?_, ⟨a, b ++ State.live ⟨m, rest⟩, ?_, ?_⟩,
        ⟨c, d ++ State.free ⟨m, rest⟩, ?_, ?_⟩⟩
      · have hh := hw (h _ (List.mem_cons_self ..))
        refine ⟨hh.1, fun hv p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hh.2 hv
        · exact h p (List.mem_cons_of_mem _ hp)
      all_goals simp [State.live, State.free, *]
    · obtain ⟨rs₁, hrs, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨v, v', hf, hm, hw, ⟨a, b, h1, h2⟩, ⟨c, d, h3, h4⟩⟩ := ih hrs
      refine ⟨v, v', hf, by simp [hm], fun h => ?_,
        ⟨t.liveBlocks r.offset r.order ++ a, b, ?_, ?_⟩,
        ⟨t.freeBlocks r.offset r.order ++ c, d, ?_, ?_⟩⟩
      · have hh := hw fun p hp => h p (List.mem_cons_of_mem _ hp)
        refine ⟨hh.1, fun hv p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact h _ (List.mem_cons_self ..)
        · exact hh.2 hv p hp
      all_goals simp only [State.live, State.free] at h1 h2 h3 h4 ⊢
      all_goals simp [*]

theorem updateRoots_isSome {target : Block} {f : Tree → Option Tree} :
    ∀ {rs : List (Block × Tree)} {p : Block × Tree}, p ∈ rs →
    (p.2.update target f p.1.offset p.1.order).isSome → (updateRoots target f rs).isSome := by
  intro rs
  induction rs with
  | nil => intro p hp; simp at hp
  | cons q rest ih =>
    intro p hp h
    unfold updateRoots
    split
    · rfl
    · rename_i hn
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [hn] at h
      · simpa using ih hp h

theorem State.Invariant.root {s : State} (hs : s.Invariant) {p : Block × Tree} (hp : p ∈ s.roots) :
    p.2.WellFormed s.minOrder p.1.order ∧ 2 ^ p.1.order ∣ p.1.offset :=
  ⟨hs.2 p hp, Nat.dvd_of_mod_eq_zero (hs.1.1 p.1 (List.mem_map_of_mem hp)).1⟩

theorem mem_live {s : State} {b : Block} :
    b ∈ s.live ↔ ∃ p ∈ s.roots, b ∈ p.2.liveBlocks p.1.offset p.1.order := by
  simp [State.live, List.mem_flatMap]

theorem mem_free {s : State} {b : Block} :
    b ∈ s.free ↔ ∃ p ∈ s.roots, b ∈ p.2.freeBlocks p.1.offset p.1.order := by
  simp [State.free, List.mem_flatMap]

/-! ## Geometry -/

/-- Every live block is aligned, inside a root, and no smaller than the
smallest order. -/
theorem live_geometry {s : State} (hs : s.Invariant) {b : Block} (hb : b ∈ s.live) :
    b.Aligned ∧ (∃ r ∈ s.config.roots, b.Inside r) ∧ s.minOrder ≤ b.order := by
  obtain ⟨p, hp, hb⟩ := mem_live.mp hb
  obtain ⟨hw, hd⟩ := hs.root hp
  have h := live_within p.2 hw hd b hb
  exact ⟨Nat.mod_eq_zero_of_dvd h.2.2.1, ⟨p.1, List.mem_map_of_mem hp, h.1, h.2.1⟩, h.2.2.2.1⟩

/-- Every free leaf is aligned, inside a root, and no smaller than the
smallest order. -/
theorem free_geometry {s : State} (hs : s.Invariant) {b : Block} (hb : b ∈ s.free) :
    b.Aligned ∧ (∃ r ∈ s.config.roots, b.Inside r) ∧ s.minOrder ≤ b.order := by
  obtain ⟨p, hp, hb⟩ := mem_free.mp hb
  obtain ⟨hw, hd⟩ := hs.root hp
  have h := free_within p.2 hw hd b hb
  exact ⟨Nat.mod_eq_zero_of_dvd h.2.2.1, ⟨p.1, List.mem_map_of_mem hp, h.1, h.2.1⟩, h.2.2.2.1⟩

theorem roots_pairwise {s : State} (hs : s.Invariant) :
    s.roots.Pairwise fun p q => p.1.Disjoint q.1 :=
  (List.pairwise_map.mp hs.1.2).imp Or.inl

/-- Free leaves are listed by increasing offset, over all roots. -/
theorem free_pairwise {s : State} (hs : s.Invariant) : s.free.Pairwise Block.Before := by
  unfold State.free
  rw [List.pairwise_flatMap]
  refine ⟨fun p hp => free_sorted p.2 (hs.root hp).1 (hs.root hp).2, ?_⟩
  refine (List.pairwise_map.mp hs.1.2).imp_of_mem fun {p q} hp hq hpq a ha b hb => ?_
  have h1 := free_within p.2 (hs.root hp).1 (hs.root hp).2 a ha
  have h2 := free_within q.2 (hs.root hq).1 (hs.root hq).2 b hb
  exact Nat.le_trans h1.2.1 (Nat.le_trans hpq h2.1)

/-- Live blocks are pairwise disjoint. -/
theorem live_pairwise {s : State} (hs : s.Invariant) : s.live.Pairwise Block.Disjoint := by
  unfold State.live
  rw [List.pairwise_flatMap]
  refine ⟨fun p hp => live_disjoint p.2 (hs.root hp).1 (hs.root hp).2, ?_⟩
  refine (roots_pairwise hs).imp_of_mem fun {p q} hp hq hpq a ha b hb => ?_
  have h1 := live_within p.2 (hs.root hp).1 (hs.root hp).2 a ha
  have h2 := live_within q.2 (hs.root hq).1 (hs.root hq).2 b hb
  exact (Block.Disjoint.mono ⟨h2.1, h2.2.1⟩ (Block.Disjoint.mono ⟨h1.1, h1.2.1⟩ hpq).symm).symm

/-- A free leaf shares no byte with a live block. -/
theorem free_disjoint_live {s : State} (hs : s.Invariant) {a b : Block} (ha : a ∈ s.free)
    (hb : b ∈ s.live) : a.Disjoint b := by
  obtain ⟨p, hp, ha⟩ := mem_free.mp ha
  obtain ⟨q, hq, hb⟩ := mem_live.mp hb
  have h1 := free_within p.2 (hs.root hp).1 (hs.root hp).2 a ha
  have h2 := live_within q.2 (hs.root hq).1 (hs.root hq).2 b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  have hpw := List.pairwise_iff_getElem.mp (roots_pairwise hs)
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (Block.Disjoint.mono ⟨h2.1, h2.2.1⟩
      (Block.Disjoint.mono ⟨h1.1, h1.2.1⟩ (hpw i j hi hj h)).symm).symm
  · subst h
    exact (live_free_disjoint _ (hs.root hp).1 (hs.root hp).2 b hb a ha).symm
  · exact (Block.Disjoint.mono ⟨h2.1, h2.2.1⟩
      (Block.Disjoint.mono ⟨h1.1, h1.2.1⟩ (hpw j i hj hi h).symm).symm).symm

/-- Live and free bytes together are the bytes of the roots, always. -/
theorem bytes_conserved {s : State} (hs : s.Invariant) :
    bytes s.live + bytes s.free = bytes s.config.roots := by
  have key : ∀ rs : List (Block × Tree), (∀ p ∈ rs, p.2.WellFormed s.minOrder p.1.order) →
      bytes (State.live ⟨0, rs⟩) + bytes (State.free ⟨0, rs⟩) = bytes (rs.map (·.1)) := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro h
      have h1 := bytes_eq (base := p.1.offset) p.2 (h p (List.mem_cons_self ..))
      have h2 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
      simp only [State.live, State.free, List.flatMap_cons, List.map_cons, bytes_append,
        bytes_cons, Block.size] at h2 ⊢
      omega
  exact key s.roots hs.2

/-! ## Start and commit -/

theorem start_ok {c : Config} {s : State} (h : start c = .ok s) :
    c.Valid ∧ s = ⟨c.minOrder, c.roots.map (·, .free)⟩ := by
  unfold start at h
  split at h
  · rename_i hv; cases h; exact ⟨hv, rfl⟩
  · cases h

/-- A valid configuration starts, and the start state has the invariant, no
live block, and that configuration. -/
theorem start_spec {c : Config} {s : State} (h : start c = .ok s) :
    s.Invariant ∧ s.config = c ∧ s.live = [] := by
  obtain ⟨hv, rfl⟩ := start_ok h
  have hc : State.config ⟨c.minOrder, c.roots.map (·, .free)⟩ = c := by
    simp [State.config, Function.comp_def]
  refine ⟨⟨by rw [hc]; exact hv, fun p hp => ?_⟩, hc, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact (hv.1 r hr).2.1
  · simp [State.live, liveBlocks]

/-- What each step does to the live and free blocks. -/
def Step.Effect (s s' : State) : Step → Prop
  | .take b => s'.live.Perm (b :: s.live) ∧ s.free.Perm (b :: s'.free)
  | .split b => s.minOrder < b.order ∧ s'.live = s.live ∧
      ∃ rest, s.free.Perm (b :: rest) ∧ s'.free.Perm (b.lower :: b.upper :: rest)
  | .merge p => s.minOrder < p.order ∧ s'.live = s.live ∧
      ∃ rest, s.free.Perm (p.lower :: p.upper :: rest) ∧ s'.free.Perm (p :: rest)
  | .release b => s.live.Perm (b :: s'.live) ∧ s'.free.Perm (b :: s.free)

/-- An accepted step keeps the invariant and the configuration, and does
exactly what `Step.Effect` says. -/
theorem commit_spec {s s' : State} {step : Step} (hs : s.Invariant)
    (h : commit s step = .ok s') :
    s'.Invariant ∧ s'.config = s.config ∧ step.Effect s s' := by
  unfold commit at h
  split at h
  case h_2 => cases h
  rename_i roots hr
  cases h
  obtain ⟨v, v', hf, hm, hw, ⟨a, b, h1, h2⟩, ⟨c, d, h3, h4⟩⟩ :=
    updateRoots_context (m := s.minOrder) hr
  have hcfg : State.config { s with roots } = s.config := by simp [State.config, hm]
  have hv := hw hs.2
  have inv : v'.WellFormed s.minOrder step.target.order →
      State.Invariant { s with roots } := fun h => ⟨hcfg ▸ hs.1, hv.2 h⟩
  change s.live = _ at h1
  change s.free = _ at h3
  change State.live { s with roots } = _ at h2
  change State.free { s with roots } = _ at h4
  cases step with
  | take b =>
    cases v <;> simp [Step.apply] at hf
    subst hf
    refine ⟨inv hv.1, hcfg, ?_, ?_⟩
    · rw [h1, h2]; simp [liveBlocks, Step.target]
    · rw [h3, h4]; simp [freeBlocks, Step.target]
  | release b =>
    cases v <;> simp [Step.apply] at hf
    subst hf
    refine ⟨inv hv.1, hcfg, ?_, ?_⟩
    · rw [h1, h2]; simp [liveBlocks, Step.target]
    · rw [h3, h4]; simp [freeBlocks, Step.target]
  | split b =>
    cases v <;> simp [Step.apply] at hf
    obtain ⟨hlt, rfl⟩ := hf
    refine ⟨inv ⟨hlt, ?_, ?_⟩, hcfg, hlt, ?_, c ++ d, ?_, ?_⟩
    · simp only [WellFormed, Step.target]; omega
    · simp only [WellFormed, Step.target]; omega
    · rw [h1, h2]; simp [liveBlocks]
    · rw [h3]; simp [freeBlocks, Step.target]
    · rw [h4]
      simp only [freeBlocks, Step.target, Block.lower, Block.upper, List.append_assoc]
      exact List.perm_middle.trans (List.perm_middle.cons _)
  | merge p =>
    have hh : v = .node .free .free ∧ v' = .free := by
      unfold Step.apply at hf; split at hf <;> simp_all
    obtain ⟨rfl, rfl⟩ := hh
    obtain ⟨hlt, -, -⟩ := hv.1
    refine ⟨inv (Nat.le_of_lt hlt), hcfg, hlt, ?_, c ++ d, ?_, ?_⟩
    · rw [h1, h2]; simp [liveBlocks]
    · rw [h3]
      simp only [freeBlocks, Step.target, Block.lower, Block.upper, List.append_assoc]
      exact List.perm_middle.trans (List.perm_middle.cons _)
    · rw [h4]; simp [freeBlocks, Step.target]

theorem commit_isOk {s : State} {step : Step} :
    (∃ s', commit s step = .ok s') ↔
      (updateRoots step.target (step.apply s.minOrder) s.roots).isSome := by
  unfold commit
  split <;> rename_i h <;> simp [h]

/-- Release is accepted exactly for live blocks. -/
theorem release_accepts_iff {s : State} (hs : s.Invariant) (b : Block) :
    (∃ s', release s b = .ok s') ↔ b ∈ s.live := by
  constructor
  · rintro ⟨s', h⟩
    exact (commit_spec hs h).2.2.1.symm.subset (List.mem_cons_self ..)
  · intro hb
    obtain ⟨p, hp, hb⟩ := mem_live.mp hb
    exact commit_isOk.mpr (updateRoots_isSome hp
      (update_of_live rfl p.2 (hs.root hp).1 (hs.root hp).2 hb))

/-- A release that is not accepted is refused as `notLive`. -/
theorem release_refused {s : State} (hs : s.Invariant) {b : Block} (hb : b ∉ s.live) :
    release s b = .error .notLive := by
  have h := mt (release_accepts_iff hs b).mp hb
  unfold release commit at h ⊢
  split <;> simp_all

/-- A free leaf can be taken. -/
theorem take_step_accepts_iff {s : State} (hs : s.Invariant) (b : Block) :
    (∃ s', commit s (.take b) = .ok s') ↔ b ∈ s.free := by
  constructor
  · rintro ⟨s', h⟩
    exact (commit_spec hs h).2.2.2.symm.subset (List.mem_cons_self ..)
  · intro hb
    obtain ⟨p, hp, hb⟩ := mem_free.mp hb
    exact commit_isOk.mpr (updateRoots_isSome hp
      (update_of_free rfl p.2 (hs.root hp).1 (hs.root hp).2 hb))

/-- A split is accepted exactly for a free leaf above the smallest order. -/
theorem split_accepts_iff {s : State} (hs : s.Invariant) (b : Block) :
    (∃ s', commit s (.split b) = .ok s') ↔ b ∈ s.free ∧ s.minOrder < b.order := by
  constructor
  · rintro ⟨s', h⟩
    obtain ⟨hlt, -, rest, hp, -⟩ := (commit_spec hs h).2.2
    exact ⟨hp.symm.subset (List.mem_cons_self ..), hlt⟩
  · rintro ⟨hb, hlt⟩
    obtain ⟨p, hp, hb⟩ := mem_free.mp hb
    exact commit_isOk.mpr (updateRoots_isSome hp
      (update_of_free (by simp [Step.apply, hlt]) p.2 (hs.root hp).1 (hs.root hp).2 hb))

/-! ## The planner -/

theorem bestFit_some {k : Nat} : ∀ {bs : List Block} {b : Block}, bestFit k bs = some b →
    b ∈ bs ∧ k ≤ b.order ∧ ∀ c ∈ bs, k ≤ c.order → b.order ≤ c.order := by
  intro bs
  induction bs with
  | nil => intro b h; simp [bestFit] at h
  | cons a rest ih =>
    intro b h
    unfold bestFit at h
    split at h
    · rename_i c hc
      obtain ⟨h1, h2, h3⟩ := ih hc
      split at h
      · rename_i hh
        cases h
        refine ⟨List.mem_cons_self .., hh.1, fun d hd hk => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact Nat.le_refl _
        · exact Nat.le_trans hh.2 (h3 d hd hk)
      · rename_i hh
        cases h
        refine ⟨List.mem_cons_of_mem _ h1, h2, fun d hd hk => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · omega
        · exact h3 d hd hk
    · rename_i hn
      split at h
      · rename_i hh
        cases h
        refine ⟨List.mem_cons_self .., hh, fun d hd hk => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact Nat.le_refl _
        · exfalso
          clear ih hh
          induction rest with
          | nil => simp at hd
          | cons e rest ih =>
            unfold bestFit at hn
            split at hn
            · split at hn <;> cases hn
            · rename_i hn'
              split at hn
              · cases hn
              · rcases List.mem_cons.mp hd with rfl | hd
                · omega
                · exact ih hn' (List.mem_cons_of_mem _ hd) hd
      · cases h

theorem bestFit_none {k : Nat} : ∀ {bs : List Block}, bestFit k bs = none ↔
    ∀ c ∈ bs, ¬ k ≤ c.order := by
  intro bs
  induction bs with
  | nil => simp [bestFit]
  | cons a rest ih =>
    unfold bestFit
    split
    · rename_i c hc
      have h := bestFit_some hc
      constructor
      · intro h; split at h <;> cases h
      · intro h'; exact absurd h.2.1 (h' c (List.mem_cons_of_mem _ h.1))
    · rename_i hn
      have := ih.mp hn
      split
      · rename_i hk
        exact ⟨fun h => (nomatch h), fun h => absurd hk (h a (List.mem_cons_self ..))⟩
      · rename_i hk
        simp only [List.mem_cons, true_iff]
        rintro c (rfl | hc)
        · exact hk
        · exact this c hc

/-- Among blocks of the chosen order, the one listed first is chosen. -/
theorem bestFit_lowest {k : Nat} : ∀ {bs : List Block} {b : Block}, bs.Pairwise Block.Before →
    bestFit k bs = some b → ∀ c ∈ bs, c.order = b.order → b.offset ≤ c.offset := by
  intro bs
  induction bs with
  | nil => intro b _ h; simp [bestFit] at h
  | cons a rest ih =>
    intro b hp h c hc ho
    obtain ⟨ha, hp⟩ := List.pairwise_cons.mp hp
    have hk := (bestFit_some h).2.1
    unfold bestFit at h
    split at h
    · rename_i d hd
      split at h
      · cases h
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Nat.le_refl _
        · exact Nat.le_trans (Nat.le_add_right _ _) (ha c hc)
      · rename_i hh
        cases h
        rcases List.mem_cons.mp hc with rfl | hc
        · omega
        · exact ih hp hd c hc ho
    · split at h
      · cases h
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Nat.le_refl _
        · exact Nat.le_trans (Nat.le_add_right _ _) (ha c hc)
      · cases h

theorem State.region_some {s : State} (hs : s.Invariant) {k : Nat} {r : Block} {v : Tree}
    (h : s.region k = some (r, v)) :
    r.order = k ∧ v.isFree ∧ v.WellFormed s.minOrder k ∧ s.Available r := by
  obtain ⟨p, hp, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨hw, hd⟩ := hs.root hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := region_spec p.2 hw hd h
  refine ⟨h1, h3, h4, Nat.mod_eq_zero_of_dvd h2.2.2.1, ⟨p.1, List.mem_map_of_mem hp, h2.1, h2.2.1⟩,
    fun l hl => ?_⟩
  obtain ⟨q, hq, hl⟩ := mem_live.mp hl
  have h6 := live_within q.2 (hs.root hq).1 (hs.root hq).2 l hl
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  have hpw := List.pairwise_iff_getElem.mp (roots_pairwise hs)
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (Block.Disjoint.mono ⟨h6.1, h6.2.1⟩
      (Block.Disjoint.mono ⟨h2.1, h2.2.1⟩ (hpw i j hi hj h)).symm).symm
  · subst h; exact h5 l hl
  · exact (Block.Disjoint.mono ⟨h6.1, h6.2.1⟩
      (Block.Disjoint.mono ⟨h2.1, h2.2.1⟩ (hpw j i hj hi h).symm).symm).symm

theorem State.region_isSome {s : State} {k : Nat} {p : Block × Tree} (hp : p ∈ s.roots)
    (h : (p.2.region k p.1.offset p.1.order).isSome) : (s.region k).isSome := by
  unfold State.region
  rw [List.findSome?_isSome_iff]
  exact ⟨p, hp, h⟩

/-- With no free leaf of order `k` or more, the region found is the lowest free
aligned block of that order. -/
theorem State.region_lowest {s : State} (hs : s.Invariant) {b r : Block} {v : Tree}
    (hn : bestFit b.order s.free = none) (h : s.region b.order = some (r, v))
    (ha : s.Available b) : r.offset ≤ b.offset := by
  obtain ⟨hal, ⟨q, hq, hi⟩, hl⟩ := ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hw, hd⟩ := hs.root hp
  rcases available_found p.2 hw hd (Nat.dvd_of_mod_eq_zero hal) hi.1 hi.2
    (fun l h => hl l (mem_live.mpr ⟨p, hp, h⟩)) with ⟨f, hf, hk⟩ | ⟨r', v', hr', hle⟩
  · exact absurd hk (bestFit_none.mp hn f (mem_free.mpr ⟨p, hp, hf⟩))
  · obtain ⟨as, x, bs, hsplit, hx, has⟩ := List.findSome?_eq_some_iff.mp h
    have hxm : x ∈ s.roots := by rw [hsplit]; simp
    have hx' := (region_spec x.2 (hs.root hxm).1 (hs.root hxm).2 hx).2.1
    have hpw := List.pairwise_map.mp hs.1.2
    rw [hsplit] at hp hpw
    rcases List.mem_append.mp hp with hp | hp
    · have := has p hp
      dsimp only at this
      rw [hr'] at this
      cases this
    · rcases List.mem_cons.mp hp with rfl | hp
      · dsimp only at hx
        rw [hr'] at hx
        cases hx
        exact hle
      · have h1 := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 p hp
        have h2 := hi.1
        have := Nat.two_pow_pos r.order
        simp only [Block.Before, Block.stop, Block.size] at h1
        unfold Within at hx'
        omega

/-- What the planner looks for exists exactly when a free aligned block of
order `k` does. -/
theorem found_iff_available {s : State} (hs : s.Invariant) (k : Nat) :
    ((bestFit k s.free).isSome ∨ (s.region k).isSome) ↔
      ∃ b : Block, b.order = k ∧ s.Available b := by
  constructor
  · rintro (h | h)
    · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨h1, h2, -⟩ := bestFit_some hf
      obtain ⟨ha, ⟨r, hr, hi⟩, -⟩ := free_geometry hs h1
      have hle : (⟨f.offset, k⟩ : Block).Inside f := by
        refine ⟨Nat.le_refl _, ?_⟩
        have := Nat.pow_le_pow_right (n := 2) (by omega) h2
        simp only [Block.stop, Block.size]; omega
      refine ⟨⟨f.offset, k⟩, rfl, ?_, ⟨r, hr, hle.trans hi⟩, fun l hl =>
        Block.Disjoint.mono hle (free_disjoint_live hs h1 hl)⟩
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 h2)
        (Nat.dvd_of_mod_eq_zero ha))
    · obtain ⟨⟨r, v⟩, hv⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨h1, -, -, h4⟩ := State.region_some hs hv
      exact ⟨r, h1, h4⟩
  · rintro ⟨b, rfl, ha, ⟨r, hr, hi⟩, hl⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hw, hd⟩ := hs.root hp
    rcases available_found p.2 hw hd (Nat.dvd_of_mod_eq_zero ha) hi.1 hi.2
      (fun l h => hl l (mem_live.mpr ⟨p, hp, h⟩)) with ⟨f, hf, hk⟩ | h
    · left
      rw [Option.isSome_iff_ne_none]
      intro hn
      exact bestFit_none.mp hn f (mem_free.mpr ⟨p, hp, hf⟩) hk
    · obtain ⟨r, v, h, -⟩ := h
      exact Or.inr (State.region_isSome hp (by simp [h]))

/-- Number of merges left in the chosen region. -/
def State.mergesLeft (s : State) (k : Nat) : Nat :=
  match s.region k with
  | some (_, v) => v.nodes
  | none => 0

/-- Steps still needed before the final take. -/
def State.distance (s : State) (k : Nat) : Nat :=
  match bestFit k s.free with
  | some b => b.order - k
  | none => s.mergesLeft k

private theorem findSome_update {k : Nat} {p r : Block} {f : Tree → Option Tree} {v v' : Tree}
    {m : Nat} (hv : v.update p f r.offset k = some v') (hvf : v'.isFree)
    (hp : Within 0 r.offset k p) : ∀ {rs : List (Block × Tree)},
    (∀ q ∈ rs, q.2.WellFormed m q.1.order ∧ 2 ^ q.1.order ∣ q.1.offset) →
    rs.Pairwise (fun p q => p.1.Disjoint q.1) →
    (rs.findSome? fun (r, t) => t.region k r.offset r.order) = some (r, v) →
    ∃ rs', updateRoots p f rs = some rs' ∧
      (rs'.findSome? fun (r, t) => t.region k r.offset r.order) = some (r, v') := by
  intro rs
  induction rs with
  | nil => intro _ _ h; simp at h
  | cons q rest ih =>
    obtain ⟨b, t⟩ := q
    intro hw hpw h
    have hq := hw _ (List.mem_cons_self ..)
    rw [List.findSome?_cons] at h
    split at h
    · rename_i x hx
      cases h
      obtain ⟨t', h1, h2⟩ := region_update hv hvf hp t hq.1 hq.2 hx
      exact ⟨(b, t') :: rest, by simp [updateRoots, h1], by simp [h2]⟩
    · rename_i hx
      obtain ⟨rs', h1, h2⟩ := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq)) hpw.tail h
      have hnone : t.update p f b.offset b.order = none := by
        rcases hu : t.update p f b.offset b.order with _ | t'
        · rfl
        · exfalso
          have h3 := update_inside t hq.1 hu
          obtain ⟨q, hqm, hqr⟩ := List.exists_of_findSome?_eq_some h
          have hq' := hw q (List.mem_cons_of_mem _ hqm)
          obtain ⟨hrk, h4, -⟩ := region_spec q.2 hq'.1 hq'.2 hqr
          have h5 := (List.pairwise_cons.mp hpw).1 q hqm
          have := Nat.two_pow_pos p.order
          simp only [Block.Disjoint, Block.Inside, Block.stop, Block.size, Within] at h3 h4 h5 hp
          rw [hrk] at h4
          omega
      exact ⟨(b, t) :: rs', by simp [updateRoots, hnone, h1], by simp [hx, h2]⟩

/-- A planned step is accepted. A take is of the order asked for, and any other
step brings the take strictly closer. -/
theorem plan_progress {s : State} (hs : s.Invariant) {k : Nat} {step : Step}
    (h : plan s k = .ok step) : ∃ s', commit s step = .ok s' ∧
      ((∃ b, step = .take b ∧ b.order = k) ∨
        (s'.live = s.live ∧ s'.distance k < s.distance k ∧ ∀ b, step ≠ .take b)) := by
  unfold plan at h
  split at h
  · cases h
  · rename_i hk
    split at h
    · rename_i b hb
      obtain ⟨hmem, hkb, hmin⟩ := bestFit_some hb
      split at h
      · rename_i hbk
        cases h
        obtain ⟨s', hs'⟩ := (take_step_accepts_iff hs b).mpr hmem
        exact ⟨s', hs', Or.inl ⟨b, rfl, hbk⟩⟩
      · rename_i hbk
        cases h
        obtain ⟨s', hs'⟩ := (split_accepts_iff hs b).mpr ⟨hmem, by omega⟩
        obtain ⟨-, -, -, hlive, rest, -, hfree⟩ := commit_spec hs hs'
        refine ⟨s', hs', Or.inr ⟨hlive, ?_, fun _ h => by cases h⟩⟩
        have hlo : b.lower ∈ s'.free := hfree.symm.subset (List.mem_cons_self ..)
        have hlk : k ≤ b.lower.order := by simp only [Block.lower]; omega
        rcases hc : bestFit k s'.free with _ | c
        · exact absurd hlk (bestFit_none.mp hc _ hlo)
        · have h1 := bestFit_some hc
          have h2 := h1.2.2 _ hlo hlk
          simp only [Block.lower] at h2
          simp only [State.distance, hb, hc]; omega
    · rename_i hb
      split at h
      · rename_i p hp
        cases h
        obtain ⟨⟨r, v⟩, hr, hp⟩ := Option.bind_eq_some_iff.mp hp
        obtain ⟨hrk, hvf, hvw, ha⟩ := State.region_some hs hr
        have hnodes : 0 < v.nodes := by
          cases v with
          | node => simp [nodes]
          | live => simp [isFree] at hvf
          | free =>
            exfalso
            obtain ⟨q, hq, hqr⟩ := List.exists_of_findSome?_eq_some hr
            exact bestFit_none.mp hb r (mem_free.mpr ⟨q, hq, region_leaf _ hqr⟩) (by omega)
        subst hrk
        obtain ⟨p', v', h1, h2, h3, h4, h5⟩ := firstMerge_progress v hvw
          (Nat.dvd_of_mod_eq_zero ha.1) hvf hnodes
        have hpp : v.firstMerge r.offset r.order = some p := by assumption
        rw [hpp] at h1
        cases h1
        have hp0 : Within 0 r.offset r.order p :=
          ⟨h2.1, h2.2.1, h2.2.2.1, Nat.zero_le _, h2.2.2.2.2⟩
        obtain ⟨rs', hu, hr'⟩ := findSome_update h3 h4 hp0 (m := s.minOrder)
          (fun q hq => hs.root hq) (roots_pairwise hs) hr
        have hc : commit s (.merge p) = .ok { s with roots := rs' } := by
          unfold commit; rw [show (Step.merge p).target = p from rfl, hu]
        obtain ⟨-, -, -, hlive, rest, hf1, hf2⟩ := commit_spec hs hc
        refine ⟨_, hc, Or.inr ⟨hlive, ?_, fun _ h => by cases h⟩⟩
        have hd : s.distance r.order = v.nodes := by simp [State.distance, hb, State.mergesLeft, hr]
        rw [hd]
        unfold State.distance
        split
        · rename_i b hb'
          obtain ⟨g1, g2, -⟩ := bestFit_some hb'
          rcases List.mem_cons.mp (hf2.subset g1) with rfl | g1
          · have := h2.2.2.2.2; omega
          · exact absurd g2 (bestFit_none.mp hb b (hf1.symm.subset (by simp [g1])))
        · have hr'' : State.region { s with roots := rs' } r.order = some (r, v') := hr'
          simp only [State.mergesLeft, hr'']; omega
      · cases h

/-- Which block the planner works on. A take or a split uses the smallest free
leaf that is large enough, and the lowest among equals. A merge works inside the
lowest free aligned block of the order asked for. -/
theorem plan_lowest {s : State} (hs : s.Invariant) {k : Nat} {step : Step}
    (h : plan s k = .ok step) :
    match step with
    | .take b => b.order = k ∧ b ∈ s.free ∧ ∀ f ∈ s.free, f.order = k → b.offset ≤ f.offset
    | .split b => k < b.order ∧ b ∈ s.free ∧ ∀ f ∈ s.free, k ≤ f.order →
        b.order < f.order ∨ b.order = f.order ∧ b.offset ≤ f.offset
    | .merge p => ∃ r : Block, r.order = k ∧ s.Available r ∧ p.Inside r ∧
        ∀ b : Block, b.order = k → s.Available b → r.offset ≤ b.offset
    | .release _ => False := by
  unfold plan at h
  split at h
  · cases h
  · split at h
    · rename_i b hb
      obtain ⟨hmem, hkb, hmin⟩ := bestFit_some hb
      have hlow := bestFit_lowest (free_pairwise hs) hb
      split at h
      · rename_i hbk
        cases h
        exact ⟨hbk, hmem, fun f hf ho => hlow f hf (ho.trans hbk.symm)⟩
      · cases h
        refine ⟨by omega, hmem, fun f hf hk => ?_⟩
        rcases Nat.lt_or_eq_of_le (hmin f hf hk) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hlow f hf h.symm⟩
    · rename_i hb
      split at h
      · rename_i p hp
        cases h
        obtain ⟨⟨r, v⟩, hr, hpv⟩ := Option.bind_eq_some_iff.mp hp
        obtain ⟨hrk, hvf, hvw, ha⟩ := State.region_some hs hr
        subst hrk
        refine ⟨r, rfl, ha, ?_, fun b ho hb' => ?_⟩
        · have hnodes : 0 < v.nodes := by
            cases v with
            | node => simp [nodes]
            | live => simp [isFree] at hvf
            | free => simp [firstMerge] at hpv
          obtain ⟨p', v', h1, h2, -⟩ := firstMerge_progress v hvw
            (Nat.dvd_of_mod_eq_zero ha.1) hvf hnodes
          dsimp only at hpv
          rw [hpv] at h1
          cases h1
          exact ⟨h2.1, h2.2.1⟩
        · rw [← ho] at hb hr
          exact State.region_lowest hs hb hr hb'
      · cases h

/-- The planner refuses for one of two reasons, each true: the order is below
the smallest block, or no free aligned block of that order exists. -/
theorem plan_refuses_iff {s : State} (hs : s.Invariant) (k : Nat) (r : Refusal) :
    plan s k = .error r ↔
      (k < s.minOrder ∧ r = .badOrder) ∨
      (s.minOrder ≤ k ∧ (¬ ∃ b : Block, b.order = k ∧ s.Available b) ∧ r = .exhausted) := by
  rw [← found_iff_available hs k]
  unfold plan
  split
  · rename_i h
    simp only [Except.error.injEq]
    constructor
    · rintro rfl; exact Or.inl ⟨h, rfl⟩
    · rintro (⟨-, rfl⟩ | ⟨h', -⟩)
      · rfl
      · omega
  · rename_i h
    split
    · rename_i b hb; simp [hb]; omega
    · rename_i hb
      split
      · rename_i p hp
        obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.mp hp
        simp [hx]; omega
      · rename_i hp
        have hn : s.region k = none := by
          rcases hr : s.region k with _ | ⟨r', v⟩
          · rfl
          · exfalso
            obtain ⟨hrk, hvf, hvw, ha⟩ := State.region_some hs hr
            subst hrk
            rcases Nat.eq_zero_or_pos v.nodes with h0 | h0
            · cases v with
              | node => simp [nodes] at h0
              | live => simp [isFree] at hvf
              | free =>
                obtain ⟨q, hq, hqr⟩ := List.exists_of_findSome?_eq_some hr
                exact bestFit_none.mp hb r' (mem_free.mpr ⟨q, hq, region_leaf _ hqr⟩)
                  (Nat.le_refl _)
            · obtain ⟨p, -, h1, -⟩ := firstMerge_progress v hvw
                (Nat.dvd_of_mod_eq_zero ha.1) hvf h0
              rw [hr] at hp
              simp [h1] at hp
        simp only [Except.error.injEq, hb, hn, Option.isSome_none, Bool.false_eq_true, or_self,
          not_false_eq_true, true_and]
        constructor
        · rintro rfl; exact Or.inr ⟨by omega, rfl⟩
        · rintro (⟨h', -⟩ | ⟨-, rfl⟩)
          · omega
          · rfl

/-! ## The caller's loop -/

theorem Config.le_maxOrder {c : Config} {r : Block} (h : r ∈ c.roots) : r.order ≤ c.maxOrder := by
  unfold Config.maxOrder
  revert h
  induction c.roots with
  | nil => intro h; cases h
  | cons a rest ih =>
    intro h
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem Block.Inside.order_le {a b : Block} (h : a.Inside b) : a.order ≤ b.order := by
  refine (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp ?_
  simp only [Block.Inside, Block.stop, Block.size] at h; omega

theorem distance_lt {s : State} (hs : s.Invariant) (k : Nat) :
    s.distance k < s.config.stepBound k := by
  unfold State.distance Config.stepBound
  split
  · rename_i b hb
    obtain ⟨-, ⟨r, hr, hi⟩, -⟩ := free_geometry hs (bestFit_some hb).1
    have h1 := Config.le_maxOrder hr
    have h2 := Block.Inside.order_le hi
    omega
  · unfold State.mergesLeft
    split
    · rename_i r v hr
      have := nodes_lt v (State.region_some hs hr).2.2.1
      simp only [State.config]; omega
    · omega

/-- A planned order is never below the smallest block. -/
theorem plan_ok_min {s : State} (hs : s.Invariant) {k : Nat} {step : Step}
    (h : plan s k = .ok step) : s.minOrder ≤ k := by
  rcases Nat.lt_or_ge k s.minOrder with h' | h'
  · rw [(plan_refuses_iff hs k .badOrder).mpr (Or.inl ⟨h', rfl⟩)] at h; cases h
  · exact h'

/-- Splits and merges do not change what the planner refuses. -/
theorem plan_refusal_stable {s s' : State} (hs : s.Invariant) (hs' : s'.Invariant)
    (hcfg : s'.config = s.config) (hlive : s'.live = s.live) {k : Nat} {step : Step}
    (hp : plan s k = .ok step) (r : Refusal) : plan s' k ≠ .error r := by
  intro h
  have hmin := plan_ok_min hs hp
  have hm : s'.minOrder = s.minOrder := congrArg Config.minOrder hcfg
  rcases (plan_refuses_iff hs' k r).mp h with ⟨h, -⟩ | ⟨-, h, -⟩
  · omega
  · refine h (Classical.byContradiction fun hn => ?_)
    have hn' : ¬ ∃ b : Block, b.order = k ∧ s.Available b := by
      rintro ⟨b, hb, h1, h2, h3⟩
      exact hn ⟨b, hb, h1, hcfg ▸ h2, hlive ▸ h3⟩
    rw [(plan_refuses_iff hs k .exhausted).mpr (Or.inr ⟨hmin, hn', rfl⟩)] at hp
    cases hp

/-- Whatever the kernel answers, the loop ends, and each way of ending means
what it says. -/
theorem drive_spec {κ : Type} (call : κ → Step → κ × Bool) (k : Nat) :
    ∀ {fuel : Nat} {x : κ} {s : State}, s.Invariant → s.distance k < fuel →
    (drive call k fuel x s).state.Invariant ∧
    (drive call k fuel x s).state.config = s.config ∧
    (drive call k fuel x s).trace.length ≤ s.distance k + 1 ∧
    match (drive call k fuel x s).result with
    | .ok b => s.minOrder ≤ k ∧ b.order = k ∧
        (drive call k fuel x s).state.live.Perm (b :: s.live)
    | .error (.refused r) => plan s k = .error r ∧ (drive call k fuel x s).state = s
    | .error (.failed step) => (∃ y y', call y step = (y', false)) ∧
        (drive call k fuel x s).state.live = s.live
    | .error .unfinished => False := by
  intro fuel
  induction fuel with
  | zero => intro x s _ h; omega
  | succ fuel ih =>
    intro x s hs hd
    unfold drive
    rcases hp : plan s k with r | step
    · exact ⟨hs, rfl, Nat.zero_le _, rfl, rfl⟩
    · obtain ⟨s', hc, hstep⟩ := plan_progress hs hp
      have hmin := plan_ok_min hs hp
      obtain ⟨hs', hcfg, heff⟩ := commit_spec hs hc
      rcases hk : call x step with ⟨x', _ | _⟩
      · dsimp only; rw [hk]; exact ⟨hs, rfl, by simp, ⟨x, x', hk⟩, rfl⟩
      · simp only [hk, hc]
        rcases hstep with ⟨b, rfl, hb⟩ | ⟨hlive, hlt, hne⟩
        · exact ⟨hs', hcfg, by simp, hmin, hb, heff.1⟩
        · have hrec := ih (x := x') hs' (by omega)
          have hmin' : s'.minOrder = s.minOrder := congrArg Config.minOrder hcfg
          have key : ∀ d : Drive κ, d = drive call k fuel x' s' →
              d.state.Invariant ∧ d.state.config = s.config ∧
              (step :: d.trace).length ≤ s.distance k + 1 ∧
              match d.result with
              | .ok b => s.minOrder ≤ k ∧ b.order = k ∧ d.state.live.Perm (b :: s.live)
              | .error (.refused r) => plan s k = .error r ∧ d.state = s
              | .error (.failed step) => (∃ y y', call y step = (y', false)) ∧
                  d.state.live = s.live
              | .error .unfinished => False := by
            rintro d rfl
            obtain ⟨h1, h2, h3, h4⟩ := hrec
            refine ⟨h1, h2.trans hcfg, by simp only [List.length_cons]; omega, ?_⟩
            rw [hlive, hmin'] at h4
            split at h4
            · exact h4
            · exact absurd h4.1 (plan_refusal_stable hs hs' hcfg hlive hp _)
            · exact h4
            · exact h4
          cases step with
          | take b => exact absurd rfl (hne b)
          | split b => simpa [hp] using key _ rfl
          | merge b => simpa [hp] using key _ rfl
          | release b => simpa [hp] using key _ rfl

/-- The tree and the kernel stay in step. Let `R` relate a tree to a kernel
state. If every accepted call takes related states to related states, and every
refused call leaves the kernel related to the unchanged tree, then `R` holds
when the loop ends, however it ends. A caller instantiates `call` with a kernel
model and proves the two hypotheses, one call at a time. -/
theorem drive_simulates {κ : Type} (call : κ → Step → κ × Bool) (R : State → κ → Prop)
    (accepted : ∀ {s s' x x' step}, s.Invariant → R s x → commit s step = .ok s' →
      call x step = (x', true) → R s' x')
    (refused : ∀ {s x x' step}, s.Invariant → R s x → call x step = (x', false) → R s x')
    (k : Nat) : ∀ {fuel : Nat} {x : κ} {s : State}, s.Invariant → R s x →
    R (drive call k fuel x s).state (drive call k fuel x s).kernel := by
  intro fuel
  induction fuel with
  | zero => intro x s _ h; exact h
  | succ fuel ih =>
    intro x s hs h
    unfold drive
    rcases hp : plan s k with r | step
    · exact h
    · obtain ⟨s', hc, -⟩ := plan_progress hs hp
      rcases hk : call x step with ⟨x', _ | _⟩
      · simp only [hk]; exact refused hs h hk
      · have hR := accepted hs h hc hk
        have hrec := ih (commit_spec hs hc).1 hR
        simp only [hk, hc]
        cases step with
        | take b => exact hR
        | split b => exact hrec
        | merge b => exact hrec
        | release b => exact hrec

/-- The loop ends within the configuration's bound. If it takes a block, that is
the only change to the live blocks; otherwise the live blocks are as they
were. -/
theorem drive_finishes {κ : Type} (call : κ → Step → κ × Bool) (x : κ) {s : State}
    (hs : s.Invariant) (k : Nat) :
    let d := drive call k (s.config.stepBound k) x s
    d.trace.length ≤ s.config.stepBound k ∧ d.result ≠ .error .unfinished ∧
      (∀ b, d.result = .ok b → b.order = k ∧ d.state.live.Perm (b :: s.live)) ∧
      ∀ e, d.result = .error e → d.state.live = s.live := by
  have hd := distance_lt hs k
  obtain ⟨-, -, h3, h4⟩ := drive_spec call k (x := x) hs hd
  refine ⟨by omega, fun h => ?_, fun b h => ?_, fun e h => ?_⟩
  · rw [h] at h4; exact h4
  · rw [h] at h4; exact h4.2
  · rw [h] at h4
    cases e with
    | refused r => rw [h4.2]
    | failed step => exact h4.2
    | unfinished => exact h4.elim

/-- `take` never gives up early: it succeeds with a block of the order asked
for, or refuses for a true reason. -/
theorem take_spec {s : State} (hs : s.Invariant) (k : Nat) :
    match take s k with
    | .ok (b, s') => s.minOrder ≤ k ∧ b.order = k ∧ s.Available b ∧ s'.Invariant ∧
        s'.config = s.config ∧ s'.live.Perm (b :: s.live)
    | .error r => plan s k = .error r := by
  have h := drive_spec (fun _ _ => ((), true)) k (x := ()) hs (distance_lt hs k)
  unfold take
  revert h
  generalize drive (fun _ _ => ((), true)) k (s.config.stepBound k) () s = d
  intro ⟨h1, h2, _, h4⟩
  obtain ⟨st, _, tr, res⟩ := d
  rcases res with (r | step | _) | b
  · exact h4.1
  · simp at h4
  · exact h4.elim
  · obtain ⟨hk, hb, hp⟩ := h4
    refine ⟨hk, hb, ?_, h1, h2, hp⟩
    have hmem : b ∈ st.live := hp.symm.subset (List.mem_cons_self ..)
    obtain ⟨g1, g2, -⟩ := live_geometry h1 hmem
    have hpw := (hp.pairwise_iff Block.Disjoint.symm).mp (live_pairwise h1)
    exact ⟨g1, by rw [← h2]; exact g2, (List.pairwise_cons.mp hpw).1⟩

/-- `take` succeeds exactly when a free aligned block of that order exists. -/
theorem take_ok_iff {s : State} (hs : s.Invariant) (k : Nat) :
    (∃ b s', take s k = .ok (b, s')) ↔
      s.minOrder ≤ k ∧ ∃ b : Block, b.order = k ∧ s.Available b := by
  have h := take_spec hs k
  constructor
  · rintro ⟨b, s', e⟩
    rw [e] at h
    exact ⟨h.1, b, h.2.1, h.2.2.1⟩
  · rintro ⟨hk, hb⟩
    rcases e : take s k with r | ⟨b, s'⟩
    · rw [e] at h
      rcases (plan_refuses_iff hs k r).mp h with ⟨h, -⟩ | ⟨-, h, -⟩
      · omega
      · exact absurd hb h
    · exact ⟨b, s', rfl⟩

/-- Enough steps for a `drive` to finish are enough when there are more. -/
theorem drive_more {κ : Type} (call : κ → Step → κ × Bool) (k : Nat) :
    ∀ {n m : Nat} {x : κ} {s : State}, n ≤ m →
      (drive call k n x s).result ≠ .error .unfinished →
      drive call k m x s = drive call k n x s := by
  intro n
  induction n with
  | zero => intro m x s _ h; exact absurd rfl h
  | succ n ih =>
    intro m x s hm h
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    unfold drive at h ⊢
    rcases hp : plan s k with e | step
    · rfl
    simp only [hp] at h ⊢
    rcases hc : call x step with ⟨x', _ | _⟩
    · rfl
    simp only [hc] at h ⊢
    rcases ht : commit s step with e | s'
    · rfl
    simp only [ht] at h ⊢
    cases step <;> first
      | rfl
      | (simp only at h ⊢; rw [ih (by omega) h])

/-- One planned step brings `take` nearer to the block it was going to take. -/
theorem take_after {s s' : State} (hs : s.Invariant) {k : Nat}
    {step : Step} (hp : plan s k = .ok step)
    (hc : commit s step = .ok s') :
    match step with
    | .take b => take s k = .ok (b, s')
    | _ => take s' k = take s k := by
  have hcfg := (commit_spec hs hc).2.1
  have fin := (drive_finishes (fun _ _ => ((), true)) () hs k).2.1
  obtain ⟨f, hf⟩ : ∃ f, s.config.stepBound k = f + 1 := ⟨_, rfl⟩
  have key : drive (fun _ _ => ((), true)) k (f + 1) () s = match step with
      | .take b => ⟨s', (), [step], .ok b⟩
      | _ => let d := drive (fun _ _ => ((), true)) k f () s'
             { d with trace := step :: d.trace } := by
    rw [drive]; simp only [hp, hc]; cases step <;> rfl
  unfold take
  rw [hcfg, hf, key]
  rw [hf, key] at fin
  cases step <;> simp only at fin ⊢
  all_goals rw [drive_more _ k (Nat.le_succ f) fin]

end Cada.BlockTree

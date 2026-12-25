-- SPDX-License-Identifier: MIT
import Cada.Theorems.BlockTree

/-!
# Boot-time placement and the core's interface

`place` succeeds exactly when the demands fit by size, counted from the largest
order down, and that condition is necessary for *any* arrangement at all, so a
refusal means no arrangement exists. The last section states what a refused or
uncommitted call may change: nothing.
-/

namespace Cada

/-! ## Counting bytes -/

/-- Whether byte `x` is in `b`. -/
def Block.holds (b : Block) (x : Nat) : Bool := decide (b.offset ≤ x) && decide (x < b.stop)

/-- A range of `n` bytes that ends by `N` has `n` of the bytes below `N`. -/
theorem countP_interval (a n : Nat) : ∀ N, a + n ≤ N →
    (List.range N).countP (fun x => decide (a ≤ x) && decide (x < a + n)) = n := by
  intro N
  have low : ∀ M, (List.range M).countP (fun x => decide (a ≤ x) && decide (x < a + n)) =
      min M (a + n) - a := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [List.range_succ, List.countP_append, ih, List.countP_singleton]
      by_cases h1 : a ≤ M <;> by_cases h2 : M < a + n <;> simp [h1, h2] <;> omega
  intro h
  rw [low]; omega

/-- Counting two things that exclude each other. -/
theorem countP_or {p q : Nat → Bool} : ∀ l : List Nat,
    (∀ x ∈ l, ¬ (p x = true ∧ q x = true)) →
    l.countP (fun x => p x || q x) = l.countP p + l.countP q := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    have h1 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h2 := h a (List.mem_cons_self ..)
    simp only [List.countP_cons, h1]
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

/-- Pairwise disjoint blocks have as many bytes as they cover. -/
theorem bytes_eq_countP {N : Nat} : ∀ {bs : List Block}, bs.Pairwise Block.Disjoint →
    (∀ b ∈ bs, b.stop ≤ N) →
    bytes bs = (List.range N).countP fun x => bs.any (·.holds x) := by
  intro bs
  induction bs with
  | nil => intro _ _; simp
  | cons b rest ih =>
    intro hp hN
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    have hb := countP_interval b.offset b.size N (hN b (List.mem_cons_self ..))
    rw [bytes_cons, ih h2 fun c hc => hN c (List.mem_cons_of_mem _ hc)]
    simp only [List.any_cons]
    rw [countP_or]
    · congr 1; exact hb.symm
    · rintro x - ⟨hx, hy⟩
      obtain ⟨c, hc, hxc⟩ := List.any_eq_true.mp hy
      have := h1 c hc
      simp only [Block.holds, Bool.and_eq_true, decide_eq_true_eq] at hx hxc
      simp only [Block.Disjoint] at this
      omega

/-- Disjoint blocks inside disjoint blocks have no more bytes. -/
theorem bytes_le_of_inside {as bs : List Block} (ha : as.Pairwise Block.Disjoint)
    (hb : bs.Pairwise Block.Disjoint) (h : ∀ a ∈ as, ∃ b ∈ bs, a.Inside b) :
    bytes as ≤ bytes bs := by
  have bound : ∀ bs : List Block, ∃ N, ∀ b ∈ bs, b.stop ≤ N := by
    intro bs
    induction bs with
    | nil => exact ⟨0, by simp⟩
    | cons b rest ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨max N b.stop, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · omega
      · have := hN c hc; omega
  obtain ⟨N, hN⟩ := bound bs
  rw [bytes_eq_countP ha (N := N), bytes_eq_countP hb hN]
  · refine List.countP_mono_left fun x _ hx => ?_
    obtain ⟨a, hma, hxa⟩ := List.any_eq_true.mp hx
    obtain ⟨b, hmb, hi⟩ := h a hma
    refine List.any_eq_true.mpr ⟨b, hmb, ?_⟩
    simp only [Block.holds, Bool.and_eq_true, decide_eq_true_eq] at hxa ⊢
    exact ⟨Nat.le_trans hi.1 hxa.1, Nat.lt_of_lt_of_le hxa.2 hi.2⟩
  · intro a hma
    obtain ⟨b, hmb, hi⟩ := h a hma
    exact Nat.le_trans hi.2 (hN b hmb)

namespace BlockTree

/-- The demands fit by size: for every order `k`, what is asked for in blocks of
order at least `k` is no more than the roots of order at least `k` hold. -/
def Fits (c : Config) (demands : List Demand) : Prop :=
  ∀ k, demandBytes k demands ≤ c.rootBytes k

/-- Disjoint blocks inside the roots, of the demanded orders, can exist only if
the demands fit. Alignment is not even needed. -/
theorem fits_of_arrangement {c : Config} (hc : c.Valid) {demands : List Demand}
    {blocks : List Block} (ho : blocks.map (·.order) = demands.map (·.order))
    (hd : blocks.Pairwise Block.Disjoint) (hi : ∀ b ∈ blocks, ∃ r ∈ c.roots, b.Inside r) :
    Fits c demands := by
  intro k
  have key : demandBytes k demands = bytes (blocks.filter (k ≤ ·.order)) := by
    have h1 : demandBytes k demands =
        (((demands.map (·.order)).filter (k ≤ ·)).map (2 ^ ·)).sum := by
      simp [demandBytes, List.filter_map, Function.comp_def]
    rw [h1, ← ho]
    simp [bytes, List.filter_map, Function.comp_def, show Block.size = fun b => 2 ^ b.order from rfl]
  rw [key]
  refine bytes_le_of_inside (hd.filter _) ((hc.2.imp Or.inl).filter _) fun b hb => ?_
  obtain ⟨hb, hk⟩ := List.mem_filter.mp hb
  obtain ⟨r, hr, hbr⟩ := hi b hb
  have := Block.Inside.order_le hbr
  simp only [decide_eq_true_eq] at hk
  exact ⟨r, List.mem_filter.mpr ⟨hr, by simp only [decide_eq_true_eq]; omega⟩, hbr⟩

/-! ## Largest first never gets stuck -/

/-- If every live block has order at least `k` and the roots of order at least
`k` are not full, a block of order `k` is available. -/
theorem room_available {s : State} (hs : s.Invariant) {k : Nat} (hk : ∀ b ∈ s.live, k ≤ b.order)
    (hlt : bytes s.live < s.config.rootBytes k) : ∃ b : Block, b.order = k ∧ s.Available b := by
  have pick : ∀ rs : List (Block × Tree), bytes (State.live ⟨0, rs⟩) <
      bytes ((rs.map (·.1)).filter (k ≤ ·.order)) →
      ∃ p ∈ rs, k ≤ p.1.order ∧
        bytes (p.2.liveBlocks p.1.offset p.1.order) < 2 ^ p.1.order := by
    intro rs
    induction rs with
    | nil => intro h; simp at h
    | cons p rest ih =>
      intro h
      by_cases hp : k ≤ p.1.order ∧ bytes (p.2.liveBlocks p.1.offset p.1.order) < 2 ^ p.1.order
      · exact ⟨p, List.mem_cons_self .., hp⟩
      · have : bytes (State.live ⟨0, rest⟩) <
            bytes ((rest.map (·.1)).filter (k ≤ ·.order)) := by
          simp only [State.live, List.flatMap_cons, List.map_cons, bytes_append,
            List.filter_cons] at h ⊢
          split at h
          · rename_i hko
            simp only [decide_eq_true_eq] at hko
            simp only [bytes_cons, Block.size] at h
            have := Nat.le_of_not_lt fun h' => hp ⟨hko, h'⟩
            omega
          · omega
        obtain ⟨q, hq, h⟩ := ih this
        exact ⟨q, List.mem_cons_of_mem _ hq, h⟩
  obtain ⟨p, hp, hko, hb⟩ := pick s.roots hlt
  obtain ⟨hw, hd⟩ := hs.root hp
  refine (found_iff_available hs k).mp ?_
  rcases Tree.room p.2 hw hd hko (fun l hl => hk l (mem_live.mpr ⟨p, hp, hl⟩)) hb with
    ⟨f, hf, h⟩ | h
  · left
    rw [Option.isSome_iff_ne_none]
    exact fun hn => bestFit_none.mp hn f (mem_free.mpr ⟨p, hp, hf⟩) h
  · exact Or.inr (State.region_isSome hp h)

/-- What `takeAll` returns when it succeeds. -/
theorem takeAll_ok : ∀ {demands : List Demand} {s s' : State} {placed : List (Demand × Block)},
    s.Invariant → takeAll s demands = .ok (placed, s') →
    placed.map (·.1) = demands ∧ (∀ p ∈ placed, p.2.order = p.1.order ∧ s.minOrder ≤ p.1.order) ∧
      s'.Invariant ∧ s'.config = s.config ∧ s'.live.Perm (placed.map (·.2) ++ s.live) := by
  intro demands
  induction demands with
  | nil =>
    intro s s' placed hs h
    simp only [takeAll, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp, hs, rfl, by simp⟩
  | cons d rest ih =>
    intro s s' placed hs h
    have ht := take_spec hs d.order
    unfold takeAll at h
    split at h
    · cases h
    · rename_i b s₁ e
      rw [e] at ht
      obtain ⟨h1, h2, -, h3, h4, h5⟩ := ht
      split at h
      · cases h
      · rename_i placed' s₂ e'
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨g1, g2, g3, g4, g5⟩ := ih h3 e'
        have hm : s₁.minOrder = s.minOrder := congrArg Config.minOrder h4
        refine ⟨by simp [g1], fun p hp => ?_, g3, g4.trans h4, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨h2, h1⟩
          · rw [← hm]; exact g2 p hp
        · refine g5.trans ((List.Perm.append_left _ h5).trans ?_)
          simp

/-- Taking demands in decreasing order succeeds as long as they fit in what the
larger-or-equal blocks already taken have left. -/
theorem takeAll_succeeds : ∀ {demands : List Demand} {s : State}, s.Invariant →
    demands.Pairwise (fun a b => b.order ≤ a.order) →
    (∀ d ∈ demands, s.minOrder ≤ d.order) →
    (∀ b ∈ s.live, ∀ d ∈ demands, d.order ≤ b.order) →
    (∀ k, bytes (s.live.filter (k ≤ ·.order)) + demandBytes k demands ≤ s.config.rootBytes k) →
    ∃ r, takeAll s demands = .ok r := by
  intro demands
  induction demands with
  | nil => intro s _ _ _ _ _; exact ⟨_, rfl⟩
  | cons d rest ih =>
    intro s hs hsort hmin hfloor hfit
    obtain ⟨hd, hsort'⟩ := List.pairwise_cons.mp hsort
    have hfl : ∀ b ∈ s.live, d.order ≤ b.order := fun b hb => hfloor b hb d (List.mem_cons_self ..)
    have hroom : bytes s.live < s.config.rootBytes d.order := by
      have h := hfit d.order
      rw [List.filter_eq_self.mpr (by simpa using hfl)] at h
      simp only [demandBytes, List.filter_cons, Nat.le_refl, decide_true, ite_true, List.map_cons,
        List.sum_cons] at h
      have := Nat.two_pow_pos d.order
      omega
    obtain ⟨b, s₁, e⟩ := (take_ok_iff hs d.order).mpr
      ⟨hmin d (List.mem_cons_self ..), room_available hs hfl hroom⟩
    have ht := take_spec hs d.order
    rw [e] at ht
    obtain ⟨-, h2, -, h3, h4, h5⟩ := ht
    have hm : s₁.minOrder = s.minOrder := congrArg Config.minOrder h4
    obtain ⟨r, hr⟩ := ih h3 hsort'
      (fun x hx => hm ▸ hmin x (List.mem_cons_of_mem _ hx))
      (fun c hc x hx => by
        rcases List.mem_cons.mp (h5.subset hc) with rfl | hc
        · rw [h2]; exact hd x hx
        · exact hfloor c hc x (List.mem_cons_of_mem _ hx))
      (fun k => by
        have h := hfit k
        rw [h4, bytes_perm (h5.filter _)]
        simp only [demandBytes, List.filter_cons, h2] at h ⊢
        by_cases hk : k ≤ d.order
        · simp only [hk, decide_true, ite_true, List.map_cons, List.sum_cons, bytes_cons,
            Block.size, h2] at h ⊢
          omega
        · simpa only [hk, decide_false, Bool.false_eq_true, ite_false] using h)
    exact ⟨((d, b) :: r.1, r.2), by simp [takeAll, e, hr]⟩

theorem demandBytes_perm {k : Nat} {as bs : List Demand} (h : as.Perm bs) :
    demandBytes k as = demandBytes k bs := ((h.filter _).map _).sum_nat

/-- `place` succeeds exactly when no demand is below the smallest block and, for
every order `k`, the demand of order at least `k` fits in the roots of order at
least `k`. -/
theorem place_ok_iff {c : Config} (hc : c.Valid) (demands : List Demand) :
    (∃ r, place c demands = .ok r) ↔
      (∀ d ∈ demands, c.minOrder ≤ d.order) ∧ Fits c demands := by
  have hst : start c = .ok ⟨c.minOrder, c.roots.map (·, .free)⟩ := by simp [start, hc]
  obtain ⟨hinv, hcfg, hlive⟩ := start_spec hst
  have hperm := List.mergeSort_perm demands fun a b => decide (b.order ≤ a.order)
  unfold place
  rw [hst]
  constructor
  · rintro ⟨⟨placed, s'⟩, h⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := takeAll_ok hinv h
    rw [hlive, List.append_nil] at h5
    refine ⟨fun d hd => ?_, fun k => ?_⟩
    · have := hperm.symm.subset hd
      rw [← h1] at this
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
      exact (h2 p hp).2
    · rw [← demandBytes_perm hperm]
      refine fits_of_arrangement hc (blocks := placed.map (·.2)) ?_ ?_ ?_ k
      · rw [← h1]; simpa using fun a b hab => (h2 _ hab).1
      · exact (h5.pairwise_iff Block.Disjoint.symm).mp (live_pairwise h3)
      · intro b hb
        have := (live_geometry h3 (h5.symm.subset hb)).2.1
        rwa [h4, hcfg] at this
  · rintro ⟨h1, h2⟩
    refine takeAll_succeeds hinv ?_ (fun d hd => h1 d (hperm.subset hd)) (by simp [hlive]) ?_
    · have := List.pairwise_mergeSort (le := fun a b : Demand => decide (b.order ≤ a.order))
        (by simp only [decide_eq_true_eq]; omega) (by simp; omega) demands
      simpa using this
    · intro k
      rw [hlive, hcfg, demandBytes_perm hperm]
      simpa using h2 k

/-- What a successful `place` hands back: every demand once, each with a block
of its order, all of them live, disjoint and inside the roots. -/
theorem place_spec {c : Config} {demands : List Demand} {placed : List (Demand × Block)}
    {s : State} (h : place c demands = .ok (placed, s)) :
    (placed.map (·.1)).Perm demands ∧ (∀ p ∈ placed, p.2.order = p.1.order) ∧
      s.Invariant ∧ s.config = c ∧ s.live.Perm (placed.map (·.2)) := by
  unfold place at h
  split at h
  · cases h
  · rename_i s₀ hst
    obtain ⟨hinv, hcfg, hlive⟩ := start_spec hst
    obtain ⟨h1, h2, h3, h4, h5⟩ := takeAll_ok hinv h
    exact ⟨h1 ▸ List.mergeSort_perm .., fun p hp => (h2 p hp).1, h3, h4.trans hcfg,
      by simpa [hlive] using h5⟩

/-- `place` is optimal: if any arrangement of the demands exists, it finds
one. -/
theorem place_optimal {c : Config} (hc : c.Valid) {demands : List Demand} {blocks : List Block}
    (hmin : ∀ d ∈ demands, c.minOrder ≤ d.order)
    (ho : blocks.map (·.order) = demands.map (·.order)) (hd : blocks.Pairwise Block.Disjoint)
    (hi : ∀ b ∈ blocks, ∃ r ∈ c.roots, b.Inside r) : ∃ r, place c demands = .ok r :=
  (place_ok_iff hc demands).mpr ⟨hmin, fits_of_arrangement hc ho hd hi⟩

/-! ## The interface -/

/-- Only an accepted commit changes the state: planning, aborting and every
refusal leave it as it was. -/
theorem exec_unchanged (s : State) (req : Request) :
    (exec s req).1 = s ∨ ∃ step, req = .commit step ∧ (exec s req).2 = .done := by
  cases req with
  | plan k => left; rcases h : plan s k with r | step <;> simp [exec, h]
  | abort step => exact Or.inl rfl
  | planMerge => left; rcases h : nextMerge s with _ | p <;> simp [exec, h]
  | commit step =>
    unfold exec
    rcases h : commit s step with r | s'
    · left; simp [h]
    · right; exact ⟨step, rfl, by simp [h]⟩

/-- A refused call changes nothing. -/
theorem exec_refused {s : State} {req : Request} {r : Refusal} (h : (exec s req).2 = .refused r) :
    (exec s req).1 = s := by
  rcases exec_unchanged s req with h' | ⟨_, _, h'⟩
  · exact h'
  · rw [h] at h'; cases h'

/-- No call, valid or not, can break the invariant or alter the
configuration. -/
theorem exec_invariant {s : State} (hs : s.Invariant) (req : Request) :
    (exec s req).1.Invariant ∧ (exec s req).1.config = s.config := by
  cases req with
  | plan k => rcases h : plan s k with r | step <;> simpa [exec, h] using hs
  | abort step => exact ⟨hs, rfl⟩
  | planMerge => rcases h : nextMerge s with _ | p <;> simpa [exec, h] using hs
  | commit step =>
    unfold exec
    rcases h : commit s step with r | s'
    · simpa [h] using hs
    · have := commit_spec hs h
      simpa [h] using ⟨this.1, this.2.1⟩

end BlockTree
end Cada

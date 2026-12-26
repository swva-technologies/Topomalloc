-- SPDX-License-Identifier: MIT
import Cada.Spec.Cheapest
import Cada.Theorems.Admission

/-!
# The block that needs the fewest merges: theorems

* `stepAt_isOk_iff`: there is a step towards a block exactly when the block is available.
* `driveAt_spec`: whatever the kernel answers, the loop ends within the configuration's
  bound, and takes that block or changes nothing that is held.
* `driveAt_simulates`: the tree and the kernel stay in step.
* `cheapest_spec`: `cheapest` names an available block, or refuses for a true reason, and
  refuses exactly when `plan` does.
* `cheapest_drive`: `driveAt` takes that block with exactly the merges it said.
* `cheapest_least`: no steps, planned by anyone, make a block of that order free with fewer
  merges, unless something held is given back.
-/

namespace Cada.BlockTree

namespace Tree

/-! ## The block around another -/

/-- An aligned block of the order of the tree or less, inside it. -/
theorem half_of {base o : Nat} {b : Block} (hd : 2 ^ o ∣ base) (hb : Within 0 base o b)
    (hlt : b.order < o) :
    (b.offset < base + 2 ^ (o - 1) ∧ Within 0 base (o - 1) b) ∨
      (¬ b.offset < base + 2 ^ (o - 1) ∧ Within 0 (base + 2 ^ (o - 1)) (o - 1) b) := by
  have h2 := two_pow_pred (o := o) (by omega)
  have := Nat.two_pow_pos b.order
  unfold Within at *
  rcases aligned_in_half hd hb.2.2.1 hlt with h | h
  · exact .inl ⟨by omega, by omega, h, hb.2.2.1, by omega, by omega⟩
  · exact .inr ⟨by omega, h, by omega, hb.2.2.1, by omega, by omega⟩

theorem around_self (b : Block) (t : Tree) : t.around b b.offset b.order = (b, t) := by
  unfold around; rw [ite_eq_left rfl]

theorem around_order {b : Block} {base o : Nat} (t : Tree) (h : o = b.order) :
    t.around b base o = (⟨base, o⟩, t) := by
  unfold around; rw [ite_eq_left h]

theorem around_lower {b : Block} {base o : Nat} {l u : Tree} (h : o ≠ b.order)
    (hb : b.offset < base + 2 ^ (o - 1)) :
    (node l u).around b base o = l.around b base (o - 1) := by
  rw [around, ite_eq_right h]; simp [hb]

theorem around_upper {b : Block} {base o : Nat} {l u : Tree} (h : o ≠ b.order)
    (hb : ¬ b.offset < base + 2 ^ (o - 1)) :
    (node l u).around b base o = u.around b (base + 2 ^ (o - 1)) (o - 1) := by
  rw [around, ite_eq_right h]; simp [hb]

theorem around_free (b : Block) (base o : Nat) : free.around b base o = (⟨base, o⟩, free) := by
  unfold around; split <;> rfl

theorem around_live (b : Block) (base o : Nat) : live.around b base o = (⟨base, o⟩, live) := by
  unfold around; split <;> rfl

/-- The block around `b` contains it, is one of the tree, and is a leaf or `b` itself. The
live blocks of the tree are those inside it and others that share no byte with it. -/
theorem around_spec {m : Nat} {b : Block} (t : Tree) : ∀ {base o : Nat} {a : Block} {v : Tree},
    t.WellFormed m o → 2 ^ o ∣ base → Within 0 base o b → t.around b base o = (a, v) →
    Within 0 base o a ∧ Within 0 a.offset a.order b ∧ v.WellFormed m a.order ∧
      (a.order = b.order ∨ v = free ∨ v = live) ∧
      (∀ x ∈ v.liveBlocks a.offset a.order, x ∈ t.liveBlocks base o) ∧
      (∀ x ∈ v.freeBlocks a.offset a.order, x ∈ t.freeBlocks base o) ∧
      ∀ x ∈ t.liveBlocks base o, x ∈ v.liveBlocks a.offset a.order ∨ a.Disjoint x := by
  induction t with
  | free | live =>
    intro base o a v hw hd hb h
    simp only [around_free, around_live] at h
    cases h
    exact ⟨⟨Nat.le_refl _, Nat.le_refl _, hd, Nat.zero_le _, Nat.le_refl _⟩, hb, hw, by simp,
      fun _ h => h, fun _ h => h, fun _ h => .inl h⟩
  | node l u ihl ihu =>
    intro base o a v hw hd hb h
    by_cases ho : o = b.order
    · rw [around_order _ ho] at h
      cases h
      exact ⟨⟨Nat.le_refl _, Nat.le_refl _, hd, Nat.zero_le _, Nat.le_refl _⟩, hb, hw, .inl ho,
        fun _ h => h, fun _ h => h, fun _ h => .inl h⟩
    · obtain ⟨h0, hl, hu⟩ := hw
      have hdl := two_pow_dvd_pred hd
      have hdu := dvd_upper hd
      have weak : ∀ {b' : Nat} {x : Block}, Within m b' (o - 1) x → Within 0 b' (o - 1) x :=
        fun h => ⟨h.1, h.2.1, h.2.2.1, Nat.zero_le _, h.2.2.2.2⟩
      rcases half_of hd hb (by have := hb.2.2.2.2; omega) with ⟨hlt, hb'⟩ | ⟨hlt, hb'⟩
      · rw [around_lower ho hlt] at h
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ihl hl hdl hb' h
        refine ⟨h1.lower (by omega), h2, h3, h4,
          fun x hx => List.mem_append.mpr (.inl (h5 x hx)),
          fun x hx => List.mem_append.mpr (.inl (h6 x hx)), fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact h7 x hx
        · exact .inr (halves_disjoint h1 (weak (live_within u hu hdu x hx)))
      · rw [around_upper ho hlt] at h
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ihu hu hdu hb' h
        refine ⟨h1.upper (by omega), h2, h3, h4,
          fun x hx => List.mem_append.mpr (.inr (h5 x hx)),
          fun x hx => List.mem_append.mpr (.inr (h6 x hx)), fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact .inr (halves_disjoint (weak (live_within l hl hdl x hx)) h1).symm
        · exact h7 x hx

/-- What changes inside the block around `b` changes only there. -/
theorem around_update {m : Nat} {b p a : Block} {g : Tree → Option Tree} {v v' : Tree}
    (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o → 2 ^ o ∣ base → Within 0 base o b →
    t.around b base o = (a, v) → Within 0 a.offset a.order p →
    v.update p g a.offset a.order = some v' →
    ∃ t', t.update p g base o = some t' ∧ t'.around b base o = v'.around b a.offset a.order := by
  induction t with
  | free | live =>
    intro base o _ _ _ h _ hv
    simp only [around_free, around_live] at h
    cases h
    exact ⟨v', hv, rfl⟩
  | node l u ihl ihu =>
    intro base o ⟨h0, hl, hu⟩ hd hb h hp hv
    by_cases ho : o = b.order
    · rw [around_order _ ho] at h
      cases h
      exact ⟨v', hv, rfl⟩
    · have hlt := hb.2.2.2.2
      have inside : ∀ {x : Nat}, Within 0 x (o - 1) a → Within 0 x (o - 1) p := by
        intro x hx; unfold Within at hx hp ⊢; omega
      rcases half_of hd hb (by omega) with ⟨hlt, hb'⟩ | ⟨hlt, hb'⟩
      · rw [around_lower ho hlt] at h
        obtain ⟨l', h1, h2⟩ := ihl hl (two_pow_dvd_pred hd) hb' h hp hv
        refine ⟨node l' u, by rw [update_lower (by omega) (inside (around_spec l hl (two_pow_dvd_pred hd) hb' h).1), h1]; rfl, ?_⟩
        rw [around_lower ho hlt, h2]
      · rw [around_upper ho hlt] at h
        obtain ⟨u', h1, h2⟩ := ihu hu (dvd_upper hd) hb' h hp hv
        refine ⟨node l u', by rw [update_upper (inside (around_spec u hu (dvd_upper hd) hb' h).1), h1]; rfl, ?_⟩
        rw [around_upper ho hlt, h2]

/-- A free block that contains `b` is the one around it. -/
theorem around_of_free {m : Nat} {b f : Block} (t : Tree) : ∀ {base o : Nat},
    t.WellFormed m o → 2 ^ o ∣ base → Within 0 base o b → f ∈ t.freeBlocks base o →
    Within 0 f.offset f.order b → t.around b base o = (f, free) := by
  induction t with
  | live => intro base o _ _ _ h; simp [freeBlocks] at h
  | free => intro base o _ _ _ h _; rw [around_free]; simp [freeBlocks] at h; rw [h]
  | node l u ihl ihu =>
    intro base o ⟨h0, hl, hu⟩ hd hb h hf
    have hdl := two_pow_dvd_pred hd
    have hdu := dvd_upper hd
    have hs := Nat.two_pow_pos b.order
    have ho : b.order < o := by
      have := hf.2.2.2.2
      rcases List.mem_append.mp h with h | h
      · have := (free_within l hl hdl f h).2.2.2.2; omega
      · have := (free_within u hu hdu f h).2.2.2.2; omega
    rcases half_of hd hb ho with ⟨hlt, hb'⟩ | ⟨hlt, hb'⟩ <;>
      rcases List.mem_append.mp h with h | h
    · rw [around_lower (by omega) hlt]; exact ihl hl hdl hb' h hf
    · have := (free_within u hu hdu f h).1; have := hf.1; omega
    · have := (free_within l hl hdl f h).2.1; have := hf.2.1; omega
    · rw [around_upper (by omega) hlt]; exact ihu hu hdu hb' h hf

/-! ## Every region that could be made free -/

theorem freeable_iff {m k : Nat} {p : Block} {n : Nat} (t : Tree) : ∀ {base o : Nat},
    t.WellFormed m o → 2 ^ o ∣ base → ((p, n) ∈ t.freeable k base o ↔
      p.order = k ∧ Within 0 base o p ∧
        ∃ v, t.around p base o = (p, v) ∧ v.isFree ∧ v.nodes = n) := by
  have top : ∀ (t : Tree) {base o : Nat}, o = k → 2 ^ o ∣ base →
      ((p, n) ∈ t.freeable k base o ↔ p.order = k ∧ Within 0 base o p ∧
        ∃ v, t.around p base o = (p, v) ∧ v.isFree ∧ v.nodes = n) := by
    intro t base o ho hd
    unfold freeable
    rw [ite_eq_left ho]
    constructor
    · intro h
      split at h
      · rename_i hf
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨ho, ⟨Nat.le_refl _, Nat.le_refl _, hd, Nat.zero_le _, Nat.le_refl _⟩, t,
          around_order _ rfl, hf, rfl⟩
      · cases h
    · rintro ⟨h1, h2, v, h3, h4, rfl⟩
      rw [around_order _ (by omega)] at h3
      cases h3
      rw [ite_eq_left h4]; exact List.mem_singleton.mpr rfl
  induction t with
  | free | live =>
    intro base o hw hd
    by_cases ho : o = k
    · exact top _ ho hd
    · unfold freeable
      rw [ite_eq_right ho]
      constructor
      · intro h; cases h
      · rintro ⟨h1, h2, v, h3, -⟩
        simp only [around_free, around_live, Prod.mk.injEq] at h3
        rw [← h3.1] at h1; exact absurd h1 ho
  | node l u ihl ihu =>
    intro base o hw hd
    by_cases ho : o = k
    · exact top _ ho hd
    · obtain ⟨h0, hl, hu⟩ := hw
      have hdl := two_pow_dvd_pred hd
      have hdu := dvd_upper hd
      have hs := Nat.two_pow_pos p.order
      unfold freeable
      rw [ite_eq_right ho]
      simp only [List.mem_append]
      rw [ihl hl hdl, ihu hu hdu]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · refine ⟨h1, h2.lower (by omega), ?_⟩
          rw [around_lower (by omega) (by have := h2.2.1; omega)]; exact h3
        · refine ⟨h1, h2.upper (by omega), ?_⟩
          rw [around_upper (by omega) (by have := h2.1; omega)]; exact h3
      · rintro ⟨h1, h2, h3⟩
        rcases half_of hd h2 (by have := h2.2.2.2.2; omega) with ⟨hlt, hb'⟩ | ⟨hlt, hb'⟩
        · rw [around_lower (by omega) hlt] at h3; exact .inl ⟨h1, hb', h3⟩
        · rw [around_upper (by omega) hlt] at h3; exact .inr ⟨h1, hb', h3⟩

theorem nodes_pos {t : Tree} (hf : t.isFree = true) (h : t ≠ free) : 0 < t.nodes := by
  cases t with
  | free => exact absurd rfl h
  | live => simp [isFree] at hf
  | node l u => simp [nodes]

/-! ## No step frees a block faster -/

/-- What the block around `b` is divided into, however it is reached. -/
theorem around_nodes_le {b : Block} (t : Tree) : ∀ {base o : Nat},
    (t.around b base o).2.nodes ≤ t.nodes := by
  induction t with
  | free | live => intro base o; simp [around_free, around_live]
  | node l u ihl ihu =>
    intro base o
    unfold around
    split
    · exact Nat.le_refl _
    · dsimp only
      simp only [nodes]
      split
      · exact Nat.le_trans ihl (by omega)
      · exact Nat.le_trans ihu (by omega)

/-- Changing a subtree with at most `d` divided blocks takes away at most `d` from any
block. -/
theorem around_nodes_update {b p : Block} {g : Tree → Option Tree} {d : Nat}
    (hg : ∀ v v', g v = some v' → v.nodes ≤ d) (t : Tree) : ∀ {base o : Nat} {t' : Tree},
    t.update p g base o = some t' →
    t.nodes ≤ t'.nodes + d ∧
      (t.around b base o).2.nodes ≤ (t'.around b base o).2.nodes + d := by
  have top : ∀ (t : Tree) {base o : Nat} {t' : Tree}, g t = some t' →
      t.nodes ≤ t'.nodes + d ∧
        (t.around b base o).2.nodes ≤ (t'.around b base o).2.nodes + d := by
    intro t base o t' h
    have h1 := hg _ _ h
    have h2 := t.around_nodes_le (b := b) (base := base) (o := o)
    omega
  induction t with
  | free | live =>
    intro base o t' h
    unfold update at h
    split at h
    · exact top _ h
    · cases h
  | node l u ihl ihu =>
    intro base o t' h
    unfold update at h
    split at h
    · exact top _ h
    · dsimp only at h
      split at h
      · obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨h1, h2⟩ := ihl hl'
        refine ⟨by simp only [nodes]; omega, ?_⟩
        by_cases ho : o = b.order
        · rw [around_order _ ho, around_order _ ho]; simp only [nodes]; omega
        · by_cases hb : b.offset < base + 2 ^ (o - 1)
          · rw [around_lower ho hb, around_lower ho hb]; exact h2
          · rw [around_upper ho hb, around_upper ho hb]; omega
      · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨h1, h2⟩ := ihu hu'
        refine ⟨by simp only [nodes]; omega, ?_⟩
        by_cases ho : o = b.order
        · rw [around_order _ ho, around_order _ ho]; simp only [nodes]; omega
        · by_cases hb : b.offset < base + 2 ^ (o - 1)
          · rw [around_lower ho hb, around_lower ho hb]; omega
          · rw [around_upper ho hb, around_upper ho hb]; exact h2

end Tree

open Tree

/-! ## Over the roots -/

theorem State.around_eq {s : State} (hs : s.Invariant) {b : Block} {p : Block × Tree}
    (hp : p ∈ s.roots) (hb : b.Inside p.1) :
    s.around b = some (p.2.around b p.1.offset p.1.order) := by
  have key : ∀ (rs : List (Block × Tree)), rs.Pairwise (fun p q => p.1.Disjoint q.1) → p ∈ rs →
      (rs.findSome? fun (r, t) =>
        if b.Inside r then some (t.around b r.offset r.order) else none) =
        some (p.2.around b p.1.offset p.1.order) := by
    intro rs hw hp
    induction rs with
    | nil => cases hp
    | cons q rest ih =>
      rw [List.findSome?_cons]
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [hb]
      · have hq : ¬ b.Inside q.1 := by
          intro hq
          have := (List.pairwise_cons.mp hw).1 p hp
          have := b.size_pos
          simp only [Block.Disjoint, Block.Inside, Block.stop] at *; omega
        simp only [hq, ite_false]
        exact ih (List.pairwise_cons.mp hw).2 hp
  exact key _ (roots_pairwise hs) hp

theorem State.around_some {s : State} {b : Block} {x : Block × Tree} (h : s.around b = some x) :
    ∃ p ∈ s.roots, b.Inside p.1 ∧ p.2.around b p.1.offset p.1.order = x := by
  obtain ⟨p, hp, h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  split at h
  · rename_i hb; cases h; exact ⟨p, hp, hb, rfl⟩
  · cases h

theorem within_of_inside {b r : Block} (hb : b.Aligned) (h : b.Inside r) :
    Within 0 r.offset r.order b :=
  ⟨h.1, h.2, Nat.dvd_of_mod_eq_zero hb, Nat.zero_le _, Block.Inside.order_le h⟩

/-- A step in one root is a step of the whole state. -/
theorem updateRoots_mem {target : Block} {f : Tree → Option Tree} {m : Nat} {p : Block × Tree}
    {t' : Tree} (hi : target.Inside p.1) (ht : p.2.update target f p.1.offset p.1.order = some t') :
    ∀ {rs : List (Block × Tree)}, (∀ q ∈ rs, q.2.WellFormed m q.1.order) →
    rs.Pairwise (fun p q => p.1.Disjoint q.1) → p ∈ rs →
    ∃ rs', updateRoots target f rs = some rs' ∧ (p.1, t') ∈ rs' := by
  intro rs
  induction rs with
  | nil => intro _ _ h; cases h
  | cons q rest ih =>
    intro hw hd hp
    unfold updateRoots
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [ht]; exact ⟨_, rfl, List.mem_cons_self ..⟩
    · split
      · rename_i t₁ h₁
        have h2 := update_inside q.2 (hw q (List.mem_cons_self ..)) h₁
        have := (List.pairwise_cons.mp hd).1 p hp
        have := target.size_pos
        simp only [Block.Disjoint, Block.Inside, Block.stop, Block.size] at *; omega
      · obtain ⟨rs', h1, h2⟩ := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
          (List.pairwise_cons.mp hd).2 hp
        exact ⟨_, by rw [h1]; rfl, List.mem_cons_of_mem _ h2⟩

/-- What a step inside the block around `b` does to that block. -/
theorem commit_around {s : State} (hs : s.Invariant) {b a : Block} {v v' : Tree} {step : Step}
    (hb : b.Aligned) (ha : s.around b = some (a, v)) (hp : Within 0 a.offset a.order step.target)
    (hv : v.update step.target (step.apply s.minOrder) a.offset a.order = some v') :
    ∃ s', commit s step = .ok s' ∧ s'.around b = some (v'.around b a.offset a.order) := by
  obtain ⟨p, hp', hi, hx⟩ := State.around_some ha
  obtain ⟨hw, hd⟩ := hs.root hp'
  have hbw := within_of_inside hb hi
  obtain ⟨h1, -⟩ := around_spec p.2 hw hd hbw hx
  obtain ⟨t', h2, h3⟩ := around_update p.2 hw hd hbw hx hp hv
  have hin : step.target.Inside p.1 := by
    unfold Within at h1 hp
    simp only [Block.Inside, Block.stop, Block.size]; omega
  obtain ⟨rs', h4, h5⟩ := updateRoots_mem hin h2 (m := s.minOrder) hs.2 (roots_pairwise hs) hp'
  have hc : commit s step = .ok { s with roots := rs' } := by unfold commit; rw [h4]
  exact ⟨_, hc, by rw [State.around_eq (commit_spec hs hc).1 (p := (p.1, t')) h5 hi, h3]⟩

/-! ## One step -/

/-- The steps left before `b` can be taken. -/
def State.stepsAt (s : State) (b : Block) : Nat :=
  match s.around b with
  | some (a, t) => a.order - b.order + t.nodes
  | none => 0

theorem stepAt_error {s : State} {b : Block} {r : Refusal} (h : stepAt s b = .error r) :
    r = .notFree := by
  unfold stepAt at h
  repeat' split at h
  all_goals cases h
  all_goals rfl

/-- There is a step towards `b` exactly when `b` is available, and no smaller than the
smallest block. -/
theorem stepAt_isOk_iff {s : State} (hs : s.Invariant) (b : Block) :
    (∃ step, stepAt s b = .ok step) ↔ s.Available b ∧ s.minOrder ≤ b.order := by
  constructor
  · rintro ⟨step, h⟩
    unfold stepAt at h
    split at h
    · rename_i hc
      cases hx : s.around b with
      | none => rw [hx] at h; cases h
      | some x =>
        obtain ⟨a, v⟩ := x
        have hf : v.isFree = true := by
          rw [hx] at h
          cases v with
          | free => rfl
          | live => simp [isFree] at h
          | node l u =>
            dsimp only at h
            split at h
            · assumption
            · cases h
        obtain ⟨p, hp, hi, he⟩ := State.around_some hx
        obtain ⟨hw, hd⟩ := hs.root hp
        obtain ⟨h1, h2, -, -, -, -, h7⟩ := around_spec p.2 hw hd (within_of_inside hc.1 hi) he
        have hba : b.Inside a := ⟨h2.1, h2.2.1⟩
        refine ⟨⟨hc.1, ⟨p.1, List.mem_map_of_mem hp, hi⟩, fun l hl => ?_⟩, hc.2⟩
        obtain ⟨q, hq, hl⟩ := mem_live.mp hl
        by_cases hqp : p = q
        · subst hqp
          rcases h7 l hl with h | h
          · rw [(isFree_iff v _ _).mp hf] at h; cases h
          · exact h.mono hba
        · have hl' := live_within q.2 (hs.root hq).1 (hs.root hq).2 l hl
          exact (disjoint_of_roots hs hp hq hi ⟨hl'.1, hl'.2.1⟩).resolve_left hqp
    · cases h
  · rintro ⟨⟨h1, ⟨r, hr, hi⟩, h3⟩, hm⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hw, hd⟩ := hs.root hp
    have hx := State.around_eq hs hp hi
    rcases hv : p.2.around b p.1.offset p.1.order with ⟨a, v⟩
    rw [hv] at hx
    obtain ⟨g1, g2, g3, g4, g5, -⟩ := around_spec p.2 hw hd (within_of_inside h1 hi) hv
    have clear : ∀ x ∈ v.liveBlocks a.offset a.order, b.Disjoint x :=
      fun x hx => h3 x (mem_live.mpr ⟨p, hp, g5 x hx⟩)
    have hs0 := b.size_pos
    unfold stepAt
    rw [ite_eq_left ⟨h1, hm⟩, hx]
    cases v with
    | free => exact ⟨_, rfl⟩
    | live =>
      have := clear a (by simp [liveBlocks])
      simp only [Within, Block.Disjoint, Block.stop, Block.size] at *; omega
    | node l u =>
      have hf : (node l u).isFree = true := by
        rw [isFree_iff _ a.offset a.order, List.eq_nil_iff_forall_not_mem]
        intro x hx
        have h4 := clear x hx
        have h5 := live_within _ g3 g1.2.2.1 x hx
        have h6 : a.order = b.order := by simpa using g4
        have := x.size_pos
        simp only [Within, h6] at g2 h5
        simp only [Within, Block.Disjoint, Block.stop, Block.size] at *; omega
      obtain ⟨q, _, h, -⟩ := firstMerge_progress _ g3 g1.2.2.1 hf (by simp [nodes])
      simp only [hf, h, ite_true]
      exact ⟨_, rfl⟩

/-- A step towards `b` is accepted. It takes `b`, or it changes nothing that is held and
leaves one step less. A merge leaves one merge less, and a split is only made when there is
nothing to merge. -/
theorem stepAt_progress {s : State} (hs : s.Invariant) {b : Block} {step : Step}
    (h : stepAt s b = .ok step) : ∃ s', commit s step = .ok s' ∧
      ((step = .take b ∧ s.mergesAt b = 0 ∧ s.stepsAt b = 0) ∨
        ((step.isMerge = true ∨ ∃ a, step = .split a) ∧ s'.live = s.live ∧
          s'.stepsAt b + 1 = s.stepsAt b ∧ s.mergesAt b = s'.mergesAt b + merges [step])) := by
  unfold stepAt at h
  split at h
  case isFalse => cases h
  rename_i hc
  cases hx : s.around b with
  | none => rw [hx] at h; cases h
  | some x =>
    obtain ⟨a, v⟩ := x
    rw [hx] at h
    obtain ⟨p, hp, hi, he⟩ := State.around_some hx
    obtain ⟨hw, hd⟩ := hs.root hp
    obtain ⟨g1, g2, g3, g4, -⟩ := around_spec p.2 hw hd (within_of_inside hc.1 hi) he
    have self : Within 0 a.offset a.order a :=
      ⟨Nat.le_refl _, Nat.le_refl _, g1.2.2.1, Nat.zero_le _, Nat.le_refl _⟩
    by_cases hv : v = free
    · subst hv
      simp only [Except.ok.injEq] at h
      split at h
      · rename_i ho
        subst h
        have hab : a = b := by
          unfold Within at g2
          cases a; cases b; simp only at *; subst ho; congr; omega
        subst hab
        obtain ⟨s', h1, -⟩ := commit_around (step := .take a) (v' := live) hs hc.1 hx self
          (by simp [update, Step.target, Step.apply])
        exact ⟨s', h1, .inl ⟨rfl, by simp [State.mergesAt, hx, nodes],
          by simp [State.stepsAt, hx, nodes]⟩⟩
      · rename_i ho
        subst h
        have hlt : b.order < a.order := by have := g2.2.2.2.2; omega
        obtain ⟨s', h1, h2⟩ := commit_around (step := .split a) (v' := node free free) hs hc.1 hx
          self (by simp only [update, Step.target, Step.apply, and_self, ite_true]; simp; omega)
        have h3 : ∃ c, s'.around b = some (c, free) ∧ c.order = a.order - 1 := by
          rcases half_of g1.2.2.1 g2 hlt with ⟨hl, -⟩ | ⟨hl, -⟩
          · rw [around_lower (by omega) hl, around_free] at h2; exact ⟨_, h2, rfl⟩
          · rw [around_upper (by omega) hl, around_free] at h2; exact ⟨_, h2, rfl⟩
        obtain ⟨c, h3, h4⟩ := h3
        refine ⟨s', h1, .inr ⟨.inr ⟨a, rfl⟩, (commit_spec hs h1).2.2.2.1, ?_, ?_⟩⟩
        · simp only [State.stepsAt, hx, h3, nodes, h4]; omega
        · simp [State.mergesAt, hx, h3, nodes, merges, Step.isMerge]
    · have h : (if v.isFree then match v.firstMerge a.offset a.order with
          | some p => .ok (.merge p)
          | none => .error .notFree else .error .notFree : Except Refusal Step) = .ok step := by
        cases v with
        | free => exact absurd rfl hv
        | live => exact h
        | node l u => exact h
      split at h
      case isFalse => cases h
      rename_i hf
      have ho : a.order = b.order := by
        rcases g4 with h | h | h
        · exact h
        · exact absurd h hv
        · subst h; simp [isFree] at hf
      obtain ⟨q, v', h1, h2, h3, h4, h5⟩ := firstMerge_progress v g3 g1.2.2.1 hf (nodes_pos hf hv)
      rw [h1] at h
      cases h
      obtain ⟨s', h6, h7⟩ := commit_around (step := .merge q) hs hc.1 hx
        ⟨h2.1, h2.2.1, h2.2.2.1, Nat.zero_le _, h2.2.2.2.2⟩ h3
      rw [around_order _ ho] at h7
      refine ⟨s', h6, .inr ⟨.inl rfl, (commit_spec hs h6).2.2.2.1, ?_, ?_⟩⟩
      · simp only [State.stepsAt, hx, h7]; omega
      · simp only [State.mergesAt, hx, h7, merges, Step.isMerge, List.countP_cons,
          List.countP_nil]; simp; omega

theorem available_congr {s s' : State} (hc : s'.config = s.config) (hl : s'.live = s.live)
    (b : Block) : s'.Available b ↔ s.Available b := by
  simp only [State.Available, hc, hl]

/-- The steps towards `b`, with the last one, are within the configuration's bound. -/
theorem stepsAt_lt {s : State} (hs : s.Invariant) {b : Block} (hb : b.Aligned) :
    s.stepsAt b < s.config.stepBound b.order := by
  unfold State.stepsAt Config.stepBound
  cases hx : s.around b with
  | none => exact Nat.succ_pos _
  | some x =>
    obtain ⟨a, v⟩ := x
    obtain ⟨p, hp, hi, he⟩ := State.around_some hx
    obtain ⟨hw, hd⟩ := hs.root hp
    obtain ⟨g1, g2, g3, g4, -⟩ := around_spec p.2 hw hd (within_of_inside hb hi) he
    have h1 : p.1.order ≤ s.config.maxOrder := Config.le_maxOrder (List.mem_map_of_mem hp)
    have h2 := g1.2.2.2.2
    have h3 := nodes_lt v g3
    show a.order - b.order + v.nodes < _
    rcases g4 with h | rfl | rfl
    · rw [h] at h3 ⊢
      simp only [State.config]; omega
    · simp only [nodes]; omega
    · simp only [nodes]; omega

/-! ## The loop -/

/-- Whatever the kernel answers, the loop for one block ends. If it takes a block it is `b`,
with exactly the merges that `mergesAt` says, and if not, nothing that is held changed. -/
theorem driveAt_spec {κ : Type} (call : κ → Step → κ × Bool) (b : Block) :
    ∀ {fuel : Nat} {x : κ} {s : State}, s.Invariant → s.stepsAt b < fuel →
    (driveAt call b fuel x s).state.Invariant ∧
    (driveAt call b fuel x s).state.config = s.config ∧
    (driveAt call b fuel x s).trace.length ≤ s.stepsAt b + 1 ∧
    merges (driveAt call b fuel x s).trace ≤ s.mergesAt b ∧
    match (driveAt call b fuel x s).result with
    | .ok c => c = b ∧ s.Available b ∧
        (driveAt call b fuel x s).state.live.Perm (b :: s.live) ∧
        merges (driveAt call b fuel x s).trace = s.mergesAt b
    | .error (.refused r) => stepAt s b = .error r ∧ (driveAt call b fuel x s).state = s
    | .error (.failed step) => (∃ y y', call y step = (y', false)) ∧
        (driveAt call b fuel x s).state.live = s.live
    | .error .unfinished => False := by
  intro fuel
  induction fuel with
  | zero => intro x s _ h; omega
  | succ fuel ih =>
    intro x s hs hd
    unfold driveAt
    rcases hp : stepAt s b with r | step
    · exact ⟨hs, rfl, Nat.zero_le _, Nat.zero_le _, rfl, rfl⟩
    · obtain ⟨ha, hmin⟩ := (stepAt_isOk_iff hs b).mp ⟨_, hp⟩
      obtain ⟨s', hc, hstep⟩ := stepAt_progress hs hp
      obtain ⟨hs', hcfg, heff⟩ := commit_spec hs hc
      rcases hk : call x step with ⟨x', _ | _⟩
      · dsimp only; rw [hk]
        refine ⟨hs, rfl, by simp, ?_, ⟨x, x', hk⟩, rfl⟩
        rcases hstep with ⟨rfl, -⟩ | ⟨-, -, -, h⟩
        · exact Nat.zero_le _
        · dsimp only; omega
      · simp only [hk, hc]
        rcases hstep with ⟨rfl, h1, -⟩ | ⟨hkind, hlive, h1, h2⟩
        · exact ⟨hs', hcfg, by simp, by simp [merges, Step.isMerge], rfl, ha, heff.1,
            by simp [merges, Step.isMerge, h1]⟩
        · have hrec := ih (x := x') hs' (by omega)
          have ha' : s'.Available b := (available_congr hcfg hlive b).mpr ha
          have hm : ∀ l, merges (step :: l) = merges [step] + merges l := by
            intro l; simp only [merges, List.countP_cons, List.countP_nil]; omega
          have key : ∀ d : Drive κ, d = driveAt call b fuel x' s' →
              d.state.Invariant ∧ d.state.config = s.config ∧
              (step :: d.trace).length ≤ s.stepsAt b + 1 ∧
              merges (step :: d.trace) ≤ s.mergesAt b ∧
              match d.result with
              | .ok c => c = b ∧ s.Available b ∧ d.state.live.Perm (b :: s.live) ∧
                  merges (step :: d.trace) = s.mergesAt b
              | .error (.refused r) => stepAt s b = .error r ∧ d.state = s
              | .error (.failed step) => (∃ y y', call y step = (y', false)) ∧
                  d.state.live = s.live
              | .error .unfinished => False := by
            rintro d rfl
            obtain ⟨g1, g2, g3, g4, g5⟩ := hrec
            refine ⟨g1, g2.trans hcfg, by simp only [List.length_cons]; omega,
              by rw [hm]; omega, ?_⟩
            rw [hlive] at g5
            split at g5
            · exact ⟨g5.1, ha, g5.2.2.1, by rw [hm]; omega⟩
            · obtain ⟨st, hst⟩ := (stepAt_isOk_iff hs' b).mpr
                ⟨ha', by rw [show s'.minOrder = s.minOrder from congrArg Config.minOrder hcfg]
                         exact hmin⟩
              rw [hst] at g5; cases g5.1
            · exact g5
            · exact g5
          rcases hkind with hkind | ⟨a, rfl⟩
          · cases step with
            | merge q => simpa [hp] using key _ rfl
            | take q | split q | release q => cases hkind
          · simpa [hp] using key _ rfl

/-- The tree and the kernel stay in step, as for `drive`. -/
theorem driveAt_simulates {κ : Type} (call : κ → Step → κ × Bool) (R : State → κ → Prop)
    (accepted : ∀ {s s' x x' step}, s.Invariant → R s x → commit s step = .ok s' →
      call x step = (x', true) → R s' x')
    (refused : ∀ {s x x' step}, s.Invariant → R s x → call x step = (x', false) → R s x')
    (b : Block) : ∀ {fuel : Nat} {x : κ} {s : State}, s.Invariant → R s x →
    R (driveAt call b fuel x s).state (driveAt call b fuel x s).kernel := by
  intro fuel
  induction fuel with
  | zero => intro x s _ h; exact h
  | succ fuel ih =>
    intro x s hs h
    unfold driveAt
    rcases hp : stepAt s b with r | step
    · exact h
    · obtain ⟨s', hc, -⟩ := stepAt_progress hs hp
      rcases hk : call x step with ⟨x', _ | _⟩
      · simp only [hk]; exact refused hs h hk
      · have hR := accepted hs h hc hk
        have hrec := ih (commit_spec hs hc).1 hR
        simp only [hk, hc]
        cases step with
        | take b => exact hR
        | split b | merge b | release b => exact hrec

/-! ## The cheapest block -/

/-- Going through a list with `fewer` finds the least, and it was in the list or the best
before. -/
theorem foldl_fewer (l : List (Block × Nat)) : ∀ (best : Option (Block × Nat)),
    (∀ x, l.foldl fewer best = some x → (best = some x ∨ x ∈ l) ∧
      (∀ y ∈ l, x.2 ≤ y.2) ∧ ∀ y, best = some y → x.2 ≤ y.2) ∧
    (l.foldl fewer best = none ↔ best = none ∧ l = []) := by
  induction l with
  | nil =>
    intro best
    refine ⟨fun x h => ?_, by simp⟩
    have h : best = some x := h
    exact ⟨.inl h, by simp, fun y hy => by rw [h] at hy; cases hy; exact Nat.le_refl _⟩
  | cons a l ih =>
    intro best
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (fewer best a)
    constructor
    · intro x hx
      obtain ⟨g1, g2, g3⟩ := h1 x hx
      cases best with
      | none =>
        have g3 := g3 a rfl
        refine ⟨.inr ?_, ?_, fun y hy => by cases hy⟩
        · rcases g1 with g1 | g1
          · cases g1; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ g1
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact g3
          · exact g2 y hy
      | some z =>
        simp only [fewer] at g1 g3
        split at g1 <;> rename_i hlt <;> simp only [hlt, ite_true, ite_false] at g3 <;>
          have g3 := g3 _ rfl
        · refine ⟨?_, ?_, fun y hy => by cases hy; omega⟩
          · rcases g1 with g1 | g1
            · cases g1; exact .inr (List.mem_cons_self ..)
            · exact .inr (List.mem_cons_of_mem _ g1)
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact g3
            · exact g2 y hy
        · refine ⟨?_, ?_, fun y hy => by cases hy; exact g3⟩
          · rcases g1 with g1 | g1
            · exact .inl g1
            · exact .inr (List.mem_cons_of_mem _ g1)
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · omega
            · exact g2 y hy
    · rw [h2]
      cases best with
      | none => simp [fewer]
      | some z => simp only [fewer]; split <;> simp

theorem mem_freeable {s : State} (hs : s.Invariant) {k n : Nat} {p : Block} :
    (p, n) ∈ s.freeable k ↔ p.order = k ∧ p.Aligned ∧
      ∃ v, s.around p = some (p, v) ∧ v.isFree ∧ v.nodes = n := by
  simp only [State.freeable, List.mem_flatMap]
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨hw, hd⟩ := hs.root hq
    obtain ⟨h1, h2, v, h3, h4⟩ := (freeable_iff q.2 hw hd).mp h
    exact ⟨h1, Nat.mod_eq_zero_of_dvd h2.2.2.1, v,
      by rw [State.around_eq hs hq ⟨h2.1, h2.2.1⟩, h3], h4⟩
  · rintro ⟨h1, h2, v, h3, h4⟩
    obtain ⟨q, hq, hi, h5⟩ := State.around_some h3
    obtain ⟨hw, hd⟩ := hs.root hq
    exact ⟨q, hq, (freeable_iff q.2 hw hd).mpr ⟨h1, within_of_inside h2 hi, v, h5, h4⟩⟩

/-- Inside a free block nothing needs a merge. -/
theorem around_free_block {s : State} (hs : s.Invariant) {f b : Block} (hf : f ∈ s.free)
    (hb : b.Aligned) (hi : b.Inside f) : s.around b = some (f, free) := by
  obtain ⟨p, hp, hf⟩ := mem_free.mp hf
  obtain ⟨hw, hd⟩ := hs.root hp
  have h1 := free_within p.2 hw hd f hf
  have h2 : b.Inside p.1 := hi.trans ⟨h1.1, h1.2.1⟩
  rw [State.around_eq hs hp h2, around_of_free p.2 hw hd (within_of_inside hb h2) hf
    (within_of_inside hb hi)]

/-- The first part of a free block. -/
theorem first_part {s : State} (hs : s.Invariant) {f : Block} (hf : f ∈ s.free) {k : Nat}
    (hk : k ≤ f.order) : (⟨f.offset, k⟩ : Block).Aligned ∧ (⟨f.offset, k⟩ : Block).Inside f := by
  have h := (free_geometry hs hf).1
  refine ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hk)
    (Nat.dvd_of_mod_eq_zero h)), Nat.le_refl _, ?_⟩
  exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hk) _

/-- An available block of an order that no free block has is wholly free and divided. -/
theorem available_freeable {s : State} (hs : s.Invariant) {b : Block} (hb : s.Available b)
    (hm : s.minOrder ≤ b.order) (hn : bestFit b.order s.free = none) :
    (b, s.mergesAt b) ∈ s.freeable b.order := by
  obtain ⟨step, h⟩ := (stepAt_isOk_iff hs b).mpr ⟨hb, hm⟩
  rw [mem_freeable hs]
  refine ⟨rfl, hb.1, ?_⟩
  unfold stepAt at h
  rw [ite_eq_left ⟨hb.1, hm⟩] at h
  cases hx : s.around b with
  | none => rw [hx] at h; cases h
  | some x =>
    obtain ⟨a, v⟩ := x
    obtain ⟨p, hp, hi, he⟩ := State.around_some hx
    obtain ⟨hw, hd⟩ := hs.root hp
    obtain ⟨g1, g2, g3, g4, -, g6, -⟩ := around_spec p.2 hw hd (within_of_inside hb.1 hi) he
    have hf : v ≠ free := by
      rintro rfl
      exact bestFit_none.mp hn a (mem_free.mpr ⟨p, hp, g6 a (by simp [freeBlocks])⟩) g2.2.2.2.2
    have h : (if v.isFree then match v.firstMerge a.offset a.order with
        | some p => .ok (.merge p)
        | none => .error .notFree else .error .notFree : Except Refusal Step) = .ok step := by
      rw [hx] at h
      cases v with
      | free => exact absurd rfl hf
      | live => exact h
      | node l u => exact h
    split at h
    case isFalse => cases h
    rename_i hv
    have ho : a.order = b.order := by
      rcases g4 with h | h | h
      · exact h
      · exact absurd h hf
      · subst h; simp [isFree] at hv
    have hab : a = b := by
      unfold Within at g2
      cases a; cases b; simp only at *; subst ho; congr; omega
    subst hab
    exact ⟨v, rfl, hv, by simp [State.mergesAt, hx]⟩

/-- `cheapest` names a block of the order asked for that can be made free, and says how many
merges it takes. No other block of that order takes fewer. It refuses when `plan` does. -/
theorem cheapest_spec {s : State} (hs : s.Invariant) (k : Nat) :
    match cheapest s k with
    | .ok (b, n) => s.minOrder ≤ k ∧ b.order = k ∧ s.Available b ∧ s.mergesAt b = n ∧
        ∀ c : Block, c.order = k → s.Available c → n ≤ s.mergesAt c
    | .error r => plan s k = .error r := by
  unfold cheapest
  by_cases hk : k < s.minOrder
  · simp only [hk, ite_true]; unfold plan; simp [hk]
  simp only [hk, ite_false]
  cases hb : bestFit k s.free with
  | some f =>
    obtain ⟨h1, h2, -⟩ := bestFit_some hb
    obtain ⟨h3, h4⟩ := first_part hs h1 h2
    have hx := around_free_block hs h1 h3 h4
    refine ⟨by omega, rfl, ((stepAt_isOk_iff hs _).mp ?_).1, by simp [State.mergesAt, hx, nodes],
      fun _ _ _ => Nat.zero_le _⟩
    unfold stepAt
    rw [ite_eq_left ⟨h3, by simp only; omega⟩, hx]; exact ⟨_, rfl⟩
  | none =>
    obtain ⟨h1, h2⟩ := foldl_fewer (s.freeable k) none
    dsimp only
    cases hx : (s.freeable k).foldl fewer none with
    | none =>
      have hnil := (h2.mp hx).2
      refine (plan_refuses_iff hs k _).mpr (.inr ⟨by omega, ?_, rfl⟩)
      rintro ⟨b, rfl, hb'⟩
      have := available_freeable hs hb' (by omega) hb
      rw [hnil] at this; cases this
    | some x =>
      obtain ⟨b, n⟩ := x
      obtain ⟨g1, g2, -⟩ := h1 _ hx
      have g1 := g1.resolve_left (by simp)
      obtain ⟨g3, g4, v, g5, g6, g7⟩ := (mem_freeable hs).mp g1
      have hm : s.mergesAt b = n := by simp [State.mergesAt, g5, g7]
      refine ⟨by omega, g3, ((stepAt_isOk_iff hs b).mp ?_).1, hm, fun c hc hav => ?_⟩
      · have hv : v ≠ free := by
          rintro rfl
          obtain ⟨p, hp, hi, he⟩ := State.around_some g5
          obtain ⟨hw, hd⟩ := hs.root hp
          have := (around_spec p.2 hw hd (within_of_inside g4 hi) he).2.2.2.2.2.1 b
            (by simp [freeBlocks])
          exact bestFit_none.mp hb b (mem_free.mpr ⟨p, hp, this⟩) (by omega)
        obtain ⟨p, hp, hi, he⟩ := State.around_some g5
        obtain ⟨hw, hd⟩ := hs.root hp
        obtain ⟨-, i2, i3, -⟩ := around_spec p.2 hw hd (within_of_inside g4 hi) he
        obtain ⟨q, -, i4, -⟩ := firstMerge_progress v i3 i2.2.2.1 g6 (nodes_pos g6 hv)
        unfold stepAt
        rw [ite_eq_left ⟨g4, by omega⟩, g5]
        cases v with
        | free => exact absurd rfl hv
        | live => simp [isFree] at g6
        | node l u => simp only [g6, i4, ite_true]; exact ⟨_, rfl⟩
      · subst hc
        exact g2 _ (available_freeable hs hav (by omega) hb)

/-- It refuses exactly when `plan` refuses, for the same reason. -/
theorem cheapest_refuses_iff {s : State} (hs : s.Invariant) (k : Nat) (r : Refusal) :
    cheapest s k = .error r ↔ plan s k = .error r := by
  have h := cheapest_spec hs k
  constructor
  · intro e; rw [e] at h; exact h
  · intro e
    cases hc : cheapest s k with
    | error r' => rw [hc] at h; rw [h] at e; cases e; rfl
    | ok x =>
      obtain ⟨b, n⟩ := x
      rw [hc] at h
      rcases (plan_refuses_iff hs k r).mp e with ⟨h1, -⟩ | ⟨-, h1, -⟩
      · omega
      · exact absurd ⟨b, h.2.1, h.2.2.1⟩ h1

/-- The loop towards the cheapest block ends within the bound for its order, whatever the
kernel answers. It takes that block with exactly the merges that were named, or it changes
nothing that is held. -/
theorem cheapest_drive {κ : Type} (call : κ → Step → κ × Bool) (x : κ) {s : State}
    (hs : s.Invariant) {k n : Nat} {b : Block} (h : cheapest s k = .ok (b, n)) :
    let d := driveAt call b (s.config.stepBound k) x s
    d.trace.length ≤ s.config.stepBound k ∧ merges d.trace ≤ n ∧
      match d.result with
      | .ok c => c = b ∧ d.state.live.Perm (b :: s.live) ∧ merges d.trace = n
      | .error (.failed step) => (∃ y y', call y step = (y', false)) ∧ d.state.live = s.live
      | .error _ => False := by
  have hc := cheapest_spec hs k
  rw [h] at hc
  obtain ⟨hk, rfl, ha, rfl, -⟩ := hc
  have hlt := stepsAt_lt hs ha.1
  obtain ⟨-, -, h1, h2, h3⟩ := driveAt_spec call b (x := x) hs hlt
  refine ⟨by omega, h2, ?_⟩
  split at h3 <;> rename_i he
  · rw [he]; exact ⟨h3.1, h3.2.2⟩
  · obtain ⟨st, hst⟩ := (stepAt_isOk_iff hs b).mpr ⟨ha, hk⟩
    rw [hst] at h3; cases h3.1
  · rw [he]; exact h3
  · exact h3.elim

/-! ## No other way is cheaper -/

/-- One step that is no release makes no block available, and takes at most one merge off
what a block needs, and only if it is a merge. -/
theorem commit_mergesAt {s s' : State} (hs : s.Invariant) {step : Step}
    (hc : commit s step = .ok s') (hr : step.isRelease = false) {b : Block}
    (hb : s'.Available b) :
    s.Available b ∧ s.mergesAt b ≤ s'.mergesAt b + merges [step] := by
  obtain ⟨hs', hcfg, heff⟩ := commit_spec hs hc
  have hlive : ∀ x ∈ s.live, x ∈ s'.live := by
    intro x hx
    cases step with
    | take a => exact heff.1.symm.subset (List.mem_cons_of_mem _ hx)
    | split a => rw [heff.2.1]; exact hx
    | merge a => rw [heff.2.1]; exact hx
    | release a => cases hr
  have ha : s.Available b := ⟨hb.1, hcfg ▸ hb.2.1, fun l hl => hb.2.2 l (hlive l hl)⟩
  refine ⟨ha, ?_⟩
  have hg : ∀ v v', step.apply s.minOrder v = some v' → v.nodes ≤ merges [step] := by
    intro v v' h
    cases step with
    | take a | split a | release a => cases v <;> simp [Step.apply, nodes] at h ⊢
    | merge a =>
      cases v with
      | free | live => simp [nodes]
      | node l u => cases l <;> cases u <;> simp [Step.apply, nodes, merges, Step.isMerge] at h ⊢
  obtain ⟨r, hr', hi⟩ := ha.2.1
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr'
  have h1 : s.mergesAt b = (p.2.around b p.1.offset p.1.order).2.nodes := by
    simp [State.mergesAt, State.around_eq hs hp hi]
  unfold commit at hc
  cases hu : updateRoots step.target (step.apply s.minOrder) s.roots with
  | none => rw [hu] at hc; cases hc
  | some rs =>
    rw [hu] at hc
    cases hc
    have key : ∀ {rs rs' : List (Block × Tree)},
        updateRoots step.target (step.apply s.minOrder) rs = some rs' → p ∈ rs →
        ∃ t', (p.1, t') ∈ rs' ∧ (p.2.around b p.1.offset p.1.order).2.nodes ≤
          (t'.around b p.1.offset p.1.order).2.nodes + merges [step] := by
      intro rs
      induction rs with
      | nil => intro _ _ h; cases h
      | cons q rest ih =>
        intro rs' h hq
        unfold updateRoots at h
        split at h
        · rename_i t' ht
          cases h
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨t', List.mem_cons_self .., (around_nodes_update hg _ ht).2⟩
          · exact ⟨p.2, List.mem_cons_of_mem _ hq, Nat.le_add_right ..⟩
        · obtain ⟨rs₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨p.2, List.mem_cons_self .., Nat.le_add_right ..⟩
          · obtain ⟨t', h2, h3⟩ := ih h₁ hq
            exact ⟨t', List.mem_cons_of_mem _ h2, h3⟩
    obtain ⟨t', h2, h3⟩ := key hu hp
    have h4 := State.around_eq hs' (b := b) h2 hi
    simp only [State.mergesAt, h4] at h1 ⊢
    rw [h1]; exact h3

/-- However steps are chosen, if none of them gives back something held, a free block of
order `k` or more is not made with fewer merges than `cheapest` says. -/
theorem cheapest_least {s s' : State} (hs : s.Invariant) {k n : Nat} {b : Block}
    (h : cheapest s k = .ok (b, n)) {steps : List Step}
    (hr : ∀ step ∈ steps, step.isRelease = false) (hc : steps.foldlM commit s = .ok s')
    {f : Block} (hf : f ∈ s'.free) (hk : k ≤ f.order) : n ≤ merges steps := by
  have key : ∀ {steps : List Step} {s : State}, s.Invariant →
      (∀ step ∈ steps, step.isRelease = false) → steps.foldlM commit s = .ok s' →
      s'.Invariant ∧ ∀ c, s'.Available c →
        s.Available c ∧ s.mergesAt c ≤ s'.mergesAt c + merges steps := by
    intro steps
    induction steps with
    | nil => intro s hs _ hc; cases hc; exact ⟨hs, fun c hc => ⟨hc, Nat.le_add_right ..⟩⟩
    | cons step rest ih =>
      intro s hs hr hc
      rw [List.foldlM_cons] at hc
      cases h1 : commit s step with
      | error r => rw [h1] at hc; cases hc
      | ok s₁ =>
        rw [h1] at hc
        obtain ⟨g1, g2⟩ := ih (commit_spec hs h1).1
          (fun x hx => hr x (List.mem_cons_of_mem _ hx)) hc
        refine ⟨g1, fun c hc => ?_⟩
        obtain ⟨g3, g4⟩ := g2 c hc
        obtain ⟨g5, g6⟩ := commit_mergesAt hs h1 (hr _ (List.mem_cons_self ..)) g3
        refine ⟨g5, ?_⟩
        simp only [merges, List.countP_cons, List.countP_nil] at *; omega
  obtain ⟨hs', h1⟩ := key hs hr hc
  obtain ⟨h2, h3⟩ := first_part hs' hf hk
  have hx := around_free_block hs' hf h2 h3
  have hspec := cheapest_spec hs k
  rw [h] at hspec
  have hmin : s'.minOrder ≤ f.order := (free_geometry hs' hf).2.2
  have ha : s'.Available ⟨f.offset, k⟩ := by
    obtain ⟨g1, ⟨r, g2, g3⟩, -⟩ := free_geometry hs' hf
    refine ⟨h2, ⟨r, g2, h3.trans g3⟩, fun l hl => ?_⟩
    exact (free_disjoint_live hs' hf hl).mono h3
  obtain ⟨g1, g2⟩ := h1 _ ha
  have := hspec.2.2.2.2 _ rfl g1
  simp only [State.mergesAt, hx, nodes] at g2 this
  omega

end Cada.BlockTree

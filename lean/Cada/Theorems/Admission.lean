-- SPDX-License-Identifier: MIT
import Cada.Theorems.Placement

/-!
# Admission while running, and merges in idle time

`fits` says yes exactly when the demands can all be placed in what is free now, in
any way at all. After a yes, taking them largest first is never refused by the
allocator, whichever free blocks the takes choose: only the kernel can still say no,
and then what is left still fits.

The reason is that a take of order `o` uses up exactly `2 ^ o` bytes of the room
for every order up to `o`. Room depends only on the live blocks, so splits and
merges never change an answer.

`nextMerge` finds a merge whenever there is one. When none is left and nothing is
live, the tree is as it was at the start.
-/

namespace Cada

/-- An aligned block that overlaps a no smaller aligned block lies in it. -/
theorem Block.inside_or_disjoint {a b : Block} (ha : a.Aligned) (hb : b.Aligned)
    (h : a.order ≤ b.order) : a.Inside b ∨ a.Disjoint b := by
  obtain ⟨x, hx⟩ := Nat.dvd_of_mod_eq_zero ha
  obtain ⟨y, hy⟩ := Nat.dvd_of_mod_eq_zero hb
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  have e : b.size = a.size * 2 ^ d := by simp [Block.size, hd, Nat.pow_add]
  rw [e, Nat.mul_assoc] at hy
  unfold Block.Inside Block.Disjoint Block.stop
  rw [hx, hy, e]
  generalize 2 ^ d * y = z at *
  generalize hw : 2 ^ d = w at *
  have hp := a.size_pos
  rcases Nat.lt_or_ge x z with h1 | h1
  · right; left
    have := Nat.mul_le_mul_left a.size h1
    rw [Nat.mul_succ] at this; omega
  · rcases Nat.lt_or_ge x (z + w) with h2 | h2
    · left
      have h3 := Nat.mul_le_mul_left a.size h1
      have h4 := Nat.mul_le_mul_left a.size (Nat.succ_le_of_lt h2)
      rw [Nat.mul_succ, Nat.mul_add] at h4; omega
    · right; right
      have := Nat.mul_le_mul_left a.size h2
      rw [Nat.mul_add] at this; omega

namespace BlockTree

namespace Tree

/-- Each region is a wholly free block of the tree. -/
theorem regions_spec {m k : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o →
    2 ^ o ∣ base → ∀ r ∈ t.regions k base o,
      k ≤ r.order ∧ Within m base o r ∧ ∀ l ∈ t.liveBlocks base o, r.Disjoint l := by
  have whole : ∀ (t : Tree) {base o : Nat}, t.WellFormed m o → 2 ^ o ∣ base → t.isFree = true →
      ∀ r ∈ t.regions k base o,
      k ≤ r.order ∧ Within m base o r ∧ ∀ l ∈ t.liveBlocks base o, r.Disjoint l := by
    intro t base o hw hd hf r hr
    unfold regions at hr
    rw [ite_eq_left hf] at hr
    split at hr
    · rename_i hk
      obtain rfl := List.mem_singleton.mp hr
      have hm : m ≤ o := by
        cases t with
        | free | live => exact hw
        | node l u => exact Nat.le_of_lt hw.1
      exact ⟨hk, ⟨Nat.le_refl _, Nat.le_refl _, hd, hm, Nat.le_refl _⟩,
        by rw [(isFree_iff t base o).mp hf]; simp⟩
    · cases hr
  induction t with
  | free => intro base o hw hd; exact whole _ hw hd rfl
  | live => intro base o _ _ r hr; simp [regions, isFree] at hr
  | node l u ihl ihu =>
    intro base o hw hd r hr
    by_cases hf : (node l u).isFree = true
    · exact whole _ hw hd hf r hr
    · unfold regions at hr
      rw [ite_eq_right hf] at hr
      obtain ⟨ho, hl, hu⟩ := hw
      have hdl := two_pow_dvd_pred hd
      have hdu := dvd_upper hd
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨h1, h2, h3⟩ := ihl hl hdl r hr
        refine ⟨h1, h2.lower (by omega), fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact h3 x hx
        · exact halves_disjoint h2 (live_within u hu hdu x hx)
      · obtain ⟨h1, h2, h3⟩ := ihu hu hdu r hr
        refine ⟨h1, h2.upper (by omega), fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact (halves_disjoint (live_within l hl hdl x hx) h2).symm
        · exact h3 x hx

/-- Regions do not overlap. -/
theorem regions_disjoint {m k : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o →
    2 ^ o ∣ base → (t.regions k base o).Pairwise Block.Disjoint := by
  induction t with
  | free => intro base o _ _; simp only [regions, isFree, ite_true]; split <;> simp
  | live => intro base o _ _; simp [regions, isFree]
  | node l u ihl ihu =>
    intro base o ⟨_, hl, hu⟩ hd
    unfold regions
    split
    · split <;> simp
    · refine List.pairwise_append.mpr
        ⟨ihl hl (two_pow_dvd_pred hd), ihu hu (dvd_upper hd), fun a ha b hb => ?_⟩
      exact halves_disjoint (regions_spec l hl (two_pow_dvd_pred hd) a ha).2.1
        (regions_spec u hu (dvd_upper hd) b hb).2.1

/-- Every free aligned block lies in a region. -/
theorem regions_cover {m k : Nat} {b : Block} (hk : k ≤ b.order) (t : Tree) :
    ∀ {base o : Nat}, t.WellFormed m o → 2 ^ o ∣ base → 2 ^ b.order ∣ b.offset →
    base ≤ b.offset → b.offset + 2 ^ b.order ≤ base + 2 ^ o →
    (∀ l ∈ t.liveBlocks base o, b.Disjoint l) → ∃ r ∈ t.regions k base o, b.Inside r := by
  have hpos := Nat.two_pow_pos b.order
  have whole : ∀ (t : Tree) {base o : Nat}, t.isFree = true → base ≤ b.offset →
      b.offset + 2 ^ b.order ≤ base + 2 ^ o → ∃ r ∈ t.regions k base o, b.Inside r := by
    intro t base o hf h1 h2
    have : b.order ≤ o := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (by omega)
    refine ⟨⟨base, o⟩, ?_, h1, h2⟩
    unfold regions
    rw [ite_eq_left hf, ite_eq_left (by omega)]; exact List.mem_singleton.mpr rfl
  induction t with
  | free => intro base o _ _ _ h1 h2 _; exact whole _ rfl h1 h2
  | live =>
    intro base o _ _ _ h1 h2 h3
    have := h3 ⟨base, o⟩ (by simp [liveBlocks])
    simp only [Block.Disjoint, Block.stop, Block.size] at this
    omega
  | node l u ihl ihu =>
    intro base o hw hd hb h1 h2 h3
    by_cases hf : (node l u).isFree = true
    · exact whole _ hf h1 h2
    have hw' := hw
    obtain ⟨ho, hl, hu⟩ := hw
    have hsplit := two_pow_pred (o := o) (by omega)
    have hle : b.order ≤ o := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (by omega)
    rcases Nat.lt_or_ge b.order o with hlt | hge
    · unfold regions
      rw [ite_eq_right hf]
      simp only [liveBlocks, List.mem_append] at h3
      rcases aligned_in_half hd hb hlt with hh | hh
      · obtain ⟨r, hr, hi⟩ := ihl hl (two_pow_dvd_pred hd) hb h1 hh fun x hx => h3 x (Or.inl hx)
        exact ⟨r, List.mem_append_left _ hr, hi⟩
      · obtain ⟨r, hr, hi⟩ := ihu hu (dvd_upper hd) hb hh (by omega) fun x hx => h3 x (Or.inr hx)
        exact ⟨r, List.mem_append_right _ hr, hi⟩
    · exfalso
      refine hf ((isFree_iff _ base o).mpr (List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_))
      obtain rfl : o = b.order := by omega
      have hx1 := live_within (m := m) _ hw' hd x hx
      have hx2 := h3 x hx
      have := Nat.two_pow_pos x.order
      unfold Within at hx1
      simp only [Block.Disjoint, Block.stop, Block.size] at hx2
      omega

end Tree

open Tree

/-! ## Room -/

theorem mem_regions {s : State} {k : Nat} {b : Block} :
    b ∈ s.regions k ↔ ∃ p ∈ s.roots, b ∈ p.2.regions k p.1.offset p.1.order := by
  simp [State.regions, List.mem_flatMap]

/-- Blocks inside disjoint roots are disjoint. -/
theorem disjoint_of_roots {s : State} (hs : s.Invariant) {p q : Block × Tree} (hp : p ∈ s.roots)
    (hq : q ∈ s.roots) {a b : Block} (ha : a.Inside p.1) (hb : b.Inside q.1) :
    p = q ∨ a.Disjoint b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  have hpw := List.pairwise_iff_getElem.mp (roots_pairwise hs)
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact .inr (.symm (.mono hb (.symm (.mono ha (hpw i j hi hj h)))))
  · subst h; exact .inl rfl
  · exact .inr (.symm (.mono hb (.symm (.mono ha (hpw j i hj hi h).symm))))

/-- A region is a free aligned block. -/
theorem regions_available {s : State} (hs : s.Invariant) {k : Nat} {b : Block}
    (hb : b ∈ s.regions k) : k ≤ b.order ∧ s.Available b := by
  obtain ⟨p, hp, hb⟩ := mem_regions.mp hb
  obtain ⟨hw, hd⟩ := hs.root hp
  obtain ⟨h1, h2, h3⟩ := Tree.regions_spec p.2 hw hd b hb
  refine ⟨h1, Nat.mod_eq_zero_of_dvd h2.2.2.1, ⟨p.1, List.mem_map_of_mem hp, h2.1, h2.2.1⟩, ?_⟩
  intro l hl
  obtain ⟨q, hq, hl⟩ := mem_live.mp hl
  have hl' := live_within q.2 (hs.root hq).1 (hs.root hq).2 l hl
  rcases disjoint_of_roots hs hp hq (a := b) (b := l) ⟨h2.1, h2.2.1⟩ ⟨hl'.1, hl'.2.1⟩ with e | h
  · subst e; exact h3 l hl
  · exact h

theorem regions_pairwise {s : State} (hs : s.Invariant) (k : Nat) :
    (s.regions k).Pairwise Block.Disjoint := by
  unfold State.regions
  rw [List.pairwise_flatMap]
  refine ⟨fun p hp => Tree.regions_disjoint p.2 (hs.root hp).1 (hs.root hp).2, ?_⟩
  refine (roots_pairwise hs).imp_of_mem fun {p q} hp hq hpq a ha b hb => ?_
  have h1 := (Tree.regions_spec p.2 (hs.root hp).1 (hs.root hp).2 a ha).2.1
  have h2 := (Tree.regions_spec q.2 (hs.root hq).1 (hs.root hq).2 b hb).2.1
  exact .symm (.mono ⟨h2.1, h2.2.1⟩ (.symm (.mono ⟨h1.1, h1.2.1⟩ hpq)))

/-- Every free aligned block of order at least `k` lies in a region. -/
theorem regions_cover {s : State} (hs : s.Invariant) {k : Nat} {b : Block} (hk : k ≤ b.order)
    (hb : s.Available b) : ∃ r ∈ s.regions k, b.Inside r := by
  obtain ⟨ha, ⟨r, hr, hi⟩, hl⟩ := hb
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hw, hd⟩ := hs.root hp
  obtain ⟨q, hq, h⟩ := Tree.regions_cover hk p.2 hw hd (Nat.dvd_of_mod_eq_zero ha) hi.1 hi.2
    fun l h => hl l (mem_live.mpr ⟨p, hp, h⟩)
  exact ⟨q, mem_regions.mpr ⟨p, hp, hq⟩, h⟩

theorem Block.holds_iff {b : Block} {x : Nat} : b.holds x = true ↔ b.offset ≤ x ∧ x < b.stop := by
  simp [Block.holds]

/-- A byte is in the room for order `k` when a free aligned block of order `k` has it. -/
theorem regions_holds {s : State} (hs : s.Invariant) (k x : Nat) :
    (s.regions k).any (·.holds x) = true ↔
      ∃ b : Block, b.order = k ∧ s.Available b ∧ b.holds x = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r, hr, hx⟩
    obtain ⟨hk, ha, ⟨q, hq, hi⟩, hl⟩ := regions_available hs hr
    have hp := Nat.two_pow_pos k
    have hx := Block.holds_iff.mp hx
    have hm := Nat.mod_lt x hp
    have hle := Nat.mod_le x (2 ^ k)
    have hc : (⟨x - x % 2 ^ k, k⟩ : Block).Aligned := by
      show (x - x % 2 ^ k) % 2 ^ k = 0
      exact Nat.sub_mod_eq_zero_of_mod_eq (by rw [Nat.mod_mod])
    have hin : (⟨x - x % 2 ^ k, k⟩ : Block).Inside r := by
      refine (Block.inside_or_disjoint hc ha hk).resolve_right fun h => ?_
      simp only [Block.Disjoint, Block.stop, Block.size] at h hx
      omega
    refine ⟨_, rfl, ⟨hc, ⟨q, hq, hin.trans hi⟩, fun l h => (hl l h).mono hin⟩, ?_⟩
    rw [Block.holds_iff]
    simp only [Block.stop, Block.size]; omega
  · rintro ⟨b, rfl, hb, hx⟩
    obtain ⟨r, hr, hi⟩ := regions_cover hs (Nat.le_refl _) hb
    refine ⟨r, hr, ?_⟩
    rw [Block.holds_iff] at hx ⊢
    exact ⟨Nat.le_trans hi.1 hx.1, Nat.lt_of_lt_of_le hx.2 hi.2⟩

theorem available_stop {s : State} (hs : s.Invariant) {b : Block} (hb : s.Available b) :
    b.stop ≤ offsetLimit := by
  obtain ⟨-, ⟨r, hr, hi⟩, -⟩ := hb
  exact Nat.le_trans hi.2 (hs.1.1 r hr).2.2

theorem roomBytes_eq {s : State} (hs : s.Invariant) (k : Nat) : s.roomBytes k =
    (List.range offsetLimit).countP fun x => (s.regions k).any (·.holds x) :=
  bytes_eq_countP (regions_pairwise hs k) fun _ hb =>
    available_stop hs (regions_available hs hb).2

/-- Room depends only on the roots and the live blocks, so no split or merge
changes it. -/
theorem roomBytes_congr {s s' : State} (hs : s.Invariant) (hs' : s'.Invariant)
    (hc : s'.config = s.config) (hl : s'.live.Perm s.live) (k : Nat) :
    s'.roomBytes k = s.roomBytes k := by
  rw [roomBytes_eq hs, roomBytes_eq hs']
  congr 1
  funext x
  rw [Bool.eq_iff_iff, regions_holds hs', regions_holds hs]
  simp only [State.Available, hc, hl.mem_iff]

/-- A take of order `o` uses `2 ^ o` bytes of the room for every order up to `o`,
whichever block it takes. -/
theorem roomBytes_take {s s' : State} (hs : s.Invariant) (hs' : s'.Invariant)
    (hc : s'.config = s.config) {b : Block} (hb : s.Available b)
    (hl : s'.live.Perm (b :: s.live)) {k : Nat} (hk : k ≤ b.order) :
    s'.roomBytes k + 2 ^ b.order = s.roomBytes k := by
  have hi := countP_interval b.offset b.size offsetLimit (available_stop hs hb)
  have key : (fun x => (s.regions k).any (·.holds x)) =
      fun x => (s'.regions k).any (·.holds x) || b.holds x := by
    funext x
    rw [Bool.eq_iff_iff, Bool.or_eq_true, regions_holds hs, regions_holds hs']
    simp only [State.Available, hc, hl.mem_iff, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨c, h1, ⟨h2, h3, h4⟩, h5⟩
      rcases Block.inside_or_disjoint h2 hb.1 (by omega) with h | h
      · right
        rw [Block.holds_iff] at h5 ⊢
        exact ⟨Nat.le_trans h.1 h5.1, Nat.lt_of_lt_of_le h5.2 h.2⟩
      · exact .inl ⟨c, h1, ⟨h2, h3, h, h4⟩, h5⟩
    · rintro (⟨c, h1, ⟨h2, h3, _, h4⟩, h5⟩ | h)
      · exact ⟨c, h1, ⟨h2, h3, h4⟩, h5⟩
      · exact (regions_holds hs k x).mp (List.any_eq_true.mpr (by
          obtain ⟨r, hr, hi⟩ := regions_cover hs hk hb
          rw [Block.holds_iff] at h
          exact ⟨r, hr, Block.holds_iff.mpr
            ⟨Nat.le_trans hi.1 h.1, Nat.lt_of_lt_of_le h.2 hi.2⟩⟩))
  rw [roomBytes_eq hs, roomBytes_eq hs', key]
  revert hi
  generalize offsetLimit = N
  intro hi
  rw [countP_or]
  · exact congrArg _ hi.symm
  · rintro x - ⟨h1, h2⟩
    obtain ⟨c, h1, ⟨h2', h3, h4⟩, h5⟩ := (regions_holds hs' k x).mp h1
    have := h4 b (hl.mem_iff.mpr (List.mem_cons_self ..))
    rw [Block.holds_iff] at h2 h5
    simp only [Block.Disjoint] at this
    omega

/-! ## Admission -/

theorem fits_ok {s : State} {demands : List Demand} : fits s demands = .ok () ↔
    ∀ d ∈ demands, s.minOrder ≤ d.order ∧ demandBytes d.order demands ≤ s.roomBytes d.order := by
  unfold fits
  split
  · rename_i h
    simp only [List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨d, hd, h⟩ := h
    simp only [reduceCtorEq, false_iff]
    exact fun h' => absurd (h' d hd).1 (by omega)
  · rename_i h
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at h
    split
    · rename_i h'
      simp only [List.all_eq_true, decide_eq_true_eq] at h'
      simp only [true_iff]
      exact fun d hd => ⟨by have := h d hd; omega, h' d hd⟩
    · rename_i h'
      simp only [List.all_eq_true, decide_eq_true_eq] at h'
      simp only [reduceCtorEq, false_iff]
      exact fun h'' => h' fun d hd => (h'' d hd).2

theorem demandBytes_cons (k : Nat) (d : Demand) (ds : List Demand) :
    demandBytes k (d :: ds) = (if k ≤ d.order then 2 ^ d.order else 0) + demandBytes k ds := by
  by_cases h : k ≤ d.order <;> simp [demandBytes, h]

/-- The order of the list does not matter. -/
theorem fits_perm {s : State} {as bs : List Demand} (h : as.Perm bs) : fits s as = fits s bs := by
  unfold fits
  simp only [demandBytes_perm h]
  rw [h.any_eq, h.all_eq]

/-- The answer depends only on the roots and the live blocks. -/
theorem fits_congr {s s' : State} (hs : s.Invariant) (hs' : s'.Invariant)
    (hc : s'.config = s.config) (hl : s'.live.Perm s.live) (demands : List Demand) :
    fits s' demands = fits s demands := by
  have hm : s'.minOrder = s.minOrder := congrArg Config.minOrder hc
  unfold fits
  simp only [hm, roomBytes_congr hs hs' hc hl]

/-- After a yes, once a largest demand is met, whichever block it got, the others
still fit. -/
theorem fits_rest {s s' : State} (hs : s.Invariant) (hs' : s'.Invariant)
    (hc : s'.config = s.config) {d : Demand} {rest : List Demand}
    (hd : ∀ e ∈ rest, e.order ≤ d.order) (h : fits s (d :: rest) = .ok ()) {b : Block}
    (hb : b.order = d.order) (ha : s.Available b) (hl : s'.live.Perm (b :: s.live)) :
    fits s' rest = .ok () := by
  have hm : s'.minOrder = s.minOrder := congrArg Config.minOrder hc
  rw [fits_ok] at h ⊢
  intro e he
  obtain ⟨h1, h2⟩ := h e (List.mem_cons_of_mem _ he)
  have hle := hd e he
  have := roomBytes_take hs hs' hc ha hl (k := e.order) (by omega)
  rw [demandBytes_cons, ite_eq_left hle] at h2
  rw [hb] at this
  exact ⟨by omega, by omega⟩

/-- After a yes there is a block for a first demand. -/
theorem fits_available {s : State} (hs : s.Invariant) {d : Demand} {ds : List Demand}
    (hd : d ∈ ds) (h : fits s ds = .ok ()) :
    s.minOrder ≤ d.order ∧ ∃ b : Block, b.order = d.order ∧ s.Available b := by
  obtain ⟨h1, h2⟩ := fits_ok.mp h d hd
  refine ⟨h1, ?_⟩
  have hp : 0 < s.roomBytes d.order := by
    refine Nat.lt_of_lt_of_le (Nat.two_pow_pos d.order) (Nat.le_trans ?_ h2)
    obtain ⟨as, bs, rfl⟩ := List.append_of_mem hd
    simp [demandBytes, List.filter_append]; omega
  rcases hr : s.regions d.order with _ | ⟨r, rs⟩
  · simp [State.roomBytes, hr] at hp
  · have hr' : r ∈ s.regions d.order := by rw [hr]; exact List.mem_cons_self ..
    have hx : r.holds r.offset = true :=
      Block.holds_iff.mpr ⟨Nat.le_refl _, Nat.lt_add_of_pos_right r.size_pos⟩
    obtain ⟨b, h3, h4, -⟩ := (regions_holds hs d.order r.offset).mp
      (List.any_eq_true.mpr ⟨r, hr', hx⟩)
    exact ⟨b, h3, h4⟩

/-- After a yes, taking the demands largest first is never refused. -/
theorem fits_takeAll : ∀ {demands : List Demand} {s : State}, s.Invariant →
    demands.Pairwise (fun a b => b.order ≤ a.order) → fits s demands = .ok () →
    ∃ r, takeAll s demands = .ok r := by
  intro demands
  induction demands with
  | nil => intro s _ _ _; exact ⟨_, rfl⟩
  | cons d rest ih =>
    intro s hs hsort h
    obtain ⟨hd, hsort⟩ := List.pairwise_cons.mp hsort
    obtain ⟨b, s₁, e⟩ := (take_ok_iff hs d.order).mpr (fits_available hs (List.mem_cons_self ..) h)
    have ht := take_spec hs d.order
    rw [e] at ht
    obtain ⟨-, h2, ha, h3, h4, h5⟩ := ht
    obtain ⟨r, hr⟩ := ih h3 hsort (fits_rest hs h3 h4 hd h h2 ha h5)
    exact ⟨((d, b) :: r.1, r.2), by simp [takeAll, e, hr]⟩

/-- `fits` is exact: it says yes when, and only when, blocks of the wanted orders
could be handed out together, in any arrangement whatever. -/
theorem fits_ok_iff {s : State} (hs : s.Invariant) (demands : List Demand) :
    fits s demands = .ok () ↔ (∀ d ∈ demands, s.minOrder ≤ d.order) ∧
      ∃ blocks : List Block, blocks.map (·.order) = demands.map (·.order) ∧
        blocks.Pairwise Block.Disjoint ∧ ∀ b ∈ blocks, s.Available b := by
  constructor
  · intro h
    refine ⟨fun d hd => (fits_ok.mp h d hd).1, ?_⟩
    -- blocks for the sorted demands, put back in the order asked for
    have back : ∀ {as bs : List Demand}, as.Perm bs → ∀ {blocks : List Block},
        blocks.map (·.order) = as.map (·.order) →
        ∃ blocks' : List Block, blocks'.map (·.order) = bs.map (·.order) ∧ blocks'.Perm blocks := by
      intro as bs hp
      induction hp with
      | nil => intro bl h; exact ⟨bl, h, .refl _⟩
      | cons x _ ih =>
        intro bl h
        cases bl with
        | nil => simp at h
        | cons b bl =>
          simp only [List.map_cons, List.cons.injEq] at h
          obtain ⟨bl', h1, h2⟩ := ih h.2
          exact ⟨b :: bl', by simp [h.1, h1], h2.cons b⟩
      | swap x y l =>
        intro bl h
        match bl, h with
        | [b], h => simp at h
        | b :: c :: bl, h =>
          simp only [List.map_cons, List.cons.injEq] at h
          exact ⟨c :: b :: bl, by simp [h.1, h.2.1, h.2.2], .swap ..⟩
      | trans _ _ ih1 ih2 =>
        intro bl h
        obtain ⟨bl1, h1, h2⟩ := ih1 h
        obtain ⟨bl2, h3, h4⟩ := ih2 h1
        exact ⟨bl2, h3, h4.trans h2⟩
    have hperm := List.mergeSort_perm demands fun a b => decide (b.order ≤ a.order)
    have hsort : (demands.mergeSort fun a b => decide (b.order ≤ a.order)).Pairwise
        fun a b => b.order ≤ a.order :=
      (List.pairwise_mergeSort (le := fun a b : Demand => decide (b.order ≤ a.order))
        (by simp; omega) (by simp; omega) demands).imp fun h => by simpa using h
    rw [← fits_perm hperm] at h
    obtain ⟨⟨placed, s'⟩, h⟩ := fits_takeAll hs hsort h
    obtain ⟨h1, h2, h3, h4, h5⟩ := takeAll_ok hs h
    have hpw := (h5.pairwise_iff Block.Disjoint.symm).mp (live_pairwise h3)
    obtain ⟨p1, -, p3⟩ := List.pairwise_append.mp hpw
    obtain ⟨blocks, b1, b2⟩ := back hperm (blocks := placed.map (·.2)) (by
      rw [← h1]; simpa using fun a b hab => (h2 _ hab).1)
    refine ⟨blocks, b1, (b2.pairwise_iff Block.Disjoint.symm).mpr p1, fun b hb => ?_⟩
    have hb := b2.mem_iff.mp hb
    obtain ⟨g1, g2, -⟩ := live_geometry h3 (h5.mem_iff.mpr (List.mem_append_left _ hb))
    exact ⟨g1, h4 ▸ g2, p3 b hb⟩
  · rintro ⟨h1, blocks, ho, hd, ha⟩
    refine fits_ok.mpr fun d hd' => ⟨h1 d hd', ?_⟩
    generalize d.order = k
    have key : demandBytes k demands = bytes (blocks.filter (k ≤ ·.order)) := by
      have h1 : demandBytes k demands =
          (((demands.map (·.order)).filter (k ≤ ·)).map (2 ^ ·)).sum := by
        simp [demandBytes, List.filter_map, Function.comp_def]
      rw [h1, ← ho]
      simp [bytes, List.filter_map, Function.comp_def,
        show Block.size = fun b => 2 ^ b.order from rfl]
    rw [key]
    refine bytes_le_of_inside (hd.filter _) (regions_pairwise hs k) fun b hb => ?_
    obtain ⟨hb, hk⟩ := List.mem_filter.mp hb
    exact regions_cover hs (by simpa using hk) (ha b hb)

/-- `fits` answers exactly whether taking the demands largest first
succeeds. -/
theorem takeAll_iff_fits {s : State} (hs : s.Invariant)
    {ds : List Demand} (hsort : ds.Pairwise fun a b => b.order ≤ a.order) :
    (∃ x, takeAll s ds = .ok x) ↔ fits s ds = .ok () := by
  refine ⟨fun ⟨⟨placed, s'⟩, h⟩ => ?_, fits_takeAll hs hsort⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := takeAll_ok hs h
  have hp := (h5.pairwise_iff fun h => Block.Disjoint.symm h).mp
    (live_pairwise h3)
  rw [List.pairwise_append] at hp
  refine (fits_ok_iff hs ds).mpr ⟨fun d hd => ?_, placed.map (·.2), ?_, hp.1, ?_⟩
  · rw [← h1] at hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    exact (h2 p hp).2
  · rw [← h1, List.map_map, List.map_map]
    exact List.map_congr_left fun p hp => (h2 p hp).1
  · intro b hb
    have hg := live_geometry h3 (h5.mem_iff.mpr (List.mem_append_left _ hb))
    rw [h4] at hg
    exact ⟨hg.1, hg.2.1, fun l hl => hp.2.2 b hb l hl⟩

/-- After a yes, each largest demand in turn can be driven through the kernel. The
allocator never refuses it. Either it gets its block and the others still fit, or the
kernel refused a step and all of them still fit. -/
theorem fits_drive {κ : Type} (call : κ → Step → κ × Bool) (x : κ) {s : State}
    (hs : s.Invariant) {d : Demand} {rest : List Demand} (hd : ∀ e ∈ rest, e.order ≤ d.order)
    (h : fits s (d :: rest) = .ok ()) :
    let r := drive call d.order (s.config.stepBound d.order) x s
    r.state.Invariant ∧
      ((∃ b, r.result = .ok b ∧ b.order = d.order ∧ r.state.live.Perm (b :: s.live) ∧
          fits r.state rest = .ok ()) ∨
        ∃ step, r.result = .error (.failed step) ∧ r.state.live = s.live ∧
          fits r.state (d :: rest) = .ok ()) := by
  intro r
  obtain ⟨g1, g2, -, g4⟩ := drive_spec call d.order (x := x) hs (distance_lt hs d.order)
  refine ⟨g1, ?_⟩
  have hav := fits_available hs (List.mem_cons_self ..) h
  rcases hr : r.result with (e | step | _) | b
  · exfalso
    simp only [r] at hr
    rw [hr] at g4
    rcases (plan_refuses_iff hs d.order e).mp g4.1 with ⟨h', -⟩ | ⟨-, h', -⟩
    · omega
    · exact h' hav.2
  · simp only [r] at hr
    rw [hr] at g4
    exact .inr ⟨step, rfl, g4.2, by rw [fits_congr hs g1 g2 (by rw [g4.2])]; exact h⟩
  · simp only [r] at hr
    rw [hr] at g4; exact g4.elim
  · simp only [r] at hr
    rw [hr] at g4
    obtain ⟨-, hb, hp⟩ := g4
    have hmem := hp.symm.subset (List.mem_cons_self ..)
    obtain ⟨a1, a2, -⟩ := live_geometry g1 hmem
    have hpw := (hp.pairwise_iff Block.Disjoint.symm).mp (live_pairwise g1)
    exact .inl ⟨b, rfl, hb, hp, fits_rest hs g1 g2 hd h hb
      ⟨a1, g2 ▸ a2, (List.pairwise_cons.mp hpw).1⟩ hp⟩

/-! ## Merges in idle time -/

namespace Tree

/-- A first merge is a merge that can be made, and it leaves one divided block fewer. -/
theorem firstMerge_step {m : Nat} (t : Tree) : ∀ {base o : Nat} {p : Block}, t.WellFormed m o →
    2 ^ o ∣ base → t.firstMerge base o = some p → Within (m + 1) base o p ∧
      ∃ t', t.update p (Step.apply m (.merge p)) base o = some t' ∧ t'.nodes + 1 = t.nodes := by
  induction t with
  | free | live => intro _ _ _ _ _ h; simp [firstMerge] at h
  | node l u ihl ihu =>
    intro base o p ⟨ho, hl, hu⟩ hd h
    have hdl := two_pow_dvd_pred hd
    have hdu := dvd_upper hd
    by_cases hb : l = .free ∧ u = .free
    · obtain ⟨rfl, rfl⟩ := hb
      simp only [firstMerge, Option.some.injEq] at h
      subst h
      exact ⟨⟨Nat.le_refl _, Nat.le_refl _, hd, ho, Nat.le_refl _⟩,
        .free, by simp [update, Step.apply], rfl⟩
    · rw [show (node l u).firstMerge base o = (l.firstMerge base (o - 1)).or
        (u.firstMerge (base + 2 ^ (o - 1)) (o - 1)) by
          cases l <;> cases u <;> simp_all [firstMerge]] at h
      rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · obtain ⟨h2, l', h3, h4⟩ := ihl hl hdl h
        exact ⟨h2.lower (by omega), node l' u, by rw [update_lower (by omega) h2, h3]; rfl,
          by simp only [nodes]; omega⟩
      · obtain ⟨h2, u', h3, h4⟩ := ihu hu hdu h
        exact ⟨h2.upper (by omega), node l u', by rw [update_upper h2, h3]; rfl,
          by simp only [nodes]; omega⟩

/-- A tree in which some merge can be made has a first one. -/
theorem firstMerge_of_update {m : Nat} {p : Block} (t : Tree) : ∀ {base o : Nat} {t' : Tree},
    t.update p (Step.apply m (.merge p)) base o = some t' → (t.firstMerge base o).isSome := by
  induction t with
  | free | live => intro base o t' h; unfold update at h; split at h <;> simp [Step.apply] at h
  | node l u ihl ihu =>
    intro base o t' h
    by_cases hb : l = .free ∧ u = .free
    · obtain ⟨rfl, rfl⟩ := hb; rfl
    · rw [show (node l u).firstMerge base o = (l.firstMerge base (o - 1)).or
        (u.firstMerge (base + 2 ^ (o - 1)) (o - 1)) by
          cases l <;> cases u <;> simp_all [firstMerge], Option.isSome_or, Bool.or_eq_true]
      unfold update at h
      split at h
      · cases l <;> cases u <;> simp_all [Step.apply]
      · simp only at h
        split at h
        · obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.mp h; exact .inl (ihl hx)
        · obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.mp h; exact .inr (ihu hx)

/-- A wholly free tree with no merge left is one free block. -/
theorem firstMerge_none {t : Tree} (hf : t.isFree = true) : ∀ {base o : Nat},
    t.firstMerge base o = none → t = .free := by
  induction t with
  | free => intros; rfl
  | live => cases hf
  | node l u ihl ihu =>
    intro base o h
    simp only [isFree, Bool.and_eq_true] at hf
    exfalso
    by_cases hb : l = .free ∧ u = .free
    · obtain ⟨rfl, rfl⟩ := hb; cases h
    · rw [show (node l u).firstMerge base o = (l.firstMerge base (o - 1)).or
        (u.firstMerge (base + 2 ^ (o - 1)) (o - 1)) by
          cases l <;> cases u <;> simp_all [firstMerge], Option.or_eq_none_iff] at h
      exact hb ⟨ihl hf.1 h.1, ihu hf.2 h.2⟩

end Tree

/-- The merge that `nextMerge` names can be made. It changes no live block and leaves
one divided block fewer, so naming and making them ends. -/
theorem nextMerge_step {s : State} (hs : s.Invariant) {p : Block} (h : nextMerge s = some p) :
    ∃ s', commit s (.merge p) = .ok s' ∧ s'.Invariant ∧ s'.config = s.config ∧
      s'.live = s.live ∧ s'.nodes + 1 = s.nodes := by
  have key : ∀ rs : List (Block × Tree), (∀ q ∈ rs, q.2.WellFormed s.minOrder q.1.order ∧
      2 ^ q.1.order ∣ q.1.offset) → rs.Pairwise (fun a b => a.1.Disjoint b.1) →
      rs.findSome? (fun (r, t) => t.firstMerge r.offset r.order) = some p →
      ∃ rs', updateRoots p (Step.apply s.minOrder (.merge p)) rs = some rs' ∧
        (rs'.map (·.2.nodes)).sum + 1 = (rs.map (·.2.nodes)).sum := by
    intro rs
    induction rs with
    | nil => intro _ _ h; simp at h
    | cons q rest ih =>
      intro hw hp h
      obtain ⟨hq, hrest⟩ := List.pairwise_cons.mp hp
      have hwq := hw q (List.mem_cons_self ..)
      rw [List.findSome?_cons] at h
      split at h
      · rename_i p' hp'
        cases h
        obtain ⟨-, t', h2, h3⟩ := Tree.firstMerge_step q.2 hwq.1 hwq.2 hp'
        refine ⟨(q.1, t') :: rest, by simp only [updateRoots, h2], ?_⟩
        simp only [List.map_cons, List.sum_cons]; omega
      · obtain ⟨rs', h1, h2⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hrest h
        have hno : q.2.update p (Step.apply s.minOrder (.merge p)) q.1.offset q.1.order = none := by
          rcases hu : q.2.update p (Step.apply s.minOrder (.merge p)) q.1.offset q.1.order with _ | t'
          · rfl
          · have := Tree.firstMerge_of_update q.2 hu
            simp_all
        refine ⟨q :: rs', by simp only [updateRoots, hno, h1, Option.map_some], ?_⟩
        simp only [List.map_cons, List.sum_cons]; omega
  obtain ⟨rs', h1, h2⟩ := key s.roots (fun q hq => hs.root hq) (roots_pairwise hs) h
  have hc : commit s (.merge p) = .ok { s with roots := rs' } := by
    unfold commit; simp only [Step.target, h1]
  have hspec := commit_spec hs hc
  exact ⟨_, hc, hspec.1, hspec.2.1, hspec.2.2.2.1, h2⟩

/-- `nextMerge` misses nothing: when it names none, no merge can be made. -/
theorem nextMerge_none {s : State} (h : nextMerge s = none) (p : Block) :
    commit s (.merge p) = .error .notFree := by
  have key : ∀ rs : List (Block × Tree),
      rs.findSome? (fun (r, t) => t.firstMerge r.offset r.order) = none →
      updateRoots p (Step.apply s.minOrder (.merge p)) rs = none := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons q rest ih =>
      intro h
      rw [List.findSome?_eq_none_iff] at h
      have h1 := h q (List.mem_cons_self ..)
      have hno : q.2.update p (Step.apply s.minOrder (.merge p)) q.1.offset q.1.order = none := by
        rcases hu : q.2.update p (Step.apply s.minOrder (.merge p)) q.1.offset q.1.order with _ | t'
        · rfl
        · have := Tree.firstMerge_of_update q.2 hu
          simp_all
      have := ih (List.findSome?_eq_none_iff.mpr fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [updateRoots, hno, this, Option.map_none]
  unfold commit
  simp only [Step.target, key s.roots h]

/-- With everything given back and every merge made, the tree is as it started. -/
theorem nextMerge_restores {s : State} (hs : s.Invariant) (hl : s.live = [])
    (h : nextMerge s = none) : start s.config = .ok s := by
  have hall : ∀ q ∈ s.roots, q.2 = .free := fun q hq => by
    refine Tree.firstMerge_none ((Tree.isFree_iff q.2 q.1.offset q.1.order).mpr ?_)
      (List.findSome?_eq_none_iff.mp h q hq)
    rw [List.eq_nil_iff_forall_not_mem]
    intro b hb
    have := mem_live.mpr ⟨q, hq, hb⟩
    rw [hl] at this; cases this
  unfold start
  rw [ite_eq_left hs.1]
  obtain ⟨m, rs⟩ := s
  simp only [State.config, List.map_map, Except.ok.injEq, State.mk.injEq, true_and]
  refine (List.map_congr_left fun q hq => ?_).trans (List.map_id rs)
  have := hall q hq
  obtain ⟨r, t⟩ := q
  simp only at this
  subst this; rfl

end BlockTree
end Cada

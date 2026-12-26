-- SPDX-License-Identifier: MIT
import Cada.Spec.Heap
import Cada.Theorems.Placement
import Cada.Theorems.Pool

/-!
# Region heap: theorems

Live allocations are disjoint, inside the region, large enough and aligned; a
request inside its class budget succeeds; a refusal is true; and a bad free is
refused and changes nothing. Everything here follows from the block tree's and
the pool's own theorems plus arithmetic on slot offsets.
-/

namespace Cada.Heap

theorem Span.Disjoint.symm {a b : Span} (h : a.Disjoint b) : b.Disjoint a := Or.symm h

/-! ## Arithmetic of a route -/

theorem roundUp_spec {n a : Nat} (ha : 0 < a) : n ≤ roundUp n a ∧ a ∣ roundUp n a ∧
    roundUp n a < n + a := by
  unfold roundUp
  have h1 := Nat.div_add_mod (n + a - 1) a
  have h2 := Nat.mod_lt (n + a - 1) ha
  rw [Nat.mul_comm] at h1
  exact ⟨by omega, Nat.dvd_mul_left .., by omega⟩

theorem le_two_pow_orderFor (n : Nat) : n ≤ 2 ^ orderFor n := by
  unfold orderFor
  split
  · omega
  · have := Nat.lt_log2_self (n := n - 1)
    omega

theorem classSize_pos (c : Nat) : 0 < classSize c := by unfold classSize smallStep; omega

/-- A route is refused exactly for an alignment that is not a power of two or is
more than the region's own. -/
theorem route_refuses_iff (cfg : Config) (size align : Nat) (r : Refusal) :
    route cfg size align = .error r ↔
      (¬ ∃ j ≤ cfg.alignOrder, align = 2 ^ j) ∧ r = .badAlign := by
  unfold route
  split
  · rename_i h
    have : ∃ j ≤ cfg.alignOrder, align = 2 ^ j := ⟨_, h.2, h.1⟩
    simp only [this, not_true_eq_false, false_and, iff_false]
    split <;> simp
  · rename_i h
    have : ¬ ∃ j ≤ cfg.alignOrder, align = 2 ^ j := by
      rintro ⟨j, hj, rfl⟩
      exact h (by simp [Nat.log2_two_pow, hj])
    simp only [this, not_false_eq_true, true_and, Except.error.injEq, eq_comm]

/-- The class a small request lands in is exactly its rounded size, which is
large enough and a multiple of the alignment. -/
theorem route_small {cfg : Config} {size align c : Nat}
    (h : route cfg size align = .ok (.small c)) :
    c < classCount ∧ classSize c = roundUp (max size 1) (max align smallStep) ∧
      size ≤ classSize c ∧ align ∣ classSize c ∧ ∃ j ≤ cfg.alignOrder, align = 2 ^ j := by
  unfold route at h
  split at h
  · rename_i ha
    dsimp only at h
    split at h
    · rename_i hs
      simp only [Except.ok.injEq, Route.small.injEq] at h
      have hj : ∃ j ≤ cfg.alignOrder, align = 2 ^ j := ⟨_, ha.2, ha.1⟩
      obtain ⟨j, hj', rfl⟩ := hj
      have hpos := Nat.two_pow_pos j
      obtain ⟨h1, h2, -⟩ := roundUp_spec (n := max size 1) (a := max (2 ^ j) smallStep) (by omega)
      have h8 : smallStep ∣ max (2 ^ j) smallStep := by
        rcases Nat.lt_or_ge j 3 with h3 | h3
        · have : 2 ^ j ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.max_eq_right (by unfold smallStep; omega)]; exact Nat.dvd_refl _
        · have h4 : (2 : Nat) ^ 3 ∣ 2 ^ j := Nat.pow_dvd_pow 2 h3
          have h5 := Nat.le_of_dvd hpos h4
          rw [Nat.max_eq_left (by unfold smallStep; omega)]; exact h4
      have ha' : 2 ^ j ∣ max (2 ^ j) smallStep := by
        rcases Nat.lt_or_ge j 3 with h3 | h3
        · have : 2 ^ j ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.max_eq_right (by unfold smallStep; omega)]
          exact Nat.pow_dvd_pow (n := 3) 2 (by omega)
        · have h4 : (2 : Nat) ^ 3 ∣ 2 ^ j := Nat.pow_dvd_pow 2 h3
          have h5 := Nat.le_of_dvd hpos h4
          rw [Nat.max_eq_left (by unfold smallStep; omega)]; exact Nat.dvd_refl _
      have h8' := Nat.dvd_trans h8 h2
      have ha'' := Nat.dvd_trans ha' h2
      generalize roundUp (max size 1) (max (2 ^ j) smallStep) = r at *
      have hc : classSize c = r := by
        obtain ⟨q, rfl⟩ := h8'
        unfold classSize smallStep at *
        have : 0 < q := by omega
        rw [Nat.mul_div_cancel_left _ (by omega)] at h
        omega
      refine ⟨?_, hc, by omega, hc ▸ ha'', j, hj', rfl⟩
      unfold classSize smallStep smallMax classCount at *; omega
    · cases h
  · cases h

/-- A large request gets an order that is large enough, at least a page, and
aligned. -/
theorem route_large {cfg : Config} {size align k : Nat}
    (h : route cfg size align = .ok (.large k)) :
    cfg.region.minOrder ≤ k ∧ size ≤ 2 ^ k ∧ align ∣ 2 ^ k := by
  unfold route at h
  split at h
  · rename_i ha
    dsimp only at h
    split at h
    · cases h
    · simp only [Except.ok.injEq, Route.large.injEq] at h
      refine ⟨by omega, Nat.le_trans (le_two_pow_orderFor size)
        (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
      rw [ha.1]; exact Nat.pow_dvd_pow 2 (by omega)
  · cases h

/-! ## Slots as spans -/

theorem mem_spansFrom {z : Nat} {sp : Span} : ∀ {l : List Pool.Slot} {o : Nat},
    sp ∈ spansFrom o z l ↔ ∃ i g, l[i]? = some (.live g) ∧ sp = ⟨o + i * z, z⟩ := by
  intro l
  induction l with
  | nil => intro o; simp [spansFrom]
  | cons x rest ih =>
    intro o
    simp only [spansFrom, List.mem_append, ih]
    constructor
    · rintro (h | ⟨i, g, h, rfl⟩)
      · cases x <;> simp [Pool.Slot.isLive] at h
        rename_i g
        exact ⟨0, g, rfl, by simp [h]⟩
      · exact ⟨i + 1, g, by simpa using h, by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm z]⟩
    · rintro ⟨i, g, h, rfl⟩
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; simp [h, Pool.Slot.isLive]
      | succ i =>
        right
        exact ⟨i, g, by simpa using h, by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm z]⟩

theorem spansFrom_pairwise {z : Nat} : ∀ (l : List Pool.Slot) (o : Nat),
    (spansFrom o z l).Pairwise Span.Disjoint := by
  intro l
  induction l with
  | nil => intro o; simp [spansFrom]
  | cons x rest ih =>
    intro o
    unfold spansFrom
    refine List.pairwise_append.mpr ⟨by split <;> simp, ih _, fun a ha b hb => ?_⟩
    obtain ⟨i, g, -, rfl⟩ := mem_spansFrom.mp hb
    split at ha
    · simp only [List.mem_singleton] at ha
      subst ha
      left; simp only; omega
    · simp at ha

private theorem spansFrom_set {z : Nat} {x y : Pool.Slot} : ∀ {l : List Pool.Slot} {i o : Nat},
    l[i]? = some x →
    ((if x.isLive then [(⟨o + i * z, z⟩ : Span)] else []) ++ spansFrom o z (l.set i y)).Perm
      ((if y.isLive then [(⟨o + i * z, z⟩ : Span)] else []) ++ spansFrom o z l) := by
  intro l
  induction l with
  | nil => intro i o h; simp at h
  | cons a rest ih =>
    intro i o h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, spansFrom, Nat.zero_mul, Nat.add_zero, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have h1 := ih (o := o + z) h
      rw [show o + z + i * z = o + (i + 1) * z by rw [Nat.add_mul]; omega] at h1
      simp only [List.set_cons_succ, spansFrom, ← List.append_assoc]
      refine (List.perm_append_comm.append_right _).trans ?_
      refine List.Perm.trans ?_ (List.perm_append_comm.append_right _)
      simp only [List.append_assoc]
      exact h1.append_left _

/-- Taking a slot adds its span. -/
theorem spans_take {sl : Slab} {h : Pool.Handle} {pool : Pool.State}
    (e : Pool.take sl.pool = .ok (h, pool)) :
    Slab.spans { sl with pool } |>.Perm
      (⟨sl.block.offset + h.index * classSize sl.cls, classSize sl.cls⟩ :: sl.spans) := by
  obtain ⟨h1, -, rfl⟩ := Pool.take_ok e
  simpa [Slab.spans, Pool.Slot.isLive] using spansFrom_set (z := classSize sl.cls)
    (o := sl.block.offset) (y := .live h.generation) h1

/-- Releasing a slot removes its span. -/
theorem spans_release {sl : Slab} {i : Nat} {pool : Pool.State}
    (e : Pool.release sl.pool i = .ok pool) :
    sl.spans.Perm (⟨sl.block.offset + i * classSize sl.cls, classSize sl.cls⟩ ::
      Slab.spans { sl with pool }) := by
  obtain ⟨g, h1, rfl⟩ := Pool.release_ok e
  have hn : (sl.pool.kind.next g).isLive = false := by
    unfold Pool.Kind.next
    split
    · rfl
    · split <;> rfl
  have := spansFrom_set (z := classSize sl.cls) (o := sl.block.offset)
    (y := sl.pool.kind.next g) h1
  rw [hn] at this
  simpa [Slab.spans, Pool.Slot.isLive] using this.symm

theorem spans_eq_nil {sl : Slab} (h : sl.pool.liveCount = 0) : sl.spans = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro sp hsp
  obtain ⟨i, g, hg, -⟩ := mem_spansFrom.mp hsp
  exact absurd (List.countP_eq_zero.mp h _ (List.mem_of_getElem? hg)) (by simp [Pool.Slot.isLive])

theorem fresh_pool {cfg : Config} (hv : cfg.Valid) {c : Nat} (hc : c < classCount) (b : Block) :
    (Slab.fresh cfg c b).pool.Invariant ∧ (Slab.fresh cfg c b).pool.freeCount = cfg.slots c ∧
      (Slab.fresh cfg c b).pool.liveCount = 0 := by
  obtain ⟨-, h1, h2⟩ := hv.2 c hc
  have hs : Pool.start .plain (cfg.slots c) = .ok (Slab.fresh cfg c b).pool := by
    simp [Pool.start, h1, h2, Slab.fresh, Pool.Kind.last, Pool.generations]
  obtain ⟨g1, -, g3, g4⟩ := Pool.start_spec hs
  have := Pool.counts_conserved (Slab.fresh cfg c b).pool
  exact ⟨g1, g4, by omega⟩

theorem Slab.Ok.span_inside {cfg : Config} {sl : Slab} (h : sl.Ok cfg) {sp : Span}
    (hsp : sp ∈ sl.spans) : sp.Inside sl.block := by
  obtain ⟨i, g, hg, rfl⟩ := mem_spansFrom.mp hsp
  have hi : i < cfg.slots sl.cls := by
    rw [← h.2.2.2.2]; exact (List.getElem?_eq_some_iff.mp hg).1
  have h1 : (i + 1) * classSize sl.cls ≤ 2 ^ cfg.slabOrder sl.cls :=
    Nat.le_trans (Nat.mul_le_mul_right _ hi) (Nat.div_mul_le_self _ _)
  rw [Nat.add_mul, Nat.one_mul] at h1
  refine ⟨Nat.le_add_right .., ?_⟩
  simp only [Block.stop, Block.size, h.2.1]; omega

/-! ## Geometry of the whole heap -/

theorem Span.Inside.disjoint {a b : Span} {x y : Block} (ha : a.Inside x) (hb : b.Inside y)
    (h : x.Disjoint y) : a.Disjoint b := by
  unfold Span.Inside Block.Disjoint Span.Disjoint at *; omega

theorem block_span_inside (b : Block) : Span.Inside ⟨b.offset, b.size⟩ b :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- Live allocations are pairwise disjoint. -/
theorem live_pairwise {s : State} (hs : s.Invariant) : s.live.Pairwise Span.Disjoint := by
  obtain ⟨-, ht, -, hp, hsl, -⟩ := hs
  have hb := (hp.pairwise_iff Block.Disjoint.symm).mp (BlockTree.live_pairwise ht)
  obtain ⟨h1, h2, h3⟩ := List.pairwise_append.mp hb
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun sl _ => spansFrom_pairwise _ _, ?_⟩
    exact (List.pairwise_map.mp h1).imp_of_mem fun ha hb hab x hx y hy =>
      ((hsl _ ha).span_inside hx).disjoint ((hsl _ hb).span_inside hy) hab
  · exact List.pairwise_map.mpr (h2.imp fun hab =>
      (block_span_inside _).disjoint (block_span_inside _) hab)
  · intro a ha b hb
    obtain ⟨sl, hm, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact ((hsl _ hm).span_inside ha).disjoint (block_span_inside _)
      (h3 _ (List.mem_map_of_mem hm) _ hx)

/-- Every live allocation is inside one root of the region. -/
theorem live_inside {s : State} (hs : s.Invariant) {sp : Span} (h : sp ∈ s.live) :
    ∃ r ∈ s.config.region.roots, sp.Inside r := by
  obtain ⟨-, ht, hc, hp, hsl, -⟩ := hs
  have key : ∃ b ∈ s.tree.live, sp.Inside b := by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨sl, hm, h⟩ := List.mem_flatMap.mp h
      exact ⟨sl.block, hp.symm.subset (List.mem_append_left _ (List.mem_map_of_mem hm)),
        (hsl _ hm).span_inside h⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      exact ⟨b, hp.symm.subset (List.mem_append_right _ hb), block_span_inside b⟩
  obtain ⟨b, hb, h1⟩ := key
  obtain ⟨-, ⟨r, hr, h2⟩, -⟩ := BlockTree.live_geometry ht hb
  rw [hc] at hr
  exact ⟨r, hr, Nat.le_trans h2.1 h1.1, Nat.le_trans h1.2 h2.2⟩

theorem live_pos {s : State} {sp : Span} (h : sp ∈ s.live) : 0 < sp.size := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨sl, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨i, g, -, rfl⟩ := mem_spansFrom.mp h
    exact classSize_pos _
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
    exact b.size_pos

/-- An offset names at most one live allocation. -/
theorem live_unique {s : State} (hs : s.Invariant) {a b : Span} (ha : a ∈ s.live)
    (hb : b ∈ s.live) (h : a.offset = b.offset) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hp := List.pairwise_iff_getElem.mp (live_pairwise hs)
  have h1 := live_pos ha
  have h2 := live_pos hb
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · have := hp i j hi hj hij; unfold Span.Disjoint at this; omega
  · subst hij; rfl
  · have := hp j i hj hi hij; unfold Span.Disjoint at this; omega

/-! ## Start -/

/-- A heap that starts is empty, satisfies the invariant, and keeps the
configuration it was given. -/
theorem start_spec {cfg : Config} {s : State} (h : start cfg = .ok s) :
    s.Invariant ∧ s.config = cfg ∧ s.live = [] := by
  unfold start at h
  split at h
  · rename_i hv
    split at h
    · cases h
    · rename_i placed tree e
      cases h
      obtain ⟨h1, h2, h3, h4, h5⟩ := BlockTree.place_spec e
      have hd : ∀ p ∈ placed, p.1.tag < classCount ∧ p.1.order = cfg.slabOrder p.1.tag := by
        intro p hp
        have := h1.subset (List.mem_map_of_mem hp)
        obtain ⟨c, hc, hr⟩ := List.mem_flatMap.mp this
        obtain ⟨-, hr⟩ := List.mem_replicate.mp hr
        rw [hr]; exact ⟨List.mem_range.mp hc, rfl⟩
      refine ⟨⟨hv, h3, h4, ?_, ?_, ?_⟩, rfl, ?_⟩
      · simpa [Slab.fresh, Function.comp_def] using h5
      · intro sl hsl
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsl
        obtain ⟨g1, g2⟩ := hd p hp
        exact ⟨g1, (h2 p hp).trans g2, (fresh_pool hv g1 p.2).1, rfl,
          by simp [Slab.fresh, Pool.State.capacity]⟩
      · intro c hc
        have e1 : (State.slabCount ⟨cfg, tree, placed.map fun (d, b) => .fresh cfg d.tag b, []⟩ c) =
            cfg.reserve.countP (·.tag = c) := by
          rw [← h1.countP_eq]
          simp [State.slabCount, List.countP_map, Function.comp_def, Slab.fresh]
        rw [e1]
        have hsub : (List.replicate (cfg.reserved c) (⟨c, cfg.slabOrder c⟩ : BlockTree.Demand)).Sublist
            cfg.reserve := List.sublist_flatten_of_mem
              (List.mem_map_of_mem (f := fun c => List.replicate (cfg.reserved c)
                (⟨c, cfg.slabOrder c⟩ : BlockTree.Demand)) (List.mem_range.mpr hc))
        have := hsub.countP_le (p := fun d => decide (d.tag = c))
        simpa [List.countP_replicate] using this
      · simp only [State.live, List.map_nil, List.append_nil, List.flatMap_eq_nil_iff]
        intro sl hsl
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsl
        exact spans_eq_nil (fresh_pool hv (hd p hp).1 p.2).2.2
  · cases h

/-- With a valid configuration, start succeeds exactly when the reserved slabs
fit the region by size, largest first. -/
theorem start_ok_iff {cfg : Config} (hv : cfg.Valid) :
    (∃ s, start cfg = .ok s) ↔ BlockTree.Fits cfg.region cfg.reserve := by
  have hmin : ∀ d ∈ cfg.reserve, cfg.region.minOrder ≤ d.order := by
    intro d hd
    obtain ⟨c, hc, hr⟩ := List.mem_flatMap.mp hd
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hr
    exact (hv.2 c (List.mem_range.mp hc)).1
  have h := BlockTree.place_ok_iff hv.1 cfg.reserve
  unfold start
  rw [ite_eq_left hv]
  constructor
  · rintro ⟨s, e⟩
    rcases hp : BlockTree.place cfg.region cfg.reserve with r | r
    · rw [hp] at e; cases e
    · exact (h.mp ⟨r, hp⟩).2
  · intro hf
    obtain ⟨⟨placed, tree⟩, hr⟩ := h.mpr ⟨hmin, hf⟩
    rw [hr]; exact ⟨_, rfl⟩

/-! ## Taking a slot -/

theorem takeSlot_some {c : Nat} {span : Span} : ∀ {slabs slabs' : List Slab},
    takeSlot c slabs = some (span, slabs') →
    ∃ pre sl post h pool, slabs = pre ++ sl :: post ∧ slabs' = pre ++ { sl with pool } :: post ∧
      sl.cls = c ∧ Pool.take sl.pool = .ok (h, pool) ∧
      span = ⟨sl.block.offset + h.index * classSize c, classSize c⟩ := by
  intro slabs
  induction slabs with
  | nil => intro slabs' h; simp [takeSlot] at h
  | cons sl rest ih =>
    intro slabs' h
    unfold takeSlot at h
    split at h
    · rename_i hd pool e
      split at e
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], sl, rest, hd, pool, rfl, rfl, hc, e, rfl⟩
      · cases e
    · obtain ⟨⟨sp, slabs''⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨pre, sl', post, hd, pool, rfl, rfl, h3⟩ := ih h1
      exact ⟨sl :: pre, sl', post, hd, pool, rfl, rfl, h3⟩

theorem takeSlot_none {c : Nat} : ∀ {slabs : List Slab},
    takeSlot c slabs = none ↔ ∀ sl ∈ slabs, sl.cls = c → sl.pool.freeCount = 0 := by
  intro slabs
  induction slabs with
  | nil => simp [takeSlot]
  | cons sl rest ih =>
    unfold takeSlot
    split
    · rename_i hd pool e
      split at e
      · rename_i hc
        simp only [reduceCtorEq, false_iff]
        intro h
        have := (Pool.take_refuses_iff sl.pool .exhausted).mpr ⟨h sl (List.mem_cons_self ..) hc, rfl⟩
        rw [this] at e; cases e
      · cases e
    · rename_i r e
      simp only [Option.map_eq_none_iff, ih, List.mem_cons, forall_eq_or_imp]
      refine ⟨fun h => ⟨fun hc => ?_, h⟩, fun h => h.2⟩
      rw [ite_eq_left hc] at e
      exact ((Pool.take_refuses_iff _ _).mp e).1

/-- Taking a slot keeps the invariant and adds one allocation. -/
theorem takeSlot_spec {s : State} (hs : s.Invariant) {c : Nat} {span : Span} {slabs : List Slab}
    (h : takeSlot c s.slabs = some (span, slabs)) :
    State.Invariant { s with slabs } ∧ (State.live { s with slabs }).Perm (span :: s.live) ∧
      span.size = classSize c ∧
      ∃ i, ∃ b : Block, b.Aligned ∧ b.order = s.config.slabOrder c ∧
        span.offset = b.offset + i * classSize c := by
  obtain ⟨pre, sl, post, hd, pool, h1, rfl, rfl, e, rfl⟩ := takeSlot_some h
  obtain ⟨hv, ht, hc, hp, hsl, hr⟩ := hs
  have hm : sl ∈ s.slabs := by rw [h1]; simp
  have hok := hsl sl hm
  have hstep := Pool.take_step e
  refine ⟨⟨hv, ht, hc, ?_, ?_, ?_⟩, ?_, rfl, hd.index, sl.block, ?_, hok.2.1, rfl⟩
  · simpa [h1] using hp
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hsl x (by rw [h1]; simp [hx])
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hok.1, hok.2.1, (hstep.2 hok.2.2.1).1, hstep.1.1.trans hok.2.2.2.1,
          hstep.1.2.1.trans hok.2.2.2.2⟩
      · exact hsl x (by rw [h1]; simp [hx])
  · intro c hc
    have := hr c hc
    simpa [State.slabCount, h1, List.countP_cons] using this
  · have := spans_take e
    simp only [State.live, h1, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    refine ((this.append_right _).append_left _).trans ?_
    simp only [List.cons_append]
    exact List.perm_middle
  · exact (BlockTree.live_geometry ht (hp.symm.subset
      (List.mem_append_left _ (List.mem_map_of_mem hm)))).1

/-- A new slab keeps the invariant and adds no allocation. -/
theorem addSlab_spec {s : State} (hs : s.Invariant) {c : Nat} (hc : c < classCount) {b : Block}
    {tree : BlockTree.State} (h : BlockTree.take s.tree (s.config.slabOrder c) = .ok (b, tree)) :
    State.Invariant { s with tree, slabs := .fresh s.config c b :: s.slabs } ∧
      State.live { s with tree, slabs := .fresh s.config c b :: s.slabs } = s.live := by
  obtain ⟨hv, ht, hcfg, hp, hsl, hr⟩ := hs
  have hspec := BlockTree.take_spec ht (s.config.slabOrder c)
  rw [h] at hspec
  obtain ⟨-, h2, -, h3, h4, h5⟩ := hspec
  have hf := fresh_pool hv hc b
  refine ⟨⟨hv, h3, h4.trans hcfg, ?_, ?_, ?_⟩, ?_⟩
  · exact h5.trans (hp.cons b)
  · intro sl hsl'
    rcases List.mem_cons.mp hsl' with rfl | hsl'
    · exact ⟨hc, h2, hf.1, rfl, by simp [Slab.fresh, Pool.State.capacity]⟩
    · exact hsl sl hsl'
  · intro c' hc'
    have := hr c' hc'
    simp only [State.slabCount, List.countP_cons] at this ⊢; omega
  · simp [State.live, spans_eq_nil hf.2.2]

/-! ## Allocation -/

/-- What a successful allocation returns and does. That the new span is inside
the region and clear of every other one follows from `live_inside` and
`live_pairwise` on the new state. -/
theorem alloc_spec {s s' : State} (hs : s.Invariant) {size align : Nat} {span : Span}
    (h : alloc s size align = .ok (span, s')) :
    s'.Invariant ∧ s'.config = s.config ∧ s'.live.Perm (span :: s.live) ∧
      size ≤ span.size ∧ align ∣ span.offset := by
  have small : ∀ {c : Nat}, route s.config size align = .ok (.small c) → ∀ {t : State},
      t.config = s.config → t.Invariant → ∀ {span slabs}, takeSlot c t.slabs = some (span, slabs) →
      State.Invariant { t with slabs } ∧ (State.live { t with slabs }).Perm (span :: t.live) ∧
        size ≤ span.size ∧ align ∣ span.offset := by
    intro c hr t htc ht span slabs hsl
    obtain ⟨g1, -, g3, g4, j, -, g5⟩ := route_small hr
    obtain ⟨k1, k2, k3, i, b, k4, k5, k6⟩ := takeSlot_spec ht hsl
    refine ⟨k1, k2, k3 ▸ g3, ?_⟩
    rw [k6]
    refine Nat.dvd_add ?_ (Nat.dvd_trans g4 (Nat.dvd_mul_left ..))
    have hslots := (ht.1.2 c g1).2.1
    have hle : classSize c ≤ 2 ^ t.config.slabOrder c := by
      refine Nat.le_of_not_lt fun hlt => ?_
      rw [Config.slots, Nat.div_eq_of_lt hlt] at hslots; omega
    have hal := Nat.le_trans (Nat.le_of_dvd (classSize_pos c) g4) hle
    have hdvd : align ∣ 2 ^ t.config.slabOrder c := by
      rw [g5] at hal ⊢
      exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by omega)).mp hal)
    refine Nat.dvd_trans hdvd ?_
    rw [← k5]; exact Nat.dvd_of_mod_eq_zero k4
  unfold alloc at h
  split at h
  · cases h
  · rename_i c hr
    split at h
    · rename_i sp slabs hsl
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := small hr rfl hs hsl
      exact ⟨h1, rfl, h2, h3⟩
    · split at h
      · cases h
      · rename_i b tree ht
        split at h
        · rename_i sp slabs hsl
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨g1, g2⟩ := addSlab_spec hs (route_small hr).1 ht
          obtain ⟨h1, h2, h3⟩ := small hr (t := { s with tree, slabs := _ }) rfl g1 hsl
          exact ⟨h1, rfl, g2 ▸ h2, h3⟩
        · cases h
  · rename_i k hr
    split at h
    · cases h
    · rename_i b tree ht
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨-, g2, g3⟩ := route_large hr
      obtain ⟨hv, hti, hcfg, hp, hsl, hrs⟩ := hs
      have hspec := BlockTree.take_spec hti k
      rw [ht] at hspec
      obtain ⟨-, h2, h2', h3, h4, h5⟩ := hspec
      refine ⟨⟨hv, h3, h4.trans hcfg, ?_, hsl, hrs⟩, rfl, ?_, ?_, ?_⟩
      · exact h5.trans ((hp.cons b).trans List.perm_middle.symm)
      · simp only [State.live, List.map_cons]; exact List.perm_middle
      · simpa [Block.size, h2] using g2
      · refine Nat.dvd_trans g3 ?_
        rw [← h2]; exact Nat.dvd_of_mod_eq_zero h2'.1

/-- A small request is refused only when no slab of its class has a free slot
and no block for a new slab exists, even after merging. -/
theorem alloc_small_refuses_iff {s : State} (hs : s.Invariant) {size align c : Nat}
    (hr : route s.config size align = .ok (.small c)) (r : Refusal) :
    alloc s size align = .error r ↔
      (∀ sl ∈ s.slabs, sl.cls = c → sl.pool.freeCount = 0) ∧
      (¬ ∃ b : Block, b.order = s.config.slabOrder c ∧ s.tree.Available b) ∧ r = .exhausted := by
  have hc := (route_small hr).1
  have hmin : s.tree.minOrder ≤ s.config.slabOrder c := by
    have h1 := (hs.1.2 c hc).1
    have h2 : s.tree.minOrder = s.config.region.minOrder :=
      congrArg BlockTree.Config.minOrder hs.2.2.1
    omega
  have hiff := BlockTree.take_ok_iff hs.2.1 (s.config.slabOrder c)
  unfold alloc
  rw [hr]
  dsimp only
  split
  · rename_i e
    simp only [reduceCtorEq, false_iff]
    rintro ⟨h, -⟩
    rw [takeSlot_none.mpr h] at e; cases e
  · rename_i e
    have h0 := takeSlot_none.mp e
    split
    · rename_i r' e'
      have : ¬ ∃ b : Block, b.order = s.config.slabOrder c ∧ s.tree.Available b := by
        intro h
        obtain ⟨b, t, e''⟩ := hiff.mpr ⟨hmin, h⟩
        rw [e''] at e'; cases e'
      simp only [Except.error.injEq]
      exact ⟨fun h => ⟨h0, this, h.symm⟩, fun h => h.2.2.symm⟩
    · rename_i b tree e'
      have havail := (hiff.mp ⟨b, tree, e'⟩).2
      split
      · simp only [reduceCtorEq, false_iff]
        exact fun h => h.2.1 havail
      · rename_i e''
        exfalso
        have h1 := takeSlot_none.mp e'' _ (List.mem_cons_self ..) rfl
        rw [(fresh_pool hs.1 hc b).2.1] at h1
        have := (hs.1.2 c hc).2.1
        omega

/-- A large request is refused only when no block of its order exists, even
after merging. -/
theorem alloc_large_refuses_iff {s : State} (hs : s.Invariant) {size align k : Nat}
    (hr : route s.config size align = .ok (.large k)) (r : Refusal) :
    alloc s size align = .error r ↔
      (¬ ∃ b : Block, b.order = k ∧ s.tree.Available b) ∧ r = .exhausted := by
  have hmin : s.tree.minOrder ≤ k := by
    have h1 := (route_large hr).1
    have h2 : s.tree.minOrder = s.config.region.minOrder :=
      congrArg BlockTree.Config.minOrder hs.2.2.1
    omega
  have hiff := BlockTree.take_ok_iff hs.2.1 k
  unfold alloc
  rw [hr]
  dsimp only
  split
  · rename_i r' e
    have : ¬ ∃ b : Block, b.order = k ∧ s.tree.Available b := by
      intro h
      obtain ⟨b, t, e'⟩ := hiff.mpr ⟨hmin, h⟩
      rw [e'] at e; cases e
    simp only [Except.error.injEq]
    exact ⟨fun h => ⟨this, h.symm⟩, fun h => h.2.symm⟩
  · rename_i b tree e
    simp only [reduceCtorEq, false_iff]
    exact fun h => h.1 (hiff.mp ⟨b, tree, e⟩).2

/-- The reserve covers the budget. -/
theorem budget_le_reserve {cfg : Config} (hv : cfg.Valid) {c : Nat} (hc : c < classCount) :
    cfg.budget c ≤ cfg.reserved c * cfg.slots c :=
  (roundUp_spec (n := cfg.budget c) (hv.2 c hc).2.1).1

/-- A request inside its class budget succeeds, whatever else is live. -/
theorem alloc_within_budget {s : State} (hs : s.Invariant) {size align c : Nat}
    (hr : route s.config size align = .ok (.small c))
    (hb : s.liveInClass c < s.config.budget c) :
    ∃ span s', alloc s size align = .ok (span, s') := by
  rcases h : alloc s size align with r | ⟨span, s'⟩
  · exfalso
    have hfull := ((alloc_small_refuses_iff hs hr r).mp h).1
    have hc := (route_small hr).1
    have key : ∀ slabs : List Slab, (∀ sl ∈ slabs, sl.Ok s.config) →
        (∀ sl ∈ slabs, sl.cls = c → sl.pool.freeCount = 0) →
        ((slabs.filter (·.cls = c)).map fun sl => sl.pool.liveCount).sum =
          slabs.countP (·.cls = c) * s.config.slots c := by
      intro slabs
      induction slabs with
      | nil => intro _ _; simp
      | cons sl rest ih =>
        intro h1 h2
        have h3 := ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
          (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
        by_cases hcl : sl.cls = c
        · have hok := h1 sl (List.mem_cons_self ..)
          have h4 := h2 sl (List.mem_cons_self ..) hcl
          have h5 := Pool.counts_conserved sl.pool
          have h6 := Pool.plain_never_retires hok.2.2.1 hok.2.2.2.1
          have h8 := Pool.plain_never_closes hok.2.2.1 hok.2.2.2.1
          have h7 := hok.2.2.2.2
          rw [hcl] at h7
          simp only [List.filter_cons, hcl, decide_true, ite_true, List.map_cons, List.sum_cons,
            List.countP_cons, h3, Nat.add_mul, Nat.one_mul]
          omega
        · simpa [List.filter_cons, List.countP_cons, hcl] using h3
    have h1 : s.liveInClass c = s.slabCount c * s.config.slots c := key s.slabs hs.2.2.2.2.1 hfull
    have h2 := Nat.mul_le_mul_right (s.config.slots c) (hs.2.2.2.2.2 c hc)
    have h3 := budget_le_reserve hs.1 hc
    omega
  · exact ⟨span, s', rfl⟩

/-! ## Free -/

theorem Slab.free_some {sl sl' : Slab} {o : Nat} (h : sl.free o = some sl') :
    ∃ pool, sl' = { sl with pool } ∧
      Pool.release sl.pool ((o - sl.block.offset) / classSize sl.cls) = .ok pool ∧
      sl.block.offset + (o - sl.block.offset) / classSize sl.cls * classSize sl.cls = o := by
  unfold Slab.free at h
  split at h
  · rename_i hc
    split at h
    · rename_i pool e
      cases h
      refine ⟨pool, rfl, e, ?_⟩
      rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hc.2)]; omega
    · cases h
  · cases h

theorem Slab.free_none {sl : Slab} {o : Nat} (h : sl.free o = none) :
    ∀ sp ∈ sl.spans, sp.offset ≠ o := by
  rintro sp hsp rfl
  obtain ⟨i, g, hg, rfl⟩ := mem_spansFrom.mp hsp
  obtain ⟨pool, hp⟩ := (Pool.release_accepts_iff sl.pool i).mpr ⟨g, hg⟩
  unfold Slab.free at h
  rw [ite_eq_left ⟨Nat.le_add_right .., by simp⟩] at h
  simp only [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (classSize_pos sl.cls), hp] at h
  cases h

theorem freeSlot_some {o : Nat} {sl' : Slab} : ∀ {slabs others : List Slab},
    freeSlot o slabs = some (sl', others) →
    ∃ sl, slabs.Perm (sl :: others) ∧ sl.free o = some sl' := by
  intro slabs
  induction slabs with
  | nil => intro others h; simp [freeSlot] at h
  | cons sl rest ih =>
    intro others h
    unfold freeSlot at h
    split at h
    · rename_i x hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨sl, List.Perm.refl _, hx⟩
    · obtain ⟨⟨x, o'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨y, h3, h4⟩ := ih h1
      exact ⟨y, (h3.cons sl).trans (List.Perm.swap ..), h4⟩

theorem freeSlot_none {o : Nat} : ∀ {slabs : List Slab}, freeSlot o slabs = none →
    ∀ sl ∈ slabs, sl.free o = none := by
  intro slabs
  induction slabs with
  | nil => simp
  | cons sl rest ih =>
    intro h
    unfold freeSlot at h
    split at h
    · cases h
    · rename_i hn
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hn
      · exact ih (Option.map_eq_none_iff.mp h) x hx

/-- What a free does: accepted, it removes exactly the allocation that starts at
the offset; refused, there was none. -/
theorem free_spec {s : State} (hs : s.Invariant) (o : Nat) :
    match free s o with
    | .ok s' => s'.Invariant ∧ s'.config = s.config ∧
        ∃ span, span.offset = o ∧ s.live.Perm (span :: s'.live)
    | .error r => r = .notLive ∧ ∀ span ∈ s.live, span.offset ≠ o := by
  obtain ⟨hv, ht, hcfg, hp, hsl, hr⟩ := hs
  have give : ∀ {b : Block} {l : List Block}, s.tree.live.Perm (b :: l) →
      ∃ tree, BlockTree.release s.tree b = .ok tree ∧ tree.Invariant ∧
        tree.config = s.config.region ∧ tree.live.Perm l := by
    intro b l hb
    obtain ⟨tree, e⟩ := (BlockTree.release_accepts_iff ht b).mpr
      (hb.symm.subset (List.mem_cons_self ..))
    obtain ⟨h1, h2, h3⟩ := BlockTree.commit_spec ht e
    exact ⟨tree, e, h1, h2.trans hcfg, (h3.1.symm.trans hb).cons_inv⟩
  rcases e : freeSlot o s.slabs with _ | ⟨sl', others⟩
  case some =>
    obtain ⟨sl, hperm, hf⟩ := freeSlot_some e
    obtain ⟨pool, rfl, hrel, hoff⟩ := Slab.free_some hf
    have hm : sl ∈ s.slabs := hperm.symm.subset (List.mem_cons_self ..)
    have hoth : ∀ x ∈ others, x.Ok s.config :=
      fun x hx => hsl x (hperm.symm.subset (List.mem_cons_of_mem _ hx))
    have hok := hsl sl hm
    have hstep := Pool.release_step hrel
    have hspans := spans_release hrel
    rw [hoff] at hspans
    have hlive : s.live.Perm (⟨o, classSize sl.cls⟩ :: (Slab.spans { sl with pool } ++
        (others.flatMap Slab.spans ++ s.large.map fun b => ⟨b.offset, b.size⟩))) := by
      have h1 : (s.slabs.flatMap Slab.spans).Perm (sl.spans ++ others.flatMap Slab.spans) := by
        simpa using hperm.flatMap_right Slab.spans
      have h2 := (h1.trans (hspans.append_right _)).append_right
        (s.large.map fun b => (⟨b.offset, b.size⟩ : Span))
      simpa [State.live] using h2
    have hblocks : s.tree.live.Perm (sl.block :: (others.map (·.block) ++ s.large)) := by
      refine hp.trans ?_
      simpa using (hperm.map (·.block)).append_right s.large
    have hcount : ∀ c, s.slabCount c = others.countP (·.cls = c) + if sl.cls = c then 1 else 0 := by
      intro c
      unfold State.slabCount
      rw [hperm.countP_eq, List.countP_cons]
      simp
    by_cases hd : pool.liveCount = 0 ∧ s.config.reserved sl.cls < s.slabCount sl.cls
    · obtain ⟨tree, e', g1, g2, g3⟩ := give hblocks
      have hfree : free s o = .ok { s with tree, slabs := others } := by
        unfold free; simp only [e, hd, and_self, ite_true, e']
      rw [hfree]
      refine ⟨⟨hv, g1, g2, g3, hoth, fun c hc => ?_⟩, rfl, ⟨o, classSize sl.cls⟩, rfl, ?_⟩
      · have h1 := hr c hc
        have h2 := hcount c
        have h3 := hd.2
        change s.config.reserved c ≤ others.countP (·.cls = c)
        split at h2
        · rename_i heq; subst heq; omega
        · omega
      · rw [spans_eq_nil hd.1] at hlive
        simpa [State.live] using hlive
    · have hfree : free s o = .ok { s with slabs := { sl with pool } :: others } := by
        unfold free; simp only [e, ite_eq_right hd]
      rw [hfree]
      refine ⟨⟨hv, ht, hcfg, by simpa using hblocks, ?_, fun c hc => ?_⟩, rfl,
        ⟨o, classSize sl.cls⟩, rfl, by simpa [State.live] using hlive⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hok.1, hok.2.1, hstep.2 hok.2.2.1, hstep.1.1.trans hok.2.2.2.1,
            hstep.1.2.1.trans hok.2.2.2.2⟩
        · exact hoth x hx
      · have h1 := hr c hc
        rw [hcount c] at h1
        simpa [State.slabCount, List.countP_cons] using h1
  case none =>
    have hsmall : ∀ span ∈ s.slabs.flatMap Slab.spans, span.offset ≠ o := by
      intro sp hsp
      obtain ⟨sl, hm, hsp⟩ := List.mem_flatMap.mp hsp
      exact Slab.free_none (freeSlot_none e sl hm) sp hsp
    rcases hfind : s.large.find? (·.offset = o) with _ | b
    · have hfree : free s o = .error .notLive := by unfold free; simp only [e, hfind]
      rw [hfree]
      refine ⟨rfl, fun sp hsp => ?_⟩
      rcases List.mem_append.mp hsp with hsp | hsp
      · exact hsmall sp hsp
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hsp
        simpa using List.find?_eq_none.mp hfind b hb
    · have hb := List.mem_of_find?_eq_some hfind
      have hbo : b.offset = o := by simpa using List.find?_some hfind
      have hlp := List.perm_cons_erase hb
      obtain ⟨tree, e', g1, g2, g3⟩ := give (b := b) (l := s.slabs.map (·.block) ++ s.large.erase b)
        (hp.trans ((hlp.append_left _).trans List.perm_middle))
      have hfree : free s o = .ok { s with tree, large := s.large.erase b } := by
        unfold free; simp only [e, hfind, e']
      rw [hfree]
      refine ⟨⟨hv, g1, g2, g3, hsl, hr⟩, rfl, ⟨b.offset, b.size⟩, hbo, ?_⟩
      simp only [State.live]
      refine ((hlp.map _).append_left _).trans ?_
      simp only [List.map_cons]
      exact List.perm_middle

/-- Free is accepted exactly for the first byte of a live allocation. -/
theorem free_accepts_iff {s : State} (hs : s.Invariant) (o : Nat) :
    (∃ s', free s o = .ok s') ↔ ∃ span ∈ s.live, span.offset = o := by
  have h := free_spec hs o
  constructor
  · rintro ⟨s', e⟩
    rw [e] at h
    obtain ⟨-, -, sp, h1, h2⟩ := h
    exact ⟨sp, h2.symm.subset (List.mem_cons_self ..), h1⟩
  · rintro ⟨sp, h1, h2⟩
    rcases e : free s o with r | s'
    · rw [e] at h; exact absurd h2 (h.2 sp h1)
    · exact ⟨s', rfl⟩

/-- The usable size is the size of the allocation that starts there. -/
theorem usableSize_ok_iff {s : State} (hs : s.Invariant) (o n : Nat) :
    usableSize s o = .ok n ↔ (⟨o, n⟩ : Span) ∈ s.live := by
  unfold usableSize
  split
  · rename_i sp hf
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : sp.offset = o := by simpa using List.find?_some hf
    simp only [Except.ok.injEq]
    constructor
    · rintro rfl; rw [← h2]; exact h1
    · intro h; rw [live_unique hs h1 h h2]
  · rename_i hf
    simp only [reduceCtorEq, false_iff]
    intro h
    simpa using List.find?_eq_none.mp hf _ h

/-! ## What Lean's runtime needs -/

/-- For the sizes and alignment Lean's runtime asks for, the usable size is the
request rounded up to 8 bytes and nothing more. -/
theorem alloc_small_exact {s s' : State} {size : Nat} {span : Span}
    (hpos : 0 < size) (hmax : size ≤ smallMax) (h : alloc s size smallStep = .ok (span, s')) :
    span.size = roundUp size smallStep := by
  have hr : ∃ c, route s.config size smallStep = .ok (.small c) := by
    rcases hr : route s.config size smallStep with r | c | k
    · unfold alloc at h; rw [hr] at h; cases h
    · exact ⟨c, rfl⟩
    · exfalso
      unfold route at hr
      split at hr
      · dsimp only at hr
        split at hr
        · cases hr
        · rename_i hgt
          have : roundUp (max size 1) (max smallStep smallStep) ≤ smallMax := by
            rw [Nat.max_self, Nat.max_eq_left hpos]
            obtain ⟨-, ⟨q, hq⟩, h3⟩ := roundUp_spec (n := size) (a := smallStep) (by decide)
            unfold smallStep smallMax at *; omega
          exact hgt this
      · cases hr
  obtain ⟨c, hr⟩ := hr
  have h1 := (route_small hr).2.1
  rw [Nat.max_self, Nat.max_eq_left hpos] at h1
  have key : ∀ {t : State} {sp slabs}, takeSlot c t.slabs = some (sp, slabs) →
      sp.size = classSize c := by
    intro t sp slabs e
    obtain ⟨_, _, _, _, _, -, -, -, -, rfl⟩ := takeSlot_some e
    rfl
  rw [← h1]
  unfold alloc at h
  rw [hr] at h
  dsimp only at h
  split at h
  · rename_i e
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact key e
  · split at h
    · cases h
    · rename_i b tree _
      split at h
      · rename_i e
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        exact key (t := { s with slabs := .fresh s.config c b :: s.slabs }) e
      · cases h

/-- Offsets become addresses: with the region mapped as the configuration
promises, the address is aligned too. -/
theorem address_aligned {cfg : Config} {base size align offset : Nat} {r : Route}
    (hbase : 2 ^ cfg.alignOrder ∣ base) (hr : route cfg size align = .ok r)
    (ho : align ∣ offset) : align ∣ base + offset := by
  refine Nat.dvd_add (Nat.dvd_trans ?_ hbase) ho
  unfold route at hr
  split at hr
  · rename_i h; rw [h.1]; exact Nat.pow_dvd_pow 2 h.2
  · cases hr

/-! ## The interface -/

/-- A refused call changes nothing. -/
theorem exec_refused {s : State} {req : Request} {r : Refusal} (h : (exec s req).2 = .refused r) :
    (exec s req).1 = s := by
  cases req <;> simp only [exec] at h ⊢ <;> split <;> simp_all

/-- No call, valid or not, can break the invariant or alter the
configuration. -/
theorem exec_invariant {s : State} (hs : s.Invariant) (req : Request) :
    (exec s req).1.Invariant ∧ (exec s req).1.config = s.config := by
  cases req with
  | alloc size align =>
    rcases e : alloc s size align with r | ⟨sp, s'⟩
    · simpa [exec, e] using hs
    · have := alloc_spec hs e
      simpa [exec, e] using ⟨this.1, this.2.1⟩
  | free o =>
    have := free_spec hs o
    rcases e : free s o with r | s'
    · simpa [exec, e] using hs
    · rw [e] at this
      simpa [exec, e] using ⟨this.1, this.2.1⟩
  | usableSize o => rcases e : usableSize s o with r | n <;> simpa [exec, e] using hs

end Cada.Heap

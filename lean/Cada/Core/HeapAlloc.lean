-- SPDX-License-Identifier: MIT
import Cada.Core.HeapTake

/-!
# Region heap: allocating

A request of up to 4096 bytes takes a slot of its class. A larger one takes a block.
-/

namespace Cada.Core.Heap

open Cada.Core.BlockTree
open Cada.Heap (Slab State Config Route route roundUp orderFor)

/-! ## Where a request goes -/

/-- An alignment the heap grants: a power of two that is no more than the region's. -/
@[inline] def alignOk (ao align : UInt64) : Bool :=
  align ≠ 0 && align &&& (align - 1) = 0 && align >>> ao ≤ 1

/-- The class of a small request. -/
@[inline] def classFor (size align : UInt64) : UInt64 :=
  let a := (if align < 8 then 8 else align) - 1
  let x := (if size = 0 then 1 else size) + a
  ((x - (x &&& a)) >>> 3) - 1

/-- The least order, from `k` on, of a block of at least `x` bytes, or 64. -/
def orderFrom (x k : UInt64) : UInt64 :=
  if hk : k < 64 then if x ≤ single k then k else orderFrom x (k + 1) else k
termination_by 64 - k.toNat
decreasing_by
  have hk' : k.toNat < 64 := hk
  rw [UInt64.toNat_add]; simp; omega

theorem alignOk_iff {ao align : UInt64} (h : ao.toNat ≤ 63) : alignOk ao align = true ↔
    align.toNat = 2 ^ Nat.log2 align.toNat ∧ Nat.log2 align.toNat ≤ ao.toNat := by
  have hp : align ≠ 0 ∧ align &&& (align - 1) = 0 ↔ align.toNat = 2 ^ Nat.log2 align.toNat := by
    have h1 := Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo (n := align.toNat)
    have h2 : (align ≠ 0 ∧ align &&& (align - 1) = 0) ↔
        (align.toNat ≠ 0 ∧ align.toNat &&& (align.toNat - 1) = 0) := by
      constructor
      · rintro ⟨a, b⟩
        have a' : align.toNat ≠ 0 := fun x => a (eq_zero_iff.mpr x)
        refine ⟨a', ?_⟩
        have := congrArg UInt64.toNat b
        rwa [UInt64.toNat_and, pred_toNat (by omega)] at this
      · rintro ⟨a, b⟩
        refine ⟨fun x => a (eq_zero_iff.mp x), UInt64.toNat_inj.mp ?_⟩
        rw [UInt64.toNat_and, pred_toNat (by omega)]; exact b
    rw [h2, h1]
    constructor
    · rintro ⟨k, hk⟩; rw [hk, Nat.log2_two_pow]
    · intro h; exact ⟨_, h⟩
  unfold alignOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq]
  have hp' := hp
  simp only [ne_eq] at hp'
  rw [hp']
  refine and_congr_right fun h1 => ?_
  rw [UInt64.le_iff_toNat_le, toNat_shr (by omega)]
  generalize Nat.log2 align.toNat = k at h1
  rw [h1]
  simp only [UInt64.reduceToNat]
  constructor
  · intro h2
    refine Nat.le_of_not_lt fun h3 => ?_
    rw [Nat.pow_div (by omega) (by decide)] at h2
    have : 2 ^ 1 ≤ 2 ^ (k - ao.toNat) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro h2
    exact Nat.div_le_of_le_mul (by
      rw [Nat.mul_one]; exact Nat.pow_le_pow_right (by decide) h2)

theorem roundUp_eq {n k : Nat} : roundUp n (2 ^ k) =
    (n + (2 ^ k - 1)) - ((n + (2 ^ k - 1)) &&& (2 ^ k - 1)) := by
  have := Nat.two_pow_pos k
  rw [Nat.and_two_pow_sub_one_eq_mod, roundUp, show n + 2 ^ k - 1 = n + (2 ^ k - 1) by omega]
  have := Nat.div_add_mod (n + (2 ^ k - 1)) (2 ^ k)
  rw [Nat.mul_comm] at this
  omega

theorem classFor_eq {size align : UInt64} {k : Nat} (hs : size.toNat ≤ 4096)
    (ha : align.toNat = 2 ^ k) (ha' : align.toNat ≤ 4096) :
    (classFor size align).toNat = roundUp (max size.toNat 1) (max align.toNat 8) / 8 - 1 ∧
      roundUp (max size.toNat 1) (max align.toNat 8) ≤ 4096 ∧
      8 ≤ roundUp (max size.toNat 1) (max align.toNat 8) := by
  -- the alignment used is a power of two from 8 to 4096
  obtain ⟨j, hj, hj3, hj12⟩ : ∃ j, max align.toNat 8 = 2 ^ j ∧ 3 ≤ j ∧ j ≤ 12 := by
    have hk : k ≤ 12 := by
      refine Nat.le_of_not_lt fun h => ?_
      have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h
      omega
    by_cases h : k ≤ 3
    · have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) h
      exact ⟨3, by omega, by omega, by omega⟩
    · have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      exact ⟨k, by omega, by omega, hk⟩
  have h1 : 2 ^ j ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) hj12
  have h2 : 2 ^ 3 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj3
  have ea : ((if align < 8 then 8 else align) - 1 : UInt64).toNat = 2 ^ j - 1 := by
    have : (if align < 8 then 8 else align : UInt64).toNat = 2 ^ j := by
      rw [← hj]
      split
      next h => have h : align.toNat < 8 := h; simp; omega
      next h => have h : ¬ align.toNat < 8 := h; omega
    rw [pred_toNat (by omega), this]
  have es : (if size = 0 then 1 else size : UInt64).toNat = max size.toNat 1 := by
    split
    next h => rw [h]; rfl
    next h => have : size.toNat ≠ 0 := fun x => h (eq_zero_iff.mpr x); omega
  have ex : ((if size = 0 then 1 else size) + ((if align < 8 then 8 else align) - 1) : UInt64).toNat =
      max size.toNat 1 + (2 ^ j - 1) := by
    rw [UInt64.toNat_add, es, ea]; omega
  have hr := Cada.Heap.roundUp_spec (n := max size.toNat 1) (a := 2 ^ j) (by omega)
  have hle : roundUp (max size.toNat 1) (2 ^ j) ≤ 4096 := by
    obtain ⟨q, hq⟩ := hr.2.1
    have h3 : 4096 = 2 ^ j * 2 ^ (12 - j) := by
      rw [← Nat.pow_add, show j + (12 - j) = 12 by omega]
    rw [hq, h3]
    refine Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := 2 ^ j) ?_))
    rw [← hq, Nat.succ_eq_add_one, Nat.mul_add, ← h3]; omega
  have hge : 8 ≤ roundUp (max size.toNat 1) (2 ^ j) := by
    have := Nat.le_of_dvd (by omega) hr.2.1; omega
  rw [hj]
  refine ⟨?_, hle, hge⟩
  have hu := roundUp_eq (n := max size.toNat 1) (k := j)
  simp only [classFor]
  have ed : ∀ x a : UInt64, x.toNat = max size.toNat 1 + (2 ^ j - 1) → a.toNat = 2 ^ j - 1 →
      (((x - (x &&& a)) >>> 3) - 1).toNat = roundUp (max size.toNat 1) (2 ^ j) / 8 - 1 := by
    intro x a hx ha
    have h3 : (x &&& a).toNat = (max size.toNat 1 + (2 ^ j - 1)) &&& (2 ^ j - 1) := by
      rw [UInt64.toNat_and, hx, ha]
    have h4 : (x - (x &&& a)).toNat = roundUp (max size.toNat 1) (2 ^ j) := by
      rw [toNat_sub, h3, hx, hu]
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_and]; exact Nat.and_le_left
    have h5 : ((x - (x &&& a)) >>> 3).toNat = roundUp (max size.toNat 1) (2 ^ j) / 8 := by
      rw [toNat_shr (by decide), h4]; rfl
    rw [pred_toNat (by omega), h5]
  exact ed _ _ ex ea

theorem orderFor_le {n j : Nat} : orderFor n ≤ j ↔ n ≤ 2 ^ j := by
  unfold orderFor
  split
  next h => exact ⟨fun _ => by have := Nat.two_pow_pos j; omega, fun _ => Nat.zero_le _⟩
  next h =>
    have h0 : n - 1 ≠ 0 := by omega
    rw [Nat.succ_le_iff, Nat.log2_lt h0]; omega

theorem orderFrom_spec (x : UInt64) (k : UInt64) (hk : k.toNat ≤ 64) :
    (orderFrom x k).toNat = max k.toNat (orderFor x.toNat) := by
  induction k using orderFrom.induct (x := x) with
  | case1 k hk0 h =>
    have hk0' : k.toNat < 64 := hk0
    rw [orderFrom, dite_eq_left hk0, ite_eq_left h]
    rw [UInt64.le_iff_toNat_le, toNat_single hk0'] at h
    have := orderFor_le.mpr h; omega
  | case2 k hk0 h ih =>
    have hk0' : k.toNat < 64 := hk0
    have e : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [orderFrom, dite_eq_left hk0, ite_eq_right h, ih (by omega), e]
    rw [UInt64.le_iff_toNat_le, toNat_single hk0'] at h
    have := mt (orderFor_le (n := x.toNat) (j := k.toNat)).mp h; omega
  | case3 k hk0 =>
    have hk0' : ¬ k.toNat < 64 := hk0
    rw [orderFrom, dite_eq_right hk0]
    have := orderFor_le.mpr (Nat.le_of_lt x.toNat_lt); omega

/-- The core's route is the specification's. -/
theorem route_spec {cfg : Config} {ao size align mn : UInt64} (h : ao.toNat = cfg.alignOrder)
    (h63 : cfg.alignOrder ≤ 63) (hm : mn.toNat = cfg.region.minOrder) (hm' : mn.toNat ≤ 63) :
    (alignOk ao align = false ∧ route cfg size.toNat align.toNat = .error .badAlign) ∨
    (alignOk ao align = true ∧ size ≤ 4096 ∧ align ≤ 4096 ∧ (classFor size align).toNat < 512 ∧
      route cfg size.toNat align.toNat = .ok (.small (classFor size align).toNat)) ∨
    (alignOk ao align = true ∧ ¬ (size ≤ 4096 ∧ align ≤ 4096) ∧
      route cfg size.toNat align.toNat =
        .ok (.large (orderFrom (if size < align then align else size) mn).toNat)) := by
  have ha := alignOk_iff (ao := ao) (align := align) (by omega)
  rw [h] at ha
  by_cases hk : alignOk ao align = true
  · have hk' := ha.mp hk
    unfold route
    rw [ite_eq_left hk']
    dsimp only
    by_cases hs : size ≤ 4096 ∧ align ≤ 4096
    · have hs1 : size.toNat ≤ 4096 := hs.1
      have hs2 : align.toNat ≤ 4096 := hs.2
      obtain ⟨c1, c2, c3⟩ := classFor_eq hs1 hk'.1 hs2
      refine .inr (.inl ⟨hk, hs.1, hs.2, by omega, ?_⟩)
      rw [c1]; exact ite_eq_left c2
    · refine .inr (.inr ⟨hk, hs, ?_⟩)
      have hs' : ¬ (size.toNat ≤ 4096 ∧ align.toNat ≤ 4096) := hs
      have hr := Cada.Heap.roundUp_spec (n := max size.toNat 1) (a := max align.toNat 8) (by omega)
      have hbig : ¬ roundUp (max size.toNat 1) (max align.toNat 8) ≤ 4096 := by
        intro hle
        have := Nat.le_of_dvd (by omega) hr.2.1
        exact hs' ⟨by omega, by omega⟩
      refine (ite_eq_right hbig).trans ?_
      rw [orderFrom_spec _ _ (by omega), ← hm]
      congr 2
      have e2 : orderFor align.toNat = Nat.log2 align.toNat := by
        refine Nat.le_antisymm (orderFor_le.mpr (Nat.le_of_eq hk'.1)) ?_
        have h4 := orderFor_le.mp (Nat.le_refl (orderFor align.toNat))
        rw [hk'.1] at h4
        refine (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp (Nat.le_trans h4 ?_)
        rw [← hk'.1]; exact Nat.le_refl _
      have mono : ∀ {a b : Nat}, a ≤ b → orderFor a ≤ orderFor b := fun h =>
        orderFor_le.mpr (Nat.le_trans h (orderFor_le.mp (Nat.le_refl _)))
      rw [← e2]
      split
      next h5 => have h5 : size.toNat < align.toNat := h5; have := mono (Nat.le_of_lt h5); omega
      next h5 => have h5 : ¬ size.toNat < align.toNat := h5; have := mono (Nat.le_of_not_lt h5); omega
  · refine .inl ⟨by simpa using hk, ?_⟩
    unfold route
    rw [ite_eq_right (mt ha.mpr hk)]

/-! ## A whole block -/

/-- Allocates a block of order `k`. -/
def allocBlock (m : Mem) (e k : UInt64) (h : ∃ s, Repr m e.toNat s) : Mem :=
  have hs : Space m e.toNat := h.elim fun _ r => r.space
  let q := takeBlock m hs.tree k
  have hq : Space q e.toNat ∧ (q.read 0 = 0 → pageAt q (q.read 2).toNat < e.toNat / 2) := by
    obtain ⟨s, r⟩ := h
    rcases takeBlock_spec r k with ⟨_, tree, _, t⟩ | ⟨h0, t, _⟩
    · refine ⟨t.space, fun _ => ?_⟩
      have := t.space.block_pages t.others.1
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right this.2.2) this.2.1
    · exact ⟨t.space, fun x => absurd x h0⟩
  have h4 : 5 < q.size := by have := hq.1.six; have := hq.1.size; omega
  if h0 : q.get 0 (by simp; omega) = 0 then
    let y := q.get 2 (by simp; omega)
    let g := pageOf q hq.1.tree y
    have hg : g.toNat < e.toNat / 2 := by
      simp only [g, y]; rw [pageOf_eq hq.1, Mem.get_eq]; exact hq.2 (by simpa using h0)
    answer (name q e g y 512 hq.1 hg) (by simp [name, setRec]; omega) g y (single k)
  else status q (by omega) 3

theorem allocBlock_spec {m : Mem} {e k : UInt64} {s : State} (r : Repr m e.toNat s) :
    let m' := allocBlock m e k ⟨s, r⟩
    (∀ c' f, c' < 512 → f < 3 → rowOf m' e.toNat c' f = rowOf m e.toNat c' f) ∧
    ((m'.read 0 = 0 ∧ ∃ b tree, Cada.BlockTree.take s.tree k.toNat = .ok (b, tree) ∧
        (m'.read 2).toNat = b.offset ∧ (m'.read 3).toNat = b.size ∧
        (State.Invariant { s with tree, large := b :: s.large } →
          Repr m' e.toNat { s with tree, large := b :: s.large })) ∨
      (m'.read 0 = 3 ∧ Repr m' e.toNat s ∧ ∃ x, Cada.BlockTree.take s.tree k.toNat = .error x)) := by
  intro m'
  have ht := takeBlock_spec r k
  simp only at ht
  have kp := (r.space.keeps (take_keeps ⟨m, r.space.tree⟩ k) (take ⟨m, r.space.tree⟩ _).wf).2.1
  have six := r.space.six
  rcases ht with ⟨h0, tree, h3, t⟩ | ⟨h0, r', x, hx⟩
  · have hb := t.space.block_pages t.others.1
    have hw := t.space.block_word t.others.1
    simp only at hb
    have eg : (pageOf (takeBlock m r.space.tree k) t.space.tree
        ((takeBlock m r.space.tree k).read 2)).toNat =
        pageAt (takeBlock m r.space.tree k) ((takeBlock m r.space.tree k).read 2).toNat :=
      pageOf_eq t.space _
    have hg : (pageOf (takeBlock m r.space.tree k) t.space.tree
        ((takeBlock m r.space.tree k).read 2)).toNat < e.toNat / 2 := by omega
    have h4 : 4 ≤ (name (takeBlock m r.space.tree k) e _ ((takeBlock m r.space.tree k).read 2) 512
        t.space hg).size := by
      have := t.space.size; simp [name, setRec]; omega
    have em : m' = answer (name (takeBlock m r.space.tree k) e _
        ((takeBlock m r.space.tree k).read 2) 512 t.space hg) h4 (pageOf _ t.space.tree
        ((takeBlock m r.space.tree k).read 2)) ((takeBlock m r.space.tree k).read 2) (single k) := by
      simp only [m', allocBlock]
      rw [dite_eq_left (by simpa using h0)]
      simp only [Mem.get_eq, UInt64.reduceToNat]
    have hstep := t.step rfl
    have hq := answer_quiet h4 (pageOf _ t.space.tree ((takeBlock m r.space.tree k).read 2))
      ((takeBlock m r.space.tree k).read 2) (single k)
    obtain ⟨n1, n2, n3⟩ := name_spec (y := (takeBlock m r.space.tree k).read 2) (c := 512) t.space hg
      (b := ⟨((takeBlock m r.space.tree k).read 2).toNat, k.toNat⟩) eg
    obtain ⟨o1, o2, o3, o4⟩ := n1.spec t.space t.others.1
    have hrow : ∀ c' f, c' < 512 → f < 5 → rowOf m' e.toNat c' f = rowOf m e.toNat c' f := by
      intro c' f hc' hf
      rw [em, quiet_row hq (by omega), o2 c' f hc' hf]; exact kp.row c' f
    refine ⟨fun c' f hc' hf => hrow c' f hc' (by omega), .inl ?_⟩
    rw [em] at hrow ⊢
    generalize takeBlock m r.space.tree k = q at *
    generalize hbe : (⟨(q.read 2).toNat, k.toNat⟩ : Block) = b at *
    have hbo : (q.read 2).toNat = b.offset := by rw [← hbe]
    have hbk : k.toNat = b.order := by rw [← hbe]
    have hk64 : k.toNat < 64 := by
      refine Nat.lt_of_not_le fun h => ?_
      have h1 : 2 ^ 64 ≤ 2 ^ k.toNat := Nat.pow_le_pow_right (by decide) h
      unfold Block.stop Block.size at hw
      rw [← hbk] at hw
      obtain ⟨_, x, hx, _, _, _, h2, _⟩ := t.space.block_root t.others.1
      have h3 := t.space.tree.order x hx
      have h4 : 2 ^ (levelOf q x + minOf q) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) h3
      have h5 := (t.space.block_root t.others.1).2
      obtain ⟨x, hx, u, h6, _, h7, _⟩ := h5
      have h3 := t.space.tree.order x hx
      have h4 : 2 ^ (levelOf q x + minOf q) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) h3
      unfold Block.stop Block.size at h7
      rw [← hbk] at h7; omega
    refine ⟨by simp [answer, Mem.read_set], b, tree, by rw [hbk]; exact hstep, ?_, ?_, fun hinv => ?_⟩
    · rw [← hbo]; simp [answer, Mem.read_set]
    · unfold Block.size; rw [← hbk, ← toNat_single hk64]; simp [answer, Mem.read_set]
    · have lw := o1.trans (Low.of_quiet e.toNat hq)
      have low := t.space.low lw
      have sm := t.same.trans (t.space.same lw)
      have hqo : ∀ x, Own (name q e (pageOf q t.space.tree (q.read 2)) (q.read 2) 512 t.space hg)
          (answer (name q e (pageOf q t.space.tree (q.read 2)) (q.read 2) 512 t.space hg) h4
            (pageOf q t.space.tree (q.read 2)) (q.read 2) (single k)) e.toNat x := fun x =>
        ⟨fun f _ => hq.2 _ (by omega), fun y hy _ => hq.2 y (by unfold bitsOf at hy; omega)⟩
      have s1 := t.space.same o1
      have own : ∀ x ∈ s.tree.live, Own m (answer (name q e (pageOf q t.space.tree (q.read 2))
          (q.read 2) 512 t.space hg) h4 (pageOf q t.space.tree (q.read 2)) (q.read 2) (single k))
          e.toNat x := by
        intro x hx
        have o5 : Own m q e.toNat x := ⟨fun f _ => t.high.page _ f,
          fun y hy _ => t.high.high y (by unfold bitsOf at hy; omega)⟩
        have h6 := t.others.2 x hx
        exact (o5.trans t.same (o4 x h6.1 h6.2)).trans (t.same.trans s1) (hqo x)
      have rp : ∀ g < e.toNat / 2, ∀ f < 5, 3 ≤ f → recOf (answer (name q e
          (pageOf q t.space.tree (q.read 2)) (q.read 2) 512 t.space hg) h4
          (pageOf q t.space.tree (q.read 2)) (q.read 2) (single k)) e.toNat g f =
          recOf m e.toNat g f := by
        intro g hgl f hf hf3
        refine (hq.2 _ (by omega)).trans ((n1.other _ (by omega) ?_).trans (t.high.page g f))
        unfold bitsOf; omega
      have hlt : Tied m (answer (name q e (pageOf q t.space.tree (q.read 2)) (q.read 2) 512 t.space
          hg) h4 (pageOf q t.space.tree (q.read 2)) (q.read 2) (single k)) e.toNat :=
        ⟨fun c hc => congrArg _ (hrow c 4 hc (by decide)), fun g hgl =>
          ⟨congrArg _ (rp g hgl 4 (by decide) (by decide)),
            congrArg _ (rp g hgl 3 (by decide) (by decide))⟩⟩
      have hL := hlt.lists (fun c hc x hx => by
        obtain ⟨sl, h1, rfl⟩ := List.mem_map.mp hx
        exact (r.slab_room (List.mem_filter.mp h1).1).1) r.lists
      refine ⟨low.1, hlt.links r.links, hinv, low.2.1.trans t.words, ?_, fun c hc => ?_, ?_, ?_⟩
      · rw [lw.low _ (by omega) (Nat.le_refl _), t.high.high _ (Nat.le_refl _)]; exact r.align
      · have j := r.cls c hc
        exact ⟨by rw [hrow c 0 hc (by decide)]; exact j.order,
          by rw [hrow c 1 hc (by decide)]; exact j.slots,
          by rw [hrow c 3 hc (by decide)]; exact j.count,
          by rw [sm.page]; exact hL.link c hc⟩
      · intro sl hs
        exact (r.slab sl hs).own sm (own _ (by rw [← r.tree]; exact r.slab_live hs))
          (r.slab_ok hs).2.2.2.2.2
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨?_, ?_⟩
          · rw [(t.space.same lw).page, ← hbo, ← eg, recOf, hq.2 _ (by omega)]
            exact congrArg _ n2
          · rw [(t.space.same lw).page, ← hbo, ← eg, recOf, hq.2 _ (by omega)]
            exact congrArg _ n3
        · exact (r.large x hx).own sm (own x (by rw [← r.tree]; exact (r.live_iff x).mpr (.inr hx)))
  · have h4 : 4 ≤ (takeBlock m r.space.tree k).size := by have := r'.space.size; omega
    have em : m' = status (takeBlock m r.space.tree k) h4 3 := by
      simp only [m', allocBlock]
      rw [dite_eq_right (by simpa using h0)]
    have hq := status_quiet h4 3
    rw [em]
    refine ⟨fun c' f _ _ => ?_, .inr ⟨read_status .., r'.quiet hq, x, hx⟩⟩
    rw [quiet_row hq (by omega)]; exact kp.row c' f

/-! ## A whole call -/

/-- The refusal a status names. -/
noncomputable def refusalOf (n : Nat) : Cada.Heap.Refusal :=
  if n = 1 then .badConfig else if n = 2 then .badAlign else if n = 3 then .exhausted
  else if n = 5 then .notLive else .budgetsDoNotFit

/-- What an allocation answered. -/
noncomputable def allocReply (m : Mem) : Cada.Heap.Reply :=
  if m.read 0 = 0 then .allocated ⟨(m.read 2).toNat, (m.read 3).toNat⟩
  else .refused (refusalOf (m.read 0).toNat)

/-- The words that no call changes. -/
def RowsKept (m m' : Mem) (e : Nat) : Prop :=
  ∀ c f, c < 512 → f < 3 → rowOf m' e c f = rowOf m e c f

theorem Reserves.kept {m m' : Mem} {e : Nat} {s s' : State} (h : Reserves m e s)
    (k : RowsKept m m' e) (hc : s'.config = s.config) : Reserves m' e s' := fun c hc' => by
  rw [k c 2 hc' (by decide), hc]; exact h c hc'

/-- What `addSlab` leaves when it succeeds on a class with no free slot. -/
theorem addSlab_alone {m : Mem} {e c : UInt64} {s : State} (r : Repr m e.toNat s)
    (hc : c.toNat < 512) (hp : (0 : UInt64).toNat < e.toNat / 2)
    (h0 : headOf m e.toNat c.toNat = 0)
    (hd : (addSlab m e c 0 ⟨s, r⟩ hc hp).read 0 = 0) :
    RowsKept m (addSlab m e c 0 ⟨s, r⟩ hc hp) e.toNat ∧ ∃ b tree,
      Cada.BlockTree.take s.tree (s.config.slabOrder c.toNat) = .ok (b, tree) ∧
      Repr (addSlab m e c 0 ⟨s, r⟩ hc hp) e.toNat
        { s with tree, slabs := .fresh s.config c.toNat b :: s.slabs } ∧
      headOf (addSlab m e c 0 ⟨s, r⟩ hc hp) e.toNat c.toNat ≠ 0 := by
  have hn : pagesIn m s.slabs c.toNat = [] := by
    rcases r.head_slab hc with ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩
    · exact h
    · exact absurd h0 h
  rcases addSlab_spec r hc hp (by rw [hn]; rfl) with ⟨_, b, tree, h1, _, _, h3, h4⟩ | ⟨h1, _⟩
  · have hfree : 0 < (Slab.fresh s.config c.toNat b).pool.freeCount := by
      rw [(Cada.Heap.fresh_pool r.inv.1 hc b).2.1]; exact (r.inv.1.2 _ hc).2.1
    have r' := h4 (.fresh s.config c.toNat b :: s.slabs) (List.Perm.refl _) fun c' hc' => by
      rw [pagesIn_cons]
      by_cases ec : c' = c.toNat
      · rw [ite_eq_left ec, ite_eq_left ⟨ec.symm, hfree⟩, ec, hn]; rfl
      · rw [ite_eq_right ec, ite_eq_right (fun h => ec h.1.symm)]; rfl
    refine ⟨h3, b, tree, h1, r', fun h => ?_⟩
    rcases r'.head_slab hc with ⟨_, h5, _⟩ | ⟨_, _, _, _, _, _, _, _, h5, _⟩
    · have := Cada.Heap.takeSlot_none.mp h5 _ (List.mem_cons_self ..) rfl
      omega
    · exact h5 h
  · rw [h1] at hd; exact absurd hd (by decide)

/-- Allocates `size` bytes at a multiple of `align`. Answers with the offset and the
usable size in words 2 and 3, or with a status. -/
def allocMem (m : Mem) (e size align : UInt64) (h : ∃ s, Repr m e.toNat s) : Mem :=
  have hs : Space m e.toNat := h.elim fun _ r => r.space
  have he : e.toNat < m.size := by have := hs.size; omega
  have h5 : 5 < m.size := by have := hs.six; omega
  if alignOk (m.get e he) align then
    if hz : size ≤ 4096 ∧ align ≤ 4096 then
      let c := classFor size align
      if hc : c < 512 then
        if hh : getRow m e c 4 hs (UInt64.lt_iff_toNat_lt.mp hc) (by decide) = 0 then
          have h0 : (0 : UInt64).toNat < e.toNat / 2 := by have := hs.six; simp; omega
          have hh' : headOf m e.toNat c.toNat = 0 := by
            rw [getRow_eq] at hh; exact eq_zero_iff.mp hh
          let q := addSlab m e c 0 h hc h0
          have hq : 0 < q.size := by
            obtain ⟨s, r⟩ := h
            have hn := r.head_slab hc
            rcases addSlab_spec r hc h0 (by
              rcases hn with ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩
              · exact (congrArg (fun l => l.getLast?.getD 0) h).symm
              · exact absurd hh' h) with ⟨_, _, _, _, _, h, _⟩ | ⟨_, h, _⟩
            · have : q.size = m.size := h.size
              omega
            · have : _ ≤ q.size := h.space.size
              omega
          if hd : q.get 0 hq = 0 then
            have hd' : q.read 0 = 0 := by simpa using hd
            takeFirst q e c
              (h.elim fun s r => (addSlab_alone r hc h0 hh' hd').2.elim fun _ ⟨_, _, r, _⟩ => ⟨_, r⟩)
              hc (h.elim fun s r => (addSlab_alone r hc h0 hh' hd').2.elim fun _ ⟨_, _, _, r⟩ => r)
          else q
        else takeFirst m e c h hc (fun x => hh (by rw [getRow_eq]; exact eq_zero_iff.mpr x))
      else status m (by omega) 2
    else allocBlock m e (orderFrom (if size < align then align else size)
      (m.get 4 (by simp; omega))) h
  else status m (by omega) 2

/-- `allocMem` does what the specification's `alloc` does, on every argument. -/
theorem allocMem_spec {m : Mem} {e : UInt64} {s : State} (r : Repr m e.toNat s)
    (size align : UInt64) : let m' := allocMem m e size align ⟨s, r⟩
    let x := Cada.Heap.exec s (.alloc size.toNat align.toNat)
    Repr m' e.toNat x.1 ∧ allocReply m' = x.2 ∧ RowsKept m m' e.toNat := by
  intro m' x
  have hs := r.space
  have six := hs.six
  have he : e.toNat < m.size := by have := hs.size; omega
  have h0 : (0 : UInt64).toNat < e.toNat / 2 := by simp; omega
  have hr := route_spec (cfg := s.config) (ao := m.read e.toNat) (size := size) (align := align)
    (mn := m.read 4) r.align.1 r.align.2 r.min hs.page.2
  have reply_ok : ∀ {q : Mem} {sp : Cada.Heap.Span}, q.read 0 = 0 → (q.read 2).toNat = sp.offset →
      (q.read 3).toNat = sp.size → allocReply q = .allocated sp := by
    intro q sp h1 h2 h3; unfold allocReply; rw [ite_eq_left h1, h2, h3]
  have reply_no : ∀ {q : Mem}, q.read 0 = 3 → allocReply q = .refused .exhausted := by
    intro q h1; unfold allocReply; rw [h1]; rfl
  have hinv := (Cada.Heap.exec_invariant r.inv (.alloc size.toNat align.toNat)).1
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
  · have em : m' = status m (by omega) 2 := by
      simp only [m', allocMem, Mem.get_eq]
      rw [ite_eq_right (by rw [h1]; decide)]
    have ex : x = (s, .refused .badAlign) := by
      simp only [x, Cada.Heap.exec, Cada.Heap.alloc, h2]
    have hq := status_quiet (m := m) (by omega) 2
    rw [em, ex]
    refine ⟨r.quiet hq, ?_, fun c f _ _ => quiet_row hq (by omega) c f⟩
    unfold allocReply; rw [read_status]; rfl
  · have hc : classFor size align < 512 := h4
    by_cases hh : headOf m e.toNat (classFor size align).toNat = 0
    · have hhg : getRow m e (classFor size align) 4 hs (UInt64.lt_iff_toNat_lt.mp hc) (by decide) = 0 := by
        rw [getRow_eq]; exact eq_zero_iff.mpr hh
      obtain ⟨n1, n2⟩ : Cada.Heap.takeSlot (classFor size align).toNat s.slabs = none ∧
          pagesIn m s.slabs (classFor size align).toNat = [] := by
        rcases r.head_slab h4 with ⟨_, a, b⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩
        · exact ⟨a, b⟩
        · exact absurd hh h
      by_cases hd : (addSlab m e (classFor size align) 0 ⟨s, r⟩ h4 h0).read 0 = 0
      · obtain ⟨k1, b, tree, k2, k3, k4⟩ := addSlab_alone r h4 h0 hh hd
        obtain ⟨t1, t2, span, slabs, t3, t4, t5, t6⟩ := takeFirst_spec k3 h4 k4
        have em : m' = takeFirst _ e _ ⟨_, k3⟩ h4 k4 := by
          simp only [m', allocMem, Mem.get_eq]
          rw [ite_eq_left h1, dite_eq_left ⟨h2, h3⟩, dite_eq_left hc, dite_eq_left hhg,
            dite_eq_left (by simpa using hd)]
        have ex : x = ({ s with tree, slabs }, .allocated span) := by
          simp only [x, Cada.Heap.exec, Cada.Heap.alloc, h5, n1, k2, t3]
        rw [em, ex]
        exact ⟨t6, reply_ok t1 t4 t5, fun c f hc hf => (t2 c f hc hf).trans (k1 c f hc hf)⟩
      · have em : m' = addSlab m e (classFor size align) 0 ⟨s, r⟩ h4 h0 := by
          simp only [m', allocMem, Mem.get_eq]
          rw [ite_eq_left h1, dite_eq_left ⟨h2, h3⟩, dite_eq_left hc, dite_eq_left hhg,
            dite_eq_right (by simpa using hd)]
        rcases addSlab_spec r h4 h0 (by rw [n2]; rfl) with ⟨k, _⟩ | ⟨k1, k2, k3, y, k4⟩
        · exact absurd k hd
        · have ex : x = (s, .refused .exhausted) := by
            simp only [x, Cada.Heap.exec, Cada.Heap.alloc, h5, n1, k4]
          rw [em, ex]
          exact ⟨k2, reply_no k1, k3⟩
    · have hhg : ¬ getRow m e (classFor size align) 4 hs (UInt64.lt_iff_toNat_lt.mp hc) (by decide) = 0 := by
        rw [getRow_eq]; exact fun x => hh (eq_zero_iff.mp x)
      obtain ⟨t1, t2, span, slabs, t3, t4, t5, t6⟩ := takeFirst_spec r h4 hh
      have em : m' = takeFirst m e _ ⟨s, r⟩ h4 hh := by
        simp only [m', allocMem, Mem.get_eq]
        rw [ite_eq_left h1, dite_eq_left ⟨h2, h3⟩, dite_eq_left hc, dite_eq_right hhg]
      have ex : x = ({ s with slabs }, .allocated span) := by
        simp only [x, Cada.Heap.exec, Cada.Heap.alloc, h5, t3]
      rw [em, ex]
      exact ⟨t6, reply_ok t1 t4 t5, t2⟩
  · obtain ⟨k1, k2⟩ := allocBlock_spec (k := orderFrom (if size < align then align else size)
      (m.read 4)) r
    have em : m' = allocBlock m e (orderFrom (if size < align then align else size) (m.read 4))
        ⟨s, r⟩ := by
      simp only [m', allocMem, Mem.get_eq, UInt64.reduceToNat]
      rw [ite_eq_left h1, dite_eq_right h2]
    rcases k2 with ⟨a1, b, tree, a2, a3, a4, a5⟩ | ⟨a1, a2, y, a3⟩
    · have ex : x = ({ s with tree, large := b :: s.large }, .allocated ⟨b.offset, b.size⟩) := by
        simp only [x, Cada.Heap.exec, Cada.Heap.alloc, h3, a2]
      have hx : x.1.Invariant := hinv
      rw [ex] at hx
      rw [em, ex]
      exact ⟨a5 hx, reply_ok a1 a3 a4, k1⟩
    · have ex : x = (s, .refused .exhausted) := by
        simp only [x, Cada.Heap.exec, Cada.Heap.alloc, h3, a3]
      rw [em, ex]
      exact ⟨a2, reply_no a1, k1⟩

end Cada.Core.Heap

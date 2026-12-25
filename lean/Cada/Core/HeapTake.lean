-- SPDX-License-Identifier: MIT
import Cada.Core.HeapSlab

/-!
# Region heap: taking a slot

The first slab of a class's list has a free slot. `takeFirst` takes its lowest one, and
takes the slab out of the list if that was the last.
-/

namespace Cada.Core.Heap

open Cada.Core.BlockTree
open Cada.Heap (Slab State takeSlot classSize)

/-- The list of a class is empty exactly when no slab of it has a free slot, and
otherwise its head is the first slab that has one. -/
theorem Repr.head_slab {m : Mem} {e c : Nat} {s : State} (r : Repr m e s) (hc : c < 512) :
    (headOf m e c = 0 ∧ takeSlot c s.slabs = none ∧ pagesIn m s.slabs c = []) ∨
    ∃ pre sl post, s.slabs = pre ++ sl :: post ∧ pagesIn m pre c = [] ∧ sl.cls = c ∧
      0 < sl.pool.freeCount ∧ headOf m e c = pageAt m sl.block.offset ∧ headOf m e c ≠ 0 ∧
      ∀ x ∈ pre, x.cls = c → x.pool.freeCount = 0 := by
  have hl := r.lists.link c hc
  by_cases h : ∃ sl ∈ s.slabs, sl.cls = c ∧ 0 < sl.pool.freeCount
  · obtain ⟨sl, h1, h2⟩ := h
    have key : ∀ l : List Slab, sl ∈ l → ∃ pre x post, l = pre ++ x :: post ∧ x.cls = c ∧
        0 < x.pool.freeCount ∧ ∀ y ∈ pre, y.cls = c → y.pool.freeCount = 0 := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons a l ih =>
        intro h
        by_cases ha : a.cls = c ∧ 0 < a.pool.freeCount
        · exact ⟨[], a, l, rfl, ha.1, ha.2, fun y hy => by cases hy⟩
        · rcases List.mem_cons.mp h with rfl | h
          · exact absurd h2 ha
          · obtain ⟨pre, x, post, e1, e2, e3, e4⟩ := ih h
            refine ⟨a :: pre, x, post, by rw [e1]; rfl, e2, e3, fun y hy hyc => ?_⟩
            rcases List.mem_cons.mp hy with rfl | hy
            · exact Nat.eq_zero_of_not_pos fun h => ha ⟨hyc, h⟩
            · exact e4 y hy hyc
    obtain ⟨pre, x, post, e1, e2, e3, e4⟩ := key _ h1
    have hpre : pagesIn m pre c = [] := by
      unfold pagesIn listed
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      · intro y hy
        have := e4 y hy
        simp only [decide_eq_true_eq]; omega
    have hx : x ∈ s.slabs := by rw [e1]; simp
    refine .inr ⟨pre, x, post, e1, hpre, e2, e3, ?_, ?_, e4⟩
    all_goals
      rw [e1, pagesIn_split, hpre, ite_eq_left ⟨e2, e3⟩] at hl
      obtain ⟨h3, h4, _⟩ := hl
      rw [h3]
      try exact h4
  · have hn : pagesIn m s.slabs c = [] := by
      unfold pagesIn listed
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      · intro y hy
        simp only [decide_eq_true_eq]
        exact fun hy' => h ⟨y, hy, hy'⟩
    rw [hn] at hl
    exact .inl ⟨hl, Cada.Heap.takeSlot_none.mpr fun sl hs hsc =>
      Nat.eq_zero_of_not_pos fun h' => h ⟨sl, hs, hsc, h'⟩, hn⟩

theorem takeSlot_at {c : Nat} {sl : Slab} {post : List Slab} {h : Cada.Pool.Handle}
    {pool : Cada.Pool.State} (hc : sl.cls = c) (ht : Cada.Pool.take sl.pool = .ok (h, pool)) :
    ∀ {pre : List Slab}, (∀ x ∈ pre, x.cls = c → x.pool.freeCount = 0) →
    takeSlot c (pre ++ sl :: post) =
      some (⟨sl.block.offset + h.index * classSize c, classSize c⟩,
        pre ++ { sl with pool } :: post) := by
  intro pre
  induction pre with
  | nil => intro _; simp [takeSlot, hc, ht]
  | cons a l ih =>
    intro h
    have ha := h a (List.mem_cons_self ..)
    have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.cons_append, takeSlot]
    split
    next h' p' ht' =>
      split at ht'
      next hac =>
        rw [(Cada.Pool.take_refuses_iff a.pool .exhausted).mpr ⟨ha hac, rfl⟩] at ht'
        cases ht'
      next => cases ht'
    next => rw [ih]; rfl

/-- The slot that `firstSlot` finds is the one the specification takes. -/
theorem firstSlot_take {m : Mem} {b w : UInt64} {p : Cada.Pool.State}
    (hp : Slots m b.toNat w.toNat p) (hf : 0 < p.freeCount) :
    let i := (firstSlot m b w 0 hp.size hp.word).toNat
    i < p.slots.length ∧ p.slots[i]? = some (.free 0) ∧
      Cada.Pool.take p = .ok (⟨i, 0⟩, { p with slots := p.slots.set i (.live 0) }) := by
  intro i
  rcases e : Cada.Pool.take p with x | ⟨⟨j, g⟩, p'⟩
  · have := ((Cada.Pool.take_refuses_iff p x).mp e).1; omega
  · obtain ⟨h1, h2, h3⟩ := Cada.Pool.take_ok e
    simp only at h1 h2 h3
    have hg : g = 0 := by
      rcases hp.plain _ (List.mem_of_getElem? h1) with h | h
      · exact Cada.Pool.Slot.free.inj h
      · cases h
    subst hg
    rcases firstSlot_spec hp 0 (fun i hi => absurd hi (by simp)) with ⟨_, h4⟩ | ⟨_, h4, h5⟩
    · exact absurd h1 (h4 j)
    · have : i = j := by
        rcases Nat.lt_trichotomy i j with h | h | h
        · exact absurd h4 (h2 i h 0)
        · exact h
        · exact absurd h1 (h5 j h)
      rw [this]
      exact ⟨(List.getElem?_eq_some_iff.mp h1).1, h1, by rw [h3]⟩

/-- A slab with its slots changed, in the same place of the list. -/
theorem slabs_perm (pre post : List Slab) (sl : Slab) :
    (pre ++ sl :: post).Perm (sl :: (pre ++ post)) := List.perm_middle

/-- What stays when the words of one slab's slots change and its class's list with them. -/
theorem Repr.remark {m m' : Mem} {e : Nat} {s : State} (r : Repr m e s) {sl sl' : Slab}
    {others slabs : List Slab} (hs : s.slabs.Perm (sl :: others)) (hs' : slabs.Perm (sl' :: others))
    (hc : sl'.cls = sl.cls) (hinv : State.Invariant { s with slabs })
    (k : Marked m m' e sl sl') (hl : Links m' e)
    (hL : Lists (nextOf m' e) (prevOf m' e) (headOf m' e) (pagesIn m slabs)) :
    Repr m' e { s with slabs } := by
  have low := r.space.low k.low
  have sm := r.space.same k.low
  have hsl : sl ∈ s.slabs := hs.symm.subset (List.mem_cons_self ..)
  have six := r.space.six
  -- no other block is the slab's
  have hp := (r.inv.2.2.2.1.pairwise_iff Block.Disjoint.symm).mp
    (Cada.BlockTree.live_pairwise r.inv.2.1)
  have hp := (((hs.map (·.block)).append_right s.large).pairwise_iff Block.Disjoint.symm).mp hp
  rw [List.map_cons, List.cons_append, List.pairwise_cons] at hp
  have hne : ∀ x ∈ others.map (·.block) ++ s.large, x ≠ sl.block := by
    intro x hx h
    have h1 := hp.1 x hx
    have h2 := x.size_pos
    rw [h] at h1 h2
    unfold Block.Disjoint Block.stop at h1; omega
  refine ⟨low.1, hl, hinv, low.2.1.trans r.tree, ?_, fun c hc' => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [k.low.low e (by omega) (Nat.le_refl _)]; exact r.align
  · have j := r.cls c hc'
    refine ⟨by rw [k.row c 0 hc' (by decide)]; exact j.order,
      by rw [k.row c 1 hc' (by decide)]; exact j.slots, ?_, ?_⟩
    · rw [k.row c 3 hc' (by decide), j.count]
      unfold State.slabCount
      rw [hs.countP_eq, show (State.mk s.config s.tree slabs s.large).slabs = slabs from rfl,
        hs'.countP_eq, List.countP_cons, List.countP_cons, hc]
    · have : ((listed c slabs).map fun x => pageAt m' x.block.offset) = pagesIn m slabs c := by
        rw [sm.page]; rfl
      show Linked _ _ _ _ ((listed c slabs).map _)
      rw [this]; exact hL.link c hc'
  · rcases List.mem_cons.mp (hs'.subset hx) with rfl | hx
    · exact k.slab
    · have hx' : x ∈ s.slabs := hs.symm.subset (List.mem_cons_of_mem _ hx)
      exact (r.slab x hx').own sm (k.own _ (r.slab_live hx')
        (hne _ (List.mem_append_left _ (List.mem_map_of_mem hx)))) (r.slab_ok hx').2.2.2.2.2
  · exact (r.large x hx).own sm (k.own x ((r.live_iff x).mpr (.inr hx))
      (hne x (List.mem_append_right _ hx)))

/-- Answer words are nobody's, and `row` words stay too. -/
theorem quiet_row {m m' : Mem} (h : Quiet m m') {e : Nat} (he : 4 ≤ e) (c f : Nat) :
    rowOf m' e c f = rowOf m e c f := h.2 _ (by omega)

/-- Marks slot `i` of page `g` as held, with `v` live slots now, and takes the slab out of
its list if that is all `n` of them. -/
@[inline] def holdSlot (m : Mem) (e c g n b i v : UInt64) (hs : Space m e.toNat)
    (hl : Links m e.toNat) (hc : c.toNat < 512) (hg : g.toNat < e.toNat / 2)
    (hi : (b + (i >>> 6)).toNat < m.size) : Mem :=
  have hu : Space (unlink m e c g hs hl hc hg) e.toNat ∧
      (unlink m e c g hs hl hc hg).size = m.size := by
    have := (unlink_spec hs hl hc hg).1.low
    exact ⟨(hs.low this).1, this.size⟩
  if v = n then mark (unlink m e c g hs hl hc hg) e g b i v hu.1 hg (by rw [hu.2]; exact hi)
  else mark m e g b i v hs hg hi

theorem holdSlot_size {m : Mem} {e c g n b i v : UInt64} (hs : Space m e.toNat)
    (hl : Links m e.toNat) (hc : c.toNat < 512) (hg : g.toNat < e.toNat / 2)
    (hi : (b + (i >>> 6)).toNat < m.size) :
    (holdSlot m e c g n b i v hs hl hc hg hi).size = m.size := by
  have := (unlink_spec hs hl hc hg).1.low.size
  unfold holdSlot; split <;> simp [mark, flipSlot, setRec, this]

theorem holdSlot_spec {m : Mem} {e c g n b i v : UInt64} {s : State} (r : Repr m e.toNat s)
    (hl : Links m e.toNat) (hc : c.toNat < 512) (hg : g.toNat < e.toNat / 2)
    (hi : (b + (i >>> 6)).toNat < m.size) {pre post : List Slab} {sl : Slab}
    (h1 : s.slabs = pre ++ sl :: post) (h3 : sl.cls = c.toNat) (h4 : 0 < sl.pool.freeCount)
    (eg : g.toNat = pageAt m sl.block.offset) (eb : b.toNat = bitsOf m e.toNat g.toNat)
    (en : n.toNat = sl.pool.slots.length) (ev : v.toNat = sl.pool.liveCount + 1)
    (hf : sl.pool.slots[i.toNat]? = some (.free 0)) :
    let slabs := pre ++ { sl with pool :=
      { sl.pool with slots := sl.pool.slots.set i.toNat (.live 0) } } :: post
    let m' := holdSlot m e c g n b i v r.space hl hc hg hi
    State.Invariant { s with slabs } → Repr m' e.toNat { s with slabs } ∧
      ∀ c' f, c' < 512 → f < 4 → rowOf m' e.toNat c' f = rowOf m e.toNat c' f := by
  intro slabs m' hinv
  have hsl : sl ∈ s.slabs := by rw [h1]; simp
  have hs := r.space
  have hlt : i.toNat < sl.pool.slots.length := (List.getElem?_eq_some_iff.mp hf).1
  have hpl : Plain sl.pool := (r.slab sl hsl).slots.plain
  have hlv := live_take hf
  have hcount := plain_count hpl
  have hcount' := plain_count (plain_set hpl (i := i.toNat) (x := .live 0) (.inr rfl))
  rw [hlv] at hcount'
  simp only [List.length_set] at hcount'
  have hper : s.slabs.Perm (sl :: (pre ++ post)) := by rw [h1]; exact slabs_perm ..
  have hper' : slabs.Perm (_ :: (pre ++ post)) := slabs_perm ..
  have hb512 : ∀ c' < 512, ∀ x ∈ pagesIn m s.slabs c', x < e.toNat / 2 := by
    intro c' _ x hx
    obtain ⟨a, h2, rfl⟩ := List.mem_map.mp hx
    exact (r.slab_room (List.mem_filter.mp h2).1).1
  -- where the slab is in its class's list
  have hold : pagesIn m s.slabs c.toNat =
      pagesIn m pre c.toNat ++ g.toNat :: pagesIn m post c.toNat := by
    rw [h1, pagesIn_split, ite_eq_left ⟨h3, h4⟩, ← eg]; rfl
  have others : ∀ c', c' ≠ c.toNat → pagesIn m slabs c' = pagesIn m s.slabs c' := by
    intro c' hne
    simp only [slabs]
    rw [h1, pagesIn_split, pagesIn_split, ite_eq_right (fun h => hne (h.1.symm.trans h3)),
      ite_eq_right (fun h => hne (h.1.symm.trans h3))]
  simp only [m', holdSlot]
  split
  next hvn =>
    have hvn := congrArg UInt64.toNat hvn
    obtain ⟨u1, u2, u3, u4, u5⟩ := unlink_spec hs hl hc hg
    have hu := (hs.low u1.low).1
    obtain ⟨k1, k2⟩ := mark_spec r u1 hsl hu hg (by rw [u1.low.size]; exact hi) eg eb hlt
      (.inl ⟨hf, rfl⟩) (ev.trans hlv.symm)
    have hL := r.lists.unlink hc hold u3 u4 u5
    refine ⟨r.remark hper hper' rfl hinv k1 (k2.links u2) (k2.lists ?_ ?_), k1.row⟩
    · intro c' hc' x hx
      by_cases ec : c' = c.toNat
      · subst ec
        simp only [slabs] at hx
        rw [pagesIn_split, ite_eq_right (by simp only; omega)] at hx
        refine hb512 _ hc' x ?_
        rw [hold]; simp at hx ⊢; rcases hx with hx | hx <;> simp [hx]
      · rw [others c' ec] at hx; exact hb512 c' hc' x hx
    · refine hL.congr fun c' hc' => ?_
      by_cases ec : c' = c.toNat
      · subst ec
        simp only [slabs, ite_true]
        rw [pagesIn_split, ite_eq_right (by simp only; omega)]; rfl
      · rw [ite_eq_right ec]; exact others c' ec
  next hvn =>
    have hvn : v.toNat ≠ n.toNat := fun h => hvn (UInt64.toNat_inj.mp h)
    obtain ⟨k1, k2⟩ := mark_spec r (.refl m e.toNat) hsl hs hg hi eg eb hlt
      (.inl ⟨hf, rfl⟩) (ev.trans hlv.symm)
    have same : ∀ c' < 512, pagesIn m slabs c' = pagesIn m s.slabs c' := by
      intro c' _
      by_cases ec : c' = c.toNat
      · subst ec
        simp only [slabs]
        rw [h1, pagesIn_split, pagesIn_split, ite_eq_left ⟨h3, by simp only; omega⟩,
          ite_eq_left ⟨h3, h4⟩]
      · exact others c' ec
    refine ⟨r.remark hper hper' rfl hinv k1 (k2.links hl) (k2.lists ?_ ?_), k1.row⟩
    · intro c' hc' x hx
      rw [same c' hc'] at hx; exact hb512 c' hc' x hx
    · exact r.lists.congr same

/-- Takes the lowest free slot of the first slab of class `c`. -/
def takeFirst (m : Mem) (e c : UInt64) (h : ∃ s, Repr m e.toNat s) (hc : c.toNat < 512)
    (hh : headOf m e.toNat c.toNat ≠ 0) : Mem :=
  have hs : Space m e.toNat := h.elim fun _ r => r.space
  have hl : Links m e.toNat := h.elim fun _ r => r.links
  let g := getRow m e c 4 hs hc (by decide)
  have eg : g.toNat = headOf m e.toNat c.toNat := by simp only [g, getRow_eq]; rfl
  have hg : g.toNat < e.toNat / 2 := by rw [eg]; exact hl.head _ hc
  let n := getRow m e c 1 hs hc (by decide)
  let b := slotBase m e g hs
  let w := (n + 63) >>> 6
  have hw : ∃ p, Slots m b.toNat w.toNat p ∧ 0 < p.freeCount := by
    obtain ⟨s, r⟩ := h
    rcases r.head_slab hc with ⟨h0, _⟩ | ⟨pre, sl, post, h1, _, h3, h4, h5, _⟩
    · exact absurd h0 hh
    · have hsl : sl ∈ s.slabs := by rw [h1]; simp
      have := (r.slab_slots hsl (g := g) (c := c) (eg.trans h5) h3.symm).2.2.1
      exact ⟨sl.pool, by simp only [w, n, b, getRow_eq]; exact this, h4⟩
  have hsz : b.toNat + w.toNat ≤ m.size := hw.elim fun _ k => k.1.size
  have hwd : b.toNat + w.toNat < 2 ^ 64 := hw.elim fun _ k => k.1.word
  let i := firstSlot m b w 0 hsz hwd
  have hi : (b + (i >>> 6)).toNat < m.size := hw.elim fun _ k =>
    k.1.addr (firstSlot_take k.1 k.2).1
  let v := getRec m e g 2 hs hg (by decide) + 1
  let z := sizeOf c
  let y := getRec m e g 0 hs hg (by decide) + i * z
  let q := holdSlot m e c g n b i v hs hl hc hg hi
  have hq : 4 ≤ q.size := by
    have := hs.six; have := hs.size
    have : q.size = m.size := holdSlot_size hs hl hc hg hi
    omega
  answer q hq g y z

/-- `takeFirst` is the specification's `takeSlot`. -/
theorem takeFirst_spec {m : Mem} {e c : UInt64} {s : State} (r : Repr m e.toNat s)
    (hc : c.toNat < 512) (hh : headOf m e.toNat c.toNat ≠ 0) :
    let m' := takeFirst m e c ⟨s, r⟩ hc hh
    m'.read 0 = 0 ∧ (∀ c' f, c' < 512 → f < 3 → rowOf m' e.toNat c' f = rowOf m e.toNat c' f) ∧
      ∃ span slabs, takeSlot c.toNat s.slabs = some (span, slabs) ∧
        (m'.read 2).toNat = span.offset ∧ (m'.read 3).toNat = span.size ∧
        Repr m' e.toNat { s with slabs } := by
  intro m'
  rcases r.head_slab hc with ⟨h0, _⟩ | ⟨pre, sl, post, h1, hpre, h3, h4, h5, _, h7⟩
  · exact absurd h0 hh
  have hsl : sl ∈ s.slabs := by rw [h1]; simp
  have hs := r.space
  have hl := r.links
  have eg : (getRow m e c 4 hs hc (by decide)).toNat = pageAt m sl.block.offset := by
    rw [getRow_eq]; exact h5
  have hg : (getRow m e c 4 hs hc (by decide)).toNat < e.toNat / 2 := by
    rw [eg]; exact (r.slab_room hsl).1
  have ks := r.slab_slots hsl eg h3.symm
  have ka := r.slab sl hsl
  have six := hs.six
  have hrm := r.slab_room hsl
  have en : (getRow m e c 1 hs hc (by decide)).toNat = sl.pool.slots.length := by
    rw [getRow_eq]; exact ks.1
  have kw : Slots m (slotBase m e (getRow m e c 4 hs hc (by decide)) hs).toNat
      ((getRow m e c 1 hs hc (by decide) + 63) >>> 6).toNat sl.pool := by
    rw [getRow_eq (f := 1)]; exact ks.2.2.1
  obtain ⟨f1, f2, f3⟩ := firstSlot_take kw h4
  have hlast : ∀ x ∈ pre, x.cls = c.toNat → x.pool.freeCount = 0 := h7
  have ht := takeSlot_at (post := post) h3 f3 hlast
  rw [← h1] at ht
  have hinv := (Cada.Heap.takeSlot_spec r.inv ht).1
  have ev : (getRec m e (getRow m e c 4 hs hc (by decide)) 2 hs hg (by decide) + 1).toNat =
      sl.pool.liveCount + 1 := by
    have := plain_count ka.slots.plain
    have := ks.2.2.2.2
    rw [UInt64.toNat_add, getRec_eq, eg]
    show ((recOf m e.toNat (pageAt m sl.block.offset) 2).toNat + 1) % _ = _
    rw [ka.live]; omega
  have hsp := holdSlot_spec (n := getRow m e c 1 hs hc (by decide)) r hl hc hg (kw.addr f1) h1 h3 h4
    eg (slotBase_eq hs hg) en ev f2 hinv
  have hsz := holdSlot_size (n := getRow m e c 1 hs hc (by decide))
    (v := getRec m e (getRow m e c 4 hs hc (by decide)) 2 hs hg (by decide) + 1) hs hl hc hg
    (kw.addr f1)
  have hbig : 4 ≤ m.size := by have := hs.size; omega
  have em : m' = answer _ (by rw [hsz]; exact hbig) (getRow m e c 4 hs hc (by decide))
    (getRec m e (getRow m e c 4 hs hc (by decide)) 0 hs hg (by decide) +
      firstSlot m _ _ 0 kw.size kw.word * sizeOf c) (sizeOf c) := rfl
  have hq := answer_quiet (m := holdSlot m e c _ _ _ _ _ hs hl hc hg (kw.addr f1))
    (by rw [hsz]; exact hbig) (getRow m e c 4 hs hc (by decide))
    (getRec m e (getRow m e c 4 hs hc (by decide)) 0 hs hg (by decide) +
      firstSlot m _ _ 0 kw.size kw.word * sizeOf c) (sizeOf c)
  rw [em]
  refine ⟨by simp [answer, Mem.read_set], fun c' f hc' hf => ?_, _, _, ht, ?_, ?_,
    hsp.1.quiet hq⟩
  · rw [quiet_row hq (by omega)]; exact hsp.2 c' f hc' (by omega)
  · have e2 : ∀ (q : Mem) (h : 4 ≤ q.size) (a b c : UInt64), (answer q h a b c).read 2 = b := by
      intro q h a b c; simp [answer, Mem.read_set]
    rw [e2, UInt64.toNat_add, UInt64.toNat_mul, toNat_sizeOf hc, getRec_eq, eg]
    show ((recOf m e.toNat (pageAt m sl.block.offset) 0).toNat + _) % _ = _
    rw [ka.offset]
    -- the slot ends inside a root, which is in the range of a word
    have hw := hs.block_word (r.slab_live hsl)
    have ho := (r.slab_ok hsl).2.1
    have hn : _ < sl.pool.slots.length := f1
    rw [(r.slab_ok hsl).2.2.2.1] at hn
    have hz := Cada.Heap.classSize_pos sl.cls
    have hle := (Nat.le_div_iff_mul_le hz).mp (Nat.succ_le_of_lt hn)
    rw [Nat.succ_mul, ← ho] at hle
    unfold Block.stop Block.size at hw
    rw [← h3]
    rw [Nat.mod_eq_of_lt (a := _ * _) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  · have e3 : ∀ (q : Mem) (h : 4 ≤ q.size) (a b c : UInt64), (answer q h a b c).read 3 = c := by
      intro q h a b c; simp [answer, Mem.read_set]
    rw [e3, toNat_sizeOf hc]

end Cada.Core.Heap

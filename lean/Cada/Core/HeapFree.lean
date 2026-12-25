-- SPDX-License-Identifier: MIT
import Cada.Core.HeapAlloc

/-!
# Region heap: freeing

`freeMem` finds the allocation that starts at an offset and gives it back. A slab
that is left empty goes back to the tree, unless its class is down to its reserve.
Otherwise the slab moves to the front of its class's list.
-/

namespace Cada.Core.Heap

open Cada.Core.BlockTree
open Cada.Heap (Slab State freeSlot classSize)

/-! ## Giving a block back -/

/-- Gives the block of order `k` at `y` back to the tree. -/
@[inline] def giveBlock (m : Mem) (h : Wf m) (y k : UInt64) : Mem := (commit ⟨m, h⟩ 3 y k).mem

theorem giveBlock_spec {m : Mem} {e : Nat} (h : Space m e) {y k : UInt64} {b : Block}
    (hb : b ∈ (stateOf m).live) (hy : y.toNat = b.offset) (hk : k.toNat = b.order) :
    let m' := giveBlock m h.tree y k
    m'.read 0 = 0 ∧ Space m' e ∧ High m m' e ∧ Same m m' ∧
      Cada.BlockTree.release (stateOf m) b = .ok (stateOf m') := by
  intro m'
  obtain ⟨tree, ht⟩ := (Cada.BlockTree.release_accepts_iff h.tree.invariant b).mpr hb
  have kp := commit_keeps ⟨m, h.tree⟩ 3 y k
  obtain ⟨k1, k2, k3, k4, k5⟩ := h.keeps kp (commit ⟨m, h.tree⟩ 3 y k).wf
  have hs : stepOf 3 ⟨y.toNat, k.toNat⟩ = .release b := by rw [hy, hk]; rfl
  obtain ⟨d1, d2⟩ := commit_done (p := ⟨m, h.tree⟩) (kind := 3) (off := y) (ord := k)
    (s' := tree) (by rw [hs]; exact ht)
  refine ⟨d2, k1, k2, ⟨kp.size, k4, pageAt_same k3 k4 k5⟩, ?_⟩
  rw [ht]; exact congrArg Except.ok d1.symm

/-- What stands after some slabs and allocations are gone and the rest are untouched. -/
theorem Repr.given {m q m' : Mem} {e : Nat} {s : State} (r : Repr m e s)
    {tree : Cada.BlockTree.State} {slabs : List Slab} {large : List Block}
    (l : Low m q e) (own : ∀ x, Own m q e x)
    (row : ∀ c < 512, rowOf q e c 0 = rowOf m e c 0 ∧ rowOf q e c 1 = rowOf m e c 1)
    (hcount : ∀ c < 512, (rowOf q e c 3).toNat = slabs.countP (·.cls = c))
    (hl : Links q e) (hL : Lists (nextOf q e) (prevOf q e) (headOf q e) (pagesIn m slabs))
    (sp : Space m' e) (hi : High q m' e) (sm : Same q m') (ht : stateOf m' = tree)
    (h1 : ∀ x ∈ slabs, x ∈ s.slabs) (h2 : ∀ x ∈ large, x ∈ s.large)
    (hinv : State.Invariant { s with tree, slabs, large }) :
    Repr m' e { s with tree, slabs, large } := by
  have six := r.space.six
  have s1 := r.space.same l
  have sa := s1.trans sm
  have own' : ∀ x, Own m m' e x := fun x => (own x).trans s1
    ⟨fun f _ => hi.page _ f, fun y hy _ => hi.high y (by unfold bitsOf at hy; omega)⟩
  have t : Tied q m' e := ⟨fun c _ => congrArg _ (hi.row c 4),
    fun g _ => ⟨congrArg _ (hi.page g 4), congrArg _ (hi.page g 3)⟩⟩
  have hL' := t.lists (fun c _ x hx => by
    obtain ⟨sl, h, rfl⟩ := List.mem_map.mp hx
    exact (r.slab_room (h1 _ (List.mem_filter.mp h).1)).1) hL
  refine ⟨sp, t.links hl, hinv, ht, ?_, fun c hc => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hi.high _ (Nat.le_refl _), l.low _ (by omega) (Nat.le_refl _)]; exact r.align
  · have j := r.cls c hc
    exact ⟨by rw [hi.row, (row c hc).1]; exact j.order, by rw [hi.row, (row c hc).2]; exact j.slots,
      by rw [hi.row]; exact hcount c hc, by rw [sa.page]; exact hL'.link c hc⟩
  · exact (r.slab x (h1 x hx)).own sa (own' _) (r.slab_ok (h1 x hx)).2.2.2.2.2
  · exact (r.large x (h2 x hx)).own sa (own' _)

/-! ## Moving a slab in its list -/

/-- Takes page `g` out of its list, unless `full` says it is in none. -/
@[inline] def detach (m : Mem) (e c g : UInt64) (full : Bool) (h : Space m e.toNat)
    (l : Links m e.toNat) (hc : c.toNat < 512) (hg : g.toNat < e.toNat / 2) : Mem :=
  if full then m else unlink m e c g h l hc hg

theorem detach_spec {m : Mem} {e c g : UInt64} {full : Bool} (h : Space m e.toNat)
    (l : Links m e.toNat) (hc : c.toNat < 512) (hg : g.toNat < e.toNat / 2) :
    Relinks m (detach m e c g full h l hc hg) e.toNat ∧
      Links (detach m e c g full h l hc hg) e.toNat := by
  unfold detach; split
  · exact ⟨.refl .., l⟩
  · have := unlink_spec h l hc hg; exact ⟨this.1, this.2.1⟩

/-- The lists after a slab leaves. -/
theorem detach_lists {m : Mem} {e c g : UInt64} {full : Bool} {s : State} (r : Repr m e.toNat s)
    (hc : c.toNat < 512) (hg : g.toNat < e.toNat / 2) {pre post : List Slab} {sl : Slab}
    (h1 : s.slabs = pre ++ sl :: post) (h3 : sl.cls = c.toNat)
    (eg : g.toNat = pageAt m sl.block.offset) (hf : full = decide (sl.pool.freeCount = 0)) :
    let m' := detach m e c g full r.space r.links hc hg
    Lists (nextOf m' e.toNat) (prevOf m' e.toNat) (headOf m' e.toNat) (pagesIn m (pre ++ post)) := by
  intro m'
  have others : ∀ c', c' ≠ c.toNat → pagesIn m (pre ++ post) c' = pagesIn m s.slabs c' := by
    intro c' hne
    rw [h1, pagesIn_split, pagesIn_append, ite_eq_right (fun h => hne (h.1.symm.trans h3))]; rfl
  by_cases h0 : sl.pool.freeCount = 0
  · have : m' = m := by simp [m', detach, hf, h0]
    rw [this]
    refine r.lists.congr fun c' _ => ?_
    rw [h1, pagesIn_split, pagesIn_append, ite_eq_right (by omega)]; rfl
  · have : m' = unlink m e c g r.space r.links hc hg := by simp [m', detach, hf, h0]
    rw [this]
    obtain ⟨_, _, u3, u4, u5⟩ := unlink_spec r.space r.links hc hg
    have hold : pagesIn m s.slabs c.toNat =
        pagesIn m pre c.toNat ++ g.toNat :: pagesIn m post c.toNat := by
      rw [h1, pagesIn_split, ite_eq_left ⟨h3, by omega⟩, ← eg]; rfl
    refine (r.lists.unlink hc hold u3 u4 u5).congr fun c' _ => ?_
    by_cases ec : c' = c.toNat
    · subst ec; rw [ite_eq_left rfl, pagesIn_append]
    · rw [ite_eq_right ec]; exact others c' ec

/-- Puts page `g` at the front of the list of class `c`. -/
@[inline] def toFront (m : Mem) (e c g : UInt64) (full : Bool) (h : Space m e.toNat)
    (l : Links m e.toNat) (hc : c.toNat < 512) (hg : g.toNat < e.toNat / 2) : Mem :=
  if getRow m e c 4 h hc (by decide) = g then m else
    let d := detach m e c g full h l hc hg
    have hd := detach_spec (full := full) h l hc hg
    have hs := (h.low hd.1.low).1
    insert d e c g 0 (getRow d e c 4 hs hc (by decide)) hs hc hg (by simp; omega)
      (by rw [getRow_eq]; exact hd.2.head _ hc)

theorem toFront_spec {m : Mem} {e c g : UInt64} {full : Bool} {s : State} (r : Repr m e.toNat s)
    (hc : c.toNat < 512) (hg : g.toNat < e.toNat / 2) {pre post : List Slab} {sl sl' : Slab}
    (h1 : s.slabs = pre ++ sl :: post) (h3 : sl.cls = c.toNat)
    (eg : g.toNat = pageAt m sl.block.offset) (hf : full = decide (sl.pool.freeCount = 0))
    (hb : sl'.block = sl.block) (hc' : sl'.cls = sl.cls) (hn : 0 < sl'.pool.freeCount) :
    let m' := toFront m e c g full r.space r.links hc hg
    Relinks m m' e.toNat ∧ Links m' e.toNat ∧ Lists (nextOf m' e.toNat) (prevOf m' e.toNat)
      (headOf m' e.toNat) (pagesIn m (sl' :: (pre ++ post))) := by
  have g0 : g.toNat ≠ 0 := by
    rw [eg]; exact (r.slab_room (by rw [h1]; simp)).2.1
  have hnew : ∀ c', pagesIn m (sl' :: (pre ++ post)) c' =
      if c' = c.toNat then g.toNat :: pagesIn m (pre ++ post) c.toNat
      else pagesIn m (pre ++ post) c' := by
    intro c'
    rw [pagesIn_cons, hb, ← eg]
    by_cases ec : c' = c.toNat
    · subst ec; rw [ite_eq_left rfl, ite_eq_left ⟨hc'.trans h3, hn⟩]; rfl
    · rw [ite_eq_right ec, ite_eq_right (fun h => ec (h.1.symm.trans (hc'.trans h3)))]; rfl
  -- the page is in no list once the slab has left
  have hp := r.pages_pairwise
  rw [h1] at hp
  have hp := (slabs_perm pre post sl).pairwise_iff (fun h => Ne.symm h) |>.mp hp
  have hout : ∀ c', g.toNat ∉ pagesIn m (pre ++ post) c' := by
    intro c' hx
    obtain ⟨a, h2, h4⟩ := List.mem_map.mp hx
    exact (List.pairwise_cons.mp hp).1 a (List.mem_filter.mp h2).1 (by rw [h4, eg])
  unfold toFront
  by_cases hh : getRow m e c 4 r.space hc (by decide) = g
  · simp only [ite_eq_left hh]
    have hh' : headOf m e.toNat c.toNat = g.toNat := by rw [← hh, getRow_eq]; rfl
    refine ⟨.refl .., r.links, r.lists.congr fun c' _ => ?_⟩
    rw [hnew]
    by_cases ec : c' = c.toNat
    · subst ec
      rw [ite_eq_left rfl]
      have hl := r.lists.link _ hc
      rw [hh', h1, pagesIn_split] at hl
      have hpre : pagesIn m pre c.toNat = [] := by
        rcases e1 : pagesIn m pre c.toNat with _ | ⟨x, xs⟩
        · rfl
        · rw [e1] at hl
          exact absurd (by rw [pagesIn_append, e1, hl.1]; simp) (hout c.toNat)
      rw [h1, pagesIn_split, pagesIn_append, hpre]
      rw [hpre] at hl
      split
      · rw [eg]; rfl
      next hx =>
        rw [ite_eq_right hx] at hl
        rcases e2 : pagesIn m post c.toNat with _ | ⟨y, ys⟩
        · rw [e2] at hl; exact absurd hl g0
        · rw [e2] at hl
          exact absurd (by rw [pagesIn_append, e2, hl.1]; simp) (hout c.toNat)
    · rw [ite_eq_right ec, h1, pagesIn_split, pagesIn_append,
        ite_eq_right (fun h => ec (h.1.symm.trans h3))]; rfl
  · simp only [ite_eq_right hh]
    have hd := detach_spec (full := full) r.space r.links hc hg
    have hL := detach_lists r hc hg h1 h3 eg hf
    have hs := (r.space.low hd.1.low).1
    obtain ⟨i1, i2, i3, i4, i5⟩ := insert_spec (pv := 0)
      (nx := getRow (detach m e c g full r.space r.links hc hg) e c 4 hs hc (by decide))
      hs hd.2 hc hg (by simp; omega) (by rw [getRow_eq]; exact hd.2.head _ hc)
    have eh : (getRow (detach m e c g full r.space r.links hc hg) e c 4 hs hc (by decide)).toNat =
      headOf (detach m e c g full r.space r.links hc hg) e.toNat c.toNat := by rw [getRow_eq]; rfl
    refine ⟨hd.1.trans i1, i2, ?_⟩
    refine (hL.push hc g0 (fun c' _ => hout c') (fun c' hx => ?_) ?_ ?_).congr fun c' _ => hnew c'
    · simpa using i3 c' hx
    · rw [i4, eh]; simp
    · rw [i5, eh]; simp

/-! ## Freeing a slot -/

/-- The slot that a page and an index name is held, and it is the specification's. -/
def Slotted (m : Mem) (e : UInt64) (c g i : UInt64) (s : State) (sl : Slab) : Prop :=
  Repr m e.toNat s ∧ sl ∈ s.slabs ∧ sl.cls = c.toNat ∧ g.toNat = pageAt m sl.block.offset ∧
    sl.pool.slots[i.toNat]? = some (.live 0)

/-- Gives back slot `i` of page `g`, a slab of class `c`. -/
def freeHeld (m : Mem) (e c g i : UInt64) (h : ∃ s sl, Slotted m e c g i s sl) : Mem :=
  have hs : Space m e.toNat := h.elim fun _ ⟨_, r, _⟩ => r.space
  have hl : Links m e.toNat := h.elim fun _ ⟨_, r, _⟩ => r.links
  have hc : c.toNat < 512 := h.elim fun _ ⟨_, r, a, b, _⟩ => b ▸ (r.slab_ok a).1
  have hg : g.toNat < e.toNat / 2 := h.elim fun _ ⟨_, r, a, _, b, _⟩ => b ▸ (r.slab_room a).1
  let v := getRec m e g 2 hs hg (by decide)
  let full : Bool := v = getRow m e c 1 hs hc (by decide)
  let k := getRow m e c 3 hs hc (by decide)
  if v = 1 ∧ getRow m e c 2 hs hc (by decide) < k then
    let y := getRec m e g 0 hs hg (by decide)
    let o := getRow m e c 0 hs hc (by decide)
    let d := detach m e c g full hs hl hc hg
    have hd : Space d e.toNat := (hs.low (detach_spec hs hl hc hg).1.low).1
    let q := setRow d e c 3 (k - 1) hd hc (by decide)
    have hq : Space q e.toNat := (hd.low (setRow_spec hd hc (by decide) _).1).1
    giveBlock q hq.tree y o
  else
    let b := slotBase m e g hs
    have hi : (b + (i >>> 6)).toNat < m.size := h.elim fun _ ⟨_, r, a, b, c, d⟩ =>
      (r.slab_slots a c b.symm).2.2.1.addr (List.getElem?_eq_some_iff.mp d).1
    let f := toFront m e c g full hs hl hc hg
    have hf : Relinks m f e.toNat := by
      simp only [f, toFront]; split
      · exact .refl ..
      · have hd := detach_spec (full := full) hs hl hc hg
        exact hd.1.trans (insert_spec (hs.low hd.1.low).1 hd.2 hc hg (by simp; omega)
          (by rw [getRow_eq]; exact hd.2.head _ hc)).1
    have hfs : Space f e.toNat := (hs.low hf.low).1
    let z := mark f e g b i (v - 1) hfs hg (by rw [hf.low.size]; exact hi)
    status z (by
      have h1 : z.size = m.size := by simp [z, mark, flipSlot, setRec, hf.low.size]
      have := hs.six; have := hs.size; omega) 0

/-- The specification frees the slot that is there. -/
theorem freeSlot_at {m : Mem} {e c g i : UInt64} {s : State} {sl : Slab} {o : Nat}
    (h : Slotted m e c g i s sl) (ho : o = sl.block.offset + i.toNat * classSize sl.cls) :
    ∃ pre post, s.slabs = pre ++ sl :: post ∧ freeSlot o s.slabs = some ({ sl with pool :=
      { sl.pool with slots := sl.pool.slots.set i.toNat (.free 0) } }, pre ++ post) := by
  obtain ⟨r, hsl, h3, h4, h5⟩ := h
  have hz := Cada.Heap.classSize_pos sl.cls
  have hok := r.slab_ok hsl
  -- this slab frees it
  have hfree : sl.free o = some { sl with pool :=
      { sl.pool with slots := sl.pool.slots.set i.toNat (.free 0) } } := by
    unfold Slab.free
    rw [ite_eq_left ⟨by omega, by rw [ho]; simp⟩, ho, Nat.add_sub_cancel_left,
      Nat.mul_div_cancel _ hz]
    simp only [Cada.Pool.release, h5, hok.2.2.2.2.1]
    rfl
  -- a slab that frees it holds the byte
  have holds : ∀ x ∈ s.slabs, ∀ x', x.free o = some x' → Holding o x.block := by
    intro x hx x' hx'
    obtain ⟨p, _, h6, h7⟩ := Slab.free_some hx'
    have hzx := Cada.Heap.classSize_pos x.cls
    have hkx := r.slab_ok hx
    unfold Cada.Pool.release at h6
    split at h6
    next gg h8 =>
      have h9 := (List.getElem?_eq_some_iff.mp h8).1
      rw [hkx.2.2.2.1] at h9
      have hle := (Nat.le_div_iff_mul_le hzx).mp (Nat.succ_le_of_lt h9)
      rw [Nat.succ_mul, ← hkx.2.1] at hle
      refine ⟨by omega, ?_⟩
      unfold Block.stop Block.size; omega
    next => cases h6
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hsl
  have hp := r.pages_pairwise
  rw [hsplit] at hp
  have hpre : ∀ x ∈ pre, x.free o = none := by
    intro x hx
    rcases e1 : x.free o with _ | x'
    · rfl
    · have hxs : x ∈ s.slabs := by rw [hsplit]; exact List.mem_append_left _ hx
      have := holding_unique r.space.tree.invariant (r.slab_live hxs) (r.slab_live hsl)
        (holds x hxs x' e1) (holds sl hsl _ hfree)
      exact absurd (by rw [this]) ((List.pairwise_append.mp hp).2.2 x hx sl (List.mem_cons_self ..))
  refine ⟨pre, post, hsplit, ?_⟩
  rw [hsplit]
  clear hsplit hp
  induction pre with
  | nil => simp [freeSlot, hfree]
  | cons a l ih =>
    rw [List.cons_append, freeSlot, hpre a (List.mem_cons_self ..),
      ih fun x hx => hpre x (List.mem_cons_of_mem _ hx)]
    rfl

theorem freeHeld_spec {m : Mem} {e c g i : UInt64} {s : State} {sl : Slab} {o : Nat}
    (h : Slotted m e c g i s sl) (ho : o = sl.block.offset + i.toNat * classSize sl.cls)
    (hr : Reserves m e.toNat s) : let m' := freeHeld m e c g i ⟨s, sl, h⟩
    m'.read 0 = 0 ∧ RowsKept m m' e.toNat ∧ ∃ s', Cada.Heap.free s o = .ok s' ∧
      Repr m' e.toNat s' := by
  intro m'
  obtain ⟨pre, post, h1, hfs⟩ := freeSlot_at h ho
  obtain ⟨r, hsl, h3, h4, h5⟩ := h
  have hs := r.space
  have six := hs.six
  have hc : c.toNat < 512 := h3 ▸ (r.slab_ok hsl).1
  have hg : g.toNat < e.toNat / 2 := h4 ▸ (r.slab_room hsl).1
  have ka := r.slab sl hsl
  have ks := r.slab_slots hsl h4 h3.symm
  have hlt : i.toNat < sl.pool.slots.length := (List.getElem?_eq_some_iff.mp h5).1
  have hpl := ka.slots.plain
  have hlv := live_give h5
  have hct := plain_count hpl
  have hct' := plain_count (plain_set hpl (i := i.toNat) (x := .free 0) (.inl rfl))
  simp only [List.length_set] at hct'
  have hroom : 0 < Cada.Pool.State.freeCount
      { sl.pool with slots := sl.pool.slots.set i.toNat (.free 0) } := by
    refine Nat.pos_of_ne_zero fun h => ?_
    change Cada.Pool.State.freeCount ⟨sl.pool.kind, sl.pool.slots.set i.toNat (.free 0)⟩ = 0 at h
    omega
  -- what the words say
  have ev : (getRec m e g 2 hs hg (by decide)).toNat = sl.pool.liveCount := by
    rw [getRec_eq, h4]; exact ka.live
  have en : (getRow m e c 1 hs hc (by decide)).toNat = sl.pool.slots.length := by
    rw [getRow_eq]; exact ks.1
  have ek : (getRow m e c 3 hs hc (by decide)).toNat = s.slabCount sl.cls := by
    rw [getRow_eq, h3]; exact (r.cls _ hc).count
  have er : (getRow m e c 2 hs hc (by decide)).toNat = s.config.reserved sl.cls := by
    rw [getRow_eq, h3]; exact hr _ hc
  have hfull : decide (getRec m e g 2 hs hg (by decide) = getRow m e c 1 hs hc (by decide)) =
      decide (sl.pool.freeCount = 0) := by
    refine decide_eq_decide.mpr ?_
    rw [← UInt64.toNat_inj, ev, en]; omega
  have hcond : (getRec m e g 2 hs hg (by decide) = 1 ∧
      getRow m e c 2 hs hc (by decide) < getRow m e c 3 hs hc (by decide)) ↔
      (Cada.Pool.State.liveCount { sl.pool with slots := sl.pool.slots.set i.toNat (.free 0) } = 0 ∧
        s.config.reserved sl.cls < s.slabCount sl.cls) := by
    rw [← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, ev, er, ek]
    simp only [UInt64.reduceToNat]; omega
  have hspec := Cada.Heap.free_spec r.inv o
  have hcnt : ∀ c', s.slabCount c' = (pre ++ post).countP (·.cls = c') +
      if sl.cls = c' then 1 else 0 := by
    intro c'
    unfold State.slabCount
    rw [h1, (slabs_perm pre post sl).countP_eq, List.countP_cons]; simp
  by_cases hcd : getRec m e g 2 hs hg (by decide) = 1 ∧
      getRow m e c 2 hs hc (by decide) < getRow m e c 3 hs hc (by decide)
  · -- the slab goes
    have hd := detach_spec (full := decide (getRec m e g 2 hs hg (by decide) =
      getRow m e c 1 hs hc (by decide))) hs r.links hc hg
    have hL := detach_lists r hc hg h1 h3 h4 hfull
    generalize hdd : detach m e c g (decide (getRec m e g 2 hs hg (by decide) =
      getRow m e c 1 hs hc (by decide))) hs r.links hc hg = d at hd hL
    have hds : Space d e.toNat := (hs.low hd.1.low).1
    obtain ⟨t1, t2, t3, t4⟩ := setRow_spec hds hc (f := 3) (by decide)
      (getRow m e c 3 hs hc (by decide) - 1)
    generalize hqq : setRow d e c 3 (getRow m e c 3 hs hc (by decide) - 1) hds hc (by decide) = q
      at t1 t2 t3 t4
    have hqs : Space q e.toNat := (hds.low t1).1
    have low := hd.1.low.trans t1
    have est : stateOf q = s.tree := (hs.low low).2.1.trans r.tree
    have em : m' = giveBlock q hqs.tree (getRec m e g 0 hs hg (by decide))
        (getRow m e c 0 hs hc (by decide)) := by
      subst hqq; subst hdd; simp only [m', freeHeld]; rw [ite_eq_left hcd]
    obtain ⟨g1, g2, g3, g4, g5⟩ := giveBlock_spec (b := sl.block) hqs
      (y := getRec m e g 0 hs hg (by decide)) (k := getRow m e c 0 hs hc (by decide))
      (by rw [est, ← r.tree]; exact r.slab_live hsl) (by rw [getRec_eq, h4]; exact ka.offset)
      (by rw [getRow_eq, (r.slab_ok hsl).2.1, h3]; exact (r.cls _ hc).order)
    rw [est] at g5
    rw [em]
    generalize giveBlock q hqs.tree _ _ = z at g1 g2 g3 g4 g5
    have hf : Cada.Heap.free s o = .ok { s with tree := stateOf z, slabs := pre ++ post } := by
      unfold Cada.Heap.free
      simp only [hfs, ite_eq_left (hcond.mp hcd), g5]
    rw [hf] at hspec
    refine ⟨g1, fun c' f hc' hf' => ?_, _, hf, ?_⟩
    · rw [g3.row, t2 _ _ hc' (by omega), ite_eq_right (by simp; omega), hd.1.row _ _ hc' (by omega)]
    · refine r.given (large := s.large) low (fun x => (hd.1.only x).trans (hs.same hd.1.low)
        ⟨fun f _ => t3 _ f, fun y hy _ => t4 y (by unfold bitsOf at hy; omega)⟩)
        (fun c' hc' => ⟨?_, ?_⟩) (fun c' hc' => ?_) ?_ ?_ g2 g3 g4 rfl ?_ (fun _ h => h) hspec.1
      · rw [t2 _ _ hc' (by decide), ite_eq_right (by simp), hd.1.row _ _ hc' (by decide)]
      · rw [t2 _ _ hc' (by decide), ite_eq_right (by simp), hd.1.row _ _ hc' (by decide)]
      · have h6 := hcnt c'
        have h7 := (hcond.mp hcd).2
        rw [t2 _ _ hc' (by decide)]
        by_cases ec : c' = c.toNat
        · rw [ite_eq_left ⟨ec, rfl⟩, pred_toNat (by omega), ek]
          rw [ite_eq_left (h3.trans ec.symm)] at h6
          rw [h3, ← ec]; omega
        · rw [ite_eq_right (fun h => ec h.1), hd.1.row _ _ hc' (by decide), (r.cls _ hc').count]
          rw [ite_eq_right (fun h => ec (h.symm.trans h3))] at h6; exact h6
      · have T : Tied d q e.toNat := ⟨fun c' hc' => congrArg UInt64.toNat (by
          rw [t2 _ _ hc' (by decide), ite_eq_right (by simp)]),
          fun x _ => ⟨congrArg _ (t3 x 4), congrArg _ (t3 x 3)⟩⟩
        exact T.links hd.2
      · have T : Tied d q e.toNat := ⟨fun c' hc' => congrArg UInt64.toNat (by
          rw [t2 _ _ hc' (by decide), ite_eq_right (by simp)]),
          fun x _ => ⟨congrArg _ (t3 x 4), congrArg _ (t3 x 3)⟩⟩
        refine T.lists (fun c' _ x hx => ?_) hL
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        refine (r.slab_room ?_).1
        rw [h1]; exact (slabs_perm pre post sl).symm.subset
          (List.mem_cons_of_mem _ (List.mem_filter.mp ha).1)
      · intro x hx
        rw [h1]; exact (slabs_perm pre post sl).symm.subset (List.mem_cons_of_mem _ hx)
  · -- the slab stays
    obtain ⟨f1, f2, f3⟩ := toFront_spec (sl' := { sl with pool :=
      { sl.pool with slots := sl.pool.slots.set i.toNat (.free 0) } }) r hc hg h1 h3 h4 hfull rfl rfl hroom
    have hadd : (slotBase m e g hs + (i >>> 6)).toNat < m.size := ks.2.2.1.addr hlt
    have hfsp := (hs.low f1.low).1
    have hv1 : (getRec m e g 2 hs hg (by decide) - 1).toNat =
        Cada.Pool.State.liveCount { sl.pool with slots := sl.pool.slots.set i.toNat (.free 0) } := by
      rw [pred_toNat (by omega), ev]; exact Nat.sub_eq_of_eq_add hlv.symm
    obtain ⟨k1, k2⟩ := mark_spec r f1 hsl hfsp hg (by rw [f1.low.size]; exact hadd) h4
      (slotBase_eq hs hg) hlt (.inr ⟨h5, rfl⟩) hv1
    have em : m' = status (mark (toFront m e c g _ hs r.links hc hg) e g (slotBase m e g hs) i
        (getRec m e g 2 hs hg (by decide) - 1) hfsp hg (by rw [f1.low.size]; exact hadd))
        (by rw [k1.low.size]; have := hs.size; omega) 0 := by
      simp only [m', freeHeld]; rw [ite_eq_right hcd]
    have hf : Cada.Heap.free s o = .ok { s with slabs := { sl with pool :=
        { sl.pool with slots := sl.pool.slots.set i.toNat (.free 0) } } :: (pre ++ post) } := by
      unfold Cada.Heap.free
      simp only [hfs, ite_eq_right (mt hcond.mpr hcd)]
    rw [hf] at hspec
    have hq := status_quiet (m := mark (toFront m e c g _ hs r.links hc hg) e g (slotBase m e g hs) i
        (getRec m e g 2 hs hg (by decide) - 1) hfsp hg (by rw [f1.low.size]; exact hadd))
        (by rw [k1.low.size]; have := hs.size; omega) 0
    rw [em]
    refine ⟨read_status .., fun c' f hc' hf' => ?_, _, hf, Repr.quiet ?_ hq⟩
    · rw [quiet_row hq (by omega)]; exact k1.row c' f hc' (by omega)
    · refine r.remark (sl := sl) (by rw [h1]; exact slabs_perm pre post sl) (.refl _) rfl hspec.1 k1
        (k2.links f2) (k2.lists (fun c' _ x hx => ?_) f3)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_cons.mp (List.mem_filter.mp ha).1 with rfl | ha
      · exact (r.slab_room hsl).1
      · refine (r.slab_room ?_).1
        rw [h1]; exact (slabs_perm pre post sl).symm.subset (List.mem_cons_of_mem _ ha)

/-! ## Free and usable size, for any offset -/

/-- What `find` tells its callers when it succeeds. -/
theorem found_at {q : Mem} {e off : UInt64} {s : State} (r : Repr q e.toNat s)
    (hf : Found q e.toNat s off.toNat) (h0 : q.read 0 = 0) :
    (q.read 1).toNat < e.toNat / 2 ∧
    ((∃ sl, (recOf q e.toNat (q.read 1).toNat 1).toNat < 512 ∧
        Slotted q e (recOf q e.toNat (q.read 1).toNat 1) (q.read 1) (q.read 2) s sl ∧
        off.toNat = sl.block.offset + (q.read 2).toNat * classSize sl.cls) ∨
      ∃ b, ¬ (recOf q e.toNat (q.read 1).toNat 1).toNat < 512 ∧ b ∈ s.large ∧
        off.toNat = b.offset ∧ (q.read 3).toNat = b.order) := by
  rcases hf with ⟨sl, _, h1, h2, h3, h4, _⟩ | ⟨b, _, h1, h2, h3, h4⟩ | ⟨h1, _⟩
  · have hc := (r.slab sl h1).cls
    have h5 := (r.slab_ok h1).1
    refine ⟨by rw [h2]; exact (r.slab_room h1).1, .inl ⟨sl, ?_, ⟨r, h1, ?_, h2, h3⟩, h4⟩⟩
    · rw [h2, hc]; exact h5
    · rw [h2, hc]
  · have hc := (r.large b h1).cls
    have := r.space.block_pages ((r.live_iff b).mpr (.inr h1))
    exact ⟨by omega, .inr ⟨b, by rw [h2, hc]; decide, h1, h3, h4⟩⟩
  · rw [h0] at h1; exact absurd h1 (by decide)

/-- Frees the allocation that starts at `off`. -/
def freeMem (m : Mem) (e off : UInt64) (h : ∃ s, Repr m e.toNat s) : Mem :=
  let q := find m e h off
  have hq : ∃ s, Repr q e.toNat s ∧ Found q e.toNat s off.toNat := h.elim fun s r =>
    ⟨s, r.quiet (find_spec r off).1, (find_spec r off).2⟩
  have hs : Space q e.toNat := hq.elim fun _ r => r.1.space
  have h5 : 5 < q.size := by have := hs.six; have := hs.size; omega
  if h0 : q.get 0 (by simp; omega) = 0 then
    have h0' : q.read 0 = 0 := by simpa using h0
    let g := q.get 1 (by simp; omega)
    have hg : g.toNat < e.toNat / 2 := by
      simp only [g, Mem.get_eq]; exact hq.elim fun _ r => (found_at r.1 r.2 h0').1
    let c := getRec q e g 1 hs hg (by decide)
    if hc : c < 512 then
      freeHeld q e c g (q.get 2 (by simp; omega)) (by
        obtain ⟨s, r, f⟩ := hq
        simp only [c, g, getRec_eq, Mem.get_eq] at hc ⊢
        rcases (found_at r f h0').2 with ⟨sl, _, k, _⟩ | ⟨_, k, _⟩
        · exact ⟨s, sl, k⟩
        · exact absurd hc k)
    else giveBlock q hs.tree off (q.get 3 (by simp; omega))
  else q

/-- What a call that answers only a status answered. -/
noncomputable def freeReply (m : Mem) : Cada.Heap.Reply :=
  if m.read 0 = 0 then .done else .refused (refusalOf (m.read 0).toNat)

/-- `freeMem` does what the specification's `free` does, on every offset. -/
theorem freeMem_spec {m : Mem} {e : UInt64} {s : State} (r : Repr m e.toNat s)
    (hr : Reserves m e.toNat s) (off : UInt64) : let m' := freeMem m e off ⟨s, r⟩
    let x := Cada.Heap.exec s (.free off.toNat)
    Repr m' e.toNat x.1 ∧ freeReply m' = x.2 ∧ RowsKept m m' e.toNat := by
  intro m' x
  obtain ⟨hq, hf⟩ := find_spec r off
  have r' := r.quiet hq
  have hs := r'.space
  have six := hs.six
  have k0 : RowsKept m (find m e ⟨s, r⟩ off) e.toNat := fun c f _ _ => quiet_row hq (by omega) c f
  have hr' : Reserves (find m e ⟨s, r⟩ off) e.toNat s := hr.kept k0 rfl
  have hspec := Cada.Heap.free_spec r.inv off.toNat
  by_cases h0 : (find m e ⟨s, r⟩ off).read 0 = 0
  · obtain ⟨hg, hk⟩ := found_at r' hf h0
    rcases hk with ⟨sl, h1, h2, h3⟩ | ⟨b, h1, h2, h3, h4⟩
    · have em : m' = freeHeld (find m e ⟨s, r⟩ off) e _ _ _ ⟨s, sl, h2⟩ := by
        simp only [m', freeMem, Mem.get_eq, getRec_eq, UInt64.reduceToNat]
        rw [dite_eq_left h0, dite_eq_left (UInt64.lt_iff_toNat_lt.mpr h1)]
      obtain ⟨g1, g2, s', g3, g4⟩ := freeHeld_spec h2 h3 hr'
      have ex : x = (s', .done) := by simp only [x, Cada.Heap.exec, g3]
      rw [em, ex]
      exact ⟨g4, by unfold freeReply; rw [ite_eq_left g1],
        fun c f hc hf => (g2 c f hc hf).trans (k0 c f hc hf)⟩
    · have hb := (r'.live_iff b).mpr (.inr h2)
      have em : m' = giveBlock (find m e ⟨s, r⟩ off) hs.tree off ((find m e ⟨s, r⟩ off).read 3) := by
        simp only [m', freeMem, Mem.get_eq, getRec_eq, UInt64.reduceToNat]
        rw [dite_eq_left h0, dite_eq_right (mt UInt64.lt_iff_toNat_lt.mp h1)]
      obtain ⟨g1, g2, g3, g4, g5⟩ := giveBlock_spec hs hb h3 h4
      rw [r'.tree] at g5
      -- the specification finds the same block
      have hnone : freeSlot off.toNat s.slabs = none := by
        rcases e1 : freeSlot off.toNat s.slabs with _ | ⟨sl', others⟩
        · rfl
        · obtain ⟨sl, p1, p2⟩ := Cada.Heap.freeSlot_some e1
          obtain ⟨p, _, p3, p4⟩ := Slab.free_some p2
          have hsl : sl ∈ s.slabs := p1.symm.subset (List.mem_cons_self ..)
          obtain ⟨gg, p5⟩ := (Cada.Pool.release_accepts_iff sl.pool _).mp ⟨p, p3⟩
          have m1 : (⟨off.toNat, classSize sl.cls⟩ : Cada.Heap.Span) ∈ sl.spans :=
            Cada.Heap.mem_spansFrom.mpr ⟨_, gg, p5, by rw [p4]⟩
          have hlen := (List.getElem?_eq_some_iff.mp p5).1
          have hok := r.slab_ok hsl
          rw [hok.2.2.2.1] at hlen
          have hz := Cada.Heap.classSize_pos sl.cls
          have hle := (Nat.le_div_iff_mul_le hz).mp (Nat.succ_le_of_lt hlen)
          rw [Nat.succ_mul, ← hok.2.1] at hle
          have e2 := holding_unique r'.space.tree.invariant (off := off.toNat) hb
            (r'.slab_live hsl) ⟨by omega, by
              have := b.size_pos; unfold Block.stop; omega⟩
            ⟨by omega, by unfold Block.stop Block.size; omega⟩
          have c1 := (r'.large b h2).cls
          have c2 := (r'.slab sl hsl).cls
          rw [e2] at c1; have := hok.1; omega
      have hfind : s.large.find? (·.offset = off.toNat) = some b := by
        rcases e1 : s.large.find? (·.offset = off.toNat) with _ | b'
        · have := List.find?_eq_none.mp e1 b h2
          simp [h3] at this
        · have h6 := List.mem_of_find?_eq_some e1
          have h7 : b'.offset = off.toNat := by simpa using List.find?_some e1
          have := holding_unique r'.space.tree.invariant (off := off.toNat) hb
            ((r'.live_iff b').mpr (.inr h6)) ⟨by omega, by
              have := b.size_pos; unfold Block.stop; omega⟩
            ⟨by omega, by have := b'.size_pos; unfold Block.stop; omega⟩
          rw [this]; exact e1
      have hfr : Cada.Heap.free s off.toNat = .ok { s with
          tree := stateOf (giveBlock (find m e ⟨s, r⟩ off) hs.tree off
            ((find m e ⟨s, r⟩ off).read 3)), large := s.large.erase b } := by
        unfold Cada.Heap.free; simp only [hnone, hfind, g5]
      rw [hfr] at hspec
      have ex : x = ({ s with tree := stateOf (giveBlock (find m e ⟨s, r⟩ off) hs.tree off
          ((find m e ⟨s, r⟩ off).read 3)), large := s.large.erase b }, .done) := by
        simp only [x, Cada.Heap.exec, hfr]
      rw [em, ex]
      refine ⟨?_, by unfold freeReply; rw [ite_eq_left g1], fun c f hc hf => ?_⟩
      · exact r'.given (slabs := s.slabs) (.refl _ _) (fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩)
          (fun _ _ => ⟨rfl, rfl⟩) (fun c hc => (r'.cls c hc).count) r'.links r'.lists g2 g3 g4 rfl
          (fun _ h => h) (fun _ h => List.mem_of_mem_erase h) hspec.1
      · rw [g3.row]; exact k0 c f hc hf
  · have em : m' = find m e ⟨s, r⟩ off := by
      simp only [m', freeMem, Mem.get_eq, UInt64.reduceToNat]; rw [dite_eq_right h0]
    rcases hf with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h5, hn⟩
    · exact absurd h h0
    · exact absurd h h0
    · have ex : x = (s, .refused .notLive) := by
        rcases e1 : Cada.Heap.free s off.toNat with y | s'
        · rw [e1] at hspec
          simp only [x, Cada.Heap.exec, e1, hspec.1]
        · rw [e1] at hspec
          obtain ⟨_, _, sp, p1, p2⟩ := hspec
          exact absurd p1 (hn sp (p2.symm.subset (List.mem_cons_self ..)))
      rw [em, ex]
      exact ⟨r', by unfold freeReply; rw [h5]; rfl, k0⟩

/-- Answers with the usable size, in word 3, of the allocation that starts at `off`. -/
def sizeMem (m : Mem) (e off : UInt64) (h : ∃ s, Repr m e.toNat s) : Mem :=
  let q := find m e h off
  have hq : ∃ s, Repr q e.toNat s ∧ Found q e.toNat s off.toNat := h.elim fun s r =>
    ⟨s, r.quiet (find_spec r off).1, (find_spec r off).2⟩
  have hs : Space q e.toNat := hq.elim fun _ r => r.1.space
  have h5 : 5 < q.size := by have := hs.six; have := hs.size; omega
  if h0 : q.get 0 (by simp; omega) = 0 then
    have h0' : q.read 0 = 0 := by simpa using h0
    let g := q.get 1 (by simp; omega)
    have hg : g.toNat < e.toNat / 2 := by
      simp only [g, Mem.get_eq]; exact hq.elim fun _ r => (found_at r.1 r.2 h0').1
    let c := getRec q e g 1 hs hg (by decide)
    let z := if c < 512 then sizeOf c else single (q.get 3 (by simp; omega))
    answer q (by omega) g off z
  else q

/-- What a call for a size answered. -/
noncomputable def sizeReply (m : Mem) : Cada.Heap.Reply :=
  if m.read 0 = 0 then .size (m.read 3).toNat else .refused (refusalOf (m.read 0).toNat)

/-- `sizeMem` answers what the specification's `usableSize` does, on every offset. -/
theorem sizeMem_spec {m : Mem} {e : UInt64} {s : State} (r : Repr m e.toNat s)
    (off : UInt64) : let m' := sizeMem m e off ⟨s, r⟩
    let x := Cada.Heap.exec s (.usableSize off.toNat)
    Repr m' e.toNat x.1 ∧ sizeReply m' = x.2 ∧ RowsKept m m' e.toNat := by
  intro m' x
  obtain ⟨hq, hf⟩ := find_spec r off
  have r' := r.quiet hq
  have hs := r'.space
  have six := hs.six
  have k0 : RowsKept m (find m e ⟨s, r⟩ off) e.toNat := fun c f _ _ => quiet_row hq (by omega) c f
  by_cases h0 : (find m e ⟨s, r⟩ off).read 0 = 0
  · have h4 : 4 ≤ (find m e ⟨s, r⟩ off).size := by have := hs.size; omega
    have key : ∀ z : UInt64, (⟨off.toNat, z.toNat⟩ : Cada.Heap.Span) ∈ s.live →
        m' = answer (find m e ⟨s, r⟩ off) h4 ((find m e ⟨s, r⟩ off).read 1) off z →
        Repr m' e.toNat x.1 ∧ sizeReply m' = x.2 ∧ RowsKept m m' e.toNat := by
      intro z hz em
      have ex : x = (s, .size z.toNat) := by
        simp only [x, Cada.Heap.exec, (Cada.Heap.usableSize_ok_iff r.inv _ _).mpr hz]
      have hq2 := answer_quiet h4 ((find m e ⟨s, r⟩ off).read 1) off z
      rw [em, ex]
      refine ⟨r'.quiet hq2, ?_, fun c f hc hf => (quiet_row hq2 (by omega) c f).trans (k0 c f hc hf)⟩
      unfold sizeReply
      simp [answer, Mem.read_set]
    obtain ⟨hg, hk⟩ := found_at r' hf h0
    rcases hk with ⟨sl, h1, ⟨_, h2, h3, h5, h6⟩, h7⟩ | ⟨b, h1, h2, h3, h5⟩
    · refine key (sizeOf (recOf (find m e ⟨s, r⟩ off) e.toNat
        ((find m e ⟨s, r⟩ off).read 1).toNat 1)) ?_ ?_
      · rw [toNat_sizeOf h1, ← h3]
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨sl, h2, ?_⟩)
        exact Cada.Heap.mem_spansFrom.mpr ⟨_, 0, h6, by rw [h7]⟩
      · simp only [m', sizeMem, Mem.get_eq, getRec_eq, UInt64.reduceToNat]
        rw [dite_eq_left h0, ite_eq_left (UInt64.lt_iff_toNat_lt.mpr h1)]
    · have hk64 : ((find m e ⟨s, r⟩ off).read 3).toNat < 64 := by
        rw [h5]
        obtain ⟨_, y, hy, _, _, h8, h9, _⟩ :=
          hs.block_root ((r'.live_iff b).mpr (.inr h2))
        have h10 := hs.tree.order y hy
        refine Nat.lt_of_not_le fun h => ?_
        have h11 : 2 ^ 64 ≤ 2 ^ b.order := Nat.pow_le_pow_right (by decide) h
        have h12 : 2 ^ (levelOf (find m e ⟨s, r⟩ off) y + minOf (find m e ⟨s, r⟩ off)) ≤ 2 ^ 63 :=
          Nat.pow_le_pow_right (by decide) h10
        have := h8.1
        unfold Block.stop Block.size at h9; omega
      refine key (single ((find m e ⟨s, r⟩ off).read 3)) ?_ ?_
      · rw [toNat_single hk64, h5]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨b, h2, by rw [h3]; rfl⟩)
      · simp only [m', sizeMem, Mem.get_eq, getRec_eq, UInt64.reduceToNat]
        rw [dite_eq_left h0, ite_eq_right (mt UInt64.lt_iff_toNat_lt.mp h1)]
  · have em : m' = find m e ⟨s, r⟩ off := by
      simp only [m', sizeMem, Mem.get_eq, UInt64.reduceToNat]; rw [dite_eq_right h0]
    rcases hf with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h5, hn⟩
    · exact absurd h h0
    · exact absurd h h0
    · have ex : x = (s, .refused .notLive) := by
        have : s.live.find? (·.offset = off.toNat) = none :=
          List.find?_eq_none.mpr fun sp hp => by simpa using hn sp hp
        simp only [x, Cada.Heap.exec, Cada.Heap.usableSize, this]
      rw [em, ex]
      exact ⟨r', by unfold sizeReply; rw [h5]; rfl, k0⟩

end Cada.Core.Heap

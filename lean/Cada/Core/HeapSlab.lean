-- SPDX-License-Identifier: MIT
import Cada.Core.HeapMark

/-!
# Region heap: making a slab

`addSlab` takes a block from the tree, writes its page's words, sets every slot free
and puts it at the end of its class's list.
-/

namespace Cada.Core.Heap

open Cada.Core.BlockTree
open Cada.Heap (Slab State)

/-! ## Writes to one block's words -/

/-- Only the words of a block's first page, its links apart, and its slots differ. -/
structure Only (m m' : Mem) (e : Nat) (b : Block) : Prop where
  /-- The memory is as large. -/
  size : m'.size = m.size
  /-- Every other word is the same. -/
  other : ∀ q, ¬ (e + 2561 + 5 * pageAt m b.offset ≤ q ∧
      q < e + 2561 + 5 * pageAt m b.offset + 3) →
    ¬ (bitsOf m e (pageAt m b.offset) ≤ q ∧ q < bitsOf m e (pageAt m b.offset + pagesOf m b)) →
    m'.read q = m.read q

theorem Only.spec {m m' : Mem} {e : Nat} {b : Block} (h : Space m e) (hb : b ∈ (stateOf m).live)
    (o : Only m m' e b) : Low m m' e ∧
      (∀ c f, c < 512 → f < 5 → rowOf m' e c f = rowOf m e c f) ∧ Tied m m' e ∧
      ∀ x ∈ (stateOf m).live, x.Disjoint b → Own m m' e x := by
  obtain ⟨p1, p2, p3⟩ := h.block_pages hb
  have lo : ∀ q < e + 2561, m'.read q = m.read q := fun q hq =>
    o.other q (by omega) (by unfold bitsOf; omega)
  have rc : ∀ g < e / 2, ∀ f < 5, (g = pageAt m b.offset → 3 ≤ f) →
      recOf m' e g f = recOf m e g f := by
    intro g hg f hf hn
    refine o.other _ ?_ (by unfold bitsOf; omega)
    intro ⟨h1, h2⟩
    have : g = pageAt m b.offset := by omega
    have := hn this; omega
  refine ⟨⟨o.size, fun q _ hq => lo q (by omega)⟩, fun c f hc hf => lo _ (by omega),
    ⟨fun c hc => congrArg _ (lo _ (by omega)), fun g hg =>
      ⟨congrArg _ (rc g hg 4 (by decide) (by omega)),
        congrArg _ (rc g hg 3 (by decide) (by omega))⟩⟩, fun x hx hd => ?_⟩
  have hap := h.pages_apart hx hb hd
  obtain ⟨q1, q2, q3⟩ := h.block_pages hx
  refine ⟨fun f hf => rc _ (by omega) f (by omega) (by omega), fun q h1 h2 => ?_⟩
  refine o.other q (by unfold bitsOf at h1; omega) ?_
  rcases hap with hap | hap
  · have := bitsOf_mono m e hap; omega
  · have := bitsOf_mono m e hap; omega

theorem live_disjoint {s : Cada.BlockTree.State} (hs : s.Invariant) {a b : Block}
    (ha : a ∈ s.live) (hb : b ∈ s.live) (hn : a ≠ b) : a.Disjoint b := by
  have hp := Cada.BlockTree.live_pairwise hs
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
  rw [List.pairwise_iff_getElem] at hp
  rcases Nat.lt_trichotomy j k with h' | h' | h'
  · exact hp j k hj hk h'
  · subst h'; exact absurd rfl hn
  · exact (hp k j hk hj h').symm

/-! ## A page's words -/

/-- Writes the offset and class of page `g`. -/
@[inline] def name (m : Mem) (e g y c : UInt64) (h : Space m e.toNat)
    (hg : g.toNat < e.toNat / 2) : Mem :=
  have h1 := (h.low (setRec_spec h hg (f := 0) (by decide) y).1).1
  setRec (setRec m e g 0 y h hg (by decide)) e g 1 c h1 hg (by decide)

theorem name_spec {m : Mem} {e g y c : UInt64} (h : Space m e.toNat)
    (hg : g.toNat < e.toNat / 2) {b : Block} (eg : g.toNat = pageAt m b.offset) :
    Only m (name m e g y c h hg) e.toNat b ∧
      recOf (name m e g y c h hg) e.toNat g.toNat 0 = y ∧
      recOf (name m e g y c h hg) e.toNat g.toNat 1 = c := by
  have h1 := (h.low (setRec_spec h hg (f := 0) (by decide) y).1).1
  have a0 := h.recAddr hg (f := 0) (by decide)
  have a1 := h1.recAddr hg (f := 1) (by decide)
  have key : ∀ q, (name m e g y c h hg).read q = if q = e.toNat + 2561 + 5 * g.toNat + 1 then c
      else if q = e.toNat + 2561 + 5 * g.toNat + 0 then y else m.read q := by
    intro q
    simp only [name, setRec, Mem.read_set, a0.1, a1.1]; rfl
  refine ⟨⟨by simp [name, setRec], fun q h1 _ => ?_⟩, ?_, ?_⟩
  · rw [key, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [recOf, key, ite_eq_right (by omega), ite_eq_left rfl]
  · rw [recOf, key, ite_eq_left rfl]

/-- Writes the words of a page that starts a slab of `n` slots, all free. -/
@[inline] def fresh (m : Mem) (e g y c n : UInt64) (h : Space m e.toNat)
    (hg : g.toNat < e.toNat / 2)
    (hb : (slotBase m e g h).toNat + ((n + 63) >>> 6).toNat ≤ m.size) : Mem :=
  have h1 := (h.low (setRec_spec h hg (f := 0) (by decide) y).1).1
  have h2 : Space (name m e g y c h hg) e.toNat :=
    (h1.low (setRec_spec h1 hg (f := 1) (by decide) c).1).1
  let b := slotBase m e g h
  freshSlots (setRec (name m e g y c h hg) e g 2 0 h2 hg (by decide)) b
    ((n + 63) >>> 6) n 0 (by simpa [name, setRec] using hb) (Nat.lt_of_le_of_lt hb h.word)

theorem fresh_spec {m : Mem} {e g y c n : UInt64} (h : Space m e.toNat)
    (hg : g.toNat < e.toNat / 2) {b : Block} (hbl : b ∈ (stateOf m).live)
    (eg : g.toNat = pageAt m b.offset) (ey : y.toNat = b.offset)
    (hn : n.toNat = 2 ^ b.order / Cada.Heap.classSize c.toNat) (hn' : n.toNat ≤ 65536)
    (hb : (slotBase m e g h).toNat + ((n + 63) >>> 6).toNat ≤ m.size) :
    Only m (fresh m e g y c n h hg hb) e.toNat b ∧
      SlabAt (fresh m e g y c n h hg hb) e.toNat
        ⟨c.toNat, b, ⟨.plain, .replicate n.toNat (.free 0)⟩⟩ := by
  have h1 := (h.low (setRec_spec h hg (f := 0) (by decide) y).1).1
  have h2 : Space (name m e g y c h hg) e.toNat :=
    (h1.low (setRec_spec h1 hg (f := 1) (by decide) c).1).1
  have h3 := (h2.low (setRec_spec h2 hg (f := 2) (by decide) 0).1).1
  have a0 := h.recAddr hg (f := 0) (by decide)
  have a1 := h1.recAddr hg (f := 1) (by decide)
  have a2 := h2.recAddr hg (f := 2) (by decide)
  have ew : ((n + 63) >>> 6).toNat = wordsFor n.toNat := by
    rw [toNat_shr (by decide), UInt64.toNat_add]
    simp only [UInt64.reduceToNat, wordsFor]; omega
  have es := slotBase_eq h hg
  have hbs : (slotBase m e g h).toNat = bitsOf m e.toNat (pageAt m b.offset) := by rw [es, eg]
  have hmo := (h.block_root hbl).1
  have hle := wordsFor_le h hmo hn
  have hsz : (setRec (name m e g y c h hg) e g 2 0 h2 hg (by decide)).size = m.size := by
    simp [name, setRec]
  have hbb : (slotBase m e g h).toNat + ((n + 63) >>> 6).toNat ≤
      (setRec (name m e g y c h hg) e g 2 0 h2 hg (by decide)).size := by rw [hsz]; exact hb
  have fr := freshSlots_read (setRec (name m e g y c h hg) e g 2 0 h2 hg (by decide))
    (slotBase m e g h) ((n + 63) >>> 6) n 0 hbb (Nat.lt_of_le_of_lt hb h.word)
  have fs := freshSlots_spec (setRec (name m e g y c h hg) e g 2 0 h2 hg (by decide))
    (slotBase m e g h) ((n + 63) >>> 6) n hbb (Nat.lt_of_le_of_lt hb h.word)
    (by rw [ew]; unfold wordsFor; omega) (by rw [ew]; unfold wordsFor; omega)
  have key : ∀ q, (setRec (name m e g y c h hg) e g 2 0 h2 hg (by decide)).read q =
      if q = e.toNat + 2561 + 5 * g.toNat + 2 then 0
      else if q = e.toNat + 2561 + 5 * g.toNat + 1 then c
      else if q = e.toNat + 2561 + 5 * g.toNat + 0 then y else m.read q := by
    intro q
    simp only [name, setRec, Mem.read_set, a0.1, a1.1, a2.1]; rfl
  have o : Only m (fresh m e g y c n h hg hb) e.toNat b := by
    refine ⟨fr.1.trans hsz, fun q h4 h5 => ?_⟩
    rw [bitsOf_add] at h5
    rw [fresh, fr.2 q, ite_eq_right (by rw [hbs, ew]; simp only [UInt64.toNat_zero]; omega), key,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have sm := h.same (o.spec h hbl).1
  have rd : ∀ f < 3, recOf (fresh m e g y c n h hg hb) e.toNat (pageAt m b.offset) f =
      (setRec (name m e g y c h hg) e g 2 0 h2 hg (by decide)).read
        (e.toNat + 2561 + 5 * g.toNat + f) := by
    intro f hf
    rw [recOf, fresh, fr.2, ← eg, ite_eq_right]
    rw [es]; unfold bitsOf; omega
  refine ⟨o, ?_, ?_, ?_, ?_⟩
  · rw [sm.page]; show (recOf _ _ (pageAt m b.offset) 0).toNat = _
    rw [rd 0 (by decide), key, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl]; exact ey
  · rw [sm.page]; show (recOf _ _ (pageAt m b.offset) 1).toNat = _
    rw [rd 1 (by decide), key, ite_eq_right (by omega), ite_eq_left rfl]
  · rw [sm.page]; show (recOf _ _ (pageAt m b.offset) 2).toNat = _
    rw [rd 2 (by decide), key, ite_eq_left rfl]
    simp [Cada.Pool.State.liveCount, List.countP_replicate, Cada.Pool.Slot.isLive]
  · rw [sm.page]
    show Slots _ (bitsOf _ _ (pageAt m b.offset)) _ _
    rw [show bitsOf (fresh m e g y c n h hg hb) e.toNat = bitsOf m e.toNat by
      funext x; unfold bitsOf; rw [sm.min], ← hbs]
    simp only [List.length_replicate]
    rw [← ew]
    exact fs

/-! ## After a block is taken -/

/-- What a successful take leaves of a heap's words: everything, and one more live
block. -/
structure Taken (m m' : Mem) (e : Nat) (s : State) (b : Block) (tree : Cada.BlockTree.State) :
    Prop where
  /-- The specification's take. -/
  step : ∀ {k}, b.order = k → Cada.BlockTree.take s.tree k = .ok (b, tree)
  /-- The words after it. -/
  space : Space m' e
  /-- They hold the new tree. -/
  words : stateOf m' = tree
  /-- The heap's own are as they were. -/
  high : High m m' e
  /-- Pages keep their numbers. -/
  same : Same m m'
  /-- The live blocks are one more. -/
  live : tree.live.Perm (b :: s.tree.live)

/-- Takes a block of order `k` from the heap's tree. -/
@[inline] def takeBlock (m : Mem) (h : Wf m) (k : UInt64) : Mem := (take ⟨m, h⟩ k).mem

theorem takeBlock_spec {m : Mem} {e : Nat} {s : State} (r : Repr m e s) (k : UInt64) :
    let m' := takeBlock m r.space.tree k
    (m'.read 0 = 0 ∧ ∃ tree, (m'.read 3).toNat = k.toNat ∧
        Taken m m' e s ⟨(m'.read 2).toNat, k.toNat⟩ tree) ∨
      (m'.read 0 ≠ 0 ∧ Repr m' e s ∧ ∃ x, Cada.BlockTree.take s.tree k.toNat = .error x) := by
  intro m'
  have ht := take_eq ⟨m, r.space.tree⟩ k
  have hst : (⟨m, r.space.tree⟩ : BlockTree).state = s.tree := r.tree
  have kp := take_keeps ⟨m, r.space.tree⟩ k
  obtain ⟨k1, k2, k3, k4, k5⟩ := r.space.keeps kp (take ⟨m, r.space.tree⟩ k).wf
  have sm : Same m m' := ⟨kp.size, k4, pageAt_same k3 k4 k5⟩
  unfold BlockTree.takeReply at ht
  by_cases h0 : m'.read 0 = 0
  · rw [ite_eq_left (by simpa [m', takeBlock] using congrArg UInt64.toNat h0)] at ht
    simp only [hst] at ht
    have hsp := Cada.BlockTree.take_spec r.inv.2.1 k.toNat
    rw [ht] at hsp
    have h3 : (m'.read 3).toNat = k.toNat := hsp.2.1
    have ht : Cada.BlockTree.take s.tree k.toNat =
        .ok (⟨(m'.read 2).toNat, (m'.read 3).toNat⟩, (take ⟨m, r.space.tree⟩ k).state) := ht
    rw [h3] at ht
    refine .inl ⟨h0, _, h3, ⟨fun {k'} e' => ?_, k1, rfl, k2, sm, ?_⟩⟩
    · cases e'; exact ht
    · have := hsp.2.2.2.2.2
      rw [← h3]; exact this
  · rw [ite_eq_right (by
      intro x; exact h0 (UInt64.toNat_inj.mp (by simpa [m', takeBlock] using x)))] at ht
    simp only [hst] at ht
    refine .inr ⟨h0, ?_, _, ht.1⟩
    have e1 : ∀ c f, rowOf m' e c f = rowOf m e c f := k2.row
    have e2 : ∀ g f, recOf m' e g f = recOf m e g f := k2.page
    have n1 : nextOf m' e = nextOf m e := by funext g; unfold nextOf; rw [e2]
    have n2 : prevOf m' e = prevOf m e := by funext g; unfold prevOf; rw [e2]
    have n3 : headOf m' e = headOf m e := by funext g; unfold headOf; rw [e1]
    have own : ∀ b, Own m m' e b := fun b =>
      ⟨fun f _ => e2 _ f, fun q hq _ => k2.high q (by unfold bitsOf at hq; omega)⟩
    refine ⟨k1, ⟨by rw [n3]; exact r.links.head, by rw [n2]; exact r.links.prev,
      by rw [n1]; exact r.links.next⟩, r.inv, ht.2, by
        have he : m'.read e = m.read e := k2.high e (Nat.le_refl _)
        rw [he]; exact r.align,
      fun c hc => ?_, fun sl hs => (r.slab sl hs).own sm (own _) (r.slab_ok hs).2.2.2.2.2,
      fun b hb => (r.large b hb).own sm (own _)⟩
    have := r.cls c hc
    exact ⟨by rw [e1]; exact this.order, by rw [e1]; exact this.slots, by rw [e1]; exact this.count,
      by rw [n1, n2, n3, sm.page]; exact this.list⟩

/-- Every block of the state before is still live, and shares no byte with the new one. -/
theorem Taken.others {m m' : Mem} {e : Nat} {s : State} {b : Block} {tree : Cada.BlockTree.State}
    (t : Taken m m' e s b tree) : b ∈ (stateOf m').live ∧
      ∀ x ∈ s.tree.live, x ∈ (stateOf m').live ∧ x.Disjoint b := by
  have hp : (stateOf m').live.Perm (b :: s.tree.live) := by rw [t.words]; exact t.live
  have h1 := (hp.pairwise_iff Block.Disjoint.symm).mp
    (Cada.BlockTree.live_pairwise t.space.tree.invariant)
  exact ⟨hp.symm.subset (List.mem_cons_self ..), fun x hx =>
    ⟨hp.symm.subset (List.mem_cons_of_mem _ hx), ((List.pairwise_cons.mp h1).1 x hx).symm⟩⟩

/-! ## A new slab -/

theorem invariant_perm {s : State} (h : s.Invariant) {slabs : List Slab}
    (hp : slabs.Perm s.slabs) : State.Invariant { s with slabs } := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4.trans ((hp.map _).append_right _).symm,
    fun sl hs => h5 sl (hp.subset hs), fun c hc => ?_⟩
  have := h6 c hc
  unfold State.slabCount at *
  rw [show (State.mk s.config s.tree slabs s.large).slabs = slabs from rfl, hp.countP_eq]; exact this

theorem Relinks.only {m m' : Mem} {e : Nat} (h : Relinks m m' e) (b : Block) : Own m m' e b :=
  ⟨fun f hf => h.page _ f hf, fun q hq _ => h.bits q (by unfold bitsOf at hq; omega)⟩

theorem Own.trans {a b c : Mem} {e : Nat} {x : Block} (s : Same a b) (h : Own a b e x)
    (h' : Own b c e x) : Own a c e x := by
  have eb : bitsOf b e = bitsOf a e := by funext g; unfold bitsOf; rw [s.min]
  have ep : pagesOf b x = pagesOf a x := by unfold pagesOf; rw [s.min]
  obtain ⟨h1, h2⟩ := h'
  rw [s.page] at h1 h2
  rw [eb, ep] at h2
  exact ⟨fun f hf => (h1 f hf).trans (h.page f hf),
    fun q q1 q2 => (h2 q q1 q2).trans (h.bits q q1 q2)⟩

/-- The page of a block that was just taken is in range, and it has room for a slab. -/
theorem Taken.room {m m' : Mem} {e : UInt64} {s : State} {b : Block} {tree : Cada.BlockTree.State}
    (r : Repr m e.toNat s) (t : Taken m m' e.toNat s b tree) {c g : UInt64} (hc : c.toNat < 512)
    (hb : b.order = s.config.slabOrder c.toNat) (hg : g.toNat = pageAt m' b.offset) :
    g.toNat < e.toNat / 2 ∧ g.toNat ≠ 0 ∧
      (slotBase m' e g t.space).toNat + ((rowOf m' e.toNat c.toNat 1 + 63) >>> 6).toNat ≤
        m'.size ∧ (rowOf m' e.toNat c.toNat 1).toNat = 2 ^ b.order / Cada.Heap.classSize c.toNat ∧
      (rowOf m' e.toNat c.toNat 1).toNat ≤ 65536 := by
  have hl := t.others.1
  obtain ⟨p1, p2, p3⟩ := t.space.block_pages hl
  have hsl : (rowOf m' e.toNat c.toNat 1).toNat = s.config.slots c.toNat := by
    rw [t.high.row]; exact (r.cls _ hc).slots
  have hmx : s.config.slots c.toNat ≤ 65536 := (r.inv.1.2 _ hc).2.2
  have hn : (rowOf m' e.toNat c.toNat 1).toNat = 2 ^ b.order / Cada.Heap.classSize c.toNat := by
    rw [hsl, hb]; rfl
  refine ⟨by omega, by omega, ?_, hn, by omega⟩
  have hle := wordsFor_le t.space (t.space.block_root hl).1 hn
  have h7 := bitsOf_mono m' e.toNat p2
  rw [bitsOf_add] at h7
  have h8 : bitsOf m' e.toNat (e.toNat / 2) ≤ m'.size := by
    have := t.space.size; unfold bitsOf; omega
  rw [slotBase_eq t.space (by omega), hg]
  have ew : ((rowOf m' e.toNat c.toNat 1 + 63) >>> 6).toNat =
      wordsFor (rowOf m' e.toNat c.toNat 1).toNat := by
    rw [toNat_shr (by decide), UInt64.toNat_add]
    simp only [UInt64.reduceToNat, wordsFor]; omega
  rw [ew]; omega

/-- What `fitOut` needs to know of the block at page `g`. -/
structure Ready (m : Mem) (e g y c n : UInt64) (h : Space m e.toNat) (b : Block) : Prop where
  /-- It is live. -/
  live : b ∈ (stateOf m).live
  /-- Its page. -/
  page : g.toNat = pageAt m b.offset
  /-- Its offset. -/
  offset : y.toNat = b.offset
  /-- The slots it makes. -/
  slots : n.toNat = 2 ^ b.order / Cada.Heap.classSize c.toNat
  /-- No more than a pool can have. -/
  few : n.toNat ≤ 65536
  /-- Their words are in memory. -/
  room : (slotBase m e g h).toNat + ((n + 63) >>> 6).toNat ≤ m.size

theorem Ready.page_lt {m : Mem} {e g y c n : UInt64} {h : Space m e.toNat} {b : Block}
    (r : Ready m e g y c n h b) : g.toNat < e.toNat / 2 := by
  have := h.block_pages r.live; have := r.page; omega

/-- Makes the block at page `g` a slab of class `c` with `n` slots, and puts it in the
class's list after page `pv`, which is the last, or 0. -/
@[inline] def fitOut (m : Mem) (e g y c n pv : UInt64) (h : Space m e.toNat)
    (l : Links m e.toNat) (hc : c.toNat < 512) (hp : pv.toNat < e.toNat / 2)
    (hx : ∃ b, Ready m e g y c n h b) : Mem :=
  have hg : g.toNat < e.toNat / 2 := hx.elim fun _ r => r.page_lt
  have hr := hx.elim fun _ r => r.room
  let a := fresh m e g y c n h hg hr
  have ha : Space a e.toNat ∧ Links a e.toNat := by
    obtain ⟨b, r⟩ := hx
    obtain ⟨o1, _, o3, _⟩ :=
      (fresh_spec h hg r.live r.page r.offset r.slots r.few hr).1.spec h r.live
    exact ⟨(h.low o1).1, o3.links l⟩
  have h0 : (0 : UInt64).toNat < e.toNat / 2 := by have := h.six; simp; omega
  let b := insert a e c g pv 0 ha.1 hc hg hp h0
  have hb : Space b e.toNat := (ha.1.low (insert_spec ha.1 ha.2 hc hg hp h0).1.low).1
  let d := setRow b e c 3 (getRow b e c 3 hb hc (by decide) + 1) hb hc (by decide)
  have hd : Space d e.toNat := (hb.low (setRow_spec hb hc (by decide) _).1).1
  answer d (by have := hd.six; have := hd.size; omega) g y 0

/-- What `fitOut` does. -/
structure Fitted (m m' : Mem) (e g c n pv : UInt64) (b : Block) : Prop where
  /-- Its answer. -/
  done : m'.read 0 = 0 ∧ m'.read 1 = g
  /-- The tree and the alignment stay. -/
  low : Low m m' e.toNat
  /-- So do the classes, -/
  row : ∀ c' f, c' < 512 → f < 3 → rowOf m' e.toNat c' f = rowOf m e.toNat c' f
  /-- but for one more slab in one of them. -/
  count : ∀ c' < 512, rowOf m' e.toNat c' 3 =
    if c' = c.toNat then rowOf m e.toNat c' 3 + 1 else rowOf m e.toNat c' 3
  /-- Links are in range. -/
  links : Links m' e.toNat
  /-- No other block's words change. -/
  own : ∀ x ∈ (stateOf m).live, x.Disjoint b → Own m m' e.toNat x
  /-- The new slab. -/
  slab : SlabAt m' e.toNat ⟨c.toNat, b, ⟨.plain, .replicate n.toNat (.free 0)⟩⟩
  /-- Its place in its list. -/
  lists : ∀ {L : Nat → List Nat}, Lists (nextOf m e.toNat) (prevOf m e.toNat) (headOf m e.toNat) L →
    (∀ c' < 512, ∀ x ∈ L c', x < e.toNat / 2) → (∀ c' < 512, g.toNat ∉ L c') →
    pv.toNat = (L c.toNat).getLast?.getD 0 →
    Lists (nextOf m' e.toNat) (prevOf m' e.toNat) (headOf m' e.toNat)
      (fun c' => if c' = c.toNat then L c.toNat ++ [g.toNat] else L c')

theorem fitOut_spec {m : Mem} {e g y c n pv : UInt64} (h : Space m e.toNat)
    (l : Links m e.toNat) (hc : c.toNat < 512) (hp : pv.toNat < e.toNat / 2) {b : Block}
    (r : Ready m e g y c n h b) : Fitted m (fitOut m e g y c n pv h l hc hp ⟨b, r⟩) e g c n pv b := by
  have hg := r.page_lt
  obtain ⟨o, f2⟩ := fresh_spec h hg r.live r.page r.offset r.slots r.few r.room
  obtain ⟨o1, o2, o3, o4⟩ := o.spec h r.live
  have ha := (h.low o1).1
  have la := o3.links l
  have h0 : (0 : UInt64).toNat < e.toNat / 2 := by have := h.six; simp; omega
  obtain ⟨i1, i2, i3, i4, i5⟩ := insert_spec ha la hc hg hp h0
  have hb := (ha.low i1.low).1
  have k := setRow_spec hb hc (f := 3) (by decide) (getRow _ e c 3 hb hc (by decide) + 1)
  obtain ⟨k1, k2, k3, k4⟩ := k
  have six := h.six
  have hpg := (h.block_pages r.live).2.2
  have hsb := h.same o1
  -- the whole effect on each kind of word
  have rd : ∀ q, 4 ≤ q → (fitOut m e g y c n pv h l hc hp ⟨b, r⟩).read q =
      (setRow (insert (fresh m e g y c n h hg r.room) e c g pv 0 ha hc hg hp h0) e c 3
        (getRow (insert (fresh m e g y c n h hg r.room) e c g pv 0 ha hc hg hp h0) e c 3 hb hc
          (by decide) + 1) hb hc (by decide)).read q := by
    intro q hq
    simp only [fitOut]; exact (answer_quiet ..).2 q hq
  have rw' : ∀ c' f, c' < 512 → f < 5 → rowOf (fitOut m e g y c n pv h l hc hp ⟨b, r⟩) e.toNat c' f =
      if c' = c.toNat ∧ f = 3 then rowOf m e.toNat c.toNat 3 + 1 else
        rowOf (insert (fresh m e g y c n h hg r.room) e c g pv 0 ha hc hg hp h0) e.toNat c' f := by
    intro c' f hc' hf
    rw [rowOf, rd _ (by omega)]
    refine (k2 c' f hc' hf).trans ?_
    rw [getRow_eq]
    have : rowOf (insert (fresh m e g y c n h hg r.room) e c g pv 0 ha hc hg hp h0) e.toNat c.toNat
        (3 : UInt64).toNat = rowOf m e.toNat c.toNat 3 :=
      (i1.row _ _ hc (by decide)).trans (o2 _ _ hc (by decide))
    rw [this]; rfl
  have rp : ∀ g' f, recOf (fitOut m e g y c n pv h l hc hp ⟨b, r⟩) e.toNat g' f =
      recOf (insert (fresh m e g y c n h hg r.room) e c g pv 0 ha hc hg hp h0) e.toNat g' f := by
    intro g' f; rw [recOf, rd _ (by omega)]; exact k3 g' f
  have lw : Low (insert (fresh m e g y c n h hg r.room) e c g pv 0 ha hc hg hp h0)
      (fitOut m e g y c n pv h l hc hp ⟨b, r⟩) e.toNat :=
    ⟨by have := k1.size; simpa [fitOut, answer] using this,
      fun q h1 h2 => (rd q (by omega)).trans (k1.low q h1 h2)⟩
  have rl : ∀ x, Own (insert (fresh m e g y c n h hg r.room) e c g pv 0 ha hc hg hp h0)
      (fitOut m e g y c n pv h l hc hp ⟨b, r⟩) e.toNat x := fun x =>
    ⟨fun f _ => rp _ f, fun q hq _ => (rd q (by unfold bitsOf at hq; omega)).trans
      (k4 q (by unfold bitsOf at hq; omega))⟩
  have n1 : nextOf (fitOut m e g y c n pv h l hc hp ⟨b, r⟩) e.toNat = _ :=
    (funext fun g' => congrArg UInt64.toNat (rp g' 4)).trans i4
  have n2 : prevOf (fitOut m e g y c n pv h l hc hp ⟨b, r⟩) e.toNat = _ :=
    (funext fun g' => congrArg UInt64.toNat (rp g' 3)).trans i5
  have n3 : ∀ c' < 512, headOf (fitOut m e g y c n pv h l hc hp ⟨b, r⟩) e.toNat c' = _ :=
    fun c' hc' => (congrArg UInt64.toNat ((rw' c' 4 hc' (by decide)).trans
      (ite_eq_right (by simp)))).trans (i3 c' hc')
  have s1 := ha.same i1.low
  have s2 := hb.same lw
  refine ⟨by simp [fitOut, answer, Mem.read_set], (o1.trans i1.low).trans lw, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro c' f hc' hf
    rw [rw' c' f hc' (by omega), ite_eq_right (by omega), i1.row c' f hc' (by omega)]
    exact o2 c' f hc' (by omega)
  · intro c' hc'
    rw [rw' c' 3 hc' (by decide), i1.row c' 3 hc' (by decide), o2 c' 3 hc' (by decide)]
    by_cases ec : c' = c.toNat
    · rw [ite_eq_left ⟨ec, rfl⟩, ite_eq_left ec, ec]
    · rw [ite_eq_right (fun x => ec x.1), ite_eq_right ec]
  · refine ⟨fun c' hc' => ?_, fun g' hg' => ?_, fun g' hg' => ?_⟩
    · rw [n3 c' hc', ← i3 c' hc']; exact i2.head c' hc'
    · rw [n2, ← i5]; exact i2.prev g' hg'
    · rw [n1, ← i4]; exact i2.next g' hg'
  · intro x hx hd
    exact ((o4 x hx hd).trans hsb (i1.only x)).trans (hsb.trans s1) (rl x)
  · have hw : wordsFor (List.replicate n.toNat (Cada.Pool.Slot.free 0)).length ≤
        pagesOf m b * 2 ^ (minOf m - 9) := by
      rw [List.length_replicate]
      exact wordsFor_le h (h.block_root r.live).1 r.slots
    have f3 := f2.own s1 (i1.only b) (by
      unfold pagesOf at *; rw [hsb.min]; exact hw)
    exact f3.own s2 (rl b) (by
      unfold pagesOf at *; rw [(hsb.trans s1).min]; exact hw)
  · intro L hL hb1 hn hlast
    have hL := o3.lists hb1 hL
    have hg0 : g.toNat ≠ 0 := by rw [r.page]; exact (h.block_pages r.live).1
    exact hL.append hc hg0 hn hlast n3 (by rw [n1]; rfl) (by rw [n2]; rfl)

theorem Taken.ready {m m' : Mem} {e : UInt64} {s : State} {b : Block} {tree : Cada.BlockTree.State}
    (r : Repr m e.toNat s) (t : Taken m m' e.toNat s b tree) {c y : UInt64} (hc : c.toNat < 512)
    (hb : b.order = s.config.slabOrder c.toNat) (hy : y.toNat = b.offset) :
    Ready m' e (pageOf m' t.space.tree y) y c (rowOf m' e.toNat c.toNat 1) t.space b := by
  have eg : (pageOf m' t.space.tree y).toNat = pageAt m' b.offset := by
    rw [pageOf_eq t.space, hy]
  obtain ⟨_, _, h3, h4, h5⟩ := t.room r hc hb eg
  exact ⟨t.others.1, eg, hy, h4, h5, h3⟩

theorem Taken.links {m m' : Mem} {e : Nat} {s : State} {b : Block} {tree : Cada.BlockTree.State}
    (t : Taken m m' e s b tree) (l : Links m e) : Links m' e :=
  ⟨fun c hc => by rw [headOf, t.high.row]; exact l.head c hc,
    fun g hg => by rw [prevOf, t.high.page]; exact l.prev g hg,
    fun g hg => by rw [nextOf, t.high.page]; exact l.next g hg⟩

/-- Takes a block, makes it a slab of class `c`, and puts it at the end of the class's
list, after page `pv`, or alone if `pv` is 0. Answers with its page in word 1, or with
status 3 if there is no block. -/
def addSlab (m : Mem) (e c pv : UInt64) (h : ∃ s, Repr m e.toNat s) (hc : c.toNat < 512)
    (hp : pv.toNat < e.toNat / 2) : Mem :=
  have hs : Space m e.toNat := h.elim fun _ r => r.space
  let k := getRow m e c 0 hs hc (by decide)
  let q := takeBlock m hs.tree k
  have hq : Space q e.toNat ∧ Links q e.toNat := by
    obtain ⟨s, r⟩ := h
    rcases takeBlock_spec r k with ⟨_, tree, _, t⟩ | ⟨_, t, _⟩
    · exact ⟨t.space, t.links r.links⟩
    · exact ⟨t.space, t.links⟩
  have h4 : 5 < q.size := by have := hq.1.six; have := hq.1.size; omega
  if h0 : q.get 0 (by simp; omega) = 0 then
    let y := q.get 2 (by simp; omega)
    fitOut q e (pageOf q hq.1.tree y) y c (getRow q e c 1 hq.1 hc (by decide)) pv hq.1 hq.2 hc hp (by
      obtain ⟨s, r⟩ := h
      rcases takeBlock_spec r k with ⟨_, tree, _, t⟩ | ⟨h1, _⟩
      · have hk : k.toNat = s.config.slabOrder c.toNat := by
          simp only [k, getRow_eq]; exact (r.cls _ hc).order
        have := t.ready r (c := c) (y := y) hc hk (by simp [y, q])
        rw [getRow_eq]; exact ⟨_, this⟩
      · exact absurd (by simpa using h0) h1)
  else status q (by omega) 3

/-- `addSlab` is the specification's take and a fresh slab, wherever the slab goes in
the whole list, as long as it comes last in its class. -/
theorem addSlab_spec {m : Mem} {e c pv : UInt64} {s : State} (r : Repr m e.toNat s)
    (hc : c.toNat < 512) (hp : pv.toNat < e.toNat / 2)
    (hl : pv.toNat = (pagesIn m s.slabs c.toNat).getLast?.getD 0) :
    let m' := addSlab m e c pv ⟨s, r⟩ hc hp
    (m'.read 0 = 0 ∧ ∃ b tree,
        Cada.BlockTree.take s.tree (s.config.slabOrder c.toNat) = .ok (b, tree) ∧
        (m'.read 1).toNat = pageAt m' b.offset ∧ Same m m' ∧
        (∀ c' f, c' < 512 → f < 3 → rowOf m' e.toNat c' f = rowOf m e.toNat c' f) ∧
        ∀ slabs, slabs.Perm (.fresh s.config c.toNat b :: s.slabs) →
          (∀ c' < 512, pagesIn m slabs c' = if c' = c.toNat then
            pagesIn m s.slabs c.toNat ++ [pageAt m b.offset] else pagesIn m s.slabs c') →
          Repr m' e.toNat { s with tree, slabs }) ∨
      (m'.read 0 = 3 ∧ Repr m' e.toNat s ∧ (∀ c' f, c' < 512 → f < 3 →
          rowOf m' e.toNat c' f = rowOf m e.toNat c' f) ∧
        ∃ x, Cada.BlockTree.take s.tree (s.config.slabOrder c.toNat) = .error x) := by
  intro m'
  have hk : (getRow m e c 0 r.space hc (by decide)).toNat = s.config.slabOrder c.toNat := by
    rw [getRow_eq]; exact (r.cls _ hc).order
  have ht := takeBlock_spec r (getRow m e c 0 r.space hc (by decide))
  simp only at ht
  rcases ht with ⟨h0, tree, h3, t⟩ | ⟨h0, r', x, hx⟩
  · refine .inl ?_
    have hrd := t.ready r (c := c)
      (y := (takeBlock m r.space.tree (getRow m e c 0 r.space hc (by decide))).read 2) hc hk rfl
    have fo := fitOut_spec (pv := pv) t.space (t.links r.links) hc hp hrd
    have em : m' = fitOut _ e _ _ c _ pv t.space (t.links r.links) hc hp ⟨_, hrd⟩ := by
      simp only [m', addSlab]
      rw [dite_eq_left (by simpa using h0)]
      simp only [Mem.get_eq, getRow_eq, UInt64.reduceToNat]
    rw [← em] at fo
    have hstep := t.step hk
    generalize takeBlock m r.space.tree (getRow m e c 0 r.space hc (by decide)) = q at *
    generalize hb : (⟨(q.read 2).toNat, (getRow m e c 0 r.space hc (by decide)).toNat⟩ : Block) = b at *
    have low := t.space.low fo.low
    have sm := t.same.trans (t.space.same fo.low)
    have ob := t.others
    refine ⟨fo.done.1, b, tree, hstep, ?_, sm, ?_, ?_⟩
    · rw [fo.done.2, hrd.page, (t.space.same fo.low).page]
    · intro c' f hc' hf
      rw [fo.row c' f hc' hf]; exact t.high.row c' f
    · intro slabs hperm hpages
      have hinv := invariant_perm (Cada.Heap.addSlab_spec r.inv hc hstep).1 hperm
      have own : ∀ x ∈ s.tree.live, Own m m' e.toNat x := by
        intro x hx
        have o1 : Own m q e.toNat x := ⟨fun f _ => t.high.page _ f,
          fun y hy _ => t.high.high y (by unfold bitsOf at hy; omega)⟩
        exact o1.trans t.same (fo.own x (ob.2 x hx).1 (ob.2 x hx).2)
      have hsl : ∀ sl ∈ s.slabs, sl.block ∈ s.tree.live := fun sl h => by
        rw [← r.tree]; exact r.slab_live h
      have hlists := r.lists
      have e1 : nextOf q e.toNat = nextOf m e.toNat := by
        funext g; unfold nextOf; rw [t.high.page]
      have e2 : prevOf q e.toNat = prevOf m e.toNat := by
        funext g; unfold prevOf; rw [t.high.page]
      have e3 : headOf q e.toNat = headOf m e.toNat := by
        funext g; unfold headOf; rw [t.high.row]
      have hin : ∀ c' < 512, ∀ x ∈ pagesIn m s.slabs c', x < e.toNat / 2 ∧
          x ≠ pageAt m b.offset := by
        intro c' _ x hx
        obtain ⟨sl, h1, rfl⟩ := List.mem_map.mp hx
        have h1 := (List.mem_filter.mp h1).1
        refine ⟨(r.slab_room h1).1, fun h2 => ?_⟩
        have h3 := ob.2 _ (hsl sl h1)
        have h4 := t.space.pages_apart h3.1 ob.1 h3.2
        have h5 := (t.space.block_pages h3.1).2.2
        have h6 := (t.space.block_pages ob.1).2.2
        rw [t.same.page] at h4; omega
      have hpg : (pageOf q t.space.tree (q.read 2)).toNat = pageAt m b.offset := by
        rw [hrd.page, t.same.page]
      have hL := fo.lists (L := pagesIn m s.slabs) (by rw [e1, e2, e3]; exact hlists)
        (fun c' hc' x hx => (hin c' hc' x hx).1)
        (fun c' hc' hx => (hin c' hc' _ hx).2 hpg) hl
      rw [hpg] at hL
      have hL := hL.congr (L' := pagesIn m slabs) hpages
      refine ⟨low.1, fo.links, hinv, low.2.1.trans t.words, ?_, fun c' hc' => ?_, ?_, ?_⟩
      · have : m'.read e.toNat = m.read e.toNat :=
          (fo.low.low _ (by have := r.space.six; omega) (Nat.le_refl _)).trans
            (t.high.high _ (Nat.le_refl _))
        rw [this]; exact r.align
      · have k := r.cls c' hc'
        have hrow : ∀ f < 3, rowOf m' e.toNat c' f = rowOf m e.toNat c' f := fun f hf => by
          rw [fo.row c' f hc' hf]; exact t.high.row c' f
        refine ⟨by rw [hrow 0 (by decide)]; exact k.order,
          by rw [hrow 1 (by decide)]; exact k.slots, ?_, ?_⟩
        · have hct : State.slabCount { s with tree, slabs } c' =
              s.slabCount c' + if c' = c.toNat then 1 else 0 := by
            unfold State.slabCount
            rw [show (State.mk s.config tree slabs s.large).slabs = slabs from rfl,
              hperm.countP_eq, List.countP_cons]
            by_cases ec : c' = c.toNat
            · simp [Slab.fresh, ec]
            · simp [Slab.fresh, ec, Ne.symm ec]
          have hlt := r.count_lt c'
          have := e.toNat_lt
          rw [hct, fo.count c' hc', t.high.row, ← k.count]
          rw [← k.count] at hlt
          split
          · rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
          · rfl
        · have hpp : ((listed c' slabs).map fun sl => pageAt m' sl.block.offset) =
              pagesIn m slabs c' := by rw [sm.page]; rfl
          show Linked _ _ _ _ ((listed c' slabs).map _)
          rw [hpp]
          exact hL.link c' hc'
      · intro sl hs
        rcases List.mem_cons.mp (hperm.subset hs) with rfl | hs
        · have := fo.slab
          have en : (rowOf q e.toNat c.toNat 1).toNat = s.config.slots c.toNat := by
            rw [t.high.row]; exact (r.cls _ hc).slots
          rw [en] at this; exact this
        · exact (r.slab sl hs).own sm (own _ (hsl sl hs)) (r.slab_ok hs).2.2.2.2.2
      · intro x hx
        exact (r.large x hx).own sm (own x (by
          rw [← r.tree]; exact (r.live_iff x).mpr (.inr hx)))
  · refine .inr ?_
    have h4 : 4 ≤ (takeBlock m r.space.tree (getRow m e c 0 r.space hc (by decide))).size := by
      have := r'.space.six; have := r'.space.size; omega
    have em : m' = status (takeBlock m r.space.tree (getRow m e c 0 r.space hc (by decide))) h4 3 := by
      simp only [m', addSlab]
      rw [dite_eq_right (by simpa using h0)]
    have hq := status_quiet h4 3
    have kp := (r.space.keeps (take_keeps ⟨m, r.space.tree⟩ (getRow m e c 0 r.space hc (by decide)))
      (take ⟨m, r.space.tree⟩ _).wf).2.1
    rw [em]
    refine ⟨read_status .., r'.quiet hq, fun c' f _ _ => ?_, x, by rw [← hk]; exact hx⟩
    have six := r.space.six
    exact (hq.2 (e.toNat + 1 + 5 * c' + f) (by omega)).trans (kp.row c' f)

end Cada.Core.Heap

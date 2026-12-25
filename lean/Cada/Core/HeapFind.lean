-- SPDX-License-Identifier: MIT
import Cada.Core.HeapLocate

/-!
# Region heap: finding an allocation

An allocation is freed by its offset alone. `locate` gives the live block that contains
it, and `find` decides whether an allocation starts there: at a held slot, if the block
is a slab, and at the block's own offset if not.
-/

namespace Cada.Core.Heap

open Cada.Core.BlockTree
open Cada.Heap (Slab State)

theorem slotFree_eq {m : Mem} {b w i : UInt64} {p : Cada.Pool.State}
    (hp : Slots m b.toNat w.toNat p) (hi : i.toNat < p.slots.length)
    (h : (b + (i >>> 6)).toNat < m.size) :
    slotFree m b i h = decide (p.slots[i.toNat]? = some (.free 0)) := by
  have hr := hp.room
  obtain ⟨e1, e2⟩ := slotWord hp.word (i := i) (by omega)
  rw [← hp.bits _ (by omega), slotFree, Mem.get_eq, e1, ← e2]
  have h1 := bit_shr (x := m.read (b.toNat + i.toNat / 64)) (c := i &&& 63) (by omega) 0
  rw [Nat.add_zero] at h1
  rw [← h1]
  have h2 := bit_and (m.read (b.toNat + i.toNat / 64) >>> (i &&& 63)) 1 0
  rw [bit_one] at h2
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ne_zero_iff_bit]
  constructor
  · rintro ⟨x, hx, hb⟩
    rw [bit_and, bit_one, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨hb, rfl⟩ := hb; exact hb
  · intro hb; exact ⟨0, by decide, by rw [h2, hb]; rfl⟩

/-- The slot size of a class, as the core computes it. -/
@[inline] def sizeOf (c : UInt64) : UInt64 := (c + 1) <<< 3

theorem toNat_sizeOf {c : UInt64} (h : c.toNat < 512) :
    (sizeOf c).toNat = Cada.Heap.classSize c.toNat := by
  unfold sizeOf Cada.Heap.classSize Cada.Heap.smallStep
  simp [Nat.shiftLeft_eq]; omega

/-- The words of a page that starts a live block are a slab's or an allocation's. -/
theorem Repr.owner {m : Mem} {e : Nat} {s : State} (h : Repr m e s) {b : Block}
    (hb : b ∈ (stateOf m).live) :
    (∃ sl ∈ s.slabs, sl.block = b ∧ (recOf m e (pageAt m b.offset) 1).toNat = sl.cls ∧
      sl.cls < 512) ∨
    (b ∈ s.large ∧ (recOf m e (pageAt m b.offset) 1).toNat = 512) := by
  rcases (h.live_iff b).mp hb with ⟨sl, hs, rfl⟩ | hb
  · exact .inl ⟨sl, hs, rfl, (h.slab sl hs).cls, (h.slab_ok hs).1⟩
  · exact .inr ⟨hb, (h.large b hb).cls⟩

/-- Everything the core needs about the slots of a slab. -/
theorem Repr.slab_slots {m : Mem} {e : UInt64} {s : State} (h : Repr m e.toNat s) {sl : Slab}
    (hs : sl ∈ s.slabs) {g c : UInt64} (hg : g.toNat = pageAt m sl.block.offset)
    (hc : c.toNat = sl.cls) :
    (rowOf m e.toNat c.toNat 1).toNat = sl.pool.slots.length ∧
    ((rowOf m e.toNat c.toNat 1 + 63) >>> 6).toNat = wordsFor sl.pool.slots.length ∧
    Slots m (slotBase m e g h.space).toNat ((rowOf m e.toNat c.toNat 1 + 63) >>> 6).toNat sl.pool ∧
    0 < sl.pool.slots.length ∧ sl.pool.slots.length ≤ 65536 := by
  obtain ⟨h1, _, _, h2, _, _⟩ := h.slab_ok hs
  have h3 := (h.cls _ h1).slots
  have h4 := (h.inv.1.2 _ h1).2
  have h5 : sl.pool.slots.length ≤ 65536 := by rw [h2]; exact h4.2
  have h6 : 0 < sl.pool.slots.length := by rw [h2]; exact h4.1
  have e1 : (rowOf m e.toNat c.toNat 1).toNat = sl.pool.slots.length := by rw [hc, h2]; exact h3
  have e2 : ((rowOf m e.toNat c.toNat 1 + 63) >>> 6).toNat = wordsFor sl.pool.slots.length := by
    rw [toNat_shr (by decide), UInt64.toNat_add, e1]
    simp only [UInt64.reduceToNat, wordsFor]; omega
  refine ⟨e1, e2, ?_, h6, h5⟩
  rw [e2, slotBase_eq h.space (by rw [hg]; exact (h.slab_room hs).1), hg]
  exact (h.slab sl hs).slots

theorem Slots.addr {m : Mem} {b w i : UInt64} {p : Cada.Pool.State}
    (hp : Slots m b.toNat w.toNat p) (hi : i.toNat < p.slots.length) :
    (b + (i >>> 6)).toNat < m.size := by
  have := hp.room; have := hp.size
  rw [(slotWord hp.word (i := i) (by omega)).1]; omega

/-- Whether page `g` names a block that is an allocation, or slot `i` of a slab that is
one, for an offset in that block. -/
@[inline] def check (m : Mem) (e : UInt64) (h : ∃ s, Repr m e.toNat s) (off g : UInt64)
    (hg : ∃ b ∈ (stateOf m).live, g.toNat = pageAt m b.offset) : Mem :=
  have hs : Space m e.toNat := h.elim fun _ r => r.space
  have hg' : g.toNat < e.toNat / 2 := by
    obtain ⟨b, h1, h2⟩ := hg
    have := hs.block_pages h1; omega
  have h4 : 5 < m.size := by have := hs.six; have := hs.size; omega
  let c := getRec m e g 1 hs hg' (by decide)
  let d := off - getRec m e g 0 hs hg' (by decide)
  if hc : c < 512 then
    let i := d / sizeOf c
    if hi : i * sizeOf c = d ∧ i < getRow m e c 1 hs (UInt64.lt_iff_toNat_lt.mp hc) (by decide) then
      if slotFree m (slotBase m e g hs) i (by
        obtain ⟨s, r⟩ := h
        obtain ⟨b, h1, h2⟩ := hg
        have ec : c.toNat = (recOf m e.toNat (pageAt m b.offset) 1).toNat := by
          simp only [c, getRec_eq, h2]; rfl
        have hc' : c.toNat < 512 := hc
        have hi' : i.toNat < (getRow m e c 1 hs (UInt64.lt_iff_toNat_lt.mp hc) (by decide)).toNat := hi.2
        rcases r.owner h1 with ⟨sl, h3, rfl, h5, _⟩ | ⟨_, h5⟩
        · have k := r.slab_slots h3 h2 (ec.trans h5)
          rw [getRow_eq] at hi'
          exact k.2.2.1.addr (by rw [← k.1]; exact hi')
        · omega) then status m (by omega) 5
      else m.set 2 i (by simp; omega)
    else status m (by omega) 5
  else if d = 0 then m else status m (by omega) 5

/-- Finds the allocation that starts at an offset. Answers with the first page of its
block, its slot if the block is a slab, and the block's order, or with status 5. -/
def find (m : Mem) (e : UInt64) (h : ∃ s, Repr m e.toNat s) (off : UInt64) : Mem :=
  have hs : Space m e.toNat := h.elim fun _ r => r.space
  let q := locate m e hs off
  have hq := locate_spec hs off
  have hr : ∃ s, Repr q e.toNat s := h.elim fun s r => ⟨s, r.quiet hq.1⟩
  have h4 : 5 < q.size := by
    have := hs.six; have := hs.size
    have : q.size = m.size := hq.1.1
    omega
  if h0 : q.get 0 (by simp; omega) = 0 then
    check q e hr off (q.get 1 (by simp; omega)) (by
      have h0' : q.read 0 = 0 := by simpa using h0
      have hl := hs.low (.of_quiet e.toNat hq.1)
      have hp := hs.same (.of_quiet e.toNat hq.1)
      rcases hq.2 with ⟨_, b, h1, _, h2, _⟩ | ⟨h1, _⟩
      · exact ⟨b, by rw [hl.2.1]; exact h1, by rw [hp.page]; simpa using h2⟩
      · rw [h1] at h0'; exact absurd h0' (by decide))
  else q

/-- What `find` answers, in the specification's state `s`. -/
inductive Found (m : Mem) (e : Nat) (s : State) (off : Nat) : Prop
  /-- A slot of a slab. -/
  | slot (sl : Slab) (h0 : m.read 0 = 0) (hs : sl ∈ s.slabs)
    (hg : (m.read 1).toNat = pageAt m sl.block.offset)
    (hi : sl.pool.slots[(m.read 2).toNat]? = some (.live 0))
    (ho : off = sl.block.offset + (m.read 2).toNat * Cada.Heap.classSize sl.cls)
    (hk : (m.read 3).toNat = sl.block.order)
  /-- A block. -/
  | block (b : Block) (h0 : m.read 0 = 0) (hb : b ∈ s.large)
    (hg : (m.read 1).toNat = pageAt m b.offset) (ho : off = b.offset)
    (hk : (m.read 3).toNat = b.order)
  /-- None. -/
  | none (h0 : m.read 0 = 5) (hn : ∀ sp ∈ s.live, sp.offset ≠ off)

/-- A live allocation is in a live block. -/
theorem Repr.span_block {m : Mem} {e : Nat} {s : State} (h : Repr m e s) {sp : Cada.Heap.Span}
    (hp : sp ∈ s.live) : ∃ b ∈ (stateOf m).live, Holding sp.offset b ∧
      ((∃ sl ∈ s.slabs, sl.block = b ∧ sp ∈ sl.spans) ∨ (b ∈ s.large ∧ sp.offset = b.offset)) := by
  have h0 := Cada.Heap.live_pos hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨sl, hs, hp⟩ := List.mem_flatMap.mp hp
    have hi := (h.inv.2.2.2.2.1 sl hs).span_inside hp
    exact ⟨sl.block, h.slab_live hs, ⟨hi.1, by have := hi.2; omega⟩, .inl ⟨sl, hs, rfl, hp⟩⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    exact ⟨b, (h.live_iff b).mpr (.inr hb), ⟨Nat.le_refl _, by
      simp only [Block.stop]; have := b.size_pos; omega⟩, .inr ⟨hb, rfl⟩⟩

theorem holding_unique {s : Cada.BlockTree.State} (hs : s.Invariant) {a b : Block} {off : Nat}
    (ha : a ∈ s.live) (hb : b ∈ s.live) (h1 : Holding off a) (h2 : Holding off b) : a = b := by
  have hp := Cada.BlockTree.live_pairwise hs
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  rw [List.pairwise_iff_getElem] at hp
  unfold Holding at h1 h2
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := hp i j hi hj h; unfold Block.Disjoint at this; omega
  · subst h; rfl
  · have := hp j i hj hi h; unfold Block.Disjoint at this; omega

theorem plain_live {p : Cada.Pool.State} (h : ∀ x ∈ p.slots, x = .free 0 ∨ x = .live 0) {i : Nat}
    (hi : i < p.slots.length) (hn : p.slots[i]? ≠ some (.free 0)) :
    p.slots[i]? = some (.live 0) := by
  rw [List.getElem?_eq_getElem hi] at hn ⊢
  rcases h _ (List.getElem_mem hi) with e | e
  · rw [e] at hn; exact absurd rfl hn
  · rw [e]

theorem Repr.slab_unique {m : Mem} {e : Nat} {s : State} (r : Repr m e s) {x y : Slab}
    (hx : x ∈ s.slabs) (hy : y ∈ s.slabs) (exy : x.block = y.block) : x = y := by
  have hp := r.pages_pairwise
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  rw [List.pairwise_iff_getElem] at hp
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd (by rw [exy]) (hp i j hi hj h)
  · subst h; rfl
  · exact absurd (by rw [exy]) (hp j i hj hi h)

theorem check_spec {m : Mem} {e : UInt64} {s : State} (r : Repr m e.toNat s) (off g : UInt64)
    {b : Block} (hb : b ∈ (stateOf m).live) (hg : g.toNat = pageAt m b.offset)
    (hh : Holding off.toNat b) (h0 : m.read 0 = 0) (h1 : m.read 1 = g)
    (h3 : (m.read 3).toNat = b.order) : let m' := check m e ⟨s, r⟩ off g ⟨b, hb, hg⟩
    Quiet m m' ∧ Found m' e.toNat s off.toNat := by
  have hs := r.space
  have h4 : 5 < m.size := by have := hs.six; have := hs.size; omega
  have refuse : (∀ sp ∈ s.live, sp.offset ≠ off.toNat) →
      Quiet m (status m (by omega) 5) ∧ Found (status m (by omega) 5) e.toNat s off.toNat :=
    fun h => ⟨status_quiet .., .none (read_status ..) h⟩
  -- an allocation at the offset is in this block
  have here : ∀ sp ∈ s.live, sp.offset = off.toNat →
      (∃ sl ∈ s.slabs, sl.block = b ∧ sp ∈ sl.spans) ∨ (b ∈ s.large ∧ off.toNat = b.offset) := by
    intro sp hp ho
    obtain ⟨b', hb', h1, h2⟩ := r.span_block hp
    rw [ho] at h1 h2
    rw [holding_unique hs.tree.invariant hb hb' hh h1]; exact h2
  have uniq : ∀ sl ∈ s.slabs, ∀ sl' ∈ s.slabs, sl.block = sl'.block → sl = sl' := fun x hx y hy exy =>
    r.slab_unique hx hy exy
  have hgl : g.toNat < e.toNat / 2 := by have := hs.block_pages hb; omega
  have ec : (getRec m e g 1 hs hgl (by decide)).toNat =
      (recOf m e.toNat (pageAt m b.offset) 1).toNat := by rw [getRec_eq, hg]; rfl
  have ey : (getRec m e g 0 hs hgl (by decide)).toNat =
      (recOf m e.toNat (pageAt m b.offset) 0).toNat := by rw [getRec_eq, hg]; rfl
  intro m'
  rcases r.owner hb with ⟨sl, hsl, rfl, hcls, hc512⟩ | ⟨hbl, hcls⟩
  · -- a slab
    have hc : getRec m e g 1 hs hgl (by decide) < 512 := by
      show (getRec m e g 1 hs hgl (by decide)).toNat < 512; omega
    have hsz := toNat_sizeOf (c := getRec m e g 1 hs hgl (by decide)) (by rw [ec, hcls]; exact hc512)
    rw [ec, hcls] at hsz
    have hz := Cada.Heap.classSize_pos sl.cls
    rw [(r.slab sl hsl).offset] at ey
    have ed : (off - getRec m e g 0 hs hgl (by decide)).toNat = off.toNat - sl.block.offset := by
      rw [toNat_sub (by rw [UInt64.le_iff_toNat_le, ey]; exact hh.1), ey]
    have k := r.slab_slots hsl hg (ec.trans hcls)
    have hsp : ∀ sp ∈ s.live, sp.offset = off.toNat → ∃ i, sl.pool.slots[i]? = some (.live 0) ∧
        off.toNat = sl.block.offset + i * Cada.Heap.classSize sl.cls := by
      intro sp hp ho
      rcases here sp hp ho with ⟨sl', h5, h6, h7⟩ | ⟨h5, h6⟩
      · rw [uniq _ h5 _ hsl h6] at h7
        obtain ⟨i, gg, h8, rfl⟩ := Cada.Heap.mem_spansFrom.mp h7
        refine ⟨i, ?_, ho.symm⟩
        rcases k.2.2.1.plain _ (List.mem_of_getElem? h8) with e | e
        · cases e
        · rw [h8, e]
      · have := (r.large _ h5).cls; omega
    have ei : ((off - getRec m e g 0 hs hgl (by decide)) /
        sizeOf (getRec m e g 1 hs hgl (by decide))).toNat =
          (off.toNat - sl.block.offset) / Cada.Heap.classSize sl.cls := by
      rw [UInt64.toNat_div, ed, hsz]
    have em : ((off - getRec m e g 0 hs hgl (by decide)) /
        sizeOf (getRec m e g 1 hs hgl (by decide)) *
          sizeOf (getRec m e g 1 hs hgl (by decide))).toNat =
          (off.toNat - sl.block.offset) / Cada.Heap.classSize sl.cls *
            Cada.Heap.classSize sl.cls := by
      rw [UInt64.toNat_mul, ei, hsz]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) (by
        have := off.toNat_lt; omega))
    have hrow : (getRow m e (getRec m e g 1 hs hgl (by decide)) 1 hs (UInt64.lt_iff_toNat_lt.mp hc)
            (by decide)).toNat =
        sl.pool.slots.length := by rw [getRow_eq]; exact k.1
    simp only [m', check]
    rw [dite_eq_left hc]
    split
    next hi =>
      have hi2 : ((off - getRec m e g 0 hs hgl (by decide)) /
        sizeOf (getRec m e g 1 hs hgl (by decide))).toNat <
          (getRow m e (getRec m e g 1 hs hgl (by decide)) 1 hs (UInt64.lt_iff_toNat_lt.mp hc)
            (by decide)).toNat := hi.2
      rw [hrow, ei] at hi2
      have hi1 := congrArg UInt64.toNat hi.1
      rw [em, ed] at hi1
      have hlt : ((off - getRec m e g 0 hs hgl (by decide)) /
          sizeOf (getRec m e g 1 hs hgl (by decide))).toNat < sl.pool.slots.length := by
        rw [ei]; exact hi2
      have hadd := k.2.2.1.addr hlt
      have hf := slotFree_eq k.2.2.1 hlt hadd
      rw [ei] at hf
      split
      next hfr =>
        rw [hf, decide_eq_true_eq] at hfr
        refine refuse fun sp hp ho => ?_
        obtain ⟨i, h5, h6⟩ := hsp sp hp ho
        have : (off.toNat - sl.block.offset) / Cada.Heap.classSize sl.cls = i := by
          rw [h6, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hz]
        rw [this, h5] at hfr; cases hfr
      next hfr =>
        rw [hf, decide_eq_true_eq] at hfr
        have hq : ∀ v, Quiet m (m.set 2 v (by simp; omega)) := fun v =>
          ⟨by simp, fun q hq => by rw [Mem.read_set, ite_eq_right (by simp; omega)]⟩
        have hsame := hs.same (.of_quiet e.toNat (hq ((off - getRec m e g 0 hs hgl (by decide)) /
          sizeOf (getRec m e g 1 hs hgl (by decide)))))
        refine ⟨hq _, .slot sl ?_ hsl ?_ ?_ ?_ ?_⟩
        · rw [Mem.read_set, ite_eq_right (by decide)]; exact h0
        · rw [Mem.read_set, ite_eq_right (by decide), hsame.page, h1]; exact hg
        · rw [Mem.read_set, ite_eq_left (by decide), ei]
          exact plain_live k.2.2.1.plain hi2 hfr
        · rw [Mem.read_set, ite_eq_left (by decide), ei, hi1]
          have := hh.1; omega
        · rw [Mem.read_set, ite_eq_right (by decide)]; exact h3
    next hi =>
      refine refuse fun sp hp ho => ?_
      obtain ⟨i, h5, h6⟩ := hsp sp hp ho
      have e1 : (off.toNat - sl.block.offset) / Cada.Heap.classSize sl.cls = i := by
        rw [h6, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hz]
      apply hi
      constructor
      · apply UInt64.toNat_inj.mp
        rw [em, ed, e1]; omega
      · show UInt64.toNat _ < UInt64.toNat _
        rw [hrow, ei, e1]
        exact (List.getElem?_eq_some_iff.mp h5).1
  · -- an allocation of its own
    have hc : ¬ getRec m e g 1 hs hgl (by decide) < 512 := by
      intro h
      have h : (getRec m e g 1 hs hgl (by decide)).toNat < 512 := h
      omega
    rw [(r.large _ hbl).offset] at ey
    have ed : (off - getRec m e g 0 hs hgl (by decide)).toNat = off.toNat - b.offset := by
      rw [toNat_sub (by rw [UInt64.le_iff_toNat_le, ey]; exact hh.1), ey]
    simp only [m', check]
    rw [dite_eq_right hc]
    split
    next hd =>
      have hd := congrArg UInt64.toNat hd
      rw [ed] at hd
      have := hh.1
      exact ⟨⟨rfl, fun _ _ => rfl⟩, .block b h0 hbl (by rw [h1]; exact hg)
        (by simp at hd; omega) h3⟩
    next hd =>
      refine refuse fun sp hp ho => ?_
      rcases here sp hp ho with ⟨sl', h5, h6, h7⟩ | ⟨_, h6⟩
      · have h8 := (r.slab _ h5).cls
        rw [h6, hcls] at h8
        have := (r.slab_ok h5).1; omega
      · exact hd (UInt64.toNat_inj.mp (by rw [ed, h6]; simp))

theorem find_spec {m : Mem} {e : UInt64} {s : State} (r : Repr m e.toNat s) (off : UInt64) :
    Quiet m (find m e ⟨s, r⟩ off) ∧ Found (find m e ⟨s, r⟩ off) e.toNat s off.toNat := by
  have hs := r.space
  have hq := locate_spec hs off
  have hl := hs.low (.of_quiet e.toNat hq.1)
  have hp := hs.same (.of_quiet e.toNat hq.1)
  have r' := r.quiet hq.1
  unfold find
  simp only
  rcases hq.2 with ⟨h0, b, h1, h2, h3, h4⟩ | ⟨h0, h1⟩
  · rw [dite_eq_left (by simpa using h0)]
    have k := check_spec r' off ((locate m e hs off).read 1) (b := b) (by rw [hl.2.1]; exact h1)
      (by rw [hp.page]; exact h3) h2 h0 rfl h4
    simp only [Mem.get_eq, UInt64.reduceToNat]
    exact ⟨hq.1.trans k.1, k.2⟩
  · rw [dite_eq_right (by simp [h0])]
    refine ⟨hq.1, .none h0 fun sp hsp ho => ?_⟩
    obtain ⟨b, h2, h3, _⟩ := r.span_block hsp
    exact h1 b h2 (ho ▸ h3)

end Cada.Core.Heap

-- SPDX-License-Identifier: MIT
import Cada.Core.Links
import Cada.Core.SlotBits
import Cada.Refinement.BlockTree
import Cada.Theorems.Heap

/-!
# Region heap: its words

The block tree's words come first. With `e` for the word after its last tree, and
`n = e / 2`, the heap's own are:

| Words | Content |
|---|---|
| `e` | the order to which the region is aligned |
| `e + 1 + 5 c …` | class `c`: its slab's order, its slab's slots, slabs in reserve, slabs, and the first slab with a free slot |
| `e + 2561 + 5 g …` | page `g`: its block's offset and class, live slots, and the previous and next slab with a free slot |
| `e + 2561 + 5 n …` | the slots: `2 ^ (page order - 9)` words for each page, one bit for 8 bytes |

Page 0 is no page. A page's number is half the address of its root's tree and then
its place in the root, so no two pages share a number and none needs a table. Only
the first page of a block is in use. A block that is one allocation has class 512.
-/

namespace Cada.Core.Heap

open Cada.Core.BlockTree

/-- The word after the last tree. -/
noncomputable def endOf (m : Mem) : Nat :=
  if count m = 0 then 6 else baseOf m (count m - 1) + 2 ^ (levelOf m (count m - 1) + 1)

/-- The memory holds a block tree and has room for a heap's words after it. -/
structure Space (m : Mem) (e : Nat) : Prop where
  /-- The block tree. -/
  tree : Wf m
  /-- Where it ends. -/
  ends : e = endOf m
  /-- A page has a whole number of slot words. -/
  page : 9 ≤ minOf m ∧ minOf m ≤ 63
  /-- The heap's words are in memory. -/
  size : e + 2561 + 5 * (e / 2) + e / 2 * 2 ^ (minOf m - 9) ≤ m.size
  /-- Addresses are words. -/
  word : m.size < 2 ^ 64

/-- Word `f` of class `c`. -/
noncomputable def rowOf (m : Mem) (e c f : Nat) : UInt64 := m.read (e + 1 + 5 * c + f)

/-- Word `f` of page `g`. -/
noncomputable def recOf (m : Mem) (e g f : Nat) : UInt64 := m.read (e + 2561 + 5 * g + f)

/-- The first slot word of page `g`. -/
noncomputable def bitsOf (m : Mem) (e g : Nat) : Nat :=
  e + 2561 + 5 * (e / 2) + g * 2 ^ (minOf m - 9)

/-! ## What does not change -/

/-- The words up to `e` are the same, but for the answer words. -/
structure Low (m m' : Mem) (e : Nat) : Prop where
  /-- The memory is as large. -/
  size : m'.size = m.size
  /-- The words. -/
  low : ∀ q, 4 ≤ q → q ≤ e → m'.read q = m.read q

theorem Low.refl (m : Mem) (e : Nat) : Low m m e := ⟨rfl, fun _ _ _ => rfl⟩

theorem Low.of_quiet {m m' : Mem} (e : Nat) (h : Quiet m m') : Low m m' e :=
  ⟨h.1, fun q h1 _ => h.2 q h1⟩

theorem Low.trans {a b c : Mem} {e : Nat} (h : Low a b e) (h' : Low b c e) : Low a c e :=
  ⟨h'.size.trans h.size, fun q h1 hq => (h'.low q h1 hq).trans (h.low q h1 hq)⟩

theorem Space.trees {m : Mem} {e : Nat} (h : Space m e) :
    6 + 3 * count m ≤ e ∧ ∀ r < count m, baseOf m r + 2 ^ (levelOf m r + 1) ≤ e := by
  have he := h.ends
  unfold endOf at he
  split at he
  next h0 => exact ⟨by omega, fun r hr => by omega⟩
  next h0 =>
    have hl : count m - 1 < count m := by omega
    have := h.tree.after _ hl
    have := Nat.two_pow_pos (levelOf m (count m - 1) + 1)
    refine ⟨by omega, fun r hr => ?_⟩
    rcases Nat.lt_or_ge r (count m - 1) with h1 | h1
    · have := h.tree.apart r _ h1 hl; omega
    · rw [show r = count m - 1 by omega]; omega

theorem Space.six {m : Mem} {e : Nat} (h : Space m e) : 6 ≤ e := by have := h.trees.1; omega

theorem endOf_same {m m' : Mem} (h : SamePlaces m m') : endOf m' = endOf m := by
  unfold endOf
  rw [h.count]
  split
  · rfl
  next h0 => rw [h.base _ (by omega), h.level _ (by omega)]

/-- Everything about the tree and the pages stays when the low words do. -/
theorem Space.low {m m' : Mem} {e : Nat} (h : Space m e) (l : Low m m' e) :
    Space m' e ∧ stateOf m' = stateOf m ∧ SamePlaces m m' ∧ minOf m' = minOf m ∧
      ∀ r < count m, offsetOf m' r = offsetOf m r := by
  have ht := h.trees
  have u := h.tree.update l.size (ts := treeOf m) (fun x h1 h2 => l.low x h1 (by omega))
    (fun r hr => (h.tree.holds r hr).frame fun j hj => l.low _
      (by have := h.tree.after r hr; omega) (by have := ht.2 r hr; have := hj.lt; omega))
  have sp : SamePlaces m m' := .of_table fun x h1 h2 => l.low x h1 (by omega)
  refine ⟨⟨u.1, by rw [endOf_same sp]; exact h.ends, by rw [u.2.2.1]; exact h.page,
    by rw [u.2.2.1, l.size]; exact h.size, by rw [l.size]; exact h.word⟩, ?_, sp, u.2.2.1,
    fun r hr => by unfold offsetOf; rw [l.low _ (by omega) (by omega)]⟩
  simp only [stateOf, u.2.1, u.2.2.1]
  congr 1
  exact List.map_congr_left fun r hr => by
    have := u.2.2.2 r (List.mem_range.mp hr); rw [this.1, this.2]

/-- A call of the block tree leaves the heap's words alone. -/
structure High (m m' : Mem) (e : Nat) : Prop where
  /-- The memory is as large. -/
  size : m'.size = m.size
  /-- The words. -/
  high : ∀ q, e ≤ q → m'.read q = m.read q

theorem Space.keeps {m m' : Mem} {e : Nat} (h : Space m e) (k : Keeps m m') (w : Wf m') :
    Space m' e ∧ High m m' e ∧ SamePlaces m m' ∧ minOf m' = minOf m ∧
      ∀ r < count m, offsetOf m' r = offsetOf m r := by
  have ht := h.trees
  have sp := k.places h.tree
  have hm : ∀ q, 4 ≤ q → q < 6 + 3 * count m → m'.read q = m.read q := fun q h1 h2 =>
    k.other q h1 ⟨by omega, fun r hr => by have := h.tree.after r hr; omega⟩
  have en : minOf m' = minOf m := by
    unfold minOf; rw [hm 4 (by omega) (by omega)]
  refine ⟨⟨w, by rw [endOf_same sp]; exact h.ends, by rw [en]; exact h.page,
    by rw [en, k.size]; exact h.size, by rw [k.size]; exact h.word⟩,
    ⟨k.size, fun q hq => k.other q (by omega) ⟨by omega, fun r hr => .inr (by
      have := ht.2 r hr; omega)⟩⟩, sp, en,
    fun r hr => by unfold offsetOf; rw [hm _ (by omega) (by omega)]⟩

theorem High.row {m m' : Mem} {e : Nat} (h : High m m' e) (c f : Nat) :
    rowOf m' e c f = rowOf m e c f := h.high _ (by omega)

theorem High.page {m m' : Mem} {e : Nat} (h : High m m' e) (g f : Nat) :
    recOf m' e g f = recOf m e g f := h.high _ (by omega)

/-! ## Loads and stores -/

theorem Space.rowAddr {m : Mem} {e c f : UInt64} (h : Space m e.toNat) (hc : c.toNat < 512)
    (hf : f.toNat < 5) : (e + 1 + (c + (c <<< (2 : UInt64))) + f).toNat = e.toNat + 1 + 5 * c.toNat + f.toNat ∧
      e.toNat + 1 + 5 * c.toNat + f.toNat < m.size := by
  have := h.size; have := h.word
  have e2 : (c <<< (2 : UInt64)).toNat = 4 * c.toNat := by simp [Nat.shiftLeft_eq]; omega
  simp only [UInt64.toNat_add, e2, UInt64.reduceToNat]
  omega

theorem Space.recAddr {m : Mem} {e g f : UInt64} (h : Space m e.toNat) (hg : g.toNat < e.toNat / 2)
    (hf : f.toNat < 5) :
    (e + 2561 + (g + (g <<< (2 : UInt64))) + f).toNat = e.toNat + 2561 + 5 * g.toNat + f.toNat ∧
      e.toNat + 2561 + 5 * g.toNat + f.toNat < m.size := by
  have := h.size; have := h.word
  have e2 : (g <<< (2 : UInt64)).toNat = 4 * g.toNat := by simp [Nat.shiftLeft_eq]; omega
  simp only [UInt64.toNat_add, e2, UInt64.reduceToNat]
  omega

/-- Loads a word of a class. -/
@[inline] def getRow (m : Mem) (e c f : UInt64) (h : Space m e.toNat) (hc : c.toNat < 512)
    (hf : f.toNat < 5) : UInt64 :=
  m.get (e + 1 + (c + (c <<< (2 : UInt64))) + f) (by have := h.rowAddr hc hf; omega)

/-- Loads a word of a page. -/
@[inline] def getRec (m : Mem) (e g f : UInt64) (h : Space m e.toNat) (hg : g.toNat < e.toNat / 2)
    (hf : f.toNat < 5) : UInt64 :=
  m.get (e + 2561 + (g + (g <<< (2 : UInt64))) + f) (by have := h.recAddr hg hf; omega)

/-- Stores a word of a class. -/
@[inline] def setRow (m : Mem) (e c f v : UInt64) (h : Space m e.toNat) (hc : c.toNat < 512)
    (hf : f.toNat < 5) : Mem :=
  m.set (e + 1 + (c + (c <<< (2 : UInt64))) + f) v (by have := h.rowAddr hc hf; omega)

/-- Stores a word of a page. -/
@[inline] def setRec (m : Mem) (e g f v : UInt64) (h : Space m e.toNat) (hg : g.toNat < e.toNat / 2)
    (hf : f.toNat < 5) : Mem :=
  m.set (e + 2561 + (g + (g <<< (2 : UInt64))) + f) v (by have := h.recAddr hg hf; omega)

@[simp] theorem getRow_eq {m : Mem} {e c f : UInt64} (h : Space m e.toNat) (hc : c.toNat < 512)
    (hf : f.toNat < 5) : getRow m e c f h hc hf = rowOf m e.toNat c.toNat f.toNat := by
  rw [getRow, Mem.get_eq, (h.rowAddr hc hf).1, rowOf]

@[simp] theorem getRec_eq {m : Mem} {e g f : UInt64} (h : Space m e.toNat)
    (hg : g.toNat < e.toNat / 2) (hf : f.toNat < 5) :
    getRec m e g f h hg hf = recOf m e.toNat g.toNat f.toNat := by
  rw [getRec, Mem.get_eq, (h.recAddr hg hf).1, recOf]

/-- What a store to a word of a class does. -/
theorem setRow_spec {m : Mem} {e c f : UInt64} (h : Space m e.toNat) (hc : c.toNat < 512)
    (hf : f.toNat < 5) (v : UInt64) : Low m (setRow m e c f v h hc hf) e.toNat ∧
    (∀ c' f', c' < 512 → f' < 5 → rowOf (setRow m e c f v h hc hf) e.toNat c' f' =
      if c' = c.toNat ∧ f' = f.toNat then v else rowOf m e.toNat c' f') ∧
    (∀ g f', recOf (setRow m e c f v h hc hf) e.toNat g f' = recOf m e.toNat g f') ∧
    ∀ q, e.toNat + 2561 ≤ q → (setRow m e c f v h hc hf).read q = m.read q := by
  have ha := (h.rowAddr hc hf).1
  have key : ∀ q, (setRow m e c f v h hc hf).read q =
      if q = e.toNat + 1 + 5 * c.toNat + f.toNat then v else m.read q := by
    intro q; rw [setRow, Mem.read_set, ha]
  refine ⟨⟨by simp [setRow], fun q _ hq => by rw [key, ite_eq_right (by omega)]⟩, ?_, ?_, ?_⟩
  · intro c' f' hc' hf'
    rw [rowOf, key]
    by_cases hx : c' = c.toNat ∧ f' = f.toNat
    · rw [ite_eq_left hx, ite_eq_left (by omega)]
    · rw [ite_eq_right hx, ite_eq_right (by omega), rowOf]
  · intro g f'; rw [recOf, key, ite_eq_right (by omega), recOf]
  · intro q hq; rw [key, ite_eq_right (by omega)]

/-- What a store to a word of a page does. -/
theorem setRec_spec {m : Mem} {e g f : UInt64} (h : Space m e.toNat) (hg : g.toNat < e.toNat / 2)
    (hf : f.toNat < 5) (v : UInt64) : Low m (setRec m e g f v h hg hf) e.toNat ∧
    (∀ c f', c < 512 → f' < 5 →
      rowOf (setRec m e g f v h hg hf) e.toNat c f' = rowOf m e.toNat c f') ∧
    (∀ g' f', f' < 5 → recOf (setRec m e g f v h hg hf) e.toNat g' f' =
      if g' = g.toNat ∧ f' = f.toNat then v else recOf m e.toNat g' f') ∧
    ∀ q, e.toNat + 2561 + 5 * (e.toNat / 2) ≤ q →
      (setRec m e g f v h hg hf).read q = m.read q := by
  have ha := (h.recAddr hg hf).1
  have key : ∀ q, (setRec m e g f v h hg hf).read q =
      if q = e.toNat + 2561 + 5 * g.toNat + f.toNat then v else m.read q := by
    intro q; rw [setRec, Mem.read_set, ha]
  refine ⟨⟨by simp [setRec], fun q _ hq => by rw [key, ite_eq_right (by omega)]⟩, ?_, ?_, ?_⟩
  · intro c f' hc hf'; rw [rowOf, key, ite_eq_right (by omega), rowOf]
  · intro g' f' hf'
    rw [recOf, key]
    by_cases hx : g' = g.toNat ∧ f' = f.toNat
    · rw [ite_eq_left hx, ite_eq_left (by omega)]
    · rw [ite_eq_right hx, ite_eq_right (by omega), recOf]
  · intro q hq; rw [key, ite_eq_right (by omega)]

/-- The address of the first slot word of page `g`. -/
@[inline] def slotBase (m : Mem) (e g : UInt64) (h : Space m e.toNat) : UInt64 :=
  let n := e >>> (1 : UInt64)
  e + 2561 + (n + (n <<< (2 : UInt64))) + (g <<< (m.get 4 (by have := h.size; have := h.six; simp; omega) - 9))

theorem slotBase_eq {m : Mem} {e g : UInt64} (h : Space m e.toNat) (hg : g.toNat < e.toNat / 2) :
    (slotBase m e g h).toNat = bitsOf m e.toNat g.toNat := by
  have hs := h.size; have hw := h.word; have hp := h.page
  have e1 : (e >>> (1 : UInt64)).toNat = e.toNat / 2 := by simp [Nat.shiftRight_eq_div_pow]
  have e2 : ((e >>> (1 : UInt64)) <<< (2 : UInt64)).toNat = 4 * (e.toNat / 2) := by
    rw [UInt64.toNat_shiftLeft, e1]; simp [Nat.shiftLeft_eq]; omega
  have e3 : (m.read 4 - 9).toNat = minOf m - 9 := by
    rw [toNat_sub (by rw [UInt64.le_iff_toNat_le]; exact hp.1)]; rfl
  have hle : g.toNat * 2 ^ (minOf m - 9) < e.toNat / 2 * 2 ^ (minOf m - 9) :=
    Nat.mul_lt_mul_of_pos_right hg (Nat.two_pow_pos _)
  have e4 : (g <<< (m.read 4 - 9)).toNat = g.toNat * 2 ^ (minOf m - 9) := by
    rw [UInt64.toNat_shiftLeft, e3, Nat.mod_eq_of_lt (show minOf m - 9 < 64 by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  unfold slotBase bitsOf
  simp only [Mem.get_eq, UInt64.reduceToNat, UInt64.toNat_add, e1, e2, e4]
  omega

/-! ## Pages -/

open Classical in
/-- The page of an offset, or 0 if no root contains it. -/
noncomputable def pageAt (m : Mem) (off : Nat) : Nat :=
  if h : ∃ r, r < count m ∧ Contains m r off then
    baseOf m h.choose / 2 + (off - offsetOf m h.choose) / 2 ^ minOf m
  else 0

theorem pageAt_root {m : Mem} (h : Wf m) {r off : Nat} (hr : r < count m) (hc : Contains m r off) :
    pageAt m off = baseOf m r / 2 + (off - offsetOf m r) / 2 ^ minOf m := by
  have hx : ∃ r, r < count m ∧ Contains m r off := ⟨r, hr, hc⟩
  unfold pageAt
  rw [dite_eq_left hx, h.contains_unique hx.choose_spec.1 hr hx.choose_spec.2 hc]

/-- The page's place in its root is in range. -/
theorem page_lt {m : Mem} {r off : Nat} (hc : Contains m r off) :
    (off - offsetOf m r) / 2 ^ minOf m < 2 ^ levelOf m r := by
  refine Nat.div_lt_of_lt_mul ?_
  rw [← Nat.pow_add, Nat.add_comm]
  have h1 := hc.1; have h2 := hc.2; have := Nat.two_pow_pos (levelOf m r + minOf m)
  omega

/-- A page's number is in range and not 0. -/
theorem Space.pageAt_lt {m : Mem} {e r off : Nat} (h : Space m e) (hr : r < count m)
    (hc : Contains m r off) : pageAt m off < e / 2 ∧ pageAt m off ≠ 0 := by
  have h1 := page_lt hc
  have h2 := h.trees.2 r hr
  have h3 := h.tree.after r hr
  have := Nat.two_pow_pos (levelOf m r)
  rw [pageAt_root h.tree hr hc]
  rw [Nat.pow_succ] at h2
  generalize (off - offsetOf m r) / 2 ^ minOf m = p at h1 ⊢
  omega

theorem pageAt_same {m m' : Mem} (sp : SamePlaces m m') (hm : minOf m' = minOf m)
    (ho : ∀ r < count m, offsetOf m' r = offsetOf m r) : pageAt m' = pageAt m := by
  have hc : ∀ r off, r < count m → (Contains m' r off ↔ Contains m r off) := by
    intro r off hr; unfold Contains; rw [ho r hr, sp.level r hr, hm]
  funext off
  unfold pageAt
  have hp : (fun r => r < count m' ∧ Contains m' r off) =
      fun r => r < count m ∧ Contains m r off := by
    funext r; rw [sp.count]; exact propext (and_congr_right fun hr => hc r off hr)
  by_cases hx : ∃ r, r < count m ∧ Contains m r off
  · have hx' : ∃ r, r < count m' ∧ Contains m' r off := by rw [hp]; exact hx
    rw [dite_eq_left hx, dite_eq_left hx']
    have ec : hx'.choose = hx.choose := by congr 1
    have hs := hx.choose_spec.1
    rw [ec, sp.base _ hs, ho _ hs, hm]
  · rw [dite_eq_right hx, dite_eq_right (by rw [hp]; exact hx)]

/-- The page of an offset, found from the table of roots. -/
@[inline] def pageOf (m : Mem) (h : Wf m) (off : UInt64) : UInt64 :=
  let r := findRoot m h off 0
  if hr : r < m.get 5 (by have := h.table; simp; omega) then
    have ha := h.row (r := r) (by simpa [count, UInt64.lt_iff_toNat_lt] using hr)
    (m.get (BlockTree.row r + 2) (by omega) >>> (1 : UInt64)) + ((off - m.get (BlockTree.row r) (by omega)) >>>
      m.get 4 (by have := h.table; simp; omega))
  else 0

theorem pageOf_eq {m : Mem} {e : Nat} (h : Space m e) (off : UInt64) :
    (pageOf m h.tree off).toNat = pageAt m off.toNat := by
  have hf := findRoot_spec h.tree off 0 (by simp)
  unfold pageOf
  simp only
  split
  next hr =>
    have hr' : (findRoot m h.tree off 0).toNat < count m := by
      simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have hc := hf.2.1 hr'
    have ha := h.tree.row hr'
    have hp := h.page
    have hlt := h.pageAt_lt hr' hc
    have hw := h.word; have hs := h.size
    rw [pageAt_root h.tree hr' hc] at hlt ⊢
    have hle : m.read (6 + 3 * (findRoot m h.tree off 0).toNat) ≤ off := hc.1
    have e1 : (m.read (8 + 3 * (findRoot m h.tree off 0).toNat) >>> (1 : UInt64)).toNat =
        baseOf m (findRoot m h.tree off 0).toNat / 2 := by
      simp [baseOf, Nat.shiftRight_eq_div_pow]
    have e2 : ((off - m.read (6 + 3 * (findRoot m h.tree off 0).toNat)) >>> m.read 4).toNat =
        (off.toNat - offsetOf m (findRoot m h.tree off 0).toNat) / 2 ^ minOf m := by
      rw [toNat_shr (by have : (m.read 4).toNat = minOf m := rfl
                        omega), toNat_sub hle]; rfl
    rw [Mem.get_eq, Mem.get_eq, Mem.get_eq, ha.1, ha.2.2.1, UInt64.toNat_add]
    simp only [UInt64.reduceToNat]
    rw [e1, e2]
    omega
  next hr =>
    have hr' : ¬ (findRoot m h.tree off 0).toNat < count m := by
      simpa [count, UInt64.lt_iff_toNat_lt] using hr
    unfold pageAt
    rw [dite_eq_right]; · rfl
    rintro ⟨r, h1, h2⟩
    exact hf.2.2 (by omega) r (by simp) h1 h2

end Cada.Core.Heap

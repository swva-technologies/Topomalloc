-- SPDX-License-Identifier: MIT
import Cada.Core.Pool

/-!
# Slot pool: giving a slot back in two steps

`close` ends a handle and keeps its slot out of use. `reuse` lets the slot be handed out
again. `nextUsed` finds the slots that are held or closed. It reads the free-slot index, so
it passes over 64 free slots at a time.

The word of a closed slot is even, so no handle matches it and `releaseAll` passes over it,
and it is too large for a free one. So no other call has to know that slots can be closed.
-/

namespace Cada.Core.Pool

/-- The word of a slot closed under a handle's generation. -/
@[inline] def closedWord (h : UInt64) : UInt64 := (h >>> (16 : UInt64)) * 2 + 0x4000000000000

theorem toNat_closedWord (h : UInt64) :
    (closedWord h).toNat = 2 ^ 50 + h.toNat / 65536 * 2 := by
  have := h.toNat_lt
  have e : (h >>> (16 : UInt64)).toNat = h.toNat / 65536 := by simp [Nat.shiftRight_eq_div_pow]
  unfold closedWord
  rw [UInt64.toNat_add, UInt64.toNat_mul, e]; simp; omega

/-- What a new word for slot `i` does, when the slot is not free before or after. -/
structure Marked (m m' : Mem) (i : Nat) (v : UInt64) : Prop where
  /-- Still a pool. -/
  wf : Wf m'
  /-- The slot has the word, and no other slot changed. -/
  slots : ∀ j < cap m, m'.read (22 + j) = if j = i then v else m.read (22 + j)
  /-- Nothing else changed. -/
  frame : ∀ x, (x < 22 ∨ 22 + cap m ≤ x) → m'.read x = m.read x

theorem Wf.mark {m : Mem} (h : Wf m) {i v : UInt64} (hi : i.toNat < cap m)
    (hv : WordOk (lastGen m) v) (hf : freeWord v = false)
    (h0 : freeWord (m.read (22 + i.toNat)) = false) (hd : (22 + i).toNat < m.size) :
    Marked m (m.set (22 + i) v hd) i.toNat v := by
  have ea := (h.slot_addr hi).1
  have hle := h.index.le
  have r : ∀ x, (m.set (22 + i) v hd).read x = if x = 22 + i.toNat then v else m.read x := by
    intro x; rw [Mem.read_set, ea]
  have es : (m.set (22 + i) v hd).size = m.size := Mem.size_set ..
  generalize m.set (22 + i) v hd = m' at r es ⊢
  have fr : ∀ x, (x < 22 ∨ 22 + cap m ≤ x) → m'.read x = m.read x := fun x hx => by
    rw [r, ite_eq_right (by omega)]
  have rs : ∀ j < cap m, m'.read (22 + j) = if j = i.toNat then v else m.read (22 + j) := by
    intro j _
    rw [r]
    by_cases e : j = i.toNat
    · rw [ite_eq_left (by omega), ite_eq_left e]
    · rw [ite_eq_right (by omega), ite_eq_right e]
  have ec : cap m' = cap m := by unfold cap; rw [fr 2 (.inl (by omega))]
  have eb : batch m' = batch m := by unfold batch; rw [fr 3 (.inl (by omega))]
  have eg : lastGen m' = lastGen m := by unfold lastGen; rw [fr 3 (.inl (by omega))]
  refine ⟨⟨?_, by rw [eb, ec]; exact h.batch_le, ?_, fun j hj => ?_⟩, rs, fr⟩
  · rw [ec]
    refine h.index.frame es (fun x hx => fr x (by unfold InIndex at hx; omega)) fun j hj => ?_
    rw [rs j hj]
    split
    next e => rw [e, h0, hf]
    next => rfl
  · unfold batchAt; rw [eb, ec, es]; exact h.room
  · rw [ec] at hj
    rw [rs j hj, eg]
    split
    · exact hv
    · exact h.slot j hj

theorem close_mark {m : Mem} (h : Wf m) (a : UInt64) (hi : (a &&& 0xffff).toNat < cap m)
    (hw : m.read (22 + (a &&& 0xffff).toNat) = heldWord a)
    (hd : (22 + (a &&& 0xffff)).toNat < m.size) :
    Marked m (m.set (22 + (a &&& 0xffff)) (closedWord a) hd) (a &&& 0xffff).toNat (closedWord a) := by
  have hs := h.slot _ hi
  have hg := lastGen_lt m
  rw [hw] at hs
  unfold WordOk at hs
  rw [toNat_heldWord] at hs
  refine h.mark hi ?_ ?_ ?_ hd
  · unfold WordOk; rw [toNat_closedWord]; omega
  · unfold freeWord; rw [toNat_closedWord]; exact decide_eq_false (by omega)
  · rw [hw]; unfold freeWord; rw [toNat_heldWord]; exact decide_eq_false (by omega)

theorem reopen_mark {m : Mem} (h : Wf m) (a : UInt64) (hi : (a &&& 0xffff).toNat < cap m)
    (hw : m.read (22 + (a &&& 0xffff).toNat) = closedWord a)
    (hd : (22 + (a &&& 0xffff)).toNat < m.size) :
    Marked m (m.set (22 + (a &&& 0xffff)) (heldWord a) hd) (a &&& 0xffff).toNat (heldWord a) := by
  have hs := h.slot _ hi
  have hg := lastGen_lt m
  rw [hw] at hs
  unfold WordOk at hs
  rw [toNat_closedWord] at hs
  refine h.mark hi ?_ ?_ ?_ hd
  · unfold WordOk; rw [toNat_heldWord]; omega
  · unfold freeWord; rw [toNat_heldWord]; exact decide_eq_false (by omega)
  · rw [hw]; unfold freeWord; rw [toNat_closedWord]; exact decide_eq_false (by omega)

/-- Ends a handle and keeps its slot out of use. -/
@[export cada_pool_close]
def close (p : Pool) (h : UInt64) : Pool :=
  have hs := p.wf.index.size_gt
  let i := h &&& 0xffff
  if h1 : i < p.mem.get 2 (by simp; omega) then
    have hi : i.toNat < cap p.mem := by simpa [cap, UInt64.lt_iff_toNat_lt] using h1
    have ha := p.wf.slot_addr hi
    if h2 : p.mem.get (22 + i) (by omega) = heldWord h then
      have hd : (22 + i).toNat < p.mem.size := by omega
      Pool.status ⟨p.mem.set (22 + i) (closedWord h) hd,
        (close_mark p.wf h hi (by rw [Mem.get_eq, ha.1] at h2; exact h2) hd).wf⟩ 0
    else p.status 2
  else p.status 2

/-- What `reuse` leaves behind: the slot is held again, and then given back. -/
theorem reuse_spec {m : Mem} (h : Wf m) (a : UInt64) (hi : (a &&& 0xffff).toNat < cap m)
    (hw : m.read (22 + (a &&& 0xffff).toNat) = closedWord a)
    (hd : (22 + (a &&& 0xffff)).toNat < m.size) :
    ∃ (w : Wf (m.set (22 + (a &&& 0xffff)) (heldWord a) hd))
      (hi' : (a &&& 0xffff).toNat < cap (m.set (22 + (a &&& 0xffff)) (heldWord a) hd)),
      Returned (m.set (22 + (a &&& 0xffff)) (heldWord a) hd) (giveBack _ w (a &&& 0xffff) hi')
        (a &&& 0xffff).toNat := by
  have k := reopen_mark h a hi hw hd
  have ec : cap (m.set (22 + (a &&& 0xffff)) (heldWord a) hd) = cap m := by
    unfold cap; rw [k.frame 2 (.inl (by omega))]
  refine ⟨k.wf, by rw [ec]; exact hi, giveBack_spec k.wf _ _ ?_⟩
  rw [k.slots _ hi, ite_eq_left rfl, toNat_heldWord]; omega

/-- Lets the slot that was closed under a handle be handed out again. -/
@[export cada_pool_reuse]
def reuse (p : Pool) (h : UInt64) : Pool :=
  have hs := p.wf.index.size_gt
  let i := h &&& 0xffff
  if h1 : i < p.mem.get 2 (by simp; omega) then
    have hi : i.toNat < cap p.mem := by simpa [cap, UInt64.lt_iff_toNat_lt] using h1
    have ha := p.wf.slot_addr hi
    if h2 : p.mem.get (22 + i) (by omega) = closedWord h then
      have hd : (22 + i).toNat < p.mem.size := by omega
      have k := reuse_spec p.wf h hi (by rw [Mem.get_eq, ha.1] at h2; exact h2) hd
      Pool.status ⟨giveBack (p.mem.set (22 + i) (heldWord h) hd) k.1 i k.2.1, k.2.2.wf⟩ 0
    else p.status 2
  else p.status 2

/-- A slot with this word is held or closed. -/
abbrev Out (s : UInt64) : Prop := s &&& 1 ≠ 0 ∨ 0x4000000000000 ≤ s

/-- Answers with slot `i`, whose word is `s` and which is held or closed: its handle, and the
status says which, 0 held or 4 closed. -/
@[inline] def report (p : Pool) (s i : UInt64) : Pool :=
  let q := p.answer (((s >>> (1 : UInt64)) <<< (16 : UInt64)) + i)
  if s &&& 1 ≠ 0 then q.status 0 else q.status 4

/-- The bits that are not set. -/
@[inline] def flip (x : UInt64) : UInt64 := x ^^^ 0xffffffffffffffff

theorem toNat_shl6 {j : UInt64} (hj : j.toNat ≤ 1024) :
    (j <<< (6 : UInt64)).toNat = 64 * j.toNat := by
  simp [Nat.shiftLeft_eq]; omega

theorem dropLowest_lt {x : UInt64} (hx : x ≠ 0) : (dropLowest x).toNat < x.toNat := by
  have h0 : x.toNat ≠ 0 := fun e => hx (UInt64.toNat_inj.mp (by simpa using e))
  have e : (x - 1).toNat = x.toNat - 1 := UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le]; simp; omega)
  have : (dropLowest x).toNat ≤ (x - 1).toNat := by
    unfold dropLowest; rw [UInt64.toNat_and]; exact Nat.and_le_right
  omega

/-- Where the leaf word of a group is. -/
theorem Wf.leaf_addr {m : Mem} (h : Wf m) {c j : UInt64} (hc : c.toNat = cap m)
    (hj : 64 * j.toNat < cap m) :
    (22 + c + j).toNat = 22 + cap m + j.toNat ∧ 22 + cap m + j.toNat < m.size := by
  have := h.index.le; have := h.index.room; unfold wordsFor at this
  have e : (22 + c).toNat = 22 + cap m := by rw [toNat_addr (by simp) (by omega), hc]; rfl
  exact ⟨by rw [toNat_addr (by omega) (by omega), e], by omega⟩

/-- Finds the first slot that is held or closed, from group `j` of 64 on. In that group it
looks only at the slots in `out`. A slot that is not free is held, closed or retired, and
its word says which, so this reads one word of the index for each group and one word for
each retired slot that it passes. -/
def scanUsed (p : Pool) (c j out : UInt64) (hc : c.toNat = cap p.mem)
    (hj : 64 * j.toNat < cap p.mem) : Pool :=
  have hle := p.wf.index.le
  if h0 : out ≠ 0 then
    let i := (j <<< (6 : UInt64)) + lowest out
    if h : i < c then
      have hi : i.toNat < cap p.mem := by rw [← hc]; exact h
      have ha := p.wf.slot_addr hi
      let s := p.mem.get (22 + i) (by omega)
      if Out s then report p s i else scanUsed p c j (dropLowest out) hc hj
    else p.status 1
  else
    let k := j + 1
    have e : k.toNat = j.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    if h : k <<< (6 : UInt64) < c then
      have hk : 64 * k.toNat < cap p.mem := by
        have h := UInt64.lt_iff_toNat_lt.mp h
        rw [toNat_shl6 (by omega)] at h; omega
      have ha := p.wf.leaf_addr hc hk
      scanUsed p c k (flip (p.mem.get (22 + c + k) (by rw [ha.1]; exact ha.2))) hc hk
    else p.status 1
termination_by (1024 - j.toNat, out.toNat)
decreasing_by
  · exact Prod.Lex.right _ (dropLowest_lt h0)
  · have e : (j + 1).toNat = j.toNat + 1 := e
    exact Prod.Lex.left _ _ (by omega)

/-- Finds the first slot from `start` on that is held or closed. It looks at slot `start` by
itself first, so that finding many slots side by side reads no index. -/
@[export cada_pool_next_used]
def nextUsed (p : Pool) (start : UInt64) : Pool :=
  have hs := p.wf.index.size_gt
  let c := p.mem.get 2 (by simp; omega)
  have hc : c.toNat = cap p.mem := by simp [c, cap]
  if h : start < c then
    have hi : start.toNat < cap p.mem := by rw [← hc]; exact h
    have ha := p.wf.slot_addr hi
    let s := p.mem.get (22 + start) (by omega)
    if Out s then report p s start
    else
      let j := start >>> (6 : UInt64)
      have hj : 64 * j.toNat < cap p.mem := by simp only [j, toNat_shift6]; omega
      have hl := p.wf.leaf_addr hc hj
      scanUsed p c j (flip (p.mem.get (22 + c + j) (by omega)) &&&
        ((0xffffffffffffffff : UInt64) <<< (start &&& 63))) hc hj
  else p.status 1

end Cada.Core.Pool

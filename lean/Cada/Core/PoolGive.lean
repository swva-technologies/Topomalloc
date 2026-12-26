-- SPDX-License-Identifier: MIT
import Cada.Core.PoolTake

/-!
# Slot pool: giving back several slots

`releaseMany` gives back the slots whose handles its caller wrote where `takeMany` writes
its own. It passes over a handle that is not current, and counts the others.

Like `takeMany` it works on a copy of one word of the free-slot index, and writes the word
when it goes to another. `Giving` is what holds between.
-/

namespace Cada.Core.Pool

/-- The memory while slots of leaf word `j` are given back: `w` has the slots of that word
that are free, and the index does not know all of them yet. -/
structure Giving (m : Mem) (j w : UInt64) : Prop where
  /-- The index is right about every other word. -/
  index : ∃ free, Index m (cap m) free ∧
    ∀ i < cap m, i / 64 ≠ j.toNat → free i = freeWord (m.read (21 + i))
  /-- There is such a word. -/
  word : j.toNat < wordsFor (cap m)
  /-- Slots only came back. -/
  more : m.read (21 + cap m + j.toNat) ≠ 0 → w ≠ 0
  /-- `w` is what the word should be. -/
  bits : ∀ b < 64, bit w b =
    (decide (64 * j.toNat + b < cap m) && freeWord (m.read (21 + (64 * j.toNat + b))))
  /-- As in `Wf`. -/
  batch_le : batch m ≤ cap m
  /-- As in `Wf`. -/
  room : batchAt m + batch m ≤ m.size
  /-- As in `Wf`. -/
  slot : ∀ i < cap m, (m.read (21 + i)).toNat ≤ 2 * lastGen m + 1 ∨
    (m.read (21 + i)).toNat = 2 ^ 49

theorem Giving.sizes {m : Mem} {j w : UInt64} (h : Giving m j w) :
    cap m ≤ 65536 ∧ wordsFor (cap m) ≤ 1024 ∧ 21 < m.size :=
  h.index.elim fun _ x => ⟨x.1.le, x.1.words.2.1, x.1.size_gt⟩

theorem Wf.giving {m : Mem} {leaves : UInt64} (h : Wf m) (hl : leaves = 21 + m.read 2)
    (j : UInt64) (hj : j.toNat < wordsFor (cap m)) : Giving m j (leafAt m leaves h hl j hj) := by
  have e : leafAt m leaves h hl j hj = m.read (21 + cap m + j.toNat) := by
    unfold leafAt
    simp only [Mem.get_eq, hl]
    rw [(h.index.word_place hj).1]
  rw [e]
  exact ⟨⟨_, h.index, fun _ _ _ => rfl⟩, hj, id, fun b hb => h.index.leaf _ hj b hb,
    h.batch_le, h.room, h.slot⟩

theorem Giving.hasWord {m : Mem} {j w : UInt64} (h : Giving m j w) : HasWord m j :=
  h.index.elim fun _ x => ⟨_, _, x.1, h.word⟩

/-- Writing `w` to the index makes it right again. -/
theorem Giving.leave {m : Mem} {leaves j w : UInt64} (h : Giving m j w)
    (hl : leaves = 21 + m.read 2) :
    Wf (growLeaf m leaves j w hl h.hasWord) ∧ (growLeaf m leaves j w hl h.hasWord).size = m.size ∧
      (∀ i < cap m, (growLeaf m leaves j w hl h.hasWord).read (21 + i) = m.read (21 + i)) ∧
      ∀ x, (x < 4 ∨ batchAt m ≤ x) → (growLeaf m leaves j w hl h.hasWord).read x = m.read x := by
  obtain ⟨free, ix, hf⟩ := h.index
  have u := growLeaf_spec (free' := fun i => freeWord (m.read (21 + i))) ix j w h.word h.more
    h.bits (fun i hi hne => (hf i hi hne).symm) hl h.hasWord
  exact wf_of_updated u h.batch_le h.room h.slot

/-- Writes the word to the index. -/
@[inline] def record (m : Mem) (leaves j w : UInt64) (h : Giving m j w)
    (hl : leaves = 21 + m.read 2) : Pool :=
  ⟨growLeaf m leaves j w hl h.hasWord, (h.leave hl).1⟩

theorem Giving.record_fixed {m : Mem} {leaves j w : UInt64} (h : Giving m j w)
    (hl : leaves = 21 + m.read 2) :
    (record m leaves j w h hl).mem.read 3 = m.read 3 ∧
      cap (record m leaves j w h hl).mem = cap m ∧
      batch (record m leaves j w h hl).mem = batch m ∧
      batchAt (record m leaves j w h hl).mem = batchAt m := by
  have fr := (h.leave hl).2.2.2
  have ec : cap (record m leaves j w h hl).mem = cap m := by
    unfold cap; rw [← fr 2 (.inl (by omega))]; rfl
  refine ⟨fr 3 (.inl (by omega)), ec, ?_, by unfold batchAt; rw [ec]⟩
  unfold batch; rw [← fr 3 (.inl (by omega))]; rfl

/-- Word `w` with the slot that is bit `i % 64` of it, unless that slot retires. -/
@[inline] def grown (w i s top : UInt64) : UInt64 :=
  if s = top then w else w ||| single (i &&& 63)

/-- Ends the holding of slot `i`, whose word is `s`, and leaves the index as it is. -/
@[inline] def finish (m : Mem) (i s top : UInt64) (h : (21 + i).toNat < m.size) : Mem :=
  m.set (21 + i) (if s = top then 0x2000000000000 else s + 1) h

theorem finish_spec {m : Mem} {j w : UInt64} (h : Giving m j w) (i s top : UInt64)
    (hi : i.toNat < cap m) (hj : i.toNat / 64 = j.toNat) (hs : s = m.read (21 + i.toNat))
    (ho : s.toNat % 2 = 1) (ht : top = heldWord (m.read 3)) (hd : (21 + i).toNat < m.size) :
    Moved m (finish m i s top hd) i.toNat ∧ Giving (finish m i s top hd) j (grown w i s top) := by
  subst hs ht
  obtain ⟨hle, hwd, -⟩ := h.sizes
  have hw := h.word
  have hg := lastGen_lt m
  have ea : (21 + i).toNat = 21 + i.toNat := by rw [toNat_addr (by simp) (by omega)]; rfl
  obtain ⟨n1, n2⟩ := toNat_nextWord (h.slot _ hi) ho
  have hn : (if m.read (21 + i.toNat) = heldWord (m.read 3) then 0x2000000000000
      else m.read (21 + i.toNat) + 1) = nextWord (m.read (21 + i.toNat)) (m.read 3) := rfl
  have hfw : freeWord (nextWord (m.read (21 + i.toNat)) (m.read 3)) =
      decide (m.read (21 + i.toNat) ≠ heldWord (m.read 3)) := by
    by_cases e : m.read (21 + i.toNat) = heldWord (m.read 3)
    · unfold nextWord; rw [ite_eq_left e]; simp [e, freeWord]
    · have e' : nextWord (m.read (21 + i.toNat)) (m.read 3) = m.read (21 + i.toNat) + 1 := by
        unfold nextWord; rw [ite_eq_right e]
      have e1 : (m.read (21 + i.toNat) + 1).toNat ≠ 2 ^ 49 := by
        have k : (heldWord (m.read 3)).toNat = 2 * lastGen m + 1 := by
          rw [toNat_heldWord]; unfold lastGen; omega
        have := mt UInt64.toNat_inj.mp e
        have := h.slot _ hi
        rw [UInt64.toNat_add]; simp; omega
      rw [← e'] at e1
      unfold freeWord
      rw [decide_eq_true e]
      refine decide_eq_true ?_
      split at n2 <;> omega
  have r : ∀ x, (finish m i (m.read (21 + i.toNat)) (heldWord (m.read 3)) hd).read x =
      if x = 21 + i.toNat then nextWord (m.read (21 + i.toNat)) (m.read 3) else m.read x := by
    intro x; unfold finish; rw [Mem.read_set, ea, hn]
  have es : (finish m i (m.read (21 + i.toNat)) (heldWord (m.read 3)) hd).size = m.size := by
    simp only [finish, Mem.size_set]
  have hb : ∀ b < 64, bit (grown w i (m.read (21 + i.toNat)) (heldWord (m.read 3))) b =
      if b = i.toNat % 64 then freeWord (nextWord (m.read (21 + i.toNat)) (m.read 3))
      else bit w b := by
    intro b hb
    rw [hfw]
    unfold grown
    split
    next e =>
      by_cases e' : b = i.toNat % 64
      · -- a held slot's bit is not set
        rw [ite_eq_left e', h.bits b hb, show 64 * j.toNat + b = i.toNat by omega]
        have : freeWord (m.read (21 + i.toNat)) = false := decide_eq_false (by omega)
        rw [this]; simp [e]
      · rw [ite_eq_right e']
    next e =>
      rw [bit_or_single (by rw [toNat_low6]; omega), toNat_low6]
      by_cases e' : b = i.toNat % 64 <;> simp [e, e']
  have hz : w ≠ 0 → grown w i (m.read (21 + i.toNat)) (heldWord (m.read 3)) ≠ 0 := by
    intro z; unfold grown; split
    · exact z
    · exact or_single_ne_zero _ (by rw [toNat_low6]; omega)
  generalize finish m i _ _ hd = m' at r es ⊢
  generalize grown w i _ _ = w' at hb hz ⊢
  have fr : ∀ x, (x < 21 ∨ 21 + cap m ≤ x) → m'.read x = m.read x := fun x hx => by
    rw [r, ite_eq_right (by omega)]
  have rs : ∀ k < cap m, m'.read (21 + k) = if k = i.toNat then
      nextWord (m.read (21 + i.toNat)) (m.read 3) else m.read (21 + k) := by
    intro k _
    rw [r]
    by_cases e : k = i.toNat
    · rw [ite_eq_left (by omega), ite_eq_left e]
    · rw [ite_eq_right (by omega), ite_eq_right e]
  have ec : cap m' = cap m := by unfold cap; rw [fr 2 (.inl (by omega))]
  have eb : batch m' = batch m := by unfold batch; rw [fr 3 (.inl (by omega))]
  have eg : lastGen m' = lastGen m := by unfold lastGen; rw [fr 3 (.inl (by omega))]
  refine ⟨⟨es, rs, fun x hx => fr x (by unfold batchAt at hx; omega)⟩, ?_⟩
  obtain ⟨free, ix, hfree⟩ := h.index
  refine ⟨⟨free, ?_, fun k hk hne => ?_⟩, by rw [ec]; exact hw, ?_, fun b hb' => ?_,
    by rw [eb, ec]; exact h.batch_le, ?_, fun k hk => ?_⟩
  · rw [ec]
    exact ix.frame es (fun x hx => fr x (by unfold InIndex at hx; omega)) (fun _ _ => rfl)
  · rw [ec] at hk
    rw [rs k hk, ite_eq_right (by omega)]; exact hfree k hk hne
  · rw [ec, fr _ (by omega)]; exact fun z => hz (h.more z)
  · rw [hb b hb', ec]
    by_cases e : b = i.toNat % 64
    · have : 64 * j.toNat + b = i.toNat := by omega
      rw [ite_eq_left e, this, rs _ hi, ite_eq_left rfl]; simp [hi]
    · rw [ite_eq_right e, h.bits b hb']
      by_cases hn : 64 * j.toNat + b < cap m
      · rw [rs _ hn, ite_eq_right (by omega)]
      · simp [hn]
  · unfold batchAt; rw [eb, ec, es]; exact h.room
  · rw [ec] at hk
    rw [rs k hk, eg]
    split
    · exact n1
    · exact h.slot k hk

/-- What stays put when a slot is given back. -/
theorem Moved.fixed {m m' : Mem} {i : Nat} (h : Moved m m' i) :
    m'.read 3 = m.read 3 ∧ cap m' = cap m ∧ batch m' = batch m ∧ batchAt m' = batchAt m := by
  have h3 := h.frame 3 (.inl (by omega))
  have ec : cap m' = cap m := by unfold cap; rw [h.frame 2 (.inl (by omega))]
  exact ⟨h3, ec, by unfold batch; rw [h3], by unfold batchAt; rw [ec]⟩

/-- Gives back the slots that handles `t` to `n - 1` name; the first handle is in word `base`.
`c` came back already. The answer word gets the count. `lim` is the capacity and `top` the
word of a slot held under the last generation. -/
def giveMany (m : Mem) (leaves lim top j w : UInt64) (h : Giving m j w)
    (hl : leaves = 21 + m.read 2) (hc : lim = m.read 2) (ht : top = heldWord (m.read 3))
    (base n t c : UInt64) (hb : base.toNat = batchAt m) (hn : n.toNat ≤ batch m) : Pool :=
  if h1 : t < n then
    have h1' : t.toNat < n.toNat := h1
    have hs := h.sizes
    have hbl := h.batch_le
    have hr := h.room
    have ea : (base + t).toNat = base.toNat + t.toNat := by
      rw [UInt64.toNat_add]; unfold batchAt at hb; omega
    let a := m.get (base + t) (by omega)
    let i := a &&& 0xffff
    if h2 : i < lim then
      have hi : i.toNat < cap m := by rw [hc] at h2; exact h2
      have ei : (21 + i).toNat = 21 + i.toNat := by rw [toNat_addr (by simp) (by omega)]; rfl
      have hd : (21 + i).toNat < m.size := by unfold batchAt at hr; omega
      let s := m.get (21 + i) hd
      if h3 : s = heldWord a then
        have e : s = m.read (21 + i.toNat) := by simp only [s, Mem.get_eq, ei]
        have o : s.toNat % 2 = 1 := by rw [h3, toNat_heldWord]; omega
        if h4 : i >>> (6 : UInt64) = j then
          have q := finish_spec h i s top hi (by rw [← h4, toNat_shift6]) e o ht hd
          have f := q.1.fixed
          have e2 : (finish m i s top hd).read 2 = m.read 2 := UInt64.toNat_inj.mp f.2.1
          giveMany (finish m i s top hd) leaves lim top j (grown w i s top) q.2
            (by rw [e2]; exact hl) (by rw [e2]; exact hc) (by rw [f.1]; exact ht)
            base n (t + 1) (c + 1) (by rw [f.2.2.2]; exact hb) (by rw [f.2.2.1]; exact hn)
        else
          let p := record m leaves j w h hl
          have g := h.record_fixed hl
          have hw : (i >>> (6 : UInt64)).toNat < wordsFor (cap p.mem) := by
            rw [g.2.1, toNat_shift6]; unfold wordsFor; omega
          have g2 : p.mem.read 2 = m.read 2 := UInt64.toNat_inj.mp g.2.1
          have hl' : leaves = 21 + p.mem.read 2 := by rw [g2]; exact hl
          have hd' : (21 + i).toNat < p.mem.size := by
            rw [show p.mem.size = m.size from (h.leave hl).2.1]; exact hd
          have h' := p.wf.giving hl' (i >>> (6 : UInt64)) hw
          let w' := leafAt p.mem leaves p.wf hl' (i >>> (6 : UInt64)) hw
          have q := finish_spec h' i s top (by rw [g.2.1]; exact hi) (toNat_shift6 i).symm
            (e.trans ((h.leave hl).2.2.1 _ hi).symm) o (by rw [g.1]; exact ht) hd'
          have f := q.1.fixed
          have e2 : (finish p.mem i s top hd').read 2 = m.read 2 :=
            (UInt64.toNat_inj.mp f.2.1).trans g2
          giveMany (finish p.mem i s top hd') leaves lim top (i >>> (6 : UInt64))
            (grown w' i s top) q.2
            (by rw [e2]; exact hl) (by rw [e2]; exact hc) (by rw [f.1, g.1]; exact ht)
            base n (t + 1) (c + 1) (by rw [f.2.2.2, g.2.2.2]; exact hb)
            (by rw [f.2.2.1, g.2.2.1]; exact hn)
      else giveMany m leaves lim top j w h hl hc ht base n (t + 1) c hb hn
    else giveMany m leaves lim top j w h hl hc ht base n (t + 1) c hb hn
  else (record m leaves j w h hl).answer c
termination_by n.toNat - t.toNat
decreasing_by
  all_goals
    have := n.toNat_lt
    rw [UInt64.toNat_add]; simp; omega

/-- Gives back the slots that the first `n` handles in the batch's words name, or as many
as the batch limit if that is less. -/
@[export cada_pool_release_many]
def releaseMany (p : Pool) (n : UInt64) : Pool :=
  have hs := p.wf.index.size_gt
  let c := p.mem.get 2 (by simp; omega)
  let g := p.mem.get 3 (by simp; omega)
  let b := (g &&& 0xffff) + 1
  let k := if n < b then n else b
  have hc : c = p.mem.read 2 := by simp only [c, Mem.get_eq, UInt64.reduceToNat]
  have hl : 21 + c = 21 + p.mem.read 2 := by rw [hc]
  have hj : (0 : UInt64).toNat < wordsFor (cap p.mem) := p.wf.index.words.1
  (giveMany p.mem (21 + c) c (heldWord g) 0 (leafAt p.mem (21 + c) p.wf hl 0 hj)
    (p.wf.giving hl 0 hj) hl hc (by simp only [g, Mem.get_eq, UInt64.reduceToNat])
    (batchBase c) k 0 0
    (by
      have := p.wf.index.le
      rw [hc]
      exact toNat_batchBase this)
    (by
      have e : b.toNat = batch p.mem := by simp only [b, g, Mem.get_eq]; exact toNat_batchOf _
      simp only [k]
      split
      next h => have h' : n.toNat < b.toNat := h; omega
      next => omega)).status 0

end Cada.Core.Pool

-- SPDX-License-Identifier: MIT
import Cada.Core.Pool

/-!
# Slot pool: taking the lowest free slots

`take` takes one slot. `takeMany` works through the free-slot index one leaf word at a time,
so one group of 64 slots at a time. It takes the group's slots from a copy of the word, and
writes the index only when it leaves the word. Until then the index still says that those
slots are free: `Filling` is what holds meanwhile.
-/

namespace Cada.Core.Pool

/-- The memory while slots of leaf word `j` are taken: `w` has the slots of that word that
are still free, and the index does not know yet which are not. -/
structure Filling (m : Mem) (j w : UInt64) : Prop where
  /-- The index is right about every other word. -/
  index : ∃ free, Index m (cap m) free ∧
    ∀ i < cap m, i / 64 ≠ j.toNat → free i = freeWord (m.read (21 + i))
  /-- There is such a word. -/
  word : j.toNat < wordsFor (cap m)
  /-- The word in the index is not 0. -/
  leaf : m.read (21 + cap m + j.toNat) ≠ 0
  /-- `w` is what the word should be. -/
  left : ∀ b < 64, bit w b =
    (decide (64 * j.toNat + b < cap m) && freeWord (m.read (21 + (64 * j.toNat + b))))
  /-- No slot of a lower word is free. -/
  low : ∀ i < cap m, i / 64 < j.toNat → freeWord (m.read (21 + i)) = false
  /-- As in `Wf`. -/
  batch_le : batch m ≤ cap m
  /-- As in `Wf`. -/
  room : batchAt m + batch m ≤ m.size
  /-- As in `Wf`. -/
  slot : ∀ i < cap m, (m.read (21 + i)).toNat ≤ 2 * lastGen m + 1 ∨
    (m.read (21 + i)).toNat = 2 ^ 49

theorem Filling.sizes {m : Mem} {j w : UInt64} (h : Filling m j w) :
    cap m ≤ 65536 ∧ wordsFor (cap m) ≤ 1024 ∧ 21 < m.size :=
  h.index.elim fun _ x => ⟨x.1.le, x.1.words.2.1, x.1.size_gt⟩

/-! ## Entering a word -/

/-- The leaf word `j`. The first is word `leaves`. -/
@[inline] def leafAt (m : Mem) (leaves : UInt64) (h : Wf m) (hl : leaves = 21 + m.read 2)
    (j : UInt64) (hj : j.toNat < wordsFor (cap m)) : UInt64 :=
  have := h.index.word_place hj
  m.get (leaves + j) (by rw [hl]; omega)

theorem leafAt_ne {m : Mem} {leaves : UInt64} (h : Wf m) (hl : leaves = 21 + m.read 2)
    (hne : m.read 4 ≠ 0) : leafAt m leaves h hl (findWord m h.indexed hne)
      (findWord_spec h.index hne).1 ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := findWord_spec h.index hne
  unfold leafAt
  simp only [Mem.get_eq, hl]
  rw [(h.index.word_place h1).1]; exact h2

theorem Wf.enter {m : Mem} {leaves : UInt64} (h : Wf m) (hl : leaves = 21 + m.read 2)
    (hne : m.read 4 ≠ 0) :
    Filling m (findWord m h.indexed hne)
      (leafAt m leaves h hl (findWord m h.indexed hne) (findWord_spec h.index hne).1) := by
  obtain ⟨h1, h2, h3⟩ := findWord_spec h.index hne
  refine ⟨⟨_, h.index, fun _ _ _ => rfl⟩, h1, h2, fun b hb => ?_, h3,
    h.batch_le, h.room, h.slot⟩
  unfold leafAt
  simp only [Mem.get_eq, hl]
  rw [(h.index.word_place h1).1]
  exact h.index.leaf _ h1 b hb

/-! ## Leaving it -/

theorem Filling.hasWord {m : Mem} {j w : UInt64} (h : Filling m j w) : HasWord m j :=
  h.index.elim fun _ x => ⟨_, _, x.1, h.word⟩

variable {leaves : UInt64}

/-- Writing `w` to the index makes it right again. -/
theorem Filling.leave {m : Mem} {j w : UInt64} (h : Filling m j w)
    (hl : leaves = 21 + m.read 2) :
    Wf (putLeaf m leaves j w hl h.hasWord) ∧ (putLeaf m leaves j w hl h.hasWord).size = m.size ∧
      (∀ i < cap m, (putLeaf m leaves j w hl h.hasWord).read (21 + i) = m.read (21 + i)) ∧
      ∀ x, (x < 4 ∨ batchAt m ≤ x) → (putLeaf m leaves j w hl h.hasWord).read x = m.read x := by
  obtain ⟨free, ix, hf⟩ := h.index
  have u := putLeaf_spec (free' := fun i => freeWord (m.read (21 + i))) ix j w h.word h.leaf
    h.left (fun i hi hne => (hf i hi hne).symm) hl h.hasWord
  exact wf_of_updated u h.batch_le h.room h.slot

/-- Writes the word to the index. -/
@[inline] def settle (m : Mem) (leaves j w : UInt64) (h : Filling m j w)
    (hl : leaves = 21 + m.read 2) : Pool :=
  ⟨putLeaf m leaves j w hl h.hasWord, (h.leave hl).1⟩

/-! ## Taking a slot of it -/

/-- The slot that is bit `c` of word `j`. -/
theorem Filling.slot_at {m : Mem} {j w : UInt64} (h : Filling m j w) (hw : w ≠ 0) :
    ((j <<< (6 : UInt64)) + lowest w).toNat = 64 * j.toNat + (lowest w).toNat ∧
      64 * j.toNat + (lowest w).toNat < cap m ∧
      (21 + ((j <<< (6 : UInt64)) + lowest w)).toNat = 21 + (64 * j.toNat + (lowest w).toNat) ∧
      21 + (64 * j.toNat + (lowest w).toNat) < m.size ∧
      freeWord (m.read (21 + (64 * j.toNat + (lowest w).toNat))) = true := by
  obtain ⟨l1, l2, -⟩ := lowest_spec hw
  obtain ⟨s1, s2, -⟩ := h.sizes
  have := h.word
  have hr := h.room
  have e := toNat_join (j := j) (c := lowest w) (by omega) l1
  rw [h.left _ l1, Bool.and_eq_true, decide_eq_true_eq] at l2
  unfold batchAt at hr
  exact ⟨e, l2.1, by rw [toNat_addr (by simp) (by omega), e]; rfl, by omega, l2.2⟩

/-- Takes the lowest slot of `w`, and writes its handle at `dst`. -/
@[inline] def hand (m : Mem) (j w : UInt64) (h : Filling m j w) (hw : w ≠ 0) (dst : UInt64)
    (hd : dst.toNat < m.size) : Mem :=
  have hs := h.slot_at hw
  let i := (j <<< (6 : UInt64)) + lowest w
  let s := m.get (21 + i) (by simp only [i]; omega)
  let m1 := m.set (21 + i) (s + 1) (by simp only [i]; omega)
  m1.set dst ((s <<< 15) + i) (by simp only [m1, Mem.size_set]; exact hd)

theorem hand_spec {m : Mem} {j w : UInt64} (h : Filling m j w) (hw : w ≠ 0) (dst : UInt64)
    (hd : dst.toNat < m.size) (hp : dst.toNat = 1 ∨ batchAt m ≤ dst.toNat) :
    Handed m (hand m j w h hw dst hd) (64 * j.toNat + (lowest w).toNat) dst.toNat ∧
      Filling (hand m j w h hw dst hd) j (dropLowest w) := by
  obtain ⟨ei, hi, ea, hin, hf⟩ := h.slot_at hw
  obtain ⟨l1, l2, l3⟩ := lowest_spec hw
  obtain ⟨hle, hwd, -⟩ := h.sizes
  have hj := h.word
  have hs := h.slot _ hi
  have hg := lastGen_lt m
  unfold batchAt at hp
  generalize hI : 64 * j.toNat + (lowest w).toNat = I at ei hi ea hin hf hs
  have hfw : (m.read (21 + I)).toNat % 2 = 0 ∧ (m.read (21 + I)).toNat < 2 ^ 49 := by
    simpa [freeWord] using hf
  have r : ∀ x, (hand m j w h hw dst hd).read x =
      if x = dst.toNat then (m.read (21 + I) <<< 15) + ((j <<< (6 : UInt64)) + lowest w)
      else if x = 21 + I then m.read (21 + I) + 1 else m.read x := by
    intro x
    simp only [hand, Mem.read_set, Mem.get_eq, ea]
  have es : (hand m j w h hw dst hd).size = m.size := by simp only [hand, Mem.size_set]
  generalize hand m j w h hw dst hd = m' at r es
  have rs : ∀ i < cap m, m'.read (21 + i) =
      if i = I then m.read (21 + I) + 1 else m.read (21 + i) := by
    intro i hi'
    rw [r, ite_eq_right (by omega)]
    by_cases e : i = I
    · rw [ite_eq_left (by omega), ite_eq_left e]
    · rw [ite_eq_right (by omega), ite_eq_right e]
  have fr : ∀ x, x ≠ dst.toNat → (x < 21 ∨ 21 + cap m ≤ x) → m'.read x = m.read x := by
    intro x h1 h2
    rw [r, ite_eq_right h1, ite_eq_right (by omega)]
  have ec : cap m' = cap m := by unfold cap; rw [fr 2 (by omega) (.inl (by omega))]
  have eb : batch m' = batch m := by unfold batch; rw [fr 3 (by omega) (.inl (by omega))]
  have eg : lastGen m' = lastGen m := by unfold lastGen; rw [fr 3 (by omega) (.inl (by omega))]
  have odd : (m.read (21 + I) + 1).toNat = (m.read (21 + I)).toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  have no : freeWord (m.read (21 + I) + 1) = false := by
    unfold freeWord; rw [odd]; exact decide_eq_false (by omega)
  refine ⟨⟨es, ⟨hi, hf⟩, rs, ?_, fun x h1 h2 => fr x h1 (by unfold batchAt at h2; omega)⟩, ?_⟩
  · rw [r, ite_eq_left rfl]
    have e1 : (m.read (21 + I) <<< 15).toNat = (m.read (21 + I)).toNat / 2 * 65536 := by
      simp [Nat.shiftLeft_eq]; omega
    rw [UInt64.toNat_add, e1, ei]; omega
  · obtain ⟨free, ix, hfree⟩ := h.index
    refine ⟨⟨free, ?_, fun i hi' hne => ?_⟩, by rw [ec]; exact hj, ?_, fun b hb => ?_,
      fun i hi' hlt => ?_, by rw [eb, ec]; exact h.batch_le, ?_, fun i hi' => ?_⟩
    · rw [ec]
      refine ix.frame es (fun x hx => ?_) (fun _ _ => rfl)
      unfold InIndex at hx
      exact fr x (by omega) (by omega)
    · rw [ec] at hi'
      rw [rs i hi', ite_eq_right (by omega)]; exact hfree i hi' hne
    · rw [ec, fr _ (by omega) (by omega)]; exact h.leaf
    · rw [bit_dropLowest hw, h.left b hb, ec]
      by_cases hn : 64 * j.toNat + b < cap m
      · rw [rs _ hn]
        by_cases e : b = (lowest w).toNat
        · rw [ite_eq_left (by omega), no]; simp [e]
        · rw [ite_eq_right (by omega)]; simp [e]
      · simp [hn]
    · rw [ec] at hi'
      rw [rs i hi', ite_eq_right (by omega)]; exact h.low i hi' hlt
    · unfold batchAt; rw [eb, ec, es]; exact h.room
    · rw [ec] at hi'
      rw [rs i hi', eg]
      split
      · rw [odd]; omega
      · exact h.slot i hi'

/-- What stays put while slots are taken. -/
theorem Handed.fixed {m m' : Mem} {i dst : Nat} (h : Handed m m' i dst)
    (hd : dst = 1 ∨ batchAt m ≤ dst) :
    m'.read 3 = m.read 3 ∧ cap m' = cap m ∧ batch m' = batch m ∧ batchAt m' = batchAt m := by
  unfold batchAt at hd
  have h3 := h.frame 3 (by omega) (.inl (by omega))
  have ec : cap m' = cap m := by unfold cap; rw [h.frame 2 (by omega) (.inl (by omega))]
  exact ⟨h3, ec, by unfold batch; rw [h3], by unfold batchAt; rw [ec]⟩

theorem Filling.settle_fixed {m : Mem} {leaves j w : UInt64} (h : Filling m j w)
    (hl : leaves = 21 + m.read 2) :
    (settle m leaves j w h hl).mem.read 3 = m.read 3 ∧
      cap (settle m leaves j w h hl).mem = cap m ∧
      batch (settle m leaves j w h hl).mem = batch m ∧
      batchAt (settle m leaves j w h hl).mem = batchAt m := by
  have fr := (h.leave hl).2.2.2
  have ec : cap (settle m leaves j w h hl).mem = cap m := by
    unfold cap; rw [← fr 2 (.inl (by omega))]; rfl
  refine ⟨fr 3 (.inl (by omega)), ec, ?_, by unfold batchAt; rw [ec]⟩
  unfold batch; rw [← fr 3 (.inl (by omega))]; rfl

/-! ## One slot -/

/-- Takes one slot. -/
@[export cada_pool_take]
def take (p : Pool) : Pool :=
  have hs := p.wf.index.size_gt
  if hne : p.mem.get 4 (by simp; omega) ≠ 0 then
    have hne : p.mem.read 4 ≠ 0 := by simpa using hne
    let c := p.mem.get 2 (by simp; omega)
    have hl : 21 + c = 21 + p.mem.read 2 := by simp only [c, Mem.get_eq, UInt64.reduceToNat]
    let j := findWord p.mem p.wf.indexed hne
    let w := leafAt p.mem (21 + c) p.wf hl j (findWord_spec p.wf.index hne).1
    have h : Filling p.mem j w := p.wf.enter hl hne
    have hw : w ≠ 0 := leafAt_ne p.wf hl hne
    have hd : (1 : UInt64).toNat < p.mem.size := by simp; omega
    have s := hand_spec h hw 1 hd (.inl rfl)
    have f := s.1.fixed (.inl rfl)
    (settle (hand p.mem j w h hw 1 hd) (21 + c) j (dropLowest w) s.2
      (by rw [hl, show _ = p.mem.read 2 from UInt64.toNat_inj.mp f.2.1])).status 0
  else p.status 1

/-! ## The whole batch -/

/-- Takes slots until `n` are taken or none is free, from word `j` on. `t` are taken
already; handle `t` goes to word `base + t`. The answer word gets the count. -/
def drain (m : Mem) (leaves j w : UInt64) (h : Filling m j w) (hl : leaves = 21 + m.read 2)
    (base n t : UInt64) (hb : base.toNat = batchAt m) (hn : n.toNat ≤ batch m) : Pool :=
  if ht : t < n then
    if hw : w ≠ 0 then
      have ht' : t.toNat < n.toNat := ht
      have hs := h.sizes
      have hbl := h.batch_le
      have hr := h.room
      have ea : (base + t).toNat = base.toNat + t.toNat := by
        rw [UInt64.toNat_add]; unfold batchAt at hb; omega
      have hd : (base + t).toNat < m.size := by omega
      have s := hand_spec h hw (base + t) hd (.inr (by omega))
      have f := s.1.fixed (.inr (by omega))
      drain (hand m j w h hw (base + t) hd) leaves j (dropLowest w) s.2
        (by rw [hl, show _ = m.read 2 from UInt64.toNat_inj.mp f.2.1]) base n (t + 1)
        (by rw [f.2.2.2]; exact hb) (by rw [f.2.2.1]; exact hn)
    else
      let p := settle m leaves j w h hl
      have f := h.settle_fixed hl
      have hl' : leaves = 21 + p.mem.read 2 := by
        rw [hl, show p.mem.read 2 = m.read 2 from UInt64.toNat_inj.mp f.2.1]
      if hne : p.mem.get 4 (by have := p.wf.index.size_gt; simp; omega) ≠ 0 then
        have hne : p.mem.read 4 ≠ 0 := by simpa using hne
        have e := p.wf.enter hl' hne
        drain p.mem leaves (findWord p.mem p.wf.indexed hne)
          (leafAt p.mem leaves p.wf hl' (findWord p.mem p.wf.indexed hne)
            (findWord_spec p.wf.index hne).1) e hl' base n t
          (by simp only [p]; rw [f.2.2.2]; exact hb) (by simp only [p]; rw [f.2.2.1]; exact hn)
      else p.answer t
  else (settle m leaves j w h hl).answer t
termination_by 2 * (n.toNat - t.toNat) + if w = 0 then 1 else 0
decreasing_by
  · have := n.toNat_lt
    rw [UInt64.toNat_add, ite_eq_right hw]; simp; split <;> omega
  · have hw' : w = 0 := Classical.not_not.mp hw
    rw [ite_eq_left hw', ite_eq_right (leafAt_ne p.wf hl' hne)]; omega

/-- Takes up to `n` slots, and at most the pool's batch limit. -/
@[export cada_pool_take_many]
def takeMany (p : Pool) (n : UInt64) : Pool :=
  have hs := p.wf.index.size_gt
  let b := (p.mem.get 3 (by simp; omega) &&& 0xffff) + 1
  let k := if n < b then n else b
  if hk : k = 0 then (p.answer 0).status 0
  else if hne : p.mem.get 4 (by simp; omega) = 0 then p.status 1
  else
    have hne : p.mem.read 4 ≠ 0 := by simpa using hne
    let c := p.mem.get 2 (by simp; omega)
    have hl : 21 + c = 21 + p.mem.read 2 := by simp only [c, Mem.get_eq, UInt64.reduceToNat]
    (drain p.mem (21 + c) (findWord p.mem p.wf.indexed hne)
      (leafAt p.mem (21 + c) p.wf hl (findWord p.mem p.wf.indexed hne)
        (findWord_spec p.wf.index hne).1)
      (p.wf.enter hl hne) hl (batchBase c) k 0
      (by
        have := p.wf.index.le
        simp only [c, Mem.get_eq]
        exact toNat_batchBase this)
      (by
        have e : b.toNat = batch p.mem := by simp only [b, Mem.get_eq]; exact toNat_batchOf _
        simp only [k]
        split
        next h => have h' : n.toNat < b.toNat := h; omega
        next => omega)).status 0

end Cada.Core.Pool

-- SPDX-License-Identifier: MIT
import Cada.Core.IndexUpdate

/-!
# Slot pool: the core

The code that runs, for a pool whose handles carry generations. All its state is
in the caller's words:

| Words | Content |
|---|---|
| `0` | status of the last call: 0 done, 1 exhausted, 2 stale, 3 no such run |
| `1` | its answer: a handle, a slot's index or a count |
| `2` | the capacity, fixed at start |
| `3` | fixed at start too: the last generation above 16 bits of the batch limit less one |
| `4 … 20` | the two summary levels of the free-slot index |
| `21 …` | one word a slot |
| `21 + cap …` | the index's leaf words |
| `21 + cap + ⌈cap / 64⌉ …` | the handles of the last batch |

A slot's word is `2 g` when it is free and its next holder gets generation `g`,
`2 g + 1` when it is held under generation `g`, and `2 ^ 49` once it has retired.

A `Pool` is memory with a proof that it holds a well-formed pool, so every call
starts from one and leaves one. A proof has no form at run time: the compiled
functions take and return the bare pointer. `Cada.Refinement.Pool` proves that
each call does what `Cada.Spec.Pool` says.
-/

namespace Cada.Core.Pool

/-- The slot can be taken. -/
noncomputable def freeWord (w : UInt64) : Bool := decide (w.toNat % 2 = 0 ∧ w.toNat < 2 ^ 49)

/-- The capacity a pool's memory states. -/
noncomputable def cap (m : Mem) : Nat := (m.read 2).toNat

/-- The batch limit a pool's memory states. -/
noncomputable def batch (m : Mem) : Nat := (m.read 3).toNat % 65536 + 1

/-- The last generation a pool's memory states. -/
noncomputable def lastGen (m : Mem) : Nat := (m.read 3).toNat / 65536

theorem lastGen_lt (m : Mem) : lastGen m < 2 ^ 48 := by
  have := (m.read 3).toNat_lt; unfold lastGen; omega

/-- Where the handles of a batch go. -/
noncomputable def batchAt (m : Mem) : Nat := 21 + cap m + wordsFor (cap m)

/-- The memory holds a pool. -/
structure Wf (m : Mem) : Prop where
  /-- The index describes the free slots. -/
  index : Index m (cap m) fun i => freeWord (m.read (21 + i))
  /-- A batch is at most the whole pool. -/
  batch_le : batch m ≤ cap m
  /-- Everything is inside the memory. -/
  room : batchAt m + batch m ≤ m.size
  /-- Every slot's word is one of the three forms, and no generation is above the last. -/
  slot : ∀ i < cap m, (m.read (21 + i)).toNat ≤ 2 * lastGen m + 1 ∨
    (m.read (21 + i)).toNat = 2 ^ 49

/-- The memory holds an index. -/
theorem Wf.indexed {m : Mem} (h : Wf m) : Indexed m := ⟨_, _, h.index⟩

/-- The index has every slot of the pool. -/
theorem Wf.hasSlot {m : Mem} (h : Wf m) {i : UInt64} (hi : i.toNat < cap m) : HasSlot m i :=
  ⟨_, _, h.index, hi⟩

/-- A well-formed pool in the caller's memory. -/
structure Pool where
  /-- The memory. -/
  mem : Mem
  /-- It holds a pool. -/
  wf : Wf mem

/-! ## The answer words -/

/-- Words 0 and 1 are not part of the pool. -/
theorem Wf.answer {m : Mem} (h : Wf m) {i v : UInt64} (hi : i.toNat < 2) :
    Wf (m.set i v (by have := h.index.size_gt; omega)) := by
  have r : ∀ x, 2 ≤ x → (m.set i v (by have := h.index.size_gt; omega)).read x = m.read x := by
    intro x hx; rw [Mem.read_set, ite_eq_right (by omega)]
  have ec : cap (m.set i v (by have := h.index.size_gt; omega)) = cap m := by
    unfold cap; rw [r 2 (by omega)]
  have eb : batch (m.set i v (by have := h.index.size_gt; omega)) = batch m := by
    unfold batch; rw [r 3 (by omega)]
  refine ⟨?_, by rw [eb, ec]; exact h.batch_le, ?_, ?_⟩
  · rw [ec]
    exact h.index.frame (by simp) (fun x hx => r x (by unfold InIndex at hx; omega))
      (fun j _ => by rw [r _ (by omega)])
  · unfold batchAt; rw [eb, ec, Mem.size_set]; exact h.room
  · intro j hj; unfold lastGen; rw [r _ (by omega), r 3 (by omega)]; exact h.slot j (by rwa [ec] at hj)

/-- Writes the status word. -/
@[inline] def Pool.status (p : Pool) (v : UInt64) : Pool :=
  ⟨p.mem.set 0 v (by have := p.wf.index.size_gt; simp; omega), p.wf.answer (by simp)⟩

/-- Writes the answer word. -/
@[inline] def Pool.answer (p : Pool) (v : UInt64) : Pool :=
  ⟨p.mem.set 1 v (by have := p.wf.index.size_gt; simp; omega), p.wf.answer (by simp)⟩

/-! ## Taking -/

theorem Wf.slot_addr {m : Mem} (h : Wf m) {i : UInt64} (hi : i.toNat < cap m) :
    (21 + i).toNat = 21 + i.toNat ∧ 21 + i.toNat < m.size := by
  have := h.index.le; have := h.index.room
  exact ⟨by rw [toNat_addr (by simp) (by omega)]; rfl, by omega⟩

/-- Takes slot `i`, which is free, and writes its handle at `dst`. -/
@[inline] def issueAt (m : Mem) (h : Wf m) (i : UInt64) (hi : i.toNat < cap m)
    (hf : freeWord (m.read (21 + i.toNat)) = true) (dst : UInt64) (hd : dst.toNat < m.size) : Mem :=
  have ha := h.slot_addr hi
  have hs := (dropSlot_spec h.index i hi hf).size
  let s := m.get (21 + i) (by omega)
  let m1 := dropSlot m i (h.hasSlot hi)
  let m2 := m1.set (21 + i) (s + 1) (by simp only [m1, hs]; omega)
  m2.set dst ((s <<< 15) + i) (by simp only [m2, m1, Mem.size_set, hs]; exact hd)

/-- What `issueAt` leaves behind. -/
structure Issued (m m' : Mem) (i dst : Nat) : Prop where
  /-- Still a pool. -/
  wf : Wf m'
  /-- As large as before. -/
  size : m'.size = m.size
  /-- The slot was free. -/
  was : i < cap m ∧ freeWord (m.read (21 + i)) = true
  /-- It is held now, and no other slot changed. -/
  slots : ∀ j < cap m, m'.read (21 + j) = if j = i then m.read (21 + i) + 1 else m.read (21 + j)
  /-- The handle: the generation above 16 bits of index. -/
  handle : (m'.read dst).toNat = (m.read (21 + i)).toNat / 2 * 65536 + i
  /-- Nothing else outside the bitmap changed. -/
  frame : ∀ x, x ≠ dst → (x < 4 ∨ batchAt m ≤ x) → m'.read x = m.read x

theorem issueAt_spec {m : Mem} (h : Wf m) (I : UInt64) (hi : I.toNat < cap m)
    (hf : freeWord (m.read (21 + I.toNat)) = true) (dst : UInt64)
    (hd : dst.toNat < m.size) (hp : dst.toNat = 1 ∨ batchAt m ≤ dst.toNat) :
    Issued m (issueAt m h I hi hf dst hd) I.toNat dst.toNat := by
  have u := dropSlot_spec h.index _ hi hf
  obtain ⟨ea, hin⟩ := h.slot_addr hi
  have hle := h.index.le
  have hs := h.slot _ hi
  have hfw : (m.read (21 + I.toNat)).toNat % 2 = 0 ∧ (m.read (21 + I.toNat)).toNat < 2 ^ 49 := by
    simpa [freeWord] using hf
  unfold batchAt at hp
  -- every word of the result
  have r : ∀ x, (issueAt m h I hi hf dst hd).read x =
      if x = dst.toNat then (m.read (21 + I.toNat) <<< 15) + I
      else if x = 21 + I.toNat then m.read (21 + I.toNat) + 1
      else (dropSlot m I (h.hasSlot hi)).read x := by
    intro x
    simp only [issueAt, Mem.read_set, Mem.get_eq, ea]
  have rs : ∀ j < cap m, (issueAt m h I hi hf dst hd).read (21 + j) =
      if j = I.toNat then m.read (21 + I.toNat) + 1 else m.read (21 + j) := by
    intro j hj
    rw [r, ite_eq_right (by omega)]
    by_cases e : j = I.toNat
    · rw [ite_eq_left (by omega), ite_eq_left e]
    · rw [ite_eq_right (by omega), ite_eq_right e, u.frame _ (by omega) (by omega)]
  have fr : ∀ x, x ≠ dst.toNat → (x < 4 ∨ batchAt m ≤ x) →
      (issueAt m h I hi hf dst hd).read x = m.read x := by
    intro x h1 h2
    unfold batchAt at h2
    rw [r, ite_eq_right h1, ite_eq_right (by omega), u.frame _ (by omega) (by omega)]
  have ec : cap (issueAt m h I hi hf dst hd) = cap m := by
    unfold cap; rw [fr 2 (by omega) (.inl (by omega))]
  have eb : batch (issueAt m h I hi hf dst hd) = batch m := by
    unfold batch; rw [fr 3 (by omega) (.inl (by omega))]
  have es : (issueAt m h I hi hf dst hd).size = m.size := by
    simp only [issueAt, Mem.size_set]; exact u.size
  have odd : (m.read (21 + I.toNat) + 1).toNat = (m.read (21 + I.toNat)).toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  have eg : lastGen (issueAt m h I hi hf dst hd) = lastGen m := by
    unfold lastGen; rw [fr 3 (by omega) (.inl (by omega))]
  have := lastGen_lt m
  refine ⟨⟨?_, by rw [eb, ec]; exact h.batch_le, ?_, ?_⟩,
    es, ⟨hi, hf⟩, rs, ?_, fr⟩
  · rw [ec]
    refine u.index.frame (by rw [es, u.size]) (fun x hx => ?_) (fun j hj => ?_)
    · unfold InIndex at hx
      rw [r, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [rs j hj]
      by_cases e : j = I.toNat
      · rw [ite_eq_left e]
        simp only [freeWord, odd, e, ne_eq, not_true_eq_false, decide_false, Bool.and_false,
          decide_eq_false_iff_not]
        omega
      · simp [e]
  · unfold batchAt; rw [eb, ec, es]; exact h.room
  · intro j hj
    rw [ec] at hj
    rw [rs j hj, eg]
    split
    · rw [odd]; omega
    · exact h.slot j hj
  · rw [r, ite_eq_left rfl]
    have e1 : (m.read (21 + I.toNat) <<< 15).toNat = (m.read (21 + I.toNat)).toNat / 2 * 65536 := by
      simp [Nat.shiftLeft_eq]; omega
    rw [UInt64.toNat_add, e1]; omega

/-- Takes the lowest free slot and writes its handle at `dst`. -/
@[inline] def issue (m : Mem) (h : Wf m) (hne : m.read 4 ≠ 0) (dst : UInt64)
    (hd : dst.toNat < m.size) : Mem :=
  issueAt m h (find m h.indexed hne) (find_spec h.index hne).1 (find_spec h.index hne).2.1 dst hd

theorem issue_spec {m : Mem} (h : Wf m) (hne : m.read 4 ≠ 0) (dst : UInt64)
    (hd : dst.toNat < m.size) (hp : dst.toNat = 1 ∨ batchAt m ≤ dst.toNat) :
    Issued m (issue m h hne dst hd) (find m h.indexed hne).toNat dst.toNat :=
  issueAt_spec h _ _ _ dst hd hp

/-- Takes one slot. -/
@[export cada_pool_take]
def take (p : Pool) : Pool :=
  if hne : p.mem.get 4 (by have := p.wf.index.size_gt; simp; omega) ≠ 0 then
    have hd : (1 : UInt64).toNat < p.mem.size := by have := p.wf.index.size_gt; simp; omega
    have hne : p.mem.read 4 ≠ 0 := by simpa using hne
    Pool.status ⟨issue p.mem p.wf hne 1 hd, (issue_spec p.wf hne 1 hd (.inl rfl)).wf⟩ 0
  else p.status 1

/-- Takes slots until `n` are taken or none is free. `t` are taken already;
handle `t` goes to word `base + t`. The answer word gets the count. -/
def issueMany (p : Pool) (base n t : UInt64) (hb : base.toNat = batchAt p.mem)
    (hn : n.toNat ≤ batch p.mem) : Pool :=
  if ht : t < n then
    if hne : p.mem.get 4 (by have := p.wf.index.size_gt; simp; omega) ≠ 0 then
      have hne : p.mem.read 4 ≠ 0 := by simpa using hne
      have ht' : t.toNat < n.toNat := ht
      have hle := p.wf.index.le
      have hw := p.wf.index.words
      have hbl := p.wf.batch_le
      have ea : (base + t).toNat = base.toNat + t.toNat := by
        rw [UInt64.toNat_add]; unfold batchAt at hb; omega
      have hd : (base + t).toNat < p.mem.size := by have := p.wf.room; omega
      have s := issue_spec p.wf hne (base + t) hd (.inr (by omega))
      have h2 : batchAt (issue p.mem p.wf hne (base + t) hd) = batchAt p.mem := by
        unfold batchAt cap; rw [s.frame 2 (by unfold batchAt at hb; omega) (.inl (by omega))]
      have h3 : batch (issue p.mem p.wf hne (base + t) hd) = batch p.mem := by
        unfold batch; rw [s.frame 3 (by unfold batchAt at hb; omega) (.inl (by omega))]
      issueMany ⟨issue p.mem p.wf hne (base + t) hd, s.wf⟩ base n (t + 1)
        (by rw [h2]; exact hb) (by rw [h3]; exact hn)
    else p.answer t
  else p.answer t
termination_by n.toNat - t.toNat
decreasing_by
  have := n.toNat_lt
  rw [UInt64.toNat_add]; simp; omega

/-- Where the handles of a batch go, computed. -/
@[inline] def batchBase (c : UInt64) : UInt64 := 21 + c + ((c + 63) >>> (6 : UInt64))

theorem toNat_batchBase {c : UInt64} (h : c.toNat ≤ 65536) :
    (batchBase c).toNat = 21 + c.toNat + wordsFor c.toNat := by
  have e1 : (21 + c).toNat = 21 + c.toNat := by rw [toNat_addr (by simp) h]; rfl
  have e2 : (c + 63).toNat = c.toNat + 63 := by rw [UInt64.toNat_add]; simp; omega
  have e3 : ((c + 63) >>> (6 : UInt64)).toNat = wordsFor c.toNat := by
    rw [toNat_shift6, e2]; rfl
  have : wordsFor c.toNat ≤ 1024 := by unfold wordsFor; omega
  unfold batchBase
  rw [toNat_addr (by omega) (by omega), e1, e3]

theorem toNat_low16 (x : UInt64) : (x &&& 0xffff).toNat = x.toNat % 65536 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 16

theorem toNat_batchOf (w : UInt64) : ((w &&& 0xffff) + 1).toNat = w.toNat % 65536 + 1 := by
  rw [UInt64.toNat_add, toNat_low16]; simp; omega

/-- Takes up to `n` slots, and at most the pool's batch limit. -/
@[export cada_pool_take_many]
def takeMany (p : Pool) (n : UInt64) : Pool :=
  have hs := p.wf.index.size_gt
  let b := (p.mem.get 3 (by simp; omega) &&& 0xffff) + 1
  let k := if n < b then n else b
  if k ≠ 0 ∧ p.mem.get 4 (by simp; omega) = 0 then p.status 1
  else
    (issueMany p (batchBase (p.mem.get 2 (by simp; omega))) k 0
      (by
        have := p.wf.index.le
        rw [Mem.get_eq]
        exact toNat_batchBase this)
      (by
        have e : b.toNat = batch p.mem := by simp only [b, Mem.get_eq]; exact toNat_batchOf _
        simp only [k]
        split
        next h => have h' : n.toNat < b.toNat := h; omega
        next => omega)).status 0

/-! ## Giving back -/

/-- The word of a slot held under a handle's generation. -/
@[inline] def heldWord (h : UInt64) : UInt64 := (h >>> (16 : UInt64)) * 2 + 1

theorem toNat_heldWord (h : UInt64) : (heldWord h).toNat = h.toNat / 65536 * 2 + 1 := by
  have := h.toNat_lt
  have e : (h >>> (16 : UInt64)).toNat = h.toNat / 65536 := by simp [Nat.shiftRight_eq_div_pow]
  unfold heldWord
  rw [UInt64.toNat_add, UInt64.toNat_mul, e]; simp; omega

/-- The word of a slot after its holder, whose word was `s`, gave it back. Word 3 reads
as a handle with the last generation. -/
@[inline] def nextWord (s w3 : UInt64) : UInt64 :=
  if s = heldWord w3 then 0x2000000000000 else s + 1

/-- It is even, and its generation is at most the last, or it is the word of a retired
slot. -/
theorem toNat_nextWord {m : Mem} {s : UInt64}
    (hs : s.toNat ≤ 2 * lastGen m + 1 ∨ s.toNat = 2 ^ 49) (hl : s.toNat % 2 = 1) :
    ((nextWord s (m.read 3)).toNat ≤ 2 * lastGen m + 1 ∨ (nextWord s (m.read 3)).toNat = 2 ^ 49) ∧
      (nextWord s (m.read 3)).toNat =
        if s.toNat / 2 < lastGen m then s.toNat + 1 else 2 ^ 49 := by
  have hg := lastGen_lt m
  have e : s = heldWord (m.read 3) ↔ s.toNat = 2 * lastGen m + 1 := by
    rw [← UInt64.toNat_inj, toNat_heldWord]; unfold lastGen; omega
  have e1 : (s + 1).toNat = s.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  unfold nextWord
  by_cases h : s = heldWord (m.read 3)
  · have := e.mp h
    rw [ite_eq_left h, ite_eq_right (by omega)]
    exact ⟨.inr rfl, rfl⟩
  · have := mt e.mpr h
    rw [ite_eq_right h, ite_eq_left (by omega), e1]
    exact ⟨.inl (by omega), rfl⟩

/-- Gives back slot `i`, which is held. -/
@[inline] def giveBack (m : Mem) (h : Wf m) (i : UInt64) (hi : i.toNat < cap m) : Mem :=
  have ha := h.slot_addr hi
  let s := nextWord (m.get (21 + i) (by omega)) (m.get 3 (by simp; omega))
  have hb : (21 + i).toNat < m.size := by omega
  let m1 := m.set (21 + i) s hb
  if s = 0x2000000000000 then m1
  else
    raiseSlot m1 i ⟨_, _, h.index.frame (by simp [m1]) (fun x hx => by
      unfold InIndex at hx
      have hx' : x ≠ (21 + i).toNat := by omega
      simp only [m1, Mem.read_set, hx', ite_false]) (fun _ _ => rfl), hi⟩

/-- What `giveBack` leaves behind. -/
structure Returned (m m' : Mem) (i : Nat) : Prop where
  /-- Still a pool. -/
  wf : Wf m'
  /-- As large as before. -/
  size : m'.size = m.size
  /-- The slot's word moved on, and no other slot changed. -/
  slots : ∀ j < cap m, m'.read (21 + j) = if j = i then nextWord (m.read (21 + i)) (m.read 3) else m.read (21 + j)
  /-- Nothing else outside the bitmap changed. -/
  frame : ∀ x, (x < 4 ∨ batchAt m ≤ x) → m'.read x = m.read x

theorem giveBack_spec {m : Mem} (h : Wf m) (i : UInt64) (hi : i.toNat < cap m)
    (hl : (m.read (21 + i.toNat)).toNat % 2 = 1) :
    Returned m (giveBack m h i hi) i.toNat := by
  obtain ⟨ea, hin⟩ := h.slot_addr hi
  have hle := h.index.le
  have hs := h.slot _ hi
  have hg := lastGen_lt m
  obtain ⟨n1, n2⟩ := toNat_nextWord hs hl
  generalize hW : nextWord (m.read (21 + i.toNat)) (m.read 3) = W at n1 n2
  -- the memory after the slot's word is written
  have r1 : ∀ x, (m.set (21 + i) (W) (by omega)).read x =
      if x = 21 + i.toNat then W else m.read x := by
    intro x; rw [Mem.read_set, ea]
  have ix : Index (m.set (21 + i) (W) (by omega)) (cap m)
      (fun j => freeWord (m.read (21 + j))) :=
    h.index.frame (by simp) (fun x hx => by
      unfold InIndex at hx
      rw [r1, ite_eq_right (by omega)]) (fun _ _ => rfl)
  -- enough about any memory that differs from it in the bitmap alone
  have finish : ∀ m' : Mem,
      Updated (m.set (21 + i) (W) (by omega)) m' (cap m)
        (fun j => if j = i.toNat then freeWord (W)
          else freeWord (m.read (21 + j))) → Returned m m' i.toNat := by
    intro m' u
    have es : m'.size = m.size := by rw [u.size, Mem.size_set]
    have fr : ∀ x, (x < 4 ∨ batchAt m ≤ x) → m'.read x = m.read x := by
      intro x hx
      unfold batchAt at hx
      rw [u.frame _ (by omega) (by omega), r1, ite_eq_right (by omega)]
    have rs : ∀ j < cap m, m'.read (21 + j) =
        if j = i.toNat then W else m.read (21 + j) := by
      intro j hj
      rw [u.frame _ (by omega) (by omega), r1]
      by_cases e : j = i.toNat
      · rw [ite_eq_left (by omega), ite_eq_left e]
      · rw [ite_eq_right (by omega), ite_eq_right e]
    have ec : cap m' = cap m := by unfold cap; rw [fr 2 (.inl (by omega))]
    have eb : batch m' = batch m := by unfold batch; rw [fr 3 (.inl (by omega))]
    have eg : lastGen m' = lastGen m := by unfold lastGen; rw [fr 3 (.inl (by omega))]
    refine ⟨⟨?_, by rw [eb, ec]; exact h.batch_le, ?_, ?_⟩,
      es, by rw [hW]; exact rs, fr⟩
    · rw [ec]
      refine u.index.frame rfl (fun _ _ => rfl) (fun j hj => ?_)
      rw [rs j hj]; split <;> rfl
    · unfold batchAt; rw [eb, ec, es]; exact h.room
    · intro j hj
      rw [ec] at hj
      rw [rs j hj, eg]
      split
      · exact n1
      · exact h.slot j hj
  unfold giveBack
  simp only [Mem.get_eq, ea, UInt64.reduceToNat, hW]
  split
  next e =>
    refine finish _ ⟨ix.frame rfl (fun _ _ => rfl) (fun j hj => ?_), rfl, fun _ _ _ => rfl⟩
    by_cases e' : j = i.toNat
    · subst e'
      have e2 : W.toNat = 2 ^ 49 := by rw [e]; rfl
      simp only [ite_true, freeWord]
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]
    · simp [e']
  next e =>
    have u := raiseSlot_spec ix i hi
    refine finish _ ⟨u.index.frame rfl (fun _ _ => rfl) (fun j hj => ?_), u.size, u.frame⟩
    by_cases e' : j = i.toNat
    · subst e'
      have e2 : W.toNat ≠ 2 ^ 49 := fun h => e (UInt64.toNat_inj.mp h)
      simp only [ite_true, freeWord, decide_true, Bool.or_true, decide_eq_true_eq]
      split at n2 <;> omega
    · simp [e']

/-- Finds the slot a handle names. -/
@[export cada_pool_resolve]
def resolve (p : Pool) (h : UInt64) : Pool :=
  have hs := p.wf.index.size_gt
  let i := h &&& 0xffff
  if h1 : i < p.mem.get 2 (by simp; omega) then
    have hi : i.toNat < cap p.mem := by simpa [cap, UInt64.lt_iff_toNat_lt] using h1
    have ha := p.wf.slot_addr hi
    if p.mem.get (21 + i) (by omega) = heldWord h then (p.answer i).status 0
    else p.status 2
  else p.status 2

/-- Gives back the slot a handle names. -/
@[export cada_pool_release_handle]
def releaseHandle (p : Pool) (h : UInt64) : Pool :=
  have hs := p.wf.index.size_gt
  let i := h &&& 0xffff
  if h1 : i < p.mem.get 2 (by simp; omega) then
    have hi : i.toNat < cap p.mem := by simpa [cap, UInt64.lt_iff_toNat_lt] using h1
    have ha := p.wf.slot_addr hi
    if h2 : p.mem.get (21 + i) (by omega) = heldWord h then
      Pool.status ⟨giveBack p.mem p.wf i hi, (giveBack_spec p.wf i hi (by
        rw [Mem.get_eq, ha.1] at h2
        rw [h2, toNat_heldWord]; omega)).wf⟩ 0
    else p.status 2
  else p.status 2

end Cada.Core.Pool

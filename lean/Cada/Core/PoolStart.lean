-- SPDX-License-Identifier: MIT
import Cada.Core.Pool

/-!
# Slot pool: starting one

`poolWords` says how many words a pool needs and `start` writes a pool with
every slot free over whatever the memory held. The caller checks the first
before it makes the second call; `Storage` is that check, as a type.
-/

namespace Cada.Core.Pool

-- Lean would move the constant parts of `startMem` into its module initialiser,
-- which never runs in a linked core.
set_option compiler.extract_closed false

/-- Words a pool of `c` slots with batch limit `b` needs, or 0 if no such pool
can be: a pool has 1 to 65,536 slots and a batch is 1 slot up to all of them. -/
@[export cada_pool_words]
def poolWords (c b : UInt64) : UInt64 :=
  if c ≤ 65536 then if b ≤ c then if b = 0 then 0 else batchBase c + b else 0 else 0

theorem poolWords_ne_zero {c b : UInt64} :
    poolWords c b ≠ 0 ↔ c.toNat ≤ 65536 ∧ b.toNat ≤ c.toNat ∧ 0 < b.toNat := by
  unfold poolWords
  simp only [UInt64.le_iff_toNat_le, ne_eq, ← UInt64.toNat_inj, UInt64.reduceToNat]
  by_cases h1 : c.toNat ≤ 65536
  · by_cases h2 : b.toNat ≤ c.toNat
    · by_cases h3 : b.toNat = 0
      · simp [h3]
      · have e : (batchBase c + b).toNat = 22 + c.toNat + wordsFor c.toNat + b.toNat := by
          have : wordsFor c.toNat ≤ 1024 := by unfold wordsFor; omega
          rw [UInt64.toNat_add, toNat_batchBase h1]; omega
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, e]
        exact ⟨fun _ => ⟨h1, h2, by omega⟩, fun _ => by omega⟩
    · simp [h1, h2]
  · simp [h1]

theorem toNat_poolWords {c b : UInt64} (h : poolWords c b ≠ 0) :
    (poolWords c b).toNat = 22 + c.toNat + wordsFor c.toNat + b.toNat := by
  obtain ⟨h1, h2, h3⟩ := poolWords_ne_zero.mp h
  have h3' : b ≠ 0 := by rintro rfl; simp at h3
  have : wordsFor c.toNat ≤ 1024 := by unfold wordsFor; omega
  unfold poolWords
  rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr h1), ite_eq_left (UInt64.le_iff_toNat_le.mpr h2),
    ite_eq_right h3',
    UInt64.toNat_add, toNat_batchBase h1]
  omega

/-- Memory that holds a pool of `c` slots with batch limit `b`, and a range of
generations for it. -/
structure Storage (c b f l : UInt64) where
  /-- The memory, whatever it contains. -/
  mem : Mem
  /-- Such a pool can be. -/
  valid : poolWords c b ≠ 0
  /-- It fits. -/
  room : (poolWords c b).toNat ≤ mem.size
  /-- There is a generation from `f` to `l`, and each has 48 bits. -/
  range : f.toNat ≤ l.toNat ∧ l.toNat < 2 ^ 48

/-- Writes a bitmap whose first `n` bits are set to words `base + k` up to
`base + count`. -/
def fill (m : Mem) (base count n k : UInt64) (hb : base.toNat + count.toNat ≤ m.size)
    (hw : base.toNat + count.toNat < 2 ^ 64) : Mem :=
  if h : k < count then
    have hk : k.toNat < count.toNat := h
    fill (m.set (base + k) (ones n k) (by rw [UInt64.toNat_add]; omega)) base count n (k + 1)
      (by rw [Mem.size_set]; exact hb) hw
  else m
termination_by count.toNat - k.toNat
decreasing_by
  have := count.toNat_lt
  rw [UInt64.toNat_add]; simp; omega

theorem fill_spec (m : Mem) (base count n k : UInt64) (hb : base.toNat + count.toNat ≤ m.size)
    (hw : base.toNat + count.toNat < 2 ^ 64) :
    (fill m base count n k hb hw).size = m.size ∧
    ∀ x, (fill m base count n k hb hw).read x =
      if base.toNat + k.toNat ≤ x ∧ x < base.toNat + count.toNat
      then ones n (UInt64.ofNat (x - base.toNat)) else m.read x := by
  induction m, k, hb using fill.induct (base := base) (count := count) (n := n) (hw := hw) with
  | case1 m k hb h hk ih =>
    have e : (k + 1).toNat = k.toNat + 1 := by
      have := count.toNat_lt; rw [UInt64.toNat_add]; simp; omega
    have ea : (base + k).toNat = base.toNat + k.toNat := by rw [UInt64.toNat_add]; omega
    rw [fill, dite_eq_left h]
    refine ⟨by rw [ih.1, Mem.size_set], fun x => ?_⟩
    rw [ih.2 x, e, Mem.read_set, ea]
    by_cases h1 : x = base.toNat + k.toNat
    · subst h1
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
      simp
    · by_cases h2 : base.toNat + (k.toNat + 1) ≤ x ∧ x < base.toNat + count.toNat
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (by omega)]
  | case2 m k hb h =>
    have hk : ¬ k.toNat < count.toNat := h
    rw [fill, dite_eq_right h]
    exact ⟨rfl, fun x => by rw [ite_eq_right (by omega)]⟩

/-- Word 3 of a pool with batch limit `b` and last generation `l`. -/
@[inline] def limits (b l : UInt64) : UInt64 := (l <<< 16) + (b - 1)

theorem toNat_limits {b l : UInt64} (hb : 0 < b.toNat ∧ b.toNat ≤ 65536)
    (hl : l.toNat < 2 ^ 48) : (limits b l).toNat = l.toNat * 65536 + (b.toNat - 1) := by
  have e1 : (l <<< 16).toNat = l.toNat * 65536 := by simp [Nat.shiftLeft_eq]; omega
  have e2 : (b - 1).toNat = b.toNat - 1 := UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le]; exact hb.1)
  unfold limits
  rw [UInt64.toNat_add, e1, e2]; omega

/-- Writes `v` to words `base + k` up to `base + count`. -/
def fillWith (m : Mem) (base count v k : UInt64) (hb : base.toNat + count.toNat ≤ m.size)
    (hw : base.toNat + count.toNat < 2 ^ 64) : Mem :=
  if h : k < count then
    have hk : k.toNat < count.toNat := h
    fillWith (m.set (base + k) v (by rw [UInt64.toNat_add]; omega)) base count v (k + 1)
      (by rw [Mem.size_set]; exact hb) hw
  else m
termination_by count.toNat - k.toNat
decreasing_by
  have := count.toNat_lt
  rw [UInt64.toNat_add]; simp; omega

theorem fillWith_spec (m : Mem) (base count v k : UInt64) (hb : base.toNat + count.toNat ≤ m.size)
    (hw : base.toNat + count.toNat < 2 ^ 64) :
    (fillWith m base count v k hb hw).size = m.size ∧
    ∀ x, (fillWith m base count v k hb hw).read x =
      if base.toNat + k.toNat ≤ x ∧ x < base.toNat + count.toNat then v else m.read x := by
  induction m, k, hb using fillWith.induct (base := base) (count := count) (v := v) (hw := hw) with
  | case1 m k hb h hk ih =>
    have e : (k + 1).toNat = k.toNat + 1 := by
      have := count.toNat_lt; rw [UInt64.toNat_add]; simp; omega
    have ea : (base + k).toNat = base.toNat + k.toNat := by rw [UInt64.toNat_add]; omega
    rw [fillWith, dite_eq_left h]
    refine ⟨by rw [ih.1, Mem.size_set], fun x => ?_⟩
    rw [ih.2 x, e, Mem.read_set, ea]
    by_cases h1 : x = base.toNat + k.toNat
    · rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_left (by omega)]
    · by_cases h2 : base.toNat + (k.toNat + 1) ≤ x ∧ x < base.toNat + count.toNat
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (by omega)]
  | case2 m k hb h =>
    have hk : ¬ k.toNat < count.toNat := h
    rw [fillWith, dite_eq_right h]
    exact ⟨rfl, fun x => by rw [ite_eq_right (by omega)]⟩

/-- Writes the words of a pool named `n` with every slot free. -/
def startMem (c b f l n : UInt64) (s : Storage c b f l) : Mem :=
  have hv := poolWords_ne_zero.mp s.valid
  have hr := s.room
  have hw := toNat_poolWords s.valid
  have hl : ((c + 63) >>> (6 : UInt64)).toNat = wordsFor c.toNat := by
    rw [toNat_shift6, UInt64.toNat_add]; unfold wordsFor; simp; omega
  have hm : ((((c + 63) >>> (6 : UInt64)) + 63) >>> (6 : UInt64)).toNat =
      wordsFor (wordsFor c.toNat) := by
    rw [toNat_shift6, UInt64.toNat_add, hl]; unfold wordsFor; simp; omega
  have hc : (22 + c).toNat = 22 + c.toNat := by rw [toNat_addr (by simp) hv.1]; rfl
  let leaves := (c + 63) >>> (6 : UInt64)
  let m0 := s.mem.set 0 0 (by simp; omega)
  let m1 := m0.set 1 0 (by simp [m0]; omega)
  let m2 := m1.set 2 c (by simp [m1, m0]; omega)
  let m3 := (m2.set 3 (limits b l) (by simp [m2, m1, m0]; omega)).set 4 n
    (by simp [m2, m1, m0]; omega)
  have e3 : m3.size = s.mem.size := by simp [m3, m2, m1, m0]
  let m4 := m3.set 5 (ones ((leaves + 63) >>> (6 : UInt64)) 0) (by rw [e3]; simp; omega)
  have e4 : m4.size = s.mem.size := by simp only [m4, Mem.size_set, e3]
  have h5 : (6 : UInt64).toNat + (16 : UInt64).toNat ≤ m4.size := by rw [e4]; simp; omega
  let m5 := fill m4 6 16 leaves 0 h5 (by simp)
  have e5 : m5.size = s.mem.size := by simp only [m5, (fill_spec _ _ _ _ _ _ _).1, e4]
  let m6 := fillWith m5 22 c (f <<< 1) 0 (by rw [e5]; simp; omega) (by simp; omega)
  have e6 : m6.size = s.mem.size := by simp only [m6, (fillWith_spec _ _ _ _ _ _ _).1, e5]
  fill m6 (22 + c) leaves c 0 (by rw [e6]; simp only [leaves, hl, hc]; omega)
    (by simp only [leaves, hl, hc]; unfold wordsFor; omega)

/-- What `startMem` writes. -/
structure Started (c b f l n : UInt64) (m : Mem) : Prop where
  /-- It is a pool. -/
  wf : Wf m
  /-- Of `c` slots. -/
  cap : cap m = c.toNat
  /-- With batch limit `b`. -/
  batch : batch m = b.toNat
  /-- With last generation `l`. -/
  last : lastGen m = l.toNat
  /-- With name `n`. -/
  name : m.read 4 = n
  /-- Every slot is free, and its next holder gets generation `f`. -/
  slots : ∀ i < c.toNat, (m.read (22 + i)).toNat = 2 * f.toNat
  /-- The status is 0. -/
  status : m.read 0 = 0

theorem ones_ne_zero {n k : UInt64} (hk : k.toNat ≤ 65536) :
    ones n k ≠ 0 ↔ 64 * k.toNat < n.toNat := by
  rw [ne_zero_iff_bit]
  constructor
  · rintro ⟨b, hb, h⟩
    rw [bit_ones hk hb] at h
    have := of_decide_eq_true h
    omega
  · intro h
    exact ⟨0, by omega, by rw [bit_ones hk (by omega)]; simpa using h⟩

theorem startMem_spec {c b f l : UInt64} (n : UInt64) (s : Storage c b f l) :
    Started c b f l n (startMem c b f l n s) := by
  obtain ⟨v1, v2, v3⟩ := poolWords_ne_zero.mp s.valid
  have hr := s.room
  have hw := toNat_poolWords s.valid
  have hL : wordsFor c.toNat ≤ 1024 ∧ c.toNat ≤ 64 * wordsFor c.toNat ∧
      64 * wordsFor c.toNat < c.toNat + 64 := by unfold wordsFor; omega
  have hl : ((c + 63) >>> (6 : UInt64)).toNat = wordsFor c.toNat := by
    rw [toNat_shift6, UInt64.toNat_add]; unfold wordsFor; simp; omega
  have hm : ((((c + 63) >>> (6 : UInt64)) + 63) >>> (6 : UInt64)).toNat =
      wordsFor (wordsFor c.toNat) := by
    rw [toNat_shift6, UInt64.toNat_add, hl]; generalize wordsFor c.toNat = L at *
    unfold wordsFor; simp; omega
  have hM : ∀ k, k < wordsFor (wordsFor c.toNat) ↔ 64 * k < wordsFor c.toNat := by
    generalize wordsFor c.toNat = L at *; unfold wordsFor; omega
  have hc : (22 + c).toNat = 22 + c.toNat := by rw [toNat_addr (by simp) v1]; rfl
  have ofN : ∀ y ≤ 65536, (UInt64.ofNat y).toNat = y := by intro y hy; simp; omega
  -- every word of the result
  have r : ∀ x, (startMem c b f l n s).read x =
      if 22 + c.toNat ≤ x ∧ x < 22 + c.toNat + wordsFor c.toNat then
        ones c (UInt64.ofNat (x - (22 + c.toNat)))
      else if 22 ≤ x ∧ x < 22 + c.toNat then f <<< 1
      else if 6 ≤ x ∧ x < 22 then ones ((c + 63) >>> (6 : UInt64)) (UInt64.ofNat (x - 6))
      else if x = 5 then ones ((((c + 63) >>> (6 : UInt64)) + 63) >>> (6 : UInt64)) 0
      else if x = 4 then n else if x = 3 then limits b l else if x = 2 then c else if x = 1 then 0 else if x = 0 then 0
      else s.mem.read x := by
    intro x
    simp only [startMem, (fill_spec _ _ _ _ _ _ _).2, (fillWith_spec _ _ _ _ _ _ _).2, Mem.read_set, hc, hl, UInt64.reduceToNat,
      Nat.add_zero, Nat.reduceAdd]
  have es : (startMem c b f l n s).size = s.mem.size := by
    simp only [startMem, (fill_spec _ _ _ _ _ _ _).1, (fillWith_spec _ _ _ _ _ _ _).1, Mem.size_set]
  have r2 : (startMem c b f l n s).read 2 = c := by
    rw [r]; simp only [show ¬ (22 + c.toNat ≤ 2 ∧ 2 < 22 + c.toNat + wordsFor c.toNat) by omega,
      show ¬ (22 ≤ 2 ∧ 2 < 22 + c.toNat) by omega]; simp
  have r3 : (startMem c b f l n s).read 3 = limits b l := by
    rw [r]; simp only [show ¬ (22 + c.toNat ≤ 3 ∧ 3 < 22 + c.toNat + wordsFor c.toNat) by omega,
      show ¬ (22 ≤ 3 ∧ 3 < 22 + c.toNat) by omega]; simp
  have rn : (startMem c b f l n s).read 4 = n := by
    rw [r]; simp only [show ¬ (22 + c.toNat ≤ 4 ∧ 4 < 22 + c.toNat + wordsFor c.toNat) by omega,
      show ¬ (22 ≤ 4 ∧ 4 < 22 + c.toNat) by omega]; simp
  have r5 : (startMem c b f l n s).read 5 =
      ones ((((c + 63) >>> (6 : UInt64)) + 63) >>> (6 : UInt64)) 0 := by
    rw [r]; simp only [show ¬ (22 + c.toNat ≤ 5 ∧ 5 < 22 + c.toNat + wordsFor c.toNat) by omega,
      show ¬ (22 ≤ 5 ∧ 5 < 22 + c.toNat) by omega]; simp
  have r0 : (startMem c b f l n s).read 0 = 0 := by
    rw [r]; simp only [show ¬ (22 + c.toNat ≤ 0 ∧ 0 < 22 + c.toNat + wordsFor c.toNat) by omega,
      show ¬ (22 ≤ 0 ∧ 0 < 22 + c.toNat) by omega]; simp
  have rm : ∀ k < 16, (startMem c b f l n s).read (6 + k) =
      ones ((c + 63) >>> (6 : UInt64)) (UInt64.ofNat k) := by
    intro k hk
    rw [r, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  have rl : ∀ j < wordsFor c.toNat, (startMem c b f l n s).read (22 + c.toNat + j) =
      ones c (UInt64.ofNat j) := by
    intro j hj; rw [r, ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have rs : ∀ i < c.toNat, (startMem c b f l n s).read (22 + i) = f <<< 1 := by
    intro i hi
    rw [r, ite_eq_right (by omega), ite_eq_left (by omega)]
  have ec : cap (startMem c b f l n s) = c.toNat := by unfold cap; rw [r2]
  have eb : batch (startMem c b f l n s) = b.toNat := by
    unfold batch; rw [r3, toNat_limits ⟨v3, by omega⟩ s.range.2]; omega
  have eg : lastGen (startMem c b f l n s) = l.toNat := by
    unfold lastGen; rw [r3, toNat_limits ⟨v3, by omega⟩ s.range.2]; omega
  have ef : (f <<< 1).toNat = 2 * f.toNat := by
    have := s.range; simp [Nat.shiftLeft_eq]; omega
  have hr := s.range
  refine ⟨⟨?_, by omega, ?_, ?_⟩, ec, eb, eg, rn, fun i hi => by rw [rs i hi, ef], r0⟩
  · rw [ec]
    refine ⟨by omega, v1, by omega, by rw [r2], ?_, ?_, ?_⟩
    · intro j hj i hi
      rw [rl j hj, bit_ones (by rw [ofN _ (by omega)]; omega) hi, ofN _ (by omega)]
      by_cases h : 64 * j + i < c.toNat
      · rw [decide_eq_true h, rs _ h, freeWord, decide_eq_true ⟨by omega, by omega⟩]; rfl
      · simp [h]
    · intro k hk i hi
      rw [rm k hk, bit_ones (by rw [ofN _ (by omega)]; omega) hi, ofN _ (by omega), hl]
      by_cases h : 64 * k + i < wordsFor c.toNat
      · rw [rl _ h]
        have : ones c (UInt64.ofNat (64 * k + i)) ≠ 0 := by
          rw [ones_ne_zero (by rw [ofN _ (by omega)]; omega), ofN _ (by omega)]; omega
        rw [decide_eq_true h, decide_eq_true this]; rfl
      · simp [h]
    · intro k hk
      rw [r5, bit_ones (by simp) hk, hm]
      have := hM k
      by_cases h : k < 16
      · rw [rm k h]
        have e := ones_ne_zero (n := (c + 63) >>> (6 : UInt64)) (k := UInt64.ofNat k)
          (by rw [ofN _ (by omega)]; omega)
        rw [ofN _ (by omega), hl, ← this] at e
        simp [h, e]
      · simp [h]; omega
  · unfold batchAt; rw [ec, eb, es]; omega
  · intro i hi; unfold WordOk; rw [ec] at hi; rw [rs i hi, ef, eg]; omega

/-- Starts a pool with every slot free, whatever the memory held. The memory
must be at least `poolWords c b` words, and that must not be 0. The first holder of each
slot gets generation `f`, and the slot is retired after generation `l`: `f` is at most
`l`, which is below `2 ^ 48`. The pool's name is `n`, any word, and no call changes it. -/
@[export cada_pool_start]
def start (c b f l n : UInt64) (s : Storage c b f l) : Pool :=
  ⟨startMem c b f l n s, (startMem_spec n s).wf⟩

end Cada.Core.Pool

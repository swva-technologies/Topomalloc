-- SPDX-License-Identifier: MIT
import Cada.Core.Memory
import Cada.Core.Word

/-!
# The free-slot index

A bitmap with two summary levels, which finds the lowest free slot of up to
65,536 in three loads. A set leaf bit is a free slot; a set bit in the level
above is a word that is not 0. A pool of `cap` slots keeps it here:

| Words | Content |
|---|---|
| `2` | `cap` |
| `4` | the top word: which middle words are not 0 |
| `5 … 20` | the middle words: which leaf words are not 0 |
| `21 + cap …` | the leaf words, `⌈cap / 64⌉` of them: which slots are free |

`Index m cap free` says that the words at these places describe the set `free`.
-/

namespace Cada.Core

/-- Number of 64-bit words that hold `n` bits. -/
noncomputable def wordsFor (n : Nat) : Nat := (n + 63) / 64

/-- The index in `m` describes the free slots of a pool of `cap` slots. -/
structure Index (m : Mem) (cap : Nat) (free : Nat → Bool) : Prop where
  /-- There is a slot. -/
  pos : 0 < cap
  /-- An index is 16 bits. -/
  le : cap ≤ 65536
  /-- The index is inside the memory. -/
  room : 21 + cap + wordsFor cap ≤ m.size
  /-- The capacity is stored. -/
  stored : (m.read 2).toNat = cap
  /-- A leaf bit is set exactly for a free slot. -/
  leaf : ∀ j < wordsFor cap, ∀ b < 64,
    bit (m.read (21 + cap + j)) b = (decide (64 * j + b < cap) && free (64 * j + b))
  /-- A middle bit is set exactly for a leaf word that is not 0. -/
  mid : ∀ k < 16, ∀ b < 64, bit (m.read (5 + k)) b =
    (decide (64 * k + b < wordsFor cap) && decide (m.read (21 + cap + (64 * k + b)) ≠ 0))
  /-- A top bit is set exactly for a middle word that is not 0. -/
  top : ∀ k < 64, bit (m.read 4) k = (decide (k < 16) && decide (m.read (5 + k) ≠ 0))

/-- Word `x` belongs to the index. -/
def InIndex (cap x : Nat) : Prop :=
  x = 2 ∨ 4 ≤ x ∧ x < 21 ∨ 21 + cap ≤ x ∧ x < 21 + cap + wordsFor cap

theorem Index.words {m : Mem} {cap : Nat} {free : Nat → Bool} (h : Index m cap free) :
    0 < wordsFor cap ∧ wordsFor cap ≤ 1024 ∧ cap ≤ 64 * wordsFor cap := by
  have := h.pos; have := h.le; unfold wordsFor; omega

/-- Writes elsewhere leave the index as it was. -/
theorem Index.frame {m m' : Mem} {cap : Nat} {free free' : Nat → Bool} (h : Index m cap free)
    (hs : m'.size = m.size) (hr : ∀ x, InIndex cap x → m'.read x = m.read x)
    (hf : ∀ i < cap, free' i = free i) : Index m' cap free' := by
  refine ⟨h.pos, h.le, hs ▸ h.room, ?_, ?_, ?_, ?_⟩
  · rw [hr 2 (.inl rfl)]; exact h.stored
  · intro j hj b hb
    rw [hr _ (.inr (.inr ⟨by omega, by omega⟩)), h.leaf j hj b hb]
    by_cases hi : 64 * j + b < cap
    · rw [hf _ hi]
    · simp [hi]
  · intro k hk b hb
    rw [hr _ (.inr (.inl ⟨by omega, by omega⟩)), h.mid k hk b hb]
    by_cases hi : 64 * k + b < wordsFor cap
    · rw [hr _ (.inr (.inr ⟨by omega, by omega⟩))]
    · simp [hi]
  · intro k hk
    rw [hr 4 (.inr (.inl ⟨by omega, by omega⟩)), h.top k hk]
    by_cases hi : k < 16
    · rw [hr _ (.inr (.inl ⟨by omega, by omega⟩))]
    · simp [hi]

/-! ## Finding the lowest free slot -/

theorem toNat_join {j c : UInt64} (hj : j.toNat ≤ 1024) (hc : c.toNat < 64) :
    ((j <<< 6) + c).toNat = 64 * j.toNat + c.toNat := by
  rw [UInt64.toNat_add]; simp [Nat.shiftLeft_eq]; omega

theorem toNat_addr {base i : UInt64} (hb : base.toNat ≤ 65557) (hi : i.toNat ≤ 65536) :
    (base + i).toNat = base.toNat + i.toNat := by
  rw [UInt64.toNat_add]; omega

section Find

variable {m : Mem} {cap : Nat} {free : Nat → Bool} (h : Index m cap free)
include h

theorem Index.size_gt : 21 < m.size := by have := h.room; have := h.pos; omega

/-- The top word's lowest bit names a middle word that is not 0. -/
theorem Index.top_low (hne : m.read 4 ≠ 0) :
    (lowest (m.read 4)).toNat < 16 ∧ m.read (5 + (lowest (m.read 4)).toNat) ≠ 0 := by
  obtain ⟨h1, h2, _⟩ := lowest_spec hne
  rw [h.top _ h1] at h2
  simpa using h2

/-- A middle word's lowest bit names a leaf word that is not 0. -/
theorem Index.mid_low {k : Nat} (hk : k < 16) (hne : m.read (5 + k) ≠ 0) :
    64 * k + (lowest (m.read (5 + k))).toNat < wordsFor cap ∧
      m.read (21 + cap + (64 * k + (lowest (m.read (5 + k))).toNat)) ≠ 0 := by
  obtain ⟨h1, h2, _⟩ := lowest_spec hne
  rw [h.mid k hk _ h1] at h2
  simpa using h2

/-- A leaf word's lowest bit names a free slot. -/
theorem Index.leaf_low {j : Nat} (hj : j < wordsFor cap) (hne : m.read (21 + cap + j) ≠ 0) :
    64 * j + (lowest (m.read (21 + cap + j))).toNat < cap ∧
      free (64 * j + (lowest (m.read (21 + cap + j))).toNat) = true := by
  obtain ⟨h1, h2, _⟩ := lowest_spec hne
  rw [h.leaf j hj _ h1] at h2
  simpa using h2

theorem Index.leaf_ne {i : Nat} (hi : i < cap) (hf : free i = true) :
    m.read (21 + cap + i / 64) ≠ 0 := by
  refine ne_zero_iff_bit.mpr ⟨i % 64, by omega, ?_⟩
  rw [h.leaf _ (by unfold wordsFor; omega) _ (by omega), show 64 * (i / 64) + i % 64 = i by omega]
  simp [hi, hf]

theorem Index.mid_ne {j : Nat} (hj : j < wordsFor cap) (hne : m.read (21 + cap + j) ≠ 0) :
    m.read (5 + j / 64) ≠ 0 := by
  have := h.words
  refine ne_zero_iff_bit.mpr ⟨j % 64, by omega, ?_⟩
  rw [h.mid _ (by omega) _ (by omega), show 64 * (j / 64) + j % 64 = j by omega]
  simp [hj, hne]

theorem Index.top_ne {k : Nat} (hk : k < 16) (hne : m.read (5 + k) ≠ 0) : m.read 4 ≠ 0 := by
  refine ne_zero_iff_bit.mpr ⟨k, by omega, ?_⟩
  rw [h.top _ (by omega)]
  simp [hk, hne]

/-- The top word is 0 exactly when no slot is free. -/
theorem Index.empty_iff : m.read 4 = 0 ↔ ∀ i < cap, free i = false := by
  have hw := h.words
  constructor
  · intro h0 i hi
    cases hf : free i with
    | false => rfl
    | true =>
      exact absurd h0 (h.top_ne (by omega)
        (h.mid_ne (by omega) (h.leaf_ne hi hf)))
  · intro ha
    refine Decidable.byContradiction fun hne => ?_
    obtain ⟨a1, a2⟩ := h.top_low hne
    obtain ⟨b1, b2⟩ := h.mid_low a1 a2
    obtain ⟨c1, c2⟩ := h.leaf_low b1 b2
    simp [ha _ c1] at c2

end Find

/-- The memory holds an index of some capacity. The compiled functions ask for this
form, so that they take no capacity: one that only a specification reads would
otherwise be an argument of theirs. -/
def Indexed (m : Mem) : Prop := ∃ cap free, Index m cap free

/-- The memory holds an index that has slot `i`. -/
def HasSlot (m : Mem) (i : UInt64) : Prop := ∃ cap free, Index m cap free ∧ i.toNat < cap

/-- The words `findWord` reads are inside the memory. -/
theorem Indexed.find_room {m : Mem} (h : Indexed m) (hne : m.read 4 ≠ 0) :
    (5 + lowest (m.read 4)).toNat < m.size := by
  obtain ⟨cap, free, h⟩ := h
  have hs := h.size_gt
  have := (h.top_low hne).1
  rw [toNat_addr (by simp) (by omega)]; simp; omega

/-- The lowest leaf word that is not 0. When the first middle word is not 0, the answer is
one of its 64, and the top word is not needed: that is every call in a pool of at most
4,096 slots. -/
@[inline] def findWord (m : Mem) (h : Indexed m) (hne : m.read 4 ≠ 0) : UInt64 :=
  have hs : 21 < m.size := h.elim fun _ h => h.elim fun _ h => h.size_gt
  have hr := h.find_room hne
  let first := m.get 5 (by simp; omega)
  if first ≠ 0 then lowest first
  else
    let k := lowest (m.get 4 (by simp; omega))
    (k <<< 6) + lowest (m.get (5 + k) (by simpa [k] using hr))

/-- `findWord` returns a word that is not 0, and no slot of a lower word is free. -/
theorem findWord_spec {m : Mem} {cap : Nat} {free : Nat → Bool} (h : Index m cap free)
    (hne : m.read 4 ≠ 0) :
    (findWord m ⟨cap, free, h⟩ hne).toNat < wordsFor cap ∧
      m.read (21 + cap + (findWord m ⟨cap, free, h⟩ hne).toNat) ≠ 0 ∧
      ∀ i < cap, i / 64 < (findWord m ⟨cap, free, h⟩ hne).toNat → free i = false := by
  have hw := h.words
  have hle := h.le
  -- it is enough to find the lowest middle word that is not 0
  have key : ∀ k < 16, m.read (5 + k) ≠ 0 → (∀ k' < k, m.read (5 + k') = 0) →
      (findWord m ⟨cap, free, h⟩ hne).toNat = 64 * k + (lowest (m.read (5 + k))).toNat →
      (findWord m ⟨cap, free, h⟩ hne).toNat < wordsFor cap ∧
        m.read (21 + cap + (findWord m ⟨cap, free, h⟩ hne).toNat) ≠ 0 ∧
        ∀ i < cap, i / 64 < (findWord m ⟨cap, free, h⟩ hne).toNat → free i = false := by
    intro k hk h1 h2 e
    obtain ⟨b0, -, b3⟩ := lowest_spec h1
    obtain ⟨b1, b2⟩ := h.mid_low hk h1
    rw [e]
    refine ⟨b1, b2, fun i hi hlt => ?_⟩
    cases hf : free i with
    | false => rfl
    | true =>
      exfalso
      have hj : i / 64 < wordsFor cap := by unfold wordsFor; omega
      have l1 := h.leaf_ne hi hf
      have l2 := h.mid_ne hj l1
      by_cases c : i / 64 / 64 < k
      · exact l2 (h2 _ c)
      · have u := h.mid k hk (i / 64 % 64) (by omega)
        rw [show 64 * k + i / 64 % 64 = i / 64 by omega, b3 _ (by omega)] at u
        simp [hj, l1] at u
  by_cases h5 : m.read 5 = 0
  · obtain ⟨a1, a2⟩ := h.top_low hne
    obtain ⟨-, -, a3⟩ := lowest_spec hne
    have b0 := (lowest_spec a2).1
    have ek : (5 + lowest (m.read 4)).toNat = 5 + (lowest (m.read 4)).toNat :=
      toNat_addr (by simp) (by omega)
    refine key _ a1 a2 (fun k' hk' => ?_) ?_
    · have := h.top k' (by omega)
      rw [a3 _ hk'] at this
      simpa [show k' < 16 by omega] using this.symm
    · unfold findWord
      simp only [Mem.get_eq, UInt64.reduceToNat, h5, ne_eq, not_true_eq_false, ite_false, ek]
      exact toNat_join (by omega) b0
  · refine key 0 (by omega) h5 (fun _ hk => absurd hk (Nat.not_lt_zero _)) ?_
    unfold findWord
    simp only [Mem.get_eq, UInt64.reduceToNat]
    rw [ite_eq_left h5]; simp

end Cada.Core

-- SPDX-License-Identifier: MIT
import Cada.Core.Memory
import Cada.Core.Word
import Cada.Spec.Pool

/-!
# Region heap: the slots of one slab

A slab's slots are bits of consecutive words, 1 for free. Slot `i` is bit `i % 64`
of word `i / 64`. Bits past the last slot are 0, so a word that is not 0 always has
a free slot. The heap's pools are plain: no slot has a generation.
-/

namespace Cada.Core.Heap

open Cada.Pool (Slot State)

/-- The words from `b` on, `w` of them, hold the plain pool `p`. -/
structure Slots (m : Mem) (b w : Nat) (p : State) : Prop where
  /-- In memory. -/
  size : b + w ≤ m.size
  /-- In the range of a word. -/
  word : b + w < 2 ^ 64
  /-- Slot numbers are small. -/
  few : w ≤ 1024
  /-- Every slot has a bit. -/
  room : p.slots.length ≤ 64 * w
  /-- No slot has a generation. -/
  plain : ∀ x ∈ p.slots, x = .free 0 ∨ x = .live 0
  /-- A bit is set exactly for a free slot. -/
  bits : ∀ i < 64 * w, bit (m.read (b + i / 64)) (i % 64) = decide (p.slots[i]? = some (.free 0))

theorem Slots.frame {m m' : Mem} {b w : Nat} {p : State} (h : Slots m b w p)
    (hs : m'.size = m.size) (hr : ∀ q, b ≤ q → q < b + w → m'.read q = m.read q) :
    Slots m' b w p :=
  ⟨hs ▸ h.size, h.word, h.few, h.room, h.plain, fun i hi => by
    rw [hr _ (by omega) (by omega)]; exact h.bits i hi⟩

/-- The first free slot at or after word `j`, or `64 * w` if there is none. -/
def firstSlot (m : Mem) (b w j : UInt64) (h : b.toNat + w.toNat ≤ m.size)
    (h' : b.toNat + w.toNat < 2 ^ 64) : UInt64 :=
  if hj : j < w then
    have hj' : j.toNat < w.toNat := hj
    let x := m.get (b + j) (by rw [UInt64.toNat_add]; omega)
    if x = 0 then firstSlot m b w (j + 1) h h' else (j <<< 6) + lowest x
  else w <<< 6
termination_by w.toNat - j.toNat
decreasing_by rw [UInt64.toNat_add]; simp; omega

theorem toNat_shl6 {j : UInt64} (h : j.toNat ≤ 1024) : (j <<< 6).toNat = 64 * j.toNat := by
  simp [Nat.shiftLeft_eq]; omega

theorem firstSlot_spec {m : Mem} {b w : UInt64} {p : State} (hp : Slots m b.toNat w.toNat p)
    (j : UInt64) (hb : ∀ i : Nat, i < 64 * j.toNat → p.slots[i]? ≠ some (.free 0)) :
    let r := (firstSlot m b w j hp.size hp.word).toNat
    (r = 64 * w.toNat ∧ ∀ i : Nat, p.slots[i]? ≠ some (.free 0)) ∨
      (r < 64 * w.toNat ∧ p.slots[r]? = some (.free 0) ∧
        ∀ i : Nat, i < r → p.slots[i]? ≠ some (.free 0)) := by
  have hw := hp.few; have hs := hp.word
  induction j using firstSlot.induct (m := m) (b := b) (w := w) (h := hp.size) (h' := hp.word) with
  | case1 j hj hj' x hx ih =>
    have e : (j + 1).toNat = j.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have ea : (b + j).toNat = b.toNat + j.toNat := by rw [UInt64.toNat_add]; omega
    rw [firstSlot, dite_eq_left hj]
    simp only
    rw [ite_eq_left hx]
    refine ih fun i hi => ?_
    rw [e] at hi
    rcases Nat.lt_or_ge i (64 * j.toNat) with h1 | h1
    · exact hb i h1
    · have h2 := hp.bits i (by omega)
      have hx : m.read (b.toNat + j.toNat) = 0 := by rw [← ea]; simpa [x] using hx
      rw [show i / 64 = j.toNat by omega, hx] at h2
      simpa [bit] using h2
  | case2 j hj hj' x hx =>
    have ea : (b + j).toNat = b.toNat + j.toNat := by rw [UInt64.toNat_add]; omega
    have ex : x = m.read (b.toNat + j.toNat) := by simp [x, ea]
    rw [firstSlot, dite_eq_left hj]
    simp only
    rw [ite_eq_right hx]
    obtain ⟨l1, l2, l3⟩ := lowest_spec hx
    have er : ((j <<< 6) + lowest x).toNat = 64 * j.toNat + (lowest x).toNat := by
      rw [UInt64.toNat_add, toNat_shl6 (by omega)]; omega
    have key : ∀ k < 64, bit x k = decide (p.slots[64 * j.toNat + k]? = some (.free 0)) := by
      intro k hk
      have := hp.bits (64 * j.toNat + k) (by omega)
      rwa [show (64 * j.toNat + k) / 64 = j.toNat by omega,
        show (64 * j.toNat + k) % 64 = k by omega, ← ex] at this
    refine .inr ?_
    show (_ + lowest x).toNat < _ ∧ _
    rw [er]
    refine ⟨by omega, by simpa [key _ l1] using l2, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (64 * j.toNat) with h1 | h1
    · exact hb i h1
    · have := l3 (i - 64 * j.toNat) (by omega)
      rw [key _ (by omega), show 64 * j.toNat + (i - 64 * j.toNat) = i by omega] at this
      simpa using this
  | case3 j hj =>
    have hj' : ¬ j.toNat < w.toNat := hj
    rw [firstSlot, dite_eq_right hj]
    refine .inl ⟨toNat_shl6 hw, fun i hi => ?_⟩
    have hl := (List.getElem?_eq_some_iff.mp hi).1
    have := hp.room
    exact hb i (by omega) hi

/-- The word that holds slot `i`'s bit. -/
theorem slotWord {b w i : UInt64} (h : b.toNat + w.toNat < 2 ^ 64) (hi : i.toNat < 64 * w.toNat) :
    (b + (i >>> 6)).toNat = b.toNat + i.toNat / 64 ∧ (i &&& 63).toNat = i.toNat % 64 := by
  have e : (i >>> 6).toNat = i.toNat / 64 := by simp [Nat.shiftRight_eq_div_pow]
  refine ⟨by rw [UInt64.toNat_add, e]; omega, ?_⟩
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod i.toNat 6

/-- Slot `i` is free. -/
@[inline] def slotFree (m : Mem) (b i : UInt64) (h : (b + (i >>> 6)).toNat < m.size) : Bool :=
  (m.get (b + (i >>> 6)) h >>> (i &&& 63)) &&& 1 ≠ 0

/-- Makes a free slot live, or a live one free. -/
@[inline] def flipSlot (m : Mem) (b i : UInt64) (h : (b + (i >>> 6)).toNat < m.size) : Mem :=
  m.set (b + (i >>> 6)) (m.get (b + (i >>> 6)) h ^^^ single (i &&& 63)) h

theorem flipSlot_spec {m : Mem} {b w i : UInt64} {p : State} (hp : Slots m b.toNat w.toNat p)
    (hi : i.toNat < p.slots.length) (h : (b + (i >>> 6)).toNat < m.size) {x : Slot}
    (hx : (p.slots[i.toNat]? = some (.free 0) ∧ x = .live 0) ∨
      (p.slots[i.toNat]? = some (.live 0) ∧ x = .free 0)) :
    Slots (flipSlot m b i h) b.toNat w.toNat { p with slots := p.slots.set i.toNat x } := by
  have hr := hp.room
  obtain ⟨e1, e2⟩ := slotWord hp.word (i := i) (by omega)
  refine ⟨by simpa [flipSlot] using hp.size, hp.word, hp.few, by simpa using hr, ?_, ?_⟩
  · intro y hy
    rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact hp.plain y hy
    · rcases hx with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .inr rfl
      · exact .inl rfl
  · intro k hk
    have hb := hp.bits k hk
    simp only [flipSlot, Mem.read_set, Mem.get_eq, e1]
    by_cases hw : b.toNat + k / 64 = b.toNat + i.toNat / 64
    · rw [ite_eq_left hw, ← hw]
      have hf : bit (m.read (b.toNat + k / 64) ^^^ single (i &&& 63)) (k % 64) =
          (bit (m.read (b.toNat + k / 64)) (k % 64) ^^ decide ((i &&& 63).toNat = k % 64)) := by
        rw [← bit_single (by rw [e2]; omega)]
        simp [bit, UInt64.toNat_xor, Nat.testBit_xor]
      rw [hf, hb, e2]
      by_cases hki : k = i.toNat
      · subst hki
        rw [List.getElem?_set_self hi]
        rcases hx with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp [h1]
      · rw [List.getElem?_set_ne (by omega), decide_eq_false (p := _ = k % 64) (by omega)]
        simp
    · rw [ite_eq_right hw, hb, List.getElem?_set_ne (by omega)]

/-- Makes `n` slots, all free: writes words `j` to `w`. -/
def freshSlots (m : Mem) (b w n j : UInt64) (h : b.toNat + w.toNat ≤ m.size)
    (h' : b.toNat + w.toNat < 2 ^ 64) : Mem :=
  if hj : j < w then
    have hj' : j.toNat < w.toNat := hj
    have e : (b + j).toNat < m.size := by rw [UInt64.toNat_add]; omega
    freshSlots (m.set (b + j) (ones n j) e) b w n (j + 1) (by simpa using h) h'
  else m
termination_by w.toNat - j.toNat
decreasing_by rw [UInt64.toNat_add]; simp; omega

theorem freshSlots_read (m : Mem) (b w n j : UInt64) (h : b.toNat + w.toNat ≤ m.size)
    (h' : b.toNat + w.toNat < 2 ^ 64) :
    (freshSlots m b w n j h h').size = m.size ∧ ∀ q, (freshSlots m b w n j h h').read q =
      if b.toNat + j.toNat ≤ q ∧ q < b.toNat + w.toNat
      then ones n (.ofNat (q - b.toNat)) else m.read q := by
  induction m, j, h using freshSlots.induct (b := b) (w := w) (n := n) (h' := h') with
  | case1 m j h hj hj' e ih =>
    have e1 : (j + 1).toNat = j.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have e2 : (b + j).toNat = b.toNat + j.toNat := by rw [UInt64.toNat_add]; omega
    rw [freshSlots, dite_eq_left hj]
    refine ⟨by rw [ih.1]; simp, fun q => ?_⟩
    rw [ih.2 q, e1, Mem.read_set, e2]
    by_cases hq : q = b.toNat + j.toNat
    · subst hq
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
      congr 1
      exact UInt64.toNat_inj.mp (by simp)
    · rw [ite_eq_right hq]
      by_cases hc : b.toNat + (j.toNat + 1) ≤ q ∧ q < b.toNat + w.toNat
      · rw [ite_eq_left hc, ite_eq_left (by omega)]
      · rw [ite_eq_right hc, ite_eq_right (by omega)]
  | case2 m j h hj =>
    have hj' : ¬ j.toNat < w.toNat := hj
    rw [freshSlots, dite_eq_right hj]
    exact ⟨rfl, fun q => by rw [ite_eq_right (by omega)]⟩

theorem freshSlots_spec (m : Mem) (b w n : UInt64) (h : b.toNat + w.toNat ≤ m.size)
    (h' : b.toNat + w.toNat < 2 ^ 64) (hw : w.toNat ≤ 1024) (hn : n.toNat ≤ 64 * w.toNat) :
    Slots (freshSlots m b w n 0 h h') b.toNat w.toNat ⟨.plain, .replicate n.toNat (.free 0)⟩ := by
  obtain ⟨hs, hr⟩ := freshSlots_read m b w n 0 h h'
  refine ⟨hs ▸ h, h', hw, by simpa using hn, ?_, ?_⟩
  · intro x hx; exact .inl (List.eq_of_mem_replicate hx)
  · intro i hi
    have e : (UInt64.ofNat (i / 64)).toNat = i / 64 := by simp; omega
    rw [hr, ite_eq_left (by simp; omega), show b.toNat + i / 64 - b.toNat = i / 64 by omega,
      bit_ones (by omega) (by omega), e]
    rw [decide_eq_decide, List.getElem?_replicate]
    constructor
    · intro h; rw [ite_eq_left (by omega)]
    · intro h
      by_cases hc : i < n.toNat
      · omega
      · rw [ite_eq_right hc] at h; cases h

end Cada.Core.Heap

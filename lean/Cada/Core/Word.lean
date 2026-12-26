-- SPDX-License-Identifier: MIT
/-!
# Bits of a machine word

`lowest` finds the lowest set bit. It asks the processor and checks the answer,
so the compiler's built-in is not trusted: `guess` is opaque to every proof, and
a wrong guess costs only time.
-/

namespace Cada.Core

/-- Bit `b` of a word. -/
noncomputable def bit (x : UInt64) (b : Nat) : Bool := x.toNat.testBit b

/-- The processor's count of trailing zeros. Nothing is known about its answer. This
form of the built-in has a defined result for 0 as well, so the C is defined on every
word. -/
@[extern c inline "((uint64_t)__builtin_ctzg((uint64_t)#1, 64))"]
opaque guess (x : UInt64) : UInt64

/-- One step of a binary search: skips the `w` bits from `c` on if they are all 0.
`mask` has the low `w` bits set. -/
@[inline] def skip (x c w mask : UInt64) : UInt64 :=
  if (x >>> c) &&& mask = 0 then c + w else c

/-- The lowest set bit by binary search, without the processor's help. It is
written without a loop so that a core that never needs it saves no registers for
a call to it. -/
@[inline] def search (x : UInt64) : UInt64 :=
  let c := skip x 0 32 0xffffffff
  let c := skip x c 16 0xffff
  let c := skip x c 8 0xff
  let c := skip x c 4 0xf
  let c := skip x c 2 0x3
  skip x c 1 0x1

/-- The lowest set bit of a word that is not 0. -/
@[inline] def lowest (x : UInt64) : UInt64 :=
  let c := guess x &&& 63
  -- Bit `c` is the lowest exactly when shifting it to the top leaves it alone.
  if x <<< (63 - c) = 0x8000000000000000 then c else search x

/-- A word with bit `c` alone. -/
@[inline] def single (c : UInt64) : UInt64 := 1 <<< c

/-- Word `k` of a bitmap whose first `n` bits are set. -/
@[inline] def ones (n k : UInt64) : UInt64 :=
  if (k <<< 6) + 64 ≤ n then 0xffffffffffffffff
  else if k <<< 6 < n then single (n - (k <<< 6)) - 1
  else 0

/-! ## What they compute -/

theorem ne_zero_iff_bit {x : UInt64} : x ≠ 0 ↔ ∃ b < 64, bit x b = true := by
  constructor
  · intro h
    have h' : x.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
    obtain ⟨b, hb⟩ := Nat.exists_testBit_of_ne_zero h'
    refine ⟨b, ?_, hb⟩
    rcases Nat.lt_or_ge b 64 with h1 | h1
    · exact h1
    · have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt
        (Nat.pow_le_pow_right (by decide) h1))
      simp [this] at hb
  · rintro ⟨b, _, hb⟩ rfl
    simp [bit] at hb

theorem toNat_single {c : UInt64} (hc : c.toNat < 64) : (single c).toNat = 2 ^ c.toNat := by
  have : 2 ^ c.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hc
  simp [single, Nat.mod_eq_of_lt hc, Nat.shiftLeft_eq]
  omega

theorem toNat_single_sub_one {c : UInt64} (hc : c.toNat < 64) :
    (single c - 1).toNat = 2 ^ c.toNat - 1 := by
  have h1 := toNat_single hc
  have h2 := Nat.two_pow_pos c.toNat
  rw [UInt64.toNat_sub_of_le]
  · simp [h1]
  · simp [UInt64.le_iff_toNat_le, h1]; omega

/-- The lowest set bit of `x` is one of the `w` from `c` on. -/
def Within (x : UInt64) (c w : Nat) : Prop :=
  c + w ≤ 64 ∧ (∀ b < c, bit x b = false) ∧ ∃ b, c ≤ b ∧ b < c + w ∧ bit x b = true

theorem Within.skip {x c w mask : UInt64} (h : Within x c.toNat (2 * w.toNat)) (hw : 0 < w.toNat)
    (hm : mask.toNat = 2 ^ w.toNat - 1) : Within x (skip x c w mask).toNat w.toNat := by
  obtain ⟨h1, h2, b, h3, h4, h5⟩ := h
  have hc : (x >>> c).toNat = x.toNat / 2 ^ c.toNat := by
    rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  -- bit `i` of the tested part
  have part : ∀ i, ((x >>> c) &&& mask).toNat.testBit i =
      (bit x (c.toNat + i) && decide (i < w.toNat)) := by
    intro i
    rw [UInt64.toNat_and, Nat.testBit_and, hc, Nat.testBit_div_two_pow, hm,
      Nat.testBit_two_pow_sub_one, bit, Nat.add_comm]
  unfold Core.skip
  split
  next z =>
    have clear : ∀ i < w.toNat, bit x (c.toNat + i) = false := by
      intro i hi
      have := part i
      rw [z] at this
      simpa [hi] using this.symm
    have e : (c + w).toNat = c.toNat + w.toNat := by rw [UInt64.toNat_add]; omega
    rw [e]
    refine ⟨by omega, fun i hi => ?_, b, ?_, by omega, h5⟩
    · rcases Nat.lt_or_ge i c.toNat with hlt | hge
      · exact h2 i hlt
      · have := clear (i - c.toNat) (by omega)
        rwa [Nat.add_sub_cancel' hge] at this
    · refine Nat.le_of_not_lt fun hlt => ?_
      have := clear (b - c.toNat) (by omega)
      rw [Nat.add_sub_cancel' h3, h5] at this
      cases this
  next z =>
    have hne : ((x >>> c) &&& mask).toNat ≠ 0 := fun e => z (UInt64.toNat_inj.mp e)
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    rw [part, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact ⟨by omega, h2, _, Nat.le_add_right _ i, by omega, hi.1⟩

theorem search_spec {x : UInt64} (hx : x ≠ 0) :
    (search x).toNat < 64 ∧ bit x (search x).toNat = true ∧
      ∀ b < (search x).toNat, bit x b = false := by
  obtain ⟨b, h1, h2⟩ := ne_zero_iff_bit.mp hx
  have h0 : Within x (0 : UInt64).toNat (2 * (32 : UInt64).toNat) :=
    ⟨by decide, fun b hb => absurd hb (Nat.not_lt_zero b), b, Nat.zero_le b, h1, h2⟩
  have h := ((((((h0.skip (mask := 0xffffffff) (by decide) (by decide)).skip (w := 16)
    (mask := 0xffff) (by decide) (by decide)).skip (w := 8) (mask := 0xff) (by decide)
    (by decide)).skip (w := 4) (mask := 0xf) (by decide) (by decide)).skip (w := 2)
    (mask := 0x3) (by decide) (by decide)).skip (w := 1) (mask := 0x1) (by decide) (by decide))
  have h' : Within x (search x).toNat 1 := h
  obtain ⟨p, q, i, r1, r2, r3⟩ := h'
  obtain rfl : i = (search x).toNat := by omega
  exact ⟨by omega, r3, q⟩

/-- The check that `lowest` makes on a guess. -/
theorem lowest_of_shift {x c : UInt64} (hc : c.toNat < 64)
    (h : x <<< (63 - c) = 0x8000000000000000) :
    bit x c.toNat = true ∧ ∀ b < c.toNat, bit x b = false := by
  have e : (63 - c).toNat = 63 - c.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; rfl
  have h' := congrArg UInt64.toNat h
  rw [UInt64.toNat_shiftLeft, e, Nat.mod_eq_of_lt (show 63 - c.toNat < 64 by omega)] at h'
  have t : ∀ b ≤ c.toNat, bit x b = decide (b = c.toNat) := by
    intro b hb
    have := congrArg (fun n => n.testBit (b + (63 - c.toNat))) h'
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft] at this
    rw [show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl, Nat.testBit_two_pow,
      decide_eq_true (show b + (63 - c.toNat) < 64 by omega),
      decide_eq_true (show b + (63 - c.toNat) ≥ 63 - c.toNat by omega), Nat.add_sub_cancel] at this
    simp only [Bool.true_and] at this
    rw [bit, this]
    exact decide_eq_decide.mpr (by omega)
  exact ⟨by simp [t c.toNat (Nat.le_refl _)], fun b hb => by
    rw [t b (by omega)]; exact decide_eq_false (by omega)⟩

/-- `lowest` finds the lowest set bit, whatever the processor answered. -/
theorem lowest_spec {x : UInt64} (hx : x ≠ 0) :
    (lowest x).toNat < 64 ∧ bit x (lowest x).toNat = true ∧
      ∀ b < (lowest x).toNat, bit x b = false := by
  unfold lowest
  have hc : (guess x &&& 63).toNat < 64 := by
    rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  generalize guess x &&& 63 = c at hc
  simp only
  split
  next h => exact ⟨hc, lowest_of_shift hc h⟩
  next => exact search_spec hx

theorem bit_single {c : UInt64} (hc : c.toNat < 64) (b : Nat) :
    bit (single c) b = decide (c.toNat = b) := by
  simp [bit, toNat_single hc, Nat.testBit_two_pow]

/-- Clearing a set bit. -/
theorem bit_xor_single {x c : UInt64} (hc : c.toNat < 64) (hx : bit x c.toNat = true) (b : Nat) :
    bit (x ^^^ single c) b = (bit x b && !decide (b = c.toNat)) := by
  have h := bit_single hc b
  simp only [bit] at h hx ⊢
  rw [UInt64.toNat_xor, Nat.testBit_xor, h]
  by_cases e : b = c.toNat
  · subst e; simp [hx]
  · simp [e, Ne.symm e]

/-- `x` without its lowest set bit. -/
@[inline] def dropLowest (x : UInt64) : UInt64 := x &&& (x - 1)

theorem bit_dropLowest {x : UInt64} (hx : x ≠ 0) (b : Nat) :
    bit (dropLowest x) b = (bit x b && !decide (b = (lowest x).toNat)) := by
  obtain ⟨-, h2, h3⟩ := lowest_spec hx
  generalize (lowest x).toNat = c at h2 h3
  -- `x` is `2 ^ c * (2 * q + 1)`
  have hp := Nat.two_pow_pos c
  have low : x.toNat % 2 ^ c = 0 := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < c
    · have := h3 i hi; unfold bit at this; simp [this]
    · simp [hi]
  have odd : x.toNat / 2 ^ c % 2 = 1 := by
    have : bit x c = true := h2
    unfold bit at this
    rw [Nat.testBit_eq_decide_div_mod_eq] at this
    exact of_decide_eq_true this
  have e1 : x.toNat = 2 ^ (c + 1) * (x.toNat / 2 ^ c / 2) + 2 ^ c := by
    have h := Nat.div_add_mod x.toNat (2 ^ c)
    rw [low, Nat.add_zero] at h
    have h' := Nat.div_add_mod (x.toNat / 2 ^ c) 2
    rw [odd] at h'
    conv => lhs; rw [← h, ← h']
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  have e2 : (x - 1).toNat = 2 ^ (c + 1) * (x.toNat / 2 ^ c / 2) + (2 ^ c - 1) := by
    have : 1 ≤ x.toNat := by omega
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simpa using this)]
    simp only [UInt64.reduceToNat]; omega
  have p1 : 2 ^ c < 2 ^ (c + 1) := by rw [Nat.pow_succ]; omega
  have t1 : bit x b = if b < c + 1 then (2 ^ c).testBit b
      else (x.toNat / 2 ^ c / 2).testBit (b - (c + 1)) := by
    unfold bit
    conv => lhs; rw [e1]
    exact Nat.testBit_two_pow_mul_add _ p1 _
  have t2 : bit (x - 1) b = if b < c + 1 then (2 ^ c - 1).testBit b
      else (x.toNat / 2 ^ c / 2).testBit (b - (c + 1)) := by
    unfold bit
    rw [e2]
    exact Nat.testBit_two_pow_mul_add _ (by omega) _
  have t : bit (dropLowest x) b = (bit x b && bit (x - 1) b) := by
    simp [dropLowest, bit, UInt64.toNat_and, Nat.testBit_and]
  rw [t, t1, t2]
  by_cases hb : b < c + 1
  · simp only [hb, ite_true, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases e : b = c
    · subst e; simp
    · simp [e, Ne.symm e]
  · simp only [hb, ite_false, Bool.and_self]
    simp [show ¬ b = c by omega]

/-- Setting a bit. -/
theorem bit_or_single {x c : UInt64} (hc : c.toNat < 64) (b : Nat) :
    bit (x ||| single c) b = (bit x b || decide (b = c.toNat)) := by
  have h := bit_single hc b
  simp only [bit] at h ⊢
  rw [UInt64.toNat_or, Nat.testBit_or, h]
  simp [eq_comm]

theorem bit_ones {n k : UInt64} (hk : k.toNat ≤ 65536) {b : Nat}
    (hb : b < 64) : bit (ones n k) b = decide (64 * k.toNat + b < n.toNat) := by
  have e : (k <<< 6).toNat = 64 * k.toNat := by
    simp [Nat.shiftLeft_eq]; omega
  have e' : ((k <<< 6) + 64).toNat = 64 * k.toNat + 64 := by
    rw [UInt64.toNat_add, e]; simp; omega
  unfold ones
  split
  next h =>
    rw [UInt64.le_iff_toNat_le, e'] at h
    have : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := by decide
    simp only [bit, this, Nat.testBit_two_pow_sub_one]
    simp [hb]; omega
  next h =>
    rw [UInt64.le_iff_toNat_le, e'] at h
    split
    next h2 =>
      rw [UInt64.lt_iff_toNat_lt, e] at h2
      have e3 : (n - k <<< 6).toNat = n.toNat - 64 * k.toNat := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; omega), e]
      simp only [bit]
      rw [toNat_single_sub_one (by omega), Nat.testBit_two_pow_sub_one, e3]
      congr 1; simp; omega
    next h2 =>
      rw [UInt64.lt_iff_toNat_lt, e] at h2
      simp [bit]; omega

end Cada.Core

-- SPDX-License-Identifier: MIT
import Cada.Core.Pool

/-!
# Slot pool: giving everything back

`releaseAll` passes over the slots once and gives back each that is held, as
`cada_pool_release_handle` gives back one. The generations go on, so this is how a
pool starts again without reviving old handles.
-/

namespace Cada.Core.Pool

theorem toNat_odd (w : UInt64) : w &&& 1 ≠ 0 ↔ w.toNat % 2 = 1 := by
  rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and]
  show ¬ w.toNat &&& 1 = 0 ↔ _
  rw [Nat.and_one_is_mod]; omega

/-- Gives back the held slots from `i` on. The pool has `c`. -/
def endFrom (p : Pool) (c i : UInt64) (hc : c.toNat = cap p.mem) : Pool :=
  if h : i < c then
    have hi : i.toNat < cap p.mem := by rw [← hc]; exact h
    have ha := p.wf.slot_addr hi
    if h1 : p.mem.get (22 + i) (by omega) &&& 1 ≠ 0 then
      have r := giveBack_spec p.wf i hi (by
        have := (toNat_odd _).mp h1; rwa [Mem.get_eq, ha.1] at this)
      endFrom ⟨giveBack p.mem p.wf i hi, r.wf⟩ c (i + 1) (by
        rw [hc]; unfold cap; rw [r.frame 2 (.inl (by omega))])
    else endFrom p c (i + 1) hc
  else p
termination_by c.toNat - i.toNat
decreasing_by
  all_goals
    have := c.toNat_lt
    rw [UInt64.toNat_add]; simp; omega

/-- What `endFrom` leaves behind. -/
structure Ended (m m' : Mem) (i : Nat) : Prop where
  /-- Each held slot's word moved on, and no other slot changed. -/
  slots : ∀ j < cap m, m'.read (22 + j) =
    if i ≤ j ∧ (m.read (22 + j)).toNat % 2 = 1 then nextWord (m.read (22 + j)) (m.read 3)
      else m.read (22 + j)
  /-- Nothing else outside the bitmap changed. -/
  frame : ∀ x, (x < 5 ∨ batchAt m ≤ x) → m'.read x = m.read x

theorem endFrom_spec (p : Pool) (c i : UInt64) (hc : c.toNat = cap p.mem) :
    Ended p.mem (endFrom p c i hc).mem i.toNat := by
  induction p, i, hc using endFrom.induct (c := c) with
  | case1 p i hc h hi ha h1 r ih =>
    have e1 : (i + 1).toNat = i.toNat + 1 := by
      have := c.toNat_lt; rw [UInt64.toNat_add]; simp; omega
    have odd : (p.mem.read (22 + i.toNat)).toNat % 2 = 1 := by
      have := (toNat_odd _).mp h1; rwa [Mem.get_eq, ha.1] at this
    have ec : cap (giveBack p.mem p.wf i hi) = cap p.mem := by
      unfold cap; rw [r.frame 2 (.inl (by omega))]
    have eb : batchAt (giveBack p.mem p.wf i hi) = batchAt p.mem := by unfold batchAt; rw [ec]
    have e3 : (giveBack p.mem p.wf i hi).read 3 = p.mem.read 3 := r.frame 3 (.inl (by omega))
    rw [endFrom, dite_eq_left h, dite_eq_left h1]
    refine ⟨fun j hj => ?_, fun x hx => ?_⟩
    · rw [ih.slots j (by rw [ec]; exact hj), r.slots j hj, e1, e3]
      by_cases e : j = i.toNat
      · subst e
        rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left ⟨Nat.le_refl _, odd⟩]
      · rw [ite_eq_right e]
        by_cases o : (p.mem.read (22 + j)).toNat % 2 = 1
        · by_cases l : i.toNat ≤ j
          · rw [ite_eq_left ⟨by omega, o⟩, ite_eq_left ⟨l, o⟩]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ih.frame x (by rw [eb]; exact hx), r.frame x hx]
  | case2 p i hc h hi ha h1 ih =>
    have e1 : (i + 1).toNat = i.toNat + 1 := by
      have := c.toNat_lt; rw [UInt64.toNat_add]; simp; omega
    have even : ¬ (p.mem.read (22 + i.toNat)).toNat % 2 = 1 := by
      intro o; apply h1; rw [toNat_odd, Mem.get_eq, ha.1]; exact o
    rw [endFrom, dite_eq_left h, dite_eq_right h1]
    refine ⟨fun j hj => ?_, ih.frame⟩
    rw [ih.slots j hj, e1]
    by_cases e : j = i.toNat
    · subst e; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · by_cases l : i.toNat ≤ j
      · by_cases o : (p.mem.read (22 + j)).toNat % 2 = 1
        · rw [ite_eq_left ⟨by omega, o⟩, ite_eq_left ⟨l, o⟩]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | case3 p i hc h =>
    have h' : ¬ i.toNat < c.toNat := h
    rw [endFrom, dite_eq_right h]
    exact ⟨fun j hj => by rw [ite_eq_right (by omega)], fun _ _ => rfl⟩

/-- Gives back every held slot. It is never refused. -/
@[export cada_pool_release_all]
def releaseAll (p : Pool) : Pool :=
  have hs := p.wf.index.size_gt
  let c := p.mem.get 2 (by simp; omega)
  (endFrom p c 0 (by simp [c, cap])).status 0

end Cada.Core.Pool

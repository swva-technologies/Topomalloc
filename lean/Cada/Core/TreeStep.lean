-- SPDX-License-Identifier: MIT
import Cada.Core.TreeMerge
import Cada.Theorems.Cheapest

/-!
# Block tree: the next step towards one block

`stepAt` goes straight to the node of the block it is given. If there is one, the block is
free, or its first merge is the next step. If there is none, the nearest node above it is a
leaf, and if that is free it has to be split. It changes nothing but the answer words.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree State)

/-- Goes up from node `j`, which is none, to the leaf around it. Answers with the split of
that leaf, or refuses if somebody holds it. -/
def climb (m : Mem) (hs : 4 ≤ m.size) (a j k l x mn : UInt64) (h : Room m a.toNat l.toNat)
    (hj : InTree j.toNat k.toNat l.toNat) : Mem :=
  if hk : k < l then
    have hu := hj.up hk
    have hj' : InTree (j >>> (1 : UInt64)).toNat (k + 1).toNat l.toNat := by
      rw [hu.1, hu.2.1]; exact hu.2.2
    let w := m.get (a + (j >>> (1 : UInt64))) (by have := h.addr rfl rfl hj'.lt; omega)
    if w = 0 then climb m hs a (j >>> (1 : UInt64)) (k + 1) l x mn h hj'
    else if tag w = 1 then
      answer m hs 1 (nodeOffset x l (j >>> (1 : UInt64)) (k + 1) mn) (k + 1 + mn)
    else status m hs 4
  else status m hs 4
termination_by l.toNat - k.toNat
decreasing_by
  have : k.toNat < l.toNat := hk
  rw [hu.1]; omega

/-- The next step towards the block of order `ord` at `off`, whose node would be `j`. -/
@[inline] def stepNode (m : Mem) (hs : 4 ≤ m.size) (a j k l x mn off ord : UInt64)
    (h : Room m a.toNat l.toNat) (hj : InTree j.toNat k.toNat l.toNat) : Mem :=
  let w := m.get (a + j) (by have := h.addr rfl rfl hj.lt; omega)
  if w = 0 then climb m hs a j k l x mn h hj
  else if tag w = 1 then answer m hs 0 off ord
  else if test w (31 + k) = true then mergeDown m hs a j k l off mn h hj
  else status m hs 4

/-- The next step towards the block of order `ord` at `off`, in root `r`, which contains the
offset. -/
@[inline] def stepIn (m : Mem) (h : Wf m) (r : UInt64) (hr : r.toNat < count m) (off ord : UInt64)
    (hc : Contains m r.toNat off.toNat) : Mem :=
  have ha := h.row hr
  have hs : 4 ≤ m.size := by omega
  have hm := h.room _ hr
  let x := m.get (row r) (by omega)
  let l := m.get (row r + 1) (by omega)
  let a := m.get (row r + 2) (by omega)
  let mn := m.get 4 (by simp; omega)
  if h1 : mn ≤ ord ∧ ord - mn ≤ l then
    let k := ord - mn
    let q := (off - x) >>> ord
    if q <<< ord = off - x then
      let j := single (l - k) + q
      have el : l.toNat = levelOf m r.toNat := by simp only [l, Mem.get_eq, ha.2.1]; rfl
      have ea : a.toNat = baseOf m r.toNat := by simp only [a, Mem.get_eq, ha.2.2.1]; rfl
      have hr1 : Room m a.toNat l.toNat := by rw [ea, el]; exact hm
      have hj : InTree j.toNat k.toNat l.toNat := by
        rw [el]
        simp only [j, k, q, l, mn, x, Mem.get_eq, ha.1, ha.2.1, UInt64.reduceToNat] at h1 ⊢
        exact h.inTree hr hc h1
      stepNode m hs a j k l x mn off ord hr1 hj
    else status m hs 4
  else status m hs 4

/-- The leaf above a node that is none. -/
theorem climb_spec {m : Mem} {x' : Nat} {t : Tree} (hs : 4 ≤ m.size) (a j k l x mn : UInt64)
    (h : Room m a.toNat l.toNat) (hj : InTree j.toNat k.toNat l.toNat)
    (hx : x.toNat = x') (hm : Holds m a.toNat 1 l.toNat t) (ho : l.toNat + mn.toNat ≤ 63)
    (hb : x' + 2 ^ (l.toNat + mn.toNat) ≤ 2 ^ 64) (h0 : m.read (a.toNat + j.toNat) = 0)
    (hi : j.toNat / 2 ^ (l.toNat - k.toNat) = 1) :
    ∃ d j' k' y s c, k' = k.toNat + d ∧ 0 < d ∧ j' = j.toNat / 2 ^ d ∧
      Focus mn.toNat 1 l.toNat x' t j' k' y s c ∧
      ((s = .free ∧ ∃ y₁ o₁ : UInt64, climb m hs a j k l x mn h hj = answer m hs 1 y₁ o₁ ∧
          y₁.toNat = y ∧ o₁.toNat = k' + mn.toNat) ∨
        s = .live ∧ climb m hs a j k l x mn h hj = status m hs 4) := by
  have hl := h.level
  -- the first word above that is not 0 is a leaf
  have leaf : ∀ (j k : UInt64) (hj : InTree j.toNat k.toNat l.toNat) (hk : k < l),
      m.read (a.toNat + j.toNat) = 0 → j.toNat / 2 ^ (l.toNat - k.toNat) = 1 →
      m.read (a + (j >>> (1 : UInt64))).toNat ≠ 0 →
      ∃ y s c, Focus mn.toNat 1 l.toNat x' t (j.toNat / 2) (k.toNat + 1) y s c ∧
        (s = .free ∨ s = .live) ∧ m.read (a + (j >>> (1 : UInt64))).toNat =
          nodeWord (k.toNat + 1) s ∧
        (nodeOffset x l (j >>> (1 : UInt64)) (k + 1) mn).toNat = y ∧
        (k + 1 + mn).toNat = k.toNat + 1 + mn.toNat := by
    intro j k hj hk h0 hi hw
    have hk' : k.toNat < l.toNat := hk
    have hu := hj.up hk
    have hj' : InTree (j >>> (1 : UInt64)).toNat (k + 1).toNat l.toNat := by
      rw [hu.1, hu.2.1]; exact hu.2.2
    have hh := h.addr (A := a) (J := j >>> (1 : UInt64)) rfl rfl hj'.lt
    rw [hh.1, hu.2.1] at hw ⊢
    have hi' : j.toNat / 2 / 2 ^ (l.toNat - (k.toNat + 1)) = 1 := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ',
        show (l.toNat - (k.toNat + 1)).succ = l.toNat - k.toNat by omega]
      exact hi
    obtain ⟨y, s, c, hf⟩ := Focus.of_word (m₀ := mn.toNat) (x := x') (k := k.toNat + 1) t hm
      hk' hi' hw
    have hh' := hf.holds hm
    refine ⟨y, s, c, hf, ?_, hh'.top, ?_⟩
    · cases s with
      | free => exact .inl rfl
      | live => exact .inr rfl
      | node u v =>
        obtain ⟨-, -, hu', hv'⟩ := hh'
        rcases Nat.mod_two_eq_zero_or_one j.toNat with e | e
        · have := hu'.top
          rw [show 2 * (j.toNat / 2) = j.toNat by omega, h0] at this
          exact absurd this.symm (nodeWord_ne_zero (by omega) u)
        · have := hv'.top
          rw [show 2 * (j.toNat / 2) + 1 = j.toNat by omega, h0] at this
          exact absurd this.symm (nodeWord_ne_zero (by omega) v)
    · obtain ⟨n, g1, g2, g3⟩ := hf.place
      have hr := hf.range
      have := Nat.two_pow_pos (k.toNat + 1 + mn.toNat)
      have hp : 2 ^ (l.toNat - (k.toNat + 1)) * 2 ^ (k.toNat + 1 + mn.toNat) =
          2 ^ (l.toNat + mn.toNat) := by rw [← Nat.pow_add]; congr 1; omega
      have := nodeOffset_eq (x := x) (l := l) (j := j >>> (1 : UInt64)) (k := k + 1) (mn := mn)
        (y := y) hl ho (by rw [hu.1]; exact hk') (by rw [hu.1, hu.2.1]; omega)
        (by rw [hu.1, hu.2.1, g2, g3, hx, Nat.one_mul, Nat.add_mul, hp]; omega) (by omega)
      rw [hu.1] at this; exact this
  induction j, k, hj using climb.induct (m := m) (a := a) (l := l) (h := h) with
  | case1 j k hj hk hu hj' w hw ih =>
    have hk' : k.toNat < l.toNat := hk
    have hh := h.addr (A := a) (J := j >>> (1 : UInt64)) rfl rfl hj'.lt
    have hi' : (j >>> (1 : UInt64)).toNat / 2 ^ (l.toNat - (k + 1).toNat) = 1 := by
      rw [hu.2.1, hu.1, Nat.div_div_eq_div_mul, ← Nat.pow_succ',
        show (l.toNat - (k.toNat + 1)).succ = l.toNat - k.toNat by omega]
      exact hi
    obtain ⟨d, j', k', y, s, c, e1, e2, e3, e4, e5⟩ := ih
      (by simp only [w, Mem.get_eq, hh.1] at hw; exact hw) hi'
    refine ⟨d + 1, j', k', y, s, c, by rw [e1, hu.1]; omega, by omega, ?_, e4, ?_⟩
    · rw [e3, hu.2.1, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    · rw [climb, dite_eq_left hk]
      exact (ite_eq_left hw).symm ▸ e5
  | case2 j k hj hk hu hj' w hw ht =>
    have hk' : k.toNat < l.toNat := hk
    obtain ⟨y, s, c, e1, e2, e3, e4, e5⟩ := leaf j k hj hk h0 hi (by simpa [w] using hw)
    refine ⟨1, _, _, y, s, c, rfl, by decide, rfl, e1, .inl ⟨?_, _, _, ?_, e4, e5⟩⟩
    · rcases e2 with rfl | rfl
      · rfl
      · simp only [w, Mem.get_eq, e3, tag_eq (show k.toNat + 1 ≤ 30 by omega)] at ht
        simp [treeTag] at ht
    · rw [climb, dite_eq_left hk]
      exact (ite_eq_right hw).symm ▸ (ite_eq_left ht).symm ▸ rfl
  | case3 j k hj hk hu hj' w hw ht =>
    have hk' : k.toNat < l.toNat := hk
    obtain ⟨y, s, c, e1, e2, e3, -⟩ := leaf j k hj hk h0 hi (by simpa [w] using hw)
    refine ⟨1, _, _, y, s, c, rfl, by decide, rfl, e1, .inr ⟨?_, ?_⟩⟩
    · rcases e2 with rfl | rfl
      · simp only [w, Mem.get_eq, e3, tag_eq (show k.toNat + 1 ≤ 30 by omega)] at ht
        simp [treeTag] at ht
      · rfl
    · rw [climb, dite_eq_left hk]
      exact (ite_eq_right hw).symm ▸ (ite_eq_right ht).symm ▸ rfl
  | case4 j k hj hk =>
    have hk' : ¬ k.toNat < l.toNat := hk
    rw [show l.toNat - k.toNat = 0 by omega, Nat.pow_zero, Nat.div_one] at hi
    rw [hi, hm.top] at h0
    exact absurd h0 (nodeWord_ne_zero hl t)

/-- Going to a block from the top of the tree is going to it from any node around it. -/
theorem Focus.around {m₀ : Nat} {b : Block} {i l x t j k y s c} (h : Focus m₀ i l x t j k y s c)
    (h1 : y ≤ b.offset) (h2 : b.offset < y + 2 ^ (k + m₀)) (ho : b.order ≤ k + m₀) :
    t.around b x (l + m₀) = s.around b y (k + m₀) := by
  induction h with
  | here => rfl
  | @lower i l x a j k y s c b' h ih =>
    have := h.level; have := h.range
    rw [Tree.around_lower (by omega) (by rw [show l + 1 + m₀ - 1 = l + m₀ by omega]; omega),
      show l + 1 + m₀ - 1 = l + m₀ by omega]
    exact ih h1 h2 ho
  | @upper i l x b' j k y s c a h ih =>
    have := h.level; have := h.range
    rw [Tree.around_upper (by omega) (by rw [show l + 1 + m₀ - 1 = l + m₀ by omega]; omega),
      show l + 1 + m₀ - 1 = l + m₀ by omega]
    exact ih h1 h2 ho

/-- What `stepIn` answers, from the block around the one it is given. -/
def Stepped (m m' : Mem) (hs : 4 ≤ m.size) (b : Block) : Block × Tree → Prop
  | (a, s) =>
    (s = .free ∧ ∃ k y o : UInt64, m' = answer m hs k y o ∧ a = ⟨y.toNat, o.toNat⟩ ∧
      k = if a.order = b.order then 0 else 1) ∨
    (s ≠ .free ∧ s.isFree = true ∧ ∃ y o : UInt64, m' = answer m hs 2 y o ∧
      s.firstMerge a.offset a.order = some ⟨y.toNat, o.toNat⟩) ∨
    (s.isFree = false ∧ m' = status m hs 4)

/-- From the number of the node where a block would be, the answer is the step that the block
around it calls for. -/
theorem stepNode_spec {m : Mem} {t : Tree} {b : Block} {n : Nat} (hs : 4 ≤ m.size)
    (a j k l x mn off ord : UInt64) (R : Room m a.toNat l.toNat)
    (J : InTree j.toNat k.toNat l.toNat) (hh : Holds m a.toNat 1 l.toNat t)
    (ho : l.toNat + mn.toNat ≤ 63) (hbl : x.toNat + 2 ^ (l.toNat + mn.toNat) ≤ 2 ^ 64)
    (hb : b = ⟨off.toNat, ord.toNat⟩) (h1a : mn.toNat ≤ ord.toNat)
    (hk' : ord.toNat - mn.toNat ≤ l.toNat) (ek : k.toNat = ord.toNat - mn.toNat)
    (ej : j.toNat = 2 ^ (l.toNat - (ord.toNat - mn.toNat)) + n)
    (hn : n < 2 ^ (l.toNat - (ord.toNat - mn.toNat)))
    (hy : off.toNat = x.toNat + n * 2 ^ ord.toNat) :
    Stepped m (stepNode m hs a j k l x mn off ord R J) hs b
      (t.around b x.toNat (l.toNat + mn.toNat)) := by
  subst hb
  have hl30 := R.level
  rw [← ek] at ej hn hk'
  have hin : off.toNat + 2 ^ ord.toNat ≤ x.toNat + 2 ^ (l.toNat + mn.toNat) := by
    have := Nat.mul_le_mul_right (2 ^ ord.toNat) (Nat.succ_le_of_lt hn)
    rw [Nat.succ_mul, ← Nat.pow_add, show l.toNat - k.toNat + ord.toNat = l.toNat + mn.toNat
      by omega] at this
    omega
  have hj1 : j.toNat / 2 ^ (l.toNat - k.toNat) = 1 := by
    rw [ej, Nat.add_div_left _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hn]
  have hword := (R.addr (A := a) rfl rfl J.lt).1
  unfold stepNode
  simp only [Mem.get_eq, hword]
  split
  next h0 =>
    -- no node there: a leaf is above it
    obtain ⟨d, j', k', y, s, c, e1, e2, e3, e4, e5⟩ := climb_spec hs a j k l x mn
      R J rfl hh ho hbl h0 hj1
    have hlev := e4.level
    have e1' : k' = k.toNat + d := e1
    obtain ⟨n', g1, g2, g3⟩ := e4.place
    have hn' : n' = n / 2 ^ d := by
      have : 2 ^ (l.toNat - k.toNat) =
          2 ^ d * 2 ^ (l.toNat - k') := by rw [← Nat.pow_add]; congr 1; omega
      rw [e3, ej, this, Nat.mul_add_div (Nat.two_pow_pos _)] at g2
      omega
    have ek' : k' + mn.toNat = d + ord.toNat := by clear e5; omega
    have hp : 2 ^ (k' + mn.toNat) = 2 ^ d * 2 ^ ord.toNat := by rw [ek', Nat.pow_add]
    have g4 : n / 2 ^ d * 2 ^ (k' + mn.toNat) ≤ n * 2 ^ ord.toNat := by
      rw [hp, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
    have g5 : n * 2 ^ ord.toNat < n / 2 ^ d * 2 ^ (k' + mn.toNat) + 2 ^ (k' + mn.toNat) := by
      rw [← Nat.succ_mul, hp, ← Nat.mul_assoc]
      refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.two_pow_pos _)
      have := Nat.div_add_mod n (2 ^ d); have := Nat.mod_lt n (Nat.two_pow_pos d)
      rw [Nat.succ_mul, Nat.mul_comm]; omega
    rw [hn'] at g3
    rw [e4.around (b := ⟨off.toNat, ord.toNat⟩) (by simp only; omega) (by simp only; omega)
      (by simp only; omega)]
    rcases e5 with ⟨rfl, y₁, o₁, i1, i2, i3⟩ | ⟨rfl, i1⟩
    · rw [Tree.around_free]
      refine .inl ⟨rfl, 1, y₁, o₁, i1, by rw [i2, i3], ?_⟩
      rw [ite_eq_right (by simp only; omega)]
    · rw [Tree.around_live]
      exact .inr (.inr ⟨rfl, i1⟩)
  next h0 =>
    have hw : m.read (a.toNat + j.toNat) ≠ 0 := h0
    obtain ⟨y, s, c, hf⟩ := Focus.of_word (m₀ := mn.toNat) (x := x.toNat)
      (k := k.toNat) _ hh hk' hj1 hw
    obtain ⟨n', _, g2, g3⟩ := hf.place
    obtain rfl : n' = n := by omega
    have ho' : k.toNat + mn.toNat = ord.toNat := by omega
    rw [ho'] at g3
    have hy : y = off.toNat := by omega
    have hs' := hf.holds hh
    have h30 : k.toNat ≤ 30 := by omega
    rw [hf.around (b := ⟨off.toNat, ord.toNat⟩) (by simp only; omega)
      (by simp only [hy]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
      (by simp only; omega), Tree.around_order _ (by simp only; omega), hy, ho']
    have ht := hs'.top
    have e31 : (31 + k).toNat = 31 + k.toNat := by rw [UInt64.toNat_add]; simp; omega
    have hreg := (bit_nodeWord s h30 hs'.fits _ h30).2
    rw [hasRegion_top hs'.fits] at hreg
    rw [ht, test_eq (by omega), e31, hreg]
    split
    next h3 =>
      rw [tag_eq h30] at h3
      have : s = .free := by cases s <;> simp [treeTag] at h3 ⊢
      exact .inl ⟨this, 0, off, ord, rfl, rfl, by rw [ite_eq_left rfl]⟩
    next h3 =>
      rw [tag_eq h30] at h3
      have hnf : s ≠ .free := by rintro rfl; exact h3 rfl
      split
      next h4 =>
        have h5 : treeTag s = 3 := by
          cases s with
          | free => exact absurd rfl hnf
          | live => simp [Tree.isFree] at h4
          | node u v => rfl
        obtain ⟨y₁, o₁, i1, i2⟩ := mergeDown_spec hs a j k l off mn R J hs' h4 h5
          (by omega) (by rw [ho']; omega)
        rw [ho'] at i2
        exact .inr (.inl ⟨hnf, h4, y₁, o₁, i1, i2⟩)
      next h4 => exact .inr (.inr ⟨by simpa using h4, rfl⟩)

/-- In the root that contains the offset, either the block is no block of the tree and is
refused, or the answer is the step the block around it calls for. -/
theorem stepIn_spec {m : Mem} (h : Wf m) (r : UInt64) (hr : r.toNat < count m)
    (off ord : UInt64) (hc : Contains m r.toNat off.toNat) :
    have hs : 4 ≤ m.size := by have := h.table; omega
    let b : Block := ⟨off.toNat, ord.toNat⟩
    (¬ (minOf m ≤ ord.toNat ∧ ord.toNat ≤ levelOf m r.toNat + minOf m ∧ b.Aligned) ∧
        stepIn m h r hr off ord hc = status m hs 4) ∨
      (minOf m ≤ ord.toNat ∧ b.Aligned ∧ b.Inside (rootOf m r.toNat) ∧
        Stepped m (stepIn m h r hr off ord hc) hs b
          ((treeOf m r.toNat).around b (offsetOf m r.toNat) (levelOf m r.toNat + minOf m))) := by
  intro hs b
  have ha := h.row hr
  have ho := h.order _ hr
  have hm := h.room _ hr
  have hh := h.holds _ hr
  have hd := h.dvd hr
  have hbl := h.below hr
  have en : (m.read 4).toNat = minOf m := rfl
  have el : (m.read (7 + 3 * r.toNat)).toNat = levelOf m r.toNat := rfl
  have ea : (m.read (8 + 3 * r.toNat)).toNat = baseOf m r.toNat := rfl
  have ex : (m.read (6 + 3 * r.toNat)).toNat = offsetOf m r.toNat := rfl
  have hxo : m.read (6 + 3 * r.toNat) ≤ off := hc.1
  have hoff := hc.1
  unfold stepIn
  simp only [Mem.get_eq, ha.1, ha.2.1, ha.2.2.1, UInt64.reduceToNat]
  split
  next h1 =>
    have h1a : minOf m ≤ ord.toNat := h1.1
    obtain ⟨ek, eq, hn, ej⟩ := h.nodeOf hr hc h1
    have hk : ord.toNat - minOf m ≤ levelOf m r.toNat := by rw [← ek]; exact h1.2
    have hdo : 2 ^ ord.toNat ∣ offsetOf m r.toNat :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd
    have hsh : (((off - m.read (6 + 3 * r.toNat)) >>> ord) <<< ord).toNat =
        (off.toNat - offsetOf m r.toNat) / 2 ^ ord.toNat * 2 ^ ord.toNat := by
      rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show ord.toNat < 64 by omega), eq,
        Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..)
        (Nat.lt_of_le_of_lt (Nat.sub_le ..) off.toNat_lt))
    split
    next h2 =>
      have h2' := congrArg UInt64.toNat h2
      rw [hsh, toNat_sub hxo, ex] at h2'
      generalize (off.toNat - offsetOf m r.toNat) / 2 ^ ord.toNat = n at h2' eq hn ej
      have hal : b.Aligned := by
        refine Nat.mod_eq_zero_of_dvd ?_
        show 2 ^ ord.toNat ∣ off.toNat
        rw [show off.toNat = offsetOf m r.toNat + n * 2 ^ ord.toNat by omega]
        exact Nat.dvd_add hdo (Nat.dvd_mul_left ..)
      have hpw : 2 ^ (levelOf m r.toNat - (ord.toNat - minOf m)) * 2 ^ ord.toNat =
          2 ^ (levelOf m r.toNat + minOf m) := by rw [← Nat.pow_add]; congr 1; omega
      have hin : off.toNat + 2 ^ ord.toNat ≤
          offsetOf m r.toNat + 2 ^ (levelOf m r.toNat + minOf m) := by
        have := Nat.mul_le_mul_right (2 ^ ord.toNat) (Nat.succ_le_of_lt hn)
        rw [Nat.succ_mul, hpw] at this; omega
      refine .inr ⟨h1a, hal, ⟨hoff, hin⟩, ?_⟩
      have := stepNode_spec (b := b) hs (m.read (8 + 3 * r.toNat))
        (single (m.read (7 + 3 * r.toNat) - (ord - m.read 4)) +
          (off - m.read (6 + 3 * r.toNat)) >>> ord) (ord - m.read 4) (m.read (7 + 3 * r.toNat))
        (m.read (6 + 3 * r.toNat)) (m.read 4) off ord (by rw [ea, el]; exact hm)
        (h.inTree hr hc h1) (by rw [el, ea]; exact hh) ho hbl rfl h1a (by rw [el, en]; omega)
        (by rw [ek, en]) (by rw [el, en]; exact ej) (by rw [el, en]; exact hn)
        (by rw [ex]; omega)
      exact this
    next h2 =>
      refine .inl ⟨fun ⟨_, _, h5⟩ => h2 (UInt64.toNat_inj.mp ?_), rfl⟩
      rw [hsh, toNat_sub hxo, ex]
      exact Nat.div_mul_cancel (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h5) hdo)
  next h1 =>
    refine .inl ⟨fun ⟨h3, h4, _⟩ => h1 ?_, rfl⟩
    have : m.read 4 ≤ ord := h3
    exact ⟨this, by rw [UInt64.le_iff_toNat_le, toNat_sub this, el, en]; omega⟩

theorem Stepped.quiet {m m' : Mem} {hs : 4 ≤ m.size} {b : Block} {x : Block × Tree}
    (h : Stepped m m' hs b x) : Quiet m m' := by
  rcases h with ⟨-, k, y, o, rfl, -⟩ | ⟨-, -, y, o, rfl, -⟩ | ⟨-, rfl⟩
  · exact answer_quiet ..
  · exact answer_quiet ..
  · exact status_quiet ..

theorem stepIn_quiet {m : Mem} (h : Wf m) (r : UInt64) (hr : r.toNat < count m)
    (off ord : UInt64) (hc : Contains m r.toNat off.toNat) :
    Quiet m (stepIn m h r hr off ord hc) := by
  rcases stepIn_spec h r hr off ord hc with ⟨-, e⟩ | ⟨-, -, -, e⟩
  · rw [e]; exact status_quiet ..
  · exact e.quiet

/-- The next step towards the block of order `ord` at `off`, and no other block. -/
@[export cada_tree_plan_at]
def stepAt (p : BlockTree) (off ord : UInt64) : BlockTree :=
  have hs : 4 ≤ p.mem.size := by have := p.wf.table; omega
  let r := findRoot p.mem p.wf off 0
  have hf := findRoot_spec p.wf off 0 (by simp)
  if hr : r < p.mem.get 5 (by have := p.wf.table; simp; omega) then
    have hr' : r.toNat < count p.mem := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    ⟨stepIn p.mem p.wf r hr' off ord (hf.2.1 hr'),
      (p.wf.quiet (stepIn_quiet p.wf r hr' off ord (hf.2.1 hr'))).1⟩
  else ⟨status p.mem hs 4, (p.wf.quiet (status_quiet hs _)).1⟩

end Cada.Core.BlockTree

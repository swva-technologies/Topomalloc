-- SPDX-License-Identifier: MIT
import Cada.Core.TreePlan

/-!
# Block tree: a block out of a larger free one

To take the first part of a free block, each split on the way down leaves an upper half free
and goes on with the lower one. So all the splits, and the take after them, come to one path:
`carve` writes it from the top down, and `refresh` then does once what every step would do to
the words above.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree Step State)

/-- A free block after `n` splits, each of the lower half of the one before, and a take. -/
noncomputable def carved : Nat → Tree
  | 0 => .live
  | n + 1 => .node (carved n) .free

/-- The word at the top of a block of level `k` that a block of level `t` was carved from: a
free block of each level from `t` to below `k`. -/
@[inline] def carvedWord (k t : UInt64) : UInt64 :=
  let w := (single (k - t) - 1) <<< t
  0xc000000000000000 ||| (w ||| (w <<< (31 : UInt64)))

theorem hasFree_carved {b : Nat} : ∀ {n l : Nat}, n ≤ l →
    hasFree l b (carved n) = decide (l - n ≤ b ∧ b < l) := by
  intro n
  induction n with
  | zero => intro l _; simp [carved, hasFree]
  | succ n ih =>
    intro l h
    rw [carved, hasFree, ih (by omega), hasFree, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega

theorem hasRegion_carved {b : Nat} : ∀ {n l : Nat}, n ≤ l →
    hasRegion l b (carved n) = decide (l - n ≤ b ∧ b < l) := by
  have hf : ∀ n, (carved n).isFree = false := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [carved, Tree.isFree, ih]
  intro n
  induction n with
  | zero => intro l _; simp [carved, hasRegion]
  | succ n ih =>
    intro l h
    rw [carved, hasRegion, ih (by omega), hasRegion, hf, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.false_and, Bool.and_false, Bool.or_false, decide_eq_true_eq]
    omega

theorem wellFormed_carved : ∀ {n l : Nat}, n ≤ l → (carved n).WellFormed 0 l := by
  intro n
  induction n with
  | zero => intro l _; exact Nat.zero_le _
  | succ n ih => intro l h; exact ⟨by omega, ih (by omega), Nat.zero_le _⟩

theorem carvedWord_eq {k t : UInt64} (hk : k.toNat ≤ 30) (ht : t.toNat < k.toNat) :
    carvedWord k t = nodeWord k.toNat (carved (k.toNat - t.toNat)) := by
  have es : (k - t).toNat = k.toNat - t.toNat :=
    toNat_sub (by rw [UInt64.le_iff_toNat_le]; omega)
  have em : (single (k - t) - 1).toNat = 2 ^ (k.toNat - t.toNat) - 1 := by
    have := Nat.two_pow_pos (k.toNat - t.toNat)
    have e := toNat_single (c := k - t) (by omega)
    rw [es] at e
    rw [toNat_sub (by rw [UInt64.le_iff_toNat_le, e]; simp; omega), e]; rfl
  have hw := bit_nodeWord (carved (k.toNat - t.toNat)) hk (wellFormed_carved (by omega))
  refine eq_of_bit fun b hb => ?_
  have lhs : bit (carvedWord k t) b = decide (b = 62 ∨ b = 63 ∨ (t.toNat ≤ b ∧ b < k.toNat) ∨
      (31 + t.toNat ≤ b ∧ b < 31 + k.toNat)) := by
    have e31 : (31 : UInt64).toNat = 31 := rfl
    have low : ∀ c < 64, bit ((single (k - t) - 1) <<< t) c =
        decide (t.toNat ≤ c ∧ c < k.toNat) := by
      intro c hc
      rw [bit_shl (by omega) hc, bit_mask em, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    unfold carvedWord
    simp only
    rw [bit_or, bit_const_tag, bit_or, low b hb, bit_shl (by rw [e31]; decide) hb,
      low _ (by omega), e31, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [lhs]
  rcases Nat.lt_or_ge b 31 with h | h
  · rw [(hw b (by omega)).1, hasFree_carved (by omega)]
    exact decide_eq_decide.mpr (by omega)
  · rcases Nat.lt_or_ge b 62 with h' | h'
    · obtain ⟨c, rfl⟩ : ∃ c, b = 31 + c := ⟨b - 31, by omega⟩
      rw [(hw c (by omega)).2, hasRegion_carved (by omega)]
      exact decide_eq_decide.mpr (by omega)
    · obtain ⟨n, hn⟩ : ∃ n, k.toNat - t.toNat = n + 1 := ⟨k.toNat - t.toNat - 1, by omega⟩
      rw [hn, carved, nodeWord, bit_join (by simp; omega) hb]
      rw [decide_eq_true (by omega), decide_eq_true (show b = 62 ∨ b = 63 by omega)]; rfl

/-- Writes a block of level `k` at node `j`, below which every word is 0, that a block of level
`t` is carved from. -/
def carve (m : Mem) (a j k l t : UInt64) (h : Room m a.toNat l.toNat)
    (hj : InTree j.toNat k.toNat l.toNat) : Mem :=
  have h0 := h.addr rfl rfl hj.lt
  if hk : t < k then
    have hk' : 0 < k.toNat := by have : t.toNat < k.toNat := hk; omega
    have hh := hj.halfAddrs h (ne_zero_of_pos hk')
    have hh' := hj.halves' h.level hk'
    carve ((m.set (a + j) (carvedWord k t) (by omega)).set (a + (j + j + 1)) (freeWord (k - 1))
        (by simp; omega)) a (j + j) (k - 1) l t
      ⟨by simp only [Mem.size_set]; exact h.size, h.word, h.level⟩ hh'.1
  else m.set (a + j) 0x8000000000000000 (by omega)
termination_by k.toNat
decreasing_by rw [pred_toNat hk']; omega

@[simp] theorem carve_size (m : Mem) (a j k l t : UInt64) (h : Room m a.toNat l.toNat)
    (hj : InTree j.toNat k.toNat l.toNat) : (carve m a j k l t h hj).size = m.size := by
  induction m, j, k, h, hj using carve.induct (a := a) (l := l) (t := t) with
  | case1 m j k h hj h0 hk hk' hh hh' ih => rw [carve, dite_eq_left hk, ih]; simp
  | case2 m j k h hj h0 hk => rw [carve, dite_eq_right hk]; simp

theorem carve_other (m : Mem) (a j k l t : UInt64) (h : Room m a.toNat l.toNat)
    (hj : InTree j.toNat k.toNat l.toNat) {q : Nat}
    (hq : q < a.toNat ∨ a.toNat + 2 ^ (l.toNat + 1) ≤ q) :
    (carve m a j k l t h hj).read q = m.read q := by
  induction m, j, k, h, hj using carve.induct (a := a) (l := l) (t := t) with
  | case1 m j k h hj h0 hk hk' hh hh' ih =>
    have h1 := hj.lt
    have h2 := (hj.halves hk').2.lt
    rw [carve, dite_eq_left hk, ih, Mem.read_set, Mem.read_set, ite_eq_right (by omega),
      ite_eq_right (by omega)]
  | case2 m j k h hj h0 hk =>
    have h1 := hj.lt
    rw [carve, dite_eq_right hk, Mem.read_set, ite_eq_right (by omega)]

theorem OnlyBelow.half {m m' : Mem} {a j k : Nat} (hk : 0 < k) (h : OnlyBelow m m' a (2 * j) (k - 1)) :
    OnlyBelow m m' a j k :=
  ⟨h.1, fun q hq => h.2 q fun i hi => hq i (by
    have := Under.half (.inl hi); rwa [Nat.sub_add_cancel hk] at this)⟩

theorem OnlyBelow.trans {a b c : Mem} {x j k : Nat} (h : OnlyBelow a b x j k)
    (h' : OnlyBelow b c x j k) : OnlyBelow a c x j k :=
  ⟨h'.1.trans h.1, fun q hq => (h'.2 q hq).trans (h.2 q hq)⟩

/-- Below a blank node the halves are blank. -/
theorem Blank.halves {m : Mem} {a j k : Nat} (h : Blank m a j k) (hk : 0 < k) :
    Blank m a (2 * j) (k - 1) ∧ Blank m a (2 * j + 1) (k - 1) :=
  ⟨fun d _ hd i hi => h (d + 1) (by omega) (by omega) i (by rw [div_two_pow_succ, hi]; omega),
    fun d _ hd i hi => h (d + 1) (by omega) (by omega) i (by rw [div_two_pow_succ, hi]; omega)⟩

/-- What is strictly below a node has a larger number than its halves. -/
theorem below_gt {j d i : Nat} (hd : 0 < d) (h : i / 2 ^ d = j) : 2 * j ≤ i := by
  have := Nat.div_mul_le_self i (2 ^ d)
  have h2 : 2 ≤ 2 ^ d := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) hd
  have := Nat.mul_le_mul_left (i / 2 ^ d) h2
  rw [h] at *; omega

theorem carve_spec (m : Mem) (a j k l t : UInt64) (h : Room m a.toNat l.toNat)
    (hj : InTree j.toNat k.toNat l.toNat) (h0 : 0 < j.toNat) (ht : t.toNat ≤ k.toNat)
    (hb : Blank m a.toNat j.toNat k.toNat) :
    Holds (carve m a j k l t h hj) a.toNat j.toNat k.toNat (carved (k.toNat - t.toNat)) ∧
      OnlyBelow m (carve m a j k l t h hj) a.toNat j.toNat k.toNat := by
  induction m, j, k, h, hj using carve.induct (a := a) (l := l) (t := t) with
  | case1 m j k h hj ha hk hk' hh hh' ih =>
    have hkt : t.toNat < k.toNat := hk
    have hl : k.toNat ≤ 30 := Nat.le_trans hj.1 h.level
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    have ej := (toNat_double hp).1
    have ek := pred_toNat hk'
    have rd : ∀ q, ((m.set (a + j) (carvedWord k t) (by omega)).set (a + (j + j + 1))
        (freeWord (k - 1)) (by simp; omega)).read q = if q = a.toNat + (2 * j.toNat + 1) then
          freeWord (k - 1) else if q = a.toNat + j.toNat then carvedWord k t else m.read q := by
      intro q; rw [Mem.read_set, Mem.read_set, hh.2.1, ha.1]
    have hbl := hb.halves hk'
    obtain ⟨g1, g2⟩ := ih (by rw [ej]; omega) (by rw [ek]; omega) (by
      rw [ej, ek]
      intro d hd0 hd i hi
      have := below_gt hd0 hi
      rw [rd]
      split
      next e =>
        obtain rfl : i = 2 * j.toNat + 1 := by omega
        omega
      split
      next e => omega
      · exact hbl.1 d hd0 hd i hi)
    rw [carve, dite_eq_left hk]
    rw [ej, ek] at g1 g2
    generalize carve _ _ _ _ _ _ _ _ = m' at g1 g2 ⊢
    obtain ⟨n, hn⟩ : ∃ n, k.toNat - t.toNat = n + 1 := ⟨k.toNat - t.toNat - 1, by omega⟩
    have hjn : ∀ i, Under (2 * j.toNat) (k.toNat - 1) i → a.toNat + j.toNat ≠ a.toNat + i := by
      intro i hi e
      obtain rfl : j.toNat = i := by omega
      exact (Under.not_half h0).1 hi
    refine ⟨?_, ?_⟩
    · rw [hn]
      refine ⟨?_, hk', ?_, ?_⟩
      · rw [g2.2 _ hjn, rd, ite_eq_right (by omega), ite_eq_left rfl, carvedWord_eq hl hkt, hn]; rfl
      · rw [show n = k.toNat - 1 - t.toNat by omega]; exact g1
      · have up : ∀ i, Under (2 * j.toNat + 1) (k.toNat - 1) i →
            m'.read (a.toNat + i) = if i = 2 * j.toNat + 1 then freeWord (k - 1)
              else m.read (a.toNat + i) := by
          intro i hi
          rw [g2.2 _ fun i' hi' e => by
            obtain rfl : i = i' := by omega
            exact Under.disjoint h0 hi' hi, rd]
          have := hi.ge
          by_cases e : i = 2 * j.toNat + 1
          · rw [ite_eq_left (by omega), ite_eq_left e]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right e]
        refine ⟨?_, fun d hd0 hd i hi => ?_⟩
        · rw [up _ (.self ..), ite_eq_left rfl, nodeWord, ← ek]; simp
        · have := below_gt hd0 hi
          rw [up i ⟨d, hd, hi⟩, ite_eq_right (by omega)]
          exact hbl.2 d hd0 hd i hi
    · refine OnlyBelow.trans ⟨by simp, fun q hq => ?_⟩ (g2.half hk')
      have h1 := hq _ (.self ..)
      have h2 := hq (2 * j.toNat + 1) ⟨1, by omega, by omega⟩
      rw [rd, ite_eq_right h2, ite_eq_right h1]
  | case2 m j k h hj ha hk =>
    have hkt : ¬ t.toNat < k.toNat := hk
    rw [carve, dite_eq_right hk, show k.toNat - t.toNat = 0 by omega]
    refine ⟨⟨by rw [Mem.read_set, ha.1, ite_eq_left rfl]; rfl, fun d hd0 hd i hi => ?_⟩, by simp,
      fun q hq => by rw [Mem.read_set, ha.1, ite_eq_right (hq _ (.self ..))]⟩
    have := below_gt hd0 hi
    rw [Mem.read_set, ha.1, ite_eq_right (by omega)]
    exact hb d hd0 hd i hi

/-! ## In a root -/

/-- What carving does to a free block's tree, after `n` splits. -/
noncomputable def carving (n : Nat) : Tree → Option Tree
  | .free => some (carved n)
  | _ => none

/-- Takes the first block of order `o` in the free block of order `ord` at `off`, in root `r`,
which contains the offset. -/
@[inline] def carveIn (m : Mem) (h : Wf m) (r : UInt64) (hr : r.toNat < count m)
    (off ord o : UInt64) (hc : Contains m r.toNat off.toNat) : Mem :=
  have ha := h.row hr
  have hs : 4 ≤ m.size := by omega
  have hm := h.room _ hr
  let x := m.get (row r) (by omega)
  let l := m.get (row r + 1) (by omega)
  let a := m.get (row r + 2) (by omega)
  let mn := m.get 4 (by simp; omega)
  if h1 : (mn ≤ ord ∧ ord - mn ≤ l) ∧ mn ≤ o ∧ o ≤ ord then
    let k := ord - mn
    let q := (off - x) >>> ord
    let j := single (l - k) + q
    have el : l.toNat = levelOf m r.toNat := by simp only [l, Mem.get_eq, ha.2.1]; rfl
    have ea : a.toNat = baseOf m r.toNat := by simp only [a, Mem.get_eq, ha.2.2.1]; rfl
    have hr1 : Room m a.toNat l.toNat := by rw [ea, el]; exact hm
    have hj : InTree j.toNat k.toNat l.toNat := by
      rw [el]
      simp only [j, k, q, l, mn, x, Mem.get_eq, ha.1, ha.2.1, UInt64.reduceToNat] at h1 ⊢
      exact h.inTree hr hc h1.1
    if q <<< ord = off - x ∧
        tag (m.get (a + j) (by have := hr1.addr rfl rfl hj.lt; omega)) = 1 then
      have es : (carve m a j k l (o - mn) hr1 hj).size = m.size := carve_size ..
      answer (refresh (carve m a j k l (o - mn) hr1 hj) a j k l
        ⟨by rw [es]; exact hr1.size, hr1.word, hr1.level⟩ hj)
        (by rw [refresh_size, es]; exact hs) 0 off o
    else status m hs 4
  else status m hs 4

/-- What carving did to root `r`'s memory: the block's tree is cut, or nothing changed. -/
def Carved (m m' : Mem) (r : Nat) (off ord o : UInt64) : Prop :=
  match (treeOf m r).update ⟨off.toNat, ord.toNat⟩ (carving (ord.toNat - o.toNat)) (offsetOf m r)
      (levelOf m r + minOf m) with
  | some t => Wf m' ∧ m'.read 0 = 0 ∧ m'.read 2 = off ∧ m'.read 3 = o ∧
      stateOf m' = { stateOf m with roots := (stateOf m).roots.set r (rootOf m r, t) }
  | none => Quiet m m'

theorem carveIn_spec {m : Mem} (h : Wf m) (r : UInt64) (hr : r.toNat < count m)
    (off ord o : UInt64) (hc : Contains m r.toNat off.toNat) :
    Carved m (carveIn m h r hr off ord o hc) r.toNat off ord o ∨
      ¬ (minOf m ≤ o.toNat ∧ o.toNat ≤ ord.toNat) ∧ Quiet m (carveIn m h r hr off ord o hc) := by
  have ha := h.row hr
  have ho := h.order _ hr
  have hm := h.room _ hr
  have hh := h.holds _ hr
  have el : (m.read (7 + 3 * r.toNat)).toNat = levelOf m r.toNat := rfl
  have ea : (m.read (8 + 3 * r.toNat)).toNat = baseOf m r.toNat := rfl
  have ex : (m.read (6 + 3 * r.toNat)).toNat = offsetOf m r.toNat := rfl
  have hxo : m.read (6 + 3 * r.toNat) ≤ off := hc.1
  -- a block that is no place in the root changes nothing
  have none_of : (∀ n, off.toNat = offsetOf m r.toNat + n * 2 ^ ord.toNat →
      ¬ (minOf m ≤ ord.toNat ∧ ord.toNat ≤ levelOf m r.toNat + minOf m)) →
      Carved m (status m (by omega) 4) r.toNat off ord o := by
    intro hno
    unfold Carved
    split
    next t' hu =>
      obtain ⟨j, k, s, c, e, hf⟩ := Focus.of_update (i := 1) _ (wellFormed_shift _ hh.fits) hu
      obtain ⟨n, _, _, h3⟩ := hf.place
      have := hf.level
      simp only at e h3
      exact absurd ⟨by omega, by omega⟩ (hno n (by rw [← e]; exact h3))
    next => exact status_quiet ..
  unfold carveIn
  simp only [Mem.get_eq, ha.1, ha.2.1, ha.2.2.1, UInt64.reduceToNat]
  split
  next h1' =>
    obtain ⟨h1, h1b, h1c⟩ := h1'
    refine .inl ?_
    have h1a : minOf m ≤ ord.toNat := h1.1
    have h1b' : minOf m ≤ o.toNat := h1b
    have h1c' : o.toNat ≤ ord.toNat := h1c
    obtain ⟨ek, eq, hn, ej⟩ := h.nodeOf hr hc h1
    have hk : ord.toNat - minOf m ≤ levelOf m r.toNat := by rw [← ek]; exact h1.2
    have et : (o - m.read 4).toNat = o.toNat - minOf m := toNat_sub h1b
    have hoff := hc.1
    have R : Room m (m.read (8 + 3 * r.toNat)).toNat (m.read (7 + 3 * r.toNat)).toNat := by
      rw [ea, el]; exact hm
    have J : InTree _ _ (m.read (7 + 3 * r.toNat)).toNat := h.inTree hr hc h1
    have ad := R.addr rfl rfl J.lt
    by_cases h2 : ((off - m.read (6 + 3 * r.toNat)) >>> ord) <<< ord = off - m.read (6 + 3 * r.toNat)
    · have h2' := congrArg UInt64.toNat h2
      rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show ord.toNat < 64 by omega), toNat_sub hxo,
        eq, ex, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..)
          (Nat.lt_of_le_of_lt (Nat.sub_le ..) off.toNat_lt))] at h2'
      generalize (off.toNat - offsetOf m r.toNat) / 2 ^ ord.toNat = n at h2' eq hn ej
      have eb : (⟨off.toNat, ord.toNat⟩ : Block) =
          ⟨offsetOf m r.toNat + n * 2 ^ (ord.toNat - minOf m + minOf m),
            ord.toNat - minOf m + minOf m⟩ := by
        rw [Nat.sub_add_cancel h1a]; congr 1; omega
      rcases locate (m₀ := minOf m) (x := offsetOf m r.toNat) hh hm.level hk hn with
        ⟨s, c, hf⟩ | ⟨h0, hu⟩
      · have hu := hf.update (carving (ord.toNat - o.toNat))
        rw [← eb] at hu
        have hs := hf.holds hh
        have hw := hs.top
        rw [← ea, ← ej, ← ad.1] at hw
        have hl30 : ord.toNat - minOf m ≤ 30 := by have := hm.level; omega
        cases s with
        | free =>
          rw [ite_eq_left ⟨h2, by rw [hw, tag_eq hl30]; rfl⟩]
          unfold Carved
          rw [hu]
          simp only [carving, Option.map_some]
          have J' := J
          have cs := carve_spec m (m.read (8 + 3 * r.toNat)) _ _ (m.read (7 + 3 * r.toNat))
            (o - m.read 4) R J (by rw [ej]; have := Nat.two_pow_pos (levelOf m r.toNat - (ord.toNat - minOf m)); omega)
            (by rw [ek, et]; omega) (by rw [ea, ej, ek]; exact hs.2)
          rw [show (ord - m.read 4).toNat - (o - m.read 4).toNat = ord.toNat - o.toNat by
            rw [ek, et]; omega] at cs
          have rs := refresh_spec (m₀ := minOf m) (x := offsetOf m r.toNat) (t := treeOf m r.toNat)
            (m0 := m) _ (m.read (8 + 3 * r.toNat)) _ _ (m.read (7 + 3 * r.toNat))
            ⟨by rw [carve_size]; exact R.size, R.word, R.level⟩ J
            (by rw [ea, el]; exact hh) (by rw [el, ej, ek]; exact hf) cs.2 cs.1
          have w := h.replace hr rs.2 rs.1
          have w' := w.1.quiet (answer_quiet (by have := w.1.table; omega) 0 off o)
          exact ⟨w'.1, by simp [answer, Mem.read_set], by simp [answer, Mem.read_set],
            by simp [answer, Mem.read_set], w'.2.trans w.2⟩
        | live | node u v =>
          rw [ite_eq_right fun h => by rw [hw, tag_eq hl30] at h; simp [treeTag] at h]
          unfold Carved
          rw [hu]
          exact status_quiet ..
      · rw [ite_eq_right fun h => by
          rw [ad.1, ea, ej, h0] at h; exact absurd h.2 (by decide)]
        unfold Carved
        rw [eb, hu]
        exact status_quiet ..
    · rw [ite_eq_right fun h => h2 h.1]
      refine none_of fun n hn _ => h2 (UInt64.toNat_inj.mp ?_)
      rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show ord.toNat < 64 by omega), eq,
        toNat_sub hxo, ex, Nat.shiftLeft_eq, show off.toNat - offsetOf m r.toNat = n * 2 ^ ord.toNat
          by omega, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      exact Nat.mod_eq_of_lt (by have := off.toNat_lt; omega)
  next h1 =>
    by_cases h2 : minOf m ≤ o.toNat ∧ o.toNat ≤ ord.toNat
    · refine .inl (none_of fun n _ hb => h1 ⟨?_, h2.1, h2.2⟩)
      have : m.read 4 ≤ ord := hb.1
      exact ⟨this, by rw [UInt64.le_iff_toNat_le, toNat_sub this, el, show (m.read 4).toNat =
        minOf m from rfl]; omega⟩
    · exact .inr ⟨h2, status_quiet ..⟩

theorem carveIn_wf {m : Mem} (h : Wf m) (r : UInt64) (hr : r.toNat < count m)
    (off ord o : UInt64) (hc : Contains m r.toNat off.toNat) :
    Wf (carveIn m h r hr off ord o hc) := by
  rcases carveIn_spec h r hr off ord o hc with g | ⟨-, g⟩
  · unfold Carved at g
    split at g
    · exact g.1
    · exact (h.quiet g).1
  · exact (h.quiet g).1

/-- Takes the first block of order `o` in the free block of order `ord` at `off`. It is what
every split on the way and the take would do, one after the other; see `carveAt_eq`. -/
def carveAt (p : BlockTree) (off ord o : UInt64) : BlockTree :=
  have hs : 4 ≤ p.mem.size := by have := p.wf.table; omega
  let r := findRoot p.mem p.wf off 0
  have hf := findRoot_spec p.wf off 0 (by simp)
  if hr : r < p.mem.get 5 (by have := p.wf.table; simp; omega) then
    have hr' : r.toNat < count p.mem := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    ⟨carveIn p.mem p.wf r hr' off ord o (hf.2.1 hr'), carveIn_wf ..⟩
  else ⟨status p.mem hs 4, (p.wf.quiet (status_quiet hs 4)).1⟩

end Cada.Core.BlockTree

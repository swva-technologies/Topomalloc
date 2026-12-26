-- SPDX-License-Identifier: MIT
import Cada.Core.TreeWalk
import Cada.Theorems.Admission

/-!
# Block tree: merges in idle time

`planMerge` names the first merge that could be made in any root, or says that there
is none. Like `plan` it changes nothing but the answer words. It skips every part
of a tree that holds no wholly free block above the smallest level, because a merge
makes one.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree State)

/-- A node's number and, above it, its level or another small number, in one word. It is 0
only if both are. -/
@[inline] def pack (j k : UInt64) : UInt64 := j + (k <<< 32)

/-- What is above the number in such a word. -/
@[inline] def packedHigh (w : UInt64) : UInt64 := w >>> 32

/-- The node's number in such a word. -/
@[inline] def packedLow (w : UInt64) : UInt64 := w &&& 0xffffffff

theorem pack_spec {j k : UInt64} (hj : j.toNat < 2 ^ 32) (hk : k.toNat < 2 ^ 32) :
    packedHigh (pack j k) = k ∧ packedLow (pack j k) = j ∧ (0 < k.toNat → pack j k ≠ 0) := by
  have e : (pack j k).toNat = j.toNat + k.toNat * 2 ^ 32 := by
    unfold pack
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
    simp only [UInt64.reduceToNat, Nat.reduceMod]; omega
  refine ⟨UInt64.toNat_inj.mp ?_, UInt64.toNat_inj.mp ?_, fun h h0 => ?_⟩
  · unfold packedHigh; rw [toNat_shr (by decide), e]; simp only [UInt64.reduceToNat]; omega
  · unfold packedLow
    rw [UInt64.toNat_and, e, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  · rw [h0] at e; simp at e; omega

/-- The first merge from node `j` on, packed, or 0. If `up`, node `j` is done already. -/
def mergeIn (m : Mem) (a l : UInt64) (h : Room m a.toNat l.toNat) (j k : UInt64) (up : Bool)
    (hj : InTree j.toNat k.toNat l.toNat) : UInt64 :=
  if hup : up = true then
    if hk : k < l then
      have hu := hj.up hk
      if he : j &&& 1 = 0 then mergeIn m a l h (j + 1) k false (hj.across hk he).2
      else mergeIn m a l h (j >>> (1 : UInt64)) (k + 1) true
        (by rw [hu.1, hu.2.1]; exact hu.2.2)
    else 0
  else
    let w := m.get (a + j) (by have := h.addr rfl rfl hj.lt; omega)
    if hk : 0 < k ∧ tag w = 3 ∧ someRegion w 1 = true then
      have hk' : 0 < k.toNat := hk.1
      have hh := hj.halfAddrs h (ne_zero_of_pos hk')
      if tag (m.get (a + (j + j)) (by omega)) = 1 ∧ tag (m.get (a + (j + j + 1)) (by omega)) = 1
      then pack j k
      else mergeIn m a l h (j + j) (k - 1) false (hj.halves' h.level hk').1
    else mergeIn m a l h j k true hj
termination_by walkLeft l.toNat j.toNat k.toNat up
decreasing_by
  · subst hup
    rw [(hj.across hk he).1]; exact walkLeft_across hk
  · subst hup
    rw [hu.1, hu.2.1]
    exact walkLeft_up hk (fun e => he ((toNat_even j).mpr e))
  · rw [Bool.not_eq_true] at hup; subst hup
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    rw [(toNat_double hp).1, pred_toNat hk']; exact walkLeft_down hk'
  · rw [Bool.not_eq_true] at hup; subst hup; exact walkLeft_done hj

/-- What `mergeIn` still has to look at. -/
abbrev MergeLeft (m : Mem) (a l mn x : Nat) : Nat → Nat → Nat → Option Block → Prop :=
  Rest m a l mn x (fun k y s => s.firstMerge y (k + mn)) Option.or none

/-- What a packed word means: the block of that node. -/
def Means (l mn x : Nat) (w : UInt64) : Option Block → Prop
  | none => w = 0
  | some b => w ≠ 0 ∧ (packedHigh w).toNat ≤ l ∧ 2 ^ (l - (packedHigh w).toNat) ≤ (packedLow w).toNat ∧
      b.order = (packedHigh w).toNat + mn ∧
      b.offset + 2 ^ (l + mn) = x + (packedLow w).toNat * 2 ^ ((packedHigh w).toNat + mn)

/-- Without a wholly free region above level 0 there is no merge. -/
theorem firstMerge_region {mn : Nat} (s : Tree) : ∀ {y k : Nat}, s.WellFormed 0 k →
    (∀ b, 1 ≤ b → hasRegion k b s = false) → s.firstMerge y (k + mn) = none := by
  induction s with
  | free | live => intros; rfl
  | node u v hu hv =>
    intro y k hw h
    have hk := hw.1
    have hf := h k hk
    rw [hasRegion_top hw] at hf
    have hne : ¬ (u = .free ∧ v = .free) := by rintro ⟨rfl, rfl⟩; cases hf
    rw [show (Tree.node u v).firstMerge y (k + mn) = (u.firstMerge y (k + mn - 1)).or
        (v.firstMerge (y + 2 ^ (k + mn - 1)) (k + mn - 1)) by
          cases u <;> cases v <;> simp_all [Tree.firstMerge],
      show k + mn - 1 = k - 1 + mn by omega,
      hu hw.2.1 fun b hb => by
        have := h b hb; simp only [hasRegion, Bool.or_eq_false_iff] at this; exact this.1.1,
      hv hw.2.2 fun b hb => by
        have := h b hb; simp only [hasRegion, Bool.or_eq_false_iff] at this; exact this.1.2]
    rfl

theorem mergeIn_spec {m : Mem} {mn x : Nat} (a l : UInt64) (h : Room m a.toNat l.toNat)
    (j k : UInt64) (up : Bool) (hj : InTree j.toNat k.toNat l.toNat) : ∀ {y : Nat}
    {o : Option Block}, MergeLeft m a.toNat l.toNat mn x j.toNat k.toNat y o →
    (up = true → Means l.toNat mn x (mergeIn m a l h j k up hj) o) ∧
    (up = false → ∀ s, Holds m a.toNat j.toNat k.toNat s →
      Means l.toNat mn x (mergeIn m a l h j k up hj) ((s.firstMerge y (k.toNat + mn)).or o)) := by
  induction j, k, up, hj using mergeIn.induct (m := m) (a := a) (l := l) (h := h) with
  | case1 j k hj hk hu he ih =>
    intro y o hr
    refine ⟨fun _ => ?_, fun h' => by cases h'⟩
    obtain ⟨v, n', hv, hr', rfl⟩ := hr.across hk ((toNat_even j).mp he)
    have e := (hj.across hk he).1
    rw [← e] at hv hr'
    rw [mergeIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_left he]
    exact (ih hr').2 rfl v hv
  | case2 j k hj hk hu he ih =>
    intro y o hr
    refine ⟨fun _ => ?_, fun h' => by cases h'⟩
    obtain ⟨y', hr'⟩ := hr.up hk (fun e => he ((toNat_even j).mpr e))
    rw [← hu.1, ← hu.2.1] at hr'
    rw [mergeIn, dite_eq_left rfl, dite_eq_left hk, dite_eq_right he]
    exact (ih hr').1 rfl
  | case3 j k hj hk =>
    intro y o hr
    refine ⟨fun _ => ?_, fun h' => by cases h'⟩
    have := hr.done (Nat.le_of_not_lt hk)
    rw [mergeIn, dite_eq_left rfl, dite_eq_right hk, this]; rfl
  | case4 j k up hj hup w hk hk' hh =>
    rename_i hc
    intro y o hr
    refine ⟨fun h' => absurd h' hup, fun _ s hm => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have hw := hk.2.1
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top, tag_eq hl] at hw
    cases s with
    | free => simp [treeTag] at hw
    | live => simp [treeTag] at hw
    | node u v =>
      obtain ⟨-, -, hu, hv⟩ := hm
      have hl' : k.toNat - 1 ≤ 30 := by omega
      have hc' := hc
      simp only [Mem.get_eq, hh.1.1, hh.2.1, hu.top, hv.top, tag_eq hl'] at hc'
      have eu : u = .free := by cases u <;> simp [treeTag] at hc' ⊢
      have ev : v = .free := by cases v <;> simp [treeTag] at hc' ⊢
      subst eu ev
      rw [mergeIn, dite_eq_right hup]
      refine (dite_eq_left hk).symm ▸ (ite_eq_left hc).symm ▸ ?_
      have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
      obtain ⟨p1, p2, p3⟩ := pack_spec hp (Nat.lt_of_le_of_lt hl (by decide))
      obtain ⟨q1, q2, q3⟩ := hr.place
      simp only [Tree.firstMerge, Option.some_or, Means, p1, p2]
      exact ⟨p3 hk', q1, q3, trivial, q2⟩
  | case5 j k up hj hup w hk hk' hh hc =>
    rename_i ih
    intro y o hr
    refine ⟨fun h' => absurd h' hup, fun _ s hm => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have hp : j.toNat < 2 ^ 32 := by have := hj.small h.level; omega
    have hw := hk.2.1
    simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top, tag_eq hl] at hw
    cases s with
    | free => simp [treeTag] at hw
    | live => simp [treeTag] at hw
    | node u v =>
      obtain ⟨-, -, hu, hv⟩ := hm
      have hl' : k.toNat - 1 ≤ 30 := by omega
      have hne : ¬ (u = .free ∧ v = .free) := by
        rintro ⟨rfl, rfl⟩
        refine hc ?_
        simp only [Mem.get_eq, hh.1.1, hh.2.1, hu.top, hv.top, tag_eq hl']; exact ⟨rfl, rfl⟩
      have ek : k.toNat - 1 + 1 = k.toNat := by omega
      rw [← ek] at hr
      have hl2 := hr.lower (k := k.toNat - 1) hv
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hl2
      rw [← (toNat_double hp).1, ← pred_toNat hk'] at hu
      have := (ih hl2).2 rfl u hu
      rw [mergeIn, dite_eq_right hup]
      refine (dite_eq_left hk).symm ▸ (ite_eq_right hc).symm ▸ ?_
      rw [show (Tree.node u v).firstMerge y (k.toNat + mn) = (u.firstMerge y (k.toNat + mn - 1)).or
          (v.firstMerge (y + 2 ^ (k.toNat + mn - 1)) (k.toNat + mn - 1)) by
            cases u <;> cases v <;> simp_all [Tree.firstMerge],
        show k.toNat + mn - 1 = k.toNat - 1 + mn by omega, Option.or_assoc]
      rw [pred_toNat hk'] at this
      exact this
  | case6 j k up hj hup w hk =>
    rename_i ih
    intro y o hr
    refine ⟨fun h' => absurd h' hup, fun _ s hm => ?_⟩
    have hl : k.toNat ≤ 30 := by have := h.level; have := hj.1; omega
    have hz : s.firstMerge y (k.toNat + mn) = none := by
      cases s with
      | free | live => rfl
      | node u v =>
        refine firstMerge_region _ hm.fits fun b hb => ?_
        rw [Bool.eq_false_iff]
        intro hr
        have hbk := hasRegion_le _ hr
        refine hk ⟨show 0 < k.toNat from hm.2.1, ?_, (someRegion_eq (by decide)).mpr
          ⟨b, hb, by omega, ?_⟩⟩
        · simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top, tag_eq hl]; rfl
        · simp only [w, Mem.get_eq, (h.addr rfl rfl hj.lt).1, hm.top,
            (bit_nodeWord _ hl hm.fits b (by omega)).2]
          exact hr
    rw [hz, Option.none_or, mergeIn, dite_eq_right hup]
    exact (dite_eq_right hk).symm ▸ (ih hr).1 rfl

/-! ## Over the roots -/

/-- The offset of node `j`, of level `k`, in a root of level `l` at `x`. -/
@[inline] def nodeOffset (x l j k mn : UInt64) : UInt64 := x + ((j - single (l - k)) <<< (k + mn))

theorem nodeOffset_eq {x l j k mn : UInt64} {y : Nat} (hl : l.toNat ≤ 30)
    (ho : l.toNat + mn.toNat ≤ 63) (hk : k.toNat ≤ l.toNat) (hj : 2 ^ (l.toNat - k.toNat) ≤ j.toNat)
    (hy : y + 2 ^ (l.toNat + mn.toNat) = x.toNat + j.toNat * 2 ^ (k.toNat + mn.toNat))
    (hb : y < 2 ^ 64) :
    (nodeOffset x l j k mn).toNat = y ∧ (k + mn).toNat = k.toNat + mn.toNat := by
  have eo : (k + mn).toNat = k.toNat + mn.toNat := by rw [UInt64.toNat_add]; omega
  have e1 : (l - k).toNat = l.toNat - k.toNat := toNat_sub hk
  have e2 : (j - single (l - k)).toNat = j.toNat - 2 ^ (l.toNat - k.toNat) := by
    have := toNat_single (c := l - k) (by omega)
    rw [toNat_sub (by rw [UInt64.le_iff_toNat_le, this, e1]; exact hj), this, e1]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
  have hpw : 2 ^ (l.toNat - k.toNat) * 2 ^ (k.toNat + mn.toNat) = 2 ^ (l.toNat + mn.toNat) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hoff : y = x.toNat + d * 2 ^ (k.toNat + mn.toNat) := by
    rw [hd, Nat.add_mul, hpw] at hy; omega
  refine ⟨?_, eo⟩
  unfold nodeOffset
  rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, eo, e2, Nat.shiftLeft_eq, hd,
    Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (show k.toNat + mn.toNat < 64 by omega),
    Nat.mod_eq_of_lt (show d * 2 ^ (k.toNat + mn.toNat) < 2 ^ 64 by omega), hoff]
  exact Nat.mod_eq_of_lt (by omega)

/-- Answers with the first merge in the roots from `r` on. -/
def mergeFrom (m : Mem) (h : Wf m) (r : UInt64) : Mem :=
  have hs : 5 < m.size := by have := h.table; omega
  if hr : r < m.get 5 (by simpa using hs) then
    have hr' : r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have ha := h.row hr'
    have hm := h.room _ hr'
    let l := m.get (row r + 1) (by omega)
    let w := mergeIn m (m.get (row r + 2) (by omega)) l
      (by simp only [l, Mem.get_eq, ha.2.1, ha.2.2.1]; exact hm) 1 l false
      ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩
    if w = 0 then mergeFrom m h (r + 1)
    else
      let o := packedHigh w + m.get 4 (by simp; omega)
      answer m (by omega) 2
        (nodeOffset (m.get (row r) (by omega)) l (packedLow w) (packedHigh w)
          (m.get 4 (by simp; omega))) o
  else status m (by omega) 3
termination_by (count m) - r.toNat
decreasing_by
  have := h.few
  rw [UInt64.toNat_add]; simp; omega

theorem Wf.dvd {m : Mem} (h : Wf m) {r : Nat} (hr : r < count m) :
    2 ^ (levelOf m r + minOf m) ∣ offsetOf m r := by
  have := h.valid.1 (rootOf m r) (by
    simp only [State.config, stateOf, List.map_map]
    exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)
  exact Nat.dvd_of_mod_eq_zero this.1

/-- It answers with the first merge the specification finds in those roots. -/
theorem mergeFrom_spec {m : Mem} (h : Wf m) (r : UInt64) :
    have hs : 4 ≤ m.size := by have := h.table; omega
    match (List.range' r.toNat (count m - r.toNat)).findSome? fun s =>
      (treeOf m s).firstMerge (offsetOf m s) (levelOf m s + minOf m) with
    | some b => ∃ y o : UInt64, mergeFrom m h r = answer m hs 2 y o ∧ b = ⟨y.toNat, o.toNat⟩
    | none => mergeFrom m h r = status m hs 3 := by
  intro hs
  induction r using mergeFrom.induct (m := m) (h := h) with
  | case1 r hs' hr hr' ha hm l w hw ih =>
    have := h.few
    have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have el : l.toNat = levelOf m r.toNat := by simp only [l, Mem.get_eq, ha.2.1]; rfl
    have ea : (m.get (row r + 2) (by omega)).toNat = baseOf m r.toNat := by
      rw [Mem.get_eq, ha.2.2.1]; rfl
    have hsp := (mergeIn_spec (m := m) (mn := minOf m) (x := offsetOf m r.toNat)
      (m.get (row r + 2) (by omega)) l (by rw [el, ea]; exact hm) 1 l false
      ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩ .top).2 rfl (treeOf m r.toNat)
      (by rw [el, ea]; exact h.holds _ hr')
    rw [Option.or_none] at hsp
    simp only [el] at hsp
    have hn : (treeOf m r.toNat).firstMerge (offsetOf m r.toNat) (levelOf m r.toNat + minOf m) =
        none := by
      cases hf : (treeOf m r.toNat).firstMerge (offsetOf m r.toNat) (levelOf m r.toNat + minOf m) with
      | none => rfl
      | some b => rw [hf] at hsp; exact absurd hw hsp.1
    rw [show count m - r.toNat = count m - (r.toNat + 1) + 1 by omega, List.range'_succ,
      List.findSome?_cons, hn]
    rw [e] at ih
    have eq : mergeFrom m h r = mergeFrom m h (r + 1) := by
      rw [mergeFrom, dite_eq_left hr]; exact ite_eq_left hw
    rw [eq]; exact ih
  | case2 r hs' hr hr' ha hm l w hw =>
    have el : l.toNat = levelOf m r.toNat := by simp only [l, Mem.get_eq, ha.2.1]; rfl
    have ea : (m.get (row r + 2) (by omega)).toNat = baseOf m r.toNat := by
      rw [Mem.get_eq, ha.2.2.1]; rfl
    have hsp := (mergeIn_spec (m := m) (mn := minOf m) (x := offsetOf m r.toNat)
      (m.get (row r + 2) (by omega)) l (by rw [el, ea]; exact hm) 1 l false
      ⟨Nat.le_refl _, by rw [Nat.sub_self]; decide⟩ .top).2 rfl (treeOf m r.toNat)
      (by rw [el, ea]; exact h.holds _ hr')
    rw [Option.or_none] at hsp
    simp only [el] at hsp
    rw [show count m - r.toNat = count m - (r.toNat + 1) + 1 by omega, List.range'_succ,
      List.findSome?_cons]
    cases hf : (treeOf m r.toNat).firstMerge (offsetOf m r.toNat) (levelOf m r.toNat + minOf m) with
    | none => rw [hf] at hsp; exact absurd hsp hw
    | some b =>
      rw [hf] at hsp
      simp only
      obtain ⟨-, h1, h2, h3, h4⟩ := hsp
      change (packedHigh w).toNat ≤ _ at h1
      change 2 ^ (_ - (packedHigh w).toNat) ≤ (packedLow w).toNat at h2
      change _ = (packedHigh w).toNat + _ at h3
      change _ = _ + (packedLow w).toNat * 2 ^ ((packedHigh w).toNat + _) at h4
      refine ⟨_, _, (by rw [mergeFrom, dite_eq_left hr]; exact ite_eq_right hw), ?_⟩
      have ho := h.order _ hr'
      have hb := h.below hr'
      have hl := hm.level
      have e4 : (m.get 4 (by simp; omega)).toNat = minOf m := by rw [Mem.get_eq]; rfl
      have ex : (m.get (row r) (by omega)).toNat = offsetOf m r.toNat := by
        rw [Mem.get_eq, ha.1]; rfl
      have g2 := (Cada.BlockTree.Tree.firstMerge_step _ (wellFormed_shift (m₀ := minOf m) _
        (h.holds _ hr').fits) (h.dvd hr') hf).1.2.1
      have := Nat.two_pow_pos b.order
      obtain ⟨g3, g4⟩ := nodeOffset_eq (x := m.get (row r) (by omega)) (l := l)
        (j := packedLow w) (k := packedHigh w) (mn := m.get 4 (by simp; omega)) (y := b.offset)
        (by omega) (by omega) (by rw [el]; exact h1) (by rw [el]; exact h2)
        (by rw [el, e4, ex]; exact h4) (by omega)
      obtain ⟨bo, bk⟩ := b
      simp only [Block.mk.injEq]
      exact ⟨g3.symm, by rw [g4, e4]; exact h3⟩
  | case3 r hs' hr =>
    have hr' : ¬ r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    rw [show count m - r.toNat = 0 by omega]
    simp only [List.range'_zero, List.findSome?_nil]
    rw [mergeFrom, dite_eq_right hr]

theorem mergeFrom_quiet {m : Mem} (h : Wf m) (r : UInt64) : Quiet m (mergeFrom m h r) := by
  have := mergeFrom_spec h r
  simp only at this
  split at this
  · obtain ⟨y, o, e, -⟩ := this; rw [e]; exact answer_quiet ..
  · rw [this]; exact status_quiet ..

/-- The first merge that could be made now, or status 3 if there is none. -/
@[export cada_tree_plan_merge]
def planMerge (p : BlockTree) : BlockTree :=
  ⟨mergeFrom p.mem p.wf 0, (p.wf.quiet (mergeFrom_quiet p.wf 0)).1⟩

end Cada.Core.BlockTree

-- SPDX-License-Identifier: MIT
import Cada.Core.TreeEdit

/-!
# Block tree: the core

The code that runs. All its state is in the caller's words:

| Words | Content |
|---|---|
| `0` | status of the last call: 0 done, 1 bad configuration, 2 bad order, 3 exhausted, 4 not free, 5 not live, 6 too little memory |
| `1`, `2`, `3` | the step it answered with: kind, offset and order |
| `4`, `5` | the smallest order and the number of roots, fixed at start |
| `6 + 3 r …` | root `r`: its offset, its level, and the address of its tree |
| then | each root's tree, `2 ^ (level + 1)` words |

A step's kind is 0 take, 1 split, 2 merge, and 3 release. A level is an order less
the smallest order. `Cada.Core.TreeShape` describes a root's tree.

A `BlockTree` is memory with a proof that it holds a well-formed tree.
`Cada.Refinement.BlockTree` proves that each call does what
`Cada.Spec.BlockTree` says.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree Step State Config)

/-- The smallest order. -/
noncomputable def minOf (m : Mem) : Nat := (m.read 4).toNat
/-- The number of roots. -/
noncomputable def count (m : Mem) : Nat := (m.read 5).toNat
/-- A root's offset. -/
noncomputable def offsetOf (m : Mem) (r : Nat) : Nat := (m.read (6 + 3 * r)).toNat
/-- A root's level. -/
noncomputable def levelOf (m : Mem) (r : Nat) : Nat := (m.read (7 + 3 * r)).toNat
/-- The address of a root's tree. -/
noncomputable def baseOf (m : Mem) (r : Nat) : Nat := (m.read (8 + 3 * r)).toNat
/-- A root's block. -/
noncomputable def rootOf (m : Mem) (r : Nat) : Block := ⟨offsetOf m r, levelOf m r + minOf m⟩
/-- A root's tree. -/
noncomputable def treeOf (m : Mem) (r : Nat) : Tree := treeAt m (baseOf m r) (levelOf m r) 1

/-- The specification's state that the words stand for. -/
noncomputable def stateOf (m : Mem) : State :=
  ⟨minOf m, (List.range (count m)).map fun r => (rootOf m r, treeOf m r)⟩

/-- The memory holds a block tree. -/
structure Wf (m : Mem) : Prop where
  /-- Root numbers are small. -/
  few : count m ≤ 65536
  /-- The table of roots is in memory. -/
  table : 6 + 3 * count m ≤ m.size
  /-- Orders are less than 64. -/
  order : ∀ r < count m, levelOf m r + minOf m ≤ 63
  /-- Each tree fits. -/
  room : ∀ r < count m, Room m (baseOf m r) (levelOf m r)
  /-- The trees come after the table. -/
  after : ∀ r < count m, 6 + 3 * count m ≤ baseOf m r
  /-- They do not overlap. -/
  apart : ∀ r s, r < s → s < count m → baseOf m r + 2 ^ (levelOf m r + 1) ≤ baseOf m s
  /-- Each holds what it seems to. -/
  holds : ∀ r < count m, Holds m (baseOf m r) 1 (levelOf m r) (treeOf m r)
  /-- The roots are ones the specification allows. -/
  valid : (stateOf m).config.Valid

/-- A well-formed block tree in the caller's memory. -/
structure BlockTree where
  /-- The memory. -/
  mem : Mem
  /-- It holds a block tree. -/
  wf : Wf mem

/-! ## What a write leaves alone -/

/-- If the table is as it was and each tree is one, the memory holds a block tree. -/
theorem Wf.update {m m' : Mem} (h : Wf m) (hs : m'.size = m.size) {ts : Nat → Tree}
    (ht : ∀ q, 4 ≤ q → q < 6 + 3 * count m → m'.read q = m.read q)
    (hh : ∀ r < count m, Holds m' (baseOf m r) 1 (levelOf m r) (ts r)) :
    Wf m' ∧ count m' = count m ∧ minOf m' = minOf m ∧
      (∀ r < count m, rootOf m' r = rootOf m r ∧ treeOf m' r = ts r) := by
  have en : count m' = count m := by unfold count; rw [ht 5 (by omega) (by omega)]
  have em : minOf m' = minOf m := by unfold minOf; rw [ht 4 (by omega) (by omega)]
  have eo : ∀ r < count m, offsetOf m' r = offsetOf m r := by
    intro r hr; unfold offsetOf; rw [ht _ (by omega) (by omega)]
  have el : ∀ r < count m, levelOf m' r = levelOf m r := by
    intro r hr; unfold levelOf; rw [ht _ (by omega) (by omega)]
  have eb : ∀ r < count m, baseOf m' r = baseOf m r := by
    intro r hr; unfold baseOf; rw [ht _ (by omega) (by omega)]
  have er : ∀ r < count m, rootOf m' r = rootOf m r := by
    intro r hr; unfold rootOf; rw [eo r hr, el r hr, em]
  have et : ∀ r < count m, treeOf m' r = ts r := by
    intro r hr; unfold treeOf; rw [eb r hr, el r hr]
    exact (hh r hr).treeAt_eq (h.room r hr).level
  refine ⟨⟨by rw [en]; exact h.few, by rw [en, hs]; exact h.table, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    en, em, fun r hr => ⟨er r hr, et r hr⟩⟩
  · intro r hr; rw [en] at hr; rw [el r hr, em]; exact h.order r hr
  · intro r hr; rw [en] at hr; rw [el r hr, eb r hr]
    exact ⟨by rw [hs]; exact (h.room r hr).size, (h.room r hr).word, (h.room r hr).level⟩
  · intro r hr; rw [en] at hr; rw [en, eb r hr]; exact h.after r hr
  · intro r s hrs hs'; rw [en] at hs'
    rw [eb r (by omega), el r (by omega), eb s hs']; exact h.apart r s hrs hs'
  · intro r hr; rw [en] at hr; rw [eb r hr, el r hr, et r hr]; exact hh r hr
  · have : (stateOf m').config = (stateOf m).config := by
      simp only [State.config, stateOf, em, en, List.map_map]
      congr 1
      exact List.map_congr_left fun r hr => er r (List.mem_range.mp hr)
    rw [this]; exact h.valid

/-- Writes that leave everything but the answer words alone. -/
def Quiet (m m' : Mem) : Prop := m'.size = m.size ∧ ∀ q, 4 ≤ q → m'.read q = m.read q

theorem Wf.quiet {m m' : Mem} (h : Wf m) (hq : Quiet m m') : Wf m' ∧ stateOf m' = stateOf m := by
  have u := h.update hq.1 (ts := treeOf m) (fun q h1 _ => hq.2 q h1) (fun r hr =>
    (h.holds r hr).frame fun j _ => hq.2 _ (by have := h.after r hr; omega))
  refine ⟨u.1, ?_⟩
  simp only [stateOf, u.2.1, u.2.2.1]
  congr 1
  exact List.map_congr_left fun r hr => by
    have := u.2.2.2 r (List.mem_range.mp hr); rw [this.1, this.2]

/-- Replacing the tree of one root. -/
theorem Wf.replace {m m' : Mem} (h : Wf m) {r : Nat} (hr : r < count m) {t : Tree}
    (ho : OnlyBelow m m' (baseOf m r) 1 (levelOf m r))
    (ht : Holds m' (baseOf m r) 1 (levelOf m r) t) :
    Wf m' ∧ stateOf m' =
      { stateOf m with roots := (stateOf m).roots.set r (rootOf m r, t) } := by
  have u := h.update ho.1 (ts := fun s => if s = r then t else treeOf m s)
    (fun q _ h2 => ho.2 q fun i _ => by have := h.after r hr; omega)
    (fun s hs => by
      by_cases e : s = r
      · subst e; simpa using ht
      · simp only [ite_eq_right e]
        refine (h.holds s hs).frame fun j hj => ho.2 _ fun i hi => ?_
        have h1 := hj.lt; have h2 := hi.lt
        rcases Nat.lt_or_gt_of_ne e with e' | e'
        · have := h.apart s r e' hr; omega
        · have := h.apart r s e' hs; omega)
  refine ⟨u.1, ?_⟩
  simp only [stateOf, u.2.1, u.2.2.1]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  have := u.2.2.2 i h1
  rw [List.getElem_set]
  by_cases e : r = i
  · subst e; simp [this.1, this.2]
  · simp [e, this.1, this.2, Ne.symm e]

/-! ## The answer words -/

/-- Writes a status. -/
@[inline] def status (m : Mem) (h : 4 ≤ m.size) (v : UInt64) : Mem := m.set 0 v (by simp; omega)

theorem status_quiet {m : Mem} (h : 4 ≤ m.size) (v : UInt64) : Quiet m (status m h v) :=
  ⟨by simp [status], fun q hq => by rw [status, Mem.read_set, ite_eq_right (by simp; omega)]⟩

@[simp] theorem read_status {m : Mem} (h : 4 ≤ m.size) (v : UInt64) : (status m h v).read 0 = v := by
  simp [status, Mem.read_set]

theorem Quiet.trans {a b c : Mem} (h : Quiet a b) (h' : Quiet b c) : Quiet a c :=
  ⟨h'.1.trans h.1, fun q hq => (h'.2 q hq).trans (h.2 q hq)⟩

/-- Answers with a step. -/
@[inline] def answer (m : Mem) (h : 4 ≤ m.size) (kind off ord : UInt64) : Mem :=
  (((m.set 0 0 (by simp; omega)).set 1 kind (by simp; omega)).set 2 off (by simp; omega)).set
    3 ord (by simp; omega)

theorem answer_quiet {m : Mem} (h : 4 ≤ m.size) (kind off ord : UInt64) :
    Quiet m (answer m h kind off ord) := by
  refine ⟨by simp [answer], fun q hq => ?_⟩
  simp only [answer, Mem.read_set, UInt64.reduceToNat]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-! ## Finding a root -/

/-- Address of the first word of root `r` in the table. -/
@[inline] def row (r : UInt64) : UInt64 := 6 + (r + r + r)

theorem Wf.row {m : Mem} (h : Wf m) {r : UInt64} (hr : r.toNat < count m) :
    (row r).toNat = 6 + 3 * r.toNat ∧ (row r + 1).toNat = 7 + 3 * r.toNat ∧
      (row r + 2).toNat = 8 + 3 * r.toNat ∧ 8 + 3 * r.toNat < m.size := by
  have := h.few; have := h.table
  have e : (BlockTree.row r).toNat = 6 + 3 * r.toNat := by
    unfold BlockTree.row; simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  refine ⟨e, ?_, ?_, by omega⟩ <;> rw [UInt64.toNat_add, e] <;> simp <;> omega

/-- Root `r` contains the offset. -/
noncomputable def Contains (m : Mem) (r off : Nat) : Prop :=
  offsetOf m r ≤ off ∧ off < offsetOf m r + 2 ^ (levelOf m r + minOf m)

/-- The order of root `r`. -/
theorem Wf.rootOrder {m : Mem} (h : Wf m) {r : Nat} (hr : r < count m) :
    (m.read (7 + 3 * r) + m.read 4).toNat = levelOf m r + minOf m := by
  have := h.order r hr
  unfold levelOf minOf at *
  rw [UInt64.toNat_add]; omega

theorem toNat_sub {a b : UInt64} (h : b ≤ a) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le _ _ h

theorem toNat_shr {a b : UInt64} (h : b.toNat < 64) : (a >>> b).toNat = a.toNat / 2 ^ b.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]

theorem Wf.contains_iff {m : Mem} (h : Wf m) {r : Nat} (hr : r < count m) (off : UInt64) :
    (m.read (6 + 3 * r) ≤ off ∧ (off - m.read (6 + 3 * r)) >>> (m.read (7 + 3 * r) + m.read 4) = 0) ↔
      Contains m r off.toNat := by
  have ho := h.rootOrder hr
  have := h.order r hr
  unfold Contains
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (m.read (6 + 3 * r)).toNat ≤ off.toNat := h1
    have h2 := congrArg UInt64.toNat h2
    rw [toNat_shr (by omega), toNat_sub h1, ho] at h2
    simp only [UInt64.reduceToNat, Nat.div_eq_zero_iff] at h2
    have := Nat.two_pow_pos (levelOf m r + minOf m)
    unfold offsetOf
    refine ⟨h1', by omega⟩
  · rintro ⟨h1, h2⟩
    have h1' : m.read (6 + 3 * r) ≤ off := h1
    refine ⟨h1', UInt64.toNat_inj.mp ?_⟩
    rw [toNat_shr (by omega), toNat_sub h1', ho]
    unfold offsetOf at h1 h2
    exact Nat.div_eq_of_lt (by omega)

/-- The first root from `r` on that contains an offset, or the number of roots. -/
def findRoot (m : Mem) (h : Wf m) (off r : UInt64) : UInt64 :=
  if hr : r < m.get 5 (by have := h.table; simp; omega) then
    have hr' : r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have ha := h.row hr'
    let x := m.get (row r) (by omega)
    let o := m.get (row r + 1) (by omega) + m.get 4 (by have := h.table; simp; omega)
    if x ≤ off ∧ (off - x) >>> o = 0 then r else findRoot m h off (r + 1)
  else r
termination_by (count m) - r.toNat
decreasing_by
  have := h.few
  rw [UInt64.toNat_add]; simp; omega

theorem findRoot_spec {m : Mem} (h : Wf m) (off r : UInt64) (hr : r.toNat ≤ count m) :
    (findRoot m h off r).toNat ≤ count m ∧
    ((findRoot m h off r).toNat < count m → Contains m (findRoot m h off r).toNat off.toNat) ∧
    (count m ≤ (findRoot m h off r).toNat → ∀ s, r.toNat ≤ s → s < count m →
      ¬ Contains m s off.toNat) := by
  induction r using findRoot.induct (m := m) (h := h) (off := off) with
  | case1 r hr0 hr' ha x o hc =>
    rw [findRoot, dite_eq_left hr0, ite_eq_left hc]
    refine ⟨hr, fun _ => ?_, fun h' => by omega⟩
    simpa [x, o, ha.1, ha.2.1, ← h.contains_iff hr'] using hc
  | case2 r hr0 hr' ha x o hc ih =>
    have := h.few
    have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [findRoot, dite_eq_left hr0, ite_eq_right hc]
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    refine ⟨h1, h2, fun h' s hs1 hs2 => ?_⟩
    rcases Nat.eq_or_lt_of_le hs1 with e' | e'
    · subst e'
      simpa [x, o, ha.1, ha.2.1, ← h.contains_iff hr'] using hc
    · exact h3 h' s (by omega) hs2
  | case3 r hr0 =>
    have hr' : ¬ r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr0
    rw [findRoot, dite_eq_right hr0]
    exact ⟨hr, fun h' => absurd h' hr', fun _ s h1 h2 => by omega⟩

/-- Where a block of order `ord` would be in root `r`, which contains its offset: the number
of its node. -/
theorem Wf.nodeOf {m : Mem} (h : Wf m) {r : Nat} (hr : r < count m) {off ord : UInt64}
    (hc : Contains m r off.toNat)
    (h1 : m.read 4 ≤ ord ∧ ord - m.read 4 ≤ m.read (7 + 3 * r)) :
    (ord - m.read 4).toNat = ord.toNat - minOf m ∧
    ((off - m.read (6 + 3 * r)) >>> ord).toNat = (off.toNat - offsetOf m r) / 2 ^ ord.toNat ∧
    (off.toNat - offsetOf m r) / 2 ^ ord.toNat < 2 ^ (levelOf m r - (ord.toNat - minOf m)) ∧
    (single (m.read (7 + 3 * r) - (ord - m.read 4)) + (off - m.read (6 + 3 * r)) >>> ord).toNat =
      2 ^ (levelOf m r - (ord.toNat - minOf m)) + (off.toNat - offsetOf m r) / 2 ^ ord.toNat := by
  have ho := h.order _ hr
  have hl := (h.room _ hr).level
  have h1a : minOf m ≤ ord.toNat := h1.1
  have ek : (ord - m.read 4).toNat = ord.toNat - minOf m := toNat_sub h1.1
  have hk : ord.toNat - minOf m ≤ levelOf m r := by rw [← ek]; exact h1.2
  have hxo : m.read (6 + 3 * r) ≤ off := hc.1
  have eq : ((off - m.read (6 + 3 * r)) >>> ord).toNat =
      (off.toNat - offsetOf m r) / 2 ^ ord.toNat := by
    rw [toNat_shr (by omega), toNat_sub hxo]; rfl
  have hn : (off.toNat - offsetOf m r) / 2 ^ ord.toNat <
      2 ^ (levelOf m r - (ord.toNat - minOf m)) := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [← Nat.pow_add, show ord.toNat + (levelOf m r - (ord.toNat - minOf m)) =
      levelOf m r + minOf m by omega]
    have := hc.1; have := hc.2; have := Nat.two_pow_pos (levelOf m r + minOf m); omega
  have e1 : (m.read (7 + 3 * r) - (ord - m.read 4)).toNat =
      levelOf m r - (ord.toNat - minOf m) := by rw [toNat_sub h1.2, ek]; rfl
  have : 2 ^ (levelOf m r - (ord.toNat - minOf m)) ≤ 2 ^ 30 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨ek, eq, hn, ?_⟩
  rw [UInt64.toNat_add, toNat_single (by omega), e1, eq]; omega

/-- That node is in the tree. -/
theorem Wf.inTree {m : Mem} (h : Wf m) {r : Nat} (hr : r < count m) {off ord : UInt64}
    (hc : Contains m r off.toNat)
    (h1 : m.read 4 ≤ ord ∧ ord - m.read 4 ≤ m.read (7 + 3 * r)) :
    InTree (single (m.read (7 + 3 * r) - (ord - m.read 4)) +
      (off - m.read (6 + 3 * r)) >>> ord).toNat (ord - m.read 4).toNat (levelOf m r) := by
  obtain ⟨e1, -, e3, e4⟩ := h.nodeOf hr hc h1
  refine ⟨h1.2, ?_⟩
  rw [e4, e1, Nat.pow_succ]; omega

/-! ## Making a step -/

/-- The status of a step that does not fit. -/
@[inline] def refusal (kind : UInt64) : UInt64 := if kind < 3 then 4 else 5

/-- Makes a step in root `r`, which contains the offset. -/
@[inline] def commitIn (m : Mem) (h : Wf m) (r : UInt64) (hr : r.toNat < count m)
    (kind off ord : UInt64) (hc : Contains m r.toNat off.toNat) : Mem :=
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
      if fits m a j k l kind hr1 hj then
        let m' := refresh (edit m a j k l kind hr1 hj) a j k l
          (by have : (edit m a j k l kind hr1 hj).size = m.size := edit_size ..
              exact ⟨by rw [this]; exact hr1.size, hr1.word, hr1.level⟩) hj
        status m' (by simp only [m']; rw [refresh_size, edit_size]; exact hs) 0
      else status m hs (refusal kind)
    else status m hs (refusal kind)
  else status m hs (refusal kind)

theorem wellFormed_shift {m₀ : Nat} (t : Tree) : ∀ {l : Nat}, t.WellFormed 0 l →
    t.WellFormed m₀ (l + m₀) := by
  induction t with
  | free | live => intro l _; exact Nat.le_add_left ..
  | node u v hu hv =>
    intro l h
    have h0 := h.1
    have e : l + m₀ - 1 = l - 1 + m₀ := by omega
    exact ⟨by omega, by rw [e]; exact hu h.2.1, by rw [e]; exact hv h.2.2⟩

theorem nodeWord_ne_zero {l : Nat} (hl : l ≤ 30) (t : Tree) : nodeWord l t ≠ 0 := by
  intro e
  have := tag_nodeWord hl t
  rw [e] at this
  cases t <;> simp [tag, treeTag] at this

/-- A node's number and its offset name the same place: either a node of the
tree, or a word that is 0 and a block that is no node. -/
theorem locate {m : Mem} {a l x m₀ n k : Nat} {t : Tree} (hm : Holds m a 1 l t) (hl : l ≤ 30)
    (hk : k ≤ l) (hn : n < 2 ^ (l - k)) :
    (∃ s c, Focus m₀ 1 l x t (2 ^ (l - k) + n) k (x + n * 2 ^ (k + m₀)) s c) ∨
      m.read (a + (2 ^ (l - k) + n)) = 0 ∧
        ∀ f, t.update ⟨x + n * 2 ^ (k + m₀), k + m₀⟩ f x (l + m₀) = none := by
  by_cases h0 : m.read (a + (2 ^ (l - k) + n)) = 0
  · refine .inr ⟨h0, fun f => ?_⟩
    cases hu : t.update ⟨x + n * 2 ^ (k + m₀), k + m₀⟩ f x (l + m₀) with
    | none => rfl
    | some t' =>
      obtain ⟨j, k', s, c, e, hf⟩ := Focus.of_update (i := 1) t (wellFormed_shift t hm.fits) hu
      simp only at e
      obtain rfl : k' = k := by omega
      obtain ⟨n', h1, h2, h3⟩ := hf.place
      have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (Nat.add_left_cancel h3)
      subst this
      have hh := (hf.holds hm).top
      rw [h2, Nat.one_mul, h0] at hh
      exact absurd hh.symm (nodeWord_ne_zero (by omega) s)
  · refine .inl ?_
    have e : (2 ^ (l - k) + n) / 2 ^ (l - k) = 1 := by
      rw [Nat.add_div_left _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hn]
    obtain ⟨y, s, c, hf⟩ := Focus.of_word (m₀ := m₀) (x := x) t hm hk e h0
    obtain ⟨n', _, h2, h3⟩ := hf.place
    rw [Nat.one_mul] at h2
    obtain rfl : n = n' := by omega
    rw [← h3]; exact ⟨s, c, hf⟩

/-- What a step did to root `r`'s memory: what the specification's step does to
its tree, or nothing. -/
def Made (m m' : Mem) (r : Nat) (kind : UInt64) (b : Block) : Prop :=
  match (treeOf m r).update b ((stepOf kind b).apply (minOf m)) (offsetOf m r)
      (levelOf m r + minOf m) with
  | some t => Wf m' ∧ (m'.read 0).toNat = 0 ∧
      stateOf m' = { stateOf m with roots := (stateOf m).roots.set r (rootOf m r, t) }
  | none => Quiet m m' ∧ m'.read 0 = refusal kind

theorem fits_zero (m : Mem) (a j k l kind : UInt64) (h : Room m a.toNat l.toNat)
    (hj : InTree j.toNat k.toNat l.toNat) (h0 : m.read (a.toNat + j.toNat) = 0) :
    fits m a j k l kind h hj = false := by
  have ha := h.addr rfl rfl hj.lt
  have e : tag 0 = 0 := by decide
  have e1 : ¬ (0 : UInt64) = 1 := by decide
  have e2 : ¬ (0 : UInt64) = 2 := by decide
  have e3 : ¬ (0 : UInt64) = 3 := by decide
  unfold fits
  simp only [Mem.get_eq, ha.1, h0, e, e1, e2, e3, decide_false, Bool.false_and]
  repeat' split
  all_goals rfl

theorem commitIn_spec {m : Mem} (h : Wf m) (r : UInt64) (hr : r.toNat < count m)
    (kind off ord : UInt64) (hc : Contains m r.toNat off.toNat) :
    Made m (commitIn m h r hr kind off ord hc) r.toNat kind ⟨off.toNat, ord.toNat⟩ := by
  have ha := h.row hr
  have ho := h.order _ hr
  have hm := h.room _ hr
  have hh := h.holds _ hr
  have en : (m.read 4).toNat = minOf m := rfl
  have el : (m.read (7 + 3 * r.toNat)).toNat = levelOf m r.toNat := rfl
  have ea : (m.read (8 + 3 * r.toNat)).toNat = baseOf m r.toNat := rfl
  have ex : (m.read (6 + 3 * r.toNat)).toNat = offsetOf m r.toNat := rfl
  have hxo : m.read (6 + 3 * r.toNat) ≤ off := hc.1
  -- a step that names no place in the root changes nothing
  have none_of : (∀ n, off.toNat = offsetOf m r.toNat + n * 2 ^ ord.toNat →
      ¬ (minOf m ≤ ord.toNat ∧ ord.toNat ≤ levelOf m r.toNat + minOf m)) →
      Made m (status m (by omega) (refusal kind)) r.toNat kind ⟨off.toNat, ord.toNat⟩ := by
    intro hno
    unfold Made
    split
    next t' hu =>
      obtain ⟨j, k, s, c, e, hf⟩ := Focus.of_update (i := 1) _ (wellFormed_shift _ hh.fits) hu
      obtain ⟨n, _, _, h3⟩ := hf.place
      have := hf.level
      simp only at e h3
      exact absurd ⟨by omega, by omega⟩ (hno n (by rw [← e]; exact h3))
    next => exact ⟨status_quiet .., read_status ..⟩
  unfold commitIn
  simp only [Mem.get_eq, ha.1, ha.2.1, ha.2.2.1, UInt64.reduceToNat]
  split
  next h1 =>
    have h1a : minOf m ≤ ord.toNat := h1.1
    obtain ⟨ek, eq, hn, ej⟩ := h.nodeOf hr hc h1
    have hk : ord.toNat - minOf m ≤ levelOf m r.toNat := by rw [← ek]; exact h1.2
    have hoff := hc.1
    split
    next h2 =>
      have h2' := congrArg UInt64.toNat h2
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
      · have hu := hf.update ((stepOf kind ⟨off.toNat, ord.toNat⟩).apply (minOf m))
        rw [← eb] at hu
        have R : Room m (m.read (8 + 3 * r.toNat)).toNat (m.read (7 + 3 * r.toNat)).toNat := by
          rw [ea, el]; exact hm
        have J := hf.inTree
        rw [← ej, ← ek, ← el] at J
        have es := edit_spec (m₀ := minOf m) (b := ⟨off.toNat, ord.toNat⟩) m
          (m.read (8 + 3 * r.toNat)) (single (m.read (7 + 3 * r.toNat) - (ord - m.read 4)) +
          (off - m.read (6 + 3 * r.toNat)) >>> ord) (ord - m.read 4) (m.read (7 + 3 * r.toNat)) kind
          R J (by rw [ej]; have := Nat.two_pow_pos (levelOf m r.toNat - (ord.toNat - minOf m)); omega)
          (by rw [ek]; simp only; omega) (s := s) (by rw [ea, ej, ek]; exact hf.holds hh)
        cases ha : (stepOf kind ⟨off.toNat, ord.toNat⟩).apply (minOf m) s with
        | none =>
          simp only [ha] at es
          rw [ite_eq_right (by rw [es]; decide)]
          unfold Made
          rw [hu, ha]
          exact ⟨status_quiet .., read_status ..⟩
        | some s' =>
          simp only [ha] at es
          rw [ite_eq_left es.1]
          unfold Made
          rw [hu, ha]
          simp only [Option.map_some]
          have rs := refresh_spec (m₀ := minOf m) (x := offsetOf m r.toNat) (t := treeOf m r.toNat)
            (m0 := m) _ (m.read (8 + 3 * r.toNat)) _ _ (m.read (7 + 3 * r.toNat))
            ⟨by rw [edit_size]; exact R.size, R.word, R.level⟩ J
            (by rw [ea, el]; exact hh) (by rw [el, ej, ek]; exact hf)
            es.2.2 es.2.1
          have w := h.replace hr rs.2 rs.1
          have w' := w.1.quiet (status_quiet (by have := w.1.table; omega) 0)
          exact ⟨w'.1, by rw [read_status]; rfl, w'.2.trans w.2⟩
      · rw [ite_eq_right]
        · unfold Made
          rw [eb, hu]
          exact ⟨status_quiet .., read_status ..⟩
        · rw [fits_zero _ _ _ _ _ _ _ _ (by rw [ea, ej]; exact h0)]; decide
    next h2 =>
      refine none_of fun n hn _ => h2 (UInt64.toNat_inj.mp ?_)
      rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show ord.toNat < 64 by omega), eq,
        toNat_sub hxo, ex, Nat.shiftLeft_eq, show off.toNat - offsetOf m r.toNat = n * 2 ^ ord.toNat
          by omega, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      exact Nat.mod_eq_of_lt (by have := off.toNat_lt; omega)
  next h1 =>
    refine none_of fun n _ hb => h1 ?_
    have : m.read 4 ≤ ord := hb.1
    exact ⟨this, by rw [UInt64.le_iff_toNat_le, toNat_sub this, el, en]; omega⟩

theorem Made.wf {m m' : Mem} (h : Wf m) {r : Nat} {kind : UInt64} {b : Block}
    (hm : Made m m' r kind b) : Wf m' := by
  unfold Made at hm
  split at hm
  · exact hm.1
  · exact (h.quiet hm.1).1

/-- Makes one step of a kind on a block: 0 take, 1 split, 2 merge, 3 release. -/
@[export cada_tree_commit]
def commit (p : BlockTree) (kind off ord : UInt64) : BlockTree :=
  have hs : 4 ≤ p.mem.size := by have := p.wf.table; omega
  let r := findRoot p.mem p.wf off 0
  have hf := findRoot_spec p.wf off 0 (by simp)
  if hr : r < p.mem.get 5 (by have := p.wf.table; simp; omega) then
    have hr' : r.toNat < count p.mem := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    ⟨commitIn p.mem p.wf r hr' kind off ord (hf.2.1 hr'),
      (commitIn_spec p.wf r hr' kind off ord (hf.2.1 hr')).wf p.wf⟩
  else ⟨status p.mem hs (refusal kind), (p.wf.quiet (status_quiet hs _)).1⟩

end Cada.Core.BlockTree

-- SPDX-License-Identifier: MIT
import Cada.Core.PoolStart
import Cada.Core.PoolGive
import Cada.Core.PoolRun
import Cada.Core.PoolEnd
import Cada.Core.PoolClose
import Cada.Spec.Pool
import Cada.Theorems.Pool

/-!
# Slot pool: the core meets its specification

`state` reads a pool's words as the specification's state. Each theorem here says
that running a compiled call and then reading the result is the same as reading
first and then taking the specification's step: `take_eq`, `takeMany_eq`, `takeRun_eq`,
`resolve_eq`, `releaseHandle_eq`, `releaseMany_eq`, `close_eq`, `reuse_eq`,
`nextUsed_eq`, `releaseAll_eq` and `start_eq`. `run_eq` carries
that through any sequence of calls, so every theorem about the specification's
runs holds for the memory the compiled code leaves behind.
-/

namespace Cada.Core.Pool

open Cada.Pool (Slot Handle Refusal Reply Request State)

noncomputable section

/-! ## Reading the memory -/

/-- The slot a word stands for. -/
def slotOf (w : UInt64) : Slot :=
  if w.toNat % 2 = 1 then .live (w.toNat / 2)
  else if w.toNat < 2 ^ 49 then .free (w.toNat / 2)
  else if w.toNat < 2 ^ 50 then .retired else .closed ((w.toNat - 2 ^ 50) / 2)

/-- The specification's state that the memory stands for. -/
def stateOf (m : Mem) : State :=
  ⟨.tagged (lastGen m), (List.range (cap m)).map fun i => slotOf (m.read (22 + i))⟩

/-- The specification's state that a pool stands for. -/
def Pool.state (p : Pool) : State := stateOf p.mem

/-- The status of the last call. -/
def Pool.lastStatus (p : Pool) : Nat := (p.mem.read 0).toNat

/-- The answer of the last call. -/
def Pool.lastAnswer (p : Pool) : Nat := (p.mem.read 1).toNat

/-- The handles of the last batch. -/
def Pool.lastBatch (p : Pool) : List Handle :=
  (List.range p.lastAnswer).map fun t => .decode (p.mem.read (batchAt p.mem + t)).toNat

/-- The batch limit, fixed at start. -/
def Pool.limit (p : Pool) : Nat := batch p.mem

/-- The name, fixed at start. -/
def Pool.name (p : Pool) : Nat := (p.mem.read 4).toNat

theorem getElem?_stateOf (m : Mem) (i : Nat) : (stateOf m).slots[i]? =
    if i < cap m then some (slotOf (m.read (22 + i))) else none := by
  simp only [stateOf, List.getElem?_map]
  by_cases h : i < cap m
  · simp [h]
  · simp [h]

theorem isFree_slotOf (w : UInt64) : (slotOf w).isFree = freeWord w := by
  unfold slotOf freeWord
  by_cases h1 : w.toNat % 2 = 1
  · rw [ite_eq_left h1]; simp [Slot.isFree]; omega
  · by_cases h2 : w.toNat < 2 ^ 49
    · rw [ite_eq_right h1, ite_eq_left h2]
      rw [decide_eq_true ⟨by omega, h2⟩]; rfl
    · rw [ite_eq_right h1, ite_eq_right h2]
      rw [decide_eq_false (fun h => h2 h.2)]; split <;> rfl

/-- Memories that agree on the words fixed at start and the slots stand for the same
state. -/
theorem stateOf_congr {m m' : Mem} (hc : cap m' = cap m) (h3 : m'.read 3 = m.read 3)
    (hs : ∀ i < cap m, m'.read (22 + i) = m.read (22 + i)) : stateOf m' = stateOf m := by
  unfold stateOf lastGen
  rw [hc, h3]
  congr 1
  exact List.map_congr_left fun i hi => by rw [hs i (List.mem_range.mp hi)]

/-- Memories that differ in one slot stand for states that differ in that slot. -/
theorem stateOf_set {m m' : Mem} {i : Nat} {w : UInt64} (hc : cap m' = cap m)
    (h3 : m'.read 3 = m.read 3)
    (hs : ∀ j < cap m, m'.read (22 + j) = if j = i then w else m.read (22 + j)) :
    stateOf m' = { stateOf m with slots := (stateOf m).slots.set i (slotOf w) } := by
  have e : (stateOf m').slots = (stateOf m).slots.set i (slotOf w) := by
    apply List.ext_getElem?
    intro j
    rw [getElem?_stateOf, hc, List.getElem?_set, getElem?_stateOf]
    have hl : (stateOf m).slots.length = cap m := by simp [stateOf]
    rw [hl]
    by_cases hj : j < cap m
    · rw [ite_eq_left hj, hs j hj, ite_eq_left hj]
      by_cases e : j = i
      · subst e; simp [hj]
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
    · by_cases e : i = j
      · subst e; simp [hj]
      · simp [hj, e]
  have ek : (stateOf m').kind = (stateOf m).kind := by simp only [stateOf, lastGen, h3]
  show _ = State.mk (stateOf m).kind _
  rw [← e, ← ek]

@[simp] theorem state_status (p : Pool) (v : UInt64) : (p.status v).state = p.state := by
  have r : ∀ x, 2 ≤ x → (p.status v).mem.read x = p.mem.read x := by
    intro x hx; simp only [Pool.status, Mem.read_set,
      UInt64.reduceToNat]; rw [ite_eq_right (by omega)]
  exact stateOf_congr (by unfold cap; rw [r 2 (by omega)]) (r 3 (by omega)) fun i _ => r _ (by omega)

@[simp] theorem state_answer (p : Pool) (v : UInt64) : (p.answer v).state = p.state := by
  have r : ∀ x, 2 ≤ x → (p.answer v).mem.read x = p.mem.read x := by
    intro x hx; simp only [Pool.answer, Mem.read_set,
      UInt64.reduceToNat]; rw [ite_eq_right (by omega)]
  exact stateOf_congr (by unfold cap; rw [r 2 (by omega)]) (r 3 (by omega)) fun i _ => r _ (by omega)

theorem read_status (p : Pool) (v : UInt64) (x : Nat) :
    (p.status v).mem.read x = if x = 0 then v else p.mem.read x := by
  simp only [Pool.status, Mem.read_set, UInt64.reduceToNat]

theorem read_answer (p : Pool) (v : UInt64) (x : Nat) :
    (p.answer v).mem.read x = if x = 1 then v else p.mem.read x := by
  simp only [Pool.answer, Mem.read_set, UInt64.reduceToNat]

@[simp] theorem lastStatus_status (p : Pool) (v : UInt64) :
    (p.status v).lastStatus = v.toNat := by simp [Pool.lastStatus, read_status]

@[simp] theorem lastAnswer_status (p : Pool) (v : UInt64) :
    (p.status v).lastAnswer = p.lastAnswer := by simp [Pool.lastAnswer, read_status]

@[simp] theorem lastAnswer_answer (p : Pool) (v : UInt64) :
    (p.answer v).lastAnswer = v.toNat := by simp [Pool.lastAnswer, read_answer]

@[simp] theorem limit_status (p : Pool) (v : UInt64) : (p.status v).limit = p.limit := by
  simp [Pool.limit, batch, read_status]

@[simp] theorem limit_answer (p : Pool) (v : UInt64) : (p.answer v).limit = p.limit := by
  simp [Pool.limit, batch, read_answer]

@[simp] theorem lastBatch_status (p : Pool) (v : UInt64) :
    (p.status v).lastBatch = p.lastBatch := by
  have e : batchAt (p.status v).mem = batchAt p.mem := by simp [batchAt, cap, read_status]
  unfold Pool.lastBatch
  rw [lastAnswer_status, e]
  refine List.map_congr_left fun t _ => ?_
  rw [read_status, ite_eq_right (by unfold batchAt; omega)]

/-! ## Taking -/

/-- The top word is 0 exactly when the specification finds no free slot. -/
theorem top_zero_iff (p : Pool) :
    p.mem.read 5 = 0 ↔ p.state.slots.findIdx? Slot.isFree = none := by
  rw [p.wf.index.empty_iff, List.findIdx?_eq_none_iff]
  constructor
  · intro h x hx
    simp only [Pool.state, stateOf, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [isFree_slotOf]; exact h i hi
  · intro h i hi
    rw [← isFree_slotOf]
    exact h _ (by simp only [Pool.state, stateOf, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩)

theorem decode_handle {w i : Nat} (hi : i < 65536) : Handle.decode (w * 65536 + i) = ⟨i, w⟩ := by
  unfold Handle.decode Cada.Pool.maxCapacity
  congr 1 <;> omega

/-- What a free slot's word stands for, before and after it is taken. -/
theorem slotOf_taken {m : Mem} {i : Nat} (hi : i < cap m)
    (hf : freeWord (m.read (22 + i)) = true) :
    (stateOf m).slots[i]? = some (.free ((m.read (22 + i)).toNat / 2)) ∧
      slotOf (m.read (22 + i) + 1) = .live ((m.read (22 + i)).toNat / 2) := by
  have hfw : (m.read (22 + i)).toNat % 2 = 0 ∧ (m.read (22 + i)).toNat < 2 ^ 49 := by
    simpa [freeWord] using hf
  refine ⟨?_, ?_⟩
  · rw [getElem?_stateOf, ite_eq_left hi]
    unfold slotOf; rw [ite_eq_right (by omega), ite_eq_left hfw.2]
  · have e : (m.read (22 + i) + 1).toNat = (m.read (22 + i)).toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    unfold slotOf; rw [e, ite_eq_left (by omega)]
    congr 1; omega

/-- One slot taken by the core is the slot the specification takes. -/
theorem take_of_handed {m m' : Mem} {i dst : Nat} (h : Handed m m' i dst)
    (hle : cap m ≤ 65536) (hd : dst ≠ 2 ∧ dst ≠ 3)
    (hlow : ∀ j < i, freeWord (m.read (22 + j)) = false) :
    Cada.Pool.take (stateOf m) = .ok (.decode (m'.read dst).toNat, stateOf m') := by
  obtain ⟨hi, hf⟩ := h.was
  have hc : cap m' = cap m := by unfold cap; rw [h.frame 2 hd.1.symm (.inl (by omega))]
  have h3 := h.frame 3 hd.2.symm (.inl (by omega))
  have hl : (stateOf m).slots.length = cap m := by simp [stateOf]
  have hfind : (stateOf m).slots.findIdx? Slot.isFree = some i := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨by omega, ?_, fun j hj => ?_⟩
    · have := getElem?_stateOf m i
      rw [ite_eq_left hi, List.getElem?_eq_getElem (by omega)] at this
      rw [Option.some.inj this, isFree_slotOf]; exact hf
    · have := getElem?_stateOf m j
      rw [ite_eq_left (by omega), List.getElem?_eq_getElem (by omega)] at this
      rw [Option.some.inj this, isFree_slotOf, hlow j hj]; simp
  obtain ⟨hslot, hnew⟩ := slotOf_taken hi hf
  unfold Cada.Pool.take
  rw [hfind]
  simp only [hslot]
  rw [stateOf_set hc h3 h.slots, hnew, h.handle, decode_handle (by omega)]

/-- What `take` answers. -/
def Pool.takeReply (p : Pool) : Reply :=
  if p.lastStatus = 0 then .taken [.decode p.lastAnswer] else .refused .exhausted

/-- The lowest slot left in the word is the lowest there is. -/
theorem Filling.lowest_free {m : Mem} {j w : UInt64} (h : Filling m j w) (hw : w ≠ 0) :
    ∀ i < 64 * j.toNat + (lowest w).toNat, freeWord (m.read (22 + i)) = false := by
  intro i hi
  obtain ⟨-, h2, -⟩ := h.slot_at hw
  obtain ⟨l1, -, l3⟩ := lowest_spec hw
  by_cases hj : i / 64 < j.toNat
  · exact h.low i (by omega) hj
  · have e := h.left (i - 64 * j.toNat) (by omega)
    rw [l3 _ (by omega), show 64 * j.toNat + (i - 64 * j.toNat) = i by omega,
      decide_eq_true (show i < cap m by omega)] at e
    simpa using e.symm

/-- Writing the index changes nothing that the state is read from. -/
theorem state_settle {m : Mem} {leaves j w : UInt64} (h : Filling m j w)
    (hl : leaves = 22 + m.read 2) : (settle m leaves j w h hl).state = stateOf m :=
  stateOf_congr (h.settle_fixed hl).2.1 (h.settle_fixed hl).1 (h.leave hl).2.2.1

theorem take_eq (p : Pool) :
    Cada.Pool.exec p.state .take = ((take p).state, (take p).takeReply) := by
  by_cases h0 : p.mem.read 5 = 0
  · have e : take p = p.status 1 := by
      unfold take; rw [dite_eq_right (by simpa using h0)]
    have ht : Cada.Pool.take p.state = .error .exhausted := by
      unfold Cada.Pool.take; rw [(top_zero_iff p).mp h0]
    rw [e]
    simp [Cada.Pool.exec, ht, Pool.takeReply]
  · have hl : 22 + p.mem.get 2 (by have := p.wf.index.size_gt; simp; omega) =
        22 + p.mem.read 2 := by simp only [Mem.get_eq, UInt64.reduceToNat]
    have h := p.wf.enter hl h0
    have hw := leafAt_ne p.wf hl h0
    have hd : (1 : UInt64).toNat < p.mem.size := by
      have := p.wf.index.size_gt; simp; omega
    have s := hand_spec h hw 1 hd (.inl rfl)
    have f := s.1.fixed (.inl rfl)
    have hl' : 22 + p.mem.get 2 (by have := p.wf.index.size_gt; simp; omega) =
        22 + (hand p.mem _ _ h hw 1 hd).read 2 :=
      hl.trans (congrArg (22 + ·) (UInt64.toNat_inj.mp f.2.1).symm)
    have e : take p = (settle _ _ _ _ s.2 hl').status 0 := by
      unfold take; rw [dite_eq_left (by simpa using h0)]
    have ht : Cada.Pool.take p.state = _ :=
      take_of_handed s.1 p.wf.index.le (by decide) (h.lowest_free hw)
    have h1 : (settle _ _ _ _ s.2 hl').lastAnswer = _ :=
      congrArg UInt64.toNat ((s.2.leave hl').2.2.2 1 (.inl (by omega)))
    rw [e]
    simp only [Cada.Pool.exec, ht, Pool.takeReply, state_status, lastStatus_status,
      lastAnswer_status, state_settle, h1]
    rfl

/-- What the batch loop leaves behind, against the specification's own loop. -/
theorem drain_spec (m : Mem) (leaves j w : UInt64) (h : Filling m j w)
    (hl : leaves = 22 + m.read 2) (base n t : UInt64) (hb : base.toNat = batchAt m)
    (hn : n.toNat ≤ batch m) (ht : t.toNat ≤ n.toNat) :
    let r := Cada.Pool.takeUpTo (stateOf m) (n.toNat - t.toNat)
    let q := drain m leaves j w h hl base n t hb hn
    q.state = r.2 ∧ q.lastAnswer = t.toNat + r.1.length ∧
      (∀ k (h : k < r.1.length),
        Handle.decode (q.mem.read (batchAt m + t.toNat + k)).toNat = r.1[k]) ∧
      (∀ x, batchAt m ≤ x → x < batchAt m + t.toNat → q.mem.read x = m.read x) ∧
      batchAt q.mem = batchAt m ∧ q.limit = batch m := by
  induction m, j, w, h, hl, t, hb, hn using drain.induct (leaves := leaves) (base := base) (n := n) with
  | case1 m j w h hl t hb hn h1 hw h1' hs hbl hr ea hd s f ih =>
    have e1 : (t + 1).toNat = t.toNat + 1 := by
      have := n.toNat_lt; rw [UInt64.toNat_add]; simp; omega
    have step := take_of_handed s.1 hs.1 (by unfold batchAt at hb; omega) (h.lowest_free hw)
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih (by omega)
    rw [drain, dite_eq_left h1, dite_eq_left hw,
      show n.toNat - t.toNat = (n.toNat - (t + 1).toNat) + 1 by omega]
    simp only [Cada.Pool.takeUpTo, step]
    rw [f.2.2.2] at i3 i4 i5
    refine ⟨i1, by rw [i2, e1, List.length_cons]; omega, ?_, ?_, i5, i6.trans f.2.2.1⟩
    · intro k hk
      cases k with
      | zero =>
        have := i4 (batchAt m + t.toNat) (by omega) (by omega)
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [this, show batchAt m + t.toNat = (base + t).toNat by omega]
      | succ k =>
        have := i3 k (by simpa using hk)
        simp only [List.getElem_cons_succ]
        rw [← this, e1, show batchAt m + t.toNat + (k + 1) =
          batchAt m + (t.toNat + 1) + k by omega]
    · intro x hx1 hx2
      rw [i4 x hx1 (by omega)]
      exact s.1.frame x (by omega) (.inr hx1)
  | case2 m j w h hl t hb hn h1 hw p f hl' h0' h0 e ih =>
    have hp : stateOf p.mem = stateOf m := state_settle h hl
    have hx : ∀ x, batchAt m ≤ x → p.mem.read x = m.read x := fun x hx =>
      (h.leave hl).2.2.2 x (.inr hx)
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih ht
    rw [drain, dite_eq_left h1, dite_eq_right hw, dite_eq_left h0']
    rw [show batchAt p.mem = batchAt m from f.2.2.2] at i3 i4 i5
    rw [hp] at i1 i2 i3
    exact ⟨i1, i2, i3, fun x h1 h2 => (i4 x h1 h2).trans (hx x h1), i5, i6.trans f.2.2.1⟩
  | case3 m j w h hl t hb hn h1 hw p f hl' h0' =>
    have h0 : p.mem.read 5 = 0 := by simpa using h0'
    have hp : p.state = stateOf m := state_settle h hl
    have ht' : Cada.Pool.take (stateOf m) = .error .exhausted := by
      unfold Cada.Pool.take; rw [← hp, (top_zero_iff p).mp h0]
    have eu : Cada.Pool.takeUpTo (stateOf m) (n.toNat - t.toNat) = ([], stateOf m) := by
      cases n.toNat - t.toNat with
      | zero => rfl
      | succ k => simp [Cada.Pool.takeUpTo, ht']
    rw [drain, dite_eq_left h1, dite_eq_right hw, dite_eq_right h0', eu]
    refine ⟨(state_answer _ _).trans hp, by simp, fun k h => by simp at h, fun x hx _ => ?_, ?_,
      (limit_answer _ _).trans f.2.2.1⟩
    · rw [read_answer, ite_eq_right (by unfold batchAt at hx; omega)]
      exact (h.leave hl).2.2.2 x (.inr hx)
    · refine Eq.trans ?_ f.2.2.2; simp only [batchAt, cap, read_answer]; rfl
  | case4 m j w h hl t hb hn h1 =>
    have h1' : ¬ t.toNat < n.toNat := h1
    have f := h.settle_fixed hl
    rw [drain, dite_eq_right h1, show n.toNat - t.toNat = 0 by omega]
    refine ⟨(state_answer _ _).trans (state_settle h hl), by simp [Cada.Pool.takeUpTo],
      fun k h => by simp [Cada.Pool.takeUpTo] at h, fun x hx _ => ?_, ?_,
      (limit_answer _ _).trans f.2.2.1⟩
    · rw [read_answer, ite_eq_right (by unfold batchAt at hx; omega)]
      exact (h.leave hl).2.2.2 x (.inr hx)
    · refine Eq.trans ?_ f.2.2.2; simp only [batchAt, cap, read_answer]; rfl

/-- What `takeMany` answers. -/
def Pool.takeManyReply (p : Pool) : Reply :=
  if p.lastStatus = 0 then .taken p.lastBatch else .refused .exhausted

theorem freeCount_zero_iff (p : Pool) : p.state.freeCount = 0 ↔ p.mem.read 5 = 0 := by
  rw [top_zero_iff, List.findIdx?_eq_none_iff, State.freeCount, List.countP_eq_zero]
  simp

/-- How many slots a batch call works on when asked for `n`. -/
theorem toNat_atMost (p : Pool) (n : UInt64) (h : 3 < p.mem.size) :
    (if n < (p.mem.get 3 h &&& 0xffff) + 1 then n else (p.mem.get 3 h &&& 0xffff) + 1).toNat =
      min n.toNat p.limit := by
  have hbn : ((p.mem.get 3 h &&& 0xffff) + 1).toNat = p.limit := by
    rw [Mem.get_eq]; exact toNat_batchOf _
  split
  next h => rw [UInt64.lt_iff_toNat_lt] at h; omega
  next h => rw [UInt64.lt_iff_toNat_lt] at h; omega

/-- The ways `takeMany` goes. -/
theorem takeMany_cases (p : Pool) (n : UInt64) :
    (min n.toNat p.limit = 0 ∧ takeMany p n = (p.answer 0).status 0) ∨
    (0 < min n.toNat p.limit ∧ p.mem.read 5 = 0 ∧ takeMany p n = p.status 1) ∨
    (0 < min n.toNat p.limit ∧ p.mem.read 5 ≠ 0 ∧ ∃ leaves j w h hl base k hb hn,
      k.toNat = min n.toNat p.limit ∧
      takeMany p n = (drain p.mem leaves j w h hl base k 0 hb hn).status 0) := by
  have hk := toNat_atMost p n (by have := p.wf.index.size_gt; omega)
  have hs := p.wf.index.size_gt
  unfold takeMany
  dsimp only
  by_cases h : (if n < (p.mem.get 3 (by simp; omega) &&& 0xffff) + 1 then n
      else (p.mem.get 3 (by simp; omega) &&& 0xffff) + 1) = 0
  · rw [dite_eq_left h]; rw [h] at hk; exact .inl ⟨hk.symm, rfl⟩
  · have h' : 0 < min n.toNat p.limit := by
      rw [← hk]; exact Nat.pos_of_ne_zero fun e => h (UInt64.toNat_inj.mp e)
    rw [dite_eq_right h]
    by_cases h0 : p.mem.get 5 (by simp; omega) = 0
    · rw [dite_eq_left h0]; exact .inr (.inl ⟨h', by simpa using h0, rfl⟩)
    · rw [dite_eq_right h0]
      exact .inr (.inr ⟨h', by simpa using h0, _, _, _, _, _, _, _, _, _, hk, rfl⟩)

/-- Asking for `n` slots takes what the specification takes when asked for `n`,
or for the batch limit if that is less. -/
theorem takeMany_eq (p : Pool) (n : UInt64) :
    Cada.Pool.exec p.state (.takeMany (min n.toNat p.limit)) =
      ((takeMany p n).state, (takeMany p n).takeManyReply) := by
  have hz := freeCount_zero_iff p
  rcases takeMany_cases p n with ⟨h, e⟩ | ⟨h, h0, e⟩ | ⟨h, h0, _, _, _, hf, hl, _, k, hb, hn, hk, e⟩
  · rw [e, h]
    simp [Cada.Pool.exec, Cada.Pool.takeMany, Cada.Pool.takeUpTo, Pool.takeManyReply,
      Pool.lastBatch]
  · have hm : Cada.Pool.takeMany p.state (min n.toNat p.limit) = .error .exhausted := by
      unfold Cada.Pool.takeMany
      rw [ite_eq_left ⟨h, hz.mpr h0⟩]
    rw [e]
    simp only [Cada.Pool.exec, hm]
    simp [Pool.takeManyReply]
  · have hm : Cada.Pool.takeMany p.state (min n.toNat p.limit) =
        .ok (Cada.Pool.takeUpTo p.state (min n.toNat p.limit)) := by
      unfold Cada.Pool.takeMany
      rw [ite_eq_right (fun x => h0 (hz.mp x.2))]
    obtain ⟨i1, i2, i3, -, i5, -⟩ := drain_spec p.mem _ _ _ hf hl _ k 0 hb hn (by simp)
    simp only [UInt64.toNat_zero, Nat.sub_zero, Nat.zero_add, Nat.add_zero, hk] at i1 i2 i3
    rw [e]
    simp only [Cada.Pool.exec, hm]
    simp only [state_status, i1, Pool.takeManyReply, lastStatus_status, lastBatch_status,
      UInt64.toNat_zero, ite_true]
    refine Prod.ext rfl (congrArg Reply.taken ?_)
    apply List.ext_getElem
    · simp only [Pool.lastBatch, i2, List.length_map, List.length_range]; rfl
    · intro j h1 h2
      simp only [Pool.lastBatch, List.getElem_map, List.getElem_range, i5]
      exact (i3 j h1).symm

/-! ## Consecutive slots -/

/-- The slot that `issueAt` takes is the one the specification takes. -/
theorem takeAt_of_handed {m m' : Mem} {i dst : Nat} (h : Handed m m' i dst)
    (hle : cap m ≤ 65536) (hd : dst ≠ 2 ∧ dst ≠ 3) :
    Cada.Pool.takeAt (stateOf m) i = .ok (.decode (m'.read dst).toNat, stateOf m') := by
  obtain ⟨hi, hf⟩ := h.was
  have hc : cap m' = cap m := by unfold cap; rw [h.frame 2 hd.1.symm (.inl (by omega))]
  have h3 := h.frame 3 hd.2.symm (.inl (by omega))
  obtain ⟨hslot, hnew⟩ := slotOf_taken hi hf
  unfold Cada.Pool.takeAt
  simp only [hslot]
  rw [stateOf_set hc h3 h.slots, hnew, h.handle, decode_handle (by omega)]

/-- What the loop over a run leaves behind, against the specification's own loop. -/
theorem issueRun_spec (p : Pool) (base i n t : UInt64) (hb : base.toNat = batchAt p.mem)
    (hn : n.toNat ≤ batch p.mem) (hf : ∀ s, t.toNat ≤ s → s < n.toNat →
      i.toNat + s < cap p.mem ∧ freeWord (p.mem.read (22 + (i.toNat + s))) = true)
    (ht : t.toNat ≤ n.toNat) :
    let r := Cada.Pool.takeFrom p.state (i.toNat + t.toNat) (n.toNat - t.toNat)
    let q := issueRun p base i n t hb hn hf
    q.state = r.2 ∧ q.lastAnswer = t.toNat + r.1.length ∧
      (∀ j (h : j < r.1.length),
        Handle.decode (q.mem.read (batchAt p.mem + t.toNat + j)).toNat = r.1[j]) ∧
      (∀ x, batchAt p.mem ≤ x → x < batchAt p.mem + t.toNat → q.mem.read x = p.mem.read x) ∧
      batchAt q.mem = batchAt p.mem ∧ q.limit = p.limit := by
  induction p, t, hb, hn, hf using issueRun.induct (base := base) (i := i) (n := n) with
  | case1 p t hb hn hf h1 h1' hle hw hbl f0 ei ea hd hi hfi s h2 h3 h4 ih =>
    have step := takeAt_of_handed s.toHanded hle (by unfold batchAt at hb; omega)
    have step' : Cada.Pool.takeAt p.state (i.toNat + t.toNat) = _ := ei ▸ step
    have hq1 : batchAt (issueAt p.mem p.wf (i + t) hi hfi (base + t) hd) = batchAt p.mem := by
      unfold batchAt; rw [h2]
    rw [issueRun, dite_eq_left h1]
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih (by omega)
    rw [show n.toNat - t.toNat = (n.toNat - (t + 1).toNat) + 1 by omega]
    simp only [Cada.Pool.takeFrom, step']
    rw [show i.toNat + (t + 1).toNat = i.toNat + t.toNat + 1 by omega] at i1 i2 i3
    simp only [Pool.state] at i1 i2 i3 ⊢
    rw [hq1] at i3 i4 i5
    refine ⟨i1, by rw [i2, h4, List.length_cons]; omega, ?_, ?_, i5, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        have := i4 (batchAt p.mem + t.toNat) (by omega) (by omega)
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [this, show batchAt p.mem + t.toNat = (base + t).toNat by omega]
      | succ j =>
        have := i3 j (by simpa using hj)
        simp only [List.getElem_cons_succ]
        rw [← this, h4, show batchAt p.mem + t.toNat + (j + 1) =
          batchAt p.mem + (t.toNat + 1) + j by omega]
    · intro x hx1 hx2
      rw [i4 x hx1 (by omega)]
      exact s.frame x (by omega) (.inr hx1)
    · rw [i6]; exact h3
  | case2 p t hb hn hf h1 =>
    have h1' : ¬ t.toNat < n.toNat := h1
    have e : issueRun p base i n t hb hn hf = p.answer t := by rw [issueRun, dite_eq_right h1]
    rw [e, show n.toNat - t.toNat = 0 by omega]
    refine ⟨by simp [Cada.Pool.takeFrom], by simp [Cada.Pool.takeFrom],
      fun j h => by simp [Cada.Pool.takeFrom] at h, fun x hx _ => ?_, ?_, by simp⟩
    · rw [read_answer, ite_eq_right (by unfold batchAt at hx; omega)]
    · simp [batchAt, cap, read_answer]

/-- A run in the words is a run of the specification. -/
theorem freeRun_iff (m : Mem) (n i : Nat) : (stateOf m).FreeRun n i ↔ RunAt m n i := by
  unfold State.FreeRun RunAt Cada.Pool.groupSize
  refine and_congr_right fun _ => forall_congr' fun t => forall_congr' fun _ => ?_
  rw [getElem?_stateOf]
  by_cases h : i + t < cap m
  · simp [h, isFree_slotOf]
  · simp [h]

/-- What `takeRun` answers. -/
def Pool.takeRunReply (p : Pool) : Reply :=
  if p.lastStatus = 0 then .taken p.lastBatch
  else .refused (if p.lastStatus = 1 then .exhausted else .badRun)

/-- Asking for a run of `n` slots takes the run the specification takes. More than the
batch limit is refused as too long, as the specification refuses a run of none. -/
theorem takeRun_eq (p : Pool) (n : UInt64) :
    Cada.Pool.exec p.state (.takeRun (if n.toNat ≤ p.limit then n.toNat else 0)) =
      ((takeRun p n).state, (takeRun p n).takeRunReply) := by
  have hbn : ((p.mem.read 3 &&& 0xffff) + 1).toNat = p.limit := toNat_batchOf _
  have hn0 : n ≠ 0 ↔ 0 < n.toNat := by
    rw [ne_eq, ← UInt64.toNat_inj]; simp; omega
  have hn64 : n ≤ 64 ↔ n.toNat ≤ 64 := UInt64.le_iff_toNat_le
  have hnb : n ≤ (p.mem.read 3 &&& 0xffff) + 1 ↔ n.toNat ≤ p.limit := by
    rw [UInt64.le_iff_toNat_le, hbn]
  by_cases hn : (n ≠ 0 ∧ n ≤ 64) ∧ n ≤ (p.mem.read 3 &&& 0xffff) + 1
  · have hr : 0 < n.toNat ∧ n.toNat ≤ Cada.Pool.groupSize := ⟨hn0.mp hn.1.1, hn64.mp hn.1.2⟩
    rw [ite_eq_left (hnb.mp hn.2)]
    have hle := p.wf.index.le
    have hb : (22 + p.mem.read 2).toNat = 22 + cap p.mem := by
      rw [toNat_addr (by simp) hle]; rfl
    have hw : ((p.mem.read 2 + 63) >>> (6 : UInt64)).toNat = wordsFor (cap p.mem) := by
      have : (p.mem.read 2).toNat = cap p.mem := rfl
      rw [toNat_shift6, UInt64.toNat_add]; unfold wordsFor; simp; omega
    have f := findRun_spec p.wf (22 + p.mem.read 2) ((p.mem.read 2 + 63) >>> (6 : UInt64)) n 0 hb hw
      hr (fun _ h => absurd h (Nat.not_lt_zero _))
    by_cases hi : findRun p.mem p.wf (22 + p.mem.read 2) ((p.mem.read 2 + 63) >>> (6 : UInt64)) n 0
        hb hw = 0xffffffffffffffff
    · rw [ite_eq_left hi] at f
      have e : takeRun p n = p.status 1 := by
        unfold takeRun
        simp only [Mem.get_eq, UInt64.reduceToNat]
        rw [dite_eq_left hn, dite_eq_left hi]
      have ht : Cada.Pool.takeRun p.state n.toNat = .error .exhausted :=
        (Cada.Pool.takeRun_refuses_iff _ _ _).mpr
          (.inr ⟨hr, fun i => (not_congr (freeRun_iff _ _ _)).mpr (f i), rfl⟩)
      rw [e]
      simp only [Cada.Pool.exec, ht]
      simp [Pool.takeRunReply]
    · rw [ite_eq_right hi] at f
      generalize hI : findRun p.mem p.wf (22 + p.mem.read 2)
        ((p.mem.read 2 + 63) >>> (6 : UInt64)) n 0 hb hw = I at hi f
      have hbase : (batchBase (p.mem.read 2)).toNat = batchAt p.mem := toNat_batchBase hle
      have e : takeRun p n = (issueRun p (batchBase (p.mem.read 2)) I n 0 hbase (hnb.mp hn.2)
          (fun s _ h => f.1.2 s h)).status 0 := by
        unfold takeRun
        simp only [Mem.get_eq, UInt64.reduceToNat, hI]
        rw [dite_eq_left hn, dite_eq_right hi]
      have ht : Cada.Pool.takeRun p.state n.toNat =
          .ok (Cada.Pool.takeFrom p.state I.toNat n.toNat) := by
        unfold Cada.Pool.takeRun
        rw [ite_eq_left hr]
        have : (List.range p.state.capacity).find? (fun i => decide (p.state.FreeRun n.toNat i)) =
            some I.toNat := by
          rw [List.find?_range_eq_some]
          refine ⟨decide_eq_true ((freeRun_iff _ _ _).mpr f.1), ?_, fun j hj => ?_⟩
          · have := (f.1.2 0 hr.1).1
            simpa [State.capacity, Pool.state, stateOf] using this
          · have : ¬ p.state.FreeRun n.toNat j :=
              (not_congr (freeRun_iff _ _ _)).mpr (f.2 j hj)
            simpa using this
        rw [this]
      obtain ⟨i1, i2, i3, -, i5, -⟩ := issueRun_spec p _ I n 0 hbase (hnb.mp hn.2)
        (fun s _ h => f.1.2 s h) (by simp)
      simp only [UInt64.toNat_zero, Nat.sub_zero, Nat.zero_add, Nat.add_zero] at i1 i2 i3
      rw [e]
      simp only [Cada.Pool.exec, ht]
      simp only [state_status, i1, Pool.takeRunReply, lastStatus_status, lastBatch_status,
        UInt64.toNat_zero, ite_true]
      congr 2
      apply List.ext_getElem
      · simp [Pool.lastBatch, i2]
      · intro j h1 h2
        simp only [Pool.lastBatch, List.getElem_map, List.getElem_range, i5]
        exact (i3 j h1).symm
  · have e : takeRun p n = p.status 3 := by
      unfold takeRun
      simp only [Mem.get_eq, UInt64.reduceToNat]
      rw [dite_eq_right hn]
    have ht : Cada.Pool.takeRun p.state (if n.toNat ≤ p.limit then n.toNat else 0) =
        .error .badRun := by
      refine (Cada.Pool.takeRun_refuses_iff _ _ _).mpr (.inl ⟨fun h => hn ?_, rfl⟩)
      split at h
      next h' => exact ⟨⟨hn0.mpr h.1, hn64.mpr h.2⟩, hnb.mpr h'⟩
      next => omega
    rw [e]
    simp only [Cada.Pool.exec, ht]
    simp [Pool.takeRunReply]

/-! ## Giving back -/

theorem slotOf_live {w : UInt64} {g : Nat} : slotOf w = .live g ↔ w.toNat = 2 * g + 1 := by
  unfold slotOf
  constructor
  · intro h
    split at h
    · have := Slot.live.inj h; omega
    · split at h
      · cases h
      · split at h <;> cases h
  · intro h; rw [ite_eq_left (by omega)]; congr 1; omega

/-- A held slot's next word stands for the slot the specification makes of it. -/
theorem slotOf_next {m : Mem} {w : UInt64} (hs : WordOk (lastGen m) w)
    (hl : w.toNat % 2 = 1) : slotOf (nextWord w (m.read 3)) =
      (Cada.Pool.Kind.tagged (lastGen m)).next (w.toNat / 2) := by
  have hg := lastGen_lt m
  have e := (toNat_nextWord hs hl).2
  unfold slotOf Cada.Pool.Kind.next
  dsimp only
  by_cases h9 : w.toNat / 2 < lastGen m
  · rw [ite_eq_left h9] at e
    rw [e, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h9]; congr 1; omega
  · rw [ite_eq_right h9] at e
    rw [e, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
      ite_eq_right h9]

theorem release_of_moved {m m' : Mem} {i : Nat} (h : Moved m m' i) (hi : i < cap m)
    (hs : WordOk (lastGen m) (m.read (22 + i)))
    (hl : (m.read (22 + i)).toNat % 2 = 1) :
    Cada.Pool.release (stateOf m) i = .ok (stateOf m') := by
  have hc : cap m' = cap m := by unfold cap; rw [h.frame 2 (.inl (by omega))]
  have hslot : (stateOf m).slots[i]? = some (.live ((m.read (22 + i)).toNat / 2)) := by
    rw [getElem?_stateOf, ite_eq_left hi]
    exact congrArg some (slotOf_live.mpr (by omega))
  have hnew := slotOf_next hs hl
  unfold Cada.Pool.release
  rw [hslot]
  simp only
  rw [stateOf_set hc (h.frame 3 (.inl (by omega))) h.slots, hnew]; rfl

/-- What `releaseAll` answers. -/
def Pool.releaseAllReply (p : Pool) : Reply :=
  if p.lastStatus = 0 then .done else .refused .stale

/-- Giving everything back does what the specification does. -/
theorem releaseAll_eq (p : Pool) : Cada.Pool.exec p.state .releaseAll =
    ((releaseAll p).state, (releaseAll p).releaseAllReply) := by
  have hs := p.wf.index.size_gt
  have hc : (p.mem.get 2 (by simp; omega)).toNat = cap p.mem := by simp [cap]
  have k := endFrom_spec p _ 0 hc
  have e : releaseAll p = (endFrom p _ 0 hc).status 0 := rfl
  have ec : cap (endFrom p _ 0 hc).mem = cap p.mem := by
    unfold cap; rw [k.frame 2 (.inl (by omega))]
  have h : (endFrom p _ 0 hc).state = Cada.Pool.releaseAll p.state := by
    have eg : lastGen (endFrom p _ 0 hc).mem = lastGen p.mem := by
      unfold lastGen; rw [k.frame 3 (.inl (by omega))]
    simp only [Pool.state, stateOf, Cada.Pool.releaseAll, List.map_map, ec, eg]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.mp hi
    show _ = (slotOf (p.mem.read (22 + i))).ended (.tagged (lastGen p.mem))
    rw [k.slots i hi]
    by_cases o : (p.mem.read (22 + i)).toNat % 2 = 1
    · rw [ite_eq_left ⟨by simp, o⟩, slotOf_next (p.wf.slot i hi) o,
        slotOf_live.mpr (show _ = 2 * ((p.mem.read (22 + i)).toNat / 2) + 1 by omega)]
      rfl
    · rw [ite_eq_right (fun x => o x.2)]
      unfold slotOf
      rw [ite_eq_right o]
      split
      · rfl
      · split <;> rfl
  rw [e]
  simp only [Cada.Pool.exec, Pool.releaseAllReply, state_status, lastStatus_status,
    UInt64.toNat_zero, ite_true, h]

/-! ## Handles -/

/-- A handle is current exactly when its slot's word says so. -/
theorem current_iff (m : Mem) (h : UInt64) :
    (stateOf m).slots[(Handle.decode h.toNat).index]? = some (.live (Handle.decode h.toNat).generation)
      ↔ h.toNat % 65536 < cap m ∧ m.read (22 + h.toNat % 65536) = heldWord h := by
  rw [show (stateOf m).slots[(Handle.decode h.toNat).index]? = _ from getElem?_stateOf _ _]
  show (if h.toNat % 65536 < cap m then _ else _) = some (Slot.live (h.toNat / 65536)) ↔ _
  by_cases hi : h.toNat % 65536 < cap m
  · rw [ite_eq_left hi, Option.some.injEq, ← UInt64.toNat_inj, toNat_heldWord]
    show slotOf (m.read (22 + h.toNat % 65536)) = _ ↔ _
    rw [slotOf_live]; omega
  · rw [ite_eq_right hi]; simp [hi]

/-- What `resolve` answers. -/
def Pool.resolveReply (p : Pool) : Reply :=
  if p.lastStatus = 0 then .slot p.lastAnswer else .refused .stale

theorem resolve_spec_eq (m : Mem) (h : UInt64) : Cada.Pool.resolve (stateOf m) (.decode h.toNat) =
    if h.toNat % 65536 < cap m ∧ m.read (22 + h.toNat % 65536) = heldWord h
    then .ok (h.toNat % 65536) else .error .stale := by
  unfold Cada.Pool.resolve
  rw [show (stateOf m).kind = .tagged (lastGen m) from rfl]
  simp only
  by_cases c : h.toNat % 65536 < cap m ∧ m.read (22 + h.toNat % 65536) = heldWord h
  · rw [ite_eq_left ((current_iff m h).mpr c), ite_eq_left c]; rfl
  · rw [ite_eq_right (fun x => c ((current_iff m h).mp x)), ite_eq_right c]

theorem resolve_eq (p : Pool) (h : UInt64) :
    Cada.Pool.exec p.state (.resolve (.decode h.toNat)) =
      ((resolve p h).state, (resolve p h).resolveReply) := by
  have e16 := toNat_low16 h
  have hc : ∀ h', (h &&& 0xffff < p.mem.get 2 h' ↔ h.toNat % 65536 < cap p.mem) := by
    intro h'; rw [UInt64.lt_iff_toNat_lt, e16]; simp [cap]
  simp only [Cada.Pool.exec,
    show Cada.Pool.resolve p.state (.decode h.toNat) = _ from resolve_spec_eq p.mem h]
  by_cases hi : h.toNat % 65536 < cap p.mem
  · obtain ⟨ea, hin⟩ := p.wf.slot_addr (i := h &&& 0xffff) (by omega)
    by_cases hw : p.mem.read (22 + h.toNat % 65536) = heldWord h
    · have e : resolve p h = (p.answer (h &&& 0xffff)).status 0 := by
        unfold resolve
        simp only
        rw [dite_eq_left ((hc _).mpr hi), ite_eq_left (by rw [Mem.get_eq, ea, e16]; exact hw)]
      rw [e, ite_eq_left ⟨hi, hw⟩]
      simp [Pool.resolveReply, e16]
    · have e : resolve p h = p.status 2 := by
        unfold resolve
        simp only
        rw [dite_eq_left ((hc _).mpr hi), ite_eq_right (by rw [Mem.get_eq, ea, e16]; exact hw)]
      rw [e, ite_eq_right (fun x => hw x.2)]
      simp [Pool.resolveReply]
  · have e : resolve p h = p.status 2 := by
      unfold resolve
      simp only
      rw [dite_eq_right (by rw [hc]; exact hi)]
    rw [e, ite_eq_right (fun x => hi x.1)]
    simp [Pool.resolveReply]

/-- What `releaseHandle` answers. -/
def Pool.releaseHandleReply (p : Pool) : Reply :=
  if p.lastStatus = 0 then .done else .refused .stale

/-- Giving back the slot of a current handle is the specification's release of it. -/
theorem releaseHandle_held {m m' : Mem} {h : UInt64} (hm : Moved m m' (h &&& 0xffff).toNat)
    (hi : (h &&& 0xffff).toNat < cap m)
    (hs : WordOk (lastGen m) (m.read (22 + (h &&& 0xffff).toNat)))
    (hw : m.read (22 + (h &&& 0xffff).toNat) = heldWord h) :
    Cada.Pool.releaseHandle (stateOf m) (.decode h.toNat) = .ok (stateOf m') := by
  have e16 := toNat_low16 h
  have hr : ∀ k, k = (h &&& 0xffff).toNat →
      Cada.Pool.release (stateOf m) k = .ok (stateOf m') := by
    rintro _ rfl
    exact release_of_moved hm hi hs (by rw [hw, toNat_heldWord]; omega)
  unfold Cada.Pool.releaseHandle
  rw [resolve_spec_eq, ite_eq_left (by rw [← e16]; exact ⟨hi, hw⟩)]
  exact hr _ e16.symm

/-- A handle that is not current is refused. -/
theorem releaseHandle_stale (m : Mem) (h : UInt64)
    (hw : ¬ ((h &&& 0xffff).toNat < cap m ∧
      m.read (22 + (h &&& 0xffff).toNat) = heldWord h)) :
    Cada.Pool.releaseHandle (stateOf m) (.decode h.toNat) = .error .stale := by
  unfold Cada.Pool.releaseHandle
  rw [resolve_spec_eq, ite_eq_right (by rw [← toNat_low16 h]; exact hw)]

theorem releaseHandle_eq (p : Pool) (h : UInt64) :
    Cada.Pool.exec p.state (.releaseHandle (.decode h.toNat)) =
      ((releaseHandle p h).state, (releaseHandle p h).releaseHandleReply) := by
  have hc : ∀ h', (h &&& 0xffff < p.mem.get 2 h' ↔ (h &&& 0xffff).toNat < cap p.mem) := by
    intro h'; rw [UInt64.lt_iff_toNat_lt]; simp [cap]
  simp only [Cada.Pool.exec]
  by_cases hi : (h &&& 0xffff).toNat < cap p.mem
  · have ea := (p.wf.slot_addr hi).1
    by_cases hw : p.mem.read (22 + (h &&& 0xffff).toNat) = heldWord h
    · have g := giveBack_spec p.wf _ hi (by rw [hw, toNat_heldWord]; omega)
      have e : releaseHandle p h =
          Pool.status ⟨giveBack p.mem p.wf (h &&& 0xffff) hi, g.wf⟩ 0 := by
        unfold releaseHandle
        simp only
        rw [dite_eq_left ((hc _).mpr hi), dite_eq_left (by rw [Mem.get_eq, ea]; exact hw)]
      rw [e, show Cada.Pool.releaseHandle p.state _ = _ from
        releaseHandle_held g.toMoved hi (p.wf.slot _ hi) hw]
      simp [Pool.releaseHandleReply]; rfl
    · have e : releaseHandle p h = p.status 2 := by
        unfold releaseHandle
        simp only
        rw [dite_eq_left ((hc _).mpr hi), dite_eq_right (by rw [Mem.get_eq, ea]; exact hw)]
      rw [e, show Cada.Pool.releaseHandle p.state _ = _ from
        releaseHandle_stale p.mem h (fun x => hw x.2)]
      simp [Pool.releaseHandleReply]
  · have e : releaseHandle p h = p.status 2 := by
      unfold releaseHandle
      simp only
      rw [dite_eq_right (by rw [hc]; exact hi)]
    rw [e, show Cada.Pool.releaseHandle p.state _ = _ from
        releaseHandle_stale p.mem h (fun x => hi x.1)]
    simp [Pool.releaseHandleReply]

/-- What `close` answers. -/
def Pool.closeReply (p : Pool) : Reply :=
  if p.lastStatus = 0 then .done else .refused .stale

theorem slotOf_closed (h : UInt64) : slotOf (closedWord h) = .closed (h.toNat / 65536) := by
  unfold slotOf
  rw [toNat_closedWord, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  exact congrArg Slot.closed (by omega)

theorem slotOf_held (h : UInt64) : slotOf (heldWord h) = .live (h.toNat / 65536) :=
  slotOf_live.mpr (by rw [toNat_heldWord]; omega)

/-- Marking a slot is setting it. -/
theorem stateOf_marked {m m' : Mem} {i : Nat} {v : UInt64} (h : Marked m m' i v) :
    stateOf m' = { stateOf m with slots := (stateOf m).slots.set i (slotOf v) } :=
  stateOf_set (by unfold cap; rw [h.frame 2 (.inl (by omega))]) (h.frame 3 (.inl (by omega)))
    h.slots

theorem close_eq (p : Pool) (h : UInt64) : Cada.Pool.exec p.state (.close (.decode h.toNat)) =
    ((close p h).state, (close p h).closeReply) := by
  have e16 := toNat_low16 h
  have hc : ∀ h', (h &&& 0xffff < p.mem.get 2 h' ↔ (h &&& 0xffff).toNat < cap p.mem) := by
    intro h'; rw [UInt64.lt_iff_toNat_lt]; simp [cap]
  have sp : Cada.Pool.resolve p.state (.decode h.toNat) = _ := resolve_spec_eq p.mem h
  simp only [Cada.Pool.exec, Cada.Pool.close, sp]
  rw [← e16]
  by_cases hi : (h &&& 0xffff).toNat < cap p.mem
  · have ea := (p.wf.slot_addr hi).1
    have hd : (22 + (h &&& 0xffff)).toNat < p.mem.size := by
      rw [ea]; exact (p.wf.slot_addr hi).2
    by_cases hw : p.mem.read (22 + (h &&& 0xffff).toNat) = heldWord h
    · have g := close_mark p.wf h hi hw hd
      have e : close p h = Pool.status ⟨p.mem.set (22 + (h &&& 0xffff)) (closedWord h) hd, g.wf⟩ 0 := by
        unfold close
        simp only
        rw [dite_eq_left ((hc _).mpr hi), dite_eq_left (by rw [Mem.get_eq, ea]; exact hw)]
      have st : (Pool.mk (p.mem.set (22 + (h &&& 0xffff)) (closedWord h) hd) g.wf).state = _ :=
        stateOf_marked g
      rw [e, ite_eq_left ⟨hi, hw⟩]
      simp only [Pool.closeReply, state_status, lastStatus_status, st, slotOf_closed,
        UInt64.toNat_zero, ite_true]
      rfl
    · have e : close p h = p.status 2 := by
        unfold close
        simp only
        rw [dite_eq_left ((hc _).mpr hi), dite_eq_right (by rw [Mem.get_eq, ea]; exact hw)]
      rw [e, ite_eq_right (fun x => hw x.2)]
      simp [Pool.closeReply]
  · have e : close p h = p.status 2 := by
      unfold close
      simp only
      rw [dite_eq_right (by rw [hc]; exact hi)]
    rw [e, ite_eq_right (fun x => hi x.1)]
    simp [Pool.closeReply]

/-- What `reuse` answers. -/
def Pool.reuseReply (p : Pool) : Reply :=
  if p.lastStatus = 0 then .done else .refused .stale

/-- A slot is closed under a handle exactly when its word says so. -/
theorem closed_iff (m : Mem) (h : UInt64) :
    (stateOf m).slots[(Handle.decode h.toNat).index]? =
        some (.closed (Handle.decode h.toNat).generation) ↔
      (h &&& 0xffff).toNat < cap m ∧ m.read (22 + (h &&& 0xffff).toNat) = closedWord h := by
  rw [show (stateOf m).slots[(Handle.decode h.toNat).index]? = _ from getElem?_stateOf _ _,
    toNat_low16]
  show (if h.toNat % 65536 < cap m then _ else _) = some (Slot.closed (h.toNat / 65536)) ↔ _
  by_cases hi : h.toNat % 65536 < cap m
  · rw [ite_eq_left hi, Option.some.injEq, ← UInt64.toNat_inj, toNat_closedWord]
    show slotOf (m.read (22 + h.toNat % 65536)) = _ ↔ _
    unfold slotOf
    constructor
    · intro e
      refine ⟨hi, ?_⟩
      split at e
      · cases e
      · split at e
        · cases e
        · split at e
          · cases e
          · have := Slot.closed.inj e; omega
    · rintro ⟨-, e⟩
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact congrArg Slot.closed (by omega)
  · rw [ite_eq_right hi]; simp [hi]

theorem reuse_eq (p : Pool) (h : UInt64) : Cada.Pool.exec p.state (.reuse (.decode h.toNat)) =
    ((reuse p h).state, (reuse p h).reuseReply) := by
  have hc : ∀ h', (h &&& 0xffff < p.mem.get 2 h' ↔ (h &&& 0xffff).toNat < cap p.mem) := by
    intro h'; rw [UInt64.lt_iff_toNat_lt]; simp [cap]
  have ci : p.state.slots[(Handle.decode h.toNat).index]? =
      some (.closed (Handle.decode h.toNat).generation) ↔ _ := closed_iff p.mem h
  have sp : Cada.Pool.reuse p.state (.decode h.toNat) =
      if p.state.slots[(Handle.decode h.toNat).index]? =
          some (.closed (Handle.decode h.toNat).generation) then
        .ok { p.state with
          slots := p.state.slots.set (Handle.decode h.toNat).index
            (p.state.kind.next (Handle.decode h.toNat).generation) }
      else .error .stale := rfl
  simp only [Cada.Pool.exec, sp]
  by_cases hi : (h &&& 0xffff).toNat < cap p.mem
  · have ea := (p.wf.slot_addr hi).1
    have hd : (22 + (h &&& 0xffff)).toNat < p.mem.size := by
      rw [ea]; exact (p.wf.slot_addr hi).2
    by_cases hw : p.mem.read (22 + (h &&& 0xffff).toNat) = closedWord h
    · obtain ⟨w, hi', g⟩ := reuse_spec p.wf h hi hw hd
      have k := reopen_mark p.wf h hi hw hd
      have e : reuse p h = Pool.status ⟨giveBack _ w (h &&& 0xffff) hi', g.wf⟩ 0 := by
        unfold reuse
        simp only
        rw [dite_eq_left ((hc _).mpr hi), dite_eq_left (by rw [Mem.get_eq, ea]; exact hw)]
      have hr : (p.mem.set (22 + (h &&& 0xffff)) (heldWord h) hd).read (22 + (h &&& 0xffff).toNat) =
          heldWord h := by rw [k.slots _ hi, ite_eq_left rfl]
      have rel := release_of_moved g.toMoved hi' (w.slot _ hi') (by rw [hr, toNat_heldWord]; omega)
      have hl : (h &&& 0xffff).toNat < (stateOf p.mem).slots.length := by simpa [stateOf] using hi
      rw [stateOf_marked k, slotOf_held] at rel
      simp only [Cada.Pool.release, List.getElem?_set_self hl, List.set_set] at rel
      have st : (Pool.mk (giveBack _ w (h &&& 0xffff) hi') g.wf).state = _ :=
        (Except.ok.inj rel).symm
      rw [e, ite_eq_left (ci.mpr ⟨hi, hw⟩)]
      simp only [Pool.reuseReply, state_status, lastStatus_status, st, UInt64.toNat_zero, ite_true]
      rw [show (Handle.decode h.toNat).index = (h &&& 0xffff).toNat from (toNat_low16 h).symm]
      rfl
    · have e : reuse p h = p.status 2 := by
        unfold reuse
        simp only
        rw [dite_eq_left ((hc _).mpr hi), dite_eq_right (by rw [Mem.get_eq, ea]; exact hw)]
      rw [e, ite_eq_right (fun x => hw (ci.mp x).2)]
      simp [Pool.reuseReply]
  · have e : reuse p h = p.status 2 := by
      unfold reuse
      simp only
      rw [dite_eq_right (by rw [hc]; exact hi)]
    rw [e, ite_eq_right (fun x => hi (ci.mp x).1)]
    simp [Pool.reuseReply]

/-- What `nextUsed` answers. -/
def Pool.nextUsedReply (p : Pool) : Reply :=
  if p.lastStatus = 0 then .held (.decode p.lastAnswer)
  else if p.lastStatus = 4 then .closed (.decode p.lastAnswer) else .none

/-- What the specification finds from slot `i` on. -/
def Pool.usedSpec (p : Pool) (i : Nat) : Reply :=
  Cada.Pool.usedFrom p.state i (cap p.mem - i)

/-- The specification looks at slot `i` first. -/
theorem usedSpec_step (p : Pool) {i : Nat} (hi : i < cap p.mem) :
    p.usedSpec i = ((slotOf (p.mem.read (22 + i))).used i).getD (p.usedSpec (i + 1)) := by
  unfold Pool.usedSpec
  rw [show cap p.mem - i = cap p.mem - (i + 1) + 1 by omega, Cada.Pool.usedFrom,
    show p.state.slots[i]? = some (slotOf (p.mem.read (22 + i))) from
      (getElem?_stateOf p.mem i).trans (ite_eq_left hi)]
  rfl

/-- It passes over slots that are neither held nor closed. -/
theorem usedSpec_pass (p : Pool) {k : Nat} : ∀ n i : Nat, i + n = k →
    (∀ x, i ≤ x → x < k → x < cap p.mem → (slotOf (p.mem.read (22 + x))).used x = none) →
    p.usedSpec i = p.usedSpec k := by
  intro n
  induction n with
  | zero => rintro i rfl _; rfl
  | succ n ih =>
    intro i e h
    by_cases hi : i < cap p.mem
    · rw [usedSpec_step p hi, h i (Nat.le_refl _) (by omega) hi]
      exact ih (i + 1) (by omega) fun x h1 h2 => h x (by omega) h2
    · unfold Pool.usedSpec
      rw [show cap p.mem - i = 0 by omega, show cap p.mem - k = 0 by omega]
      rfl

theorem usedSpec_end (p : Pool) {i : Nat} (hi : cap p.mem ≤ i) : p.usedSpec i = .none := by
  unfold Pool.usedSpec; rw [show cap p.mem - i = 0 by omega]; rfl

/-- What a search leaves behind: the pool as it was, and the answer found. -/
structure Found (p q : Pool) (r : Reply) : Prop where
  /-- Nothing changed. -/
  state : q.state = p.state
  /-- Not the batch limit either. -/
  limit : q.limit = p.limit
  /-- The answer. -/
  reply : q.nextUsedReply = r

theorem found_none (p : Pool) : Found p (p.status 1) .none :=
  ⟨by simp, by simp, by simp [Pool.nextUsedReply]⟩

/-- `report` answers with the slot if it is held or closed, as the specification does. -/
theorem report_found {p other : Pool} {i : UInt64} (hi : i.toNat < cap p.mem)
    {s : UInt64} (hs : s = p.mem.read (22 + i.toNat))
    (ho : ¬ Out s → (slotOf (p.mem.read (22 + i.toNat))).used i.toNat = none →
      Found p other (p.usedSpec i.toNat)) :
    Found p (if Out s then report p s i else other) (p.usedSpec i.toNat) := by
  subst hs
  have k := p.wf.slot _ hi
  have st := usedSpec_step p hi
  have hle := p.wf.index.le
  have g := lastGen_lt p.mem
  generalize p.mem.read (22 + i.toNat) = s at k st ho ⊢
  unfold WordOk at k
  have odd : s &&& 1 ≠ 0 ↔ s.toNat % 2 = 1 := by
    have k : s.toNat &&& 1 = s.toNat % 2 := Nat.and_one_is_mod _
    rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and]
    simp only [UInt64.reduceToNat, k]; omega
  have word : ∀ g, s.toNat / 2 % 2 ^ 48 = g →
      Handle.decode (((s >>> (1 : UInt64)) <<< (16 : UInt64)) + i).toNat = ⟨i.toNat, g⟩ := by
    intro g hg
    have e : ((s >>> (1 : UInt64)) <<< (16 : UInt64)).toNat = g * 65536 := by
      simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
    rw [UInt64.toNat_add, e, Nat.mod_eq_of_lt (by omega)]
    exact decode_handle (by omega)
  unfold report
  simp only
  by_cases h1 : s &&& 1 ≠ 0
  · have o := odd.mp h1
    rw [ite_eq_left (.inl h1), ite_eq_left h1, st, slotOf_live.mpr (show s.toNat = 2 * (s.toNat / 2) + 1 by omega)]
    refine ⟨by simp, by simp, ?_⟩
    simp only [Pool.nextUsedReply, lastStatus_status, lastAnswer_status, lastAnswer_answer,
      UInt64.toNat_zero, ite_true, Slot.used, Option.getD_some]
    exact congrArg Reply.held (word _ (by omega))
  · have o := mt odd.mpr h1
    by_cases h2 : 0x4000000000000 ≤ s
    · have h2' : 2 ^ 50 ≤ s.toNat := h2
      have sl : slotOf s = .closed ((s.toNat - 2 ^ 50) / 2) := by
        unfold slotOf
        rw [ite_eq_right o, ite_eq_right (by omega), ite_eq_right (by omega)]
      have s4 : (4 : UInt64).toNat = 4 := rfl
      rw [ite_eq_left (.inr h2), ite_eq_right h1, st, sl]
      refine ⟨by simp, by simp, ?_⟩
      simp only [Pool.nextUsedReply, lastStatus_status, lastAnswer_status, lastAnswer_answer,
        s4, Slot.used, Option.getD_some, ite_true, show ¬ (4 = 0) by decide, ite_false]
      exact congrArg Reply.closed (word _ (by omega))
    · have h2' : ¬ 2 ^ 50 ≤ s.toNat := h2
      rw [ite_eq_right fun h => h.elim h1 h2]
      refine ho (fun h => h.elim h1 h2) ?_
      unfold slotOf
      rw [ite_eq_right o]
      split
      · rfl
      · rw [ite_eq_left (by omega)]; rfl

/-- A free slot is neither held nor closed. -/
theorem used_of_free {w : UInt64} (h : freeWord w = true) (i : Nat) : (slotOf w).used i = none := by
  have h : w.toNat % 2 = 0 ∧ w.toNat < 2 ^ 49 := by simpa [freeWord] using h
  unfold slotOf
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl

theorem bit_flip (x : UInt64) {b : Nat} (hb : b < 64) : bit (flip x) b = !bit x b := by
  unfold bit flip
  rw [UInt64.toNat_xor, Nat.testBit_xor,
    show (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simp [hb]

/-- The bits from `s` on. -/
theorem bit_from {s : UInt64} (hs : s.toNat < 64) {b : Nat} (hb : b < 64) :
    bit ((0xffffffffffffffff : UInt64) <<< s) b = decide (s.toNat ≤ b) := by
  unfold bit
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hs, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    show (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases h : s.toNat ≤ b
  · simp [h, hb]; omega
  · simp [h]

/-- A slot of group `j` whose bit is not set in its flipped leaf word is free. -/
theorem free_of_bit (p : Pool) {j x : Nat} (hx : x < cap p.mem) (hj : x / 64 = j)
    (hb : bit (flip (p.mem.read (22 + cap p.mem + j))) (x % 64) = false) :
    freeWord (p.mem.read (22 + x)) = true := by
  subst hj
  have := p.wf.index.leaf (x / 64) (by unfold wordsFor; omega) (x % 64) (by omega)
  rw [bit_flip _ (by omega), Bool.not_eq_false', this,
    show 64 * (x / 64) + x % 64 = x by omega] at hb
  simpa [hx] using hb

theorem leaf_get (p : Pool) {c j : UInt64} (hc : c.toNat = cap p.mem)
    (hj : 64 * j.toNat < cap p.mem) (h : (22 + c + j).toNat < p.mem.size) :
    p.mem.get (22 + c + j) h = p.mem.read (22 + cap p.mem + j.toNat) := by
  rw [Mem.get_eq, (p.wf.leaf_addr hc hj).1]

/-- The specification passes over the slots below the lowest one that is left to look at. -/
theorem usedSpec_low (p : Pool) {j out : UInt64} (h0 : out ≠ 0) (hj : j.toNat ≤ 1024) {a : Nat}
    (low : ∀ b, bit out b = true → a ≤ 64 * j.toNat + b)
    (clean : ∀ x < cap p.mem, a ≤ x → x / 64 ≤ j.toNat →
      (x / 64 = j.toNat → bit out (x % 64) = false) →
      (slotOf (p.mem.read (22 + x))).used x = none) :
    p.usedSpec a = p.usedSpec ((j <<< (6 : UInt64)) + lowest out).toNat := by
  obtain ⟨l1, l2, l3⟩ := lowest_spec h0
  have ei := toNat_join hj l1
  have la := low _ l2
  exact usedSpec_pass p (((j <<< (6 : UInt64)) + lowest out).toNat - a) a (by omega)
    fun x h1 h2 h3 => clean x h3 h1 (by omega) fun _ => l3 _ (by omega)

/-- `scanUsed` finds what the specification finds from slot `a` on, if the slots of `out`
are the only ones from `a` to the end of group `j` that can be held or closed. -/
theorem scanUsed_found (p : Pool) (c j out : UInt64) (hc : c.toNat = cap p.mem)
    (hj : 64 * j.toNat < cap p.mem) (a : Nat) (ha : a / 64 ≤ j.toNat)
    (low : ∀ b, bit out b = true → a ≤ 64 * j.toNat + b)
    (clean : ∀ x < cap p.mem, a ≤ x → x / 64 ≤ j.toNat →
      (x / 64 = j.toNat → bit out (x % 64) = false) →
      (slotOf (p.mem.read (22 + x))).used x = none) :
    Found p (scanUsed p c j out hc hj) (p.usedSpec a) := by
  have hle := p.wf.index.le
  induction j, out, hj using scanUsed.induct (p := p) (c := c) (hc := hc) with
  | case1 j out hj _ h0 i h hi hi' s hu =>
    have ps := usedSpec_low p h0 (by omega) low clean
    rw [scanUsed, dite_eq_left h0]
    simp only
    rw [dite_eq_left h, ps]
    exact report_found hi (by rw [Mem.get_eq, (p.wf.slot_addr hi).1]) fun hn => absurd hu hn
  | case2 j out hj _ h0 i h hi hi' s hu ih =>
    obtain ⟨l1, l2, l3⟩ := lowest_spec h0
    have ei : i.toNat = 64 * j.toNat + (lowest out).toNat := toNat_join (by omega) l1
    have ps := usedSpec_low p h0 (by omega) low clean
    rw [scanUsed, dite_eq_left h0]
    simp only
    rw [dite_eq_left h, ps]
    refine report_found hi (by rw [Mem.get_eq, (p.wf.slot_addr hi).1]) fun _ hn => ?_
    rw [← ps]
    refine ih ha (fun b hb => ?_) fun x h1 h2 h3 h4 => ?_
    · rw [bit_dropLowest h0, Bool.and_eq_true] at hb
      exact low b hb.1
    · by_cases c1 : x = i.toNat
      · rw [c1]; exact hn
      · refine clean x h1 h2 h3 fun h5 => ?_
        have h4 := h4 h5
        rw [bit_dropLowest h0, decide_eq_false (by omega)] at h4
        simpa using h4
  | case3 j out hj _ h0 i h =>
    obtain ⟨l1, l2, l3⟩ := lowest_spec h0
    have ei : i.toNat = 64 * j.toNat + (lowest out).toNat := toNat_join (by omega) l1
    have h' : ¬ i.toNat < c.toNat := h
    rw [scanUsed, dite_eq_left h0]
    simp only
    rw [dite_eq_right h]
    by_cases ca : a ≤ cap p.mem
    · rw [usedSpec_pass p (k := cap p.mem) (cap p.mem - a) a (by omega) fun x h1 h2 h3 =>
        clean x h3 h1 (by omega) fun _ => l3 _ (by omega), usedSpec_end p (Nat.le_refl _)]
      exact found_none p
    · rw [usedSpec_end p (by omega)]; exact found_none p
  | case4 j out hj _ h0 k e h hk hk' ih =>
    have z : ∀ b, bit out b = false := fun b => by
      rw [show out = 0 from Decidable.not_not.mp h0]; simp [bit]
    rw [scanUsed, dite_eq_right h0]
    simp only
    rw [dite_eq_left h]
    refine ih (by omega) (fun b _ => by omega) fun x h1 h2 h3 h4 => ?_
    by_cases c1 : x / 64 ≤ j.toNat
    · exact clean x h1 h2 c1 fun _ => z _
    · have h4 := h4 (by omega)
      rw [leaf_get p hc hk] at h4
      exact used_of_free (free_of_bit p h1 (by omega) h4) x
  | case5 j out hj _ h0 k e h =>
    have z : ∀ b, bit out b = false := fun b => by
      rw [show out = 0 from Decidable.not_not.mp h0]; simp [bit]
    have h' : ¬ 64 * k.toNat < c.toNat := by
      rw [← toNat_shl6 (by omega)]; exact h
    rw [scanUsed, dite_eq_right h0]
    simp only
    rw [dite_eq_right h]
    by_cases ca : a ≤ cap p.mem
    · rw [usedSpec_pass p (k := cap p.mem) (cap p.mem - a) a (by omega) fun x h1 h2 h3 =>
        clean x h3 h1 (by omega) fun _ => z _, usedSpec_end p (Nat.le_refl _)]
      exact found_none p
    · rw [usedSpec_end p (by omega)]; exact found_none p

theorem nextUsed_found (p : Pool) (start : UInt64) :
    Found p (nextUsed p start) (p.usedSpec start.toNat) := by
  have hs := p.wf.index.size_gt
  have hc : (p.mem.get 2 (by simp; omega)).toNat = cap p.mem := by simp [cap]
  unfold nextUsed
  simp only
  split
  next h =>
    have hi : start.toNat < cap p.mem := by rw [← hc]; exact h
    have e6 := toNat_shift6 start
    have e63 : (start &&& 63).toNat = start.toNat % 64 := by
      rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
    refine report_found hi (by rw [Mem.get_eq, (p.wf.slot_addr hi).1]) fun _ hn => ?_
    have hj : 64 * (start >>> (6 : UInt64)).toNat < cap p.mem := by omega
    simp only [leaf_get p hc hj, e6]
    refine scanUsed_found p _ _ _ hc _ start.toNat (by omega) (fun b hb => ?_)
      fun x hx h1 h2 h3 => ?_
    · have hb64 := bit_lt hb
      rw [bit_and, bit_from (by omega) hb64, Bool.and_eq_true, decide_eq_true_eq] at hb
      omega
    · have h3 := h3 (by omega)
      rw [bit_and, bit_from (by omega) (by omega),
        decide_eq_true (show (start &&& 63).toNat ≤ x % 64 by omega), Bool.and_true] at h3
      exact used_of_free (free_of_bit p hx (by omega) h3) x
  next h =>
    have hi : ¬ start.toNat < cap p.mem := by rw [← hc]; exact h
    rw [usedSpec_end p (by omega)]
    exact found_none p

theorem nextUsed_eq (p : Pool) (start : UInt64) :
    Cada.Pool.exec p.state (.nextUsed start.toNat) =
      ((nextUsed p start).state, (nextUsed p start).nextUsedReply) := by
  have k := nextUsed_found p start
  have hl : p.state.capacity = cap p.mem := by simp [State.capacity, Pool.state, stateOf]
  simp only [Cada.Pool.exec, Cada.Pool.nextUsed, hl]
  exact Prod.ext k.state.symm k.reply.symm

/-- **The compiled `nextUsed` finds the first slot that is out**, at or after `start`, and
says under which handle, or that there is none. It changes nothing. This is for every pool
and every `start`, also one past the end. -/
theorem nextUsed_first (p : Pool) (start : UInt64) :
    (nextUsed p start).state = p.state ∧
      match (nextUsed p start).nextUsedReply with
      | .held h => start.toNat ≤ h.index ∧ p.state.Holds h ∧
          ∀ j, start.toNat ≤ j → j < h.index → ¬ p.state.Used j
      | .closed h => start.toNat ≤ h.index ∧ p.state.Closed h ∧
          ∀ j, start.toNat ≤ j → j < h.index → ¬ p.state.Used j
      | .none => ∀ j, start.toNat ≤ j → ¬ p.state.Used j
      | _ => False := by
  have k := nextUsed_eq p start
  simp only [Cada.Pool.exec, Prod.mk.injEq] at k
  rw [← k.1, ← k.2]
  exact ⟨rfl, Cada.Pool.nextUsed_spec p.state start.toNat⟩

/-- The first `n` handles in the batch's words. -/
def Pool.written (p : Pool) (n : Nat) : List Handle :=
  (List.range n).map fun t => .decode (p.mem.read (batchAt p.mem + t)).toNat

/-- What `releaseMany` answers. -/
def Pool.releaseManyReply (p : Pool) : Reply := .released p.lastAnswer

/-- Writing the index changes nothing that the state is read from. -/
theorem state_record {m : Mem} {leaves j w : UInt64} (h : Giving m j w)
    (hl : leaves = 22 + m.read 2) : (record m leaves j w h hl).state = stateOf m :=
  stateOf_congr (h.record_fixed hl).2.1 (h.record_fixed hl).1 (h.leave hl).2.2.1

/-- What the loop over the handles leaves behind, against the specification's own loop. -/
theorem giveMany_spec (m : Mem) (leaves lim top j w : UInt64) (h : Giving m j w)
    (hl : leaves = 22 + m.read 2) (hc : lim = m.read 2) (ht : top = heldWord (m.read 3))
    (base n t c : UInt64) (hb : base.toNat = batchAt m) (hn : n.toNat ≤ batch m)
    (hle : c.toNat ≤ t.toNat) :
    let hs := (List.range' t.toNat (n.toNat - t.toNat)).map fun x =>
      Handle.decode (m.read (batchAt m + x)).toNat
    let r := Cada.Pool.releaseEach (stateOf m) hs
    let q := giveMany m leaves lim top j w h hl hc ht base n t c hb hn
    q.state = r.2 ∧ q.lastAnswer = c.toNat + r.1 ∧ q.limit = batch m := by
  have next : ∀ t : UInt64, t < n → (t + 1).toNat = t.toNat + 1 := fun t h => by
    have := n.toNat_lt; have h : t.toNat < n.toNat := h
    rw [UInt64.toNat_add]; simp; omega
  have cons : ∀ t : UInt64, t < n → List.range' t.toNat (n.toNat - t.toNat) =
      t.toNat :: List.range' (t + 1).toNat (n.toNat - (t + 1).toNat) := fun t h => by
    rw [next t h, show n.toNat - t.toNat = n.toNat - (t.toNat + 1) + 1 by
      have h : t.toNat < n.toNat := h; omega, List.range'_succ]
  have up : ∀ c t : UInt64, t < n → c.toNat ≤ t.toNat → (c + 1).toNat = c.toNat + 1 :=
    fun c t h h' => by
      have := n.toNat_lt; have h : t.toNat < n.toNat := h
      rw [UInt64.toNat_add]; simp; omega
  induction m, j, w, h, hl, hc, ht, t, c, hb, hn using giveMany.induct (leaves := leaves)
    (lim := lim) (top := top) (base := base) (n := n) with
  | case1 m w hl hc ht t c hb hn h1 h1' hs hbl hr ea a i h2 hi ei hd s h3 e o h q f e2 ih =>
    have hx : m.read (batchAt m + t.toNat) = a := by simp only [a, Mem.get_eq, ea, hb]
    have ex : ∀ x, (finish m i s top hd).read (batchAt m + x) = m.read (batchAt m + x) :=
      fun x => q.1.frame _ (.inr (by omega))
    obtain ⟨i1, i2, i3⟩ := ih (by rw [up c t h1 hle, next t h1]; omega)
    simp only [f.2.2.2, ex] at i1 i2
    rw [giveMany, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_left rfl, cons t h1]
    simp only [List.map_cons, hx, Cada.Pool.releaseEach,
      releaseHandle_held q.1 hi (h.slot _ hi) (e.symm.trans h3)]
    exact ⟨i1, i2.trans (by rw [up c t h1 hle, Nat.add_assoc, Nat.add_comm 1]), i3.trans f.2.2.1⟩
  | case2 m j w h hl hc ht t c hb hn h1 h1' hs hbl hr ea a i h2 hi ei hd s h3 e o h4 p g hw
      g2 hl' hd' h' w' q f e2 ih =>
    have hx : m.read (batchAt m + t.toNat) = a := by simp only [a, Mem.get_eq, ea, hb]
    have hp : stateOf p.mem = stateOf m := state_record h hl
    have lv := h.leave hl
    have ex : ∀ x, (finish p.mem i s top hd').read (batchAt m + x) = m.read (batchAt m + x) :=
      fun x => (q.1.frame _ (.inr (by rw [g.2.2.2]; omega))).trans (lv.2.2.2 _ (.inr (by omega)))
    have es : p.mem.read (22 + i.toNat) = m.read (22 + i.toNat) := lv.2.2.1 _ hi
    have st : Cada.Pool.releaseHandle (stateOf m) (.decode a.toNat) = _ :=
      hp ▸ releaseHandle_held q.1 (by rw [g.2.1]; exact hi) (h'.slot _ (by rw [g.2.1]; exact hi))
        (es.trans (e.symm.trans h3))
    obtain ⟨i1, i2, i3⟩ := ih (by rw [up c t h1 hle, next t h1]; omega)
    simp only [f.2.2.2.trans g.2.2.2, ex] at i1 i2
    rw [giveMany, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_right h4, cons t h1]
    simp only [List.map_cons, hx, Cada.Pool.releaseEach, st]
    exact ⟨i1, i2.trans (by rw [up c t h1 hle, Nat.add_assoc, Nat.add_comm 1]),
      i3.trans (f.2.2.1.trans g.2.2.1)⟩
  | case3 m j w h hl hc ht t c hb hn h1 h1' hs hbl hr ea a i h2 hi ei hd s h3 ih =>
    have hx : m.read (batchAt m + t.toNat) = a := by simp only [a, Mem.get_eq, ea, hb]
    have hu : m.read (22 + i.toNat) ≠ heldWord a := by rw [← ei, ← Mem.get_eq]; exact h3
    rw [giveMany, dite_eq_left h1, dite_eq_left h2, dite_eq_right h3, cons t h1]
    simp only [List.map_cons, hx, Cada.Pool.releaseEach, releaseHandle_stale m a (fun x => hu x.2)]
    exact ih (by rw [next t h1]; omega)
  | case4 m j w h hl hc ht t c hb hn h1 h1' hs hbl hr ea a i h2 ih =>
    have hx : m.read (batchAt m + t.toNat) = a := by simp only [a, Mem.get_eq, ea, hb]
    have hu : ¬ i.toNat < cap m := by rw [hc] at h2; exact h2
    rw [giveMany, dite_eq_left h1, dite_eq_right h2, cons t h1]
    simp only [List.map_cons, hx, Cada.Pool.releaseEach, releaseHandle_stale m a (fun x => hu x.1)]
    exact ih (by rw [next t h1]; omega)
  | case5 m j w h hl hc ht t c hb hn h1 =>
    have h1' : ¬ t.toNat < n.toNat := h1
    rw [giveMany, dite_eq_right h1, show n.toNat - t.toNat = 0 by omega]
    exact ⟨(state_answer _ _).trans (state_record h hl), by simp [Cada.Pool.releaseEach],
      (limit_answer _ _).trans (h.record_fixed hl).2.2.1⟩

/-- Giving back `n` slots does what the specification does with the first `n` handles in
the batch's words, or as many as the batch limit if that is less. -/
theorem releaseMany_eq (p : Pool) (n : UInt64) :
    Cada.Pool.exec p.state (.releaseMany (p.written (min n.toNat p.limit))) =
      ((releaseMany p n).state, (releaseMany p n).releaseManyReply) := by
  have hs := p.wf.index.size_gt
  have hk := toNat_atMost p n (by omega)
  obtain ⟨_, _, _, _, _, h, hl, hc, ht, _, k, hb, hn, hk, e⟩ : ∃ leaves lim top j w h hl hc ht
      base k hb hn, k.toNat = min n.toNat p.limit ∧ releaseMany p n =
        (giveMany p.mem leaves lim top j w h hl hc ht base k 0 0 hb hn).status 0 :=
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hk, rfl⟩
  obtain ⟨i1, i2, -⟩ := giveMany_spec p.mem _ _ _ _ _ h hl hc ht _ k 0 0 hb hn (Nat.le_refl _)
  simp only [UInt64.toNat_zero, Nat.sub_zero, Nat.zero_add, hk, ← List.range_eq_range'] at i1 i2
  rw [e]
  simp only [Cada.Pool.exec, Pool.releaseManyReply, state_status, lastAnswer_status, i1, i2]
  rfl

/-- Writes handles where `releaseMany` reads them, from word `t` of the batch on, as many
as there is room for. -/
def Pool.write (p : Pool) (t : Nat) : List UInt64 → Pool
  | [] => p
  | h :: hs =>
    if ht : t < p.limit then
      have hr := p.wf.room
      have hw := p.wf.index.words
      have hle := p.wf.index.le
      have ha : (UInt64.ofNat (batchAt p.mem + t)).toNat = batchAt p.mem + t := by
        unfold Pool.limit at ht
        have := p.wf.batch_le
        rw [UInt64.toNat_ofNat']; unfold batchAt; omega
      Pool.write ⟨p.mem.set (UInt64.ofNat (batchAt p.mem + t)) h
        (by unfold Pool.limit at ht; omega), p.wf.outside _ (.inr (by omega))⟩ (t + 1) hs
    else p

/-- Writing handles changes neither the state nor the limit, and `written` reads them. -/
theorem write_spec : ∀ (hs : List UInt64) (p : Pool) (t : Nat), t ≤ p.limit →
    (p.write t hs).state = p.state ∧ (p.write t hs).limit = p.limit ∧
      (p.write t hs).written (min (t + hs.length) p.limit) =
        p.written t ++ (hs.take (p.limit - t)).map fun h => .decode h.toNat := by
  intro hs
  induction hs with
  | nil =>
    intro p t ht
    refine ⟨rfl, rfl, ?_⟩
    simp [Pool.write, Nat.min_eq_left ht]
  | cons h hs ih =>
    intro p t ht
    by_cases hlt : t < p.limit
    · have hr := p.wf.room
      have hbl := p.wf.batch_le
      have hw := p.wf.index.words
      have hle := p.wf.index.le
      unfold Pool.limit at hlt
      have ha : (UInt64.ofNat (batchAt p.mem + t)).toNat = batchAt p.mem + t := by
        rw [UInt64.toNat_ofNat']; unfold batchAt; omega
      have hd : (UInt64.ofNat (batchAt p.mem + t)).toNat < p.mem.size := by omega
      generalize hq : (⟨p.mem.set _ h hd, p.wf.outside hd (.inr (by omega))⟩ : Pool) = q
      have rd : ∀ x, q.mem.read x = if x = batchAt p.mem + t then h else p.mem.read x := by
        intro x; rw [← hq]; exact (Mem.read_set ..).trans (by rw [ha])
      have e2 := rd 2; have e3 := rd 3
      rw [ite_eq_right (by unfold batchAt; omega)] at e2 e3
      have ec : cap q.mem = cap p.mem := by unfold cap; rw [e2]
      have el : q.limit = p.limit := by simp only [Pool.limit, batch, e3]
      have eb : batchAt q.mem = batchAt p.mem := by unfold batchAt; rw [ec]
      have es : q.state = p.state := stateOf_congr ec e3 fun i hi => by
        rw [rd, ite_eq_right (by unfold batchAt; omega)]
      have ew : q.written (t + 1) = p.written t ++ [.decode h.toNat] := by
        unfold Pool.written
        rw [List.range_succ, List.map_append, eb]
        refine congr (congrArg _ (List.map_congr_left fun i hi => ?_)) ?_
        · have := List.mem_range.mp hi
          rw [rd, ite_eq_right (by omega)]
        · simp [rd]
      have eu : p.write t (h :: hs) = q.write (t + 1) hs := by
        rw [Pool.write, dite_eq_left (show t < p.limit from hlt), ← hq]
      obtain ⟨i1, i2, i3⟩ := ih q (t + 1) (by rw [el]; exact hlt)
      rw [eu]
      refine ⟨i1.trans es, i2.trans el, ?_⟩
      rw [el, ew] at i3
      rw [show t + (h :: hs).length = t + 1 + hs.length by simp; omega, i3,
        show p.limit - t = p.limit - (t + 1) + 1 by unfold Pool.limit; omega]
      simp
    · have e : t = p.limit := by omega
      simp [Pool.write, e, Nat.min_eq_right]

/-- So writing handles and giving back that many gives back what those handles name. -/
theorem write_releaseMany_eq (p : Pool) (hs : List UInt64) :
    Cada.Pool.exec p.state (.releaseMany ((hs.take p.limit).map fun h => .decode h.toNat)) =
      let q := releaseMany (p.write 0 hs) (UInt64.ofNat (min hs.length p.limit))
      (q.state, q.releaseManyReply) := by
  obtain ⟨w1, w2, w3⟩ := write_spec hs p 0 (Nat.zero_le _)
  have h1 := p.wf.batch_le
  have h2 := p.wf.index.le
  have e : (UInt64.ofNat (min hs.length p.limit)).toNat = min hs.length p.limit := by
    rw [UInt64.toNat_ofNat']; unfold Pool.limit; omega
  have k := releaseMany_eq (p.write 0 hs) (UInt64.ofNat (min hs.length p.limit))
  rw [e, w1, w2, Nat.min_assoc, Nat.min_self] at k
  rw [Nat.zero_add, Nat.sub_zero] at w3
  rw [w3] at k
  simpa [Pool.written] using k

/-! ## Starting, and any sequence of calls -/

/-- `poolWords` answers 0 for exactly the pools that cannot be. -/
theorem poolWords_valid (c b : UInt64) :
    poolWords c b ≠ 0 ↔ (0 < c.toNat ∧ c.toNat ≤ 2 ^ 16) ∧ 0 < b.toNat ∧ b.toNat ≤ c.toNat := by
  rw [poolWords_ne_zero]; omega

/-- A started pool is the specification's, whatever the memory held. -/
theorem start_eq (c b f l n : UInt64) (s : Storage c b f l) :
    Cada.Pool.start (.tagged l.toNat) c.toNat f.toNat = .ok (start c b f l n s).state ∧
      (start c b f l n s).limit = b.toNat ∧ (start c b f l n s).name = n.toNat := by
  obtain ⟨h1, h2, h3⟩ := poolWords_ne_zero.mp s.valid
  have st := startMem_spec n s
  refine ⟨?_, st.batch, congrArg UInt64.toNat st.name⟩
  unfold Cada.Pool.start
  rw [ite_eq_left ⟨⟨by omega, h1⟩, s.range⟩]
  congr 1
  show _ = stateOf (startMem c b f l n s)
  unfold stateOf
  rw [st.cap, st.last]
  congr 1
  symm
  rw [List.eq_replicate_iff]
  refine ⟨by simp, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have := st.slots i (List.mem_range.mp hi)
  have hr := s.range
  unfold slotOf
  rw [this, ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1; omega

/-- One call of the compiled interface, with the arguments it takes. -/
inductive Call where
  /-- `cada_pool_take`. -/
  | take
  /-- `cada_pool_take_many`. -/
  | takeMany (n : UInt64)
  /-- `cada_pool_take_run`. -/
  | takeRun (n : UInt64)
  /-- `cada_pool_resolve`. -/
  | resolve (h : UInt64)
  /-- `cada_pool_release_handle`. -/
  | releaseHandle (h : UInt64)
  /-- `cada_pool_release_many`, after writing as many of these handles as the batch limit. -/
  | releaseMany (hs : List UInt64)
  /-- `cada_pool_close`. -/
  | close (h : UInt64)
  /-- `cada_pool_reuse`. -/
  | reuse (h : UInt64)
  /-- `cada_pool_next_used`. -/
  | nextUsed (start : UInt64)
  /-- `cada_pool_release_all`. -/
  | releaseAll

/-- What a call does to the pool. -/
def Call.run (p : Pool) : Call → Pool
  | .take => Pool.take p
  | .takeMany n => Pool.takeMany p n
  | .takeRun n => Pool.takeRun p n
  | .resolve h => Pool.resolve p h
  | .releaseHandle h => Pool.releaseHandle p h
  | .releaseMany hs => Pool.releaseMany (p.write 0 hs) (.ofNat (min hs.length p.limit))
  | .close h => Pool.close p h
  | .reuse h => Pool.reuse p h
  | .nextUsed i => Pool.nextUsed p i
  | .releaseAll => Pool.releaseAll p

/-- What a call answers, read from the pool it leaves. -/
def Call.reply (p : Pool) : Call → Reply
  | .take => p.takeReply
  | .takeMany _ => p.takeManyReply
  | .takeRun _ => p.takeRunReply
  | .resolve _ => p.resolveReply
  | .releaseHandle _ => p.releaseHandleReply
  | .releaseMany _ => p.releaseManyReply
  | .close _ => p.closeReply
  | .reuse _ => p.reuseReply
  | .nextUsed _ => p.nextUsedReply
  | .releaseAll => p.releaseAllReply

/-- The specification's request for a call, in a pool with this batch limit. -/
def Call.request (limit : Nat) : Call → Request
  | .take => .take
  | .takeMany n => .takeMany (min n.toNat limit)
  | .takeRun n => .takeRun (if n.toNat ≤ limit then n.toNat else 0)
  | .resolve h => .resolve (.decode h.toNat)
  | .releaseHandle h => .releaseHandle (.decode h.toNat)
  | .releaseMany hs => .releaseMany ((hs.take limit).map fun h => .decode h.toNat)
  | .close h => .close (.decode h.toNat)
  | .reuse h => .reuse (.decode h.toNat)
  | .nextUsed i => .nextUsed i.toNat
  | .releaseAll => .releaseAll

/-- Every call does what the specification says and answers what it answers. -/
theorem call_eq (p : Pool) (c : Call) :
    Cada.Pool.exec p.state (c.request p.limit) = ((c.run p).state, c.reply (c.run p)) := by
  cases c with
  | take => exact take_eq p
  | takeMany n => exact takeMany_eq p n
  | takeRun n => exact takeRun_eq p n
  | resolve h => exact resolve_eq p h
  | releaseHandle h => exact releaseHandle_eq p h
  | releaseMany hs => exact write_releaseMany_eq p hs
  | close h => exact close_eq p h
  | reuse h => exact reuse_eq p h
  | nextUsed i => exact nextUsed_eq p i
  | releaseAll => exact releaseAll_eq p

/-- No call changes the batch limit. -/
theorem limit_run (p : Pool) (c : Call) : (c.run p).limit = p.limit := by
  have gb : ∀ (i : UInt64) (hi : i.toNat < cap p.mem) (hw : Wf (giveBack p.mem p.wf i hi)),
      (p.mem.read (22 + i.toNat)).toNat % 2 = 1 →
      (⟨giveBack p.mem p.wf i hi, hw⟩ : Pool).limit = p.limit := by
    intro i hi hw hl
    simp only [Pool.limit, batch, (giveBack_spec p.wf i hi hl).frame 3 (.inl (by omega))]
  cases c with
  | take =>
    show (take p).limit = _
    unfold take
    dsimp only
    split
    next h =>
      rw [limit_status]
      exact (Filling.settle_fixed _ _).2.2.1.trans
        ((hand_spec _ _ 1 _ (.inl rfl)).1.fixed (.inl rfl)).2.2.1
    next => simp
  | takeMany n =>
    show (takeMany p n).limit = _
    rcases takeMany_cases p n with ⟨h, e⟩ | ⟨h, h0, e⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, e⟩
    · simp [e]
    · simp [e]
    · rw [e, limit_status]
      exact (drain_spec p.mem _ _ _ _ _ _ _ 0 _ _ (by simp)).2.2.2.2.2
  | takeRun n =>
    show (takeRun p n).limit = _
    unfold takeRun
    simp only
    split
    · split
      · simp
      · rw [limit_status]
        exact (issueRun_spec p _ _ _ 0 _ _ _ (by simp)).2.2.2.2.2
    · simp
  | resolve h =>
    show (resolve p h).limit = _
    unfold resolve
    simp only
    split
    · split <;> simp
    · simp
  | releaseHandle h =>
    show (releaseHandle p h).limit = _
    unfold releaseHandle
    simp only
    split
    next h1 =>
      split
      next h2 =>
        have hi : (h &&& 0xffff).toNat < cap p.mem := by
          simpa [cap, UInt64.lt_iff_toNat_lt] using h1
        rw [limit_status]
        refine gb _ _ _ ?_
        rw [Mem.get_eq, (p.wf.slot_addr hi).1] at h2
        rw [h2, toNat_heldWord]; omega
      next => simp
    next => simp
  | releaseMany hs =>
    show (releaseMany (p.write 0 hs) _).limit = _
    unfold releaseMany
    rw [limit_status]
    exact (giveMany_spec _ _ _ _ _ _ _ _ _ _ _ _ 0 0 _ _ (Nat.le_refl _)).2.2.trans
      (write_spec hs p 0 (Nat.zero_le _)).2.1
  | close h =>
    show (close p h).limit = _
    unfold close
    simp only
    split
    next h1 =>
      split
      next h2 =>
        have hi : (h &&& 0xffff).toNat < cap p.mem := by
          simpa [cap, UInt64.lt_iff_toNat_lt] using h1
        rw [Mem.get_eq, (p.wf.slot_addr hi).1] at h2
        rw [limit_status]
        simp only [Pool.limit, batch, (close_mark p.wf h hi h2 (by
          have := p.wf.slot_addr hi; omega)).frame 3 (.inl (by omega))]
      next => simp
    next => simp
  | reuse h =>
    show (reuse p h).limit = _
    unfold reuse
    simp only
    split
    next h1 =>
      split
      next h2 =>
        have hi : (h &&& 0xffff).toNat < cap p.mem := by
          simpa [cap, UInt64.lt_iff_toNat_lt] using h1
        have hd : (22 + (h &&& 0xffff)).toNat < p.mem.size := by
          have := p.wf.slot_addr hi; omega
        rw [Mem.get_eq, (p.wf.slot_addr hi).1] at h2
        rw [limit_status]
        obtain ⟨w, hi', g⟩ := reuse_spec p.wf h hi h2 hd
        simp only [Pool.limit, batch, g.frame 3 (.inl (by omega)),
          (reopen_mark p.wf h hi h2 hd).frame 3 (.inl (by omega))]
      next => simp
    next => simp
  | nextUsed i => exact (nextUsed_found p i).limit
  | releaseAll =>
    show (releaseAll p).limit = _
    unfold releaseAll
    rw [limit_status]
    exact congrArg (fun w : UInt64 => w.toNat % 65536 + 1)
      ((endFrom_spec p _ 0 _).frame 3 (.inl (by omega)))

/-- **The refinement.** After any sequence of calls, the memory stands for the
state the specification reaches by the same requests. -/
theorem run_eq (cs : List Call) : ∀ p : Pool,
    (cs.foldl Call.run p).state = Cada.Pool.run p.state (cs.map (Call.request p.limit)) := by
  induction cs with
  | nil => intro p; rfl
  | cons c cs ih =>
    intro p
    simp only [List.foldl_cons, List.map_cons, ih, limit_run, Cada.Pool.run, call_eq]

/-- The specification's theorems hold for the compiled pool. Once the slot a
handle names is given back, the compiled code refuses that handle for ever,
whatever calls follow. -/
theorem released_handle_stale (p : Pool) (h : UInt64) (hh : p.state.Holds (.decode h.toNat))
    (cs : List Call) :
    (resolve (cs.foldl Call.run (releaseHandle p h)) h).resolveReply = .refused .stale := by
  have hr : Cada.Pool.resolve p.state (.decode h.toNat) = .ok (Handle.decode h.toNat).index := by
    unfold Cada.Pool.resolve
    rw [show p.state.kind = .tagged (lastGen p.mem) from rfl]
    exact ite_eq_left hh
  obtain ⟨s', hs⟩ := (Cada.Pool.release_accepts_iff p.state _).mpr ⟨_, hh⟩
  have h1 := releaseHandle_eq p h
  simp only [Cada.Pool.exec, Cada.Pool.releaseHandle, hr, hs, Prod.mk.injEq] at h1
  have h2 := Cada.Pool.stale_refused rfl hh hs (cs.map (Call.request (releaseHandle p h).limit))
  have h3 := resolve_eq (cs.foldl Call.run (releaseHandle p h)) h
  rw [run_eq, ← h1.1] at h3
  simp only [Cada.Pool.exec, h2.1, Prod.mk.injEq] at h3
  exact h3.2.symm

/-- So does closing it. And the slot is not handed out before `reuse` is given that handle,
whatever other calls follow. -/
theorem closed_handle_stale (p : Pool) (h : UInt64) (hh : p.state.Holds (.decode h.toNat))
    (cs : List Call) :
    let q := cs.foldl Call.run (close p h)
    (resolve q h).resolveReply = .refused .stale ∧
      (.reuse (.decode h.toNat) ∉ cs.map (Call.request p.limit) →
        ∀ x, Cada.Pool.take q.state = .ok x → x.1.index ≠ h.toNat % 65536) := by
  intro q
  obtain ⟨s', hs⟩ := (Cada.Pool.close_accepts_iff p.state _).mpr ⟨⟨_, rfl⟩, hh⟩
  have h1 := close_eq p h
  simp only [Cada.Pool.exec, hs, Prod.mk.injEq] at h1
  have hl : (close p h).limit = p.limit := limit_run p (.close h)
  have hc := (Cada.Pool.close_exact hs).2.1
  have hk : s'.kind = .tagged (lastGen p.mem) := (Cada.Pool.close_step hs).1.1
  have hq : q.state = Cada.Pool.run s' (cs.map (Call.request p.limit)) := by
    rw [show q.state = _ from run_eq cs (close p h), ← h1.1, hl]
  refine ⟨?_, fun hn x e => ?_⟩
  · have h3 := resolve_eq q h
    rw [hq] at h3
    simp only [Cada.Pool.exec, (Cada.Pool.closed_refuses hk hc _).1, Prod.mk.injEq] at h3
    exact h3.2.symm
  · rw [hq] at e
    exact Cada.Pool.closed_not_taken hc _ hn e

/-- So does giving everything back: the compiled code refuses for ever each handle it
issued before, whatever calls came between and follow. -/
theorem releaseAll_handle_stale (p : Pool) {h : UInt64} {s : State}
    (e : Cada.Pool.take p.state = .ok (.decode h.toNat, s)) (before after : List Call) :
    let q := before.foldl Call.run (take p)
    (resolve (after.foldl Call.run (releaseAll q)) h).resolveReply = .refused .stale := by
  intro q
  have h1 := take_eq p
  simp only [Cada.Pool.exec, e, Prod.mk.injEq] at h1
  have h2 := releaseAll_eq q
  simp only [Cada.Pool.exec, Prod.mk.injEq] at h2
  have h3 := resolve_eq (after.foldl Call.run (releaseAll q)) h
  rw [run_eq, ← h2.1, show q.state = _ from run_eq before (take p), ← h1.1] at h3
  simp only [Cada.Pool.exec, (Cada.Pool.releaseAll_refuses rfl e _ _).1, Prod.mk.injEq] at h3
  exact h3.2.symm

/-- And a pool started with a range of generations refuses for ever every handle outside
it, so every handle of a pool that had this memory, or its slots, with another range. -/
theorem out_of_range_stale (c b f l n : UInt64) (s : Storage c b f l) {h : UInt64}
    (hh : h.toNat / 65536 < f.toNat ∨ l.toNat < h.toNat / 65536) (cs : List Call) :
    (resolve (cs.foldl Call.run (start c b f l n s)) h).resolveReply = .refused .stale := by
  have h3 := resolve_eq (cs.foldl Call.run (start c b f l n s)) h
  rw [run_eq] at h3
  simp only [Cada.Pool.exec, (Cada.Pool.out_of_range_refused (start_eq c b f l n s).1 _
    (x := .decode h.toNat) hh).1, Prod.mk.injEq] at h3
  exact h3.2.symm

end

end Cada.Core.Pool

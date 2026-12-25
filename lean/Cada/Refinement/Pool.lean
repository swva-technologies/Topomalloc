-- SPDX-License-Identifier: MIT
import Cada.Core.PoolStart
import Cada.Core.PoolRun
import Cada.Core.PoolEnd
import Cada.Spec.Pool
import Cada.Theorems.Pool

/-!
# Slot pool: the core meets its specification

`state` reads a pool's words as the specification's state. Each theorem here says
that running a compiled call and then reading the result is the same as reading
first and then taking the specification's step: `take_eq`, `takeMany_eq`, `takeRun_eq`,
`resolve_eq`, `releaseHandle_eq`, `releaseAll_eq` and `start_eq`. `run_eq` carries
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
  else if w.toNat < 2 ^ 49 then .free (w.toNat / 2) else .retired

/-- The specification's state that the memory stands for. -/
def stateOf (m : Mem) : State :=
  ⟨.tagged (lastGen m), (List.range (cap m)).map fun i => slotOf (m.read (21 + i))⟩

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

theorem getElem?_stateOf (m : Mem) (i : Nat) : (stateOf m).slots[i]? =
    if i < cap m then some (slotOf (m.read (21 + i))) else none := by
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
      rw [decide_eq_false (fun h => h2 h.2)]; rfl

/-- Memories that agree on the words fixed at start and the slots stand for the same
state. -/
theorem stateOf_congr {m m' : Mem} (hc : cap m' = cap m) (h3 : m'.read 3 = m.read 3)
    (hs : ∀ i < cap m, m'.read (21 + i) = m.read (21 + i)) : stateOf m' = stateOf m := by
  unfold stateOf lastGen
  rw [hc, h3]
  congr 1
  exact List.map_congr_left fun i hi => by rw [hs i (List.mem_range.mp hi)]

/-- Memories that differ in one slot stand for states that differ in that slot. -/
theorem stateOf_set {m m' : Mem} {i : Nat} {w : UInt64} (hc : cap m' = cap m)
    (h3 : m'.read 3 = m.read 3)
    (hs : ∀ j < cap m, m'.read (21 + j) = if j = i then w else m.read (21 + j)) :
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
    p.mem.read 4 = 0 ↔ p.state.slots.findIdx? Slot.isFree = none := by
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
    (hf : freeWord (m.read (21 + i)) = true) :
    (stateOf m).slots[i]? = some (.free ((m.read (21 + i)).toNat / 2)) ∧
      slotOf (m.read (21 + i) + 1) = .live ((m.read (21 + i)).toNat / 2) := by
  have hfw : (m.read (21 + i)).toNat % 2 = 0 ∧ (m.read (21 + i)).toNat < 2 ^ 49 := by
    simpa [freeWord] using hf
  refine ⟨?_, ?_⟩
  · rw [getElem?_stateOf, ite_eq_left hi]
    unfold slotOf; rw [ite_eq_right (by omega), ite_eq_left hfw.2]
  · have e : (m.read (21 + i) + 1).toNat = (m.read (21 + i)).toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    unfold slotOf; rw [e, ite_eq_left (by omega)]
    congr 1; omega

/-- One slot taken by the core is the slot the specification takes. -/
theorem take_of_issued {m m' : Mem} {i dst : Nat} (h : Issued m m' i dst)
    (hle : cap m ≤ 65536) (hd : dst ≠ 2 ∧ dst ≠ 3)
    (hlow : ∀ j < i, freeWord (m.read (21 + j)) = false) :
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

theorem take_eq (p : Pool) :
    Cada.Pool.exec p.state .take = ((take p).state, (take p).takeReply) := by
  by_cases h0 : p.mem.read 4 = 0
  · have e : take p = p.status 1 := by
      unfold take; rw [dite_eq_right (by simpa using h0)]
    have ht : Cada.Pool.take p.state = .error .exhausted := by
      unfold Cada.Pool.take; rw [(top_zero_iff p).mp h0]
    rw [e]
    simp [Cada.Pool.exec, ht, Pool.takeReply]
  · have hd : (1 : UInt64).toNat < p.mem.size := by
      have := p.wf.index.size_gt; simp; omega
    have s := issue_spec p.wf h0 1 hd (.inl rfl)
    have e : take p = Pool.status ⟨issue p.mem p.wf h0 1 hd, s.wf⟩ 0 := by
      unfold take; rw [dite_eq_left (by simpa using h0)]
    have ht := take_of_issued s p.wf.index.le (by decide) (find_spec p.wf.index h0).2.2
    have ht' : Cada.Pool.take p.state = _ := ht
    rw [e]
    simp [Cada.Pool.exec, ht', Pool.takeReply, Pool.lastAnswer, read_status]
    rfl

/-- What the batch loop leaves behind, against the specification's own loop. -/
theorem issueMany_spec (p : Pool) (base n t : UInt64) (hb : base.toNat = batchAt p.mem)
    (hn : n.toNat ≤ batch p.mem) (ht : t.toNat ≤ n.toNat) :
    let r := Cada.Pool.takeUpTo p.state (n.toNat - t.toNat)
    let q := issueMany p base n t hb hn
    q.state = r.2 ∧ q.lastAnswer = t.toNat + r.1.length ∧
      (∀ j (h : j < r.1.length),
        Handle.decode (q.mem.read (batchAt p.mem + t.toNat + j)).toNat = r.1[j]) ∧
      (∀ x, batchAt p.mem ≤ x → x < batchAt p.mem + t.toNat → q.mem.read x = p.mem.read x) ∧
      batchAt q.mem = batchAt p.mem ∧ q.limit = p.limit := by
  induction p, t, hb, hn using issueMany.induct (base := base) (n := n) with
  | case1 p t hb hn h1 h2 h2' h1' hle hw hbl ea hd s hq1 hq2 ih =>
    have e1 : (t + 1).toNat = t.toNat + 1 := by
      have := n.toNat_lt; rw [UInt64.toNat_add]; simp; omega
    have step := take_of_issued s hle (by unfold batchAt at hb; omega)
      (find_spec p.wf.index h2').2.2
    have step' : Cada.Pool.take p.state = _ := step
    have eu : issueMany p base n t hb hn =
        issueMany ⟨issue p.mem p.wf h2' (base + t) hd, s.wf⟩ base n (t + 1)
          (by rw [hq1]; exact hb) (by rw [hq2]; exact hn) := by
      rw [issueMany, dite_eq_left h1, dite_eq_left h2]
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih (by omega)
    rw [show n.toNat - t.toNat = (n.toNat - (t + 1).toNat) + 1 by omega, eu]
    simp only [Cada.Pool.takeUpTo, step']
    simp only [Pool.state] at i1 i2 i3 ⊢
    rw [hq1] at i3 i4 i5
    refine ⟨i1, by rw [i2, e1, List.length_cons]; omega, ?_, ?_, i5, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        have := i4 (batchAt p.mem + t.toNat) (by omega) (by omega)
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [this, show batchAt p.mem + t.toNat = (base + t).toNat by omega]
      | succ j =>
        have := i3 j (by simpa using hj)
        simp only [List.getElem_cons_succ]
        rw [← this, e1, show batchAt p.mem + t.toNat + (j + 1) =
          batchAt p.mem + (t.toNat + 1) + j by omega]
    · intro x hx1 hx2
      rw [i4 x hx1 (by omega)]
      exact s.frame x (by omega) (.inr hx1)
    · rw [i6]; exact hq2
  | case2 p t hb hn h1 h2 =>
    have h0 : p.mem.read 4 = 0 := by simpa using h2
    have e : issueMany p base n t hb hn = p.answer t := by
      rw [issueMany, dite_eq_left h1, dite_eq_right h2]
    have ht' : Cada.Pool.take p.state = .error .exhausted := by
      unfold Cada.Pool.take; rw [(top_zero_iff p).mp h0]
    have eu : Cada.Pool.takeUpTo p.state (n.toNat - t.toNat) = ([], p.state) := by
      cases n.toNat - t.toNat with
      | zero => rfl
      | succ k => simp [Cada.Pool.takeUpTo, ht']
    rw [e, eu]
    refine ⟨by simp, by simp, fun j h => by simp at h, fun x hx _ => ?_, ?_, by simp⟩
    · rw [read_answer, ite_eq_right (by unfold batchAt at hx; omega)]
    · simp [batchAt, cap, read_answer]
  | case3 p t hb hn h1 =>
    have h1' : ¬ t.toNat < n.toNat := h1
    have e : issueMany p base n t hb hn = p.answer t := by rw [issueMany, dite_eq_right h1]
    rw [e, show n.toNat - t.toNat = 0 by omega]
    refine ⟨by simp [Cada.Pool.takeUpTo], by simp [Cada.Pool.takeUpTo],
      fun j h => by simp [Cada.Pool.takeUpTo] at h, fun x hx _ => ?_, ?_, by simp⟩
    · rw [read_answer, ite_eq_right (by unfold batchAt at hx; omega)]
    · simp [batchAt, cap, read_answer]

/-- What `takeMany` answers. -/
def Pool.takeManyReply (p : Pool) : Reply :=
  if p.lastStatus = 0 then .taken p.lastBatch else .refused .exhausted

theorem freeCount_zero_iff (p : Pool) : p.state.freeCount = 0 ↔ p.mem.read 4 = 0 := by
  rw [top_zero_iff, List.findIdx?_eq_none_iff, State.freeCount, List.countP_eq_zero]
  simp

/-- Asking for `n` slots takes what the specification takes when asked for `n`,
or for the batch limit if that is less. -/
theorem takeMany_eq (p : Pool) (n : UInt64) :
    Cada.Pool.exec p.state (.takeMany (min n.toNat p.limit)) =
      ((takeMany p n).state, (takeMany p n).takeManyReply) := by
  have hbn : ((p.mem.read 3 &&& 0xffff) + 1).toNat = p.limit := toNat_batchOf _
  have hbp : 0 < p.limit := Nat.succ_pos _
  generalize hB : (p.mem.read 3 &&& 0xffff) + 1 = B at hbn
  have hk : (if n < B then n else B).toNat = min n.toNat p.limit := by
    split
    next h => have h' : n.toNat < B.toNat := h; omega
    next h => have h' : ¬ n.toNat < B.toNat := h; omega
  have hk0 : (if n < B then n else B) ≠ 0 ↔ 0 < min n.toNat p.limit := by
    rw [← hk, ne_eq, ← UInt64.toNat_inj]; simp; omega
  by_cases hr : 0 < min n.toNat p.limit ∧ p.mem.read 4 = 0
  · have e : takeMany p n = p.status 1 := by
      unfold takeMany
      simp only [Mem.get_eq, UInt64.reduceToNat, hB]
      rw [ite_eq_left ⟨hk0.mpr hr.1, hr.2⟩]
    have hm : Cada.Pool.takeMany p.state (min n.toNat p.limit) = .error .exhausted := by
      unfold Cada.Pool.takeMany
      rw [ite_eq_left ⟨hr.1, (freeCount_zero_iff p).mpr hr.2⟩]
    rw [e]
    simp only [Cada.Pool.exec, hm]
    simp [Pool.takeManyReply]
  · have hm : Cada.Pool.takeMany p.state (min n.toNat p.limit) =
        .ok (Cada.Pool.takeUpTo p.state (min n.toNat p.limit)) := by
      unfold Cada.Pool.takeMany
      rw [ite_eq_right (by rw [freeCount_zero_iff]; exact hr)]
    have hbase : (batchBase (p.mem.read 2)).toNat = batchAt p.mem :=
      toNat_batchBase p.wf.index.le
    have hlim : (if n < B then n else B).toNat ≤ batch p.mem := by
      rw [hk]; exact Nat.min_le_right _ _
    have e : takeMany p n = (issueMany p (batchBase (p.mem.read 2))
        (if n < B then n else B) 0 hbase hlim).status 0 := by
      unfold takeMany
      simp only [Mem.get_eq, UInt64.reduceToNat, hB]
      rw [ite_eq_right (by rw [hk0]; exact hr)]
    obtain ⟨i1, i2, i3, -, i5, -⟩ := issueMany_spec p _ _ 0 hbase hlim (by simp)
    simp only [UInt64.toNat_zero, Nat.sub_zero, Nat.zero_add, Nat.add_zero, hk] at i1 i2 i3
    rw [e]
    simp only [Cada.Pool.exec, hm]
    simp only [state_status, i1, Pool.takeManyReply, lastStatus_status, lastBatch_status,
      UInt64.toNat_zero, ite_true]
    congr 2
    apply List.ext_getElem
    · simp [Pool.lastBatch, i2]
    · intro j h1 h2
      simp only [Pool.lastBatch, List.getElem_map, List.getElem_range, i5]
      exact (i3 j h1).symm

/-! ## Consecutive slots -/

/-- The slot that `issueAt` takes is the one the specification takes. -/
theorem takeAt_of_issued {m m' : Mem} {i dst : Nat} (h : Issued m m' i dst)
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
      i.toNat + s < cap p.mem ∧ freeWord (p.mem.read (21 + (i.toNat + s))) = true)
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
    have step := takeAt_of_issued s hle (by unfold batchAt at hb; omega)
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
    have hb : (21 + p.mem.read 2).toNat = 21 + cap p.mem := by
      rw [toNat_addr (by simp) hle]; rfl
    have hw : ((p.mem.read 2 + 63) >>> (6 : UInt64)).toNat = wordsFor (cap p.mem) := by
      have : (p.mem.read 2).toNat = cap p.mem := rfl
      rw [toNat_shift6, UInt64.toNat_add]; unfold wordsFor; simp; omega
    have f := findRun_spec p.wf (21 + p.mem.read 2) ((p.mem.read 2 + 63) >>> (6 : UInt64)) n 0 hb hw
      hr (fun _ h => absurd h (Nat.not_lt_zero _))
    by_cases hi : findRun p.mem p.wf (21 + p.mem.read 2) ((p.mem.read 2 + 63) >>> (6 : UInt64)) n 0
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
      generalize hI : findRun p.mem p.wf (21 + p.mem.read 2)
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
    · split at h <;> cases h
  · intro h; rw [ite_eq_left (by omega)]; congr 1; omega

/-- A held slot's next word stands for the slot the specification makes of it. -/
theorem slotOf_next {m : Mem} {w : UInt64} (hs : w.toNat ≤ 2 * lastGen m + 1 ∨ w.toNat = 2 ^ 49)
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
    rw [e, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right h9]

theorem release_of_returned {m m' : Mem} {i : Nat} (h : Returned m m' i) (hw : Wf m)
    (hi : i < cap m) (hl : (m.read (21 + i)).toNat % 2 = 1) :
    Cada.Pool.release (stateOf m) i = .ok (stateOf m') := by
  have hc : cap m' = cap m := by unfold cap; rw [h.frame 2 (.inl (by omega))]
  have hs := hw.slot i hi
  have hslot : (stateOf m).slots[i]? = some (.live ((m.read (21 + i)).toNat / 2)) := by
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
    show _ = (slotOf (p.mem.read (21 + i))).ended (.tagged (lastGen p.mem))
    rw [k.slots i hi]
    by_cases o : (p.mem.read (21 + i)).toNat % 2 = 1
    · rw [ite_eq_left ⟨by simp, o⟩, slotOf_next (p.wf.slot i hi) o,
        slotOf_live.mpr (show _ = 2 * ((p.mem.read (21 + i)).toNat / 2) + 1 by omega)]
      rfl
    · rw [ite_eq_right (fun x => o x.2)]
      unfold slotOf
      rw [ite_eq_right o]
      split <;> rfl
  rw [e]
  simp only [Cada.Pool.exec, Pool.releaseAllReply, state_status, lastStatus_status,
    UInt64.toNat_zero, ite_true, h]

/-! ## Handles -/

/-- A handle is current exactly when its slot's word says so. -/
theorem current_iff (p : Pool) (h : UInt64) :
    p.state.slots[(Handle.decode h.toNat).index]? = some (.live (Handle.decode h.toNat).generation)
      ↔ h.toNat % 65536 < cap p.mem ∧ p.mem.read (21 + h.toNat % 65536) = heldWord h := by
  rw [show p.state.slots[(Handle.decode h.toNat).index]? = _ from getElem?_stateOf _ _]
  show (if h.toNat % 65536 < cap p.mem then _ else _) = some (Slot.live (h.toNat / 65536)) ↔ _
  by_cases hi : h.toNat % 65536 < cap p.mem
  · rw [ite_eq_left hi, Option.some.injEq, ← UInt64.toNat_inj, toNat_heldWord]
    show slotOf (p.mem.read (21 + h.toNat % 65536)) = _ ↔ _
    rw [slotOf_live]; omega
  · rw [ite_eq_right hi]; simp [hi]

/-- What `resolve` answers. -/
def Pool.resolveReply (p : Pool) : Reply :=
  if p.lastStatus = 0 then .slot p.lastAnswer else .refused .stale

theorem resolve_spec_eq (p : Pool) (h : UInt64) : Cada.Pool.resolve p.state (.decode h.toNat) =
    if h.toNat % 65536 < cap p.mem ∧ p.mem.read (21 + h.toNat % 65536) = heldWord h
    then .ok (h.toNat % 65536) else .error .stale := by
  unfold Cada.Pool.resolve
  rw [show p.state.kind = .tagged (lastGen p.mem) from rfl]
  simp only
  by_cases c : h.toNat % 65536 < cap p.mem ∧ p.mem.read (21 + h.toNat % 65536) = heldWord h
  · rw [ite_eq_left ((current_iff p h).mpr c), ite_eq_left c]; rfl
  · rw [ite_eq_right (fun x => c ((current_iff p h).mp x)), ite_eq_right c]

theorem resolve_eq (p : Pool) (h : UInt64) :
    Cada.Pool.exec p.state (.resolve (.decode h.toNat)) =
      ((resolve p h).state, (resolve p h).resolveReply) := by
  have e16 := toNat_low16 h
  have hc : ∀ h', (h &&& 0xffff < p.mem.get 2 h' ↔ h.toNat % 65536 < cap p.mem) := by
    intro h'; rw [UInt64.lt_iff_toNat_lt, e16]; simp [cap]
  simp only [Cada.Pool.exec, resolve_spec_eq]
  by_cases hi : h.toNat % 65536 < cap p.mem
  · obtain ⟨ea, hin⟩ := p.wf.slot_addr (i := h &&& 0xffff) (by omega)
    by_cases hw : p.mem.read (21 + h.toNat % 65536) = heldWord h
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

theorem releaseHandle_eq (p : Pool) (h : UInt64) :
    Cada.Pool.exec p.state (.releaseHandle (.decode h.toNat)) =
      ((releaseHandle p h).state, (releaseHandle p h).releaseHandleReply) := by
  have e16 := toNat_low16 h
  have hc : ∀ h', (h &&& 0xffff < p.mem.get 2 h' ↔ h.toNat % 65536 < cap p.mem) := by
    intro h'; rw [UInt64.lt_iff_toNat_lt, e16]; simp [cap]
  simp only [Cada.Pool.exec, Cada.Pool.releaseHandle, resolve_spec_eq]
  by_cases hi : h.toNat % 65536 < cap p.mem
  · obtain ⟨ea, hin⟩ := p.wf.slot_addr (i := h &&& 0xffff) (by omega)
    by_cases hw : p.mem.read (21 + h.toNat % 65536) = heldWord h
    · have hl : (p.mem.read (21 + (h &&& 0xffff).toNat)).toNat % 2 = 1 := by
        rw [e16, hw, toNat_heldWord]; omega
      have s := giveBack_spec p.wf (h &&& 0xffff) (by omega) hl
      have e : releaseHandle p h =
          Pool.status ⟨giveBack p.mem p.wf (h &&& 0xffff) (by omega), s.wf⟩ 0 := by
        unfold releaseHandle
        simp only
        rw [dite_eq_left ((hc _).mpr hi), dite_eq_left (by rw [Mem.get_eq, ea, e16]; exact hw)]
      have hr : ∀ k, k = (h &&& 0xffff).toNat → Cada.Pool.release p.state k =
          .ok (stateOf (giveBack p.mem p.wf (h &&& 0xffff) (by omega))) := by
        rintro _ rfl; exact release_of_returned s p.wf (by omega) hl
      rw [e, ite_eq_left ⟨hi, hw⟩]
      simp only [hr _ e16.symm]
      simp [Pool.releaseHandleReply]; rfl
    · have e : releaseHandle p h = p.status 2 := by
        unfold releaseHandle
        simp only
        rw [dite_eq_left ((hc _).mpr hi), dite_eq_right (by rw [Mem.get_eq, ea, e16]; exact hw)]
      rw [e, ite_eq_right (fun x => hw x.2)]
      simp [Pool.releaseHandleReply]
  · have e : releaseHandle p h = p.status 2 := by
      unfold releaseHandle
      simp only
      rw [dite_eq_right (by rw [hc]; exact hi)]
    rw [e, ite_eq_right (fun x => hi x.1)]
    simp [Pool.releaseHandleReply]

/-! ## Starting, and any sequence of calls -/

/-- `poolWords` answers 0 for exactly the pools that cannot be. -/
theorem poolWords_valid (c b : UInt64) :
    poolWords c b ≠ 0 ↔ (0 < c.toNat ∧ c.toNat ≤ 2 ^ 16) ∧ 0 < b.toNat ∧ b.toNat ≤ c.toNat := by
  rw [poolWords_ne_zero]; omega

/-- A started pool is the specification's, whatever the memory held. -/
theorem start_eq (c b f l : UInt64) (s : Storage c b f l) :
    Cada.Pool.start (.tagged l.toNat) c.toNat f.toNat = .ok (start c b f l s).state ∧
      (start c b f l s).limit = b.toNat := by
  obtain ⟨h1, h2, h3⟩ := poolWords_ne_zero.mp s.valid
  have st := startMem_spec s
  refine ⟨?_, st.batch⟩
  unfold Cada.Pool.start
  rw [ite_eq_left ⟨⟨by omega, h1⟩, s.range⟩]
  congr 1
  show _ = stateOf (startMem c b f l s)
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
  /-- `cada_pool_release_all`. -/
  | releaseAll

/-- What a call does to the pool. -/
def Call.run (p : Pool) : Call → Pool
  | .take => Pool.take p
  | .takeMany n => Pool.takeMany p n
  | .takeRun n => Pool.takeRun p n
  | .resolve h => Pool.resolve p h
  | .releaseHandle h => Pool.releaseHandle p h
  | .releaseAll => Pool.releaseAll p

/-- What a call answers, read from the pool it leaves. -/
def Call.reply (p : Pool) : Call → Reply
  | .take => p.takeReply
  | .takeMany _ => p.takeManyReply
  | .takeRun _ => p.takeRunReply
  | .resolve _ => p.resolveReply
  | .releaseHandle _ => p.releaseHandleReply
  | .releaseAll => p.releaseAllReply

/-- The specification's request for a call, in a pool with this batch limit. -/
def Call.request (limit : Nat) : Call → Request
  | .take => .take
  | .takeMany n => .takeMany (min n.toNat limit)
  | .takeRun n => .takeRun (if n.toNat ≤ limit then n.toNat else 0)
  | .resolve h => .resolve (.decode h.toNat)
  | .releaseHandle h => .releaseHandle (.decode h.toNat)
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
  | releaseAll => exact releaseAll_eq p

/-- No call changes the batch limit. -/
theorem limit_run (p : Pool) (c : Call) : (c.run p).limit = p.limit := by
  have gb : ∀ (i : UInt64) (hi : i.toNat < cap p.mem) (hw : Wf (giveBack p.mem p.wf i hi)),
      (p.mem.read (21 + i.toNat)).toNat % 2 = 1 →
      (⟨giveBack p.mem p.wf i hi, hw⟩ : Pool).limit = p.limit := by
    intro i hi hw hl
    simp only [Pool.limit, batch, (giveBack_spec p.wf i hi hl).frame 3 (.inl (by omega))]
  cases c with
  | take =>
    show (take p).limit = _
    unfold take
    split
    next h =>
      have h0 : p.mem.read 4 ≠ 0 := by simpa using h
      have hd : (1 : UInt64).toNat < p.mem.size := by
        have := p.wf.index.size_gt; simp; omega
      have := (issue_spec p.wf h0 1 hd (.inl rfl)).frame 3 (by simp) (.inl (by omega))
      rw [limit_status]
      simp only [Pool.limit, batch, this]
    next => simp
  | takeMany n =>
    show (takeMany p n).limit = _
    unfold takeMany
    simp only
    split <;> split
    · simp
    · rw [limit_status]
      exact (issueMany_spec p _ _ 0 _ _ (by simp)).2.2.2.2.2
    · simp
    · rw [limit_status]
      exact (issueMany_spec p _ _ 0 _ _ (by simp)).2.2.2.2.2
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
theorem out_of_range_stale (c b f l : UInt64) (s : Storage c b f l) {h : UInt64}
    (hh : h.toNat / 65536 < f.toNat ∨ l.toNat < h.toNat / 65536) (cs : List Call) :
    (resolve (cs.foldl Call.run (start c b f l s)) h).resolveReply = .refused .stale := by
  have h3 := resolve_eq (cs.foldl Call.run (start c b f l s)) h
  rw [run_eq] at h3
  simp only [Cada.Pool.exec, (Cada.Pool.out_of_range_refused (start_eq c b f l s).1 _
    (x := .decode h.toNat) hh).1, Prod.mk.injEq] at h3
  exact h3.2.symm

end

end Cada.Core.Pool

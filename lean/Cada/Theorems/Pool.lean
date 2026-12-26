-- SPDX-License-Identifier: MIT
import Cada.Spec.Pool

/-!
# Slot pool: theorems

A slot is never handed out while it is held, the counts always add up to the
capacity, a refusal is true, and a handle that was given back is refused for
ever after.
-/

namespace Cada.Pool

/-! ## Handles as words -/

/-- A handle survives the trip through its 64-bit form. -/
theorem decode_encode {h : Handle} (hf : h.Fits) : Handle.decode h.encode = h := by
  obtain ⟨i, g⟩ := h
  have : i < maxCapacity := hf.1
  simp only [Handle.decode, Handle.encode, Handle.mk.injEq]
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt this
  · rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt this, Nat.add_zero]

/-- The encoded form fits a 64-bit word. -/
theorem encode_lt {h : Handle} (hf : h.Fits) : h.encode < 2 ^ 64 := by
  have h1 := hf.1
  have h2 := hf.2
  simp only [Handle.encode, maxCapacity, generations] at *
  omega

/-! ## One slot at a time -/

theorem countP_set (p : Slot → Bool) : ∀ (l : List Slot) (i : Nat) (x y : Slot), l[i]? = some x →
    (l.set i y).countP p + (if p x then 1 else 0) = l.countP p + (if p y then 1 else 0) := by
  intro l
  induction l with
  | nil => intro i x y h; simp at h
  | cons a l ih =>
    intro i x y h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.countP_cons]; omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have := ih i x y h
      simp only [List.set_cons_succ, List.countP_cons]; omega

/-- A pool starts with every slot free. -/
theorem start_spec {kind : Kind} {n f : Nat} {s : State} (h : start kind n f = .ok s) :
    s.Invariant ∧ s.kind = kind ∧ s.capacity = n ∧ s.freeCount = n := by
  unfold start at h
  split at h
  · rename_i hn
    cases h
    refine ⟨⟨by simpa [State.capacity] using hn.1.1, by simpa [State.capacity] using hn.1.2,
      hn.2.2, ?_⟩,
      rfl, by simp [State.capacity], by simp [State.freeCount, List.countP_replicate, Slot.isFree]⟩
    intro x hx
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hx
    exact hn.2.1
  · cases h

/-- Free, live, closed and retired slots together are the capacity, in every state. -/
theorem counts_conserved (s : State) :
    s.freeCount + s.liveCount + s.closedCount + s.retiredCount = s.capacity := by
  unfold State.freeCount State.liveCount State.closedCount State.retiredCount State.capacity
  induction s.slots with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons, List.length_cons]
    cases a <;> simp [Slot.isFree, Slot.isLive, Slot.isClosed, Slot.isRetired] <;> omega

/-- What a successful `take` did: it picked the lowest free slot, which nobody
held, and marked it held under the handle returned. -/
theorem take_ok {s s' : State} {h : Handle} (e : take s = .ok (h, s')) :
    s.slots[h.index]? = some (.free h.generation) ∧
      (∀ j < h.index, ∀ g, s.slots[j]? ≠ some (.free g)) ∧
      s' = { s with slots := s.slots.set h.index (.live h.generation) } := by
  unfold take at e
  split at e
  · cases e
  · rename_i i hi
    split at e
    · rename_i g hg
      simp only [Except.ok.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨hg, fun j hj g' hg' => ?_, rfl⟩
      obtain ⟨_, _, h3⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
      obtain ⟨hlt, hgj⟩ := List.getElem?_eq_some_iff.mp hg'
      have := h3 j hj
      rw [hgj] at this
      simp [Slot.isFree] at this
    · cases e

/-- `take` refuses exactly when no slot is free. -/
theorem take_refuses_iff (s : State) (r : Refusal) :
    take s = .error r ↔ s.freeCount = 0 ∧ r = .exhausted := by
  unfold take
  split
  · rename_i hn
    have : s.freeCount = 0 := by
      unfold State.freeCount
      rw [List.countP_eq_zero]
      simpa [List.findIdx?_eq_none_iff] using hn
    simp [this, eq_comm]
  · rename_i i hi
    obtain ⟨hlt, h2, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    have hpos : s.freeCount ≠ 0 := by
      unfold State.freeCount
      exact Nat.pos_iff_ne_zero.mp (List.countP_pos_iff.mpr ⟨_, List.getElem_mem hlt, h2⟩)
    have hg : s.slots[i]? = some s.slots[i] := List.getElem?_eq_getElem hlt
    rcases hx : s.slots[i] with g | g | g | _
    · rw [hx] at hg; simp [hg, hpos]
    all_goals rw [hx] at h2; simp [Slot.isFree] at h2

/-- What a successful `release` did. -/
theorem release_ok {s s' : State} {i : Nat} (e : release s i = .ok s') :
    ∃ g, s.slots[i]? = some (.live g) ∧ s' = { s with slots := s.slots.set i (s.kind.next g) } := by
  unfold release at e
  split at e
  · rename_i g hg; cases e; exact ⟨g, hg, rfl⟩
  · cases e

/-- `release` is accepted exactly for held slots. -/
theorem release_accepts_iff (s : State) (i : Nat) : (∃ s', release s i = .ok s') ↔ s.Live i := by
  unfold release State.Live
  split
  · rename_i g hg; simp [hg]
  · rename_i hn; simpa using fun g hg => hn g hg

/-- A handle resolves exactly when a tagged pool holds the slot under it. -/
theorem resolve_ok_iff (s : State) (h : Handle) (i : Nat) :
    resolve s h = .ok i ↔ (∃ l, s.kind = .tagged l) ∧ s.Holds h ∧ i = h.index := by
  unfold resolve State.Holds
  split
  · rename_i hk; simp [hk]
  · rename_i hk
    split
    · rename_i hh; simp [hk, hh, eq_comm]
    · rename_i hh; simp [hh]

theorem releaseHandle_ok {s s' : State} {h : Handle} (e : releaseHandle s h = .ok s') :
    (∃ l, s.kind = .tagged l) ∧ s.Holds h ∧ release s h.index = .ok s' := by
  unfold releaseHandle at e
  split at e
  · rename_i i hi
    obtain ⟨h1, h2, rfl⟩ := (resolve_ok_iff s h i).mp hi
    exact ⟨h1, h2, e⟩
  · cases e

/-! ## The invariant, and time

`Later s s'` is all that can happen to a pool: every slot either stays, is taken
at the generation it had, or moves on for good. -/

/-- How a slot of a tagged pool may change over time. -/
def Slot.Later : Slot → Slot → Prop
  | .free g, .free g' => g ≤ g'
  | .free g, .live g' => g ≤ g'
  | .live g, .live g' => g ≤ g'
  | .live g, .free g' => g < g'
  | .free g, .closed g' => g ≤ g'
  | .live g, .closed g' => g ≤ g'
  | .closed g, .closed g' => g ≤ g'
  | .closed g, .free g' => g < g'
  | .closed g, .live g' => g < g'
  | .closed _, .retired => True
  | .retired, .retired => True
  | .free _, .retired => True
  | .live _, .retired => True
  | .retired, _ => False

theorem Slot.Later.refl (x : Slot) : x.Later x := by cases x <;> simp [Later]

theorem Slot.Later.trans {x y z : Slot} (h : x.Later y) (h' : y.Later z) : x.Later z := by
  cases x <;> cases y <;> cases z <;> simp_all [Later] <;> omega

/-- `s'` is reachable in time from `s`, slot by slot. -/
def State.Later (s s' : State) : Prop :=
  s'.kind = s.kind ∧ s'.capacity = s.capacity ∧
    (∀ l, s.kind = .tagged l → ∀ (i : Nat) (x : Slot), s.slots[i]? = some x → ∃ x', s'.slots[i]? = some x' ∧ x.Later x')

theorem State.Later.refl (s : State) : s.Later s :=
  ⟨rfl, rfl, fun _ _ _ x h => ⟨x, h, Slot.Later.refl x⟩⟩

theorem State.Later.trans {a b c : State} (h : a.Later b) (h' : b.Later c) : a.Later c := by
  refine ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun l hk i x hx => ?_⟩
  obtain ⟨y, hy, h1⟩ := h.2.2 l hk i x hx
  obtain ⟨z, hz, h2⟩ := h'.2.2 l (h.1.trans hk) i y hy
  exact ⟨z, hz, h1.trans h2⟩

private theorem later_set {s : State} {i : Nat} {x y : Slot} (hx : s.slots[i]? = some x)
    (h : ∀ l, s.kind = .tagged l → x.Later y) : s.Later { s with slots := s.slots.set i y } := by
  refine ⟨rfl, by simp [State.capacity], fun l hk j z hz => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [hx] at hz
    cases hz
    exact ⟨y, by simp [(List.getElem?_eq_some_iff.mp hx).1], h l hk⟩
  · exact ⟨z, by simp [List.getElem?_set_ne hij, hz], Slot.Later.refl z⟩

private theorem invariant_set {s : State} {i : Nat} {y : Slot} (hs : s.Invariant)
    (h : y.Ok s.kind) :
    State.Invariant { s with slots := s.slots.set i y } := by
  refine ⟨by simpa [State.capacity] using hs.1, by simpa [State.capacity] using hs.2.1, hs.2.2.1, ?_⟩
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact hs.2.2.2 x hx
  · exact h

theorem take_step {s s' : State} {h : Handle} (e : take s = .ok (h, s')) :
    s.Later s' ∧ (s.Invariant → s'.Invariant ∧ h.Fits) := by
  obtain ⟨h1, -, rfl⟩ := take_ok e
  refine ⟨later_set h1 fun _ _ => Nat.le_refl _, fun hs => ?_⟩
  have hg := hs.2.2.2 _ (List.mem_of_getElem? h1)
  have hi := (List.getElem?_eq_some_iff.mp h1).1
  exact ⟨invariant_set hs hg, Nat.lt_of_lt_of_le hi hs.2.1, Nat.lt_of_le_of_lt hg hs.2.2.1⟩

theorem release_step {s s' : State} {i : Nat} (e : release s i = .ok s') :
    s.Later s' ∧ (s.Invariant → s'.Invariant) := by
  obtain ⟨g, hg, rfl⟩ := release_ok e
  refine ⟨later_set hg fun l hk => ?_, fun hs => invariant_set hs ?_⟩
  · rw [hk]; unfold Kind.next; dsimp only; split <;> simp [Slot.Later]
  · have hh := hs.2.2.2 _ (List.mem_of_getElem? hg)
    unfold Kind.next
    cases hk : s.kind with
    | plain => rw [hk] at hh; exact hh
    | tagged l =>
      dsimp only
      split
      · rename_i hlt; exact hlt
      · exact fun h => nomatch h

theorem takeUpTo_step : ∀ (n : Nat) (s : State), s.Later (takeUpTo s n).2 ∧
    (s.Invariant → (takeUpTo s n).2.Invariant) := by
  intro n
  induction n with
  | zero => intro s; exact ⟨State.Later.refl s, id⟩
  | succ n ih =>
    intro s
    unfold takeUpTo
    split
    · exact ⟨State.Later.refl s, id⟩
    · rename_i h s' e
      have h1 := take_step e
      have h2 := ih s'
      exact ⟨h1.1.trans h2.1, fun hs => h2.2 (h1.2 hs).1⟩

/-- What a successful `takeAt` did. -/
theorem takeAt_ok {s s' : State} {i : Nat} {h : Handle} (e : takeAt s i = .ok (h, s')) :
    h.index = i ∧ s.slots[i]? = some (.free h.generation) ∧
      s' = { s with slots := s.slots.set i (.live h.generation) } := by
  unfold takeAt at e
  split at e
  · rename_i g hg; cases e; exact ⟨rfl, hg, rfl⟩
  · cases e

theorem takeFrom_step : ∀ (n : Nat) (s : State) (i : Nat), s.Later (takeFrom s i n).2 ∧
    (s.Invariant → (takeFrom s i n).2.Invariant) := by
  intro n
  induction n with
  | zero => intro s i; exact ⟨State.Later.refl s, id⟩
  | succ n ih =>
    intro s i
    unfold takeFrom
    split
    · exact ⟨State.Later.refl s, id⟩
    · rename_i h s' e
      obtain ⟨-, h1, rfl⟩ := takeAt_ok e
      have h2 := ih { s with slots := s.slots.set i (.live h.generation) } (i + 1)
      refine ⟨(later_set h1 fun _ _ => Nat.le_refl _).trans h2.1, fun hs => h2.2 ?_⟩
      have hg : h.generation ≤ s.kind.last := hs.2.2.2 _ (List.mem_of_getElem? h1)
      exact invariant_set hs hg

/-- What a successful `takeRun` did: it took the first run there is. -/
theorem takeRun_ok {s : State} {n : Nat} {r : List Handle × State} (e : takeRun s n = .ok r) :
    (0 < n ∧ n ≤ groupSize) ∧ ∃ i, s.FreeRun n i ∧ (∀ j < i, ¬ s.FreeRun n j) ∧
      r = takeFrom s i n := by
  unfold takeRun at e
  split at e
  · rename_i hn
    split at e
    · cases e
    · rename_i i hi
      cases e
      obtain ⟨h1, -, h3⟩ := List.find?_range_eq_some.mp hi
      exact ⟨hn, i, of_decide_eq_true h1, fun j hj => by simpa using h3 j hj, rfl⟩
  · cases e

theorem releaseEach_step : ∀ (hs : List Handle) (s : State), s.Later (releaseEach s hs).2 ∧
    (s.Invariant → (releaseEach s hs).2.Invariant) := by
  intro hs
  induction hs with
  | nil => intro s; exact ⟨State.Later.refl s, id⟩
  | cons h hs ih =>
    intro s
    unfold releaseEach
    split
    · exact ih s
    · rename_i s' e
      have h1 := release_step (releaseHandle_ok e).2.2
      exact ⟨h1.1.trans (ih s').1, fun hi => (ih s').2 (h1.2 hi)⟩

theorem getElem?_releaseAll (s : State) (i : Nat) :
    (releaseAll s).slots[i]? = (s.slots[i]?).map (Slot.ended s.kind) := by
  simp [releaseAll]

theorem ended_live (kind : Kind) (g : Nat) : (Slot.live g).ended kind = kind.next g := rfl

theorem ended_ok {kind : Kind} {x : Slot} (h : x.Ok kind) : (x.ended kind).Ok kind := by
  cases x with
  | live g =>
    unfold Slot.ended Kind.next
    cases kind with
    | plain => exact h
    | tagged l =>
      dsimp only
      split
      · rename_i hlt; exact hlt
      · exact fun h => nomatch h
  | _ => exact h

theorem releaseAll_step (s : State) :
    s.Later (releaseAll s) ∧ (s.Invariant → (releaseAll s).Invariant) := by
  refine ⟨⟨rfl, by simp [releaseAll, State.capacity], fun l hk i x hx => ?_⟩, fun hs => ?_⟩
  · refine ⟨x.ended s.kind, by rw [getElem?_releaseAll, hx]; rfl, ?_⟩
    rw [hk]
    cases x with
    | live g => unfold Slot.ended Kind.next; dsimp only; split <;> simp [Slot.Later]
    | _ => exact Slot.Later.refl _
  · refine ⟨by simpa [releaseAll, State.capacity] using hs.1,
      by simpa [releaseAll, State.capacity] using hs.2.1, hs.2.2.1, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ended_ok (hs.2.2.2 y hy)

theorem ok_next {kind : Kind} {g : Nat} (h : g ≤ kind.last) : (kind.next g).Ok kind := by
  unfold Kind.next
  cases kind with
  | plain => exact h
  | tagged l =>
    dsimp only
    split
    · rename_i hlt; exact hlt
    · exact fun h => nomatch h

/-- What a successful `close` did. -/
theorem close_ok {s s' : State} {h : Handle} (e : close s h = .ok s') :
    (∃ l, s.kind = .tagged l) ∧ s.Holds h ∧
      s' = { s with slots := s.slots.set h.index (.closed h.generation) } := by
  unfold close at e
  split at e
  · rename_i i hi
    obtain ⟨h1, h2, rfl⟩ := (resolve_ok_iff s h i).mp hi
    cases e; exact ⟨h1, h2, rfl⟩
  · cases e

/-- What a successful `reuse` did. -/
theorem reuse_ok {s s' : State} {h : Handle} (e : reuse s h = .ok s') :
    (∃ l, s.kind = .tagged l) ∧ s.Closed h ∧
      s' = { s with slots := s.slots.set h.index (s.kind.next h.generation) } := by
  unfold reuse at e
  split at e
  · cases e
  · rename_i l hk
    split at e
    · rename_i hc; cases e; exact ⟨⟨l, hk⟩, hc, rfl⟩
    · cases e

theorem close_step {s s' : State} {h : Handle} (e : close s h = .ok s') :
    s.Later s' ∧ (s.Invariant → s'.Invariant) := by
  obtain ⟨⟨l, hk⟩, hh, rfl⟩ := close_ok e
  refine ⟨later_set hh fun _ _ => Nat.le_refl _, fun hs => invariant_set hs ?_⟩
  exact ⟨by rw [hk]; exact fun h => (nomatch h), hs.2.2.2 _ (List.mem_of_getElem? hh)⟩

theorem reuse_step {s s' : State} {h : Handle} (e : reuse s h = .ok s') :
    s.Later s' ∧ (s.Invariant → s'.Invariant) := by
  obtain ⟨-, hc, rfl⟩ := reuse_ok e
  refine ⟨later_set hc fun l hk => ?_, fun hs => invariant_set hs (ok_next ?_)⟩
  · rw [hk]; unfold Kind.next; dsimp only; split <;> simp [Slot.Later]
  · exact (hs.2.2.2 _ (List.mem_of_getElem? hc)).2

/-- Any call moves the pool forward in time and keeps the invariant. -/
theorem exec_step (s : State) (r : Request) :
    s.Later (exec s r).1 ∧ (s.Invariant → (exec s r).1.Invariant) := by
  cases r with
  | take =>
    rcases e : take s with r | ⟨h, s'⟩
    · simpa [exec, e] using State.Later.refl s
    · have := take_step e
      simpa [exec, e] using ⟨this.1, fun hs => (this.2 hs).1⟩
  | takeMany n =>
    rcases e : takeMany s n with r | ⟨h, s'⟩
    · simpa [exec, e] using State.Later.refl s
    · unfold takeMany at e
      split at e
      · cases e
      · have := takeUpTo_step n s
        simp only [Except.ok.injEq] at e
        rw [e] at this
        rename_i hn
        simpa [exec, takeMany, hn, e] using this
  | takeRun n =>
    rcases e : takeRun s n with r | ⟨hs, s'⟩
    · simpa [exec, e] using State.Later.refl s
    · obtain ⟨-, i, -, -, h⟩ := takeRun_ok e
      have := takeFrom_step n s i
      rw [← h] at this
      simpa [exec, e] using this
  | release i =>
    rcases e : release s i with r | s'
    · simpa [exec, e] using State.Later.refl s
    · simpa [exec, e] using release_step e
  | resolve h =>
    rcases e : resolve s h with r | i <;> simpa [exec, e] using State.Later.refl s
  | releaseHandle h =>
    rcases e : releaseHandle s h with r | s'
    · simpa [exec, e] using State.Later.refl s
    · simpa [exec, e] using release_step (releaseHandle_ok e).2.2
  | releaseMany hs => exact releaseEach_step hs s
  | close h =>
    rcases e : close s h with r | s'
    · simpa [exec, e] using State.Later.refl s
    · simpa [exec, e] using close_step e
  | reuse h =>
    rcases e : reuse s h with r | s'
    · simpa [exec, e] using State.Later.refl s
    · simpa [exec, e] using reuse_step e
  | nextUsed i => exact ⟨State.Later.refl s, id⟩
  | releaseAll => exact releaseAll_step s

theorem run_step (reqs : List Request) : ∀ s : State,
    s.Later (run s reqs) ∧ (s.Invariant → (run s reqs).Invariant) := by
  induction reqs with
  | nil => intro s; exact ⟨State.Later.refl s, id⟩
  | cons r rest ih =>
    intro s
    have h1 := exec_step s r
    have h2 := ih (exec s r).1
    exact ⟨h1.1.trans h2.1, fun hs => h2.2 (h1.2 hs)⟩

/-- A refused call changes nothing. -/
theorem exec_refused {s : State} {req : Request} {r : Refusal} (h : (exec s req).2 = .refused r) :
    (exec s req).1 = s := by
  cases req with
  | releaseAll | releaseMany _ => cases h
  | nextUsed _ => rfl
  | _ => simp only [exec] at h ⊢ <;> split <;> simp_all

/-- Giving back several slots in one call is giving them back one call at a time. -/
theorem releaseEach_eq : ∀ (hs : List Handle) (s : State),
    (releaseEach s hs).2 = run s (hs.map .releaseHandle) ∧
      (releaseEach s hs).1 = releases s (hs.map .releaseHandle) := by
  intro hs
  induction hs with
  | nil => intro s; exact ⟨rfl, rfl⟩
  | cons h hs ih =>
    intro s
    rcases e : releaseHandle s h with r | s'
    · have := ih s
      simpa [releaseEach, run, releases, released, exec, e] using this
    · have := ih s'
      simp only [releaseEach, e, List.map_cons, run, List.foldl_cons, exec, releases, released,
        ite_true]
      exact ⟨this.1, by rw [this.2]; omega⟩

/-! ## No double hand-out -/

/-- A slot handed out was free, so nobody held it; it is held now; and every
other slot is as it was. -/
theorem take_exclusive {s s' : State} {h : Handle} (e : take s = .ok (h, s')) :
    ¬ s.Live h.index ∧ s'.Holds h ∧ ∀ j, j ≠ h.index → s'.slots[j]? = s.slots[j]? := by
  obtain ⟨h1, -, rfl⟩ := take_ok e
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rintro ⟨g, hg⟩; rw [h1] at hg; cases hg
  · simp [State.Holds, (List.getElem?_eq_some_iff.mp h1).1]
  · simp [List.getElem?_set_ne (Ne.symm hj)]

/-- Giving a slot back frees or retires that slot and touches no other. -/
theorem release_exact {s s' : State} {i : Nat} (e : release s i = .ok s') :
    ¬ s'.Live i ∧ ∀ j, j ≠ i → s'.slots[j]? = s.slots[j]? := by
  obtain ⟨g, hg, rfl⟩ := release_ok e
  refine ⟨?_, fun j hj => by simp [List.getElem?_set_ne (Ne.symm hj)]⟩
  rintro ⟨g', hg'⟩
  simp only [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hg).1, Option.some.injEq] at hg'
  unfold Kind.next at hg'
  split at hg'
  · cases hg'
  · split at hg' <;> cases hg'

/-- The slots taken in one batch are distinct, were all unheld, and are as many
as asked for or as were free, whichever is less. -/
theorem takeUpTo_spec : ∀ (n : Nat) (s : State),
    (takeUpTo s n).1.length = min n s.freeCount ∧
    (takeUpTo s n).1.Pairwise (fun a b => a.index ≠ b.index) ∧
    (∀ h ∈ (takeUpTo s n).1, ¬ s.Live h.index ∧ (takeUpTo s n).2.Holds h) ∧
    ∀ j, (∀ h ∈ (takeUpTo s n).1, h.index ≠ j) → (takeUpTo s n).2.slots[j]? = s.slots[j]? := by
  intro n
  induction n with
  | zero => intro s; simp [takeUpTo]
  | succ n ih =>
    intro s
    unfold takeUpTo
    split
    · rename_i r e
      have := (take_refuses_iff s r).mp e
      simp [this.1]
    · rename_i h s' e
      obtain ⟨h1, h2, h3⟩ := take_exclusive e
      obtain ⟨g1, g2, g3, g4⟩ := ih s'
      obtain ⟨hf, -, hs'⟩ := take_ok e
      have hc : s'.freeCount + 1 = s.freeCount := by
        have := countP_set Slot.isFree s.slots h.index _ (.live h.generation) hf
        simpa [hs', State.freeCount, Slot.isFree] using this
      have hne : ∀ x ∈ (takeUpTo s' n).1, x.index ≠ h.index :=
        fun x hx hi => (g3 x hx).1 ⟨h.generation, hi ▸ h2⟩
      refine ⟨by simp only [List.length_cons, g1]; omega,
        List.pairwise_cons.mpr ⟨fun x hx => (hne x hx).symm, g2⟩, fun x hx => ?_, fun j hj => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨h1, ?_⟩
          unfold State.Holds
          rw [g4 _ hne]; exact h2
        · refine ⟨fun ⟨g, hg⟩ => (g3 x hx).1 ⟨g, ?_⟩, (g3 x hx).2⟩
          rw [h3 _ (hne x hx)]; exact hg
      · rw [g4 j fun x hx => hj x (List.mem_cons_of_mem _ hx),
          h3 j (hj h (List.mem_cons_self ..)).symm]

/-- `takeMany` refuses exactly when something was asked for and nothing is
free. -/
theorem takeMany_refuses_iff (s : State) (n : Nat) (r : Refusal) :
    takeMany s n = .error r ↔ 0 < n ∧ s.freeCount = 0 ∧ r = .exhausted := by
  unfold takeMany
  split
  · rename_i h; simp [h, eq_comm]
  · rename_i h; simp only [reduceCtorEq, false_iff]; exact fun h' => h ⟨h'.1, h'.2.1⟩

/-! ## Runs -/

/-- From a slot on, if the next `n` are free, `takeFrom` takes exactly these. -/
theorem takeFrom_spec : ∀ (n : Nat) (s : State) (i : Nat),
    (∀ t < n, (s.slots[i + t]?).any Slot.isFree = true) →
    (takeFrom s i n).1.map (·.index) = List.range' i n ∧
    (∀ h ∈ (takeFrom s i n).1, ¬ s.Live h.index ∧ (takeFrom s i n).2.Holds h) ∧
    ∀ j, j < i ∨ i + n ≤ j → (takeFrom s i n).2.slots[j]? = s.slots[j]? := by
  intro n
  induction n with
  | zero => intro s i _; simp [takeFrom]
  | succ n ih =>
    intro s i hf
    have h0 := hf 0 (by omega)
    obtain ⟨g, hg⟩ : ∃ g, s.slots[i]? = some (.free g) := by
      rw [Nat.add_zero] at h0
      cases hx : s.slots[i]? with
      | none => simp [hx] at h0
      | some x => cases x <;> simp [hx, Slot.isFree] at h0 ⊢
    have ht : takeAt s i = .ok (⟨i, g⟩, { s with slots := s.slots.set i (.live g) }) := by
      simp [takeAt, hg]
    have hlt := (List.getElem?_eq_some_iff.mp hg).1
    obtain ⟨i1, i2, i3⟩ := ih { s with slots := s.slots.set i (.live g) } (i + 1) (by
      intro t ht
      have := hf (t + 1) (by omega)
      rw [show i + (t + 1) = i + 1 + t by omega] at this
      rw [List.getElem?_set_ne (by omega)]; exact this)
    unfold takeFrom
    rw [ht]
    refine ⟨by simp [i1, List.range'_succ], fun h hh => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.mp hh with rfl | hh
      · refine ⟨fun ⟨g', hg'⟩ => (by rw [hg] at hg'; cases hg'), ?_⟩
        unfold State.Holds
        rw [i3 i (by omega)]; simp [hlt]
      · have hm : h.index ∈ List.range' (i + 1) n := i1 ▸ List.mem_map_of_mem hh
        have := (List.mem_range'_1.mp hm).1
        obtain ⟨a, b⟩ := i2 h hh
        refine ⟨fun ⟨g', hg'⟩ => a ⟨g', ?_⟩, b⟩
        rw [List.getElem?_set_ne (by omega)]; exact hg'
    · rw [i3 j (by omega), List.getElem?_set_ne (by omega)]

/-- **A run is consecutive slots, all of them or none.** They were free, are held now
under the handles returned, are in one group, and no other slot changed. No run there is
starts lower. -/
theorem takeRun_spec {s s' : State} {n : Nat} {hs : List Handle}
    (e : takeRun s n = .ok (hs, s')) :
    ∃ i, hs.map (·.index) = List.range' i n ∧ i % groupSize + n ≤ groupSize ∧
      (∀ h ∈ hs, ¬ s.Live h.index ∧ s'.Holds h) ∧
      (∀ j, j < i ∨ i + n ≤ j → s'.slots[j]? = s.slots[j]?) ∧ ∀ j < i, ¬ s.FreeRun n j := by
  obtain ⟨-, i, h1, h2, h3⟩ := takeRun_ok e
  obtain ⟨g1, g2, g3⟩ := takeFrom_spec n s i h1.2
  rw [← h3] at g1 g2 g3
  exact ⟨i, g1, h1.1, g2, g3, h2⟩

/-- `takeRun` refuses exactly when no run may have `n` slots, or no group has `n`
consecutive slots that are free. -/
theorem takeRun_refuses_iff (s : State) (n : Nat) (r : Refusal) :
    takeRun s n = .error r ↔ (¬ (0 < n ∧ n ≤ groupSize) ∧ r = .badRun) ∨
      ((0 < n ∧ n ≤ groupSize) ∧ (∀ i, ¬ s.FreeRun n i) ∧ r = .exhausted) := by
  unfold takeRun
  by_cases hn : 0 < n ∧ n ≤ groupSize
  · rw [ite_eq_left hn]
    simp only [hn, not_true_eq_false, false_and, true_and, false_or]
    split
    · rename_i h
      rw [List.find?_eq_none] at h
      have : ∀ i, ¬ s.FreeRun n i := by
        intro i hi
        refine h i (List.mem_range.mpr ?_) (decide_eq_true hi)
        have := hi.2 0 hn.1
        rw [Nat.add_zero] at this
        refine Nat.lt_of_not_le fun hle => ?_
        rw [List.getElem?_eq_none hle] at this
        cases this
      simp [this, eq_comm]
    · rename_i i h
      have := of_decide_eq_true (List.find?_range_eq_some.mp h).1
      simp only [reduceCtorEq, false_iff, not_and]
      exact fun h' => absurd this (h' i)
  · rw [ite_eq_right hn]
    simp [hn, eq_comm]

/-! ## Stale handles -/

/-- After its slot was given back, a handle is refused by every later state,
whatever happened in between. -/
theorem stale_refused {s s' : State} {h : Handle} {l : Nat} (hk : s.kind = .tagged l) (hh : s.Holds h)
    (e : release s h.index = .ok s') (reqs : List Request) :
    resolve (run s' reqs) h = .error .stale ∧ releaseHandle (run s' reqs) h = .error .stale := by
  obtain ⟨g, hg, rfl⟩ := release_ok e
  unfold State.Holds at hh
  rw [hh] at hg
  cases hg
  have hlt := (List.getElem?_eq_some_iff.mp hh).1
  obtain ⟨h1, -, h3⟩ := (run_step reqs
    { s with slots := s.slots.set h.index (s.kind.next h.generation) }).1
  obtain ⟨x, hx, hl⟩ := h3 l hk h.index _ (List.getElem?_set_self hlt)
  have hne : ¬ x = .live h.generation := by
    rintro rfl
    rw [hk] at hl
    unfold Kind.next at hl
    dsimp only at hl
    split at hl <;> simp [Slot.Later] at hl
    omega
  have hr : resolve (run { s with slots := s.slots.set h.index (s.kind.next h.generation) } reqs) h
      = .error .stale := by
    unfold resolve
    rw [h1]; simp only [hk]
    rw [hk] at hx
    simp [hx, hne]
  exact ⟨hr, by unfold releaseHandle; rw [hr]⟩

/-- A tagged pool never issues the same handle twice. -/
theorem handles_never_repeat {s s₁ s₂ : State} {h h' : Handle} {l : Nat} (hk : s.kind = .tagged l)
    (e : take s = .ok (h, s₁)) (reqs : List Request)
    (e' : take (run s₁ reqs) = .ok (h', s₂)) : h ≠ h' := by
  rintro rfl
  obtain ⟨-, h2, -⟩ := take_exclusive e
  have hk₁ : s₁.kind = .tagged l := (take_step e).1.1.trans hk
  obtain ⟨-, -, h3⟩ := (run_step reqs s₁).1
  obtain ⟨x, hx, hl⟩ := h3 l hk₁ h.index _ h2
  rw [(take_ok e').1] at hx
  cases hx
  simp [Slot.Later] at hl

/-! ## The range of generations -/

theorem start_first {kind : Kind} {n f : Nat} {s : State} (h : start kind n f = .ok s) :
    f ≤ kind.last := by
  unfold start at h
  split at h
  · rename_i hn; exact hn.2.1
  · cases h

/-- The slot's generation, if it has one, is at least `f`. -/
def Slot.From (f : Nat) : Slot → Prop
  | .free g | .live g | .closed g => f ≤ g
  | .retired => True

/-- No slot ever has a generation below the first. -/
theorem run_from_first {l n f : Nat} {s : State} (h : start (.tagged l) n f = .ok s)
    (reqs : List Request) : ∀ x ∈ (run s reqs).slots, x.From f := by
  have hk := (start_spec h).2.1
  have hc : (run s reqs).slots.length = s.slots.length := (run_step reqs s).1.2.1
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have h0 : s.slots[i]? = some (.free f) := by
    rw [hc] at hi
    unfold start at h
    split at h
    · cases h; exact List.getElem?_replicate_of_lt (by simpa using hi)
    · cases h
  obtain ⟨y, hy, hl⟩ := (run_step reqs s).1.2.2 l hk i _ h0
  rw [List.getElem?_eq_getElem hi] at hy
  cases hy
  revert hl
  cases (run s reqs).slots[i] <;> simp [Slot.Later, Slot.From]

/-- **Handles stay in the range.** Whatever calls are made, a slot is held only under a
generation from the first to the last that the pool started with. -/
theorem held_in_range {l n f : Nat} {s : State} (h : start (.tagged l) n f = .ok s)
    (reqs : List Request) {x : Handle} (hx : (run s reqs).Holds x) :
    f ≤ x.generation ∧ x.generation ≤ l := by
  have hm := List.mem_of_getElem? hx
  refine ⟨run_from_first h reqs _ hm, ?_⟩
  have hi := ((run_step reqs s).2 (start_spec h).1).2.2.2 _ hm
  rw [(run_step reqs s).1.1, (start_spec h).2.1] at hi
  exact hi

/-- So a handle outside it is refused in every state. -/
theorem out_of_range_refused {l n f : Nat} {s : State} (h : start (.tagged l) n f = .ok s)
    (reqs : List Request) {x : Handle} (hx : x.generation < f ∨ l < x.generation) :
    resolve (run s reqs) x = .error .stale ∧ releaseHandle (run s reqs) x = .error .stale := by
  have hr : resolve (run s reqs) x = .error .stale := by
    unfold resolve
    rw [(run_step reqs s).1.1, (start_spec h).2.1]
    refine ite_eq_right fun he => ?_
    have := held_in_range h reqs he
    omega
  exact ⟨hr, by unfold releaseHandle; rw [hr]⟩

/-- **A restarted pool refuses every handle of an earlier life**, although nothing of
the earlier pool is left: it is enough that the two ranges of generations do not meet. -/
theorem earlier_life_refused {l l' n n' f f' : Nat} {s s' s₁ : State} {x : Handle}
    (h : start (.tagged l) n f = .ok s) (h' : start (.tagged l') n' f' = .ok s')
    (hl : l < f' ∨ l' < f) (reqs : List Request) (e : take (run s reqs) = .ok (x, s₁))
    (reqs' : List Request) :
    resolve (run s' reqs') x = .error .stale ∧ releaseHandle (run s' reqs') x = .error .stale := by
  have e1 : exec (run s reqs) .take = (s₁, .taken [x]) := by simp [exec, e]
  have e2 : run s (reqs ++ [.take]) = s₁ := by
    simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil] at e1 ⊢
    rw [e1]
  have hx := held_in_range h (reqs ++ [.take]) (x := x) (by rw [e2]; exact (take_exclusive e).2.1)
  exact out_of_range_refused h' reqs' (by omega)

/-! ## Giving everything back -/

/-- After `releaseAll` no slot is held, every slot that was free, closed or retired is as
it was, and all that are not closed or retired can be taken. -/
theorem releaseAll_spec (s : State) :
    (releaseAll s).kind = s.kind ∧ (releaseAll s).capacity = s.capacity ∧
      (releaseAll s).liveCount = 0 ∧
      (releaseAll s).freeCount + (releaseAll s).closedCount + (releaseAll s).retiredCount =
        s.capacity ∧
      ∀ i, ¬ s.Live i → (releaseAll s).slots[i]? = s.slots[i]? := by
  have h0 : (releaseAll s).liveCount = 0 := by
    unfold State.liveCount
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    cases y with
    | live g =>
      rw [ended_live]; unfold Kind.next
      split
      · simp [Slot.isLive]
      · split <;> simp [Slot.isLive]
    | _ => simp [Slot.ended, Slot.isLive]
  have hc : (releaseAll s).capacity = s.capacity := by simp [releaseAll, State.capacity]
  refine ⟨rfl, hc, h0, ?_, fun i hi => ?_⟩
  · have := counts_conserved (releaseAll s); omega
  · rw [getElem?_releaseAll]
    cases hx : s.slots[i]? with
    | none => rfl
    | some x =>
      cases x with
      | live g => exact absurd ⟨g, hx⟩ hi
      | _ => rfl

/-- The slot can never again be held under generation `g`. -/
def Slot.Past (g : Nat) : Slot → Prop
  | .free g' | .live g' => g < g'
  | .closed g' => g ≤ g'
  | .retired => True

theorem Slot.Past.later {g : Nat} {x y : Slot} (h : x.Past g) (l : x.Later y) : y.Past g := by
  cases x <;> cases y <;> simp_all [Past, Later] <;> omega

/-- **Every handle ends with `releaseAll`.** However a handle's slot fared since it was
issued, once everything is given back the handle is refused by every later state. -/
theorem releaseAll_refuses {s s₁ : State} {h : Handle} {l : Nat} (hk : s.kind = .tagged l)
    (e : take s = .ok (h, s₁)) (before after : List Request) :
    resolve (run (releaseAll (run s₁ before)) after) h = .error .stale ∧
      releaseHandle (run (releaseAll (run s₁ before)) after) h = .error .stale := by
  obtain ⟨-, h2, -⟩ := take_exclusive e
  have hk₁ : s₁.kind = .tagged l := (take_step e).1.1.trans hk
  have l₁ := (run_step before s₁).1
  obtain ⟨x, hx, lx⟩ := l₁.2.2 l hk₁ h.index _ h2
  have hk₂ : (run s₁ before).kind = .tagged l := l₁.1.trans hk₁
  have l₂ := (run_step after (releaseAll (run s₁ before))).1
  obtain ⟨y, hy, ly⟩ := l₂.2.2 l hk₂ h.index (x.ended (.tagged l))
    (by rw [getElem?_releaseAll, hx, hk₂]; rfl)
  have hp : (x.ended (.tagged l)).Past h.generation := by
    cases x with
    | live g =>
      have : h.generation ≤ g := lx
      unfold Slot.ended Kind.next
      dsimp only
      split
      · show h.generation < g + 1; omega
      · trivial
    | free g => exact lx
    | closed g => exact lx
    | retired => trivial
  have hy' := hp.later ly
  have hr : resolve (run (releaseAll (run s₁ before)) after) h = .error .stale := by
    unfold resolve
    rw [l₂.1.trans hk₂]
    refine ite_eq_right fun he => ?_
    rw [hy] at he
    cases he
    exact Nat.lt_irrefl _ hy'
  exact ⟨hr, by unfold releaseHandle; rw [hr]⟩

/-! ## Closed slots -/

/-- `close` is accepted exactly when `resolve` is: for a current handle. -/
theorem close_accepts_iff (s : State) (h : Handle) :
    (∃ s', close s h = .ok s') ↔ (∃ l, s.kind = .tagged l) ∧ s.Holds h := by
  constructor
  · rintro ⟨s', e⟩; exact ⟨(close_ok e).1, (close_ok e).2.1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, by unfold close; rw [(resolve_ok_iff s h h.index).mpr ⟨h1, h2, rfl⟩]⟩

/-- `close` changes the one slot, which is closed under the handle then. -/
theorem close_exact {s s' : State} {h : Handle} (e : close s h = .ok s') :
    s.Holds h ∧ s'.Closed h ∧ ∀ j, j ≠ h.index → s'.slots[j]? = s.slots[j]? := by
  obtain ⟨-, hh, rfl⟩ := close_ok e
  refine ⟨hh, ?_, fun j hj => by simp [List.getElem?_set_ne (Ne.symm hj)]⟩
  simp [State.Closed, (List.getElem?_eq_some_iff.mp hh).1]

/-- `reuse` is accepted exactly for the handle that a slot was closed under. -/
theorem reuse_accepts_iff (s : State) (h : Handle) :
    (∃ s', reuse s h = .ok s') ↔ (∃ l, s.kind = .tagged l) ∧ s.Closed h := by
  constructor
  · rintro ⟨s', e⟩; exact ⟨(reuse_ok e).1, (reuse_ok e).2.1⟩
  · rintro ⟨⟨l, hk⟩, h2⟩
    unfold State.Closed at h2
    exact ⟨_, by unfold reuse; rw [hk]; exact ite_eq_left h2⟩

/-- `reuse` leaves the slot as giving it back in one step would, and changes no other. -/
theorem reuse_exact {s s' : State} {h : Handle} (e : reuse s h = .ok s') :
    s'.slots[h.index]? = some (s.kind.next h.generation) ∧
      ∀ j, j ≠ h.index → s'.slots[j]? = s.slots[j]? := by
  obtain ⟨-, hc, rfl⟩ := reuse_ok e
  exact ⟨by simp [(List.getElem?_eq_some_iff.mp hc).1],
    fun j hj => by simp [List.getElem?_set_ne (Ne.symm hj)]⟩

/-- Closing a slot and letting it be used again is giving it back. -/
theorem close_reuse {s s₁ s₂ : State} {h : Handle} (e : close s h = .ok s₁)
    (e' : reuse s₁ h = .ok s₂) : releaseHandle s h = .ok s₂ := by
  obtain ⟨h1, hh, rfl⟩ := close_ok e
  obtain ⟨-, -, rfl⟩ := reuse_ok e'
  unfold releaseHandle
  rw [(resolve_ok_iff s h h.index).mpr ⟨h1, hh, rfl⟩]
  unfold State.Holds at hh
  simp [release, hh]

theorem set_keeps {s : State} {i j g : Nat} {x y : Slot} (hx : s.slots[i]? = some x)
    (hc : s.slots[j]? = some (.closed g)) (hn : x ≠ .closed g) :
    (s.slots.set i y)[j]? = some (.closed g) := by
  have : i ≠ j := by rintro rfl; rw [hx] at hc; exact hn (Option.some.inj hc)
  rw [List.getElem?_set_ne this]; exact hc

theorem releaseHandle_keeps {s s' : State} {h h' : Handle} (hc : s.Closed h)
    (e : releaseHandle s h' = .ok s') : s'.Closed h := by
  obtain ⟨g, hg, rfl⟩ := release_ok (releaseHandle_ok e).2.2
  exact set_keeps hg hc (by simp)

/-- One call leaves a closed slot closed, unless it is the `reuse` of that slot. -/
theorem exec_keeps {s : State} {h : Handle} (hc : s.Closed h) {r : Request}
    (hr : r ≠ .reuse h) : (exec s r).1.Closed h := by
  cases r with
  | take =>
    rcases e : take s with r | ⟨h', s'⟩
    · simpa [exec, e] using hc
    · obtain ⟨h1, -, rfl⟩ := take_ok e
      simp only [exec, e]; exact set_keeps h1 hc (by simp)
  | takeMany n =>
    have key : ∀ (n : Nat) (s : State), s.Closed h → (takeUpTo s n).2.Closed h := by
      intro n
      induction n with
      | zero => intro s hc; exact hc
      | succ n ih =>
        intro s hc
        unfold takeUpTo
        split
        · exact hc
        · rename_i h' s' e
          obtain ⟨h1, -, rfl⟩ := take_ok e
          exact ih _ (set_keeps h1 hc (by simp))
    simp only [exec, takeMany]
    by_cases hn : 0 < n ∧ s.freeCount = 0
    · rw [ite_eq_left hn]; exact hc
    · rw [ite_eq_right hn]; exact key n s hc
  | takeRun n =>
    have key : ∀ (n : Nat) (s : State) (i : Nat), s.Closed h → (takeFrom s i n).2.Closed h := by
      intro n
      induction n with
      | zero => intro s i hc; exact hc
      | succ n ih =>
        intro s i hc
        unfold takeFrom
        split
        · exact hc
        · rename_i h' s' e
          obtain ⟨-, h1, rfl⟩ := takeAt_ok e
          exact ih _ _ (set_keeps h1 hc (by simp))
    rcases e : takeRun s n with r | ⟨hs, s'⟩
    · simpa [exec, e] using hc
    · obtain ⟨-, i, -, -, e'⟩ := takeRun_ok e
      have := key n s i hc
      rw [← e'] at this
      simpa [exec, e] using this
  | release i =>
    rcases e : release s i with r | s'
    · simpa [exec, e] using hc
    · obtain ⟨g, hg, rfl⟩ := release_ok e
      simp only [exec, e]; exact set_keeps hg hc (by simp)
  | resolve h' => rcases e : resolve s h' with r | i <;> simpa [exec, e] using hc
  | releaseHandle h' =>
    rcases e : releaseHandle s h' with r | s'
    · simpa [exec, e] using hc
    · simpa [exec, e] using releaseHandle_keeps hc e
  | releaseMany hs =>
    show (releaseEach s hs).2.Closed h
    clear hr
    induction hs generalizing s with
    | nil => exact hc
    | cons h' hs ih =>
      unfold releaseEach
      split
      · exact ih hc
      · rename_i s' e; exact ih (releaseHandle_keeps hc e)
  | close h' =>
    rcases e : close s h' with r | s'
    · simpa [exec, e] using hc
    · obtain ⟨-, h1, rfl⟩ := close_ok e
      simp only [exec, e]; exact set_keeps h1 hc (by simp)
  | reuse h' =>
    rcases e : reuse s h' with r | s'
    · simpa [exec, e] using hc
    · obtain ⟨-, h1, rfl⟩ := reuse_ok e
      simp only [exec, e]
      by_cases he : h'.index = h.index
      · unfold State.Closed at h1 hc
        rw [he, hc] at h1
        have hg := Slot.closed.inj (Option.some.inj h1)
        exact absurd (show Request.reuse h' = .reuse h by cases h; cases h'; simp_all) hr
      · show (s.slots.set _ _)[_]? = _
        rw [List.getElem?_set_ne he]; exact hc
  | nextUsed i => exact hc
  | releaseAll =>
    show (releaseAll s).slots[h.index]? = _
    rw [getElem?_releaseAll, show s.slots[h.index]? = _ from hc]; rfl

/-- **A closed slot stays out of use.** Whatever calls are made, it stays closed until it is
let go under the same handle. -/
theorem closed_stays {h : Handle} : ∀ (reqs : List Request) (s : State), s.Closed h →
    .reuse h ∉ reqs → (run s reqs).Closed h := by
  intro reqs
  induction reqs with
  | nil => intro s hc _; exact hc
  | cons r rest ih =>
    intro s hc hn
    exact ih _ (exec_keeps hc fun e => hn (e ▸ List.mem_cons_self ..))
      fun hm => hn (List.mem_cons_of_mem _ hm)

/-- So no call hands it out. -/
theorem closed_not_taken {s s' : State} {h h' : Handle} (hc : s.Closed h) (reqs : List Request)
    (hn : .reuse h ∉ reqs) (e : take (run s reqs) = .ok (h', s')) : h'.index ≠ h.index := by
  intro he
  have h1 := closed_stays reqs s hc hn
  unfold State.Closed at h1
  rw [← he, (take_ok e).1] at h1
  cases h1

/-- The handle that a slot was closed under is refused by every later state. -/
theorem closed_refuses {s : State} {h : Handle} {l : Nat} (hk : s.kind = .tagged l)
    (hc : s.Closed h) (reqs : List Request) :
    resolve (run s reqs) h = .error .stale ∧ releaseHandle (run s reqs) h = .error .stale ∧
      close (run s reqs) h = .error .stale := by
  obtain ⟨h1, -, h3⟩ := (run_step reqs s).1
  obtain ⟨x, hx, lx⟩ := h3 l hk h.index _ hc
  have hr : resolve (run s reqs) h = .error .stale := by
    unfold resolve
    rw [h1, hk]
    refine ite_eq_right fun he => ?_
    rw [hx] at he
    cases he
    exact Nat.lt_irrefl _ lx
  exact ⟨hr, by unfold releaseHandle; rw [hr], by unfold close; rw [hr]⟩

/-- A slot is let go once: after that, and after a release in one step, every later state
refuses to let it go under that handle again. -/
theorem reuse_refused {s s' : State} {h : Handle} {l : Nat} (hk : s.kind = .tagged l)
    (e : reuse s h = .ok s' ∨ releaseHandle s h = .ok s') (reqs : List Request) :
    reuse (run s' reqs) h = .error .stale := by
  have key : ∃ x, (x = .closed h.generation ∨ x = .live h.generation) ∧
      s.slots[h.index]? = some x ∧
      s' = { s with slots := s.slots.set h.index (s.kind.next h.generation) } := by
    rcases e with e | e
    · obtain ⟨-, hc, h2⟩ := reuse_ok e
      exact ⟨_, .inl rfl, hc, h2⟩
    · obtain ⟨-, hh, h2⟩ := releaseHandle_ok e
      obtain ⟨g, hg, h3⟩ := release_ok h2
      unfold State.Holds at hh
      rw [hh] at hg
      cases hg
      exact ⟨_, .inr rfl, hh, h3⟩
  obtain ⟨x, -, hx, rfl⟩ := key
  have hlt := (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨h1, -, h3⟩ := (run_step reqs
    { s with slots := s.slots.set h.index (s.kind.next h.generation) }).1
  obtain ⟨y, hy, ly⟩ := h3 l hk h.index _ (List.getElem?_set_self hlt)
  unfold reuse
  rw [h1.trans hk]
  refine ite_eq_right fun he => ?_
  rw [hy] at he
  cases he
  rw [hk] at ly
  unfold Kind.next at ly
  dsimp only at ly
  split at ly <;> simp [Slot.Later] at ly
  omega

/-- No slot is closed. -/
def State.NoneClosed (s : State) : Prop := ∀ x ∈ s.slots, x.isClosed = false

theorem set_noneClosed {s : State} (hs : s.NoneClosed) (i : Nat) {y : Slot}
    (hy : y.isClosed = false) : State.NoneClosed { s with slots := s.slots.set i y } := fun x hx => by
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact hs x hx
  · exact hy

theorem next_notClosed (kind : Kind) (g : Nat) : (kind.next g).isClosed = false := by
  unfold Kind.next
  split
  · rfl
  · split <;> rfl

theorem releaseHandle_noneClosed {s s' : State} {h : Handle} (hs : s.NoneClosed)
    (e : releaseHandle s h = .ok s') : s'.NoneClosed := by
  obtain ⟨g, -, rfl⟩ := release_ok (releaseHandle_ok e).2.2
  exact set_noneClosed hs _ (next_notClosed ..)

theorem exec_noneClosed {s : State} (hs : s.NoneClosed) {r : Request} (hr : ∀ h, r ≠ .close h) :
    (exec s r).1.NoneClosed := by
  cases r with
  | take =>
    rcases e : take s with r | ⟨h', s'⟩
    · simpa [exec, e] using hs
    · obtain ⟨-, -, rfl⟩ := take_ok e
      simp only [exec, e]; exact set_noneClosed hs _ rfl
  | takeMany n =>
    have key : ∀ (n : Nat) (s : State), s.NoneClosed → (takeUpTo s n).2.NoneClosed := by
      intro n
      induction n with
      | zero => intro s hs; exact hs
      | succ n ih =>
        intro s hs
        unfold takeUpTo
        split
        · exact hs
        · rename_i h' s' e
          obtain ⟨-, -, rfl⟩ := take_ok e
          exact ih _ (set_noneClosed hs _ rfl)
    simp only [exec, takeMany]
    by_cases hn : 0 < n ∧ s.freeCount = 0
    · rw [ite_eq_left hn]; exact hs
    · rw [ite_eq_right hn]; exact key n s hs
  | takeRun n =>
    have key : ∀ (n : Nat) (s : State) (i : Nat), s.NoneClosed → (takeFrom s i n).2.NoneClosed := by
      intro n
      induction n with
      | zero => intro s i hs; exact hs
      | succ n ih =>
        intro s i hs
        unfold takeFrom
        split
        · exact hs
        · rename_i h' s' e
          obtain ⟨-, -, rfl⟩ := takeAt_ok e
          exact ih _ _ (set_noneClosed hs _ rfl)
    rcases e : takeRun s n with r | ⟨hs', s'⟩
    · simpa [exec, e] using hs
    · obtain ⟨-, i, -, -, e'⟩ := takeRun_ok e
      have := key n s i hs
      rw [← e'] at this
      simpa [exec, e] using this
  | release i =>
    rcases e : release s i with r | s'
    · simpa [exec, e] using hs
    · obtain ⟨g, -, rfl⟩ := release_ok e
      simp only [exec, e]; exact set_noneClosed hs _ (next_notClosed ..)
  | resolve h' => rcases e : resolve s h' with r | i <;> simpa [exec, e] using hs
  | releaseHandle h' =>
    rcases e : releaseHandle s h' with r | s'
    · simpa [exec, e] using hs
    · simpa [exec, e] using releaseHandle_noneClosed hs e
  | releaseMany l =>
    show (releaseEach s l).2.NoneClosed
    clear hr
    induction l generalizing s with
    | nil => exact hs
    | cons h' l ih =>
      unfold releaseEach
      split
      · exact ih hs
      · rename_i s' e; exact ih (releaseHandle_noneClosed hs e)
  | close h' => exact absurd rfl (hr h')
  | reuse h' =>
    rcases e : reuse s h' with r | s'
    · simpa [exec, e] using hs
    · obtain ⟨-, -, rfl⟩ := reuse_ok e
      simp only [exec, e]; exact set_noneClosed hs _ (next_notClosed ..)
  | nextUsed i => exact hs
  | releaseAll =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hs y hy
    cases y with
    | live g => exact next_notClosed ..
    | _ => exact this

/-- A pool whose caller never calls `close` never has a closed slot. -/
theorem never_closed {kind : Kind} {n f : Nat} {s : State} (h : start kind n f = .ok s)
    (reqs : List Request) (hn : ∀ x, .close x ∉ reqs) : (run s reqs).closedCount = 0 := by
  have key : ∀ (reqs : List Request) (s : State), s.NoneClosed → (∀ x, .close x ∉ reqs) →
      (run s reqs).NoneClosed := by
    intro reqs
    induction reqs with
    | nil => intro s hs _; exact hs
    | cons r rest ih =>
      intro s hs hn
      exact ih _ (exec_noneClosed hs fun x e => hn x (e ▸ List.mem_cons_self ..))
        fun x hm => hn x (List.mem_cons_of_mem _ hm)
  have h0 : s.NoneClosed := by
    unfold start at h
    split at h
    · cases h
      intro x hx
      obtain ⟨-, rfl⟩ := List.mem_replicate.mp hx
      rfl
    · cases h
  unfold State.closedCount
  rw [List.countP_eq_zero]
  intro x hx
  simp [key reqs s h0 hn x hx]

/-- So with one-step releases only, free, live and retired slots are all there are. -/
theorem counts_without_close {kind : Kind} {n f : Nat} {s : State} (h : start kind n f = .ok s)
    (reqs : List Request) (hn : ∀ x, .close x ∉ reqs) :
    (run s reqs).freeCount + (run s reqs).liveCount + (run s reqs).retiredCount = n := by
  have h1 := counts_conserved (run s reqs)
  have h2 := never_closed h reqs hn
  have h3 := (run_step reqs s).1.2.1.trans (start_spec h).2.2.1
  omega

/-! ## Finding the slots that are out -/

theorem usedFrom_spec (s : State) : ∀ (n i : Nat), s.capacity ≤ i + n →
    match usedFrom s i n with
    | .held h => i ≤ h.index ∧ s.Holds h ∧ ∀ j, i ≤ j → j < h.index → ¬ s.Used j
    | .closed h => i ≤ h.index ∧ s.Closed h ∧ ∀ j, i ≤ j → j < h.index → ¬ s.Used j
    | .none => ∀ j, i ≤ j → ¬ s.Used j
    | _ => False := by
  intro n
  induction n with
  | zero =>
    intro i hi j hj
    have : s.slots[j]? = none := List.getElem?_eq_none (by unfold State.capacity at hi; omega)
    rintro (⟨g, h⟩ | ⟨g, h⟩) <;> rw [this] at h <;> cases h
  | succ n ih =>
    intro i hi
    have pass : (s.slots[i]?).bind (Slot.used i) = none → ¬ s.Used i := by
      rintro h (⟨g, h'⟩ | ⟨g, h'⟩) <;> rw [h'] at h <;> cases h
    unfold usedFrom
    cases hx : (s.slots[i]?).bind (Slot.used i) with
    | none =>
      have hn := pass hx
      have := ih (i + 1) (by omega)
      have ext : ∀ {k : Nat}, (∀ j, i + 1 ≤ j → j < k → ¬ s.Used j) →
          ∀ j, i ≤ j → j < k → ¬ s.Used j := fun f j h1 h2 => by
        by_cases e : j = i
        · subst e; exact hn
        · exact f j (by omega) h2
      simp only [Option.getD_none]
      split at this
      · exact ⟨by omega, this.2.1, ext this.2.2⟩
      · exact ⟨by omega, this.2.1, ext this.2.2⟩
      · intro j hj
        by_cases e : j = i
        · subst e; exact hn
        · exact this j (by omega)
      · exact this
    | some r =>
      cases hy : s.slots[i]? with
      | none => rw [hy] at hx; cases hx
      | some x =>
        rw [hy] at hx
        cases x <;> simp [Slot.used] at hx <;> subst hx
        · exact ⟨Nat.le_refl _, hy, fun j h1 h2 => absurd h2 (by simp; omega)⟩
        · exact ⟨Nat.le_refl _, hy, fun j h1 h2 => absurd h2 (by simp; omega)⟩

/-- **`nextUsed` finds the first slot that is out**, at or after `i`, and says under which
handle and in which way. If it finds none there is none. -/
theorem nextUsed_spec (s : State) (i : Nat) :
    match nextUsed s i with
    | .held h => i ≤ h.index ∧ s.Holds h ∧ ∀ j, i ≤ j → j < h.index → ¬ s.Used j
    | .closed h => i ≤ h.index ∧ s.Closed h ∧ ∀ j, i ≤ j → j < h.index → ¬ s.Used j
    | .none => ∀ j, i ≤ j → ¬ s.Used j
    | _ => False :=
  usedFrom_spec s _ i (by omega)

/-! ## Retirement -/

/-- A plain pool never closes a slot. -/
theorem plain_never_closes {s : State} (hs : s.Invariant) (hk : s.kind = .plain) :
    s.closedCount = 0 := by
  unfold State.closedCount
  rw [List.countP_eq_zero]
  intro x hx
  have := hs.2.2.2 x hx
  cases x <;> simp_all [Slot.isClosed, Slot.Ok]

/-- A plain pool never retires a slot. -/
theorem plain_never_retires {s : State} (hs : s.Invariant) (hk : s.kind = .plain) :
    s.retiredCount = 0 := by
  unfold State.retiredCount
  rw [List.countP_eq_zero]
  intro x hx
  have := hs.2.2.2 x hx
  cases x <;> simp_all [Slot.isRetired, Slot.Ok]

/-- Generations below the slot's, in a pool whose largest is `last`. -/
def Slot.spent (last : Nat) : Slot → Nat
  | .free g | .live g | .closed g => g
  | .retired => last + 1

/-- Their sum over the pool. -/
def State.spent (s : State) : Nat := (s.slots.map (Slot.spent s.kind.last)).sum

theorem sum_set (f : Slot → Nat) : ∀ (l : List Slot) (i : Nat) (x y : Slot), l[i]? = some x →
    ((l.set i y).map f).sum + f x = (l.map f).sum + f y := by
  intro l
  induction l with
  | nil => intro i x y h; simp at h
  | cons a l ih =>
    intro i x y h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have := ih i x y h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; omega

theorem take_spent {s s' : State} {h : Handle} (e : take s = .ok (h, s')) : s'.spent = s.spent := by
  obtain ⟨h1, -, rfl⟩ := take_ok e
  have := sum_set (Slot.spent s.kind.last) s.slots h.index _ (.live h.generation) h1
  simpa [State.spent, Slot.spent] using this

theorem takeUpTo_spent : ∀ (n : Nat) (s : State), (takeUpTo s n).2.spent = s.spent := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    unfold takeUpTo
    split
    · rfl
    · rename_i e; exact (ih _).trans (take_spent e)

theorem takeFrom_spent : ∀ (n : Nat) (s : State) (i : Nat),
    (takeFrom s i n).2.spent = s.spent := by
  intro n
  induction n with
  | zero => intro s i; rfl
  | succ n ih =>
    intro s i
    unfold takeFrom
    split
    · rfl
    · rename_i h s' e
      obtain ⟨-, h1, rfl⟩ := takeAt_ok e
      have := sum_set (Slot.spent s.kind.last) s.slots i _ (.live h.generation) h1
      rw [ih]
      simpa [State.spent, Slot.spent] using this

theorem next_spent {s : State} {i g : Nat} {x : Slot} (hx : s.slots[i]? = some x)
    (h2 : g ≤ s.kind.last) (he : x.spent s.kind.last = g) :
    State.spent { s with slots := s.slots.set i (s.kind.next g) } ≤ s.spent + 1 := by
  have h1 := sum_set (Slot.spent s.kind.last) s.slots i _ (s.kind.next g) hx
  have h3 : (s.kind.next g).spent s.kind.last ≤ g + 1 := by
    unfold Kind.next
    split
    · simp [Slot.spent]
    · rename_i l hk
      rw [hk] at h2 ⊢
      split <;> simp [Slot.spent, Kind.last] at h2 ⊢; omega
  simp only [State.spent] at *; omega

theorem release_spent {s s' : State} {i : Nat} (hs : s.Invariant) (e : release s i = .ok s') :
    s'.spent ≤ s.spent + 1 := by
  obtain ⟨g, hg, rfl⟩ := release_ok e
  exact next_spent hg (hs.2.2.2 _ (List.mem_of_getElem? hg)) rfl

theorem close_spent {s s' : State} {h : Handle} (e : close s h = .ok s') : s'.spent = s.spent := by
  obtain ⟨-, hh, rfl⟩ := close_ok e
  have := sum_set (Slot.spent s.kind.last) s.slots h.index _ (.closed h.generation) hh
  simpa [State.spent, Slot.spent] using this

theorem reuse_spent {s s' : State} {h : Handle} (hs : s.Invariant) (e : reuse s h = .ok s') :
    s'.spent ≤ s.spent + 1 := by
  obtain ⟨-, hc, rfl⟩ := reuse_ok e
  exact next_spent hc (hs.2.2.2 _ (List.mem_of_getElem? hc)).2 rfl

theorem releaseEach_spent : ∀ (hs : List Handle) (s : State), s.Invariant →
    (releaseEach s hs).2.spent ≤ s.spent + (releaseEach s hs).1 := by
  intro hs
  induction hs with
  | nil => intro s _; exact Nat.le_refl _
  | cons h hs ih =>
    intro s hi
    unfold releaseEach
    split
    · exact ih s hi
    · rename_i s' e
      have h1 := (releaseHandle_ok e).2.2
      have := release_spent hi h1
      have := ih s' ((release_step h1).2 hi)
      dsimp only; omega

theorem releaseAll_spent {s : State} (hs : s.Invariant) :
    (releaseAll s).spent ≤ s.spent + s.liveCount := by
  have key : ∀ l : List Slot, (∀ x ∈ l, x.Ok s.kind) →
      ((l.map (Slot.ended s.kind)).map (Slot.spent s.kind.last)).sum ≤
        (l.map (Slot.spent s.kind.last)).sum + l.countP Slot.isLive := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      have h1 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have h2 : (a.ended s.kind).spent s.kind.last ≤ a.spent s.kind.last + if a.isLive then 1 else 0 := by
        cases a with
        | live g =>
          have hg : g ≤ s.kind.last := hl _ (List.mem_cons_self ..)
          rw [ended_live]; unfold Kind.next
          split
          · simp [Slot.spent]
          · rename_i l hk
            simp only [hk, Kind.last] at hg
            split <;> simp [Slot.spent, Slot.isLive, hk, Kind.last]; omega
        | _ => simp [Slot.ended]
      simp only [List.map_cons, List.sum_cons, List.countP_cons]
      omega
  exact key s.slots hs.2.2.2

theorem run_spent (reqs : List Request) : ∀ s : State, s.Invariant →
    (run s reqs).spent ≤ s.spent + releases s reqs := by
  induction reqs with
  | nil => intro s _; exact Nat.le_refl _
  | cons r rest ih =>
    intro s hs
    have h1 := ih _ ((exec_step s r).2 hs)
    have h2 : (exec s r).1.spent ≤
        s.spent + released s r := by
      cases r with
      | releaseAll => exact releaseAll_spent hs
      | releaseMany l => exact releaseEach_spent l s hs
      | close h =>
        rcases e : close s h with r | s'
        · simp [released, exec, e]
        · simp [released, exec, e, close_spent e]
      | reuse h =>
        rcases e : reuse s h with r | s'
        · simp [released, exec, e]
        · simpa [released, exec, e] using reuse_spent hs e
      | nextUsed i => exact Nat.le_add_right ..
      | take =>
        rcases e : take s with r | ⟨h, s'⟩
        · simp [released, exec, e]
        · simp [released, exec, e, take_spent e]
      | takeMany n =>
        rcases e : takeMany s n with r | ⟨h, s'⟩
        · simp [released, exec, e]
        · have e' := e
          unfold takeMany at e'
          split at e'
          · cases e'
          · have := takeUpTo_spent n s
            simp only [Except.ok.injEq] at e'
            rw [e'] at this
            simp only [released, exec, e]
            exact Nat.le_of_eq this
      | takeRun n =>
        rcases e : takeRun s n with r | ⟨hs, s'⟩
        · simp [released, exec, e]
        · obtain ⟨-, i, -, -, h⟩ := takeRun_ok e
          have := takeFrom_spent n s i
          rw [← h] at this
          simp only [released, exec, e]
          exact Nat.le_of_eq this
      | release i =>
        rcases e : release s i with r | s'
        · simp [released, exec, e]
        · simpa [released, exec, e] using release_spent hs e
      | resolve h => rcases e : resolve s h with r | i <;> simp [released, exec, e]
      | releaseHandle h =>
        rcases e : releaseHandle s h with r | s'
        · simp [released, exec, e]
        · simpa [released, exec, e] using release_spent hs (releaseHandle_ok e).2.2
    change (run (exec s r).1 rest).spent ≤ s.spent + (_ + releases (exec s r).1 rest)
    omega

/-- Retiring a slot uses up every generation from the first to the last, one release
each. So a pool that has seen fewer releases than that in total still has every slot in
service. -/
theorem no_retirement_before {kind : Kind} {n f : Nat} {s : State} (h : start kind n f = .ok s)
    (reqs : List Request) (hr : releases s reqs < kind.last + 1 - f) :
    (run s reqs).retiredCount = 0 := by
  have hs := (start_spec h).1
  have hk : (run s reqs).kind = kind := (run_step reqs s).1.1.trans (start_spec h).2.1
  have hc : (run s reqs).slots.length = n := (run_step reqs s).1.2.1.trans (start_spec h).2.2.1
  have h1 := run_spent reqs s hs
  have h0 : s.spent = n * f := by
    unfold start at h
    split at h
    · cases h; simp [State.spent, Slot.spent]
    · cases h
  have hb : ∀ x ∈ (run s reqs).slots, f ≤ x.spent kind.last := by
    cases kind with
    | plain =>
      have : f = 0 := by have : f ≤ 0 := start_first h; omega
      subst this; exact fun _ _ => Nat.zero_le _
    | tagged l =>
      intro x hx
      have := run_from_first h reqs x hx
      cases x with
      | retired => have : f ≤ l := start_first h; show f ≤ l + 1; omega
      | _ => exact this
  -- each slot has used at least `f`, and a retired one all
  have h2 : ∀ l : List Slot, (∀ x ∈ l, f ≤ x.spent kind.last) →
      l.length * f + l.countP Slot.isRetired * (kind.last + 1 - f) ≤
        (l.map (Slot.spent kind.last)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      have i1 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have i2 := hl a (List.mem_cons_self ..)
      simp only [List.countP_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
      cases a <;> simp [Slot.isRetired, Slot.spent] at i2 ⊢ <;> omega
  have h3 := h2 _ hb
  rcases Nat.eq_zero_or_pos (run s reqs).retiredCount with h4 | h4
  · exact h4
  · have := Nat.mul_le_mul_right (kind.last + 1 - f)
      (show 1 ≤ (run s reqs).retiredCount from h4)
    simp only [State.spent, State.retiredCount, hk, hc] at *; omega

end Cada.Pool

-- SPDX-License-Identifier: MIT
import Cada.Theorems.Pool

/-!
# Slot pool: how the counts change

`exec_counts` says what each call does to the number of held and of closed slots, in terms of
its answer alone. So a caller that keeps its own numbers knows the pool's.

`take_succeeds` is why a caller wants them: a table that is large enough for all that its
owner has out at once never refuses. Held and closed slots are not all that can fill a pool,
because a slot whose generations ran out is retired. So the theorem also asks for fewer
releases than a slot has generations.
-/

namespace Cada.Pool

/-- How the numbers of held and closed slots go from `s` to `s'` when a call that asked `req`
answers `reply`. -/
def Counted (s s' : State) (req : Request) (reply : Reply) : Prop :=
  match req, reply with
  | .take, .taken hs | .takeMany _, .taken hs | .takeRun _, .taken hs =>
    s'.liveCount = s.liveCount + hs.length ∧ s'.closedCount = s.closedCount
  | .release _, .done | .releaseHandle _, .done =>
    s'.liveCount + 1 = s.liveCount ∧ s'.closedCount = s.closedCount
  | .releaseMany _, .released n =>
    s'.liveCount + n = s.liveCount ∧ s'.closedCount = s.closedCount
  | .close _, .done => s'.liveCount + 1 = s.liveCount ∧ s'.closedCount = s.closedCount + 1
  | .reuse _, .done => s'.liveCount = s.liveCount ∧ s'.closedCount + 1 = s.closedCount
  | .releaseAll, .done => s'.liveCount = 0 ∧ s'.closedCount = s.closedCount
  | _, _ => s' = s

/-- One slot changes from `x` to `y`, and the counts with it. -/
theorem counts_set {s : State} {i : Nat} {x : Slot} (hx : s.slots[i]? = some x) (y : Slot) :
    let s' : State := { s with slots := s.slots.set i y }
    s'.liveCount + (if x.isLive then 1 else 0) = s.liveCount + (if y.isLive then 1 else 0) ∧
      s'.closedCount + (if x.isClosed then 1 else 0) =
        s.closedCount + (if y.isClosed then 1 else 0) :=
  ⟨countP_set Slot.isLive s.slots i x y hx, countP_set Slot.isClosed s.slots i x y hx⟩

/-- Neither of these is what a slot becomes when its holding ends. -/
theorem next_counts (kind : Kind) (g : Nat) :
    (kind.next g).isLive = false ∧ (kind.next g).isClosed = false := by
  refine ⟨?_, next_notClosed kind g⟩
  unfold Kind.next
  split
  · rfl
  · split <;> rfl

theorem taken_counts {s : State} {i g : Nat} (h : s.slots[i]? = some (.free g)) :
    let s' : State := { s with slots := s.slots.set i (.live g) }
    s'.liveCount = s.liveCount + 1 ∧ s'.closedCount = s.closedCount := by
  simpa [Slot.isLive, Slot.isClosed] using counts_set h (.live g)

theorem take_counts {s s' : State} {h : Handle} (e : take s = .ok (h, s')) :
    s'.liveCount = s.liveCount + 1 ∧ s'.closedCount = s.closedCount := by
  obtain ⟨hf, -, rfl⟩ := take_ok e
  exact taken_counts hf

theorem release_counts {s s' : State} {i : Nat} (e : release s i = .ok s') :
    s'.liveCount + 1 = s.liveCount ∧ s'.closedCount = s.closedCount := by
  obtain ⟨g, hg, rfl⟩ := release_ok e
  have h := counts_set hg (s.kind.next g)
  simp only [next_counts] at h
  simpa [Slot.isLive, Slot.isClosed] using h

theorem takeUpTo_counts : ∀ (n : Nat) (s : State),
    (takeUpTo s n).2.liveCount = s.liveCount + (takeUpTo s n).1.length ∧
      (takeUpTo s n).2.closedCount = s.closedCount := by
  intro n
  induction n with
  | zero => intro s; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro s
    unfold takeUpTo
    split
    · exact ⟨rfl, rfl⟩
    · rename_i s' e
      have h1 := take_counts e
      have h2 := ih s'
      simp only [List.length_cons]; omega

theorem takeFrom_counts : ∀ (n : Nat) (s : State) (i : Nat),
    (takeFrom s i n).2.liveCount = s.liveCount + (takeFrom s i n).1.length ∧
      (takeFrom s i n).2.closedCount = s.closedCount := by
  intro n
  induction n with
  | zero => intro s i; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro s i
    unfold takeFrom
    split
    · exact ⟨rfl, rfl⟩
    · rename_i h s' e
      obtain ⟨-, hf, e'⟩ := takeAt_ok e
      have h1 := taken_counts hf
      rw [← e'] at h1
      have h2 := ih s' (i + 1)
      simp only [List.length_cons]
      omega

theorem releaseEach_counts : ∀ (hs : List Handle) (s : State),
    (releaseEach s hs).2.liveCount + (releaseEach s hs).1 = s.liveCount ∧
      (releaseEach s hs).2.closedCount = s.closedCount := by
  intro hs
  induction hs with
  | nil => intro s; exact ⟨rfl, rfl⟩
  | cons h hs ih =>
    intro s
    unfold releaseEach
    split
    · exact ih s
    · rename_i s' e
      have h1 := release_counts (releaseHandle_ok e).2.2
      have h2 := ih s'
      simp only; omega

theorem releaseAll_counts (s : State) :
    (releaseAll s).liveCount = 0 ∧ (releaseAll s).closedCount = s.closedCount := by
  refine ⟨(releaseAll_spec s).2.2.1, ?_⟩
  unfold State.closedCount releaseAll
  rw [List.countP_map]
  refine List.countP_congr fun x _ => ?_
  cases x with
  | live g => simp only [Function.comp, Slot.ended, next_counts]; rfl
  | _ => rfl

/-- **How each call changes the number of held and of closed slots.** Its answer says it. -/
theorem exec_counts (s : State) (req : Request) :
    Counted s (exec s req).1 req (exec s req).2 := by
  cases req with
  | take =>
    simp only [exec]; split
    · rename_i e; exact take_counts e
    · rfl
  | takeMany n =>
    simp only [exec]; split
    · rename_i e
      unfold takeMany at e
      split at e
      · cases e
      · have := takeUpTo_counts n s
        rw [Except.ok.inj e] at this
        exact this
    · rfl
  | takeRun n =>
    simp only [exec]; split
    · rename_i e
      obtain ⟨-, i, -, -, h⟩ := takeRun_ok e
      have := takeFrom_counts n s i
      rw [← h] at this
      exact this
    · rfl
  | release i =>
    simp only [exec]; split
    · rename_i e; exact release_counts e
    · rfl
  | resolve h => simp only [exec]; split <;> rfl
  | releaseHandle h =>
    simp only [exec]; split
    · rename_i e; exact release_counts (releaseHandle_ok e).2.2
    · rfl
  | releaseMany hs => exact releaseEach_counts hs s
  | close h =>
    simp only [exec]; split
    · rename_i e
      obtain ⟨-, hh, rfl⟩ := close_ok e
      simpa [Counted, Slot.isLive, Slot.isClosed] using counts_set hh (.closed h.generation)
    · rfl
  | reuse h =>
    simp only [exec]; split
    · rename_i e
      obtain ⟨-, hh, rfl⟩ := reuse_ok e
      have h := counts_set hh (s.kind.next h.generation)
      simp only [next_counts] at h
      simpa [Counted, Slot.isLive, Slot.isClosed] using h
    · rfl
  | nextUsed i => rfl
  | releaseAll => exact releaseAll_counts s

/-! ## A pool that never refuses -/

/-- Before any slot can have run out of generations, a slot that is neither held nor closed is
free. -/
theorem freeCount_before {kind : Kind} {n f : Nat} {s : State} (h : start kind n f = .ok s)
    (reqs : List Request) (hr : releases s reqs < kind.last + 1 - f) :
    (run s reqs).freeCount + (run s reqs).liveCount + (run s reqs).closedCount = n := by
  have h1 := counts_conserved (run s reqs)
  have h2 := no_retirement_before h reqs hr
  have h3 := (run_step reqs s).1.2.1.trans (start_spec h).2.2.1
  omega

/-- **`take` succeeds as long as held and closed slots do not fill the pool**, after any calls
with fewer releases than a slot has generations. -/
theorem take_succeeds {kind : Kind} {n f : Nat} {s : State} (h : start kind n f = .ok s)
    (reqs : List Request) (hr : releases s reqs < kind.last + 1 - f)
    (hn : (run s reqs).liveCount + (run s reqs).closedCount < n) :
    ∃ x, take (run s reqs) = .ok x := by
  have h1 := freeCount_before h reqs hr
  rcases e : take (run s reqs) with r | x
  · have := ((take_refuses_iff _ r).mp e).1
    omega
  · exact ⟨x, rfl⟩

end Cada.Pool

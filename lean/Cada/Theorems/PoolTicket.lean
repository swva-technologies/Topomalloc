-- SPDX-License-Identifier: MIT
import Cada.Spec.PoolTicket
import Cada.Theorems.PoolCounts

/-!
# Slot pool: a ticket of another pool is refused

`other_name_refused` is the promise. `run_pool` says that a pool with a name does what the
same pool does without one, given the calls that reach it. So every theorem about a pool
holds for a pool with a name.
-/

namespace Cada.Pool

namespace Named

/-- No call changes the name. -/
theorem exec_name (s : Named) (r : NamedRequest) : (s.exec r).1.name = s.name := by
  cases r with
  | call r => rfl
  | present a t => simp only [exec]; split <;> rfl

theorem run_name (reqs : List NamedRequest) : ∀ s : Named, (s.run reqs).name = s.name := by
  induction reqs with
  | nil => intro s; rfl
  | cons r reqs ih => intro s; exact (ih _).trans (exec_name s r)

/-- What a sequence of calls does to the slots is what those of its calls do that reach them. -/
theorem run_pool (reqs : List NamedRequest) : ∀ s : Named,
    (s.run reqs).pool = Pool.run s.pool (reqs.filterMap (NamedRequest.reaching s.name)) := by
  induction reqs with
  | nil => intro s; rfl
  | cons r reqs ih =>
    intro s
    have h := ih (s.exec r).1
    rw [exec_name] at h
    refine Eq.trans h ?_
    cases r with
    | call r => rfl
    | present a t =>
      by_cases e : t.name = s.name
      · simp [exec, NamedRequest.reaching, e, Pool.run]
      · simp [exec, NamedRequest.reaching, e, Pool.run]

/-- **A ticket with another name is refused**, whatever was done with the pool before, and
whatever is asked with it. Nothing changes. -/
theorem other_name_refused (s : Named) (reqs : List NamedRequest) (a : Access) {t : Ticket}
    (h : t.name ≠ s.name) : (s.run reqs).exec (.present a t) = (s.run reqs, .refused .stale) := by
  simp only [exec]
  rw [ite_eq_right (by rw [run_name]; exact h)]

/-- So of two pools with different names, whatever is done with either, at least one refuses
any given ticket. -/
theorem accepted_by_one (s s' : Named) (hn : s.name ≠ s'.name) (reqs reqs' : List NamedRequest)
    (a a' : Access) (t : Ticket) :
    (s.run reqs).exec (.present a t) = (s.run reqs, .refused .stale) ∨
      (s'.run reqs').exec (.present a' t) = (s'.run reqs', .refused .stale) := by
  by_cases h : t.name = s.name
  · exact .inr (other_name_refused s' reqs' a' (h ▸ hn))
  · exact .inl (other_name_refused s reqs a h)

/-- Each call changes the number of held and of closed slots by what it answers. A ticket with
another name changes nothing. -/
theorem exec_counts (s : Named) (r : NamedRequest) :
    match r.reaching s.name with
    | some req => Counted s.pool (s.exec r).1.pool req (s.exec r).2
    | none => (s.exec r).1 = s := by
  cases r with
  | call r => exact Pool.exec_counts s.pool r
  | present a t =>
    by_cases h : t.name = s.name
    · simpa [NamedRequest.reaching, exec, h] using Pool.exec_counts s.pool (a.request t.handle)
    · simp [NamedRequest.reaching, exec, h]

/-- A ticket names a slot exactly when it has the pool's name and its handle names the
slot. -/
theorem resolves_iff (s : Named) (t : Ticket) (i : Nat) :
    (s.exec (.present .resolve t)).2 = .slot i ↔
      t.name = s.name ∧ (∃ l, s.pool.kind = .tagged l) ∧ s.pool.Holds t.handle ∧
        i = t.handle.index := by
  rw [← resolve_ok_iff]
  by_cases h : t.name = s.name
  · simp only [exec, Access.request, Pool.exec, h, true_and, ite_true]
    rcases resolve s.pool t.handle with r | j <;> simp [eq_comm]
  · simp [exec, h]

/-- A ticket that was given back is refused for ever, as its handle is. -/
theorem released_refused {s : Named} {t : Ticket} {l : Nat} (hk : s.pool.kind = .tagged l)
    (hn : t.name = s.name) (hh : s.pool.Holds t.handle) (reqs : List NamedRequest) :
    ((((s.exec (.present .release t)).1).run reqs).exec (.present .resolve t)).2 =
      .refused .stale := by
  obtain ⟨p, hp⟩ : ∃ p, releaseHandle s.pool t.handle = .ok p := by
    have h1 : resolve s.pool t.handle = .ok t.handle.index :=
      (resolve_ok_iff ..).mpr ⟨⟨l, hk⟩, hh, rfl⟩
    unfold releaseHandle; rw [h1]
    exact (release_accepts_iff ..).mpr ⟨_, hh⟩
  have e : (s.exec (.present .release t)).1 = ⟨s.name, p⟩ := by
    simp [exec, hn, Access.request, Pool.exec, hp]
  have h2 := (stale_refused hk hh (releaseHandle_ok hp).2.2
    (reqs.filterMap (NamedRequest.reaching s.name))).1
  have h3 := run_pool reqs ⟨s.name, p⟩
  rw [e]
  simp only [exec]
  rw [ite_eq_left (by rw [run_name]; exact hn), h3]
  simp [Access.request, Pool.exec, h2]

end Named

end Cada.Pool

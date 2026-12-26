-- SPDX-License-Identifier: MIT
import Cada.Spec.Pool

/-!
# Slot pool: names and tickets

A handle says which slot and which holder of it, but not which pool. So a pool also has a
name, fixed at start, and a `Ticket` is a handle under the name of its pool. A pool refuses
each ticket with another name before it looks at the handle.

This is for a program that keeps several pools, or that starts again and then gives its pool
a new name: neither another pool's ticket nor one from before can be taken for a ticket of
this pool. The pool cannot know what names others have. Whoever starts pools gives them
different ones.
-/

namespace Cada.Pool

/-- A slot's name as it may leave a process that has more than one pool. -/
structure Ticket where
  /-- Which pool. -/
  name : Nat
  /-- Which slot, and which holder of it. -/
  handle : Handle
  deriving DecidableEq, Repr

/-- What can be asked with a ticket. -/
inductive Access where
  /-- Which slot does it name? -/
  | resolve
  /-- Give the slot back. -/
  | release
  /-- End the ticket, and keep the slot out of use. -/
  | close
  /-- Let the slot that was closed under it be handed out again. -/
  | reuse
  deriving DecidableEq, Repr

/-- The same, asked with the handle. -/
def Access.request (a : Access) (h : Handle) : Request :=
  match a with
  | .resolve => .resolve h
  | .release => .releaseHandle h
  | .close => .close h
  | .reuse => .reuse h

/-- A pool with its name. -/
structure Named where
  /-- The name, fixed at start. -/
  name : Nat
  /-- The pool. -/
  pool : State
  deriving DecidableEq, Repr

/-- A call of a pool with a name. -/
inductive NamedRequest where
  /-- A call that names no ticket. -/
  | call (r : Request)
  /-- A ticket is shown. -/
  | present (a : Access) (t : Ticket)
  deriving DecidableEq, Repr

namespace Named

/-- One call. A ticket with another name is stale, whatever its handle says. -/
def exec (s : Named) : NamedRequest → Named × Reply
  | .call r => (⟨s.name, (Pool.exec s.pool r).1⟩, (Pool.exec s.pool r).2)
  | .present a t =>
    if t.name = s.name then
      (⟨s.name, (Pool.exec s.pool (a.request t.handle)).1⟩,
        (Pool.exec s.pool (a.request t.handle)).2)
    else (s, .refused .stale)

/-- Any sequence of calls. -/
def run (s : Named) (reqs : List NamedRequest) : Named := reqs.foldl (fun s r => (s.exec r).1) s

end Named

/-- What a call asks of the slots of a pool named `name`, if anything. -/
def NamedRequest.reaching (name : Nat) : NamedRequest → Option Request
  | .call r => some r
  | .present a t => if t.name = name then some (a.request t.handle) else none

end Cada.Pool

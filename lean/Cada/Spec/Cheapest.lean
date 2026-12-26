-- SPDX-License-Identifier: MIT
import Cada.Spec.BlockTree

/-!
# Block tree: the block that needs the fewest merges

When no free block is large enough, `plan` merges the lowest wholly free region, however
often that region is divided. For a grant each merge is a kernel call, so a caller may
want the region that takes the fewest instead. That is two questions:

* `cheapest s k` names a block of order `k` that can be made free, and how many merges
  that takes. No other block of that order takes fewer.
* `stepAt s b` is the next step towards the block `b` and no other, as `plan` is towards
  some block of an order. It changes nothing.

`driveAt` is the caller's loop for one block, as `drive` is for one order.
-/

namespace Cada.BlockTree

namespace Tree

/-- The smallest block of the tree that contains `b`, and what it has been divided into.
`b` lies inside the block at `base`. The way down ends at the order of `b`. -/
def around (b : Block) (base o : Nat) (t : Tree) : Block × Tree :=
  if o = b.order then (⟨base, o⟩, t)
  else match t with
    | node l u =>
      if b.offset < base + 2 ^ (o - 1) then l.around b base (o - 1)
      else u.around b (base + 2 ^ (o - 1)) (o - 1)
    | _ => (⟨base, o⟩, t)

/-- Every wholly free block of order `k`, divided or not, and the merges that would make it
one free block, lowest offset first. -/
def freeable (k base o : Nat) (t : Tree) : List (Block × Nat) :=
  if o = k then (if t.isFree then [(⟨base, o⟩, t.nodes)] else [])
  else match t with
    | node l u => l.freeable k base (o - 1) ++ u.freeable k (base + 2 ^ (o - 1)) (o - 1)
    | _ => []

end Tree

/-- Of the best so far and one more, the one with fewer merges. The best so far wins among
equals. -/
def fewer (best : Option (Block × Nat)) (x : Block × Nat) : Option (Block × Nat) :=
  match best with
  | none => some x
  | some y => if x.2 < y.2 then some x else some y

/-- Every wholly free block of order `k` that is not part of a larger free block, over all
roots. -/
def State.freeable (s : State) (k : Nat) : List (Block × Nat) :=
  s.roots.flatMap fun (r, t) => t.freeable k r.offset r.order

/-- The block of order `k` that takes the fewest merges, and how many. The lowest offset
wins among equals. If a free block is large enough, it is the first part of the one that
`plan` would use, and takes none. -/
def cheapest (s : State) (k : Nat) : Except Refusal (Block × Nat) :=
  if k < s.minOrder then .error .badOrder
  else match bestFit k s.free with
    | some f => .ok (⟨f.offset, k⟩, 0)
    | none =>
      match (s.freeable k).foldl fewer none with
      | some x => .ok x
      | none => .error .exhausted

/-- The smallest block that contains `b`, in the root that `b` lies in. -/
def State.around (s : State) (b : Block) : Option (Block × Tree) :=
  s.roots.findSome? fun (r, t) => if b.Inside r then some (t.around b r.offset r.order) else none

/-- How many merges it takes to make `b` one free block, if it is wholly free: the blocks
inside it that are divided. -/
def State.mergesAt (s : State) (b : Block) : Nat :=
  match s.around b with
  | some (_, t) => t.nodes
  | none => 0

/-- The next step towards taking exactly the block `b`: take it, split the free block around
it, or merge inside it. It changes nothing. -/
def stepAt (s : State) (b : Block) : Except Refusal Step :=
  if b.Aligned ∧ s.minOrder ≤ b.order then
    match s.around b with
    | some (a, .free) => .ok (if a.order = b.order then .take a else .split a)
    | some (a, t) =>
      if t.isFree then
        match t.firstMerge a.offset a.order with
        | some p => .ok (.merge p)
        | none => .error .notFree
      else .error .notFree
    | none => .error .notFree
  else .error .notFree

/-- Asks for the steps towards `b`, makes them in the kernel and commits them, until `b` is
taken. `call` is the kernel, as in `drive`. -/
def driveAt {κ : Type} (call : κ → Step → κ × Bool) (b : Block) : Nat → κ → State → Drive κ
  | 0, x, s => ⟨s, x, [], .error .unfinished⟩
  | fuel + 1, x, s =>
    match stepAt s b with
    | .error r => ⟨s, x, [], .error (.refused r)⟩
    | .ok step =>
      match call x step with
      | (x', false) => ⟨s, x', [step], .error (.failed step)⟩
      | (x', true) =>
        match commit s step with
        | .error r => ⟨s, x', [step], .error (.refused r)⟩
        | .ok s' =>
          match step with
          | .take b => ⟨s', x', [step], .ok b⟩
          | _ => let d := driveAt call b fuel x' s'; { d with trace := step :: d.trace }

/-- A merge. -/
def Step.isMerge : Step → Bool
  | .merge _ => true
  | _ => false

/-- A release. -/
def Step.isRelease : Step → Bool
  | .release _ => true
  | _ => false

/-- How many merges a list of steps has. -/
def merges (steps : List Step) : Nat := steps.countP (·.isMerge)

end Cada.BlockTree

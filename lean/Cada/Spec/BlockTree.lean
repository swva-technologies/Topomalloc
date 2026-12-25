-- SPDX-License-Identifier: MIT
import Cada.Spec.Block

/-!
# Block tree: specification

A binary buddy allocator over a fixed list of power-of-two roots. Each root
carries a tree whose leaves are free or live blocks, so a block's place in the
tree *is* its offset and order, and two leaves can never overlap.

Every change is one `Step`, and for grants each step is one kernel call that
may fail. `plan` therefore only *names* the next step, and `commit` applies a
step the caller reports as done. A caller that hears "no" from the kernel does
not call `commit`.

* `plan s k` is the next step towards a free block of order `k`.
* `commit s step` validates and applies one step.
* `drive` is the caller's loop, with the kernel as a parameter.
* `place` is boot-time placement: largest demand first.
* `fits s demands` says whether all the demands could be taken now, before any is.
* `splits s demands` says how many blocks must be divided to take all the demands.
* `nextMerge s` names a merge that could be made now, for a caller with time to spare.

Splits come before merges: free buddies are joined only when no free block is
large enough.
-/

namespace Cada.BlockTree

/-- What a root has been divided into. -/
inductive Tree where
  /-- A free block. -/
  | free
  /-- A block somebody holds. -/
  | live
  /-- Two halves, lower offset first. -/
  | node (lower upper : Tree)
  deriving DecidableEq, Repr

namespace Tree

/-- Live blocks of the tree that covers the block at `base` of order `o`, in
offset order. -/
def liveBlocks (base o : Nat) : Tree → List Block
  | free => []
  | live => [⟨base, o⟩]
  | node l u => l.liveBlocks base (o - 1) ++ u.liveBlocks (base + 2 ^ (o - 1)) (o - 1)

/-- Free blocks, as divided at present, in offset order. -/
def freeBlocks (base o : Nat) : Tree → List Block
  | free => [⟨base, o⟩]
  | live => []
  | node l u => l.freeBlocks base (o - 1) ++ u.freeBlocks (base + 2 ^ (o - 1)) (o - 1)

/-- No block is divided below order `m`. -/
def WellFormed (m o : Nat) : Tree → Prop
  | free => m ≤ o
  | live => m ≤ o
  | node l u => m < o ∧ l.WellFormed m (o - 1) ∧ u.WellFormed m (o - 1)

/-- Nothing in the tree is live. -/
def isFree : Tree → Bool
  | free => true
  | live => false
  | node l u => l.isFree && u.isFree

/-- Number of divided blocks, which is the number of merges that would make a
wholly free tree one block. -/
def nodes : Tree → Nat
  | node l u => l.nodes + u.nodes + 1
  | _ => 0

/-- Every block of the tree: free, live or divided, each divided one before its halves.
For a grant each is one kernel object. -/
def blocks (base o : Nat) : Tree → List Block
  | node l u => ⟨base, o⟩ :: (l.blocks base (o - 1) ++ u.blocks (base + 2 ^ (o - 1)) (o - 1))
  | _ => [⟨base, o⟩]

/-- Applies `f` to the subtree that covers `target`, or fails. -/
def update (target : Block) (f : Tree → Option Tree) (base o : Nat) (t : Tree) : Option Tree :=
  if base = target.offset ∧ o = target.order then f t
  else match t with
    | node l u =>
      if target.offset < base + 2 ^ (o - 1) then
        (l.update target f base (o - 1)).map (node · u)
      else
        (u.update target f (base + 2 ^ (o - 1)) (o - 1)).map (node l ·)
    | _ => none

/-- The wholly free, divided or undivided, subtree of order `k` with the lowest
offset, and the block it covers. -/
def region (k base o : Nat) (t : Tree) : Option (Block × Tree) :=
  if o = k then (if t.isFree then some (⟨base, o⟩, t) else none)
  else match t with
    | node l u =>
      (l.region k base (o - 1)).or (u.region k (base + 2 ^ (o - 1)) (o - 1))
    | _ => none

/-- The first block whose two halves are both free leaves. -/
def firstMerge (base o : Nat) : Tree → Option Block
  | node free free => some ⟨base, o⟩
  | node l u => (l.firstMerge base (o - 1)).or (u.firstMerge (base + 2 ^ (o - 1)) (o - 1))
  | _ => none

/-- The largest wholly free blocks, divided or not, of order at least `k`. -/
def regions (k base o : Nat) (t : Tree) : List Block :=
  if t.isFree then (if k ≤ o then [⟨base, o⟩] else [])
  else match t with
    | node l u => l.regions k base (o - 1) ++ u.regions k (base + 2 ^ (o - 1)) (o - 1)
    | _ => []

end Tree

/-- Fixed at start: the roots and the smallest block ever handed out. -/
structure Config where
  /-- Order of the smallest block. -/
  minOrder : Nat
  /-- The roots, each a block the caller owns, lowest offset first. -/
  roots : List Block
  deriving DecidableEq, Repr

/-- Largest offset plus one: offsets fit a 64-bit word. -/
def offsetLimit : Nat := 2 ^ 64

/-- What a configuration must satisfy: every root is aligned to its own size,
at least the smallest order and inside the 64-bit range, and the roots are
listed by increasing offset without overlap. The order is what makes the first
block found the lowest one. -/
def Config.Valid (c : Config) : Prop :=
  (∀ r ∈ c.roots, r.Aligned ∧ c.minOrder ≤ r.order ∧ r.stop ≤ offsetLimit) ∧
    c.roots.Pairwise Block.Before

instance (c : Config) : Decidable c.Valid := inferInstanceAs (Decidable (_ ∧ _))

/-- Order of the largest root. -/
def Config.maxOrder (c : Config) : Nat := c.roots.foldr (fun r m => max r.order m) 0

/-- Most blocks that can ever be divided at one time: a root of `2 ^ n` smallest blocks
is divided `2 ^ n - 1` times. -/
def Config.maxNodes (c : Config) : Nat := (c.roots.map fun r => 2 ^ (r.order - c.minOrder) - 1).sum

/-- The allocator's whole state. -/
structure State where
  /-- Order of the smallest block. -/
  minOrder : Nat
  /-- Each root with what it has been divided into. -/
  roots : List (Block × Tree)
  deriving DecidableEq, Repr

/-- Why a call was refused. -/
inductive Refusal where
  /-- The configuration is not `Valid`. -/
  | badConfig
  /-- The order is below the smallest block. -/
  | badOrder
  /-- No free aligned block of that order exists, even after merging. -/
  | exhausted
  /-- The step names a block that is not free as the step needs. -/
  | notFree
  /-- The block to release is not live. -/
  | notLive
  deriving DecidableEq, Repr

/-- One change to the tree, and for a grant one kernel call. -/
inductive Step where
  /-- Hand out this free block. -/
  | take (b : Block)
  /-- Divide this free block into its halves. -/
  | split (b : Block)
  /-- Join the two free halves of this block. -/
  | merge (parent : Block)
  /-- Take back this live block. -/
  | release (b : Block)
  deriving DecidableEq, Repr

namespace State

/-- The configuration the state was started with. -/
def config (s : State) : Config := ⟨s.minOrder, s.roots.map (·.1)⟩

/-- Every live block. -/
def live (s : State) : List Block := s.roots.flatMap fun (r, t) => t.liveBlocks r.offset r.order

/-- Every free block, as divided at present. -/
def free (s : State) : List Block := s.roots.flatMap fun (r, t) => t.freeBlocks r.offset r.order

/-- Every block there is now: free, live or divided. -/
def blocks (s : State) : List Block := s.roots.flatMap fun (r, t) => t.blocks r.offset r.order

/-- What every reachable state satisfies. -/
def Invariant (s : State) : Prop :=
  s.config.Valid ∧ ∀ p ∈ s.roots, p.2.WellFormed s.minOrder p.1.order

/-- A free aligned block: aligned to its size, inside one root, and sharing no
byte with a live block. It need not be a leaf of the tree, so possible merges
count. -/
def Available (s : State) (b : Block) : Prop :=
  b.Aligned ∧ (∃ r ∈ s.config.roots, b.Inside r) ∧ ∀ l ∈ s.live, b.Disjoint l

end State

/-- The state before anything is taken: every root is one free block. -/
def start (c : Config) : Except Refusal State :=
  if c.Valid then .ok ⟨c.minOrder, c.roots.map (·, .free)⟩ else .error .badConfig

/-- Applies `f` at `target` in the first root that has such a subtree. -/
def updateRoots (target : Block) (f : Tree → Option Tree) :
    List (Block × Tree) → Option (List (Block × Tree))
  | [] => none
  | (r, t) :: rest =>
    match t.update target f r.offset r.order with
    | some t' => some ((r, t') :: rest)
    | none => (updateRoots target f rest).map ((r, t) :: ·)

/-- What a step does to the subtree it names. -/
def Step.apply (minOrder : Nat) : Step → Tree → Option Tree
  | .take _, .free => some .live
  | .split b, .free => if minOrder < b.order then some (.node .free .free) else none
  | .merge _, .node .free .free => some .free
  | .release _, .live => some .free
  | _, _ => none

/-- The block a step names. -/
def Step.target : Step → Block
  | .take b | .split b | .merge b | .release b => b

/-- Validates a step and applies it. A step that does not fit the state is
refused, so a stale step can do no harm. -/
def commit (s : State) (step : Step) : Except Refusal State :=
  match updateRoots step.target (step.apply s.minOrder) s.roots with
  | some roots => .ok { s with roots }
  | none => .error (match step with | .release _ => .notLive | _ => .notFree)

/-- The smallest free block of order at least `k`; the lowest offset wins among
equals. -/
def bestFit (k : Nat) : List Block → Option Block
  | [] => none
  | b :: rest =>
    match bestFit k rest with
    | some c => if k ≤ b.order ∧ b.order ≤ c.order then some b else some c
    | none => if k ≤ b.order then some b else none

/-- The lowest wholly free region of order `k`, over all roots. -/
def State.region (s : State) (k : Nat) : Option (Block × Tree) :=
  s.roots.findSome? fun (r, t) => t.region k r.offset r.order

/-- The next step towards a free block of order `k`. It changes nothing. -/
def plan (s : State) (k : Nat) : Except Refusal Step :=
  if k < s.minOrder then .error .badOrder
  else match bestFit k s.free with
    | some b => .ok (if b.order = k then .take b else .split b)
    | none =>
      match (s.region k).bind fun (r, t) => t.firstMerge r.offset r.order with
      | some p => .ok (.merge p)
      | none => .error .exhausted

/-! ## The caller's loop -/

/-- Why a `drive` ended without a block. -/
inductive Stop where
  /-- The allocator refused. -/
  | refused (r : Refusal)
  /-- The kernel refused this step; it was not committed. -/
  | failed (step : Step)
  /-- The step budget ran out. `drive_finishes` proves this never happens
  within `stepBound`. -/
  | unfinished
  deriving DecidableEq, Repr

/-- How a `drive` ended. -/
structure Drive (κ : Type) where
  /-- The tree after the last committed step. -/
  state : State
  /-- The kernel after the last call. -/
  kernel : κ
  /-- Every step asked of the kernel, in order. -/
  trace : List Step
  /-- The block taken, or why there is none. -/
  result : Except Stop Block

/-- Plans, asks the kernel, and commits, until a block of order `k` is taken.

`call` is the kernel: from its state and a step, its new state and whether it
accepted. It is a parameter so that a caller can put a kernel model here and
prove the two stay in step (`drive_simulates`). -/
def drive {κ : Type} (call : κ → Step → κ × Bool) (k : Nat) : Nat → κ → State → Drive κ
  | 0, x, s => ⟨s, x, [], .error .unfinished⟩
  | fuel + 1, x, s =>
    match plan s k with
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
          | _ => let d := drive call k fuel x' s'; { d with trace := step :: d.trace }

/-- Most steps one `take` of order `k` can need, from the configuration alone:
either splits from the largest root down, or merges of one region of order `k`
from the smallest blocks up, and then the take itself. -/
def Config.stepBound (c : Config) (k : Nat) : Nat :=
  max (c.maxOrder - k) (2 ^ (k - c.minOrder) - 1) + 1

/-- Takes a block of order `k` when no step can fail, as inside a region the
caller already owns. -/
def take (s : State) (k : Nat) : Except Refusal (Block × State) :=
  let d := drive (fun _ _ => ((), true)) k (s.config.stepBound k) () s
  match d.result with
  | .ok b => .ok (b, d.state)
  | .error (.refused r) => .error r
  | .error _ => .error .exhausted

/-- Returns a live block. -/
def release (s : State) (b : Block) : Except Refusal State := commit s (.release b)

/-! ## Boot-time placement -/

/-- One block wanted at boot. -/
structure Demand where
  /-- The caller's name for it. -/
  tag : Nat
  /-- Log2 of the size wanted. -/
  order : Nat
  deriving DecidableEq, Repr

/-- Takes the demands in the order given. -/
def takeAll (s : State) : List Demand → Except Refusal (List (Demand × Block) × State)
  | [] => .ok ([], s)
  | d :: rest =>
    match take s d.order with
    | .error r => .error r
    | .ok (b, s') =>
      match takeAll s' rest with
      | .error r => .error r
      | .ok (placed, s'') => .ok ((d, b) :: placed, s'')

/-- Places every demand on fresh roots, largest first, or refuses them all. -/
def place (c : Config) (demands : List Demand) :
    Except Refusal (List (Demand × Block) × State) :=
  match start c with
  | .error r => .error r
  | .ok s => takeAll s (demands.mergeSort fun a b => decide (b.order ≤ a.order))

/-- Bytes the demands of order at least `k` ask for. -/
def demandBytes (k : Nat) (demands : List Demand) : Nat :=
  ((demands.filter (k ≤ ·.order)).map (2 ^ ·.order)).sum

/-- Bytes in the roots of order at least `k`. -/
def Config.rootBytes (c : Config) (k : Nat) : Nat := bytes (c.roots.filter (k ≤ ·.order))

/-! ## Admission while running -/

/-- The largest wholly free blocks of order at least `k`, over all roots. -/
def State.regions (s : State) (k : Nat) : List Block :=
  s.roots.flatMap fun (r, t) => t.regions k r.offset r.order

/-- Bytes that could be handed out as blocks of order `k`. -/
def State.roomBytes (s : State) (k : Nat) : Nat := bytes (s.regions k)

/-- Whether every demand can be met from what is free now, all together. It takes
nothing. Only orders that somebody asks for need a look. -/
def fits (s : State) (demands : List Demand) : Except Refusal Unit :=
  if demands.any (·.order < s.minOrder) then .error .badOrder
  else if demands.all fun d => demandBytes d.order demands ≤ s.roomBytes d.order then .ok ()
  else .error .exhausted

/-! ## What dividing costs

For a grant every split is a kernel call that makes two objects, so a caller has to know
how many splits a list of blocks takes before it makes the first. -/

/-- Free blocks of order `k`, as divided at present. -/
def State.freeAt (s : State) (k : Nat) : Nat := (s.free.map (·.order)).count k

/-- Demands of order `k`. -/
def demandsOf (demands : List Demand) (k : Nat) : Nat := (demands.map (·.order)).count k

/-- How many blocks of order `k` must be divided. Below it, the demands and the blocks to
divide need more blocks of order `k - 1` than are free, and each division makes two. -/
def splitsAt (s : State) (demands : List Demand) : Nat → Nat
  | 0 => 0
  | k + 1 => (demandsOf demands k + splitsAt s demands k - s.freeAt k + 1) / 2

/-- The largest order of a root or a demand. -/
def topOrder (s : State) (demands : List Demand) : Nat :=
  demands.foldr (fun d m => max d.order m) s.config.maxOrder

/-- How many splits it takes to meet all the demands without a merge. `exhausted` means
that splits alone are not enough; `fits` says whether merges would help. -/
def splits (s : State) (demands : List Demand) : Except Refusal Nat :=
  if demands.any (·.order < s.minOrder) then .error .badOrder
  else if splitsAt s demands (topOrder s demands + 1) = 0 then
    .ok ((List.range (topOrder s demands + 1)).map (splitsAt s demands)).sum
  else .error .exhausted

/-! ## Merging in idle time -/

/-- The first block, over all roots, whose two halves are both free leaves. -/
def nextMerge (s : State) : Option Block :=
  s.roots.findSome? fun (r, t) => t.firstMerge r.offset r.order

/-- Number of divided blocks, so the most merges that can follow each other. -/
def State.nodes (s : State) : Nat := (s.roots.map (·.2.nodes)).sum

/-! ## The core's interface

Every call a caller can make, as one total function. A refusal comes with the
state, so "a refusal changes nothing" is a statement about this function. -/

/-- A call. -/
inductive Request where
  /-- What is the next step towards a block of order `k`? -/
  | plan (k : Nat)
  /-- The kernel accepted this step. -/
  | commit (step : Step)
  /-- The kernel refused this step. -/
  | abort (step : Step)
  /-- Is there a merge that could be made now? -/
  | planMerge
  deriving DecidableEq, Repr

/-- An answer. -/
inductive Reply where
  /-- Ask the kernel for this. -/
  | next (step : Step)
  /-- Done. -/
  | done
  /-- Refused. -/
  | refused (r : Refusal)
  deriving DecidableEq, Repr

/-- One call. -/
def exec (s : State) : Request → State × Reply
  | .plan k =>
    match plan s k with
    | .ok step => (s, .next step)
    | .error r => (s, .refused r)
  | .commit step =>
    match commit s step with
    | .ok s' => (s', .done)
    | .error r => (s, .refused r)
  | .abort _ => (s, .done)
  | .planMerge =>
    match nextMerge s with
    | some p => (s, .next (.merge p))
    | none => (s, .done)

end Cada.BlockTree

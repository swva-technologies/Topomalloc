-- SPDX-License-Identifier: MIT
import Cada.Spec.Rebuild
import Cada.Spec.Cheapest

/-!
Runs the block tree's specification on pseudo-random requests and prints what it
answers, for `cada-image` to compare with the compiled core, as `PoolVectors.lean`
does for the pool.

The output is decimal numbers. A run is `smallest roots`, an offset and an order for
each root, a number of blocks to place at start and an order for each, and then a
status: 0 if they were placed, and 1 if not, which ends the run. The offset of each
block follows, then a number of calls, and then the calls. After them comes a number of
lists of leaves to make the tree again from, over the same roots. A list is the number of
leaves, an offset, an order and 0 for free or 1 for held for each, and then a status. When
that is 0, a number of calls on the new tree follows, and then the calls. A call is one of
these, and then its answer:

* `0 order` for plan. The answer is a status and, when that is 0, a step: its
  number, offset and order.
* `1 number offset order` for commit. The answer is a status.
* `2 order` for take. The answer is a status and, when that is 0, an offset and an
  order.
* `3 n` and `n` orders for whether these blocks all fit. The answer is a status.
* `4` for a merge in idle time. The answer is 0, an offset and an order, or 1 if there
  is none.
* `5 n` and `n` orders for how many splits it takes to take them all. The answer is a
  status and, when that is 0, the number.
* `6` for how many blocks are divided. The answer is the number.
* `7` for the most that can ever be divided. The answer is the number.
* `8 order` for the block that takes the fewest merges. The answer is a status and, when
  that is 0, an offset, an order and the number of merges.
* `9 offset order` for the next step towards this block. The answer is that of plan.

The steps are 0 take, 1 split, 2 merge and 3 release. The statuses are those of
`Cada.Core.BlockTree`. A block to release is always aligned, because the replay
can make no other.
-/

open Cada Cada.BlockTree

/-- What the generator keeps between calls. -/
structure Gen where
  /-- The tree. -/
  tree : State
  /-- Its random state. -/
  seed : UInt64
  /-- The last step planned and not yet committed. -/
  next : Option Step := none
  /-- The block that the steps lead to, if they lead to a chosen one. -/
  aim : Option Block := none

/-- A number below `n`. -/
def draw (g : Gen) (n : Nat) : Nat × Gen :=
  let s := g.seed * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat % n, { g with seed := s })

/-- The status word of a refusal. -/
def statusOf : Refusal → Nat
  | .badConfig => 1
  | .badOrder => 2
  | .exhausted => 3
  | .notFree => 4
  | .notLive => 5

/-- The number of a step and its block. -/
def numbers : Step → String
  | .take b => s!"0 {b.offset} {b.order}"
  | .split b => s!"1 {b.offset} {b.order}"
  | .merge b => s!"2 {b.offset} {b.order}"
  | .release b => s!"3 {b.offset} {b.order}"

/-- An element of a list, if it has any. -/
def choose (g : Gen) (bs : List Block) : Option Block × Gen :=
  let (i, g) := draw g (max 1 bs.length)
  (bs[i]?, g)

/-- An order to ask for: usually a small one, and sometimes an impossible one. -/
def drawOrder (g : Gen) : Nat × Gen :=
  let top := g.tree.config.maxOrder
  let (kind, g) := draw g 8
  if kind = 0 then draw g (top + 3)
  else
    let (a, g) := draw g (top - g.tree.minOrder + 1)
    let (b, g) := draw g (a + 1)
    (g.tree.minOrder + b, g)

/-- A block to name in a step: a near miss of a real one, or noise. -/
def drawBlock (g : Gen) : Block × Gen :=
  let (kind, g) := draw g 4
  let (b, g) := choose g (if kind = 0 then g.tree.live else g.tree.free)
  let b := b.getD ⟨0, g.tree.minOrder⟩
  let (change, g) := draw g 6
  let (o, g) := drawOrder g
  match change with
  | 0 => (⟨b.offset, o⟩, g)
  | 1 => (⟨b.offset + 2 ^ b.order, b.order⟩, g)
  | 2 => (⟨b.offset + 1, b.order⟩, g)
  | 3 => (⟨g.seed.toNat, o⟩, g)
  | _ => (b, g)

/-- A step to commit that was not planned. -/
def drawStep (g : Gen) : Step × Gen :=
  let (b, g) := drawBlock g
  let b : Block := ⟨b.offset % offsetLimit, b.order % 64⟩
  let (kind, g) := draw g 6
  match kind with
  | 0 => (.take b, g)
  | 1 => (.split b, g)
  | 2 => (.merge ⟨b.offset / 2 ^ (b.order + 1) * 2 ^ (b.order + 1), b.order + 1⟩, g)
  | 3 => (.merge b, g)
  | _ => (.release ⟨b.offset / 2 ^ b.order * 2 ^ b.order, b.order⟩, g)

/-- Commits a step: what to print and the state after. -/
def commitLine (g : Gen) (step : Step) : String × Gen :=
  match commit g.tree step with
  | .ok s => (s!"1 {numbers step} 0", { g with tree := s, next := none })
  | .error r => (s!"1 {numbers step} {statusOf r}", { g with next := none })

/-- Asks whether a few blocks fit, or how many splits they take. An order is below 64, as
the core's caller can name no other. -/
def listLine (g : Gen) : String × Gen :=
  let (n, g) := draw g 7
  let (orders, g) := (List.range n).foldl (init := ([], g)) fun (os, g) _ =>
    let (o, g) := drawOrder g
    (min o 63 :: os, g)
  let demands := orders.zipIdx.map fun (o, i) => (⟨i, o⟩ : Demand)
  let list := s!"{n} {" ".intercalate (orders.map toString)}"
  let (which, g) := draw g 2
  if which = 0 then
    (s!"3 {list} {match fits g.tree demands with | .ok () => 0 | .error r => statusOf r}", g)
  else
    (s!"5 {list} {match splits g.tree demands with
      | .ok n => s!"0 {n}"
      | .error r => s!"{statusOf r}"}", g)

/-- Asks for a merge, and often goes on to make it, or asks how many blocks are divided or
can be. -/
def mergeLine (g : Gen) : String × Gen :=
  let (which, g) := draw g 4
  if which = 0 then (s!"6 {g.tree.nodes}", g)
  else if which = 1 then (s!"7 {g.tree.config.maxNodes}", g)
  else match nextMerge g.tree with
  | some p => (s!"4 0 {p.offset} {p.order}", { g with next := some (.merge p) })
  | none => ("4 1", g)

/-- Asks for the block that takes the fewest merges, and then aims at it, or aims at some
other block. -/
def cheapLine (g : Gen) : String × Gen :=
  let (which, g) := draw g 4
  if which = 0 then
    let (b, g) := drawBlock g
    aimLine g ⟨b.offset % offsetLimit, b.order⟩
  else
    let (o, g) := drawOrder g
    -- An order that needs merges, if there is one: they are rare otherwise.
    let merged := (List.range (g.tree.config.maxOrder + 1)).filter fun k =>
      (bestFit k g.tree.free).isNone && !(g.tree.freeable k).isEmpty
    let (i, g) := draw g (max 1 merged.length)
    let o := if which = 1 then o else merged[i]?.getD o
    match cheapest g.tree o with
    | .ok (b, n) => (s!"8 {o} 0 {b.offset} {b.order} {n}", { g with aim := some b })
    | .error r => (s!"8 {o} {statusOf r}", g)
where
  /-- Asks for the next step towards a block. -/
  aimLine (g : Gen) (b : Block) : String × Gen :=
    match stepAt g.tree b with
    | .ok step => (s!"9 {b.offset} {b.order} 0 {numbers step}",
        { g with next := some step, aim := if step = .take b then none else some b })
    | .error r => (s!"9 {b.offset} {b.order} {statusOf r}", { g with aim := none })

/-- One call: what to print and the state after. `eager` of 8 calls ask. -/
def call (g : Gen) (eager : Nat) : String × Gen :=
  let (k, g) := draw g 8
  match g.next with
  | some step => if k = 0 then ("", { g with next := none }) else commitLine g step
  | none =>
    match g.aim with
    | some b => cheapLine.aimLine g b
    | none =>
    let (query, g) := draw g 8
    if query = 0 then listLine g
    else if query = 1 then mergeLine g
    else if query = 2 then cheapLine g
    else if k < eager then
      let (o, g) := drawOrder g
      if k = 0 then
        match take g.tree o with
        | .ok (b, s) => (s!"2 {o} 0 {b.offset} {b.order}", { g with tree := s })
        | .error r => (s!"2 {o} {statusOf r}", g)
      else
        match plan g.tree o with
        | .ok step => (s!"0 {o} 0 {numbers step}", { g with next := some step })
        | .error r => (s!"0 {o} {statusOf r}", g)
    else if k = 7 then
      let (step, g) := drawStep g
      commitLine g step
    else
      let (b, g) := choose g g.tree.live
      match b with
      | some b => commitLine g (.release b)
      | none => ("", g)

/-- Places blocks of random orders at start, sometimes more than fit. -/
def drawDemands (minOrder : Nat) (roots : List Block) (n : Nat) (seed : UInt64) : List Nat :=
  let step := fun (os, g) _ =>
    let (o, g) := drawOrder g
    (o :: os, g)
  ((List.range n).foldl step
    ([], { tree := ⟨minOrder, roots.map (·, .free)⟩, seed : Gen })).1

/-- Free leaves over the same roots, split at random, so that what is free lies scattered as
taking and giving back seldom leaves it. -/
def drawFree (g : Gen) : List Leaf × Gen :=
  (List.range 40).foldl (init := (g.tree.config.roots.map (⟨·, false⟩), g)) fun (leaves, g) _ =>
    let (i, g) := draw g (max 1 leaves.length)
    match leaves[i]? with
    | some ⟨⟨o, k + 1⟩, _⟩ =>
      if k < g.tree.minOrder then (leaves, g)
      else (⟨⟨o, k⟩, false⟩ :: ⟨⟨o + 2 ^ k, k⟩, false⟩ :: leaves.eraseIdx i, g)
    | _ => (leaves, g)

/-- Leaves of the tree to rebuild from: all of them in another order, and often one of them
is lost, doubled, misplaced or marked the other way. Sometimes it is another tree, all free. -/
def drawLeaves (g : Gen) : List Leaf × Gen :=
  let leaves := g.tree.leaves
  let (turn, g) := draw g (max 1 leaves.length)
  let leaves := leaves.drop turn ++ leaves.take turn
  let (back, g) := draw g 2
  let leaves := if back = 0 then leaves else leaves.reverse
  let (i, g) := draw g (max 1 leaves.length)
  let (kind, g) := draw g 8
  match kind, leaves[i]? with
  | 0, _ => (leaves.eraseIdx i, g)
  | 1, some l => (l :: leaves, g)
  | 2, _ =>
    let (b, g) := drawBlock g
    (leaves.modify i ({ · with block := ⟨b.offset % offsetLimit, b.order⟩ }), g)
  | 3, _ => (leaves.modify i fun l => { l with held := !l.held }, g)
  | 4, some ⟨⟨o, k + 1⟩, h⟩ => (⟨⟨o, k⟩, h⟩ :: ⟨⟨o + 2 ^ k, k⟩, !h⟩ :: leaves.eraseIdx i, g)
  | 5, _ | 6, _ => drawFree g
  | _, _ => (leaves, g)

/-- What a list of leaves is refused for. -/
def unfitStatus : Unfit → Nat
  | .badConfig => 1
  | .badLeaf => 4
  | .gap => 7

/-- Prints this many calls and gives back the state after them. They alternate between mostly
taking and mostly giving back. -/
def printCalls (g : Gen) (count : Nat) : IO Gen := do
  let mut lines : Array String := #[]
  let mut g := g
  for i in [0:count] do
    let (line, g') := call g (if i % 200 < 100 then 7 else 3)
    unless line.isEmpty do lines := lines.push line
    g := g'
  IO.println s!"{lines.size}"
  for line in lines do IO.println line
  return g

/-- Rebuilds the tree, and goes on with the new one if there is one. -/
def printRebuild (g : Gen) : IO Gen := do
  let (leaves, g) := drawLeaves g
  IO.println s!"{leaves.length}"
  for ⟨b, held⟩ in leaves do IO.println s!"{b.offset} {b.order} {if held then 1 else 0}"
  match fromBlocks g.tree.config leaves with
  | .error why =>
    IO.println s!"{unfitStatus why}"
    return g
  | .ok tree =>
    IO.println "0"
    printCalls { g with tree, next := none, aim := none } 20

/-- One run: a tree with blocks placed, calls on it, and rebuilds of it. -/
def printRun (minOrder : Nat) (roots : List Block) (orders : List Nat) (count : Nat)
    (seed : UInt64) : IO Unit := do
  unless (start ⟨minOrder, roots⟩).isOk do throw (IO.userError "no such block tree")
  IO.println s!"{minOrder} {roots.length}"
  for r in roots do IO.println s!"{r.offset} {r.order}"
  IO.println s!"{orders.length} {" ".intercalate (orders.map toString)}"
  let .ok (placed, tree) := place ⟨minOrder, roots⟩ (orders.zipIdx.map fun (o, i) => ⟨i, o⟩)
    | IO.println "1"
  let offset := fun i => (placed.find? (·.1.tag = i)).elim 0 (·.2.offset)
  IO.println s!"0 {" ".intercalate ((List.range orders.length).map fun i => s!"{offset i}")}"
  let mut g ← printCalls { tree, seed } count
  let lists := 6
  IO.println s!"{lists}"
  for _ in [0:lists] do g ← printRebuild g

/-- One smallest block, one root of several depths, several roots with gaps and
without, and roots at the end of the 64-bit range. -/
def main : IO Unit := do
  let mut seed : UInt64 := 1
  for (minOrder, roots, count) in
      ([(0, [⟨0, 0⟩], 40), (12, [⟨4096, 12⟩], 40), (0, [⟨0, 1⟩], 100), (0, [⟨8, 3⟩], 400),
        (12, [⟨1 <<< 30, 18⟩], 800), (4, [⟨0, 5⟩, ⟨32, 5⟩, ⟨64, 6⟩, ⟨256, 8⟩], 800),
        (0, [⟨0, 2⟩, ⟨5, 0⟩, ⟨6, 1⟩, ⟨16, 4⟩, ⟨40, 3⟩], 800),
        (21, [⟨1 <<< 30, 30⟩, ⟨2 <<< 30, 31⟩, ⟨4 <<< 30, 32⟩], 1200),
        (60, [⟨0, 62⟩, ⟨1 <<< 63, 63⟩], 400),
        (0, [⟨(1 <<< 64) - 16, 4⟩], 400)] : List (Nat × List Block × Nat)) do
    printRun minOrder roots [] count seed
    seed := seed + 1
    for n in [1, 2, 3, 4, 6, 8, 12, 16, 24] do
      printRun minOrder roots (drawDemands minOrder roots n seed) (count / 10) seed
      seed := seed + 1

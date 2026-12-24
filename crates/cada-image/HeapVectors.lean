-- SPDX-License-Identifier: MIT
import Cada.Spec.Heap

/-!
Runs the region heap's specification on pseudo-random requests and prints what it
answers, for `cada-image` to compare with the compiled core, as `PoolVectors.lean`
does for the pool.

The output is decimal numbers. A run is `page-order alignment-order roots`, an offset
and an order for each root, `base spread` for the slabs, a number of budgets, and a
class and a budget for each. The slab of class `c` has order `base + c % spread`. Then
comes a status: 0 if the heap started, and otherwise the run ends. A number of calls
follows, and then the calls. A call is one of these, and then its answer:

* `0 size alignment` for allocate. The answer is a status and, when that is 0, an
  offset and a usable size.
* `1 offset` for free. The answer is a status.
* `2 offset` for the usable size. The answer is a status and, when that is 0, a size.

The statuses are those of `Cada.Core.Heap`.
-/

open Cada Cada.Heap

/-- What the generator keeps between calls. -/
structure Gen where
  /-- The heap. -/
  heap : State
  /-- Its random state. -/
  seed : UInt64

/-- A number below `n`. -/
def draw (g : Gen) (n : Nat) : Nat × Gen :=
  let s := g.seed * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat % n, { g with seed := s })

/-- The status word of a refusal. -/
def statusOf : Refusal → Nat
  | .badConfig => 1
  | .badAlign => 2
  | .exhausted => 3
  | .notLive => 5
  | .budgetsDoNotFit => 7

/-- A size: small as a rule, and sometimes about as large as the region, or larger. -/
def drawSize (g : Gen) : Nat × Gen :=
  let (kind, g) := draw g 16
  if kind < 6 then draw g 40
  else if kind < 9 then draw g 600
  else if kind < 12 then draw g 4100
  else if kind < 14 then
    let (i, g) := draw g 5
    (4096 - 2 + i, g)
  else
    let (k, g) := draw g (g.heap.config.region.maxOrder + 2)
    let (i, g) := draw g 3
    if kind = 14 then (2 ^ min k 63 + i - 1, g) else (g.seed.toNat, g)

/-- An alignment: a small power of two as a rule, and sometimes a large one or none. -/
def drawAlign (g : Gen) : Nat × Gen :=
  let (kind, g) := draw g 12
  if kind < 9 then
    let (k, g) := draw g 5
    (2 ^ k, g)
  else if kind < 11 then
    let (k, g) := draw g (g.heap.config.alignOrder + 2)
    (2 ^ min k 63, g)
  else draw g 100

/-- An offset: that of a live allocation as a rule, and sometimes a near miss. -/
def drawOffset (g : Gen) : Nat × Gen :=
  let live := g.heap.live
  let (i, g) := draw g (max 1 live.length)
  let span := live[i]?.getD ⟨0, 8⟩
  let (kind, g) := draw g 24
  match kind with
  | 0 => ((span.offset + 1) % 2 ^ 64, g)
  | 1 => ((span.offset + span.size) % 2 ^ 64, g)
  | 2 => (span.offset - 8, g)
  | 3 => (g.seed.toNat, g)
  | _ => (span.offset, g)

/-- One call: what to print and the state after. `eager` of 8 calls ask. -/
def call (g : Gen) (eager : Nat) : String × Gen :=
  let (k, g) := draw g 8
  if k < eager then
    let (size, g) := drawSize g
    let (align, g) := drawAlign g
    match alloc g.heap size align with
    | .ok (span, s) => (s!"0 {size} {align} 0 {span.offset} {span.size}", { g with heap := s })
    | .error r => (s!"0 {size} {align} {statusOf r}", g)
  else
    let (offset, g) := drawOffset g
    let (query, g) := draw g 5
    if query = 0 then
      match usableSize g.heap offset with
      | .ok n => (s!"2 {offset} 0 {n}", g)
      | .error r => (s!"2 {offset} {statusOf r}", g)
    else
      match free g.heap offset with
      | .ok s => (s!"1 {offset} 0", { g with heap := s })
      | .error r => (s!"1 {offset} {statusOf r}", g)

/-- One run. Calls alternate between mostly allocating and mostly freeing. -/
def printRun (pageOrder alignOrder : Nat) (roots : List Block) (base spread : Nat)
    (budgets : List (Nat × Nat)) (count : Nat) (seed : UInt64) : IO Unit := do
  IO.println s!"{pageOrder} {alignOrder} {roots.length}"
  for r in roots do IO.println s!"{r.offset} {r.order}"
  IO.println s!"{base} {spread} {budgets.length}"
  for (c, n) in budgets do IO.println s!"{c} {n}"
  let config : Config :=
    { region := ⟨pageOrder, roots⟩
      alignOrder := alignOrder
      slabOrder := fun c => base + c % spread
      budget := fun c => (budgets.lookup c).getD 0 }
  match start config with
  | .error r => IO.println s!"{statusOf r}"
  | .ok heap =>
    IO.println s!"0 {count}"
    let mut g : Gen := { heap, seed }
    for i in [0:count] do
      let (line, g') := call g (if i % 200 < 100 then 6 else 2)
      IO.println line
      g := g'

/-- Heaps of one page and of many, with one root and several, with slabs of one order
and of several, and with budgets that fit, that just fit and that do not. -/
def main : IO Unit := do
  let mut seed : UInt64 := 1
  let some' := [(0, 1), (7, 100), (63, 9), (511, 2)]
  for (page, align, roots, base, spread, budgets, count) in
      ([(12, 12, [⟨0, 12⟩], 12, 1, [], 60),
        (12, 20, [⟨1 <<< 20, 17⟩], 12, 1, [], 600),
        (12, 20, [⟨1 <<< 20, 17⟩], 12, 1, some', 600),
        (12, 16, [⟨0, 14⟩, ⟨1 <<< 14, 14⟩, ⟨1 <<< 16, 16⟩, ⟨1 <<< 20, 13⟩], 12, 1, [(1, 300)], 800),
        (9, 30, [⟨1 <<< 30, 18⟩], 12, 3, [], 800),
        (9, 30, [⟨1 <<< 30, 18⟩], 12, 3, some' ++ [(1, 1000), (2, 1000)], 800),
        (10, 14, [⟨0, 19⟩, ⟨1 <<< 19, 15⟩], 13, 2, some', 600),
        (14, 21, [⟨(1 <<< 64) - (1 <<< 20), 20⟩], 14, 2, [(200, 30)], 600),
        (16, 63, [⟨1 <<< 40, 22⟩], 16, 2, [(0, 20000), (3, 1)], 400),
        (12, 12, [⟨0, 13⟩], 12, 1, [(511, 2)], 40),
        (12, 12, [⟨0, 13⟩], 12, 1, [(511, 3)], 40),
        (12, 12, [⟨0, 13⟩], 12, 2, [(1, 1), (0, 1)], 40),
        (12, 12, [], 12, 1, [], 20), (12, 12, [⟨0, 13⟩], 11, 1, [], 20),
        (12, 12, [⟨0, 13⟩], 20, 1, [], 20),
        (12, 12, [⟨0, 13⟩], 12, 1, [(5, 5000)], 20)] :
        List (Nat × Nat × List Block × Nat × Nat × List (Nat × Nat) × Nat)) do
    printRun page align roots base spread budgets count seed
    seed := seed + 1

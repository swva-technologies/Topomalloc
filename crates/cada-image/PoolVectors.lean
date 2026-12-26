-- SPDX-License-Identifier: MIT
import Cada.Spec.Pool

/-!
Runs the pool's specification on pseudo-random requests and prints what it
answers, for `cada-image` to compare with the compiled core. The proof already
says that they agree; the replay checks what the proof has to trust, which is
Lean's compiler, the C compiler and the two memory primitives.

The output is decimal numbers. A run is `capacity batch first last count`, where `first`
and `last` are the range of generations, and then `count` calls. A call is `0 0` for take, `1 n` for take many, `2 handle` for resolve or
`3 handle` for release, `4 0` for release all, `5 n` for a run, `6 n` for giving back `n`
slots, `7 handle` for close, `8 handle` for reuse or `9 i` for the next slot in use from `i`
on, then its answer: a status
(0 done, 1 exhausted or none, 2 stale, 3 no such run, 4 found a closed slot)
and, when that is 0 or 4, a handle, or a count and as many handles, or an index, or
nothing. After `6 n` come 0, how many slots came back and the `n` handles.
-/

open Cada.Pool

/-- What the generator keeps between calls. -/
structure Gen where
  /-- The pool. -/
  pool : State
  /-- Its random state. -/
  seed : UInt64
  /-- Handles issued and not given back. -/
  held : Array Handle := #[]
  /-- Handles given back. -/
  gone : Array Handle := #[]
  /-- Handles whose slots are closed. -/
  closed : Array Handle := #[]

/-- A number below `n`. -/
def draw (g : Gen) (n : Nat) : Nat × Gen :=
  let s := g.seed * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat % n, { g with seed := s })

/-- A handle to try: usually a held one, else one given back or closed, a near miss or noise. -/
def pick (g : Gen) : Handle × Gen :=
  let (kind, g) := draw g 9
  let (i, g) := draw g (max 1 g.held.size)
  let (j, g) := draw g (max 1 g.gone.size)
  let (c, g) := draw g (max 1 g.closed.size)
  match kind with
  | 0 => (g.gone.getD j ⟨0, 0⟩, g)
  | 1 => let h := g.held.getD i ⟨0, 0⟩; (⟨h.index, (h.generation + 1) % generations⟩, g)
  | 2 => (⟨g.pool.capacity % maxCapacity, 0⟩, g)
  | 4 => let h := g.held.getD i ⟨0, 0⟩; (⟨h.index, h.generation - 1⟩, g)
  | 3 => (.decode g.seed.toNat, g)
  | 8 => (g.closed.getD c ⟨0, 0⟩, g)
  | _ => (g.held.getD i ⟨0, 0⟩, g)

/-- Gives back slots by `n` handles, which may repeat, and may be more than a batch. -/
def giveMany (g : Gen) (n : Nat) : String × Gen := Id.run do
  let mut g := g
  let mut hs := #[]
  for _ in [0:n] do
    let (h, g') := pick g
    g := g'
    hs := hs.push h
  let current := hs.filter fun h => g.held.contains h
  let (s, r) := exec g.pool (.releaseMany hs.toList)
  let count := match r with | .released c => c | _ => 0
  return (" ".intercalate (s!"6 {n} 0 {count}" :: hs.toList.map (s!"{·.encode}")),
    { g with pool := s, held := g.held.filter (!hs.contains ·), gone := g.gone ++ current })

/-- Closes a slot, lets a closed one be used again, or looks for one that is in use. -/
def twoSteps (g : Gen) : String × Gen :=
  let (which, g) := draw g 8
  if which < 4 then
    let (h, g) := pick g
    match exec g.pool (.close h) with
    | (s, .done) => (s!"7 {h.encode} 0",
        { g with pool := s, held := g.held.erase h, closed := g.closed.push h })
    | (s, _) => (s!"7 {h.encode} 2", { g with pool := s })
  else if which < 6 then
    let (other, g) := draw g 4
    let (i, g) := draw g (max 1 g.closed.size)
    let (h, g) := if other = 0 then pick g else (g.closed.getD i ⟨0, 0⟩, g)
    match exec g.pool (.reuse h) with
    | (s, .done) => (s!"8 {h.encode} 0",
        { g with pool := s, closed := g.closed.erase h, gone := g.gone.push h })
    | (s, _) => (s!"8 {h.encode} 2", { g with pool := s })
  else
    let (long, g) := draw g 4
    let (i, g) := draw g (if long = 0 then g.pool.capacity + 2 else 3)
    match exec g.pool (.nextUsed i) with
    | (s, .held h) => (s!"9 {i} 0 {h.encode}", { g with pool := s })
    | (s, .closed h) => (s!"9 {i} 4 {h.encode}", { g with pool := s })
    | (s, _) => (s!"9 {i} 1", { g with pool := s })

/-- One call: what to print and the state after. `eager` of 8 calls take. -/
def call (g : Gen) (eager batch : Nat) : String × Gen :=
  let (all, g) := draw g 64
  if all = 0 then
    ("4 0 0", { g with
      pool := (exec g.pool .releaseAll).1, held := #[], gone := g.gone ++ g.held })
  else
  let (k, g) := draw g 8
  if k < eager then
    let (many, g) := draw g 4
    if many = 3 then
      let (long, g) := draw g 3
      let (n, g) := draw g (if long = 0 then 67 else 6)
      let (s, r) := exec g.pool (.takeRun (if n ≤ batch then n else 0))
      match r with
      | .taken hs => (s!"5 {n} 0 {hs.length} {" ".intercalate (hs.map (s!"{·.encode}"))}",
          { g with pool := s, held := g.held ++ hs.toArray })
      | .refused .exhausted => (s!"5 {n} 1", { g with pool := s })
      | _ => (s!"5 {n} 3", { g with pool := s })
    else if many = 0 then
      let (n, g) := draw g (batch + 3)
      let (s, r) := exec g.pool (.takeMany (min n batch))
      match r with
      | .taken hs => (s!"1 {n} 0 {hs.length} {" ".intercalate (hs.map (s!"{·.encode}"))}",
          { g with pool := s, held := g.held ++ hs.toArray })
      | _ => (s!"1 {n} 1", { g with pool := s })
    else
      let (s, r) := exec g.pool .take
      match r with
      | .taken [h] => (s!"0 0 0 {h.encode}", { g with pool := s, held := g.held.push h })
      | _ => ("0 0 1", { g with pool := s })
  else
    let (many, g) := draw g 6
    if many = 0 then
      let (n, g) := draw g (min (2 * batch + 3) 100)
      giveMany g n
    else if many < 3 then twoSteps g
    else
    let (h, g) := pick g
    if k = 7 then
      match exec g.pool (.resolve h) with
      | (s, .slot i) => (s!"2 {h.encode} 0 {i}", { g with pool := s })
      | (s, _) => (s!"2 {h.encode} 2", { g with pool := s })
    else
      match exec g.pool (.releaseHandle h) with
      | (s, .done) => (s!"3 {h.encode} 0",
          { g with pool := s, held := g.held.erase h, gone := g.gone.push h })
      | (s, _) => (s!"3 {h.encode} 2", { g with pool := s })

/-- One run. The first half mostly takes and the second mostly gives back. -/
def printRun (capacity batch count first last : Nat) (seed : UInt64) : IO Unit := do
  let .ok pool := start (.tagged last) capacity first | throw (IO.userError "no such pool")
  IO.println s!"{capacity} {batch} {first} {last} {count}"
  let mut g : Gen := { pool, seed }
  for i in [0:count] do
    let (line, g') := call g (if i < count / 2 then 6 else 3) batch
    IO.println line
    g := g'

/-- Every shape near a word boundary at each level, and the largest pool. Then ranges of
generations that run out, at the start, in the middle and at the end of all there are. -/
def main : IO Unit := do
  let mut seed : UInt64 := 1
  for (capacity, batch, count) in
      [(1, 1, 60), (2, 2, 100), (63, 7, 300), (64, 64, 300), (65, 5, 400), (128, 16, 400),
       (200, 33, 600), (4095, 300, 200), (4096, 64, 60), (4097, 700, 60), (65536, 9, 12)] do
    printRun capacity batch count 0 (generations - 1) seed
    seed := seed + 1
  for (capacity, batch, count, first, last) in
      [(1, 1, 40, 7, 7), (3, 2, 200, 0, 5), (64, 8, 400, 1 <<< 40, (1 <<< 40) + 1),
       (70, 16, 500, generations - 3, generations - 1)] do
    printRun capacity batch count first last seed
    seed := seed + 1

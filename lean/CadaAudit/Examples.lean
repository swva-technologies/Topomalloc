-- SPDX-License-Identifier: MIT
import Cada

/-!
# The specifications, run

Each specification is executable. These runs show that the theorems are about
something: valid configurations exist, calls succeed, and the refusals named in
the specifications occur. A run that changes its answer fails the build.
-/

namespace CadaAudit.Examples

open Cada

/-- `Except` values are compared below; core gives them no `DecidableEq`. -/
instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (by cases e; rfl)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (by cases e; rfl)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-- Whether a call succeeded. -/
def isOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ## Block tree: one 1 MiB root of 4 KiB pages -/

/-- One 1 MiB root divided no finer than 4 KiB. -/
def region : BlockTree.Config := ⟨12, [⟨0, 20⟩]⟩

/-- Takes blocks of the given orders one after another. -/
def takes (s : BlockTree.State) : List Nat → List (Option Nat) × BlockTree.State
  | [] => ([], s)
  | k :: ks =>
    match BlockTree.take s k with
    | .ok (b, s') => let r := takes s' ks; (some b.offset :: r.1, r.2)
    | .error _ => let r := takes s ks; (none :: r.1, r.2)

#guard region.Valid

-- Roots must be listed lowest first.
#guard BlockTree.start ⟨12, [⟨4096, 12⟩, ⟨0, 12⟩]⟩ = .error .badConfig
#guard (BlockTree.start ⟨12, [⟨0, 12⟩, ⟨4096, 12⟩]⟩).isOk

/-- The empty 1 MiB region. -/
def empty : BlockTree.State := ⟨12, [(⟨0, 20⟩, .free)]⟩

#guard BlockTree.start region = .ok empty

-- Three pages, then a half that still fits, then a second half that does not.
#guard (takes empty [12, 12, 12, 19, 19]).1 = [some 0, some 4096, some 8192, some 524288, none]

-- After everything is released the root is still divided; asking for all of it
-- merges it back.
#guard
  let s := (takes empty [12, 19]).2
  match BlockTree.release s ⟨0, 12⟩ with
  | .error _ => false
  | .ok s =>
    match BlockTree.release s ⟨524288, 19⟩ with
    | .error _ => false
    | .ok s =>
      s.free.length = 9 && (takes s [20]).1 = [some 0] &&
        BlockTree.release s ⟨0, 12⟩ = .error .notLive

-- A kernel that refuses the third call: two splits stay, nothing is live, and
-- the failed step is named.
#guard
  let d := BlockTree.drive (fun n step => (n + 1, step != .split ⟨0, 18⟩)) 12 (region.stepBound 12)
    (0 : Nat) empty
  d.trace.length = 3 && d.kernel = 3 && d.state.live = [] && d.state.free.length = 3 &&
    d.result = .error (.failed (.split ⟨0, 18⟩))

-- Placement sorts for itself, and refuses what cannot fit.
#guard isOk (BlockTree.place region [⟨0, 12⟩, ⟨1, 19⟩, ⟨2, 18⟩])
#guard !isOk (BlockTree.place region [⟨0, 12⟩, ⟨1, 19⟩, ⟨2, 19⟩])

-- Two adjacent 4 KiB roots are not one 8 KiB block: merging never crosses roots.
#guard !isOk (BlockTree.place ⟨12, [⟨0, 12⟩, ⟨4096, 12⟩]⟩ [⟨0, 13⟩])

-- A half and a page take eight splits in either order: one of the root, and seven from
-- the other half down to a page.
#guard BlockTree.splits empty [⟨0, 19⟩, ⟨1, 12⟩] = .ok 8
#guard (takes empty [19, 12]).2.nodes = 8 && (takes empty [12, 19]).2.nodes = 8
#guard BlockTree.splits empty [⟨0, 20⟩, ⟨1, 12⟩] = .error .exhausted
#guard BlockTree.splits empty [⟨0, 11⟩] = .error .badOrder

-- With the lower half in free pages and the upper half in two free quarters, `plan` starts on
-- the 127 merges of the lower half, and the cheapest half takes one.
#guard
  let pages := (List.range 128).map fun i => (⟨⟨i * 4096, 12⟩, false⟩ : BlockTree.Leaf)
  match BlockTree.fromBlocks region (⟨⟨524288, 18⟩, false⟩ :: ⟨⟨786432, 18⟩, false⟩ :: pages) with
  | .error _ => false
  | .ok s =>
    let d := BlockTree.driveAt (fun (n : Nat) _ => (n + 1, true)) ⟨524288, 19⟩
      (region.stepBound 19) 0 s
    BlockTree.plan s 19 = .ok (.merge ⟨0, 13⟩) && s.mergesAt ⟨0, 19⟩ = 127 &&
      BlockTree.cheapest s 19 = .ok (⟨524288, 19⟩, 1) &&
      d.trace = [.merge ⟨524288, 19⟩, .take ⟨524288, 19⟩] &&
      BlockTree.stepAt d.state ⟨524288, 19⟩ = .error .notFree

-- A tree comes back from its leaves in any order. A leaf that is lost, listed twice or too
-- small is refused.
#guard
  let s := (takes empty [12, 19, 14]).2
  let c := BlockTree.State.config s
  let l := s.leaves
  BlockTree.fromBlocks c l.reverse = .ok s &&
    BlockTree.fromBlocks c l.tail = .error .gap &&
    BlockTree.fromBlocks c (l.take 1 ++ l) = .error .badLeaf &&
    BlockTree.fromBlocks c (⟨⟨0, 11⟩, true⟩ :: l.tail) = .error .badLeaf

/-! ## Pool -/

#guard
  match Pool.start (.tagged (2 ^ 48 - 1)) 3 with
  | .error _ => false
  | .ok s =>
    match Pool.takeMany s 5 with
    | .error _ => false
    | .ok (hs, s) =>
      hs = [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩] && Pool.take s = .error .exhausted &&
        match Pool.releaseHandle s ⟨1, 0⟩ with
        | .error _ => false
        | .ok s =>
          Pool.resolve s ⟨1, 0⟩ = .error .stale && Pool.releaseHandle s ⟨1, 0⟩ = .error .stale &&
            (Pool.take s).toOption.map (·.1) = some ⟨1, 1⟩

-- The last generation retires the slot instead of wrapping.
#guard Pool.release ⟨.tagged 9, [.live 9]⟩ 0 = .ok ⟨.tagged 9, [.retired]⟩
#guard Pool.release ⟨.tagged 9, [.live 8]⟩ 0 = .ok ⟨.tagged 9, [.free 9]⟩

-- A closed slot is not taken again before `reuse`, which gives it its next generation.
#guard
  let s : Pool.State := ⟨.tagged 9, [.live 3, .free 3]⟩
  match Pool.close s ⟨0, 3⟩ with
  | .error _ => false
  | .ok s =>
    s.slots = [.closed 3, .free 3] && Pool.resolve s ⟨0, 3⟩ = .error .stale &&
      (Pool.take s).toOption.map (·.1) = some ⟨1, 3⟩ && Pool.releaseAll s = s &&
      Pool.nextUsed s 0 = .closed ⟨0, 3⟩ && Pool.nextUsed s 1 = .none &&
      Pool.reuse s ⟨0, 4⟩ = .error .stale &&
      Pool.reuse s ⟨0, 3⟩ = .ok ⟨.tagged 9, [.free 4, .free 3]⟩
#guard Pool.reuse ⟨.tagged 9, [.closed 9]⟩ ⟨0, 9⟩ = .ok ⟨.tagged 9, [.retired]⟩

-- A run passes over free slots that are too few, and over the edge of a group.
#guard
  match Pool.start (.tagged 9) 128 with
  | .error _ => false
  | .ok s =>
    match Pool.takeMany s 61 with
    | .error _ => false
    | .ok (_, s) =>
      (Pool.takeRun s 4).toOption.map (·.1.map (·.index)) = some [64, 65, 66, 67] &&
        (Pool.takeRun s 3).toOption.map (·.1.map (·.index)) = some [61, 62, 63] &&
        (Pool.takeRun s 65).toOption.isNone && (Pool.takeRun s 0).toOption.isNone

-- A pool named 7 refuses a ticket of a pool named 6 with the same handle.
#guard
  let s : Pool.Named := ⟨7, ⟨.tagged 9, [.live 3]⟩⟩
  s.exec (.present .release ⟨6, 0, 3⟩) = (s, .refused .stale) &&
    s.exec (.present .release ⟨7, 0, 3⟩) = (⟨7, ⟨.tagged 9, [.free 4]⟩⟩, .done)

-- A pool of generations 5 to 9 knows no handle of one of 0 to 4.
#guard Pool.start (.tagged 9) 2 5 = .ok ⟨.tagged 9, [.free 5, .free 5]⟩
#guard Pool.resolve ⟨.tagged 9, [.live 5, .free 5]⟩ ⟨0, 4⟩ = .error .stale
#guard Pool.start (.tagged 9) 2 10 = .error .badConfig
#guard Pool.start (.tagged (2 ^ 48)) 2 = .error .badConfig
#guard Pool.release ⟨.plain, [.live 0]⟩ 0 = .ok ⟨.plain, [.free 0]⟩
#guard Pool.start .plain 65537 = .error .badConfig

/-! ## Region heap: the same region, one-page slabs -/

/-- One-page slabs, with a budget of 300 slots of 16 bytes. -/
def heap : Heap.Config := ⟨region, 12, fun _ => 12, fun c => if c = 1 then 300 else 0⟩

/-- Makes calls one after another and collects the answers. -/
def calls (s : Heap.State) : List Heap.Request → List Heap.Reply
  | [] => []
  | r :: rs => let (s', reply) := Heap.exec s r; reply :: calls s' rs

#guard
  match Heap.start heap with
  | .error _ => false
  | .ok s => s.slabCount 1 = 2 && calls s
      [.alloc 16 8, .alloc 1 1, .alloc 24 16, .alloc 5000 4096, .alloc 8 8192, .usableSize 8192,
       .free 0, .free 0, .free 3, .alloc 9 8] =
      [.allocated ⟨0, 16⟩, .allocated ⟨8192, 8⟩, .allocated ⟨12288, 32⟩, .allocated ⟨16384, 8192⟩,
       .refused .badAlign, .size 8, .done, .refused .notLive, .refused .notLive,
       .allocated ⟨0, 16⟩]

end CadaAudit.Examples

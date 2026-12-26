-- SPDX-License-Identifier: MIT
import Cada.Spec.BlockTree

/-!
# Block tree: a tree from its leaves

A program that restarts has lost its tree, but may still learn which blocks there are, for
example by asking the kernel what it holds. `fromBlocks` makes the tree again from a list
of its leaves: the blocks that are not divided, each held or free. The list is in any
order.

It trusts nothing about the list. Each block must be one that a tree over these roots can
have, no two may share a byte, and together they must cover the roots. Otherwise a block
was lost or counted twice, and there is no tree to go back to.

Every leaf is first taken, the held ones and the free ones, so that a second leaf over the
same bytes finds them taken. If nothing is free then, the leaves cover the roots. At the end
the free ones are given back.
-/

namespace Cada.BlockTree

/-- A block that is not divided. -/
structure Leaf where
  /-- The block. -/
  block : Block
  /-- Somebody holds it. -/
  held : Bool
  deriving DecidableEq, Repr

/-- The leaves of a tree. -/
def State.leaves (s : State) : List Leaf := s.live.map (⟨·, true⟩) ++ s.free.map (⟨·, false⟩)

/-- The blocks of the leaves that are held, or of those that are free. -/
def blocksOf (held : Bool) (leaves : List Leaf) : List Block :=
  (leaves.filter (·.held = held)).map (·.block)

/-- Why a list is not the leaves of a tree. -/
inductive Unfit where
  /-- The configuration is not `Valid`. -/
  | badConfig
  /-- A block is not aligned, not inside a root, smaller than the smallest block, or shares a
  byte with another one. -/
  | badLeaf
  /-- Some byte of a root is in no block. -/
  | gap
  deriving DecidableEq, Repr

/-- The aligned block of order `k` that has the first byte of `b`. -/
def _root_.Cada.Block.above (b : Block) (k : Nat) : Block := ⟨b.offset / 2 ^ k * 2 ^ k, k⟩

/-- Makes a step if it fits. -/
def State.attempt (s : State) (step : Step) : State :=
  match commit s step with
  | .ok s' => s'
  | .error _ => s

/-- Splits what is around `b`, from order `k` down, until `b` is a leaf. -/
def cut (s : State) (b : Block) : Nat → State
  | 0 => s
  | k + 1 => if b.order < k + 1 then cut (s.attempt (.split (b.above (k + 1)))) b k else s

/-- Takes the block `b` itself, dividing what it is part of. -/
def takeAt (s : State) (b : Block) : Except Refusal State :=
  commit (cut s b s.config.maxOrder) (.take b)

/-- Takes the block of every leaf. -/
def takeLeaves (s : State) : List Leaf → Except Unfit State
  | [] => .ok s
  | l :: rest =>
    match takeAt s l.block with
    | .ok s' => takeLeaves s' rest
    | .error _ => .error .badLeaf

/-- Gives back the blocks of the leaves that are free. -/
def freeLeaves (s : State) : List Leaf → State
  | [] => s
  | l :: rest => freeLeaves (if l.held then s else s.attempt (.release l.block)) rest

/-- Divides a tree so that it has these leaves. -/
def rebuild (s : State) (leaves : List Leaf) : Except Unfit State :=
  match takeLeaves s leaves with
  | .error e => .error e
  | .ok s' => if s'.free = [] then .ok (freeLeaves s' leaves) else .error .gap

/-- The tree over the roots of `c` that has these leaves. -/
def fromBlocks (c : Config) (leaves : List Leaf) : Except Unfit State :=
  match start c with
  | .error _ => .error .badConfig
  | .ok s => rebuild s leaves

/-- What the blocks of the leaves must satisfy. -/
structure Tiles (c : Config) (bs : List Block) : Prop where
  /-- The roots are ones that a tree can have. -/
  valid : c.Valid
  /-- Each block is aligned, no smaller than the smallest block, and inside a root. -/
  place : ∀ b ∈ bs, b.Aligned ∧ c.minOrder ≤ b.order ∧ ∃ r ∈ c.roots, b.Inside r
  /-- No two share a byte. -/
  apart : bs.Pairwise Block.Disjoint
  /-- Every byte of every root is in one. -/
  cover : ∀ r ∈ c.roots, ∀ x, r.offset ≤ x → x < r.stop → ∃ b ∈ bs, b.offset ≤ x ∧ x < b.stop

end Cada.BlockTree

-- SPDX-License-Identifier: MIT
import AllocCore.Spec.BlockTree
import AllocCore.Spec.Pool

/-!
# Region heap: specification

A heap over one fixed region, for setup and control work only. It adds no
allocator of its own: page runs are blocks of a `BlockTree` over the region,
and small sizes are slots of plain `Pool`s, one pool per slab, each slab being
one of those blocks.

Small sizes go up in steps of 8 bytes to 4096, so there are 512 classes and the
usable size of a small allocation is its request rounded up to 8 bytes, no
more. Lean's runtime needs exactly that: it compares whole objects up to the
size `lean_small_mem_size` reports, and clears only the last word itself.

A class may have a budget: enough slabs to hold it are taken at start and never
given back, so a request inside its budget cannot be refused.
-/

namespace AllocCore.Heap

/-- Small sizes go up in steps of this many bytes. -/
def smallStep : Nat := 8

/-- Largest small size in bytes. -/
def smallMax : Nat := 4096

/-- Number of small classes. -/
def classCount : Nat := 512

/-- Slot size of class `c`, in bytes. -/
def classSize (c : Nat) : Nat := smallStep * (c + 1)

/-- Fixed at start. -/
structure Config where
  /-- The region, as roots of a block tree. Its `minOrder` is the page order. -/
  region : BlockTree.Config
  /-- The caller maps the region at an address that is a multiple of
  `2 ^ alignOrder`. Offsets say nothing about addresses beyond that, so no
  larger alignment is granted. -/
  alignOrder : Nat
  /-- Order of the block that makes one slab of each class. -/
  slabOrder : Nat → Nat
  /-- Slots of each class that must always be obtainable. -/
  budget : Nat → Nat

namespace Config

/-- Slots in one slab of class `c`. -/
def slots (cfg : Config) (c : Nat) : Nat := 2 ^ cfg.slabOrder c / classSize c

/-- Slabs of class `c` taken at start and kept, enough for its budget. -/
def reserved (cfg : Config) (c : Nat) : Nat := (cfg.budget c + cfg.slots c - 1) / cfg.slots c

/-- What a configuration must satisfy: a valid region, and for every class a
slab that is at least a page, holds at least one slot, and has no more slots
than a pool can name. Whether the budgets fit is for `start` to find out. -/
def Valid (cfg : Config) : Prop :=
  cfg.region.Valid ∧ ∀ c < classCount, cfg.region.minOrder ≤ cfg.slabOrder c ∧
    0 < cfg.slots c ∧ cfg.slots c ≤ Pool.maxCapacity

instance (cfg : Config) : Decidable cfg.Valid := inferInstanceAs (Decidable (_ ∧ _))

/-- The blocks to take at start. -/
def reserve (cfg : Config) : List BlockTree.Demand :=
  (List.range classCount).flatMap fun c => .replicate (cfg.reserved c) ⟨c, cfg.slabOrder c⟩

end Config

/-- One allocation: `size` usable bytes at `offset`. -/
structure Span where
  /-- First byte. -/
  offset : Nat
  /-- Usable bytes. -/
  size : Nat
  deriving DecidableEq, Repr

/-- The two spans share no byte. -/
def Span.Disjoint (a b : Span) : Prop :=
  a.offset + a.size ≤ b.offset ∨ b.offset + b.size ≤ a.offset

/-- Every byte of the span is a byte of the block. -/
def Span.Inside (a : Span) (b : Block) : Prop :=
  b.offset ≤ a.offset ∧ a.offset + a.size ≤ b.stop

/-- One block divided into slots of one class. -/
structure Slab where
  /-- The class. -/
  cls : Nat
  /-- The block. -/
  block : Block
  /-- Which slots are held. -/
  pool : Pool.State
  deriving DecidableEq, Repr

/-- The held slots of a slab as spans, from `offset` on. -/
def spansFrom (offset size : Nat) : List Pool.Slot → List Span
  | [] => []
  | x :: rest => (if x.isLive then [⟨offset, size⟩] else []) ++ spansFrom (offset + size) size rest

namespace Slab

/-- The allocations in this slab. -/
def spans (sl : Slab) : List Span := spansFrom sl.block.offset (classSize sl.cls) sl.pool.slots

/-- A slab with every slot free. -/
def fresh (cfg : Config) (c : Nat) (b : Block) : Slab :=
  ⟨c, b, ⟨.plain, .replicate (cfg.slots c) (.free 0)⟩⟩

/-- Gives back the slot that starts at `offset`, if one is held there. -/
def free (sl : Slab) (offset : Nat) : Option Slab :=
  if sl.block.offset ≤ offset ∧ (offset - sl.block.offset) % classSize sl.cls = 0 then
    match Pool.release sl.pool ((offset - sl.block.offset) / classSize sl.cls) with
    | .ok pool => some { sl with pool }
    | .error _ => none
  else none

end Slab

/-- The heap's whole state. -/
structure State where
  /-- The configuration it was started with. -/
  config : Config
  /-- Page runs. -/
  tree : BlockTree.State
  /-- Slabs, the one most recently created or freed into first. -/
  slabs : List Slab
  /-- Allocations that are whole blocks. -/
  large : List Block

/-- Why a call was refused. -/
inductive Refusal where
  /-- The configuration is not `Valid`. -/
  | badConfig
  /-- The region is too small or too divided for the budgets. -/
  | budgetsDoNotFit
  /-- The alignment is not a power of two, or is more than the region's own. -/
  | badAlign
  /-- No room. -/
  | exhausted
  /-- No allocation starts at this offset. -/
  | notLive
  deriving DecidableEq, Repr

namespace State

/-- Every live allocation. -/
def live (s : State) : List Span :=
  s.slabs.flatMap Slab.spans ++ s.large.map fun b => ⟨b.offset, b.size⟩

/-- Number of slabs of class `c`. -/
def slabCount (s : State) (c : Nat) : Nat := s.slabs.countP (·.cls = c)

/-- Number of live allocations of class `c`. -/
def liveInClass (s : State) (c : Nat) : Nat :=
  ((s.slabs.filter (·.cls = c)).map fun sl => sl.pool.liveCount).sum

end State

/-- What every slab satisfies. -/
def Slab.Ok (cfg : Config) (sl : Slab) : Prop :=
  sl.cls < classCount ∧ sl.block.order = cfg.slabOrder sl.cls ∧ sl.pool.Invariant ∧
    sl.pool.kind = .plain ∧ sl.pool.capacity = cfg.slots sl.cls

/-- What every reachable state satisfies. -/
def State.Invariant (s : State) : Prop :=
  s.config.Valid ∧ s.tree.Invariant ∧ s.tree.config = s.config.region ∧
    s.tree.live.Perm (s.slabs.map (·.block) ++ s.large) ∧
    (∀ sl ∈ s.slabs, sl.Ok s.config) ∧
    ∀ c < classCount, s.config.reserved c ≤ s.slabCount c

/-- The empty heap: the reserved slabs are placed, and nothing is live. -/
def start (cfg : Config) : Except Refusal State :=
  if cfg.Valid then
    match BlockTree.place cfg.region cfg.reserve with
    | .error _ => .error .budgetsDoNotFit
    | .ok (placed, tree) => .ok ⟨cfg, tree, placed.map fun (d, b) => .fresh cfg d.tag b, []⟩
  else .error .badConfig

/-! ## Where a request goes -/

/-- `n` rounded up to a multiple of `a`. -/
def roundUp (n a : Nat) : Nat := (n + a - 1) / a * a

/-- The least `k` with `n ≤ 2 ^ k`. -/
def orderFor (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- What will serve a request. -/
inductive Route where
  /-- A slot of this class. -/
  | small (c : Nat)
  /-- A block of this order. -/
  | large (order : Nat)
  deriving DecidableEq, Repr

/-- Chooses the route. A size of 0 counts as 1. Rounding the size up to a
multiple of the alignment aligns every slot of the class it lands in. -/
def route (cfg : Config) (size align : Nat) : Except Refusal Route :=
  if align = 2 ^ Nat.log2 align ∧ Nat.log2 align ≤ cfg.alignOrder then
    let rounded := roundUp (max size 1) (max align smallStep)
    if rounded ≤ smallMax then .ok (.small (rounded / smallStep - 1))
    else .ok (.large (max cfg.region.minOrder (max (orderFor size) (Nat.log2 align))))
  else .error .badAlign

/-! ## Allocate and free -/

/-- Takes a slot from the first slab of class `c` that has one. -/
def takeSlot (c : Nat) : List Slab → Option (Span × List Slab)
  | [] => none
  | sl :: rest =>
    match (if sl.cls = c then Pool.take sl.pool else .error .exhausted) with
    | .ok (h, pool) =>
      some (⟨sl.block.offset + h.index * classSize c, classSize c⟩, { sl with pool } :: rest)
    | .error _ => (takeSlot c rest).map fun (span, slabs) => (span, sl :: slabs)

/-- Serves a request, or refuses it. -/
def alloc (s : State) (size align : Nat) : Except Refusal (Span × State) :=
  match route s.config size align with
  | .error r => .error r
  | .ok (.small c) =>
    match takeSlot c s.slabs with
    | some (span, slabs) => .ok (span, { s with slabs })
    | none =>
      match BlockTree.take s.tree (s.config.slabOrder c) with
      | .error _ => .error .exhausted
      | .ok (b, tree) =>
        match takeSlot c (.fresh s.config c b :: s.slabs) with
        | some (span, slabs) => .ok (span, { s with tree, slabs })
        | none => .error .exhausted
  | .ok (.large k) =>
    match BlockTree.take s.tree k with
    | .error _ => .error .exhausted
    | .ok (b, tree) => .ok (⟨b.offset, b.size⟩, { s with tree, large := b :: s.large })

/-- Frees the slot at `offset` in the slab that holds one there. Returns that
slab as it now is, and the others. -/
def freeSlot (offset : Nat) : List Slab → Option (Slab × List Slab)
  | [] => none
  | sl :: rest =>
    match sl.free offset with
    | some sl' => some (sl', rest)
    | none => (freeSlot offset rest).map fun (sl', others) => (sl', sl :: others)

/-- Frees the allocation that starts at `offset`. A slab left empty goes back
to the block tree, unless its class is down to its reserve. -/
def free (s : State) (offset : Nat) : Except Refusal State :=
  match freeSlot offset s.slabs with
  | some (sl, others) =>
    if sl.pool.liveCount = 0 ∧ s.config.reserved sl.cls < s.slabCount sl.cls then
      match BlockTree.release s.tree sl.block with
      | .ok tree => .ok { s with tree, slabs := others }
      | .error _ => .error .notLive
    else .ok { s with slabs := sl :: others }
  | none =>
    match s.large.find? (·.offset = offset) with
    | none => .error .notLive
    | some b =>
      match BlockTree.release s.tree b with
      | .ok tree => .ok { s with tree, large := s.large.erase b }
      | .error _ => .error .notLive

/-- Usable bytes of the allocation that starts at `offset`. -/
def usableSize (s : State) (offset : Nat) : Except Refusal Nat :=
  match s.live.find? (·.offset = offset) with
  | some span => .ok span.size
  | none => .error .notLive

/-! ## The core's interface -/

/-- A call. -/
inductive Request where
  /-- Allocate. -/
  | alloc (size align : Nat)
  /-- Free by offset alone. -/
  | free (offset : Nat)
  /-- Ask for the usable size. -/
  | usableSize (offset : Nat)
  deriving DecidableEq, Repr

/-- An answer. -/
inductive Reply where
  /-- The allocation. -/
  | allocated (span : Span)
  /-- A size in bytes. -/
  | size (bytes : Nat)
  /-- Done. -/
  | done
  /-- Refused. -/
  | refused (r : Refusal)
  deriving DecidableEq, Repr

/-- One call. -/
def exec (s : State) : Request → State × Reply
  | .alloc size align =>
    match alloc s size align with
    | .ok (span, s') => (s', .allocated span)
    | .error r => (s, .refused r)
  | .free offset =>
    match free s offset with
    | .ok s' => (s', .done)
    | .error r => (s, .refused r)
  | .usableSize offset =>
    match usableSize s offset with
    | .ok n => (s, .size n)
    | .error r => (s, .refused r)

end AllocCore.Heap

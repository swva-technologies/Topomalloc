-- SPDX-License-Identifier: MIT
/-!
# Slot pool: specification

A fixed number of equal slots inside memory the caller already owns. The state
says which slots are free; the bitmap with summary words that finds the lowest
free slot quickly belongs to the core, not to its specification.

A pool is one of two kinds:

* a `tagged` pool counts a generation for each slot, so the name of a slot can
  leave the process as a `Handle` and a stale one is refused. A slot whose
  generations run out is retired, never reused. The generations are a range chosen at
  start, so a pool that starts again without its old memory can use a range that no
  handle from before is in;
* a `plain` pool counts nothing and retires nothing. Its slots are named by
  index alone, and only inside the process, where the Rust face makes the name
  a non-`Copy` value. The region heap's slabs are plain pools.

A holder can give a slot of a tagged pool back in one step or in two. `releaseHandle`
frees it at once. `close` ends the handle but keeps the slot out of use, for as long as
something else, such as a device, may still work on what the slot stands for. `reuse` then
frees it.
-/

namespace Cada.Pool

/-- Most slots a pool may have: an index is 16 bits. -/
def maxCapacity : Nat := 2 ^ 16

/-- Number of generations a slot has: a generation is 48 bits. -/
def generations : Nat := 2 ^ 48

/-- Slots are searched for runs in groups of this many, the bits of a word. -/
def groupSize : Nat := 64

/-- Whether the pool counts generations. -/
inductive Kind where
  /-- No generations: slots are named only inside the process. -/
  | plain
  /-- Generations, up to and including `last`: handles may leave the process. -/
  | tagged (last : Nat)
  deriving DecidableEq, Repr

/-- The largest generation of a slot. -/
def Kind.last : Kind → Nat
  | plain => 0
  | tagged l => l

/-- One slot. A `plain` pool's generation stays 0. -/
inductive Slot where
  /-- Free; the next holder gets this generation. -/
  | free (generation : Nat)
  /-- Held under this generation. -/
  | live (generation : Nat)
  /-- Given back from this generation, but not to be handed out before `reuse`. -/
  | closed (generation : Nat)
  /-- Out of generations, never used again. -/
  | retired
  deriving DecidableEq, Repr

namespace Slot

/-- The slot can be taken. -/
def isFree : Slot → Bool
  | free _ => true
  | _ => false

/-- The slot is held. -/
def isLive : Slot → Bool
  | live _ => true
  | _ => false

/-- The slot waits for `reuse`. -/
def isClosed : Slot → Bool
  | closed _ => true
  | _ => false

/-- The slot is out of generations. -/
def isRetired : Slot → Bool
  | retired => true
  | _ => false

/-- The slot's generation is one the pool uses, and only a tagged pool closes or retires
slots. -/
def Ok (kind : Kind) : Slot → Prop
  | free g | live g => g ≤ kind.last
  | closed g => kind ≠ .plain ∧ g ≤ kind.last
  | retired => kind ≠ .plain

end Slot

/-- A slot's name as it may leave the process. -/
structure Handle where
  /-- Which slot. -/
  index : Nat
  /-- Which holder of it. -/
  generation : Nat
  deriving DecidableEq, Repr

/-- The handle fits its 16-bit and 48-bit fields. -/
def Handle.Fits (h : Handle) : Prop := h.index < maxCapacity ∧ h.generation < generations

/-- The 64-bit form of a handle: index in the low 16 bits. -/
def Handle.encode (h : Handle) : Nat := h.generation * maxCapacity + h.index

/-- Reads a 64-bit word as a handle. Every word is some handle; whether it names
a live slot is for the pool to say. -/
def Handle.decode (w : Nat) : Handle := ⟨w % maxCapacity, w / maxCapacity⟩

/-- The pool's whole state. -/
structure State where
  /-- Whether generations are counted. -/
  kind : Kind
  /-- The slots, by index. -/
  slots : List Slot
  deriving DecidableEq, Repr

/-- Why a call was refused. -/
inductive Refusal where
  /-- No slots, or more than an index can name; or no generations, or some too large. -/
  | badConfig
  /-- No slot is free. -/
  | exhausted
  /-- The slot is not held. -/
  | notLive
  /-- The handle is not the current name of a live slot. -/
  | stale
  /-- The pool is `plain`, so it has no handles. -/
  | untagged
  /-- A run has 1 slot up to `groupSize`. -/
  | badRun
  deriving DecidableEq, Repr

/-- A pool with every slot free. Its first holders get generation `first`. -/
def start (kind : Kind) (capacity : Nat) (first : Nat := 0) : Except Refusal State :=
  if (0 < capacity ∧ capacity ≤ maxCapacity) ∧ first ≤ kind.last ∧ kind.last < generations then
    .ok ⟨kind, .replicate capacity (.free first)⟩
  else .error .badConfig

namespace State

/-- Number of slots, fixed at start. -/
def capacity (s : State) : Nat := s.slots.length

/-- Number of free slots. -/
def freeCount (s : State) : Nat := s.slots.countP Slot.isFree

/-- Number of held slots. -/
def liveCount (s : State) : Nat := s.slots.countP Slot.isLive

/-- Number of closed slots. -/
def closedCount (s : State) : Nat := s.slots.countP Slot.isClosed

/-- Number of retired slots. -/
def retiredCount (s : State) : Nat := s.slots.countP Slot.isRetired

/-- Slot `i` is held. -/
def Live (s : State) (i : Nat) : Prop := ∃ g, s.slots[i]? = some (.live g)

/-- Slot `i` is held under exactly this handle. -/
def Holds (s : State) (h : Handle) : Prop := s.slots[h.index]? = some (.live h.generation)

/-- Slot `i` was closed under exactly this handle, and waits for `reuse`. -/
def Closed (s : State) (h : Handle) : Prop := s.slots[h.index]? = some (.closed h.generation)

/-- Slot `i` is out: held, or closed and not free again yet. -/
def Used (s : State) (i : Nat) : Prop := s.Live i ∨ ∃ g, s.slots[i]? = some (.closed g)

/-- What every reachable state satisfies. -/
def Invariant (s : State) : Prop :=
  0 < s.capacity ∧ s.capacity ≤ maxCapacity ∧ s.kind.last < generations ∧ ∀ x ∈ s.slots, x.Ok s.kind

end State

/-- What a slot becomes when its holder under generation `g` gives it back. -/
def Kind.next (kind : Kind) (g : Nat) : Slot :=
  match kind with
  | .plain => .free g
  | .tagged last => if g < last then .free (g + 1) else .retired

/-- Takes the free slot with the lowest index. -/
def take (s : State) : Except Refusal (Handle × State) :=
  match s.slots.findIdx? Slot.isFree with
  | none => .error .exhausted
  | some i =>
    match s.slots[i]? with
    | some (.free g) => .ok (⟨i, g⟩, { s with slots := s.slots.set i (.live g) })
    | _ => .error .exhausted

/-- Takes up to `n` slots, lowest first: as many as are free. -/
def takeUpTo (s : State) : Nat → List Handle × State
  | 0 => ([], s)
  | n + 1 =>
    match take s with
    | .error _ => ([], s)
    | .ok (h, s') => let r := takeUpTo s' n; (h :: r.1, r.2)

/-- Takes `min n free` slots in one call. It is refused only when some were
asked for and none is free. -/
def takeMany (s : State) (n : Nat) : Except Refusal (List Handle × State) :=
  if 0 < n ∧ s.freeCount = 0 then .error .exhausted else .ok (takeUpTo s n)

/-- Takes slot `i`, if it is free. -/
def takeAt (s : State) (i : Nat) : Except Refusal (Handle × State) :=
  match s.slots[i]? with
  | some (.free g) => .ok (⟨i, g⟩, { s with slots := s.slots.set i (.live g) })
  | _ => .error .exhausted

/-- Takes `n` slots from `i` on, as long as they are free. -/
def takeFrom (s : State) (i : Nat) : Nat → List Handle × State
  | 0 => ([], s)
  | n + 1 =>
    match takeAt s i with
    | .error _ => ([], s)
    | .ok (h, s') => let r := takeFrom s' (i + 1) n; (h :: r.1, r.2)

/-- The `n` slots from `i` on are free and in one group. -/
def State.FreeRun (s : State) (n i : Nat) : Prop :=
  i % groupSize + n ≤ groupSize ∧ ∀ t < n, (s.slots[i + t]?).any Slot.isFree = true

instance (s : State) (n i : Nat) : Decidable (s.FreeRun n i) :=
  inferInstanceAs (Decidable (_ ∧ ∀ t < n, _))

/-- Takes `n` slots with consecutive indices, the lowest that are free in one group. It
takes all of them or none. -/
def takeRun (s : State) (n : Nat) : Except Refusal (List Handle × State) :=
  if 0 < n ∧ n ≤ groupSize then
    match (List.range s.capacity).find? fun i => decide (s.FreeRun n i) with
    | none => .error .exhausted
    | some i => .ok (takeFrom s i n)
  else .error .badRun

/-- Gives slot `i` back. For the owner inside the process, which holds the slot
as a value rather than as a handle. -/
def release (s : State) (i : Nat) : Except Refusal State :=
  match s.slots[i]? with
  | some (.live g) => .ok { s with slots := s.slots.set i (s.kind.next g) }
  | _ => .error .notLive

/-- The slot a handle names, if the handle is current. -/
def resolve (s : State) (h : Handle) : Except Refusal Nat :=
  match s.kind with
  | .plain => .error .untagged
  | .tagged _ =>
    if s.slots[h.index]? = some (.live h.generation) then .ok h.index else .error .stale

/-- Gives back the slot a handle names, if the handle is current. -/
def releaseHandle (s : State) (h : Handle) : Except Refusal State :=
  match resolve s h with
  | .ok i => release s i
  | .error r => .error r

/-- Gives back each slot that these handles name, in turn. A handle that is not current is
passed over. The number is how many slots came back. -/
def releaseEach (s : State) : List Handle → Nat × State
  | [] => (0, s)
  | h :: hs =>
    match releaseHandle s h with
    | .error _ => releaseEach s hs
    | .ok s' => let r := releaseEach s' hs; (r.1 + 1, r.2)

/-- Ends a handle, if it is current, and keeps its slot out of use. -/
def close (s : State) (h : Handle) : Except Refusal State :=
  match resolve s h with
  | .ok i => .ok { s with slots := s.slots.set i (.closed h.generation) }
  | .error r => .error r

/-- Lets the slot that was closed under this handle be handed out again. -/
def reuse (s : State) (h : Handle) : Except Refusal State :=
  match s.kind with
  | .plain => .error .untagged
  | .tagged _ =>
    if s.slots[h.index]? = some (.closed h.generation) then
      .ok { s with slots := s.slots.set h.index (s.kind.next h.generation) }
    else .error .stale

/-- What a slot becomes when whoever holds it loses it. -/
def Slot.ended (kind : Kind) : Slot → Slot
  | .live g => kind.next g
  | x => x

/-- Gives back every held slot, whoever holds it. A closed slot stays closed. This is how a
pool starts again
over its own memory: the generations go on, so in a tagged pool a handle from
before stays refused. In a plain pool nothing tells an old name from a new one, so
its owner must first have forgotten every slot. -/
def releaseAll (s : State) : State := { s with slots := s.slots.map (Slot.ended s.kind) }

/-! ## The core's interface -/

/-- A call. -/
inductive Request where
  /-- Take one slot. -/
  | take
  /-- Take up to `n` slots. -/
  | takeMany (n : Nat)
  /-- Take `n` slots with consecutive indices. -/
  | takeRun (n : Nat)
  /-- Give a slot back by index. -/
  | release (index : Nat)
  /-- Which slot does this handle name? -/
  | resolve (h : Handle)
  /-- Give a slot back by handle. -/
  | releaseHandle (h : Handle)
  /-- Give back the slots that several handles name. -/
  | releaseMany (hs : List Handle)
  /-- End a handle, and keep its slot out of use. -/
  | close (h : Handle)
  /-- Let a closed slot be handed out again. -/
  | reuse (h : Handle)
  /-- Which is the first slot from here on that is held or closed? -/
  | nextUsed (start : Nat)
  /-- Give every held slot back. -/
  | releaseAll
  deriving DecidableEq, Repr

/-- An answer. -/
inductive Reply where
  /-- The slots taken. -/
  | taken (hs : List Handle)
  /-- The slot named. -/
  | slot (index : Nat)
  /-- A held slot. -/
  | held (h : Handle)
  /-- A closed slot. -/
  | closed (h : Handle)
  /-- There is no such slot. -/
  | none
  /-- How many slots came back. -/
  | released (n : Nat)
  /-- Done. -/
  | done
  /-- Refused. -/
  | refused (r : Refusal)
  deriving DecidableEq, Repr

/-- What `nextUsed` says of slot `i`, if it is held or closed. -/
def Slot.used (i : Nat) : Slot → Option Reply
  | .live g => some (.held ⟨i, g⟩)
  | .closed g => some (.closed ⟨i, g⟩)
  | _ => none

/-- The held or closed slot with the lowest index that is `i` or more. The number is how
many slots to look at. -/
def usedFrom (s : State) (i : Nat) : Nat → Reply
  | 0 => .none
  | n + 1 => ((s.slots[i]?).bind (Slot.used i)).getD (usedFrom s (i + 1) n)

/-- The first held or closed slot from `start` on. With this a caller finds every slot that
is out, also one whose holder forgot it. -/
def nextUsed (s : State) (start : Nat) : Reply := usedFrom s start (s.capacity - start)

/-- One call. -/
def exec (s : State) : Request → State × Reply
  | .take =>
    match take s with
    | .ok (h, s') => (s', .taken [h])
    | .error r => (s, .refused r)
  | .takeMany n =>
    match takeMany s n with
    | .ok (hs, s') => (s', .taken hs)
    | .error r => (s, .refused r)
  | .takeRun n =>
    match takeRun s n with
    | .ok (hs, s') => (s', .taken hs)
    | .error r => (s, .refused r)
  | .release i =>
    match release s i with
    | .ok s' => (s', .done)
    | .error r => (s, .refused r)
  | .resolve h =>
    match resolve s h with
    | .ok i => (s, .slot i)
    | .error r => (s, .refused r)
  | .releaseHandle h =>
    match releaseHandle s h with
    | .ok s' => (s', .done)
    | .error r => (s, .refused r)
  | .releaseMany hs => ((releaseEach s hs).2, .released (releaseEach s hs).1)
  | .close h =>
    match close s h with
    | .ok s' => (s', .done)
    | .error r => (s, .refused r)
  | .reuse h =>
    match reuse s h with
    | .ok s' => (s', .done)
    | .error r => (s, .refused r)
  | .nextUsed i => (s, nextUsed s i)
  | .releaseAll => (releaseAll s, .done)

/-- Any sequence of calls. -/
def run (s : State) (reqs : List Request) : State := reqs.foldl (fun s r => (exec s r).1) s

/-- Number of slots that one call gives back for the next holder. A closed slot comes back
with `reuse`. -/
def released (s : State) : Request → Nat
  | .releaseAll => s.liveCount
  | .releaseMany hs => (releaseEach s hs).1
  | .close _ => 0
  | r => if (exec s r).2 = .done then 1 else 0

/-- Number of slots given back in a run. -/
def releases (s : State) : List Request → Nat
  | [] => 0
  | r :: rest => released s r + releases (exec s r).1 rest

end Cada.Pool

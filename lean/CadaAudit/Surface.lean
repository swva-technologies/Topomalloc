-- SPDX-License-Identifier: MIT
import Cada

/-!
# What the allocator cores promise

Every promised theorem, restated in plain terms and discharged by the theorem
that proves it. Renaming, deleting or weakening one fails this module's build,
so this file is the one to review and the one to cite.

`Invariant` is defined in each specification. It holds at start and no call can
break it, so "for every state with the invariant" covers every state a caller
can reach.
-/

namespace CadaAudit

open Cada

/-! ## A. Block tree -/

section BlockTree
open Cada.BlockTree

variable {c : Config} {s s' : State}

-- The invariant holds at start and survives every call, valid or not.
example (h : start c = .ok s) : s.Invariant ∧ s.config = c ∧ s.live = [] := start_spec h
example (hs : s.Invariant) (req : Request) :
    (exec s req).1.Invariant ∧ (exec s req).1.config = s.config := exec_invariant hs req

-- Live blocks are pairwise disjoint, aligned to their size, and inside a root.
example (hs : s.Invariant) :
    s.live.Pairwise fun a b => a.offset + 2 ^ a.order ≤ b.offset ∨ b.offset + 2 ^ b.order ≤ a.offset :=
  live_pairwise hs
example (hs : s.Invariant) {b : Block} (hb : b ∈ s.live) :
    b.offset % 2 ^ b.order = 0 ∧
      (∃ r ∈ s.config.roots, r.offset ≤ b.offset ∧ b.offset + 2 ^ b.order ≤ r.offset + 2 ^ r.order) ∧
      s.minOrder ≤ b.order := live_geometry hs hb

-- Bytes are conserved in every state, so by every step.
example (hs : s.Invariant) : bytes s.live + bytes s.free = bytes s.config.roots :=
  bytes_conserved hs

-- What each accepted step does.
example (hs : s.Invariant) {b : Block} (h : commit s (.take b) = .ok s') :
    s'.live.Perm (b :: s.live) ∧ s.free.Perm (b :: s'.free) := (commit_spec hs h).2.2
example (hs : s.Invariant) {b : Block} (h : commit s (.release b) = .ok s') :
    s.live.Perm (b :: s'.live) ∧ s'.free.Perm (b :: s.free) := (commit_spec hs h).2.2
example (hs : s.Invariant) {b : Block} (h : commit s (.split b) = .ok s') :
    s.minOrder < b.order ∧ s'.live = s.live ∧
      ∃ rest, s.free.Perm (b :: rest) ∧ s'.free.Perm (b.lower :: b.upper :: rest) :=
  (commit_spec hs h).2.2
example (hs : s.Invariant) {p : Block} (h : commit s (.merge p) = .ok s') :
    s.minOrder < p.order ∧ s'.live = s.live ∧
      ∃ rest, s.free.Perm (p.lower :: p.upper :: rest) ∧ s'.free.Perm (p :: rest) :=
  (commit_spec hs h).2.2

-- Release is accepted exactly for live blocks.
example (hs : s.Invariant) (b : Block) : (∃ s', release s b = .ok s') ↔ b ∈ s.live :=
  release_accepts_iff hs b

-- Planning, aborting and every refusal leave the state unchanged.
example (req : Request) :
    (exec s req).1 = s ∨ ∃ step, req = .commit step ∧ (exec s req).2 = .done :=
  exec_unchanged s req

-- `take` succeeds exactly when a free aligned block of that order exists in some
-- root. `Available` speaks of bytes, so possible merges count.
example (b : Block) : s.Available b ↔
    b.offset % 2 ^ b.order = 0 ∧ (∃ r ∈ s.config.roots, b.Inside r) ∧ ∀ l ∈ s.live, b.Disjoint l :=
  Iff.rfl
example (hs : s.Invariant) (k : Nat) :
    (∃ b s', take s k = .ok (b, s')) ↔
      s.minOrder ≤ k ∧ ∃ b : Block, b.order = k ∧ s.Available b := take_ok_iff hs k
example (hs : s.Invariant) (k : Nat) (r : Refusal) :
    plan s k = .error r ↔
      (k < s.minOrder ∧ r = .badOrder) ∨
      (s.minOrder ≤ k ∧ (¬ ∃ b : Block, b.order = k ∧ s.Available b) ∧ r = .exhausted) :=
  plan_refuses_iff hs k r

-- Ties go to the lowest offset. A take or split uses the smallest free block
-- that is large enough; a merge works inside the lowest one that merging can make.
example (hs : s.Invariant) {k : Nat} {step : Step} (h : plan s k = .ok step) :
    match step with
    | .take b => b.order = k ∧ b ∈ s.free ∧ ∀ f ∈ s.free, f.order = k → b.offset ≤ f.offset
    | .split b => k < b.order ∧ b ∈ s.free ∧ ∀ f ∈ s.free, k ≤ f.order →
        b.order < f.order ∨ b.order = f.order ∧ b.offset ≤ f.offset
    | .merge p => ∃ r : Block, r.order = k ∧ s.Available r ∧ p.Inside r ∧
        ∀ b : Block, b.order = k → s.Available b → r.offset ≤ b.offset
    | .release _ => False := plan_lowest hs h

-- A step that `take` planned and the kernel accepted does not change what `take` will find.
example (hs : s.Invariant) {k : Nat} {step : Step} (hp : plan s k = .ok step)
    (hc : commit s step = .ok s') :
    match step with
    | .take b => take s k = .ok (b, s')
    | _ => take s' k = take s k := take_after hs hp hc

-- With no call that can fail, what `take` hands out was available.
example (hs : s.Invariant) {k : Nat} {b : Block} (h : take s k = .ok (b, s')) :
    s.minOrder ≤ k ∧ b.order = k ∧ s.Available b ∧ s'.Invariant ∧
      s'.config = s.config ∧ s'.live.Perm (b :: s.live) := by
  have := take_spec hs k
  rwa [h] at this

-- Whatever the kernel answers, one take asks for at most this many steps, a
-- number fixed by the configuration. A block taken is the only change to the live
-- blocks, and a take that ends without one changes none of them.
example {κ : Type} (call : κ → Step → κ × Bool) (x : κ) (hs : s.Invariant) (k : Nat) :
    let d := drive call k (s.config.stepBound k) x s
    d.trace.length ≤ max (s.config.maxOrder - k) (2 ^ (k - s.config.minOrder) - 1) + 1 ∧
      d.result ≠ .error .unfinished ∧
      (∀ b, d.result = .ok b → b.order = k ∧ d.state.live.Perm (b :: s.live)) ∧
      ∀ e, d.result = .error e → d.state.live = s.live :=
  drive_finishes call x hs k

-- For composing with a kernel model: a relation between tree and kernel that
-- every single call respects holds at the end of the loop, however it ends.
example {κ : Type} (call : κ → Step → κ × Bool) (R : State → κ → Prop)
    (accepted : ∀ {s s' x x' step}, s.Invariant → R s x → commit s step = .ok s' →
      call x step = (x', true) → R s' x')
    (refused : ∀ {s x x' step}, s.Invariant → R s x → call x step = (x', false) → R s x')
    (k fuel : Nat) {x : κ} (hs : s.Invariant) (h : R s x) :
    R (drive call k fuel x s).state (drive call k fuel x s).kernel :=
  drive_simulates call R accepted refused k hs h

-- `place` succeeds exactly when, for every order `k`, the demand of order at
-- least `k` fits in the roots of order at least `k` (and no demand is below the
-- smallest block).
example (hc : c.Valid) (demands : List Demand) :
    (∃ r, place c demands = .ok r) ↔
      (∀ d ∈ demands, c.minOrder ≤ d.order) ∧
      ∀ k, ((demands.filter (k ≤ ·.order)).map (2 ^ ·.order)).sum ≤
        bytes (c.roots.filter (k ≤ ·.order)) := place_ok_iff hc demands
example {demands : List Demand} {placed : List (Demand × Block)} (h : place c demands = .ok (placed, s)) :
    (placed.map (·.1)).Perm demands ∧ (∀ p ∈ placed, p.2.order = p.1.order) ∧
      s.Invariant ∧ s.config = c ∧ s.live.Perm (placed.map (·.2)) := place_spec h

-- So it refuses only what no arrangement at all could satisfy.
example (hc : c.Valid) {demands : List Demand} {blocks : List Block}
    (hmin : ∀ d ∈ demands, c.minOrder ≤ d.order)
    (ho : blocks.map (·.order) = demands.map (·.order)) (hd : blocks.Pairwise Block.Disjoint)
    (hi : ∀ b ∈ blocks, ∃ r ∈ c.roots, b.Inside r) : ∃ r, place c demands = .ok r :=
  place_optimal hc hmin ho hd hi

-- While running, `fits` says yes exactly when blocks of all the wanted orders could be
-- handed out together from what is free now, in any arrangement whatever.
example (hs : s.Invariant) (demands : List Demand) :
    fits s demands = .ok () ↔ (∀ d ∈ demands, s.minOrder ≤ d.order) ∧
      ∃ blocks : List Block, blocks.map (·.order) = demands.map (·.order) ∧
        blocks.Pairwise Block.Disjoint ∧ ∀ b ∈ blocks, s.Available b := fits_ok_iff hs demands

-- After a yes, take the demands largest first. Whatever the kernel answers, the
-- allocator refuses none of them: each gets its block and the others still fit, or
-- the kernel refused a step, and then nothing is lost and all that are left still fit.
example {κ : Type} (call : κ → Step → κ × Bool) (x : κ) (hs : s.Invariant) {d : Demand}
    {rest : List Demand} (hd : ∀ e ∈ rest, e.order ≤ d.order) (h : fits s (d :: rest) = .ok ()) :
    let r := drive call d.order (s.config.stepBound d.order) x s
    r.state.Invariant ∧
      ((∃ b, r.result = .ok b ∧ b.order = d.order ∧ r.state.live.Perm (b :: s.live) ∧
          fits r.state rest = .ok ()) ∨
        ∃ step, r.result = .error (.failed step) ∧ r.state.live = s.live ∧
          fits r.state (d :: rest) = .ok ()) := fits_drive call x hs hd h

-- So `fits` says yes exactly when taking them all, largest first, succeeds.
example (hs : s.Invariant) {ds : List Demand} (h : ds.Pairwise fun a b => b.order ≤ a.order) :
    (∃ x, takeAll s ds = .ok x) ↔ fits s ds = .ok () := takeAll_iff_fits hs h

-- The answer depends only on the roots and the live blocks, and not on the order of
-- the list.
example (hs : s.Invariant) (hs' : s'.Invariant) (hc : s'.config = s.config)
    (hl : s'.live.Perm s.live) (demands : List Demand) : fits s' demands = fits s demands :=
  fits_congr hs hs' hc hl demands
example {as bs : List Demand} (h : as.Perm bs) : fits s as = fits s bs := fits_perm h

-- For idle time: a merge that is named can be made, touches no live block and leaves one
-- divided block fewer. When none is named, no merge can be made.
example (hs : s.Invariant) {p : Block} (h : nextMerge s = some p) :
    ∃ s', commit s (.merge p) = .ok s' ∧ s'.Invariant ∧ s'.config = s.config ∧
      s'.live = s.live ∧ s'.nodes + 1 = s.nodes := nextMerge_step hs h
example (h : nextMerge s = none) (p : Block) : commit s (.merge p) = .error .notFree :=
  nextMerge_none h p

-- With everything given back and every merge made, the tree is as it started.
example (hs : s.Invariant) (hl : s.live = []) (h : nextMerge s = none) :
    start s.config = .ok s := nextMerge_restores hs hl h

-- `plan` merges the lowest region that is wholly free. `cheapest` names instead the block of
-- an order that can be made free with the fewest merges, and how many. The merges a block needs
-- are the blocks inside it that are divided. It refuses exactly when `plan` does.
example (hs : s.Invariant) {k n : Nat} {b : Block} (h : cheapest s k = .ok (b, n)) :
    s.minOrder ≤ k ∧ b.order = k ∧ s.Available b ∧ s.mergesAt b = n ∧
      ∀ c : Block, c.order = k → s.Available c → n ≤ s.mergesAt c := by
  have := cheapest_spec hs k
  rwa [h] at this
example (hs : s.Invariant) (k : Nat) (r : Refusal) :
    cheapest s k = .error r ↔ plan s k = .error r := cheapest_refuses_iff hs k r

-- Fewer merges are not possible: whatever steps are made, in any number and of any kind but a
-- release, there is no free block of that order or a larger one before as many merges.
example (hs : s.Invariant) {k n : Nat} {b : Block} (h : cheapest s k = .ok (b, n))
    {steps : List Step} (hr : ∀ step ∈ steps, step.isRelease = false)
    (hc : steps.foldlM commit s = .ok s') {f : Block} (hf : f ∈ s'.free) (hk : k ≤ f.order) :
    n ≤ merges steps := cheapest_least hs h hr hc hf hk

-- `stepAt` leads to one chosen block. There is a step exactly when no byte of the block is
-- live and the block is one the tree can have, and it can be made. It takes the block, or it
-- brings the block nearer: a merge is always one of those that the block needs.
example (hs : s.Invariant) (b : Block) :
    (∃ step, stepAt s b = .ok step) ↔ s.Available b ∧ s.minOrder ≤ b.order :=
  stepAt_isOk_iff hs b
example (hs : s.Invariant) {b : Block} {step : Step} (h : stepAt s b = .ok step) :
    ∃ s', commit s step = .ok s' ∧
      ((step = .take b ∧ s.mergesAt b = 0) ∨
        ((step.isMerge = true ∨ ∃ a, step = .split a) ∧ s'.live = s.live ∧
          s.mergesAt b = s'.mergesAt b + merges [step])) := by
  obtain ⟨s', h1, h2⟩ := stepAt_progress hs h
  exact ⟨s', h1, h2.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩

-- So the loop for the cheapest block, whatever the kernel answers, ends within the bound that
-- `take` has. It takes that block with exactly the merges named, or the kernel refused a step and
-- no live block changed.
example {κ : Type} (call : κ → Step → κ × Bool) (x : κ) (hs : s.Invariant) {k n : Nat}
    {b : Block} (h : cheapest s k = .ok (b, n)) :
    let d := driveAt call b (s.config.stepBound k) x s
    d.trace.length ≤ s.config.stepBound k ∧ merges d.trace ≤ n ∧
      match d.result with
      | .ok c => c = b ∧ d.state.live.Perm (b :: s.live) ∧ merges d.trace = n
      | .error (.failed step) => (∃ y y', call y step = (y', false)) ∧ d.state.live = s.live
      | .error _ => False := cheapest_drive call x hs h

-- It composes with a kernel model as `drive` does.
example {κ : Type} (call : κ → Step → κ × Bool) (R : State → κ → Prop)
    (accepted : ∀ {s s' x x' step}, s.Invariant → R s x → commit s step = .ok s' →
      call x step = (x', true) → R s' x')
    (refused : ∀ {s x x' step}, s.Invariant → R s x → call x step = (x', false) → R s x')
    (b : Block) (fuel : Nat) {x : κ} (hs : s.Invariant) (h : R s x) :
    R (driveAt call b fuel x s).state (driveAt call b fuel x s).kernel :=
  driveAt_simulates call R accepted refused b hs h

-- What dividing blocks costs a caller that keeps something for each block. Every block
-- there is, whole or divided, is in `blocks`: any two are nested or disjoint, and a
-- divided block has two more in it.
example (hs : s.Invariant) :
    s.blocks.Pairwise (fun a b => (b.Inside a ∧ b.order < a.order) ∨ a.Disjoint b) :=
  blocks_nested hs
example (hs : s.Invariant) {b : Block} (hb : b ∈ s.blocks) :
    b.Aligned ∧ (∃ r ∈ s.config.roots, b.Inside r) ∧ s.minOrder ≤ b.order :=
  blocks_geometry hs hb
example {b : Block} (h : b ∈ s.live ∨ b ∈ s.free) : b ∈ s.blocks := leaf_mem_blocks h
example (s : State) : s.blocks.length = 2 * s.nodes + s.roots.length := blocks_length s

-- At start no block is divided, and there is one for each root.
example {c : Config} (h : start c = .ok s) :
    s.nodes = 0 ∧ s.roots.length = c.roots.length := started_blocks h

-- A split adds exactly the two halves, a merge removes them, and nothing else changes
-- which blocks there are.
example {step : Step} (h : commit s step = .ok s') :
    match step with
    | .split b => s'.blocks.Perm (b.lower :: b.upper :: s.blocks)
    | .merge p => s.blocks.Perm (p.lower :: p.upper :: s'.blocks)
    | _ => s'.blocks = s.blocks := commit_blocks h
example (hs : s.Invariant) {step : Step} (h : commit s step = .ok s') :
    match step with
    | .split _ => s'.nodes = s.nodes + 1
    | .merge _ => s'.nodes + 1 = s.nodes
    | _ => s'.nodes = s.nodes := commit_nodes hs h

-- However a tree is used, no more blocks than this are ever divided at once.
example (hs : s.Invariant) :
    s.nodes ≤ (s.config.roots.map fun r => 2 ^ (r.order - s.config.minOrder) - 1).sum :=
  nodes_le hs

-- `splits` gives a number exactly when the free blocks, as they are and without a merge,
-- have the bytes at every order. With no merge left to make, that is whenever `fits`
-- says yes.
example (hs : s.Invariant) (ds : List Demand) :
    (∃ n, splits s ds = .ok n) ↔
      ∀ d ∈ ds, s.minOrder ≤ d.order ∧
        demandBytes d.order ds ≤ bytes (s.free.filter (d.order ≤ ·.order)) :=
  splits_isOk hs ds
example (hs : s.Invariant) (hm : nextMerge s = none) {ds : List Demand}
    (h : fits s ds = .ok ()) : ∃ n, splits s ds = .ok n := splits_of_merged hs hm h
example {as bs : List Demand} (h : as.Perm bs) : splits s as = splits s bs := splits_perm h

-- The number is exact. Take the demands in any order, whatever the kernel answers: no
-- step is a merge, and the splits made and the splits still needed always add up to it.
example {κ : Type} (call : κ → Step → κ × Bool) (x : κ) (hs : s.Invariant) {d : Demand}
    {rest : List Demand} {n : Nat} (h : splits s (d :: rest) = .ok n) :
    let r := drive call d.order (s.config.stepBound d.order) x s
    (∀ step ∈ r.trace, ∀ p, step ≠ .merge p) ∧ ∃ m, r.state.nodes + m = s.nodes + n ∧
      ((∃ b, r.result = .ok b ∧ b.order = d.order ∧ splits r.state rest = .ok m) ∨
        ∃ step, r.result = .error (.failed step) ∧ splits r.state (d :: rest) = .ok m) :=
  splits_drive call x hs h

-- A tree can be made again from its leaves, the blocks that are not divided. A list is
-- accepted exactly when its blocks are aligned, inside the roots, no smaller than the smallest
-- block, do not overlap, and cover the roots.
example (c : Config) (leaves : List Leaf) :
    (∃ s, fromBlocks c leaves = .ok s) ↔ c.Valid ∧
      (∀ l ∈ leaves, l.block.Aligned ∧ c.minOrder ≤ l.block.order ∧
        ∃ r ∈ c.roots, l.block.Inside r) ∧
      (leaves.map (·.block)).Pairwise Block.Disjoint ∧
      ∀ r ∈ c.roots, ∀ x, r.offset ≤ x → x < r.stop →
        ∃ l ∈ leaves, l.block.offset ≤ x ∧ x < l.block.stop := by
  rw [fromBlocks_accepts_iff]
  constructor
  · intro h
    refine ⟨h.valid, fun l hl => h.place _ (List.mem_map_of_mem hl), h.apart, fun r hr x h1 h2 => ?_⟩
    obtain ⟨b, hb, h3⟩ := h.cover r hr x h1 h2
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
    exact ⟨l, hl, h3⟩
  · intro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun b hb => ?_, h3, fun r hr x h5 h6 => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
      exact h2 l hl
    · obtain ⟨l, hl, h7⟩ := h4 r hr x h5 h6
      exact ⟨l.block, List.mem_map_of_mem hl, h7⟩

-- The new tree has exactly the listed blocks, the held ones live and the others free.
example {c : Config} {leaves : List Leaf} {s : State} (h : fromBlocks c leaves = .ok s) :
    s.Invariant ∧ s.config = c ∧
      s.live.Perm ((leaves.filter (·.held = true)).map (·.block)) ∧
      s.free.Perm ((leaves.filter (·.held = false)).map (·.block)) := fromBlocks_spec h

-- The leaves of a tree, in any order, give that tree back, because no two trees over the same
-- roots have the same leaves.
example (hs : s.Invariant) {leaves : List Leaf}
    (h : leaves.Perm (s.live.map (⟨·, true⟩) ++ s.free.map (⟨·, false⟩))) :
    fromBlocks s.config leaves = .ok s := fromBlocks_leaves hs h
example {t : State} (hs : s.Invariant) (ht : t.Invariant) (hc : s.config = t.config)
    (hl : s.live.Perm t.live) (hf : s.free.Perm t.free) : s = t := eq_of_leaves hs ht hc hl hf
end BlockTree

/-! ### The block tree that runs

A `Core.BlockTree.BlockTree` is the caller's memory with a proof that it holds a
block tree. Its `state` is what the specification makes of the words. -/

section BlockTreeCore
open Cada.Core.BlockTree

variable (p : Core.BlockTree.BlockTree)

-- Starting accepts exactly the valid configurations within the core's limits that
-- fit the memory, and starts what the specification does.
example (mn n len : UInt64) (s : Roots len) :
    (start mn n len s).read 0 = 0 ↔ (configIn s.mem mn n).Valid ∧
      Supported (configIn s.mem mn n) ∧ wordsOf (configIn s.mem mn n) ≤ len.toNat :=
  (start_eq mn n len s).1
example (mn n len : UInt64) (s : Roots len) (h : (start mn n len s).read 0 = 0) :
    ∃ p : Core.BlockTree.BlockTree, p.mem = start mn n len s ∧
      BlockTree.start (configIn s.mem mn n) = .ok p.state := (start_eq mn n len s).2 h

-- The limits: 65,536 roots, orders to 63, and 30 orders above the smallest block.
example (c : BlockTree.Config) : Supported c ↔
    c.roots.length ≤ 65536 ∧ ∀ r ∈ c.roots, r.order ≤ 63 ∧ r.order - c.minOrder ≤ 30 := Iff.rfl

-- Each compiled call changes the state as the specification does, and answers
-- what it answers, on every argument.
example (o : UInt64) :
    BlockTree.exec p.state (.plan o.toNat) = ((plan p o).state, (plan p o).planReply) := plan_eq p o
example (kind off ord : UInt64) :
    BlockTree.exec p.state (.commit (stepOf kind ⟨off.toNat, ord.toNat⟩)) =
      ((commit p kind off ord).state, (commit p kind off ord).commitReply) :=
  commit_eq p kind off ord
example (o : UInt64) :
    match (take p o).takeReply with
    | .ok b => BlockTree.take p.state o.toNat = .ok (b, (take p o).state)
    | .error r => BlockTree.take p.state o.toNat = .error r ∧ (take p o).state = p.state :=
  take_eq p o
example : BlockTree.exec p.state .planMerge = ((planMerge p).state, (planMerge p).planMergeReply) :=
  planMerge_eq p

-- The cheapest block, and the steps towards a chosen one. Neither changes the tree.
example (o : UInt64) : (cheapest p o).state = p.state ∧
    BlockTree.cheapest p.state o.toNat = (cheapest p o).cheapestReply := cheapest_eq p o
example (off ord : UInt64) : (stepAt p off ord).state = p.state ∧
    BlockTree.stepAt p.state ⟨off.toNat, ord.toNat⟩ = (stepAt p off ord).stepReply :=
  stepAt_eq p off ord

-- Admission: the caller gives the number of blocks it wants of each order, and the
-- answer is the specification's for every list with those numbers. The call only reads.
example (c : Wanted) (ds : List BlockTree.Demand) : Tallies c ds ↔
    (∀ d ∈ ds, d.order < 64) ∧
      ∀ k < 64, (c.mem.read k).toNat = (ds.filter fun d => d.order = k).length := Iff.rfl
example (c : Wanted) {ds : List BlockTree.Demand} (h : Tallies c ds) :
    BlockTree.fits p.state ds =
      if fitsAll p c = 0 then .ok () else .error (refusalOf (fitsAll p c).toNat) := fits_eq p c h

-- The same counts give the number of splits, and one more call the number of divided
-- blocks, and the most that this tree can ever have. All only read.
example (c : Wanted) {ds : List BlockTree.Demand} (h : Tallies c ds) :
    BlockTree.splits p.state ds =
      if (splitsAll p c).toNat < 2 ^ 63 then .ok (splitsAll p c).toNat
      else .error (refusalOf ((splitsAll p c).toNat - 2 ^ 63)) := splits_eq p c h
example : (dividedAll p).toNat = p.state.nodes := divided_eq p
example : (mostDividedAll p).toNat =
    (p.state.config.roots.map fun r => 2 ^ (r.order - p.state.config.minOrder) - 1).sum :=
  mostDivided_eq p

-- Every step has a number, and no other number is accepted as another step.
example (b : Block) : stepOf 0 b = .take b ∧ stepOf 1 b = .split b ∧
    stepOf 2 b = .merge b ∧ stepOf 3 b = .release b := by simp [stepOf]

-- Every step that the specification accepts is one that the compiled `commit` can be given.
example {s t : BlockTree.State} (hs : s.Invariant) {step : BlockTree.Step}
    (h : BlockTree.commit s step = .ok t) :
    ∃ c : Call, (BlockTree.exec s c.request).1 = t := commit_is_call hs h

-- Any sequence of plans and commits leaves the state the specification's would.
example (cs : List Call) : (cs.foldl Call.run p).state =
    cs.foldl (fun s c => (BlockTree.exec s c.request).1) p.state := run_eq cs p

-- Boot-time placement: on a fresh tree the core places the demands exactly when the
-- specification does, leaves the same state, and writes each block's offset beside its
-- demand. The demands are in any order.
example (len a n : UInt64) (s : Tail len) {c : BlockTree.Config}
    (hp : BlockTree.start c = .ok s.tree.state) (hf : fitsAt len a n s) :
    let ds := demandsAt s.tree.mem a.toNat n.toNat
    let q := place len a n s
    (q.mem.read 0 = 0 ∧ ∃ placed, BlockTree.place c ds = .ok (placed, q.state) ∧
        ∀ x ∈ placed, (q.mem.read (a.toNat + 2 * x.1.tag + 1)).toNat = x.2.offset) ∨
      (q.mem.read 0 ≠ 0 ∧ ∃ r, BlockTree.place c ds = .error r) := place_eq len a n s hp hf

-- A leaf is two words: its offset, and twice its order, plus 1 if it is held.
example (n : UInt64) (c : Leaves n) : listed c.mem n.toNat =
    (List.range n.toNat).map fun i =>
      ⟨⟨(c.mem.read (2 * i)).toNat, (c.mem.read (2 * i + 1)).toNat / 2⟩,
        (c.mem.read (2 * i + 1)).toNat % 2 = 1⟩ := rfl

-- Making a tree again from its leaves: on a fresh tree the core accepts the lists the
-- specification does and leaves the same state, and a refusal has the same reason.
example (n : UInt64) (c : Leaves n) {cfg : BlockTree.Config}
    (hp : BlockTree.start cfg = .ok p.state) :
    match BlockTree.fromBlocks cfg (listed c.mem n.toNat) with
    | .ok s => (rebuildAll n c p).mem.read 0 = 0 ∧ (rebuildAll n c p).state = s
    | .error .gap => (rebuildAll n c p).mem.read 0 = 7
    | .error _ => (rebuildAll n c p).mem.read 0 = 4 := by
  have h := rebuild_eq n c p hp
  unfold Rebuilt at h
  split at h <;> simp_all

-- So the leaves of any tree that can be reached give the compiled core that tree back.
example (n : UInt64) (c : Leaves n) {s : BlockTree.State} (hs : s.Invariant)
    (hp : BlockTree.start s.config = .ok p.state)
    (hl : (listed c.mem n.toNat).Perm s.leaves) :
    (rebuildAll n c p).mem.read 0 = 0 ∧ (rebuildAll n c p).state = s :=
  rebuild_restores n c p hs hp hl

end BlockTreeCore

/-! ## B. Pool -/

section Pool
open Cada.Pool

variable {s s' : State}

-- The invariant holds at start and survives every call.
example {kind : Kind} {n f : Nat} (h : start kind n f = .ok s) :
    s.Invariant ∧ s.kind = kind ∧ s.capacity = n ∧ s.freeCount = n := start_spec h
example (hs : s.Invariant) (req : Request) : (exec s req).1.Invariant := (exec_step s req).2 hs

-- A live slot is never handed out: the slot taken was not held, is held now, and
-- no other slot changed.
example {h : Handle} (e : take s = .ok (h, s')) :
    ¬ s.Live h.index ∧ s'.Holds h ∧ ∀ j, j ≠ h.index → s'.slots[j]? = s.slots[j]? :=
  take_exclusive e

-- A batch is distinct slots, none held before, as many as asked for or as were
-- free, whichever is less.
example (n : Nat) :
    (takeUpTo s n).1.length = min n s.freeCount ∧
    (takeUpTo s n).1.Pairwise (fun a b => a.index ≠ b.index) ∧
    (∀ h ∈ (takeUpTo s n).1, ¬ s.Live h.index ∧ (takeUpTo s n).2.Holds h) ∧
    ∀ j, (∀ h ∈ (takeUpTo s n).1, h.index ≠ j) → (takeUpTo s n).2.slots[j]? = s.slots[j]? :=
  takeUpTo_spec n s

-- A run is `n` slots side by side, in one group of 64: all of them or none. They were
-- free, are held now under the handles returned, and no other slot changed. No run starts
-- lower.
example (n i : Nat) : s.FreeRun n i ↔
    i % 64 + n ≤ 64 ∧ ∀ t < n, (s.slots[i + t]?).any Slot.isFree = true := Iff.rfl
example {n : Nat} {hs : List Handle} (e : takeRun s n = .ok (hs, s')) :
    ∃ i, hs.map (·.index) = List.range' i n ∧ i % 64 + n ≤ 64 ∧
      (∀ h ∈ hs, ¬ s.Live h.index ∧ s'.Holds h) ∧
      (∀ j, j < i ∨ i + n ≤ j → s'.slots[j]? = s.slots[j]?) ∧ ∀ j < i, ¬ s.FreeRun n j :=
  takeRun_spec e

-- It is refused exactly when no run may have `n` slots, or no group has such a run.
example (n : Nat) (r : Refusal) : takeRun s n = .error r ↔
    (¬ (0 < n ∧ n ≤ 64) ∧ r = .badRun) ∨
      ((0 < n ∧ n ≤ 64) ∧ (∀ i, ¬ s.FreeRun n i) ∧ r = .exhausted) := takeRun_refuses_iff s n r

-- Free, live, closed and retired slots add up to the capacity. In a pool on which `close`
-- was never called no slot is closed, so the other three do.
example : s.freeCount + s.liveCount + s.closedCount + s.retiredCount = s.capacity :=
  counts_conserved s
example {kind : Kind} {n f : Nat} (h : start kind n f = .ok s) (reqs : List Request)
    (hn : ∀ x, .close x ∉ reqs) :
    (run s reqs).freeCount + (run s reqs).liveCount + (run s reqs).retiredCount = n :=
  counts_without_close h reqs hn

-- `take` refuses exactly when no slot is free.
example (r : Refusal) : take s = .error r ↔ s.freeCount = 0 ∧ r = .exhausted := take_refuses_iff s r
example (n : Nat) (r : Refusal) :
    takeMany s n = .error r ↔ 0 < n ∧ s.freeCount = 0 ∧ r = .exhausted := takeMany_refuses_iff s n r

-- Release is accepted exactly for held slots.
example (i : Nat) : (∃ s', release s i = .ok s') ↔ s.Live i := release_accepts_iff s i

-- Once its slot is given back, a handle is refused for ever, whatever calls
-- follow, and the pool never issues it again.
example {h : Handle} {l : Nat} (hk : s.kind = .tagged l) (hh : s.Holds h) (e : release s h.index = .ok s')
    (reqs : List Request) :
    resolve (run s' reqs) h = .error .stale ∧ releaseHandle (run s' reqs) h = .error .stale :=
  stale_refused hk hh e reqs
example {s₁ s₂ : State} {h h' : Handle} {l : Nat} (hk : s.kind = .tagged l) (e : take s = .ok (h, s₁))
    (reqs : List Request) (e' : take (run s₁ reqs) = .ok (h', s₂)) : h ≠ h' :=
  handles_never_repeat hk e reqs e'

-- Giving back several slots in one call does what giving back each by its handle does, one
-- call at a time, and answers how many of those calls would be accepted.
example (hs : List Handle) : (releaseEach s hs).2 = run s (hs.map .releaseHandle) ∧
    (releaseEach s hs).1 = releases s (hs.map .releaseHandle) := releaseEach_eq hs s

-- Giving everything back leaves no slot held and touches none that was not. It ends
-- every handle issued before, for ever, which is how a pool starts again safely.
example : (releaseAll s).kind = s.kind ∧ (releaseAll s).capacity = s.capacity ∧
    (releaseAll s).liveCount = 0 ∧
    (releaseAll s).freeCount + (releaseAll s).closedCount + (releaseAll s).retiredCount =
      s.capacity ∧
    ∀ i, ¬ s.Live i → (releaseAll s).slots[i]? = s.slots[i]? := releaseAll_spec s
example {s₁ : State} {h : Handle} {l : Nat} (hk : s.kind = .tagged l) (e : take s = .ok (h, s₁))
    (before after : List Request) :
    resolve (run (releaseAll (run s₁ before)) after) h = .error .stale ∧
      releaseHandle (run (releaseAll (run s₁ before)) after) h = .error .stale :=
  releaseAll_refuses hk e before after

-- A slot can be given back in two steps. `close` is accepted exactly for a held slot's
-- handle, and `reuse` exactly for the handle that a slot was closed under. Each changes that
-- slot only, and the two together do what giving it back in one step does.
example (h : Handle) : (∃ s', close s h = .ok s') ↔ (∃ l, s.kind = .tagged l) ∧ s.Holds h :=
  close_accepts_iff s h
example (h : Handle) : (∃ s', reuse s h = .ok s') ↔ (∃ l, s.kind = .tagged l) ∧ s.Closed h :=
  reuse_accepts_iff s h
example {h : Handle} (e : close s h = .ok s') :
    s.Holds h ∧ s'.Closed h ∧ ∀ j, j ≠ h.index → s'.slots[j]? = s.slots[j]? := close_exact e
example {h : Handle} (e : reuse s h = .ok s') :
    s'.slots[h.index]? = some (s.kind.next h.generation) ∧
      ∀ j, j ≠ h.index → s'.slots[j]? = s.slots[j]? := reuse_exact e
example {s₁ s₂ : State} {h : Handle} (e : close s h = .ok s₁) (e' : reuse s₁ h = .ok s₂) :
    releaseHandle s h = .ok s₂ := close_reuse e e'

-- A closed slot stays closed and is never handed out, whatever other calls are made, until
-- `reuse` is given its handle. That handle is refused for ever, and `reuse` takes it once.
example {h : Handle} (reqs : List Request) (hc : s.Closed h) (hn : .reuse h ∉ reqs) :
    (run s reqs).Closed h := closed_stays reqs s hc hn
example {h h' : Handle} (hc : s.Closed h) (reqs : List Request) (hn : .reuse h ∉ reqs)
    (e : take (run s reqs) = .ok (h', s')) : h'.index ≠ h.index := closed_not_taken hc reqs hn e
example {h : Handle} {l : Nat} (hk : s.kind = .tagged l) (hc : s.Closed h) (reqs : List Request) :
    resolve (run s reqs) h = .error .stale ∧ releaseHandle (run s reqs) h = .error .stale ∧
      close (run s reqs) h = .error .stale := closed_refuses hk hc reqs
example {h : Handle} {l : Nat} (hk : s.kind = .tagged l)
    (e : reuse s h = .ok s' ∨ releaseHandle s h = .ok s') (reqs : List Request) :
    reuse (run s' reqs) h = .error .stale := reuse_refused hk e reqs

-- `nextUsed` finds the first slot from `i` on that is held or closed, with its handle.
example (i : Nat) : s.Used i ↔ (∃ g, s.slots[i]? = some (.live g)) ∨
    ∃ g, s.slots[i]? = some (.closed g) := Iff.rfl
example (i : Nat) :
    match nextUsed s i with
    | .held h => i ≤ h.index ∧ s.Holds h ∧ ∀ j, i ≤ j → j < h.index → ¬ s.Used j
    | .closed h => i ≤ h.index ∧ s.Closed h ∧ ∀ j, i ≤ j → j < h.index → ¬ s.Used j
    | .none => ∀ j, i ≤ j → ¬ s.Used j
    | _ => False := nextUsed_spec s i

-- A pool starts with a range of generations, `f` to `l`. Whatever calls are made, a slot is
-- held only under one of these, and a handle with any other is refused.
example {l n f : Nat} (h : start (.tagged l) n f = .ok s) (reqs : List Request) {x : Handle}
    (hx : (run s reqs).Holds x) : f ≤ x.generation ∧ x.generation ≤ l := held_in_range h reqs hx
example {l n f : Nat} (h : start (.tagged l) n f = .ok s) (reqs : List Request) {x : Handle}
    (hx : x.generation < f ∨ l < x.generation) :
    resolve (run s reqs) x = .error .stale ∧ releaseHandle (run s reqs) x = .error .stale :=
  out_of_range_refused h reqs hx

-- So two pools with ranges that do not meet refuse each other's handles, whatever is done
-- with either. A pool that starts again after losing its memory needs only a new range.
example {l l' n n' f f' : Nat} {s₁ : State} {x : Handle}
    (h : start (.tagged l) n f = .ok s) (h' : start (.tagged l') n' f' = .ok s')
    (hl : l < f' ∨ l' < f) (reqs : List Request) (e : take (run s reqs) = .ok (x, s₁))
    (reqs' : List Request) :
    resolve (run s' reqs') x = .error .stale ∧ releaseHandle (run s' reqs') x = .error .stale :=
  earlier_life_refused h h' hl reqs e reqs'

-- A slot is out of service only after as many releases as there are generations in the
-- range, 2^48 for the whole range, and never in a plain pool.
example {l n f : Nat} (h : start (.tagged l) n f = .ok s) (reqs : List Request)
    (hr : releases s reqs < l + 1 - f) : (run s reqs).retiredCount = 0 :=
  no_retirement_before h reqs hr
example {n : Nat} (h : start (.tagged (2 ^ 48 - 1)) n = .ok s) (reqs : List Request)
    (hr : releases s reqs < 2 ^ 48) : (run s reqs).retiredCount = 0 :=
  no_retirement_before h reqs hr
example (hs : s.Invariant) (hk : s.kind = .plain) : s.retiredCount = 0 := plain_never_retires hs hk

-- What each call does to the number of held and of closed slots follows from its answer.
-- Whatever is not in this list changes nothing.
example (req : Request) :
    match req, (exec s req).2 with
    | .take, .taken hs | .takeMany _, .taken hs | .takeRun _, .taken hs =>
      (exec s req).1.liveCount = s.liveCount + hs.length ∧
        (exec s req).1.closedCount = s.closedCount
    | .release _, .done | .releaseHandle _, .done =>
      (exec s req).1.liveCount + 1 = s.liveCount ∧ (exec s req).1.closedCount = s.closedCount
    | .releaseMany _, .released n =>
      (exec s req).1.liveCount + n = s.liveCount ∧ (exec s req).1.closedCount = s.closedCount
    | .close _, .done =>
      (exec s req).1.liveCount + 1 = s.liveCount ∧ (exec s req).1.closedCount = s.closedCount + 1
    | .reuse _, .done =>
      (exec s req).1.liveCount = s.liveCount ∧ (exec s req).1.closedCount + 1 = s.closedCount
    | .releaseAll, .done =>
      (exec s req).1.liveCount = 0 ∧ (exec s req).1.closedCount = s.closedCount
    | _, _ => (exec s req).1 = s := exec_counts s req

-- With fewer releases than a slot has generations, a slot is free, held or closed. So `take`
-- succeeds as long as held and closed slots do not fill the pool.
example {kind : Kind} {n f : Nat} (h : start kind n f = .ok s) (reqs : List Request)
    (hr : releases s reqs < kind.last + 1 - f) :
    (run s reqs).freeCount + (run s reqs).liveCount + (run s reqs).closedCount = n :=
  freeCount_before h reqs hr
example {kind : Kind} {n f : Nat} (h : start kind n f = .ok s) (reqs : List Request)
    (hr : releases s reqs < kind.last + 1 - f)
    (hn : (run s reqs).liveCount + (run s reqs).closedCount < n) :
    ∃ x, take (run s reqs) = .ok x := take_succeeds h reqs hr hn

-- A pool can have a name, and a ticket is a handle under a name. A ticket with another name is
-- refused whatever was done before and whatever is asked with it, and nothing changes. So of
-- two pools with different names at least one refuses any given ticket.
example (s : Named) (reqs : List NamedRequest) (a : Access) {t : Ticket} (h : t.name ≠ s.name) :
    (s.run reqs).exec (.present a t) = (s.run reqs, .refused .stale) :=
  Named.other_name_refused s reqs a h
example (s s' : Named) (hn : s.name ≠ s'.name) (reqs reqs' : List NamedRequest) (a a' : Access)
    (t : Ticket) :
    (s.run reqs).exec (.present a t) = (s.run reqs, .refused .stale) ∨
      (s'.run reqs').exec (.present a' t) = (s'.run reqs', .refused .stale) :=
  Named.accepted_by_one s s' hn reqs reqs' a a' t

-- A ticket is accepted exactly when it has the pool's name and its handle's slot is held under
-- that handle. One that was given back is refused for ever.
example (s : Named) (t : Ticket) (i : Nat) :
    (s.exec (.present .resolve t)).2 = .slot i ↔
      t.name = s.name ∧ (∃ l, s.pool.kind = .tagged l) ∧ s.pool.Holds t.handle ∧
        i = t.handle.index := Named.resolves_iff s t i
example {s : Named} {t : Ticket} {l : Nat} (hk : s.pool.kind = .tagged l) (hn : t.name = s.name)
    (hh : s.pool.Holds t.handle) (reqs : List NamedRequest) :
    ((((s.exec (.present .release t)).1).run reqs).exec (.present .resolve t)).2 =
      .refused .stale := Named.released_refused hk hn hh reqs

-- In all else a pool with a name is the same pool without one, so what is said above holds.
example (s : Named) (reqs : List NamedRequest) :
    (s.run reqs).pool = Pool.run s.pool (reqs.filterMap (NamedRequest.reaching s.name)) :=
  Named.run_pool reqs s

-- A handle is one 64-bit word.
example {h : Handle} (hi : h.index < 2 ^ 16) (hg : h.generation < 2 ^ 48) :
    h.encode < 2 ^ 64 ∧ Handle.decode h.encode = h := ⟨encode_lt ⟨hi, hg⟩, decode_encode ⟨hi, hg⟩⟩

-- A refusal changes nothing.
example {req : Request} {r : Refusal} (h : (exec s req).2 = .refused r) : (exec s req).1 = s :=
  exec_refused h

end Pool

/-! ### The pool that runs

A `Core.Pool.Pool` is the caller's memory with a proof that it holds a pool. Its
`state` is what the specification makes of the words. -/

section PoolCore
open Cada.Core.Pool

variable (p : Core.Pool.Pool)

-- Starting works over any memory that is large enough, for exactly these shapes.
example (c b : UInt64) :
    poolWords c b ≠ 0 ↔ (0 < c.toNat ∧ c.toNat ≤ 2 ^ 16) ∧ 0 < b.toNat ∧ b.toNat ≤ c.toNat :=
  poolWords_valid c b
example (c b : UInt64) (h : poolWords c b ≠ 0) :
    (poolWords c b).toNat = 22 + c.toNat + (c.toNat + 63) / 64 + b.toNat := toNat_poolWords h
example (c b f l n : UInt64) (s : Storage c b f l) :
    Pool.start (.tagged l.toNat) c.toNat f.toNat = .ok (start c b f l n s).state ∧
      (start c b f l n s).limit = b.toNat ∧ (start c b f l n s).name = n.toNat :=
  start_eq c b f l n s

-- Each compiled call changes the state as the specification does, and answers
-- what it answers, on every argument.
example : Pool.exec p.state .take = ((take p).state, (take p).takeReply) := take_eq p
example (n : UInt64) : Pool.exec p.state (.takeMany (min n.toNat p.limit)) =
    ((takeMany p n).state, (takeMany p n).takeManyReply) := takeMany_eq p n
example (n : UInt64) : Pool.exec p.state (.takeRun (if n.toNat ≤ p.limit then n.toNat else 0)) =
    ((takeRun p n).state, (takeRun p n).takeRunReply) := takeRun_eq p n
example (h : UInt64) : Pool.exec p.state (.resolve (.decode h.toNat)) =
    ((resolve p h).state, (resolve p h).resolveReply) := resolve_eq p h
example (h : UInt64) : Pool.exec p.state (.releaseHandle (.decode h.toNat)) =
    ((releaseHandle p h).state, (releaseHandle p h).releaseHandleReply) := releaseHandle_eq p h
example (n : UInt64) : Pool.exec p.state (.releaseMany (p.written (min n.toNat p.limit))) =
    ((releaseMany p n).state, (releaseMany p n).releaseManyReply) := releaseMany_eq p n
example (h : UInt64) : Pool.exec p.state (.close (.decode h.toNat)) =
    ((close p h).state, (close p h).closeReply) := close_eq p h
example (h : UInt64) : Pool.exec p.state (.reuse (.decode h.toNat)) =
    ((reuse p h).state, (reuse p h).reuseReply) := reuse_eq p h
example (i : UInt64) : Pool.exec p.state (.nextUsed i.toNat) =
    ((nextUsed p i).state, (nextUsed p i).nextUsedReply) := nextUsed_eq p i

-- The compiled `nextUsed` skips groups of 64 slots, and still finds the first slot from `i`
-- on that is held or closed, or says that there is none, for every pool and every `i`.
example (i : UInt64) : (nextUsed p i).state = p.state ∧
    match (nextUsed p i).nextUsedReply with
    | .held h => i.toNat ≤ h.index ∧ p.state.Holds h ∧
        ∀ j, i.toNat ≤ j → j < h.index → ¬ p.state.Used j
    | .closed h => i.toNat ≤ h.index ∧ p.state.Closed h ∧
        ∀ j, i.toNat ≤ j → j < h.index → ¬ p.state.Used j
    | .none => ∀ j, i.toNat ≤ j → ¬ p.state.Used j
    | _ => False := nextUsed_first p i
example : Pool.exec p.state .releaseAll = ((releaseAll p).state, (releaseAll p).releaseAllReply) :=
  releaseAll_eq p

-- The caller writes the handles for `releaseMany` itself, and that disturbs nothing: the
-- slots that come back are those of the handles it wrote, up to the batch limit.
example (hs : List UInt64) :
    Pool.exec p.state (.releaseMany ((hs.take p.limit).map fun h => .decode h.toNat)) =
      let q := releaseMany (p.write 0 hs) (UInt64.ofNat (min hs.length p.limit))
      (q.state, q.releaseManyReply) := write_releaseMany_eq p hs

-- So does any sequence of them.
example (cs : List Call) :
    (cs.foldl Call.run p).state = Pool.run p.state (cs.map (Call.request p.limit)) := run_eq cs p

-- For one: a handle given back is refused for ever.
example (h : UInt64) (hh : p.state.Holds (.decode h.toNat)) (cs : List Call) :
    (resolve (cs.foldl Call.run (releaseHandle p h)) h).resolveReply = .refused .stale :=
  released_handle_stale p h hh cs

-- So is a handle that was closed, and its slot is not taken before `reuse` gets that handle.
example (h : UInt64) (hh : p.state.Holds (.decode h.toNat)) (cs : List Call) :
    let q := cs.foldl Call.run (close p h)
    (resolve q h).resolveReply = .refused .stale ∧
      (.reuse (.decode h.toNat) ∉ cs.map (Call.request p.limit) →
        ∀ x, Pool.take q.state = .ok x → x.1.index ≠ h.toNat % 65536) :=
  closed_handle_stale p h hh cs

-- And giving everything back ends each handle issued before it.
example {h : UInt64} {s : Pool.State} (e : Pool.take p.state = .ok (.decode h.toNat, s))
    (before after : List Call) :
    let q := before.foldl Call.run (take p)
    (resolve (after.foldl Call.run (releaseAll q)) h).resolveReply = .refused .stale :=
  releaseAll_handle_stale p e before after

-- And a pool refuses for ever each handle with a generation outside its range.
example (c b f l n : UInt64) (s : Storage c b f l) {h : UInt64}
    (hh : h.toNat / 65536 < f.toNat ∨ l.toNat < h.toNat / 65536) (cs : List Call) :
    (resolve (cs.foldl Call.run (start c b f l n s)) h).resolveReply = .refused .stale :=
  out_of_range_stale c b f l n s hh cs

-- A pool also has a name, a word fixed at start. A call that takes a ticket, which is a name
-- and a handle, does what the specification says, and so does any sequence of calls with
-- tickets and without.
example (c : NamedCall) :
    p.named.exec (c.request p.limit) = ((c.run p).named, c.reply (c.run p)) := named_call_eq p c
example (cs : List NamedCall) :
    (cs.foldl NamedCall.run p).named = p.named.run (cs.map (NamedCall.request p.limit)) :=
  named_run_eq cs p
example : p.named = ⟨p.name, p.state⟩ := rfl

-- A ticket with a name that is not the pool's is refused for ever, whatever is asked with it,
-- and no slot changes.
example (c b f l n : UInt64) (s : Storage c b f l) (cs : List NamedCall) (a : Pool.Access)
    {name : UInt64} (hn : name ≠ n) (h : UInt64) :
    let q := cs.foldl NamedCall.run (start c b f l n s)
    let r := (NamedCall.present a name h).run q
    (NamedCall.present a name h).reply r = .refused .stale ∧ r.state = q.state :=
  other_name_stale c b f l n s cs a hn h

-- Each call changes the number of held and of closed slots by what it answers.
example (c : NamedCall) :
    match (c.request p.limit).reaching p.name with
    | some req => Pool.Counted p.state (c.run p).state req (c.reply (c.run p))
    | none => (c.run p).state = p.state := call_counts p c

-- A pool with more slots than are ever held or closed at once never refuses a `take`, as
-- long as there were fewer releases than a slot has generations.
example (c b f l n : UInt64) (s : Storage c b f l) (cs : List NamedCall)
    (hr : Pool.releases (start c b f l n s).state
      ((cs.map (NamedCall.request b.toNat)).filterMap (Pool.NamedRequest.reaching n.toNat)) <
      l.toNat + 1 - f.toNat)
    (hn : (cs.foldl NamedCall.run (start c b f l n s)).state.liveCount +
      (cs.foldl NamedCall.run (start c b f l n s)).state.closedCount < c.toNat) :
    ∃ h, (take (cs.foldl NamedCall.run (start c b f l n s))).takeReply = .taken [h] :=
  take_never_refuses c b f l n s cs hr hn

end PoolCore

/-! ## C. Region heap -/

section Heap
open Cada.Heap

variable {s s' : State}

-- The invariant holds at start and survives every call.
example {cfg : Config} (h : start cfg = .ok s) : s.Invariant ∧ s.config = cfg ∧ s.live = [] :=
  start_spec h
example (hs : s.Invariant) (req : Request) :
    (exec s req).1.Invariant ∧ (exec s req).1.config = s.config := exec_invariant hs req

-- Start succeeds exactly when the reserved slabs fit the region.
example {cfg : Config} (hv : cfg.Valid) :
    (∃ s, start cfg = .ok s) ↔
      ∀ k, BlockTree.demandBytes k cfg.reserve ≤ cfg.region.rootBytes k := start_ok_iff hv

-- Live allocations are pairwise disjoint, not empty, and inside the region.
example (hs : s.Invariant) :
    s.live.Pairwise fun a b => a.offset + a.size ≤ b.offset ∨ b.offset + b.size ≤ a.offset :=
  live_pairwise hs
example (hs : s.Invariant) {sp : Span} (h : sp ∈ s.live) :
    0 < sp.size ∧ ∃ r ∈ s.config.region.roots,
      r.offset ≤ sp.offset ∧ sp.offset + sp.size ≤ r.offset + 2 ^ r.order :=
  ⟨live_pos h, live_inside hs h⟩

-- An allocation is large enough and aligned, and is the only change to the live
-- allocations.
example (hs : s.Invariant) {size align : Nat} {span : Span}
    (h : alloc s size align = .ok (span, s')) :
    s'.Invariant ∧ s'.config = s.config ∧ s'.live.Perm (span :: s.live) ∧
      size ≤ span.size ∧ align ∣ span.offset := alloc_spec hs h

-- The address is aligned too, given the base alignment the configuration states.
example {cfg : Config} {base size align offset : Nat} {r : Route}
    (hbase : 2 ^ cfg.alignOrder ∣ base) (hr : route cfg size align = .ok r) (ho : align ∣ offset) :
    align ∣ base + offset := address_aligned hbase hr ho

-- Free is accepted exactly for the first byte of a live allocation, and removes
-- exactly that allocation.
example (hs : s.Invariant) (o : Nat) :
    (∃ s', free s o = .ok s') ↔ ∃ span ∈ s.live, span.offset = o := free_accepts_iff hs o
example (hs : s.Invariant) (o : Nat) :
    match free s o with
    | .ok s' => s'.Invariant ∧ s'.config = s.config ∧
        ∃ span, span.offset = o ∧ s.live.Perm (span :: s'.live)
    | .error r => r = .notLive ∧ ∀ span ∈ s.live, span.offset ≠ o := free_spec hs o

-- A refusal changes nothing.
example {req : Request} {r : Refusal} (h : (exec s req).2 = .refused r) : (exec s req).1 = s :=
  exec_refused h

-- A request inside its class budget succeeds.
example (hs : s.Invariant) {size align c : Nat} (hr : route s.config size align = .ok (.small c))
    (hb : s.liveInClass c < s.config.budget c) : ∃ span s', alloc s size align = .ok (span, s') :=
  alloc_within_budget hs hr hb

-- A refusal is true: no slot, and no block for a new slab or for the request.
example (cfg : Config) (size align : Nat) (r : Refusal) :
    route cfg size align = .error r ↔
      (¬ ∃ j ≤ cfg.alignOrder, align = 2 ^ j) ∧ r = .badAlign := route_refuses_iff cfg size align r
example (hs : s.Invariant) {size align c : Nat} (hr : route s.config size align = .ok (.small c))
    (r : Refusal) : alloc s size align = .error r ↔
      (∀ sl ∈ s.slabs, sl.cls = c → sl.pool.freeCount = 0) ∧
      (¬ ∃ b : Block, b.order = s.config.slabOrder c ∧ s.tree.Available b) ∧ r = .exhausted :=
  alloc_small_refuses_iff hs hr r
example (hs : s.Invariant) {size align k : Nat} (hr : route s.config size align = .ok (.large k))
    (r : Refusal) : alloc s size align = .error r ↔
      (¬ ∃ b : Block, b.order = k ∧ s.tree.Available b) ∧ r = .exhausted :=
  alloc_large_refuses_iff hs hr r

-- The usable size is the live allocation's size.
example (hs : s.Invariant) (o n : Nat) : usableSize s o = .ok n ↔ (⟨o, n⟩ : Span) ∈ s.live :=
  usableSize_ok_iff hs o n

-- Lean's runtime: sizes 1 to 4096 at 8-byte alignment get exactly the size
-- rounded up to 8.
example {size : Nat} {span : Span} (hpos : 0 < size) (hmax : size ≤ 4096)
    (h : alloc s size 8 = .ok (span, s')) : span.size = (size + 8 - 1) / 8 * 8 :=
  alloc_small_exact hpos hmax h

end Heap

/-! ### The region heap that runs

A `Core.Heap.Heap` is the caller's memory with a proof that it holds a heap. `Stands`
relates it to a state of the specification. It is a relation because the words do not
record the order of the slabs, on which no answer depends. -/

section HeapCore
open Cada.Core.Heap

variable {h : Core.Heap.Heap} {s : Heap.State}

-- A state that a heap stands for keeps the specification's invariant.
example (hs : h.Stands s) : s.Invariant := hs.1.inv

-- Starting, on a block tree just started with the classes written behind it, starts
-- what the specification does or says why not: a configuration that is not valid or is
-- over the core's limits, too little memory, or budgets that do not fit.
example (ao len : UInt64) (s : Fresh len) :
    let cfg := configIn ao len s
    let m := start ao len s
    (m.read 0 = 0 ∧ ∃ h : Core.Heap.Heap, h.tree.mem = m ∧
      ∃ st, Heap.start cfg = .ok st ∧ h.Stands st) ∨
    (m.read 0 = 1 ∧ ¬ (cfg.Valid ∧ 9 ≤ cfg.region.minOrder ∧ cfg.alignOrder ≤ 63)) ∨
    (m.read 0 = 6 ∧ len.toNat < wordsOf s) ∨
    (m.read 0 = 7 ∧ Heap.start cfg = .error .budgetsDoNotFit) := start_eq ao len s

-- Each compiled call takes a heap that stands for a state to one that stands for the
-- state after the specification's step, and answers what it answers, on every argument.
example (hs : h.Stands s) (size align : UInt64) :
    let x := Heap.exec s (.alloc size.toNat align.toNat)
    (alloc h size align).Stands x.1 ∧ allocReply (alloc h size align).tree.mem = x.2 :=
  alloc_eq hs size align
example (hs : h.Stands s) (off : UInt64) :
    let x := Heap.exec s (.free off.toNat)
    (free h off).Stands x.1 ∧ freeReply (free h off).tree.mem = x.2 := free_eq hs off
example (hs : h.Stands s) (off : UInt64) :
    let x := Heap.exec s (.usableSize off.toNat)
    (usableSize h off).Stands x.1 ∧ sizeReply (usableSize h off).tree.mem = x.2 :=
  usableSize_eq hs off

-- So does any sequence of calls.
example (hs : h.Stands s) (cs : List Call) :
    (cs.foldl Call.run h).Stands
      (cs.foldl (fun s c => (Heap.exec s c.request).1) s) := run_eq hs cs

end HeapCore

end CadaAudit

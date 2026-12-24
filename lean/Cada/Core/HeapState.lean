-- SPDX-License-Identifier: MIT
import Cada.Core.HeapLists

/-!
# Region heap: what its words stand for

`Repr m e s` says that the words stand for the specification's state `s`. It is a
relation, not a function: the order of all the slabs, and the place of the full
ones, are not in memory, because no answer depends on them. What is in memory for
each class is the list of slabs that have a free slot, in the specification's order.
-/

namespace Cada.Core.Heap

open Cada.Core.BlockTree
open Cada.Heap (Slab State)

/-! ## Blocks and pages -/

/-- Pages in a block. -/
noncomputable def pagesOf (m : Mem) (b : Block) : Nat := 2 ^ (b.order - minOf m)

/-- A live block starts a whole number of pages into a root. -/
theorem Space.block_root {m : Mem} {e : Nat} (h : Space m e) {b : Block}
    (hb : b ∈ (stateOf m).live) : minOf m ≤ b.order ∧ ∃ r < count m, ∃ u,
      b.offset = offsetOf m r + u * 2 ^ minOf m ∧ Contains m r b.offset ∧
      b.stop ≤ offsetOf m r + 2 ^ (levelOf m r + minOf m) ∧
      pageAt m b.offset = baseOf m r / 2 + u ∧ u + pagesOf m b ≤ 2 ^ levelOf m r := by
  obtain ⟨h1, ⟨x, hx, h2⟩, h3⟩ := Cada.BlockTree.live_geometry h.tree.invariant hb
  have h3 : minOf m ≤ b.order := h3
  refine ⟨h3, ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
  have hr := List.mem_range.mp hr
  have hra : (rootOf m r).Aligned := h.tree.valid.1 _ (by
    simp only [Cada.BlockTree.State.config, stateOf, List.map_map]
    exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩) |>.1
  have hp := Nat.two_pow_pos (minOf m)
  have hpb := Nat.two_pow_pos b.order
  have i1 : offsetOf m r ≤ b.offset := h2.1
  have i2 : b.offset + 2 ^ b.order ≤ offsetOf m r + 2 ^ (levelOf m r + minOf m) := h2.2
  have d1 : 2 ^ minOf m ∣ b.offset :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 h3) (Nat.dvd_of_mod_eq_zero h1)
  have d2 : 2 ^ minOf m ∣ offsetOf m r :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_left ..)) (Nat.dvd_of_mod_eq_zero hra)
  obtain ⟨u, hu⟩ := Nat.dvd_sub d1 d2
  have hc : Contains m r b.offset := ⟨i1, by omega⟩
  have e1 : b.offset = offsetOf m r + u * 2 ^ minOf m := by rw [Nat.mul_comm]; omega
  refine ⟨r, hr, u, e1, hc, i2, ?_, ?_⟩
  · rw [pageAt_root h.tree hr hc, hu, Nat.mul_div_cancel_left _ hp]
  · have e2 : 2 ^ b.order = pagesOf m b * 2 ^ minOf m := by
      rw [pagesOf, ← Nat.pow_add]; congr 1; omega
    rw [e2, e1, Nat.pow_add] at i2
    refine Nat.le_of_mul_le_mul_right ?_ hp
    rw [Nat.add_mul]; omega

/-- A live block ends inside the range of a word. -/
theorem Space.block_word {m : Mem} {e : Nat} (h : Space m e) {b : Block}
    (hb : b ∈ (stateOf m).live) : b.stop ≤ 2 ^ 64 := by
  obtain ⟨_, r, hr, _, _, _, h1, _⟩ := h.block_root hb
  have hra : (rootOf m r).Aligned := h.tree.valid.1 _ (by
    simp only [Cada.BlockTree.State.config, stateOf, List.map_map]
    exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩) |>.1
  exact Nat.le_trans h1 (root_below (x := offsetOf m r) (UInt64.toNat_lt _) (h.tree.order r hr)
    (Nat.dvd_of_mod_eq_zero hra))

/-- A live block's pages are in range. -/
theorem Space.block_pages {m : Mem} {e : Nat} (h : Space m e) {b : Block}
    (hb : b ∈ (stateOf m).live) :
    pageAt m b.offset ≠ 0 ∧ pageAt m b.offset + pagesOf m b ≤ e / 2 ∧ 0 < pagesOf m b := by
  obtain ⟨_, r, hr, u, _, _, _, h1, h2⟩ := h.block_root hb
  have h3 := h.trees.2 r hr
  have h4 := h.tree.after r hr
  have := Nat.two_pow_pos (b.order - minOf m)
  rw [Nat.pow_succ] at h3
  rw [h1]
  refine ⟨by omega, by omega, this⟩

/-- Blocks that share no byte share no page. -/
theorem Space.pages_apart {m : Mem} {e : Nat} (h : Space m e) {a b : Block}
    (ha : a ∈ (stateOf m).live) (hb : b ∈ (stateOf m).live) (hd : a.Disjoint b) :
    pageAt m a.offset + pagesOf m a ≤ pageAt m b.offset ∨
      pageAt m b.offset + pagesOf m b ≤ pageAt m a.offset := by
  obtain ⟨oa, r, hr, u, a1, _, a2, a3, a4⟩ := h.block_root ha
  obtain ⟨ob, s, hs, v, b1, _, b2, b3, b4⟩ := h.block_root hb
  rw [a3, b3]
  rcases Nat.lt_trichotomy r s with hx | hx | hx
  · have := h.tree.apart r s hx hs
    rw [Nat.pow_succ] at this; omega
  · subst hx
    have hp := Nat.two_pow_pos (minOf m)
    have ea : 2 ^ a.order = pagesOf m a * 2 ^ minOf m := by
      rw [pagesOf, ← Nat.pow_add]; congr 1; omega
    have eb : 2 ^ b.order = pagesOf m b * 2 ^ minOf m := by
      rw [pagesOf, ← Nat.pow_add]; congr 1; omega
    unfold Block.Disjoint Block.stop Block.size at hd
    rw [ea, eb, a1, b1] at hd
    rcases hd with hd | hd
    · have : (u + pagesOf m a) * 2 ^ minOf m ≤ v * 2 ^ minOf m := by rw [Nat.add_mul]; omega
      have := Nat.le_of_mul_le_mul_right this hp
      omega
    · have : (v + pagesOf m b) * 2 ^ minOf m ≤ u * 2 ^ minOf m := by rw [Nat.add_mul]; omega
      have := Nat.le_of_mul_le_mul_right this hp
      omega
  · have := h.tree.apart s r hx hr
    rw [Nat.pow_succ] at this; omega

/-! ## One slab -/

/-- Words that hold the bits of `n` slots. -/
noncomputable def wordsFor (n : Nat) : Nat := (n + 63) / 64

/-- The slot words of a block's pages are enough for slots of 8 bytes or more. -/
theorem wordsFor_le {m : Mem} {e : Nat} (h : Space m e) {n c : Nat} {b : Block}
    (hb : minOf m ≤ b.order) (hn : n = 2 ^ b.order / Cada.Heap.classSize c) :
    wordsFor n ≤ pagesOf m b * 2 ^ (minOf m - 9) := by
  have h9 := h.page.1
  have e1 : pagesOf m b * 2 ^ (minOf m - 9) = 2 ^ (b.order - 9) := by
    rw [pagesOf, ← Nat.pow_add]; congr 1; omega
  have e2 : 2 ^ b.order = 2 ^ (b.order - 9) * 512 := by
    rw [show 512 = 2 ^ 9 by decide, ← Nat.pow_add]; congr 1; omega
  have h1 : n ≤ 2 ^ b.order / 8 := by
    rw [hn]; exact Nat.div_le_div_left (by unfold Cada.Heap.classSize Cada.Heap.smallStep; omega)
      (by decide)
  rw [e1, wordsFor]
  omega

/-- The words of page `g` and its slots are those of the slab. -/
structure SlabAt (m : Mem) (e : Nat) (sl : Slab) : Prop where
  /-- Its offset. -/
  offset : (recOf m e (pageAt m sl.block.offset) 0).toNat = sl.block.offset
  /-- Its class. -/
  cls : (recOf m e (pageAt m sl.block.offset) 1).toNat = sl.cls
  /-- Its live slots. -/
  live : (recOf m e (pageAt m sl.block.offset) 2).toNat = sl.pool.liveCount
  /-- Which they are. -/
  slots : Slots m (bitsOf m e (pageAt m sl.block.offset)) (wordsFor sl.pool.slots.length) sl.pool

/-- The words of page `g` say that its block is one allocation. -/
structure LargeAt (m : Mem) (e : Nat) (b : Block) : Prop where
  /-- Its offset. -/
  offset : (recOf m e (pageAt m b.offset) 0).toNat = b.offset
  /-- No class. -/
  cls : (recOf m e (pageAt m b.offset) 1).toNat = 512

/-- Roots, page size and page numbers are the same. -/
structure Same (m m' : Mem) : Prop where
  /-- As large a memory. -/
  size : m'.size = m.size
  /-- The page size. -/
  min : minOf m' = minOf m
  /-- The page numbers. -/
  page : pageAt m' = pageAt m

theorem Same.trans {a b c : Mem} (h : Same a b) (h' : Same b c) : Same a c :=
  ⟨h'.size.trans h.size, h'.min.trans h.min, h'.page.trans h.page⟩

theorem Space.same {m m' : Mem} {e : Nat} (h : Space m e) (l : Low m m' e) : Same m m' :=
  have ⟨_, _, sp, hm, ho⟩ := h.low l
  ⟨l.size, hm, pageAt_same sp hm ho⟩

/-- The words that belong to a block are the same. -/
structure Own (m m' : Mem) (e : Nat) (b : Block) : Prop where
  /-- Those of its first page. -/
  page : ∀ f < 3, recOf m' e (pageAt m b.offset) f = recOf m e (pageAt m b.offset) f
  /-- Its slots. -/
  bits : ∀ q, bitsOf m e (pageAt m b.offset) ≤ q →
    q < bitsOf m e (pageAt m b.offset + pagesOf m b) → m'.read q = m.read q

theorem bitsOf_add (m : Mem) (e g n : Nat) :
    bitsOf m e (g + n) = bitsOf m e g + n * 2 ^ (minOf m - 9) := by
  unfold bitsOf; rw [Nat.add_mul]; omega

theorem bitsOf_mono (m : Mem) (e : Nat) {g n : Nat} (h : g ≤ n) : bitsOf m e g ≤ bitsOf m e n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [bitsOf_add]; exact Nat.le_add_right ..

theorem SlabAt.own {m m' : Mem} {e : Nat} {sl : Slab} (h : SlabAt m e sl) (s : Same m m')
    (o : Own m m' e sl.block)
    (hw : wordsFor sl.pool.slots.length ≤ pagesOf m sl.block * 2 ^ (minOf m - 9)) :
    SlabAt m' e sl := by
  have eb : bitsOf m' e = bitsOf m e := by funext g; unfold bitsOf; rw [s.min]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [s.page, o.page 0 (by decide)]; exact h.offset
  · rw [s.page, o.page 1 (by decide)]; exact h.cls
  · rw [s.page, o.page 2 (by decide)]; exact h.live
  · rw [s.page, eb]
    exact h.slots.frame s.size fun q h1 h2 => o.bits q h1 (by rw [bitsOf_add]; omega)

theorem LargeAt.own {m m' : Mem} {e : Nat} {b : Block} (h : LargeAt m e b) (s : Same m m')
    (o : Own m m' e b) : LargeAt m' e b :=
  ⟨by rw [s.page, o.page 0 (by decide)]; exact h.offset,
    by rw [s.page, o.page 1 (by decide)]; exact h.cls⟩

/-! ## The whole heap -/

/-- The slabs of class `c` that have a free slot. -/
noncomputable def listed (c : Nat) (slabs : List Slab) : List Slab :=
  slabs.filter fun sl => decide (sl.cls = c ∧ 0 < sl.pool.freeCount)

/-- What a class's words say. -/
structure ClassAt (m : Mem) (e : Nat) (s : State) (c : Nat) : Prop where
  /-- Its slab's order. -/
  order : (rowOf m e c 0).toNat = s.config.slabOrder c
  /-- Its slab's slots. -/
  slots : (rowOf m e c 1).toNat = s.config.slots c
  /-- Its slabs. -/
  count : (rowOf m e c 3).toNat = s.slabCount c
  /-- The list of those with a free slot. -/
  list : Linked (nextOf m e) (prevOf m e) 0 (headOf m e c)
    ((listed c s.slabs).map fun sl => pageAt m sl.block.offset)

/-- The words stand for the state. -/
structure Repr (m : Mem) (e : Nat) (s : State) : Prop where
  /-- There is a tree and room. -/
  space : Space m e
  /-- Links are in range. -/
  links : Links m e
  /-- The specification's invariant. -/
  inv : s.Invariant
  /-- The tree is the state's. -/
  tree : stateOf m = s.tree
  /-- The region's alignment. -/
  align : (m.read e).toNat = s.config.alignOrder ∧ s.config.alignOrder ≤ 63
  /-- Each class. -/
  cls : ∀ c < 512, ClassAt m e s c
  /-- Each slab. -/
  slab : ∀ sl ∈ s.slabs, SlabAt m e sl
  /-- Each other allocation. -/
  large : ∀ b ∈ s.large, LargeAt m e b

variable {m m' : Mem} {e : Nat} {s : State}

/-- The words hold the reserves. This is apart from `Repr` because a heap that is
being started has not taken its reserves yet. -/
def Reserves (m : Mem) (e : Nat) (s : State) : Prop :=
  ∀ c < 512, (rowOf m e c 2).toNat = s.config.reserved c

/-- Every slab and every large allocation is a live block. -/
theorem Repr.live_iff (h : Repr m e s) (b : Block) :
    b ∈ (stateOf m).live ↔ (∃ sl ∈ s.slabs, sl.block = b) ∨ b ∈ s.large := by
  rw [h.tree, h.inv.2.2.2.1.mem_iff, List.mem_append, List.mem_map]

theorem Repr.slab_live (h : Repr m e s) {sl : Slab} (hs : sl ∈ s.slabs) :
    sl.block ∈ (stateOf m).live := (h.live_iff _).mpr (.inl ⟨sl, hs, rfl⟩)

theorem Repr.min (h : Repr m e s) : minOf m = s.config.region.minOrder := by
  have := congrArg Cada.BlockTree.State.minOrder h.tree
  have h2 := congrArg Cada.BlockTree.Config.minOrder h.inv.2.2.1
  exact this.trans h2

/-- What a slab's pool is like. -/
theorem Repr.slab_ok (h : Repr m e s) {sl : Slab} (hs : sl ∈ s.slabs) :
    sl.cls < 512 ∧ sl.block.order = s.config.slabOrder sl.cls ∧ minOf m ≤ sl.block.order ∧
      sl.pool.slots.length = s.config.slots sl.cls ∧ sl.pool.kind = .plain ∧
      wordsFor sl.pool.slots.length ≤ pagesOf m sl.block * 2 ^ (minOf m - 9) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.inv.2.2.2.2.1 sl hs
  have h6 := (h.inv.1.2 _ h1).1
  have h7 : minOf m ≤ sl.block.order := by rw [h2, h.min]; exact h6
  refine ⟨h1, h2, h7, h5, h4, ?_⟩
  refine wordsFor_le h.space h7 (c := sl.cls) ?_
  rw [h2]; exact h5

/-- Where a slab's words are. -/
theorem Repr.slab_room (h : Repr m e s) {sl : Slab} (hs : sl ∈ s.slabs) :
    pageAt m sl.block.offset < e / 2 ∧ pageAt m sl.block.offset ≠ 0 ∧
      bitsOf m e (pageAt m sl.block.offset) + wordsFor (s.config.slots sl.cls) ≤ m.size := by
  obtain ⟨h1, h2, h3⟩ := h.space.block_pages (h.slab_live hs)
  obtain ⟨_, _, _, h4, _, h5⟩ := h.slab_ok hs
  have h6 := h.space.size
  have h7 := bitsOf_mono m e h2
  rw [bitsOf_add] at h7
  refine ⟨by omega, h1, ?_⟩
  have h8 : bitsOf m e (e / 2) ≤ m.size := by unfold bitsOf; omega
  rw [← h4]; omega

/-- Slabs in different places of the list have different pages. -/
theorem Repr.pages_pairwise (h : Repr m e s) :
    s.slabs.Pairwise fun a b => pageAt m a.block.offset ≠ pageAt m b.block.offset := by
  have h1 := Cada.BlockTree.live_pairwise h.inv.2.1
  have h2 := (h.inv.2.2.2.1.pairwise_iff Block.Disjoint.symm).mp h1
  have h3 := List.pairwise_map.mp (List.pairwise_append.mp h2).1
  refine h3.imp_of_mem fun {a b} ha hb hd => ?_
  have h4 := (h.space.block_pages (h.slab_live ha)).2.2
  have h5 := (h.space.block_pages (h.slab_live hb)).2.2
  rcases h.space.pages_apart (h.slab_live ha) (h.slab_live hb) hd with h' | h' <;> omega

theorem Repr.list_nodup (h : Repr m e s) (c : Nat) :
    ((listed c s.slabs).map fun sl => pageAt m sl.block.offset).Nodup :=
  List.pairwise_map.mpr (h.pages_pairwise.sublist List.filter_sublist)

/-- Numbers below `n` with no repeats are at most `n`. -/
theorem nodup_length : ∀ {n : Nat} {l : List Nat}, l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro l _ h
    cases l with
    | nil => simp
    | cons x xs => exact absurd (h x (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | succ n ih =>
    intro l hn h
    have h1 := ih (hn.erase n) fun x hx => by
      have h2 := (List.Nodup.mem_erase_iff hn).mp hx
      have := h x h2.2; have := h2.1; omega
    have := List.length_erase (a := n) (l := l)
    split at this <;> omega

/-- There are no more slabs than pages. -/
theorem Repr.count_lt (h : Repr m e s) (c : Nat) : s.slabCount c ≤ e / 2 := by
  have h1 : (s.slabs.map fun sl => pageAt m sl.block.offset).Nodup :=
    List.pairwise_map.mpr h.pages_pairwise
  have h2 := nodup_length (n := e / 2) h1 fun x hx => by
    obtain ⟨sl, hs, rfl⟩ := List.mem_map.mp hx
    exact (h.slab_room hs).1
  rw [List.length_map] at h2
  exact Nat.le_trans List.countP_le_length h2

/-- Answer words are nobody's. -/
theorem Repr.quiet (h : Repr m e s) (q : Quiet m m') : Repr m' e s := by
  have l := Low.of_quiet e q
  obtain ⟨h1, h2, _⟩ := h.space.low l
  have sm := h.space.same l
  have h6 := h.space.six
  have er : rowOf m' e = rowOf m e := by funext c f; exact q.2 _ (by omega)
  have eg : recOf m' e = recOf m e := by funext c f; exact q.2 _ (by omega)
  have e1 : headOf m' e = headOf m e := by unfold headOf; rw [er]
  have e2 : nextOf m' e = nextOf m e := by unfold nextOf; rw [eg]
  have e3 : prevOf m' e = prevOf m e := by unfold prevOf; rw [eg]
  have own : ∀ b, Own m m' e b := fun b => ⟨fun f _ => by rw [eg], fun x hx _ => q.2 _ (by
    unfold bitsOf at hx; omega)⟩
  refine ⟨h1, ⟨?_, ?_, ?_⟩, h.inv, h2.trans h.tree, by rw [q.2 e (by omega)]; exact h.align,
    fun c hc => ?_, fun sl hs => (h.slab sl hs).own sm (own _) (h.slab_ok hs).2.2.2.2.2,
    fun b hb => (h.large b hb).own sm (own _)⟩
  · rw [e1]; exact h.links.head
  · rw [e3]; exact h.links.prev
  · rw [e2]; exact h.links.next
  · have := h.cls c hc
    exact ⟨by rw [er]; exact this.order, by rw [er]; exact this.slots,
      by rw [er]; exact this.count,
      by rw [e1, e2, e3, sm.page]; exact this.list⟩

end Cada.Core.Heap

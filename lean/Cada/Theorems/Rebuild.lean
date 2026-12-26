-- SPDX-License-Identifier: MIT
import Cada.Spec.Rebuild
import Cada.Theorems.Division

/-!
# A tree from its leaves: theorems

* `fromBlocks_accepts_iff`: a list is accepted exactly when its blocks tile the roots.
* `fromBlocks_spec`: the tree has the leaves of the list, held and free, and no others.
* `fromBlocks_leaves`: the leaves of any tree that can be reached give that tree back,
  in whatever order they are listed.

The last one rests on `eq_of_leaves`: the leaves of a tree say all there is to know of it.
-/

namespace Cada.BlockTree

/-! ## Aligned blocks -/

theorem above_self {b : Block} (h : b.Aligned) : b.above b.order = b := by
  have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  cases b; simp only [Block.above, Block.size] at *; rw [this]

/-- A smaller aligned block lies inside the aligned one that has its first byte. -/
theorem inside_above {b : Block} (h : b.Aligned) {k : Nat} (hk : b.order ≤ k) :
    b.Inside (b.above k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨n, hn⟩ := Nat.dvd_of_mod_eq_zero h
  have hp := Nat.two_pow_pos b.order
  have h1 := Nat.div_add_mod n (2 ^ d)
  have h2 := Nat.mod_lt n (Nat.two_pow_pos d)
  have e : b.offset / 2 ^ (b.order + d) = n / 2 ^ d := by
    rw [hn, Block.size, Nat.pow_add, Nat.mul_div_mul_left _ _ hp]
  have e1 : 2 ^ b.order * (2 ^ d * (n / 2 ^ d) + n % 2 ^ d) = b.offset := by rw [h1]; exact hn.symm
  have e2 : n / 2 ^ d * 2 ^ (b.order + d) = 2 ^ b.order * (2 ^ d * (n / 2 ^ d)) := by
    rw [Nat.pow_add, Nat.mul_comm, Nat.mul_assoc]
  have e3 : 2 ^ b.order * (n % 2 ^ d) + 2 ^ b.order ≤ 2 ^ (b.order + d) := by
    rw [Nat.pow_add, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
  rw [Nat.mul_add] at e1
  simp only [Block.Inside, Block.above, Block.stop, Block.size, e, e2]
  omega

/-- An aligned block is the one around each smaller block inside it. -/
theorem above_eq {b r : Block} (hr : r.Aligned) (h : b.Inside r) : b.above r.order = r := by
  obtain ⟨n, hn⟩ := Nat.dvd_of_mod_eq_zero hr
  have hb := b.size_pos
  obtain ⟨h1, h2⟩ := h
  simp only [Block.stop, Block.size] at *
  have : b.offset / 2 ^ r.order = n := by
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [Nat.mul_comm]; omega
    · rw [Nat.succ_mul, Nat.mul_comm]; omega
  cases r; simp only [Block.above, this] at *; rw [Nat.mul_comm, ← hn]

/-- The next smaller block around `b` is a half of the one before. -/
theorem above_half (b : Block) (k : Nat) :
    b.above k = (b.above (k + 1)).lower ∨ b.above k = (b.above (k + 1)).upper := by
  have h1 : b.offset / 2 ^ (k + 1) = b.offset / 2 ^ k / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have h2 : ∀ n, n * 2 ^ (k + 1) = (2 * n) * 2 ^ k := fun n => by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k), ← Nat.mul_assoc, Nat.mul_comm n]
  simp only [Block.above, Block.lower, Block.upper, h1, h2, Nat.add_sub_cancel, Block.mk.injEq,
    and_true]
  rcases Nat.mod_two_eq_zero_or_one (b.offset / 2 ^ k) with h | h
  · left; congr 1; omega
  · right; rw [← Nat.succ_mul]; congr 1; omega

/-! ## What is in a tree -/

/-- Each block of a tree is held, free, or divided into two of its blocks. -/
theorem Tree.block_cases (t : Tree) : ∀ {base o : Nat} {b : Block}, b ∈ t.blocks base o →
    b ∈ t.liveBlocks base o ∨ b ∈ t.freeBlocks base o ∨
      (b.lower ∈ t.blocks base o ∧ b.upper ∈ t.blocks base o) := by
  have top : ∀ (t : Tree) (x y : Nat), (⟨x, y⟩ : Block) ∈ t.blocks x y := by
    intro t x y; cases t <;> simp [blocks]
  induction t with
  | free => intro base o b h; exact .inr (.inl (by simpa [blocks, freeBlocks] using h))
  | live => intro base o b h; exact .inl (by simpa [blocks, liveBlocks] using h)
  | node l u ihl ihu =>
    intro base o b h
    simp only [blocks, List.mem_cons, List.mem_append, liveBlocks, freeBlocks] at h ⊢
    rcases h with rfl | h | h
    · exact .inr (.inr ⟨.inr (.inl (top ..)), .inr (.inr (top ..))⟩)
    · rcases ihl h with h | h | h
      · exact .inl (.inl h)
      · exact .inr (.inl (.inl h))
      · exact .inr (.inr ⟨.inr (.inl h.1), .inr (.inl h.2)⟩)
    · rcases ihu h with h | h | h
      · exact .inl (.inr h)
      · exact .inr (.inl (.inr h))
      · exact .inr (.inr ⟨.inr (.inr h.1), .inr (.inr h.2)⟩)

theorem block_cases {s : State} {b : Block} (h : b ∈ s.blocks) :
    b ∈ s.live ∨ b ∈ s.free ∨ (b.lower ∈ s.blocks ∧ b.upper ∈ s.blocks) := by
  obtain ⟨p, hp, h⟩ := mem_blocks.mp h
  rcases Tree.block_cases _ h with h | h | h
  · exact .inl (mem_live.mpr ⟨p, hp, h⟩)
  · exact .inr (.inl (mem_free.mpr ⟨p, hp, h⟩))
  · exact .inr (.inr ⟨mem_blocks.mpr ⟨p, hp, h.1⟩, mem_blocks.mpr ⟨p, hp, h.2⟩⟩)

theorem root_mem_blocks {s : State} {r : Block} (h : r ∈ s.config.roots) : r ∈ s.blocks := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  refine mem_blocks.mpr ⟨p, hp, ?_⟩
  cases p.2 <;> simp [Tree.blocks]

/-- Every byte that a tree covers is in one of its leaves. -/
theorem Tree.leaf_at (t : Tree) : ∀ {m base o x : Nat}, t.WellFormed m o → base ≤ x →
    x < base + 2 ^ o → ∃ b, (b ∈ t.liveBlocks base o ∨ b ∈ t.freeBlocks base o) ∧
      b.offset ≤ x ∧ x < b.stop := by
  induction t with
  | free => intro m base o x _ h1 h2; exact ⟨⟨base, o⟩, .inr (by simp [freeBlocks]), h1, h2⟩
  | live => intro m base o x _ h1 h2; exact ⟨⟨base, o⟩, .inl (by simp [liveBlocks]), h1, h2⟩
  | node l u ihl ihu =>
    intro m base o x ⟨ho, hl, hu⟩ h1 h2
    have := two_pow_pred (show 0 < o by omega)
    simp only [liveBlocks, freeBlocks, List.mem_append]
    by_cases hx : x < base + 2 ^ (o - 1)
    · obtain ⟨b, hb, h⟩ := ihl hl h1 hx
      exact ⟨b, hb.imp .inl .inl, h⟩
    · obtain ⟨b, hb, h⟩ := ihu hu (Nat.le_of_not_lt hx) (by omega)
      exact ⟨b, hb.imp .inr .inr, h⟩

theorem leaf_at {s : State} (hs : s.Invariant) {r : Block} (hr : r ∈ s.config.roots) {x : Nat}
    (h1 : r.offset ≤ x) (h2 : x < r.stop) :
    ∃ b, (b ∈ s.live ∨ b ∈ s.free) ∧ b.offset ≤ x ∧ x < b.stop := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨b, hb, h⟩ := Tree.leaf_at p.2 (hs.root hp).1 h1 h2
  exact ⟨b, hb.imp (fun h => mem_live.mpr ⟨p, hp, h⟩) (fun h => mem_free.mpr ⟨p, hp, h⟩), h⟩

/-! ## Taking a block where it is -/

theorem attempt_cases (s : State) (step : Step) :
    commit s step = .ok (s.attempt step) ∨
      (∃ r, commit s step = .error r) ∧ s.attempt step = s := by
  unfold State.attempt
  cases h : commit s step with
  | ok s' => exact .inl rfl
  | error r => exact .inr ⟨⟨r, rfl⟩, rfl⟩

/-- A split that may not fit. -/
theorem attempt_split {s : State} (hs : s.Invariant) (p : Block) :
    let s' := s.attempt (.split p)
    s'.Invariant ∧ s'.config = s.config ∧ s'.live = s.live ∧ (∀ b ∈ s.blocks, b ∈ s'.blocks) ∧
      (∀ b ∈ s'.blocks, b ∈ s'.free ∨ b ∈ s.blocks) ∧ (∀ b ∈ s.free, b = p ∨ b ∈ s'.free) := by
  intro s'
  rcases attempt_cases s (.split p) with h | ⟨-, h⟩
  · obtain ⟨h1, h2, -, h3, rest, h4, h5⟩ := commit_spec hs h
    have hb : s'.blocks.Perm _ := commit_blocks h
    refine ⟨h1, h2, h3, fun b hb' => hb.symm.subset (by simp [hb']), fun b hb' => ?_,
      fun b hb' => ?_⟩
    · have := hb.subset hb'
      simp only [List.mem_cons] at this
      rcases this with rfl | rfl | h
      · exact .inl (h5.symm.subset (by simp))
      · exact .inl (h5.symm.subset (by simp))
      · exact .inr h
    · rcases List.mem_cons.mp (h4.subset hb') with h | h
      · exact .inl h
      · exact .inr (h5.symm.subset (by simp [h]))
  · have h : s' = s := h
    rw [h]
    exact ⟨hs, rfl, rfl, fun _ h => h, fun _ h => .inr h, fun _ h => .inr h⟩

theorem cut_keeps {s : State} (hs : s.Invariant) (b : Block) (k : Nat) :
    (cut s b k).Invariant ∧ (cut s b k).config = s.config ∧ (cut s b k).live = s.live := by
  induction k generalizing s with
  | zero => exact ⟨hs, rfl, rfl⟩
  | succ k ih =>
    unfold cut
    split
    · obtain ⟨h1, h2, h3, -⟩ := attempt_split hs (b.above (k + 1))
      obtain ⟨i1, i2, i3⟩ := ih h1
      exact ⟨i1, i2.trans h2, i3.trans h3⟩
    · exact ⟨hs, rfl, rfl⟩

/-- Every block that is divided has a held block in it. -/
def Used (s : State) : Prop := ∀ a ∈ s.blocks, a ∈ s.free ∨ ∃ l ∈ s.live, l.Inside a

/-- The same, but for the blocks around `b`. -/
def UsedOr (s : State) (b : Block) : Prop :=
  ∀ a ∈ s.blocks, a ∈ s.free ∨ (∃ l ∈ s.live, l.Inside a) ∨ (b.order < a.order ∧ b.Inside a)

theorem not_inside_of_disjoint {a b : Block} (h : a.Disjoint b) : ¬ a.Inside b := by
  have := a.size_pos
  unfold Block.Disjoint Block.Inside Block.stop at *; omega

/-- After the cut `b` is free. -/
theorem cut_frees {b r : Block} (ha : b.Aligned) {k : Nat} : ∀ {s : State}, s.Invariant →
    r ∈ s.config.roots → b.Inside r → s.minOrder ≤ b.order → b.order ≤ k →
    (∀ l ∈ s.live, b.Disjoint l) → UsedOr s b → (k ≤ r.order → b.above k ∈ s.blocks) →
    b ∈ (cut s b k).free ∧ UsedOr (cut s b k) b := by
  have final : ∀ {s : State}, b ∈ s.blocks → (∀ l ∈ s.live, b.Disjoint l) → UsedOr s b →
      b ∈ s.free := by
    intro s hb hd hu
    rcases hu b hb with h | ⟨l, hl, hi⟩ | ⟨h, -⟩
    · exact h
    · exact absurd hi (not_inside_of_disjoint (hd l hl).symm)
    · omega
  induction k with
  | zero =>
    intro s hs hr hi hm hk hd hu hp
    have e : b.order = 0 := by omega
    have hb := hp (Nat.zero_le _)
    rw [← e, above_self ha] at hb
    exact ⟨final hb hd hu, hu⟩
  | succ k ih =>
    intro s hs hr hi hm hk hd hu hp
    unfold cut
    split
    next hlt =>
      have hin := inside_above ha hk
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := attempt_split hs (b.above (k + 1))
      refine ih h1 (h2 ▸ hr) hi ?_ (by omega) (h3 ▸ hd) ?_ ?_
      · exact Nat.le_trans (Nat.le_of_eq (congrArg Config.minOrder h2)) hm
      · intro a ha'
        rw [h3]
        rcases h5 a ha' with h | h
        · exact .inl h
        · rcases hu a h with h | h | h
          · rcases h6 a h with rfl | h
            · exact .inr (.inr ⟨hlt, hin⟩)
            · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr h)
      · intro hkr
        by_cases hkr' : k + 1 ≤ r.order
        · have hmem := hp hkr'
          have key : (b.above (k + 1)).lower ∈ (s.attempt (.split (b.above (k + 1)))).blocks ∧
              (b.above (k + 1)).upper ∈ (s.attempt (.split (b.above (k + 1)))).blocks := by
            rcases block_cases hmem with h | h | h
            · exact absurd hin (not_inside_of_disjoint (hd _ h))
            · obtain ⟨s', hc⟩ := (split_accepts_iff hs (b.above (k + 1))).mpr
                ⟨h, by show _ < k + 1; omega⟩
              have hb := commit_blocks hc
              have e : s.attempt (.split (b.above (k + 1))) = s' := by
                unfold State.attempt; rw [hc]
              rw [e]
              exact ⟨hb.symm.subset (by simp), hb.symm.subset (by simp)⟩
            · exact ⟨h4 _ h.1, h4 _ h.2⟩
          rcases above_half b k with h | h
          · rw [h]; exact key.1
          · rw [h]; exact key.2
        · obtain rfl : k = r.order := by omega
          rw [above_eq (hs.1.1 r hr).1 hi]
          exact h4 _ (root_mem_blocks hr)
    next hlt =>
      have e : b.order = k + 1 := by omega
      have hb := hp (e ▸ Block.Inside.order_le hi)
      rw [← e, above_self ha] at hb
      exact ⟨final hb hd hu, hu⟩

/-- A block can be taken where it is exactly when a tree can have it and no held block has a
byte of it. -/
theorem takeAt_accepts_iff {s : State} (hs : s.Invariant) (hu : Used s) (b : Block) :
    (∃ s', takeAt s b = .ok s') ↔ (b.Aligned ∧ s.minOrder ≤ b.order ∧
      ∃ r ∈ s.config.roots, b.Inside r) ∧ ∀ l ∈ s.live, b.Disjoint l := by
  obtain ⟨h1, h2, h3⟩ := cut_keeps hs b s.config.maxOrder
  unfold takeAt
  rw [take_step_accepts_iff h1]
  constructor
  · intro h
    obtain ⟨g1, g2, g3⟩ := free_geometry h1 h
    refine ⟨⟨g1, Nat.le_trans (Nat.le_of_eq (congrArg Config.minOrder h2).symm) g3, h2 ▸ g2⟩, fun l hl => ?_⟩
    exact free_disjoint_live h1 h (h3 ▸ hl)
  · rintro ⟨⟨ha, hm, r, hr, hi⟩, hd⟩
    have hle := Config.le_maxOrder hr
    refine (cut_frees ha hs hr hi hm (Nat.le_trans (Block.Inside.order_le hi) hle) hd
      (fun a h => (hu a h).imp id .inl) fun h => ?_).1
    rw [Nat.le_antisymm h hle, above_eq (hs.1.1 r hr).1 hi]
    exact root_mem_blocks hr

/-- What taking a block where it is does. -/
theorem takeAt_spec {s s' : State} (hs : s.Invariant) (hu : Used s) {b : Block}
    (h : takeAt s b = .ok s') :
    s'.Invariant ∧ s'.config = s.config ∧ s'.live.Perm (b :: s.live) ∧ Used s' := by
  obtain ⟨h1, h2, h3⟩ := cut_keeps hs b s.config.maxOrder
  obtain ⟨⟨ha, hm, r, hr, hi⟩, hd⟩ := (takeAt_accepts_iff hs hu b).mp ⟨s', h⟩
  have hle := Config.le_maxOrder hr
  have hc := (cut_frees ha hs hr hi hm (Nat.le_trans (Block.Inside.order_le hi) hle) hd
    (fun a h => (hu a h).imp id .inl) fun h => by
      rw [Nat.le_antisymm h hle, above_eq (hs.1.1 r hr).1 hi]
      exact root_mem_blocks hr).2
  unfold takeAt at h
  obtain ⟨g1, g2, g3, g4⟩ := commit_spec h1 h
  have hb : s'.blocks = _ := commit_blocks h
  rw [h3] at g3
  refine ⟨g1, g2.trans h2, g3, fun a h' => ?_⟩
  have hbl : b ∈ s'.live := g3.symm.subset (List.mem_cons_self ..)
  rcases hc a (hb ▸ h') with h | ⟨l, hl, hi⟩ | h
  · rcases List.mem_cons.mp (g4.subset h) with rfl | h
    · exact .inr ⟨a, hbl, Nat.le_refl _, Nat.le_refl _⟩
    · exact .inl h
  · exact .inr ⟨l, g3.symm.subset (List.mem_cons_of_mem _ (h3 ▸ hl)), hi⟩
  · exact .inr ⟨b, hbl, h.2⟩

/-! ## All the leaves -/

theorem takeLeaves_spec : ∀ {leaves : List Leaf} {s : State}, s.Invariant → Used s →
    ((∃ s', takeLeaves s leaves = .ok s') ↔
      (∀ b ∈ leaves.map (·.block), (b.Aligned ∧ s.minOrder ≤ b.order ∧
        ∃ r ∈ s.config.roots, b.Inside r) ∧ ∀ l ∈ s.live, b.Disjoint l) ∧
      (leaves.map (·.block)).Pairwise Block.Disjoint) ∧
    ∀ s', takeLeaves s leaves = .ok s' → s'.Invariant ∧ s'.config = s.config ∧
      s'.live.Perm (leaves.map (·.block) ++ s.live) := by
  intro leaves
  induction leaves with
  | nil =>
    intro s hs hu
    refine ⟨⟨fun _ => ⟨by simp, .nil⟩, fun _ => ⟨s, rfl⟩⟩, ?_⟩
    rintro s' ⟨⟩
    exact ⟨hs, rfl, .refl _⟩
  | cons l rest ih =>
    intro s hs hu
    have hac := takeAt_accepts_iff hs hu l.block
    unfold takeLeaves
    cases h : takeAt s l.block with
    | error r =>
      simp only [h, reduceCtorEq, exists_false, false_iff] at hac
      refine ⟨⟨fun ⟨_, h⟩ => (nomatch h), fun ⟨h, _⟩ => ?_⟩, fun _ h => (nomatch h)⟩
      exact absurd (h l.block (by simp)) hac
    | ok s₁ =>
      have hg := hac.mp ⟨s₁, h⟩
      obtain ⟨h1, h2, h3, h4⟩ := takeAt_spec hs hu h
      obtain ⟨i1, i2⟩ := ih h1 h4
      have em : s₁.minOrder = s.minOrder := congrArg Config.minOrder h2
      simp only
      constructor
      · rw [i1, h2, em, List.map_cons, List.pairwise_cons]
        constructor
        · rintro ⟨a1, a2⟩
          refine ⟨fun b hb => ?_, fun b hb => ?_, a2⟩
          · rcases List.mem_cons.mp hb with rfl | hb
            · exact hg
            · exact ⟨(a1 b hb).1, fun l' hl' =>
                (a1 b hb).2 l' (h3.symm.subset (List.mem_cons_of_mem _ hl'))⟩
          · exact ((a1 b hb).2 _ (h3.symm.subset (List.mem_cons_self ..))).symm
        · rintro ⟨a1, a2, a3⟩
          refine ⟨fun b hb => ⟨(a1 b (List.mem_cons_of_mem _ hb)).1, fun l' hl' => ?_⟩, a3⟩
          rcases List.mem_cons.mp (h3.subset hl') with rfl | hl'
          · exact (a2 b hb).symm
          · exact (a1 b (List.mem_cons_of_mem _ hb)).2 l' hl'
      · intro s' h'
        obtain ⟨j1, j2, j3⟩ := i2 s' h'
        refine ⟨j1, j2.trans h2, j3.trans ?_⟩
        exact (List.Perm.append_left _ h3).trans List.perm_middle

theorem freeLeaves_spec : ∀ {leaves : List Leaf} {s : State} {others : List Block}, s.Invariant →
    s.live.Perm (leaves.map (·.block) ++ others) →
    let s' := freeLeaves s leaves
    s'.Invariant ∧ s'.config = s.config ∧ s'.live.Perm (blocksOf true leaves ++ others) ∧
      s'.free.Perm (blocksOf false leaves ++ s.free) := by
  intro leaves
  induction leaves with
  | nil => intro s others hs h; exact ⟨hs, rfl, h, .refl _⟩
  | cons l rest ih =>
    intro s others hs h
    obtain ⟨b, held⟩ := l
    unfold freeLeaves
    cases held with
    | true =>
      have := ih (others := b :: others) hs
        (h.trans (by simpa using (List.perm_middle (a := b)).symm))
      refine ⟨this.1, this.2.1, this.2.2.1.trans ?_, this.2.2.2⟩
      simp [blocksOf]
    | false =>
      have hb : b ∈ s.live := h.symm.subset (by simp)
      obtain ⟨s₁, hc⟩ := (release_accepts_iff hs b).mpr hb
      have hc : commit s (.release b) = .ok s₁ := hc
      have e : s.attempt (.release b) = s₁ := by unfold State.attempt; rw [hc]
      obtain ⟨h1, h2, h3, h4⟩ := commit_spec hs hc
      have := ih (others := others) h1 ((h3.symm.trans h).cons_inv)
      simp only [Bool.false_eq_true, ite_false, e]
      refine ⟨this.1, this.2.1.trans h2, by simpa [blocksOf] using this.2.2.1,
        this.2.2.2.trans ((List.Perm.append_left _ h4).trans ?_)⟩
      simp [blocksOf]

theorem started_used {c : Config} {s : State} (h : start c = .ok s) : Used s := by
  obtain ⟨-, rfl⟩ := start_ok h
  intro a ha
  left
  obtain ⟨p, hp, ha⟩ := mem_blocks.mp ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  exact mem_free.mpr ⟨_, hp, by simpa [Tree.blocks, Tree.freeBlocks] using ha⟩

theorem start_isOk {c : Config} (h : c.Valid) : ∃ s, start c = .ok s := by
  unfold start; rw [ite_eq_left h]; exact ⟨_, rfl⟩

/-- **A list is accepted exactly when its blocks tile the roots:** each is aligned, inside a
root and no smaller than the smallest block, no two share a byte, and every byte of a root
is in one. -/
theorem fromBlocks_accepts_iff (c : Config) (leaves : List Leaf) :
    (∃ s, fromBlocks c leaves = .ok s) ↔ Tiles c (leaves.map (·.block)) := by
  by_cases hv : c.Valid
  case neg =>
    have e : start c = .error .badConfig := by unfold start; rw [ite_eq_right hv]
    unfold fromBlocks
    rw [e]
    exact ⟨fun ⟨_, h⟩ => by simp at h, fun h => absurd h.valid hv⟩
  obtain ⟨s, e⟩ := start_isOk hv
  obtain ⟨hs, rfl, hl⟩ := start_spec e
  obtain ⟨h1, h2⟩ := takeLeaves_spec (leaves := leaves) hs (started_used e)
  have er : fromBlocks s.config leaves = rebuild s leaves := by unfold fromBlocks; rw [e]
  rw [er]
  unfold rebuild
  simp only [hl, List.not_mem_nil, false_implies, implies_true, and_true] at h1
  cases ht : takeLeaves s leaves with
  | error r =>
    simp only [ht, reduceCtorEq, exists_false, false_iff] at h1
    exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h => absurd ⟨h.place, h.apart⟩ h1⟩
  | ok s' =>
    obtain ⟨a1, a2⟩ := h1.mp ⟨s', ht⟩
    obtain ⟨i1, i2, i3⟩ := h2 s' ht
    rw [hl, List.append_nil] at i3
    simp only
    constructor
    · rintro ⟨_, h⟩
      split at h
      next hf =>
        refine ⟨hv, a1, a2, fun r hr x h1 h2 => ?_⟩
        obtain ⟨b, hb, h⟩ := leaf_at i1 (i2 ▸ hr) h1 h2
        rcases hb with hb | hb
        · exact ⟨b, i3.subset hb, h⟩
        · rw [hf] at hb; simp at hb
      next => simp at h
    · intro h
      have hf : s'.free = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun f hf => ?_
        obtain ⟨-, ⟨r, hr, hi⟩, -⟩ := free_geometry i1 hf
        have := f.size_pos
        obtain ⟨b, hb, h1, h2⟩ := h.cover r (i2 ▸ hr) f.offset hi.1
          (Nat.lt_of_lt_of_le (by unfold Block.stop; omega) hi.2)
        have := free_disjoint_live i1 hf (i3.symm.subset hb)
        unfold Block.Disjoint Block.stop at *; omega
      rw [ite_eq_left hf]
      exact ⟨_, rfl⟩

/-- **The tree has the leaves that were listed,** held and free, and no others. -/
theorem fromBlocks_spec {c : Config} {leaves : List Leaf} {s : State}
    (h : fromBlocks c leaves = .ok s) : s.Invariant ∧ s.config = c ∧
      s.live.Perm (blocksOf true leaves) ∧ s.free.Perm (blocksOf false leaves) := by
  unfold fromBlocks at h
  split at h
  · cases h
  rename_i s₀ e
  obtain ⟨hs, rfl, hl⟩ := start_spec e
  obtain ⟨-, h2⟩ := takeLeaves_spec (leaves := leaves) hs (started_used e)
  unfold rebuild at h
  split at h
  · cases h
  rename_i s₁ ht
  obtain ⟨i1, i2, i3⟩ := h2 s₁ ht
  rw [hl] at i3
  split at h
  next hf =>
    cases h
    obtain ⟨j1, j2, j3, j4⟩ := freeLeaves_spec i1 i3
    rw [hf] at j4
    exact ⟨j1, j2.trans i2, by simpa using j3, by simpa using j4⟩
  next => cases h

/-! ## The leaves say all -/

theorem Tree.eq_of_leaves {m : Nat} (t : Tree) : ∀ {t' : Tree} {base o : Nat}, t.WellFormed m o →
    t'.WellFormed m o → 2 ^ o ∣ base →
    (∀ b, b ∈ t.liveBlocks base o ↔ b ∈ t'.liveBlocks base o) →
    (∀ b, b ∈ t.freeBlocks base o ↔ b ∈ t'.freeBlocks base o) → t = t' := by
  -- a leaf that covers the whole range is the whole tree
  have whole : ∀ (t : Tree) {base o : Nat}, t.WellFormed m o → 2 ^ o ∣ base →
      ((⟨base, o⟩ : Block) ∈ t.liveBlocks base o → t = .live) ∧
        ((⟨base, o⟩ : Block) ∈ t.freeBlocks base o → t = .free) := by
    intro t base o hw hd
    cases t with
    | free => simp [liveBlocks]
    | live => simp [freeBlocks]
    | node l u =>
      obtain ⟨ho, hl, hu⟩ := hw
      have small : ∀ b : Block, (Within m base (o - 1) b ∨ Within m (base + 2 ^ (o - 1)) (o - 1) b) →
          b.order ≠ o := by
        rintro b (h | h) <;> have := h.2.2.2.2 <;> omega
      have dl := two_pow_dvd_pred hd
      have du := dvd_upper hd
      simp only [liveBlocks, freeBlocks, List.mem_append]
      exact ⟨fun h => absurd rfl (small ⟨base, o⟩ (h.imp (live_within l hl dl _)
          (live_within u hu du _))),
        fun h => absurd rfl (small ⟨base, o⟩ (h.imp (free_within l hl dl _)
          (free_within u hu du _)))⟩
  induction t with
  | free =>
    intro t' base o _ hw hd _ hf
    exact (((whole t' hw hd).2 ((hf _).mp (by simp [freeBlocks])))).symm
  | live =>
    intro t' base o _ hw hd hl _
    exact (((whole t' hw hd).1 ((hl _).mp (by simp [liveBlocks])))).symm
  | node l u ihl ihu =>
    intro t' base o hw hw' hd hL hF
    cases t' with
    | free => exact (whole _ hw hd).2 ((hF _).mpr (by simp [freeBlocks]))
    | live => exact (whole _ hw hd).1 ((hL _).mpr (by simp [liveBlocks]))
    | node l' u' =>
      obtain ⟨ho, wl, wu⟩ := hw
      obtain ⟨-, wl', wu'⟩ := hw'
      have dl := two_pow_dvd_pred hd
      have du := dvd_upper hd
      have no : ∀ {b : Block}, Within m base (o - 1) b →
          Within m (base + 2 ^ (o - 1)) (o - 1) b → False := by
        intro b h1 h2
        have := Nat.two_pow_pos b.order
        have := h1.2.1; have := h2.1; omega
      simp only [liveBlocks, freeBlocks, List.mem_append] at hL hF
      rw [ihl wl wl' dl
          (fun b => ⟨fun h => ((hL b).mp (.inl h)).resolve_right fun h' =>
              no (live_within l wl dl b h) (live_within u' wu' du b h'),
            fun h => ((hL b).mpr (.inl h)).resolve_right fun h' =>
              no (live_within l' wl' dl b h) (live_within u wu du b h')⟩)
          (fun b => ⟨fun h => ((hF b).mp (.inl h)).resolve_right fun h' =>
              no (free_within l wl dl b h) (free_within u' wu' du b h'),
            fun h => ((hF b).mpr (.inl h)).resolve_right fun h' =>
              no (free_within l' wl' dl b h) (free_within u wu du b h')⟩),
        ihu wu wu' du
          (fun b => ⟨fun h => ((hL b).mp (.inr h)).resolve_left fun h' =>
              no (live_within l' wl' dl b h') (live_within u wu du b h),
            fun h => ((hL b).mpr (.inr h)).resolve_left fun h' =>
              no (live_within l wl dl b h') (live_within u' wu' du b h)⟩)
          (fun b => ⟨fun h => ((hF b).mp (.inr h)).resolve_left fun h' =>
              no (free_within l' wl' dl b h') (free_within u wu du b h),
            fun h => ((hF b).mpr (.inr h)).resolve_left fun h' =>
              no (free_within l wl dl b h') (free_within u' wu' du b h)⟩)]

/-- **Two trees over the same roots with the same leaves are the same tree.** -/
theorem eq_of_leaves {s t : State} (hs : s.Invariant) (ht : t.Invariant)
    (hc : s.config = t.config) (hl : s.live.Perm t.live) (hf : s.free.Perm t.free) : s = t := by
  have hm : s.minOrder = t.minOrder := congrArg Config.minOrder hc
  have hr : s.roots.map (·.1) = t.roots.map (·.1) := congrArg Config.roots hc
  have hlen : s.roots.length = t.roots.length := by simpa using congrArg List.length hr
  have hroot : ∀ i (h : i < s.roots.length), s.roots[i].1 = (t.roots[i]'(hlen ▸ h)).1 := by
    intro i h
    have := List.getElem_of_eq hr (i := i) (by simpa using h)
    simpa using this
  -- a block inside root `i` that is a leaf of some root is one of root `i`
  have own : ∀ {s : State}, s.Invariant → ∀ {i j : Nat} (hi : i < s.roots.length)
      (hj : j < s.roots.length) {b : Block}, b.Inside s.roots[i].1 → b.Inside s.roots[j].1 →
      i = j := by
    intro s hs i j hi hj b h1 h2
    have hpw := List.pairwise_iff_getElem.mp (roots_pairwise hs)
    have := b.size_pos
    rcases Nat.lt_trichotomy i j with h | h | h
    · have := hpw i j hi hj h
      unfold Block.Disjoint Block.Inside Block.stop at *; omega
    · exact h
    · have := hpw j i hj hi h
      unfold Block.Disjoint Block.Inside Block.stop at *; omega
  have side : ∀ {s t : State}, s.Invariant → t.Invariant →
      (hlen : s.roots.length = t.roots.length) →
      (∀ i (h : i < s.roots.length), s.roots[i].1 = (t.roots[i]'(hlen ▸ h)).1) →
      (∀ b, b ∈ s.live → b ∈ t.live) → (∀ b, b ∈ s.free → b ∈ t.free) →
      ∀ i (h : i < s.roots.length), ∀ b,
        (b ∈ s.roots[i].2.liveBlocks s.roots[i].1.offset s.roots[i].1.order →
          b ∈ (t.roots[i]'(hlen ▸ h)).2.liveBlocks s.roots[i].1.offset s.roots[i].1.order) ∧
        (b ∈ s.roots[i].2.freeBlocks s.roots[i].1.offset s.roots[i].1.order →
          b ∈ (t.roots[i]'(hlen ▸ h)).2.freeBlocks s.roots[i].1.offset s.roots[i].1.order) := by
    intro s t hs ht hlen hroot hl hf i h b
    have hi := hs.root (List.getElem_mem h)
    constructor
    · intro hb
      have w := Tree.live_within _ hi.1 hi.2 b hb
      obtain ⟨q, hq, hb'⟩ := mem_live.mp (hl b (mem_live.mpr ⟨_, List.getElem_mem h, hb⟩))
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      have hj' := ht.root (List.getElem_mem hj)
      have w' := Tree.live_within _ hj'.1 hj'.2 b hb'
      obtain rfl := own ht (hlen ▸ h) hj (b := b)
        (by rw [← hroot i h]; exact ⟨w.1, w.2.1⟩) ⟨w'.1, w'.2.1⟩
      rw [hroot i h]; exact hb'
    · intro hb
      have w := Tree.free_within _ hi.1 hi.2 b hb
      obtain ⟨q, hq, hb'⟩ := mem_free.mp (hf b (mem_free.mpr ⟨_, List.getElem_mem h, hb⟩))
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      have hj' := ht.root (List.getElem_mem hj)
      have w' := Tree.free_within _ hj'.1 hj'.2 b hb'
      obtain rfl := own ht (hlen ▸ h) hj (b := b)
        (by rw [← hroot i h]; exact ⟨w.1, w.2.1⟩) ⟨w'.1, w'.2.1⟩
      rw [hroot i h]; exact hb'
  have key : s.roots = t.roots := by
    refine List.ext_getElem hlen fun i h1 h2 => Prod.ext (hroot i h1) ?_
    have hi := hs.root (List.getElem_mem h1)
    have hj := ht.root (List.getElem_mem h2)
    rw [← hroot i h1, ← hm] at hj
    have a := side hs ht hlen hroot (fun b => (hl.mem_iff).mp) (fun b => (hf.mem_iff).mp) i h1
    have b := side ht hs hlen.symm (fun i h => (hroot i (hlen ▸ h)).symm)
      (fun b => (hl.mem_iff).mpr) (fun b => (hf.mem_iff).mpr) i h2
    rw [← hroot i h1] at b
    exact Tree.eq_of_leaves _ hi.1 hj.1 hi.2 (fun x => ⟨(a x).1, (b x).1⟩)
      (fun x => ⟨(a x).2, (b x).2⟩)
  cases s; cases t; simp only at hm key; rw [hm, key]

/-- **The leaves of a tree give that tree back,** in whatever order they are listed. This is
for every state that satisfies the invariant, so for every one that can be reached. -/
theorem fromBlocks_leaves {s : State} (hs : s.Invariant) {leaves : List Leaf}
    (h : leaves.Perm s.leaves) : fromBlocks s.config leaves = .ok s := by
  have hp : (leaves.map (·.block)).Perm (s.live ++ s.free) := by
    refine (h.map _).trans (.of_eq ?_)
    simp [State.leaves, Function.comp_def]
  have hb : ∀ v, (blocksOf v leaves).Perm (blocksOf v s.leaves) := fun v => (h.filter _).map _
  have all : ∀ l : List Block, l.filter (fun _ => true) = l := fun l => by simp
  have none : ∀ l : List Block, l.filter (fun _ => false) = [] := fun l => by simp
  have ht : blocksOf true s.leaves = s.live := by
    simp [blocksOf, State.leaves, List.filter_map, Function.comp_def, all, none]
  have hf : blocksOf false s.leaves = s.free := by
    simp [blocksOf, State.leaves, List.filter_map, Function.comp_def, all, none]
  obtain ⟨t, e⟩ := (fromBlocks_accepts_iff s.config leaves).mpr
    ⟨hs.1, fun b hb => by
        rcases List.mem_append.mp (hp.subset hb) with h | h
        · have := live_geometry hs h; exact ⟨this.1, this.2.2, this.2.1⟩
        · have := free_geometry hs h; exact ⟨this.1, this.2.2, this.2.1⟩,
      (hp.pairwise_iff fun h => Block.Disjoint.symm h).mpr (List.pairwise_append.mpr
        ⟨live_pairwise hs, (free_pairwise hs).imp fun h => .inl h,
          fun a ha b hb => (free_disjoint_live hs hb ha).symm⟩),
      fun r hr x h1 h2 => by
        obtain ⟨b, hb, h⟩ := leaf_at hs hr h1 h2
        exact ⟨b, hp.symm.subset (List.mem_append.mpr hb), h⟩⟩
  obtain ⟨i1, i2, i3, i4⟩ := fromBlocks_spec e
  rw [e, eq_of_leaves i1 hs i2 (ht ▸ i3.trans (hb true)) (hf ▸ i4.trans (hb false))]

end Cada.BlockTree

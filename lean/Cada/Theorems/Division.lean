-- SPDX-License-Identifier: MIT
import Cada.Theorems.Admission

/-!
# What dividing blocks costs

For a grant, every block of the tree is one kernel object: a split makes two and a merge
deletes two. So a caller that must not run out of objects or of places to name them needs
three facts, and they are proved here.

* **What there is.** `State.blocks` lists every block, and any two are nested or share no
  byte. There are two for each divided block and one for each root, and `commit_nodes`
  says how each step changes that.
* **The most there can be.** `nodes_le` bounds the divided blocks by the configuration.
* **What a request needs.** `splits` gives the exact number of splits that a list of
  demands takes. The number does not depend on their order. While the demands
  are driven through the kernel one after another, no merge is asked for and the number
  still to make goes down by one with each split.
-/

namespace Cada.BlockTree

namespace Tree

theorem blocks_length (t : Tree) : ∀ {base o : Nat},
    (t.blocks base o).length = 2 * t.nodes + 1 := by
  induction t with
  | free | live => intros; rfl
  | node l u ihl ihu =>
    intro base o
    simp only [blocks, List.length_cons, List.length_append, ihl, ihu, nodes]; omega

theorem leaves_length (t : Tree) : ∀ {base o : Nat},
    (t.liveBlocks base o).length + (t.freeBlocks base o).length = t.nodes + 1 := by
  induction t with
  | free | live => intros; rfl
  | node l u ihl ihu =>
    intro base o
    have h1 := ihl (base := base) (o := o - 1)
    have h2 := ihu (base := base + 2 ^ (o - 1)) (o := o - 1)
    simp only [liveBlocks, freeBlocks, List.length_append, nodes]; omega

theorem leaf_mem_blocks (t : Tree) : ∀ {base o : Nat} {b : Block},
    b ∈ t.liveBlocks base o ∨ b ∈ t.freeBlocks base o → b ∈ t.blocks base o := by
  induction t with
  | free | live => intro base o b h; simpa [liveBlocks, freeBlocks, blocks] using h
  | node l u ihl ihu =>
    intro base o b h
    simp only [liveBlocks, freeBlocks, List.mem_append] at h
    refine List.mem_cons_of_mem _ (List.mem_append.mpr ?_)
    rcases h with (h | h) | (h | h)
    · exact .inl (ihl (.inl h))
    · exact .inr (ihu (.inl h))
    · exact .inl (ihl (.inr h))
    · exact .inr (ihu (.inr h))

theorem blocks_within {m : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o →
    2 ^ o ∣ base → ∀ b ∈ t.blocks base o, Within m base o b := by
  induction t with
  | free | live =>
    intro base o hw hd b hb
    rw [List.mem_singleton.mp hb]
    exact ⟨Nat.le_refl _, Nat.le_refl _, hd, hw, Nat.le_refl _⟩
  | node l u ihl ihu =>
    intro base o ⟨ho, hl, hu⟩ hd b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨Nat.le_refl _, Nat.le_refl _, hd, Nat.le_of_lt ho, Nat.le_refl _⟩
    · rcases List.mem_append.mp hb with hb | hb
      · exact (ihl hl (two_pow_dvd_pred hd) b hb).lower (by omega)
      · exact (ihu hu (dvd_upper hd) b hb).upper (by omega)

end Tree

/-- Of two blocks of a tree, listed in this order, the second is a smaller part of the
first or shares no byte with it. -/
def Block.Nested (a b : Block) : Prop := (b.Inside a ∧ b.order < a.order) ∨ a.Disjoint b

namespace Tree

theorem blocks_nested {m : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o →
    2 ^ o ∣ base → (t.blocks base o).Pairwise Block.Nested := by
  induction t with
  | free | live => intros; exact List.pairwise_singleton ..
  | node l u ihl ihu =>
    intro base o ⟨ho, hl, hu⟩ hd
    have hdl := two_pow_dvd_pred hd
    have hdu := dvd_upper hd
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_,
      List.pairwise_append.mpr ⟨ihl hl hdl, ihu hu hdu, fun a ha b hb => ?_⟩⟩
    · rcases List.mem_append.mp hb with hb | hb
      · have h := blocks_within l hl hdl b hb
        have := h.2.2.2.2
        have h := h.lower (o := o) (by omega)
        exact .inl ⟨⟨h.1, h.2.1⟩, by simp only; omega⟩
      · have h := blocks_within u hu hdu b hb
        have := h.2.2.2.2
        have h := h.upper (o := o) (by omega)
        exact .inl ⟨⟨h.1, h.2.1⟩, by simp only; omega⟩
    · exact .inr (halves_disjoint (blocks_within l hl hdl a ha) (blocks_within u hu hdu b hb))

/-- An update rewrites the blocks of one subtree in place. -/
theorem update_blocks {target : Block} {f : Tree → Option Tree} (t : Tree) :
    ∀ {base o : Nat} {t' : Tree}, t.update target f base o = some t' →
    ∃ v v', f v = some v' ∧ ∃ l₁ l₂,
      t.blocks base o = l₁ ++ v.blocks target.offset target.order ++ l₂ ∧
      t'.blocks base o = l₁ ++ v'.blocks target.offset target.order ++ l₂ := by
  induction t with
  | free | live =>
    intro base o t' h
    unfold update at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨_, _, h, [], [], by simp⟩
    · cases h
  | node l u ihl ihu =>
    intro base o t' h
    unfold update at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨_, _, h, [], [], by simp⟩
    · dsimp only at h
      split at h
      · obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨v, v', hf, a, b, h1, h2⟩ := ihl hl'
        exact ⟨v, v', hf, ⟨base, o⟩ :: a, b ++ u.blocks (base + 2 ^ (o - 1)) (o - 1),
          by simp [blocks, h1], by simp [blocks, h2]⟩
      · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨v, v', hf, a, b, h1, h2⟩ := ihu hu'
        exact ⟨v, v', hf, ⟨base, o⟩ :: (l.blocks base (o - 1) ++ a), b,
          by simp [blocks, h1], by simp [blocks, h2]⟩

end Tree

/-! ## Every block there is -/

/-- Two blocks for each divided one, and the roots. -/
theorem blocks_length (s : State) : s.blocks.length = 2 * s.nodes + s.roots.length := by
  unfold State.blocks State.nodes
  induction s.roots with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.length_append, Tree.blocks_length, ih, List.map_cons,
      List.sum_cons, List.length_cons]; omega

/-- A tree that nobody has divided has its roots for blocks, and no other. -/
theorem started_blocks {c : Config} {tree : State}
    (h : start c = .ok tree) : tree.nodes = 0 ∧ tree.roots.length = c.roots.length := by
  unfold start at h
  split at h
  · cases h
    simp only [State.nodes, List.map_map, List.length_map, and_true]
    induction c.roots with
    | nil => rfl
    | cons _ _ ih => simpa [Tree.nodes] using ih
  · cases h

/-- The blocks that are not divided. -/
theorem leaves_length (s : State) :
    s.live.length + s.free.length = s.nodes + s.roots.length := by
  unfold State.live State.free State.nodes
  induction s.roots with
  | nil => rfl
  | cons p rest ih =>
    simp only at ih
    have := Tree.leaves_length p.2 (base := p.1.offset) (o := p.1.order)
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      List.length_cons]; omega

theorem mem_blocks {s : State} {b : Block} :
    b ∈ s.blocks ↔ ∃ p ∈ s.roots, b ∈ p.2.blocks p.1.offset p.1.order := by
  simp [State.blocks, List.mem_flatMap]

/-- The live and the free blocks are among them. -/
theorem leaf_mem_blocks {s : State} {b : Block} (h : b ∈ s.live ∨ b ∈ s.free) :
    b ∈ s.blocks := by
  rcases h with h | h
  · obtain ⟨p, hp, h⟩ := mem_live.mp h
    exact mem_blocks.mpr ⟨p, hp, Tree.leaf_mem_blocks _ (.inl h)⟩
  · obtain ⟨p, hp, h⟩ := mem_free.mp h
    exact mem_blocks.mpr ⟨p, hp, Tree.leaf_mem_blocks _ (.inr h)⟩

/-- Every block is aligned, inside a root and at least the smallest size. -/
theorem blocks_geometry {s : State} (hs : s.Invariant) {b : Block} (hb : b ∈ s.blocks) :
    b.Aligned ∧ (∃ r ∈ s.config.roots, b.Inside r) ∧ s.minOrder ≤ b.order := by
  obtain ⟨p, hp, hb⟩ := mem_blocks.mp hb
  have h := Tree.blocks_within p.2 (hs.root hp).1 (hs.root hp).2 b hb
  exact ⟨Nat.mod_eq_zero_of_dvd h.2.2.1, ⟨p.1, List.mem_map_of_mem hp, h.1, h.2.1⟩, h.2.2.2.1⟩

/-- Of any two blocks one is a smaller part of the other, or they share no byte. In
particular none is listed twice. -/
theorem blocks_nested {s : State} (hs : s.Invariant) : s.blocks.Pairwise Block.Nested := by
  have key : ∀ rs : List (Block × Tree), (∀ q ∈ rs, q.2.WellFormed s.minOrder q.1.order ∧
      2 ^ q.1.order ∣ q.1.offset) → rs.Pairwise (fun a b => a.1.Disjoint b.1) →
      (rs.flatMap fun (r, t) => t.blocks r.offset r.order).Pairwise Block.Nested := by
    intro rs
    induction rs with
    | nil => intros; exact .nil
    | cons q rest ih =>
      intro hw hp
      obtain ⟨hq, hrest⟩ := List.pairwise_cons.mp hp
      have hwq := hw q (List.mem_cons_self ..)
      rw [List.flatMap_cons]
      refine List.pairwise_append.mpr ⟨Tree.blocks_nested q.2 hwq.1 hwq.2,
        ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hrest, fun a ha b hb => .inr ?_⟩
      obtain ⟨p, hp, hb⟩ := List.mem_flatMap.mp hb
      have hwp := hw p (List.mem_cons_of_mem _ hp)
      have h1 := Tree.blocks_within q.2 hwq.1 hwq.2 a ha
      have h2 := Tree.blocks_within p.2 hwp.1 hwp.2 b hb
      exact (Block.Disjoint.mono ⟨h1.1, h1.2.1⟩
        (Block.Disjoint.mono ⟨h2.1, h2.2.1⟩ (hq p hp).symm).symm)
  exact key s.roots (fun q hq => hs.root hq) (roots_pairwise hs)

theorem updateRoots_blocks {target : Block} {f : Tree → Option Tree} :
    ∀ {rs rs' : List (Block × Tree)}, updateRoots target f rs = some rs' →
    ∃ v v', f v = some v' ∧ ∃ l₁ l₂,
      (rs.flatMap fun (r, t) => t.blocks r.offset r.order) =
        l₁ ++ v.blocks target.offset target.order ++ l₂ ∧
      (rs'.flatMap fun (r, t) => t.blocks r.offset r.order) =
        l₁ ++ v'.blocks target.offset target.order ++ l₂ := by
  intro rs
  induction rs with
  | nil => intro rs' h; cases h
  | cons q rest ih =>
    intro rs' h
    obtain ⟨r, t⟩ := q
    unfold updateRoots at h
    split at h
    · rename_i t' ht
      cases h
      obtain ⟨v, v', hf, a, b, h1, h2⟩ := Tree.update_blocks t ht
      exact ⟨v, v', hf, a, b ++ rest.flatMap fun (r, t) => t.blocks r.offset r.order,
        by simp [h1], by simp [h2]⟩
    · obtain ⟨rs₁, hrs, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨v, v', hf, a, b, h1, h2⟩ := ih hrs
      exact ⟨v, v', hf, t.blocks r.offset r.order ++ a, b, by simp [h1], by simp [h2]⟩

/-- How an accepted step changes the set of blocks: a split adds the two halves, a merge
removes them, and nothing else changes it. -/
theorem commit_blocks {s s' : State} {step : Step} (h : commit s step = .ok s') :
    match step with
    | .split b => s'.blocks.Perm (b.lower :: b.upper :: s.blocks)
    | .merge p => s.blocks.Perm (p.lower :: p.upper :: s'.blocks)
    | _ => s'.blocks = s.blocks := by
  unfold commit at h
  split at h
  case h_2 => cases h
  rename_i roots hr
  cases h
  obtain ⟨v, v', hf, a, b, h1, h2⟩ := updateRoots_blocks hr
  change s.blocks = _ at h1
  change State.blocks { s with roots } = _ at h2
  have two : ∀ (p x y : Block), (a ++ [p, x, y] ++ b).Perm (x :: y :: (a ++ [p] ++ b)) := by
    intro p x y
    have e : a ++ [p, x, y] ++ b = (a ++ [p]) ++ x :: y :: b := by simp
    rw [e]
    exact List.perm_middle.trans (List.perm_middle.cons _)
  cases step with
  | take c | release c =>
    cases v <;> simp [Step.apply] at hf
    subst hf
    simp only [h1, h2, Tree.blocks]
  | split c =>
    cases v <;> simp [Step.apply] at hf
    obtain ⟨-, rfl⟩ := hf
    simp only [h1, h2, Tree.blocks, Step.target]
    exact two _ _ _
  | merge c =>
    have hh : v = .node .free .free ∧ v' = .free := by
      unfold Step.apply at hf; split at hf <;> simp_all
    obtain ⟨rfl, rfl⟩ := hh
    simp only [h1, h2, Tree.blocks, Step.target]
    exact two _ _ _

/-! ## How many are divided -/

theorem roots_length {s s' : State} (h : s'.config = s.config) :
    s'.roots.length = s.roots.length := by
  have := congrArg (fun c => c.roots.length) h
  simpa [State.config] using this

/-- An accepted split divides one block more, a merge one fewer, and no other step
changes the number. -/
theorem commit_nodes {s s' : State} {step : Step} (hs : s.Invariant)
    (h : commit s step = .ok s') :
    match step with
    | .split _ => s'.nodes = s.nodes + 1
    | .merge _ => s'.nodes + 1 = s.nodes
    | _ => s'.nodes = s.nodes := by
  have hr := roots_length (commit_spec hs h).2.1
  have hb := commit_blocks h
  have h1 := blocks_length s
  have h2 := blocks_length s'
  cases step with
  | take b | release b => simp only at hb ⊢; rw [hb] at h2; omega
  | split b | merge b =>
    simp only at hb ⊢
    have := hb.length_eq
    simp only [List.length_cons] at this; omega

/-- However the blocks were taken, no more than `Config.maxNodes` are divided. -/
theorem nodes_le {s : State} (hs : s.Invariant) : s.nodes ≤ s.config.maxNodes := by
  have key : ∀ rs : List (Block × Tree), (∀ q ∈ rs, q.2.WellFormed s.minOrder q.1.order) →
      (rs.map (·.2.nodes)).sum ≤
        ((rs.map (·.1)).map fun r => 2 ^ (r.order - s.minOrder) - 1).sum := by
    intro rs
    induction rs with
    | nil => intros; exact Nat.le_refl _
    | cons q rest ih =>
      intro hw
      have h1 := Tree.nodes_lt q.2 (hw q (List.mem_cons_self ..))
      have h2 := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons]; omega
  exact key s.roots fun q hq => (hs.root hq).1

/-! ## What a list of demands needs -/

/-- The order of the list does not matter. -/
theorem splits_perm {s : State} {as bs : List Demand} (h : as.Perm bs) :
    splits s as = splits s bs := by
  have hd : ∀ k, demandsOf as k = demandsOf bs k := fun k => (h.map _).count_eq k
  have hS : ∀ k, splitsAt s as k = splitsAt s bs k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [splitsAt, hd, ih]
  have ht : topOrder s as = topOrder s bs :=
    h.foldr_eq' (fun x _ y _ z => by omega) _
  have hf : splitsAt s as = splitsAt s bs := funext hS
  unfold splits
  rw [h.any_eq, ht, hf]

theorem le_topOrder (s : State) (ds : List Demand) :
    s.config.maxOrder ≤ topOrder s ds ∧ ∀ d ∈ ds, d.order ≤ topOrder s ds := by
  unfold topOrder
  induction ds with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons a rest ih =>
    simp only [List.foldr_cons]
    refine ⟨by omega, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · omega
    · have := ih.2 d hd; omega

theorem demandsOf_zero {ds : List Demand} {k : Nat} (h : ∀ d ∈ ds, d.order < k) :
    demandsOf ds k = 0 := by
  refine List.count_eq_zero.mpr fun hk => ?_
  obtain ⟨d, hd, e⟩ := List.mem_map.mp hk
  have := h d hd; omega

theorem freeAt_zero {s : State} {k : Nat} (h : ∀ b ∈ s.free, b.order ≠ k) : s.freeAt k = 0 := by
  refine List.count_eq_zero.mpr fun hk => ?_
  obtain ⟨b, hb, e⟩ := List.mem_map.mp hk
  exact h b hb e

theorem free_order_le {s : State} (hs : s.Invariant) {b : Block} (hb : b ∈ s.free) :
    b.order ≤ s.config.maxOrder := by
  obtain ⟨-, ⟨r, hr, hi⟩, -⟩ := free_geometry hs hb
  exact Nat.le_trans (Block.Inside.order_le hi) (Config.le_maxOrder hr)

/-- Above every root and demand, blocks to divide stay wanted, or stay unwanted. -/
theorem splitsAt_above {s : State} (hs : s.Invariant) {ds : List Demand} {t : Nat}
    (ht : topOrder s ds < t) : ∀ n, splitsAt s ds (t + n) = 0 ↔ splitsAt s ds t = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h1, h2⟩ := le_topOrder s ds
    have hd : demandsOf ds (t + n) = 0 := demandsOf_zero fun d hd => by have := h2 d hd; omega
    have hf : s.freeAt (t + n) = 0 := freeAt_zero fun b hb e => by
      have := free_order_le hs hb; omega
    rw [← ih, ← Nat.add_assoc]
    simp only [splitsAt, hd, hf]; omega

theorem sum_range_succ (f : Nat → Nat) (n : Nat) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  simp [List.range_succ]

/-- `splits`, with any limit that is no root's and no demand's order. -/
theorem splits_ok {s : State} (hs : s.Invariant) {ds : List Demand} {t : Nat}
    (ht : topOrder s ds ≤ t) (n : Nat) : splits s ds = .ok n ↔
      (∀ d ∈ ds, s.minOrder ≤ d.order) ∧ splitsAt s ds (t + 1) = 0 ∧
        n = ((List.range (t + 1)).map (splitsAt s ds)).sum := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le ht
  have habove := splitsAt_above hs (Nat.lt_succ_self (topOrder s ds))
  have hz := habove e
  rw [show (topOrder s ds).succ + e = topOrder s ds + e + 1 by omega] at hz
  have hsum : splitsAt s ds (topOrder s ds + 1) = 0 → ∀ e,
      ((List.range (topOrder s ds + e + 1)).map (splitsAt s ds)).sum =
        ((List.range (topOrder s ds + 1)).map (splitsAt s ds)).sum := by
    intro h0 e
    induction e with
    | zero => rfl
    | succ e ih =>
      have := (habove e).mpr h0
      rw [show topOrder s ds + (e + 1) + 1 = topOrder s ds + e + 1 + 1 by omega, sum_range_succ,
        ih, show topOrder s ds + e + 1 = (topOrder s ds).succ + e by omega, this]; rfl
  unfold splits
  split
  · rename_i h
    simp only [List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨d, hd, h⟩ := h
    simp only [reduceCtorEq, false_iff]
    exact fun h' => absurd (h'.1 d hd) (by omega)
  · rename_i h
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, Nat.not_lt] at h
    split
    · rename_i h0
      rw [hz, hsum h0 e, Except.ok.injEq]
      exact ⟨fun hn => ⟨h, h0, hn.symm⟩, fun hn => hn.2.2.symm⟩
    · rename_i h0
      simp only [reduceCtorEq, false_iff]
      exact fun h' => h0 (hz.mp h'.2.1)

theorem splits_nil {s : State} (hs : s.Invariant) : splits s [] = .ok 0 := by
  have h : ∀ k, splitsAt s [] k = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [splitsAt, demandsOf, ih, List.map_nil, List.count_nil]; omega
  refine (splits_ok hs (Nat.le_refl _) 0).mpr ⟨by simp, h _, ?_⟩
  rw [show splitsAt s [] = fun _ => 0 from funext h]
  generalize topOrder s [] + 1 = n
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]

theorem demandsOf_cons (d : Demand) (ds : List Demand) (k : Nat) :
    demandsOf (d :: ds) k = demandsOf ds k + if d.order = k then 1 else 0 := by
  simp [demandsOf, List.count_cons]

/-- Where a demand finds no free block, blocks of every larger order must be divided. -/
theorem splitsAt_pos {s : State} {ds : List Demand} {k j : Nat} (hd : 0 < demandsOf ds k)
    (hf : ∀ i, k ≤ i → i < j → s.freeAt i = 0) : ∀ i, k < i → i ≤ j → 0 < splitsAt s ds i := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro h1 h2
    have h3 := hf i (by omega) (by omega)
    simp only [splitsAt, h3]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h1) with rfl | h
    · omega
    · have := ih h (by omega); omega

/-- Taking a free block for a demand of its order leaves the same splits to make. -/
theorem splitsAt_take {s s' : State} {d : Demand} {ds : List Demand} {b : Block}
    (hb : b.order = d.order) (hf : s.free.Perm (b :: s'.free)) :
    ∀ k, splitsAt s' ds k = splitsAt s (d :: ds) k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : s.freeAt k = s'.freeAt k + if d.order = k then 1 else 0 := by
      rw [State.freeAt, (hf.map (·.order)).count_eq k]
      simp [State.freeAt, List.count_cons, hb]
    simp only [splitsAt, demandsOf_cons, h1, ih]
    split <;> omega

/-- Dividing the smallest block that is large enough for a demand takes one from the
splits to make. -/
theorem splitsAt_split {s s' : State} {ds : List Demand} {b : Block} {k : Nat} {rest : List Block}
    (hd : 0 < demandsOf ds k) (hk : k < b.order) (hn : ∀ i, k ≤ i → i < b.order → s.freeAt i = 0)
    (h1 : s.free.Perm (b :: rest)) (h2 : s'.free.Perm (b.lower :: b.upper :: rest)) :
    ∀ i, splitsAt s ds i = splitsAt s' ds i + if i = b.order then 1 else 0 := by
  have hpos := splitsAt_pos hd hn
  have hf : ∀ i, s'.freeAt i + (if i = b.order then 1 else 0) =
      s.freeAt i + if i + 1 = b.order then 2 else 0 := by
    intro i
    rw [State.freeAt, State.freeAt, (h1.map (·.order)).count_eq i, (h2.map (·.order)).count_eq i]
    simp only [List.map_cons, List.count_cons, Block.lower, Block.upper, beq_iff_eq]
    by_cases h3 : i = b.order
    · have : ¬ b.order - 1 = b.order := by omega
      subst h3; simp [this]
    · by_cases h4 : i + 1 = b.order
      · have : b.order - 1 = i := by omega
        simp [h3, h4, this, Ne.symm h3]
      · have : ¬ b.order - 1 = i := by omega
        simp [h3, h4, this, Ne.symm h3]
  intro i
  induction i with
  | zero => simp only [splitsAt]; split <;> omega
  | succ i ih =>
    have hfi := hf i
    simp only [splitsAt]
    by_cases h : i + 1 = b.order
    · have h0 := hn i (by omega) (by omega)
      have hneed : 0 < demandsOf ds i + splitsAt s ds i := by
        rcases Nat.eq_or_lt_of_le (show k ≤ i by omega) with rfl | hlt
        · omega
        · have := hpos i hlt (by omega); omega
      rw [ite_eq_left h]
      rw [ite_eq_left h, ite_eq_right (show ¬ i = b.order by omega)] at hfi
      rw [ite_eq_right (show ¬ i = b.order by omega)] at ih
      omega
    · rw [ite_eq_right h]
      rw [ite_eq_right h] at hfi
      by_cases h' : i = b.order
      · rw [ite_eq_left h'] at hfi ih; omega
      · rw [ite_eq_right h'] at hfi ih
        rw [show s'.freeAt i = s.freeAt i by omega, show splitsAt s' ds i = splitsAt s ds i by omega]
        rfl

theorem sum_range_bump {f g : Nat → Nat} {j : Nat}
    (h : ∀ i, f i = g i + if i = j then 1 else 0) : ∀ n, ((List.range n).map f).sum =
      ((List.range n).map g).sum + if j < n then 1 else 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, h n]
    split <;> split <;> split <;> omega

theorem topOrder_congr {s s' : State} (h : s'.config = s.config) (ds : List Demand) :
    topOrder s' ds = topOrder s ds := by unfold topOrder; rw [h]

/-! ## Splits and yes or no -/

/-- Bytes in the free blocks of order at least `k`, as divided at present. -/
def State.freeBytes (s : State) (k : Nat) : Nat := bytes (s.free.filter (k ≤ ·.order))

/-- Bytes in the blocks of these orders, of order `k` or more. -/
def orderBytes (os : List Nat) (k : Nat) : Nat := ((os.filter (k ≤ ·)).map (2 ^ ·)).sum

theorem orderBytes_step (os : List Nat) (k : Nat) :
    orderBytes os k = os.count k * 2 ^ k + orderBytes os (k + 1) := by
  unfold orderBytes
  induction os with
  | nil => simp
  | cons a rest ih =>
    rw [List.filter_cons, List.filter_cons, List.count_cons]
    rcases Nat.lt_trichotomy a k with h | rfl | h
    · simp [show ¬ k ≤ a by omega, show ¬ k + 1 ≤ a by omega, show ¬ a = k by omega, ih]
    · simp [show ¬ a + 1 ≤ a by omega, ih, Nat.add_mul]; omega
    · simp [show k ≤ a by omega, show k + 1 ≤ a by omega, show ¬ a = k by omega, ih]; omega

theorem orderBytes_dvd (os : List Nat) (k : Nat) : 2 ^ k ∣ orderBytes os k := by
  unfold orderBytes
  induction os with
  | nil => simp
  | cons a rest ih =>
    rw [List.filter_cons]
    split
    · rename_i h
      rw [List.map_cons, List.sum_cons]
      exact Nat.dvd_add (Nat.pow_dvd_pow 2 (by simpa using h)) ih
    · exact ih

theorem orderBytes_zero {os : List Nat} {k : Nat} (h : ∀ o ∈ os, o < k) : orderBytes os k = 0 := by
  unfold orderBytes
  rw [List.filter_eq_nil_iff.mpr fun o ho => by have := h o ho; simp; omega]; rfl

theorem demandBytes_eq (ds : List Demand) (k : Nat) :
    demandBytes k ds = orderBytes (ds.map (·.order)) k := by
  simp [demandBytes, orderBytes, List.filter_map, Function.comp_def]

theorem freeBytes_eq (s : State) (k : Nat) :
    s.freeBytes k = orderBytes (s.free.map (·.order)) k := by
  simp [State.freeBytes, orderBytes, bytes, List.filter_map, Function.comp_def,
    show Block.size = fun b => 2 ^ b.order from rfl]

/-- Splits alone are enough exactly when, for each order, the free blocks at least that
large hold as many bytes as the demands at least that large ask for. -/
theorem splits_isOk {s : State} (hs : s.Invariant) (ds : List Demand) :
    (∃ n, splits s ds = .ok n) ↔
      ∀ d ∈ ds, s.minOrder ≤ d.order ∧ demandBytes d.order ds ≤ s.freeBytes d.order := by
  obtain ⟨t1, t2⟩ := le_topOrder s ds
  have hW : ∀ k, topOrder s ds < k → demandBytes k ds = 0 := fun k hk => by
    rw [demandBytes_eq]
    refine orderBytes_zero fun o ho => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ho
    have := t2 d hd; omega
  have key : ∀ i k, k + i = topOrder s ds + 1 →
      (splitsAt s ds (topOrder s ds + 1) = 0 ↔
        splitsAt s ds k * 2 ^ k + demandBytes k ds ≤ s.freeBytes k ∧
          ∀ j, k < j → demandBytes j ds ≤ s.freeBytes j) := by
    intro i
    induction i with
    | zero =>
      intro k hk
      have hk : k = topOrder s ds + 1 := by omega
      subst hk
      have hF : s.freeBytes (topOrder s ds + 1) = 0 := by
        rw [freeBytes_eq]
        refine orderBytes_zero fun o ho => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ho
        have := free_order_le hs hb; omega
      rw [hW _ (Nat.lt_succ_self _), hF]
      have hp := Nat.two_pow_pos (topOrder s ds + 1)
      constructor
      · intro h; rw [h]
        exact ⟨by omega, fun j hj => by rw [hW j (by omega)]; exact Nat.zero_le _⟩
      · rintro ⟨h, -⟩
        rcases Nat.eq_zero_or_pos (splitsAt s ds (topOrder s ds + 1)) with h0 | h0
        · exact h0
        · have := Nat.mul_le_mul h0 hp; omega
    | succ i ih =>
      intro k hk
      rw [ih (k + 1) (by omega)]
      have e1 : demandBytes k ds = demandsOf ds k * 2 ^ k + demandBytes (k + 1) ds := by
        rw [demandBytes_eq, demandBytes_eq, orderBytes_step]; rfl
      have e2 : s.freeBytes k = s.freeAt k * 2 ^ k + s.freeBytes (k + 1) := by
        rw [freeBytes_eq, freeBytes_eq, orderBytes_step]; rfl
      obtain ⟨w, hw⟩ : 2 ^ (k + 1) ∣ demandBytes (k + 1) ds := by
        rw [demandBytes_eq]; exact orderBytes_dvd ..
      obtain ⟨u, hu⟩ : 2 ^ (k + 1) ∣ s.freeBytes (k + 1) := by
        rw [freeBytes_eq]; exact orderBytes_dvd ..
      have hp := Nat.two_pow_pos k
      have cancel : ∀ a b : Nat, a * 2 ^ k ≤ b * 2 ^ k ↔ a ≤ b := fun a b =>
        Nat.mul_le_mul_right_iff hp
      have p2 : ∀ a, a * 2 ^ (k + 1) = 2 * a * 2 ^ k := fun a => by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k), ← Nat.mul_assoc, Nat.mul_comm a]
      rw [Nat.mul_comm, p2] at hw hu
      have a1 : splitsAt s ds (k + 1) * 2 ^ (k + 1) + demandBytes (k + 1) ds ≤
          s.freeBytes (k + 1) ↔ 2 * splitsAt s ds (k + 1) + 2 * w ≤ 2 * u := by
        rw [p2, hw, hu, ← Nat.add_mul, cancel]
      have a2 : splitsAt s ds k * 2 ^ k + demandBytes k ds ≤ s.freeBytes k ↔
          splitsAt s ds k + (demandsOf ds k + 2 * w) ≤ s.freeAt k + 2 * u := by
        rw [e1, e2, hw, hu, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, cancel]
      have a3 : demandBytes (k + 1) ds ≤ s.freeBytes (k + 1) ↔ 2 * w ≤ 2 * u := by
        rw [hw, hu, cancel]
      rw [a1, a2]
      have e3 : splitsAt s ds (k + 1) =
        (demandsOf ds k + splitsAt s ds k - s.freeAt k + 1) / 2 := rfl
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by omega, fun j hj => ?_⟩
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hj
        · exact a3.mpr (by omega)
        · exact h2 j hj
      · rintro ⟨h1, h2⟩
        have := a3.mp (h2 (k + 1) (by omega))
        exact ⟨by omega, fun j hj => h2 j (by omega)⟩
  have all : splitsAt s ds (topOrder s ds + 1) = 0 ↔ ∀ j, demandBytes j ds ≤ s.freeBytes j := by
    rw [key _ 0 (Nat.zero_add _)]
    simp only [splitsAt, Nat.zero_mul, Nat.zero_add]
    constructor
    · rintro ⟨h1, h2⟩ j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact h1
      · exact h2 j hj
    · exact fun h => ⟨h 0, fun j _ => h j⟩
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨h1, h2, -⟩ := (splits_ok hs (Nat.le_refl _) n).mp h
    exact fun d hd => ⟨h1 d hd, all.mp h2 _⟩
  · intro h
    refine ⟨_, (splits_ok hs (Nat.le_refl _) _).mpr ⟨fun d hd => (h d hd).1, all.mpr ?_, rfl⟩⟩
    -- between two orders that are asked for, the demand stays and the free bytes only fall
    have down : ∀ i j, j + i = topOrder s ds + 1 → demandBytes j ds ≤ s.freeBytes j := by
      intro i
      induction i with
      | zero => intro j hj; rw [hW j (by omega)]; exact Nat.zero_le _
      | succ i ih =>
        intro j hj
        by_cases hd : ∃ d ∈ ds, d.order = j
        · obtain ⟨d, hd, rfl⟩ := hd; exact (h d hd).2
        · have h0 : (ds.map (·.order)).count j = 0 := List.count_eq_zero.mpr fun hk => by
            obtain ⟨d, h1, h2⟩ := List.mem_map.mp hk; exact hd ⟨d, h1, h2⟩
          have := ih (j + 1) (by omega)
          rw [demandBytes_eq, orderBytes_step, h0, ← demandBytes_eq, freeBytes_eq,
            orderBytes_step, ← freeBytes_eq]
          omega
    intro j
    rcases Nat.lt_or_ge (topOrder s ds) j with hj | hj
    · rw [hW j hj]; exact Nat.zero_le _
    · exact down (topOrder s ds + 1 - j) j (by omega)

/-- With no merge left to make, the wholly free regions are the free blocks. -/
theorem Tree.regions_merged {k : Nat} (t : Tree) : ∀ {base o : Nat},
    t.firstMerge base o = none →
      t.regions k base o = (t.freeBlocks base o).filter (k ≤ ·.order) := by
  induction t with
  | free => intro base o _; simp [regions, isFree, freeBlocks, List.filter_cons]
  | live => intro base o _; simp [regions, isFree, freeBlocks]
  | node l u ihl ihu =>
    intro base o h
    have hf : ¬ (node l u).isFree = true := fun hf => by have := firstMerge_none hf h; cases this
    have hb : ¬ (l = .free ∧ u = .free) := by rintro ⟨rfl, rfl⟩; exact hf rfl
    rw [show (node l u).firstMerge base o = (l.firstMerge base (o - 1)).or
      (u.firstMerge (base + 2 ^ (o - 1)) (o - 1)) by
        cases l <;> cases u <;> simp_all [firstMerge], Option.or_eq_none_iff] at h
    unfold regions
    rw [ite_eq_right hf, freeBlocks, List.filter_append, ← ihl h.1, ← ihu h.2]

/-- Once `nextMerge` finds nothing, `splits` says yes whenever `fits` does. -/
theorem splits_of_merged {s : State} (hs : s.Invariant) (hm : nextMerge s = none)
    {ds : List Demand} (h : fits s ds = .ok ()) : ∃ n, splits s ds = .ok n := by
  refine (splits_isOk hs ds).mpr fun d hd => ?_
  have : s.regions d.order = s.free.filter (d.order ≤ ·.order) := by
    have key : ∀ rs : List (Block × Tree),
        rs.findSome? (fun (r, t) => t.firstMerge r.offset r.order) = none →
        (rs.flatMap fun (r, t) => t.regions d.order r.offset r.order) =
          (rs.flatMap fun (r, t) => t.freeBlocks r.offset r.order).filter
            (d.order ≤ ·.order) := by
      intro rs
      induction rs with
      | nil => intro _; rfl
      | cons q rest ih =>
        intro h
        rw [List.findSome?_eq_none_iff] at h
        rw [List.flatMap_cons, List.flatMap_cons, List.filter_append,
          ih (List.findSome?_eq_none_iff.mpr fun x hx => h x (List.mem_cons_of_mem _ hx)),
          ← Tree.regions_merged q.2 (h q (List.mem_cons_self ..))]
    exact key s.roots hm
  have h' := fits_ok.mp h d hd
  rw [State.roomBytes, this] at h'
  exact h'

/-! ## Taking the demands -/

/-- After a yes, the step planned for a demand can be made. It is a take, and then the
other demands need the same number of splits, or a split, and then all of them need one
fewer. It is never a merge. -/
theorem splits_step {s : State} (hs : s.Invariant) {d : Demand} {ds : List Demand} {n : Nat}
    (h : splits s (d :: ds) = .ok n) :
    (∃ b s', plan s d.order = .ok (.take b) ∧ commit s (.take b) = .ok s' ∧
      b.order = d.order ∧ splits s' ds = .ok n) ∨
    ∃ b s' m, plan s d.order = .ok (.split b) ∧ commit s (.split b) = .ok s' ∧
      n = m + 1 ∧ splits s' (d :: ds) = .ok m := by
  obtain ⟨h1, h2, h3⟩ := (splits_ok hs (Nat.le_refl _) n).mp h
  have hmin := h1 d (List.mem_cons_self ..)
  have htop := (le_topOrder s (d :: ds)).2 d (List.mem_cons_self ..)
  have hd : 0 < demandsOf (d :: ds) d.order := by rw [demandsOf_cons, ite_eq_left rfl]; omega
  rcases hb : bestFit d.order s.free with _ | b
  · exfalso
    have hn := bestFit_none.mp hb
    have := splitsAt_pos (s := s) (j := topOrder s (d :: ds) + 1) hd
      (fun i hi _ => freeAt_zero fun c hc e => hn c hc (by omega)) _
      (Nat.lt_succ_of_le htop) (Nat.le_refl _)
    rw [Nat.succ_eq_add_one] at this; omega
  · obtain ⟨hmem, hkb, hleast⟩ := bestFit_some hb
    have hle := Nat.le_trans (free_order_le hs hmem) (le_topOrder s (d :: ds)).1
    by_cases hbk : b.order = d.order
    · have hp : plan s d.order = .ok (.take b) := by
        unfold plan
        rw [ite_eq_right (by omega), hb]
        simp only [ite_eq_left hbk]
      obtain ⟨s', hc⟩ := (take_step_accepts_iff hs b).mpr hmem
      obtain ⟨hs', hcfg, -, hfree⟩ := commit_spec hs hc
      refine .inl ⟨b, s', hp, hc, hbk, ?_⟩
      have hm : s'.minOrder = s.minOrder := congrArg Config.minOrder hcfg
      have ht : topOrder s' ds ≤ topOrder s (d :: ds) := by
        rw [topOrder_congr hcfg]; simp only [topOrder, List.foldr_cons]; omega
      have he := funext (splitsAt_take (ds := ds) hbk hfree)
      refine (splits_ok hs' ht n).mpr ⟨fun e he => ?_, ?_, ?_⟩
      · rw [hm]; exact h1 e (List.mem_cons_of_mem _ he)
      · rw [he]; exact h2
      · rw [he]; exact h3
    · have hp : plan s d.order = .ok (.split b) := by
        unfold plan
        rw [ite_eq_right (by omega), hb]
        simp only [ite_eq_right hbk]
      obtain ⟨s', hc⟩ := (split_accepts_iff hs b).mpr ⟨hmem, by omega⟩
      obtain ⟨hs', hcfg, -, -, rest, hf1, hf2⟩ := commit_spec hs hc
      have hbump := splitsAt_split hd (by omega) (fun i h1 h2 => freeAt_zero fun c hc e => by
        have := hleast c hc (by omega); omega) hf1 hf2
      have hm : s'.minOrder = s.minOrder := congrArg Config.minOrder hcfg
      have hsum := sum_range_bump hbump (topOrder s (d :: ds) + 1)
      rw [ite_eq_left (by omega)] at hsum
      refine .inr ⟨b, s', _, hp, hc, h3.trans hsum,
        (splits_ok hs' (Nat.le_of_eq (topOrder_congr hcfg _)) _).mpr ⟨?_, ?_, rfl⟩⟩
      · rw [hm]; exact h1
      · have := hbump (topOrder s (d :: ds) + 1); omega

/-- After a yes, any one of the demands can be driven through the kernel, and whatever the
kernel answers, no merge is asked for. However the loop ends, the splits it made and the
`m` that are still needed add up to `n`, so there are never more than `s.nodes + n`
divided blocks. -/
theorem splits_drive {κ : Type} (call : κ → Step → κ × Bool) (x : κ) {s : State}
    (hs : s.Invariant) {d : Demand} {rest : List Demand} {n : Nat}
    (h : splits s (d :: rest) = .ok n) :
    let r := drive call d.order (s.config.stepBound d.order) x s
    (∀ step ∈ r.trace, ∀ p, step ≠ .merge p) ∧ ∃ m, r.state.nodes + m = s.nodes + n ∧
      ((∃ b, r.result = .ok b ∧ b.order = d.order ∧ splits r.state rest = .ok m) ∨
        ∃ step, r.result = .error (.failed step) ∧ splits r.state (d :: rest) = .ok m) := by
  have key : ∀ {fuel : Nat} {x : κ} {s : State} {n : Nat}, s.Invariant →
      s.distance d.order < fuel → splits s (d :: rest) = .ok n →
      let r := drive call d.order fuel x s
      (∀ step ∈ r.trace, ∀ p, step ≠ .merge p) ∧ ∃ m, r.state.nodes + m = s.nodes + n ∧
        ((∃ b, r.result = .ok b ∧ b.order = d.order ∧ splits r.state rest = .ok m) ∨
          ∃ step, r.result = .error (.failed step) ∧ splits r.state (d :: rest) = .ok m) := by
    intro fuel
    induction fuel with
    | zero => intro x s n _ h; omega
    | succ fuel ih =>
      intro x s n hs hd h
      rcases splits_step hs h with ⟨b, s', hp, hc, hb, h'⟩ | ⟨b, s', m, hp, hc, hn, h'⟩
      · rcases hk : call x (.take b) with ⟨x', _ | _⟩
        · simp only [drive, hp, hk]
          exact ⟨by simp, n, rfl, .inr ⟨_, rfl, h⟩⟩
        · simp only [drive, hp, hk, hc]
          have := commit_nodes hs hc
          simp only at this
          exact ⟨by simp, n, by rw [this], .inl ⟨b, rfl, hb, h'⟩⟩
      · rcases hk : call x (.split b) with ⟨x', _ | _⟩
        · simp only [drive, hp, hk]
          exact ⟨by simp, n, rfl, .inr ⟨_, rfl, h⟩⟩
        · obtain ⟨t, ht, hstep⟩ := plan_progress hs hp
          rw [hc] at ht
          cases ht
          have hlt := (hstep.resolve_left (by simp)).2.1
          have hnodes := commit_nodes hs hc
          simp only at hnodes
          obtain ⟨g1, m', g2, g3⟩ := ih (x := x') (commit_spec hs hc).1 (by omega) h'
          simp only [drive, hp, hk, hc]
          refine ⟨fun step hs => ?_, m', by omega, g3⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · intro p e; cases e
          · exact g1 step hs
  exact key hs (distance_lt hs d.order) h

/-- After a yes, the demands can be taken in the order given, whatever it is, and exactly
`n` blocks more are divided then. -/
theorem splits_takeAll : ∀ {ds : List Demand} {s : State} {n : Nat}, s.Invariant →
    splits s ds = .ok n → ∃ placed s', takeAll s ds = .ok (placed, s') ∧
      s'.nodes = s.nodes + n := by
  intro ds
  induction ds with
  | nil =>
    intro s n hs h
    rw [splits_nil hs] at h
    cases h
    exact ⟨[], s, rfl, rfl⟩
  | cons d rest ih =>
    intro s n hs h
    have hinv := (drive_spec (fun _ _ => ((), true)) d.order (x := ()) hs
      (distance_lt hs d.order)).1
    have hspec := drive_finishes (fun _ _ => ((), true)) () hs d.order
    obtain ⟨-, m, h1, h2⟩ := splits_drive (fun _ _ => ((), true)) () hs h
    rcases h2 with ⟨b, h2, -, h3⟩ | ⟨step, h2, -⟩
    · obtain ⟨placed, s', h4, h5⟩ := ih hinv h3
      refine ⟨(d, b) :: placed, s', ?_, by omega⟩
      have : take s d.order = .ok (b, (drive (fun _ _ => ((), true)) d.order
          (s.config.stepBound d.order) () s).state) := by unfold take; simp only [h2]
      simp only [takeAll, this, h4]
    · exfalso
      have := (drive_spec (fun _ _ => ((), true)) d.order (x := ()) hs
        (distance_lt hs d.order)).2.2.2
      rw [h2] at this
      obtain ⟨⟨_, _, h⟩, -⟩ := this
      cases h

end Cada.BlockTree

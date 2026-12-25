-- SPDX-License-Identifier: MIT
import Cada.Spec.BlockTree

/-!
# One root's tree

Facts about a single tree, by induction on it: its leaves are aligned, inside
the root and pairwise disjoint; one `update` rewrites one leaf position and
nothing else; and "some free block of order `k` exists" means exactly what it
says about bytes.
-/

namespace Cada

theorem two_pow_pred {o : Nat} (h : 0 < o) : 2 ^ o = 2 ^ (o - 1) + 2 ^ (o - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, o = n + 1 := ⟨o - 1, by omega⟩
  simp [Nat.pow_succ]; omega

theorem two_pow_dvd_pred {o b : Nat} (h : 2 ^ o ∣ b) : 2 ^ (o - 1) ∣ b :=
  Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.sub_le o 1)) h

theorem Block.size_pos (b : Block) : 0 < b.size := Nat.two_pow_pos _

theorem Block.Disjoint.symm {a b : Block} (h : a.Disjoint b) : b.Disjoint a := Or.symm h

theorem Block.Inside.trans {a b c : Block} (h : a.Inside b) (h' : b.Inside c) : a.Inside c :=
  ⟨Nat.le_trans h'.1 h.1, Nat.le_trans h.2 h'.2⟩

theorem Block.Disjoint.mono {a b c : Block} (h : a.Inside b) (hd : b.Disjoint c) :
    a.Disjoint c := by
  unfold Block.Disjoint Block.Inside at *; omega

@[simp] theorem bytes_nil : bytes [] = 0 := rfl
@[simp] theorem bytes_cons (b : Block) (bs : List Block) : bytes (b :: bs) = b.size + bytes bs := by
  simp [bytes]
@[simp] theorem bytes_append (as bs : List Block) : bytes (as ++ bs) = bytes as + bytes bs := by
  simp [bytes]

theorem bytes_perm {as bs : List Block} (h : as.Perm bs) : bytes as = bytes bs :=
  (h.map _).sum_nat

namespace BlockTree.Tree

/-- A block lies in the half-open range the tree covers, aligned, with an order
between the smallest and the tree's own. -/
def Within (m base o : Nat) (b : Block) : Prop :=
  base ≤ b.offset ∧ b.offset + 2 ^ b.order ≤ base + 2 ^ o ∧ 2 ^ b.order ∣ b.offset ∧
    m ≤ b.order ∧ b.order ≤ o

theorem Within.lower {m base o : Nat} {b : Block} (ho : 0 < o) (h : Within m base (o - 1) b) :
    Within m base o b := by
  have := two_pow_pred ho
  unfold Within at *; omega

theorem Within.upper {m base o : Nat} {b : Block} (ho : 0 < o)
    (h : Within m (base + 2 ^ (o - 1)) (o - 1) b) : Within m base o b := by
  have := two_pow_pred ho
  unfold Within at *; omega

theorem dvd_upper {base o : Nat} (h : 2 ^ o ∣ base) : 2 ^ (o - 1) ∣ base + 2 ^ (o - 1) :=
  Nat.dvd_add (two_pow_dvd_pred h) (Nat.dvd_refl _)

theorem live_within {m : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o → 2 ^ o ∣ base →
    ∀ b ∈ t.liveBlocks base o, Within m base o b := by
  induction t with
  | free => intro _ _ _ _ b hb; simp [liveBlocks] at hb
  | live =>
    intro base o hw hd b hb
    simp only [liveBlocks, List.mem_singleton] at hb
    subst hb
    exact ⟨Nat.le_refl _, Nat.le_refl _, hd, hw, Nat.le_refl _⟩
  | node l u ihl ihu =>
    intro base o ⟨ho, hl, hu⟩ hd b hb
    simp only [liveBlocks, List.mem_append] at hb
    rcases hb with hb | hb
    · exact (ihl hl (two_pow_dvd_pred hd) b hb).lower (by omega)
    · exact (ihu hu (dvd_upper hd) b hb).upper (by omega)

theorem free_within {m : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o → 2 ^ o ∣ base →
    ∀ b ∈ t.freeBlocks base o, Within m base o b := by
  induction t with
  | live => intro _ _ _ _ b hb; simp [freeBlocks] at hb
  | free =>
    intro base o hw hd b hb
    simp only [freeBlocks, List.mem_singleton] at hb
    subst hb
    exact ⟨Nat.le_refl _, Nat.le_refl _, hd, hw, Nat.le_refl _⟩
  | node l u ihl ihu =>
    intro base o ⟨ho, hl, hu⟩ hd b hb
    simp only [freeBlocks, List.mem_append] at hb
    rcases hb with hb | hb
    · exact (ihl hl (two_pow_dvd_pred hd) b hb).lower (by omega)
    · exact (ihu hu (dvd_upper hd) b hb).upper (by omega)

/-- Free leaves are listed by increasing offset. -/
theorem free_sorted {m : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o → 2 ^ o ∣ base →
    (t.freeBlocks base o).Pairwise Block.Before := by
  induction t with
  | free => intros; simp [freeBlocks]
  | live => intros; simp [freeBlocks]
  | node l u ihl ihu =>
    intro base o ⟨_, hl, hu⟩ hd
    refine List.pairwise_append.mpr
      ⟨ihl hl (two_pow_dvd_pred hd), ihu hu (dvd_upper hd), fun a ha b hb => ?_⟩
    exact Nat.le_trans (free_within l hl (two_pow_dvd_pred hd) a ha).2.1
      (free_within u hu (dvd_upper hd) b hb).1

/-- Blocks of the two halves of a node share no byte. -/
theorem halves_disjoint {m base o : Nat} {a b : Block} (ha : Within m base (o - 1) a)
    (hb : Within m (base + 2 ^ (o - 1)) (o - 1) b) : a.Disjoint b :=
  Or.inl (Nat.le_trans ha.2.1 hb.1)

theorem live_disjoint {m : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o → 2 ^ o ∣ base →
    (t.liveBlocks base o).Pairwise Block.Disjoint := by
  induction t with
  | free => intros; simp [liveBlocks]
  | live => intros; simp [liveBlocks]
  | node l u ihl ihu =>
    intro base o ⟨_, hl, hu⟩ hd
    refine List.pairwise_append.mpr
      ⟨ihl hl (two_pow_dvd_pred hd), ihu hu (dvd_upper hd), fun a ha b hb => ?_⟩
    exact halves_disjoint (live_within l hl (two_pow_dvd_pred hd) a ha)
      (live_within u hu (dvd_upper hd) b hb)

theorem free_disjoint {m : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o → 2 ^ o ∣ base →
    (t.freeBlocks base o).Pairwise Block.Disjoint := by
  induction t with
  | free => intros; simp [freeBlocks]
  | live => intros; simp [freeBlocks]
  | node l u ihl ihu =>
    intro base o ⟨_, hl, hu⟩ hd
    refine List.pairwise_append.mpr
      ⟨ihl hl (two_pow_dvd_pred hd), ihu hu (dvd_upper hd), fun a ha b hb => ?_⟩
    exact halves_disjoint (free_within l hl (two_pow_dvd_pred hd) a ha)
      (free_within u hu (dvd_upper hd) b hb)

theorem live_free_disjoint {m : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o →
    2 ^ o ∣ base → ∀ a ∈ t.liveBlocks base o, ∀ b ∈ t.freeBlocks base o, a.Disjoint b := by
  induction t with
  | free => intro _ _ _ _ a ha; simp [liveBlocks] at ha
  | live => intro _ _ _ _ a _ b hb; simp [freeBlocks] at hb
  | node l u ihl ihu =>
    intro base o ⟨_, hl, hu⟩ hd a ha b hb
    have hdl := two_pow_dvd_pred hd
    have hdu := dvd_upper hd
    simp only [liveBlocks, freeBlocks, List.mem_append] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact ihl hl hdl a ha b hb
    · exact halves_disjoint (live_within l hl hdl a ha) (free_within u hu hdu b hb)
    · exact (halves_disjoint (free_within l hl hdl b hb) (live_within u hu hdu a ha)).symm
    · exact ihu hu hdu a ha b hb

/-- Every byte of the root is in exactly one leaf. -/
theorem bytes_eq {m : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o →
    bytes (t.liveBlocks base o) + bytes (t.freeBlocks base o) = 2 ^ o := by
  induction t with
  | free => intros; simp [liveBlocks, freeBlocks, Block.size]
  | live => intros; simp [liveBlocks, freeBlocks, Block.size]
  | node l u ihl ihu =>
    intro base o ⟨ho, hl, hu⟩
    have h1 := ihl (base := base) hl
    have h2 := ihu (base := base + 2 ^ (o - 1)) hu
    have := two_pow_pred (o := o) (by omega)
    simp only [liveBlocks, freeBlocks, bytes_append]; omega

/-- An update rewrites one subtree in place: the leaves before and after it are
untouched, and the tree stays well formed if the new subtree is. -/
theorem update_context {target : Block} {f : Tree → Option Tree} {m : Nat} (t : Tree) :
    ∀ {base o : Nat} {t' : Tree}, t.update target f base o = some t' →
    ∃ v v', f v = some v' ∧
      (t.WellFormed m o → v.WellFormed m target.order ∧
        (v'.WellFormed m target.order → t'.WellFormed m o)) ∧
      (∃ l₁ l₂, t.liveBlocks base o = l₁ ++ v.liveBlocks target.offset target.order ++ l₂ ∧
        t'.liveBlocks base o = l₁ ++ v'.liveBlocks target.offset target.order ++ l₂) ∧
      (∃ l₁ l₂, t.freeBlocks base o = l₁ ++ v.freeBlocks target.offset target.order ++ l₂ ∧
        t'.freeBlocks base o = l₁ ++ v'.freeBlocks target.offset target.order ++ l₂) := by
  induction t with
  | free | live =>
    intro base o t' h
    unfold update at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨_, _, h, fun hw => ⟨hw, id⟩, ⟨[], [], by simp⟩, ⟨[], [], by simp⟩⟩
    · cases h
  | node l u ihl ihu =>
    intro base o t' h
    unfold update at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨_, _, h, fun hw => ⟨hw, id⟩, ⟨[], [], by simp⟩, ⟨[], [], by simp⟩⟩
    · dsimp only at h
      split at h
      · obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨v, v', hf, hw, ⟨a, b, h1, h2⟩, ⟨c, d, h3, h4⟩⟩ := ihl hl'
        refine ⟨v, v', hf, fun ⟨h0, hwl, hwu⟩ => ⟨(hw hwl).1, fun h => ⟨h0, (hw hwl).2 h, hwu⟩⟩,
          ⟨a, b ++ u.liveBlocks (base + 2 ^ (o - 1)) (o - 1), ?_, ?_⟩,
          ⟨c, d ++ u.freeBlocks (base + 2 ^ (o - 1)) (o - 1), ?_, ?_⟩⟩
        · simp [liveBlocks, h1]
        · simp [liveBlocks, h2]
        · simp [freeBlocks, h3]
        · simp [freeBlocks, h4]
      · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨v, v', hf, hw, ⟨a, b, h1, h2⟩, ⟨c, d, h3, h4⟩⟩ := ihu hu'
        refine ⟨v, v', hf, fun ⟨h0, hwl, hwu⟩ => ⟨(hw hwu).1, fun h => ⟨h0, hwl, (hw hwu).2 h⟩⟩,
          ⟨l.liveBlocks base (o - 1) ++ a, b, ?_, ?_⟩,
          ⟨l.freeBlocks base (o - 1) ++ c, d, ?_, ?_⟩⟩
        · simp [liveBlocks, h1]
        · simp [liveBlocks, h2]
        · simp [freeBlocks, h3]
        · simp [freeBlocks, h4]

/-- Descending past a node towards a block of its lower half. -/
theorem update_lower {target : Block} {f : Tree → Option Tree} {m base o : Nat} {l u : Tree}
    (ho : 0 < o) (hw : Within m base (o - 1) target) :
    (node l u).update target f base o = (l.update target f base (o - 1)).map (node · u) := by
  have hlt : target.offset < base + 2 ^ (o - 1) := by
    have := Nat.two_pow_pos target.order
    unfold Within at hw; omega
  rw [update, ite_eq_right (by unfold Within at hw; omega)]
  simp [hlt]

/-- Descending past a node towards a block of its upper half. -/
theorem update_upper {target : Block} {f : Tree → Option Tree} {m base o : Nat} {l u : Tree}
    (hw : Within m (base + 2 ^ (o - 1)) (o - 1) target) :
    (node l u).update target f base o =
      (u.update target f (base + 2 ^ (o - 1)) (o - 1)).map (node l ·) := by
  have hge : ¬ target.offset < base + 2 ^ (o - 1) := by unfold Within at hw; omega
  rw [update, ite_eq_right (by unfold Within at hw; omega)]
  simp [hge]

/-- Only a block inside the tree can be updated. -/
theorem update_inside {target : Block} {f : Tree → Option Tree} {m : Nat} (t : Tree) :
    ∀ {base o : Nat} {t' : Tree}, t.WellFormed m o → t.update target f base o = some t' →
    target.Inside ⟨base, o⟩ := by
  induction t with
  | free | live =>
    intro base o t' _ h
    unfold update at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · cases h
  | node l u ihl ihu =>
    intro base o t' ⟨ho, hl, hu⟩ h
    have hs := two_pow_pred (o := o) (by omega)
    unfold update at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · dsimp only at h
      split at h
      · obtain ⟨l', hl', -⟩ := Option.map_eq_some_iff.mp h
        have := ihl hl hl'
        simp only [Block.Inside, Block.stop, Block.size] at this ⊢; omega
      · obtain ⟨u', hu', -⟩ := Option.map_eq_some_iff.mp h
        have h1 := (ihu hu hu').1
        have h2 := (ihu hu hu').2
        simp only [Block.Inside, Block.stop, Block.size] at h1 h2 ⊢
        exact ⟨Nat.le_trans (Nat.le_add_right ..) h1, by omega⟩

theorem update_of_live {f : Tree → Option Tree} {m : Nat} (hf : (f live).isSome) {b : Block}
    (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o → 2 ^ o ∣ base → b ∈ t.liveBlocks base o →
    (t.update b f base o).isSome := by
  induction t with
  | free => intro _ _ _ _ hb; simp [liveBlocks] at hb
  | live =>
    intro base o _ _ hb
    simp only [liveBlocks, List.mem_singleton] at hb
    subst hb
    simpa [update] using hf
  | node l u ihl ihu =>
    intro base o ⟨ho, hl, hu⟩ hd hb
    simp only [liveBlocks, List.mem_append] at hb
    rcases hb with hb | hb
    · have hdl := two_pow_dvd_pred hd
      rw [update_lower (by omega) (live_within l hl hdl b hb)]
      simpa using ihl hl hdl hb
    · have hdu := dvd_upper hd
      rw [update_upper (live_within u hu hdu b hb)]
      simpa using ihu hu hdu hb

theorem update_of_free {f : Tree → Option Tree} {m : Nat} (hf : (f free).isSome) {b : Block}
    (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o → 2 ^ o ∣ base → b ∈ t.freeBlocks base o →
    (t.update b f base o).isSome := by
  induction t with
  | live => intro _ _ _ _ hb; simp [freeBlocks] at hb
  | free =>
    intro base o _ _ hb
    simp only [freeBlocks, List.mem_singleton] at hb
    subst hb
    simpa [update] using hf
  | node l u ihl ihu =>
    intro base o ⟨ho, hl, hu⟩ hd hb
    simp only [freeBlocks, List.mem_append] at hb
    rcases hb with hb | hb
    · have hdl := two_pow_dvd_pred hd
      rw [update_lower (by omega) (free_within l hl hdl b hb)]
      simpa using ihl hl hdl hb
    · have hdu := dvd_upper hd
      rw [update_upper (free_within u hu hdu b hb)]
      simpa using ihu hu hdu hb

/-! ## Wholly free regions -/

theorem isFree_iff (t : Tree) (base o : Nat) : t.isFree = true ↔ t.liveBlocks base o = [] := by
  induction t generalizing base o with
  | free => simp [isFree, liveBlocks]
  | live => simp [isFree, liveBlocks]
  | node l u ihl ihu =>
    simp only [isFree, liveBlocks, Bool.and_eq_true, List.append_eq_nil_iff]
    rw [ihl base (o - 1), ihu (base + 2 ^ (o - 1)) (o - 1)]

/-- A region found is a well-formed, wholly free subtree of the order asked
for, aligned, inside the tree and clear of every live block. -/
theorem region_spec {m k : Nat} (t : Tree) : ∀ {base o : Nat} {r : Block} {v : Tree},
    t.WellFormed m o → 2 ^ o ∣ base → t.region k base o = some (r, v) →
    r.order = k ∧ Within 0 base o r ∧ v.isFree ∧ v.WellFormed m k ∧
      ∀ l ∈ t.liveBlocks base o, r.Disjoint l := by
  induction t with
  | free | live =>
    intro base o r v hw hd h
    unfold region at h
    split at h
    · rename_i hk
      split at h
      · rename_i hf
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hk, ⟨Nat.le_refl _, Nat.le_refl _, hd, Nat.zero_le _, Nat.le_refl _⟩, hf,
          hk ▸ hw, ?_⟩
        rw [(isFree_iff _ base o).mp hf]; simp
      · cases h
    · cases h
  | node l u ihl ihu =>
    intro base o r v hw hd h
    unfold region at h
    split at h
    · rename_i hk
      split at h
      · rename_i hf
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hk, ⟨Nat.le_refl _, Nat.le_refl _, hd, Nat.zero_le _, Nat.le_refl _⟩, hf,
          hk ▸ hw, ?_⟩
        rw [(isFree_iff _ base o).mp hf]; simp
      · cases h
    · obtain ⟨ho, hl, hu⟩ := hw
      have hdl := two_pow_dvd_pred hd
      have hdu := dvd_upper hd
      simp only [Option.or_eq_some_iff] at h
      rcases h with h | ⟨-, h⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ihl hl hdl h
        refine ⟨h1, h2.lower (by omega), h3, h4, fun b hb => ?_⟩
        simp only [liveBlocks, List.mem_append] at hb
        rcases hb with hb | hb
        · exact h5 b hb
        · have hb' := live_within u hu hdu b hb
          exact halves_disjoint h2 ⟨hb'.1, hb'.2.1, hb'.2.2.1, Nat.zero_le _, hb'.2.2.2.2⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ihu hu hdu h
        refine ⟨h1, h2.upper (by omega), h3, h4, fun b hb => ?_⟩
        simp only [liveBlocks, List.mem_append] at hb
        rcases hb with hb | hb
        · have hb' := live_within l hl hdl b hb
          exact (halves_disjoint ⟨hb'.1, hb'.2.1, hb'.2.2.1, Nat.zero_le _, hb'.2.2.2.2⟩ h2).symm
        · exact h5 b hb

/-- A region that is one undivided block is a free leaf. -/
theorem region_leaf {k : Nat} (t : Tree) : ∀ {base o : Nat} {r : Block},
    t.region k base o = some (r, free) → r ∈ t.freeBlocks base o := by
  induction t with
  | free | live =>
    intro base o r h
    unfold region at h
    split at h
    · simp_all [isFree, freeBlocks]
    · cases h
  | node l u ihl ihu =>
    intro base o r h
    unfold region at h
    split at h
    · split at h <;> simp at h
    · simp only [Option.or_eq_some_iff] at h
      simp only [freeBlocks, List.mem_append]
      rcases h with h | ⟨-, h⟩
      · exact Or.inl (ihl h)
      · exact Or.inr (ihu h)

/-- An aligned block of smaller order lies in one half of a node. -/
theorem aligned_in_half {base o : Nat} {b : Block} (hd : 2 ^ o ∣ base)
    (hb : 2 ^ b.order ∣ b.offset) (hlt : b.order < o) :
    b.offset + 2 ^ b.order ≤ base + 2 ^ (o - 1) ∨ base + 2 ^ (o - 1) ≤ b.offset := by
  have hmid : 2 ^ b.order ∣ base + 2 ^ (o - 1) :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (dvd_upper hd)
  obtain ⟨x, hx⟩ := hb
  obtain ⟨y, hy⟩ := hmid
  rw [hx, hy]
  rcases Nat.lt_or_ge x y with h | h
  · left
    have := Nat.mul_le_mul_left (2 ^ b.order) (show x + 1 ≤ y from h)
    rwa [Nat.mul_add, Nat.mul_one] at this
  · right; exact Nat.mul_le_mul_left _ h

/-- A free aligned block of order `k` exists only if a free leaf is at least
that large or a wholly free region of that order can be merged, and then the
region found starts no later than the block. -/
theorem available_found {m : Nat} {b : Block} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o →
    2 ^ o ∣ base → 2 ^ b.order ∣ b.offset → base ≤ b.offset →
    b.offset + 2 ^ b.order ≤ base + 2 ^ o → (∀ l ∈ t.liveBlocks base o, b.Disjoint l) →
    (∃ f ∈ t.freeBlocks base o, b.order ≤ f.order) ∨
      ∃ r v, t.region b.order base o = some (r, v) ∧ r.offset ≤ b.offset := by
  have hpos := Nat.two_pow_pos b.order
  have hord : ∀ {base o : Nat}, base ≤ b.offset → b.offset + 2 ^ b.order ≤ base + 2 ^ o →
      b.order ≤ o := by
    intro base o h1 h2
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (by omega)
  induction t with
  | free =>
    intro base o _ _ _ h1 h2 _
    exact Or.inl ⟨⟨base, o⟩, by simp [freeBlocks], hord h1 h2⟩
  | live =>
    intro base o _ _ _ h1 h2 h3
    have := h3 ⟨base, o⟩ (by simp [liveBlocks])
    simp only [Block.Disjoint, Block.stop, Block.size] at this
    omega
  | node l u ihl ihu =>
    intro base o ⟨ho, hl, hu⟩ hd hb h1 h2 h3
    have hdl := two_pow_dvd_pred hd
    have hdu := dvd_upper hd
    have hsplit := two_pow_pred (o := o) (by omega)
    rcases Nat.lt_or_ge b.order o with hlt | hge
    · simp only [liveBlocks, List.mem_append] at h3
      unfold region
      rw [ite_eq_right (by omega)]
      rcases aligned_in_half hd hb hlt with hh | hh
      · rcases ihl hl hdl hb h1 hh (fun x hx => h3 x (Or.inl hx)) with
          ⟨f, hf, hk⟩ | ⟨r, v, hr, hle⟩
        · exact Or.inl ⟨f, by simp [freeBlocks, hf], hk⟩
        · exact Or.inr ⟨r, v, by simp [hr], hle⟩
      · rcases ihu hu hdu hb hh (by omega) (fun x hx => h3 x (Or.inr hx)) with
          ⟨f, hf, hk⟩ | ⟨r, v, hr, hle⟩
        · exact Or.inl ⟨f, by simp [freeBlocks, hf], hk⟩
        · right
          rcases hlow : l.region b.order base (o - 1) with _ | ⟨r', v'⟩
          · exact ⟨r, v, by simp [hlow, hr], hle⟩
          · have hw := (region_spec l hl hdl hlow).2.1
            have := Nat.two_pow_pos r'.order
            exact ⟨r', v', by simp [hlow], by unfold Within at hw; omega⟩
    · right
      have ho' : o = b.order := Nat.le_antisymm hge (hord h1 h2)
      have hnil : (node l u).liveBlocks base o = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro x hx
        have hw := live_within (m := m) (node l u) ⟨ho, hl, hu⟩ hd x hx
        have hx' := h3 x hx
        have := Nat.two_pow_pos x.order
        rw [← ho'] at h2 hpos
        simp only [Block.Disjoint, Block.stop, Block.size, ← ho'] at hx'
        unfold Within at hw
        omega
      unfold region
      rw [ite_eq_left ho', ite_eq_left ((isFree_iff _ base o).mpr hnil)]
      exact ⟨_, _, rfl, h1⟩

/-! ## Merging a region step by step -/

/-- A divided, wholly free tree has a next merge, and doing it removes exactly
one division. -/
theorem firstMerge_progress {m : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o →
    2 ^ o ∣ base → t.isFree → 0 < t.nodes →
    ∃ p t', t.firstMerge base o = some p ∧ Within (m + 1) base o p ∧
      t.update p (Step.apply m (.merge p)) base o = some t' ∧ t'.isFree ∧
      t'.nodes + 1 = t.nodes := by
  induction t with
  | free | live => intro _ _ _ _ _ h; simp [nodes] at h
  | node l u ihl ihu =>
    intro base o ⟨ho, hl, hu⟩ hd hf _
    simp only [isFree, Bool.and_eq_true] at hf
    have hdl := two_pow_dvd_pred hd
    have hdu := dvd_upper hd
    by_cases hln : 0 < l.nodes
    · obtain ⟨p, l', h1, h2, h3, h4, h5⟩ := ihl hl hdl hf.1 hln
      refine ⟨p, node l' u, ?_, h2.lower (by omega), ?_, ?_, ?_⟩
      · cases l <;> simp_all [firstMerge, nodes]
      · rw [update_lower (by omega) h2, h3]; rfl
      · simp [isFree, h4, hf.2]
      · simp only [nodes]; omega
    · have hle : l = free := by cases l <;> simp_all [nodes, isFree]
      subst hle
      by_cases hun : 0 < u.nodes
      · obtain ⟨p, u', h1, h2, h3, h4, h5⟩ := ihu hu hdu hf.2 hun
        refine ⟨p, node free u', ?_, h2.upper (by omega), ?_, ?_, ?_⟩
        · cases u <;> simp_all [firstMerge, nodes]
        · rw [update_upper h2, h3]; rfl
        · simp [isFree, h4]
        · simp only [nodes]; omega
      · have hue : u = free := by cases u <;> simp_all [nodes, isFree]
        subst hue
        exact ⟨⟨base, o⟩, free, rfl,
          ⟨Nat.le_refl _, Nat.le_refl _, hd, ho, Nat.le_refl _⟩, by simp [update, Step.apply],
          rfl, rfl⟩

/-- A merge inside the chosen region keeps it the chosen region. -/
theorem region_update {k : Nat} {p r : Block} {g : Tree → Option Tree} {v v' : Tree}
    (hv : v.update p g r.offset k = some v') (hvf : v'.isFree)
    (hp : Within 0 r.offset k p) (t : Tree) : ∀ {base o m : Nat}, t.WellFormed m o →
    2 ^ o ∣ base → t.region k base o = some (r, v) →
    ∃ t', t.update p g base o = some t' ∧ t'.region k base o = some (r, v') := by
  induction t with
  | free | live =>
    intro base o m _ _ h
    unfold region at h
    split at h
    · rename_i hk
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        subst hk
        exact ⟨v', hv, by unfold region; simp [hvf]⟩
      · cases h
    · cases h
  | node l u ihl ihu =>
    intro base o m hw hd h
    have h0 := h
    unfold region at h
    split at h
    · rename_i hk
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        subst hk
        exact ⟨v', hv, by unfold region; simp [hvf]⟩
      · cases h
    · rename_i hk
      obtain ⟨ho, hl, hu⟩ := hw
      have hdl := two_pow_dvd_pred hd
      have hdu := dvd_upper hd
      simp only [Option.or_eq_some_iff] at h
      have mono : ∀ {b : Nat}, Within 0 b (o - 1) r → r.order = k → Within 0 b (o - 1) p := by
        intro b hr hrk
        unfold Within at hr hp ⊢
        rw [hrk] at hr
        omega
      rcases h with h | ⟨hn, h⟩
      · obtain ⟨hrk, hr, -⟩ := region_spec l hl hdl h
        obtain ⟨l', h1, h2⟩ := ihl hl hdl h
        refine ⟨node l' u, by rw [update_lower (by omega) (mono hr hrk), h1]; rfl, ?_⟩
        unfold region; simp [hk, h2]
      · obtain ⟨hrk, hr, -⟩ := region_spec u hu hdu h
        obtain ⟨u', h1, h2⟩ := ihu hu hdu h
        refine ⟨node l u', by rw [update_upper (mono hr hrk), h1]; rfl, ?_⟩
        unfold region; simp [hk, h2, hn]

theorem nodes_lt {m : Nat} (t : Tree) : ∀ {o : Nat}, t.WellFormed m o →
    t.nodes + 1 ≤ 2 ^ (o - m) := by
  induction t with
  | free | live => intro o _; exact Nat.two_pow_pos _
  | node l u ihl ihu =>
    intro o ⟨ho, hl, hu⟩
    have h1 := ihl hl
    have h2 := ihu hu
    have h3 := two_pow_pred (o := o - m) (by omega)
    rw [show o - m - 1 = o - 1 - m by omega] at h3
    simp only [nodes]; omega

/-! ## Room under a floor -/

/-- If every live block has order at least `k` and the tree is not full, there
is room for one more of order `k`. -/
theorem room {m k : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o → 2 ^ o ∣ base →
    k ≤ o → (∀ l ∈ t.liveBlocks base o, k ≤ l.order) → bytes (t.liveBlocks base o) < 2 ^ o →
    (∃ f ∈ t.freeBlocks base o, k ≤ f.order) ∨ (t.region k base o).isSome := by
  induction t with
  | free =>
    intro base o _ _ hk _ _
    exact Or.inl ⟨⟨base, o⟩, by simp [freeBlocks], hk⟩
  | live => intro base o _ _ _ _ h; simp [liveBlocks, Block.size] at h
  | node l u ihl ihu =>
    intro base o hw hd hk hall hlt
    have hw' := hw
    obtain ⟨ho, hl, hu⟩ := hw
    have hdl := two_pow_dvd_pred hd
    have hdu := dvd_upper hd
    have hs := two_pow_pred (o := o) (by omega)
    rcases Nat.lt_or_ge k o with hko | hko
    · simp only [liveBlocks, bytes_append] at hlt
      simp only [liveBlocks, List.mem_append] at hall
      unfold region
      rw [ite_eq_right (by omega)]
      rcases Nat.lt_or_ge (bytes (l.liveBlocks base (o - 1))) (2 ^ (o - 1)) with hb | hb
      · rcases ihl hl hdl (by omega) (fun x hx => hall x (Or.inl hx)) hb with ⟨f, hf, h⟩ | h
        · exact Or.inl ⟨f, by simp [freeBlocks, hf], h⟩
        · right; simp [h]
      · rcases ihu hu hdu (by omega) (fun x hx => hall x (Or.inr hx)) (by omega) with
          ⟨f, hf, h⟩ | h
        · exact Or.inl ⟨f, by simp [freeBlocks, hf], h⟩
        · right; simp [h]
    · right
      have hoe : o = k := by omega
      have hnil : (node l u).liveBlocks base o = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro x hx
        have h1 := hall x hx
        simp only [liveBlocks, List.mem_append] at hx
        rcases hx with hx | hx
        · have := (live_within l hl hdl x hx).2.2.2.2; omega
        · have := (live_within u hu hdu x hx).2.2.2.2; omega
      unfold region
      rw [ite_eq_left hoe, ite_eq_left ((isFree_iff _ base o).mpr hnil)]
      rfl

end BlockTree.Tree
end Cada

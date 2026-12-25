-- SPDX-License-Identifier: MIT
import Cada.Core.HeapState

/-!
# Region heap: finding a live block

`locate` finds the live block that
contains the offset: it starts at the word of the offset's smallest block and goes up
the tree to the first word that is not 0. A slab of one page takes one step, and
nothing takes more than 31.
-/

namespace Cada.Core.Heap

open Cada.Core.BlockTree
open Cada.BlockTree (Tree)

/-! ## Live blocks as nodes -/

theorem _root_.Cada.Core.BlockTree.Focus.live_mem {m₀ i l x t j k y s c}
    (h : Focus m₀ i l x t j k y s c) (hs : s = .live) :
    (⟨y, k + m₀⟩ : Block) ∈ t.liveBlocks x (l + m₀) := by
  induction h with
  | here => subst hs; simp [Tree.liveBlocks]
  | @lower i l x a j k y s c b h ih =>
    rw [Tree.liveBlocks, show l + 1 + m₀ - 1 = l + m₀ by omega]
    exact List.mem_append_left _ (ih hs)
  | @upper i l x b j k y s c a h ih =>
    rw [Tree.liveBlocks, show l + 1 + m₀ - 1 = l + m₀ by omega]
    exact List.mem_append_right _ (ih hs)

theorem focus_of_live {m₀ : Nat} {b : Block} (t : Tree) : ∀ {i l x : Nat}, t.WellFormed 0 l →
    b ∈ t.liveBlocks x (l + m₀) →
    ∃ j k c, k + m₀ = b.order ∧ Focus m₀ i l x t j k b.offset .live c := by
  induction t with
  | free => intro i l x _ h; simp [Tree.liveBlocks] at h
  | live =>
    intro i l x _ h
    simp only [Tree.liveBlocks, List.mem_singleton] at h
    subst h; exact ⟨i, l, id, rfl, .here ..⟩
  | node u v hu hv =>
    intro i l x hw h
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by have := hw.1; omega⟩
    rw [Tree.liveBlocks, show n + 1 + m₀ - 1 = n + m₀ by omega] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨j, k, c, h1, h2⟩ := hu (i := 2 * i) hw.2.1 h
      exact ⟨j, k, _, h1, h2.lower v⟩
    · obtain ⟨j, k, c, h1, h2⟩ := hv (i := 2 * i + 1) hw.2.2 h
      exact ⟨j, k, _, h1, h2.upper u⟩

/-! ## Up the tree -/

/-- The first level, from `k` on, at which the node above leaf `j` has a word that is
not 0, or the root's level `l`. -/
def climb (m : Mem) (a j k l : UInt64) (h : Room m a.toNat l.toNat)
    (hj : j.toNat < 2 ^ (l.toNat + 1)) : UInt64 :=
  if hk : k < l then
    have hk' : k.toNat < l.toNat := hk
    have ha : (a + (j >>> k)).toNat < m.size := by
      have := h.size; have := h.word; have := h.level
      have e : (j >>> k).toNat = j.toNat / 2 ^ k.toNat := toNat_shr (by omega)
      have := Nat.div_le_self j.toNat (2 ^ k.toNat)
      rw [UInt64.toNat_add, e]; omega
    if m.get (a + (j >>> k)) ha = 0 then climb m a j (k + 1) l h hj else k
  else k
termination_by l.toNat - k.toNat
decreasing_by have := h.level; rw [UInt64.toNat_add]; simp; omega

theorem climb_spec {m : Mem} {a j l : UInt64} (h : Room m a.toNat l.toNat)
    (hj : j.toNat < 2 ^ (l.toNat + 1)) (htop : m.read (a.toNat + j.toNat / 2 ^ l.toNat) ≠ 0)
    (k : UInt64) (hk : k.toNat ≤ l.toNat)
    (hb : ∀ d < k.toNat, m.read (a.toNat + j.toNat / 2 ^ d) = 0) :
    let r := (climb m a j k l h hj).toNat
    r ≤ l.toNat ∧ m.read (a.toNat + j.toNat / 2 ^ r) ≠ 0 ∧
      ∀ d < r, m.read (a.toNat + j.toNat / 2 ^ d) = 0 := by
  have hs := h.size; have hw := h.word; have hl := h.level
  have ha : ∀ k : UInt64, k.toNat < l.toNat →
      (a + (j >>> k)).toNat = a.toNat + j.toNat / 2 ^ k.toNat := by
    intro k hk
    have e : (j >>> k).toNat = j.toNat / 2 ^ k.toNat := toNat_shr (by omega)
    have := Nat.div_le_self j.toNat (2 ^ k.toNat)
    rw [UInt64.toNat_add, e]; omega
  induction k using climb.induct (m := m) (a := a) (j := j) (l := l) (h := h) (hj := hj) with
  | case1 k hk0 hk' _ h0 ih =>
    have e : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [climb, dite_eq_left hk0, ite_eq_left h0]
    refine ih (by omega) fun d hd => ?_
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (e ▸ hd)) with h1 | h1
    · rw [h1, ← ha k hk', ← Mem.get_eq]; exact h0
    · exact hb d h1
  | case2 k hk0 hk' _ h0 =>
    rw [climb, dite_eq_left hk0, ite_eq_right h0]
    exact ⟨hk, by rw [← ha k hk', ← Mem.get_eq]; exact h0, hb⟩
  | case3 k hk0 =>
    have hk' : ¬ k.toNat < l.toNat := hk0
    have e : k.toNat = l.toNat := by omega
    rw [climb, dite_eq_right hk0]
    exact ⟨hk, by rw [e]; exact htop, hb⟩

/-- A node's word is never 0. -/
theorem nodeWord_ne {l : Nat} (hl : l ≤ 30) (t : Tree) : nodeWord l t ≠ 0 := by
  intro h
  have h1 := tag_nodeWord hl t
  rw [h, show (tag 0).toNat = 0 by decide] at h1
  cases t <;> simp [treeTag] at h1

theorem div_div_pow {j a b : Nat} (h : a ≤ b) : j / 2 ^ a / 2 ^ (b - a) = j / 2 ^ b := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega

/-- The node that `climb` stops at is live exactly when a live block contains the
offset, and then it is that block. `p` is the place of the offset's page. -/
theorem climb_live {m : Mem} {a L K x mn off : Nat} {t : Tree} (hl : L ≤ 30)
    (hm : Holds m a 1 L t) (hx : x ≤ off) (hp : (off - x) / 2 ^ mn < 2 ^ L) (hK : K ≤ L)
    (h1 : m.read (a + (2 ^ L + (off - x) / 2 ^ mn) / 2 ^ K) ≠ 0)
    (h0 : ∀ d < K, m.read (a + (2 ^ L + (off - x) / 2 ^ mn) / 2 ^ d) = 0) :
    ((tag (m.read (a + (2 ^ L + (off - x) / 2 ^ mn) / 2 ^ K))).toNat = 2 →
      ∃ b ∈ t.liveBlocks x (L + mn), b.order = K + mn ∧ b.offset ≤ off ∧ off < b.stop ∧
        (b.offset - x) / 2 ^ mn = (off - x) / 2 ^ mn / 2 ^ K * 2 ^ K) ∧
    ((tag (m.read (a + (2 ^ L + (off - x) / 2 ^ mn) / 2 ^ K))).toNat ≠ 2 →
      ∀ b ∈ t.liveBlocks x (L + mn), ¬ (b.offset ≤ off ∧ off < b.stop)) := by
  generalize hpe : (off - x) / 2 ^ mn = p at *
  have hmn := Nat.two_pow_pos mn
  have hpl : p * 2 ^ mn ≤ off - x := by rw [← hpe]; exact Nat.div_mul_le_self ..
  have hpu : off - x < (p + 1) * 2 ^ mn := by
    rw [← hpe, Nat.mul_comm]; exact Nat.lt_mul_div_succ _ hmn
  -- the node above the leaf at each level
  have node : ∀ k ≤ L, (2 ^ L + p) / 2 ^ k = 2 ^ (L - k) + p / 2 ^ k := by
    intro k hk
    rw [show 2 ^ L = 2 ^ k * 2 ^ (L - k) by rw [← Nat.pow_add]; congr 1; omega,
      Nat.mul_add_div (Nat.two_pow_pos k)]
  constructor
  · intro ht
    obtain ⟨y, s, c, hf⟩ := Focus.of_word (m₀ := mn) (x := x) t hm hK
      (j := (2 ^ L + p) / 2 ^ K) (by
        rw [div_div_pow hK, node L (Nat.le_refl _), Nat.sub_self, Nat.div_eq_of_lt hp]) h1
    have hs : s = .live := by
      rw [(hf.holds hm).top, tag_nodeWord (by omega)] at ht
      cases s <;> simp [treeTag] at ht ⊢
    obtain ⟨n, _, e1, e2⟩ := hf.place
    rw [node K hK, Nat.one_mul] at e1
    have en : n = p / 2 ^ K := by omega
    refine ⟨⟨y, K + mn⟩, hf.live_mem hs, rfl, ?_⟩
    have hKp := Nat.two_pow_pos K
    have e3 : n * 2 ^ (K + mn) = p / 2 ^ K * 2 ^ K * 2 ^ mn := by
      rw [en, Nat.pow_add, Nat.mul_assoc]
    have b1 : p / 2 ^ K * 2 ^ K ≤ p := Nat.div_mul_le_self ..
    have b2 : p < p / 2 ^ K * 2 ^ K + 2 ^ K := by
      have := Nat.lt_mul_div_succ p hKp
      rw [Nat.mul_comm, Nat.succ_mul] at this; exact this
    have b3 := Nat.mul_le_mul_right (2 ^ mn) b1
    have b4 := Nat.mul_le_mul_right (2 ^ mn) (Nat.succ_le_of_lt b2)
    rw [Nat.add_mul, ← Nat.pow_add] at b4
    simp only [Block.stop, Block.size, Nat.succ_eq_add_one] at *
    refine ⟨by omega, by omega, ?_⟩
    rw [e2, Nat.add_sub_cancel_left, e3, Nat.mul_div_cancel _ hmn]
  · intro ht b hb ⟨b1, b2⟩
    obtain ⟨j, k, c, e1, hf⟩ := focus_of_live (i := 1) t hm.fits hb
    obtain ⟨n, hn, e2, e3⟩ := hf.place
    have hk := hf.level
    have hh := hf.holds hm
    -- the block's node is above the leaf
    have hkp := Nat.two_pow_pos k
    have ej : j = (2 ^ L + p) / 2 ^ k := by
      rw [node k hk, e2, Nat.one_mul]
      congr 1
      rw [Block.stop, Block.size, ← e1] at b2
      rw [e3] at b1 b2
      have c1 : n * 2 ^ k * 2 ^ mn < (p + 1) * 2 ^ mn := by
        rw [Nat.mul_assoc, ← Nat.pow_add]; omega
      have c2 : p * 2 ^ mn < (n * 2 ^ k + 2 ^ k) * 2 ^ mn := by
        rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]; omega
      have c1 := Nat.lt_of_mul_lt_mul_right c1
      have c2 := Nat.lt_of_mul_lt_mul_right c2
      refine (Nat.div_eq_of_lt_le ?_ ?_).symm
      · omega
      · rw [Nat.succ_mul]; exact c2
    have ew := hh.top
    have hblank : Blank m a j k := hh.2
    have : K = k := by
      rcases Nat.lt_trichotomy K k with h | h | h
      · exact absurd (hblank (k - K) (by omega) (by omega) _ (by
          rw [div_div_pow (by omega), ej])) h1
      · exact h
      · have := h0 k h
        rw [← ej, ew] at this
        exact absurd this (nodeWord_ne (by omega) _)
    subst this
    rw [← ej, ew, tag_nodeWord (by omega)] at ht
    exact ht rfl

/-! ## The live block that contains an offset -/

theorem climb_le {m : Mem} {a j l : UInt64} (h : Room m a.toNat l.toNat)
    (hj : j.toNat < 2 ^ (l.toNat + 1)) (k : UInt64) (hk : k.toNat ≤ l.toNat) :
    (climb m a j k l h hj).toNat ≤ l.toNat := by
  have hl := h.level
  induction k using climb.induct (m := m) (a := a) (j := j) (l := l) (h := h) (hj := hj) with
  | case1 k hk0 hk' _ h0 ih =>
    have e : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [climb, dite_eq_left hk0, ite_eq_left h0]; exact ih (by omega)
  | case2 k hk0 hk' _ h0 => rw [climb, dite_eq_left hk0, ite_eq_right h0]; exact hk
  | case3 k hk0 => rw [climb, dite_eq_right hk0]; exact hk

/-- What `locate` needs to know about root `r`. -/
theorem root_words {m : Mem} {e : Nat} (h : Space m e) {r off : UInt64} (hr : r.toNat < count m)
    (hc : Contains m r.toNat off.toNat) :
    let l := m.read (7 + 3 * r.toNat)
    let p := (off - m.read (6 + 3 * r.toNat)) >>> m.read 4
    Room m (m.read (8 + 3 * r.toNat)).toNat l.toNat ∧
      p.toNat = (off.toNat - offsetOf m r.toNat) / 2 ^ minOf m ∧
      p.toNat < 2 ^ levelOf m r.toNat ∧
      (single l + p).toNat = 2 ^ levelOf m r.toNat + p.toNat ∧
      (single l + p).toNat < 2 ^ (l.toNat + 1) := by
  intro l p
  have hm := h.tree.room _ hr
  have hl := hm.level
  have hle : m.read (6 + 3 * r.toNat) ≤ off := hc.1
  have hp := h.page
  have e1 : p.toNat = (off.toNat - offsetOf m r.toNat) / 2 ^ minOf m := by
    simp only [p]
    rw [toNat_shr (by have : (m.read 4).toNat = minOf m := rfl
                      omega), toNat_sub hle]; rfl
  have e2 := page_lt hc
  rw [← e1] at e2
  have el : l.toNat = levelOf m r.toNat := rfl
  have : 2 ^ levelOf m r.toNat ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hl
  have e3 : (single l + p).toNat = 2 ^ levelOf m r.toNat + p.toNat := by
    rw [UInt64.toNat_add, toNat_single (by omega), el]; omega
  refine ⟨hm, e1, e2, e3, ?_⟩
  rw [e3, el, Nat.pow_succ]; omega

/-- Finds the live block of root `r` that contains an offset the root contains. -/
@[inline] def locateIn (m : Mem) (e : UInt64) (h : Space m e.toNat) (off r : UInt64)
    (hr : r.toNat < count m) (hc : Contains m r.toNat off.toNat) : Mem :=
  have h4 : 5 < m.size := by have := h.six; have := h.size; omega
  have ha := h.tree.row hr
  have hw := root_words h hr hc
  let a := m.get (BlockTree.row r + 2) (by omega)
  let l := m.get (BlockTree.row r + 1) (by omega)
  let mn := m.get 4 (by simp; omega)
  let p := (off - m.get (BlockTree.row r) (by omega)) >>> mn
  have ea : a = m.read (8 + 3 * r.toNat) := by simp only [a, Mem.get_eq, ha.2.2.1]
  have el : l = m.read (7 + 3 * r.toNat) := by simp only [l, Mem.get_eq, ha.2.1]
  have ep : p = (off - m.read (6 + 3 * r.toNat)) >>> m.read 4 := by
    simp only [p, mn, Mem.get_eq, ha.1, UInt64.reduceToNat]
  have hm : Room m a.toNat l.toNat := by rw [ea, el]; exact hw.1
  have hj : (single l + p).toNat < 2 ^ (l.toNat + 1) := by rw [el, ep]; exact hw.2.2.2.2
  let k := climb m a (single l + p) 0 l hm hj
  have hk : k.toNat ≤ l.toNat := climb_le hm hj 0 (by simp)
  have hb : (a + ((single l + p) >>> k)).toNat < m.size := by
    have h1 := hm.size; have h2 := hm.word; have h3 := hm.level
    have h5 := Nat.div_le_self (single l + p).toNat (2 ^ k.toNat)
    rw [UInt64.toNat_add, toNat_shr (by omega)]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega)
  if tag (m.get (a + ((single l + p) >>> k)) hb) = 2 then
    answer m (by omega) ((a >>> (1 : UInt64)) + ((p >>> k) <<< k)) 0 (k + mn)
  else status m (by omega) 5

/-- Finds the live block that contains an offset. Answers with its first page and its
order, or with status 5 if there is none. -/
def locate (m : Mem) (e : UInt64) (h : Space m e.toNat) (off : UInt64) : Mem :=
  have h4 : 5 < m.size := by have := h.six; have := h.size; omega
  let r := findRoot m h.tree off 0
  if hr : r < m.get 5 (by simpa using h4) then
    have hr' : r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    locateIn m e h off r hr' ((findRoot_spec h.tree off 0 (by simp)).2.1 hr')
  else status m (by omega) 5

/-- A block contains an offset. -/
def Holding (off : Nat) (b : Block) : Prop := b.offset ≤ off ∧ off < b.stop

theorem root_of_live {m : Mem} {b : Block} (hb : b ∈ (stateOf m).live) :
    ∃ r < count m, b ∈ (treeOf m r).liveBlocks (offsetOf m r) (levelOf m r + minOf m) := by
  obtain ⟨p, hp, hb⟩ := Cada.BlockTree.mem_live.mp hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  exact ⟨r, List.mem_range.mp hr, hb⟩

theorem live_of_root {m : Mem} {r : Nat} {b : Block} (hr : r < count m)
    (hb : b ∈ (treeOf m r).liveBlocks (offsetOf m r) (levelOf m r + minOf m)) :
    b ∈ (stateOf m).live :=
  Cada.BlockTree.mem_live.mpr
    ⟨(rootOf m r, treeOf m r), List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩, hb⟩

/-- What `locate` answers. -/
def Located (m m' : Mem) (off : Nat) : Prop :=
  Quiet m m' ∧ ((m'.read 0 = 0 ∧ ∃ b ∈ (stateOf m).live, Holding off b ∧
      (m'.read 1).toNat = pageAt m b.offset ∧ (m'.read 3).toNat = b.order) ∨
    (m'.read 0 = 5 ∧ ∀ b ∈ (stateOf m).live, ¬ Holding off b))

theorem locateIn_spec {m : Mem} {e : UInt64} (h : Space m e.toNat) (off r : UInt64)
    (hr' : r.toNat < count m) (hc : Contains m r.toNat off.toNat) :
    Located m (locateIn m e h off r hr' hc) off.toNat := by
  have h4 : 5 < m.size := by have := h.six; have := h.size; omega
  unfold locateIn Located
  simp only
  have ha := h.tree.row hr'
  obtain ⟨w1, w2, w3, w4, w5⟩ := root_words h hr' hc
  have hh := h.tree.holds _ hr'
  -- any live block that contains the offset is in this root
  have only : ∀ b ∈ (stateOf m).live, Holding off.toNat b →
      b ∈ (treeOf m r.toNat).liveBlocks
        (offsetOf m r.toNat)
        (levelOf m r.toNat + minOf m) := by
    intro b hb ⟨b1, b2⟩
    obtain ⟨s, hs, hb⟩ := root_of_live hb
    have hw := h.tree.wellFormed hs
    have hroot := h.tree.invariant.root (p := (rootOf m s, treeOf m s))
      (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)
    have hi := Cada.BlockTree.Tree.live_within _ hroot.1 hroot.2 b hb
    have hcs : Contains m s off.toNat := by
      have i1 : offsetOf m s ≤ b.offset := hi.1
      have i2 : b.stop ≤ offsetOf m s + 2 ^ (levelOf m s + minOf m) := hi.2.1
      exact ⟨by omega, by omega⟩
    rw [h.tree.contains_unique hr' hs hc hcs]; exact hb
  simp only [Mem.get_eq, ha.1, ha.2.1, ha.2.2.1, UInt64.reduceToNat]
  have hl := (h.tree.room _ hr').level
  have htop : m.read ((m.read (8 + 3 * r.toNat)).toNat +
      (single (m.read (7 + 3 * r.toNat)) + (off - m.read (6 + 3 * r.toNat)) >>> m.read 4).toNat /
        2 ^ (m.read (7 + 3 * r.toNat)).toNat) ≠ 0 := by
    have : (2 ^ levelOf m r.toNat + ((off - m.read (6 + 3 * r.toNat)) >>> m.read 4).toNat) /
        2 ^ levelOf m r.toNat = 1 := by
      rw [Nat.add_div_left _ (Nat.two_pow_pos _), Nat.div_eq_of_lt w3]
    rw [w4, show (m.read (7 + 3 * r.toNat)).toNat = levelOf m r.toNat from rfl, this,
      show (m.read (8 + 3 * r.toNat)).toNat = baseOf m r.toNat from rfl, hh.top]
    exact nodeWord_ne hl _
  have hcl := climb_spec w1 w5 htop 0 (by simp) (fun d hd => absurd hd (Nat.not_lt_zero d))
  simp only at hcl
  generalize climb m _ _ 0 _ w1 w5 = k at hcl ⊢
  obtain ⟨c1, c2, c3⟩ := hcl
  have hlive := climb_live (off := off.toNat) (mn := minOf m) hl hh hc.1 (page_lt hc) c1
    (by rw [← w2, ← w4]; exact c2) (fun d hd => by rw [← w2, ← w4]; exact c3 d hd)
  rw [← w2, ← w4] at hlive
  have c1 : k.toNat ≤ levelOf m r.toNat := c1
  have ek : (m.read (8 + 3 * r.toNat) + (single (m.read (7 + 3 * r.toNat)) +
      (off - m.read (6 + 3 * r.toNat)) >>> m.read 4) >>> k).toNat = baseOf m r.toNat +
      (single (m.read (7 + 3 * r.toNat)) +
        (off - m.read (6 + 3 * r.toNat)) >>> m.read 4).toNat / 2 ^ k.toNat := by
    have h1 := w1.size; have h2 := w1.word
    have h5 := Nat.div_le_self (single (m.read (7 + 3 * r.toNat)) +
      (off - m.read (6 + 3 * r.toNat)) >>> m.read 4).toNat (2 ^ k.toNat)
    rw [UInt64.toNat_add, toNat_shr (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [ek]
  split
  next ht =>
    obtain ⟨b, hb, b1, b2, b3, b4⟩ := hlive.1 (by rw [ht]; rfl)
    refine ⟨answer_quiet .., .inl ⟨by simp [answer, Mem.read_set], b, live_of_root hr' hb,
      ⟨b2, b3⟩, ?_, ?_⟩⟩
    · have hlb := live_of_root hr' hb
      obtain ⟨_, s, hs, u, _, hcs, _, hpg, hu⟩ := h.block_root hlb
      have hroot := h.tree.invariant.root (p := (rootOf m r.toNat, treeOf m r.toNat))
        (List.mem_map.mpr ⟨_, List.mem_range.mpr hr', rfl⟩)
      have hi := Cada.BlockTree.Tree.live_within _ hroot.1 hroot.2 b hb
      have hcb : Contains m r.toNat b.offset :=
        ⟨hi.1, by have i2 : b.stop ≤ offsetOf m r.toNat + 2 ^ (levelOf m r.toNat + minOf m) :=
                    hi.2.1
                  omega⟩
      have hlt := (h.pageAt_lt hr' hcb).1
      have hes := h.size; have hew := h.word
      rw [pageAt_root h.tree hr' hcb, b4] at hlt ⊢
      have e1 : (m.read (8 + 3 * r.toNat) >>> (1 : UInt64)).toNat = baseOf m r.toNat / 2 := by
        simp [baseOf, Nat.shiftRight_eq_div_pow]
      have e2 : ((off - m.read (6 + 3 * r.toNat)) >>> m.read 4 >>> k <<< k).toNat =
          ((off - m.read (6 + 3 * r.toNat)) >>> m.read 4).toNat / 2 ^ k.toNat * 2 ^ k.toNat := by
        rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show k.toNat < 64 by omega),
          toNat_shr (by omega), Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) (UInt64.toNat_lt _))
      have e3 : (answer m (by omega) (m.read (8 + 3 * r.toNat) >>> (1 : UInt64) +
          (off - m.read (6 + 3 * r.toNat)) >>> m.read 4 >>> k <<< k) 0 (k + m.read 4)).read 1 =
          m.read (8 + 3 * r.toNat) >>> (1 : UInt64) +
            (off - m.read (6 + 3 * r.toNat)) >>> m.read 4 >>> k <<< k := by
        simp [answer, Mem.read_set]
      rw [e3, UInt64.toNat_add, e1, e2]
      exact Nat.mod_eq_of_lt (by omega)
    · have e3 : ∀ g o, (answer m (by omega) g 0 o).read 3 = o := by
        intro g o; simp [answer, Mem.read_set]
      have := h.page
      rw [e3, b1, UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (by have : (m.read 4).toNat = minOf m := rfl
                                 omega)
  next ht =>
    refine ⟨status_quiet .., .inr ⟨read_status .., fun b hb hx => ?_⟩⟩
    exact hlive.2 (fun h2 => ht (UInt64.toNat_inj.mp h2)) b (only b hb hx) hx

theorem locate_spec {m : Mem} {e : UInt64} (h : Space m e.toNat) (off : UInt64) :
    Located m (locate m e h off) off.toNat := by
  have h4 : 5 < m.size := by have := h.six; have := h.size; omega
  have hf := findRoot_spec h.tree off 0 (by simp)
  unfold locate
  simp only
  split
  next hr => exact locateIn_spec ..
  next hr =>
    have hr' : ¬ (findRoot m h.tree off 0).toNat < count m := by
      simpa [count, UInt64.lt_iff_toNat_lt] using hr
    refine ⟨status_quiet .., .inr ⟨read_status .., fun b hb ⟨b1, b2⟩ => ?_⟩⟩
    obtain ⟨_, s, hs, u, _, hcs, hst, _⟩ := h.block_root hb
    exact hf.2.2 (by omega) s (by simp) hs ⟨by have := hcs.1; omega, by omega⟩

end Cada.Core.Heap

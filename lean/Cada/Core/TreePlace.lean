-- SPDX-License-Identifier: MIT
import Cada.Core.TreeTake

/-!
# Block tree: boot-time placement

The demands are pairs of words after the last tree: an order, and where the
offset of its block goes. They are served from the largest order to the smallest,
which is what makes `place` succeed whenever any placement exists. Nothing is
sorted: one pass over the demands serves one order.
-/

namespace Cada.Core.BlockTree

/-! ## What a take leaves alone -/

/-- Only the status and words of trees differ, besides the answer words. -/
structure Keeps (m m' : Mem) : Prop where
  /-- The memory is as large. -/
  size : m'.size = m.size
  /-- Every other word is as it was. -/
  other : ∀ q, 4 ≤ q → Outside m q → m'.read q = m.read q

/-- Two memories have the same roots and trees in the same places. -/
structure SamePlaces (m m' : Mem) : Prop where
  /-- As many roots. -/
  count : count m' = count m
  /-- At the same addresses. -/
  base : ∀ r < BlockTree.count m, baseOf m' r = baseOf m r
  /-- Of the same levels. -/
  level : ∀ r < BlockTree.count m, levelOf m' r = levelOf m r

theorem SamePlaces.of_table {m m' : Mem}
    (h : ∀ q, 4 ≤ q → q < 6 + 3 * BlockTree.count m → m'.read q = m.read q) : SamePlaces m m' := by
  refine ⟨?_, fun r hr => ?_, fun r hr => ?_⟩
  · unfold BlockTree.count; rw [h 5 (by omega) (by omega)]
  · unfold baseOf; rw [h _ (by omega) (by omega)]
  · unfold levelOf; rw [h _ (by omega) (by omega)]

theorem SamePlaces.outside {m m' : Mem} (h : SamePlaces m m') (q : Nat) :
    Outside m' q ↔ Outside m q := by
  unfold Outside
  rw [h.count]
  refine and_congr_right fun _ => forall_congr' fun r => forall_congr' fun hr => ?_
  rw [h.base r hr, h.level r hr]

theorem Keeps.places {m m' : Mem} (w : Wf m) (h : Keeps m m') : SamePlaces m m' :=
  .of_table fun q h1 h2 => h.other q h1 ⟨by omega, fun r hr => by have := w.after r hr; omega⟩

theorem Keeps.trans {a b c : Mem} (w : Wf a) (h : Keeps a b) (h' : Keeps b c) : Keeps a c :=
  ⟨h'.size.trans h.size, fun q h4 hq =>
    (h'.other q h4 (((h.places w).outside q).mpr hq)).trans (h.other q h4 hq)⟩

theorem Keeps.of_quiet {m m' : Mem} (h : Quiet m m') : Keeps m m' := ⟨h.1, fun q h4 _ => h.2 q h4⟩

theorem commit_size (p : BlockTree) (kind off ord : UInt64) :
    (commit p kind off ord).mem.size = p.mem.size := by
  unfold commit
  simp only
  split
  · simp only [commitIn]
    repeat' split
    all_goals simp [status]
  · simp [status]

theorem commit_keeps (p : BlockTree) (kind off ord : UInt64) :
    Keeps p.mem (commit p kind off ord).mem :=
  ⟨commit_size .., fun _ _ hq => commit_other p kind off ord hq⟩

theorem carveAt_size (p : BlockTree) (off ord o : UInt64) :
    (carveAt p off ord o).mem.size = p.mem.size := by
  unfold carveAt
  simp only
  split
  · simp only [carveIn]
    repeat' split
    all_goals simp [status, answer]
  · simp [status]

theorem carveAt_keeps (p : BlockTree) (off ord o : UInt64) :
    Keeps p.mem (carveAt p off ord o).mem :=
  ⟨carveAt_size .., fun _ h4 hq => carveAt_other p off ord o h4 hq⟩

theorem plan_keeps (p : BlockTree) (o : UInt64) : Keeps p.mem (plan p o).mem :=
  .of_quiet (planMem_quiet p.wf o)

theorem takeLoop_keeps (p : BlockTree) (o fuel : UInt64) :
    Keeps p.mem (takeLoop p o fuel).mem := by
  induction p, fuel using takeLoop.induct (o := o) with
  | case1 p fuel hf q hs =>
    rename_i h0 kind hk2 hk
    rw [takeLoop, dite_eq_left hf]
    exact (ite_eq_left h0).symm ▸ (ite_eq_left hk2).symm ▸ (ite_eq_left hk).symm ▸
      (plan_keeps p o).trans p.wf (commit_keeps ..)
  | case2 p fuel hf q hs =>
    rename_i h0 kind hk2 hk
    rw [takeLoop, dite_eq_left hf]
    exact (ite_eq_left h0).symm ▸ (ite_eq_left hk2).symm ▸ (ite_eq_right hk).symm ▸
      (plan_keeps p o).trans p.wf (carveAt_keeps ..)
  | case3 p fuel hf q hs =>
    rename_i h0 kind off ord hk ih
    rw [takeLoop, dite_eq_left hf]
    exact (ite_eq_left h0).symm ▸ (ite_eq_right hk).symm ▸
      ((plan_keeps p o).trans p.wf (commit_keeps ..)).trans p.wf ih
  | case4 p fuel hf q hs =>
    rename_i h0
    rw [takeLoop, dite_eq_left hf]
    exact (ite_eq_right h0).symm ▸ plan_keeps p o
  | case5 p fuel hf =>
    rw [takeLoop, dite_eq_right hf]
    exact .of_quiet (status_quiet (by have := p.wf.table; omega) 3)

theorem take_keeps (p : BlockTree) (o : UInt64) : Keeps p.mem (take p o).mem := takeLoop_keeps ..

/-! ## The demands -/

/-- `n` demands lie at `at`, after every tree. -/
structure Demands (m : Mem) (a n : Nat) : Prop where
  /-- In memory. -/
  size : a + 2 * n ≤ m.size
  /-- In the range of a word. -/
  word : a + 2 * n < 2 ^ 64
  /-- After the table. -/
  table : 6 + 3 * count m ≤ a
  /-- After the trees. -/
  trees : ∀ r < count m, baseOf m r + 2 ^ (levelOf m r + 1) ≤ a

theorem Demands.outside {m : Mem} {a n q : Nat} (h : Demands m a n) (hq : a ≤ q) : Outside m q :=
  ⟨by have := h.table; omega, fun r hr => .inr (by have := h.trees r hr; omega)⟩

theorem Demands.same {m m' : Mem} {a n : Nat} (h : Demands m a n) (hs : m'.size = m.size)
    (hp : SamePlaces m m') : Demands m' a n :=
  ⟨hs ▸ h.size, h.word, hp.count ▸ h.table, fun r hr => by
    have hr := hp.count ▸ hr
    rw [hp.base r hr, hp.level r hr]; exact h.trees r hr⟩

/-- Addresses of the two words of demand `i`. -/
theorem Demands.addr {m : Mem} {a n i : UInt64} (h : Demands m a.toNat n.toNat) (hi : i < n) :
    (a + (i + i)).toNat = a.toNat + 2 * i.toNat ∧
      (a + (i + i) + 1).toNat = a.toNat + 2 * i.toNat + 1 ∧
      a.toNat + 2 * i.toNat + 1 < m.size ∧ 4 ≤ a.toNat ∧ (i + 1).toNat = i.toNat + 1 := by
  have := h.size; have := h.word; have := h.table
  have hi : i.toNat < n.toNat := hi
  simp only [UInt64.toNat_add, UInt64.reduceToNat]
  omega

/-- A word after the trees can change. -/
theorem Wf.write {m : Mem} (h : Wf m) {a n : Nat} (hd : Demands m a n) (q v : UInt64)
    (hq : a ≤ q.toNat) (hs : q.toNat < m.size) :
    Wf (m.set q v hs) ∧ stateOf (m.set q v hs) = stateOf m ∧ SamePlaces m (m.set q v hs) := by
  have hr : ∀ x, x ≠ q.toNat → (m.set q v hs).read x = m.read x := by
    intro x hx; rw [Mem.read_set, ite_eq_right hx]
  have ht := hd.table
  have u := h.update (m' := m.set q v hs) (by simp) (ts := treeOf m)
    (fun x _ h2 => hr x (by omega))
    (fun r hr' => (h.holds r hr').frame fun j hj => hr _ (by
      have := hd.trees r hr'; have := hj.lt; omega))
  refine ⟨u.1, ?_, .of_table fun x _ h2 => hr x (by omega)⟩
  simp only [stateOf, u.2.1, u.2.2.1]
  congr 1
  exact List.map_congr_left fun r hr => by
    have := u.2.2.2 r (List.mem_range.mp hr); rw [this.1, this.2]

/-! ## Serving them -/

/-- Records the block that a take has just answered with. -/
@[inline] def note (p : BlockTree) (a n i : UInt64) (h : Demands p.mem a.toNat n.toNat)
    (hi : i < n) : BlockTree :=
  have ha := h.addr hi
  ⟨p.mem.set (a + (i + i) + 1) (p.mem.get 2 (by simp; omega)) (by omega),
    (p.wf.write h _ _ (by omega) (by omega)).1⟩

theorem note_demands {p : BlockTree} {a n i : UInt64} (h : Demands p.mem a.toNat n.toNat)
    (hi : i < n) : Demands (note p a n i h hi).mem a.toNat n.toNat := by
  have ha := h.addr hi
  exact h.same (by simp [note]) (p.wf.write h _ _ (by omega) (by omega)).2.2

theorem take_demands {p : BlockTree} {a n : Nat} (h : Demands p.mem a n) (o : UInt64) :
    Demands (take p o).mem a n := h.same (take_keeps p o).size ((take_keeps p o).places p.wf)

/-- Serves the demands of order `k` from demand `i` on, until one is refused. -/
def serve (p : BlockTree) (a n k i : UInt64) (h : Demands p.mem a.toNat n.toNat) : BlockTree :=
  if hi : i < n then
    have ha := h.addr hi
    if p.mem.get (a + (i + i)) (by omega) = k then
      let q := take p k
      have hq := take_demands h k
      if q.mem.get 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) (hq.addr hi).2.2.1) = 0 then
        serve (note q a n i hq hi) a n k (i + 1) (note_demands hq hi)
      else q
    else serve p a n k (i + 1) h
  else p
termination_by n.toNat - i.toNat
decreasing_by all_goals (have hi' : i.toNat < n.toNat := hi; rw [ha.2.2.2.2]; omega)

theorem serve_demands (p : BlockTree) (a n k i : UInt64) (h : Demands p.mem a.toNat n.toNat) :
    Demands (serve p a n k i h).mem a.toNat n.toNat := by
  induction p, i, h using serve.induct (a := a) (n := n) (k := k) with
  | case1 p i h hi ha hk q hq h0 ih =>
    rw [serve, dite_eq_left hi, ite_eq_left hk]; exact (ite_eq_left h0).symm ▸ ih
  | case2 p i h hi ha hk q hq h0 =>
    rw [serve, dite_eq_left hi, ite_eq_left hk]; exact (ite_eq_right h0).symm ▸ hq
  | case3 p i h hi ha hk ih => rw [serve, dite_eq_left hi, ite_eq_right hk]; exact ih
  | case4 p i h hi => rw [serve, dite_eq_right hi]; exact h

/-- Serves every demand of order `k` or less, the largest first. -/
def rounds (p : BlockTree) (a n k : UInt64) (h : Demands p.mem a.toNat n.toNat) : BlockTree :=
  let q := serve p a n k 0 h
  have hq : Demands q.mem a.toNat n.toNat := serve_demands p a n k 0 h
  have hs : 0 < q.mem.size := by have := q.wf.table; omega
  if q.mem.get 0 hs = 0 then
    if hk : 0 < k then rounds q a n (k - 1) hq else q
  else q
termination_by k.toNat
decreasing_by have hk' : 0 < k.toNat := hk; rw [pred_toNat hk']; omega

/-- No demand from `i` on has an order over 63. -/
def allSmall (m : Mem) (a n i : UInt64) (h : Demands m a.toNat n.toNat) : Bool :=
  if hi : i < n then
    have ha := h.addr hi
    if m.get (a + (i + i)) (by omega) ≤ 63 then allSmall m a n (i + 1) h else false
  else true
termination_by n.toNat - i.toNat
decreasing_by have hi' : i.toNat < n.toNat := hi; rw [ha.2.2.2.2]; omega

/-- Where the tree of root `r` ends. -/
@[inline] def treeEnd (p : BlockTree) (r : UInt64) (hr : r.toNat < count p.mem) : UInt64 :=
  have ha := p.wf.row hr
  p.mem.get (row r + 2) (by omega) + single (p.mem.get (row r + 1) (by omega) + 1)

theorem toNat_treeEnd (p : BlockTree) (hs : p.mem.size < 2 ^ 64) (r : UInt64)
    (hr : r.toNat < count p.mem) : (treeEnd p r hr).toNat =
      baseOf p.mem r.toNat + 2 ^ (levelOf p.mem r.toNat + 1) := by
  have ha := p.wf.row hr
  have hm := p.wf.room _ hr
  have hl := hm.level
  have := hm.size
  have e1 : (p.mem.read (7 + 3 * r.toNat) + 1).toNat = levelOf p.mem r.toNat + 1 := by
    unfold levelOf at *; rw [UInt64.toNat_add]; simp; omega
  unfold treeEnd
  simp only
  rw [Mem.get_eq, Mem.get_eq, ha.2.1, ha.2.2.1, UInt64.toNat_add, toNat_single (by omega), e1]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this hs)

theorem count_pred {p : BlockTree} (h : 5 < p.mem.size) (hc : ¬ p.mem.get 5 h = 0) :
    (p.mem.get 5 h - 1).toNat + 1 = count p.mem := by
  have h0 : 0 < (p.mem.get 5 h).toNat :=
    Nat.pos_of_ne_zero fun e => hc (UInt64.toNat_inj.mp (by simpa using e))
  have e : (p.mem.get 5 h).toNat = count p.mem := by simp [count]
  rw [pred_toNat h0]; omega

/-- Where the last tree ends, or the table if there is none. -/
@[inline] def treesEnd (p : BlockTree) : UInt64 :=
  have h5 : 5 < p.mem.size := by have := p.wf.table; omega
  if hc : p.mem.get 5 h5 = 0 then 6
  else treeEnd p (p.mem.get 5 h5 - 1) (by have := count_pred h5 hc; omega)

theorem treesEnd_spec (p : BlockTree) (hs : p.mem.size < 2 ^ 64) {a : UInt64}
    (h : treesEnd p ≤ a) : 6 + 3 * count p.mem ≤ a.toNat ∧
      ∀ r < count p.mem, baseOf p.mem r + 2 ^ (levelOf p.mem r + 1) ≤ a.toNat := by
  have h : (treesEnd p).toNat ≤ a.toNat := h
  have h5 : 5 < p.mem.size := by have := p.wf.table; omega
  unfold treesEnd at h
  simp only at h
  split at h
  next hc =>
    have e : count p.mem = 0 := by
      unfold count; rw [Mem.get_eq] at hc; simpa using congrArg UInt64.toNat hc
    simp only [UInt64.reduceToNat] at h
    exact ⟨by omega, fun r hr => by omega⟩
  next hc =>
    have hn := count_pred h5 hc
    rw [toNat_treeEnd p hs] at h
    have hc' : (p.mem.get 5 h5 - 1).toNat < count p.mem := by omega
    have := p.wf.after _ hc'
    have := Nat.two_pow_pos (levelOf p.mem (p.mem.get 5 h5 - 1).toNat + 1)
    refine ⟨by omega, fun r hr => ?_⟩
    rcases Nat.lt_or_ge r (p.mem.get 5 h5 - 1).toNat with h1 | h1
    · have := p.wf.apart r _ h1 hc'; omega
    · rw [show r = (p.mem.get 5 h5 - 1).toNat by omega]; exact h

/-- Memory of at least `len` words that holds a block tree. -/
structure Tail (len : UInt64) where
  /-- The tree. -/
  tree : BlockTree
  /-- It has at least this many words. -/
  room : len.toNat ≤ tree.mem.size
  /-- An array's size is the size of something in memory. -/
  small : tree.mem.size < 2 ^ 64

/-- The `n` demands at `a` fit between the trees and the end of the memory. -/
def fitsAt (len a n : UInt64) (s : Tail len) : Prop :=
  treesEnd s.tree ≤ a ∧ a ≤ len ∧ n ≤ (len - a) >>> (1 : UInt64)

instance (len a n : UInt64) (s : Tail len) : Decidable (fitsAt len a n s) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem fitsAt.demands {len a n : UInt64} {s : Tail len} (h : fitsAt len a n s) :
    Demands s.tree.mem a.toNat n.toNat := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr := s.room; have hs := s.small
  have h2' : a.toNat ≤ len.toNat := h2
  have h3 : n.toNat ≤ ((len - a) >>> (1 : UInt64)).toNat := h3
  rw [toNat_shr (by decide), toNat_sub h2] at h3
  have := treesEnd_spec s.tree hs h1
  simp only [UInt64.reduceToNat, Nat.pow_one] at h3
  exact ⟨by omega, by omega, this.1, this.2⟩

/-- Serves all `n` demands at `a`, or refuses. A refusal leaves a tree in which
some of them are served, so it is for the caller to start again. -/
@[export cada_tree_place]
def place (len a n : UInt64) (s : Tail len) : BlockTree :=
  have hs : 4 ≤ s.tree.mem.size := by have := s.tree.wf.table; omega
  if h : fitsAt len a n s then
    have hd := h.demands
    if allSmall s.tree.mem a n 0 hd then
      rounds ⟨status s.tree.mem hs 0, (s.tree.wf.quiet (status_quiet hs 0)).1⟩ a n 63
        (hd.same (status_quiet hs 0).1 ((Keeps.of_quiet (status_quiet hs 0)).places s.tree.wf))
    else ⟨status s.tree.mem hs 3, (s.tree.wf.quiet (status_quiet hs 3)).1⟩
  else ⟨status s.tree.mem hs 6, (s.tree.wf.quiet (status_quiet hs 6)).1⟩

end Cada.Core.BlockTree

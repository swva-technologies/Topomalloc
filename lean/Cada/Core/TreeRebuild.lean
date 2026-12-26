-- SPDX-License-Identifier: MIT
import Cada.Core.TreePlan

/-!
# Block tree: a tree from its leaves

The leaves are pairs of words in a memory of their own, which is only read: an offset, and
twice an order, plus 1 if the block is held. Each is taken where it is: the blocks around it
are split from the largest order down, by `commit`, and then it is taken. A split that does
not fit, because the block is divided already, changes nothing.

When all are taken, a plan for a smallest block finds something exactly if a byte is still
free. If not, the leaves that are free are given back.
-/

namespace Cada.Core.BlockTree

/-- `n` leaves, two words each. -/
structure Leaves (n : UInt64) where
  /-- The words. -/
  mem : Mem
  /-- There are two for each leaf. -/
  room : 2 * n.toNat ≤ mem.size
  /-- An array's size is the size of something in memory. -/
  small : mem.size < 2 ^ 64

theorem Leaves.addr {n : UInt64} (c : Leaves n) {i : UInt64} (h : i < n) :
    (i + i).toNat = 2 * i.toNat ∧ (i + i + 1).toNat = 2 * i.toNat + 1 ∧
      2 * i.toNat + 1 < c.mem.size ∧ (i + 1).toNat = i.toNat + 1 := by
  have h : i.toNat < n.toNat := h
  have := c.room; have := c.small
  have e : (i + i).toNat = 2 * i.toNat := by rw [UInt64.toNat_add]; omega
  refine ⟨e, ?_, by omega, ?_⟩ <;> rw [UInt64.toNat_add] <;> simp <;> omega

/-- The largest order of a root from `r` on, or `t` if that is larger. -/
def topFrom (m : Mem) (h : Wf m) (r t : UInt64) : UInt64 :=
  if hr : r < m.get 5 (by have := h.table; simp; omega) then
    have hr' : r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have ha := h.row hr'
    let o := m.get (row r + 1) (by omega) + m.get 4 (by have := h.table; simp; omega)
    topFrom m h (r + 1) (if t < o then o else t)
  else t
termination_by count m - r.toNat
decreasing_by
  have := h.few
  rw [UInt64.toNat_add]; simp; omega

theorem topFrom_spec {m : Mem} (h : Wf m) (r t : UInt64) (ht : t.toNat < 64) :
    (topFrom m h r t).toNat < 64 ∧ (topFrom m h r t).toNat =
      ((List.range' r.toNat (count m - r.toNat)).map fun s => levelOf m s + minOf m).foldl max
        t.toNat := by
  induction r, t using topFrom.induct (m := m) (h := h) with
  | case1 r t hr hr' ha o ih =>
    simp only [dite_eq_ite] at ih
    have := h.few
    have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have eo : o.toNat = levelOf m r.toNat + minOf m := by
      simp only [o, Mem.get_eq, ha.2.1, UInt64.reduceToNat]; exact h.rootOrder hr'
    have em : (if t < o then o else t).toNat = max t.toNat (levelOf m r.toNat + minOf m) := by
      rw [← eo]
      split
      next hlt => have : t.toNat < o.toNat := hlt; omega
      next hlt => have : ¬ t.toNat < o.toNat := hlt; omega
    have hb := ih (by rw [em]; have := h.order _ hr'; omega)
    rw [topFrom, dite_eq_left hr]
    refine ⟨hb.1, hb.2.trans ?_⟩
    rw [em, e, show count m - r.toNat = count m - (r.toNat + 1) + 1 by omega, List.range'_succ,
      List.map_cons, List.foldl_cons]
  | case2 r t hr =>
    have hr' : ¬ r.toNat < count m := by simpa [count, UInt64.lt_iff_toNat_lt] using hr
    rw [topFrom, dite_eq_right hr, show count m - r.toNat = 0 by omega]
    exact ⟨ht, rfl⟩

/-- Splits what is around the block at `off` of order `ord`, from order `k` down. -/
def cut (p : BlockTree) (off ord k : UInt64) : BlockTree :=
  if ord < k then cut (commit p 1 ((off >>> k) <<< k) k) off ord (k - 1) else p
termination_by k.toNat
decreasing_by
  rename_i h
  have h : ord.toNat < k.toNat := h
  rw [pred_toNat (by omega)]; omega

/-- Gives back the leaves from `i` on that are free. -/
def freeFrom (n : UInt64) (c : @& Leaves n) (p : BlockTree) (i : UInt64) : BlockTree :=
  if h : i < n then
    have ha := c.addr h
    let w := c.mem.get (i + i + 1) (by omega)
    if w &&& 1 = 0 then
      freeFrom n c (commit p 3 (c.mem.get (i + i) (by omega)) (w >>> 1)) (i + 1)
    else freeFrom n c p (i + 1)
  else ⟨status p.mem (by have := p.wf.table; omega) 0, (p.wf.quiet (status_quiet _ 0)).1⟩
termination_by n.toNat - i.toNat
decreasing_by all_goals (have h : i.toNat < n.toNat := h; rw [(c.addr h).2.2.2]; omega)

/-- Takes the leaves from `i` on, and if they leave nothing free, gives back the free ones.
`top` is the largest order of a root. -/
def takeFrom (n : UInt64) (c : @& Leaves n) (top : UInt64) (p : BlockTree) (i : UInt64) :
    BlockTree :=
  if h : i < n then
    have ha := c.addr h
    let off := c.mem.get (i + i) (by omega)
    let ord := c.mem.get (i + i + 1) (by omega) >>> 1
    let q := commit (cut p off ord top) 0 off ord
    if q.mem.get 0 (by have := q.wf.table; simp; omega) = 0 then takeFrom n c top q (i + 1)
    else q
  else
    let q := plan p (p.mem.get 4 (by have := p.wf.table; simp; omega))
    have hq : 4 ≤ q.mem.size := by have := q.wf.table; omega
    if q.mem.get 0 (by simp; omega) = 0 then
      ⟨status q.mem hq 7, (q.wf.quiet (status_quiet hq 7)).1⟩
    else freeFrom n c q 0
termination_by n.toNat - i.toNat
decreasing_by (have h : i.toNat < n.toNat := h; rw [(c.addr h).2.2.2]; omega)

/-- Divides a tree that has just started so that it has these `n` leaves: status 0 if it does
now, 4 if a leaf does not fit, and 7 if the leaves do not cover the roots. After a refusal
the tree is still a tree, but it is for the caller to start again.

It only reads the leaves, so it has no `@[export]`; `fitsAll` says why. Its C name is
`cada_tree_rebuild`. -/
def rebuildAll (n : UInt64) (c : @& Leaves n) (p : BlockTree) : BlockTree :=
  takeFrom n c (topFrom p.mem p.wf 0 0) p 0

end Cada.Core.BlockTree

-- SPDX-License-Identifier: MIT
import Cada.Core.TreeCarve

/-!
# Block tree: a whole take

For a region the caller already owns, no step needs the kernel. So `take` makes all the splits
it needs in one pass, after one search. Merges it still plans and commits one at a time.
-/

namespace Cada.Core.BlockTree

/-- Only the words of the tree change. -/
theorem refresh_other (m : Mem) (a j k l : UInt64) (h : Room m a.toNat l.toNat)
    (hj : InTree j.toNat k.toNat l.toNat) {q : Nat}
    (hq : q < a.toNat ∨ a.toNat + 2 ^ (l.toNat + 1) ≤ q) :
    (refresh m a j k l h hj).read q = m.read q := by
  induction m, j, k, h, hj using refresh.induct (a := a) (l := l) with
  | case1 m j k h hj hk _ _ _ h0 _ _ ih =>
    have hlt := (hj.up hk).2.2.lt
    have ej := (hj.up hk).2.1
    rw [refresh, dite_eq_left hk, ih, Mem.read_set, ite_eq_right (by omega)]
  | case2 m j k h hj hk => rw [refresh, dite_eq_right hk]

theorem edit_other (m : Mem) (a j k l kind : UInt64) (h : Room m a.toNat l.toNat)
    (hj : InTree j.toNat k.toNat l.toNat) {q : Nat}
    (hq : q < a.toNat ∨ a.toNat + 2 ^ (l.toNat + 1) ≤ q) :
    (edit m a j k l kind h hj).read q = m.read q := by
  have h0 := h.addr rfl rfl hj.lt
  have hlt := hj.lt
  unfold edit
  split
  · rw [Mem.read_set, ite_eq_right (by omega)]
  split
  · rw [Mem.read_set, ite_eq_right (by omega)]
  next hk =>
    have hh := hj.halfAddrs h hk
    have hk' : 0 < k.toNat := Nat.pos_of_ne_zero fun e => hk (UInt64.toNat_inj.mp (by simpa using e))
    have h1 := (hj.halves hk').1.lt
    have h2 := (hj.halves hk').2.lt
    split
    · simp only [Mem.read_set]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    split
    · simp only [Mem.read_set]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    · rw [Mem.read_set, ite_eq_right (by omega)]

/-- A word of no tree, and not the status. -/
def Outside (m : Mem) (q : Nat) : Prop :=
  0 < q ∧ ∀ r < count m, q < baseOf m r ∨ baseOf m r + 2 ^ (levelOf m r + 1) ≤ q

theorem commit_other (p : BlockTree) (kind off ord : UInt64) {q : Nat} (hq : Outside p.mem q) :
    (commit p kind off ord).mem.read q = p.mem.read q := by
  have h0 := hq.1
  have st : ∀ (m : Mem) (h : 4 ≤ m.size) (v : UInt64), (status m h v).read q = m.read q := by
    intro m h v; rw [status, Mem.read_set, ite_eq_right (by simp; omega)]
  unfold commit
  simp only
  split
  next hr =>
    have hr' : (findRoot p.mem p.wf off 0).toNat < count p.mem := by
      simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have ha := p.wf.row hr'
    have hq := hq.2 _ hr'
    have hq : q < (p.mem.get (row (findRoot p.mem p.wf off 0) + 2) (by omega)).toNat ∨
        (p.mem.get (row (findRoot p.mem p.wf off 0) + 2) (by omega)).toNat +
          2 ^ ((p.mem.get (row (findRoot p.mem p.wf off 0) + 1) (by omega)).toNat + 1) ≤ q := by
      rw [Mem.get_eq, Mem.get_eq, ha.2.2.1, ha.2.1]; exact hq
    simp only [commitIn]
    split
    · split
      · split
        · exact (st _ _ _).trans ((refresh_other _ _ _ _ _ _ _ hq).trans (edit_other _ _ _ _ _ _ _ _ hq))
        · exact st ..
      · exact st ..
    · exact st ..
  · exact st p.mem (by have := p.wf.table; omega) _

theorem commit_answer (p : BlockTree) (kind off ord : UInt64) {q : Nat} (h0 : 0 < q) (h4 : q < 4) :
    (commit p kind off ord).mem.read q = p.mem.read q :=
  commit_other p kind off ord ⟨h0, fun r hr => by have := p.wf.after r hr; omega⟩

theorem carveAt_other (p : BlockTree) (off ord o : UInt64) {q : Nat} (h4 : 4 ≤ q)
    (hq : Outside p.mem q) : (carveAt p off ord o).mem.read q = p.mem.read q := by
  have an : ∀ (m : Mem) (h : 4 ≤ m.size), (answer m h 0 off o).read q = m.read q :=
    fun m h => (answer_quiet h 0 off o).2 q h4
  have st : ∀ (m : Mem) (h : 4 ≤ m.size), (status m h 4).read q = m.read q :=
    fun m h => (status_quiet h 4).2 q h4
  unfold carveAt
  simp only
  split
  next hr =>
    have hr' : (findRoot p.mem p.wf off 0).toNat < count p.mem := by
      simpa [count, UInt64.lt_iff_toNat_lt] using hr
    have ha := p.wf.row hr'
    have hq := hq.2 _ hr'
    have hq : q < (p.mem.get (row (findRoot p.mem p.wf off 0) + 2) (by omega)).toNat ∨
        (p.mem.get (row (findRoot p.mem p.wf off 0) + 2) (by omega)).toNat +
          2 ^ ((p.mem.get (row (findRoot p.mem p.wf off 0) + 1) (by omega)).toNat + 1) ≤ q := by
      rw [Mem.get_eq, Mem.get_eq, ha.2.2.1, ha.2.1]; exact hq
    simp only [carveIn]
    split
    · split
      · exact (an _ _).trans ((refresh_other _ _ _ _ _ _ _ hq).trans (carve_other _ _ _ _ _ _ _ _ hq))
      · exact st ..
    · exact st ..
  · exact st p.mem (by have := p.wf.table; omega)

/-- Plans, and makes merges, until a free block is large enough for one of order `o`, and then
takes the first part of it. It plans `fuel` times at most. -/
def takeLoop (p : BlockTree) (o fuel : UInt64) : BlockTree :=
  if hf : 0 < fuel then
    let q := plan p o
    have hs : 4 ≤ q.mem.size := by have := q.wf.table; omega
    if q.mem.get 0 (by simp; omega) = 0 then
      let kind := q.mem.get 1 (by simp; omega)
      let off := q.mem.get 2 (by simp; omega)
      let ord := q.mem.get 3 (by simp; omega)
      -- One bit tells a merge from a take or a split.
      if kind &&& 2 = 0 then
        if kind = 0 then commit q kind off ord else carveAt q off ord o
      else takeLoop (commit q kind off ord) o (fuel - 1)
    else q
  else
    have hs : 4 ≤ p.mem.size := by have := p.wf.table; omega
    ⟨status p.mem hs 3, (p.wf.quiet (status_quiet hs 3)).1⟩
termination_by fuel.toNat
decreasing_by have hf' : 0 < fuel.toNat := hf; rw [pred_toNat hf']; omega

/-- Takes a block of order `o`. The bound on the loop is more merges than any
take needs; see `take_eq`. -/
@[export cada_tree_take]
def take (p : BlockTree) (o : UInt64) : BlockTree := takeLoop p o 0x100000000

end Cada.Core.BlockTree

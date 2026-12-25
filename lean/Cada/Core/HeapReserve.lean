-- SPDX-License-Identifier: MIT
import Cada.Core.HeapStart

/-!
# Region heap: the slabs in reserve

`start` takes every slab that its budgets need, the largest first, as the
specification's `place` does. It goes through the classes once for each order, so
it sorts nothing.
-/

namespace Cada.Core.Heap

open Cada.Core.BlockTree
open Cada.Heap (Slab State Config classSize)
open Cada.BlockTree (Demand takeAll)

/-- The last page of the list of class `c`, or 0. -/
noncomputable def lastOf (m : Mem) (s : State) (c : Nat) : Nat :=
  (pagesIn m s.slabs c).getLast?.getD 0

theorem last_lt {m : Mem} {e : Nat} {s : State} (r : Repr m e s) (c : Nat) :
    lastOf m s c < e / 2 := by
  unfold lastOf
  rcases h : (pagesIn m s.slabs c).getLast? with _ | x
  · have := r.space.six; simp; omega
  · obtain ⟨sl, h1, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? h)
    exact (r.slab_room (List.mem_filter.mp h1).1).1

/-- The slabs that were taken for a list of demands. -/
noncomputable def slabsOf (cfg : Config) (placed : List (Demand × Block)) : List Slab :=
  placed.map fun x => .fresh cfg x.1.tag x.2

/-- What taking a slab for each of some demands has done: `m'` is `m` after it. -/
def Filled (m m' : Mem) (e : Nat) (s : State) (ds : List Demand) : Prop :=
  (m'.read 0 = 0 ∧ RowsKept m m' e ∧ ∃ placed tree, takeAll s.tree ds = .ok (placed, tree) ∧
      Repr m' e { s with tree, slabs := s.slabs ++ slabsOf s.config placed }) ∨
    (m'.read 0 ≠ 0 ∧ ∃ x, takeAll s.tree ds = .error x)

theorem Filled.nil {m : Mem} {e : Nat} {s : State} (r : Repr m e s) (h : m.read 0 = 0) :
    Filled m m e s [] :=
  .inl ⟨h, fun _ _ _ _ => rfl, [], s.tree, rfl, by simpa [slabsOf] using r⟩

theorem size_pos {m : Mem} (h : m.read 0 ≠ 0) : 0 < m.size := by
  refine Nat.pos_of_ne_zero fun h2 => h ?_
  unfold Mem.read Mem.size at *
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

theorem Filled.size {m m' : Mem} {e : Nat} {s : State} {ds : List Demand}
    (h : Filled m m' e s ds) : 0 < m'.size := by
  rcases h with ⟨_, _, _, _, _, r⟩ | ⟨h, _⟩
  · have := r.space.size; omega
  · exact size_pos h

/-- One list of demands after another. -/
theorem Filled.append {m m1 m2 : Mem} {e : Nat} {s : State} {ds es : List Demand}
    (h1 : Filled m m1 e s ds) (h0 : m1.read 0 = 0)
    (h2 : ∀ s', Repr m1 e s' → s'.config = s.config → (∀ placed tree,
      takeAll s.tree ds = .ok (placed, tree) →
        s' = { s with tree, slabs := s.slabs ++ slabsOf s.config placed } →
      Filled m1 m2 e s' es)) : Filled m m2 e s (ds ++ es) := by
  rcases h1 with ⟨_, k1, placed, tree, t1, r1⟩ | ⟨x, _⟩
  rotate_left
  · exact absurd h0 x
  unfold Filled
  rw [takeAll_append, t1]
  rcases h2 _ r1 rfl placed tree t1 rfl with ⟨a1, k2, placed', tree', t2, r2⟩ | ⟨a1, x, t2⟩
  · simp only at t2
    refine .inl ⟨a1, fun c f hc hf => (k2 c f hc hf).trans (k1 c f hc hf), placed ++ placed',
      tree', by simp only [t2], ?_⟩
    simpa [slabsOf, List.append_assoc] using r2
  · simp only at t2
    exact .inr ⟨a1, x, by simp only [t2]⟩

theorem Filled.refused {m m' : Mem} {e : Nat} {s : State} {ds es : List Demand}
    (h : Filled m m' e s ds) (h0 : m'.read 0 ≠ 0) : Filled m m' e s (ds ++ es) := by
  rcases h with ⟨x, _⟩ | ⟨_, x, t⟩
  · exact absurd x h0
  · exact .inr ⟨h0, x, by rw [takeAll_append, t]⟩

/-! ## One class -/

/-- `addSlab` at the end of the whole list. -/
theorem addSlab_last {m : Mem} {e c pv : UInt64} {s : State} (r : Repr m e.toNat s)
    (hc : c.toNat < 512) (hp : pv.toNat < e.toNat / 2) (hl : pv.toNat = lastOf m s c.toNat) :
    Filled m (addSlab m e c pv ⟨s, r⟩ hc hp) e.toNat s [⟨c.toNat, s.config.slabOrder c.toNat⟩] ∧
    ((addSlab m e c pv ⟨s, r⟩ hc hp).read 0 = 0 → ∀ s',
      Repr (addSlab m e c pv ⟨s, r⟩ hc hp) e.toNat s' → (∃ placed tree,
        takeAll s.tree [⟨c.toNat, s.config.slabOrder c.toNat⟩] = .ok (placed, tree) ∧
        s' = { s with tree, slabs := s.slabs ++ slabsOf s.config placed }) →
      ((addSlab m e c pv ⟨s, r⟩ hc hp).read 1).toNat =
        lastOf (addSlab m e c pv ⟨s, r⟩ hc hp) s' c.toNat) := by
  rcases addSlab_spec r hc hp hl with ⟨h0, b, tree, h1, h2, h3, h4, h5⟩ | ⟨h0, _, _, x, h1⟩
  · have ht : takeAll s.tree [⟨c.toNat, s.config.slabOrder c.toNat⟩] =
        .ok ([(⟨c.toNat, s.config.slabOrder c.toNat⟩, b)], tree) := by
      simp only [takeAll, h1]
    have hfree : 0 < (Slab.fresh s.config c.toNat b).pool.freeCount := by
      rw [(Cada.Heap.fresh_pool r.inv.1 hc b).2.1]; exact (r.inv.1.2 _ hc).2.1
    have hpages : ∀ c', pagesIn m (s.slabs ++ [.fresh s.config c.toNat b]) c' =
        if c' = c.toNat then pagesIn m s.slabs c.toNat ++ [pageAt m b.offset]
        else pagesIn m s.slabs c' := by
      intro c'
      rw [pagesIn_append, pagesIn_cons]
      by_cases ec : c' = c.toNat
      · rw [ite_eq_left ec, ite_eq_left ⟨ec.symm, hfree⟩, ec]; rfl
      · rw [ite_eq_right ec, ite_eq_right (fun h => ec h.1.symm)]
        exact List.append_nil _
    refine ⟨.inl ⟨h0, h4, _, tree, ht, ?_⟩, fun _ s' _ ⟨placed, tree', e1, e2⟩ => ?_⟩
    · exact h5 _ (List.perm_append_singleton ..) fun c' _ => hpages c'
    · rw [ht] at e1
      simp only [Except.ok.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      subst e2
      have e3 : pagesIn (addSlab m e c pv ⟨s, r⟩ hc hp) = pagesIn m := by
        funext l c'; unfold pagesIn; rw [h3.page]
      show _ = ((pagesIn _ (s.slabs ++ [.fresh s.config c.toNat b]) c.toNat).getLast?).getD 0
      rw [e3, hpages, ite_eq_left rfl, h2, h3.page]; simp
  · refine ⟨.inr ⟨by rw [h0]; decide, x, by simp only [takeAll, h1]⟩, fun h => ?_⟩
    rw [h0] at h; exact absurd h (by decide)

/-- Adds `n` slabs of class `c` after page `pv`, which is the last. -/
def fill (m : Mem) (e c n pv : UInt64) (hc : c.toNat < 512)
    (h : ∃ s, Repr m e.toNat s ∧ pv.toNat = lastOf m s c.toNat) : Mem :=
  if hn : 0 < n then
    have h' : ∃ s, Repr m e.toNat s := h.elim fun s r => ⟨s, r.1⟩
    have hp : pv.toNat < e.toNat / 2 := h.elim fun _ r => r.2 ▸ last_lt r.1 _
    let q := addSlab m e c pv h' hc hp
    have hq : ∃ s, Repr q e.toNat s ∧ (q.read 0 = 0 → (q.read 1).toNat = lastOf q s c.toNat) := by
      obtain ⟨s, r, hl⟩ := h
      obtain ⟨a, b⟩ := addSlab_last r hc hp hl
      rcases a with ⟨a0, _, placed, tree, a1, a2⟩ | ⟨a0, _⟩
      · exact ⟨_, a2, fun h0 => b h0 _ a2 ⟨placed, tree, a1, rfl⟩⟩
      · rcases addSlab_spec r hc hp hl with ⟨h0, _⟩ | ⟨_, h1, _⟩
        · exact absurd h0 a0
        · exact ⟨s, h1, fun h0 => absurd h0 a0⟩
    have h5 : 5 < q.size := by
      obtain ⟨_, r, _⟩ := hq
      have := r.space.six; have := r.space.size; omega
    if h0 : q.get 0 (by simp; omega) = 0 then
      fill q e c (n - 1) (q.get 1 (by simp; omega)) hc (by
        obtain ⟨s, r, hl⟩ := hq
        exact ⟨s, r, by simpa using hl (by simpa using h0)⟩)
    else q
  else m
termination_by n.toNat
decreasing_by
  have hn' : 0 < n.toNat := hn
  rw [pred_toNat hn']; omega

theorem fill_spec {m : Mem} {e c n pv : UInt64} (hc : c.toNat < 512) {s : State}
    (r : Repr m e.toNat s) (hl : pv.toNat = lastOf m s c.toNat) (h0 : m.read 0 = 0) :
    Filled m (fill m e c n pv hc ⟨s, r, hl⟩) e.toNat s
      (.replicate n.toNat ⟨c.toNat, s.config.slabOrder c.toNat⟩) := by
  generalize hk : n.toNat = k
  induction k generalizing m n pv s with
  | zero =>
    have hn : ¬ 0 < n := fun h => by have h : 0 < n.toNat := h; omega
    rw [fill, dite_eq_right hn]; exact .nil r h0
  | succ k ih =>
    have hn : 0 < n := by show 0 < n.toNat; omega
    have hp : pv.toNat < e.toNat / 2 := hl ▸ last_lt r _
    obtain ⟨a, b⟩ := addSlab_last r hc hp hl
    rw [fill, dite_eq_left hn, List.replicate_succ]
    show Filled _ _ _ _ ([_] ++ _)
    by_cases hz : (addSlab m e c pv ⟨s, r⟩ hc hp).read 0 = 0
    · simp only [Mem.get_eq, UInt64.reduceToNat]
      rw [dite_eq_left hz]
      refine a.append hz fun s' r' hs' placed tree t1 e1 => ?_
      rw [← hs']
      exact ih r' (b hz s' r' ⟨placed, tree, t1, e1⟩) hz (by
        rw [pred_toNat (by omega)]; omega)
    · simp only [Mem.get_eq, UInt64.reduceToNat]
      rw [dite_eq_right hz]
      exact a.refused hz

/-! ## Every class of one order -/

/-- Each slab there is came before class `c` in the round of order `k`. -/
def Before (s : State) (k c : Nat) : Prop := ∀ x ∈ s.slabs,
  k < s.config.slabOrder x.cls ∨ (s.config.slabOrder x.cls = k ∧ x.cls < c)

theorem Before.last {m : Mem} {s : State} {k c : Nat} (h : Before s k c)
    (hk : s.config.slabOrder c = k) : 0 = lastOf m s c := by
  unfold lastOf pagesIn listed
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro x hx
    have := h x hx
    simp only [decide_eq_true_eq]
    rintro ⟨rfl, _⟩; omega

/-- The slabs that `n` demands of one class add. -/
theorem Before.fill {s : State} (hs : s.tree.Invariant) {k c n : Nat} (h : Before s k c)
    (hk : s.config.slabOrder c = k) {placed : List (Demand × Block)}
    {tree : Cada.BlockTree.State} (ht : takeAll s.tree (.replicate n ⟨c, k⟩) = .ok (placed, tree)) :
    Before { s with tree, slabs := s.slabs ++ slabsOf s.config placed } k (c + 1) := by
  intro x hx
  show k < s.config.slabOrder x.cls ∨ _
  rcases List.mem_append.mp hx with hx | hx
  · rcases h x hx with h | h
    · exact .inl h
    · exact .inr ⟨h.1, by omega⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have h1 := (Cada.BlockTree.takeAll_ok hs ht).1
    have h2 : p.1 ∈ List.replicate n (⟨c, k⟩ : Demand) := h1 ▸ List.mem_map_of_mem hp
    have h3 := (List.mem_replicate.mp h2).2
    refine .inr ?_
    show s.config.slabOrder p.1.tag = k ∧ p.1.tag < c + 1
    rw [h3]; exact ⟨hk, Nat.lt_succ_self c⟩

/-- Takes the reserve of each class from `c` on whose slab has order `k`. -/
def sweep (m : Mem) (e k c : UInt64)
    (h : m.read 0 = 0 ∧ ∃ s, Repr m e.toNat s ∧ Before s k.toNat c.toNat) : Mem :=
  have hs : Space m e.toNat := h.2.elim fun _ r => r.1.space
  if hc : c < 512 then
    have hc' : c.toNat < 512 := UInt64.lt_iff_toNat_lt.mp hc
    if hk : getRow m e c 0 hs hc' (by decide) = k then
      have hk' : ∀ s, Repr m e.toNat s → s.config.slabOrder c.toNat = k.toNat := fun s r => by
        rw [← hk, getRow_eq]; exact (r.cls _ hc').order.symm
      have hf : ∃ s, Repr m e.toNat s ∧ (0 : UInt64).toNat = lastOf m s c.toNat :=
        h.2.elim fun s r => ⟨s, r.1, r.2.last (hk' s r.1)⟩
      let q := fill m e c (getRow m e c 2 hs hc' (by decide)) 0 hc' hf
      if h0 : q.get 0 (by
        obtain ⟨h0, s, r, hb⟩ := h
        exact (fill_spec (pv := 0) hc' r (hb.last (hk' s r)) h0).size) = 0 then
        sweep q e k (c + 1) (by
          obtain ⟨h1, s, r, hb⟩ := h
          have h0 : q.read 0 = 0 := by simpa using h0
          have e1 : (c + 1).toNat = c.toNat + 1 := by
            rw [UInt64.toNat_add]; simp; omega
          rcases fill_spec (n := getRow m e c 2 hs hc' (by decide)) (pv := 0) hc' r
            (hb.last (hk' s r)) h1 with
            ⟨_, _, placed, tree, t, r'⟩ | ⟨h2, _⟩
          · rw [hk' s r] at t
            exact ⟨h0, _, r', by rw [e1]; exact hb.fill r.inv.2.1 (hk' s r) t⟩
          · exact absurd h0 h2)
      else q
    else sweep m e k (c + 1) (by
      obtain ⟨h1, s, r, hb⟩ := h
      have hc' : c.toNat < 512 := hc
      have e1 : (c + 1).toNat = c.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      refine ⟨h1, s, r, fun x hx => ?_⟩
      rcases hb x hx with h | h
      · exact .inl h
      · exact .inr ⟨h.1, by omega⟩)
  else m
termination_by 512 - c.toNat
decreasing_by
  all_goals
    rw [UInt64.toNat_add]; simp; omega

/-- The demands of each class from `c` on: `R c` slabs. -/
noncomputable def demandsOf (cfg : Config) (R : Nat → Nat) (c : Nat) : List Demand :=
  (List.range' c (512 - c)).flatMap fun c' => .replicate (R c') ⟨c', cfg.slabOrder c'⟩

theorem demandsOf_step {cfg : Config} {R : Nat → Nat} {c : Nat} (h : c < 512) :
    demandsOf cfg R c = .replicate (R c) ⟨c, cfg.slabOrder c⟩ ++ demandsOf cfg R (c + 1) := by
  unfold demandsOf
  rw [show 512 - c = (512 - (c + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]

theorem sweep_spec {m : Mem} {e k c : UInt64} {R : Nat → Nat} {s : State}
    (h0 : m.read 0 = 0) (r : Repr m e.toNat s) (hb : Before s k.toNat c.toNat)
    (hR : ∀ c < 512, (rowOf m e.toNat c 2).toNat = R c) :
    Filled m (sweep m e k c ⟨h0, s, r, hb⟩) e.toNat s
      ((demandsOf s.config R c.toNat).filter fun d => d.order = k.toNat) := by
  generalize hj : 512 - c.toNat = j
  induction j generalizing m c s with
  | zero =>
    have hc : ¬ c < 512 := fun h => by have h : c.toNat < 512 := h; omega
    rw [sweep, dite_eq_right hc]
    unfold demandsOf; rw [hj]; exact .nil r h0
  | succ j ih =>
    have hc' : c.toNat < 512 := by omega
    have hc : c < 512 := hc'
    have e1 : (c + 1).toNat = c.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hord : (getRow m e c 0 r.space hc' (by decide)).toNat = s.config.slabOrder c.toNat := by
      rw [getRow_eq]; exact (r.cls _ hc').order
    rw [demandsOf_step hc', List.filter_append, sweep, dite_eq_left hc]
    by_cases hk : getRow m e c 0 r.space hc' (by decide) = k
    · have hk' : s.config.slabOrder c.toNat = k.toNat := by rw [← hord, hk]
      have f := fill_spec (n := getRow m e c 2 r.space hc' (by decide)) (pv := 0) hc' r
        (hb.last hk') h0
      have en : (getRow m e c 2 r.space hc' (by decide)).toNat = R c.toNat := by
        rw [getRow_eq]; exact hR _ hc'
      rw [en] at f
      rw [dite_eq_left hk, List.filter_replicate, ite_eq_left (by simpa using hk')]
      by_cases hz : (fill m e c (getRow m e c 2 r.space hc' (by decide)) 0 hc'
          ⟨s, r, hb.last hk'⟩).read 0 = 0
      · simp only [Mem.get_eq, UInt64.reduceToNat]
        rw [dite_eq_left hz]
        have kept : RowsKept m _ e.toNat := (f.resolve_right fun x => x.1 hz).2.1
        refine f.append hz fun s' r' hs' placed tree t es' => ?_
        rw [hk'] at t
        have hb' : Before s' k.toNat (c + 1).toNat := by
          rw [e1, es']; exact hb.fill r.inv.2.1 hk' t
        have := ih hz r' hb' (fun c hc => by rw [kept c 2 hc (by decide)]; exact hR c hc)
          (by omega)
        have e2 : demandsOf s'.config R (c + 1).toNat = demandsOf s.config R (c.toNat + 1) := by
          rw [e1, hs']
        rw [e2] at this
        exact this
      · simp only [Mem.get_eq, UInt64.reduceToNat]
        rw [dite_eq_right hz]
        exact f.refused hz
    · have hk' : s.config.slabOrder c.toNat ≠ k.toNat := fun x =>
        hk (UInt64.toNat_inj.mp (hord.trans x))
      rw [dite_eq_right hk, List.filter_replicate, ite_eq_right (by simpa using hk'),
        List.nil_append, ← e1]
      exact ih h0 r (fun x hx => by
        rcases hb x hx with h | h
        · exact .inl h
        · exact .inr ⟨h.1, by omega⟩) hR (by omega)

/-! ## Every order -/

/-- Each slab there is has an order over `k`. -/
def Above (s : State) (k : Nat) : Prop := ∀ x ∈ s.slabs, k < s.config.slabOrder x.cls

/-- The slabs of a round. -/
theorem Above.round {s : State} (hs : s.tree.Invariant) {k : Nat} (h : Above s (k + 1))
    {R : Nat → Nat} {placed : List (Demand × Block)} {tree : Cada.BlockTree.State}
    (ht : takeAll s.tree ((demandsOf s.config R 0).filter fun d => d.order = k + 1) =
      .ok (placed, tree)) :
    Above { s with tree, slabs := s.slabs ++ slabsOf s.config placed } k := by
  intro x hx
  show k < s.config.slabOrder x.cls
  rcases List.mem_append.mp hx with hx | hx
  · have := h x hx; omega
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have h2 := (Cada.BlockTree.takeAll_ok hs ht).1 ▸ List.mem_map_of_mem (f := Prod.fst) hp
    obtain ⟨h3, h4⟩ := List.mem_filter.mp h2
    obtain ⟨c, _, h5⟩ := List.mem_flatMap.mp h3
    have h6 := (List.mem_replicate.mp h5).2
    show k < s.config.slabOrder p.1.tag
    rw [h6] at h4 ⊢
    have h4 : s.config.slabOrder c = k + 1 := by simpa using h4
    simp only; omega

theorem Above.before {s : State} {k : Nat} (h : Above s k) : Before s k (0 : UInt64).toNat :=
  fun x hx => .inl (h x hx)

/-- The round of order `k`, and what is needed for the next. -/
theorem round_spec {m : Mem} {e k : UInt64} {s : State} (h0 : m.read 0 = 0)
    (r : Repr m e.toNat s) (ha : Above s k.toNat) :
    Filled m (sweep m e k 0 ⟨h0, s, r, ha.before⟩) e.toNat s
      ((demandsOf s.config (fun c => (rowOf m e.toNat c 2).toNat) 0).filter
        fun d => d.order = k.toNat) :=
  sweep_spec h0 r ha.before fun _ _ => rfl

/-- Takes every reserve of order `k` or less, the largest first. -/
def reserveAll (m : Mem) (e k : UInt64)
    (h : m.read 0 = 0 ∧ ∃ s, Repr m e.toNat s ∧ Above s k.toNat) : Mem :=
  let q := sweep m e k 0 ⟨h.1, h.2.elim fun s r => ⟨s, r.1, r.2.before⟩⟩
  if hk : 0 < k then
    if h0 : q.get 0 (by
      obtain ⟨h0, s, r, ha⟩ := h
      exact (round_spec h0 r ha).size) = 0 then
      reserveAll q e (k - 1) (by
        obtain ⟨h1, s, r, ha⟩ := h
        have h0 : q.read 0 = 0 := by simpa using h0
        have hk' : 0 < k.toNat := hk
        rcases round_spec h1 r ha with ⟨_, _, placed, tree, t, r'⟩ | ⟨h2, _⟩
        · refine ⟨h0, _, r', ?_⟩
          rw [pred_toNat hk']
          obtain ⟨j, hj⟩ : ∃ j, k.toNat = j + 1 := ⟨k.toNat - 1, by omega⟩
          rw [hj] at ha t ⊢
          exact ha.round r.inv.2.1 t
        · exact absurd h0 h2)
    else q
  else q
termination_by k.toNat
decreasing_by
  have hk' : 0 < k.toNat := hk
  rw [pred_toNat hk']; omega

theorem reserveAll_spec {m : Mem} {e k : UInt64} {R : Nat → Nat} {s : State}
    (h0 : m.read 0 = 0) (r : Repr m e.toNat s) (ha : Above s k.toNat)
    (hR : ∀ c < 512, (rowOf m e.toNat c 2).toNat = R c) :
    Filled m (reserveAll m e k ⟨h0, s, r, ha⟩) e.toNat s
      (byOrder (demandsOf s.config R 0) k.toNat) := by
  suffices H : ∀ j, k.toNat = j → Filled m (reserveAll m e k ⟨h0, s, r, ha⟩) e.toNat s
      (byOrder (demandsOf s.config R 0) j) from H _ rfl
  intro j hj
  induction j generalizing m k s with
  | zero =>
    have hk : ¬ 0 < k := fun h => by have h : 0 < k.toNat := h; omega
    have f := sweep_spec (k := k) (c := 0) h0 r ha.before hR
    rw [reserveAll, dite_eq_right hk]
    have e2 : (fun d : Demand => decide (d.order = k.toNat)) = fun d => decide (d.order = 0) := by
      rw [hj]
    rw [e2] at f; exact f
  | succ j ih =>
    have hk : 0 < k := by show 0 < k.toNat; omega
    have f := sweep_spec (k := k) (c := 0) h0 r ha.before hR
    rw [reserveAll, dite_eq_left hk, byOrder]
    have e2 : (fun d : Demand => decide (d.order = k.toNat)) = fun d => decide (d.order = j + 1) := by
      rw [hj]
    rw [e2] at f
    by_cases hz : (sweep m e k 0 ⟨h0, s, r, ha.before⟩).read 0 = 0
    · simp only [Mem.get_eq, UInt64.reduceToNat]
      rw [dite_eq_left hz]
      have kept : RowsKept m _ e.toNat := (f.resolve_right fun x => x.1 hz).2.1
      refine f.append hz fun s' r' hs' placed tree t es' => ?_
      have ek : (k - 1).toNat = j := by rw [pred_toNat (by omega)]; omega
      have ha' : Above s' (k - 1).toNat := by
        rw [ek, es']; rw [hj] at ha; exact ha.round r.inv.2.1 t
      have := ih hz r' ha' (fun c hc => by rw [kept c 2 hc (by decide)]; exact hR c hc) ek
      rw [hs'] at this; exact this
    · simp only [Mem.get_eq, UInt64.reduceToNat]
      rw [dite_eq_right hz]
      exact f.refused hz

/-! ## Start -/

/-- Memory of at least `len` words that holds a block tree just started. -/
structure Fresh (len : UInt64) extends Tail len where
  /-- No call has changed the tree. -/
  fresh : ∃ c, Cada.BlockTree.start c = .ok tree.state

theorem treesEnd_eq (p : BlockTree) (hs : p.mem.size < 2 ^ 64) :
    (treesEnd p).toNat = endOf p.mem := by
  have h5 : 5 < p.mem.size := by have := p.wf.table; omega
  unfold treesEnd endOf
  simp only
  split
  next hc =>
    have e : count p.mem = 0 := by
      unfold count; rw [Mem.get_eq] at hc; simpa using congrArg UInt64.toNat hc
    rw [ite_eq_left e]; rfl
  next hc =>
    have hn := count_pred h5 hc
    rw [toNat_treeEnd p hs, ite_eq_right (by omega),
      show (p.mem.get 5 h5 - 1).toNat = count p.mem - 1 by omega]

theorem Fresh.space {len : UInt64} (s : Fresh len) (h9 : 9 ≤ (s.tree.mem.read 4).toNat)
    (h63 : (s.tree.mem.read 4).toNat ≤ 63)
    (hf : FitsIn len (treesEnd s.tree) (s.tree.mem.read 4)) :
    Space s.tree.mem (treesEnd s.tree).toNat := by
  have := (fitsIn_iff h9 h63).mp hf
  have hr := s.room
  exact ⟨s.tree.wf, treesEnd_eq s.tree s.small, ⟨h9, h63⟩, Nat.le_trans this hr, s.small⟩

theorem Fresh.live {len : UInt64} (s : Fresh len) : (stateOf s.tree.mem).live = [] :=
  s.fresh.elim fun _ h => (Cada.BlockTree.start_spec h).2.2

/-- Starts a heap in memory that holds a fresh block tree and, after it, the order of
each class's slab and its budget. -/
def startHeap (ao len : UInt64) (s : Fresh len) : Mem :=
  have hs : 5 < s.tree.mem.size := by have := s.tree.wf.table; omega
  let e := treesEnd s.tree
  let mn := s.tree.mem.get 4 (by simp; omega)
  if h1 : 9 ≤ mn ∧ mn ≤ 63 ∧ ao ≤ 63 then
    if h2 : FitsIn len e mn then
      have h3 : Space s.tree.mem e.toNat := by
        simp only [mn, Mem.get_eq] at h1 h2
        exact s.space h1.1 h1.2.1 h2
      let q := emptyHeap s.tree.mem e ao h3
      have hq := emptyHeap_spec (ao := ao) h3 s.live h1.2.2
      have h4 : 4 ≤ q.size := by simp only [q]; rw [emptyHeap_size]; omega
      if h0 : q.get 0 (by simp; omega) = 0 then
        have h0' : q.read 0 = 0 := by simpa using h0
        have hr : ∃ s, Repr q e.toNat s ∧ Above s (28 : UInt64).toNat := by
          rcases hq with ⟨_, _, r, _⟩ | ⟨x, _⟩
          · exact ⟨_, r, fun _ h => (List.not_mem_nil h).elim⟩
          · rw [h0'] at x; exact absurd x (by decide)
        let z := reserveAll q e 28 ⟨h0', hr⟩
        have hz : 0 < z.size :=
          hr.elim fun _ r => (reserveAll_spec h0' r.1 r.2 fun _ _ => rfl).size
        if z.get 0 hz = 0 then z else z.set 0 7 hz
      else q
    else status s.tree.mem (by omega) 6
  else status s.tree.mem (by omega) 1

/-- With its reserve in place, a heap that was started with none is the one asked for. -/
theorem Repr.rebudget {m : Mem} {e : Nat} {cfg : Config} {tree : Cada.BlockTree.State}
    {slabs : List Slab} (r : Repr m e ⟨bare cfg, tree, slabs, []⟩)
    (h : State.Invariant ⟨cfg, tree, slabs, []⟩) : Repr m e ⟨cfg, tree, slabs, []⟩ :=
  ⟨r.space, r.links, h, r.tree, r.align, fun c hc =>
    ⟨(r.cls c hc).order, (r.cls c hc).slots, (r.cls c hc).count, (r.cls c hc).list⟩, r.slab,
    r.large⟩

/-- A started heap is the specification's. The core refuses what the specification
does, pages under 512 bytes, an alignment over `2 ^ 63`, and too little memory. -/
theorem startHeap_spec (ao len : UInt64) (s : Fresh len) : let m := s.tree.mem
    let e := (treesEnd s.tree).toNat
    let cfg := configAt m e ao.toNat
    let m' := startHeap ao len s
    (m'.read 0 = 0 ∧ ∃ s', Cada.Heap.start cfg = .ok s' ∧ Repr m' e s' ∧ Reserves m' e s') ∨
    (m'.read 0 = 1 ∧ ¬ (cfg.Valid ∧ 9 ≤ cfg.region.minOrder ∧ cfg.alignOrder ≤ 63)) ∨
    (m'.read 0 = 6 ∧ len.toNat < heapWords e cfg.region.minOrder) ∨
    (m'.read 0 = 7 ∧ Cada.Heap.start cfg = .error .budgetsDoNotFit) := by
  intro m e cfg m'
  have hs : 5 < s.tree.mem.size := by have := s.tree.wf.table; omega
  have hmn : cfg.region.minOrder = (s.tree.mem.read 4).toNat := rfl
  by_cases h1 : 9 ≤ s.tree.mem.read 4 ∧ s.tree.mem.read 4 ≤ 63 ∧ ao ≤ 63
  rotate_left
  · have em : m' = status s.tree.mem (by omega) 1 := by
      simp only [m', startHeap, Mem.get_eq, UInt64.reduceToNat]; rw [dite_eq_right h1]
    rw [em]
    refine .inr (.inl ⟨read_status .., fun ⟨hv, h9, ha⟩ => h1 ⟨h9, ?_, ha⟩⟩)
    have h2 := hv.2 0 (by decide)
    have h3 := order_small (c := 0) (by decide) h2.2.2
    show (s.tree.mem.read 4).toNat ≤ 63
    have h4 : (s.tree.mem.read 4).toNat ≤ cfg.slabOrder 0 := h2.1
    omega
  by_cases h2 : FitsIn len (treesEnd s.tree) (s.tree.mem.read 4)
  rotate_left
  · have em : m' = status s.tree.mem (by omega) 6 := by
      simp only [m', startHeap, Mem.get_eq, UInt64.reduceToNat]; rw [dite_eq_left h1,
        dite_eq_right h2]
    rw [em]
    refine .inr (.inr (.inl ⟨read_status .., ?_⟩))
    have := mt (fitsIn_iff (e := treesEnd s.tree) h1.1 h1.2.1).mpr h2
    exact Nat.lt_of_not_le this
  have h3 := s.space h1.1 h1.2.1 h2
  have hq := emptyHeap_spec (ao := ao) h3 s.live h1.2.2
  rcases hq with ⟨h0, hv, r, hR⟩ | ⟨h0, hv⟩
  rotate_left
  · have em : m' = emptyHeap s.tree.mem (treesEnd s.tree) ao h3 := by
      simp only [m', startHeap, Mem.get_eq, UInt64.reduceToNat]
      rw [dite_eq_left h1, dite_eq_left h2, dite_eq_right (by rw [h0]; decide)]
    rw [em]
    exact .inr (.inl ⟨h0, fun x => hv x.1⟩)
  have ha : Above ⟨bare cfg, stateOf s.tree.mem, [], []⟩ (28 : UInt64).toNat :=
    fun _ h => (List.not_mem_nil h).elim
  have f := reserveAll_spec h0 r ha hR
  have hz := f.size
  have em : m' = if (reserveAll (emptyHeap s.tree.mem (treesEnd s.tree) ao h3) (treesEnd s.tree) 28
      ⟨h0, _, r, ha⟩).read 0 = 0 then reserveAll (emptyHeap s.tree.mem (treesEnd s.tree) ao h3)
        (treesEnd s.tree) 28 ⟨h0, _, r, ha⟩ else (reserveAll (emptyHeap s.tree.mem
          (treesEnd s.tree) ao h3) (treesEnd s.tree) 28 ⟨h0, _, r, ha⟩).set 0 7 hz := by
    simp only [m', startHeap, Mem.get_eq, UInt64.reduceToNat]
    rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h0]
  -- the order in which the specification places the reserve
  have hres : cfg.reserve = demandsOf (bare cfg) cfg.reserved 0 := by
    unfold Config.reserve demandsOf
    rw [show Cada.Heap.classCount = 512 from rfl, List.range_eq_range']; rfl
  have hord : ∀ d ∈ cfg.reserve, d.order ≤ 28 := by
    intro d hd
    obtain ⟨c, hc, hr⟩ := List.mem_flatMap.mp hd
    rw [(List.mem_replicate.mp hr).2]
    exact order_small (List.mem_range.mp hc) (hv.2 c (List.mem_range.mp hc)).2.2
  have hsort : (cfg.reserve.mergeSort fun a b => decide (b.order ≤ a.order)) =
      byOrder (demandsOf (bare cfg) cfg.reserved 0) 28 := by
    have hle : (cfg.reserve.mergeSort fun a b => decide (b.order ≤ a.order)).Pairwise
        fun a b => b.order ≤ a.order :=
      (List.pairwise_mergeSort (le := fun a b : Demand => decide (b.order ≤ a.order))
        (by simp; omega) (by simp; omega) _).imp fun h => by simpa using h
    have := byOrder_sorted 28 hle fun d h => hord d ((List.mergeSort_perm _ _).mem_iff.mp h)
    rw [byOrder_mergeSort] at this
    rw [← this, hres]
  have hst : Cada.BlockTree.start cfg.region = .ok (stateOf s.tree.mem) := by
    obtain ⟨c, h⟩ := s.fresh
    have : cfg.region = c := (Cada.BlockTree.start_spec h).2.1
    rw [this]; exact h
  have hstart : Cada.Heap.start cfg = match takeAll (stateOf s.tree.mem)
      (byOrder (demandsOf (bare cfg) cfg.reserved 0) 28) with
      | .error _ => .error .budgetsDoNotFit
      | .ok (placed, tree) => .ok ⟨cfg, tree, slabsOf cfg placed, []⟩ := by
    unfold Cada.Heap.start Cada.BlockTree.place
    rw [ite_eq_left hv, hst]
    simp only
    rw [hsort]
    rcases takeAll _ _ with x | ⟨placed, tree⟩ <;> rfl
  rw [em]
  rcases f with ⟨z0, kept, placed, tree, t, r'⟩ | ⟨z0, x, t⟩
  · rw [ite_eq_left z0]
    have t : takeAll (stateOf s.tree.mem) (byOrder (demandsOf (bare cfg) cfg.reserved 0) 28) =
      .ok (placed, tree) := t
    rw [t] at hstart
    refine .inl ⟨z0, _, hstart, ?_, fun c hc => ?_⟩
    · refine Repr.rebudget ?_ (Cada.Heap.start_spec hstart).1
      simpa [slabsOf, Slab.fresh, bare, Config.slots] using r'
    · rw [kept c 2 hc (by decide)]; exact hR c hc
  · rw [ite_eq_right z0]
    have t : takeAll (stateOf s.tree.mem) (byOrder (demandsOf (bare cfg) cfg.reserved 0) 28) =
      .error x := t
    rw [t] at hstart
    exact .inr (.inr (.inr ⟨by simp [Mem.read_set], hstart⟩))

end Cada.Core.Heap

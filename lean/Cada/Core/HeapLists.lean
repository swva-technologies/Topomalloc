-- SPDX-License-Identifier: MIT
import Cada.Core.HeapWords

/-!
# Region heap: the lists of slabs

For each class, the slabs with a free slot form a list through their first pages.
`unlink` takes a slab out of its list, `push` puts one in front, and `append` puts
one at the end. Each says exactly which links it changes, and leaves the rest alone.
-/

namespace Cada.Core.Heap

open Cada.Core.BlockTree

/-- The page after each page in its list. -/
noncomputable def nextOf (m : Mem) (e g : Nat) : Nat := (recOf m e g 4).toNat
/-- The page before each page in its list. -/
noncomputable def prevOf (m : Mem) (e g : Nat) : Nat := (recOf m e g 3).toNat
/-- The first page of each class's list. -/
noncomputable def headOf (m : Mem) (e c : Nat) : Nat := (rowOf m e c 4).toNat

/-- Every link names a page. -/
structure Links (m : Mem) (e : Nat) : Prop where
  /-- The first of each list. -/
  head : ∀ c < 512, headOf m e c < e / 2
  /-- The one before. -/
  prev : ∀ g < e / 2, prevOf m e g < e / 2
  /-- The one after. -/
  next : ∀ g < e / 2, nextOf m e g < e / 2

/-- Only links differ. -/
structure Relinks (m m' : Mem) (e : Nat) : Prop where
  /-- The tree and the alignment stay. -/
  low : Low m m' e
  /-- So does the rest of each class. -/
  row : ∀ c f, c < 512 → f < 4 → rowOf m' e c f = rowOf m e c f
  /-- And of each page. -/
  page : ∀ g f, f < 3 → recOf m' e g f = recOf m e g f
  /-- And every slot. -/
  bits : ∀ q, e + 2561 + 5 * (e / 2) ≤ q → m'.read q = m.read q

theorem Relinks.refl (m : Mem) (e : Nat) : Relinks m m e :=
  ⟨.refl m e, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem Relinks.trans {a b c : Mem} {e : Nat} (h : Relinks a b e) (h' : Relinks b c e) :
    Relinks a c e :=
  ⟨h.low.trans h'.low, fun x f h1 h2 => (h'.row x f h1 h2).trans (h.row x f h1 h2),
    fun g f hf => (h'.page g f hf).trans (h.page g f hf),
    fun q hq => (h'.bits q hq).trans (h.bits q hq)⟩

theorem eq_zero_iff {x : UInt64} : x = 0 ↔ x.toNat = 0 := by
  rw [← UInt64.toNat_inj]; rfl

/-- Storing a class's first page. -/
theorem setHead_spec {m : Mem} {e c : UInt64} (h : Space m e.toNat) (hc : c.toNat < 512)
    (v : UInt64) : let m' := setRow m e c 4 v h hc (by decide)
    Relinks m m' e.toNat ∧ (∀ c' < 512, headOf m' e.toNat c' =
      if c' = c.toNat then v.toNat else headOf m e.toNat c') ∧
    nextOf m' e.toNat = nextOf m e.toNat ∧ prevOf m' e.toNat = prevOf m e.toNat := by
  obtain ⟨s1, s2, s3, s4⟩ := setRow_spec h hc (f := 4) (by decide) v
  refine ⟨⟨s1, fun c' f h1 h2 => ?_, fun g f _ => s3 g f, fun q hq => s4 q (by omega)⟩,
    fun c' h1 => ?_, ?_, ?_⟩
  · rw [s2 _ _ h1 (by omega), ite_eq_right (by simp; omega)]
  · rw [headOf, s2 _ _ h1 (by decide)]
    by_cases e : c' = c.toNat
    · rw [ite_eq_left ⟨e, rfl⟩, ite_eq_left e]
    · rw [ite_eq_right (fun x => e x.1), ite_eq_right e, headOf]
  · funext g; rw [nextOf, s3, nextOf]
  · funext g; rw [prevOf, s3, prevOf]

/-- Storing a page's next page. -/
theorem setNext_spec {m : Mem} {e g : UInt64} (h : Space m e.toNat) (hg : g.toNat < e.toNat / 2)
    (v : UInt64) : let m' := setRec m e g 4 v h hg (by decide)
    Relinks m m' e.toNat ∧ (∀ c' < 512, headOf m' e.toNat c' = headOf m e.toNat c') ∧
    nextOf m' e.toNat = upd (nextOf m e.toNat) g.toNat v.toNat ∧
    prevOf m' e.toNat = prevOf m e.toNat := by
  obtain ⟨s1, s2, s3, s4⟩ := setRec_spec h hg (f := 4) (by decide) v
  refine ⟨⟨s1, fun c' f h1 h2 => s2 _ _ h1 (by omega), fun g' f hf => ?_, s4⟩,
    fun c' h1 => by rw [headOf, s2 _ _ h1 (by decide), headOf], ?_, ?_⟩
  · rw [s3 _ _ (by omega), ite_eq_right (by simp; omega)]
  · funext g'
    rw [nextOf, s3 _ _ (by decide), upd]
    by_cases e : g' = g.toNat
    · rw [ite_eq_left ⟨e, rfl⟩, ite_eq_left e]
    · rw [ite_eq_right (fun x => e x.1), ite_eq_right e, nextOf]
  · funext g'; rw [prevOf, s3 _ _ (by decide), ite_eq_right (by simp), prevOf]

/-- Storing a page's previous page. -/
theorem setPrev_spec {m : Mem} {e g : UInt64} (h : Space m e.toNat) (hg : g.toNat < e.toNat / 2)
    (v : UInt64) : let m' := setRec m e g 3 v h hg (by decide)
    Relinks m m' e.toNat ∧ (∀ c' < 512, headOf m' e.toNat c' = headOf m e.toNat c') ∧
    nextOf m' e.toNat = nextOf m e.toNat ∧
    prevOf m' e.toNat = upd (prevOf m e.toNat) g.toNat v.toNat := by
  obtain ⟨s1, s2, s3, s4⟩ := setRec_spec h hg (f := 3) (by decide) v
  refine ⟨⟨s1, fun c' f h1 h2 => s2 _ _ h1 (by omega), fun g' f hf => ?_, s4⟩,
    fun c' h1 => by rw [headOf, s2 _ _ h1 (by decide), headOf], ?_, ?_⟩
  · rw [s3 _ _ (by omega), ite_eq_right (by simp; omega)]
  · funext g'; rw [nextOf, s3 _ _ (by decide), ite_eq_right (by simp), nextOf]
  · funext g'
    rw [prevOf, s3 _ _ (by decide), upd]
    by_cases e : g' = g.toNat
    · rw [ite_eq_left ⟨e, rfl⟩, ite_eq_left e]
    · rw [ite_eq_right (fun x => e x.1), ite_eq_right e, prevOf]

theorem upd_lt {f : Nat → Nat} {a v n : Nat} (h : ∀ g < n, f g < n) (hv : v < n) :
    ∀ g < n, upd f a v g < n := by
  intro g hg; unfold upd; split
  · exact hv
  · exact h g hg

/-- Makes `nx` follow `pv` in the list of class `c`; 0 is the list's front. -/
@[inline] def setAfter (m : Mem) (e c pv nx : UInt64) (h : Space m e.toNat) (hc : c.toNat < 512)
    (hp : pv.toNat < e.toNat / 2) : Mem :=
  if pv = 0 then setRow m e c 4 nx h hc (by decide) else setRec m e pv 4 nx h hp (by decide)

/-- Makes `pv` come before `nx`, if there is an `nx`. -/
@[inline] def setBefore (m : Mem) (e nx pv : UInt64) (h : Space m e.toNat)
    (hn : nx.toNat < e.toNat / 2) : Mem :=
  if nx = 0 then m else setRec m e nx 3 pv h hn (by decide)

theorem setAfter_spec {m : Mem} {e c pv nx : UInt64} (h : Space m e.toNat) (hc : c.toNat < 512)
    (hp : pv.toNat < e.toNat / 2) : let m' := setAfter m e c pv nx h hc hp
    Relinks m m' e.toNat ∧ (∀ c' < 512, headOf m' e.toNat c' =
      if c' = c.toNat ∧ pv.toNat = 0 then nx.toNat else headOf m e.toNat c') ∧
    nextOf m' e.toNat = (if pv.toNat = 0 then nextOf m e.toNat
      else upd (nextOf m e.toNat) pv.toNat nx.toNat) ∧
    prevOf m' e.toNat = prevOf m e.toNat := by
  unfold setAfter
  by_cases h0 : pv = 0
  · have h0' := eq_zero_iff.mp h0
    simp only [ite_eq_left h0, h0', and_true, ite_true]
    exact setHead_spec h hc nx
  · have h0' : ¬ pv.toNat = 0 := fun x => h0 (eq_zero_iff.mpr x)
    simp only [ite_eq_right h0, h0', and_false, ite_false]
    exact setNext_spec h hp nx

theorem setBefore_spec {m : Mem} {e nx pv : UInt64} (h : Space m e.toNat)
    (hn : nx.toNat < e.toNat / 2) : let m' := setBefore m e nx pv h hn
    Relinks m m' e.toNat ∧ (∀ c' < 512, headOf m' e.toNat c' = headOf m e.toNat c') ∧
    nextOf m' e.toNat = nextOf m e.toNat ∧
    prevOf m' e.toNat = (if nx.toNat = 0 then prevOf m e.toNat
      else upd (prevOf m e.toNat) nx.toNat pv.toNat) := by
  unfold setBefore
  by_cases h0 : nx = 0
  · have h0' := eq_zero_iff.mp h0
    simp only [ite_eq_left h0, h0', ite_true]
    exact ⟨.refl .., fun _ _ => trivial, trivial, trivial⟩
  · have h0' : ¬ nx.toNat = 0 := fun x => h0 (eq_zero_iff.mpr x)
    simp only [ite_eq_right h0, h0', ite_false]
    exact setPrev_spec h hn pv

/-- Takes page `g` out of the list of class `c`. -/
@[inline] def unlink (m : Mem) (e c g : UInt64) (h : Space m e.toNat) (l : Links m e.toNat)
    (hc : c.toNat < 512) (hg : g.toNat < e.toNat / 2) : Mem :=
  let pv := getRec m e g 3 h hg (by decide)
  let nx := getRec m e g 4 h hg (by decide)
  have hp : pv.toNat < e.toNat / 2 := by simp only [pv, getRec_eq]; exact l.prev _ hg
  have hn : nx.toNat < e.toNat / 2 := by simp only [nx, getRec_eq]; exact l.next _ hg
  setBefore (setAfter m e c pv nx h hc hp) e nx pv (h.low (setAfter_spec h hc hp).1.low).1 hn

theorem unlink_spec {m : Mem} {e c g : UInt64} (h : Space m e.toNat) (l : Links m e.toNat)
    (hc : c.toNat < 512) (hg : g.toNat < e.toNat / 2) : let m' := unlink m e c g h l hc hg
    let pv := prevOf m e.toNat g.toNat; let nx := nextOf m e.toNat g.toNat
    Relinks m m' e.toNat ∧ Links m' e.toNat ∧ (∀ c' < 512, headOf m' e.toNat c' =
      if c' = c.toNat ∧ pv = 0 then nx else headOf m e.toNat c') ∧
    nextOf m' e.toNat = (if pv = 0 then nextOf m e.toNat else upd (nextOf m e.toNat) pv nx) ∧
    prevOf m' e.toNat = (if nx = 0 then prevOf m e.toNat else upd (prevOf m e.toNat) nx pv) := by
  intro m' pv nx
  have hp : pv < e.toNat / 2 := l.prev _ hg
  have hn : nx < e.toNat / 2 := l.next _ hg
  have e1 : (getRec m e g 3 h hg (by decide)).toNat = pv := by rw [getRec_eq]; rfl
  have e2 : (getRec m e g 4 h hg (by decide)).toNat = nx := by rw [getRec_eq]; rfl
  obtain ⟨a1, a2, a3, a4⟩ := setAfter_spec (nx := getRec m e g 4 h hg (by decide)) h hc
    (pv := getRec m e g 3 h hg (by decide)) (by rw [e1]; exact hp)
  obtain ⟨b1, b2, b3, b4⟩ := setBefore_spec (nx := getRec m e g 4 h hg (by decide))
    (pv := getRec m e g 3 h hg (by decide)) (h.low a1.low).1 (by rw [e2]; exact hn)
  simp only [e1, e2] at a2 a3 b4
  rw [a4] at b4
  have h2 : ∀ c' < 512, headOf m' e.toNat c' =
      if c' = c.toNat ∧ pv = 0 then nx else headOf m e.toNat c' :=
    fun c' hc' => (b2 c' hc').trans (a2 c' hc')
  have h3 := b3.trans a3
  refine ⟨a1.trans b1, ⟨fun c' hc' => ?_, ?_, ?_⟩, h2, h3, b4⟩
  · rw [h2 c' hc']; split
    · exact hn
    · exact l.head c' hc'
  · show ∀ g < _, prevOf (setBefore ..) _ g < _
    rw [b4]; split
    · exact l.prev
    · exact upd_lt l.prev hp
  · show ∀ g < _, nextOf (setBefore ..) _ g < _
    rw [h3]; split
    · exact l.next
    · exact upd_lt l.next hn

/-- Puts page `g` between nothing and what follows `pv`: page `g` gets the links
`pv` and `nx`, and they get it. `insert` with `pv = 0` puts it in front. -/
@[inline] def insert (m : Mem) (e c g pv nx : UInt64) (h : Space m e.toNat)
    (hc : c.toNat < 512) (hg : g.toNat < e.toNat / 2) (hp : pv.toNat < e.toNat / 2)
    (hn : nx.toNat < e.toNat / 2) : Mem :=
  let m1 := setAfter m e c pv g h hc hp
  have h1 : Space m1 e.toNat := (h.low (setAfter_spec h hc hp).1.low).1
  let m2 := setBefore m1 e nx g h1 hn
  have h2 : Space m2 e.toNat := (h1.low (setBefore_spec h1 hn).1.low).1
  let m3 := setRec m2 e g 3 pv h2 hg (by decide)
  have h3 : Space m3 e.toNat := (h2.low (setPrev_spec h2 hg pv).1.low).1
  setRec m3 e g 4 nx h3 hg (by decide)

theorem insert_spec {m : Mem} {e c g pv nx : UInt64} (h : Space m e.toNat) (l : Links m e.toNat)
    (hc : c.toNat < 512) (hg : g.toNat < e.toNat / 2) (hp : pv.toNat < e.toNat / 2)
    (hn : nx.toNat < e.toNat / 2) : let m' := insert m e c g pv nx h hc hg hp hn
    Relinks m m' e.toNat ∧ Links m' e.toNat ∧ (∀ c' < 512, headOf m' e.toNat c' =
      if c' = c.toNat ∧ pv.toNat = 0 then g.toNat else headOf m e.toNat c') ∧
    nextOf m' e.toNat = upd (if pv.toNat = 0 then nextOf m e.toNat
      else upd (nextOf m e.toNat) pv.toNat g.toNat) g.toNat nx.toNat ∧
    prevOf m' e.toNat = upd (if nx.toNat = 0 then prevOf m e.toNat
      else upd (prevOf m e.toNat) nx.toNat g.toNat) g.toNat pv.toNat := by
  intro m'
  obtain ⟨a1, a2, a3, a4⟩ := setAfter_spec (nx := g) h hc hp
  have h1 := (h.low a1.low).1
  obtain ⟨b1, b2, b3, b4⟩ := setBefore_spec (pv := g) h1 hn
  have h2 := (h1.low b1.low).1
  obtain ⟨c1, c2, c3, c4⟩ := setPrev_spec h2 hg pv
  have h3 := (h2.low c1.low).1
  obtain ⟨d1, d2, d3, d4⟩ := setNext_spec h3 hg nx
  have e2 : ∀ c' < 512, headOf m' e.toNat c' =
      if c' = c.toNat ∧ pv.toNat = 0 then g.toNat else headOf m e.toNat c' := fun c' hc' =>
    (d2 c' hc').trans ((c2 c' hc').trans ((b2 c' hc').trans (a2 c' hc')))
  have e3 : nextOf m' e.toNat = _ := d3.trans (by rw [c3, b3, a3])
  have e4 : prevOf m' e.toNat = _ := d4.trans (c4.trans (by rw [b4, a4]))
  refine ⟨((a1.trans b1).trans c1).trans d1, ⟨fun c' hc' => ?_, ?_, ?_⟩, e2, e3, e4⟩
  · rw [e2 c' hc']; split
    · exact hg
    · exact l.head c' hc'
  · rw [e4]; refine upd_lt ?_ hp
    split
    · exact l.prev
    · exact upd_lt l.prev hg
  · rw [e3]; refine upd_lt ?_ hn
    split
    · exact l.next
    · exact upd_lt l.next hg

end Cada.Core.Heap

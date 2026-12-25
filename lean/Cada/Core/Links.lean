-- SPDX-License-Identifier: MIT
/-!
# Region heap: doubly linked lists

What the links of a list mean, apart from where they are kept. `nx` and `pv` give
the next and the previous member of each number, and 0 is no member.
-/

namespace Cada.Core.Heap

/-- From `h` on, whose previous member is `p`, the links run through these members. -/
def Linked (nx pv : Nat → Nat) : (p h : Nat) → List Nat → Prop
  | _, h, [] => h = 0
  | p, h, x :: xs => h = x ∧ x ≠ 0 ∧ pv x = p ∧ Linked nx pv x (nx x) xs

/-- A function with one value replaced. -/
noncomputable def upd (f : Nat → Nat) (a v : Nat) : Nat → Nat := fun x => if x = a then v else f x

theorem Linked.congr {nx pv nx' pv' : Nat → Nat} : ∀ {l : List Nat} {p h : Nat},
    Linked nx pv p h l → (∀ x ∈ l, nx' x = nx x ∧ pv' x = pv x) → Linked nx' pv' p h l := by
  intro l
  induction l with
  | nil => intro _ _ h _; exact h
  | cons x xs ih =>
    intro p h ⟨h1, h2, h3, h4⟩ e
    have ex := e x (List.mem_cons_self ..)
    exact ⟨h1, h2, by rw [ex.2]; exact h3, by
      rw [ex.1]; exact ih h4 fun y hy => e y (List.mem_cons_of_mem _ hy)⟩

theorem Linked.head {nx pv : Nat → Nat} {p h : Nat} {l : List Nat} (hl : Linked nx pv p h l) :
    (h = 0 ↔ l = []) ∧ (h ≠ 0 → ∃ xs, l = h :: xs ∧ pv h = p) := by
  cases l with
  | nil => exact ⟨⟨fun _ => rfl, fun _ => hl⟩, fun h' => absurd hl h'⟩
  | cons x xs =>
    obtain ⟨rfl, h2, h3, _⟩ := hl
    exact ⟨⟨fun e => absurd e h2, fun e => by cases e⟩, fun _ => ⟨xs, rfl, h3⟩⟩

/-- A list whose head is given a new previous member. -/
theorem Linked.rehead {nx pv : Nat → Nat} {p q h : Nat} {l : List Nat} (hl : Linked nx pv p h l)
    (hn : l.Nodup) : Linked nx (if h = 0 then pv else upd pv h q) q h l := by
  cases l with
  | nil => exact hl
  | cons x xs =>
    obtain ⟨rfl, h2, h3, h4⟩ := hl
    rw [ite_eq_right h2]
    have hx := (List.nodup_cons.mp hn).1
    exact ⟨rfl, h2, by simp [upd], h4.congr fun y hy =>
      ⟨rfl, ite_eq_right fun e : y = h => hx (e ▸ hy)⟩⟩

/-- Puts a new member in front. -/
theorem Linked.push {nx pv : Nat → Nat} {h g : Nat} {l : List Nat} (hl : Linked nx pv 0 h l)
    (hn : l.Nodup) (hg : g ≠ 0) (hm : g ∉ l) :
    Linked (upd nx g h) (upd (if h = 0 then pv else upd pv h g) g 0) 0 g (g :: l) := by
  refine ⟨rfl, hg, by simp [upd], ?_⟩
  rw [show upd nx g h g = h by simp [upd]]
  exact (hl.rehead (q := g) hn).congr fun x hx =>
    have : x ≠ g := fun e => hm (e ▸ hx)
    ⟨ite_eq_right this, ite_eq_right this⟩

/-- Takes a member out. `h'` is the new head. -/
theorem Linked.unlink {nx pv : Nat → Nat} {x : Nat} {l₂ : List Nat} : ∀ {l₁ : List Nat} {p h : Nat},
    Linked nx pv p h (l₁ ++ x :: l₂) → (l₁ ++ x :: l₂).Nodup → p ∉ l₁ ++ x :: l₂ →
    (l₁ = [] → pv x = p) ∧ (l₁ ≠ [] → pv x ∈ l₁) ∧
    Linked (if l₁ = [] then nx else upd nx (pv x) (nx x))
      (if nx x = 0 then pv else upd pv (nx x) (pv x)) p (if l₁ = [] then nx x else h)
      (l₁ ++ l₂) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro p h ⟨h1, h2, h3, h4⟩ hn _
    refine ⟨fun _ => h3, fun e => absurd rfl e, ?_⟩
    simp only [List.nil_append, ite_true]
    rw [h3]
    exact h4.rehead (List.nodup_cons.mp hn).2
  | cons a l ih =>
    intro p h ⟨h1, h2, h3, h4⟩ hn hp
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
    obtain ⟨i1, i2, i3⟩ := ih h4 n2 n1
    -- the member before `x`
    have hb : pv x ∈ a :: l := by
      by_cases e : l = []
      · rw [i1 e]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (i2 e)
    have hnx : nx x ≠ 0 → nx x ∈ l₂ := by
      intro h0
      have : ∀ {l : List Nat} {p h : Nat}, Linked nx pv p h (l ++ x :: l₂) → nx x ∈ l₂ := by
        intro l
        induction l with
        | nil =>
          intro p h hh
          obtain ⟨xs, e, _⟩ := hh.2.2.2.head.2 h0
          rw [e]; exact List.mem_cons_self ..
        | cons b l ih => intro p h hh; exact ih hh.2.2.2
      exact this h4
    refine ⟨fun e => (nomatch e), fun _ => hb, ?_⟩
    simp only [reduceCtorEq, ite_false]
    refine ⟨h1, h2, ?_, ?_⟩
    · split
      · exact h3
      next h0 =>
        rw [upd, ite_eq_right]; · exact h3
        intro e
        exact n1 (List.mem_append_right _ (List.mem_cons_of_mem _ (e ▸ hnx h0)))
    · by_cases e : l = []
      · subst e
        have ha := i1 rfl
        simp only [ite_true] at i3
        rw [ha, show upd nx a (nx x) a = nx x by simp [upd]]
        rw [ha] at i3
        exact i3.congr fun y hy => ⟨ite_eq_right fun e => n1 (by simp at hy ⊢; exact .inr (e ▸ hy)), rfl⟩
      · simp only [e, ite_false] at i3
        have : a ≠ pv x := fun h => n1 (List.mem_append_left _ (h ▸ i2 e))
        rw [show upd nx (pv x) (nx x) a = nx a by simp [upd, this]]
        exact i3

/-- Adds a member at the end; `last` is the end, or 0 for an empty list. -/
theorem Linked.append {nx pv : Nat → Nat} {g : Nat} (hg : g ≠ 0) : ∀ {l : List Nat} {p h : Nat},
    Linked nx pv p h l → l.Nodup → g ∉ l →
    Linked (upd (if l = [] then nx else upd nx (l.getLast?.getD p) g) g 0)
      (upd pv g (l.getLast?.getD p)) p (if l = [] then g else h) (l ++ [g]) := by
  intro l
  induction l with
  | nil => intro p h _ _ _; exact ⟨rfl, hg, by simp [upd], by simp [upd, Linked]⟩
  | cons a l ih =>
    intro p h ⟨h1, h2, h3, h4⟩ hn hm
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
    have hag : a ≠ g := fun e => hm (e ▸ List.mem_cons_self ..)
    have i := ih h4 n2 fun h => hm (List.mem_cons_of_mem _ h)
    have el : (a :: l).getLast?.getD p = l.getLast?.getD a := by
      rw [List.getLast?_cons]; rfl
    rw [el]
    simp only [reduceCtorEq, ite_false]
    refine ⟨h1, h2, by simp [upd, hag, h3], ?_⟩
    by_cases e : l = []
    · subst e
      simp only [ite_true] at i
      have : upd (upd nx (([] : List Nat).getLast?.getD a) g) g 0 a = g := by simp [upd, hag]
      rw [this]
      exact i.congr fun y hy => by
        have : y = g := by simpa using hy
        subst this; simp [upd]
    · simp only [e, ite_false] at i
      have : l.getLast?.getD a ≠ a := by
        intro h; apply n1
        rw [List.getLast?_eq_some_getLast e] at h
        simp only [Option.getD_some] at h
        exact h ▸ List.getLast_mem e
      rw [show upd (upd nx (l.getLast?.getD a) g) g 0 a = nx a by simp [upd, hag, this.symm]]
      exact i

/-! ## One list for each class -/

theorem Linked.ne_zero {nx pv : Nat → Nat} : ∀ {l : List Nat} {p h : Nat},
    Linked nx pv p h l → ∀ x ∈ l, x ≠ 0 := by
  intro l
  induction l with
  | nil => intro _ _ _ x hx; cases hx
  | cons a l ih =>
    intro p h ⟨_, h2, _, h4⟩ x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h2
    · exact ih h4 x hx

/-- The member after one of a list is of the list too, or 0. -/
theorem Linked.next_mem {nx pv : Nat → Nat} {x : Nat} {l₂ : List Nat} : ∀ {l₁ : List Nat} {p h : Nat},
    Linked nx pv p h (l₁ ++ x :: l₂) → nx x ≠ 0 → nx x ∈ l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro p h hh h0
    obtain ⟨xs, e, _⟩ := hh.2.2.2.head.2 h0
    rw [e]; exact List.mem_cons_self ..
  | cons b l ih => intro p h hh; exact ih hh.2.2.2

/-- The links and heads run through these lists, one for each of 512 classes, and
no number is in two of them. -/
structure Lists (nx pv hd : Nat → Nat) (L : Nat → List Nat) : Prop where
  /-- Each is a list. -/
  link : ∀ c < 512, Linked nx pv 0 (hd c) (L c)
  /-- Without repeats. -/
  nodup : ∀ c < 512, (L c).Nodup
  /-- They share nothing. -/
  apart : ∀ c < 512, ∀ c' < 512, c ≠ c' → ∀ x ∈ L c, x ∉ L c'

theorem Lists.congr {nx pv hd : Nat → Nat} {L L' : Nat → List Nat} (h : Lists nx pv hd L)
    (e : ∀ c < 512, L' c = L c) : Lists nx pv hd L' :=
  ⟨fun c hc => by rw [e c hc]; exact h.link c hc, fun c hc => by rw [e c hc]; exact h.nodup c hc,
    fun c hc c' hc' hn => by rw [e c hc, e c' hc']; exact h.apart c hc c' hc' hn⟩

theorem Lists.unlink {nx pv hd nx' pv' hd' : Nat → Nat} {L : Nat → List Nat} (h : Lists nx pv hd L)
    {c x : Nat} (hc : c < 512) {l₁ l₂ : List Nat} (hl : L c = l₁ ++ x :: l₂)
    (e1 : ∀ c' < 512, hd' c' = if c' = c ∧ pv x = 0 then nx x else hd c')
    (e2 : nx' = if pv x = 0 then nx else upd nx (pv x) (nx x))
    (e3 : pv' = if nx x = 0 then pv else upd pv (nx x) (pv x)) :
    Lists nx' pv' hd' (fun c' => if c' = c then l₁ ++ l₂ else L c') := by
  have hk := h.link c hc
  have hn := h.nodup c hc
  rw [hl] at hk hn
  have hz := hk.ne_zero
  obtain ⟨u1, u2, u3⟩ := hk.unlink hn fun h0 => hz 0 h0 rfl
  have hiff : l₁ = [] ↔ pv x = 0 := by
    refine ⟨u1, fun h0 => Decidable.byContradiction fun hne => ?_⟩
    exact hz _ (List.mem_append_left _ (u2 hne)) h0
  have sub : ∀ y ∈ l₁ ++ l₂, y ∈ L c := by
    intro y hy; rw [hl]
    rcases List.mem_append.mp hy with hy | hy
    · exact List.mem_append_left _ hy
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
  refine ⟨fun c' hc' => ?_, fun c' hc' => ?_, fun a ha b hb hab y hy hy' => ?_⟩
  · by_cases ec : c' = c
    · subst ec
      simp only [ite_true]
      rw [e1 _ hc', e2, e3]
      simp only [hiff, true_and] at u3 ⊢
      exact u3
    · simp only [ite_eq_right ec]
      rw [e1 _ hc', ite_eq_right (fun x => ec x.1)]
      refine (h.link c' hc').congr fun y hy => ?_
      have hny : y ∉ L c := h.apart c' hc' c hc ec y hy
      rw [e2, e3]
      constructor
      · split
        · rfl
        next h0 =>
          refine ite_eq_right fun e => hny ?_
          rw [hl, e]
          exact List.mem_append_left _ (u2 (mt hiff.mp h0))
      · split
        · rfl
        next h0 =>
          refine ite_eq_right fun e => hny ?_
          rw [hl, e]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (hk.next_mem h0))
  · by_cases ec : c' = c
    · simp only [ite_eq_left ec]
      exact hn.sublist (List.Sublist.append_left (List.sublist_cons_self ..) _)
    · simp only [ite_eq_right ec]; exact h.nodup c' hc'
  · by_cases ea : a = c
    · by_cases eb : b = c
      · omega
      · simp only [ite_eq_left ea, ite_eq_right eb] at hy hy'
        exact h.apart c hc b hb (by omega) y (sub y hy) hy'
    · by_cases eb : b = c
      · simp only [ite_eq_right ea, ite_eq_left eb] at hy hy'
        exact h.apart a ha c hc ea y hy (sub y hy')
      · simp only [ite_eq_right ea, ite_eq_right eb] at hy hy'
        exact h.apart a ha b hb hab y hy hy'

/-- Puts a number that is in no list in front of one. -/
theorem Lists.push {nx pv hd nx' pv' hd' : Nat → Nat} {L : Nat → List Nat} (h : Lists nx pv hd L)
    {c g : Nat} (hc : c < 512) (hg : g ≠ 0) (hn : ∀ c' < 512, g ∉ L c')
    (e1 : ∀ c' < 512, hd' c' = if c' = c then g else hd c')
    (e2 : nx' = upd nx g (hd c))
    (e3 : pv' = upd (if hd c = 0 then pv else upd pv (hd c) g) g 0) :
    Lists nx' pv' hd' (fun c' => if c' = c then g :: L c else L c') := by
  refine ⟨fun c' hc' => ?_, fun c' hc' => ?_, fun a ha b hb hab y hy hy' => ?_⟩
  · by_cases ec : c' = c
    · subst ec
      simp only [ite_true]
      rw [e1 _ hc', ite_eq_left rfl, e2, e3]
      exact (h.link _ hc').push (h.nodup _ hc') hg (hn _ hc')
    · simp only [ite_eq_right ec]
      rw [e1 _ hc', ite_eq_right ec]
      refine (h.link c' hc').congr fun y hy => ?_
      have hyg : y ≠ g := fun e => hn c' hc' (e ▸ hy)
      rw [e2, e3]
      refine ⟨ite_eq_right hyg, ?_⟩
      rw [upd, ite_eq_right hyg]
      split
      · rfl
      next h0 =>
        refine ite_eq_right fun e => h.apart c' hc' c hc ec y hy ?_
        obtain ⟨xs, e', _⟩ := (h.link c hc).head.2 h0
        rw [e', e]; exact List.mem_cons_self ..
  · by_cases ec : c' = c
    · simp only [ite_eq_left ec]; exact List.nodup_cons.mpr ⟨hn c hc, h.nodup c hc⟩
    · simp only [ite_eq_right ec]; exact h.nodup c' hc'
  · by_cases ea : a = c
    · by_cases eb : b = c
      · omega
      · simp only [ite_eq_left ea, ite_eq_right eb] at hy hy'
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hn b hb hy'
        · exact h.apart c hc b hb (by omega) y hy hy'
    · by_cases eb : b = c
      · simp only [ite_eq_right ea, ite_eq_left eb] at hy hy'
        rcases List.mem_cons.mp hy' with rfl | hy'
        · exact hn a ha hy
        · exact h.apart a ha c hc ea y hy hy'
      · simp only [ite_eq_right ea, ite_eq_right eb] at hy hy'
        exact h.apart a ha b hb hab y hy hy'

/-- Puts a number that is in no list at the end of one. -/
theorem Lists.append {nx pv hd nx' pv' hd' : Nat → Nat} {L : Nat → List Nat}
    (h : Lists nx pv hd L) {c g last : Nat} (hc : c < 512) (hg : g ≠ 0)
    (hn : ∀ c' < 512, g ∉ L c') (hlast : last = (L c).getLast?.getD 0)
    (e1 : ∀ c' < 512, hd' c' = if c' = c ∧ last = 0 then g else hd c')
    (e2 : nx' = upd (if last = 0 then nx else upd nx last g) g 0) (e3 : pv' = upd pv g last) :
    Lists nx' pv' hd' (fun c' => if c' = c then L c ++ [g] else L c') := by
  have hz := (h.link c hc).ne_zero
  have hmem : last ≠ 0 → last ∈ L c := by
    intro h0
    rcases e : (L c).getLast? with _ | y
    · rw [e] at hlast; exact absurd hlast h0
    · rw [e] at hlast; rw [hlast]; exact List.mem_of_getLast? e
  have hiff : L c = [] ↔ last = 0 := by
    constructor
    · intro e; rw [hlast, e]; rfl
    · intro e
      refine Decidable.byContradiction fun hne => ?_
      rw [List.getLast?_eq_some_getLast hne] at hlast
      exact hz _ (List.getLast_mem hne) (by simp only [Option.getD_some] at hlast; omega)
  refine ⟨fun c' hc' => ?_, fun c' hc' => ?_, fun a ha b hb hab y hy hy' => ?_⟩
  · by_cases ec : c' = c
    · subst ec
      simp only [ite_true]
      have k := (h.link _ hc').append hg (h.nodup _ hc') (hn _ hc')
      rw [e1 _ hc', e2, e3]
      simp only [hiff, true_and, ← hlast] at k ⊢
      exact k
    · simp only [ite_eq_right ec]
      rw [e1 _ hc', ite_eq_right (fun x => ec x.1)]
      refine (h.link c' hc').congr fun y hy => ?_
      have hyg : y ≠ g := fun e => hn c' hc' (e ▸ hy)
      rw [e2, e3]
      refine ⟨?_, ite_eq_right hyg⟩
      rw [upd, ite_eq_right hyg]
      split
      · rfl
      next h0 => exact ite_eq_right fun e : y = last => h.apart c' hc' c hc ec y hy (e ▸ hmem h0)
  · by_cases ec : c' = c
    · simp only [ite_eq_left ec]
      refine List.nodup_append.mpr ⟨h.nodup c hc, by simp, fun a ha b hb => ?_⟩
      have : b = g := by simpa using hb
      intro e; exact hn c hc (this ▸ e ▸ ha)
    · simp only [ite_eq_right ec]; exact h.nodup c' hc'
  · have mem : ∀ y, y ∈ L c ++ [g] → y ∈ L c ∨ y = g := fun y hy => by simpa using hy
    by_cases ea : a = c
    · by_cases eb : b = c
      · omega
      · simp only [ite_eq_left ea, ite_eq_right eb] at hy hy'
        rcases mem y hy with hy | rfl
        · exact h.apart c hc b hb (by omega) y hy hy'
        · exact hn b hb hy'
    · by_cases eb : b = c
      · simp only [ite_eq_right ea, ite_eq_left eb] at hy hy'
        rcases mem y hy' with hy' | rfl
        · exact h.apart a ha c hc ea y hy hy'
        · exact hn a ha hy
      · simp only [ite_eq_right ea, ite_eq_right eb] at hy hy'
        exact h.apart a ha b hb hab y hy hy'

end Cada.Core.Heap

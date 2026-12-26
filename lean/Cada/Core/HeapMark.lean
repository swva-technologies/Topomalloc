-- SPDX-License-Identifier: MIT
import Cada.Core.HeapFind

/-!
# Region heap: changing one slot

Taking a slot and giving one back both flip one bit and store one count, and may
change the slab's place in its class's list. `mark` does the first two, and
`Repr.lists` says what the lists are.
-/

namespace Cada.Core.Heap

open Cada.Core.BlockTree
open Cada.Heap (Slab State)

/-! ## Counting slots -/

/-- No slot has a generation. -/
def Plain (p : Cada.Pool.State) : Prop := ∀ x ∈ p.slots, x = .free 0 ∨ x = .live 0

theorem plain_count {p : Cada.Pool.State} (h : Plain p) :
    p.freeCount + p.liveCount = p.slots.length := by
  have h1 := Cada.Pool.counts_conserved p
  have h2 : p.retiredCount = 0 := by
    refine List.countP_eq_zero.mpr fun x hx => ?_
    rcases h x hx with rfl | rfl <;> simp [Cada.Pool.Slot.isRetired]
  have h3 : p.closedCount = 0 := by
    refine List.countP_eq_zero.mpr fun x hx => ?_
    rcases h x hx with rfl | rfl <;> simp [Cada.Pool.Slot.isClosed]
  unfold Cada.Pool.State.capacity at h1; omega

theorem live_take {p : Cada.Pool.State} {i : Nat} (hi : p.slots[i]? = some (.free 0)) :
    Cada.Pool.State.liveCount { p with slots := p.slots.set i (.live 0) } = p.liveCount + 1 := by
  have := Cada.Pool.countP_set Cada.Pool.Slot.isLive p.slots i _ (.live 0) hi
  simpa [Cada.Pool.State.liveCount, Cada.Pool.Slot.isLive] using this

theorem live_give {p : Cada.Pool.State} {i : Nat} (hi : p.slots[i]? = some (.live 0)) :
    Cada.Pool.State.liveCount { p with slots := p.slots.set i (.free 0) } + 1 = p.liveCount := by
  have := Cada.Pool.countP_set Cada.Pool.Slot.isLive p.slots i _ (.free 0) hi
  simpa [Cada.Pool.State.liveCount, Cada.Pool.Slot.isLive] using this

theorem plain_set {p : Cada.Pool.State} (h : Plain p) {i : Nat} {x : Cada.Pool.Slot}
    (hx : x = .free 0 ∨ x = .live 0) : Plain { p with slots := p.slots.set i x } := by
  intro y hy
  rcases List.mem_or_eq_of_mem_set hy with hy | rfl
  · exact h y hy
  · exact hx

/-! ## The lists of a heap -/

/-- The pages of the slabs of class `c` that have a free slot. -/
noncomputable def pagesIn (m : Mem) (slabs : List Slab) (c : Nat) : List Nat :=
  (listed c slabs).map fun sl => pageAt m sl.block.offset

variable {m m' : Mem} {e : Nat} {s : State}

theorem Repr.lists (h : Repr m e s) :
    Lists (nextOf m e) (prevOf m e) (headOf m e) (pagesIn m s.slabs) := by
  refine ⟨fun c hc => (h.cls c hc).list, fun c _ => h.list_nodup c, ?_⟩
  intro c _ c' _ hn x hx hx'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, hab⟩ := List.mem_map.mp hx'
  obtain ⟨ha, hac⟩ := List.mem_filter.mp ha
  obtain ⟨hb, hbc⟩ := List.mem_filter.mp hb
  simp only [decide_eq_true_eq] at hac hbc
  have hp := h.pages_pairwise
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  rw [List.pairwise_iff_getElem] at hp
  rcases Nat.lt_trichotomy i j with h' | h' | h'
  · exact hp i j hi hj h' hab.symm
  · subst h'; omega
  · exact hp j i hj hi h' hab

theorem listed_append (c : Nat) (a b : List Slab) : listed c (a ++ b) = listed c a ++ listed c b :=
  List.filter_append ..

theorem listed_cons (c : Nat) (sl : Slab) (l : List Slab) : listed c (sl :: l) =
    if sl.cls = c ∧ 0 < sl.pool.freeCount then sl :: listed c l else listed c l := by
  unfold listed; rw [List.filter_cons]; simp only [decide_eq_true_eq]

theorem pagesIn_split (m : Mem) (c : Nat) (sl : Slab) (a b : List Slab) :
    pagesIn m (a ++ sl :: b) c = pagesIn m a c ++
      ((if sl.cls = c ∧ 0 < sl.pool.freeCount then [pageAt m sl.block.offset] else []) ++
        pagesIn m b c) := by
  unfold pagesIn
  rw [listed_append, listed_cons]
  split <;> simp

theorem pagesIn_cons (m : Mem) (c : Nat) (sl : Slab) (b : List Slab) :
    pagesIn m (sl :: b) c =
      (if sl.cls = c ∧ 0 < sl.pool.freeCount then [pageAt m sl.block.offset] else []) ++
        pagesIn m b c := pagesIn_split m c sl [] b

theorem pagesIn_append (m : Mem) (c : Nat) (a b : List Slab) :
    pagesIn m (a ++ b) c = pagesIn m a c ++ pagesIn m b c := by
  unfold pagesIn; rw [listed_append, List.map_append]

/-- Every link of a class or a page is the same. -/
def Tied (m m' : Mem) (e : Nat) : Prop := (∀ c < 512, headOf m' e c = headOf m e c) ∧
  ∀ g < e / 2, nextOf m' e g = nextOf m e g ∧ prevOf m' e g = prevOf m e g

theorem Tied.links (h : Tied m m' e) (l : Links m e) : Links m' e :=
  ⟨fun c hc => by rw [h.1 c hc]; exact l.head c hc,
    fun g hg => by rw [(h.2 g hg).2]; exact l.prev g hg,
    fun g hg => by rw [(h.2 g hg).1]; exact l.next g hg⟩

theorem Tied.lists (h : Tied m m' e) {L : Nat → List Nat} (hb : ∀ c < 512, ∀ g ∈ L c, g < e / 2)
    (l : Lists (nextOf m e) (prevOf m e) (headOf m e) L) :
    Lists (nextOf m' e) (prevOf m' e) (headOf m' e) L :=
  ⟨fun c hc => by
    rw [h.1 c hc]; exact (l.link c hc).congr fun g hg => h.2 g (hb c hc g hg), l.nodup, l.apart⟩

/-! ## A slot changes hands -/

/-- Flips the bit of slot `i` of page `g` and stores the slab's number of live slots. -/
@[inline] def mark (m : Mem) (e g b i v : UInt64) (h : Space m e.toNat)
    (hg : g.toNat < e.toNat / 2) (hb : (b + (i >>> 6)).toNat < m.size) : Mem :=
  flipSlot (setRec m e g 2 v h hg (by decide)) b i (by simpa [setRec] using hb)

/-- What `mark` changes, for a slab that has the page in the memory `m₀` before. -/
structure Marked (m₀ m' : Mem) (e : Nat) (sl sl' : Slab) : Prop where
  /-- The tree and the alignment stay. -/
  low : Low m₀ m' e
  /-- So do the classes, but for the lists. -/
  row : ∀ c f, c < 512 → f < 4 → rowOf m' e c f = rowOf m₀ e c f
  /-- And the words of every other block. -/
  own : ∀ b ∈ (stateOf m₀).live, b ≠ sl.block → Own m₀ m' e b
  /-- The slab is as it should be. -/
  slab : SlabAt m' e sl'

theorem mark_spec {m₀ m : Mem} {e g b i v : UInt64} {s : State} (r : Repr m₀ e.toNat s)
    (rl : Relinks m₀ m e.toNat) {sl : Slab} (hsl : sl ∈ s.slabs) (h : Space m e.toNat)
    (hg : g.toNat < e.toNat / 2) (hb : (b + (i >>> 6)).toNat < m.size)
    (eg : g.toNat = pageAt m₀ sl.block.offset)
    (eb : b.toNat = bitsOf m₀ e.toNat g.toNat) (hi : i.toNat < sl.pool.slots.length)
    {x : Cada.Pool.Slot} (hx : (sl.pool.slots[i.toNat]? = some (.free 0) ∧ x = .live 0) ∨
      (sl.pool.slots[i.toNat]? = some (.live 0) ∧ x = .free 0))
    (hv : v.toNat = Cada.Pool.State.liveCount { sl.pool with slots := sl.pool.slots.set i.toNat x }) :
    let m' := mark m e g b i v h hg hb
    Marked m₀ m' e.toNat sl { sl with pool := { sl.pool with slots := sl.pool.slots.set i.toNat x } } ∧
      Tied m m' e.toNat := by
  intro m'
  have sm := r.space.same rl.low
  obtain ⟨s1, s2, s3, s4⟩ := setRec_spec h hg (f := 2) (by decide) v
  have ha := r.slab sl hsl
  obtain ⟨_, _, _, hlen, _, hwd⟩ := r.slab_ok hsl
  have hbase : e.toNat + 2561 + 5 * (e.toNat / 2) ≤ b.toNat := by rw [eb]; unfold bitsOf; omega
  have hsb := ha.slots
  -- the slot words before the flip
  have hm1 : Slots (setRec m e g 2 v h hg (by decide)) b.toNat
      (UInt64.ofNat (wordsFor sl.pool.slots.length)).toNat sl.pool := by
    have hfew := hsb.few
    rw [show (UInt64.ofNat (wordsFor sl.pool.slots.length)).toNat =
      wordsFor sl.pool.slots.length by simp; omega, eb, eg]
    refine hsb.frame (s1.size.trans rl.low.size) fun q h1 h2 => ?_
    have : e.toNat + 2561 + 5 * (e.toNat / 2) ≤ q := by unfold bitsOf at h1; omega
    rw [s4 q this, rl.bits q this]
  have hfew := hsb.few
  have hroom := hsb.room
  have ew : (UInt64.ofNat (wordsFor sl.pool.slots.length)).toNat = wordsFor sl.pool.slots.length := by
    simp; omega
  obtain ⟨w1, w2⟩ := slotWord hm1.word (i := i) (by rw [ew]; omega)
  have key : ∀ q, q ≠ b.toNat + i.toNat / 64 →
      m'.read q = (setRec m e g 2 v h hg (by decide)).read q := by
    intro q hq; simp only [m', mark, flipSlot, Mem.read_set]; rw [ite_eq_right (by omega)]
  have hsz : m'.size = m₀.size := by
    have := s1.size.trans rl.low.size
    simpa [m', mark, flipSlot] using this
  have hflip := flipSlot_spec hm1 hi (by simpa [setRec] using hb) hx
  have er : ∀ c f, c < 512 → f < 5 → rowOf m' e.toNat c f = rowOf m e.toNat c f := by
    intro c f hc hf; rw [rowOf, key _ (by omega)]; exact s2 c f hc hf
  have ep : ∀ g' < e.toNat / 2, ∀ f < 5, recOf m' e.toNat g' f =
      if g' = g.toNat ∧ f = 2 then v else recOf m e.toNat g' f := by
    intro g' hg' f hf; rw [recOf, key _ (by omega)]; exact s3 g' f hf
  have lw : Low m₀ m' e.toNat := by
    refine ⟨hsz, fun q h1 h2 => ?_⟩
    rw [key q (by omega), s1.low q h1 h2, rl.low.low q h1 h2]
  have sm' := r.space.same lw
  have hpg := r.slab_room hsl
  refine ⟨⟨lw, fun c f hc hf => (er c f hc (by omega)).trans (rl.row c f hc hf), ?_, ?_⟩,
    fun c hc => by rw [headOf, er c 4 hc (by decide), headOf], fun g' hg' => ⟨?_, ?_⟩⟩
  · intro x hx hne
    have hsx := r.slab_live hsl
    have hdis : x.Disjoint sl.block := by
      have hp := Cada.BlockTree.live_pairwise r.space.tree.invariant
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨k, hk, ek⟩ := List.mem_iff_getElem.mp hsx
      rw [← ek] at hne ⊢
      rw [List.pairwise_iff_getElem] at hp
      rcases Nat.lt_trichotomy j k with h' | h' | h'
      · exact hp j k hj hk h'
      · subst h'; exact absurd rfl hne
      · exact (hp k j hk hj h').symm
    have hap := r.space.pages_apart hx hsx hdis
    obtain ⟨p1, p2, p3⟩ := r.space.block_pages hx
    obtain ⟨q1, q2, q3⟩ := r.space.block_pages hsx
    refine ⟨fun f hf => ?_, fun q h1 h2 => ?_⟩
    · rw [ep _ (by omega) f (by omega), ite_eq_right (by omega), rl.page _ f hf]
    · have hbase' : e.toNat + 2561 + 5 * (e.toNat / 2) ≤ q := by unfold bitsOf at h1; omega
      rw [key q ?_, s4 q hbase', rl.bits q hbase']
      intro hq
      rw [eb, eg] at hq
      have hlt : i.toNat / 64 < wordsFor sl.pool.slots.length := by unfold wordsFor; omega
      rcases hap with hap | hap
      · have := bitsOf_mono m₀ e.toNat hap; omega
      · have := bitsOf_mono m₀ e.toNat hap
        rw [bitsOf_add] at this; omega
  · have eb' : bitsOf m' e.toNat = bitsOf m₀ e.toNat := by
      funext g; unfold bitsOf; rw [sm'.min]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sm'.page]
      show (recOf m' e.toNat (pageAt m₀ sl.block.offset) 0).toNat = _
      rw [ep _ hpg.1 0 (by decide), ite_eq_right (by simp),
        rl.page _ 0 (by decide)]; exact ha.offset
    · rw [sm'.page]
      show (recOf m' e.toNat (pageAt m₀ sl.block.offset) 1).toNat = _
      rw [ep _ hpg.1 1 (by decide), ite_eq_right (by simp), rl.page _ 1 (by decide)]; exact ha.cls
    · rw [sm'.page]
      show (recOf m' e.toNat (pageAt m₀ sl.block.offset) 2).toNat = _
      rw [ep _ hpg.1 2 (by decide), ite_eq_left ⟨eg.symm, rfl⟩]; exact hv
    · rw [sm'.page, eb']
      show Slots m' (bitsOf m₀ e.toNat (pageAt m₀ sl.block.offset)) _ _
      rw [← eg, ← eb]
      simp only [List.length_set]
      rw [← ew]
      exact hflip
  · rw [nextOf, ep g' hg' 4 (by decide), ite_eq_right (by simp), nextOf]
  · rw [prevOf, ep g' hg' 3 (by decide), ite_eq_right (by simp), prevOf]

end Cada.Core.Heap

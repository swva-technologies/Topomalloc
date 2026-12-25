-- SPDX-License-Identifier: MIT
import Cada.Core.Pool

/-!
# Slot pool: taking consecutive slots

`takeRun` takes `n` slots whose indices follow each other, for a caller that hands the
whole range on at once. It looks for them within one word of the free-slot index, so
within one group of 64 slots. It passes over the words once and takes the lowest run.
-/

namespace Cada.Core

theorem bit_and (x y : UInt64) (b : Nat) : bit (x &&& y) b = (bit x b && bit y b) := by
  simp [bit, UInt64.toNat_and, Nat.testBit_and]

theorem bit_shiftRight (x : UInt64) {s : UInt64} (hs : s.toNat < 64) (b : Nat) :
    bit (x >>> s) b = bit x (b + s.toNat) := by
  simp only [bit, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs, Nat.testBit_shiftRight]
  rw [Nat.add_comm]

theorem bit_lt {x : UInt64} {b : Nat} (h : bit x b = true) : b < 64 := by
  refine Nat.lt_of_not_le fun hle => ?_
  have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt
    (Nat.pow_le_pow_right (by decide) hle))
  unfold bit at h; rw [this] at h; cases h

/-- How much longer than `r` the runs can get in one step, on the way to `n`. -/
@[inline] def growth (r n : UInt64) : UInt64 := if r ≤ n - r then r else n - r

theorem growth_spec {r n : UInt64} (hr : 0 < r.toNat) (h : r.toNat < n.toNat) :
    0 < (growth r n).toNat ∧ r.toNat + (growth r n).toNat ≤ n.toNat ∧
      (growth r n).toNat ≤ r.toNat := by
  have e : (n - r).toNat = n.toNat - r.toNat := UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le]; omega)
  unfold growth
  split
  next h1 => have h1' : r.toNat ≤ (n - r).toNat := h1; omega
  next h1 => have h1' : ¬ r.toNat ≤ (n - r).toNat := h1; omega

/-- Where runs of `n` set bits start, given where runs of `r` do. Each step at most
doubles `r`. -/
def runStarts (x r n : UInt64) (hr : 0 < r.toNat) : UInt64 :=
  if h : x ≠ 0 ∧ r < n then
    have h' : r.toNat < n.toNat := h.2
    let s := growth r n
    have hs : 0 < s.toNat ∧ r.toNat + s.toNat ≤ n.toNat ∧ s.toNat ≤ r.toNat := growth_spec hr h'
    runStarts (x &&& (x >>> s)) (r + s) n (by
      have := n.toNat_lt; rw [UInt64.toNat_add]; omega)
  else x
termination_by n.toNat - r.toNat
decreasing_by
  have := n.toNat_lt
  have := growth_spec hr (n := n) (by assumption)
  rw [UInt64.toNat_add]; omega

theorem runStarts_spec {w : UInt64} (x r n : UInt64) (hr : 0 < r.toNat) (hn : n.toNat ≤ 64)
    (hrn : r.toNat ≤ n.toNat) (hx : ∀ b, bit x b = true ↔ ∀ t < r.toNat, bit w (b + t) = true) :
    ∀ b, bit (runStarts x r n hr) b = true ↔ ∀ t < n.toNat, bit w (b + t) = true := by
  induction x, r, hr using runStarts.induct (n := n) with
  | case1 x r hr h h' s hs ih =>
    have e : (r + s).toNat = r.toNat + s.toNat := by rw [UInt64.toNat_add]; omega
    rw [runStarts, dite_eq_left h]
    refine ih (by omega) fun b => ?_
    rw [bit_and, Bool.and_eq_true, bit_shiftRight x (by omega), hx, hx, e]
    constructor
    · rintro ⟨h1, h2⟩ t ht
      by_cases c : t < r.toNat
      · exact h1 t c
      · have := h2 (t - s.toNat) (by omega)
        rwa [show b + s.toNat + (t - s.toNat) = b + t by omega] at this
    · intro h1
      exact ⟨fun t ht => h1 t (by omega), fun t ht => by
        have := h1 (s.toNat + t) (by omega)
        rwa [← Nat.add_assoc] at this⟩
  | case2 x r hr h =>
    rw [runStarts, dite_eq_right h]
    intro b
    by_cases h0 : x = 0
    · subst h0
      have z : bit 0 b = false := by simp [bit]
      rw [z]
      refine ⟨fun h => (nomatch h), fun h1 => ?_⟩
      have := (hx b).mpr fun t ht => h1 t (by omega)
      rw [z] at this; cases this
    · have : ¬ r.toNat < n.toNat := fun c => h ⟨h0, c⟩
      rw [hx, show r.toNat = n.toNat by omega]

namespace Pool

/-- Slots `i` to `i + n - 1` are in one word of the index, and free. -/
def RunAt (m : Mem) (n i : Nat) : Prop :=
  i % 64 + n ≤ 64 ∧ ∀ t < n, i + t < cap m ∧ freeWord (m.read (21 + (i + t))) = true

/-- The runs are where the leaf words have as many bits set side by side. -/
theorem runAt_iff {m : Mem} (h : Wf m) {n i : Nat} (hn : 0 < n) (hi : i / 64 < wordsFor (cap m)) :
    RunAt m n i ↔ ∀ t < n, bit (m.read (21 + cap m + i / 64)) (i % 64 + t) = true := by
  have key : ∀ t, i % 64 + t < 64 →
      (bit (m.read (21 + cap m + i / 64)) (i % 64 + t) = true ↔
        i + t < cap m ∧ freeWord (m.read (21 + (i + t))) = true) := by
    intro t ht
    rw [h.index.leaf _ hi _ ht, show 64 * (i / 64) + (i % 64 + t) = i + t by omega]
    simp
  constructor
  · rintro ⟨h1, h2⟩ t ht
    exact (key t (by omega)).mpr (h2 t ht)
  · intro h1
    have := bit_lt (h1 (n - 1) (by omega))
    exact ⟨by omega, fun t ht => (key t (by omega)).mp (h1 t ht)⟩

/-- The lowest run of `n` free slots, in the leaf words from `j` on, or all bits set if
there is none. There are `c` words, and the first is word `base`. -/
def findRun (m : Mem) (h : Wf m) (base c n j : UInt64) (hb : base.toNat = 21 + cap m)
    (hc : c.toNat = wordsFor (cap m)) : UInt64 :=
  if hj : j < c then
    have hj' : j.toNat < c.toNat := hj
    have hw := h.index.words
    have hr := h.index.room
    have hl := h.index.le
    let x := runStarts (m.get (base + j) (by
      rw [toNat_addr (by omega) (by omega)]; omega)) 1 n (by decide)
    if x ≠ 0 then (j <<< (6 : UInt64)) + lowest x
    else findRun m h base c n (j + 1) hb hc
  else 0xffffffffffffffff
termination_by c.toNat - j.toNat
decreasing_by
  have := c.toNat_lt
  rw [UInt64.toNat_add]; simp; omega

theorem findRun_spec {m : Mem} (h : Wf m) (base c n j : UInt64) (hb : base.toNat = 21 + cap m)
    (hc : c.toNat = wordsFor (cap m)) (hn : 0 < n.toNat ∧ n.toNat ≤ 64)
    (hlow : ∀ i, i / 64 < j.toNat → ¬ RunAt m n.toNat i) :
    if findRun m h base c n j hb hc = 0xffffffffffffffff then ∀ i, ¬ RunAt m n.toNat i
    else RunAt m n.toNat (findRun m h base c n j hb hc).toNat ∧
      ∀ i < (findRun m h base c n j hb hc).toNat, ¬ RunAt m n.toNat i := by
  have hw := h.index.words
  have hl := h.index.le
  have starts : ∀ j : UInt64, j.toNat < c.toNat → ∀ (hx : (base + j).toNat < m.size) (b : Nat),
      bit (runStarts (m.get (base + j) hx) 1 n (by decide)) b = true ↔
        b < 64 ∧ RunAt m n.toNat (64 * j.toNat + b) := by
    intro j hj hx b
    have hs := runStarts_spec (w := m.get (base + j) hx) (m.get (base + j) hx) 1 n (by decide) hn.2 hn.1
      (fun b => by simp) b
    rw [hs, Mem.get_eq, toNat_addr (by omega) (by omega), hb]
    constructor
    · intro h1
      have hb64 : b < 64 := by have := bit_lt (h1 0 hn.1); omega
      refine ⟨hb64, (runAt_iff h hn.1 (by omega)).mpr ?_⟩
      rw [show (64 * j.toNat + b) / 64 = j.toNat by omega, show (64 * j.toNat + b) % 64 = b by omega]
      exact h1
    · rintro ⟨hb64, h1⟩
      have := (runAt_iff h hn.1 (by omega)).mp h1
      rwa [show (64 * j.toNat + b) / 64 = j.toNat by omega,
        show (64 * j.toNat + b) % 64 = b by omega] at this
  induction j using findRun.induct (m := m) (h := h) (base := base) (c := c) (n := n) (hb := hb)
      (hc := hc) with
  | case1 j hj hj' _ hr _ x hx =>
    obtain ⟨l1, l2, l3⟩ := lowest_spec hx
    have e := toNat_join (j := j) (c := lowest x) (by omega) l1
    rw [findRun, dite_eq_left hj]
    simp only
    rw [ite_eq_left hx, ite_eq_right (by
      intro e'
      have := congrArg UInt64.toNat e'
      rw [e] at this; simp at this; omega), e]
    refine ⟨((starts j hj' _ _).mp l2).2, fun i hi hrun => ?_⟩
    by_cases c1 : i / 64 < j.toNat
    · exact hlow i c1 hrun
    · have := l3 (i % 64) (by omega)
      have h2 := (starts j hj' (by rw [toNat_addr (by omega) (by omega)]; omega) (i % 64)).mpr
        ⟨by omega, by rwa [show 64 * j.toNat + i % 64 = i by omega]⟩
      simp only [x] at this
      rw [h2] at this; cases this
  | case2 j hj hj' _ hr _ x hx ih =>
    have e : (j + 1).toNat = j.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [findRun, dite_eq_left hj]
    simp only
    rw [ite_eq_right hx]
    refine ih fun i hi hrun => ?_
    by_cases c1 : i / 64 < j.toNat
    · exact hlow i c1 hrun
    · refine hx (ne_zero_iff_bit.mpr ⟨i % 64, by omega, (starts j hj' _ (i % 64)).mpr
        ⟨by omega, ?_⟩⟩)
      rwa [show 64 * j.toNat + i % 64 = i by omega]
  | case3 j hj =>
    have hj' : ¬ j.toNat < c.toNat := hj
    rw [findRun, dite_eq_right hj, ite_eq_left rfl]
    intro i hrun
    have := (hrun.2 0 hn.1).1
    exact hlow i (by unfold wordsFor at hc; omega) hrun

/-- Takes the slots `i + t` to `i + n - 1`, which are free. The handle of slot `i + t` goes
to word `base + t`. The answer word gets the count. -/
def issueRun (p : Pool) (base i n t : UInt64) (hb : base.toNat = batchAt p.mem)
    (hn : n.toNat ≤ batch p.mem) (hf : ∀ s, t.toNat ≤ s → s < n.toNat →
      i.toNat + s < cap p.mem ∧ freeWord (p.mem.read (21 + (i.toNat + s))) = true) : Pool :=
  if ht : t < n then
    have ht' : t.toNat < n.toNat := ht
    have hle := p.wf.index.le
    have hw := p.wf.index.words
    have hbl := p.wf.batch_le
    have f0 := hf t.toNat (Nat.le_refl _) ht'
    have ei : (i + t).toNat = i.toNat + t.toNat := by rw [UInt64.toNat_add]; omega
    have ea : (base + t).toNat = base.toNat + t.toNat := by
      rw [UInt64.toNat_add]; unfold batchAt at hb; omega
    have hd : (base + t).toNat < p.mem.size := by have := p.wf.room; omega
    have hi : (i + t).toNat < cap p.mem := by omega
    have hfi : freeWord (p.mem.read (21 + (i + t).toNat)) = true := by rw [ei]; exact f0.2
    have s := issueAt_spec p.wf (i + t) hi hfi (base + t) hd (.inr (by omega))
    have h2 : cap (issueAt p.mem p.wf (i + t) hi hfi (base + t) hd) = cap p.mem := by
      unfold cap; rw [s.frame 2 (by unfold batchAt at hb; omega) (.inl (by omega))]
    have h3 : batch (issueAt p.mem p.wf (i + t) hi hfi (base + t) hd) = batch p.mem := by
      unfold batch; rw [s.frame 3 (by unfold batchAt at hb; omega) (.inl (by omega))]
    have h4 : (t + 1).toNat = t.toNat + 1 := by
      have := n.toNat_lt; rw [UInt64.toNat_add]; simp; omega
    issueRun ⟨issueAt p.mem p.wf (i + t) hi hfi (base + t) hd, s.wf⟩ base i n (t + 1)
      (by unfold batchAt; rw [h2]; exact hb) (by rw [h3]; exact hn) (fun k h5 h6 => by
        have := hf k (by omega) h6
        rw [h2]
        refine ⟨this.1, ?_⟩
        rw [s.slots _ this.1, ite_eq_right (by omega)]
        exact this.2)
  else p.answer t
termination_by n.toNat - t.toNat
decreasing_by omega

/-- Takes `n` slots with consecutive indices, all or none. A run has at most 64 slots, and
at most the pool's batch limit. -/
@[export cada_pool_take_run]
def takeRun (p : Pool) (n : UInt64) : Pool :=
  have hs := p.wf.index.size_gt
  have hle := p.wf.index.le
  let b := (p.mem.get 3 (by simp; omega) &&& 0xffff) + 1
  if hn : (n ≠ 0 ∧ n ≤ 64) ∧ n ≤ b then
    let c := p.mem.get 2 (by simp; omega)
    have ec : c.toNat = cap p.mem := by simp [c, cap]
    have hb : (21 + c).toNat = 21 + cap p.mem := by
      rw [toNat_addr (by simp) (by omega), ec]; rfl
    have hw : ((c + 63) >>> (6 : UInt64)).toNat = wordsFor (cap p.mem) := by
      rw [toNat_shift6, UInt64.toNat_add]; unfold wordsFor; simp; omega
    have hn1 : 0 < n.toNat ∧ n.toNat ≤ 64 := by
      have h1 : n.toNat ≠ 0 := fun e => hn.1.1 (UInt64.toNat_inj.mp e)
      have h2 : n.toNat ≤ (64 : UInt64).toNat := hn.1.2
      simp at h2; omega
    let i := findRun p.mem p.wf (21 + c) ((c + 63) >>> (6 : UInt64)) n 0 hb hw
    if hi : i = 0xffffffffffffffff then p.status 1
    else
      (issueRun p (batchBase c) i n 0
        (by
          have : c.toNat ≤ 65536 := by omega
          rw [toNat_batchBase this, ec]; rfl)
        (by
          have e : b.toNat = batch p.mem := by simp only [b, Mem.get_eq]; exact toNat_batchOf _
          have : n.toNat ≤ b.toNat := hn.2
          omega)
        (fun s _ h2 => by
          have := findRun_spec p.wf (21 + c) ((c + 63) >>> (6 : UInt64)) n 0 hb hw hn1
            (fun _ h => absurd h (Nat.not_lt_zero _))
          rw [ite_eq_right hi] at this
          exact this.1.2 s h2)).status 0
  else p.status 3

end Pool

end Cada.Core

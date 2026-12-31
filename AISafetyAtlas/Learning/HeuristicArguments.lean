module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

import Mathlib.Tactic

/-!
# Estimates that arguments can make worse

Christiano, Neyman and Xu (2022) list ways in which arguments, chosen by someone, move a heuristic estimate. The claims below are
theirs; the statements are about sums, sets of possible values and truth values, so they hold for every estimator that behaves as
print assumes.

* `midrange_add_iff` -- §3.1, p.6: the estimate that takes the middle of the best lower and upper bound is additive on all quantities
  over a finite set of possible worlds **exactly when there are at most two worlds**. `products_midrange` is print's case: four
  quantities `AB, A(1 − B), (1 − A)B, (1 − A)(1 − B)` each get `1/2`, their sum `1` gets `1`.
* `abs_sub_sum_eq`, `abs_sum_lt` -- §4.1, p.8, and E.1, p.56: if the computed terms of a sum all have the opposite sign to the sum,
  the estimate that adds the computed terms misses by `|X|` plus their sizes, so it is worse than the estimate `0` as soon as one term is
  computed. For signs `±1` the error is `|X|` plus their number.
* `debate_tendsto_atTop` -- E.3, p.58: if the `i`-th large term sits near `α i` and the `i`-th small one near `β i`, a debate that
  computes them in turn drives the estimate to `+∞` as soon as `v α^s < u β^s`, for every `s ≤ 1`. That best play computes them in turn is
  `debateValue_eq` in `AISafetyAtlas.Learning.DebateValue`.
* `exists_superset_sum_lt`, `exists_oscillating` -- E.4, p.59: if the negative and the positive terms both have an infinite sum, then
  from any finite set of computed terms one can add terms until the partial sum is below `−M`, or above `M`, and so forever.
* `not_all_supInf_eq_one` -- C.5, p.38: **no estimator becomes sure of every truth and stays sure of it.** `not_complete` is the
  argument for one number per sentence.
* `swings_of_all_infSup_eq_one`, `not_all_infSup_eq_one` -- C.5, p.38, corrected: an estimator that becomes sure of every truth again and again swings
  between `0` and `1` forever on one sentence. **If the estimate of that sentence swings less, some truth is missed.**

## Scope

§3.1: any finite set of possible worlds and any quantities on it, and the converse; print has the four worlds of `A, B ∈ {0, 1}`.
§4.1 and E.1: any finite sum of real terms; print has three signs (§4.1) and `±1` terms (E.1). E.3: any real `u, v`, any positions
with the stated growth and every `s ≤ 1`; print has `u = 2`, `v = 1`, `α = 3`, `β = 3/2` and `1/2 < s < 1`, and states the growth as
"roughly". E.4: any real terms whose negative and positive parts both have infinite sums; print has the terms `f(x) / x^(2/3)` with
`f(x) = ±1`. C.5: print asks for `inf sup Ẽ(φ) = 1` for every true `φ`, calls it impossible, and takes `inf sup Ẽ(¬G) = 0`
from `inf sup Ẽ(G) = 1`. That step is wrong for an estimate that goes up and down forever, and such an estimator has `inf sup = 1` for
every sentence. `not_all_infSup_eq_one` has the condition that is missing, on the one sentence `G`: `inf sup` and `sup inf` of its estimate differ by less than `1`.
`not_all_supInf_eq_one` is for `sup inf`, print's "even stronger property", and needs no condition. The estimate is any function of the set of arguments.

## Provenance

Christiano, Neyman and Xu, *Formalizing the presumption of independence*, arXiv 2211.06738 (2022), §3.1, §4.1, C.5, E.1, E.3 and E.4.
Print's random terms satisfy the hypotheses of E.3 and E.4 almost surely: `AISafetyAtlas.Learning.RandomDebate` and `AISafetyAtlas.Learning.SignSeries`.
-/

namespace AISafetyAtlas.Learning.HeuristicArguments

open Finset Filter Topology

/-! ## §3.1: the middle of the bounds -/

/-- The middle of the smallest and the largest value of `q` over a finite nonempty set of possible worlds. -/
@[expose] public noncomputable def midrange {W : Type*} [Fintype W] [Nonempty W] (q : W → ℝ) : ℝ :=
  (univ.sup' univ_nonempty q + univ.inf' univ_nonempty q) / 2

private theorem midrange_indicator {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W] {a c : W} (hac : a ≠ c) :
    midrange (fun w => if w = a then (1 : ℝ) else 0) = 1 / 2 := by
  have hs : univ.sup' univ_nonempty (fun w => if w = a then (1 : ℝ) else 0) = 1 :=
    le_antisymm (sup'_le _ _ fun w _ => by split_ifs <;> norm_num) (le_sup'_of_le _ (mem_univ a) (by simp))
  have hi : univ.inf' univ_nonempty (fun w => if w = a then (1 : ℝ) else 0) = 0 :=
    le_antisymm (inf'_le_of_le _ (mem_univ c) (by simp [Ne.symm hac])) (le_inf' _ _ fun w _ => by split_ifs <;> norm_num)
  simp only [midrange, hs, hi]
  norm_num

private theorem midrange_pair {W : Type*} [Fintype W] [Nonempty W] {a b : W} (hab : ∀ w, w = a ∨ w = b) (q : W → ℝ) :
    midrange q = (q a + q b) / 2 := by
  have hs : univ.sup' univ_nonempty q = max (q a) (q b) :=
    le_antisymm (sup'_le _ _ fun w _ => by rcases hab w with rfl | rfl <;> simp)
      (max_le (le_sup' q (mem_univ a)) (le_sup' q (mem_univ b)))
  have hi : univ.inf' univ_nonempty q = min (q a) (q b) :=
    le_antisymm (le_min (inf'_le q (mem_univ a)) (inf'_le q (mem_univ b)))
      (le_inf' _ _ fun w _ => by rcases hab w with rfl | rfl <;> simp)
  rw [midrange, hs, hi, add_comm (max _ _), min_add_max]

/-- **The middle of the bounds is additive exactly when there are at most two possible worlds.** -/
public theorem midrange_add_iff {W : Type*} [Fintype W] [Nonempty W] :
    (∀ q r : W → ℝ, midrange (q + r) = midrange q + midrange r) ↔ Fintype.card W ≤ 2 := by
  classical
  constructor
  · intro h
    by_contra hc
    obtain ⟨a, b, c, hab, hac, hbc⟩ : ∃ a b c : W, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      rw [← Fintype.two_lt_card_iff]; omega
    have hsum := h (fun w => if w = a then 1 else 0) (fun w => if w = b then 1 else 0)
    rw [midrange_indicator hac, midrange_indicator hbc] at hsum
    have hs : univ.sup' univ_nonempty ((fun w => if w = a then (1 : ℝ) else 0) + fun w => if w = b then 1 else 0) = 1 :=
      le_antisymm (sup'_le _ _ fun w _ => by
          simp only [Pi.add_apply]; split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) hab | norm_num)
        (le_sup'_of_le _ (mem_univ a) (by simp [hab]))
    have hi : univ.inf' univ_nonempty ((fun w => if w = a then (1 : ℝ) else 0) + fun w => if w = b then 1 else 0) = 0 :=
      le_antisymm (inf'_le_of_le _ (mem_univ c) (by simp [Ne.symm hac, Ne.symm hbc]))
        (le_inf' _ _ fun w _ => by simp only [Pi.add_apply]; split_ifs <;> norm_num)
    rw [midrange, hs, hi] at hsum
    norm_num at hsum
  · intro hcard q r
    obtain ⟨a, b, hab⟩ : ∃ a b : W, ∀ w, w = a ∨ w = b := by
      obtain ⟨a⟩ := ‹Nonempty W›
      by_cases h1 : ∀ w, w = a
      · exact ⟨a, a, fun w => .inl (h1 w)⟩
      push Not at h1
      obtain ⟨b, hb⟩ := h1
      by_contra h2
      push Not at h2
      obtain ⟨c, hca, hcb⟩ := h2 a b
      have : 2 < Fintype.card W := Fintype.two_lt_card_iff.2 ⟨a, b, c, Ne.symm hb, Ne.symm hca, Ne.symm hcb⟩
      omega
    rw [midrange_pair hab, midrange_pair hab, midrange_pair hab]
    simp only [Pi.add_apply]
    ring

/-- **Print's case.** Over the four worlds of `A, B ∈ {0, 1}` each product gets `1/2`, while their sum, which is `1` in every world,
gets `1`. -/
public theorem products_midrange :
    midrange (fun w : Bool × Bool => (if w.1 then (1 : ℝ) else 0) * (if w.2 then 1 else 0)) = 1 / 2 ∧
      midrange (fun _ : Bool × Bool => (1 : ℝ)) = 1 := by
  have e : (fun w : Bool × Bool => (if w.1 then (1 : ℝ) else 0) * (if w.2 then 1 else 0)) =
      fun w => if w = (true, true) then 1 else 0 := by
    funext w; rcases w with ⟨_ | _, _ | _⟩ <;> simp
  refine ⟨e ▸ midrange_indicator (c := (false, false)) (by decide), ?_⟩
  simp [midrange, sup'_const, inf'_const]

/-! ## §4.1 and E.1: computing the terms of the wrong sign -/

/-- **Computing terms of the wrong sign.** If every computed term has the sign opposite to the sum `X`, the estimate that adds the
computed terms misses `X` by `|X|` plus the sizes of those terms. -/
public theorem abs_sub_sum_eq {ι : Type*} (s : Finset ι) (t : ι → ℝ) {S : Finset ι}
    (h : ∀ x ∈ S, t x * ∑ y ∈ s, t y < 0) : |∑ x ∈ S, t x - ∑ y ∈ s, t y| = |∑ y ∈ s, t y| + ∑ x ∈ S, |t x| := by
  set X := ∑ y ∈ s, t y
  rcases lt_trichotomy X 0 with hX | hX | hX
  · have ht : ∀ x ∈ S, 0 < t x := fun x hx => by by_contra hc; push Not at hc; nlinarith [h x hx]
    have e : ∑ x ∈ S, |t x| = ∑ x ∈ S, t x := sum_congr rfl fun x hx => abs_of_pos (ht x hx)
    have : 0 ≤ ∑ x ∈ S, t x := sum_nonneg fun x hx => (ht x hx).le
    rw [e, abs_of_neg hX, abs_of_pos (by linarith)]
    ring
  · have : S = ∅ := eq_empty_of_forall_notMem fun x hx => by have := h x hx; rw [hX, mul_zero] at this; exact lt_irrefl _ this
    simp [this]
  · have ht : ∀ x ∈ S, t x < 0 := fun x hx => by by_contra hc; push Not at hc; nlinarith [h x hx]
    have e : ∑ x ∈ S, |t x| = -∑ x ∈ S, t x := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun x hx => abs_of_neg (ht x hx)
    have : ∑ x ∈ S, t x ≤ 0 := sum_nonpos fun x hx => (ht x hx).le
    rw [e, abs_of_pos hX, abs_of_neg (by linarith)]
    ring

/-- **One such term already makes the estimate worse** than the estimate `0`. -/
public theorem abs_sum_lt {ι : Type*} (s : Finset ι) (t : ι → ℝ) {S : Finset ι}
    (h : ∀ x ∈ S, t x * ∑ y ∈ s, t y < 0) (hne : S.Nonempty) : |∑ y ∈ s, t y| < |∑ x ∈ S, t x - ∑ y ∈ s, t y| := by
  rw [abs_sub_sum_eq s t h]
  obtain ⟨x, hx⟩ := hne
  have hx0 : t x ≠ 0 := fun h0 => by have := h x hx; rw [h0, zero_mul] at this; exact lt_irrefl _ this
  have := single_le_sum (fun y _ => abs_nonneg (t y)) hx
  linarith [abs_pos.2 hx0]

/-- **For signs `±1` the error is `|X|` plus the number of computed terms.** -/
public theorem abs_sub_sum_eq_card {ι : Type*} (s : Finset ι) (t : ι → ℝ) (ht : ∀ x ∈ s, t x = 1 ∨ t x = -1) {S : Finset ι}
    (hS : S ⊆ s) (h : ∀ x ∈ S, t x * ∑ y ∈ s, t y < 0) : |∑ x ∈ S, t x - ∑ y ∈ s, t y| = |∑ y ∈ s, t y| + S.card := by
  rw [abs_sub_sum_eq s t h, card_eq_sum_ones, Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  rcases ht x (hS hx) with h1 | h1 <;> simp [h1]

/-! ## E.3: a debate -/

/-- **A debate drives the estimate to infinity.** The `i`-th large term is `u / p_i^s` and the `i`-th small one `−v / m_i^s`, with
`p_i / (i + 1) → α` and `m_i / (i + 1) → β`. If `v α^s < u β^s` and `s ≤ 1`, computing them in turn sends the estimate to `+∞`. -/
public theorem debate_tendsto_atTop {u v s α β : ℝ} (hs1 : s ≤ 1) (hα : 0 < α) (hβ : 0 < β)
    (huv : v * α ^ s < u * β ^ s) {p m : ℕ → ℝ} (hp : Tendsto (fun i : ℕ => p i / (i + 1)) atTop (𝓝 α))
    (hm : Tendsto (fun i : ℕ => m i / (i + 1)) atTop (𝓝 β)) :
    Tendsto (fun N => ∑ i ∈ range N, (u / p i ^ s - v / m i ^ s)) atTop atTop := by
  have hαs : 0 < α ^ s := Real.rpow_pos_of_pos hα s
  have hβs : 0 < β ^ s := Real.rpow_pos_of_pos hβ s
  set c := u / α ^ s - v / β ^ s with hc
  have c0 : 0 < c := by
    rw [hc, sub_pos, div_lt_div_iff₀ hβs hαs]; linarith
  have hlim : Tendsto (fun i : ℕ => u / (p i / (i + 1)) ^ s - v / (m i / (i + 1)) ^ s) atTop (𝓝 c) :=
    (tendsto_const_nhds.div (hp.rpow_const (.inl hα.ne')) hαs.ne').sub
      (tendsto_const_nhds.div (hm.rpow_const (.inl hβ.ne')) hβs.ne')
  -- not summable comparison series
  have hns : ¬ Summable fun i : ℕ => c / 2 * (1 / ((i : ℝ) + 1) ^ s) := by
    rw [summable_mul_left_iff (by positivity)]
    intro h
    have e : (fun x : ℕ => 1 / ((x : ℝ) + 1) ^ s) = fun x : ℕ => 1 / (((x + 1 : ℕ) : ℝ)) ^ s := by
      funext x
      rw [Nat.cast_add, Nat.cast_one]
    rw [e] at h
    have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ s) 1).1 h
    exact absurd ((Real.summable_one_div_nat_rpow (p := s)).1 this) (by linarith)
  have hb := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => by positivity)).1 hns
  have hev : ∀ᶠ i : ℕ in atTop, c / 2 * (1 / ((i : ℝ) + 1) ^ s) ≤ u / p i ^ s - v / m i ^ s := by
    filter_upwards [hlim.eventually (lt_mem_nhds (half_lt_self c0)), hp.eventually (lt_mem_nhds hα),
      hm.eventually (lt_mem_nhds hβ)] with i h1 h2 h3
    have hi : (0 : ℝ) < i + 1 := by positivity
    have hp0 : 0 < p i := by have := h2; rwa [lt_div_iff₀ hi, zero_mul] at this
    have hm0 : 0 < m i := by have := h3; rwa [lt_div_iff₀ hi, zero_mul] at this
    have ep : p i ^ s = (p i / (i + 1)) ^ s * ((i : ℝ) + 1) ^ s := by
      rw [← Real.mul_rpow (by positivity) hi.le, div_mul_cancel₀ _ hi.ne']
    have em : m i ^ s = (m i / (i + 1)) ^ s * ((i : ℝ) + 1) ^ s := by
      rw [← Real.mul_rpow (by positivity) hi.le, div_mul_cancel₀ _ hi.ne']
    have his : 0 < ((i : ℝ) + 1) ^ s := Real.rpow_pos_of_pos hi s
    rw [ep, em, div_mul_eq_div_div, div_mul_eq_div_div, ← sub_div, mul_one_div]
    exact div_le_div_of_nonneg_right h1.le his.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  set C := ∑ i ∈ range N₀, (u / p i ^ s - v / m i ^ s) - ∑ i ∈ range N₀, c / 2 * (1 / ((i : ℝ) + 1) ^ s)
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left atTop C hb)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  rw [← sum_range_add_sum_Ico _ hn, ← sum_range_add_sum_Ico (fun i : ℕ => u / p i ^ s - v / m i ^ s) hn]
  have := sum_le_sum fun i (hi : i ∈ Ico N₀ n) => hN₀ i (mem_Ico.1 hi).1
  linarith

/-! ## E.4: partial sums that swing forever -/

/-- **One can always push the partial sum below `−M`.** If the negative terms `t x` have an infinite sum, then every finite set of
computed terms extends to a finite set whose sum is below `−M`. -/
public theorem exists_superset_sum_lt {t : ℕ → ℝ} (hneg : ¬ Summable fun x => if t x < 0 then -t x else 0) (S : Finset ℕ)
    (M : ℝ) : ∃ T, S ⊆ T ∧ ∑ x ∈ T, t x < -M := by
  classical
  set g : ℕ → ℝ := fun x => if t x < 0 then -t x else 0 with hg
  have g0 : ∀ x, 0 ≤ g x := fun x => by simp only [hg]; split_ifs with h <;> linarith
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg g0).1 hneg
  obtain ⟨N, hN⟩ := (ht.eventually_gt_atTop (M + ∑ x ∈ S, t x + ∑ x ∈ S, g x)).exists
  set F := (range N).filter fun x => t x < 0
  refine ⟨S ∪ (F \ S), subset_union_left, ?_⟩
  have hd : Disjoint S (F \ S) := disjoint_sdiff
  have hR : ∑ x ∈ F \ S, t x = -∑ x ∈ F \ S, g x := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x hx => ?_
    have : t x < 0 := by
      have h := (mem_sdiff.1 hx).1
      simp only [F, mem_filter] at h
      exact h.2
    simp [hg, this]
  have hF : ∑ x ∈ range N, g x = ∑ x ∈ F, g x := by
    rw [sum_filter]; exact sum_congr rfl fun x _ => by simp only [hg]; split_ifs <;> rfl
  have hle : ∑ x ∈ F, g x ≤ ∑ x ∈ F \ S, g x + ∑ x ∈ S, g x := by
    rw [← sum_union disjoint_sdiff_self_left, sdiff_union_self_eq_union]
    exact sum_le_sum_of_subset_of_nonneg subset_union_left fun x _ _ => g0 x
  rw [sum_union hd, hR]
  linarith

/-- **The partial sums swing forever.** If both the negative and the positive terms have an infinite sum, there is a growing chain of
finite sets, starting above any given one, whose sums are alternately below `−M` and above `M`. -/
public theorem exists_oscillating {t : ℕ → ℝ} (hneg : ¬ Summable fun x => if t x < 0 then -t x else 0)
    (hpos : ¬ Summable fun x => if 0 < t x then t x else 0) (S : Finset ℕ) (M : ℝ) :
    ∃ T : ℕ → Finset ℕ, Monotone T ∧ S ⊆ T 0 ∧ ∀ k, ∑ x ∈ T (2 * k), t x < -M ∧ M < ∑ x ∈ T (2 * k + 1), t x := by
  classical
  have hpos' : ¬ Summable fun x => if -t x < 0 then -(-t x) else 0 := by
    simpa only [neg_lt_zero, neg_neg] using hpos
  have down := fun A : Finset ℕ => exists_superset_sum_lt hneg A M
  have up := fun A : Finset ℕ => exists_superset_sum_lt hpos' A M
  choose D hD hD' using down
  choose U hU hU' using up
  let T : ℕ → Finset ℕ := fun n => Nat.rec (D S) (fun k A => if Even k then U A else D A) n
  have hT0 : T 0 = D S := rfl
  have hTs : ∀ k, T (k + 1) = if Even k then U (T k) else D (T k) := fun k => rfl
  refine ⟨T, monotone_nat_of_le_succ fun k => ?_, hD S, fun k => ⟨?_, ?_⟩⟩
  · rw [hTs]; split_ifs
    · exact hU _
    · exact hD _
  · cases k with
    | zero => exact hD' S
    | succ k =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, hTs, if_neg (by simp [parity_simps])]
      exact hD' _
  · rw [hTs, if_pos (even_two_mul k)]
    have := hU' (T (2 * k))
    simp only [sum_neg_distrib] at this
    linarith

/-! ## C.5: no estimator is sure of every truth -/

section Limits

variable {Φ A : Type*} [DecidableEq A]

/-- `inf sup` of an estimate: whatever arguments `S` are given, further arguments can bring the estimate close to this value or above it. -/
@[expose] public noncomputable def infSup (E : Φ → Finset A → ℝ) (φ : Φ) : ℝ := ⨅ S : Finset A, ⨆ T : Finset A, E φ (S ∪ T)

/-- `sup inf` of an estimate: some arguments `S` hold the estimate close to this value or above it, whatever arguments follow. -/
@[expose] public noncomputable def supInf (E : Φ → Finset A → ℝ) (φ : Φ) : ℝ := ⨆ S : Finset A, ⨅ T : Finset A, E φ (S ∪ T)

/-- With `Ẽ(¬φ) = 1 − Ẽ(φ)` for every set of arguments, the `inf sup` of a sentence and the `sup inf` of its negation add up to `1`. -/
public theorem infSup_add_supInf_neg {E : Φ → Finset A → ℝ} (h0 : ∀ φ S, 0 ≤ E φ S) (h1 : ∀ φ S, E φ S ≤ 1) {neg : Φ → Φ} (hE : ∀ φ S, E (neg φ) S = 1 - E φ S) (φ : Φ) :
    infSup E φ + supInf E (neg φ) = 1 := by
  have inner (S : Finset A) : ⨅ T : Finset A, E (neg φ) (S ∪ T) = 1 - ⨆ T : Finset A, E φ (S ∪ T) := by
    simp only [hE]
    refine le_antisymm ?_ (le_ciInf fun T => sub_le_sub_left (le_ciSup (f := fun T => E φ (S ∪ T)) ⟨1, by rintro _ ⟨T, rfl⟩; exact h1 _ _⟩ T) 1)
    rw [le_sub_comm]
    refine ciSup_le fun T => ?_
    rw [le_sub_comm]
    exact ciInf_le (f := fun T => 1 - E φ (S ∪ T)) ⟨0, by rintro _ ⟨T, rfl⟩; exact sub_nonneg.2 (h1 _ _)⟩ T
  have s0 (S : Finset A) : 0 ≤ ⨆ T : Finset A, E φ (S ∪ T) := Real.iSup_nonneg fun T => h0 _ _
  have s1 (S : Finset A) : ⨆ T : Finset A, E φ (S ∪ T) ≤ 1 := ciSup_le fun T => h1 _ _
  unfold infSup supInf
  simp only [inner]
  refine le_antisymm ?_ ?_
  · rw [← le_sub_iff_add_le']
    refine ciSup_le fun S => sub_le_sub_left (ciInf_le (f := fun S : Finset A => ⨆ T : Finset A, E φ (S ∪ T)) ⟨(0 : ℝ), by rintro _ ⟨T, rfl⟩; exact s0 T⟩ S) 1
  · rw [← sub_le_iff_le_add]
    refine le_ciInf fun S => ?_
    rw [sub_le_comm]
    exact le_ciSup (f := fun S : Finset A => 1 - ⨆ T : Finset A, E φ (S ∪ T)) ⟨1, by rintro _ ⟨T, rfl⟩; linarith [s0 T]⟩ S

/-- **No estimator becomes sure of every truth and stays sure of it.** Let `Ẽ` have values in `[0, 1]` with `Ẽ(¬φ) = 1 − Ẽ(φ)`, and let `G` be true exactly when `inf sup Ẽ(G) < 1`, as print takes it from quining. Then `sup inf Ẽ(φ) = 1` fails for some true
sentence `φ`: this is print's "even stronger property". For `inf sup` the same is false, see `AISafetyAtlas.Examples.Learning.HeuristicArguments.sure_of_every_truth`. -/
public theorem not_all_supInf_eq_one {E : Φ → Finset A → ℝ} (h0 : ∀ φ S, 0 ≤ E φ S) (h1 : ∀ φ S, E φ S ≤ 1) {neg : Φ → Φ} (hE : ∀ φ S, E (neg φ) S = 1 - E φ S) {truth : Φ → Prop} (hneg : ∀ φ, truth (neg φ) ↔ ¬ truth φ) {G : Φ}
    (hG : truth G ↔ infSup E G < 1) : ¬ ∀ φ, truth φ → supInf E φ = 1 := by
  intro h
  have hn := infSup_add_supInf_neg h0 h1 hE G
  by_cases hT : truth G
  · -- one set of arguments keeps the estimate of `G` high, so every set can be extended to a high one
    refine (hG.1 hT).not_ge ?_
    rw [← h G hT]
    refine ciSup_le fun S => le_ciInf fun T => ?_
    refine (ciInf_le ⟨0, by rintro _ ⟨U, rfl⟩; exact h0 _ _⟩ T).trans ?_
    rw [union_comm]
    exact le_ciSup (f := fun U => E G (T ∪ U)) ⟨1, by rintro _ ⟨U, rfl⟩; exact h1 _ _⟩ S
  · have := h (neg G) ((hneg G).2 hT)
    exact hT (hG.2 (by linarith))

/-- **An estimator with `inf sup Ẽ(φ) = 1` for every truth never settles on `G`**: its estimate of `G` goes up to `1` and down to `0` again and again, whatever arguments it has seen. Here `Ẽ` has values in `[0, 1]`, `Ẽ(¬φ) = 1 − Ẽ(φ)`, and
`G` is true exactly when `inf sup Ẽ(G) < 1`, as print takes it from quining. -/
public theorem swings_of_all_infSup_eq_one {E : Φ → Finset A → ℝ} (h0 : ∀ φ S, 0 ≤ E φ S) (h1 : ∀ φ S, E φ S ≤ 1) {neg : Φ → Φ} (hE : ∀ φ S, E (neg φ) S = 1 - E φ S) {truth : Φ → Prop} (hneg : ∀ φ, truth (neg φ) ↔ ¬ truth φ) {G : Φ}
    (hG : truth G ↔ infSup E G < 1) (h : ∀ φ, truth φ → infSup E φ = 1) : infSup E G = 1 ∧ supInf E G = 0 := by
  have hT : ¬ truth G := fun hT => (hG.1 hT).ne (h G hT)
  have hn := infSup_add_supInf_neg h0 h1 hE G
  have hnn := infSup_add_supInf_neg h0 h1 hE (neg G)
  have e : supInf E (neg (neg G)) = supInf E G := by simp only [supInf, hE, sub_sub_cancel]
  have h0' : 0 ≤ supInf E (neg G) := Real.iSup_nonneg fun S => Real.iInf_nonneg fun T => h0 _ _
  rw [e, h (neg G) ((hneg G).2 hT)] at hnn
  exact ⟨le_antisymm (by linarith) (not_lt.1 fun hlt => hT (hG.2 hlt)), by linarith⟩

/-- **C.5 for `inf sup`, corrected.** If the estimate of `G` does not swing over the whole range, so that its `inf sup` is less than its `sup inf` plus `1`, then `inf sup Ẽ(φ) = 1` fails for some true sentence `φ`. An estimate that settles on `G` has
`inf sup = sup inf`. Print has no such condition, and without it the claim is false, see `AISafetyAtlas.Examples.Learning.HeuristicArguments.sure_of_every_truth`. -/
public theorem not_all_infSup_eq_one {E : Φ → Finset A → ℝ} (h0 : ∀ φ S, 0 ≤ E φ S) (h1 : ∀ φ S, E φ S ≤ 1) {neg : Φ → Φ} (hE : ∀ φ S, E (neg φ) S = 1 - E φ S) {truth : Φ → Prop} (hneg : ∀ φ, truth (neg φ) ↔ ¬ truth φ) {G : Φ}
    (hG : truth G ↔ infSup E G < 1) (hs : infSup E G < supInf E G + 1) : ¬ ∀ φ, truth φ → infSup E φ = 1 := fun h => by
  obtain ⟨a, b⟩ := swings_of_all_infSup_eq_one h0 h1 hE hneg hG h
  rw [a, b, zero_add] at hs
  exact lt_irrefl _ hs

end Limits

/-- **Diagonalization for one number per sentence.** If a sentence and its negation never both get `1`, and `G` is true exactly when it gets less than `1`, then
some true sentence gets less than `1`. The rule on negation is an assumption about the numbers `P` themselves: `inf sup` of an estimator does not have it. -/
public theorem not_complete {Φ : Type*} (truth : Φ → Prop) (P : Φ → ℝ) (neg : Φ → Φ)
    (hneg : ∀ φ, truth (neg φ) ↔ ¬ truth φ) (hP : ∀ φ, P (neg φ) = 1 → P φ < 1) {G : Φ} (hG : truth G ↔ P G < 1) :
    ¬ ∀ φ, truth φ → P φ = 1 := by
  intro h
  by_cases hT : truth G
  · exact absurd (h G hT) (hG.1 hT).ne
  · exact hT (hG.2 (hP G (h (neg G) ((hneg G).2 hT))))

/-- The same for numbers with `P(¬φ) = 1 − P(φ)`. -/
public theorem not_complete_of_compl {Φ : Type*} (truth : Φ → Prop) (P : Φ → ℝ) (neg : Φ → Φ)
    (hneg : ∀ φ, truth (neg φ) ↔ ¬ truth φ) (hP : ∀ φ, P (neg φ) = 1 - P φ) {G : Φ} (hG : truth G ↔ P G < 1) :
    ¬ ∀ φ, truth φ → P φ = 1 :=
  not_complete truth P neg hneg (fun φ h => by rw [hP] at h; linarith) hG

end AISafetyAtlas.Learning.HeuristicArguments

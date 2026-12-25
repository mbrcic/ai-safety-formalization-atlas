module

public import AISafetyAtlas.Goodhart.TestTimeScaling.Ties
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A score with finitely many levels

The score takes the levels `0 < ⋯ < k`. The share of answers below level `j` is `F j`, and an answer
at level `j` is right with probability `m j`, its reliability. Best of `N`, with ties broken at
random, is then right with probability

`levelAcc k m F N = ∑ j ≤ k, m j * (F (j + 1) ^ N - F j ^ N)`,

the mean reliability of the highest level drawn (`bonShare_eq_levelAcc`).

* `levelAcc_tendsto` -- it tends to the reliability of the top level.
* `levelAcc_mono` -- if reliability never falls with the score, more samples never hurt.
* `levelAcc_exists_peak`, `bonShare_exists_peak` -- if reliability rises to some level and then
  falls to a strictly lower value at the top, accuracy strictly rises to one peak and strictly falls
  after it. Only the draw right after the peak may tie with it. The peak beats the limit.
* `levelAcc_three` -- where the peak is, for three levels.

With all three levels taken, `success_exists_peak` in `Goodhart.BestOfN` is the case of reliabilities
`0`, `1` and `0`.

## Provenance

M. A. Alladin, S. D. Bharata and N. Rajput, *When Does More Sampling Hurt? The Shape of Best-of-N
Accuracy under an Imperfect Verifier*, preprint, 2026, doi:10.5281/zenodo.24727509, Proposition 1
and Corollary 1. Print derives the corollary from a bound on the number of turning points (its
Theorem 1, here `levelAcc_turns_le` in `SignChanges`). The proof here compares two consecutive
gains.
-/

open Filter MeasureTheory ProbabilityTheory Set AISafetyAtlas.Goodhart.BestOfN
open scoped Topology ENNReal

namespace AISafetyAtlas.Goodhart.TestTimeScaling

/-! ## The formula -/

/-- The accuracy of best of `N` for the levels `0, …, k`, with reliabilities `m` and with a share
`F j` of answers below level `j`. -/
@[expose] public def levelAcc (k : ℕ) (m F : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), m j * (F (j + 1) ^ N - F j ^ N)

/-- `F` is the distribution of a score that takes each of the levels `0, …, k`. -/
public structure IsLevelCDF (k : ℕ) (F : ℕ → ℝ) : Prop where
  /-- Nothing lies below the lowest level. -/
  zero : F 0 = 0
  /-- Every score is one of the levels. -/
  one : F (k + 1) = 1
  /-- Every level is taken with positive probability. -/
  lt : ∀ j ≤ k, F j < F (j + 1)

variable {k : ℕ} {m F : ℕ → ℝ}

public theorem IsLevelCDF.strictMonoOn (hF : IsLevelCDF k F) : StrictMonoOn F (Iic (k + 1)) := by
  apply strictMonoOn_of_lt_succ ordConnected_Iic
  intro j _ _ hj
  exact hF.lt j (Nat.lt_succ_iff.1 (Nat.lt_of_succ_le hj))

public theorem IsLevelCDF.pos (hF : IsLevelCDF k F) {j : ℕ} (hj : j ≤ k) : 0 < F (j + 1) :=
  hF.zero ▸ hF.strictMonoOn (mem_Iic.2 (Nat.zero_le _)) (mem_Iic.2 (by omega)) (Nat.succ_pos j)

public theorem IsLevelCDF.lt_one (hF : IsLevelCDF k F) {j : ℕ} (hj : j < k) : F (j + 1) < 1 :=
  hF.one ▸ hF.strictMonoOn (mem_Iic.2 (by omega)) (mem_Iic.2 le_rfl) (by omega)

/-- **Summation by parts.** -/
public theorem levelAcc_eq (hF : IsLevelCDF k F) {N : ℕ} (hN : 1 ≤ N) :
    levelAcc k m F N = m k - ∑ j ∈ Finset.range k, (m (j + 1) - m j) * F (j + 1) ^ N := by
  have h : ∀ l, ∑ j ∈ Finset.range (l + 1), m j * (F (j + 1) ^ N - F j ^ N) =
      m l * F (l + 1) ^ N - m 0 * F 0 ^ N -
        ∑ j ∈ Finset.range l, (m (j + 1) - m j) * F (j + 1) ^ N := fun l => by
    induction l with
    | zero => simp; ring
    | succ l ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  rw [levelAcc, h, hF.zero, hF.one, zero_pow (by omega)]
  simp

/-- The gain from one more draw. -/
@[expose] public def levelGain (k : ℕ) (m F : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (m (j + 1) - m j) * F (j + 1) ^ N * (1 - F (j + 1))

public theorem levelAcc_succ_sub (hF : IsLevelCDF k F) {N : ℕ} (hN : 1 ≤ N) :
    levelAcc k m F (N + 1) - levelAcc k m F N = levelGain k m F N := by
  rw [levelAcc_eq hF hN, levelAcc_eq hF (by omega), levelGain, sub_sub_sub_cancel_left,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- One draw is right with the mean reliability. -/
public theorem levelAcc_one : levelAcc k m F 1 =
    ∑ j ∈ Finset.range (k + 1), m j * (F (j + 1) - F j) := by simp [levelAcc]

/-- **The limit is the reliability of the top level.** -/
public theorem levelAcc_tendsto (hF : IsLevelCDF k F) :
    Tendsto (levelAcc k m F) atTop (𝓝 (m k)) := by
  have h : Tendsto (fun N => m k - ∑ j ∈ Finset.range k, (m (j + 1) - m j) * F (j + 1) ^ N) atTop
      (𝓝 (m k - ∑ j ∈ Finset.range k, (m (j + 1) - m j) * 0)) := by
    refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun j hj => tendsto_const_nhds.mul ?_)
    have hj' := Finset.mem_range.1 hj
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (hF.pos hj'.le).le (hF.lt_one hj')
  simp only [mul_zero, Finset.sum_const_zero, sub_zero] at h
  exact h.congr' ((eventually_ge_atTop 1).mono fun N hN => (levelAcc_eq hF hN).symm)

/-! ## The shape -/

/-- **If reliability never falls with the score, more samples never hurt.** Corollary 1 (i). -/
public theorem levelAcc_mono (hF : IsLevelCDF k F) (hm : ∀ j < k, m j ≤ m (j + 1)) {N : ℕ}
    (hN : 1 ≤ N) : levelAcc k m F N ≤ levelAcc k m F (N + 1) := by
  rw [← sub_nonneg, levelAcc_succ_sub hF hN]
  refine Finset.sum_nonneg fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  exact mul_nonneg (mul_nonneg (sub_nonneg.2 (hm j hj')) (pow_nonneg (hF.pos hj'.le).le N))
    (sub_nonneg.2 (hF.lt_one hj').le)

/-- The hypothesis of part (ii): reliability rises up to level `r`, falls after it,
and ends strictly below its peak. -/
public structure RisesThenFalls (k r : ℕ) (m : ℕ → ℝ) : Prop where
  /-- The peak is one of the levels. -/
  le : r ≤ k
  /-- Reliability does not fall before the peak. -/
  up : ∀ j < r, m j ≤ m (j + 1)
  /-- Reliability does not rise after the peak. -/
  down : ∀ j, r ≤ j → j < k → m (j + 1) ≤ m j
  /-- The top level is less reliable than the best one. -/
  top_lt : m k < m r

/-- Somewhere after the peak reliability strictly drops. -/
private theorem RisesThenFalls.exists_drop {r : ℕ} (h : RisesThenFalls k r m) :
    ∃ i, r ≤ i ∧ i < k ∧ m (i + 1) < m i := by
  by_contra! hall
  have : ∀ i, r ≤ i → i ≤ k → m r ≤ m i := fun i hi => by
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i hi ih => exact fun hik => (ih (by omega)).trans (hall i hi (by omega))
  exact (this k h.le le_rfl).not_gt h.top_lt

private theorem F_nonneg (hF : IsLevelCDF k F) {r : ℕ} (hr : r ≤ k) : 0 ≤ F r := by
  rcases r with _ | r
  · exact hF.zero.ge
  · exact (hF.pos (by omega)).le

/-- **Once a further draw does not help, every later one hurts.** -/
public theorem levelGain_succ_neg (hF : IsLevelCDF k F) {r : ℕ} (hm : RisesThenFalls k r m) {N : ℕ}
    (h : levelGain k m F N ≤ 0) : levelGain k m F (N + 1) < 0 := by
  obtain ⟨i, hri, hik, hi⟩ := hm.exists_drop
  have hF' := hF.strictMonoOn
  have hsum : levelGain k m F (N + 1) - F r * levelGain k m F N =
      ∑ j ∈ Finset.range k,
        (m (j + 1) - m j) * (F (j + 1) - F r) * (F (j + 1) ^ N * (1 - F (j + 1))) := by
    rw [levelGain, levelGain, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hw : ∀ j < k, 0 < F (j + 1) ^ N * (1 - F (j + 1)) := fun j hj =>
    mul_pos (pow_pos (hF.pos hj.le) N) (sub_pos.2 (hF.lt_one hj))
  have hneg : ∑ j ∈ Finset.range k,
      (m (j + 1) - m j) * (F (j + 1) - F r) * (F (j + 1) ^ N * (1 - F (j + 1))) < 0 := by
    refine Finset.sum_neg' (fun j hj => ?_) ⟨i, Finset.mem_range.2 hik, ?_⟩
    · have hj' := Finset.mem_range.1 hj
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (hw j hj').le
      rcases lt_or_ge j r with hjr | hjr
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hm.up j hjr))
          (sub_nonpos.2 (hF'.monotoneOn (mem_Iic.2 (by omega)) (mem_Iic.2 (by have := hm.le; omega))
            hjr))
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hm.down j hjr hj'))
          (sub_nonneg.2 (hF'.monotoneOn (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega)))
    · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.2 hi)
        (sub_pos.2 (hF' (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega)))) (hw i hik)
  have := mul_nonpos_of_nonneg_of_nonpos (F_nonneg hF hm.le) h
  linarith

/-- Some draw does not help. -/
private theorem exists_levelGain_nonpos (hF : IsLevelCDF k F) {r : ℕ} (hm : RisesThenFalls k r m) :
    ∃ N, 1 ≤ N ∧ levelGain k m F N ≤ 0 := by
  obtain ⟨i, hri, hik, hi⟩ := hm.exists_drop
  have hF' := hF.strictMonoOn
  have hr0 := F_nonneg hF hm.le
  have hi0 := hF.pos hik.le
  have hri' : F r < F (i + 1) := hF' (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega)
  set C := ∑ j ∈ Finset.range k, |m (j + 1) - m j|
  set c := (m i - m (i + 1)) * (1 - F (i + 1))
  have hc : 0 < c := mul_pos (sub_pos.2 hi) (sub_pos.2 (hF.lt_one hik))
  have hbound : ∀ N, levelGain k m F N ≤ C * F r ^ N - c * F (i + 1) ^ N := fun N => by
    have hi' := Finset.mem_range.2 hik
    rw [levelGain, ← Finset.add_sum_erase _ _ hi']
    have h1 : ∑ j ∈ (Finset.range k).erase i, (m (j + 1) - m j) * F (j + 1) ^ N * (1 - F (j + 1)) ≤
        C * F r ^ N := by
      rw [Finset.sum_mul]
      refine le_trans (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) fun j _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr0 N))
      have hj' := Finset.mem_range.1 (Finset.mem_of_mem_erase hj)
      have hp := pow_nonneg (hF.pos hj'.le).le N
      have h1F := sub_pos.2 (hF.lt_one hj')
      rcases lt_or_ge j r with hjr | hjr
      · have hle : F (j + 1) ^ N ≤ F r ^ N := pow_le_pow_left₀ (hF.pos hj'.le).le
          (hF'.monotoneOn (mem_Iic.2 (by omega)) (mem_Iic.2 (by have := hm.le; omega)) hjr) N
        calc (m (j + 1) - m j) * F (j + 1) ^ N * (1 - F (j + 1))
            ≤ (m (j + 1) - m j) * F (j + 1) ^ N :=
              mul_le_of_le_one_right (mul_nonneg (sub_nonneg.2 (hm.up j hjr)) hp)
                (by linarith [hF.pos hj'.le])
          _ ≤ |m (j + 1) - m j| * F r ^ N :=
              mul_le_mul (le_abs_self _) hle hp (abs_nonneg _)
      · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 (hm.down j hjr hj')) hp) h1F.le).trans
          (mul_nonneg (abs_nonneg _) (pow_nonneg hr0 N))
    have h2 : (m (i + 1) - m i) * F (i + 1) ^ N * (1 - F (i + 1)) = -(c * F (i + 1) ^ N) := by
      simp only [c]; ring
    linarith
  have hlim : Tendsto (fun N : ℕ => C * (F r / F (i + 1)) ^ N) atTop (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0 hi0.le)
      ((div_lt_one hi0).2 hri'))
  rw [mul_zero] at hlim
  obtain ⟨N, hN, hN1⟩ := ((hlim.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop 1)).exists
  refine ⟨N, hN1, (hbound N).trans (sub_nonpos.2 ?_)⟩
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hi0 N)] at hN
  exact hN.le

/-- **If reliability rises and then falls, accuracy has one peak.** Corollary 1 (ii). It strictly
rises before `n`, does not rise at `n`, strictly falls after, and at `n` is above its limit. No
other number of draws does as well, except possibly `n + 1`. -/
public theorem levelAcc_exists_peak (hF : IsLevelCDF k F) {r : ℕ} (hm : RisesThenFalls k r m) :
    ∃ n, 1 ≤ n ∧ (∀ N, 1 ≤ N → N < n → levelAcc k m F N < levelAcc k m F (N + 1)) ∧
      levelAcc k m F (n + 1) ≤ levelAcc k m F n ∧
      (∀ N, n < N → levelAcc k m F (N + 1) < levelAcc k m F N) ∧
      m k < levelAcc k m F n ∧
      ∀ N, 1 ≤ N → N ≠ n → N ≠ n + 1 → levelAcc k m F N < levelAcc k m F n := by
  classical
  have hex := exists_levelGain_nonpos hF hm
  obtain ⟨hn1, hn⟩ := Nat.find_spec hex
  set n := Nat.find hex
  have hsub : ∀ N, 1 ≤ N → levelAcc k m F (N + 1) - levelAcc k m F N = levelGain k m F N :=
    fun N hN => levelAcc_succ_sub hF hN
  have hbefore : ∀ N, 1 ≤ N → N < n → levelAcc k m F N < levelAcc k m F (N + 1) := fun N hN hlt => by
    have h := Nat.find_min hex hlt
    have h' : 0 < levelGain k m F N := not_le.1 fun h' => h ⟨hN, h'⟩
    linarith [hsub N hN]
  have hneg : ∀ N, n < N → levelGain k m F N < 0 := fun N hN => by
    induction N, hN using Nat.le_induction with
    | base => exact levelGain_succ_neg hF hm hn
    | succ N _ ih => exact levelGain_succ_neg hF hm ih.le
  have hafter : ∀ N, n < N → levelAcc k m F (N + 1) < levelAcc k m F N := fun N hN => by
    linarith [hsub N (by omega), hneg N hN]
  have hstep : levelAcc k m F (n + 1) ≤ levelAcc k m F n := by linarith [hsub n hn1]
  have hanti : StrictAnti fun i => levelAcc k m F (n + 1 + i) :=
    strictAnti_nat_of_succ_lt fun i => hafter (n + 1 + i) (by omega)
  refine ⟨n, hn1, hbefore, hstep, hafter, ?_, fun N hN h1 h2 => ?_⟩
  · have hlim : Tendsto (fun i => levelAcc k m F (n + 1 + i)) atTop (𝓝 (m k)) :=
      (levelAcc_tendsto hF).comp (tendsto_atTop_mono (fun i => Nat.le_add_left i (n + 1)) tendsto_id)
    have h1 := hanti.antitone.le_of_tendsto hlim 1
    have h2 := hanti (zero_lt_one : 0 < 1)
    simp only [add_zero] at h2
    linarith
  · rcases lt_or_gt_of_ne h1 with h | h
    · have hup : ∀ M, N < M → M ≤ n → levelAcc k m F N < levelAcc k m F M := fun M hM => by
        induction M, hM using Nat.le_induction with
        | base => exact fun h => hbefore N hN (by omega)
        | succ M hM ih => exact fun h => (ih (by omega)).trans (hbefore M (by omega) (by omega))
      exact hup n h le_rfl
    · obtain ⟨i, rfl⟩ : ∃ i, N = n + 1 + i := ⟨N - (n + 1), by omega⟩
      have := hanti (show 0 < i by omega)
      simp only [add_zero] at this
      exact this.trans_le hstep

/-- **Where the peak is for three levels.** Corollary 1 (iii): at `max 1 ⌈t⌉`, where `t` solves
`(m 1 - m 0) * (1 - F 1) * F 1 ^ t = (m 1 - m 2) * (1 - F 2) * F 2 ^ t`. -/
public theorem levelAcc_three (hF : IsLevelCDF 2 F) (h01 : m 0 < m 1) (h21 : m 2 < m 1) {t : ℝ}
    (ht : t = Real.log ((m 1 - m 0) * (1 - F 1) / ((m 1 - m 2) * (1 - F 2))) /
      Real.log (F 2 / F 1)) :
    (∀ N, 1 ≤ N → N < max 1 ⌈t⌉₊ → levelAcc 2 m F N < levelAcc 2 m F (N + 1)) ∧
      ∀ N, max 1 ⌈t⌉₊ ≤ N → levelAcc 2 m F (N + 1) ≤ levelAcc 2 m F N := by
  have hF1 : 0 < F 1 := hF.pos (by omega : 0 ≤ 2)
  have h12 : F 1 < F 2 := hF.lt 1 (by omega)
  have h2 : F 2 < 1 := hF.lt_one (by omega : 1 < 2)
  have hq : 0 < Real.log (F 2 / F 1) := Real.log_pos ((one_lt_div hF1).2 h12)
  have hb : 0 < (m 1 - m 2) * (1 - F 2) := mul_pos (sub_pos.2 h21) (sub_pos.2 h2)
  have ha : 0 < (m 1 - m 0) * (1 - F 1) := mul_pos (sub_pos.2 h01) (by linarith)
  have key : ∀ N : ℕ, 1 ≤ N → (levelAcc 2 m F N < levelAcc 2 m F (N + 1) ↔ (N : ℝ) < t) := by
    intro N hN
    have hg : levelGain 2 m F N =
        (m 1 - m 0) * (1 - F 1) * F 1 ^ N - (m 1 - m 2) * (1 - F 2) * F 2 ^ N := by
      simp only [levelGain, Finset.sum_range_succ, Finset.sum_range_zero]; ring
    have hpow : Real.log ((F 2 / F 1) ^ N) = N * Real.log (F 2 / F 1) := Real.log_pow _ _
    rw [← sub_pos, levelAcc_succ_sub hF hN, hg, sub_pos, ht, lt_div_iff₀ hq, ← hpow,
      Real.log_lt_log_iff (pow_pos (div_pos (hF1.trans h12) hF1) N) (div_pos ha hb), div_pow,
      div_lt_div_iff₀ (pow_pos hF1 N) hb, mul_comm (F 2 ^ N)]
  refine ⟨fun N hN hlt => (key N hN).2 ?_, fun N hN => ?_⟩
  · exact Nat.lt_ceil.1 ((lt_max_iff.1 hlt).resolve_left (by omega))
  · have h1 : 1 ≤ N := (le_max_left _ _).trans hN
    have h2 : ⌈t⌉₊ ≤ N := (le_max_right _ _).trans hN
    exact not_lt.1 fun h => ((key N h1).1 h).not_ge (Nat.ceil_le.1 h2)

/-! ## The formula is best of `N` -/

section Selection

universe u

variable {α : Type u} [MeasurableSpace α]

/-- The probability of a level below `j`. -/
@[expose] public noncomputable def belowLevel (μ : Measure α) (l : α → ℕ) (j : ℕ) : ℝ :=
  μ.real {x | l x < j}

/-- The probability that an answer at level `j` is right. -/
@[expose] public noncomputable def reliability (μ : Measure α) (R : Set α) (l : α → ℕ) (j : ℕ) : ℝ :=
  (μ[|{x | l x = j}]).real R

private theorem draws_pi (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ} (A : Fin N → Set α) :
    (draws μ N).real (univ.pi A) = ∏ i, μ.real (A i) := by
  rw [draws, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private theorem reliability_mul (μ : Measure α) [IsProbabilityMeasure μ] (R : Set α) {l : α → ℕ}
    (hl : Measurable l) (j : ℕ) :
    reliability μ R l j * μ.real {x | l x = j} = μ.real ({x | l x = j} ∩ R) := by
  have hj : MeasurableSet {x | l x = j} := hl (measurableSet_singleton j)
  rw [reliability, measureReal_def, cond_apply hj, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def]
  rcases eq_or_ne (μ.real {x | l x = j}) 0 with h | h
  · have h' : μ.real ({x | l x = j} ∩ R) = 0 :=
      le_antisymm (h ▸ measureReal_mono inter_subset_left) measureReal_nonneg
    rw [h, h', mul_zero]
  · field_simp

/-- Given the levels of all draws, draw `i` is right with the reliability of its level. -/
private theorem integral_right_sub (μ : Measure α) [IsProbabilityMeasure μ] {R : Set α}
    (hR : MeasurableSet R) {l : α → ℕ} (hl : Measurable l) (hk : ∀ x, l x ≤ k) {N : ℕ} (i : Fin N)
    (g : (Fin N → ℕ) → ℝ) :
    Integrable (fun v => R.indicator (fun _ => g (l ∘ v)) (v i)) (draws μ N) ∧
    Integrable (fun v => reliability μ R l (l (v i)) * g (l ∘ v)) (draws μ N) ∧
    ∫ v, R.indicator (fun _ => g (l ∘ v)) (v i) ∂draws μ N =
      ∫ v, reliability μ R l (l (v i)) * g (l ∘ v) ∂draws μ N := by
  classical
  let S : Finset (Fin N → ℕ) := Fintype.piFinset fun _ => Finset.range (k + 1)
  let B : (Fin N → ℕ) → Set (Fin N → α) := fun b => univ.pi fun j => {x | l x = b j}
  let B' : (Fin N → ℕ) → Set (Fin N → α) := fun b =>
    univ.pi fun j => if j = i then {x | l x = b j} ∩ R else {x | l x = b j}
  have hlev : ∀ j, MeasurableSet {x | l x = j} := fun j => hl (measurableSet_singleton j)
  have hB : ∀ b, MeasurableSet (B b) := fun b => MeasurableSet.univ_pi fun j => hlev _
  have hB' : ∀ b, MeasurableSet (B' b) := fun b => MeasurableSet.univ_pi fun j => by
    split_ifs
    · exact (hlev _).inter hR
    · exact hlev _
  have hmem : ∀ v : Fin N → α, l ∘ v ∈ S := fun v =>
    Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 (Nat.lt_succ_of_le (hk _))
  have hBv : ∀ b v, v ∈ B b ↔ b = l ∘ v := fun b v => by
    simp only [B, mem_univ_pi, mem_ofPred_eq, funext_iff, Function.comp]
    exact forall_congr' fun j => eq_comm
  have hBv' : ∀ b v, v ∈ B' b ↔ b = l ∘ v ∧ v i ∈ R := fun b v => by
    rw [← hBv]
    simp only [B, B', mem_univ_pi]
    constructor
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · have := h j
        split_ifs at this
        · exact this.1
        · exact this
      · have := h i
        rw [if_pos rfl] at this
        exact this.2
    · rintro ⟨h, h'⟩ j
      split_ifs with hj
      · subst hj; exact ⟨h j, h'⟩
      · exact h j
  have e1 : (fun v : Fin N → α => R.indicator (fun _ => g (l ∘ v)) (v i)) =
      fun v => ∑ b ∈ S, (B' b).indicator (fun _ => g b) v := by
    funext v
    rw [Finset.sum_eq_single (l ∘ v)]
    · by_cases h : v i ∈ R
      · rw [indicator_of_mem h, indicator_of_mem ((hBv' _ _).2 ⟨rfl, h⟩)]
      · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h ((hBv' _ _).1 h').2]
    · exact fun b _ hb => indicator_of_notMem (fun h' => hb ((hBv' _ _).1 h').1) _
    · exact fun h => absurd (hmem v) h
  have e2 : (fun v : Fin N → α => reliability μ R l (l (v i)) * g (l ∘ v)) =
      fun v => ∑ b ∈ S, (B b).indicator (fun _ => reliability μ R l (b i) * g b) v := by
    funext v
    rw [Finset.sum_eq_single (l ∘ v)]
    · rw [indicator_of_mem ((hBv _ _).2 rfl)]; rfl
    · exact fun b _ hb => indicator_of_notMem (fun h' => hb ((hBv _ _).1 h')) _
    · exact fun h => absurd (hmem v) h
  have i1 : ∀ b ∈ S, Integrable ((B' b).indicator fun _ => g b) (draws μ N) := fun b _ =>
    (integrable_const _).indicator (hB' b)
  have i2 : ∀ b ∈ S, Integrable ((B b).indicator fun _ => reliability μ R l (b i) * g b)
      (draws μ N) := fun b _ => (integrable_const _).indicator (hB b)
  rw [e1, e2]
  refine ⟨integrable_finsetSum _ i1, integrable_finsetSum _ i2, ?_⟩
  rw [integral_finsetSum _ i1, integral_finsetSum _ i2]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_indicator_const _ (hB' b), integral_indicator_const _ (hB b), draws_pi, draws_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    if_pos rfl, ← reliability_mul μ R hl (b i), Finset.prod_congr rfl fun j hj => by
      rw [if_neg (Finset.ne_of_mem_erase hj)]]
  simp only [smul_eq_mul]
  ring

/-- **Best of `N` is the mean reliability of the highest level drawn.** Proposition 1. The levels
may be scored by any strictly increasing `c`. -/
public theorem bonShare_eq_levelAcc (μ : Measure α) [IsProbabilityMeasure μ] {R : Set α}
    (hR : MeasurableSet R) {l : α → ℕ} (hl : Measurable l) (hk : ∀ x, l x ≤ k) {c : ℕ → ℝ}
    (hc : StrictMonoOn c (Iic k)) {N : ℕ} (hN : 1 ≤ N) :
    bonShare μ R (c ∘ l) N = levelAcc k (reliability μ R l) (belowLevel μ l) N := by
  classical
  let g : Fin N → (Fin N → ℕ) → ℝ := fun i b =>
    if i ∈ top (c ∘ b) then ((top (c ∘ b)).card : ℝ)⁻¹ else 0
  have hint : ∀ v : Fin N → α, ∑ i ∈ top ((c ∘ l) ∘ v),
      R.indicator (fun _ => ((top ((c ∘ l) ∘ v)).card : ℝ)⁻¹) (v i) =
      ∑ i, R.indicator (fun _ => g i (l ∘ v)) (v i) := fun v => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ top ((c ∘ l) ∘ v)),
      Finset.sum_eq_zero (s := Finset.univ.filter fun i => i ∉ top ((c ∘ l) ∘ v)), add_zero]
    · refine Finset.sum_congr (by ext; simp) fun i hi => ?_
      have : g i (l ∘ v) = ((top ((c ∘ l) ∘ v)).card : ℝ)⁻¹ :=
        if_pos (Finset.mem_filter.1 hi).2
      rw [this]
    · intro i hi
      have : g i (l ∘ v) = 0 := if_neg (Finset.mem_filter.1 hi).2
      rw [this]; simp
  have hb : ∀ j, MeasurableSet {x | l x < j} := fun j => hl measurableSet_Iio
  have hbN : ∀ j, MeasurableSet {v : Fin N → α | ∀ i, v i ∈ {x | l x < j}} := fun j => by
    have : {v : Fin N → α | ∀ i, v i ∈ {x | l x < j}} = univ.pi fun _ => {x | l x < j} := by
      ext v; simp
    rw [this]; exact MeasurableSet.univ_pi fun _ => hb j
  -- pointwise, the share is the reliability of the highest level drawn
  have hpt : ∀ v : Fin N → α, ∑ i, reliability μ R l (l (v i)) * g i (l ∘ v) =
      ∑ j ∈ Finset.range (k + 1), reliability μ R l j *
        ({v : Fin N → α | ∀ i, v i ∈ {x | l x < j + 1}}.indicator (fun _ => (1 : ℝ)) v -
          {v : Fin N → α | ∀ i, v i ∈ {x | l x < j}}.indicator (fun _ => (1 : ℝ)) v) := fun v => by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => l (v i)
    have htop : ∀ i, i ∈ top (c ∘ (l ∘ v)) ↔ l (v i) = l (v i₀) := fun i => by
      rw [mem_top]
      constructor
      · intro h
        exact le_antisymm (hi₀ i) ((hc.le_iff_le (mem_Iic.2 (hk _)) (mem_Iic.2 (hk _))).1 (h i₀))
      · intro h j
        exact (hc.le_iff_le (mem_Iic.2 (hk _)) (mem_Iic.2 (hk _))).2 ((hi₀ j).trans h.ge)
    have hne : ((top (c ∘ (l ∘ v))).card : ℝ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact Finset.card_ne_zero_of_mem ((htop i₀).2 rfl)
    have hL : ∑ i, reliability μ R l (l (v i)) * g i (l ∘ v) = reliability μ R l (l (v i₀)) := by
      have : ∀ i, reliability μ R l (l (v i)) * g i (l ∘ v) =
          if i ∈ top (c ∘ (l ∘ v)) then
            reliability μ R l (l (v i₀)) * ((top (c ∘ (l ∘ v))).card : ℝ)⁻¹ else 0 := fun i => by
        simp only [g]
        split_ifs with h
        · rw [(htop i).1 h]
        · rw [mul_zero]
      simp only [this]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      field_simp
    have hall : ∀ j, v ∈ {v : Fin N → α | ∀ i, v i ∈ {x | l x < j}} ↔ l (v i₀) < j := fun j =>
      ⟨fun h => h i₀, fun h i => (hi₀ i).trans_lt h⟩
    rw [hL, Finset.sum_eq_single (l (v i₀))]
    · rw [indicator_of_mem ((hall _).2 (Nat.lt_succ_self _)),
        indicator_of_notMem fun h => lt_irrefl _ ((hall _).1 h)]
      ring
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · rw [indicator_of_notMem fun h' => by have := (hall _).1 h'; omega,
          indicator_of_notMem fun h' => by have := (hall _).1 h'; omega]
        ring
      · rw [indicator_of_mem ((hall _).2 (by omega)), indicator_of_mem ((hall _).2 (by omega))]
        ring
    · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hk _))) h
  have hsub := fun i => integral_right_sub μ hR hl hk i (g i)
  have hind : ∀ j, Integrable ({v : Fin N → α | ∀ i, v i ∈ {x | l x < j}}.indicator
      fun _ => (1 : ℝ)) (draws μ N) := fun j => (integrable_const _).indicator (hbN j)
  rw [bonShare]
  simp only [hint]
  rw [integral_finsetSum _ fun i _ => (hsub i).1, Finset.sum_congr rfl fun i _ => (hsub i).2.2,
    ← integral_finsetSum _ fun i _ => (hsub i).2.1]
  simp only [hpt]
  refine (integral_finsetSum _ fun j _ => ((hind (j + 1)).sub (hind j)).const_mul _).trans ?_
  rw [levelAcc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  congr 1
  rw [integral_sub' (hind (j + 1)) (hind j), integral_indicator_const _ (hbN _),
    integral_indicator_const _ (hbN _), draws_forall_mem, draws_forall_mem]
  simp [belowLevel]

/-- Levels taken with positive probability make a strictly increasing distribution. -/
public theorem isLevelCDF_belowLevel (μ : Measure α) [IsProbabilityMeasure μ] {l : α → ℕ}
    (hl : Measurable l) (hk : ∀ x, l x ≤ k) (hpos : ∀ j ≤ k, μ {x | l x = j} ≠ 0) :
    IsLevelCDF k (belowLevel μ l) where
  zero := by simp [belowLevel]
  one := by
    have : {x | l x < k + 1} = univ := eq_univ_of_forall fun x => Nat.lt_succ_of_le (hk x)
    rw [belowLevel, this, probReal_univ]
  lt := fun j hj => by
    have hu : {x | l x < j + 1} = {x | l x < j} ∪ {x | l x = j} := by
      ext x; simp only [mem_ofPred_eq, mem_union]; omega
    have hd : Disjoint {x | l x < j} {x | l x = j} :=
      Set.disjoint_left.2 fun x h1 h2 => (ne_of_lt h1) h2
    rw [belowLevel, belowLevel, hu, measureReal_union hd (hl (measurableSet_singleton j))]
    exact lt_add_of_pos_right _ (ENNReal.toReal_pos (hpos j hj) (measure_ne_top _ _))

/-- **If reliability never falls with the score, more samples never hurt**, for an actual score. -/
public theorem bonShare_le_succ (μ : Measure α) [IsProbabilityMeasure μ] {R : Set α}
    (hR : MeasurableSet R) {l : α → ℕ} (hl : Measurable l) (hk : ∀ x, l x ≤ k)
    (hpos : ∀ j ≤ k, μ {x | l x = j} ≠ 0) {c : ℕ → ℝ} (hc : StrictMonoOn c (Iic k))
    (hm : ∀ j < k, reliability μ R l j ≤ reliability μ R l (j + 1)) {N : ℕ} (hN : 1 ≤ N) :
    bonShare μ R (c ∘ l) N ≤ bonShare μ R (c ∘ l) (N + 1) := by
  rw [bonShare_eq_levelAcc μ hR hl hk hc hN, bonShare_eq_levelAcc μ hR hl hk hc (by omega)]
  exact levelAcc_mono (isLevelCDF_belowLevel μ hl hk hpos) hm hN

/-- **If reliability rises and then falls with the score, accuracy has one peak**, for an actual
score. -/
public theorem bonShare_exists_peak (μ : Measure α) [IsProbabilityMeasure μ] {R : Set α}
    (hR : MeasurableSet R) {l : α → ℕ} (hl : Measurable l) (hk : ∀ x, l x ≤ k)
    (hpos : ∀ j ≤ k, μ {x | l x = j} ≠ 0) {c : ℕ → ℝ} (hc : StrictMonoOn c (Iic k)) {r : ℕ}
    (hm : RisesThenFalls k r (reliability μ R l)) :
    ∃ n, 1 ≤ n ∧
      (∀ N, 1 ≤ N → N < n → bonShare μ R (c ∘ l) N < bonShare μ R (c ∘ l) (N + 1)) ∧
      bonShare μ R (c ∘ l) (n + 1) ≤ bonShare μ R (c ∘ l) n ∧
      (∀ N, n < N → bonShare μ R (c ∘ l) (N + 1) < bonShare μ R (c ∘ l) N) ∧
      Tendsto (bonShare μ R (c ∘ l)) atTop (𝓝 (reliability μ R l k)) ∧
      reliability μ R l k < bonShare μ R (c ∘ l) n ∧
      ∀ N, 1 ≤ N → N ≠ n → N ≠ n + 1 → bonShare μ R (c ∘ l) N < bonShare μ R (c ∘ l) n := by
  have hF := isLevelCDF_belowLevel μ hl hk hpos
  have e := fun N (hN : 1 ≤ N) => bonShare_eq_levelAcc μ hR hl hk hc hN
  obtain ⟨n, h1, h2, h3, h4, h5, h6⟩ := levelAcc_exists_peak hF hm
  refine ⟨n, h1, fun N hN hlt => ?_, ?_, fun N hN => ?_, ?_, ?_, fun N hN ha hb => ?_⟩
  · rw [e N hN, e _ (by omega)]; exact h2 N hN hlt
  · rw [e _ h1, e _ (by omega)]; exact h3
  · rw [e N (by omega), e _ (by omega)]; exact h4 N hN
  · exact (levelAcc_tendsto hF).congr' ((eventually_ge_atTop 1).mono fun N hN => (e N hN).symm)
  · rw [e _ h1]; exact h5
  · rw [e N hN, e _ h1]; exact h6 N hN ha hb

end Selection

end AISafetyAtlas.Goodhart.TestTimeScaling

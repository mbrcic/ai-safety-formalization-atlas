module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Test-time scaling with an imperfect verifier: the accuracy of best of `N`

Following F. E. Dorner, Y.-C. Chen, A. F. Cruz and F. Yang, *ROC-n-reroll: how
verifier imperfection affects test-time scaling*, ICLR 2026. A model answers
correctly with probability `π`. A verifier scores answers, and its ROC curve `T`
gives, for each share `F` of wrong answers let through, the largest share `T F` of
right answers that gets through with them.

This file works with the curve alone. `bonAcc π T N` is print's equation (10) for
the accuracy of keeping the best-scored of `N` answers.

* `bonAcc_tendsto_one`, `bonAcc_tendsto_slope` -- print's Theorem 1. As `N` grows
  the accuracy tends to `1` when `T 0 > 0`, and to `t π / (t π + (1 - π))` when
  `T 0 = 0` and the curve has a finite slope `t` at `0`. A curve that starts at `0`
  with infinite slope, such as the square root, can still reach `1`.
* `bonAcc_two_sub` -- the gain from the second sample, from the area under the curve.

The other files of this directory:

* `Roc` -- the curve of an actual score, and the proof that best of `N` has this accuracy.
* `Ties` -- scores with ties, broken at random.
* `Concave` -- under a concave curve more samples never hurt.
* `Rejection` -- rejection sampling: its cost, accuracy and ceiling, and why it beats
  best of `N` at the same compute.
* `Realize` -- every right-continuous curve belongs to some verifier of any given generator.
* `Extrapolate` -- performance at small scale does not determine the ceiling.
* `AucRange`, `AucPopulation` -- the exact range of best-of-`N` accuracy at a given area.
* `FiniteLevels` -- scores with finitely many levels, and when accuracy has one peak.
* `Mixture`, `PiecewiseLinear` -- best-of-`N` accuracy as a mixture of powers.
* `RewardLimit` -- rejection sampling as a limit of regularized reinforcement learning.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace AISafetyAtlas.Goodhart.TestTimeScaling

/-- What is used of a ROC curve: a nondecreasing map of `[0, 1]` into itself that
ends at `1`. -/
public structure IsRocCurve (T : ℝ → ℝ) : Prop where
  /-- Accepting more wrong answers accepts no fewer right ones. -/
  mono : MonotoneOn T (Icc 0 1)
  /-- True positive rates are nonnegative. -/
  nonneg_zero : 0 ≤ T 0
  /-- Accepting everything accepts every right answer. -/
  one : T 1 = 1

/-- The probability `ψ` of rejecting one draw. -/
@[expose] public def reject (π : ℝ) (T : ℝ → ℝ) (F : ℝ) : ℝ := (1 - π) * (1 - F) + π * (1 - T F)

/-- Best-of-`N` accuracy read off a ROC curve. -/
@[expose] public noncomputable def bonAcc (π : ℝ) (T : ℝ → ℝ) (N : ℕ) : ℝ :=
  1 - (1 - π) * N * ∫ F in (0 : ℝ)..1, reject π T F ^ (N - 1)

variable {π : ℝ} {T : ℝ → ℝ}

public theorem IsRocCurve.nonneg (hT : IsRocCurve T) {F : ℝ} (hF : F ∈ Icc (0 : ℝ) 1) : 0 ≤ T F :=
  hT.nonneg_zero.trans (hT.mono (left_mem_Icc.2 zero_le_one) hF hF.1)

public theorem IsRocCurve.le_one (hT : IsRocCurve T) {F : ℝ} (hF : F ∈ Icc (0 : ℝ) 1) : T F ≤ 1 :=
  hT.one ▸ hT.mono hF (right_mem_Icc.2 zero_le_one) hF.2

public theorem reject_nonneg (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π ≤ 1) {F : ℝ}
    (hF : F ∈ Icc (0 : ℝ) 1) : 0 ≤ reject π T F :=
  add_nonneg (mul_nonneg (by linarith) (by linarith [hF.2]))
    (mul_nonneg h0 (by linarith [hT.le_one hF]))

public theorem reject_le (hT : IsRocCurve T) (h0 : 0 ≤ π) {F : ℝ} (hF : F ∈ Icc (0 : ℝ) 1) :
    reject π T F ≤ 1 - π * T 0 - (1 - π) * F := by
  have := mul_le_mul_of_nonneg_left (hT.mono (left_mem_Icc.2 zero_le_one) hF hF.1) h0
  unfold reject; linarith

public theorem reject_le_one (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π ≤ 1) {F : ℝ}
    (hF : F ∈ Icc (0 : ℝ) 1) : reject π T F ≤ 1 := by
  have := reject_le hT h0 hF
  have := mul_nonneg h0 hT.nonneg_zero
  have := mul_nonneg (sub_nonneg.2 h1) hF.1
  linarith

public theorem reject_one (hT : IsRocCurve T) : reject π T 1 = 0 := by simp [reject, hT.one]

public theorem reject_antitoneOn (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π ≤ 1) :
    AntitoneOn (reject π T) (Icc 0 1) := fun x hx y hy hxy => by
  have := mul_le_mul_of_nonneg_left (hT.mono hx hy hxy) h0
  have := mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 h1)
  unfold reject; linarith

public theorem reject_pow_intervalIntegrable (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π ≤ 1) (n : ℕ)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun F => reject π T F ^ n) volume a b := by
  apply AntitoneOn.intervalIntegrable
  intro x hx y hy hxy
  have hs := uIcc_subset_Icc ha hb
  exact pow_le_pow_left₀ (reject_nonneg hT h0 h1 (hs hy))
    (reject_antitoneOn hT h0 h1 (hs hx) (hs hy) hxy) n

/-- One draw is right with probability `π`. -/
public theorem bonAcc_one : bonAcc π T 1 = π := by simp [bonAcc]

/-- The integral of a power of an affine function. -/
public theorem integral_affine_pow {a b X m : ℝ} (hm : m ≠ 0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * ∫ F in a..b, (X - m * (F - a)) ^ n =
      (X ^ (n + 1) - (X - m * (b - a)) ^ (n + 1)) * m⁻¹ := by
  have hder : ∀ F ∈ uIcc a b, HasDerivAt
      (fun F => -(X - m * (F - a)) ^ (n + 1) * m⁻¹) (((n + 1 : ℕ) : ℝ) * (X - m * (F - a)) ^ n) F := by
    intro F _
    have h1 : HasDerivAt (fun F => X - m * (F - a)) (-(m * 1)) F :=
      (((hasDerivAt_id F).sub_const a).const_mul m).const_sub X
    have h2 := ((h1.fun_pow (n + 1)).neg).mul_const m⁻¹
    refine h2.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    field_simp
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp; ring

/-- **The gain from a second sample is set by the area under the curve** (print's
Section 5.1). -/
public theorem bonAcc_two_sub (hT : IsRocCurve T) :
    bonAcc π T 2 - bonAcc π T 1 = π ^ 2 + 2 * π * (1 - π) * (∫ F in (0 : ℝ)..1, T F) - π := by
  have hTi : IntervalIntegrable T volume 0 1 :=
    (hT.mono.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have h1 : IntervalIntegrable (fun F : ℝ => (1 - π) * (1 - F)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h : ∫ F in (0 : ℝ)..1, reject π T F ^ (2 - 1) =
      (1 - π) / 2 + π * (1 - ∫ F in (0 : ℝ)..1, T F) := by
    simp only [reject, Nat.add_one_sub_one, pow_one]
    rw [intervalIntegral.integral_add h1 ((intervalIntegrable_const.sub hTi).const_mul π),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const hTi,
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
    simp; ring
  rw [bonAcc_one, bonAcc, h]
  push_cast; ring

/-! ## The limit of best of `N` (print's Theorem 1) -/

/-- **If some threshold accepts right answers and no wrong one, best of `N` tends
to certainty.** -/
public theorem bonAcc_tendsto_one (hT : IsRocCurve T) (h0 : 0 < π) (h1 : π ≤ 1) (hpos : 0 < T 0) :
    Tendsto (bonAcc π T) atTop (𝓝 1) := by
  have hc0 : 0 ≤ 1 - π * T 0 := by
    have := hT.le_one (left_mem_Icc.2 zero_le_one)
    nlinarith
  have hc1 : 1 - π * T 0 < 1 := by linarith [mul_pos h0 hpos]
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) * (1 - π * T 0) ^ (N - 1)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h := (tendsto_self_mul_const_pow_of_lt_one hc0 hc1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1)
    rw [add_zero] at h
    exact h.congr fun n => by rw [Nat.add_sub_cancel]; push_cast; ring
  have hI : ∀ N : ℕ, 0 ≤ ∫ F in (0 : ℝ)..1, reject π T F ^ (N - 1) := fun N =>
    intervalIntegral.integral_nonneg zero_le_one fun F hF =>
      pow_nonneg (reject_nonneg hT h0.le h1 hF) _
  have hle : ∀ N : ℕ, (∫ F in (0 : ℝ)..1, reject π T F ^ (N - 1)) ≤ (1 - π * T 0) ^ (N - 1) := by
    intro N
    have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (reject_pow_intervalIntegrable hT h0.le h1 (N - 1) (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one))
      (intervalIntegrable_const (c := (1 - π * T 0) ^ (N - 1)))
      fun F hF => pow_le_pow_left₀ (reject_nonneg hT h0.le h1 hF)
        ((reject_le hT h0.le hF).trans (by nlinarith [hF.1])) _
    simpa using h
  have hz : Tendsto (fun N : ℕ => (1 - π) * N * ∫ F in (0 : ℝ)..1, reject π T F ^ (N - 1)) atTop
      (𝓝 0) := by
    refine squeeze_zero (fun N => mul_nonneg (mul_nonneg (by linarith) N.cast_nonneg) (hI N))
      (fun N => ?_) hlim
    calc (1 - π) * N * ∫ F in (0 : ℝ)..1, reject π T F ^ (N - 1)
        ≤ 1 * N * (1 - π * T 0) ^ (N - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) N.cast_nonneg) (hle N) (hI N)
            (by positivity)
      _ = _ := by ring
  have h := hz.const_sub 1
  rw [sub_zero] at h
  exact h.congr fun N => rfl

/-- **Otherwise the limit is set by the slope of the ROC curve at the origin.** -/
public theorem bonAcc_tendsto_slope (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π < 1) (hzero : T 0 = 0)
    {t : ℝ} (ht : HasDerivWithinAt T t (Ici 0) 0) :
    Tendsto (bonAcc π T) atTop (𝓝 (t * π / (t * π + (1 - π)))) := by
  have ht0 : 0 ≤ t := by
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (ht.mono Ioi_subset_Ici_self)) ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    rw [slope_def_field, hzero, sub_zero, sub_zero]
    exact div_nonneg (hT.nonneg ⟨hx.1.le, hx.2.le⟩) hx.1.le
  set c := t * π + (1 - π) with hc
  have hc0 : 0 < c := by have := mul_nonneg ht0 h0; linarith
  -- rescale by `N`
  have hscale : ∀ N : ℕ, 0 < N → (N : ℝ) * ∫ F in (0 : ℝ)..1, reject π T F ^ (N - 1) =
      ∫ u in Ioi (0 : ℝ), (Ioc (0 : ℝ) N).indicator (fun u => reject π T (u / N) ^ (N - 1)) u := by
    intro N hN
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have h := intervalIntegral.integral_comp_div (a := 0) (b := (N : ℝ))
      (fun F => reject π T F ^ (N - 1)) hN'
    rw [zero_div, div_self hN', smul_eq_mul] at h
    rw [← h, intervalIntegral.integral_of_le N.cast_nonneg,
      setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 fun x hx => hx.1]
  have hmain : Tendsto (fun N : ℕ => ∫ u in Ioi (0 : ℝ),
      (Ioc (0 : ℝ) N).indicator (fun u => reject π T (u / N) ^ (N - 1)) u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), Real.exp (-c * u))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun u => Real.exp (-((1 - π) / 2) * u))
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc]
      refine (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc fun x hx y hy hxy => ?_
        ).aestronglyMeasurable
      have hm : ∀ z ∈ Ioc (0 : ℝ) N, z / N ∈ Icc (0 : ℝ) 1 := fun z hz =>
        ⟨div_nonneg hz.1.le hN'.le, (div_le_one hN').2 hz.2⟩
      exact pow_le_pow_left₀ (reject_nonneg hT h0 h1.le (hm y hy))
        (reject_antitoneOn hT h0 h1.le (hm x hx) (hm y hy) (by gcongr)) _
    · filter_upwards [eventually_ge_atTop 2] with N hN
      refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun u hu => ?_)
      by_cases hm : u ∈ Ioc (0 : ℝ) N
      · rw [indicator_of_mem hm]
        have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
        have hF : u / N ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hm.1.le (by linarith), (div_le_one (by linarith)).2 hm.2⟩
        rw [Real.norm_of_nonneg (pow_nonneg (reject_nonneg hT h0 h1.le hF) _)]
        have hb : reject π T (u / N) ≤ Real.exp (-((1 - π) * (u / N))) := by
          refine (reject_le hT h0 hF).trans ?_
          rw [hzero]
          linarith [Real.one_sub_le_exp_neg ((1 - π) * (u / N))]
        refine (pow_le_pow_left₀ (reject_nonneg hT h0 h1.le hF) hb _).trans ?_
        rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_sub (by omega), Nat.cast_one]
        have hhalf : (1 : ℝ) / 2 ≤ (N - 1) / N := by
          rw [div_le_div_iff₀ two_pos (by linarith)]; linarith
        have : 0 ≤ (1 - π) * u := mul_nonneg (by linarith) hm.1.le
        calc ((N : ℝ) - 1) * -((1 - π) * (u / N)) = -((1 - π) * u * ((N - 1) / N)) := by ring
          _ ≤ -((1 - π) * u * (1 / 2)) := neg_le_neg (mul_le_mul_of_nonneg_left hhalf this)
          _ = _ := by ring
      · rw [indicator_of_notMem hm, norm_zero]; positivity
    · exact integrableOn_exp_mul_Ioi (by linarith) 0
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun u (hu : 0 < u) => ?_)
      -- `N * (ψ (u / N) - 1) → -c * u`
      have hdiv : Tendsto (fun N : ℕ => u / (N : ℝ)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat u, by
          filter_upwards [eventually_gt_atTop 0] with N hN
          exact div_pos hu (by exact_mod_cast hN)⟩
      have hsl := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
        (ht.mono Ioi_subset_Ici_self)).comp hdiv
      have hg : Tendsto (fun N : ℕ => (N : ℝ) * (reject π T (u / N) - 1)) atTop (𝓝 (-c * u)) := by
        have h := ((hsl.const_mul (π * u)).const_add ((1 - π) * u)).neg
        rw [show -((1 - π) * u + π * u * t) = -c * u by rw [hc]; ring] at h
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with N hN
        have hN' : (N : ℝ) ≠ 0 := by positivity
        simp only [Function.comp, slope_def_field, hzero, sub_zero, reject]
        field_simp
        ring
      have hpow := Real.tendsto_one_add_pow_exp_of_tendsto hg
      have hone : Tendsto (fun N : ℕ => reject π T (u / N)) atTop (𝓝 1) := by
        have h := (hg.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).const_add 1
        rw [mul_zero, add_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with N hN
        have hN' : (N : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      have h := hpow.div hone one_ne_zero
      rw [div_one] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ⌈u⌉₊,
        hone.eventually_ne one_ne_zero] with N hN huN hne
      have hmem : u ∈ Ioc (0 : ℝ) N := ⟨hu, (Nat.le_ceil u).trans (by exact_mod_cast huN)⟩
      rw [indicator_of_mem hmem]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      simp only [Pi.div_apply, add_sub_cancel, Nat.succ_eq_add_one, Nat.add_sub_cancel] at hne ⊢
      rw [pow_succ, mul_div_assoc, div_self hne, mul_one]
  have hval : ∫ u in Ioi (0 : ℝ), Real.exp (-c * u) = 1 / c := by
    rw [integral_exp_mul_Ioi (by linarith) 0]; simp
  rw [hval] at hmain
  have h := (hmain.const_mul (1 - π)).const_sub 1
  rw [show 1 - (1 - π) * (1 / c) = t * π / c by
    rw [mul_one_div, eq_div_iff hc0.ne', sub_mul, div_mul_cancel₀ _ hc0.ne']; linarith] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [← hscale N hN, bonAcc, mul_assoc]

end AISafetyAtlas.Goodhart.TestTimeScaling

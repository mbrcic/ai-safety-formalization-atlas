/-
Copyright (c) 2026 AI Safety Formalization Atlas contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.NeymanPearson
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Karlin–Rubin with the textbook likelihood ratio

Written in this repository, beside the vendored `PaperLib.Probability.Decision.NeymanPearson`.

`HasMonotoneLikelihoodRatio` there asks for a real `g` with `f θ₁ = g (T x) * f θ₀`. A sample that
is possible under `θ₁` and impossible under `θ₀` has no such `g`, so the definition leaves out
families whose support moves, such as the uniform laws on `(0, θ)`. Textbooks keep them: the ratio
is asked to be nondecreasing in `T` wherever at least one density is positive (Shao, lecture 14 of
Statistics 710, 2019, Definition 6.2, with that family as Example 6.4), and `c / 0` is read as `∞`.

* `HasExtendedMLR`: the likelihood ratio with values in `[0, ∞]`.
* `HasMonotoneLikelihoodRatio.hasExtendedMLR`: the vendored notion implies it.
* `hasExtendedMLR_pointMass`, `not_hasMonotoneLikelihoodRatio_pointMass`: the converse fails.
* `HasExtendedMLR.isUMPTest_statThresholdTest`: Karlin–Rubin at every positive size.
* `not_isUMPTest_statThresholdTest_of_size_zero`: the positive size is needed. The threshold test
  can have size zero and be beaten by another test of size zero, so the theorem is false for the
  extended ratio when it is stated for every threshold. The vendored theorem has no size
  hypothesis, and is true, because its narrower ratio excludes this case. The phenomenon is known:
  Ferguson, *Mathematical Statistics*, solution to Exercise 5.2.2, shows it for the uniform laws on
  `(θ, θ + 1)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Θ X : Type*} [Preorder Θ] [MeasurableSpace X]

/-- The likelihood ratio, with `c / 0 = ∞` for `c > 0`, is a nondecreasing function of `T` where at
least one of the two densities is positive. -/
@[expose] def HasExtendedMLR (μ : Measure X) (T : X → ℝ) (f : Θ → X → ℝ) : Prop :=
  ∀ ⦃θ₀ θ₁ : Θ⦄, θ₀ ≤ θ₁ → ∃ g : ℝ → ℝ≥0∞, Monotone g ∧ ∀ᵐ x ∂μ,
    0 < f θ₀ x ∨ 0 < f θ₁ x → ENNReal.ofReal (f θ₁ x) / ENNReal.ofReal (f θ₀ x) = g (T x)

theorem HasMonotoneLikelihoodRatio.hasExtendedMLR {μ : Measure X} {T : X → ℝ} {f : Θ → X → ℝ}
    (h : HasMonotoneLikelihoodRatio μ T f) : HasExtendedMLR μ T f := by
  intro θ₀ θ₁ hθ
  obtain ⟨g, hg, hg0, hae⟩ := hasMonotoneLikelihoodRatio_iff.1 h hθ
  refine ⟨fun u ↦ ENNReal.ofReal (g u), fun a b hab ↦ ENNReal.ofReal_le_ofReal (hg hab), ?_⟩
  filter_upwards [hae] with x hx hpos
  have h0 : 0 < f θ₀ x := by
    rcases hpos with h | h
    · exact h
    · by_contra hn
      rw [hx] at h
      exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (hg0 _) (not_lt.1 hn)))
  rw [hx, ← ENNReal.ofReal_div_of_pos h0, mul_div_cancel_right₀ _ h0.ne']

/-- With a finite ratio `k` at the threshold, the gap between the threshold test and any other is
at least `k` times the gap in size. -/
private theorem excess_of_finite {μ : Measure X} {T : X → ℝ} (hT : Measurable T)
    {P₀ P₁ : Measure X} {f₀ f₁ : X → ℝ} (h₀ : ∀ x, 0 ≤ f₀ x) (h₁ : ∀ x, 0 ≤ f₁ x)
    (hi₀ : Integrable f₀ μ) (hi₁ : Integrable f₁ μ)
    (hr₀ : ∀ ψ, IsRandomizedTest ψ → testPower ψ P₀ = ∫ x, ψ x * f₀ x ∂μ)
    (hr₁ : ∀ ψ, IsRandomizedTest ψ → testPower ψ P₁ = ∫ x, ψ x * f₁ x ∂μ)
    {g : ℝ → ℝ≥0∞} (hg : Monotone g)
    (hae : ∀ᵐ x ∂μ, 0 < f₀ x ∨ 0 < f₁ x →
      ENNReal.ofReal (f₁ x) / ENNReal.ofReal (f₀ x) = g (T x))
    {t : ℝ} (ht : g t ≠ ∞) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) :
    (g t).toReal * (testPower (statThresholdTest T t γ) P₀ - testPower φ P₀) ≤
      testPower (statThresholdTest T t γ) P₁ - testPower φ P₁ := by
  have hψ := isRandomizedTest_statThresholdTest hT t hγ
  set ψ := statThresholdTest T t γ with hψd
  set k := (g t).toReal
  have hk : ENNReal.ofReal k = g t := ENNReal.ofReal_toReal ht
  have hint : ∀ {h f : X → ℝ}, IsRandomizedTest h → Integrable f μ →
      Integrable (fun x ↦ h x * f x) μ := fun hh hf ↦
    hf.bdd_mul hh.measurable.aestronglyMeasurable
      (ae_of_all μ fun x ↦ by rw [Real.norm_of_nonneg (hh.nonneg x)]; exact hh.le_one x)
  have key : ∀ᵐ x ∂μ, 0 ≤ (ψ x * f₁ x - φ x * f₁ x) - k * (ψ x * f₀ x - φ x * f₀ x) := by
    filter_upwards [hae] with x hx
    have e : (ψ x * f₁ x - φ x * f₁ x) - k * (ψ x * f₀ x - φ x * f₀ x) =
        (ψ x - φ x) * (f₁ x - k * f₀ x) := by ring
    rw [e]
    -- the ratio compared with its value at the threshold, on either side of it
    have up : t ≤ T x → k * f₀ x ≤ f₁ x := fun hle ↦ by
      rcases (h₀ x).eq_or_lt with h | h
      · rw [← h, mul_zero]; exact h₁ x
      · have := (hg hle).trans_eq (hx (.inl h)).symm
        rw [← hk, ← ENNReal.ofReal_div_of_pos h,
          ENNReal.ofReal_le_ofReal_iff (div_nonneg (h₁ x) h.le), le_div_iff₀ h] at this
        exact this
    have down : T x ≤ t → f₁ x ≤ k * f₀ x := fun hle ↦ by
      rcases (h₀ x).eq_or_lt with h | h
      · rcases (h₁ x).eq_or_lt with h' | h'
        · rw [← h, ← h', mul_zero]
        · have := hx (.inr h')
          rw [← h, ENNReal.ofReal_zero, ENNReal.div_zero (by simpa using h')] at this
          exact absurd (top_le_iff.1 (this.trans_le (hg hle))) ht
      · have := (hx (.inl h)).trans_le (hg hle)
        rw [← hk, ← ENNReal.ofReal_div_of_pos h, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
          div_le_iff₀ h] at this
        exact this
    rw [hψd, statThresholdTest_apply]
    rcases lt_trichotomy (T x) t with h | h | h
    · rw [if_neg h.not_gt, if_neg h.ne]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hφ.nonneg x]) (by linarith [down h.le])
    · rw [le_antisymm (down h.le) (up h.ge), sub_self, mul_zero]
    · rw [if_pos h]
      exact mul_nonneg (by linarith [hφ.le_one x]) (by linarith [up h.le])
  have hnn := integral_nonneg_of_ae key
  have split : ∫ x, ((ψ x * f₁ x - φ x * f₁ x) - k * (ψ x * f₀ x - φ x * f₀ x)) ∂μ =
      (testPower ψ P₁ - testPower φ P₁) - k * (testPower ψ P₀ - testPower φ P₀) := by
    calc
      _ = (∫ x, (ψ x * f₁ x - φ x * f₁ x) ∂μ) - ∫ x, k * (ψ x * f₀ x - φ x * f₀ x) ∂μ :=
            integral_sub ((hint hψ hi₁).sub (hint hφ hi₁))
              (((hint hψ hi₀).sub (hint hφ hi₀)).const_mul k)
      _ = _ := by
            rw [integral_sub (hint hψ hi₁) (hint hφ hi₁), integral_const_mul,
              integral_sub (hint hψ hi₀) (hint hφ hi₀), hr₁ ψ hψ, hr₁ φ hφ, hr₀ ψ hψ, hr₀ φ hφ]
  rw [split] at hnn
  linarith

/-- With an infinite ratio at the threshold, the threshold test has size zero. -/
private theorem size_eq_zero_of_top {μ : Measure X} {T : X → ℝ} (hT : Measurable T)
    {P₀ : Measure X} {f₀ f₁ : X → ℝ} (h₀ : ∀ x, 0 ≤ f₀ x)
    (hr₀ : ∀ ψ, IsRandomizedTest ψ → testPower ψ P₀ = ∫ x, ψ x * f₀ x ∂μ)
    {g : ℝ → ℝ≥0∞} (hg : Monotone g)
    (hae : ∀ᵐ x ∂μ, 0 < f₀ x ∨ 0 < f₁ x →
      ENNReal.ofReal (f₁ x) / ENNReal.ofReal (f₀ x) = g (T x))
    {t : ℝ} (ht : g t = ∞) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    testPower (statThresholdTest T t γ) P₀ = 0 := by
  rw [hr₀ _ (isRandomizedTest_statThresholdTest hT t hγ)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with x hx
  rw [statThresholdTest_apply]
  rcases lt_or_ge (T x) t with h | h
  · simp [h.not_gt, h.ne]
  · have h0 : f₀ x = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne (h₀ x) (Ne.symm hne)
      have := (hx (.inl hpos)).trans (top_le_iff.1 (ht.symm.trans_le (hg h)))
      exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (by simpa using hpos) this
    simp [h0]

section KarlinRubin

variable {μ : Measure X} {T : X → ℝ} {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
  {f : Θ → X → ℝ}

/-- The power of a threshold test is nondecreasing in the parameter. -/
theorem HasExtendedMLR.monotone_testPower (hT : Measurable T) (h0 : ∀ θ x, 0 ≤ f θ x)
    (hi : ∀ θ, Integrable (f θ) μ)
    (hrep : ∀ θ ψ, IsRandomizedTest ψ → testPower ψ (P θ) = ∫ x, ψ x * f θ x ∂μ)
    (hmlr : HasExtendedMLR μ T f) (t : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    Monotone fun θ ↦ testPower (statThresholdTest T t γ) (P θ) := by
  intro θ₀ θ₁ hθ
  have hψ := isRandomizedTest_statThresholdTest hT t hγ
  obtain ⟨g, hg, hae⟩ := hmlr hθ
  by_cases ht : g t = ∞
  · exact (size_eq_zero_of_top hT (h0 θ₀) (hrep θ₀) hg hae ht hγ).trans_le
      (hψ.testPower_nonneg _)
  · have h := excess_of_finite hT (h0 θ₀) (h0 θ₁) (hi θ₀) (hi θ₁) (hrep θ₀) (hrep θ₁) hg hae ht hγ
      (isRandomizedTest_const (hψ.testPower_mem_Icc (P θ₀)))
    simp only [testPower_const, probReal_univ, mul_one, sub_self, mul_zero] at h
    exact sub_nonneg.1 h

/-- **Karlin–Rubin for the extended ratio.** A threshold test of positive size is uniformly most
powerful at its size, for `θ ≤ θ₀` against `θ₀ ≤ θ`. -/
theorem HasExtendedMLR.isUMPTest_statThresholdTest (hT : Measurable T) (h0 : ∀ θ x, 0 ≤ f θ x)
    (hi : ∀ θ, Integrable (f θ) μ)
    (hrep : ∀ θ ψ, IsRandomizedTest ψ → testPower ψ (P θ) = ∫ x, ψ x * f θ x ∂μ)
    (hmlr : HasExtendedMLR μ T f) (θ₀ : Θ) (t : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    (hsize : 0 < testPower (statThresholdTest T t γ) (P θ₀)) :
    IsUMPTest P {θ | θ ≤ θ₀} {θ | θ₀ ≤ θ}
      (testPower (statThresholdTest T t γ) (P θ₀)) (statThresholdTest T t γ) := by
  refine isUMPTest_iff.2 ⟨isRandomizedTest_statThresholdTest hT t hγ,
    fun θ hθ ↦ hmlr.monotone_testPower hT h0 hi hrep t hγ hθ, fun φ hφ hle θ₁ hθ₁ ↦ ?_⟩
  obtain ⟨g, hg, hae⟩ := hmlr hθ₁
  have ht : g t ≠ ∞ := fun ht ↦
    hsize.ne' (size_eq_zero_of_top hT (h0 θ₀) (hrep θ₀) hg hae ht hγ)
  have h := excess_of_finite hT (h0 θ₀) (h0 θ₁) (hi θ₀) (hi θ₁) (hrep θ₀) (hrep θ₁) hg hae ht hγ hφ
  linarith [mul_nonneg (ENNReal.toReal_nonneg (a := g t)) (sub_nonneg.2 (hle θ₀ le_rfl))]

end KarlinRubin

/-! ### Two laws on three points

Under `false` the sample is `0`. Under `true` it is `1` or `2`, each with probability one half. -/

/-- The densities, against counting measure on `Fin 3`. -/
@[expose] noncomputable def pointMassDensity (b : Bool) (x : Fin 3) : ℝ :=
  if b then (if x = 0 then 0 else 1 / 2) else (if x = 0 then 1 else 0)

/-- The laws with those densities. -/
@[expose] noncomputable def pointMass (b : Bool) : Measure (Fin 3) :=
  Measure.count.withDensity fun x ↦ ENNReal.ofReal (pointMassDensity b x)

/-- The statistic: the sample itself. -/
@[expose] def pointStat (x : Fin 3) : ℝ := (x : ℕ)

private theorem pointMassDensity_nonneg (b : Bool) (x : Fin 3) : 0 ≤ pointMassDensity b x := by
  unfold pointMassDensity; split_ifs <;> norm_num

instance (b : Bool) : IsProbabilityMeasure (pointMass b) := ⟨by
  rw [pointMass, withDensity_apply _ .univ, Measure.restrict_univ, lintegral_count,
    tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ pointMassDensity_nonneg b x]
  cases b <;> simp [pointMassDensity, Fin.sum_univ_three]
  norm_num⟩

private theorem testPower_pointMass (ψ : Fin 3 → ℝ) (b : Bool) :
    testPower ψ (pointMass b) = ∑ x, ψ x * pointMassDensity b x := by
  rw [pointMass, testPower_withDensity_ofReal _ (.of_discrete) (pointMassDensity_nonneg b),
    integral_count]

theorem hasExtendedMLR_pointMass : HasExtendedMLR Measure.count pointStat pointMassDensity := by
  intro θ₀ θ₁ hθ
  rcases θ₀ with _ | _ <;> rcases θ₁ with _ | _
  · refine ⟨fun _ ↦ 1, monotone_const, ae_of_all _ fun x hx ↦ ?_⟩
    have h : 0 < pointMassDensity false x := by simpa using hx
    exact ENNReal.div_self (by simpa using h) ENNReal.ofReal_ne_top
  · refine ⟨fun u ↦ if u ≤ 0 then 0 else ∞, fun a b hab ↦ ?_, ae_of_all _ fun x _ ↦ ?_⟩
    · dsimp only
      split_ifs with h1 h2
      · exact le_rfl
      · exact bot_le
      · exact absurd (hab.trans ‹_›) h1
      · exact le_rfl
    · fin_cases x
      · simp [pointMassDensity, pointStat]
      · simp [pointMassDensity, pointStat, ENNReal.div_zero]
      · simp [pointMassDensity, pointStat, ENNReal.div_zero]
        norm_num
  · exact absurd hθ (by decide)
  · refine ⟨fun _ ↦ 1, monotone_const, ae_of_all _ fun x hx ↦ ?_⟩
    have h : 0 < pointMassDensity true x := by simpa using hx
    exact ENNReal.div_self (by simpa using h) ENNReal.ofReal_ne_top

/-- The vendored notion is strictly narrower. -/
theorem not_hasMonotoneLikelihoodRatio_pointMass :
    ¬ HasMonotoneLikelihoodRatio Measure.count pointStat pointMassDensity := by
  intro h
  obtain ⟨g, -, -, hae⟩ :=
    hasMonotoneLikelihoodRatio_iff.1 h (show false ≤ true by decide)
  have h1 := (Measure.ae_count_iff.1 hae) 1
  simp [pointMassDensity] at h1

/-- Without positive size the theorem is false: rejecting at `2` alone has size zero, and so has
rejecting at `1` and `2`, which is twice as powerful. -/
theorem not_isUMPTest_statThresholdTest_of_size_zero :
    testPower (statThresholdTest pointStat 1 0) (pointMass false) = 0 ∧
    ¬ IsUMPTest pointMass {θ | θ ≤ false} {θ | false ≤ θ}
      (testPower (statThresholdTest pointStat 1 0) (pointMass false))
      (statThresholdTest pointStat 1 0) := by
  have hsize : testPower (statThresholdTest pointStat 1 0) (pointMass false) = 0 := by
    simp [testPower_pointMass, pointMassDensity, pointStat]
  refine ⟨hsize, fun h ↦ ?_⟩
  have h' := (isUMPTest_iff.1 h).2.2 (statThresholdTest pointStat 0 0)
    (isRandomizedTest_statThresholdTest .of_discrete 0 ⟨le_rfl, zero_le_one⟩)
    (fun θ hθ ↦ by
      obtain rfl : θ = false := le_bot_iff.1 hθ
      rw [hsize]
      simp [testPower_pointMass, pointMassDensity, pointStat])
    true (by decide)
  simp [testPower_pointMass, Fin.sum_univ_three, pointMassDensity, pointStat] at h'
  norm_num at h'

end ProbabilityTheory

/-
Copyright (c) 2026 AI Safety Formalization Atlas contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.NeymanPearson

/-!
# Uniqueness in the Neyman–Pearson lemma at every threshold

Written in this repository, beside the vendored `PaperLib.Probability.Decision.NeymanPearson`.

The lemma has two parts (Shao, lecture 14 of Statistics 710, 2019, Theorem 6.1). At every size
there is a most powerful test that rejects when `p₁ > c p₀` and accepts when `p₁ < c p₀`. Every
other most powerful test of that size does the same almost surely. The threshold `c` may be `0` or
`∞`. `testPower_eq_and_ae_eq_of_npTest` proves the second part for `0 < c < ∞`. Here it is proved
for every `c`, with `∞ * 0 = 0`.

* `extNPTest`: the threshold test with threshold in `[0, ∞]`.
* `ae_eq_of_isMostPowerfulTest`: uniqueness.
* `exists_extNPTest_forall_isMostPowerfulTest`: both parts together, at every size in `[0, 1]`.

The densities `p₀` and `p₁` are taken with respect to `P₀ + P₁`, the measure print suggests.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

/-- The threshold test with threshold in `[0, ∞]`. -/
@[expose] noncomputable def extNPTest (P₀ P₁ : Measure X) (k : ℝ≥0∞) (γ : ℝ) (x : X) : ℝ :=
  if k * P₀.rnDeriv (P₀ + P₁) x < P₁.rnDeriv (P₀ + P₁) x then 1
  else if k * P₀.rnDeriv (P₀ + P₁) x = P₁.rnDeriv (P₀ + P₁) x then γ else 0

variable (P₀ P₁ : Measure X)

private lemma ae_lt_top [IsFiniteMeasure P₀] [IsFiniteMeasure P₁] : ∀ᵐ x ∂(P₀ + P₁),
    P₀.rnDeriv (P₀ + P₁) x < ∞ ∧ P₁.rnDeriv (P₀ + P₁) x < ∞ :=
  (P₀.rnDeriv_lt_top (P₀ + P₁)).and (P₁.rnDeriv_lt_top (P₀ + P₁))

private lemma ac_left : P₀ ≪ P₀ + P₁ := (Measure.le_add_right le_rfl).absolutelyContinuous

private lemma ac_right : P₁ ≪ P₀ + P₁ := (Measure.le_add_left le_rfl).absolutelyContinuous

variable [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]

/-- At a finite threshold this is the vendored test. -/
theorem extNPTest_ae_eq {k : ℝ≥0∞} (hk : k ≠ ∞) (γ : ℝ) :
    extNPTest P₀ P₁ k γ =ᵐ[P₀ + P₁] npTest P₀ P₁ k.toReal γ := by
  filter_upwards [ae_lt_top P₀ P₁] with x hx
  have h := ENNReal.mul_ne_top hk hx.1.ne
  rw [extNPTest, npTest_apply, ← ENNReal.toReal_mul]
  simp only [ENNReal.toReal_lt_toReal h hx.2.ne, ENNReal.toReal_eq_toReal_iff' h hx.2.ne]

/-- At the threshold `∞` it is the vendored test of size zero. -/
theorem extNPTest_top_ae_eq (γ : ℝ) :
    extNPTest P₀ P₁ ∞ γ =ᵐ[P₀ + P₁] npSingularTest P₀ P₁ := by
  have h0 : ∀ᵐ x ∂(P₀ + P₁), P₀.rnDeriv (P₀ + P₁) x ≠ 0 ∨ P₁.rnDeriv (P₀ + P₁) x ≠ 0 := by
    refine ae_add_measure_iff.2 ⟨?_, ?_⟩
    · filter_upwards [Measure.rnDeriv_pos (ac_left P₀ P₁)] with x hx using Or.inl hx.ne'
    · filter_upwards [Measure.rnDeriv_pos (ac_right P₀ P₁)] with x hx using Or.inr hx.ne'
  filter_upwards [ae_lt_top P₀ P₁, h0] with x hx h0
  rw [extNPTest, npSingularTest_apply]
  by_cases h : P₀.rnDeriv (P₀ + P₁) x = 0
  · have h1 := h0.resolve_left (not_not.2 h)
    simp [h, pos_iff_ne_zero.2 h1, ENNReal.toReal_pos h1 hx.2.ne]
  · have h2 : (P₀.rnDeriv (P₀ + P₁) x).toReal ≠ 0 := (ENNReal.toReal_pos h hx.1.ne).ne'
    simp [h2, ENNReal.top_mul h, hx.2.ne']

/-- **Uniqueness in the Neyman–Pearson lemma, at every threshold.** A most powerful test at the size
of the threshold test rejects where `p₁ > k p₀` and accepts where `p₁ < k p₀`, almost surely under
both laws. -/
theorem ae_eq_of_isMostPowerfulTest [IsProbabilityMeasure P₁] {k : ℝ≥0∞} {γ : ℝ}
    (hγ : γ ∈ Icc (0 : ℝ) 1) {φ : X → ℝ}
    (hφ : IsMostPowerfulTest P₀ P₁ (testPower (extNPTest P₀ P₁ k γ) P₀) φ) :
    ∀ᵐ x ∂(P₀ + P₁),
      (k * P₀.rnDeriv (P₀ + P₁) x < P₁.rnDeriv (P₀ + P₁) x → φ x = 1) ∧
        (P₁.rnDeriv (P₀ + P₁) x < k * P₀.rnDeriv (P₀ + P₁) x → φ x = 0) := by
  obtain ⟨hr, hsize, hbest⟩ := isMostPowerfulTest_iff.1 hφ
  have hint := fun (μ : Measure X) [IsFiniteMeasure μ] ↦ hr.integrable μ
  have hc : ∀ {ψ : X → ℝ}, extNPTest P₀ P₁ k γ =ᵐ[P₀ + P₁] ψ →
      testPower (extNPTest P₀ P₁ k γ) P₀ = testPower ψ P₀ := fun h ↦ by
    rw [testPower_def, testPower_def]
    exact integral_congr_ae ((ac_left P₀ P₁).ae_le h)
  rcases eq_or_ne k ∞ with rfl | hk
  · -- size zero
    rw [hc (extNPTest_top_ae_eq P₀ P₁ γ), testPower_npSingularTest_left] at hsize hbest
    have hs := isRandomizedTest_npSingularTest P₀ P₁
    rw [testPower_def] at hsize
    have h0 : ∀ᵐ x ∂P₀, φ x = 0 := (integral_eq_zero_iff_of_nonneg hr.nonneg (hint P₀)).1
      (le_antisymm hsize (integral_nonneg hr.nonneg))
    have h0' := Measure.ae_rnDeriv_ne_zero_imp_of_ae h0 (ν := P₀ + P₁)
    have hle : ∀ᵐ x ∂P₁, 0 ≤ npSingularTest P₀ P₁ x - φ x := by
      filter_upwards [(ac_right P₀ P₁).ae_le h0', (ac_right P₀ P₁).ae_le (ae_lt_top P₀ P₁),
        Measure.rnDeriv_pos (ac_right P₀ P₁)] with x h1 h2 h3
      by_cases h : P₀.rnDeriv (P₀ + P₁) x = 0
      · have : npSingularTest P₀ P₁ x = 1 := by
          rw [npSingularTest_apply, if_pos ⟨by simp [h], ENNReal.toReal_pos h3.ne' h2.2.ne⟩]
        linarith [hr.le_one x]
      · linarith [h1 h, hs.nonneg x]
    have h1 : ∀ᵐ x ∂P₁, npSingularTest P₀ P₁ x - φ x = 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae hle ((hs.integrable P₁).sub (hint P₁))).1
        (le_antisymm ?_ (integral_nonneg_of_ae hle))
      rw [integral_sub (hs.integrable P₁) (hint P₁)]
      have := hbest _ hs (testPower_npSingularTest_left P₀ P₁).le
      rw [testPower_def, testPower_def] at this
      linarith
    filter_upwards [h0', Measure.ae_rnDeriv_ne_zero_imp_of_ae h1 (ν := P₀ + P₁),
      ae_lt_top P₀ P₁] with x h2 h3 h4
    refine ⟨fun h ↦ ?_, fun h ↦ h2 fun h' ↦ ?_⟩
    · have hp0 : P₀.rnDeriv (P₀ + P₁) x = 0 := by
        by_contra h'
        rw [ENNReal.top_mul h'] at h
        exact not_top_lt h
      have hp1 : P₁.rnDeriv (P₀ + P₁) x ≠ 0 := (pos_of_gt h).ne'
      have h5 := h3 hp1
      rw [npSingularTest_apply, if_pos ⟨by simp [hp0], ENNReal.toReal_pos hp1 h4.2.ne⟩] at h5
      linarith
    · rw [h', mul_zero] at h
      exact absurd h not_lt_zero
  have hnp := isRandomizedTest_npTest P₀ P₁ k.toReal hγ
  rw [hc (extNPTest_ae_eq P₀ P₁ hk γ)] at hsize hbest
  rcases eq_or_ne k 0 with rfl | hk0
  · -- power one
    rw [ENNReal.toReal_zero] at hbest hnp
    have hpow : testPower (npTest P₀ P₁ 0 γ) P₁ = 1 := by
      have : npTest P₀ P₁ 0 γ =ᵐ[P₁] fun _ ↦ 1 := by
        filter_upwards [Measure.rnDeriv_pos (ac_right P₀ P₁),
          (ac_right P₀ P₁).ae_le (ae_lt_top P₀ P₁)] with x h2 h3
        rw [npTest_apply, zero_mul, if_pos (ENNReal.toReal_pos h2.ne' h3.2.ne)]
      rw [testPower_def, integral_congr_ae this]
      simp
    have h1 : ∀ᵐ x ∂P₁, 1 - φ x = 0 := by
      refine (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.2 (hr.le_one x))
        ((integrable_const 1).sub (hint P₁))).1 (le_antisymm ?_
          (integral_nonneg fun x ↦ sub_nonneg.2 (hr.le_one x)))
      rw [integral_sub (integrable_const 1) (hint P₁)]
      have := hbest _ hnp le_rfl
      rw [hpow, testPower_def] at this
      simp
      linarith
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae h1 (ν := P₀ + P₁)] with x hx
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · linarith [hx (pos_of_gt h).ne']
    · rw [zero_mul] at h
      exact absurd h not_lt_zero
  · have hkr : 0 < k.toReal := ENNReal.toReal_pos hk0 hk
    have hP₁ : testPower φ P₁ = testPower (npTest P₀ P₁ k.toReal γ) P₁ :=
      le_antisymm ((isMostPowerfulTest_iff.1 (isMostPowerfulTest_npTest P₀ P₁ hkr.le hγ)).2.2 φ hr hsize) (hbest _ hnp le_rfl)
    filter_upwards [(testPower_eq_and_ae_eq_of_npTest P₀ P₁ hkr hγ hr hsize hP₁).2,
      ae_lt_top P₀ P₁] with x hx hf
    have h := ENNReal.mul_ne_top hk hf.1.ne
    rw [← ENNReal.toReal_mul] at hx
    constructor <;> intro hlt
    · have hlt' := (ENNReal.toReal_lt_toReal h hf.2.ne).2 hlt
      have := (mul_eq_zero.1 hx).resolve_right (sub_pos.2 hlt').ne'
      rw [npTest_apply, ← ENNReal.toReal_mul, if_pos hlt'] at this
      linarith
    · have hlt' := (ENNReal.toReal_lt_toReal hf.2.ne h).2 hlt
      have := (mul_eq_zero.1 hx).resolve_right (sub_neg.2 hlt').ne
      rw [npTest_apply, ← ENNReal.toReal_mul, if_neg hlt'.not_gt, if_neg hlt'.ne'] at this
      linarith

/-- **The Neyman–Pearson lemma, existence and uniqueness.** At every size `α` some threshold test has
size `α` and is most powerful, and every most powerful test at level `α` agrees with it off the
boundary `p₁ = k p₀`. -/
theorem exists_extNPTest_forall_isMostPowerfulTest [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ (k : ℝ≥0∞) (γ : ℝ), γ ∈ Icc (0 : ℝ) 1 ∧ testPower (extNPTest P₀ P₁ k γ) P₀ = α ∧
      IsMostPowerfulTest P₀ P₁ α (extNPTest P₀ P₁ k γ) ∧
      ∀ φ, IsMostPowerfulTest P₀ P₁ α φ → ∀ᵐ x ∂(P₀ + P₁),
        (k * P₀.rnDeriv (P₀ + P₁) x < P₁.rnDeriv (P₀ + P₁) x → φ x = 1) ∧
          (P₁.rnDeriv (P₀ + P₁) x < k * P₀.rnDeriv (P₀ + P₁) x → φ x = 0) := by
  -- a vendored test that agrees with the threshold test almost everywhere
  have key : ∀ (k : ℝ≥0∞) (γ : ℝ) (ψ : X → ℝ), γ ∈ Icc (0 : ℝ) 1 →
      extNPTest P₀ P₁ k γ =ᵐ[P₀ + P₁] ψ → IsMostPowerfulTest P₀ P₁ α ψ → testPower ψ P₀ = α →
      testPower (extNPTest P₀ P₁ k γ) P₀ = α ∧ IsMostPowerfulTest P₀ P₁ α (extNPTest P₀ P₁ k γ) := by
    intro k γ ψ hγ h hψ hsize
    have e : ∀ μ : Measure X, μ ≪ P₀ + P₁ → testPower (extNPTest P₀ P₁ k γ) μ = testPower ψ μ :=
      fun μ hμ ↦ by
        rw [testPower_def, testPower_def]
        exact integral_congr_ae (hμ.ae_le h)
    have hr : IsRandomizedTest (extNPTest P₀ P₁ k γ) := by
      have m0 := (Measure.measurable_rnDeriv P₀ (P₀ + P₁)).const_mul k
      have m1 := Measure.measurable_rnDeriv P₁ (P₀ + P₁)
      refine isRandomizedTest_iff.2 ⟨Measurable.ite (measurableSet_lt m0 m1) measurable_const
        (Measurable.ite (measurableSet_eq_fun m0 m1) measurable_const measurable_const),
        fun x ↦ ?_⟩
      unfold extNPTest
      split_ifs
      · exact right_mem_Icc.2 zero_le_one
      · exact hγ
      · exact left_mem_Icc.2 zero_le_one
    have h0 := e P₀ (ac_left P₀ P₁)
    obtain ⟨-, -, hbest⟩ := isMostPowerfulTest_iff.1 hψ
    refine ⟨h0.trans hsize, isMostPowerfulTest_iff.2 ⟨hr, (h0.trans hsize).le, fun φ hφ hle ↦ ?_⟩⟩
    rw [e P₁ (ac_right P₀ P₁)]
    exact hbest φ hφ hle
  suffices h : ∃ (k : ℝ≥0∞) (γ : ℝ), γ ∈ Icc (0 : ℝ) 1 ∧
      testPower (extNPTest P₀ P₁ k γ) P₀ = α ∧
      IsMostPowerfulTest P₀ P₁ α (extNPTest P₀ P₁ k γ) by
    obtain ⟨k, γ, hγ, hs, hm⟩ := h
    exact ⟨k, γ, hγ, hs, hm, fun φ hφ ↦ ae_eq_of_isMostPowerfulTest P₀ P₁ hγ (by rwa [hs])⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rcases hα.1.eq_or_lt with rfl | h0
  · exact ⟨∞, 0, h01, key ∞ 0 _ h01 (extNPTest_top_ae_eq P₀ P₁ 0)
      (isMostPowerfulTest_npSingularTest P₀ P₁) (testPower_npSingularTest_left P₀ P₁)⟩
  rcases hα.2.eq_or_lt with rfl | h1
  · exact ⟨0, 1, h11, key 0 1 _ h11 (extNPTest_ae_eq P₀ P₁ ENNReal.zero_ne_top 1)
      (by simpa using isMostPowerfulTest_npTest_zero_one P₀ P₁)
      (by simpa using testPower_npTest_zero_one P₀ P₁)⟩
  · have hk := npQuantileThreshold_nonneg P₀ P₁ ⟨h0, h1⟩
    have hγ := npQuantileWeight_mem_Icc P₀ P₁ ⟨h0, h1⟩
    refine ⟨ENNReal.ofReal (npQuantileThreshold P₀ P₁ α), npQuantileWeight P₀ P₁ α, hγ,
      key _ _ _ hγ (extNPTest_ae_eq P₀ P₁ ENNReal.ofReal_ne_top _) ?_ ?_⟩
    · rw [ENNReal.toReal_ofReal hk]
      exact isMostPowerfulTest_npTest_npQuantile P₀ P₁ ⟨h0, h1⟩
    · rw [ENNReal.toReal_ofReal hk]
      exact testPower_npTest_npQuantile_eq P₀ P₁ ⟨h0, h1⟩

end ProbabilityTheory

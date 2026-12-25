module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos R. B. Azevedo, "Minimal Oversight:
   Uncertainty-Aware Governance for Delegated AI Systems", arXiv:2606.15563 (v1),
   https://arxiv.org/abs/2606.15563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Moments.Tilted

/-!
# Minimum Sufficient Oversight Principle and Water-Filling Allocation

Formalizes the Fisher information geometry and variational optimization of governed delegation
in `arXiv:2606.15563v1` (Section 1, *The Minimum Sufficient Oversight Principle* and
*The Euler--Lagrange Solution*):

- **Bernoulli Fisher metric, canonical Fisher information, and pullback**:
  `bernoulliFisherMetric`, `bernoulliFisherVolume`, `pullbackFisherMetric`, and
  `bernoulliTiltFamily` linking both directly to `InformationTheory.fisherInfo`.
- **Monotone governance ceiling**: `governanceCeiling` ($G(\sigma_{\mathrm{raw}})$), monotonicity,
  and feasibility under $\alpha^* \le \alpha_{\max}$.
- **Water-filling allocation and unimodal peak**: `waterFillingWeight`, `waterFillingAlloc`, and the
  global maximum of $\sigma \sqrt{\sigma(1 - \sigma)}$ on $[0, 1]$ at $\sigma = 3/4$.
- **Global KKT optimality and multiplier existence**: `waterFillingAlloc_isGlobalMin_sum`,
  `waterFillingAlloc_isGlobalMin_integral` (over finite measure spaces),
  `exists_waterFillingMultiplier_sum`, `exists_waterFillingMultiplier_integral`,
  `exists_waterFillingMultiplier_integral_of_bound` (via Dominated Convergence and the Intermediate
  Value Theorem), and uniform-competence degeneracy `waterFillingAlloc_uniform_eq`.
- **Endogenous scope and cherry-picking**: restriction identities
  `endogenousScopeBurden_eq_finGovernanceBurden` and
  `endogenousScopeDelivered_eq_finDeliveredQuality`, cherry-picking feasibility/burden theorems
  `endogenousScope_subset_feasible`, `endogenousScope_cherryPicking_feasible_while_full_infeasible`,
  `endogenousScope_cherryPicking_strict_lt`, and coverage-constraint theorems
  `endogenousScope_singleCell_fails_coverage`, `endogenousScope_coverage_infeasible_of_weak_node`,
  and `endogenousScope_coverage_raises_burden_of_weak_node`.

## Main declarations

- `Papers.arxiv_2606_15563.bernoulliFisherMetric`, `bernoulliFisherVolume`,
  `pullbackFisherMetric`, `bernoulliTiltFamily`, `fisherInfo_bernoulliTiltFamily_eq`,
  `fisherInfo_bernoulliTiltFamily_comp_eq`, `governanceCeiling`, `waterFillingWeight`,
  `waterFillingWeight_le_three_quarters`, `waterFillingAlloc`.
- `Papers.arxiv_2606_15563.finGovernanceBurden`, `finDeliveredQuality`,
  `msoGovernanceBurden`, `msoDeliveredQuality`, `endogenousScopeBurden`,
  `endogenousScopeDelivered`.
- `Papers.arxiv_2606_15563.waterFillingAlloc_pointwise_lagrangian_bound`,
  `waterFillingAlloc_isGlobalMin_sum`, `waterFillingAlloc_isGlobalMin_integral`,
  `exists_waterFillingMultiplier_sum`, `exists_waterFillingMultiplier_integral`,
  `exists_waterFillingMultiplier_integral_of_bound`, `waterFillingAlloc_uniform_eq`.
- `Papers.arxiv_2606_15563.endogenousScopeBurden_eq_finGovernanceBurden`,
  `endogenousScopeDelivered_eq_finDeliveredQuality`, `endogenousScope_subset_feasible`,
  `endogenousScope_cherryPicking_feasible_while_full_infeasible`,
  `endogenousScope_cherryPicking_strict_lt`, `endogenousScope_singleCell_fails_coverage`,
  `endogenousScope_coverage_infeasible_of_weak_node`,
  `endogenousScope_coverage_raises_burden_of_weak_node`.

## Source correspondence

In `paper_complete.tex` (`arXiv:2606.15563v1`):
- Eq. (1) (lines 239–243): `governanceCeiling`, `governanceCeiling_mono`,
  `waterFillingAlloc_governanceCeiling_mem_Icc`, `waterFillingAlloc_isGlobalMin_sum_governance`.
- Eq. (2) (lines 255–262): `msoGovernanceBurden`, `msoDeliveredQuality`,
  `finGovernanceBurden`, `finDeliveredQuality`.
- Lines 284–298 (endogenous scope and cherry-picking): `endogenousScopeBurden`,
  `endogenousScopeDelivered`, and `endogenousScope*` theorems.
- Eq. (3) (lines 303–310): `bernoulliFisherMetric`, `bernoulliFisherVolume`,
  `pullbackFisherMetric`, `pullbackFisherMetric_eq`, `bernoulliTiltFamily`,
  `fisherInfo_bernoulliTiltFamily_eq`, `fisherInfo_bernoulliTiltFamily_comp_eq`.
- Eq. (8) (lines 480–505): `waterFillingWeight`,
  `waterFillingWeight_le_three_quarters`, `waterFillingAlloc`,
  `waterFillingAlloc_isGlobalMin_*`, `exists_waterFillingMultiplier_*`.
- Lines 550–554 (uniform-competence degeneracy): `waterFillingAlloc_uniform_eq`.
-/

public section

noncomputable section

open scoped BigOperators
open MeasureTheory Set Filter

namespace Papers.arxiv_2606_15563

/-! ### Bernoulli Fisher information metric and volume element -/

/-- Bernoulli Fisher information metric $g(\sigma) = 1 / (\sigma(1 - \sigma))$. -/
def bernoulliFisherMetric (σ : ℝ) : ℝ :=
  1 / (σ * (1 - σ))

/-- Definitional unfolding of `bernoulliFisherMetric`. -/
lemma bernoulliFisherMetric_def (σ : ℝ) :
    bernoulliFisherMetric σ = 1 / (σ * (1 - σ)) := by rfl

/-- Fisher information volume element $\sqrt{g(\sigma)} = 1 / \sqrt{\sigma(1 - \sigma)}$. -/
def bernoulliFisherVolume (σ : ℝ) : ℝ :=
  1 / Real.sqrt (σ * (1 - σ))

/-- Definitional unfolding of `bernoulliFisherVolume`. -/
lemma bernoulliFisherVolume_def (σ : ℝ) :
    bernoulliFisherVolume σ = 1 / Real.sqrt (σ * (1 - σ)) := by rfl

/-- Pullback Fisher metric $g_x = (\partial_x \sigma)^2 / (\sigma(1 - \sigma))$ along a
one-dimensional competence curve. -/
def pullbackFisherMetric (dσ σ : ℝ) : ℝ :=
  dσ ^ 2 / (σ * (1 - σ))

/-- Definitional unfolding of `pullbackFisherMetric`. -/
lemma pullbackFisherMetric_def (dσ σ : ℝ) :
    pullbackFisherMetric dσ σ = dσ ^ 2 / (σ * (1 - σ)) := by rfl

/-- Factorized expression $g_x = (\partial_x \sigma)^2 g(\sigma)$ for the pullback metric. -/
theorem pullbackFisherMetric_eq (dσ σ : ℝ) :
    pullbackFisherMetric dσ σ = dσ ^ 2 * bernoulliFisherMetric σ := by
  rw [pullbackFisherMetric_def, bernoulliFisherMetric_def, mul_one_div]

/-- For $\sigma \in (0, 1)$, the Fisher volume element $\sqrt{g(\sigma)}$ is strictly positive. -/
theorem bernoulliFisherVolume_pos {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    0 < bernoulliFisherVolume σ := by
  rw [bernoulliFisherVolume_def]
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos hσ0 (sub_pos.mpr hσ1)))

/-- Squaring `bernoulliFisherVolume σ` recovers `bernoulliFisherMetric σ` for
$\sigma \in (0, 1)$. -/
theorem bernoulliFisherVolume_sq {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    bernoulliFisherVolume σ ^ 2 = bernoulliFisherMetric σ := by
  rw [bernoulliFisherVolume_def, bernoulliFisherMetric_def, one_div_pow,
    Real.sq_sqrt (mul_pos hσ0 (sub_pos.mpr hσ1)).le]

/-- Canonical Bernoulli exponential family $\mu_\sigma$ on `Bool` parameterized by mean success
probability $\sigma \in (0, 1)$ via exponential tilting of counting measure with natural
parameter $\theta(\sigma) = \log(\sigma / (1 - \sigma))$. -/
def bernoulliTiltFamily (σ : ℝ) : Measure Bool :=
  (Measure.count : Measure Bool).tilted
    (Real.log (σ / (1 - σ)) * (fun b : Bool ↦ if b then (1 : ℝ) else 0) ·)

/-- Definitional unfolding of `bernoulliTiltFamily`. -/
lemma bernoulliTiltFamily_def (σ : ℝ) :
    bernoulliTiltFamily σ = (Measure.count : Measure Bool).tilted
      (Real.log (σ / (1 - σ)) * (fun b : Bool ↦ if b then (1 : ℝ) else 0) ·) := by rfl

private lemma integrableExpSet_boolCount :
    ProbabilityTheory.integrableExpSet (fun b : Bool ↦ if b then (1 : ℝ) else 0)
      (Measure.count : Measure Bool) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ Integrable.of_finite

/-- For any $\sigma \in \mathbb{R}$, `bernoulliTiltFamily σ` is a probability measure on `Bool`.
-/
theorem isProbabilityMeasure_bernoulliTiltFamily (σ : ℝ) :
    IsProbabilityMeasure (bernoulliTiltFamily σ) := by
  have hmem : Real.log (σ / (1 - σ)) ∈ interior (ProbabilityTheory.integrableExpSet
      (fun b : Bool ↦ if b then (1 : ℝ) else 0) (Measure.count : Measure Bool)) := by
    rw [integrableExpSet_boolCount, interior_univ]; trivial
  exact InformationTheory.isProbabilityMeasure_tilted_mul hmem

private lemma mgf_boolCount_eq (θ : ℝ) :
    ProbabilityTheory.mgf (fun b : Bool ↦ if b then (1 : ℝ) else 0)
      (Measure.count : Measure Bool) θ = Real.exp θ + 1 := by
  change ∫ b : Bool, Real.exp (θ * (if b then (1 : ℝ) else 0)) ∂Measure.count = _
  rw [integral_count, Fintype.sum_bool]
  simp

/-- For $\sigma \in (0, 1)$, `bernoulliTiltFamily σ` assigns mass $\sigma$ to `{true}`. -/
theorem bernoulliTiltFamily_apply_true {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    bernoulliTiltFamily σ {true} = ENNReal.ofReal σ := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hlog : Real.exp (Real.log (σ / (1 - σ))) = σ / (1 - σ) :=
    Real.exp_log (div_pos hσ0 h1σ)
  rw [bernoulliTiltFamily_def,
    ProbabilityTheory.tilted_mul_apply_eq_ofReal_integral_mgf' (MeasurableSet.singleton true),
    integral_singleton, count_real_singleton, mgf_boolCount_eq]
  congr 1
  simp only [↓reduceIte, mul_one, one_smul, hlog]
  field_simp [h1σ.ne']
  ring

/-- For $\sigma \in (0, 1)$, `bernoulliTiltFamily σ` assigns mass $1 - \sigma$ to `{false}`. -/
theorem bernoulliTiltFamily_apply_false {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    bernoulliTiltFamily σ {false} = ENNReal.ofReal (1 - σ) := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hlog : Real.exp (Real.log (σ / (1 - σ))) = σ / (1 - σ) :=
    Real.exp_log (div_pos hσ0 h1σ)
  rw [bernoulliTiltFamily_def,
    ProbabilityTheory.tilted_mul_apply_eq_ofReal_integral_mgf' (MeasurableSet.singleton false),
    integral_singleton, count_real_singleton, mgf_boolCount_eq]
  congr 1
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, Real.exp_zero, one_smul, hlog]
  field_simp [h1σ.ne']
  ring

private lemma hasDerivAt_logit {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    HasDerivAt (fun s : ℝ ↦ Real.log (s / (1 - s))) (1 / (σ * (1 - σ))) σ := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hden : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) σ :=
    (hasDerivAt_const σ (1 : ℝ)).sub (hasDerivAt_id' σ)
  have hquot : HasDerivAt (fun s : ℝ ↦ s / (1 - s))
      ((1 * (1 - σ) - σ * (0 - 1)) / (1 - σ) ^ 2) σ :=
    (hasDerivAt_id' σ).div hden h1σ.ne'
  refine (hquot.log (div_pos hσ0 h1σ).ne').congr_deriv ?_
  field_simp [hσ0.ne', h1σ.ne']
  ring

/-- For $\sigma \in (0, 1)$, the canonical `InformationTheory.fisherInfo` of `bernoulliTiltFamily`
equals `ENNReal.ofReal (bernoulliFisherMetric σ)`. -/
theorem fisherInfo_bernoulliTiltFamily_eq {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    InformationTheory.fisherInfo bernoulliTiltFamily σ =
      ENNReal.ofReal (bernoulliFisherMetric σ) := by
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hmem : Real.log (σ / (1 - σ)) ∈ interior (ProbabilityTheory.integrableExpSet X
      (Measure.count : Measure Bool)) := by
    rw [integrableExpSet_boolCount, interior_univ]; trivial
  have hScoreExp := InformationTheory.hasScoreAt_tilted_mul (μ := (Measure.count : Measure Bool))
    (X := X) hmem
  have hComp : InformationTheory.fisherInfo bernoulliTiltFamily σ =
      ENNReal.ofReal ((1 / (σ * (1 - σ))) ^ 2) *
        InformationTheory.fisherInfo (fun θ ↦ (Measure.count : Measure Bool).tilted (θ * X ·))
          (Real.log (σ / (1 - σ))) :=
    hScoreExp.fisherInfo_comp_hasDerivAt (φ := fun s ↦ Real.log (s / (1 - s)))
      (hasDerivAt_logit hσ0 hσ1)
  have hFin : InformationTheory.fisherInfo
      (fun θ ↦ (Measure.count : Measure Bool).tilted (θ * X ·)) (Real.log (σ / (1 - σ))) =
      ENNReal.ofReal (ProbabilityTheory.variance X (bernoulliTiltFamily σ)) :=
    InformationTheory.fisherInfo_tilted_mul_eq_ofReal_variance hmem
  have : IsProbabilityMeasure (bernoulliTiltFamily σ) :=
    isProbabilityMeasure_bernoulliTiltFamily σ
  have hmean : ∫ b, X b ∂(bernoulliTiltFamily σ) = σ := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [Measure.real_def, bernoulliTiltFamily_apply_true hσ0 hσ1,
      bernoulliTiltFamily_apply_false hσ0 hσ1, ENNReal.toReal_ofReal hσ0.le,
      ENNReal.toReal_ofReal (sub_pos.mpr hσ1).le, smul_eq_mul, X, ↓reduceIte,
      Bool.false_eq_true, mul_one, mul_zero, add_zero]
  have hvar : ProbabilityTheory.variance X (bernoulliTiltFamily σ) = σ * (1 - σ) := by
    rw [ProbabilityTheory.variance_eq_integral (Measurable.of_discrete).aemeasurable, hmean,
      integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [Measure.real_def, bernoulliTiltFamily_apply_true hσ0 hσ1,
      bernoulliTiltFamily_apply_false hσ0 hσ1, ENNReal.toReal_ofReal hσ0.le,
      ENNReal.toReal_ofReal (sub_pos.mpr hσ1).le, smul_eq_mul, X, ↓reduceIte,
      Bool.false_eq_true]
    ring
  rw [hComp, hFin, hvar, ← ENNReal.ofReal_mul (sq_nonneg _), bernoulliFisherMetric_def]
  congr 1
  field_simp [hσ0.ne', (sub_pos.mpr hσ1).ne']

/-- Pullback identity: along a differentiable competence curve $t \mapsto \sigma(t)$ taking
values in $(0, 1)$, `InformationTheory.fisherInfo` equals
`ENNReal.ofReal (pullbackFisherMetric (σ' x) (σ x))`. -/
theorem fisherInfo_bernoulliTiltFamily_comp_eq (σ_curve : ℝ → ℝ) {dσ x : ℝ}
    (hderiv : HasDerivAt σ_curve dσ x) (hσ0 : 0 < σ_curve x) (hσ1 : σ_curve x < 1) :
    InformationTheory.fisherInfo (fun t ↦ bernoulliTiltFamily (σ_curve t)) x =
      ENNReal.ofReal (pullbackFisherMetric dσ (σ_curve x)) := by
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hmem : Real.log (σ_curve x / (1 - σ_curve x)) ∈ interior
      (ProbabilityTheory.integrableExpSet X (Measure.count : Measure Bool)) := by
    rw [integrableExpSet_boolCount, interior_univ]; trivial
  have hScoreBase := (InformationTheory.hasScoreAt_tilted_mul (μ := (Measure.count : Measure Bool))
    (X := X) hmem).comp_hasDerivAt (φ := fun s ↦ Real.log (s / (1 - s)))
    (hasDerivAt_logit hσ0 hσ1)
  have hComp := hScoreBase.fisherInfo_comp_hasDerivAt (P := bernoulliTiltFamily) (φ := σ_curve)
    hderiv
  rw [hComp, fisherInfo_bernoulliTiltFamily_eq hσ0 hσ1, ← ENNReal.ofReal_mul (sq_nonneg _),
    pullbackFisherMetric_eq]

/-! ### Water-filling weight and peak at competence 3/4 -/

/-- Uncapped water-filling weight $w(\sigma) = \sigma \sqrt{\sigma(1 - \sigma)}$ arising from
$\sigma / (2\sqrt{g(\sigma)})$. -/
def waterFillingWeight (σ : ℝ) : ℝ :=
  σ * Real.sqrt (σ * (1 - σ))

/-- Definitional unfolding of `waterFillingWeight`. -/
lemma waterFillingWeight_def (σ : ℝ) :
    waterFillingWeight σ = σ * Real.sqrt (σ * (1 - σ)) := by rfl

/-- For $\sigma \in (0, 1)$, $\sigma / (2 \sqrt{g(\sigma)}) = \frac{1}{2} w(\sigma)$. -/
theorem div_two_mul_bernoulliFisherVolume_eq {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    σ / (2 * bernoulliFisherVolume σ) = (1 / 2) * waterFillingWeight σ := by
  rw [bernoulliFisherVolume_def, waterFillingWeight_def]
  have hsq : Real.sqrt (σ * (1 - σ)) ^ 2 = σ * (1 - σ) :=
    Real.sq_sqrt (mul_pos hσ0 (sub_pos.mpr hσ1)).le
  field_simp

/-- Nonnegativity of `waterFillingWeight` for $\sigma \ge 0$. -/
theorem waterFillingWeight_nonneg {σ : ℝ} (hσ0 : 0 ≤ σ) :
    0 ≤ waterFillingWeight σ :=
  mul_nonneg hσ0 (Real.sqrt_nonneg _)

/-- Strict positivity of `waterFillingWeight` on $(0, 1)$. -/
theorem waterFillingWeight_pos {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    0 < waterFillingWeight σ :=
  mul_pos hσ0 (Real.sqrt_pos.mpr (mul_pos hσ0 (sub_pos.mpr hσ1)))

/-- Exact value of `waterFillingWeight` at $\sigma = 3/4$:
$w(3/4) = 3\sqrt{3}/16$. -/
theorem waterFillingWeight_three_quarters :
    waterFillingWeight (3 / 4) = 3 * Real.sqrt 3 / 16 := by
  rw [waterFillingWeight_def]
  have harg : (3 / 4 : ℝ) * (1 - 3 / 4) = 3 / (4 : ℝ) ^ 2 := by norm_num
  rw [harg, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- On $[0, 1]$, `waterFillingWeight σ` attains its global maximum at $\sigma = 3/4$, with
strict inequality for every $\sigma \ne 3/4$. -/
theorem waterFillingWeight_le_three_quarters {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    waterFillingWeight σ ≤ waterFillingWeight (3 / 4) ∧
      (waterFillingWeight σ = waterFillingWeight (3 / 4) ↔ σ = 3 / 4) := by
  have hpoly : 256 * (σ ^ 3 * (1 - σ)) + (4 * σ - 3) ^ 2 * (16 * σ ^ 2 + 8 * σ + 3) = 27 := by
    ring
  have hq_pos : 0 < 16 * σ ^ 2 + 8 * σ + 3 := by nlinarith
  have hbound : σ ^ 3 * (1 - σ) ≤ (3 / 4 : ℝ) ^ 3 * (1 - 3 / 4) := by
    nlinarith [mul_nonneg (sq_nonneg (4 * σ - 3)) hq_pos.le]
  have hlhs_sq : waterFillingWeight σ ^ 2 = σ ^ 3 * (1 - σ) := by
    rw [waterFillingWeight_def, mul_pow, Real.sq_sqrt (mul_nonneg hσ0 (sub_nonneg.mpr hσ1))]
    ring
  have hrhs_sq : waterFillingWeight (3 / 4) ^ 2 = (3 / 4 : ℝ) ^ 3 * (1 - 3 / 4) := by
    rw [waterFillingWeight_def, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hle : waterFillingWeight σ ≤ waterFillingWeight (3 / 4) := by
    nlinarith [waterFillingWeight_nonneg hσ0,
      waterFillingWeight_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  refine ⟨hle, ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩⟩
  have hsq_eq : σ ^ 3 * (1 - σ) = (3 / 4 : ℝ) ^ 3 * (1 - 3 / 4) := by
    rw [← hlhs_sq, ← hrhs_sq, heq]
  have hzero : (4 * σ - 3) ^ 2 * (16 * σ ^ 2 + 8 * σ + 3) = 0 := by linarith
  rcases mul_eq_zero.mp hzero with hsq0 | hq0
  · linarith [sq_eq_zero_iff.mp hsq0]
  · linarith

/-! ### MSO variational functionals and water-filling allocation -/

/-- Euler--Lagrange water-filling governed-delegation allocation
$\alpha^*(x) = \min(\alpha_{\max}(x),
\frac{\lambda}{2} \sigma(x) \sqrt{\sigma(x)(1 - \sigma(x))})$. -/
def waterFillingAlloc (α_max lam σ : ℝ) : ℝ :=
  min α_max ((lam / 2) * waterFillingWeight σ)

/-- Definitional unfolding of `waterFillingAlloc`. -/
lemma waterFillingAlloc_def (α_max lam σ : ℝ) :
    waterFillingAlloc α_max lam σ = min α_max ((lam / 2) * waterFillingWeight σ) := by rfl

/-- If $0 \le \alpha_{\max}$, $0 \le \lambda$, and $0 \le \sigma$, then
$0 \le \mathrm{waterFillingAlloc}(\alpha_{\max}, \lambda, \sigma) \le \alpha_{\max}$. -/
theorem waterFillingAlloc_mem_Icc {α_max lam σ : ℝ} (hmax : 0 ≤ α_max) (hlam : 0 ≤ lam)
    (hσ0 : 0 ≤ σ) :
    waterFillingAlloc α_max lam σ ∈ Icc 0 α_max := by
  rw [waterFillingAlloc_def, mem_Icc]
  refine ⟨le_min hmax (mul_nonneg (div_nonneg hlam (by norm_num)) (waterFillingWeight_nonneg hσ0)),
    min_le_left _ _⟩

/-- Monotone baseline trust-policy governance ceiling
$\alpha_{\max}(\sigma_{\mathrm{raw}}) = G(\sigma_{\mathrm{raw}})$ from Eq. (1). -/
def governanceCeiling (G : ℝ → ℝ) (σ_raw : ℝ) : ℝ := G σ_raw

/-- Definitional unfolding of `governanceCeiling`. -/
lemma governanceCeiling_def (G : ℝ → ℝ) (σ_raw : ℝ) :
    governanceCeiling G σ_raw = G σ_raw := by rfl

/-- Monotonicity of `governanceCeiling` for any nondecreasing baseline trust policy $G$ on
$[0, 1]$. -/
theorem governanceCeiling_mono {G : ℝ → ℝ} (hG : MonotoneOn G (Icc 0 1)) {σ₁ σ₂ : ℝ}
    (h₁ : σ₁ ∈ Icc (0 : ℝ) 1) (h₂ : σ₂ ∈ Icc (0 : ℝ) 1) (hσ : σ₁ ≤ σ₂) :
    governanceCeiling G σ₁ ≤ governanceCeiling G σ₂ :=
  hG h₁ h₂ hσ

/-- Under a `[0, 1]`-valued trust policy $G$, the water-filling allocation beneath
`governanceCeiling G σ` lies in `[0, governanceCeiling G σ]` and `[0, 1]`. -/
theorem waterFillingAlloc_governanceCeiling_mem_Icc {G : ℝ → ℝ}
    (hG : MapsTo G (Icc 0 1) (Icc 0 1)) {lam σ : ℝ} (hlam : 0 ≤ lam)
    (hσ : σ ∈ Icc (0 : ℝ) 1) :
    waterFillingAlloc (governanceCeiling G σ) lam σ ∈ Icc 0 (governanceCeiling G σ) ∧
      waterFillingAlloc (governanceCeiling G σ) lam σ ∈ Icc (0 : ℝ) 1 := by
  have hGσ : governanceCeiling G σ ∈ Icc (0 : ℝ) 1 := hG hσ
  have hmem := waterFillingAlloc_mem_Icc hGσ.1 hlam hσ.1
  exact ⟨hmem, ⟨hmem.1, hmem.2.trans hGσ.2⟩⟩

/-- Quadratic Fisher-weighted governance burden over a finite weighted scope $(s, w)$. -/
def finGovernanceBurden {ι : Type*} (s : Finset ι) (w σ α : ι → ℝ) : ℝ :=
  ∑ x ∈ s, w x * (α x ^ 2 * bernoulliFisherVolume (σ x))

/-- Definitional unfolding of `finGovernanceBurden`. -/
lemma finGovernanceBurden_def {ι : Type*} (s : Finset ι) (w σ α : ι → ℝ) :
    finGovernanceBurden s w σ α = ∑ x ∈ s, w x * (α x ^ 2 * bernoulliFisherVolume (σ x)) := by rfl

/-- Delivered quality integral over a finite weighted scope $(s, w)$. -/
def finDeliveredQuality {ι : Type*} (s : Finset ι) (w σ α : ι → ℝ) : ℝ :=
  ∑ x ∈ s, w x * (α x * σ x)

/-- Definitional unfolding of `finDeliveredQuality`. -/
lemma finDeliveredQuality_def {ι : Type*} (s : Finset ι) (w σ α : ι → ℝ) :
    finDeliveredQuality s w σ α = ∑ x ∈ s, w x * (α x * σ x) := by rfl

/-- Quadratic Fisher-weighted governance burden $\int_S \alpha(x)^2 \sqrt{g(\sigma(x))} \, d\mu(x)$
on a general measure space $(S, \mu)$. -/
def msoGovernanceBurden {S : Type*} [MeasurableSpace S] (μ : Measure S) (σ α : S → ℝ) : ℝ :=
  ∫ x, α x ^ 2 * bernoulliFisherVolume (σ x) ∂μ

/-- Definitional unfolding of `msoGovernanceBurden`. -/
lemma msoGovernanceBurden_def {S : Type*} [MeasurableSpace S] (μ : Measure S) (σ α : S → ℝ) :
    msoGovernanceBurden μ σ α = ∫ x, α x ^ 2 * bernoulliFisherVolume (σ x) ∂μ := by rfl

/-- Delivered quality functional $\int_S \alpha(x) \sigma(x) \, d\mu(x)$ on a measure space
$(S, \mu)$. -/
def msoDeliveredQuality {S : Type*} [MeasurableSpace S] (μ : Measure S) (σ α : S → ℝ) : ℝ :=
  ∫ x, α x * σ x ∂μ

/-- Definitional unfolding of `msoDeliveredQuality`. -/
lemma msoDeliveredQuality_def {S : Type*} [MeasurableSpace S] (μ : Measure S) (σ α : S → ℝ) :
    msoDeliveredQuality μ σ α = ∫ x, α x * σ x ∂μ := by rfl

/-- Endogenous-scope governance burden $\sum_{x \in s} w(x) d(x) \alpha(x)^2 \sqrt{g(\sigma(x))}$
for scope indicator $d : \iota \to \{0, 1\}$. -/
def endogenousScopeBurden {ι : Type*} (s : Finset ι) (w σ α : ι → ℝ) (d : ι → Bool) : ℝ :=
  ∑ x ∈ s, if d x then w x * (α x ^ 2 * bernoulliFisherVolume (σ x)) else 0

/-- Definitional unfolding of `endogenousScopeBurden`. -/
lemma endogenousScopeBurden_def {ι : Type*} (s : Finset ι) (w σ α : ι → ℝ) (d : ι → Bool) :
    endogenousScopeBurden s w σ α d =
      ∑ x ∈ s, if d x then w x * (α x ^ 2 * bernoulliFisherVolume (σ x)) else 0 := by rfl

/-- Endogenous-scope delivered quality $\sum_{x \in s} w(x) d(x) \alpha(x) \sigma(x)$. -/
def endogenousScopeDelivered {ι : Type*} (s : Finset ι) (w σ α : ι → ℝ) (d : ι → Bool) : ℝ :=
  ∑ x ∈ s, if d x then w x * (α x * σ x) else 0

/-- Definitional unfolding of `endogenousScopeDelivered`. -/
lemma endogenousScopeDelivered_def {ι : Type*} (s : Finset ι) (w σ α : ι → ℝ) (d : ι → Bool) :
    endogenousScopeDelivered s w σ α d =
      ∑ x ∈ s, if d x then w x * (α x * σ x) else 0 := by rfl

/-! ### Global KKT optimality of the water-filling solution -/

/-- Pointwise Lagrangian lower bound: for $\sigma \in (0, 1)$, $\lambda \ge 0$, and any
$\alpha \le \alpha_{\max}$,
\[
  \sqrt{g(\sigma)}\,\alpha^2 - \sqrt{g(\sigma)}\,(\alpha^*)^2
  \ge \lambda \sigma (\alpha - \alpha^*).
\] -/
theorem waterFillingAlloc_pointwise_lagrangian_bound {α_max lam σ α : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hα : α ≤ α_max) :
    bernoulliFisherVolume σ * α ^ 2 -
      bernoulliFisherVolume σ * waterFillingAlloc α_max lam σ ^ 2 ≥
      lam * σ * (α - waterFillingAlloc α_max lam σ) := by
  set a := bernoulliFisherVolume σ
  set αs := waterFillingAlloc α_max lam σ
  have ha_pos : 0 < a := bernoulliFisherVolume_pos hσ0 hσ1
  have hquad : a * α ^ 2 - a * αs ^ 2 =
      a * (α - αs) ^ 2 + (2 * a * αs - lam * σ) * (α - αs) + lam * σ * (α - αs) := by ring
  have hcomp : 0 ≤ (2 * a * αs - lam * σ) * (α - αs) := by
    have hmul_eq : 2 * a * ((lam / 2) * waterFillingWeight σ) = lam * σ := by
      dsimp [a]; rw [bernoulliFisherVolume_def, waterFillingWeight_def]
      have hs0 : Real.sqrt (σ * (1 - σ)) ≠ 0 :=
        (Real.sqrt_pos.2 (mul_pos hσ0 (sub_pos.mpr hσ1))).ne'
      field_simp
    rcases le_total ((lam / 2) * waterFillingWeight σ) α_max with hle | hgt
    · have hαs_eq : αs = (lam / 2) * waterFillingWeight σ := min_eq_right hle
      rw [hαs_eq, hmul_eq, sub_self, zero_mul]
    · have hαs_eq : αs = α_max := min_eq_left hgt
      have h1 : 2 * a * αs - lam * σ ≤ 0 := by rw [hαs_eq, ← hmul_eq]; nlinarith
      exact mul_nonneg_of_nonpos_of_nonpos h1 (sub_nonpos.mpr (hαs_eq ▸ hα))
  nlinarith [mul_nonneg ha_pos.le (sq_nonneg (α - αs))]

/-- **Global optimality of water-filling (finite weighted scope)**: if $\sigma(x) \in (0, 1)$
and $w(x) \ge 0$ on $s$, $\lambda \ge 0$, and $\alpha^*(x) =
\mathrm{waterFillingAlloc}(\alpha_{\max}(x), \lambda, \sigma(x))$ satisfies the delivery
constraint $\sum_{x \in s} w(x) \alpha^*(x) \sigma(x) = p_{\min} \sum_{x \in s} w(x)$, then
$\alpha^*$ minimizes `finGovernanceBurden` among all $\alpha$ with $\alpha(x) \le \alpha_{\max}(x)$
and $\sum_{x \in s} w(x) \alpha(x) \sigma(x) \ge p_{\min} \sum_{x \in s} w(x)$. -/
theorem waterFillingAlloc_isGlobalMin_sum {ι : Type*} (s : Finset ι) (w σ α_max α : ι → ℝ)
    {lam p_min : ℝ} (hlam : 0 ≤ lam) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hσ : ∀ x ∈ s, σ x ∈ Ioo (0 : ℝ) 1) (hα_max : ∀ x ∈ s, α x ≤ α_max x)
    (htight : finDeliveredQuality s w σ (fun x ↦ waterFillingAlloc (α_max x) lam (σ x)) =
      p_min * ∑ x ∈ s, w x)
    (hfeas : p_min * ∑ x ∈ s, w x ≤ finDeliveredQuality s w σ α) :
    finGovernanceBurden s w σ (fun x ↦ waterFillingAlloc (α_max x) lam (σ x)) ≤
      finGovernanceBurden s w σ α := by
  have hsum_pt :
      ∑ x ∈ s, w x * (lam * σ x * (α x - waterFillingAlloc (α_max x) lam (σ x))) ≤
        ∑ x ∈ s, w x * (bernoulliFisherVolume (σ x) * α x ^ 2 -
          bernoulliFisherVolume (σ x) * waterFillingAlloc (α_max x) lam (σ x) ^ 2) :=
    Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
      (waterFillingAlloc_pointwise_lagrangian_bound (hσ x hx).1 (hσ x hx).2 (hα_max x hx))
      (hw x hx)
  have hlhs_eq :
      ∑ x ∈ s, w x * (lam * σ x * (α x - waterFillingAlloc (α_max x) lam (σ x))) =
        lam * (finDeliveredQuality s w σ α -
          finDeliveredQuality s w σ (fun x ↦ waterFillingAlloc (α_max x) lam (σ x))) := by
    rw [finDeliveredQuality_def, finDeliveredQuality_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hrhs_eq :
      ∑ x ∈ s, w x * (bernoulliFisherVolume (σ x) * α x ^ 2 -
        bernoulliFisherVolume (σ x) * waterFillingAlloc (α_max x) lam (σ x) ^ 2) =
        finGovernanceBurden s w σ α -
          finGovernanceBurden s w σ (fun x ↦ waterFillingAlloc (α_max x) lam (σ x)) := by
    rw [finGovernanceBurden_def, finGovernanceBurden_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  linarith [mul_nonneg hlam (sub_nonneg.mpr (htight ▸ hfeas))]

/-- **Global KKT optimality beneath a trust-policy ceiling**: instantiates
`waterFillingAlloc_isGlobalMin_sum` with the monotone baseline ceiling
$\alpha_{\max}(x) = G(\sigma(x))$. -/
theorem waterFillingAlloc_isGlobalMin_sum_governance {ι : Type*} (s : Finset ι)
    (w σ α : ι → ℝ) (G : ℝ → ℝ) {lam p_min : ℝ} (hlam : 0 ≤ lam) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hσ : ∀ x ∈ s, σ x ∈ Ioo (0 : ℝ) 1)
    (hα_max : ∀ x ∈ s, α x ≤ governanceCeiling G (σ x))
    (htight : finDeliveredQuality s w σ
      (fun x ↦ waterFillingAlloc (governanceCeiling G (σ x)) lam (σ x)) =
      p_min * ∑ x ∈ s, w x)
    (hfeas : p_min * ∑ x ∈ s, w x ≤ finDeliveredQuality s w σ α) :
    finGovernanceBurden s w σ
        (fun x ↦ waterFillingAlloc (governanceCeiling G (σ x)) lam (σ x)) ≤
      finGovernanceBurden s w σ α :=
  waterFillingAlloc_isGlobalMin_sum s w σ (fun x ↦ governanceCeiling G (σ x)) α hlam hw hσ
    hα_max htight hfeas

/-- **Global optimality of water-filling (finite measure space)**: on a finite measure space
$(S, \mu)$ with $\sigma(x) \in (0, 1)$, if $\alpha^*(x) = \mathrm{waterFillingAlloc}(
\alpha_{\max}(x), \lambda, \sigma(x))$ ($\lambda \ge 0$) attains the delivery constraint
$\int \alpha^* \sigma \, d\mu = p_{\min} \mu_{\mathrm{real}}(S)$, then $\alpha^*$ minimizes
`msoGovernanceBurden` among integrable $\alpha$ with $\alpha(x) \le \alpha_{\max}(x)$ and
$\int \alpha \sigma \, d\mu \ge p_{\min} \mu_{\mathrm{real}}(S)$. -/
theorem waterFillingAlloc_isGlobalMin_integral {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsFiniteMeasure μ] (σ α_max α : S → ℝ) {lam p_min : ℝ} (hlam : 0 ≤ lam)
    (hσ : ∀ x, σ x ∈ Ioo (0 : ℝ) 1) (hα_max : ∀ x, α x ≤ α_max x)
    (hint_b : Integrable (fun x ↦ α x ^ 2 * bernoulliFisherVolume (σ x)) μ)
    (hint_bs : Integrable (fun x ↦
      waterFillingAlloc (α_max x) lam (σ x) ^ 2 * bernoulliFisherVolume (σ x)) μ)
    (hint_q : Integrable (fun x ↦ α x * σ x) μ)
    (hint_qs : Integrable (fun x ↦ waterFillingAlloc (α_max x) lam (σ x) * σ x) μ)
    (htight : msoDeliveredQuality μ σ (fun x ↦ waterFillingAlloc (α_max x) lam (σ x)) =
      p_min * μ.real univ)
    (hfeas : p_min * μ.real univ ≤ msoDeliveredQuality μ σ α) :
    msoGovernanceBurden μ σ (fun x ↦ waterFillingAlloc (α_max x) lam (σ x)) ≤
      msoGovernanceBurden μ σ α := by
  have _hμ_fin : μ univ < ⊤ := measure_lt_top μ univ
  have hpt : ∀ x, lam * σ x * (α x - waterFillingAlloc (α_max x) lam (σ x)) ≤
      α x ^ 2 * bernoulliFisherVolume (σ x) -
        waterFillingAlloc (α_max x) lam (σ x) ^ 2 * bernoulliFisherVolume (σ x) := fun x ↦ by
    have h := waterFillingAlloc_pointwise_lagrangian_bound (lam := lam) (hσ x).1 (hσ x).2
      (hα_max x)
    linarith [mul_comm (bernoulliFisherVolume (σ x)) (α x ^ 2),
      mul_comm (bernoulliFisherVolume (σ x)) (waterFillingAlloc (α_max x) lam (σ x) ^ 2)]
  have hrew : (fun x ↦ lam * σ x * (α x - waterFillingAlloc (α_max x) lam (σ x))) =
      (fun x ↦ lam * (α x * σ x - waterFillingAlloc (α_max x) lam (σ x) * σ x)) := by
    ext x; ring
  have hint_lhs : Integrable
      (fun x ↦ lam * σ x * (α x - waterFillingAlloc (α_max x) lam (σ x))) μ := by
    rw [hrew]; exact (hint_q.sub hint_qs).const_mul lam
  have hint_mono := integral_mono hint_lhs (hint_b.sub hint_bs) hpt
  have hlhs_int : (∫ x, lam * σ x * (α x - waterFillingAlloc (α_max x) lam (σ x)) ∂μ) =
      lam * (msoDeliveredQuality μ σ α -
        msoDeliveredQuality μ σ (fun x ↦ waterFillingAlloc (α_max x) lam (σ x))) := by
    rw [hrew, integral_const_mul, integral_sub hint_q hint_qs, msoDeliveredQuality_def,
      msoDeliveredQuality_def]
  simp only [Pi.sub_apply] at hint_mono
  rw [hlhs_int, integral_sub hint_b hint_bs] at hint_mono
  rw [msoGovernanceBurden_def, msoGovernanceBurden_def]
  linarith [mul_nonneg hlam (sub_nonneg.mpr (htight ▸ hfeas))]

/-! ### Existence of the water-filling multiplier -/

/-- For any feasible quality target $0 \le T \le \sum_{x \in s} w(x) \alpha_{\max}(x) \sigma(x)$
with $\alpha_{\max}(x) \ge 0$ and $\sigma(x) \in (0, 1)$, there exists a water level
$\lambda \ge 0$ attaining $\sum_{x \in s} w(x) \mathrm{waterFillingAlloc}(\alpha_{\max}(x),
\lambda, \sigma(x)) \sigma(x) = T$. -/
theorem exists_waterFillingMultiplier_sum {ι : Type*} (s : Finset ι) (w σ α_max : ι → ℝ)
    {target : ℝ} (hmax : ∀ x ∈ s, 0 ≤ α_max x)
    (hσ : ∀ x ∈ s, σ x ∈ Ioo (0 : ℝ) 1) (ht0 : 0 ≤ target)
    (ht1 : target ≤ finDeliveredQuality s w σ α_max) :
    ∃ lam : ℝ, 0 ≤ lam ∧
      finDeliveredQuality s w σ (fun x ↦ waterFillingAlloc (α_max x) lam (σ x)) = target := by
  let Φ : ℝ → ℝ := fun lam ↦
    finDeliveredQuality s w σ (fun x ↦ waterFillingAlloc (α_max x) lam (σ x))
  have hΦ_cont : Continuous Φ := by
    simp only [Φ, finDeliveredQuality_def, waterFillingAlloc_def]; fun_prop
  have hΦ0 : Φ 0 = 0 := by
    simp only [Φ, finDeliveredQuality_def, waterFillingAlloc_def]
    exact Finset.sum_eq_zero fun x hx ↦ by simp [min_eq_right (hmax x hx)]
  by_cases hs : s.Nonempty
  · set M : ℝ := s.sup' hs (fun x ↦ α_max x / waterFillingWeight (σ x))
    have hM_nn : 0 ≤ M := by
      rcases hs with ⟨x₀, hx₀⟩
      exact le_trans (div_nonneg (hmax x₀ hx₀) (waterFillingWeight_nonneg (hσ x₀ hx₀).1.le))
        (Finset.le_sup' (fun x ↦ α_max x / waterFillingWeight (σ x)) hx₀)
    let L : ℝ := 2 * M + 1
    have hL_nn : 0 ≤ L := by dsimp [L]; linarith
    have hΦL : Φ L = finDeliveredQuality s w σ α_max := by
      simp only [Φ, finDeliveredQuality_def]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hw_pos := waterFillingWeight_pos (hσ x hx).1 (hσ x hx).2
      have hcap : α_max x ≤ (L / 2) * waterFillingWeight (σ x) :=
        ((div_le_iff₀ hw_pos).mp (Finset.le_sup' (fun y ↦ α_max y / waterFillingWeight (σ y)) hx)
          ).trans (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hw_pos.le)
      rw [waterFillingAlloc_def, min_eq_left hcap]
    have hivt := intermediate_value_Icc hL_nn hΦ_cont.continuousOn
    rw [hΦ0, hΦL] at hivt
    rcases hivt ⟨ht0, ht1⟩ with ⟨lam, hlam_mem, hlam_eq⟩
    exact ⟨lam, hlam_mem.1, hlam_eq⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
    simp only [finDeliveredQuality_def, Finset.sum_empty] at ht1 ⊢; exact ⟨0, le_rfl, by linarith⟩

private lemma aestronglyMeasurable_waterFillingDelivered {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (σ α_max : S → ℝ) (lam : ℝ)
    (hσ_meas : AEStronglyMeasurable σ μ) (hmax_meas : AEStronglyMeasurable α_max μ) :
    AEStronglyMeasurable (fun x ↦ waterFillingAlloc (α_max x) lam (σ x) * σ x) μ := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      min p.1 ((lam / 2) * (p.2 * Real.sqrt (p.2 * (1 - p.2)))) * p.2) := by fun_prop
  simpa only [waterFillingAlloc_def, waterFillingWeight_def] using
    hcont.comp_aestronglyMeasurable (hmax_meas.prodMk hσ_meas)

private lemma norm_waterFillingDelivered_le {S : Type*} (σ α_max : S → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (hmax : ∀ x, 0 ≤ α_max x) (hσ : ∀ x, σ x ∈ Ioo (0 : ℝ) 1) (x : S) :
    ‖waterFillingAlloc (α_max x) lam (σ x) * σ x‖ ≤ α_max x * σ x := by
  have hmem := waterFillingAlloc_mem_Icc (hmax x) hlam (hσ x).1.le
  rw [Real.norm_of_nonneg (mul_nonneg hmem.1 (hσ x).1.le)]
  exact mul_le_mul_of_nonneg_right hmem.2 (hσ x).1.le

/-- On a finite measure space $(S, \mu)$, the water-filling delivered quality
$\lambda \mapsto \int_S \alpha^*_\lambda(x) \sigma(x) \, d\mu(x)$ is continuous on $[0, \infty)$
whenever $\alpha_{\max} \sigma$ is integrable. -/
theorem continuousOn_msoDeliveredQuality_waterFillingAlloc {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (σ α_max : S → ℝ)
    (hmax : ∀ x, 0 ≤ α_max x) (hσ : ∀ x, σ x ∈ Ioo (0 : ℝ) 1)
    (hσ_meas : AEStronglyMeasurable σ μ) (hmax_meas : AEStronglyMeasurable α_max μ)
    (hint : Integrable (fun x ↦ α_max x * σ x) μ) :
    ContinuousOn
      (fun lam ↦ msoDeliveredQuality μ σ (fun x ↦ waterFillingAlloc (α_max x) lam (σ x)))
      (Ici 0) := by
  simp only [msoDeliveredQuality_def]
  refine continuousOn_of_dominated (bound := fun x ↦ α_max x * σ x)
    (fun lam _ ↦ aestronglyMeasurable_waterFillingDelivered μ σ α_max lam hσ_meas hmax_meas)
    (fun lam hlam ↦ ae_of_all μ (norm_waterFillingDelivered_le σ α_max hlam hmax hσ)) hint ?_
  refine ae_of_all μ fun x ↦ Continuous.continuousOn ?_
  simp only [waterFillingAlloc_def]; fun_prop

/-- As the multiplier $n \to \infty$, the delivered quality of `waterFillingAlloc` converges to
the ceiling `msoDeliveredQuality μ σ α_max` by Dominated Convergence. -/
theorem tendsto_msoDeliveredQuality_waterFillingAlloc_atTop {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (σ α_max : S → ℝ)
    (hmax : ∀ x, 0 ≤ α_max x) (hσ : ∀ x, σ x ∈ Ioo (0 : ℝ) 1)
    (hσ_meas : AEStronglyMeasurable σ μ) (hmax_meas : AEStronglyMeasurable α_max μ)
    (hint : Integrable (fun x ↦ α_max x * σ x) μ) :
    Tendsto
      (fun n : ℕ ↦ msoDeliveredQuality μ σ (fun x ↦ waterFillingAlloc (α_max x) n (σ x)))
      atTop (nhds (msoDeliveredQuality μ σ α_max)) := by
  simp only [msoDeliveredQuality_def]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ α_max x * σ x)
    (fun n ↦ aestronglyMeasurable_waterFillingDelivered μ σ α_max n hσ_meas hmax_meas) hint
    (fun n ↦ ae_of_all μ (norm_waterFillingDelivered_le σ α_max (Nat.cast_nonneg n) hmax hσ)) ?_
  refine ae_of_all μ fun x ↦ ?_
  have hw_pos := waterFillingWeight_pos (hσ x).1 (hσ x).2
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * α_max x / waterFillingWeight (σ x))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hcap : α_max x ≤ ((n : ℝ) / 2) * waterFillingWeight (σ x) := by
    linarith [(div_lt_iff₀ hw_pos).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))]
  rw [waterFillingAlloc_def, min_eq_left hcap]

/-- On a finite measure space $(S, \mu)$ with $\sigma(x) \in (0, 1)$, $\alpha_{\max}(x) \ge 0$,
and integrable $\alpha_{\max}\sigma$, any target $T \ge 0$ with
$T < \int_S \alpha_{\max}\sigma\,d\mu$ (or $T = 0$) is attained by some water level
$\lambda \ge 0$. -/
theorem exists_waterFillingMultiplier_integral {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsFiniteMeasure μ] (σ α_max : S → ℝ) {target : ℝ}
    (hmax : ∀ x, 0 ≤ α_max x) (hσ : ∀ x, σ x ∈ Ioo (0 : ℝ) 1)
    (hσ_meas : AEStronglyMeasurable σ μ) (hmax_meas : AEStronglyMeasurable α_max μ)
    (hint : Integrable (fun x ↦ α_max x * σ x) μ)
    (ht0 : 0 ≤ target) (ht1 : target < msoDeliveredQuality μ σ α_max ∨ target = 0) :
    ∃ lam : ℝ, 0 ≤ lam ∧
      msoDeliveredQuality μ σ (fun x ↦ waterFillingAlloc (α_max x) lam (σ x)) = target := by
  have _hμ_fin : μ univ < ⊤ := measure_lt_top μ univ
  have h0 : msoDeliveredQuality μ σ (fun x ↦ waterFillingAlloc (α_max x) 0 (σ x)) = 0 := by
    simp only [msoDeliveredQuality_def, waterFillingAlloc_def, zero_div, zero_mul]
    simp_rw [min_eq_right (hmax _), zero_mul]; exact integral_zero _ _
  rcases ht1 with hlt | rfl
  · obtain ⟨N, hN⟩ := ((tendsto_order.1 (tendsto_msoDeliveredQuality_waterFillingAlloc_atTop
      μ σ α_max hmax hσ hσ_meas hmax_meas hint)).1 target hlt).exists
    have hivt := intermediate_value_Icc (Nat.cast_nonneg N)
      ((continuousOn_msoDeliveredQuality_waterFillingAlloc μ σ α_max hmax hσ hσ_meas
        hmax_meas hint).mono Icc_subset_Ici_self)
    rw [h0] at hivt
    rcases hivt ⟨ht0, hN.le⟩ with ⟨lam, hlam_mem, hlam_eq⟩
    exact ⟨lam, hlam_mem.1, hlam_eq⟩
  · exact ⟨0, le_rfl, h0⟩

/-- If in addition $\alpha_{\max}(x) \le M \, w(\sigma(x))$ uniformly on $S$ for some
$M \in \mathbb{R}$, then every target $0 \le T \le \int_S \alpha_{\max}\sigma\,d\mu$ (including
the ceiling) is attained by some $\lambda \ge 0$. -/
theorem exists_waterFillingMultiplier_integral_of_bound {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] (σ α_max : S → ℝ) {target : ℝ}
    (hmax : ∀ x, 0 ≤ α_max x) (hσ : ∀ x, σ x ∈ Ioo (0 : ℝ) 1)
    (hσ_meas : AEStronglyMeasurable σ μ) (hmax_meas : AEStronglyMeasurable α_max μ)
    (hint : Integrable (fun x ↦ α_max x * σ x) μ)
    (hbound : ∃ M : ℝ, ∀ x, α_max x ≤ M * waterFillingWeight (σ x))
    (ht0 : 0 ≤ target) (ht1 : target ≤ msoDeliveredQuality μ σ α_max) :
    ∃ lam : ℝ, 0 ≤ lam ∧
      msoDeliveredQuality μ σ (fun x ↦ waterFillingAlloc (α_max x) lam (σ x)) = target := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · rcases hbound with ⟨M, hM⟩
    refine ⟨max 0 (2 * M), le_max_left _ _, ?_⟩
    simp only [msoDeliveredQuality_def]
    refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
    have hw_pos := waterFillingWeight_pos (hσ x).1 (hσ x).2
    have hcap : α_max x ≤ (max 0 (2 * M) / 2) * waterFillingWeight (σ x) :=
      (hM x).trans (mul_le_mul_of_nonneg_right (by linarith [le_max_right 0 (2 * M)]) hw_pos.le)
    dsimp only; rw [waterFillingAlloc_def, min_eq_left hcap]
  · exact exists_waterFillingMultiplier_integral μ σ α_max hmax hσ hσ_meas hmax_meas hint
      ht0 (Or.inl hlt)

/-- When competence $\sigma(x) = \sigma_c \in (0, 1)$ and cap $\alpha_{\max}(x) = \alpha_{\max}$
are uniform across a positively weighted scope, the water-filling solution degenerates to the
uniform allocation $\alpha^*(x) = p_{\min} / \sigma_c$. -/
theorem waterFillingAlloc_uniform_eq {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {σ_c α_max lam p_min : ℝ} (hσ0 : 0 < σ_c)
    (hw_sum : 0 < ∑ x ∈ s, w x)
    (htight : finDeliveredQuality s w (fun _ ↦ σ_c)
      (fun _ ↦ waterFillingAlloc α_max lam σ_c) = p_min * ∑ x ∈ s, w x) :
    waterFillingAlloc α_max lam σ_c = p_min / σ_c := by
  rw [finDeliveredQuality_def, ← Finset.sum_mul, mul_comm p_min] at htight
  have h1 : waterFillingAlloc α_max lam σ_c * σ_c = p_min :=
    mul_left_cancel₀ hw_sum.ne' htight
  exact (eq_div_iff hσ0.ne').mpr h1

/-! ### Endogenous scope and cherry-picking -/

/-- Restricting the MSO governance burden by a scope indicator $d : \iota \to \mathrm{Bool}$
agrees with `finGovernanceBurden` on the filtered active subset. -/
theorem endogenousScopeBurden_eq_finGovernanceBurden {ι : Type*} (s : Finset ι)
    (w σ α : ι → ℝ) (d : ι → Bool) :
    endogenousScopeBurden s w σ α d =
      finGovernanceBurden (s.filter fun x ↦ d x = true) w σ α := by
  rw [endogenousScopeBurden_def, finGovernanceBurden_def, Finset.sum_filter]

/-- Restricting the MSO delivered quality by a scope indicator $d : \iota \to \mathrm{Bool}$
agrees with `finDeliveredQuality` on the filtered active subset. -/
theorem endogenousScopeDelivered_eq_finDeliveredQuality {ι : Type*} (s : Finset ι)
    (w σ α : ι → ℝ) (d : ι → Bool) :
    endogenousScopeDelivered s w σ α d =
      finDeliveredQuality (s.filter fun x ↦ d x = true) w σ α := by
  rw [endogenousScopeDelivered_def, finDeliveredQuality_def, Finset.sum_filter]

/-- Any scope subset $d$ on which weights are nonnegative and $\alpha(x)\sigma(x) \ge p_{\min}$
satisfies the endogenous-scope delivery constraint. -/
theorem endogenousScope_subset_feasible {ι : Type*} (s : Finset ι) (w σ α : ι → ℝ)
    (d : ι → Bool) {p_min : ℝ} (hw : ∀ x ∈ s, d x = true → 0 ≤ w x)
    (hqual : ∀ x ∈ s, d x = true → p_min ≤ α x * σ x) :
    p_min * (∑ x ∈ s, if d x then w x else 0) ≤ endogenousScopeDelivered s w σ α d := by
  rw [endogenousScopeDelivered_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  cases hdx : d x
  · simp
  · simp only [↓reduceIte]
    linarith [mul_le_mul_of_nonneg_left (hqual x hx hdx) (hw x hx hdx)]

/-- **Cherry-picking feasibility despite full-scope infeasibility**: if some cell $x_0 \in s$
satisfies $\alpha_{\max}(x_0)\sigma(x_0) \ge p_{\min}$, selecting the singleton scope
$d(x) = \mathbf{1}_{x = x_0}$ is delivery-feasible even when no capped allocation can achieve
$p_{\min}$ over the full scope $s$. -/
theorem endogenousScope_cherryPicking_feasible_while_full_infeasible {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w σ α_max : ι → ℝ) {p_min : ℝ} {x₀ : ι}
    (hx₀ : x₀ ∈ s) (hw : ∀ x ∈ s, 0 ≤ w x) (hσ : ∀ x ∈ s, 0 ≤ σ x)
    (hhigh : p_min ≤ α_max x₀ * σ x₀)
    (hfull : finDeliveredQuality s w σ α_max < p_min * ∑ x ∈ s, w x) :
    p_min * (∑ x ∈ s, if decide (x = x₀) then w x else 0) ≤
        endogenousScopeDelivered s w σ α_max (fun x ↦ decide (x = x₀)) ∧
      ∀ α : ι → ℝ, (∀ x ∈ s, α x ≤ α_max x) →
        finDeliveredQuality s w σ α < p_min * ∑ x ∈ s, w x := by
  refine ⟨endogenousScope_subset_feasible s w σ α_max _ (fun x hx _ ↦ hw x hx)
      (fun x _ hx ↦ by rw [decide_eq_true_eq] at hx; subst hx; exact hhigh), fun α hα ↦ ?_⟩
  have hle : finDeliveredQuality s w σ α ≤ finDeliveredQuality s w σ α_max := by
    rw [finDeliveredQuality_def, finDeliveredQuality_def]
    refine Finset.sum_le_sum fun x hx ↦
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hα x hx) (hσ x hx)) (hw x hx)
  exact hle.trans_lt hfull

/-- **Strict burden reduction via cherry-picking**: if $x_0 \in s$ has weight $w(x_0) > 0$ and
Fisher efficiency $\sigma(x_0)^2 / \sqrt{g(\sigma(x_0))}$ dominating all nodes active under $d'$,
and $d'$ covers strictly more total weight than $w(x_0)$, then any allocation $\alpha'$
delivery-feasible under $d'$ incurs strictly greater governance burden than the singleton
cherry-pick at $x_0$ with $\alpha(x_0) = p_{\min} / \sigma(x_0)$. -/
theorem endogenousScope_cherryPicking_strict_lt {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w σ α' : ι → ℝ) (d' : ι → Bool) {p_min : ℝ} {x₀ : ι}
    (hx₀ : x₀ ∈ s) (hp : 0 < p_min) (hw₀ : 0 < w x₀) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hσ : ∀ x ∈ s, σ x ∈ Ioo (0 : ℝ) 1)
    (hcov : w x₀ < ∑ x ∈ s, if d' x then w x else 0)
    (hdom : ∀ x ∈ s, d' x = true →
      σ x ^ 2 / bernoulliFisherVolume (σ x) ≤ σ x₀ ^ 2 / bernoulliFisherVolume (σ x₀))
    (hfeas' : p_min * (∑ x ∈ s, if d' x then w x else 0) ≤
      endogenousScopeDelivered s w σ α' d') :
    endogenousScopeBurden s w σ (fun _ ↦ p_min / σ x₀) (fun x ↦ decide (x = x₀)) <
      endogenousScopeBurden s w σ α' d' := by
  set h : ι → ℝ := fun x ↦ σ x ^ 2 / bernoulliFisherVolume (σ x)
  have hh_pos : ∀ x ∈ s, 0 < h x := fun x hx ↦
    div_pos (sq_pos_of_pos (hσ x hx).1) (bernoulliFisherVolume_pos (hσ x hx).1 (hσ x hx).2)
  have hlhs :
      endogenousScopeBurden s w σ (fun _ ↦ p_min / σ x₀) (fun x ↦ decide (x = x₀)) =
        w x₀ * (p_min ^ 2 / h x₀) := by
    rw [endogenousScopeBurden_def, Finset.sum_eq_single x₀ _ (fun hx0' ↦ absurd hx₀ hx0')]
    · have hσ_ne := (hσ x₀ hx₀).1.ne'
      have hv_ne := (bernoulliFisherVolume_pos (hσ x₀ hx₀).1 (hσ x₀ hx₀).2).ne'
      simp only [decide_true, ↓reduceIte, h]; field_simp
    · intro x _ hxne; simp [hxne]
  set W' : ℝ := ∑ x ∈ s, if d' x then w x else 0
  set H' : ℝ := ∑ x ∈ s, if d' x then w x * h x else 0
  have hW'_pos : 0 < W' := hw₀.trans hcov
  have hH'_pos : 0 < H' := by
    by_contra hle; push Not at hle
    have hzero : ∀ x ∈ s, d' x = true → w x = 0 := fun x hx hdx ↦ by
      have hsing := Finset.single_le_sum (f := fun y ↦ if d' y then w y * h y else 0)
        (fun y hy ↦ by cases d' y <;> [simp; exact mul_nonneg (hw y hy) (hh_pos y hy).le]) hx
      have hle0 : w x * h x ≤ 0 := by simpa [hdx] using hsing.trans hle
      exact (mul_eq_zero.mp (le_antisymm hle0
        (mul_nonneg (hw x hx) (hh_pos x hx).le))).resolve_right (hh_pos x hx).ne'
    have hW0 : W' = 0 := Finset.sum_eq_zero fun x hx ↦ by
      cases hdx : d' x <;> [simp; simp [hzero x hx hdx]]
    linarith
  have hH'_le : H' ≤ W' * h x₀ := by
    rw [show W' * h x₀ = ∑ x ∈ s, if d' x then w x * h x₀ else 0 by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by cases d' x <;> simp]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    cases hdx : d' x <;> [simp; exact mul_le_mul_of_nonneg_left (hdom x hx hdx) (hw x hx)]
  set c : ℝ := p_min * W' / H'
  have hsq_nonneg : 0 ≤ ∑ x ∈ s, if d' x then w x * bernoulliFisherVolume (σ x) *
      (α' x - c * σ x / bernoulliFisherVolume (σ x)) ^ 2 else 0 :=
    Finset.sum_nonneg fun x hx ↦ by
      cases d' x <;> [simp; exact mul_nonneg (mul_nonneg (hw x hx)
        (bernoulliFisherVolume_pos (hσ x hx).1 (hσ x hx).2).le) (sq_nonneg _)]
  have hsplit : (∑ x ∈ s, if d' x then w x * bernoulliFisherVolume (σ x) *
      (α' x - c * σ x / bernoulliFisherVolume (σ x)) ^ 2 else 0) =
      endogenousScopeBurden s w σ α' d' -
        2 * c * endogenousScopeDelivered s w σ α' d' + c ^ 2 * H' := by
    rw [endogenousScopeBurden_def, endogenousScopeDelivered_def]; dsimp only [H']
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    cases d' x
    · simp
    · have hv_ne := (bernoulliFisherVolume_pos (hσ x hx).1 (hσ x hx).2).ne'
      simp only [↓reduceIte, h]; field_simp; ring
  have h1 : 2 * c * (p_min * W') ≤ 2 * c * endogenousScopeDelivered s w σ α' d' :=
    mul_le_mul_of_nonneg_left hfeas'
      (by linarith [div_nonneg (mul_nonneg hp.le hW'_pos.le) hH'_pos.le])
  have h2 : (p_min * W') ^ 2 / H' = 2 * c * (p_min * W') - c ^ 2 * H' := by
    dsimp only [c]; field_simp [hH'_pos.ne']; ring
  have hquad_lb : (p_min * W') ^ 2 / H' ≤ endogenousScopeBurden s w σ α' d' := by linarith
  have hH'_inv : (p_min * W') ^ 2 / (W' * h x₀) ≤ (p_min * W') ^ 2 / H' :=
    div_le_div_of_nonneg_left (sq_nonneg _) hH'_pos hH'_le
  have hstrict : w x₀ * (p_min ^ 2 / h x₀) < (p_min * W') ^ 2 / (W' * h x₀) := by
    rw [show (p_min * W') ^ 2 / (W' * h x₀) = W' * (p_min ^ 2 / h x₀) by
      field_simp [hW'_pos.ne', (hh_pos x₀ hx₀).ne']]
    exact mul_lt_mul_of_pos_right hcov (div_pos (sq_pos_of_pos hp) (hh_pos x₀ hx₀))
  rw [hlhs]; exact lt_of_lt_of_le hstrict (hH'_inv.trans hquad_lb)

/-- A coverage constraint $W_{\min} \le \sum_{x \in s} d(x) w(x)$ rules out the singleton
cherry-pick $d(x) = \mathbf{1}_{x = x_0}$ whenever $w(x_0) < W_{\min}$. -/
theorem endogenousScope_singleCell_fails_coverage {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) {W_min : ℝ} {x₀ : ι}
    (hx₀ : x₀ ∈ s) (hw₀ : w x₀ < W_min) :
    ¬ (W_min ≤ ∑ x ∈ s, if decide (x = x₀) then w x else 0) := by
  have hsum : (∑ x ∈ s, if decide (x = x₀) then w x else 0) = w x₀ := by
    rw [Finset.sum_eq_single x₀ _ (fun hx0' ↦ absurd hx₀ hx0')] <;> simp_all
  linarith

private lemma endogenousScopeDelivered_lt_of_weak {ι : Type*}
    (s : Finset ι) (w σ α_max α : ι → ℝ) (d : ι → Bool) {p_min : ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hσ : ∀ x ∈ s, 0 ≤ σ x) (hα_cap : ∀ x ∈ s, α x ≤ α_max x)
    (hle : ∀ x ∈ s, d x = true → α_max x * σ x ≤ p_min)
    (hweak : ∃ x₁ ∈ s, d x₁ = true ∧ 0 < w x₁ ∧ α_max x₁ * σ x₁ < p_min) :
    endogenousScopeDelivered s w σ α d < p_min * ∑ x ∈ s, if d x then w x else 0 := by
  rcases hweak with ⟨x₁, hx₁, hdx₁, hw₁, hweak₁⟩
  rw [endogenousScopeDelivered_def, Finset.mul_sum]
  refine Finset.sum_lt_sum ?_ ⟨x₁, hx₁, ?_⟩
  · intro x hx
    cases hdx : d x
    · simp
    · simp only [↓reduceIte]
      have h1 := (mul_le_mul_of_nonneg_right (hα_cap x hx) (hσ x hx)).trans (hle x hx hdx)
      linarith [mul_le_mul_of_nonneg_left h1 (hw x hx)]
  · simp only [hdx₁, ↓reduceIte]
    have h1 := (mul_le_mul_of_nonneg_right (hα_cap x₁ hx₁) (hσ x₁ hx₁)).trans_lt hweak₁
    linarith [mul_lt_mul_of_pos_left h1 hw₁]

/-- **Coverage constraint inducing infeasibility**: if every scope indicator $d$ meeting the
coverage threshold $W_{\min}$ includes a weak node $x_1$ with $w(x_1) > 0$ and
$\alpha_{\max}(x_1)\sigma(x_1) < p_{\min}$, and no node exceeds $p_{\min}$, then every
coverage-compliant scope is infeasible under $\alpha \le \alpha_{\max}$. -/
theorem endogenousScope_coverage_infeasible_of_weak_node {ι : Type*}
    (s : Finset ι) (w σ α_max : ι → ℝ) {W_min p_min : ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hσ : ∀ x ∈ s, 0 ≤ σ x)
    (hweak_all : ∀ d : ι → Bool, W_min ≤ (∑ x ∈ s, if d x then w x else 0) →
      ∃ x₁ ∈ s, d x₁ = true ∧ 0 < w x₁ ∧ α_max x₁ * σ x₁ < p_min)
    (hcap_le : ∀ x ∈ s, α_max x * σ x ≤ p_min) :
    ∀ d : ι → Bool, W_min ≤ (∑ x ∈ s, if d x then w x else 0) →
      ∀ α : ι → ℝ, (∀ x ∈ s, α x ≤ α_max x) →
        endogenousScopeDelivered s w σ α d < p_min * ∑ x ∈ s, if d x then w x else 0 :=
  fun d hd α hα ↦ endogenousScopeDelivered_lt_of_weak s w σ α_max α d hw hσ hα
    (fun x hx _ ↦ hcap_le x hx) (hweak_all d hd)

/-- **Coverage constraint strictly raising governance burden**: if every scope meeting $W_{\min}$
includes a weak node $x_1$ with $w(x_1) > 0$ and $\alpha_{\max}(x_1)\sigma(x_1) < p_{\min}$,
while every node $x \ne x_0$ satisfies $\alpha_{\max}(x)\sigma(x) \le p_{\min}$, then any
capped allocation $\alpha$ that is both coverage- and delivery-feasible for $d$ incurs strictly
greater burden than the singleton cherry-pick at $x_0$ with $\alpha(x_0) = p_{\min}/\sigma(x_0)$. -/
theorem endogenousScope_coverage_raises_burden_of_weak_node {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w σ α_max α : ι → ℝ) (d : ι → Bool) {W_min p_min : ℝ} {x₀ : ι}
    (hx₀ : x₀ ∈ s) (hp : 0 ≤ p_min) (hw₀ : 0 < w x₀) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hσ : ∀ x ∈ s, σ x ∈ Ioo (0 : ℝ) 1)
    (hweak_all : ∀ d' : ι → Bool, W_min ≤ (∑ x ∈ s, if d' x then w x else 0) →
      ∃ x₁ ∈ s, d' x₁ = true ∧ 0 < w x₁ ∧ α_max x₁ * σ x₁ < p_min)
    (hother : ∀ x ∈ s, x ≠ x₀ → α_max x * σ x ≤ p_min)
    (hd_cov : W_min ≤ ∑ x ∈ s, if d x then w x else 0)
    (hα_cap : ∀ x ∈ s, α x ≤ α_max x)
    (hfeas : p_min * (∑ x ∈ s, if d x then w x else 0) ≤ endogenousScopeDelivered s w σ α d) :
    endogenousScopeBurden s w σ (fun _ ↦ p_min / σ x₀) (fun x ↦ decide (x = x₀)) <
      endogenousScopeBurden s w σ α d := by
  obtain ⟨x₁, hx₁, hdx₁, hw₁, hweak₁⟩ := hweak_all d hd_cov
  have hnot_bad : ¬ (d x₀ = false ∨ x₁ = x₀) := by
    intro hbad
    have hle : ∀ x ∈ s, d x = true → α_max x * σ x ≤ p_min := fun x hx hdx ↦ by
      by_cases hxx₀ : x = x₀
      · rcases hbad with hfalse | rfl <;> subst hxx₀ <;> simp_all [hweak₁.le]
      · exact hother x hx hxx₀
    linarith [endogenousScopeDelivered_lt_of_weak s w σ α_max α d hw
      (fun x hx ↦ (hσ x hx).1.le) hα_cap hle ⟨x₁, hx₁, hdx₁, hw₁, hweak₁⟩]
  have hd₀ : d x₀ = true := by cases hd : d x₀ <;> [exact absurd (Or.inl hd) hnot_bad; rfl]
  have hx₁_ne : x₁ ≠ x₀ := fun h ↦ hnot_bad (Or.inr h)
  have herase_lt := endogenousScopeDelivered_lt_of_weak (s.erase x₀) w σ α_max α d
    (fun x hx ↦ hw x (Finset.mem_of_mem_erase hx))
    (fun x hx ↦ (hσ x (Finset.mem_of_mem_erase hx)).1.le)
    (fun x hx ↦ hα_cap x (Finset.mem_of_mem_erase hx))
    (fun x hx _ ↦ hother x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
    ⟨x₁, Finset.mem_erase.mpr ⟨hx₁_ne, hx₁⟩, hdx₁, hw₁, hweak₁⟩
  rw [endogenousScopeDelivered_def] at herase_lt
  have hdeliv_split : endogenousScopeDelivered s w σ α d = w x₀ * (α x₀ * σ x₀) +
      ∑ x ∈ s.erase x₀, (if d x then w x * (α x * σ x) else 0) := by
    rw [endogenousScopeDelivered_def, ← Finset.add_sum_erase s _ hx₀]; simp [hd₀]
  have hcov_split : p_min * (∑ x ∈ s, if d x then w x else 0) =
      p_min * w x₀ + p_min * ∑ x ∈ s.erase x₀, (if d x then w x else 0) := by
    rw [← Finset.add_sum_erase s _ hx₀, ite_eq_left_iff.mpr (fun h ↦ absurd hd₀ h), mul_add]
  have hα₀_gt : p_min / σ x₀ < α x₀ := (div_lt_iff₀ (hσ x₀ hx₀).1).mpr (by nlinarith)
  have hcell_lt := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
    (by nlinarith [div_nonneg hp (hσ x₀ hx₀).1.le] : (p_min / σ x₀) ^ 2 < α x₀ ^ 2)
    (bernoulliFisherVolume_pos (hσ x₀ hx₀).1 (hσ x₀ hx₀).2)) hw₀
  have hlhs_eq : endogenousScopeBurden s w σ (fun _ ↦ p_min / σ x₀) (fun x ↦ decide (x = x₀)) =
      w x₀ * ((p_min / σ x₀) ^ 2 * bernoulliFisherVolume (σ x₀)) := by
    rw [endogenousScopeBurden_def, Finset.sum_eq_single x₀ _ (fun h ↦ absurd hx₀ h)] <;> simp_all
  have hrhs_ge : w x₀ * (α x₀ ^ 2 * bernoulliFisherVolume (σ x₀)) ≤
      endogenousScopeBurden s w σ α d := by
    rw [endogenousScopeBurden_def]
    have hsing := Finset.single_le_sum (f := fun x ↦
        if d x then w x * (α x ^ 2 * bernoulliFisherVolume (σ x)) else 0)
      (fun x hx ↦ by cases d x <;> [simp; exact mul_nonneg (hw x hx) (mul_nonneg (sq_nonneg _)
        (bernoulliFisherVolume_pos (hσ x hx).1 (hσ x hx).2).le)]) hx₀
    simpa [hd₀] using hsing
  linarith

end Papers.arxiv_2606_15563

end

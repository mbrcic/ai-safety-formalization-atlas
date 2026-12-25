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

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Return Operator, Support Dynamics, Masking Index, and Corrector Threshold

Formalizes the foundational quantities and dynamical laws of the delegation setup in
`arXiv:2606.15563v1` (Section 1, *The delegation setup*, *The Return Operator*, and
*The Euler--Lagrange Solution*):

- **Evidential and corrected support**: `correctedSupport` and `correctedSupportWithCoverage`
  relate raw agent competence $\sigma_{\mathrm{raw}}$ and corrector catch rate $c$ to delivered
  quality $\sigma_{\mathrm{corr}} = \sigma_{\mathrm{raw}} + (1 - \sigma_{\mathrm{raw}}) c$,
  together with the binary entropy mutual-information relation
  $I(R; \mathrm{outcome}) = 1 - H_2(\sigma_{\mathrm{raw}})$.
- **Masking index**: $M^* = \sigma_{\mathrm{corr}}^* / \sigma_{\mathrm{raw}}^* =
  1 + (1 - \sigma_{\mathrm{raw}}^*) c / \sigma_{\mathrm{raw}}^*$, characterizing when oversight
  inflates apparent competence ($M^* > 1 \iff \sigma_{\mathrm{raw}}^* < 1 \land c > 0$) and
  proving antitonicity in $\sigma_{\mathrm{raw}}^*$.
- **Return Operator ODE and asynchronous GSPN specialization**: `returnDynamicsRhs`,
  `gspnDynamicsRhs`, stationary fixed point `returnFixedPoint`, exact exponential solution
  `returnSolution` with spectral-gap decay rate $\eta + \delta$, asymptotic limits as
  $\eta \to \infty$ or $\delta \to \infty$, and $\epsilon$-calibration time
  $T_{\mathrm{cal}} = \ln(1/\epsilon)/\lambda_1$.
- **Corrector capacity threshold**: `correctorCapacityThreshold` characterizing the minimum
  review fraction $K/N \ge \max(0, (p_{\min} - \sigma_{\mathrm{raw}}^*)/((1 -
  \sigma_{\mathrm{raw}}^*) c))$ required to meet quality target $p_{\min}$, and infeasibility
  when the threshold exceeds $1$.

## Main declarations

- `Papers.arxiv_2606_15563.returnFixedPoint`,
  `Papers.arxiv_2606_15563.returnFixedPoint_def`,
  `Papers.arxiv_2606_15563.returnFixedPoint_mem_Icc`,
  `Papers.arxiv_2606_15563.tendsto_returnFixedPoint_atTop_eta`,
  `Papers.arxiv_2606_15563.tendsto_returnFixedPoint_atTop_delta`,
  `Papers.arxiv_2606_15563.returnFixedPointZero`.
- `Papers.arxiv_2606_15563.returnDynamicsRhs`,
  `Papers.arxiv_2606_15563.gspnDynamicsRhs`,
  `Papers.arxiv_2606_15563.returnSolution`,
  `Papers.arxiv_2606_15563.hasDerivAt_returnSolution`,
  `Papers.arxiv_2606_15563.returnSolution_unique`,
  `Papers.arxiv_2606_15563.returnSolution_sub_fixedPoint`,
  `Papers.arxiv_2606_15563.tendsto_returnSolution_atTop`,
  `Papers.arxiv_2606_15563.calibrationTime`,
  `Papers.arxiv_2606_15563.exp_decay_le_iff_calibrationTime_le`.
- `Papers.arxiv_2606_15563.correctedSupport`,
  `Papers.arxiv_2606_15563.correctedSupportWithCoverage`,
  `Papers.arxiv_2606_15563.maskingIndex`,
  `Papers.arxiv_2606_15563.maskingIndex_eq_one_add`,
  `Papers.arxiv_2606_15563.one_lt_maskingIndex_iff`,
  `Papers.arxiv_2606_15563.maskingIndex_strictAntiOn_raw`.
- `Papers.arxiv_2606_15563.correctorCapacityThreshold`,
  `Papers.arxiv_2606_15563.correctorCapacityThreshold_le_iff`,
  `Papers.arxiv_2606_15563.not_exists_feasible_coverage_of_one_lt_threshold`,
  `Papers.arxiv_2606_15563.bernoulliSupportMutualInfo`.

## Source correspondence

In `paper_complete.tex` (`arXiv:2606.15563v1`):
- Lines 194–200 (binary entropy mutual-information identity): `bernoulliSupportMutualInfo`,
  `bernoulliSupportMutualInfo_def`, `bernoulliSupportMutualInfo_eq_infoCapacity_bsc`.
- Eq. (4) (lines 332–339): `returnDynamicsRhs`, `returnDynamicsRhs_def`.
- Eq. (5) (lines 351–367): `returnFixedPoint`, `returnFixedPoint_def`,
  `returnFixedPoint_mem_Icc`, `tendsto_returnFixedPoint_atTop_eta`,
  `tendsto_returnFixedPoint_atTop_delta`, `returnFixedPointZero`, `returnFixedPoint_zero_eq`.
- Lines 371–378 & 1141–1146 (spectral gap & calibration time): `returnSolution`,
  `hasDerivAt_returnSolution`, `returnSolution_unique`, `returnSolution_sub_fixedPoint`,
  `tendsto_returnSolution_atTop`, `calibrationTime`, `exp_decay_le_iff_calibrationTime_le`.
- Eq. (6) (lines 385–395 & 1421): `correctedSupport`,
  `correctedSupportWithCoverage`, `maskingIndex`, `maskingIndex_eq_one_add`,
  `one_lt_maskingIndex_iff`, `maskingIndex_strictAntiOn_raw`.
- Lines 518–526 & 543–550 (corrector capacity threshold & infeasibility):
  `correctorCapacityThreshold`, `correctorCapacityThreshold_le_iff`,
  `not_exists_feasible_coverage_of_one_lt_threshold`.
- Eq. (9) (lines 564–575): `gspnDynamicsRhs`,
  `gspnDynamicsRhs_eq_returnDynamicsRhs`.
-/

public section

noncomputable section

open Filter Topology Set
open scoped Topology

namespace Papers.arxiv_2606_15563

/-! ### Mutual information of Bernoulli evidential support -/

/-- Mutual information $I(R; \mathrm{outcome}) = 1 - H_2(\sigma)$ in bits associated with a
Bernoulli evidential support parameter $\sigma \in [0, 1]$. -/
def bernoulliSupportMutualInfo (σ : ℝ) : ℝ :=
  1 - Real.qaryEntropyBase 2 σ

/-- Definitional unfolding of `bernoulliSupportMutualInfo`. -/
lemma bernoulliSupportMutualInfo_def (σ : ℝ) :
    bernoulliSupportMutualInfo σ = 1 - Real.qaryEntropyBase 2 σ := by rfl

/-- For $\sigma \in [0, 1]$, `bernoulliSupportMutualInfo σ` equals the Shannon capacity of the
binary symmetric channel with crossover probability $\sigma$. -/
theorem bernoulliSupportMutualInfo_eq_infoCapacity_bsc {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    bernoulliSupportMutualInfo σ =
      InformationTheory.infoCapacity (InformationTheory.binarySymmetricChannel σ hσ0 hσ1) := by
  rw [bernoulliSupportMutualInfo_def, InformationTheory.infoCapacity_binarySymmetricChannel]

/-! ### Return Operator dynamics and stationary fixed point -/

/-- Right-hand side $\eta(\sigma_{\mathrm{skill}} - \sigma) - \delta(\sigma - \sigma_0)$ of the
synchronous Return Operator relaxation ODE. -/
def returnDynamicsRhs (η δ σ_skill σ₀ σ : ℝ) : ℝ :=
  η * (σ_skill - σ) - δ * (σ - σ₀)

/-- Definitional unfolding of `returnDynamicsRhs`. -/
lemma returnDynamicsRhs_def (η δ σ_skill σ₀ σ : ℝ) :
    returnDynamicsRhs η δ σ_skill σ₀ σ = η * (σ_skill - σ) - δ * (σ - σ₀) := by rfl

/-- Right-hand side $\lambda_{\mathrm{obs}}(\sigma_{\mathrm{eff}} - \sigma) -
\lambda_{\mathrm{forget}}(\sigma - \sigma_0)$ of the asynchronous GSPN local support dynamics. -/
def gspnDynamicsRhs (lamObs lamForget σ_eff σ₀ σ : ℝ) : ℝ :=
  lamObs * (σ_eff - σ) - lamForget * (σ - σ₀)

/-- Definitional unfolding of `gspnDynamicsRhs`. -/
lemma gspnDynamicsRhs_def (lamObs lamForget σ_eff σ₀ σ : ℝ) :
    gspnDynamicsRhs lamObs lamForget σ_eff σ₀ σ =
      lamObs * (σ_eff - σ) - lamForget * (σ - σ₀) := by rfl

/-- When the GSPN observation and forgetting rates equal the synchronous rates $\eta, \delta$ and
effective skill equals $\sigma_{\mathrm{skill}}$, `gspnDynamicsRhs` reduces to
`returnDynamicsRhs`. -/
theorem gspnDynamicsRhs_eq_returnDynamicsRhs (η δ σ_skill σ₀ σ : ℝ) :
    gspnDynamicsRhs η δ σ_skill σ₀ σ = returnDynamicsRhs η δ σ_skill σ₀ σ := by rfl

/-- Stationary fixed point $\sigma_{\mathrm{raw}}^* = (\eta \sigma_{\mathrm{skill}} +
\delta \sigma_0) / (\eta + \delta)$ of the Return Operator. -/
def returnFixedPoint (η δ σ_skill σ₀ : ℝ) : ℝ :=
  (η * σ_skill + δ * σ₀) / (η + δ)

/-- Definitional unfolding of `returnFixedPoint`. -/
lemma returnFixedPoint_def (η δ σ_skill σ₀ : ℝ) :
    returnFixedPoint η δ σ_skill σ₀ = (η * σ_skill + δ * σ₀) / (η + δ) := by rfl

/-- Conservative zero-prior fixed point $\sigma_{\mathrm{raw}}^* = \eta \sigma_{\mathrm{skill}} /
(\eta + \delta)$ under the $\sigma_0 = 0$ convention. -/
def returnFixedPointZero (η δ σ_skill : ℝ) : ℝ :=
  η * σ_skill / (η + δ)

/-- Definitional unfolding of `returnFixedPointZero`. -/
lemma returnFixedPointZero_def (η δ σ_skill : ℝ) :
    returnFixedPointZero η δ σ_skill = η * σ_skill / (η + δ) := by rfl

/-- Under $\sigma_0 = 0$, `returnFixedPoint` reduces to `returnFixedPointZero`. -/
@[simp]
theorem returnFixedPoint_zero_eq (η δ σ_skill : ℝ) :
    returnFixedPoint η δ σ_skill 0 = returnFixedPointZero η δ σ_skill := by
  rw [returnFixedPoint_def, returnFixedPointZero_def, mul_zero, add_zero]

/-- If $\eta, \delta \ge 0$ with $\eta + \delta > 0$ and $\sigma_{\mathrm{skill}}, \sigma_0 \in
[0, 1]$, then `returnFixedPoint η δ σ_skill σ₀` lies in $[0, 1]$. -/
theorem returnFixedPoint_mem_Icc {η δ σ_skill σ₀ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hsum : 0 < η + δ) (hskill : σ_skill ∈ Icc (0 : ℝ) 1) (h₀ : σ₀ ∈ Icc (0 : ℝ) 1) :
    returnFixedPoint η δ σ_skill σ₀ ∈ Icc (0 : ℝ) 1 := by
  rw [returnFixedPoint_def, mem_Icc]
  refine ⟨div_nonneg (by nlinarith [hskill.1, h₀.1]) hsum.le, ?_⟩
  rw [div_le_one hsum]
  nlinarith [hskill.2, h₀.2]

/-- The stationary fixed point annihilates `returnDynamicsRhs` whenever $\eta + \delta \ne 0$. -/
theorem returnDynamicsRhs_fixedPoint {η δ : ℝ} (hsum : η + δ ≠ 0) (σ_skill σ₀ : ℝ) :
    returnDynamicsRhs η δ σ_skill σ₀ (returnFixedPoint η δ σ_skill σ₀) = 0 := by
  rw [returnDynamicsRhs_def, returnFixedPoint_def]
  field_simp [hsum]
  ring

/-- As the observation rate $\eta \to \infty$ with fixed $\delta, \sigma_{\mathrm{skill}},
$\sigma_0$, the Return Operator fixed point converges to the true competence
$\sigma_{\mathrm{skill}}$. -/
theorem tendsto_returnFixedPoint_atTop_eta (δ σ_skill σ₀ : ℝ) :
    Tendsto (fun η ↦ returnFixedPoint η δ σ_skill σ₀) atTop (𝓝 σ_skill) := by
  have h1 : Tendsto (fun η : ℝ ↦ 1 + δ * η⁻¹) atTop (𝓝 (1 + δ * 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul δ)
  have h2 : Tendsto (fun η : ℝ ↦ σ_skill + δ * σ₀ * η⁻¹) atTop (𝓝 (σ_skill + δ * σ₀ * 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (δ * σ₀))
  rw [mul_zero, add_zero] at h1 h2
  have hdiv : Tendsto (fun η : ℝ ↦ (σ_skill + δ * σ₀ * η⁻¹) / (1 + δ * η⁻¹)) atTop
      (𝓝 (σ_skill / 1)) := h2.div h1 one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-δ)] with η hη hηδ
  rw [returnFixedPoint_def]
  have hsum : η + δ ≠ 0 := by linarith
  field_simp [hη.ne', hsum]

/-- As the decay rate $\delta \to \infty$ with fixed $\eta, \sigma_{\mathrm{skill}}, \sigma_0$,
the Return Operator fixed point converges to the prior support $\sigma_0$. -/
theorem tendsto_returnFixedPoint_atTop_delta (η σ_skill σ₀ : ℝ) :
    Tendsto (fun δ ↦ returnFixedPoint η δ σ_skill σ₀) atTop (𝓝 σ₀) := by
  have hcomm : (fun δ ↦ returnFixedPoint η δ σ_skill σ₀) =
      (fun δ ↦ returnFixedPoint δ η σ₀ σ_skill) := by
    ext δ
    rw [returnFixedPoint_def, returnFixedPoint_def]
    ring
  rw [hcomm]
  exact tendsto_returnFixedPoint_atTop_eta η σ₀ σ_skill

/-! ### Exact trajectory and spectral-gap convergence -/

/-- Closed-form trajectory $\sigma(t) = \sigma^* + (\sigma_{\mathrm{init}} - \sigma^*)
e^{-(\eta + \delta) t}$ of the Return Operator relaxation ODE. -/
def returnSolution (η δ σ_skill σ₀ σ_init t : ℝ) : ℝ :=
  returnFixedPoint η δ σ_skill σ₀ +
    (σ_init - returnFixedPoint η δ σ_skill σ₀) * Real.exp (-(η + δ) * t)

/-- Definitional unfolding of `returnSolution`. -/
lemma returnSolution_def (η δ σ_skill σ₀ σ_init t : ℝ) :
    returnSolution η δ σ_skill σ₀ σ_init t =
      returnFixedPoint η δ σ_skill σ₀ +
        (σ_init - returnFixedPoint η δ σ_skill σ₀) * Real.exp (-(η + δ) * t) := by rfl

/-- At $t = 0$, `returnSolution` equals the initial support `σ_init`. -/
@[simp]
theorem returnSolution_zero (η δ σ_skill σ₀ σ_init : ℝ) :
    returnSolution η δ σ_skill σ₀ σ_init 0 = σ_init := by
  rw [returnSolution_def, mul_zero, Real.exp_zero, mul_one, add_sub_cancel]

/-- Deviation $\sigma(t) - \sigma^* = (\sigma_{\mathrm{init}} - \sigma^*) e^{-(\eta + \delta)t}$
decays exponentially at rate $\eta + \delta$. -/
theorem returnSolution_sub_fixedPoint (η δ σ_skill σ₀ σ_init t : ℝ) :
    returnSolution η δ σ_skill σ₀ σ_init t - returnFixedPoint η δ σ_skill σ₀ =
      (σ_init - returnFixedPoint η δ σ_skill σ₀) * Real.exp (-(η + δ) * t) := by
  rw [returnSolution_def, add_sub_cancel_left]

/-- For $\eta + \delta \ne 0$, `returnSolution` is a classical solution to the Return Operator
differential equation $\partial_t \sigma = \eta(\sigma_{\mathrm{skill}} - \sigma) -
\delta(\sigma - \sigma_0)$. -/
theorem hasDerivAt_returnSolution {η δ : ℝ} (hsum : η + δ ≠ 0) (σ_skill σ₀ σ_init t : ℝ) :
    HasDerivAt (returnSolution η δ σ_skill σ₀ σ_init)
      (returnDynamicsRhs η δ σ_skill σ₀ (returnSolution η δ σ_skill σ₀ σ_init t)) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-(η + δ) * s))
      (Real.exp (-(η + δ) * t) * (-(η + δ))) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-(η + δ))).exp
  have hsol : HasDerivAt (fun s ↦ returnFixedPoint η δ σ_skill σ₀ +
      (σ_init - returnFixedPoint η δ σ_skill σ₀) * Real.exp (-(η + δ) * s))
      ((σ_init - returnFixedPoint η δ σ_skill σ₀) *
        (Real.exp (-(η + δ) * t) * (-(η + δ)))) t :=
    (hexp.const_mul (σ_init - returnFixedPoint η δ σ_skill σ₀)).const_add
      (returnFixedPoint η δ σ_skill σ₀)
  convert hsol using 1
  · rfl
  · rw [returnDynamicsRhs_def, returnSolution_def, returnFixedPoint_def]
    field_simp [hsum]
    ring

/-- **Uniqueness of the Return Operator ODE solution**: any differentiable function `f : ℝ → ℝ`
satisfying `f 0 = σ_init` and `HasDerivAt f (returnDynamicsRhs η δ σ_skill σ₀ (f t)) t` for all
`t : ℝ` coincides identically with `returnSolution η δ σ_skill σ₀ σ_init`. -/
theorem returnSolution_unique {η δ : ℝ} (hsum : η + δ ≠ 0) (σ_skill σ₀ σ_init : ℝ)
    {f : ℝ → ℝ} (hf0 : f 0 = σ_init)
    (hf : ∀ t : ℝ, HasDerivAt f (returnDynamicsRhs η δ σ_skill σ₀ (f t)) t) (t : ℝ) :
    f t = returnSolution η δ σ_skill σ₀ σ_init t := by
  let g : ℝ → ℝ := fun s ↦ (f s - returnSolution η δ σ_skill σ₀ σ_init s) * Real.exp ((η + δ) * s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hdiff : HasDerivAt (fun u ↦ f u - returnSolution η δ σ_skill σ₀ σ_init u)
        (-(η + δ) * (f s - returnSolution η δ σ_skill σ₀ σ_init s)) s := by
      have h1 := hf s
      have h2 := hasDerivAt_returnSolution hsum σ_skill σ₀ σ_init s
      refine (h1.sub h2).congr_deriv ?_
      rw [returnDynamicsRhs_def, returnDynamicsRhs_def]
      ring
    have hexp : HasDerivAt (fun u ↦ Real.exp ((η + δ) * u))
        ((η + δ) * Real.exp ((η + δ) * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (η + δ)).exp
    exact (hdiff.mul hexp).congr_deriv (by ring)
  have hg_const : g t = g 0 := is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
    (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [hf0, returnSolution_zero, sub_self, zero_mul]
  rw [hg0] at hg_const
  dsimp [g] at hg_const
  rcases mul_eq_zero.mp hg_const with hdiff0 | hexp0
  · linarith
  · exact absurd hexp0 (Real.exp_ne_zero _)

/-- When $\eta + \delta > 0$, `returnSolution` converges to `returnFixedPoint` as $t \to \infty$. -/
theorem tendsto_returnSolution_atTop {η δ : ℝ} (hsum : 0 < η + δ)
    (σ_skill σ₀ σ_init : ℝ) :
    Tendsto (returnSolution η δ σ_skill σ₀ σ_init) atTop
      (𝓝 (returnFixedPoint η δ σ_skill σ₀)) := by
  have hlin : Tendsto (fun t : ℝ ↦ -(η + δ) * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hsum) tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(η + δ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hmul := (hexp.const_mul (σ_init - returnFixedPoint η δ σ_skill σ₀)).const_add
    (returnFixedPoint η δ σ_skill σ₀)
  rw [mul_zero, add_zero] at hmul
  exact hmul

/-- Calibration time $T_{\mathrm{cal}}(\lambda_1, \varepsilon) = \ln(1/\varepsilon)/\lambda_1$
required for exponential decay $e^{-\lambda_1 t}$ with spectral gap $\lambda_1 > 0$ to reach
level $\varepsilon \in (0, 1)$. -/
def calibrationTime (lam₁ eps : ℝ) : ℝ :=
  Real.log (1 / eps) / lam₁

/-- Definitional unfolding of `calibrationTime`. -/
lemma calibrationTime_def (lam₁ eps : ℝ) :
    calibrationTime lam₁ eps = Real.log (1 / eps) / lam₁ := by rfl

/-- For $\lambda_1 > 0$ and $\varepsilon > 0$, $e^{-\lambda_1 t} \le \varepsilon$ holds if and
only if $t \ge T_{\mathrm{cal}}(\lambda_1, \varepsilon)$. -/
theorem exp_decay_le_iff_calibrationTime_le {lam₁ eps t : ℝ} (hlam : 0 < lam₁) (heps : 0 < eps) :
    Real.exp (-lam₁ * t) ≤ eps ↔ calibrationTime lam₁ eps ≤ t := by
  rw [calibrationTime_def, div_le_iff₀ hlam, ← Real.log_le_log_iff (Real.exp_pos _) heps,
    Real.log_exp, one_div, Real.log_inv]
  constructor <;> intro h <;> linarith

/-! ### Corrected support, masking index, and corrector capacity threshold -/

/-- Corrected support $\sigma_{\mathrm{corr}} = \sigma_{\mathrm{raw}} +
(1 - \sigma_{\mathrm{raw}}) c$ under full review with corrector catch rate $c$. -/
def correctedSupport (σ_raw c : ℝ) : ℝ :=
  σ_raw + (1 - σ_raw) * c

/-- Definitional unfolding of `correctedSupport`. -/
lemma correctedSupport_def (σ_raw c : ℝ) :
    correctedSupport σ_raw c = σ_raw + (1 - σ_raw) * c := by rfl

/-- Corrected support $\sigma_{\mathrm{corr}} = \sigma_{\mathrm{raw}} +
(1 - \sigma_{\mathrm{raw}}) c \cdot \mathrm{cov}$ under fractional review coverage
$\mathrm{cov} = K/N$. -/
def correctedSupportWithCoverage (σ_raw c cov : ℝ) : ℝ :=
  σ_raw + (1 - σ_raw) * c * cov

/-- Definitional unfolding of `correctedSupportWithCoverage`. -/
lemma correctedSupportWithCoverage_def (σ_raw c cov : ℝ) :
    correctedSupportWithCoverage σ_raw c cov = σ_raw + (1 - σ_raw) * c * cov := by rfl

/-- Full review coverage $\mathrm{cov} = 1$ recovers `correctedSupport`. -/
@[simp]
theorem correctedSupportWithCoverage_one (σ_raw c : ℝ) :
    correctedSupportWithCoverage σ_raw c 1 = correctedSupport σ_raw c := by
  rw [correctedSupportWithCoverage_def, correctedSupport_def, mul_one]

/-- For $\sigma_{\mathrm{raw}}, c \in [0, 1]$, `correctedSupport σ_raw c` lies in $[0, 1]$ and
dominates $\sigma_{\mathrm{raw}}$. -/
theorem correctedSupport_mem_Icc {σ_raw c : ℝ} (hσ : σ_raw ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) :
    correctedSupport σ_raw c ∈ Icc (0 : ℝ) 1 ∧ σ_raw ≤ correctedSupport σ_raw c := by
  rw [correctedSupport_def, mem_Icc]
  have h1 : 0 ≤ (1 - σ_raw) * c := mul_nonneg (sub_nonneg.mpr hσ.2) hc.1
  have h2 : (1 - σ_raw) * c ≤ 1 - σ_raw := mul_le_of_le_one_right (sub_nonneg.mpr hσ.2) hc.2
  exact ⟨⟨by linarith [hσ.1], by linarith⟩, by linarith⟩

/-- Masking index $M^* = \sigma_{\mathrm{corr}}^* / \sigma_{\mathrm{raw}}^*$. -/
def maskingIndex (σ_raw c : ℝ) : ℝ :=
  correctedSupport σ_raw c / σ_raw

/-- Definitional unfolding of `maskingIndex`. -/
lemma maskingIndex_def (σ_raw c : ℝ) :
    maskingIndex σ_raw c = correctedSupport σ_raw c / σ_raw := by rfl

/-- For $\sigma_{\mathrm{raw}} \ne 0$, $M^* = 1 + (1 - \sigma_{\mathrm{raw}}) c /
\sigma_{\mathrm{raw}}$. -/
theorem maskingIndex_eq_one_add {σ_raw : ℝ} (hσ : σ_raw ≠ 0) (c : ℝ) :
    maskingIndex σ_raw c = 1 + (1 - σ_raw) * c / σ_raw := by
  rw [maskingIndex_def, correctedSupport_def, add_div, div_self hσ]

/-- For $\sigma_{\mathrm{raw}} \in (0, 1]$, masking occurs ($M^* > 1$) if and only if
$\sigma_{\mathrm{raw}} < 1$ and $c > 0$. -/
theorem one_lt_maskingIndex_iff {σ_raw c : ℝ} (hσ0 : 0 < σ_raw) (hσ1 : σ_raw ≤ 1) :
    1 < maskingIndex σ_raw c ↔ σ_raw < 1 ∧ 0 < c := by
  rw [maskingIndex_eq_one_add hσ0.ne', lt_add_iff_pos_right, div_pos_iff_of_pos_right hσ0,
    mul_pos_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨sub_pos.mp h1, h2⟩
    · linarith
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨sub_pos.mpr h1, h2⟩

/-- For positive catch rate $c > 0$, the masking index is strictly decreasing in
$\sigma_{\mathrm{raw}} > 0$. -/
theorem maskingIndex_strictAntiOn_raw {c σ₁ σ₂ : ℝ} (hc : 0 < c) (hσ₁ : 0 < σ₁)
    (hlt : σ₁ < σ₂) :
    maskingIndex σ₂ c < maskingIndex σ₁ c := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hlt
  rw [maskingIndex_eq_one_add hσ₂.ne', maskingIndex_eq_one_add hσ₁.ne', add_lt_add_iff_left,
    div_lt_div_iff₀ hσ₂ hσ₁]
  nlinarith

/-- Minimum corrector review fraction $\max(0, (p_{\min} - \sigma_{\mathrm{raw}}^*) /
((1 - \sigma_{\mathrm{raw}}^*) c))$ required to achieve quality target $p_{\min}$. -/
def correctorCapacityThreshold (p_min σ_raw c : ℝ) : ℝ :=
  max 0 ((p_min - σ_raw) / ((1 - σ_raw) * c))

/-- Definitional unfolding of `correctorCapacityThreshold`. -/
lemma correctorCapacityThreshold_def (p_min σ_raw c : ℝ) :
    correctorCapacityThreshold p_min σ_raw c =
      max 0 ((p_min - σ_raw) / ((1 - σ_raw) * c)) := by rfl

/-- For $\sigma_{\mathrm{raw}} < 1$ and $c > 0$, a review coverage $r = K/N$ satisfies
$r \ge 0$ and $\sigma_{\mathrm{corr}}(r) \ge p_{\min}$ if and only if
$r \ge \mathrm{correctorCapacityThreshold}(p_{\min}, \sigma_{\mathrm{raw}}, c)$. -/
theorem correctorCapacityThreshold_le_iff {p_min σ_raw c r : ℝ} (hσ : σ_raw < 1) (hc : 0 < c) :
    correctorCapacityThreshold p_min σ_raw c ≤ r ↔
      0 ≤ r ∧ p_min ≤ correctedSupportWithCoverage σ_raw c r := by
  have hden : 0 < (1 - σ_raw) * c := mul_pos (sub_pos.mpr hσ) hc
  rw [correctorCapacityThreshold_def, max_le_iff, div_le_iff₀ hden,
    correctedSupportWithCoverage_def]
  constructor
  · rintro ⟨hr0, hr⟩
    exact ⟨hr0, by linarith [show (1 - σ_raw) * c * r = r * ((1 - σ_raw) * c) by ring]⟩
  · rintro ⟨hr0, hr⟩
    exact ⟨hr0, by linarith [show (1 - σ_raw) * c * r = r * ((1 - σ_raw) * c) by ring]⟩

/-- If $\sigma_{\mathrm{raw}} < 1$, $c > 0$, and `correctorCapacityThreshold p_min σ_raw c > 1`,
then no admissible review coverage $r \le 1$ can reach quality target $p_{\min}$. -/
theorem not_exists_feasible_coverage_of_one_lt_threshold {p_min σ_raw c : ℝ}
    (hσ : σ_raw < 1) (hc : 0 < c) (hgt : 1 < correctorCapacityThreshold p_min σ_raw c) :
    ¬ ∃ r : ℝ, r ≤ 1 ∧ p_min ≤ correctedSupportWithCoverage σ_raw c r := by
  rintro ⟨r, hr1, hrp⟩
  have hr0 : 0 ≤ r := by
    by_contra hr_neg
    push Not at hr_neg
    have hden : 0 < (1 - σ_raw) * c := mul_pos (sub_pos.mpr hσ) hc
    rw [correctorCapacityThreshold_def, lt_max_iff] at hgt
    have hgt' : 1 < (p_min - σ_raw) / ((1 - σ_raw) * c) := by
      rcases hgt with h0 | h1
      · linarith
      · exact h1
    rw [lt_div_iff₀ hden] at hgt'
    rw [correctedSupportWithCoverage_def] at hrp
    have hneg : (1 - σ_raw) * c * r < 0 := mul_neg_of_pos_of_neg hden hr_neg
    linarith
  have hle := (correctorCapacityThreshold_le_iff hσ hc).mpr ⟨hr0, hrp⟩
  linarith

/-! ### Worked numerical verification checks -/

/-- Conservative fixed-point check: $\eta = 10, \delta = 2, \sigma_{\mathrm{skill}} = 0.80,
\sigma_0 = 0 \implies \sigma_{\mathrm{raw}}^* = 2/3$. -/
theorem worked_example_fixedPoint_zero :
    returnFixedPoint 10 2 (4 / 5) 0 = 2 / 3 := by
  rw [returnFixedPoint_def]; norm_num

/-- Uninformative-prior fixed-point check: $\eta = 10, \delta = 2, \sigma_{\mathrm{skill}} = 0.80,
\sigma_0 = 0.5 \implies \sigma_{\mathrm{raw}}^* = 3/4$. -/
theorem worked_example_fixedPoint_half :
    returnFixedPoint 10 2 (4 / 5) (1 / 2) = 3 / 4 := by
  rw [returnFixedPoint_def]; norm_num

/-- Masking index check: $\sigma_{\mathrm{raw}}^* = 2/3, c = 0.70 \implies M^* = 1.35$. -/
theorem worked_example_maskingIndex :
    maskingIndex (2 / 3) (7 / 10) = 27 / 20 := by
  rw [maskingIndex_def, correctedSupport_def]; norm_num

/-- Corrector capacity threshold check: $p_{\min} = 0.80, \sigma_{\mathrm{raw}}^* = 0.55,
c = 0.65 \implies K/N \ge 100/117 > 0.85$. -/
theorem worked_example_capacityThreshold :
    correctorCapacityThreshold (4 / 5) (11 / 20) (13 / 20) = 100 / 117 ∧
      (17 / 20 : ℝ) < correctorCapacityThreshold (4 / 5) (11 / 20) (13 / 20) := by
  rw [correctorCapacityThreshold_def]
  norm_num

end Papers.arxiv_2606_15563

end

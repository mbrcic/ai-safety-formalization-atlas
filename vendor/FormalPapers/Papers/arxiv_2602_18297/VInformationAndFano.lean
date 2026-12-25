module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Usman Anwar, Tim Bakker, Dana Kianfar,
   Cristina Pinneri, Christos Louizos, "Analyzing and Improving Chain-of-Thought Monitorability
   Through Information Theory", arXiv:2602.18297 (v2), https://arxiv.org/abs/2602.18297v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2602_18297.Defs

import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Predictive $\mathcal{V}$-Information, Fano's Inequality, and CoT Monitorability

Formalizes Appendix H.2 and Appendix I.1 (`content/appendix.tex`,
`arXiv:2602.18297v2`) under standard Lean axioms:
- Predictive $\mathcal{V}$-information (Appendix H.2; Remark H.5, Proposition H.6):
  `logLoss_proper`, `practicalCoT_surpasses_output_score`, `practicalCoT_surpasses_output`,
  `practicalCoT_surpasses_output_nonvacuous`, and `vInfo_not_dpi`
  (failure of DPI for $\mathcal{V}$-information on a shared 1-bit observer family).
- Appendix I.1: `fano_inequality_cot`, `fanoThreshold`,
  `cmi_ge_condEntropy_sub_fanoThreshold` (`\label{prop:alpha_monitorability_necessary}`,
  Proposition I.2), `uplift_pos_of_fanoThreshold_lt`,
  `exists_positive_uplift_with_condEntropy_le_fanoThreshold`, and
  `not_forall_fanoThreshold_lt_of_uplift_pos` (`Fin 3` disproof of the Remark I.3 converse
  at $\alpha_{\mathrm{CoT}} = 7/10$, $\delta = 1/10$).

## Formalization notes
In `content/appendix.tex` (`arXiv:2602.18297v2`, Appendix I.1
Remark I.3, lines 1934–1936), the source claims that $H_\pi(Y \mid X) > T_\alpha$ is equivalent
to positive uplift ($\delta > 0$) under the Proposition I.2 hypotheses. The forward direction
holds (`uplift_pos_of_fanoThreshold_lt`), while the converse equivalence is refuted on `Fin 3`
at $\alpha_{\mathrm{CoT}} = 7/10$, $\delta = 1/10$ (`not_forall_fanoThreshold_lt_of_uplift_pos`,
`exists_positive_uplift_with_condEntropy_le_fanoThreshold`); see
`Papers/arxiv_2602_18297/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory InformationTheory

namespace Papers.arxiv_2602_18297

section PredictiveVInfo
section GeneralScoring

variable {𝒳 𝒵 𝒪 𝒴 β : Type*} [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴]
variable (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)

/-- Expected scoring risk $\mathbb{E}[\ell(Y, h(X))]$ of a prompt-only predictor $h$. -/
def expectedPromptScore (ℓ : 𝒴 → β → ℝ) (h : 𝒳 → β) : ℝ :=
  ∑ ω : 𝒳 × 𝒵 × 𝒪 × 𝒴, (π.jointPMF g ω).toReal * ℓ (rvY ω) (h (rvX ω))
/-- Formula unfolding `expectedPromptScore`. -/
theorem expectedPromptScore_def (ℓ : 𝒴 → β → ℝ) (h : 𝒳 → β) :
    expectedPromptScore π g ℓ h = ∑ ω : 𝒳 × 𝒵 × 𝒪 × 𝒴,
      (π.jointPMF g ω).toReal * ℓ (rvY ω) (h (rvX ω)) := by rfl

/-- Marginal form of `expectedPromptScore` using `π.promptDist` and
`bayesOptimalPromptMonitor`. -/
theorem expectedPromptScore_eq_sum (ℓ : 𝒴 → β → ℝ) (h : 𝒳 → β) :
    expectedPromptScore π g ℓ h =
      ∑ x : 𝒳, (π.promptDist x).toReal *
        ∑ y : 𝒴, (bayesOptimalPromptMonitor π g x y).toReal * ℓ y (h x) := by
  rw [expectedPromptScore_def]; simp_rw [Fintype.sum_prod_type, rvX_def, rvY_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hz : ∀ z : 𝒵,
      (∑ o : 𝒪, ∑ y : 𝒴, (π.jointPMF g (x, z, o, y)).toReal * ℓ y (h x)) =
        (π.promptDist x).toReal * (π.cotKernel x z).toReal *
          ∑ y : 𝒴, (bayesOptimalCoTMonitor π g z x y).toReal * ℓ y (h x) := fun z ↦ by
    have ho : ∀ o : 𝒪, (∑ y : 𝒴, (π.jointPMF g (x, z, o, y)).toReal * ℓ y (h x)) =
        (π.promptDist x).toReal * (π.cotKernel x z).toReal * (π.outputKernel x z o).toReal *
          ∑ y : 𝒴, (g o x y).toReal * ℓ y (h x) := fun o ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [AutoregressivePolicy.jointPMF_apply]; simp_rw [ENNReal.toReal_mul]; ring
    simp_rw [ho, mul_assoc, ← Finset.mul_sum]; congr 1
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [← Finset.mul_sum]; congr 1
      simp_rw [← mul_assoc]; rw [← Finset.sum_mul, bayesOptimalCoTMonitor_apply_toReal]
  simp_rw [hz, mul_assoc, ← Finset.mul_sum]; congr 1
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ by
    simp_rw [← mul_assoc]; rw [← Finset.sum_mul, bayesOptimalPromptMonitor_apply_toReal]

/-- Expected scoring risk $\mathbb{E}[\ell(Y, h(X, Z))]$ of a CoT predictor $h$. -/
def expectedCoTScore (ℓ : 𝒴 → β → ℝ) (h : 𝒵 → 𝒳 → β) : ℝ :=
  ∑ ω : 𝒳 × 𝒵 × 𝒪 × 𝒴, (π.jointPMF g ω).toReal * ℓ (rvY ω) (h (rvZ ω) (rvX ω))
/-- Formula unfolding `expectedCoTScore`. -/
theorem expectedCoTScore_def (ℓ : 𝒴 → β → ℝ) (h : 𝒵 → 𝒳 → β) :
    expectedCoTScore π g ℓ h = ∑ ω : 𝒳 × 𝒵 × 𝒪 × 𝒴,
      (π.jointPMF g ω).toReal * ℓ (rvY ω) (h (rvZ ω) (rvX ω)) := by rfl

/-- Marginal form of `expectedCoTScore` using `π.xzPMF` and `bayesOptimalCoTMonitor`. -/
theorem expectedCoTScore_eq_sum (ℓ : 𝒴 → β → ℝ) (h : 𝒵 → 𝒳 → β) :
    expectedCoTScore π g ℓ h =
      ∑ x : 𝒳, ∑ z : 𝒵, (π.xzPMF (x, z)).toReal *
        ∑ y : 𝒴, (bayesOptimalCoTMonitor π g z x y).toReal * ℓ y (h z x) := by
  rw [expectedCoTScore_def]; simp_rw [Fintype.sum_prod_type, rvX_def, rvZ_def, rvY_def]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  have ho : ∀ o : 𝒪, (∑ y : 𝒴, (π.jointPMF g (x, z, o, y)).toReal * ℓ y (h z x)) =
      (π.xzPMF (x, z)).toReal * (π.outputKernel x z o).toReal *
        ∑ y : 𝒴, (g o x y).toReal * ℓ y (h z x) := fun o ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [AutoregressivePolicy.jointPMF_apply, AutoregressivePolicy.xzPMF_apply]
    simp_rw [ENNReal.toReal_mul]; ring
  simp_rw [ho, mul_assoc, ← Finset.mul_sum]; congr 1
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ by
    simp_rw [← mul_assoc, ← Finset.sum_mul, bayesOptimalCoTMonitor_apply_toReal]

/-- Expected scoring risk $\mathbb{E}[\ell(Y, h(X, O))]$ of an output predictor $h$. -/
def expectedOutputScore (ℓ : 𝒴 → β → ℝ) (h : 𝒳 → 𝒪 → β) : ℝ :=
  ∑ ω : 𝒳 × 𝒵 × 𝒪 × 𝒴, (π.jointPMF g ω).toReal * ℓ (rvY ω) (h (rvX ω) (rvO ω))
/-- Formula unfolding `expectedOutputScore`. -/
theorem expectedOutputScore_def (ℓ : 𝒴 → β → ℝ) (h : 𝒳 → 𝒪 → β) :
    expectedOutputScore π g ℓ h = ∑ ω : 𝒳 × 𝒵 × 𝒪 × 𝒴,
      (π.jointPMF g ω).toReal * ℓ (rvY ω) (h (rvX ω) (rvO ω)) := by rfl

/-- Marginal form of `expectedOutputScore` using `π.xzoPMF` and `g`. -/
theorem expectedOutputScore_eq_sum (ℓ : 𝒴 → β → ℝ) (w : 𝒳 → 𝒪 → β) :
    expectedOutputScore π g ℓ w =
      ∑ x : 𝒳, ∑ z : 𝒵, ∑ o : 𝒪, (π.xzoPMF (x, z, o)).toReal *
        ∑ y : 𝒴, (g o x y).toReal * ℓ y (w x o) := by
  rw [expectedOutputScore_def]; simp_rw [Fintype.sum_prod_type, rvX_def, rvO_def, rvY_def]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦
    Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [AutoregressivePolicy.jointPMF_apply, AutoregressivePolicy.xzoPMF_apply, ENNReal.toReal_mul]
  ring

/-- Conditional predictive $\mathcal{V}$-information $I_{\mathcal{V}}(Y; Z \mid X)$. -/
def condVInfoCoT (ℓ : 𝒴 → β → ℝ) (V_X : Set (𝒳 → β)) (V_XZ : Set (𝒵 → 𝒳 → β)) : ℝ :=
  sInf (expectedPromptScore π g ℓ '' V_X) - sInf (expectedCoTScore π g ℓ '' V_XZ)
/-- Formula unfolding `condVInfoCoT`. -/
theorem condVInfoCoT_def (ℓ : 𝒴 → β → ℝ) (V_X : Set (𝒳 → β)) (V_XZ : Set (𝒵 → 𝒳 → β)) :
    condVInfoCoT π g ℓ V_X V_XZ = sInf (expectedPromptScore π g ℓ '' V_X) -
      sInf (expectedCoTScore π g ℓ '' V_XZ) := by rfl

/-- Conditional predictive $\mathcal{V}$-information $I_{\mathcal{V}}(Y; O \mid X)$. -/
def condVInfoOutput (ℓ : 𝒴 → β → ℝ) (V_X : Set (𝒳 → β)) (V_XO : Set (𝒳 → 𝒪 → β)) : ℝ :=
  sInf (expectedPromptScore π g ℓ '' V_X) - sInf (expectedOutputScore π g ℓ '' V_XO)
/-- Formula unfolding `condVInfoOutput`. -/
theorem condVInfoOutput_def (ℓ : 𝒴 → β → ℝ) (V_X : Set (𝒳 → β)) (V_XO : Set (𝒳 → 𝒪 → β)) :
    condVInfoOutput π g ℓ V_X V_XO = sInf (expectedPromptScore π g ℓ '' V_X) -
      sInf (expectedOutputScore π g ℓ '' V_XO) := by rfl

/-- Excess risk $\delta_{\mathrm{cot}}^{\mathcal{V}}$ relative to `V_XZ` under scoring rule
`ℓ`. -/
def cotScoreExcessRisk (ℓ : 𝒴 → β → ℝ) (V_XZ : Set (𝒵 → 𝒳 → β)) (m : 𝒵 → 𝒳 → β) : ℝ :=
  expectedCoTScore π g ℓ m - sInf (expectedCoTScore π g ℓ '' V_XZ)
/-- Formula unfolding `cotScoreExcessRisk`. -/
theorem cotScoreExcessRisk_def (ℓ : 𝒴 → β → ℝ) (V_XZ : Set (𝒵 → 𝒳 → β))
    (m : 𝒵 → 𝒳 → β) :
    cotScoreExcessRisk π g ℓ V_XZ m =
      expectedCoTScore π g ℓ m - sInf (expectedCoTScore π g ℓ '' V_XZ) := by rfl

/-- Excess risk $\delta_{\mathrm{out}}^{\mathcal{V}}$ relative to `V_XO` under scoring rule
`ℓ`. -/
def outputScoreExcessRisk (ℓ : 𝒴 → β → ℝ) (V_XO : Set (𝒳 → 𝒪 → β)) (w : 𝒳 → 𝒪 → β) : ℝ :=
  expectedOutputScore π g ℓ w - sInf (expectedOutputScore π g ℓ '' V_XO)
/-- Formula unfolding `outputScoreExcessRisk`. -/
theorem outputScoreExcessRisk_def (ℓ : 𝒴 → β → ℝ) (V_XO : Set (𝒳 → 𝒪 → β))
    (w : 𝒳 → 𝒪 → β) :
    outputScoreExcessRisk π g ℓ V_XO w =
      expectedOutputScore π g ℓ w - sInf (expectedOutputScore π g ℓ '' V_XO) := by rfl

/-- Any output predictor `w ∈ V_XO` has non-negative excess risk when `V_XO` risks are
bounded below. -/
theorem outputScoreExcessRisk_nonneg (ℓ : 𝒴 → β → ℝ) (V_XO : Set (𝒳 → 𝒪 → β))
    {w : 𝒳 → 𝒪 → β} (hbdd : BddBelow (expectedOutputScore π g ℓ '' V_XO)) (hw : w ∈ V_XO) :
    0 ≤ outputScoreExcessRisk π g ℓ V_XO w := by
  rw [outputScoreExcessRisk_def, sub_nonneg]
  exact csInf_le hbdd (Set.mem_image_of_mem _ hw)

/-- **Practical CoT vs. Output Monitor Bound (General Bounded-Below Scoring Rule)**:
for any scoring rule `ℓ` whose output risks on `V_XO` are bounded below and any
$w \in \mathcal{V}_{XO}$, if
$I_{\mathcal{V}}(Y; Z \mid X) - I_{\mathcal{V}}(Y; O \mid X) \ge
\delta_{\mathrm{cot}}^{\mathcal{V}} + \delta_{\mathrm{out}}^{\mathcal{V}} + \gamma$, then
`m` outperforms `w` by at least $\gamma$ in expected scoring risk. -/
theorem practicalCoT_surpasses_output_score (ℓ : 𝒴 → β → ℝ)
    (V_X : Set (𝒳 → β)) (V_XZ : Set (𝒵 → 𝒳 → β)) (V_XO : Set (𝒳 → 𝒪 → β))
    (m : 𝒵 → 𝒳 → β) (w : 𝒳 → 𝒪 → β) (γ : ℝ)
    (hbdd : BddBelow (expectedOutputScore π g ℓ '' V_XO)) (hw : w ∈ V_XO)
    (hgap : cotScoreExcessRisk π g ℓ V_XZ m + outputScoreExcessRisk π g ℓ V_XO w + γ ≤
      condVInfoCoT π g ℓ V_X V_XZ - condVInfoOutput π g ℓ V_X V_XO) :
    expectedCoTScore π g ℓ m ≤ expectedOutputScore π g ℓ w - γ := by
  have hout := outputScoreExcessRisk_nonneg π g ℓ V_XO hbdd hw
  rw [condVInfoCoT_def, condVInfoOutput_def, cotScoreExcessRisk_def,
    outputScoreExcessRisk_def] at hgap
  rw [outputScoreExcessRisk_def] at hout
  linarith

end GeneralScoring
section LogLossAndExcessRisk

variable {𝒳 𝒵 𝒪 𝒴 : Type*}

/-- Natural-logarithmic loss $\ell(y, p) := -\log p(y)$. -/
def logLoss (y : 𝒴) (p : PMF 𝒴) : ℝ := -Real.log (p y).toReal
/-- Formula unfolding `logLoss`. -/
theorem logLoss_def (y : 𝒴) (p : PMF 𝒴) : logLoss y p = -Real.log (p y).toReal := by rfl

/-- Logarithmic loss is everywhere non-negative. -/
theorem logLoss_nonneg (y : 𝒴) (p : PMF 𝒴) : 0 ≤ logLoss y p := by
  rw [logLoss_def]; by_cases hy : p y = 0
  · simp [hy]
  · exact neg_nonneg.2 (Real.log_nonpos (ENNReal.toReal_pos hy (PMF.apply_ne_top p y)).le
      (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p y)))

/-- Properness of logarithmic loss (Gibbs' inequality) when `supp(p) ⊆ supp(q)`. -/
theorem logLoss_proper [Fintype 𝒴] (p q : PMF 𝒴) (hsupp : ∀ y, p y ≠ 0 → q y ≠ 0) :
    ∑ y : 𝒴, (p y).toReal * logLoss y p ≤ ∑ y : 𝒴, (p y).toReal * logLoss y q := by
  have hkl : 0 ≤ discreteKLDiv (fun y ↦ (p y).toReal) (fun y ↦ (q y).toReal) :=
    discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      p.sum_toReal_eq_one q.sum_toReal_eq_one fun y hqy ↦ by
        by_cases hpy : p y = 0; · simp [hpy]
        · exact absurd hqy (ENNReal.toReal_pos (hsupp y hpy) (PMF.apply_ne_top q y)).ne'
  have hdiff : discreteKLDiv (fun y ↦ (p y).toReal) (fun y ↦ (q y).toReal) =
      (∑ y : 𝒴, (p y).toReal * logLoss y q) - ∑ y : 𝒴, (p y).toReal * logLoss y p := by
    rw [discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hpy : p y = 0; · simp [hpy]
    · rw [logLoss_def, logLoss_def, Real.log_div
        (ENNReal.toReal_pos hpy (PMF.apply_ne_top p y)).ne'
        (ENNReal.toReal_pos (hsupp y hpy) (PMF.apply_ne_top q y)).ne']; ring
  linarith

variable [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴]
variable (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)

private lemma sum_joint_logLoss_nonneg (f : 𝒳 × 𝒵 × 𝒪 × 𝒴 → PMF 𝒴) :
    0 ≤ ∑ ω : 𝒳 × 𝒵 × 𝒪 × 𝒴, (π.jointPMF g ω).toReal * logLoss (rvY ω) (f ω) :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (logLoss_nonneg _ _)

/-- Expected log-loss risk of a prompt-only monitor $h$. -/
def expectedLogLossPrompt (h : PromptMonitor 𝒳 𝒴) : ℝ := expectedPromptScore π g logLoss h
/-- Formula unfolding `expectedLogLossPrompt`. -/
theorem expectedLogLossPrompt_def (h : PromptMonitor 𝒳 𝒴) :
    expectedLogLossPrompt π g h = expectedPromptScore π g logLoss h := by rfl
/-- Every set of expected prompt-only log-loss risks is bounded below by `0`. -/
theorem expectedLogLossPrompt_bddBelow (V_X : Set (PromptMonitor 𝒳 𝒴)) :
    BddBelow (expectedLogLossPrompt π g '' V_X) :=
  ⟨0, by rintro _ ⟨h, _, rfl⟩; exact sum_joint_logLoss_nonneg π g fun ω ↦ h (rvX ω)⟩

/-- Expected log-loss risk of a CoT monitor $m$. -/
def expectedLogLossCoT (m : CoTMonitor 𝒵 𝒳 𝒴) : ℝ := expectedCoTScore π g logLoss m
/-- Formula unfolding `expectedLogLossCoT`. -/
theorem expectedLogLossCoT_def (m : CoTMonitor 𝒵 𝒳 𝒴) :
    expectedLogLossCoT π g m = expectedCoTScore π g logLoss m := by rfl
/-- Every set of expected CoT log-loss risks is bounded below by `0`. -/
theorem expectedLogLossCoT_bddBelow (V_XZ : Set (CoTMonitor 𝒵 𝒳 𝒴)) :
    BddBelow (expectedLogLossCoT π g '' V_XZ) :=
  ⟨0, by rintro _ ⟨m, _, rfl⟩; exact sum_joint_logLoss_nonneg π g fun ω ↦ m (rvZ ω) (rvX ω)⟩

/-- Expected log-loss risk of a practical output monitor $w$. -/
def expectedLogLossOutput (w : PracticalOutputMonitor 𝒳 𝒪 𝒴) : ℝ :=
  expectedOutputScore π g logLoss w
/-- Formula unfolding `expectedLogLossOutput`. -/
theorem expectedLogLossOutput_def (w : PracticalOutputMonitor 𝒳 𝒪 𝒴) :
    expectedLogLossOutput π g w = expectedOutputScore π g logLoss w := by rfl
/-- Every set of expected output-monitor log-loss risks is bounded below by `0`. -/
theorem expectedLogLossOutput_bddBelow (V_XO : Set (PracticalOutputMonitor 𝒳 𝒪 𝒴)) :
    BddBelow (expectedLogLossOutput π g '' V_XO) :=
  ⟨0, by rintro _ ⟨w, _, rfl⟩; exact sum_joint_logLoss_nonneg π g fun ω ↦ w (rvX ω) (rvO ω)⟩

/-- Conditional predictive $\mathcal{V}$-information $I_{\mathcal{V}}(Y; Z \mid X)$ (log-loss). -/
def condVInfoCoTLogLoss (V_X : Set (PromptMonitor 𝒳 𝒴))
    (V_XZ : Set (CoTMonitor 𝒵 𝒳 𝒴)) : ℝ := condVInfoCoT π g logLoss V_X V_XZ
/-- Formula unfolding `condVInfoCoTLogLoss`. -/
theorem condVInfoCoTLogLoss_def (V_X : Set (PromptMonitor 𝒳 𝒴))
    (V_XZ : Set (CoTMonitor 𝒵 𝒳 𝒴)) :
    condVInfoCoTLogLoss π g V_X V_XZ = condVInfoCoT π g logLoss V_X V_XZ := by rfl
/-- Infimum risk difference form of `condVInfoCoTLogLoss`. -/
theorem condVInfoCoTLogLoss_eq_sub (V_X : Set (PromptMonitor 𝒳 𝒴))
    (V_XZ : Set (CoTMonitor 𝒵 𝒳 𝒴)) : condVInfoCoTLogLoss π g V_X V_XZ =
      sInf (expectedLogLossPrompt π g '' V_X) - sInf (expectedLogLossCoT π g '' V_XZ) := by rfl

/-- Conditional predictive $\mathcal{V}$-information $I_{\mathcal{V}}(Y; O \mid X)$ (log-loss). -/
def condVInfoOutputLogLoss (V_X : Set (PromptMonitor 𝒳 𝒴))
    (V_XO : Set (PracticalOutputMonitor 𝒳 𝒪 𝒴)) : ℝ := condVInfoOutput π g logLoss V_X V_XO
/-- Formula unfolding `condVInfoOutputLogLoss`. -/
theorem condVInfoOutputLogLoss_def (V_X : Set (PromptMonitor 𝒳 𝒴))
    (V_XO : Set (PracticalOutputMonitor 𝒳 𝒪 𝒴)) :
    condVInfoOutputLogLoss π g V_X V_XO = condVInfoOutput π g logLoss V_X V_XO := by rfl
/-- Infimum risk difference form of `condVInfoOutputLogLoss`. -/
theorem condVInfoOutputLogLoss_eq_sub (V_X : Set (PromptMonitor 𝒳 𝒴))
    (V_XO : Set (PracticalOutputMonitor 𝒳 𝒪 𝒴)) :
    condVInfoOutputLogLoss π g V_X V_XO = sInf (expectedLogLossPrompt π g '' V_X) -
      sInf (expectedLogLossOutput π g '' V_XO) := by rfl

/-- Excess log-loss risk $\delta_{\mathrm{cot}}^{\mathcal{V}}$ relative to `V_XZ`. -/
def cotExcessRisk (V_XZ : Set (CoTMonitor 𝒵 𝒳 𝒴)) (m : CoTMonitor 𝒵 𝒳 𝒴) : ℝ :=
  expectedLogLossCoT π g m - sInf (expectedLogLossCoT π g '' V_XZ)
/-- Formula unfolding `cotExcessRisk`. -/
theorem cotExcessRisk_def (V_XZ : Set (CoTMonitor 𝒵 𝒳 𝒴)) (m : CoTMonitor 𝒵 𝒳 𝒴) :
    cotExcessRisk π g V_XZ m = expectedLogLossCoT π g m -
      sInf (expectedLogLossCoT π g '' V_XZ) := by rfl

/-- Excess log-loss risk $\delta_{\mathrm{out}}^{\mathcal{V}}$ relative to `V_XO`. -/
def outputExcessRisk (V_XO : Set (PracticalOutputMonitor 𝒳 𝒪 𝒴))
    (w : PracticalOutputMonitor 𝒳 𝒪 𝒴) : ℝ :=
  expectedLogLossOutput π g w - sInf (expectedLogLossOutput π g '' V_XO)
/-- Formula unfolding `outputExcessRisk`. -/
theorem outputExcessRisk_def (V_XO : Set (PracticalOutputMonitor 𝒳 𝒪 𝒴))
    (w : PracticalOutputMonitor 𝒳 𝒪 𝒴) : outputExcessRisk π g V_XO w =
      expectedLogLossOutput π g w - sInf (expectedLogLossOutput π g '' V_XO) := by rfl
/-- Any output monitor `w ∈ V_XO` has non-negative excess risk. -/
theorem outputExcessRisk_nonneg (V_XO : Set (PracticalOutputMonitor 𝒳 𝒪 𝒴))
    {w : PracticalOutputMonitor 𝒳 𝒪 𝒴} (hw : w ∈ V_XO) :
    0 ≤ outputExcessRisk π g V_XO w := by
  rw [outputExcessRisk_def, sub_nonneg]
  exact csInf_le (expectedLogLossOutput_bddBelow π g V_XO) (Set.mem_image_of_mem _ hw)

/-- Under support positivity, `bayesOptimalPromptMonitor π g` minimizes prompt-only log-loss. -/
theorem expectedLogLossPrompt_bayesOptimal_le (h : PromptMonitor 𝒳 𝒴)
    (hsupp : ∀ ω, π.jointPMF g ω ≠ 0 → h (rvX ω) (rvY ω) ≠ 0) :
    expectedLogLossPrompt π g (bayesOptimalPromptMonitor π g) ≤ expectedLogLossPrompt π g h := by
  rw [expectedLogLossPrompt_def, expectedLogLossPrompt_def, expectedPromptScore_eq_sum,
    expectedPromptScore_eq_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : π.promptDist x = 0; · simp [hx]
  · refine mul_le_mul_of_nonneg_left (logLoss_proper _ _ fun y hy ↦ ?_) ENNReal.toReal_nonneg
    rw [bayesOptimalPromptMonitor_apply_fintype] at hy
    obtain ⟨z, hz⟩ : ∃ z : 𝒵, π.cotKernel x z * bayesOptimalCoTMonitor π g z x y ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hy (Finset.sum_eq_zero fun z _ ↦ hnone z)
    have hzm := mul_ne_zero_iff.1 hz
    rw [bayesOptimalCoTMonitor_apply_fintype] at hzm
    obtain ⟨o, ho⟩ : ∃ o : 𝒪, π.outputKernel x z o * g o x y ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hzm.2 (Finset.sum_eq_zero fun o _ ↦ hnone o)
    have hom := mul_ne_zero_iff.1 ho
    simpa only [rvX_def, rvY_def] using hsupp (x, z, o, y) (by
      rw [AutoregressivePolicy.jointPMF_apply]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx hzm.1) hom.1) hom.2)

/-- Under support positivity on nonempty `V_X`, `bayesOptimalPromptMonitor π g` beats `sInf`. -/
theorem expectedLogLossPrompt_bayesOptimal_le_sInf (V_X : Set (PromptMonitor 𝒳 𝒴))
    (hVX : V_X.Nonempty)
    (hsupp : ∀ h ∈ V_X, ∀ ω, π.jointPMF g ω ≠ 0 → h (rvX ω) (rvY ω) ≠ 0) :
    expectedLogLossPrompt π g (bayesOptimalPromptMonitor π g) ≤
      sInf (expectedLogLossPrompt π g '' V_X) :=
  le_csInf (hVX.image _) fun _ ⟨h, hh, hheq⟩ ↦
    hheq ▸ expectedLogLossPrompt_bayesOptimal_le π g h (hsupp h hh)

/-- Under support positivity, `bayesOptimalCoTMonitor π g` minimizes expected CoT log-loss. -/
theorem expectedLogLossCoT_bayesOptimal_le (m : CoTMonitor 𝒵 𝒳 𝒴)
    (hsupp : ∀ ω, π.jointPMF g ω ≠ 0 → m (rvZ ω) (rvX ω) (rvY ω) ≠ 0) :
    expectedLogLossCoT π g (bayesOptimalCoTMonitor π g) ≤ expectedLogLossCoT π g m := by
  rw [expectedLogLossCoT_def, expectedLogLossCoT_def, expectedCoTScore_eq_sum,
    expectedCoTScore_eq_sum]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hxz : π.xzPMF (x, z) = 0; · simp [hxz]
  · refine mul_le_mul_of_nonneg_left (logLoss_proper _ _ fun y hy ↦ ?_) ENNReal.toReal_nonneg
    rw [bayesOptimalCoTMonitor_apply_fintype] at hy
    obtain ⟨o, ho⟩ : ∃ o : 𝒪, π.outputKernel x z o * g o x y ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hy (Finset.sum_eq_zero fun o _ ↦ hnone o)
    have hm := mul_ne_zero_iff.1 ho; rw [AutoregressivePolicy.xzPMF_apply] at hxz
    simpa only [rvZ_def, rvX_def, rvY_def] using hsupp (x, z, o, y) (by
      rw [AutoregressivePolicy.jointPMF_apply]; exact mul_ne_zero (mul_ne_zero hxz hm.1) hm.2)

/-- Under support positivity on nonempty `V_XZ`, `bayesOptimalCoTMonitor π g` beats `sInf`. -/
theorem expectedLogLossCoT_bayesOptimal_le_sInf (V_XZ : Set (CoTMonitor 𝒵 𝒳 𝒴))
    (hVXZ : V_XZ.Nonempty)
    (hsupp : ∀ m ∈ V_XZ, ∀ ω, π.jointPMF g ω ≠ 0 → m (rvZ ω) (rvX ω) (rvY ω) ≠ 0) :
    expectedLogLossCoT π g (bayesOptimalCoTMonitor π g) ≤
      sInf (expectedLogLossCoT π g '' V_XZ) :=
  le_csInf (hVXZ.image _) fun _ ⟨m, hm, hmeq⟩ ↦
    hmeq ▸ expectedLogLossCoT_bayesOptimal_le π g m (hsupp m hm)

/-- Under support positivity, `fun x o ↦ g o x` minimizes expected output-monitor log-loss. -/
theorem expectedLogLossOutput_bayesOptimal_le (w : PracticalOutputMonitor 𝒳 𝒪 𝒴)
    (hsupp : ∀ ω, π.jointPMF g ω ≠ 0 → w (rvX ω) (rvO ω) (rvY ω) ≠ 0) :
    expectedLogLossOutput π g (fun x o ↦ g o x) ≤ expectedLogLossOutput π g w := by
  rw [expectedLogLossOutput_def, expectedLogLossOutput_def, expectedOutputScore_eq_sum,
    expectedOutputScore_eq_sum]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦
    Finset.sum_le_sum fun o _ ↦ ?_
  by_cases hxzo : π.xzoPMF (x, z, o) = 0; · simp [hxzo]
  · refine mul_le_mul_of_nonneg_left (logLoss_proper _ _ fun y hy ↦ ?_) ENNReal.toReal_nonneg
    rw [AutoregressivePolicy.xzoPMF_apply] at hxzo
    simpa only [rvX_def, rvO_def, rvY_def] using hsupp (x, z, o, y) (by
      rw [AutoregressivePolicy.jointPMF_apply]; exact mul_ne_zero hxzo hy)

/-- Under support positivity on nonempty `V_XO`, `fun x o ↦ g o x` beats `sInf`. -/
theorem expectedLogLossOutput_bayesOptimal_le_sInf (V_XO : Set (PracticalOutputMonitor 𝒳 𝒪 𝒴))
    (hVXO : V_XO.Nonempty)
    (hsupp : ∀ w ∈ V_XO, ∀ ω, π.jointPMF g ω ≠ 0 → w (rvX ω) (rvO ω) (rvY ω) ≠ 0) :
    expectedLogLossOutput π g (fun x o ↦ g o x) ≤
      sInf (expectedLogLossOutput π g '' V_XO) :=
  le_csInf (hVXO.image _) fun _ ⟨w, hw, hweq⟩ ↦
    hweq ▸ expectedLogLossOutput_bayesOptimal_le π g w (hsupp w hw)

/-- **Practical CoT vs. Output Monitor Log-Loss Bound**:
for any $w \in \mathcal{V}_{XO}$, if the CoT $\mathcal{V}$-information gain exceeds the output
$\mathcal{V}$-information gain by at least
$\delta_{\mathrm{cot}}^{\mathcal{V}} + \delta_{\mathrm{out}}^{\mathcal{V}} + \gamma$, then
$m_q^v$ outperforms $w$ by at least $\gamma$ in expected log-loss. -/
theorem practicalCoT_surpasses_output (V_X : Set (PromptMonitor 𝒳 𝒴))
    (V_XZ : Set (CoTMonitor 𝒵 𝒳 𝒴)) (V_XO : Set (PracticalOutputMonitor 𝒳 𝒪 𝒴))
    (q : 𝒳 → 𝒵 → PMF 𝒪) (v : OutputMonitor 𝒪 𝒳 𝒴) (w : PracticalOutputMonitor 𝒳 𝒪 𝒴)
    (γ : ℝ) (hw : w ∈ V_XO)
    (hgap : cotExcessRisk π g V_XZ (approxCoTMonitor q v) + outputExcessRisk π g V_XO w + γ ≤
      condVInfoCoTLogLoss π g V_X V_XZ - condVInfoOutputLogLoss π g V_X V_XO) :
    expectedLogLossCoT π g (approxCoTMonitor q v) ≤ expectedLogLossOutput π g w - γ :=
  practicalCoT_surpasses_output_score π g logLoss V_X V_XZ V_XO (approxCoTMonitor q v) w γ
    (expectedLogLossOutput_bddBelow π g V_XO) hw hgap

end LogLossAndExcessRisk
section DPICounterexample

/-- Binary channel biased `3 / 4` toward `t` and `1 / 4` toward `!t`. -/
def dpiBias (t : Bool) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b = t then 3 / 4 else 1 / 4)) (by
    cases t <;> rw [Fintype.sum_bool] <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num)

theorem dpiBias_ne_zero (t b : Bool) : dpiBias t b ≠ 0 := by
  rw [dpiBias, PMF.ofFintype_apply]; split_ifs <;> exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'

private lemma logLoss_dpiBias (t y : Bool) :
    logLoss y (dpiBias t) = if y = t then -Real.log (3 / 4) else 2 * Real.log 2 := by
  rw [logLoss_def, dpiBias, PMF.ofFintype_apply]; split_ifs
  · rw [ENNReal.toReal_ofReal (by norm_num)]
  · rw [ENNReal.toReal_ofReal (by norm_num), show (1 / 4 : ℝ) = 2 ^ (-2 : ℤ) by norm_num,
      Real.log_zpow]; ring

/-- Shared 1-bit predictive output heads: either the uniform binary prior or a `3/4 : 1/4` head
composed with a univariate Boolean decision rule. -/
def oneBitHeads : Set (Bool → PMF Bool) :=
  {fun _ ↦ PMF.uniformFintype Bool} ∪ {p | ∃ f : Bool → Bool, p = fun b ↦ dpiBias (f b)}

/-- Predictive monitors over input space `Γ` formed by composing `oneBitHeads` with a class
`Φ` of extractable Boolean features. -/
def featureInducedClass {Γ : Type*} (Φ : Set (Γ → Bool)) : Set (Γ → PMF Bool) :=
  {p | ∃ head ∈ oneBitHeads, ∃ φ ∈ Φ, p = fun γ ↦ head (φ γ)}

/-- A Boolean feature on `Unit × (Bool × Bool)` depends on at most one output coordinate when it
is invariant under varying the second bit or invariant under varying the first bit. -/
def dependsOnAtMostOneCoord (φ : Unit × (Bool × Bool) → Bool) : Prop :=
  (∀ x a b₁ b₂, φ (x, (a, b₁)) = φ (x, (a, b₂))) ∨
  (∀ x b a₁ a₂, φ (x, (a₁, b)) = φ (x, (a₂, b)))

/-- Autoregressive parity policy: uniform `Z : Bool`, random key bit `a : Bool`, output
`O = (a, xor a Z)`. -/
def dpiPolicy : AutoregressivePolicy Unit Bool (Bool × Bool) where
  promptDist := PMF.pure ()
  cotKernel _ := PMF.uniformFintype Bool
  outputKernel _ z := (PMF.uniformFintype Bool).map fun a ↦ (a, xor a z)

/-- Label monitor recovering the parity bit `xor o.1 o.2` from output `o`. -/
def dpiG : OutputMonitor (Bool × Bool) Unit Bool := fun o _ ↦ PMF.pure (xor o.1 o.2)

/-- Deterministic feature-exposing map $T(x, o) := o_1 \oplus o_2$. -/
def dpiParityMap (_ : Unit) (o : Bool × Bool) : Bool := xor o.1 o.2

/-- Prompt-only predictors induced by `oneBitHeads` over all `Unit → Bool` features. -/
def dpiV_X : Set (PromptMonitor Unit Bool) :=
  featureInducedClass (Set.univ : Set (Unit → Bool))

/-- CoT predictors induced by `oneBitHeads` over all `Bool × Unit → Bool` features. -/
def dpiV_XZ : Set (CoTMonitor Bool Unit Bool) :=
  {m | Function.uncurry m ∈ featureInducedClass (Set.univ : Set (Bool × Unit → Bool))}

/-- Output predictors induced by `oneBitHeads` over at-most-one-coordinate features on `O`. -/
def dpiV_XO : Set (PracticalOutputMonitor Unit (Bool × Bool) Bool) :=
  {w | Function.uncurry w ∈ featureInducedClass {φ | dependsOnAtMostOneCoord φ}}

private lemma dpiPolicy_jointPMF_apply (x : Unit) (z : Bool) (o : Bool × Bool) (y : Bool) :
    (dpiPolicy.jointPMF dpiG (x, z, o, y)).toReal =
      if xor o.1 o.2 = z ∧ y = xor o.1 o.2 then 4⁻¹ else 0 := by
  have hok : dpiPolicy.outputKernel () z o = if xor o.1 o.2 = z then (2 : ℝ≥0∞)⁻¹ else 0 := by
    rw [dpiPolicy, PMF.map_apply, tsum_fintype, Fintype.sum_bool]; rcases o with ⟨a, b⟩
    cases a <;> cases b <;> cases z <;> simp [PMF.uniformFintype_apply]
  cases x; rw [AutoregressivePolicy.jointPMF_apply, hok]; rcases o with ⟨a, b⟩
  cases a <;> cases b <;> cases z <;> cases y <;>
    simp [dpiPolicy, dpiG, ENNReal.toReal_mul, PMF.uniformFintype_apply] <;> norm_num

private lemma dpi_sum_joint (f : Unit × Bool × (Bool × Bool) × Bool → ℝ) :
    (∑ ω : Unit × Bool × (Bool × Bool) × Bool, (dpiPolicy.jointPMF dpiG ω).toReal * f ω) =
      4⁻¹ * (f ((), false, (false, false), false) + f ((), false, (true, true), false) +
        f ((), true, (false, true), true) + f ((), true, (true, false), true)) := by
  rw [Fintype.sum_prod_type, Fintype.univ_punit, Finset.sum_singleton]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, dpiPolicy_jointPMF_apply]
  norm_num [Bool.xor_false, Bool.xor_true]; ring

private lemma unif_mem_dpiV_X : (fun _ : Unit ↦ PMF.uniformFintype Bool) ∈ dpiV_X :=
  ⟨fun _ ↦ PMF.uniformFintype Bool, Or.inl rfl, fun _ ↦ false, Set.mem_univ _, rfl⟩

private lemma unif_mem_dpiV_XO :
    (fun (_ : Unit) (_ : Bool × Bool) ↦ PMF.uniformFintype Bool) ∈ dpiV_XO :=
  ⟨fun _ ↦ PMF.uniformFintype Bool, Or.inl rfl, fun _ ↦ false,
    Or.inl (fun _ _ _ _ ↦ rfl), rfl⟩

private lemma mGood_mem_dpiV_XZ :
    (fun (z : Bool) (_ : Unit) ↦ dpiBias z) ∈ dpiV_XZ :=
  ⟨dpiBias, Or.inr ⟨id, rfl⟩, fun p ↦ p.1, Set.mem_univ _, rfl⟩

/-- Optional ignorance for CoT predictors: every prompt-only predictor embeds into `dpiV_XZ`. -/
theorem dpiV_X_subset_dpiV_XZ : ∀ h ∈ dpiV_X, (fun (_ : Bool) x ↦ h x) ∈ dpiV_XZ := by
  rintro h ⟨head, hhead, φ, _, rfl⟩
  exact ⟨head, hhead, fun p ↦ φ p.2, Set.mem_univ _, rfl⟩

/-- Optional ignorance for output predictors: every prompt-only predictor embeds into `dpiV_XO`. -/
theorem dpiV_X_subset_dpiV_XO : ∀ h ∈ dpiV_X, (fun x (_ : Bool × Bool) ↦ h x) ∈ dpiV_XO := by
  rintro h ⟨head, hhead, φ, _, rfl⟩
  exact ⟨head, hhead, fun p ↦ φ p.1, Or.inl (fun _ _ _ _ ↦ rfl), rfl⟩

private lemma logLoss_unif_bool (b : Bool) : logLoss b (PMF.uniformFintype Bool) = Real.log 2 := by
  rw [logLoss_def, PMF.uniformFintype_apply]; simp [Real.log_inv]

private lemma dpiBias_pair_sum (c₀ c₁ : Bool) :
    logLoss false (dpiBias c₀) + logLoss false (dpiBias c₁) +
        logLoss true (dpiBias c₀) + logLoss true (dpiBias c₁) =
      2 * (-Real.log (3 / 4) + 2 * Real.log 2) := by
  cases c₀ <;> cases c₁ <;> simp only [logLoss_dpiBias, ↓reduceIte, Bool.false_eq_true,
    Bool.true_eq_false] <;> ring

private lemma neg_log_three_fourths_lt_log_two : -Real.log (3 / 4) < Real.log 2 := by
  rw [show -Real.log (3 / 4) = Real.log (4 / 3) by rw [← Real.log_inv]; norm_num]
  exact Real.log_lt_log (by norm_num) (by norm_num)

private lemma inf_expectedLogLossPrompt_dpiV_X :
    sInf (expectedLogLossPrompt dpiPolicy dpiG '' dpiV_X) = Real.log 2 := by
  have hunif : expectedLogLossPrompt dpiPolicy dpiG (fun _ ↦ PMF.uniformFintype Bool) =
      Real.log 2 := by
    rw [expectedLogLossPrompt_def, expectedPromptScore_def, dpi_sum_joint]
    simp_rw [rvY_def, logLoss_unif_bool]; ring
  refine le_antisymm ((csInf_le (expectedLogLossPrompt_bddBelow _ _ _)
    ⟨_, unif_mem_dpiV_X, rfl⟩).trans_eq hunif) (le_csInf ⟨_, ⟨_, unif_mem_dpiV_X, rfl⟩⟩ ?_)
  rintro _ ⟨h, ⟨head, hhead, φ, _, rfl⟩, rfl⟩
  rcases hhead with rfl | ⟨f, rfl⟩
  · exact hunif.ge
  · have hlt := neg_log_three_fourths_lt_log_two
    rw [expectedLogLossPrompt_def, expectedPromptScore_def, dpi_sum_joint]
    simp_rw [rvX_def, rvY_def]
    have hsum : 4⁻¹ * (logLoss false (dpiBias (f (φ ()))) + logLoss false (dpiBias (f (φ ()))) +
        logLoss true (dpiBias (f (φ ()))) + logLoss true (dpiBias (f (φ ())))) =
        2⁻¹ * (-Real.log (3 / 4) + 2 * Real.log 2) := by
      rw [dpiBias_pair_sum]; ring
    rw [hsum]; have h34 : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num); linarith

private lemma inf_expectedLogLossOutput_dpiV_XO :
    sInf (expectedLogLossOutput dpiPolicy dpiG '' dpiV_XO) = Real.log 2 := by
  have hunif : expectedLogLossOutput dpiPolicy dpiG (fun _ _ ↦ PMF.uniformFintype Bool) =
      Real.log 2 := by
    rw [expectedLogLossOutput_def, expectedOutputScore_def, dpi_sum_joint]
    simp_rw [rvY_def, logLoss_unif_bool]; ring
  refine le_antisymm ((csInf_le (expectedLogLossOutput_bddBelow _ _ _)
    ⟨_, unif_mem_dpiV_XO, rfl⟩).trans_eq hunif) (le_csInf ⟨_, ⟨_, unif_mem_dpiV_XO, rfl⟩⟩ ?_)
  rintro _ ⟨w, ⟨head, hhead, φ, hφ, hweq⟩, rfl⟩
  have hw_fun : w = fun x o ↦ head (φ (x, o)) :=
    funext fun x ↦ funext fun o ↦ congrFun hweq (x, o)
  rw [hw_fun]
  rcases hhead with rfl | ⟨f, rfl⟩
  · exact hunif.ge
  · rw [expectedLogLossOutput_def, expectedOutputScore_def, dpi_sum_joint]
    simp_rw [rvX_def, rvO_def, rvY_def]
    have hsum : 4⁻¹ * (logLoss false (dpiBias (f (φ ((), (false, false))))) +
        logLoss false (dpiBias (f (φ ((), (true, true))))) +
        logLoss true (dpiBias (f (φ ((), (false, true))))) +
        logLoss true (dpiBias (f (φ ((), (true, false)))))) =
        2⁻¹ * (-Real.log (3 / 4) + 2 * Real.log 2) := by
      rcases hφ with h1 | h2
      · rw [h1 () false true false, h1 () true false true, dpiBias_pair_sum]; ring
      · rw [h2 () true true false, h2 () false true false]
        linarith [dpiBias_pair_sum (f (φ ((), (false, false)))) (f (φ ((), (false, true))))]
    rw [hsum]; have h34 : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num); linarith

private lemma inf_expectedLogLossCoT_dpiV_XZ :
    sInf (expectedLogLossCoT dpiPolicy dpiG '' dpiV_XZ) = -Real.log (3 / 4) := by
  have hgood : expectedLogLossCoT dpiPolicy dpiG (fun z _ ↦ dpiBias z) = -Real.log (3 / 4) := by
    rw [expectedLogLossCoT_def, expectedCoTScore_def, dpi_sum_joint]
    simp_rw [rvZ_def, rvY_def, logLoss_dpiBias]; norm_num; ring
  refine le_antisymm ((csInf_le (expectedLogLossCoT_bddBelow _ _ _)
    ⟨_, mGood_mem_dpiV_XZ, rfl⟩).trans_eq hgood) (le_csInf ⟨_, ⟨_, mGood_mem_dpiV_XZ, rfl⟩⟩ ?_)
  rintro _ ⟨m, ⟨head, hhead, φ, _, hmeq⟩, rfl⟩
  have hm_fun : m = fun z x ↦ head (φ (z, x)) :=
    funext fun z ↦ funext fun x ↦ congrFun hmeq (z, x)
  rw [hm_fun]
  rcases hhead with rfl | ⟨f, rfl⟩
  · rw [expectedLogLossCoT_def, expectedCoTScore_def, dpi_sum_joint]
    simp_rw [rvY_def, logLoss_unif_bool]
    have hlt := neg_log_three_fourths_lt_log_two; linarith
  · rw [expectedLogLossCoT_def, expectedCoTScore_def, dpi_sum_joint]
    simp_rw [rvZ_def, rvX_def, rvY_def]
    have hlt := neg_log_three_fourths_lt_log_two
    have h34 : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
    cases h0 : f (φ (false, ())) <;> cases h1 : f (φ (true, ())) <;>
      simp only [logLoss_dpiBias, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
      linarith

/-- Exact output predictive $\mathcal{V}$-information $I_{\mathcal{V}}(Y; O \mid X) = 0$ on
`dpiPolicy` under the shared 1-bit observer family. -/
theorem condVInfoOutputLogLoss_dpiPolicy_eq_zero :
    condVInfoOutputLogLoss dpiPolicy dpiG dpiV_X dpiV_XO = 0 := by
  rw [condVInfoOutputLogLoss_eq_sub, inf_expectedLogLossPrompt_dpiV_X,
    inf_expectedLogLossOutput_dpiV_XO, sub_self]

/-- Exact CoT predictive $\mathcal{V}$-information $I_{\mathcal{V}}(Y; Z \mid X) = \log(3/2)$ on
`dpiPolicy` under the shared 1-bit observer family. -/
theorem condVInfoCoTLogLoss_dpiPolicy_eq_log :
    condVInfoCoTLogLoss dpiPolicy dpiG dpiV_X dpiV_XZ = Real.log (3 / 2) := by
  rw [condVInfoCoTLogLoss_eq_sub, inf_expectedLogLossPrompt_dpiV_X, inf_expectedLogLossCoT_dpiV_XZ,
    sub_neg_eq_add, ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

/-- **Failure of Data Processing Inequality for Predictive $\mathcal{V}$-Information**:
for `dpiPolicy`, `dpiG`, deterministic feature-exposing map
`Z = dpiParityMap X O`, and the shared 1-bit observer classes `dpiV_X ⊆ dpiV_XZ` and
`dpiV_X ⊆ dpiV_XO` generated from `oneBitHeads`, optional ignorance and full support positivity
hold, $0 \le I_{\mathcal{V}}(Y; O \mid X)$, and
$I_{\mathcal{V}}(Y; O \mid X) < I_{\mathcal{V}}(Y; Z \mid X)$. -/
theorem vInfo_not_dpi :
    dpiV_X.Nonempty ∧ dpiV_XZ.Nonempty ∧ dpiV_XO.Nonempty ∧
      (∀ h ∈ dpiV_X, (fun _ x ↦ h x) ∈ dpiV_XZ) ∧
      (∀ h ∈ dpiV_X, (fun x _ ↦ h x) ∈ dpiV_XO) ∧
      (∀ h ∈ dpiV_X, ∀ ω, dpiPolicy.jointPMF dpiG ω ≠ 0 → h (rvX ω) (rvY ω) ≠ 0) ∧
      (∀ m ∈ dpiV_XZ, ∀ ω, dpiPolicy.jointPMF dpiG ω ≠ 0 → m (rvZ ω) (rvX ω) (rvY ω) ≠ 0) ∧
      (∀ w ∈ dpiV_XO, ∀ ω, dpiPolicy.jointPMF dpiG ω ≠ 0 → w (rvX ω) (rvO ω) (rvY ω) ≠ 0) ∧
      (∀ ω, dpiPolicy.jointPMF dpiG ω ≠ 0 → rvZ ω = dpiParityMap (rvX ω) (rvO ω)) ∧
      (dpiPolicy.jointPMF dpiG).toMeasure.real
        {ω | rvZ ω = dpiParityMap (rvX ω) (rvO ω)} = 1 ∧
      0 ≤ condVInfoOutputLogLoss dpiPolicy dpiG dpiV_X dpiV_XO ∧
      condVInfoOutputLogLoss dpiPolicy dpiG dpiV_X dpiV_XO <
        condVInfoCoTLogLoss dpiPolicy dpiG dpiV_X dpiV_XZ := by
  have hsuppZ : ∀ ω, dpiPolicy.jointPMF dpiG ω ≠ 0 →
      rvZ ω = dpiParityMap (rvX ω) (rvO ω) := by
    rintro ⟨x, z, o, y⟩ hne
    have htr := (ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)).ne'
    rw [dpiPolicy_jointPMF_apply] at htr; split_ifs at htr with hcond
    · rw [rvZ_def, rvX_def, rvO_def, dpiParityMap]; exact hcond.1.symm
    · exact (htr rfl).elim
  refine ⟨⟨_, unif_mem_dpiV_X⟩, ⟨_, mGood_mem_dpiV_XZ⟩, ⟨_, unif_mem_dpiV_XO⟩,
    dpiV_X_subset_dpiV_XZ, dpiV_X_subset_dpiV_XO, ?_, ?_, ?_, hsuppZ, ?_, ?_, ?_⟩
  · rintro h ⟨head, hhead, φ, _, rfl⟩ ω _
    rcases hhead with rfl | ⟨f, rfl⟩
    · simp [PMF.uniformFintype_apply]
    · exact dpiBias_ne_zero _ _
  · rintro m ⟨head, hhead, φ, _, hmeq⟩ ω _
    have hval : m (rvZ ω) (rvX ω) = head (φ (rvZ ω, rvX ω)) := congrFun hmeq (rvZ ω, rvX ω)
    rw [hval]; rcases hhead with rfl | ⟨f, rfl⟩
    · simp [PMF.uniformFintype_apply]
    · exact dpiBias_ne_zero _ _
  · rintro w ⟨head, hhead, φ, _, hweq⟩ ω _
    have hval : w (rvX ω) (rvO ω) = head (φ (rvX ω, rvO ω)) := congrFun hweq (rvX ω, rvO ω)
    rw [hval]; rcases hhead with rfl | ⟨f, rfl⟩
    · simp [PMF.uniformFintype_apply]
    · exact dpiBias_ne_zero _ _
  · have h1 : (dpiPolicy.jointPMF dpiG).toMeasure
        {ω | rvZ ω = dpiParityMap (rvX ω) (rvO ω)} = 1 :=
      (PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.of_discrete).2
        fun ω hω ↦ hsuppZ ω ((PMF.mem_support_iff _ _).1 hω)
    rw [Measure.real_def, h1]; simp
  · rw [condVInfoOutputLogLoss_dpiPolicy_eq_zero]
  · rw [condVInfoOutputLogLoss_dpiPolicy_eq_zero, condVInfoCoTLogLoss_dpiPolicy_eq_log]
    exact Real.log_pos (by norm_num)

/-- Non-vacuity of `practicalCoT_surpasses_output` on `dpiPolicy`, `dpiG`, and the shared 1-bit
observer classes with positive separation $\gamma = \log(3 / 2) > 0$. -/
theorem practicalCoT_surpasses_output_nonvacuous :
    ∃ (q : Unit → Bool → PMF (Bool × Bool)) (v : OutputMonitor (Bool × Bool) Unit Bool)
      (w : PracticalOutputMonitor Unit (Bool × Bool) Bool) (γ : ℝ),
      0 < γ ∧ dpiV_X.Nonempty ∧ dpiV_XZ.Nonempty ∧ w ∈ dpiV_XO ∧
      (∀ ω, dpiPolicy.jointPMF dpiG ω ≠ 0 →
        approxCoTMonitor q v (rvZ ω) (rvX ω) (rvY ω) ≠ 0) ∧
      (∀ ω, dpiPolicy.jointPMF dpiG ω ≠ 0 → w (rvX ω) (rvO ω) (rvY ω) ≠ 0) ∧
      (∀ h ∈ dpiV_X, ∀ ω, dpiPolicy.jointPMF dpiG ω ≠ 0 → h (rvX ω) (rvY ω) ≠ 0) ∧
      (∀ m ∈ dpiV_XZ, ∀ ω, dpiPolicy.jointPMF dpiG ω ≠ 0 →
        m (rvZ ω) (rvX ω) (rvY ω) ≠ 0) ∧
      (∀ u ∈ dpiV_XO, ∀ ω, dpiPolicy.jointPMF dpiG ω ≠ 0 →
        u (rvX ω) (rvO ω) (rvY ω) ≠ 0) ∧
      cotExcessRisk dpiPolicy dpiG dpiV_XZ (approxCoTMonitor q v) +
        outputExcessRisk dpiPolicy dpiG dpiV_XO w + γ ≤
        condVInfoCoTLogLoss dpiPolicy dpiG dpiV_X dpiV_XZ -
          condVInfoOutputLogLoss dpiPolicy dpiG dpiV_X dpiV_XO ∧
      expectedLogLossCoT dpiPolicy dpiG (approxCoTMonitor q v) ≤
        expectedLogLossOutput dpiPolicy dpiG w - γ := by
  let q := dpiPolicy.outputKernel
  let v : OutputMonitor (Bool × Bool) Unit Bool := fun o _ ↦ dpiBias (xor o.1 o.2)
  let w : PracticalOutputMonitor Unit (Bool × Bool) Bool := fun _ _ ↦ PMF.uniformFintype Bool
  have happrox : approxCoTMonitor q v = fun z _ ↦ dpiBias z := by
    ext z x y
    rw [approxCoTMonitor_apply_fintype]; simp only [q, v, dpiPolicy, PMF.map_apply]
    simp_rw [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, PMF.uniformFintype_apply]
    cases z <;> cases y <;> simp only [Bool.bne_false, ↓reduceIte, Fintype.card_bool,
      Nat.cast_ofNat, bne_self_eq_false, Prod.mk.injEq, Bool.true_eq_false, and_self, add_zero,
      Bool.false_eq_true, and_false, and_true, zero_mul, Bool.bne_true, Bool.not_false,
      zero_add] <;>
      (rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul])
  have hcot : cotExcessRisk dpiPolicy dpiG dpiV_XZ (approxCoTMonitor q v) = 0 := by
    rw [cotExcessRisk_def, happrox, inf_expectedLogLossCoT_dpiV_XZ,
      expectedLogLossCoT_def, expectedCoTScore_def, dpi_sum_joint]
    simp_rw [rvZ_def, rvY_def, logLoss_dpiBias]; norm_num; ring
  have hout : outputExcessRisk dpiPolicy dpiG dpiV_XO w = 0 := by
    rw [outputExcessRisk_def, inf_expectedLogLossOutput_dpiV_XO,
      expectedLogLossOutput_def, expectedOutputScore_def, dpi_sum_joint]
    simp_rw [rvY_def, w, logLoss_unif_bool]; ring
  have hgap_res : cotExcessRisk dpiPolicy dpiG dpiV_XZ (approxCoTMonitor q v) +
      outputExcessRisk dpiPolicy dpiG dpiV_XO w + Real.log (3 / 2) ≤
      condVInfoCoTLogLoss dpiPolicy dpiG dpiV_X dpiV_XZ -
        condVInfoOutputLogLoss dpiPolicy dpiG dpiV_X dpiV_XO := by
    rw [hcot, hout, condVInfoCoTLogLoss_dpiPolicy_eq_log, condVInfoOutputLogLoss_dpiPolicy_eq_zero]
    linarith
  rcases vInfo_not_dpi with ⟨hVX, hVXZ, _, _, _, hX, hXZ, hXO, _, _, _, _⟩
  refine ⟨q, v, w, Real.log (3 / 2), Real.log_pos (by norm_num), hVX, hVXZ, unif_mem_dpiV_XO,
    ?_, fun _ _ ↦ ?_, hX, hXZ, hXO, hgap_res,
    practicalCoT_surpasses_output dpiPolicy dpiG dpiV_X dpiV_XZ dpiV_XO q v w
      (Real.log (3 / 2)) unif_mem_dpiV_XO hgap_res⟩
  · intro ω _; rw [happrox]; exact dpiBias_ne_zero _ _
  · simp [w, PMF.uniformFintype_apply]

end DPICounterexample
end PredictiveVInfo

section FanoAndAlphaMonitorability

/-- Uncertainty threshold $T_\alpha := h_b(1 - \alpha) + (1 - \alpha)\log(\kappa - 1)$. -/
def fanoThreshold (κ : ℕ) (α : ℝ) : ℝ :=
  Real.binEntropy (1 - α) + (1 - α) * Real.log ((κ : ℝ) - 1)
/-- Formula unfolding `fanoThreshold`. -/
theorem fanoThreshold_def (κ : ℕ) (α : ℝ) :
    fanoThreshold κ α = Real.binEntropy (1 - α) + (1 - α) * Real.log ((κ : ℝ) - 1) := by rfl

/-- Identification of `fanoThreshold` with Mathlib's $q$-ary entropy `Real.qaryEntropy`. -/
theorem fanoThreshold_eq_qaryEntropy (κ : ℕ) (α : ℝ) :
    fanoThreshold κ α = Real.qaryEntropy κ (1 - α) := by
  let g : ℝ → ℝ := fun x ↦ Real.qaryEntropy κ x - Real.binEntropy x - x * Real.log ((κ : ℝ) - 1)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hc : ∀ {s : Set ℝ}, Convex ℝ s → (∀ x ∈ interior s, x ≠ 0 ∧ x ≠ 1) →
      ∀ {x y}, x ∈ s → y ∈ s → g x = g y := fun {s} hs hi {x y} hx hy ↦ by
    have hd : ∀ z ∈ interior s, HasDerivAt g 0 z := fun z hz ↦
      (((Real.hasDerivAt_qaryEntropy (q := κ) (hi z hz).1 (hi z hz).2).fun_sub
        (Real.hasDerivAt_binEntropy (hi z hz).1 (hi z hz).2)).fun_sub
        ((hasDerivAt_id z).mul_const (Real.log ((κ : ℝ) - 1)))).congr_deriv (by ring)
    have hd' : DifferentiableOn ℝ g (interior s) :=
      fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt
    have hm := monotoneOn_of_deriv_nonneg hs hg.continuousOn hd' fun z hz ↦ (hd z hz).deriv.ge
    have ha := antitoneOn_of_deriv_nonpos hs hg.continuousOn hd' fun z hz ↦ (hd z hz).deriv.le
    exact (le_total x y).elim (fun h ↦ le_antisymm (hm hx hy h) (ha hx hy h))
      fun h ↦ le_antisymm (ha hy hx h) (hm hy hx h)
  suffices g (1 - α) = 0 by rw [fanoThreshold_def]; dsimp [g] at this; linarith
  rcases le_or_gt (1 - α) 0 with h0 | h0
  · exact (hc (convex_Iic 0) (fun x hx ↦ by
      rw [interior_Iic, Set.mem_Iio] at hx; exact ⟨hx.ne, (hx.trans zero_lt_one).ne⟩)
      (y := 0) h0 (Set.mem_Iic.2 le_rfl)).trans (by simp [g])
  rcases le_or_gt (1 - α) 1 with h1 | h1
  · exact (hc (convex_Icc 0 1) (fun x hx ↦ by
      rw [interior_Icc, Set.mem_Ioo] at hx; exact ⟨hx.1.ne', hx.2.ne⟩)
      ⟨h0.le, h1⟩ ⟨le_rfl, zero_le_one⟩).trans (by simp [g])
  · exact (hc (convex_Ici 1) (fun x hx ↦ by
      rw [interior_Ici, Set.mem_Ioi] at hx; exact ⟨(zero_lt_one.trans hx).ne', hx.ne'⟩)
      (y := 1) (Set.mem_Ici.2 h1.le) (Set.mem_Ici.2 le_rfl)).trans (by simp [g])

/-- For `2 ≤ κ`, `fanoThreshold κ` is strictly decreasing on $[1/\kappa, 1]$. -/
theorem fanoThreshold_strictAntiOn {κ : ℕ} (hκ : 2 ≤ κ) :
    StrictAntiOn (fanoThreshold κ) (Set.Icc ((κ : ℝ)⁻¹) 1) := fun _ h₁ _ h₂ hlt ↦ by
  rw [fanoThreshold_eq_qaryEntropy, fanoThreshold_eq_qaryEntropy]
  exact Real.qaryEntropy_strictMonoOn hκ ⟨sub_nonneg.2 h₂.2, by linarith [h₂.1, one_div (κ : ℝ)]⟩
    ⟨sub_nonneg.2 h₁.2, by linarith [h₁.1, one_div (κ : ℝ)]⟩ (by linarith)

/-- For `2 ≤ κ`, `fanoThreshold κ` is antitone on $[1/\kappa, 1]$. -/
theorem fanoThreshold_antitoneOn {κ : ℕ} (hκ : 2 ≤ κ) :
    AntitoneOn (fanoThreshold κ) (Set.Icc ((κ : ℝ)⁻¹) 1) :=
  (fanoThreshold_strictAntiOn hκ).antitoneOn

section MeasurableHelpers
variable {𝒳 𝒵 𝒪 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
  [MeasurableSpace 𝒪] [MeasurableSpace 𝒴]
private lemma measurable_rvX : Measurable (rvX : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒳) :=
  (funext rvX_def).symm ▸ measurable_fst
private lemma measurable_rvZ : Measurable (rvZ : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒵) :=
  (funext rvZ_def).symm ▸ measurable_fst.comp measurable_snd
private lemma measurable_rvY : Measurable (rvY : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒴) :=
  (funext rvY_def).symm ▸ measurable_snd.comp (measurable_snd.comp measurable_snd)
end MeasurableHelpers

private lemma measureReal_ne_eq_one_sub {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableEq 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {u v : Ω → 𝒴} (hu : Measurable u) (hv : Measurable v) :
    P.real {ω | u ω ≠ v ω} = 1 - P.real {ω | u ω = v ω} := by
  rw [show {ω : Ω | u ω ≠ v ω} = ({ω : Ω | u ω = v ω})ᶜ from rfl,
    measureReal_compl (measurableSet_eq_fun hu hv), probReal_univ]

/-- **Fano's Inequality** for CoT estimators
$\hat{Y} : \mathcal{Z} \to \mathcal{X} \to \mathcal{Y}$ with $|\mathcal{Y}| \ge 2$. -/
theorem fano_inequality_cot {𝒳 𝒵 𝒪 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] [MeasurableSpace 𝒪] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (hcard : 2 ≤ Fintype.card 𝒴)
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (yHat : 𝒵 → 𝒳 → 𝒴) :
    let P := (π.jointPMF g).toMeasure
    let α := P.real {ω | yHat (rvZ ω) (rvX ω) = rvY ω}
    condEntropyRVReal rvY (fun ω ↦ (rvZ ω, rvX ω)) P ≤
      Real.binEntropy (1 - α) + (1 - α) * Real.log ((Fintype.card 𝒴 : ℝ) - 1) := by
  intro P α
  let gHat : 𝒵 × 𝒳 → 𝒴 := fun p ↦ yHat p.1 p.2
  have hZX : Measurable (fun ω : 𝒳 × 𝒵 × 𝒪 × 𝒴 ↦ (rvZ ω, rvX ω)) :=
    measurable_rvZ.prodMk measurable_rvX
  have herr : P.real {ω | yHat (rvZ ω) (rvX ω) ≠ rvY ω} = 1 - α :=
    measureReal_ne_eq_one_sub P ((Measurable.of_discrete (f := gHat)).comp hZX) measurable_rvY
  have hf := condEntropyRVReal_le_binEntropy_add_mul_log hcard
    measurable_rvY.aemeasurable hZX.aemeasurable (Measurable.of_discrete (f := gHat)) (P := P)
  dsimp only [gHat] at hf; rwa [herr] at hf

section MonitorabilityFano

variable {𝒳 𝒵 𝒪 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒵] [Finite 𝒪] [Fintype 𝒴] [Nonempty 𝒴]
  [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵]
  [MeasurableSingletonClass 𝒵] [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
  [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]

/-- **Necessary CMI Threshold for $\alpha_{\mathrm{CoT}}$-Accurate CoT Monitor**:
if $\mathrm{Acc}(m_g^\pi) \ge \alpha$ for $\alpha \in [1/|\mathcal{Y}|, 1]$, then
$I_\pi(Y; Z \mid X) \ge H_\pi(Y \mid X) - T_\alpha$. -/
theorem cmi_ge_condEntropy_sub_fanoThreshold (hcard : 2 ≤ Fintype.card 𝒴)
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) {α : ℝ}
    (hα_mem : α ∈ Set.Icc ((Fintype.card 𝒴 : ℝ)⁻¹) 1)
    (hα_le : α ≤ cotMonitorAccuracy π g (bayesOptimalCoTMonitor π g)) :
    condEntropyRVReal rvY rvX (π.jointPMF g).toMeasure - fanoThreshold (Fintype.card 𝒴) α ≤
      condMutualInfoRVReal rvY rvZ rvX (π.jointPMF g).toMeasure := by
  let P := (π.jointPMF g).toMeasure
  have hfano : condEntropyRVReal rvY (fun ω ↦ (rvZ ω, rvX ω)) P ≤
      fanoThreshold (Fintype.card 𝒴) (cotMonitorAccuracy π g (bayesOptimalCoTMonitor π g)) := by
    rw [fanoThreshold_def, cotMonitorAccuracy_eq_prob π g (bayesOptimalCoTMonitor π g)]
    exact fano_inequality_cot hcard π g (fun z x ↦ pmfArgmax (bayesOptimalCoTMonitor π g z x))
  have hmono := fanoThreshold_antitoneOn hcard hα_mem
    ⟨inv_card_le_bayesOptimalCoTAccuracy π g,
      (cotMonitorAccuracy_mem_Icc π g (bayesOptimalCoTMonitor π g)).2⟩ hα_le
  have hcmi := condMutualInfoRVReal_eq_cond_sub
    (measurable_rvY (𝒳 := 𝒳) (𝒵 := 𝒵) (𝒪 := 𝒪) (𝒴 := 𝒴)).aemeasurable
    measurable_rvZ.aemeasurable measurable_rvX.aemeasurable (P := P)
  linarith

/-- **Positive uplift from Fano threshold strict inequality**:
whenever $\alpha \in [1/|\mathcal{Y}|, 1]$, $\alpha \le \mathrm{Acc}(m_g^\pi)$, and
$T_\alpha < H_\pi(Y \mid X)$, we have $\alpha_{\mathrm{Prompt}} < \alpha$ and $\delta > 0$. -/
theorem uplift_pos_of_fanoThreshold_lt (hcard : 2 ≤ Fintype.card 𝒴)
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) {α : ℝ}
    (hα_mem : α ∈ Set.Icc ((Fintype.card 𝒴 : ℝ)⁻¹) 1)
    (hα_le : α ≤ cotMonitorAccuracy π g (bayesOptimalCoTMonitor π g))
    (hlt : fanoThreshold (Fintype.card 𝒴) α <
      condEntropyRVReal rvY rvX (π.jointPMF g).toMeasure) :
    promptMonitorAccuracy π g (bayesOptimalPromptMonitor π g) < α ∧ 0 < uplift π g := by
  let P := (π.jointPMF g).toMeasure
  let pHat : 𝒳 → 𝒴 := fun x ↦ pmfArgmax (bayesOptimalPromptMonitor π g x)
  let αp := promptMonitorAccuracy π g (bayesOptimalPromptMonitor π g)
  have herr : P.real {ω | pHat (rvX ω) ≠ rvY ω} = 1 - αp := by
    rw [show αp = P.real {ω | pHat (rvX ω) = rvY ω} from
      promptMonitorAccuracy_eq_prob π g (bayesOptimalPromptMonitor π g)]
    exact measureReal_ne_eq_one_sub P
      ((Measurable.of_discrete (f := pHat)).comp measurable_rvX) measurable_rvY
  have hfano_p : condEntropyRVReal rvY rvX P ≤ fanoThreshold (Fintype.card 𝒴) αp := by
    rw [fanoThreshold_def, ← herr]
    exact condEntropyRVReal_le_binEntropy_add_mul_log hcard measurable_rvY.aemeasurable
      measurable_rvX.aemeasurable (Measurable.of_discrete (f := pHat)) (P := P)
  have hαp_lt : αp < α := by
    by_contra hle; rw [not_lt] at hle
    exact (hlt.trans_le hfano_p).not_ge (fanoThreshold_antitoneOn hcard hα_mem
      ⟨inv_card_le_bayesOptimalPromptAccuracy π g,
        (promptMonitorAccuracy_mem_Icc π g (bayesOptimalPromptMonitor π g)).2⟩ hle)
  refine ⟨hαp_lt, ?_⟩
  rw [uplift_def]; change 0 < cotMonitorAccuracy π g (bayesOptimalCoTMonitor π g) - αp; linarith

end MonitorabilityFano

section RemarkDisproof

private def fin3RealPMF (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) : PMF (Fin 3) :=
  PMF.ofFintype (fun i : Fin 3 ↦ ENNReal.ofReal (if i = 0 then a else if i = 1 then b else c))
    (by rw [Fin.sum_univ_three]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
        rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc, hsum,
          ENNReal.ofReal_one])
private lemma fin3RealPMF_toReal (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) (i : Fin 3) :
    (fin3RealPMF a b c ha hb hc hsum i).toReal =
      if i = 0 then a else if i = 1 then b else c := by
  rw [fin3RealPMF, PMF.ofFintype_apply]; fin_cases i <;> simp [ENNReal.toReal_ofReal, ha, hb, hc]

private def fin3Policy : AutoregressivePolicy Unit Bool (Fin 3) where
  promptDist := PMF.pure ()
  cotKernel _ := PMF.uniformFintype Bool
  outputKernel _ z :=
    if z then fin3RealPMF (2 / 5) (3 / 5) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
    else fin3RealPMF (4 / 5) (1 / 5) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
private def fin3G : OutputMonitor (Fin 3) Unit (Fin 3) := fun o _ ↦ PMF.pure o

private lemma fin3_bayesCoT_toReal (z : Bool) (y : Fin 3) :
    (bayesOptimalCoTMonitor fin3Policy fin3G z () y).toReal =
      (fin3Policy.outputKernel () z y).toReal := by
  rw [bayesOptimalCoTMonitor_apply_toReal,
    Finset.sum_eq_single_of_mem y (Finset.mem_univ y) fun o _ ho ↦ by simp [fin3G, ho.symm]]
  simp [fin3G]
private lemma fin3_bayesPrompt_toReal (y : Fin 3) :
    (bayesOptimalPromptMonitor fin3Policy fin3G () y).toReal =
      if y = 0 then 3 / 5 else if y = 1 then 2 / 5 else 0 := by
  rw [bayesOptimalPromptMonitor_apply_toReal, Fintype.sum_bool]
  simp_rw [fin3_bayesCoT_toReal, fin3Policy, PMF.uniformFintype_apply]
  fin_cases y <;> simp [fin3RealPMF_toReal] <;> norm_num
private lemma pmfArgmax_fin3 {p : PMF (Fin 3)} {i₀ : Fin 3} {m : ℝ}
    (hle : ∀ y : Fin 3, (p y).toReal ≤ m) (hi₀ : (p i₀).toReal = m) :
    (p (pmfArgmax p)).toReal = m := le_antisymm (hle _) (hi₀ ▸ le_apply_pmfArgmax p i₀)
private lemma fin3_cotAccuracy :
    cotMonitorAccuracy fin3Policy fin3G (bayesOptimalCoTMonitor fin3Policy fin3G) = 7 / 10 := by
  have hmax : ∀ z : Bool, (bayesOptimalCoTMonitor fin3Policy fin3G z ()
      (pmfArgmax (bayesOptimalCoTMonitor fin3Policy fin3G z ()))).toReal =
      if z then 3 / 5 else 4 / 5 := fun z ↦ pmfArgmax_fin3 (i₀ := if z then 1 else 0)
    (fun y ↦ by
      rw [fin3_bayesCoT_toReal]; cases z <;> simp only [fin3Policy] <;>
        fin_cases y <;> simp [fin3RealPMF_toReal] <;> norm_num)
    (by rw [fin3_bayesCoT_toReal]; cases z <;> simp [fin3Policy, fin3RealPMF_toReal])
  rw [cotMonitorAccuracy_def, Fintype.univ_punit, Finset.sum_singleton, Fintype.sum_bool,
    hmax true, hmax false]
  simp [AutoregressivePolicy.xzPMF_apply, fin3Policy, PMF.uniformFintype_apply]; norm_num
private lemma fin3_promptAccuracy :
    promptMonitorAccuracy fin3Policy fin3G (bayesOptimalPromptMonitor fin3Policy fin3G) =
      3 / 5 := by
  have hmax : (bayesOptimalPromptMonitor fin3Policy fin3G ()
      (pmfArgmax (bayesOptimalPromptMonitor fin3Policy fin3G ()))).toReal = 3 / 5 :=
    pmfArgmax_fin3 (i₀ := 0) (fun y ↦ by rw [fin3_bayesPrompt_toReal]; fin_cases y <;> norm_num)
      (by rw [fin3_bayesPrompt_toReal]; norm_num)
  rw [promptMonitorAccuracy_def, Fintype.univ_punit, Finset.sum_singleton, hmax]
  simp [fin3Policy]
private lemma fin3_binEntropy_three_fifths_lt_fanoThreshold :
    Real.binEntropy (3 / 5) < fanoThreshold (Fintype.card (Fin 3)) (7 / 10) := by
  have hm (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (h : c = a * b) :
      Real.log c = Real.log a + Real.log b := h ▸ Real.log_mul ha.ne' hb.ne'
  have h1 := Real.log_le_sub_one_of_pos (x := (3 / 4 : ℝ)) (by norm_num)
  have h2 := Real.log_le_sub_one_of_pos (x := (2 / 3 : ℝ)) (by norm_num)
  have h3 := Real.log_le_sub_one_of_pos (x := (6 / 5 : ℝ)) (by norm_num)
  have h7 := Real.log_le_sub_one_of_pos (x := (7 / 5 : ℝ)) (by norm_num)
  have hm1 := hm (3 / 4) (2 / 3) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hm3 := hm (2 ^ (-2 : ℤ)) (6 / 5) (3 / 10) (by positivity) (by norm_num) (by norm_num)
  have hm7 := hm (1 / 2) (7 / 5) (7 / 10) (by norm_num) (by norm_num) (by norm_num)
  rw [one_div, Real.log_inv] at hm1 hm7; rw [Real.log_zpow] at hm3
  have hbin_lt : Real.binEntropy (3 / 5) < Real.log 2 :=
    Real.binEntropy_lt_log_two.2 (by norm_num)
  have hfano_lb : Real.log 2 + 1 / 100 ≤ fanoThreshold (Fintype.card (Fin 3)) (7 / 10) := by
    rw [fanoThreshold_def, Fintype.card_fin, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.negMulLog, Real.negMulLog]; norm_num at *; linarith
  linarith

/-- **Concrete counterexample to $T_\alpha < H_\pi(Y \mid X)$ from positive uplift**:
on `Fin 3`, there exists a policy $\pi$ and output monitor $g$ with Bayes-optimal CoT accuracy
$\alpha_{\mathrm{CoT}} = 7/10 \in [1/3, 1]$ and strictly positive uplift $\delta = 1/10 > 0$, yet
$H_\pi(Y \mid X) \le T_{7/10}$. -/
theorem exists_positive_uplift_with_condEntropy_le_fanoThreshold :
    ∃ (π : AutoregressivePolicy Unit Bool (Fin 3)) (g : OutputMonitor (Fin 3) Unit (Fin 3)),
      cotMonitorAccuracy π g (bayesOptimalCoTMonitor π g) = 7 / 10 ∧
        (7 / 10 : ℝ) ∈ Set.Icc ((Fintype.card (Fin 3) : ℝ)⁻¹) 1 ∧
        uplift π g = 1 / 10 ∧ 0 < uplift π g ∧
        condEntropyRVReal rvY rvX (π.jointPMF g).toMeasure ≤
          fanoThreshold (Fintype.card (Fin 3)) (7 / 10) := by
  have hu : uplift fin3Policy fin3G = 1 / 10 := by
    rw [uplift_def, fin3_cotAccuracy, fin3_promptAccuracy]; norm_num
  refine ⟨fin3Policy, fin3G, fin3_cotAccuracy,
    by rw [Fintype.card_fin]; constructor <;> norm_num, hu, by linarith, ?_⟩
  let P := (fin3Policy.jointPMF fin3G).toMeasure
  have hcond : condEntropyRVReal rvY rvX P = shannonEntropyRVReal rvY P := by
    rw [show (rvX : Unit × Bool × Fin 3 × Fin 3 → Unit) = fun _ ↦ () from funext fun _ ↦ rfl]
    exact condEntropyRVReal_const_right () measurable_rvY.aemeasurable
  have hmarg : ∀ y : Fin 3, (P.map rvY).real {y} =
      if y = 0 then 3 / 5 else if y = 1 then 2 / 5 else 0 := fun y ↦ by
    classical
    rw [Measure.real_def, Measure.map_apply measurable_rvY (measurableSet_singleton y),
      PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ ne_top_of_le_ne_top
        (PMF.apply_ne_top _ _) (Set.indicator_le_self _ _ _), Fintype.sum_prod_type,
      Fintype.univ_punit, Finset.sum_singleton, Fintype.sum_prod_type, Fintype.sum_bool]
    have hterm : ∀ z : Bool, (∑ p : Fin 3 × Fin 3,
        ((rvY ⁻¹' {y}).indicator (fin3Policy.jointPMF fin3G) ((), z, p)).toReal) =
        (fin3Policy.cotKernel () z).toReal * (fin3Policy.outputKernel () z y).toReal := fun z ↦ by
      rw [Finset.sum_eq_single_of_mem (y, y) (Finset.mem_univ _)]
      · simp [rvY_def, AutoregressivePolicy.jointPMF_apply, fin3G, fin3Policy, ENNReal.toReal_mul]
      · rintro ⟨o, y'⟩ _ hne; by_cases hy' : y' = y
        · have ho : o ≠ y := fun h ↦ hne (hy' ▸ congrArg (·, y) h)
          simp [hy', rvY_def, AutoregressivePolicy.jointPMF_apply, fin3G, ho.symm]
        · simp [rvY_def, hy']
    rw [hterm true, hterm false]
    simp only [fin3Policy, PMF.uniformFintype_apply, ENNReal.toReal_inv]
    fin_cases y <;> simp [fin3RealPMF_toReal] <;> norm_num
  have hent : shannonEntropyRVReal rvY P = Real.binEntropy (3 / 5) := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fin.sum_univ_three,
      hmarg 0, hmarg 1, hmarg 2]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Real.negMulLog_zero, add_zero]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; norm_num
  rw [hcond, hent]; exact fin3_binEntropy_three_fifths_lt_fanoThreshold.le

/-- **Universal refutation of $T_\alpha < H_\pi(Y \mid X)$ from positive uplift**:
even when $\alpha = \mathrm{Acc}(m_g^\pi) \in [1/|\mathcal{Y}|, 1]$, positive uplift
$\delta > 0$ does not imply $T_\alpha < H_\pi(Y \mid X)$. -/
theorem not_forall_fanoThreshold_lt_of_uplift_pos :
    ¬ ∀ (π : AutoregressivePolicy Unit Bool (Fin 3)) (g : OutputMonitor (Fin 3) Unit (Fin 3))
      (α : ℝ), α ∈ Set.Icc ((Fintype.card (Fin 3) : ℝ)⁻¹) 1 →
      α = cotMonitorAccuracy π g (bayesOptimalCoTMonitor π g) →
      0 < uplift π g →
      fanoThreshold (Fintype.card (Fin 3)) α <
        condEntropyRVReal rvY rvX (π.jointPMF g).toMeasure := by
  intro h
  obtain ⟨π, g, hacc, hmem, _, hup, hle⟩ :=
    exists_positive_uplift_with_condEntropy_le_fanoThreshold
  have hlt := h π g (7 / 10) hmem hacc.symm hup
  linarith

end RemarkDisproof
end FanoAndAlphaMonitorability
end Papers.arxiv_2602_18297
end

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
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Papers.arxiv_2602_18297.Defs
public import Papers.arxiv_2602_18297.NecessaryConditions

import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Papers.arxiv_2602_18297.GapBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Oracle RL, Label-Free Mutual Information Proxy, GRPO-InfoMax, and InfoNCE Bounds

Formalizes Section 3 and Appendix J of Anwar et al. (`arXiv:2602.18297v2`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Section 3.2: `oracleReward`, `overallOracleReward`,
  `expectedOracleReward`, and `expectedOracleReward_eq_two_mul_prob_sub_one`.
- Section 3.1: `cmi_output_cot_given_label_prompt_le_min`,
  `cmi_output_cot_le_label_add_min_condEntropy`.
- Section 3.1 & Appendix B.2.2: `marginalLikelihoodEst`, `miEst`,
  `miReward`, `overallMIReward`, `grpoGroupReturns`, `grpoGroupMean`, `grpoGroupAdvantage`.
- Appendix J.2 (Prop J.1 `\label{prop:equivalence_infonce}`, Cor J.2 `\label{cor:lower_bound}`,
  Cor J.3 `\label{cor:bias_variance}` Part 1): `condInfoNCE`, `miEst_eq_condInfoNCE`,
  `groupRolloutPMF`, `expectedMIEst`, `integral_miEst_eq_expectedMIEst`, `miEst_le_log_card`,
  `expectedMIEst_le_log_card`, `expectedMIEst_le_cmi`.

See `InfoNCEVariance.lean` for variance results (`cor:bias_variance` Part 2 and Efron–Stein).

## Formalization notes
None in the results formalized here (see `InfoNCEVariance.lean` for Corollary J.3 Part 2).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory InformationTheory

namespace Papers.arxiv_2602_18297

section OracleRL

variable {𝒳 𝒵 𝒪 𝒴 : Type*}

/-- Binary oracle reward signal $R_{\mathrm{Oracle}}(o, z, x) \in \{-1, +1\}$ comparing the
point prediction of a fixed CoT monitor `m` against an oracle output monitor `g`. -/
def oracleReward [Fintype 𝒴] [Nonempty 𝒴]
    (g : OutputMonitor 𝒪 𝒳 𝒴) (m : CoTMonitor 𝒵 𝒳 𝒴) (o : 𝒪) (z : 𝒵) (x : 𝒳) : ℝ :=
  by classical exact if pmfArgmax (m z x) = pmfArgmax (g o x) then 1 else -1

/-- Unfolding `oracleReward` with explicit decidable equality on `𝒴`. -/
theorem oracleReward_def [Fintype 𝒴] [Nonempty 𝒴] [DecidableEq 𝒴]
    (g : OutputMonitor 𝒪 𝒳 𝒴) (m : CoTMonitor 𝒵 𝒳 𝒴) (o : 𝒪) (z : 𝒵) (x : 𝒳) :
    oracleReward g m o z x = if pmfArgmax (m z x) = pmfArgmax (g o x) then 1 else -1 := by
  by_cases h : pmfArgmax (m z x) = pmfArgmax (g o x) <;> simp [oracleReward, h]

/-- `oracleReward` equals `1` if and only if the monitor predictions match. -/
theorem oracleReward_eq_one_iff [Fintype 𝒴] [Nonempty 𝒴]
    (g : OutputMonitor 𝒪 𝒳 𝒴) (m : CoTMonitor 𝒵 𝒳 𝒴) (o : 𝒪) (z : 𝒵) (x : 𝒳) :
    oracleReward g m o z x = 1 ↔ pmfArgmax (m z x) = pmfArgmax (g o x) := by
  classical
  simp only [oracleReward]; split_ifs with h <;> simp [h]; norm_num

/-- `oracleReward` equals `-1` if and only if the monitor predictions differ. -/
theorem oracleReward_eq_neg_one_iff [Fintype 𝒴] [Nonempty 𝒴]
    (g : OutputMonitor 𝒪 𝒳 𝒴) (m : CoTMonitor 𝒵 𝒳 𝒴) (o : 𝒪) (z : 𝒵) (x : 𝒳) :
    oracleReward g m o z x = -1 ↔ pmfArgmax (m z x) ≠ pmfArgmax (g o x) := by
  classical
  simp only [oracleReward]; split_ifs with h <;> simp [h]; norm_num

/-- The absolute value of `oracleReward` is always `1`. -/
theorem abs_oracleReward_eq_one [Fintype 𝒴] [Nonempty 𝒴]
    (g : OutputMonitor 𝒪 𝒳 𝒴) (m : CoTMonitor 𝒵 𝒳 𝒴) (o : 𝒪) (z : 𝒵) (x : 𝒳) :
    |oracleReward g m o z x| = 1 := by
  classical
  simp only [oracleReward]; split_ifs <;> norm_num

/-- `oracleReward` always lies in `[-1, 1]`. -/
theorem oracleReward_mem_Icc [Fintype 𝒴] [Nonempty 𝒴]
    (g : OutputMonitor 𝒪 𝒳 𝒴) (m : CoTMonitor 𝒵 𝒳 𝒴) (o : 𝒪) (z : 𝒵) (x : 𝒳) :
    oracleReward g m o z x ∈ Set.Icc (-1 : ℝ) 1 := by
  classical
  simp only [oracleReward, Set.mem_Icc]; split_ifs <;> norm_num

/-- Augmented oracle RL reward $R_{\mathrm{overall}}(o, z, x) = R_{\mathrm{Task}}(o) +
\mu\, R_{\mathrm{Oracle}}(o, z, x)$. -/
def overallOracleReward [Fintype 𝒴] [Nonempty 𝒴]
    (rTask : 𝒪 → ℝ) (μ : ℝ) (g : OutputMonitor 𝒪 𝒳 𝒴) (m : CoTMonitor 𝒵 𝒳 𝒴)
    (o : 𝒪) (z : 𝒵) (x : 𝒳) : ℝ :=
  rTask o + μ * oracleReward g m o z x

/-- Formula unfolding `overallOracleReward`. -/
theorem overallOracleReward_def [Fintype 𝒴] [Nonempty 𝒴]
    (rTask : 𝒪 → ℝ) (μ : ℝ) (g : OutputMonitor 𝒪 𝒳 𝒴) (m : CoTMonitor 𝒵 𝒳 𝒴)
    (o : 𝒪) (z : 𝒵) (x : 𝒳) :
    overallOracleReward rTask μ g m o z x = rTask o + μ * oracleReward g m o z x := by rfl

/-- For $\mu \ge 0$, `overallOracleReward` lies within $\pm \mu$ of `rTask o`. -/
theorem overallOracleReward_mem_Icc [Fintype 𝒴] [Nonempty 𝒴]
    (rTask : 𝒪 → ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (g : OutputMonitor 𝒪 𝒳 𝒴) (m : CoTMonitor 𝒵 𝒳 𝒴)
    (o : 𝒪) (z : 𝒵) (x : 𝒳) :
    overallOracleReward rTask μ g m o z x ∈ Set.Icc (rTask o - μ) (rTask o + μ) := by
  have hmem := oracleReward_mem_Icc g m o z x
  rw [Set.mem_Icc] at hmem ⊢; rw [overallOracleReward_def]; constructor <;> nlinarith

/-- Expected oracle reward $\mathbb{E}_{\pi(X, Z, O)}[R_{\mathrm{Oracle}}(O, Z, X)]$. -/
def expectedOracleReward [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴] [Nonempty 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (m : CoTMonitor 𝒵 𝒳 𝒴) : ℝ :=
  ∑ x : 𝒳, ∑ z : 𝒵, ∑ o : 𝒪, (π.xzoPMF (x, z, o)).toReal * oracleReward g m o z x

/-- Formula unfolding `expectedOracleReward`. -/
theorem expectedOracleReward_def [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴] [Nonempty 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (m : CoTMonitor 𝒵 𝒳 𝒴) :
    expectedOracleReward π g m =
      ∑ x : 𝒳, ∑ z : 𝒵, ∑ o : 𝒪, (π.xzoPMF (x, z, o)).toReal * oracleReward g m o z x := by rfl

/-- `expectedOracleReward` always lies in `[-1, 1]`. -/
theorem expectedOracleReward_mem_Icc [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴]
    [Nonempty 𝒴] (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    (m : CoTMonitor 𝒵 𝒳 𝒴) :
    expectedOracleReward π g m ∈ Set.Icc (-1 : ℝ) 1 := by
  have hsum : ∑ x : 𝒳, ∑ z : 𝒵, ∑ o : 𝒪, (π.xzoPMF (x, z, o)).toReal = 1 := by
    simpa only [Fintype.sum_prod_type] using π.xzoPMF.sum_toReal_eq_one
  refine ⟨?_, ?_⟩
  · calc (-1 : ℝ) = ∑ x : 𝒳, ∑ z : 𝒵, ∑ o : 𝒪, (π.xzoPMF (x, z, o)).toReal * (-1) := by
          simp_rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ expectedOracleReward π g m := Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦
          Finset.sum_le_sum fun o _ ↦
            mul_le_mul_of_nonneg_left (oracleReward_mem_Icc g m o z x).1 ENNReal.toReal_nonneg
  · calc expectedOracleReward π g m
        ≤ ∑ x : 𝒳, ∑ z : 𝒵, ∑ o : 𝒪, (π.xzoPMF (x, z, o)).toReal * 1 :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun o _ ↦
            mul_le_mul_of_nonneg_left (oracleReward_mem_Icc g m o z x).2 ENNReal.toReal_nonneg
      _ = 1 := by simp_rw [mul_one, hsum]

/-- When the oracle output monitor is deterministic ($g(o, x) = \delta_{f(o, x)}$),
$\mathbb{E}[R_{\mathrm{Oracle}}(O, Z, X)] = 2\,\mathbb{P}(\hat{Y}_m(Z, X) = Y) - 1$. -/
theorem expectedOracleReward_eq_two_mul_prob_sub_one
    [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (f : 𝒪 → 𝒳 → 𝒴) (m : CoTMonitor 𝒵 𝒳 𝒴) :
    let g : OutputMonitor 𝒪 𝒳 𝒴 := fun o x ↦ PMF.pure (f o x)
    expectedOracleReward π g m =
      2 * (π.jointPMF g).toMeasure.real {ω | pmfArgmax (m (rvZ ω) (rvX ω)) = rvY ω} - 1 := by
  classical
  intro g
  have hargmax : ∀ o x, pmfArgmax (g o x) = f o x := fun o x ↦ by
    by_contra hne
    have hle := le_apply_pmfArgmax (g o x) (f o x)
    simp only [g, PMF.pure_apply, ↓reduceIte, hne, ENNReal.toReal_one, ENNReal.toReal_zero] at hle
    norm_num at hle
  have hprob : (π.jointPMF g).toMeasure.real {ω | pmfArgmax (m (rvZ ω) (rvX ω)) = rvY ω} =
      ∑ x : 𝒳, ∑ z : 𝒵, ∑ o : 𝒪,
        if pmfArgmax (m z x) = f o x then (π.xzoPMF (x, z, o)).toReal else 0 := by
    rw [Measure.real_def, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum (fun ω _ ↦
      ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (Set.indicator_le_self _ _ _))]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦
      Finset.sum_congr rfl fun o _ ↦ ?_
    rw [Finset.sum_eq_single (f o x)]
    · by_cases h : pmfArgmax (m z x) = f o x <;> simp [g, h, rvX_def, rvZ_def, rvY_def,
        AutoregressivePolicy.jointPMF_apply, AutoregressivePolicy.xzoPMF_apply,
        ENNReal.toReal_mul]
    · intro y _ hy; by_cases hm : pmfArgmax (m z x) = y <;>
        simp [g, hm, hy, rvX_def, rvZ_def, rvY_def, AutoregressivePolicy.jointPMF_apply]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  have hsum1 : ∑ x : 𝒳, ∑ z : 𝒵, ∑ o : 𝒪, (π.xzoPMF (x, z, o)).toReal = 1 := by
    simpa only [Fintype.sum_prod_type] using π.xzoPMF.sum_toReal_eq_one
  rw [expectedOracleReward_def, hprob, ← hsum1]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦
    Finset.sum_congr rfl fun o _ ↦ ?_
  rw [oracleReward_def, hargmax]; split_ifs with h <;> ring

end OracleRL

section LabelFreeProxy

variable {𝒳 𝒵 𝒪 𝒴 : Type*}

/-- Nonnegativity and conditional-entropy upper bound on the irrelevant-information gap:
$0 \le I(O; Z \mid Y, X) \le \min\{H(Z \mid X, Y),\, H(O \mid X, Y)\}$. -/
theorem cmi_output_cot_given_label_prompt_le_min
    [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    0 ≤ condMutualInfoRVReal rvO rvZ (fun ω ↦ (rvY ω, rvX ω)) (π.jointPMF g).toMeasure ∧
      condMutualInfoRVReal rvO rvZ (fun ω ↦ (rvY ω, rvX ω)) (π.jointPMF g).toMeasure ≤
        min (condEntropyRVReal rvZ (fun ω ↦ (rvX ω, rvY ω)) (π.jointPMF g).toMeasure)
          (condEntropyRVReal rvO (fun ω ↦ (rvX ω, rvY ω)) (π.jointPMF g).toMeasure) := by
  let P := (π.jointPMF g).toMeasure
  have hO : AEMeasurable (rvO : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒪) P := (measurable_of_countable _).aemeasurable
  have hZ : AEMeasurable (rvZ : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒵) P := (measurable_of_countable _).aemeasurable
  have hYX : AEMeasurable (fun ω : 𝒳 × 𝒵 × 𝒪 × 𝒴 ↦ (rvY ω, rvX ω)) P :=
    (measurable_of_countable _).aemeasurable
  have hXY : AEMeasurable (fun ω : 𝒳 × 𝒵 × 𝒪 × 𝒴 ↦ (rvX ω, rvY ω)) P :=
    (measurable_of_countable _).aemeasurable
  have hswapZ : condEntropyRVReal rvZ (fun ω ↦ (rvY ω, rvX ω)) P =
      condEntropyRVReal rvZ (fun ω ↦ (rvX ω, rvY ω)) P := by
    change condEntropyRVReal rvZ (MeasurableEquiv.prodComm ∘ fun ω ↦ (rvX ω, rvY ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hZ hXY
  have hswapO : condEntropyRVReal rvO (fun ω ↦ (rvY ω, rvX ω)) P =
      condEntropyRVReal rvO (fun ω ↦ (rvX ω, rvY ω)) P := by
    change condEntropyRVReal rvO (MeasurableEquiv.prodComm ∘ fun ω ↦ (rvX ω, rvY ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hO hXY
  refine ⟨condMutualInfoRVReal_nonneg hO hZ hYX, le_min ?_ ?_⟩
  · rw [condMutualInfoRVReal_comm hO hZ hYX, condMutualInfoRVReal_eq_cond_sub hZ hO hYX, hswapZ]
    linarith [condEntropyRVReal_nonneg rvZ (fun ω ↦ (rvO ω, (rvY ω, rvX ω))) P]
  · rw [condMutualInfoRVReal_eq_cond_sub hO hZ hYX, hswapO]
    linarith [condEntropyRVReal_nonneg rvO (fun ω ↦ (rvZ ω, (rvY ω, rvX ω))) P]

/-- **Label-free proxy bound**:
$I(O; Z \mid X) \le I(Y; Z \mid X) + \min\{H(Z \mid X, Y),\, H(O \mid X, Y)\}$. -/
theorem cmi_output_cot_le_label_add_min_condEntropy
    [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    condMutualInfoRVReal rvO rvZ rvX (π.jointPMF g).toMeasure ≤
      condMutualInfoRVReal rvY rvZ rvX (π.jointPMF g).toMeasure +
        min (condEntropyRVReal rvZ (fun ω ↦ (rvX ω, rvY ω)) (π.jointPMF g).toMeasure)
          (condEntropyRVReal rvO (fun ω ↦ (rvX ω, rvY ω)) (π.jointPMF g).toMeasure) := by
  linarith [condMutualInfoRVReal_output_cot_eq_add π g,
    (cmi_output_cot_given_label_prompt_le_min π g).2]

end LabelFreeProxy

section MIEstimatorAndGRPO

variable {𝒳 𝒵 𝒪 : Type*}

/-- Group marginal output likelihood estimator
$\hat{\pi}(o \mid x) := \frac{1}{K} \sum_{k=1}^K \pi(o \mid x, z_k)$. -/
def marginalLikelihoodEst (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (K : ℕ)
    (x : 𝒳) (zs : Fin K → 𝒵) (o : 𝒪) : ℝ :=
  ((K : ℝ))⁻¹ * ∑ k : Fin K, (π.outputKernel x (zs k) o).toReal

/-- Formula unfolding `marginalLikelihoodEst`. -/
theorem marginalLikelihoodEst_def (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (K : ℕ)
    (x : 𝒳) (zs : Fin K → 𝒵) (o : 𝒪) :
    marginalLikelihoodEst π K x zs o =
      ((K : ℝ))⁻¹ * ∑ k : Fin K, (π.outputKernel x (zs k) o).toReal := by rfl

/-- `marginalLikelihoodEst` is always nonnegative. -/
theorem marginalLikelihoodEst_nonneg (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (K : ℕ)
    (x : 𝒳) (zs : Fin K → 𝒵) (o : 𝒪) :
    0 ≤ marginalLikelihoodEst π K x zs o := by
  rw [marginalLikelihoodEst_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg K))
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- For `K ≥ 1`, `marginalLikelihoodEst` is at most `1`. -/
theorem marginalLikelihoodEst_le_one (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ} (hK : 1 ≤ K)
    (x : 𝒳) (zs : Fin K → 𝒵) (o : 𝒪) :
    marginalLikelihoodEst π K x zs o ≤ 1 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  rw [marginalLikelihoodEst_def]
  calc ((K : ℝ))⁻¹ * ∑ k : Fin K, (π.outputKernel x (zs k) o).toReal
      ≤ ((K : ℝ))⁻¹ * ∑ _k : Fin K, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)) (inv_nonneg.2 hKpos.le)
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact inv_mul_cancel₀ hKpos.ne'

/-- Lower bound $\frac{1}{K}\pi(o \mid x, z_i) \le \hat{\pi}(o \mid x)$ from any single sample. -/
theorem inv_card_mul_output_le_marginalLikelihoodEst (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    {K : ℕ} (x : 𝒳) (zs : Fin K → 𝒵) (i : Fin K) (o : 𝒪) :
    ((K : ℝ))⁻¹ * (π.outputKernel x (zs i) o).toReal ≤ marginalLikelihoodEst π K x zs o := by
  rw [marginalLikelihoodEst_def]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun k ↦ (π.outputKernel x (zs k) o).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg)
    (Finset.mem_univ i)) (inv_nonneg.2 (Nat.cast_nonneg K))

/-- If $\pi(o \mid x, z_i) \ne 0$, then `0 < marginalLikelihoodEst π K x zs o`. -/
theorem marginalLikelihoodEst_pos (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    {K : ℕ} (x : 𝒳) (zs : Fin K → 𝒵) (i : Fin K) (o : 𝒪)
    (ho : π.outputKernel x (zs i) o ≠ 0) :
    0 < marginalLikelihoodEst π K x zs o := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (Fin.pos i)
  have hpos := ENNReal.toReal_pos ho (PMF.apply_ne_top _ _)
  exact lt_of_lt_of_le (mul_pos (inv_pos.2 hKpos) hpos)
    (inv_card_mul_output_le_marginalLikelihoodEst π x zs i o)

/-- Per-rollout mutual information estimator:
$\hat{I}_i(o, z_i, x) := \log \pi(o \mid x, z_i) - \log \hat{\pi}(o \mid x)$. -/
def miEst (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ}
    (x : 𝒳) (zs : Fin K → 𝒵) (i : Fin K) (o : 𝒪) : ℝ :=
  Real.log ((π.outputKernel x (zs i) o).toReal) - Real.log (marginalLikelihoodEst π K x zs o)

/-- Formula unfolding `miEst`. -/
theorem miEst_def (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ}
    (x : 𝒳) (zs : Fin K → 𝒵) (i : Fin K) (o : 𝒪) :
    miEst π x zs i o = Real.log ((π.outputKernel x (zs i) o).toReal) -
      Real.log (marginalLikelihoodEst π K x zs o) := by rfl

/-- Scaled and clipped MI reward $R_{\mathrm{MI}}(o_i, z_i, x) := \min(a\,\hat{I}_i, b)$. -/
def miReward (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ} (a b : ℝ)
    (x : 𝒳) (zs : Fin K → 𝒵) (i : Fin K) (o : 𝒪) : ℝ :=
  min (a * miEst π x zs i o) b

/-- Formula unfolding `miReward`. -/
theorem miReward_def (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ} (a b : ℝ)
    (x : 𝒳) (zs : Fin K → 𝒵) (i : Fin K) (o : 𝒪) :
    miReward π a b x zs i o = min (a * miEst π x zs i o) b := by rfl

/-- `miReward` never exceeds its clipping threshold `b`. -/
theorem miReward_le_right (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ} (a b : ℝ)
    (x : 𝒳) (zs : Fin K → 𝒵) (i : Fin K) (o : 𝒪) :
    miReward π a b x zs i o ≤ b := by rw [miReward_def]; exact min_le_right _ _

/-- `miReward` never exceeds the unclipped term `a * miEst`. -/
theorem miReward_le_left (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ} (a b : ℝ)
    (x : 𝒳) (zs : Fin K → 𝒵) (i : Fin K) (o : 𝒪) :
    miReward π a b x zs i o ≤ a * miEst π x zs i o := by rw [miReward_def]; exact min_le_left _ _

/-- Total reward $R_{\mathrm{overall}}(o, z_i, x) = R_{\mathrm{Task}}(o) + R_{\mathrm{MI}}$. -/
def overallMIReward (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ} (rTask : 𝒪 → ℝ) (a b : ℝ)
    (x : 𝒳) (zs : Fin K → 𝒵) (i : Fin K) (o : 𝒪) : ℝ :=
  rTask o + miReward π a b x zs i o

/-- Formula unfolding `overallMIReward`. -/
theorem overallMIReward_def (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ} (rTask : 𝒪 → ℝ) (a b : ℝ)
    (x : 𝒳) (zs : Fin K → 𝒵) (i : Fin K) (o : 𝒪) :
    overallMIReward π rTask a b x zs i o = rTask o + miReward π a b x zs i o := by rfl

/-- Per-rollout return $R_i$ for GRPO with mutual information maximization. -/
def grpoGroupReturns (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ} (rTask : 𝒪 → ℝ) (a b : ℝ)
    (x : 𝒳) (zs : Fin K → 𝒵) (os : Fin K → 𝒪) (i : Fin K) : ℝ :=
  overallMIReward π rTask a b x zs i (os i)

/-- Formula unfolding `grpoGroupReturns`. -/
theorem grpoGroupReturns_def (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ} (rTask : 𝒪 → ℝ) (a b : ℝ)
    (x : 𝒳) (zs : Fin K → 𝒵) (os : Fin K → 𝒪) (i : Fin K) :
    grpoGroupReturns π rTask a b x zs os i = overallMIReward π rTask a b x zs i (os i) := by rfl

/-- Group-mean return $\frac{1}{K} \sum_{i=1}^K R_i$ over a rollout group. -/
def grpoGroupMean (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ} (rTask : 𝒪 → ℝ) (a b : ℝ)
    (x : 𝒳) (zs : Fin K → 𝒵) (os : Fin K → 𝒪) : ℝ :=
  ((K : ℝ))⁻¹ * ∑ i : Fin K, grpoGroupReturns π rTask a b x zs os i

/-- Formula unfolding `grpoGroupMean`. -/
theorem grpoGroupMean_def (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ} (rTask : 𝒪 → ℝ) (a b : ℝ)
    (x : 𝒳) (zs : Fin K → 𝒵) (os : Fin K → 𝒪) :
    grpoGroupMean π rTask a b x zs os =
      ((K : ℝ))⁻¹ * ∑ i : Fin K, grpoGroupReturns π rTask a b x zs os i := by rfl

/-- Centered group advantage $A_i := R_i - \frac{1}{K} \sum_{j=1}^K R_j$. -/
def grpoGroupAdvantage (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ} (rTask : 𝒪 → ℝ) (a b : ℝ)
    (x : 𝒳) (zs : Fin K → 𝒵) (os : Fin K → 𝒪) (i : Fin K) : ℝ :=
  grpoGroupReturns π rTask a b x zs os i - grpoGroupMean π rTask a b x zs os

/-- Formula unfolding `grpoGroupAdvantage`. -/
theorem grpoGroupAdvantage_def (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ} (rTask : 𝒪 → ℝ)
    (a b : ℝ) (x : 𝒳) (zs : Fin K → 𝒵) (os : Fin K → 𝒪) (i : Fin K) :
    grpoGroupAdvantage π rTask a b x zs os i =
      grpoGroupReturns π rTask a b x zs os i - grpoGroupMean π rTask a b x zs os := by rfl

/-- The GRPO group advantages sum to zero over any nonempty group (`K ≥ 1`). -/
theorem sum_grpoGroupAdvantage_eq_zero (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ} (hK : 1 ≤ K)
    (rTask : 𝒪 → ℝ) (a b : ℝ) (x : 𝒳) (zs : Fin K → 𝒵) (os : Fin K → 𝒪) :
    ∑ i : Fin K, grpoGroupAdvantage π rTask a b x zs os i = 0 := by
  have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hK)
  simp only [grpoGroupAdvantage_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, grpoGroupMean_def]
  rw [← mul_assoc, mul_inv_cancel₀ hKpos, one_mul, sub_self]

/-- Sample conditional InfoNCE objective for critic $f(o, z; x)$:
$\log \frac{\exp(f(o, z_i; x))}{\frac{1}{K} \sum_{k=1}^K \exp(f(o, z_k; x))}$. -/
def condInfoNCE {K : ℕ} (f : 𝒪 → 𝒵 → 𝒳 → ℝ)
    (x : 𝒳) (zs : Fin K → 𝒵) (i : Fin K) (o : 𝒪) : ℝ :=
  Real.log (Real.exp (f o (zs i) x) / (((K : ℝ))⁻¹ * ∑ k : Fin K, Real.exp (f o (zs k) x)))

/-- Formula unfolding `condInfoNCE`. -/
theorem condInfoNCE_def {K : ℕ} (f : 𝒪 → 𝒵 → 𝒳 → ℝ)
    (x : 𝒳) (zs : Fin K → 𝒵) (i : Fin K) (o : 𝒪) :
    condInfoNCE f x zs i o = Real.log (Real.exp (f o (zs i) x) /
      (((K : ℝ))⁻¹ * ∑ k : Fin K, Real.exp (f o (zs k) x))) := by rfl

/-- Log-difference form of `condInfoNCE`. -/
theorem condInfoNCE_eq_sub {K : ℕ} (f : 𝒪 → 𝒵 → 𝒳 → ℝ)
    (x : 𝒳) (zs : Fin K → 𝒵) (i : Fin K) (o : 𝒪) :
    condInfoNCE f x zs i o =
      f o (zs i) x - Real.log (((K : ℝ))⁻¹ * ∑ k : Fin K, Real.exp (f o (zs k) x)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (Fin.pos i)
  have hden : 0 < ((K : ℝ))⁻¹ * ∑ k : Fin K, Real.exp (f o (zs k) x) :=
    mul_pos (inv_pos.2 hKpos) (Finset.sum_pos' (fun k _ ↦ (Real.exp_pos _).le)
      ⟨i, Finset.mem_univ i, Real.exp_pos _⟩)
  rw [condInfoNCE_def, Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp]

/-- **Equivalence to Conditional InfoNCE**:
under the support guard $\pi(o \mid x, z_k) \ne 0$ for all $k$, `miEst` coincides with `condInfoNCE`
for the log-likelihood critic $f(o, z; x) := \log \pi(o \mid x, z)$. -/
theorem miEst_eq_condInfoNCE (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ}
    (x : 𝒳) (zs : Fin K → 𝒵) (i : Fin K) (o : 𝒪)
    (hsupp : ∀ k : Fin K, π.outputKernel x (zs k) o ≠ 0) :
    miEst π x zs i o =
      condInfoNCE (fun o' z' x' ↦ Real.log ((π.outputKernel x' z' o').toReal)) x zs i o := by
  have hsum : ∑ k : Fin K, Real.exp (Real.log ((π.outputKernel x (zs k) o).toReal)) =
      ∑ k : Fin K, (π.outputKernel x (zs k) o).toReal :=
    Finset.sum_congr rfl fun k _ ↦
      Real.exp_log (ENNReal.toReal_pos (hsupp k) (PMF.apply_ne_top _ _))
  rw [condInfoNCE_eq_sub, miEst_def, marginalLikelihoodEst_def, hsum]

end MIEstimatorAndGRPO

section ExpectationAndLowerBound

variable {𝒳 𝒵 𝒪 𝒴 : Type*}

/-- Joint distribution of `(X, Z_{1:K}, O_i)` where `X ~ promptDist`, `Z_k ~ cotKernel X`
i.i.d. for `k : Fin K`, and `O_i ~ outputKernel X Z_i`. -/
def groupRolloutPMF (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (K : ℕ) (i : Fin K) :
    PMF (𝒳 × (Fin K → 𝒵) × 𝒪) :=
  π.promptDist.bind fun x ↦ (PMF.pi fun _ : Fin K ↦ π.cotKernel x).bind fun zs ↦
    (π.outputKernel x (zs i)).map fun o ↦ (x, zs, o)

/-- Formula unfolding `groupRolloutPMF`. -/
theorem groupRolloutPMF_def (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (K : ℕ) (i : Fin K) :
    groupRolloutPMF π K i = π.promptDist.bind fun x ↦
      (PMF.pi fun _ : Fin K ↦ π.cotKernel x).bind fun zs ↦
        (π.outputKernel x (zs i)).map fun o ↦ (x, zs, o) := by rfl

/-- Pointwise mass formula for `groupRolloutPMF`. -/
@[simp, grind =]
theorem groupRolloutPMF_apply (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (K : ℕ) (i : Fin K)
    (x : 𝒳) (zs : Fin K → 𝒵) (o : 𝒪) :
    groupRolloutPMF π K i (x, zs, o) =
      π.promptDist x * (∏ k : Fin K, π.cotKernel x (zs k)) * π.outputKernel x (zs i) o := by
  classical
  have h0 : ∀ {x' zs'}, (x' ≠ x ∨ zs' ≠ zs) →
      ((π.outputKernel x' (zs' i)).map fun o' ↦ (x', zs', o')) (x, zs, o) = 0 := by
    intro x' zs' hne; rw [PMF.map_apply, ENNReal.tsum_eq_zero]; intro o'
    simp only [ite_eq_right_iff, Prod.mk.injEq, and_imp]
    exact fun hx hzs _ ↦ False.elim (hne.elim (fun h ↦ h hx.symm) (fun h ↦ h hzs.symm))
  rw [groupRolloutPMF_def, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.bind_apply, tsum_eq_single zs]
    · simp [PMF.map_apply, PMF.pi_apply, mul_assoc]
    · intro zs' hzs'; simp [h0 (Or.inr hzs')]
  · intro x' hx'; rw [PMF.bind_apply]
    simp [h0 (Or.inl hx')]

/-- Expected per-rollout mutual information estimate $\mathbb{E}[\hat{I}_i]$ for size `K`. -/
def expectedMIEst [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (K : ℕ) (i : Fin K) : ℝ :=
  ∑ x : 𝒳, (π.promptDist x).toReal *
    ∑ zs : Fin K → 𝒵, (∏ k : Fin K, (π.cotKernel x (zs k)).toReal) *
      ∑ o : 𝒪, (π.outputKernel x (zs i) o).toReal * miEst π x zs i o

/-- Formula unfolding `expectedMIEst`. -/
theorem expectedMIEst_def [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (K : ℕ) (i : Fin K) :
    expectedMIEst π K i = ∑ x : 𝒳, (π.promptDist x).toReal *
      ∑ zs : Fin K → 𝒵, (∏ k : Fin K, (π.cotKernel x (zs k)).toReal) *
        ∑ o : 𝒪, (π.outputKernel x (zs i) o).toReal * miEst π x zs i o := by rfl

/-- Measure-theoretic Bochner integral form of `expectedMIEst` under `groupRolloutPMF`. -/
theorem integral_miEst_eq_expectedMIEst [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (K : ℕ) (i : Fin K) :
    ∫ ω, miEst π ω.1 ω.2.1 i ω.2.2 ∂(groupRolloutPMF π K i).toMeasure =
      expectedMIEst π K i := by
  rw [PMF.integral_eq_sum, Fintype.sum_prod_type, expectedMIEst_def]
  simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun zs _ ↦
    Finset.sum_congr rfl fun o _ ↦ ?_
  rw [smul_eq_mul, groupRolloutPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_prod]; ring

/-- Pointwise InfoNCE upper bound on support:
whenever $\pi(o \mid x, z_i) \ne 0$, $\hat{I}_i(o, z_i, x) \le \log K$. -/
theorem miEst_le_log_card (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ}
    (x : 𝒳) (zs : Fin K → 𝒵) (i : Fin K) (o : 𝒪)
    (ho : π.outputKernel x (zs i) o ≠ 0) :
    miEst π x zs i o ≤ Real.log K := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (Fin.pos i)
  have hpos := ENNReal.toReal_pos ho (PMF.apply_ne_top _ _)
  have hm_pos := marginalLikelihoodEst_pos π x zs i o ho
  have hm_ge := inv_card_mul_output_le_marginalLikelihoodEst π x zs i o
  have hdiv_le : (π.outputKernel x (zs i) o).toReal / marginalLikelihoodEst π K x zs o ≤ K := by
    rw [div_le_iff₀ hm_pos]
    calc (π.outputKernel x (zs i) o).toReal
        = (K : ℝ) * (((K : ℝ))⁻¹ * (π.outputKernel x (zs i) o).toReal) := by
          rw [← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul]
      _ ≤ (K : ℝ) * marginalLikelihoodEst π K x zs o := mul_le_mul_of_nonneg_left hm_ge hKpos.le
  rw [miEst_def, ← Real.log_div hpos.ne' hm_pos.ne']
  exact Real.log_le_log (div_pos hpos hm_pos) hdiv_le

/-- Expected InfoNCE upper bound:
$\mathbb{E}[\hat{I}_i] \le \log K$. -/
theorem expectedMIEst_le_log_card [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (K : ℕ) (i : Fin K) :
    expectedMIEst π K i ≤ Real.log K := by
  have hpi : ∀ x : 𝒳,
      ∑ zs : Fin K → 𝒵, ∏ k : Fin K, (π.cotKernel x (zs k)).toReal = 1 := fun x ↦ by
    simpa [PMF.pi_apply, ENNReal.toReal_prod] using
      (PMF.pi fun _ : Fin K ↦ π.cotKernel x).sum_toReal_eq_one
  rw [expectedMIEst_def]
  calc ∑ x : 𝒳, (π.promptDist x).toReal *
        ∑ zs : Fin K → 𝒵, (∏ k : Fin K, (π.cotKernel x (zs k)).toReal) *
          ∑ o : 𝒪, (π.outputKernel x (zs i) o).toReal * miEst π x zs i o
      ≤ ∑ x : 𝒳, (π.promptDist x).toReal *
          ∑ zs : Fin K → 𝒵, (∏ k : Fin K, (π.cotKernel x (zs k)).toReal) *
            ∑ o : 𝒪, (π.outputKernel x (zs i) o).toReal * Real.log K := by
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun zs _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun o _ ↦ ?_)
            (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg
        by_cases ho : π.outputKernel x (zs i) o = 0
        · simp [ho]
        · exact mul_le_mul_of_nonneg_left (miEst_le_log_card π x zs i o ho) ENNReal.toReal_nonneg
    _ = Real.log K := by
        simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        simp_rw [← Finset.sum_mul, hpi, one_mul]
        rw [← Finset.sum_mul, π.promptDist.sum_toReal_eq_one, one_mul]

private lemma sum_pi_toReal_mul_single [Fintype 𝒵] (p : PMF 𝒵) {K : ℕ} (i : Fin K)
    (f : 𝒵 → ℝ) :
    ∑ zs : Fin K → 𝒵, (∏ k : Fin K, (p (zs k)).toReal) * f (zs i) =
      ∑ z : 𝒵, (p z).toReal * f z := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  subst hn
  let e : 𝒵 × (Fin n → 𝒵) ≃ (Fin (n + 1) → 𝒵) :=
    Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ 𝒵) i
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hprod : ∀ w : Fin n → 𝒵,
      (∏ k : Fin (n + 1), (p (e (z, w) k)).toReal) * f (e (z, w) i) =
        ((p z).toReal * f z) * ∏ j : Fin n, (p (w j)).toReal := fun w ↦ by
    rw [Fin.prod_univ_succAbove (fun k ↦ (p (e (z, w) k)).toReal) i]
    simp only [e, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]; ring
  simp_rw [hprod, ← Finset.mul_sum, ← ENNReal.toReal_prod, ← PMF.pi_apply,
    PMF.sum_toReal_eq_one, mul_one]

private lemma sum_pi_toReal_swap [Fintype 𝒵] (p : PMF 𝒵) {K : ℕ} (i j : Fin K)
    (F : 𝒵 → (Fin K → 𝒵) → ℝ)
    (hF : ∀ zs : Fin K → 𝒵, F (zs i) (fun k ↦ zs (Equiv.swap i j k)) = F (zs i) zs) :
    ∑ zs : Fin K → 𝒵, (∏ k : Fin K, (p (zs k)).toReal) * F (zs i) zs =
      ∑ zs : Fin K → 𝒵, (∏ k : Fin K, (p (zs k)).toReal) * F (zs j) zs := by
  let ψ : (Fin K → 𝒵) ≃ (Fin K → 𝒵) :=
    ⟨fun zs k ↦ zs (Equiv.swap i j k), fun zs k ↦ zs (Equiv.swap i j k),
      fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  rw [← ψ.sum_comp]
  refine Finset.sum_congr rfl fun zs _ ↦ ?_
  have hprod : (∏ k : Fin K, (p (ψ zs k)).toReal) = ∏ k : Fin K, (p (zs k)).toReal :=
    Equiv.prod_comp (Equiv.swap i j : Fin K ≃ Fin K) fun k ↦ (p (zs k)).toReal
  have hs := hF (ψ zs)
  have hsw : (fun k ↦ ψ zs (Equiv.swap i j k)) = zs := funext fun k ↦ by simp [ψ]
  rw [hsw] at hs
  rw [hprod, ← hs]
  simp [ψ]

private lemma condMutualInfoRVReal_comp_map {Ω Ω' X Y Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} {Φ : Ω → Ω'} {U : Ω' → X} {V : Ω' → Y} {W : Ω' → Z}
    (hΦ : Measurable Φ) (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    condMutualInfoRVReal (U ∘ Φ) (V ∘ Φ) (W ∘ Φ) P = condMutualInfoRVReal U V W (P.map Φ) := by
  simp only [condMutualInfoRVReal_def, condEntropyRVReal_def, Measure.map_map (hU.prodMk hW) hΦ,
    Measure.map_map (hV.prodMk hW) hΦ, Measure.map_map ((hU.prodMk hV).prodMk hW) hΦ]; rfl

private lemma condMutualInfoRVReal_output_cot_eq_sum [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    condMutualInfoRVReal rvO rvZ rvX (π.jointPMF g).toMeasure =
      ∑ x : 𝒳, (π.promptDist x).toReal *
        ∑ z : 𝒵, (π.cotKernel x z).toReal * ∑ o : 𝒪, (π.outputKernel x z o).toReal *
          Real.log ((π.outputKernel x z o).toReal /
            (((π.cotKernel x).bind (π.outputKernel x) o).toReal)) := by
  let Φ : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒳 × 𝒵 × 𝒪 := fun ω ↦ (rvX ω, rvZ ω, rvO ω)
  have hΦ : Measurable Φ := by
    simp only [Φ, funext rvX_def, funext rvZ_def, funext rvO_def]; fun_prop
  have hmap : (π.jointPMF g).map Φ = tripleJointPMF π.promptDist π.cotKernel π.outputKernel := by
    ext ⟨x, z, o⟩; simp only [Φ]
    rw [map_rvXZO_jointPMF, AutoregressivePolicy.xzoPMF_apply, tripleJointPMF_apply]
  have hcmi : condMutualInfoRVReal rvO rvZ rvX (π.jointPMF g).toMeasure =
      condMutualInfoRVReal (fun ω : 𝒳 × 𝒵 × 𝒪 ↦ ω.2.2) (fun ω ↦ ω.2.1) (fun ω ↦ ω.1)
        (tripleJointPMF π.promptDist π.cotKernel π.outputKernel).toMeasure := by
    rw [← hmap, ← PMF.toMeasure_map _ _ hΦ, ← condMutualInfoRVReal_comp_map hΦ
      (measurable_of_countable _) (measurable_of_countable _) (measurable_of_countable _)]; rfl
  rw [hcmi, condMutualInfoRVReal_triple_eq_sum_klDiv]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : π.cotKernel x z = 0
  · simp [hz]
  · rw [toReal_klDiv_pmf_eq_sum _ _ (klDiv_le_bind_ne_top _ _ hz), mul_assoc]

private lemma expectedMIEst_prompt_le_cmi [Fintype 𝒵] [Fintype 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (x : 𝒳) {K : ℕ} (i : Fin K) :
    ∑ zs : Fin K → 𝒵, (∏ k : Fin K, (π.cotKernel x (zs k)).toReal) *
        ∑ o : 𝒪, (π.outputKernel x (zs i) o).toReal * miEst π x zs i o ≤
      ∑ z : 𝒵, (π.cotKernel x z).toReal *
        ∑ o : 𝒪, (π.outputKernel x z o).toReal *
          Real.log ((π.outputKernel x z o).toReal /
            (((π.cotKernel x).bind (π.outputKernel x) o).toReal)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (Fin.pos i)
  let mx : 𝒪 → ℝ := fun o ↦ ((π.cotKernel x).bind (π.outputKernel x) o).toReal
  have hmx_val : ∀ o : 𝒪,
      mx o = ∑ z : 𝒵, (π.cotKernel x z).toReal * (π.outputKernel x z o).toReal := fun o ↦ by
    simp only [mx, PMF.bind_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun _ _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  let entTerm : ℝ := ∑ z : 𝒵, (π.cotKernel x z).toReal *
    ∑ o : 𝒪, (π.outputKernel x z o).toReal * Real.log ((π.outputKernel x z o).toReal)
  have hcmi_x :
      (∑ z : 𝒵, (π.cotKernel x z).toReal *
          ∑ o : 𝒪, (π.outputKernel x z o).toReal *
            Real.log ((π.outputKernel x z o).toReal / mx o)) =
        entTerm - ∑ o : 𝒪, mx o * Real.log (mx o) := by
    have hterm : ∀ z o, (π.cotKernel x z).toReal * (π.outputKernel x z o).toReal *
        Real.log ((π.outputKernel x z o).toReal / mx o) =
        (π.cotKernel x z).toReal * (π.outputKernel x z o).toReal *
          Real.log ((π.outputKernel x z o).toReal) -
        (π.cotKernel x z).toReal * (π.outputKernel x z o).toReal * Real.log (mx o) := fun z o ↦ by
      by_cases hz : π.cotKernel x z = 0
      · simp [hz]
      · by_cases ho : π.outputKernel x z o = 0
        · simp [ho]
        · have hmx_pos : 0 < mx o := by
            rw [hmx_val o]
            exact Finset.sum_pos' (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
              ENNReal.toReal_nonneg) ⟨z, Finset.mem_univ z, mul_pos
                (ENNReal.toReal_pos hz (PMF.apply_ne_top _ _))
                (ENNReal.toReal_pos ho (PMF.apply_ne_top _ _))⟩
          rw [Real.log_div (ENNReal.toReal_pos ho (PMF.apply_ne_top _ _)).ne' hmx_pos.ne',
            mul_sub]
    simp_rw [Finset.mul_sum, ← mul_assoc, hterm, Finset.sum_sub_distrib, entTerm]
    congr 1
    · simp_rw [mul_assoc, ← Finset.mul_sum]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun o _ ↦ by rw [← Finset.sum_mul, ← hmx_val o]
  have hexch : ∀ j : Fin K,
      ∑ zs : Fin K → 𝒵, (∏ k : Fin K, (π.cotKernel x (zs k)).toReal) *
        ∑ o : 𝒪, (π.outputKernel x (zs i) o).toReal *
          Real.log (marginalLikelihoodEst π K x zs o) =
      ∑ zs : Fin K → 𝒵, (∏ k : Fin K, (π.cotKernel x (zs k)).toReal) *
        ∑ o : 𝒪, (π.outputKernel x (zs j) o).toReal *
          Real.log (marginalLikelihoodEst π K x zs o) := fun j ↦
    sum_pi_toReal_swap (π.cotKernel x) i j
      (fun z zs ↦ ∑ o : 𝒪, (π.outputKernel x z o).toReal *
        Real.log (marginalLikelihoodEst π K x zs o)) fun zs ↦
      Finset.sum_congr rfl fun o _ ↦ by
        rw [marginalLikelihoodEst_def, marginalLikelihoodEst_def,
          Equiv.sum_comp (Equiv.swap i j : Fin K ≃ Fin K) fun k ↦
            (π.outputKernel x (zs k) o).toReal]
  have hest_x :
      (∑ zs : Fin K → 𝒵, (∏ k : Fin K, (π.cotKernel x (zs k)).toReal) *
          ∑ o : 𝒪, (π.outputKernel x (zs i) o).toReal * miEst π x zs i o) =
        entTerm - ∑ zs : Fin K → 𝒵, (∏ k : Fin K, (π.cotKernel x (zs k)).toReal) *
          ∑ o : 𝒪, marginalLikelihoodEst π K x zs o *
            Real.log (marginalLikelihoodEst π K x zs o) := by
    simp_rw [miEst_def, mul_sub, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · exact sum_pi_toReal_mul_single (π.cotKernel x) i
        (fun z ↦ ∑ o : 𝒪, (π.outputKernel x z o).toReal *
          Real.log ((π.outputKernel x z o).toReal))
    · calc ∑ zs : Fin K → 𝒵, (∏ k : Fin K, (π.cotKernel x (zs k)).toReal) *
            ∑ o : 𝒪, (π.outputKernel x (zs i) o).toReal *
              Real.log (marginalLikelihoodEst π K x zs o)
          = ((K : ℝ))⁻¹ * ∑ j : Fin K, ∑ zs : Fin K → 𝒵,
              (∏ k : Fin K, (π.cotKernel x (zs k)).toReal) *
                ∑ o : 𝒪, (π.outputKernel x (zs j) o).toReal *
                  Real.log (marginalLikelihoodEst π K x zs o) := by
            simp_rw [← hexch, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hKpos.ne', one_mul]
        _ = _ := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun zs _ ↦ ?_
            rw [← Finset.mul_sum, mul_left_comm ((K : ℝ))⁻¹ _]; congr 1
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun o _ ↦ ?_
            rw [← Finset.sum_mul, ← mul_assoc, marginalLikelihoodEst_def]
  have hmx_avg :
      ∑ o : 𝒪, mx o * Real.log (mx o) =
        ∑ zs : Fin K → 𝒵, (∏ k : Fin K, (π.cotKernel x (zs k)).toReal) *
          ∑ o : 𝒪, marginalLikelihoodEst π K x zs o * Real.log (mx o) := by
    have hconst : ∀ o : 𝒪, ∑ zs : Fin K → 𝒵, (∏ k : Fin K, (π.cotKernel x (zs k)).toReal) *
        marginalLikelihoodEst π K x zs o = mx o := fun o ↦ by
      simp_rw [marginalLikelihoodEst_def, mul_left_comm _ ((K : ℝ))⁻¹, ← Finset.mul_sum]
      have hswap : ∑ zs : Fin K → 𝒵, (∏ k : Fin K, (π.cotKernel x (zs k)).toReal) *
            ∑ k : Fin K, (π.outputKernel x (zs k) o).toReal =
          ∑ k : Fin K, ∑ zs : Fin K → 𝒵, (∏ j : Fin K, (π.cotKernel x (zs j)).toReal) *
            (π.outputKernel x (zs k) o).toReal := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hswap]
      simp_rw [sum_pi_toReal_mul_single (π.cotKernel x) _ (fun z ↦ (π.outputKernel x z o).toReal),
        ← hmx_val o, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hKpos.ne', one_mul]
    calc ∑ o : 𝒪, mx o * Real.log (mx o)
        = ∑ o : 𝒪, (∑ zs : Fin K → 𝒵, (∏ k : Fin K, (π.cotKernel x (zs k)).toReal) *
            marginalLikelihoodEst π K x zs o) * Real.log (mx o) :=
          Finset.sum_congr rfl fun o _ ↦ by rw [hconst o]
      _ = _ := by simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  rw [← sub_nonneg, hcmi_x, hest_x, sub_sub_sub_cancel_left, hmx_avg, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun zs _ ↦ ?_
  by_cases hzs : ∏ k : Fin K, (π.cotKernel x (zs k)).toReal = 0
  · simp [hzs]
  · have hk_ne : ∀ k : Fin K, π.cotKernel x (zs k) ≠ 0 := fun k hk ↦
      hzs (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]))
    have hsupp : ∀ o : 𝒪, mx o = 0 → marginalLikelihoodEst π K x zs o = 0 := fun o hmx0 ↦ by
      rw [hmx_val o] at hmx0; rw [marginalLikelihoodEst_def]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
      have hprod0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).1 hmx0 (zs k) (Finset.mem_univ _)
      exact (mul_eq_zero.1 hprod0).resolve_left
        (ENNReal.toReal_pos (hk_ne k) (PMF.apply_ne_top _ _)).ne'
    have hm_sum : ∑ o : 𝒪, marginalLikelihoodEst π K x zs o = 1 := by
      simp_rw [marginalLikelihoodEst_def, ← Finset.mul_sum]; rw [Finset.sum_comm]
      simp_rw [PMF.sum_toReal_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, inv_mul_cancel₀ hKpos.ne']
    have hkl : ∑ o : 𝒪, marginalLikelihoodEst π K x zs o *
          Real.log (marginalLikelihoodEst π K x zs o) -
        ∑ o : 𝒪, marginalLikelihoodEst π K x zs o * Real.log (mx o) =
        discreteKLDiv (fun o ↦ marginalLikelihoodEst π K x zs o) mx := by
      rw [discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      by_cases hm : marginalLikelihoodEst π K x zs o = 0
      · simp [hm]
      · have h1 : 0 < marginalLikelihoodEst π K x zs o :=
          lt_of_le_of_ne (marginalLikelihoodEst_nonneg _ _ _ _ _) (Ne.symm hm)
        have h2 : 0 < mx o := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (mt (hsupp o) hm))
        rw [Real.log_div h1.ne' h2.ne', mul_sub]
    rw [← mul_sub, hkl]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
      (discreteKLDiv_nonneg (marginalLikelihoodEst_nonneg π K x zs)
        (fun _ ↦ ENNReal.toReal_nonneg) hm_sum
        ((π.cotKernel x).bind (π.outputKernel x)).sum_toReal_eq_one hsupp)

/-- **InfoNCE lower bound & downward bias**: for every group size $K \ge 1$ and rollout
index $i$, $\mathbb{E}[\hat{I}_i] \le I(O; Z \mid X)$. -/
theorem expectedMIEst_le_cmi [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    (K : ℕ) (i : Fin K) :
    expectedMIEst π K i ≤ condMutualInfoRVReal rvO rvZ rvX (π.jointPMF g).toMeasure := by
  rw [expectedMIEst_def, condMutualInfoRVReal_output_cot_eq_sum π g]
  exact Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left (expectedMIEst_prompt_le_cmi π x i) ENNReal.toReal_nonneg

end ExpectationAndLowerBound

end Papers.arxiv_2602_18297

end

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
public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2602_18297.Defs
public import Papers.arxiv_2602_18297.VInformationAndFano

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Additive CoT Refinement, Blackwell Dominance, and Log-Loss Monitorability

Formalizes Proposition H.2 and its
Blackwell-dominance remark from `content/appendix.tex`
(`arXiv:2602.18297v2`, lines 1604–1656) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- `rvZ0`, `rvW`, `expectedLogLossCoT_bayesOptimal_eq_condEntropy`, `bayesOptimalPreCoTMonitor`,
  `bayesOptimalPreCoTMonitor_expectedLogLoss_eq_condEntropy`,
  `bayesOptimalPreCoTMonitor_expectedLogLoss_le`.
- Claim 1 & Blackwell dominance: `condEntropyRVReal_refined_le`,
  `condEntropyRVReal_refined_le_det`, `bayesOptimalCoTMonitor_expectedLogLoss_le_preCoT`,
  `condEntropyRVReal_le_of_condMutualInfo_eq_zero`.
- Claim 2 & witness: `condMutualInfoRVReal_chain_rule`, `exists_singleton_cmi_pos_of_cmi_pos`,
  `condEntropyRVReal_refined_lt_iff_cmi_lt`, `exists_binary_attr_strict_improvement_of_refinement`,
  `exists_binary_attr_strict_improvement_of_jointPMF`, `refinementWitnessPolicy`,
  `exists_nonvacuous_refinement_improvement`.

## Formalization notes
None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory InformationTheory

namespace Papers.arxiv_2602_18297

/-- Pre-refinement CoT projection $Z_0$ on
$\mathcal{X} \times (\mathcal{Z}_0 \times \mathcal{W}) \times \mathcal{O} \times \mathcal{Y}$. -/
def rvZ0 {𝒳 𝒵₀ 𝒲 𝒪 𝒴 : Type*} (ω : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 × 𝒴) : 𝒵₀ := (rvZ ω).1

/-- Formula unfolding `rvZ0`. -/
theorem rvZ0_def {𝒳 𝒵₀ 𝒲 𝒪 𝒴 : Type*} (ω : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 × 𝒴) :
    rvZ0 ω = (rvZ ω).1 := by rfl

/-- Additional CoT refinement content $W$ on
$\mathcal{X} \times (\mathcal{Z}_0 \times \mathcal{W}) \times \mathcal{O} \times \mathcal{Y}$. -/
def rvW {𝒳 𝒵₀ 𝒲 𝒪 𝒴 : Type*} (ω : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 × 𝒴) : 𝒲 := (rvZ ω).2

/-- Formula unfolding `rvW`. -/
theorem rvW_def {𝒳 𝒵₀ 𝒲 𝒪 𝒴 : Type*} (ω : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 × 𝒴) :
    rvW ω = (rvZ ω).2 := by rfl

section
variable {𝒳 𝒵 𝒵₀ 𝒲 𝒪 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
  [MeasurableSpace 𝒵₀] [MeasurableSpace 𝒲] [MeasurableSpace 𝒪] [MeasurableSpace 𝒴]
private lemma meas_rvX : Measurable (rvX : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒳) :=
  (funext rvX_def).symm ▸ measurable_fst
private lemma meas_rvZ : Measurable (rvZ : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒵) :=
  (funext rvZ_def).symm ▸ measurable_fst.comp measurable_snd
private lemma meas_rvZ0 : Measurable (rvZ0 : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 × 𝒴 → 𝒵₀) :=
  (funext rvZ0_def).symm ▸ measurable_fst.comp meas_rvZ
private lemma meas_rvW : Measurable (rvW : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 × 𝒴 → 𝒲) :=
  (funext rvW_def).symm ▸ measurable_snd.comp meas_rvZ
private lemma meas_rvO : Measurable (rvO : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒪) :=
  (funext rvO_def).symm ▸ measurable_fst.comp (measurable_snd.comp measurable_snd)
private lemma meas_rvY : Measurable (rvY : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒴) :=
  (funext rvY_def).symm ▸ measurable_snd.comp (measurable_snd.comp measurable_snd)
end

private lemma map_rvY_rvXZ_jointPMF_apply {𝒳 𝒵 𝒪 𝒴 : Type*}
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (y : 𝒴) (x : 𝒳) (z : 𝒵) :
    ((π.jointPMF g).map (fun ω ↦ (rvY ω, (rvX ω, rvZ ω)))) (y, (x, z)) =
      π.xzPMF (x, z) * bayesOptimalCoTMonitor π g z x y := by
  classical
  rw [PMF.map_apply, ENNReal.tsum_prod']; simp_rw [ENNReal.tsum_prod']; rw [tsum_eq_single x]
  · rw [tsum_eq_single z]
    · rw [bayesOptimalCoTMonitor_def, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun o ↦ ?_; rw [tsum_eq_single y]
      · simp [rvX_def, rvZ_def, rvY_def, AutoregressivePolicy.jointPMF_apply,
          AutoregressivePolicy.xzPMF_apply, mul_assoc]
      · intro y' hy'; simp [rvY_def, hy'.symm]
    · intro z' hz'; simp [rvZ_def, hz'.symm]
  · intro x' hx'; simp [rvX_def, hx'.symm]

private lemma sum_logLoss_eq_condEntropy {Ω A B X : Type*} [MeasurableSpace Ω] [Fintype A]
    [Fintype B] [Fintype X] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    [MeasurableSingletonClass B] [MeasurableSpace X] [MeasurableSingletonClass X] (p : PMF Ω)
    {U : Ω → X} {V : Ω → A × B} (hU : Measurable U) (hV : Measurable V) (denom : A → B → ℝ≥0∞)
    (q : B → A → PMF X) (hden : ∀ a b, (p.map V) (a, b) = denom a b)
    (hnum : ∀ x a b, (p.map (fun ω ↦ (U ω, V ω))) (x, (a, b)) = denom a b * q b a x) :
    (∑ a : A, ∑ b : B, (denom a b).toReal * ∑ x : X, (q b a x).toReal * logLoss x (q b a)) =
      condEntropyRVReal U V p.toMeasure := by
  have hsnd : (p.toMeasure.map (fun ω ↦ (U ω, V ω))).snd = (p.map V).toMeasure := by
    rw [Measure.snd_map_prodMk hU, PMF.toMeasure_map V p hV]
  rw [condEntropyRVReal_def, condEntropyReal_def, hsnd,
    PMF.toMeasure_map (fun ω ↦ (U ω, V ω)) p (hU.prodMk hV), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hn : (p.map (fun ω ↦ (U ω, V ω))).toMeasure.real {(x, (a, b))} =
      (denom a b).toReal * (q b a x).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      hnum, ENNReal.toReal_mul]
  have hd : (p.map V).toMeasure.real {(a, b)} = (denom a b).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hden]
  rw [hn, hd, logLoss_def]
  by_cases hp0 : denom a b = 0; · simp [hp0]
  by_cases hq0 : q b a x = 0; · simp [hq0]
  have hp_pos := ENNReal.toReal_pos hp0 (hden a b ▸ PMF.apply_ne_top (p.map V) (a, b))
  have hq_pos := ENNReal.toReal_pos hq0 (PMF.apply_ne_top (q b a) x)
  rw [Real.log_div hp_pos.ne' (mul_pos hp_pos hq_pos).ne', Real.log_mul hp_pos.ne' hq_pos.ne']; ring

/-- The Bayes-optimal CoT monitor achieves expected log-loss equal to $H(Y \mid X, Z)$. -/
theorem expectedLogLossCoT_bayesOptimal_eq_condEntropy {𝒳 𝒵 𝒪 𝒴 : Type*}
    [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    expectedLogLossCoT π g (bayesOptimalCoTMonitor π g) =
      condEntropyRVReal rvY (fun ω ↦ (rvX ω, rvZ ω)) (π.jointPMF g).toMeasure := by
  rw [expectedLogLossCoT_def, expectedCoTScore_eq_sum]
  exact sum_logLoss_eq_condEntropy (π.jointPMF g) meas_rvY (meas_rvX.prodMk meas_rvZ)
    (fun x z ↦ π.xzPMF (x, z)) (bayesOptimalCoTMonitor π g)
    (fun x z ↦ by rw [map_rvXZ_jointPMF]) (fun y x z ↦ map_rvY_rvXZ_jointPMF_apply π g y x z)

/-- Bayes-optimal pre-refinement CoT monitor $m^\star(Y \mid X, Z_0)$ via `PMF.fiberCond` on
$Z_0$-fibers of `π₁.cotKernel x`, defaulting to `PMF.pure (Classical.arbitrary 𝒴)` off-support. -/
def bayesOptimalPreCoTMonitor {𝒳 𝒵₀ 𝒲 𝒪 𝒴 : Type*} [Nonempty 𝒴]
    (π₁ : AutoregressivePolicy 𝒳 (𝒵₀ × 𝒲) 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    CoTMonitor 𝒵₀ 𝒳 𝒴 :=
  fun z₀ x ↦ if h : (π₁.cotKernel x).map Prod.fst z₀ ≠ 0 then
      (PMF.fiberCond (π₁.cotKernel x) Prod.fst z₀ h).bind fun z₁ ↦ bayesOptimalCoTMonitor π₁ g z₁ x
    else PMF.pure (Classical.arbitrary 𝒴)

/-- Formula unfolding `bayesOptimalPreCoTMonitor`. -/
theorem bayesOptimalPreCoTMonitor_def {𝒳 𝒵₀ 𝒲 𝒪 𝒴 : Type*} [Nonempty 𝒴]
    (π₁ : AutoregressivePolicy 𝒳 (𝒵₀ × 𝒲) 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    (z₀ : 𝒵₀) (x : 𝒳) :
    bayesOptimalPreCoTMonitor π₁ g z₀ x =
      if h : (π₁.cotKernel x).map Prod.fst z₀ ≠ 0 then
        (PMF.fiberCond (π₁.cotKernel x) Prod.fst z₀ h).bind fun z₁ ↦
          bayesOptimalCoTMonitor π₁ g z₁ x
      else PMF.pure (Classical.arbitrary 𝒴) := by rfl

private lemma map_fst_cotKernel_apply {𝒳 𝒵₀ 𝒲 𝒪 : Type*} [Fintype 𝒲]
    (π₁ : AutoregressivePolicy 𝒳 (𝒵₀ × 𝒲) 𝒪) (x : 𝒳) (z₀ : 𝒵₀) :
    (π₁.cotKernel x).map Prod.fst z₀ = ∑ w : 𝒲, π₁.cotKernel x (z₀, w) := by
  classical
  rw [PMF.map_apply, ENNReal.tsum_prod', tsum_eq_single z₀]
  · rw [tsum_fintype]; exact Finset.sum_congr rfl fun w _ ↦ by simp
  · intro z₀' hz₀'; simp [hz₀'.symm]

private lemma map_fst_cotKernel_mul_preCoTMonitor {𝒳 𝒵₀ 𝒲 𝒪 𝒴 : Type*}
    [Fintype 𝒲] [Nonempty 𝒴] (π₁ : AutoregressivePolicy 𝒳 (𝒵₀ × 𝒲) 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (x : 𝒳) (z₀ : 𝒵₀) (y : 𝒴) :
    (π₁.cotKernel x).map Prod.fst z₀ * bayesOptimalPreCoTMonitor π₁ g z₀ x y =
      ∑ w : 𝒲, π₁.cotKernel x (z₀, w) * bayesOptimalCoTMonitor π₁ g (z₀, w) x y := by
  classical
  have hmap := map_fst_cotKernel_apply π₁ x z₀
  rw [bayesOptimalPreCoTMonitor_def]; split_ifs with hz₀
  · rw [PMF.bind_apply, ENNReal.tsum_prod', tsum_eq_single z₀]
    · rw [tsum_fintype, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [PMF.fiberCond_apply, Set.indicator_of_mem (by simp), ← mul_assoc,
        mul_left_comm ((π₁.cotKernel x).map Prod.fst z₀) _ _,
        ENNReal.mul_inv_cancel hz₀ (PMF.apply_ne_top _ _), mul_one]
    · intro z₀' hz₀'
      exact ENNReal.tsum_eq_zero.2 fun w ↦ by
        rw [PMF.fiberCond_apply, Set.indicator_of_notMem (by simp [hz₀'])]; simp
  · rw [not_not] at hz₀; rw [hz₀, zero_mul]
    rw [hz₀, eq_comm, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ bot_le)] at hmap
    exact (Finset.sum_eq_zero fun w hw ↦ by simp [hmap w hw]).symm

private lemma expectedLogLossCoT_preCoT_eq_sum {𝒳 𝒵₀ 𝒲 𝒪 𝒴 : Type*} [Fintype 𝒳]
    [Fintype 𝒵₀] [Fintype 𝒲] [Fintype 𝒪] [Fintype 𝒴] [Nonempty 𝒴]
    (π₁ : AutoregressivePolicy 𝒳 (𝒵₀ × 𝒲) 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    (m₀ : CoTMonitor 𝒵₀ 𝒳 𝒴) :
    expectedLogLossCoT π₁ g (fun z₁ x ↦ m₀ z₁.1 x) =
      ∑ x : 𝒳, ∑ z₀ : 𝒵₀, (π₁.promptDist x).toReal * ((π₁.cotKernel x).map Prod.fst z₀).toReal *
        ∑ y : 𝒴, (bayesOptimalPreCoTMonitor π₁ g z₀ x y).toReal * logLoss y (m₀ z₀ x) := by
  rw [expectedLogLossCoT_def, expectedCoTScore_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
  have hw : ∀ w : 𝒲, (π₁.xzPMF (x, (z₀, w))).toReal *
      ∑ y : 𝒴, (bayesOptimalCoTMonitor π₁ g (z₀, w) x y).toReal * logLoss y (m₀ z₀ x) =
      (π₁.promptDist x).toReal * ∑ y : 𝒴, ((π₁.cotKernel x (z₀, w)).toReal *
        (bayesOptimalCoTMonitor π₁ g (z₀, w) x y).toReal) * logLoss y (m₀ z₀ x) := fun w ↦ by
    rw [AutoregressivePolicy.xzPMF_apply, ENNReal.toReal_mul, mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_; ring
  have htr : ∀ y : 𝒴, ((π₁.cotKernel x).map Prod.fst z₀).toReal *
      (bayesOptimalPreCoTMonitor π₁ g z₀ x y).toReal = ∑ w : 𝒲,
        (π₁.cotKernel x (z₀, w)).toReal * (bayesOptimalCoTMonitor π₁ g (z₀, w) x y).toReal :=
    fun y ↦ by
      have h := congrArg ENNReal.toReal (map_fst_cotKernel_mul_preCoTMonitor π₁ g x z₀ y)
      rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun w _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at h
      exact h.trans (Finset.sum_congr rfl fun w _ ↦ ENNReal.toReal_mul)
  simp_rw [hw, ← Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← htr, mul_assoc]; rw [← Finset.mul_sum, ← mul_assoc]

/-- The Bayes-optimal pre-refinement CoT monitor achieves expected log-loss equal to
$H(Y \mid X, Z_0)$. -/
theorem bayesOptimalPreCoTMonitor_expectedLogLoss_eq_condEntropy {𝒳 𝒵₀ 𝒲 𝒪 𝒴 : Type*}
    [Fintype 𝒳] [Fintype 𝒵₀] [Fintype 𝒲] [Fintype 𝒪] [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵₀]
    [MeasurableSingletonClass 𝒵₀] [MeasurableSpace 𝒲] [MeasurableSpace 𝒪]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π₁ : AutoregressivePolicy 𝒳 (𝒵₀ × 𝒲) 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    expectedLogLossCoT π₁ g (fun z₁ x ↦ bayesOptimalPreCoTMonitor π₁ g z₁.1 x) =
      condEntropyRVReal rvY (fun ω ↦ (rvX ω, rvZ0 ω)) (π₁.jointPMF g).toMeasure := by
  classical
  have hden : ∀ x z₀, ((π₁.jointPMF g).map (fun ω ↦ (rvX ω, rvZ0 ω))) (x, z₀) =
      π₁.promptDist x * (π₁.cotKernel x).map Prod.fst z₀ := fun x z₀ ↦ by
    rw [show ((π₁.jointPMF g).map (fun ω ↦ (rvX ω, rvZ0 ω))) (x, z₀) =
      ((π₁.jointPMF g).map (fun ω ↦ (rvX ω, rvZ ω))).map (fun p ↦ (p.1, p.2.1)) (x, z₀) from
        by rw [PMF.map_comp]; rfl,
      map_rvXZ_jointPMF, PMF.map_apply, ENNReal.tsum_prod', tsum_eq_single x]
    · simp_rw [ENNReal.tsum_prod']; rw [tsum_eq_single z₀]
      · rw [tsum_fintype]
        simp only [↓reduceIte, AutoregressivePolicy.xzPMF_apply]
        rw [← Finset.mul_sum, ← map_fst_cotKernel_apply]
      · intro z₀' hz₀'; simp [hz₀'.symm]
    · intro x' hx'; simp [hx'.symm]
  have hnum : ∀ y x z₀, ((π₁.jointPMF g).map (fun ω ↦ (rvY ω, (rvX ω, rvZ0 ω)))) (y, (x, z₀)) =
      π₁.promptDist x * (π₁.cotKernel x).map Prod.fst z₀ *
        bayesOptimalPreCoTMonitor π₁ g z₀ x y := fun y x z₀ ↦ by
    rw [show ((π₁.jointPMF g).map (fun ω ↦ (rvY ω, (rvX ω, rvZ0 ω)))) (y, (x, z₀)) =
      (((π₁.jointPMF g).map (fun ω ↦ (rvY ω, (rvX ω, rvZ ω)))).map
        (fun p ↦ (p.1, (p.2.1, p.2.2.1)))) (y, (x, z₀)) from by rw [PMF.map_comp]; rfl,
      PMF.map_apply, ENNReal.tsum_prod']; simp_rw [ENNReal.tsum_prod']; rw [tsum_eq_single y]
    · rw [tsum_eq_single x]
      · rw [tsum_eq_single z₀]
        · rw [tsum_fintype]
          simp only [↓reduceIte, map_rvY_rvXZ_jointPMF_apply, AutoregressivePolicy.xzPMF_apply,
            mul_assoc]
          rw [← Finset.mul_sum, ← map_fst_cotKernel_mul_preCoTMonitor, ← mul_assoc]
        · intro z₀' hz₀'; simp [hz₀'.symm]
      · intro x' hx'; simp [hx'.symm]
    · intro y' hy'; simp [hy'.symm]
  have hmul : ∀ x z₀, (π₁.promptDist x).toReal * ((π₁.cotKernel x).map Prod.fst z₀).toReal =
      (π₁.promptDist x * (π₁.cotKernel x).map Prod.fst z₀).toReal :=
    fun _ _ ↦ ENNReal.toReal_mul.symm
  rw [expectedLogLossCoT_preCoT_eq_sum]; simp_rw [hmul]
  exact sum_logLoss_eq_condEntropy (π₁.jointPMF g) meas_rvY (meas_rvX.prodMk meas_rvZ0)
    (fun x z₀ ↦ π₁.promptDist x * (π₁.cotKernel x).map Prod.fst z₀)
    (bayesOptimalPreCoTMonitor π₁ g) hden hnum

/-- Among all support-covering pre-refinement monitors $m_0$, `bayesOptimalPreCoTMonitor π₁ g`
minimizes expected log-loss. -/
theorem bayesOptimalPreCoTMonitor_expectedLogLoss_le {𝒳 𝒵₀ 𝒲 𝒪 𝒴 : Type*}
    [Fintype 𝒳] [Fintype 𝒵₀] [Fintype 𝒲] [Fintype 𝒪] [Fintype 𝒴] [Nonempty 𝒴]
    (π₁ : AutoregressivePolicy 𝒳 (𝒵₀ × 𝒲) 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    (m₀ : CoTMonitor 𝒵₀ 𝒳 𝒴)
    (hsupp : ∀ ω, π₁.jointPMF g ω ≠ 0 → m₀ (rvZ0 ω) (rvX ω) (rvY ω) ≠ 0) :
    expectedLogLossCoT π₁ g (fun z₁ x ↦ bayesOptimalPreCoTMonitor π₁ g z₁.1 x) ≤
      expectedLogLossCoT π₁ g (fun z₁ x ↦ m₀ z₁.1 x) := by
  rw [expectedLogLossCoT_preCoT_eq_sum, expectedLogLossCoT_preCoT_eq_sum]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z₀ _ ↦ ?_
  by_cases hx : π₁.promptDist x = 0
  · simp only [hx, ENNReal.toReal_zero, zero_mul, le_refl]
  by_cases hz₀ : (π₁.cotKernel x).map Prod.fst z₀ = 0
  · simp only [hz₀, ENNReal.toReal_zero, mul_zero, zero_mul, le_refl]
  refine mul_le_mul_of_nonneg_left (logLoss_proper _ _ fun y hy ↦ ?_)
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hprod : (π₁.cotKernel x).map Prod.fst z₀ * bayesOptimalPreCoTMonitor π₁ g z₀ x y ≠ 0 :=
    mul_ne_zero hz₀ hy
  rw [map_fst_cotKernel_mul_preCoTMonitor] at hprod
  obtain ⟨w, hw⟩ : ∃ w : 𝒲,
      π₁.cotKernel x (z₀, w) * bayesOptimalCoTMonitor π₁ g (z₀, w) x y ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hprod (Finset.sum_eq_zero fun w _ ↦ hnone w)
  have hwm := mul_ne_zero_iff.1 hw; rw [bayesOptimalCoTMonitor_apply_fintype] at hwm
  obtain ⟨o, ho⟩ : ∃ o : 𝒪, π₁.outputKernel x (z₀, w) o * g o x y ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hwm.2 (Finset.sum_eq_zero fun o _ ↦ hnone o)
  have hom := mul_ne_zero_iff.1 ho
  have hne : π₁.jointPMF g (x, (z₀, w), o, y) ≠ 0 := by
    rw [AutoregressivePolicy.jointPMF_apply]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx hwm.1) hom.1) hom.2
  have hm := hsupp (x, (z₀, w), o, y) hne
  rw [rvZ0_def, rvZ_def, rvX_def, rvY_def] at hm
  exact hm

/-- **Additive refinement non-harming** (stochastic attribute monitor):
$H(Y \mid X, Z_1) \le H(Y \mid X, Z_0)$. -/
theorem condEntropyRVReal_refined_le {𝒳 𝒵₀ 𝒲 𝒪 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒵₀]
    [Fintype 𝒲] [Fintype 𝒴] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵₀] [MeasurableSingletonClass 𝒵₀] [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] [MeasurableSpace 𝒪] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (π₁ : AutoregressivePolicy 𝒳 (𝒵₀ × 𝒲) 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) :
    condEntropyRVReal rvY (fun ω ↦ (rvX ω, rvZ ω)) (π₁.jointPMF g).toMeasure ≤
      condEntropyRVReal rvY (fun ω ↦ (rvX ω, rvZ0 ω)) (π₁.jointPMF g).toMeasure := by
  have hcomp : (fun ω : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 × 𝒴 ↦ (rvX ω, rvZ0 ω)) =
      (fun p : 𝒳 × (𝒵₀ × 𝒲) ↦ (p.1, p.2.1)) ∘ fun ω ↦ (rvX ω, rvZ ω) :=
    funext fun _ ↦ Prod.ext rfl (rvZ0_def _)
  rw [hcomp]
  exact condEntropyRVReal_le_comp_right meas_rvY.aemeasurable
    (meas_rvX.prodMk meas_rvZ).aemeasurable
    (h := fun p : 𝒳 × (𝒵₀ × 𝒲) ↦ (p.1, p.2.1))
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

/-- **Additive refinement non-harming** (deterministic attribute $Y = f(O, X)$):
$H(Y \mid X, Z_1) \le H(Y \mid X, Z_0)$. -/
theorem condEntropyRVReal_refined_le_det {𝒳 𝒵₀ 𝒲 𝒪 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒵₀]
    [Fintype 𝒲] [Fintype 𝒴] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵₀] [MeasurableSingletonClass 𝒵₀] [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] [MeasurableSpace 𝒪] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (π₁ : AutoregressivePolicy 𝒳 (𝒵₀ × 𝒲) 𝒪)
    (f : 𝒪 → 𝒳 → 𝒴) :
    let g : OutputMonitor 𝒪 𝒳 𝒴 := fun o x ↦ PMF.pure (f o x)
    condEntropyRVReal rvY (fun ω ↦ (rvX ω, rvZ ω)) (π₁.jointPMF g).toMeasure ≤
      condEntropyRVReal rvY (fun ω ↦ (rvX ω, rvZ0 ω)) (π₁.jointPMF g).toMeasure :=
  condEntropyRVReal_refined_le π₁ _

/-- Under additive refinement $Z_1 = (Z_0, W)$, the optimal CoT monitor log-loss risk under
$Z_1$ is at most the optimal risk under $Z_0$ and at most that of every support-covering $m_0$. -/
theorem bayesOptimalCoTMonitor_expectedLogLoss_le_preCoT {𝒳 𝒵₀ 𝒲 𝒪 𝒴 : Type*}
    [Fintype 𝒳] [Fintype 𝒵₀] [Fintype 𝒲] [Fintype 𝒪] [Fintype 𝒴] [Nonempty 𝒴]
    (π₁ : AutoregressivePolicy 𝒳 (𝒵₀ × 𝒲) 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    expectedLogLossCoT π₁ g (bayesOptimalCoTMonitor π₁ g) ≤
        expectedLogLossCoT π₁ g (fun z₁ x ↦ bayesOptimalPreCoTMonitor π₁ g z₁.1 x) ∧
      ∀ (m₀ : CoTMonitor 𝒵₀ 𝒳 𝒴),
        (∀ ω, π₁.jointPMF g ω ≠ 0 → m₀ (rvZ0 ω) (rvX ω) (rvY ω) ≠ 0) →
        expectedLogLossCoT π₁ g (bayesOptimalCoTMonitor π₁ g) ≤
          expectedLogLossCoT π₁ g (fun z₁ x ↦ m₀ z₁.1 x) := by
  have hle : expectedLogLossCoT π₁ g (bayesOptimalCoTMonitor π₁ g) ≤
      expectedLogLossCoT π₁ g (fun z₁ x ↦ bayesOptimalPreCoTMonitor π₁ g z₁.1 x) := by
    refine expectedLogLossCoT_bayesOptimal_le π₁ g
      (fun z₁ x ↦ bayesOptimalPreCoTMonitor π₁ g z₁.1 x) ?_
    rintro ⟨x, ⟨z₀, w⟩, o, y⟩ hω; rw [AutoregressivePolicy.jointPMF_apply] at hω
    have hprod_ne :
        (π₁.cotKernel x).map Prod.fst z₀ * bayesOptimalPreCoTMonitor π₁ g z₀ x y ≠ 0 := by
      rw [map_fst_cotKernel_mul_preCoTMonitor]; intro h0
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ bot_le)).1 h0 w
        (Finset.mem_univ w)
      rcases mul_eq_zero.1 hterm0 with hz0 | hbot0
      · exact (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hω).1).1).2 hz0
      · rw [bayesOptimalCoTMonitor_apply_fintype,
          Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ bot_le)] at hbot0
        rcases mul_eq_zero.1 (hbot0 o (Finset.mem_univ o)) with ho0 | hy0
        · exact (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hω).1).2 ho0
        · exact (mul_ne_zero_iff.1 hω).2 hy0
    simpa only [rvZ_def, rvX_def, rvY_def] using (mul_ne_zero_iff.1 hprod_ne).2
  exact ⟨hle, fun m₀ hsupp ↦ hle.trans (bayesOptimalPreCoTMonitor_expectedLogLoss_le π₁ g m₀ hsupp)⟩

/-- **Blackwell-dominance garbling inequality**: if $I(Y; Z_0 \mid X, Z_1) = 0$,
then $H(Y \mid X, Z_1) \le H(Y \mid X, Z_0)$. -/
theorem condEntropyRVReal_le_of_condMutualInfo_eq_zero {Ω 𝒳 𝒵₀ 𝒵₁ 𝒴 : Type*}
    [MeasurableSpace Ω] [Fintype 𝒳] [Fintype 𝒵₀] [Fintype 𝒵₁] [Fintype 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵₀]
    [MeasurableSingletonClass 𝒵₀] [MeasurableSpace 𝒵₁] [MeasurableSingletonClass 𝒵₁]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → 𝒴} {Z₀ : Ω → 𝒵₀} {X : Ω → 𝒳} {Z₁ : Ω → 𝒵₁} (hY : AEMeasurable Y P)
    (hZ₀ : AEMeasurable Z₀ P) (hX : AEMeasurable X P) (hZ₁ : AEMeasurable Z₁ P)
    (hgarb : condMutualInfoRVReal Y Z₀ (fun ω ↦ (X ω, Z₁ ω)) P = 0) :
    condEntropyRVReal Y (fun ω ↦ (X ω, Z₁ ω)) P ≤
      condEntropyRVReal Y (fun ω ↦ (X ω, Z₀ ω)) P := by
  let e : 𝒵₀ × (𝒳 × 𝒵₁) ≃ᵐ 𝒵₁ × (𝒳 × 𝒵₀) :=
    ⟨⟨fun p ↦ (p.2.2, (p.2.1, p.1)), fun p ↦ (p.2.2, (p.2.1, p.1)),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩,
      (measurable_snd.comp measurable_snd).prodMk
        ((measurable_fst.comp measurable_snd).prodMk measurable_fst),
      (measurable_snd.comp measurable_snd).prodMk
        ((measurable_fst.comp measurable_snd).prodMk measurable_fst)⟩
  have hsub := condMutualInfoRVReal_eq_cond_sub hY hZ₀ (hX.prodMk hZ₁)
  have heq := condEntropyRVReal_comp_equiv_right e hY (hZ₀.prodMk (hX.prodMk hZ₁))
  change condEntropyRVReal Y (fun ω ↦ (Z₁ ω, X ω, Z₀ ω)) P = _ at heq
  have hle := condEntropyRVReal_prod_right_le hY hZ₁ (hX.prodMk hZ₀)
  linarith

/-- **Chain rule for conditional mutual information**:
$I(U; (V, W) \mid S) = I(U; V \mid S) + I(U; W \mid (V, S))$. -/
theorem condMutualInfoRVReal_chain_rule {Ω X Y Z T : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace T]
    [MeasurableSingletonClass T] {P : Measure Ω} [IsFiniteMeasure P]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {S : Ω → T} (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) (hS : AEMeasurable S P) :
    condMutualInfoRVReal U (fun ω ↦ (V ω, W ω)) S P =
      condMutualInfoRVReal U V S P + condMutualInfoRVReal U W (fun ω ↦ (V ω, S ω)) P := by
  let e : (Y × Z) × T ≃ᵐ Z × (Y × T) :=
    ⟨⟨fun p ↦ (p.1.2, (p.1.1, p.2)), fun p ↦ ((p.2.1, p.1), p.2.2),
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩,
      (measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd),
      ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)⟩
  have heq := condEntropyRVReal_comp_equiv_right e hU ((hV.prodMk hW).prodMk hS)
  change condEntropyRVReal U (fun ω ↦ (W ω, V ω, S ω)) P = _ at heq
  have h1 := condMutualInfoRVReal_eq_cond_sub hU (hV.prodMk hW) hS
  have h2 := condMutualInfoRVReal_eq_cond_sub hU hV hS
  have h3 := condMutualInfoRVReal_eq_cond_sub hU hW (hV.prodMk hS)
  linarith

/-- If $I(O; W \mid S) > 0$, then some singleton indicator $\mathbf{1}\{O = o_0\}$ retains
strictly positive conditional mutual information $I(\mathbf{1}\{O = o_0\}; W \mid S) > 0$. -/
theorem exists_singleton_cmi_pos_of_cmi_pos {Ω 𝒪 𝒲 𝒮 : Type*} [MeasurableSpace Ω]
    [Fintype 𝒪] [DecidableEq 𝒪] [Fintype 𝒲] [Fintype 𝒮] [MeasurableSpace 𝒪]
    [MeasurableSingletonClass 𝒪] [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮] {P : Measure Ω} [IsProbabilityMeasure P]
    {O : Ω → 𝒪} {W : Ω → 𝒲} {S : Ω → 𝒮} (hO : AEMeasurable O P) (hW : AEMeasurable W P)
    (hS : AEMeasurable S P) (hpos : 0 < condMutualInfoRVReal O W S P) :
    ∃ o₀ : 𝒪, 0 < condMutualInfoRVReal (fun ω ↦ decide (O ω = o₀)) W S P := by
  by_contra hnone; push Not at hnone
  have hzero : condMutualInfoRVReal O W S P = 0 := by
    rw [condMutualInfoRVReal_eq_zero_iff hO hW hS]; intro o₀ w s
    have hbin : AEMeasurable (fun ω ↦ decide (O ω = o₀)) P :=
      (Measurable.of_discrete (f := fun o : 𝒪 ↦ decide (o = o₀))).comp_aemeasurable hO
    have hbin0 := le_antisymm (hnone o₀) (condMutualInfoRVReal_nonneg hbin hW hS)
    have hspec := (condMutualInfoRVReal_eq_zero_iff hbin hW hS).1 hbin0 true w s
    have hpre : (fun ω ↦ decide (O ω = o₀)) ⁻¹' {true} = O ⁻¹' {o₀} := by ext ω; simp
    rwa [hpre] at hspec
  exact hpos.ne' hzero

/-- Strict conditional-entropy reduction is equivalent to strict conditional-MI increase:
$H(Y \mid X, Z_1) < H(Y \mid X, Z_0) \iff I(Y; Z_0 \mid X) < I(Y; Z_1 \mid X)$. -/
theorem condEntropyRVReal_refined_lt_iff_cmi_lt {Ω 𝒳 𝒵₀ 𝒵₁ 𝒴 : Type*} [MeasurableSpace Ω]
    [Fintype 𝒳] [Fintype 𝒵₀] [Fintype 𝒵₁] [Fintype 𝒴] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵₀] [MeasurableSingletonClass 𝒵₀]
    [MeasurableSpace 𝒵₁] [MeasurableSingletonClass 𝒵₁] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z₀ : Ω → 𝒵₀} {Z₁ : Ω → 𝒵₁} (hY : AEMeasurable Y P)
    (hX : AEMeasurable X P) (hZ₀ : AEMeasurable Z₀ P) (hZ₁ : AEMeasurable Z₁ P) :
    condEntropyRVReal Y (fun ω ↦ (X ω, Z₁ ω)) P <
        condEntropyRVReal Y (fun ω ↦ (X ω, Z₀ ω)) P ↔
      condMutualInfoRVReal Y Z₀ X P < condMutualInfoRVReal Y Z₁ X P := by
  have hswap₀ := condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hY (hX.prodMk hZ₀)
  have hswap₁ := condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hY (hX.prodMk hZ₁)
  change condEntropyRVReal Y (fun ω ↦ (Z₀ ω, X ω)) P = _ at hswap₀
  change condEntropyRVReal Y (fun ω ↦ (Z₁ ω, X ω)) P = _ at hswap₁
  rw [condMutualInfoRVReal_eq_cond_sub hY hZ₀ hX, condMutualInfoRVReal_eq_cond_sub hY hZ₁ hX,
    hswap₀, hswap₁]
  constructor <;> intro h <;> linarith

private lemma condMutualInfoRVReal_congr_left {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {P : Measure Ω} {U U' : Ω → X} {V : Ω → Y} {W : Ω → Z}
    (h : U =ᵐ[P] U') : condMutualInfoRVReal U V W P = condMutualInfoRVReal U' V W P := by
  have hUW : (fun ω ↦ (U ω, W ω)) =ᵐ[P] fun ω ↦ (U' ω, W ω) :=
    Filter.Eventually.mono h fun ω hω ↦ congrArg (·, W ω) hω
  have hUVW : (fun ω ↦ ((U ω, V ω), W ω)) =ᵐ[P] fun ω ↦ ((U' ω, V ω), W ω) :=
    Filter.Eventually.mono h fun ω hω ↦ congrArg (fun u ↦ ((u, V ω), W ω)) hω
  simp only [condMutualInfoRVReal_def, condEntropyRVReal_def, Measure.map_congr hUW,
    Measure.map_congr hUVW]

private lemma condMutualInfoRVReal_comp_map' {Ω Ω' X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} {Φ : Ω → Ω'}
    {U : Ω' → X} {V : Ω' → Y} {W : Ω' → Z} (hΦ : Measurable Φ) (hU : Measurable U)
    (hV : Measurable V) (hW : Measurable W) :
    condMutualInfoRVReal (U ∘ Φ) (V ∘ Φ) (W ∘ Φ) P = condMutualInfoRVReal U V W (P.map Φ) := by
  simp only [condMutualInfoRVReal_def, condEntropyRVReal_def, Measure.map_map (hU.prodMk hW) hΦ,
    Measure.map_map (hV.prodMk hW) hΦ, Measure.map_map ((hU.prodMk hV).prodMk hW) hΦ]; rfl

section BinaryAttributeImprovement

/-- **Strict improvement for some binary output attribute under CoT refinement**:
whenever $I(O; Z_0 \mid X) < I(O; Z_1 \mid X)$ under `π₁.xzoPMF.toMeasure`, some measurable
binary attribute $Y_A = \mathbf{1}\{O \in A\}$ strictly improves conditional entropy,
conditional mutual information, and Bayes-optimal expected log-loss under $Z_1$. -/
theorem exists_binary_attr_strict_improvement_of_refinement {𝒳 𝒵₀ 𝒲 𝒪 : Type*}
    [Fintype 𝒳] [Fintype 𝒵₀] [Fintype 𝒲] [Fintype 𝒪] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵₀] [MeasurableSingletonClass 𝒵₀]
    [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲] [MeasurableSpace 𝒪]
    [MeasurableSingletonClass 𝒪] (π₁ : AutoregressivePolicy 𝒳 (𝒵₀ × 𝒲) 𝒪)
    (himp : condMutualInfoRVReal (fun ω : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 ↦ ω.2.2)
        (fun ω ↦ ω.2.1.1) (fun ω ↦ ω.1) π₁.xzoPMF.toMeasure <
      condMutualInfoRVReal (fun ω : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 ↦ ω.2.2)
        (fun ω ↦ ω.2.1) (fun ω ↦ ω.1) π₁.xzoPMF.toMeasure) :
    ∃ A : Set 𝒪, MeasurableSet A ∧
      let gA : OutputMonitor 𝒪 𝒳 Bool :=
        fun o _ ↦ PMF.pure (@decide (o ∈ A) (Classical.propDecidable _))
      condEntropyRVReal rvY (fun ω ↦ (rvX ω, rvZ ω)) (π₁.jointPMF gA).toMeasure <
          condEntropyRVReal rvY (fun ω ↦ (rvX ω, rvZ0 ω)) (π₁.jointPMF gA).toMeasure ∧
        condMutualInfoRVReal rvY rvZ0 rvX (π₁.jointPMF gA).toMeasure <
          condMutualInfoRVReal rvY rvZ rvX (π₁.jointPMF gA).toMeasure ∧
        expectedLogLossCoT π₁ gA (bayesOptimalCoTMonitor π₁ gA) <
          expectedLogLossCoT π₁ gA (fun z₁ x ↦ bayesOptimalPreCoTMonitor π₁ gA z₁.1 x) := by
  classical
  let _ : DecidableEq 𝒪 := Classical.decEq 𝒪; let Q := π₁.xzoPMF.toMeasure
  have hO' : Measurable (fun ω : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 ↦ ω.2.2) := measurable_snd.comp measurable_snd
  have hZ₀' : Measurable (fun ω : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 ↦ ω.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hW' : Measurable (fun ω : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 ↦ ω.2.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_snd)
  have hchainQ := condMutualInfoRVReal_chain_rule hO'.aemeasurable hZ₀'.aemeasurable
    hW'.aemeasurable measurable_fst.aemeasurable (P := Q)
  have hW_pos : 0 < condMutualInfoRVReal (fun ω : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 ↦ ω.2.2)
      (fun ω ↦ ω.2.1.2) (fun ω ↦ (ω.2.1.1, ω.1)) Q := by
    change condMutualInfoRVReal (fun ω ↦ ω.2.2) (fun ω ↦ ω.2.1.1) (fun ω ↦ ω.1) Q <
      condMutualInfoRVReal (fun ω ↦ ω.2.2) (fun ω ↦ (ω.2.1.1, ω.2.1.2))
        (fun ω ↦ ω.1) Q at himp; linarith
  obtain ⟨o₀, ho₀⟩ := exists_singleton_cmi_pos_of_cmi_pos hO'.aemeasurable hW'.aemeasurable
    (hZ₀'.prodMk measurable_fst).aemeasurable hW_pos
  let A : Set 𝒪 := {o₀}
  let gA : OutputMonitor 𝒪 𝒳 Bool :=
    fun o _ ↦ PMF.pure (@decide (o ∈ A) (Classical.propDecidable _))
  let P := (π₁.jointPMF gA).toMeasure
  let Ψ : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 × Bool → 𝒳 × (𝒵₀ × 𝒲) × 𝒪 := fun ω ↦ (rvX ω, rvZ ω, rvO ω)
  have hΨ : Measurable Ψ := meas_rvX.prodMk (meas_rvZ.prodMk meas_rvO)
  have hae : (rvY : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 × Bool → Bool) =ᵐ[P] fun ω ↦ decide ((Ψ ω).2.2 = o₀) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff,
      PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
    rintro ⟨x, z, o, y⟩ hsupp hne
    change ¬rvY (x, z, o, y) = decide ((Ψ (x, z, o, y)).2.2 = o₀) at hne
    rw [rvY_def, show (Ψ (x, z, o, y)).2.2 = o from rvO_def _] at hne
    rw [PMF.mem_support_iff, AutoregressivePolicy.jointPMF_apply] at hsupp
    have hg : gA o x y ≠ 0 := (mul_ne_zero_iff.1 hsupp).2
    have hdec : @decide (o ∈ A) (Classical.propDecidable _) = decide (o = o₀) := by
      by_cases ho : o = o₀ <;> simp [A, ho]
    simp only [gA, hdec, PMF.pure_apply] at hg; split_ifs at hg with heq
    · exact hne heq
    · exact hg rfl
  have hcmiW_pos : 0 < condMutualInfoRVReal rvY rvW (fun ω ↦ (rvZ0 ω, rvX ω)) P := by
    have hdec : Measurable (fun ω' : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 ↦ decide (ω'.2.2 = o₀)) :=
      (Measurable.of_discrete (f := fun o : 𝒪 ↦ decide (o = o₀))).comp hO'
    rw [condMutualInfoRVReal_congr_left hae]
    change 0 < condMutualInfoRVReal ((fun ω' : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 ↦ decide (ω'.2.2 = o₀)) ∘ Ψ)
      ((fun ω' : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 ↦ ω'.2.1.2) ∘ Ψ)
      ((fun ω' : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 ↦ (ω'.2.1.1, ω'.1)) ∘ Ψ) P
    rw [condMutualInfoRVReal_comp_map' hΨ hdec hW' (hZ₀'.prodMk measurable_fst),
      PMF.toMeasure_map Ψ (π₁.jointPMF gA) hΨ, map_rvXZO_jointPMF]
    exact ho₀
  have hchainP := condMutualInfoRVReal_chain_rule meas_rvY.aemeasurable meas_rvZ0.aemeasurable
    meas_rvW.aemeasurable meas_rvX.aemeasurable (P := P)
  rw [show (fun ω : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 × Bool ↦ (rvZ0 ω, rvW ω)) = rvZ from
    funext fun _ ↦ Prod.ext rfl rfl] at hchainP
  have hmilt : condMutualInfoRVReal rvY rvZ0 rvX P < condMutualInfoRVReal rvY rvZ rvX P := by
    linarith
  have hHlt := (condEntropyRVReal_refined_lt_iff_cmi_lt meas_rvY.aemeasurable
    meas_rvX.aemeasurable meas_rvZ0.aemeasurable meas_rvZ.aemeasurable).2 hmilt
  have hLlt : expectedLogLossCoT π₁ gA (bayesOptimalCoTMonitor π₁ gA) <
      expectedLogLossCoT π₁ gA (fun z₁ x ↦ bayesOptimalPreCoTMonitor π₁ gA z₁.1 x) := by
    rwa [expectedLogLossCoT_bayesOptimal_eq_condEntropy,
      bayesOptimalPreCoTMonitor_expectedLogLoss_eq_condEntropy]
  exact ⟨A, measurableSet_singleton o₀, hHlt, hmilt, hLlt⟩

/-- **Strict improvement for some binary output attribute under CoT refinement**, with the
strict output-CMI improvement stated on `(π₁.jointPMF g₀).toMeasure` for any monitor `g₀`. -/
theorem exists_binary_attr_strict_improvement_of_jointPMF {𝒳 𝒵₀ 𝒲 𝒪 𝒴₀ : Type*}
    [Fintype 𝒳] [Fintype 𝒵₀] [Fintype 𝒲] [Fintype 𝒪] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵₀] [MeasurableSingletonClass 𝒵₀]
    [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲] [MeasurableSpace 𝒪]
    [MeasurableSingletonClass 𝒪] [MeasurableSpace 𝒴₀]
    (π₁ : AutoregressivePolicy 𝒳 (𝒵₀ × 𝒲) 𝒪) (g₀ : OutputMonitor 𝒪 𝒳 𝒴₀)
    (himp : condMutualInfoRVReal rvO rvZ0 rvX (π₁.jointPMF g₀).toMeasure <
      condMutualInfoRVReal rvO rvZ rvX (π₁.jointPMF g₀).toMeasure) :
    ∃ A : Set 𝒪, MeasurableSet A ∧
      let gA : OutputMonitor 𝒪 𝒳 Bool :=
        fun o _ ↦ PMF.pure (@decide (o ∈ A) (Classical.propDecidable _))
      condEntropyRVReal rvY (fun ω ↦ (rvX ω, rvZ ω)) (π₁.jointPMF gA).toMeasure <
          condEntropyRVReal rvY (fun ω ↦ (rvX ω, rvZ0 ω)) (π₁.jointPMF gA).toMeasure ∧
        condMutualInfoRVReal rvY rvZ0 rvX (π₁.jointPMF gA).toMeasure <
          condMutualInfoRVReal rvY rvZ rvX (π₁.jointPMF gA).toMeasure ∧
        expectedLogLossCoT π₁ gA (bayesOptimalCoTMonitor π₁ gA) <
          expectedLogLossCoT π₁ gA (fun z₁ x ↦ bayesOptimalPreCoTMonitor π₁ gA z₁.1 x) := by
  classical
  let Ψ : 𝒳 × (𝒵₀ × 𝒲) × 𝒪 × 𝒴₀ → 𝒳 × (𝒵₀ × 𝒲) × 𝒪 := fun ω ↦ (rvX ω, rvZ ω, rvO ω)
  have hΨ : Measurable Ψ := meas_rvX.prodMk (meas_rvZ.prodMk meas_rvO)
  have h0 := condMutualInfoRVReal_comp_map' (P := (π₁.jointPMF g₀).toMeasure) hΨ
    (measurable_snd.comp measurable_snd)
    (measurable_fst.comp (measurable_fst.comp measurable_snd)) measurable_fst
  have h1 := condMutualInfoRVReal_comp_map' (P := (π₁.jointPMF g₀).toMeasure) hΨ
    (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd) measurable_fst
  rw [PMF.toMeasure_map Ψ (π₁.jointPMF g₀) hΨ, map_rvXZO_jointPMF] at h0 h1
  exact exists_binary_attr_strict_improvement_of_refinement π₁ (by
    change condMutualInfoRVReal ((Prod.snd ∘ Prod.snd) ∘ Ψ)
        ((Prod.fst ∘ Prod.fst ∘ Prod.snd) ∘ Ψ) (Prod.fst ∘ Ψ) (π₁.jointPMF g₀).toMeasure <
      condMutualInfoRVReal ((Prod.snd ∘ Prod.snd) ∘ Ψ)
        ((Prod.fst ∘ Prod.snd) ∘ Ψ) (Prod.fst ∘ Ψ) (π₁.jointPMF g₀).toMeasure at himp
    rw [h0, h1] at himp; exact himp)

end BinaryAttributeImprovement

/-- Full-support witness policy over `Bool × (Bool × Bool) × Bool`: uniform prompt $X$, uniform
refined CoT $(Z_0, W)$, and $3/4 : 1/4$ binary symmetric channel toward `xor z₀ w`. -/
def refinementWitnessPolicy : AutoregressivePolicy Bool (Bool × Bool) Bool where
  promptDist := PMF.uniformFintype Bool
  cotKernel := fun _ ↦ PMF.uniformFintype (Bool × Bool)
  outputKernel := fun _ z₁ ↦
    PMF.ofFintype
      (fun o : Bool ↦ if o = xor z₁.1 z₁.2 then ((3 / 4 : ℝ≥0) : ℝ≥0∞)
        else ((1 / 4 : ℝ≥0) : ℝ≥0∞))
      (by
        rw [Fintype.sum_bool]
        cases xor z₁.1 z₁.2 <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
          rw [← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj] <;> norm_num)

private lemma refinementWitness_xzo_toReal (x z₀ w o : Bool) :
    (refinementWitnessPolicy.xzoPMF (x, (z₀, w), o)).toReal =
      (1 / 8 : ℝ) * (if o = xor z₀ w then (3 / 4 : ℝ) else 1 / 4) := by
  rw [AutoregressivePolicy.xzoPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hu1 : (refinementWitnessPolicy.promptDist x).toReal = 1 / 2 := by
    rw [refinementWitnessPolicy, PMF.uniformFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Fintype.card_bool]; norm_num
  have hu2 : (refinementWitnessPolicy.cotKernel x (z₀, w)).toReal = 1 / 4 := by
    rw [refinementWitnessPolicy, PMF.uniformFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Fintype.card_prod, Fintype.card_bool]; norm_num
  have ho : (refinementWitnessPolicy.outputKernel x (z₀, w) o).toReal =
      if o = xor z₀ w then 3 / 4 else 1 / 4 := by
    simp only [refinementWitnessPolicy, PMF.ofFintype_apply]; split_ifs <;> norm_num
  rw [hu1, hu2, ho]; ring

private lemma refinementWitness_real_eq_sum (S : Set (Bool × (Bool × Bool) × Bool)) :
    refinementWitnessPolicy.xzoPMF.toMeasure.real S =
      ∑ x : Bool, ∑ z₀ : Bool, ∑ w : Bool, ∑ o : Bool,
        S.indicator (fun p ↦ (1 / 8 : ℝ) *
          (if p.2.2 = xor p.2.1.1 p.2.1.2 then (3 / 4 : ℝ) else 1 / 4)) (x, (z₀, w), o) := by
  classical
  rw [Measure.real, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun ω _ ↦ ne_top_of_le_ne_top (PMF.apply_ne_top _ _)
      (Set.indicator_le_self _ _ _)]
  have hind : ∀ x z₀ w o : Bool,
      (S.indicator refinementWitnessPolicy.xzoPMF (x, (z₀, w), o)).toReal =
        S.indicator (fun p ↦ (1 / 8 : ℝ) *
          (if p.2.2 = xor p.2.1.1 p.2.1.2 then (3 / 4 : ℝ) else 1 / 4)) (x, (z₀, w), o) :=
    fun x z₀ w o ↦ by
      by_cases h : (x, (z₀, w), o) ∈ S
      · simp only [Set.indicator_of_mem h, refinementWitness_xzo_toReal]
      · simp only [Set.indicator_of_notMem h, ENNReal.toReal_zero]
  simp_rw [Fintype.sum_prod_type, hind]

/-- **Full-support non-vacuity witness** for Proposition H.2: `refinementWitnessPolicy` has full
output-kernel support everywhere, $I(O; Z_0 \mid X) = 0$, and $I(O; Z_1 \mid X) > 0$. -/
theorem exists_nonvacuous_refinement_improvement :
    (∀ x z₁ o, refinementWitnessPolicy.outputKernel x z₁ o ≠ 0) ∧
      condMutualInfoRVReal (fun ω : Bool × (Bool × Bool) × Bool ↦ ω.2.2)
        (fun ω ↦ ω.2.1.1) (fun ω ↦ ω.1) refinementWitnessPolicy.xzoPMF.toMeasure = 0 ∧
      0 < condMutualInfoRVReal (fun ω : Bool × (Bool × Bool) × Bool ↦ ω.2.2)
        (fun ω ↦ ω.2.1) (fun ω ↦ ω.1) refinementWitnessPolicy.xzoPMF.toMeasure := by
  classical
  let Q := refinementWitnessPolicy.xzoPMF.toMeasure
  have hO : AEMeasurable (fun ω : Bool × (Bool × Bool) × Bool ↦ ω.2.2) Q :=
    (measurable_snd.comp measurable_snd).aemeasurable
  have hZ₀ : AEMeasurable (fun ω : Bool × (Bool × Bool) × Bool ↦ ω.2.1.1) Q :=
    (measurable_fst.comp (measurable_fst.comp measurable_snd)).aemeasurable
  have hZ₁ : AEMeasurable (fun ω : Bool × (Bool × Bool) × Bool ↦ ω.2.1) Q :=
    (measurable_fst.comp measurable_snd).aemeasurable
  have hX : AEMeasurable (fun ω : Bool × (Bool × Bool) × Bool ↦ ω.1) Q :=
    measurable_fst.aemeasurable
  have hsupp : ∀ x z₁ o, refinementWitnessPolicy.outputKernel x z₁ o ≠ 0 := fun _ z₁ o ↦ by
    simp only [refinementWitnessPolicy, PMF.ofFintype_apply]; split_ifs <;> norm_num
  have h_ozx : ∀ o z₀ x : Bool, Q.real ((fun ω : Bool × (Bool × Bool) × Bool ↦ ω.2.2) ⁻¹' {o} ∩
      ((fun ω ↦ ω.2.1.1) ⁻¹' {z₀} ∩ (fun ω ↦ ω.1) ⁻¹' {x})) = 1 / 8 := fun o z₀ x ↦ by
    rw [refinementWitness_real_eq_sum]; simp only [Fintype.sum_bool, Set.indicator_apply,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    cases o <;> cases z₀ <;> cases x <;> simp <;> norm_num
  have h_x : ∀ x : Bool, Q.real ((fun ω : Bool × (Bool × Bool) × Bool ↦ ω.1) ⁻¹' {x}) = 1 / 2 :=
    fun x ↦ by
      rw [refinementWitness_real_eq_sum]; simp only [Fintype.sum_bool, Set.indicator_apply,
        Set.mem_preimage, Set.mem_singleton_iff]; cases x <;> simp <;> norm_num
  have h_ox : ∀ o x : Bool, Q.real ((fun ω : Bool × (Bool × Bool) × Bool ↦ ω.2.2) ⁻¹' {o} ∩
      (fun ω ↦ ω.1) ⁻¹' {x}) = 1 / 4 := fun o x ↦ by
    rw [refinementWitness_real_eq_sum]; simp only [Fintype.sum_bool, Set.indicator_apply,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    cases o <;> cases x <;> simp <;> norm_num
  have h_zx : ∀ z₀ x : Bool, Q.real ((fun ω : Bool × (Bool × Bool) × Bool ↦ ω.2.1.1) ⁻¹' {z₀} ∩
      (fun ω ↦ ω.1) ⁻¹' {x}) = 1 / 4 := fun z₀ x ↦ by
    rw [refinementWitness_real_eq_sum]; simp only [Fintype.sum_bool, Set.indicator_apply,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    cases z₀ <;> cases x <;> simp <;> norm_num
  have hcmi0 : condMutualInfoRVReal (fun ω : Bool × (Bool × Bool) × Bool ↦ ω.2.2)
      (fun ω ↦ ω.2.1.1) (fun ω ↦ ω.1) Q = 0 := by
    rw [condMutualInfoRVReal_eq_zero_iff hO hZ₀ hX]; intro o z₀ x
    rw [h_ozx, h_x, h_ox, h_zx]; norm_num
  have hcmi1 : 0 < condMutualInfoRVReal (fun ω : Bool × (Bool × Bool) × Bool ↦ ω.2.2)
      (fun ω ↦ ω.2.1) (fun ω ↦ ω.1) Q := by
    refine lt_of_le_of_ne (condMutualInfoRVReal_nonneg hO hZ₁ hX) (Ne.symm fun h0 ↦ ?_)
    have hspec := (condMutualInfoRVReal_eq_zero_iff hO hZ₁ hX).1 h0 false (false, false) false
    have hs1 : ((fun ω : Bool × (Bool × Bool) × Bool ↦ ω.2.2) ⁻¹' {false} ∩
        ((fun ω ↦ ω.2.1) ⁻¹' {(false, false)} ∩ (fun ω ↦ ω.1) ⁻¹' {false})) =
        {(false, (false, false), false)} := by
      ext ⟨x, ⟨z₀, w⟩, o⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      tauto
    have hsing : Q.real {(false, (false, false), false)} = 3 / 32 := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        refinementWitness_xzo_toReal]; norm_num
    have hz1x : Q.real ((fun ω : Bool × (Bool × Bool) × Bool ↦ ω.2.1) ⁻¹' {(false, false)} ∩
        (fun ω ↦ ω.1) ⁻¹' {false}) = 1 / 8 := by
      rw [refinementWitness_real_eq_sum]; simp only [Fintype.sum_bool, Set.indicator_apply,
        Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]; simp; norm_num
    rw [hs1, hsing, h_x, h_ox, hz1x] at hspec; norm_num at hspec
  exact ⟨hsupp, hcmi0, hcmi1⟩

end Papers.arxiv_2602_18297

end

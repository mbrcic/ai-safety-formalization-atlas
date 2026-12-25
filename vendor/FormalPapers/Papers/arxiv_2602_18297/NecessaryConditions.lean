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

public import Papers.arxiv_2602_18297.Defs
public import PaperLib.InformationTheory.Entropy.Conditional

import Papers.arxiv_2602_18297.GapBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Necessary Conditions for Uplift in Chain-of-Thought Monitorability

Formalizes Section 2.2 and Appendix H of Anwar et al. under standard Lean axioms:
- `\label{lem:max-diff-l1}`: `ciSup_sub_ciSup_le_sum_abs`, `abs_ciSup_sub_ciSup_le_sum_abs`.
- `\label{prop:uplift-bounded-by-mi}`: `uplift_nonneg`, `uplift_le_sqrt_two_cmi`.
- `\label{corr:uplift-requires-positive-mi}`: `condMutualInfoRVReal_label_pos_of_uplift_pos`.
- `\label{lem:decomp}`: `condMutualInfoRVReal_label_cot_given_output_prompt_eq_zero`,
  `condMutualInfoRVReal_output_cot_eq_add`.
- `\label{prop:IAZ-necessary-not-sufficient-clean}`:
  `condMutualInfoRVReal_output_pos_of_uplift_pos`, `exists_positive_output_cmi_zero_uplift`.
- Remark 2.11 (lines 427–429) & non-vacuity:
  `condMutualInfoRVReal_output_pos_of_outputKernel_nontrivial`,
  `exists_positive_uplift_and_cmi`, `exists_posthoc_cot_positive_cmi`.

## Source correspondence
`content/paper.tex` (`arXiv:2602.18297v2`, Section 2.2) and
`content/appendix.tex` (Appendix H).

## Formalization notes
None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory InformationTheory

namespace Papers.arxiv_2602_18297

section L1MaxDifference

/-- **$\ell^1$ bound on the difference of maxima**: for any two discrete probability
distributions $g, h$ on a nonempty finite set $\mathcal{Y}$,
$\max_y g(y) - \max_y h(y) \le \sum_y |g(y) - h(y)|$. -/
theorem ciSup_sub_ciSup_le_sum_abs {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] (g h : PMF 𝒴) :
    (⨆ y : 𝒴, (g y).toReal) - ⨆ y : 𝒴, (h y).toReal ≤
      ∑ y : 𝒴, |(g y).toReal - (h y).toReal| := by
  rw [← apply_pmfArgmax_eq_ciSup g, ← apply_pmfArgmax_eq_ciSup h]
  let yStar := pmfArgmax g
  calc (g yStar).toReal - (h (pmfArgmax h)).toReal
      ≤ (g yStar).toReal - (h yStar).toReal := sub_le_sub_left (le_apply_pmfArgmax h yStar) _
    _ ≤ |(g yStar).toReal - (h yStar).toReal| := le_abs_self _
    _ ≤ ∑ y : 𝒴, |(g y).toReal - (h y).toReal| :=
      Finset.single_le_sum (f := fun y ↦ |(g y).toReal - (h y).toReal|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ yStar)

/-- Symmetric $\ell^1$ bound $|\max_y g(y) - \max_y h(y)| \le \sum_y |g(y) - h(y)|$. -/
theorem abs_ciSup_sub_ciSup_le_sum_abs {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] (g h : PMF 𝒴) :
    |(⨆ y : 𝒴, (g y).toReal) - ⨆ y : 𝒴, (h y).toReal| ≤
      ∑ y : 𝒴, |(g y).toReal - (h y).toReal| := by
  refine abs_sub_le_iff.2 ⟨ciSup_sub_ciSup_le_sum_abs g h, ?_⟩
  simpa only [abs_sub_comm] using ciSup_sub_ciSup_le_sum_abs h g

end L1MaxDifference

section PrivateBridges

private lemma measurable_rvX {𝒳 𝒵 𝒪 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSpace 𝒴] : Measurable (rvX : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒳) := by
  rw [show (rvX : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒳) = Prod.fst from funext rvX_def]; exact measurable_fst

private lemma measurable_rvZ {𝒳 𝒵 𝒪 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSpace 𝒴] : Measurable (rvZ : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒵) := by
  rw [show (rvZ : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒵) = fun ω ↦ ω.2.1 from funext rvZ_def]
  exact measurable_fst.comp measurable_snd

private lemma measurable_rvO {𝒳 𝒵 𝒪 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSpace 𝒴] : Measurable (rvO : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒪) := by
  rw [show (rvO : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒪) = fun ω ↦ ω.2.2.1 from funext rvO_def]
  exact measurable_fst.comp (measurable_snd.comp measurable_snd)

private lemma measurable_rvY {𝒳 𝒵 𝒪 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSpace 𝒴] : Measurable (rvY : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒴) := by
  rw [show (rvY : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒴) = fun ω ↦ ω.2.2.2 from funext rvY_def]
  exact measurable_snd.comp (measurable_snd.comp measurable_snd)

private lemma condMutualInfoRVReal_comp_map {Ω Ω' X Y Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} {Φ : Ω → Ω'} {U : Ω' → X} {V : Ω' → Y} {W : Ω' → Z}
    (hΦ : Measurable Φ) (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    condMutualInfoRVReal (U ∘ Φ) (V ∘ Φ) (W ∘ Φ) P = condMutualInfoRVReal U V W (P.map Φ) := by
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def, condEntropyRVReal_def,
    condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
    condEntropyRVReal_def, Measure.map_map (hU.prodMk hW) hΦ, Measure.map_map (hV.prodMk hW) hΦ,
    Measure.map_map ((hU.prodMk hV).prodMk hW) hΦ]
  rfl

private lemma map_rvXZY_jointPMF {𝒳 𝒵 𝒪 𝒴 : Type*}
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    (π.jointPMF g).map (fun ω ↦ (rvX ω, rvZ ω, rvY ω)) =
      tripleJointPMF π.promptDist π.cotKernel (fun x z ↦ bayesOptimalCoTMonitor π g z x) := by
  ext ⟨x, z, y⟩
  rw [tripleJointPMF_apply, bayesOptimalCoTMonitor_def, PMF.bind_apply, ← ENNReal.tsum_mul_left,
    PMF.map_apply, ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod']
  rw [tsum_eq_single x]
  · rw [tsum_eq_single z]
    · refine tsum_congr fun o ↦ ?_
      rw [tsum_eq_single y]
      · simp [AutoregressivePolicy.jointPMF_apply, rvX_def, rvZ_def, rvY_def, mul_assoc]
      · intro y' hy'; simp [rvY_def, hy'.symm]
    · intro z' hz'; simp [rvZ_def, hz'.symm]
  · intro x' hx'; simp [rvX_def, hx'.symm]

private lemma condMutualInfoRVReal_label_cot_eq_triple {𝒳 𝒵 𝒪 𝒴 : Type*}
    [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒪] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    condMutualInfoRVReal rvY rvZ rvX (π.jointPMF g).toMeasure =
      condMutualInfoRVReal (fun ω : 𝒳 × 𝒵 × 𝒴 ↦ ω.2.2) (fun ω ↦ ω.2.1) (fun ω ↦ ω.1)
        (tripleJointPMF π.promptDist π.cotKernel
          (fun x z ↦ bayesOptimalCoTMonitor π g z x)).toMeasure := by
  let Φ : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒳 × 𝒵 × 𝒴 := fun ω ↦ (rvX ω, rvZ ω, rvY ω)
  have hΦ : Measurable Φ := measurable_rvX.prodMk (measurable_rvZ.prodMk measurable_rvY)
  have hcomp := condMutualInfoRVReal_comp_map (P := (π.jointPMF g).toMeasure) hΦ
    (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd) measurable_fst
  change condMutualInfoRVReal rvY rvZ rvX (π.jointPMF g).toMeasure = _ at hcomp
  rw [hcomp, PMF.toMeasure_map _ _ hΦ, map_rvXZY_jointPMF]; rfl

private lemma condMutualInfoRVReal_output_cot_eq_xzo {𝒳 𝒵 𝒪 𝒴 : Type*}
    [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒪] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    condMutualInfoRVReal rvO rvZ rvX (π.jointPMF g).toMeasure =
      condMutualInfoRVReal (fun ω : 𝒳 × 𝒵 × 𝒪 ↦ ω.2.2) (fun ω ↦ ω.2.1) (fun ω ↦ ω.1)
        π.xzoPMF.toMeasure := by
  let Ψ : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒳 × 𝒵 × 𝒪 := fun ω ↦ (rvX ω, rvZ ω, rvO ω)
  have hΨ : Measurable Ψ := measurable_rvX.prodMk (measurable_rvZ.prodMk measurable_rvO)
  have hcomp := condMutualInfoRVReal_comp_map (P := (π.jointPMF g).toMeasure) hΨ
    (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd) measurable_fst
  change condMutualInfoRVReal rvO rvZ rvX (π.jointPMF g).toMeasure = _ at hcomp
  rw [hcomp, PMF.toMeasure_map _ _ hΨ, map_rvXZO_jointPMF]; rfl

private lemma uplift_eq_bayesAccuracyGap {𝒳 𝒵 𝒪 𝒴 : Type*}
    [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴] [Nonempty 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    uplift π g =
      (∑ x : 𝒳, ∑ z : 𝒵, (π.promptDist x).toReal * (π.cotKernel x z).toReal *
          ⨆ y : 𝒴, (bayesOptimalCoTMonitor π g z x y).toReal) -
        ∑ x : 𝒳, (π.promptDist x).toReal * ⨆ y : 𝒴,
          ((π.cotKernel x).bind (fun z ↦ bayesOptimalCoTMonitor π g z x) y).toReal := by
  rw [uplift_def, cotMonitorAccuracy_def, promptMonitorAccuracy_def]
  congr 1
  · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    rw [AutoregressivePolicy.xzPMF_apply, ENNReal.toReal_mul, apply_pmfArgmax_eq_ciSup]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [apply_pmfArgmax_eq_ciSup]; simp only [bayesOptimalPromptMonitor_def]

private lemma pmf_toMeasure_real_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (S : Set α) :
    p.toMeasure.real S = ∑ a : α, S.indicator (fun a ↦ (p a).toReal) a := by
  classical
  rw [Measure.real_def, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun a _ ↦ ne_top_of_le_ne_top (PMF.apply_ne_top _ _)
      (Set.indicator_le_self _ _ _))]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ S <;> simp [ha]

private lemma sum_if_const {ι : Type*} [Fintype ι] (p : Prop) [Decidable p] (f : ι → ℝ) :
    (∑ i : ι, if p then f i else 0) = if p then ∑ i : ι, f i else 0 := by
  by_cases hp : p <;> simp [hp]

end PrivateBridges

section UpliftBounds

/-- **Non-negativity of uplift**: observing CoT cannot decrease Bayes-optimal accuracy,
$0 \le \delta$. -/
theorem uplift_nonneg {𝒳 𝒵 𝒪 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴] [Nonempty 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) : 0 ≤ uplift π g := by
  rw [uplift_eq_bayesAccuracyGap]
  exact bayesAccuracyGap_nonneg π.promptDist π.cotKernel (fun x z ↦ bayesOptimalCoTMonitor π g z x)

/-- **Conditional mutual information upper bound on uplift**:
$\delta \le \sqrt{2 I(Y; Z \mid X)}$. -/
theorem uplift_le_sqrt_two_cmi {𝒳 𝒵 𝒪 𝒴 : Type*}
    [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    uplift π g ≤ Real.sqrt (2 * condMutualInfoRVReal rvY rvZ rvX (π.jointPMF g).toMeasure) := by
  rw [uplift_eq_bayesAccuracyGap, condMutualInfoRVReal_label_cot_eq_triple]
  exact bayesAccuracyGap_le_sqrt_two_cmi π.promptDist π.cotKernel
    (fun x z ↦ bayesOptimalCoTMonitor π g z x)

/-- **Positivity of label conditional MI**: strictly positive uplift requires
$I(Y; Z \mid X) > 0$. -/
theorem condMutualInfoRVReal_label_pos_of_uplift_pos {𝒳 𝒵 𝒪 𝒴 : Type*}
    [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (hup : 0 < uplift π g) :
    0 < condMutualInfoRVReal rvY rvZ rvX (π.jointPMF g).toMeasure := by
  by_contra! hle
  have hsqrt : Real.sqrt (2 * condMutualInfoRVReal rvY rvZ rvX (π.jointPMF g).toMeasure) = 0 :=
    Real.sqrt_eq_zero'.2 (by linarith)
  linarith [uplift_le_sqrt_two_cmi π g]

end UpliftBounds

section DecompositionAndNecessity

private lemma real_jointPMF_event_yzo {𝒳 𝒵 𝒪 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    (y : 𝒴) (z : 𝒵) (o : 𝒪) (x : 𝒳) :
    (π.jointPMF g).toMeasure.real
        (rvY ⁻¹' {y} ∩ (rvZ ⁻¹' {z} ∩ (fun ω ↦ (rvO ω, rvX ω)) ⁻¹' {(o, x)})) =
      (π.promptDist x).toReal * (π.cotKernel x z).toReal *
        (π.outputKernel x z o).toReal * (g o x y).toReal := by
  have hs : (rvY ⁻¹' {y} ∩ (rvZ ⁻¹' {z} ∩ (fun ω ↦ (rvO ω, rvX ω)) ⁻¹' {(o, x)})) =
      ({(x, z, o, y)} : Set (𝒳 × 𝒵 × 𝒪 × 𝒴)) := by
    ext ⟨x', z', o', y'⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
      rvX_def, rvZ_def, rvO_def, rvY_def]
    tauto
  rw [hs, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    AutoregressivePolicy.jointPMF_apply]
  simp only [ENNReal.toReal_mul]

private lemma real_jointPMF_event_ox {𝒳 𝒵 𝒪 𝒴 : Type*} [Finite 𝒳] [Fintype 𝒵] [Finite 𝒪]
    [Finite 𝒴] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (o : 𝒪) (x : 𝒳) :
    (π.jointPMF g).toMeasure.real ((fun ω ↦ (rvO ω, rvX ω)) ⁻¹' {(o, x)}) =
      (π.promptDist x).toReal *
        ∑ z : 𝒵, (π.cotKernel x z).toReal * (π.outputKernel x z o).toReal := by
  classical
  let _ := Fintype.ofFinite 𝒳; let _ := Fintype.ofFinite 𝒪; let _ := Fintype.ofFinite 𝒴
  rw [pmf_toMeasure_real_eq_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
    Prod.mk.injEq, rvO_def, rvX_def, ite_and, sum_if_const, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, AutoregressivePolicy.jointPMF_apply, ENNReal.toReal_mul, ← Finset.mul_sum,
    PMF.sum_toReal_eq_one, mul_one, mul_assoc]

private lemma real_jointPMF_event_yox {𝒳 𝒵 𝒪 𝒴 : Type*} [Finite 𝒳] [Fintype 𝒵] [Finite 𝒪]
    [Finite 𝒴] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (y : 𝒴) (o : 𝒪) (x : 𝒳) :
    (π.jointPMF g).toMeasure.real (rvY ⁻¹' {y} ∩ (fun ω ↦ (rvO ω, rvX ω)) ⁻¹' {(o, x)}) =
      (π.promptDist x).toReal *
        (∑ z : 𝒵, (π.cotKernel x z).toReal * (π.outputKernel x z o).toReal) *
        (g o x y).toReal := by
  classical
  let _ := Fintype.ofFinite 𝒳; let _ := Fintype.ofFinite 𝒪; let _ := Fintype.ofFinite 𝒴
  rw [pmf_toMeasure_real_eq_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff, Prod.mk.injEq, rvY_def, rvO_def, rvX_def, ite_and, sum_if_const,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, AutoregressivePolicy.jointPMF_apply,
    ENNReal.toReal_mul]
  rw [← Finset.sum_mul]; simp_rw [mul_assoc]; rw [← Finset.mul_sum, ← mul_assoc]

private lemma real_jointPMF_event_zox {𝒳 𝒵 𝒪 𝒴 : Type*} [Finite 𝒳] [Finite 𝒵] [Finite 𝒪]
    [Finite 𝒴] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (z : 𝒵) (o : 𝒪) (x : 𝒳) :
    (π.jointPMF g).toMeasure.real (rvZ ⁻¹' {z} ∩ (fun ω ↦ (rvO ω, rvX ω)) ⁻¹' {(o, x)}) =
      (π.promptDist x).toReal * (π.cotKernel x z).toReal * (π.outputKernel x z o).toReal := by
  classical
  let _ := Fintype.ofFinite 𝒳; let _ := Fintype.ofFinite 𝒵
  let _ := Fintype.ofFinite 𝒪; let _ := Fintype.ofFinite 𝒴
  rw [pmf_toMeasure_real_eq_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff, Prod.mk.injEq, rvZ_def, rvO_def, rvX_def, ite_and, sum_if_const,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, AutoregressivePolicy.jointPMF_apply,
    ENNReal.toReal_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

/-- Under the generative DAG $(X, Z) \to O$ and $(X, O) \to Y$, $Y$ and $Z$ are
conditionally independent given $(O, X)$: $I(Y; Z \mid O, X) = 0$. -/
theorem condMutualInfoRVReal_label_cot_given_output_prompt_eq_zero {𝒳 𝒵 𝒪 𝒴 : Type*}
    [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    condMutualInfoRVReal rvY rvZ (fun ω ↦ (rvO ω, rvX ω)) (π.jointPMF g).toMeasure = 0 := by
  rw [condMutualInfoRVReal_eq_zero_iff measurable_rvY.aemeasurable measurable_rvZ.aemeasurable
    (measurable_rvO.prodMk measurable_rvX).aemeasurable]
  rintro y z ⟨o, x⟩
  rw [real_jointPMF_event_yzo, real_jointPMF_event_ox,
    real_jointPMF_event_yox, real_jointPMF_event_zox]
  ring

/-- **Conditional mutual information decomposition**:
$I(O; Z \mid X) = I(Y; Z \mid X) + I(O; Z \mid Y, X)$. -/
theorem condMutualInfoRVReal_output_cot_eq_add {𝒳 𝒵 𝒪 𝒴 : Type*}
    [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    condMutualInfoRVReal rvO rvZ rvX (π.jointPMF g).toMeasure =
      condMutualInfoRVReal rvY rvZ rvX (π.jointPMF g).toMeasure +
        condMutualInfoRVReal rvO rvZ (fun ω ↦ (rvY ω, rvX ω)) (π.jointPMF g).toMeasure := by
  let P := (π.jointPMF g).toMeasure
  have hX : AEMeasurable (rvX : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒳) P := measurable_rvX.aemeasurable
  have hZ : AEMeasurable (rvZ : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒵) P := measurable_rvZ.aemeasurable
  have hO : AEMeasurable (rvO : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒪) P := measurable_rvO.aemeasurable
  have hY : AEMeasurable (rvY : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒴) P := measurable_rvY.aemeasurable
  have hOZX : condMutualInfoRVReal rvO rvZ rvX P =
      condEntropyRVReal rvZ rvX P - condEntropyRVReal rvZ (fun ω ↦ (rvO ω, rvX ω)) P := by
    rw [condMutualInfoRVReal_comm hO hZ hX, condMutualInfoRVReal_eq_cond_sub hZ hO hX]
  have hYZOX : condMutualInfoRVReal rvY rvZ (fun ω ↦ (rvO ω, rvX ω)) P =
      condEntropyRVReal rvZ (fun ω ↦ (rvO ω, rvX ω)) P -
        condEntropyRVReal rvZ (fun ω ↦ (rvY ω, (rvO ω, rvX ω))) P := by
    rw [condMutualInfoRVReal_comm hY hZ (hO.prodMk hX),
      condMutualInfoRVReal_eq_cond_sub hZ hY (hO.prodMk hX)]
  have hYZX : condMutualInfoRVReal rvY rvZ rvX P =
      condEntropyRVReal rvZ rvX P - condEntropyRVReal rvZ (fun ω ↦ (rvY ω, rvX ω)) P := by
    rw [condMutualInfoRVReal_comm hY hZ hX, condMutualInfoRVReal_eq_cond_sub hZ hY hX]
  have hOZYX : condMutualInfoRVReal rvO rvZ (fun ω ↦ (rvY ω, rvX ω)) P =
      condEntropyRVReal rvZ (fun ω ↦ (rvY ω, rvX ω)) P -
        condEntropyRVReal rvZ (fun ω ↦ (rvO ω, (rvY ω, rvX ω))) P := by
    rw [condMutualInfoRVReal_comm hO hZ (hY.prodMk hX),
      condMutualInfoRVReal_eq_cond_sub hZ hO (hY.prodMk hX)]
  let e : 𝒴 × (𝒪 × 𝒳) ≃ᵐ 𝒪 × (𝒴 × 𝒳) :=
    ⟨(Equiv.prodAssoc 𝒴 𝒪 𝒳).symm.trans
        (((Equiv.prodComm 𝒴 𝒪).prodCongr (Equiv.refl 𝒳)).trans (Equiv.prodAssoc 𝒪 𝒴 𝒳)),
      Measurable.of_discrete, Measurable.of_discrete⟩
  have heq : condEntropyRVReal rvZ (fun ω ↦ (rvO ω, (rvY ω, rvX ω))) P =
      condEntropyRVReal rvZ (fun ω ↦ (rvY ω, (rvO ω, rvX ω))) P := by
    change condEntropyRVReal rvZ (e ∘ fun ω ↦ (rvY ω, (rvO ω, rvX ω))) P = _
    exact condEntropyRVReal_comp_equiv_right e hZ (hY.prodMk (hO.prodMk hX))
  have hci := condMutualInfoRVReal_label_cot_given_output_prompt_eq_zero π g
  linarith

/-- **Necessity of $I(O; Z \mid X) > 0$**: strictly positive uplift requires positive
conditional mutual information between CoT and output given the prompt. -/
theorem condMutualInfoRVReal_output_pos_of_uplift_pos {𝒳 𝒵 𝒪 𝒴 : Type*}
    [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (hup : 0 < uplift π g) :
    0 < condMutualInfoRVReal rvO rvZ rvX (π.jointPMF g).toMeasure := by
  have h1 := condMutualInfoRVReal_label_pos_of_uplift_pos π g hup
  have h2 : 0 ≤ condMutualInfoRVReal rvO rvZ (fun ω ↦ (rvY ω, rvX ω)) (π.jointPMF g).toMeasure :=
    condMutualInfoRVReal_nonneg measurable_rvO.aemeasurable measurable_rvZ.aemeasurable
      (measurable_rvY.prodMk measurable_rvX).aemeasurable
  linarith [condMutualInfoRVReal_output_cot_eq_add π g]

end DecompositionAndNecessity

section NonSufficiencyAndRemarks

private lemma real_xzoPMF_event_ozx {𝒳 𝒵 𝒪 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (o : 𝒪) (z : 𝒵) (x : 𝒳) :
    π.xzoPMF.toMeasure.real
        ((fun ω : 𝒳 × 𝒵 × 𝒪 ↦ ω.2.2) ⁻¹' {o} ∩
          ((fun ω ↦ ω.2.1) ⁻¹' {z} ∩ (fun ω ↦ ω.1) ⁻¹' {x})) =
      (π.promptDist x).toReal * (π.cotKernel x z).toReal * (π.outputKernel x z o).toReal := by
  have hs : ((fun ω : 𝒳 × 𝒵 × 𝒪 ↦ ω.2.2) ⁻¹' {o} ∩
        ((fun ω ↦ ω.2.1) ⁻¹' {z} ∩ (fun ω ↦ ω.1) ⁻¹' {x})) =
      ({(x, z, o)} : Set (𝒳 × 𝒵 × 𝒪)) := by
    ext ⟨x', z', o'⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
    tauto
  rw [hs, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    AutoregressivePolicy.xzoPMF_apply]
  simp only [ENNReal.toReal_mul]

private lemma real_xzoPMF_event_x {𝒳 𝒵 𝒪 : Type*} [Finite 𝒳] [Finite 𝒵] [Finite 𝒪]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (x : 𝒳) :
    π.xzoPMF.toMeasure.real ((fun ω : 𝒳 × 𝒵 × 𝒪 ↦ ω.1) ⁻¹' {x}) = (π.promptDist x).toReal := by
  classical
  let _ := Fintype.ofFinite 𝒳; let _ := Fintype.ofFinite 𝒵; let _ := Fintype.ofFinite 𝒪
  rw [pmf_toMeasure_real_eq_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
    sum_if_const, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    AutoregressivePolicy.xzoPMF_apply, ENNReal.toReal_mul, mul_assoc, ← Finset.mul_sum,
    PMF.sum_toReal_eq_one, mul_one]

private lemma real_xzoPMF_event_ox {𝒳 𝒵 𝒪 : Type*} [Finite 𝒳] [Fintype 𝒵] [Finite 𝒪]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (o : 𝒪) (x : 𝒳) :
    π.xzoPMF.toMeasure.real ((fun ω : 𝒳 × 𝒵 × 𝒪 ↦ ω.2.2) ⁻¹' {o} ∩ (fun ω ↦ ω.1) ⁻¹' {x}) =
      (π.promptDist x).toReal *
        ∑ z : 𝒵, (π.cotKernel x z).toReal * (π.outputKernel x z o).toReal := by
  classical
  let _ := Fintype.ofFinite 𝒳; let _ := Fintype.ofFinite 𝒪
  rw [pmf_toMeasure_real_eq_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff, ite_and, sum_if_const, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    AutoregressivePolicy.xzoPMF_apply, ENNReal.toReal_mul, ← Finset.mul_sum, mul_assoc]

private lemma real_xzoPMF_event_zx {𝒳 𝒵 𝒪 : Type*} [Finite 𝒳] [Finite 𝒵] [Finite 𝒪]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (z : 𝒵) (x : 𝒳) :
    π.xzoPMF.toMeasure.real ((fun ω : 𝒳 × 𝒵 × 𝒪 ↦ ω.2.1) ⁻¹' {z} ∩ (fun ω ↦ ω.1) ⁻¹' {x}) =
      (π.promptDist x).toReal * (π.cotKernel x z).toReal := by
  classical
  let _ := Fintype.ofFinite 𝒳; let _ := Fintype.ofFinite 𝒵; let _ := Fintype.ofFinite 𝒪
  rw [pmf_toMeasure_real_eq_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff, ite_and, sum_if_const, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    AutoregressivePolicy.xzoPMF_apply, ENNReal.toReal_mul, ← Finset.mul_sum,
    PMF.sum_toReal_eq_one, mul_one]

/-- **CoT necessity implies positive output-CoT mutual information**: whenever the output kernel
varies nontrivially across two CoTs on a positive-probability prompt, $I(O; Z \mid X) > 0$. -/
theorem condMutualInfoRVReal_output_pos_of_outputKernel_nontrivial {𝒳 𝒵 𝒪 𝒴 : Type*}
    [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    {x : 𝒳} {z₁ z₂ : 𝒵} {o : 𝒪}
    (hx : π.promptDist x ≠ 0) (hz₁ : π.cotKernel x z₁ ≠ 0) (hz₂ : π.cotKernel x z₂ ≠ 0)
    (ho : π.outputKernel x z₁ o ≠ π.outputKernel x z₂ o) :
    0 < condMutualInfoRVReal rvO rvZ rvX (π.jointPMF g).toMeasure := by
  rw [condMutualInfoRVReal_output_cot_eq_xzo]
  have hO : AEMeasurable (fun ω : 𝒳 × 𝒵 × 𝒪 ↦ ω.2.2) π.xzoPMF.toMeasure :=
    (measurable_snd.comp measurable_snd).aemeasurable
  have hZ : AEMeasurable (fun ω : 𝒳 × 𝒵 × 𝒪 ↦ ω.2.1) π.xzoPMF.toMeasure :=
    (measurable_fst.comp measurable_snd).aemeasurable
  have hX : AEMeasurable (fun ω : 𝒳 × 𝒵 × 𝒪 ↦ ω.1) π.xzoPMF.toMeasure :=
    measurable_fst.aemeasurable
  refine lt_of_le_of_ne (condMutualInfoRVReal_nonneg hO hZ hX) (Ne.symm fun h0 ↦ ?_)
  have hind := (condMutualInfoRVReal_eq_zero_iff hO hZ hX).1 h0
  have h1 := hind o z₁ x; have h2 := hind o z₂ x
  rw [real_xzoPMF_event_ozx, real_xzoPMF_event_x, real_xzoPMF_event_ox,
    real_xzoPMF_event_zx] at h1 h2
  have hpx : 0 < (π.promptDist x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top _ _)
  have hpz₁ : 0 < (π.cotKernel x z₁).toReal := ENNReal.toReal_pos hz₁ (PMF.apply_ne_top _ _)
  have hpz₂ : 0 < (π.cotKernel x z₂).toReal := ENNReal.toReal_pos hz₂ (PMF.apply_ne_top _ _)
  set m := ∑ z : 𝒵, (π.cotKernel x z).toReal * (π.outputKernel x z o).toReal
  have heq₁ : (π.outputKernel x z₁ o).toReal = m :=
    mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hpx.ne' hpx.ne') hpz₁.ne') (by linarith)
  have heq₂ : (π.outputKernel x z₂ o).toReal = m :=
    mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hpx.ne' hpx.ne') hpz₂.ne') (by linarith)
  exact ho ((ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)).1 (heq₁.trans heq₂.symm))

private def excerptSplitPolicy : AutoregressivePolicy Bool Bool (Bool × Bool) where
  promptDist := PMF.uniformFintype Bool
  cotKernel := fun _ ↦ PMF.uniformFintype Bool
  outputKernel := fun _ z ↦ (PMF.uniformFintype Bool).map fun w ↦ (z, w)

private def ignoreCotMonitor : OutputMonitor (Bool × Bool) Bool Bool := fun o _ ↦ PMF.pure o.2

private def excerptCotMonitor : OutputMonitor (Bool × Bool) Bool Bool := fun o _ ↦ PMF.pure o.1

private lemma uplift_pos_of_pure_cot_uniform_prompt {𝒪 : Type*}
    (π : AutoregressivePolicy Bool Bool 𝒪) (g : OutputMonitor 𝒪 Bool Bool)
    (hcot : ∀ z x : Bool, bayesOptimalCoTMonitor π g z x = PMF.pure z)
    (hprompt : ∀ x : Bool, bayesOptimalPromptMonitor π g x = PMF.uniformFintype Bool) :
    0 < uplift π g := by
  have hsup_pure : ∀ z : Bool, (⨆ y : Bool, (PMF.pure z y).toReal) = 1 := fun z ↦ by
    rw [← apply_pmfArgmax_eq_ciSup]
    exact le_antisymm (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (by simpa using le_apply_pmfArgmax (PMF.pure z) z)
  have hsup_unif : (⨆ y : Bool, (PMF.uniformFintype Bool y).toReal) = (2 : ℝ)⁻¹ := by
    rw [← apply_pmfArgmax_eq_ciSup]; simp [PMF.uniformFintype_apply, Fintype.card_bool]
  rw [uplift_def, cotMonitorAccuracy_def, promptMonitorAccuracy_def]
  simp_rw [apply_pmfArgmax_eq_ciSup, hcot, hprompt, hsup_pure, hsup_unif, mul_one]
  have hxz : ∑ x : Bool, ∑ z : Bool, (π.xzPMF (x, z)).toReal = 1 := by
    simpa only [Fintype.sum_prod_type] using π.xzPMF.sum_toReal_eq_one
  rw [hxz, ← Finset.sum_mul, π.promptDist.sum_toReal_eq_one, one_mul]; norm_num

private lemma excerptSplitPolicy_output_cmi :
    condMutualInfoRVReal (fun ω : Bool × Bool × (Bool × Bool) ↦ ω.2.2)
      (fun ω ↦ ω.2.1) (fun ω ↦ ω.1) excerptSplitPolicy.xzoPMF.toMeasure = Real.log 2 := by
  have hxzo : excerptSplitPolicy.xzoPMF =
      tripleJointPMF excerptSplitPolicy.promptDist excerptSplitPolicy.cotKernel
        excerptSplitPolicy.outputKernel := by
    ext ⟨x, z, o⟩; simp [AutoregressivePolicy.xzoPMF_apply, tripleJointPMF_apply]
  have hbind : ∀ x : Bool,
      (excerptSplitPolicy.cotKernel x).bind (excerptSplitPolicy.outputKernel x) =
        PMF.uniformFintype (Bool × Bool) := fun x ↦ by
    ext ⟨z, w⟩
    simp only [excerptSplitPolicy, PMF.bind_apply, PMF.map_apply, tsum_fintype,
      Fintype.sum_bool, PMF.uniformFintype_apply, Fintype.card_bool, Fintype.card_prod]
    cases z <;> cases w <;> simp [← ENNReal.mul_inv] <;> norm_num
  have hval : ∀ x z z' w : Bool,
      (excerptSplitPolicy.outputKernel x z (z', w)).toReal =
        if z' = z then (2 : ℝ)⁻¹ else 0 := fun x z z' w ↦ by
    simp only [excerptSplitPolicy, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
      PMF.uniformFintype_apply, Fintype.card_bool]
    cases z <;> cases z' <;> cases w <;> simp
  have hunif : ∀ b : Bool × Bool, (PMF.uniformFintype (Bool × Bool) b).toReal = (4 : ℝ)⁻¹ :=
    fun b ↦ by simp [PMF.uniformFintype_apply, Fintype.card_bool]
  have hkl : ∀ x z : Bool,
      (klDiv (excerptSplitPolicy.outputKernel x z).toMeasure
        ((excerptSplitPolicy.cotKernel x).bind
          (excerptSplitPolicy.outputKernel x)).toMeasure).toReal = Real.log 2 := fun x z ↦ by
    have hfin := klDiv_le_bind_ne_top (excerptSplitPolicy.cotKernel x)
      (excerptSplitPolicy.outputKernel x) (b := z)
      (by simp [excerptSplitPolicy, PMF.uniformFintype_apply])
    rw [toReal_klDiv_pmf_eq_sum _ _ hfin, hbind, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hval, hunif]
    cases z <;> norm_num [show (2 : ℝ)⁻¹ / (4 : ℝ)⁻¹ = 2 by norm_num] <;> ring
  rw [hxzo, condMutualInfoRVReal_triple_eq_sum_klDiv]
  simp_rw [hkl]
  simp only [excerptSplitPolicy, Fintype.sum_bool, PMF.uniformFintype_apply,
    Fintype.card_bool]
  norm_num; ring

/-- **Non-sufficiency of $I(O; Z \mid X) > 0$**: there exists a policy and attribute monitor
where $I(O; Z \mid X) = \log 2 > 0$, yet $I(Y; Z \mid X) = 0$ and $\delta = 0$. -/
theorem exists_positive_output_cmi_zero_uplift :
    ∃ (π : AutoregressivePolicy Bool Bool (Bool × Bool))
      (g : OutputMonitor (Bool × Bool) Bool Bool),
      0 < condMutualInfoRVReal rvO rvZ rvX (π.jointPMF g).toMeasure ∧
        condMutualInfoRVReal rvO rvZ rvX (π.jointPMF g).toMeasure = Real.log 2 ∧
        condMutualInfoRVReal rvY rvZ rvX (π.jointPMF g).toMeasure = 0 ∧ uplift π g = 0 := by
  refine ⟨excerptSplitPolicy, ignoreCotMonitor, ?_⟩
  have hcmiO :
      condMutualInfoRVReal rvO rvZ rvX (excerptSplitPolicy.jointPMF ignoreCotMonitor).toMeasure =
        Real.log 2 := by
    rw [condMutualInfoRVReal_output_cot_eq_xzo]; exact excerptSplitPolicy_output_cmi
  have hbot : ∀ z x : Bool,
      bayesOptimalCoTMonitor excerptSplitPolicy ignoreCotMonitor z x =
        PMF.uniformFintype Bool := fun z x ↦ by
    rw [bayesOptimalCoTMonitor_def]; simp only [excerptSplitPolicy, ignoreCotMonitor, PMF.bind_map]
    change (PMF.uniformFintype Bool).bind PMF.pure = _; exact PMF.bind_pure _
  have hcmiY :
      condMutualInfoRVReal rvY rvZ rvX (excerptSplitPolicy.jointPMF ignoreCotMonitor).toMeasure =
        0 := by
    rw [condMutualInfoRVReal_label_cot_eq_triple, condMutualInfoRVReal_triple_eq_sum_klDiv]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
    have hconst : (fun z' ↦ bayesOptimalCoTMonitor excerptSplitPolicy ignoreCotMonitor z' x) =
        fun _ ↦ PMF.uniformFintype Bool := funext fun z' ↦ hbot z' x
    rw [hbot z x, hconst, PMF.bind_const, klDiv_self]; simp
  have hup : uplift excerptSplitPolicy ignoreCotMonitor = 0 := by
    rw [uplift_eq_bayesAccuracyGap]
    simp only [hbot, PMF.bind_const, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one,
      ← Finset.sum_mul, sub_self]
  exact ⟨hcmiO ▸ Real.log_pos one_lt_two, hcmiO, hcmiY, hup⟩

/-- **Non-vacuity witness**: a policy and monitor on `Bool` achieving strictly positive uplift
$\delta > 0$, $I(Y; Z \mid X) > 0$, and $I(O; Z \mid X) > 0$. -/
theorem exists_positive_uplift_and_cmi :
    ∃ (π : AutoregressivePolicy Bool Bool Bool) (g : OutputMonitor Bool Bool Bool),
      0 < uplift π g ∧
        0 < condMutualInfoRVReal rvY rvZ rvX (π.jointPMF g).toMeasure ∧
        0 < condMutualInfoRVReal rvO rvZ rvX (π.jointPMF g).toMeasure := by
  let π : AutoregressivePolicy Bool Bool Bool :=
    ⟨PMF.uniformFintype Bool, fun _ ↦ PMF.uniformFintype Bool, fun _ z ↦ PMF.pure z⟩
  let g : OutputMonitor Bool Bool Bool := fun o _ ↦ PMF.pure o
  have hcot : ∀ z x : Bool, bayesOptimalCoTMonitor π g z x = PMF.pure z := fun z x ↦ by
    simp [bayesOptimalCoTMonitor_def, π, g]
  have hprompt : ∀ x : Bool, bayesOptimalPromptMonitor π g x = PMF.uniformFintype Bool := fun x ↦ by
    simp only [bayesOptimalPromptMonitor_def, hcot, π, PMF.bind_pure]
  have hup := uplift_pos_of_pure_cot_uniform_prompt π g hcot hprompt
  exact ⟨π, g, hup, condMutualInfoRVReal_label_pos_of_uplift_pos π g hup,
    condMutualInfoRVReal_output_pos_of_uplift_pos π g hup⟩

/-- **Post-hoc / excerpt CoT witness**: positive $I(O; Z \mid X) > 0$ and $\delta > 0$ also
occur when $Z$ is an excerpt of $O$ (here $O = (Z, W)$ with independent $W$, so $Z = O_1$ on
the support of $\pi$). -/
theorem exists_posthoc_cot_positive_cmi :
    ∃ (π : AutoregressivePolicy Bool Bool (Bool × Bool))
      (g : OutputMonitor (Bool × Bool) Bool Bool),
      (∀ ω ∈ (π.jointPMF g).support, rvZ ω = (rvO ω).1) ∧
        0 < condMutualInfoRVReal rvO rvZ rvX (π.jointPMF g).toMeasure ∧
        0 < uplift π g := by
  refine ⟨excerptSplitPolicy, excerptCotMonitor, ?_⟩
  have hsupp : ∀ ω ∈ (excerptSplitPolicy.jointPMF excerptCotMonitor).support,
      rvZ ω = (rvO ω).1 := by
    rintro ⟨x, z, ⟨o₁, o₂⟩, y⟩ hmem
    rw [PMF.mem_support_iff, AutoregressivePolicy.jointPMF_apply] at hmem
    by_contra hne
    have hne' : z ≠ o₁ := by simpa [rvZ_def, rvO_def] using hne
    have h0 : excerptSplitPolicy.outputKernel x z (o₁, o₂) = 0 := by
      simp only [excerptSplitPolicy, PMF.map_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun w _ ↦ by simp [hne'.symm]
    simp [h0] at hmem
  have hcmiO :
      0 < condMutualInfoRVReal rvO rvZ rvX
        (excerptSplitPolicy.jointPMF excerptCotMonitor).toMeasure := by
    rw [condMutualInfoRVReal_output_cot_eq_xzo, excerptSplitPolicy_output_cmi]
    exact Real.log_pos one_lt_two
  have hbot : ∀ z x : Bool,
      bayesOptimalCoTMonitor excerptSplitPolicy excerptCotMonitor z x = PMF.pure z := fun z x ↦ by
    rw [bayesOptimalCoTMonitor_def]; simp only [excerptSplitPolicy, excerptCotMonitor, PMF.bind_map]
    change (PMF.uniformFintype Bool).bind (fun _ ↦ PMF.pure z) = PMF.pure z
    exact PMF.bind_const _ _
  have hprompt : ∀ x : Bool,
      bayesOptimalPromptMonitor excerptSplitPolicy excerptCotMonitor x =
        PMF.uniformFintype Bool := fun x ↦ by
    rw [bayesOptimalPromptMonitor_def]; simp_rw [hbot]; exact PMF.bind_pure _
  exact ⟨hsupp, hcmiO, uplift_pos_of_pure_cot_uniform_prompt _ _ hbot hprompt⟩

end NonSufficiencyAndRemarks

end Papers.arxiv_2602_18297

end

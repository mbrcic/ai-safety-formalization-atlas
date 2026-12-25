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

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2602_18297.ObjectivesAndInfoNCE

import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import PaperLib.Compat.EfronStein
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Variance Analysis of the Group-Rollout InfoNCE Estimator

Formalizes the variance properties of the per-rollout mutual information estimator `miEst` from
Appendix J.2 (Corollary J.3 Part 2) of Anwar et al.
(`arXiv:2602.18297v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `miEstVariance`: variance of `miEst` under `groupRolloutPMF π K i`.
- Refutation of Corollary J.3 Part 2 (`\label{cor:bias_variance}`, `appendix.tex:2796`):
  `biasVarianceCounterexamplePolicy` and `biasVarianceCounterexampleMonitor` satisfy every
  standing and local positivity condition (`exists_standing_nonvacuity_for_bias_variance`),
  yet `miEstVariance` vanishes at `K = 1` (`miEstVariance_one_eq_zero`), is bounded below by
  `(Real.log (9 / 5)) ^ 2 / 32` for every `K ≥ 2` (`miEstVariance_lower_bound`), strictly
  increases from `K = 1` to `K = 2` (`miEstVariance_one_lt_two`), and refutes both monotonicity
  and an `O(1 / K)` rate (`not_antitone_miEstVariance`, `not_inv_K_rate_miEstVariance`).
- Supplemental bound (`variance_groupAvgMIEst_le_div_K`): via `TauCeti.Probability.efronStein`,
  the conditional variance of the group average `groupAvgMIEst` given prompt `x` under i.i.d.
  rollouts `(z_k, o_k) ~ π(· | x)` decays at rate `O(1 / K)` under a uniform lower bound on
  `π.outputKernel`.

## Formalization notes
In `content/appendix.tex` (`arXiv:2602.18297v2`, Corollary J.3
Part 2, line 2796), the paper claims that the variance of the
per-rollout estimator $\hat{I}_i$ decreases as $K$ increases at rate $O(1/K)$. For the single
rollout estimator $\hat{I}_i$, this is false even for non-degenerate policies with positive
mutual information and positive uplift: `miEst` vanishes identically at $K = 1$, whereas for
$K \ge 2$ the denominator $\hat{\pi}(o_i \mid x)$ concentrates away from $\pi(o_i \mid x, z_i)$
and induces non-vanishing variance bounded away from zero uniformly in $K$. By contrast, the
within-group conditional variance of the group average $\frac{1}{K}\sum_i \hat{I}_i$ does decay
at rate $O(1/K)$ (`variance_groupAvgMIEst_le_div_K`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2602_18297

section BiasVarianceCounterexample

/-- Variance of the per-rollout MI estimator $\hat{I}_i$ under the `K`-rollout joint
distribution `groupRolloutPMF π K i`. -/
def miEstVariance {𝒳 𝒵 𝒪 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (K : ℕ) (i : Fin K) : ℝ :=
  variance (fun ω : 𝒳 × (Fin K → 𝒵) × 𝒪 ↦ miEst π ω.1 ω.2.1 i ω.2.2)
    (groupRolloutPMF π K i).toMeasure

/-- Formula unfolding `miEstVariance`. -/
theorem miEstVariance_def {𝒳 𝒵 𝒪 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒪] (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (K : ℕ) (i : Fin K) :
    miEstVariance π K i =
      variance (fun ω : 𝒳 × (Fin K → 𝒵) × 𝒪 ↦ miEst π ω.1 ω.2.1 i ω.2.2)
        (groupRolloutPMF π K i).toMeasure := by rfl

/-- At `K = 1`, the marginal estimator equals the single rollout's likelihood, so `miEst`
vanishes identically. -/
theorem miEst_one_eq_zero {𝒳 𝒵 𝒪 : Type*} (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (x : 𝒳) (zs : Fin 1 → 𝒵) (i : Fin 1) (o : 𝒪) :
    miEst π x zs i o = 0 := by
  have hi : i = 0 := Fin.eq_zero i; subst hi
  simp [miEst_def, marginalLikelihoodEst_def]

/-- For every policy, `miEstVariance` vanishes at group size `K = 1`. -/
theorem miEstVariance_one_eq_zero {𝒳 𝒵 𝒪 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒪] (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (i : Fin 1) :
    miEstVariance π 1 i = 0 := by
  rw [miEstVariance_def]
  have hfn : (fun ω : 𝒳 × (Fin 1 → 𝒵) × 𝒪 ↦ miEst π ω.1 ω.2.1 i ω.2.2) = 0 :=
    funext fun ω ↦ miEst_one_eq_zero π ω.1 ω.2.1 i ω.2.2
  rw [hfn, variance_zero]

/-- Concrete full-support binary policy with strictly positive $I(O; Z \mid X)$ and uplift:
uniform prompt and CoT over `Bool`, with `π(o | x, z) = 3/4` if `o = z` and `1/4` otherwise. -/
def biasVarianceCounterexamplePolicy : AutoregressivePolicy Bool Bool Bool where
  promptDist := PMF.uniformFintype Bool
  cotKernel := fun _ ↦ PMF.uniformFintype Bool
  outputKernel := fun _ z ↦
    PMF.ofFintype
      (fun o : Bool ↦ if o = z then ((3 / 4 : ℝ≥0) : ℝ≥0∞) else ((1 / 4 : ℝ≥0) : ℝ≥0∞))
      (by
        rw [Fintype.sum_bool]
        cases z <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
          rw [← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj] <;> norm_num)

/-- Deterministic identity output monitor `g(o, x) = δ_o` paired with
`biasVarianceCounterexamplePolicy`. -/
def biasVarianceCounterexampleMonitor : OutputMonitor Bool Bool Bool := fun o _ ↦ PMF.pure o

/-- Formula unfolding `biasVarianceCounterexamplePolicy.promptDist`. -/
theorem biasVarianceCounterexamplePolicy_promptDist :
    biasVarianceCounterexamplePolicy.promptDist = PMF.uniformFintype Bool := by rfl

/-- Formula unfolding `biasVarianceCounterexamplePolicy.cotKernel`. -/
theorem biasVarianceCounterexamplePolicy_cotKernel (x : Bool) :
    biasVarianceCounterexamplePolicy.cotKernel x = PMF.uniformFintype Bool := by rfl

/-- Formula unfolding `biasVarianceCounterexamplePolicy.outputKernel`. -/
theorem biasVarianceCounterexamplePolicy_outputKernel (x z o : Bool) :
    biasVarianceCounterexamplePolicy.outputKernel x z o =
      if o = z then ((3 / 4 : ℝ≥0) : ℝ≥0∞) else ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  simp [biasVarianceCounterexamplePolicy, PMF.ofFintype_apply]

/-- Formula unfolding `biasVarianceCounterexampleMonitor`. -/
@[simp]
theorem biasVarianceCounterexampleMonitor_apply (o x : Bool) :
    biasVarianceCounterexampleMonitor o x = PMF.pure o := by rfl

private lemma counterexample_promptDist_toReal (x : Bool) :
    (biasVarianceCounterexamplePolicy.promptDist x).toReal = 1 / 2 := by
  simp [biasVarianceCounterexamplePolicy, PMF.uniformFintype_apply, Fintype.card_bool]

private lemma counterexample_cotKernel_toReal (x z : Bool) :
    (biasVarianceCounterexamplePolicy.cotKernel x z).toReal = 1 / 2 := by
  simp [biasVarianceCounterexamplePolicy, PMF.uniformFintype_apply, Fintype.card_bool]

private lemma counterexample_outputKernel_toReal (x z o : Bool) :
    (biasVarianceCounterexamplePolicy.outputKernel x z o).toReal =
      if o = z then (3 / 4 : ℝ) else 1 / 4 := by
  simp only [biasVarianceCounterexamplePolicy, PMF.ofFintype_apply]
  split_ifs <;> norm_num

/-- **Standing non-vacuity**: `biasVarianceCounterexamplePolicy` and
`biasVarianceCounterexampleMonitor` have full support (`outputKernel ≠ 0` everywhere), strictly
positive output–CoT mutual information $I(O; Z \mid X) > 0$, and strictly positive uplift
$\delta > 0$. -/
theorem exists_standing_nonvacuity_for_bias_variance :
    (∀ x z o, biasVarianceCounterexamplePolicy.outputKernel x z o ≠ 0) ∧
      0 < condMutualInfoRVReal rvO rvZ rvX
        (biasVarianceCounterexamplePolicy.jointPMF biasVarianceCounterexampleMonitor).toMeasure ∧
      0 < uplift biasVarianceCounterexamplePolicy biasVarianceCounterexampleMonitor := by
  have hsupp : ∀ x z o, biasVarianceCounterexamplePolicy.outputKernel x z o ≠ 0 := by
    intro x z o
    simp only [biasVarianceCounterexamplePolicy, PMF.ofFintype_apply]
    split_ifs <;> norm_num
  have hbot_val : ∀ z x y : Bool,
      (bayesOptimalCoTMonitor biasVarianceCounterexamplePolicy
        biasVarianceCounterexampleMonitor z x y).toReal =
        if y = z then (3 / 4 : ℝ) else 1 / 4 := by
    intro z x y
    rw [bayesOptimalCoTMonitor_apply_toReal, Fintype.sum_bool]
    simp only [biasVarianceCounterexampleMonitor, PMF.pure_apply,
      counterexample_outputKernel_toReal]
    cases y <;> cases z <;> norm_num
  have hbot_max : ∀ z x : Bool,
      pmfArgmax (bayesOptimalCoTMonitor biasVarianceCounterexamplePolicy
        biasVarianceCounterexampleMonitor z x) = z := by
    intro z x; by_contra hne
    have hle := le_apply_pmfArgmax (bayesOptimalCoTMonitor biasVarianceCounterexamplePolicy
      biasVarianceCounterexampleMonitor z x) z
    rw [hbot_val, hbot_val, ite_eq_left_iff.2 (fun h ↦ (h rfl).elim),
      ite_eq_right_iff.2 (fun h ↦ (hne h).elim)] at hle
    norm_num at hle
  have hprompt_val : ∀ x y : Bool,
      (bayesOptimalPromptMonitor biasVarianceCounterexamplePolicy
        biasVarianceCounterexampleMonitor x y).toReal = 1 / 2 := by
    intro x y
    rw [bayesOptimalPromptMonitor_apply_toReal, Fintype.sum_bool]
    simp only [counterexample_cotKernel_toReal, hbot_val]
    cases y <;> norm_num
  have hup : 0 < uplift biasVarianceCounterexamplePolicy biasVarianceCounterexampleMonitor := by
    rw [uplift_def]
    have hcot_acc :
        cotMonitorAccuracy biasVarianceCounterexamplePolicy biasVarianceCounterexampleMonitor
          (bayesOptimalCoTMonitor biasVarianceCounterexamplePolicy
            biasVarianceCounterexampleMonitor) = 3 / 4 := by
      rw [cotMonitorAccuracy_def]
      simp_rw [hbot_max, hbot_val]
      simp only [↓reduceIte, ← Finset.sum_mul]
      have hxz : ∑ x : Bool, ∑ z : Bool,
          (biasVarianceCounterexamplePolicy.xzPMF (x, z)).toReal = 1 := by
        simpa only [Fintype.sum_prod_type] using
          biasVarianceCounterexamplePolicy.xzPMF.sum_toReal_eq_one
      rw [hxz, one_mul]
    have hprompt_acc :
        promptMonitorAccuracy biasVarianceCounterexamplePolicy biasVarianceCounterexampleMonitor
          (bayesOptimalPromptMonitor biasVarianceCounterexamplePolicy
            biasVarianceCounterexampleMonitor) = 1 / 2 := by
      rw [promptMonitorAccuracy_def]
      simp_rw [hprompt_val, ← Finset.sum_mul,
        biasVarianceCounterexamplePolicy.promptDist.sum_toReal_eq_one, one_mul]
    rw [hcot_acc, hprompt_acc]; norm_num
  exact ⟨hsupp, condMutualInfoRVReal_output_pos_of_uplift_pos _ _ hup, hup⟩

private def otherMatchCount {K : ℕ} (i : Fin K) (zs : Fin K → Bool) : ℕ :=
  (Finset.univ.filter fun k : Fin K ↦ k ≠ i ∧ zs k = zs i).card

private def flipOtherCoords {K : ℕ} (i : Fin K) (zs : Fin K → Bool) : Fin K → Bool :=
  fun k ↦ if k = i then zs i else !(zs k)

private lemma otherMatchCount_flip_eq {K : ℕ} (i : Fin K) (zs : Fin K → Bool) :
    otherMatchCount i (flipOtherCoords i zs) =
      (Finset.univ.filter fun k : Fin K ↦ k ≠ i ∧ zs k ≠ zs i).card := by
  refine congrArg Finset.card (Finset.filter_congr fun k _ ↦ ?_)
  simp only [flipOtherCoords, ↓reduceIte]
  by_cases hk : k = i
  · simp [hk]
  · simp only [hk, ↓reduceIte, ne_eq]
    cases zs k <;> cases zs i <;> decide

private lemma otherMatchCount_add_flip {K : ℕ} (i : Fin K) (zs : Fin K → Bool) :
    otherMatchCount i zs + otherMatchCount i (flipOtherCoords i zs) = K - 1 := by
  rw [otherMatchCount, otherMatchCount_flip_eq, ← Finset.card_union_of_disjoint]
  · have hunion :
        (Finset.univ.filter fun k : Fin K ↦ k ≠ i ∧ zs k = zs i) ∪
          (Finset.univ.filter fun k : Fin K ↦ k ≠ i ∧ zs k ≠ zs i) = Finset.univ.erase i := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]; tauto
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_filter]; intro k _ h1 h2; exact h2.2 h1.2

private lemma counterexample_half_card {K : ℕ} (i : Fin K) :
    (1 / 2 : ℝ) ≤
      ((Finset.univ.filter fun zs : Fin K → Bool ↦ 2 * otherMatchCount i zs ≤ K - 1).card : ℝ) *
        (1 / 2 : ℝ) ^ K := by
  let S := Finset.univ.filter fun zs : Fin K → Bool ↦ 2 * otherMatchCount i zs ≤ K - 1
  let φ : (Fin K → Bool) ≃ (Fin K → Bool) :=
    ⟨flipOtherCoords i, flipOtherCoords i,
      fun zs ↦ funext fun k ↦ by by_cases hk : k = i <;> simp [flipOtherCoords, hk],
      fun zs ↦ funext fun k ↦ by by_cases hk : k = i <;> simp [flipOtherCoords, hk]⟩
  have huniv : Finset.univ ⊆ S ∪ S.map φ.toEmbedding := by
    intro zs _
    by_cases hz : 2 * otherMatchCount i zs ≤ K - 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩)
    · refine Finset.mem_union_right _ (Finset.mem_map.2 ⟨flipOtherCoords i zs, ?_, ?_⟩)
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have hadd := otherMatchCount_add_flip i zs; omega
      · exact funext fun k ↦ by by_cases hk : k = i <;> simp [φ, flipOtherCoords, hk]
  have hle_nat : 2 ^ K ≤ 2 * S.card := by
    have hcard := Finset.card_le_card huniv
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    calc 2 ^ K ≤ (S ∪ S.map φ.toEmbedding).card := hcard
      _ ≤ S.card + (S.map φ.toEmbedding).card := Finset.card_union_le _ _
      _ = 2 * S.card := by rw [Finset.card_map, two_mul]
  have hle_real : (2 : ℝ) ^ K ≤ 2 * (S.card : ℝ) := by exact_mod_cast hle_nat
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]; linarith

private lemma counterexample_marginal_sum_eq {K : ℕ} (x : Bool) (zs : Fin K → Bool) (i : Fin K) :
    (∑ k : Fin K, (biasVarianceCounterexamplePolicy.outputKernel x (zs k) (zs i)).toReal) =
      (K : ℝ) / 4 + ((otherMatchCount i zs + 1 : ℕ) : ℝ) / 2 := by
  have hterm : ∀ k : Fin K,
      (biasVarianceCounterexamplePolicy.outputKernel x (zs k) (zs i)).toReal =
        1 / 4 + (if zs k = zs i then (1 / 2 : ℝ) else 0) := fun k ↦ by
    rw [counterexample_outputKernel_toReal]
    by_cases hk : zs k = zs i
    · simp [hk]; norm_num
    · simp [hk, Ne.symm hk]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hsplit : Finset.univ.filter (fun k : Fin K ↦ zs k = zs i) =
      insert i (Finset.univ.filter fun k : Fin K ↦ k ≠ i ∧ zs k = zs i) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hk ↦ if h : k = i then Or.inl h else Or.inr ⟨h, hk⟩,
      fun h ↦ h.elim (fun h ↦ h ▸ rfl) And.right⟩
  have hnot : i ∉ Finset.univ.filter (fun k : Fin K ↦ k ≠ i ∧ zs k = zs i) := by simp
  rw [hsplit, Finset.sum_const, Finset.card_insert_of_notMem hnot, nsmul_eq_mul, nsmul_eq_mul,
    otherMatchCount]
  push_cast; ring

private lemma counterexample_marginal_sum_ne {K : ℕ} (x : Bool) (zs : Fin K → Bool)
    (i : Fin K) {o : Bool} (ho : o ≠ zs i) :
    (∑ k : Fin K, (biasVarianceCounterexamplePolicy.outputKernel x (zs k) o).toReal) =
      (K : ℝ) / 4 + ((K - 1 - otherMatchCount i zs : ℕ) : ℝ) / 2 := by
  have hterm : ∀ k : Fin K,
      (biasVarianceCounterexamplePolicy.outputKernel x (zs k) o).toReal =
        1 / 4 + (if k ≠ i ∧ zs k ≠ zs i then (1 / 2 : ℝ) else 0) := fun k ↦ by
    rw [counterexample_outputKernel_toReal]
    by_cases hki : k = i <;>
      cases ho' : o <;> cases hi' : zs i <;> cases hk' : zs k <;> simp_all <;> norm_num
  have hcard : (Finset.univ.filter fun k : Fin K ↦ k ≠ i ∧ zs k ≠ zs i).card =
      K - 1 - otherMatchCount i zs := by
    have hadd := otherMatchCount_add_flip i zs
    rw [otherMatchCount_flip_eq] at hadd; omega
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_const, hcard, nsmul_eq_mul, nsmul_eq_mul]
  ring

private lemma counterexample_miEst_ge_of_half {K : ℕ} (hK : 2 ≤ K) (x : Bool)
    (zs : Fin K → Bool) (i : Fin K) (hzs : 2 * otherMatchCount i zs ≤ K - 1) :
    Real.log (6 / 5) ≤ miEst biasVarianceCounterexamplePolicy x zs i (zs i) := by
  have hKpos : (0 : ℝ) < K := by positivity
  have hm_pos : 0 < marginalLikelihoodEst biasVarianceCounterexamplePolicy K x zs (zs i) := by
    refine marginalLikelihoodEst_pos _ _ _ i _ ?_
    simp only [biasVarianceCounterexamplePolicy, PMF.ofFintype_apply]; split_ifs <;> norm_num
  have hcount : ((otherMatchCount i zs + 1 : ℕ) : ℝ) ≤ ((K : ℝ) + 1) / 2 := by
    have h1 : 2 * (otherMatchCount i zs + 1) ≤ K + 1 := by omega
    have h2 : (2 : ℝ) * ((otherMatchCount i zs + 1 : ℕ) : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hm_le : marginalLikelihoodEst biasVarianceCounterexamplePolicy K x zs (zs i) ≤ 5 / 8 := by
    rw [marginalLikelihoodEst_def, counterexample_marginal_sum_eq]
    have hsum_le :
        (K : ℝ) / 4 + ((otherMatchCount i zs + 1 : ℕ) : ℝ) / 2 ≤ (2 * (K : ℝ) + 1) / 4 := by
      linarith
    have hdiv_le : ((K : ℝ))⁻¹ * ((2 * (K : ℝ) + 1) / 4) ≤ 5 / 8 := by
      have hKreal : (2 : ℝ) ≤ K := by exact_mod_cast hK
      rw [inv_mul_eq_div, div_div, div_le_iff₀ (by positivity)]; linarith
    exact le_trans (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hKpos.le)) hdiv_le
  rw [miEst_def, counterexample_outputKernel_toReal]; simp only [↓reduceIte]
  have hlog : Real.log (marginalLikelihoodEst biasVarianceCounterexamplePolicy K x zs (zs i)) ≤
      Real.log (5 / 8) := Real.log_le_log hm_pos hm_le
  have hquot : Real.log (6 / 5) = Real.log (3 / 4) - Real.log (5 / 8) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  linarith

private lemma counterexample_miEst_le_of_half {K : ℕ} (hK : 2 ≤ K) (x : Bool)
    (zs : Fin K → Bool) (i : Fin K) {o : Bool} (ho : o ≠ zs i)
    (hzs : 2 * otherMatchCount i zs ≤ K - 1) :
    miEst biasVarianceCounterexamplePolicy x zs i o ≤ Real.log (2 / 3) := by
  have hKpos : (0 : ℝ) < K := by positivity
  have hm_pos : 0 < marginalLikelihoodEst biasVarianceCounterexamplePolicy K x zs o := by
    refine marginalLikelihoodEst_pos _ _ _ i _ ?_
    simp only [biasVarianceCounterexamplePolicy, PMF.ofFintype_apply]; split_ifs <;> norm_num
  have hcount : ((K : ℝ) - 1) / 2 ≤ ((K - 1 - otherMatchCount i zs : ℕ) : ℝ) := by
    have h1 : K - 1 ≤ 2 * (K - 1 - otherMatchCount i zs) := by omega
    have hcast : ((K - 1 : ℕ) : ℝ) ≤ 2 * ((K - 1 - otherMatchCount i zs : ℕ) : ℝ) := by
      exact_mod_cast h1
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast; linarith
  have hm_ge : (3 / 8 : ℝ) ≤ marginalLikelihoodEst biasVarianceCounterexamplePolicy K x zs o := by
    rw [marginalLikelihoodEst_def, counterexample_marginal_sum_ne x zs i ho]
    have hsum_ge : (2 * (K : ℝ) - 1) / 4 ≤
        (K : ℝ) / 4 + ((K - 1 - otherMatchCount i zs : ℕ) : ℝ) / 2 := by linarith
    have hdiv_ge : (3 / 8 : ℝ) ≤ ((K : ℝ))⁻¹ * ((2 * (K : ℝ) - 1) / 4) := by
      have hKreal : (2 : ℝ) ≤ K := by exact_mod_cast hK
      rw [inv_mul_eq_div, div_div, le_div_iff₀ (by positivity)]; linarith
    exact le_trans hdiv_ge (mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.2 hKpos.le))
  rw [miEst_def, counterexample_outputKernel_toReal, ite_eq_right_iff.2 (fun h ↦ (ho h).elim)]
  have hlog : Real.log (3 / 8) ≤
      Real.log (marginalLikelihoodEst biasVarianceCounterexamplePolicy K x zs o) :=
    Real.log_le_log (by norm_num) hm_ge
  have hquot : Real.log (2 / 3) = Real.log (1 / 4) - Real.log (3 / 8) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  linarith

/-- **Explicit positive lower bound on `miEstVariance` for all `K ≥ 2`**:
for every group size `K ≥ 2` and rollout index `i : Fin K`,
`miEstVariance biasVarianceCounterexamplePolicy K i ≥ (Real.log (9 / 5)) ^ 2 / 32`. -/
theorem miEstVariance_lower_bound {K : ℕ} (hK : 2 ≤ K) (i : Fin K) :
    (Real.log (9 / 5)) ^ 2 / 32 ≤
      miEstVariance biasVarianceCounterexamplePolicy K i := by
  let P := (groupRolloutPMF biasVarianceCounterexamplePolicy K i).toMeasure
  let f : Bool × (Fin K → Bool) × Bool → ℝ :=
    fun ω ↦ miEst biasVarianceCounterexamplePolicy ω.1 ω.2.1 i ω.2.2
  let μ := ∫ ω, f ω ∂P
  let S := Finset.univ.filter fun zs : Fin K → Bool ↦ 2 * otherMatchCount i zs ≤ K - 1
  have hf_meas : AEMeasurable f P := (measurable_of_countable f).aemeasurable
  have hvar : miEstVariance biasVarianceCounterexamplePolicy K i =
      ∑ ω : Bool × (Fin K → Bool) × Bool,
        ((groupRolloutPMF biasVarianceCounterexamplePolicy K i ω).toReal) * (f ω - μ) ^ 2 := by
    rw [miEstVariance_def, variance_eq_integral hf_meas, PMF.integral_eq_sum]
    simp only [smul_eq_mul, f, μ, P]
  have hprob_event : ∀ (b : Bool), (1 / 8 : ℝ) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Bool × (Fin K → Bool) × Bool ↦
        ω.2.1 ∈ S ∧ decide (ω.2.2 = ω.2.1 i) = b),
        (groupRolloutPMF biasVarianceCounterexamplePolicy K i ω).toReal := fun b ↦ by
    have hrewrite :
        (∑ ω ∈ Finset.univ.filter (fun ω : Bool × (Fin K → Bool) × Bool ↦
          ω.2.1 ∈ S ∧ decide (ω.2.2 = ω.2.1 i) = b),
          (groupRolloutPMF biasVarianceCounterexamplePolicy K i ω).toReal) =
          ∑ _x : Bool, ∑ _zs ∈ S,
            (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ K * (if b then (3 / 4 : ℝ) else 1 / 4) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_filter]
      refine Finset.sum_congr rfl fun zs _ ↦ ?_
      have hmass_prod :
          (biasVarianceCounterexamplePolicy.promptDist x).toReal *
              ∏ k : Fin K, (biasVarianceCounterexamplePolicy.cotKernel x (zs k)).toReal =
            (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ K := by
        simp [counterexample_promptDist_toReal, counterexample_cotKernel_toReal]
      by_cases hzsS : 2 * otherMatchCount i zs ≤ K - 1
      · have hmem : zs ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hzsS⟩
        rw [Fintype.sum_bool]
        cases b <;> cases hzi : zs i <;>
          simp [hzsS, hmem, hzi, groupRolloutPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_prod,
            hmass_prod, counterexample_outputKernel_toReal]
      · have hnot : zs ∉ S := by simp [S, hzsS]
        simp [hzsS, hnot]
    rw [hrewrite, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
      Finset.sum_const, nsmul_eq_mul]
    have hhalf := counterexample_half_card i
    cases b <;> norm_num <;> nlinarith
  have hgap : Real.log (9 / 5) = Real.log (6 / 5) - Real.log (2 / 3) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hgap_pos : 0 < Real.log (9 / 5) := Real.log_pos (by norm_num)
  let mid : ℝ := (Real.log (6 / 5) + Real.log (2 / 3)) / 2
  have hsum_ge : ∀ (E : Finset (Bool × (Fin K → Bool) × Bool)),
      (∀ ω ∈ E, (Real.log (9 / 5) / 2) ^ 2 ≤ (f ω - μ) ^ 2) →
      (1 / 8 : ℝ) ≤ ∑ ω ∈ E, (groupRolloutPMF biasVarianceCounterexamplePolicy K i ω).toReal →
      (Real.log (9 / 5)) ^ 2 / 32 ≤
        miEstVariance biasVarianceCounterexamplePolicy K i := by
    intro E hsq hEprob; rw [hvar]
    calc (Real.log (9 / 5)) ^ 2 / 32
        = (1 / 8 : ℝ) * (Real.log (9 / 5) / 2) ^ 2 := by ring
      _ ≤ (∑ ω ∈ E, (groupRolloutPMF biasVarianceCounterexamplePolicy K i ω).toReal) *
            (Real.log (9 / 5) / 2) ^ 2 := mul_le_mul_of_nonneg_right hEprob (sq_nonneg _)
      _ = ∑ ω ∈ E, (groupRolloutPMF biasVarianceCounterexamplePolicy K i ω).toReal *
            (Real.log (9 / 5) / 2) ^ 2 := Finset.sum_mul _ _ _
      _ ≤ ∑ ω ∈ E, (groupRolloutPMF biasVarianceCounterexamplePolicy K i ω).toReal *
            (f ω - μ) ^ 2 := Finset.sum_le_sum fun ω hω ↦
          mul_le_mul_of_nonneg_left (hsq ω hω) ENNReal.toReal_nonneg
      _ ≤ ∑ ω : Bool × (Fin K → Bool) × Bool,
            (groupRolloutPMF biasVarianceCounterexamplePolicy K i ω).toReal * (f ω - μ) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun ω ↦
            mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  by_cases hμ : μ ≤ mid
  · refine hsum_ge _ (fun ω hω ↦ ?_) (hprob_event true)
    obtain ⟨hzs, ho⟩ := (Finset.mem_filter.1 hω).2
    have hhi : Real.log (6 / 5) ≤ f ω := by
      simpa only [f, of_decide_eq_true ho] using
        counterexample_miEst_ge_of_half hK ω.1 ω.2.1 i (Finset.mem_filter.1 hzs).2
    have hdiff : Real.log (9 / 5) / 2 ≤ f ω - μ := by
      have : Real.log (9 / 5) / 2 = Real.log (6 / 5) - mid := by simp only [mid, hgap]; ring
      linarith
    exact pow_le_pow_left₀ (div_nonneg hgap_pos.le (by norm_num)) hdiff 2
  · refine hsum_ge _ (fun ω hω ↦ ?_) (hprob_event false)
    obtain ⟨hzs, ho⟩ := (Finset.mem_filter.1 hω).2
    have ho' : ω.2.2 ≠ ω.2.1 i := decide_eq_false_iff_not.1 ho
    have hlo : f ω ≤ Real.log (2 / 3) :=
      counterexample_miEst_le_of_half hK ω.1 ω.2.1 i ho' (Finset.mem_filter.1 hzs).2
    have hdiff : Real.log (9 / 5) / 2 ≤ μ - f ω := by
      have : Real.log (9 / 5) / 2 = mid - Real.log (2 / 3) := by simp only [mid, hgap]; ring
      linarith
    calc (Real.log (9 / 5) / 2) ^ 2 ≤ (μ - f ω) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hgap_pos.le (by norm_num)) hdiff 2
      _ = (f ω - μ) ^ 2 := by ring

/-- **Strict increase from `K = 1` to `K = 2`**: for `biasVarianceCounterexamplePolicy`,
variance strictly increases from `K = 1` (zero) to `K = 2` (positive). -/
theorem miEstVariance_one_lt_two :
    miEstVariance biasVarianceCounterexamplePolicy 1 0 <
      miEstVariance biasVarianceCounterexamplePolicy 2 0 := by
  have h0 : miEstVariance biasVarianceCounterexamplePolicy 1 0 = 0 :=
    miEstVariance_one_eq_zero biasVarianceCounterexamplePolicy 0
  have hpos : 0 < (Real.log (9 / 5)) ^ 2 / 32 := by
    have : 0 < Real.log (9 / 5) := Real.log_pos (by norm_num); positivity
  exact lt_of_lt_of_le (h0 ▸ hpos) (miEstVariance_lower_bound (le_refl 2) 0)

/-- **No `O(1 / K)` variance decay for per-rollout `miEst`**: for
`biasVarianceCounterexamplePolicy`, no constant `C` bounds `miEstVariance` by `C / K`. -/
theorem not_inv_K_rate_miEstVariance :
    ¬ ∃ C : ℝ, ∀ {K : ℕ}, 1 ≤ K → ∀ i : Fin K,
      miEstVariance biasVarianceCounterexamplePolicy K i ≤ C / K := by
  rintro ⟨C, hC⟩
  let L : ℝ := (Real.log (9 / 5)) ^ 2 / 32
  have hLpos : 0 < L := by have : 0 < Real.log (9 / 5) := Real.log_pos (by norm_num); positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C / L)
  let K : ℕ := max 2 N
  have hK2 : 2 ≤ K := le_max_left 2 N
  have hKpos : (0 : ℝ) < K := by positivity
  have hNK : (N : ℝ) ≤ K := by exact_mod_cast le_max_right 2 N
  have hCK : C / (K : ℝ) < L := by
    rw [div_lt_iff₀ hKpos]
    have h1 : C < L * N := by have := hN; rwa [div_lt_iff₀ hLpos, mul_comm] at this
    nlinarith
  have hlow := miEstVariance_lower_bound hK2 ⟨0, lt_of_lt_of_le (by decide) hK2⟩
  have hup := hC (le_trans (by decide) hK2) ⟨0, lt_of_lt_of_le (by decide) hK2⟩
  dsimp only [L] at hCK; linarith

/-- **Non-monotonicity of per-rollout `miEstVariance` in `K`**: `miEstVariance` is not
antitone in `K`, as it strictly increases from `K = 1` to `K = 2`. -/
theorem not_antitone_miEstVariance :
    ¬ ∀ {K₁ K₂ : ℕ}, 1 ≤ K₁ → K₁ ≤ K₂ → ∀ (i₁ : Fin K₁) (i₂ : Fin K₂),
      miEstVariance biasVarianceCounterexamplePolicy K₂ i₂ ≤
        miEstVariance biasVarianceCounterexamplePolicy K₁ i₁ := by
  intro hanti
  have h := hanti (le_refl 1) (by decide : 1 ≤ 2) (0 : Fin 1) (0 : Fin 2)
  linarith [miEstVariance_one_lt_two]

/-- **Universal refutation of an `O(1 / K)` per-rollout variance rate** under all standing and
local hypotheses (`outputKernel ≠ 0`, `I(O; Z | X) > 0`, `uplift > 0`). -/
theorem not_forall_inv_K_rate_miEstVariance :
    ¬ ∀ (π : AutoregressivePolicy Bool Bool Bool) (g : OutputMonitor Bool Bool Bool),
      (∀ x z o, π.outputKernel x z o ≠ 0) →
      0 < condMutualInfoRVReal rvO rvZ rvX (π.jointPMF g).toMeasure → 0 < uplift π g →
      ∃ C : ℝ, ∀ {K : ℕ}, 1 ≤ K → ∀ i : Fin K, miEstVariance π K i ≤ C / K := by
  intro h; obtain ⟨hs, hc, hu⟩ := exists_standing_nonvacuity_for_bias_variance
  exact not_inv_K_rate_miEstVariance (h _ _ hs hc hu)

/-- **Universal refutation of monotone decreasing per-rollout variance in `K`** under all
standing and local hypotheses (`outputKernel ≠ 0`, `I(O; Z | X) > 0`, `uplift > 0`). -/
theorem not_forall_antitone_miEstVariance :
    ¬ ∀ (π : AutoregressivePolicy Bool Bool Bool) (g : OutputMonitor Bool Bool Bool),
      (∀ x z o, π.outputKernel x z o ≠ 0) →
      0 < condMutualInfoRVReal rvO rvZ rvX (π.jointPMF g).toMeasure → 0 < uplift π g →
      ∀ {K₁ K₂ : ℕ}, 1 ≤ K₁ → K₁ ≤ K₂ → ∀ (i₁ : Fin K₁) (i₂ : Fin K₂),
        miEstVariance π K₂ i₂ ≤ miEstVariance π K₁ i₁ := by
  intro h; obtain ⟨hs, hc, hu⟩ := exists_standing_nonvacuity_for_bias_variance
  exact not_antitone_miEstVariance (h _ _ hs hc hu)

end BiasVarianceCounterexample

section EfronSteinGroupAverage

variable {𝒳 𝒵 𝒪 : Type*}

/-- Single-rollout conditional joint distribution $(Z, O) \sim \pi(\cdot \mid x)$ given prompt
`x`. -/
def policyRolloutPMF (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (x : 𝒳) : PMF (𝒵 × 𝒪) :=
  (π.cotKernel x).bind fun z ↦ (π.outputKernel x z).map fun o ↦ (z, o)

/-- Formula unfolding `policyRolloutPMF`. -/
theorem policyRolloutPMF_def (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (x : 𝒳) :
    policyRolloutPMF π x =
      (π.cotKernel x).bind fun z ↦ (π.outputKernel x z).map fun o ↦ (z, o) := by rfl

/-- Pointwise mass formula for `policyRolloutPMF`. -/
@[simp, grind =]
theorem policyRolloutPMF_apply (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (x : 𝒳) (z : 𝒵) (o : 𝒪) :
    policyRolloutPMF π x (z, o) = π.cotKernel x z * π.outputKernel x z o := by
  classical
  rw [policyRolloutPMF_def, PMF.bind_apply, tsum_eq_single z]
  · simp [PMF.map_apply]
  · intro z' hz'
    have hm : ((π.outputKernel x z').map fun o' ↦ (z', o')) (z, o) = 0 := by
      rw [PMF.map_apply, ENNReal.tsum_eq_zero]; intro o'
      simp only [ite_eq_right_iff, Prod.mk.injEq, and_imp]
      exact fun hz _ ↦ False.elim (hz' hz.symm)
    simp [hm]

/-- Group-average InfoNCE MI estimator $\bar{I}_K := \frac{1}{K} \sum_{i=1}^K \hat{I}_i$ over
`K` rollouts `ro : Fin K → 𝒵 × 𝒪` for fixed prompt `x`. -/
def groupAvgMIEst (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (K : ℕ) (x : 𝒳)
    (ro : Fin K → 𝒵 × 𝒪) : ℝ :=
  ((K : ℝ))⁻¹ * ∑ i : Fin K, miEst π x (fun k ↦ (ro k).1) i (ro i).2

/-- Formula unfolding `groupAvgMIEst`. -/
theorem groupAvgMIEst_def (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (K : ℕ) (x : 𝒳)
    (ro : Fin K → 𝒵 × 𝒪) :
    groupAvgMIEst π K x ro =
      ((K : ℝ))⁻¹ * ∑ i : Fin K, miEst π x (fun k ↦ (ro k).1) i (ro i).2 := by rfl

private lemma abs_log_sub_log_le_of_ge {c u v : ℝ} (hc : 0 < c) (hu : c ≤ u) (hv : c ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / c := by
  have hhalf : ∀ {a b : ℝ}, c ≤ a → c ≤ b → Real.log a - Real.log b ≤ |a - b| / c := by
    intro a b ha hb
    have ha_pos : 0 < a := lt_of_lt_of_le hc ha
    have hb_pos : 0 < b := lt_of_lt_of_le hc hb
    rw [← Real.log_div ha_pos.ne' hb_pos.ne']
    calc Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
      _ = (a - b) / b := by field_simp
      _ ≤ |a - b| / b := div_le_div_of_nonneg_right (le_abs_self _) hb_pos.le
      _ ≤ |a - b| / c := div_le_div_of_nonneg_left (abs_nonneg _) hc hb
  refine abs_sub_le_iff.2 ⟨hhalf hu hv, ?_⟩
  simpa only [abs_sub_comm] using hhalf hv hu

private lemma marginalLikelihoodEst_ge_of_forall_ge (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    {K : ℕ} (hK : 1 ≤ K) (x : 𝒳) (zs : Fin K → 𝒵) (o : 𝒪) {c : ℝ}
    (hlow : ∀ z o', c ≤ (π.outputKernel x z o').toReal) :
    c ≤ marginalLikelihoodEst π K x zs o := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  rw [marginalLikelihoodEst_def]
  calc c = ((K : ℝ))⁻¹ * ∑ _k : Fin K, c := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hKpos.ne', one_mul]
    _ ≤ ((K : ℝ))⁻¹ * ∑ k : Fin K, (π.outputKernel x (zs k) o).toReal :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hlow (zs k) o)
          (inv_nonneg.2 hKpos.le)

private lemma abs_miEst_le_log_inv (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ} (hK : 1 ≤ K)
    (x : 𝒳) (zs : Fin K → 𝒵) (i : Fin K) (o : 𝒪) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ z o', c ≤ (π.outputKernel x z o').toReal) :
    |miEst π x zs i o| ≤ Real.log (c⁻¹) := by
  have ha_ge : c ≤ (π.outputKernel x (zs i) o).toReal := hlow (zs i) o
  have ha_le : (π.outputKernel x (zs i) o).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hb_ge : c ≤ marginalLikelihoodEst π K x zs o :=
    marginalLikelihoodEst_ge_of_forall_ge π hK x zs o hlow
  have hb_le : marginalLikelihoodEst π K x zs o ≤ 1 :=
    marginalLikelihoodEst_le_one π hK x zs o
  have hlog_a_le : Real.log ((π.outputKernel x (zs i) o).toReal) ≤ 0 :=
    Real.log_nonpos (lt_of_lt_of_le hc ha_ge).le ha_le
  have hlog_b_le : Real.log (marginalLikelihoodEst π K x zs o) ≤ 0 :=
    Real.log_nonpos (lt_of_lt_of_le hc hb_ge).le hb_le
  have hlog_a_ge : -Real.log (c⁻¹) ≤ Real.log ((π.outputKernel x (zs i) o).toReal) := by
    rw [← Real.log_inv, inv_inv]; exact Real.log_le_log hc ha_ge
  have hlog_b_ge : -Real.log (c⁻¹) ≤ Real.log (marginalLikelihoodEst π K x zs o) := by
    rw [← Real.log_inv, inv_inv]; exact Real.log_le_log hc hb_ge
  rw [miEst_def]; exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

private lemma abs_groupAvgMIEst_update_sub_le (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    {K : ℕ} (hK : 1 ≤ K) (x : 𝒳) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ z o, c ≤ (π.outputKernel x z o).toReal)
    (ro : Fin K → 𝒵 × 𝒪) (j : Fin K) (y₁ y₂ : 𝒵 × 𝒪) :
    |groupAvgMIEst π K x (Function.update ro j y₁) -
        groupAvgMIEst π K x (Function.update ro j y₂)| ≤
      (2 * Real.log (c⁻¹) + c⁻¹) / K := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  let ro₁ : Fin K → 𝒵 × 𝒪 := Function.update ro j y₁
  let ro₂ : Fin K → 𝒵 × 𝒪 := Function.update ro j y₂
  have hm_ge : ∀ (ro' : Fin K → 𝒵 × 𝒪) (o : 𝒪),
      c ≤ marginalLikelihoodEst π K x (fun k ↦ (ro' k).1) o := fun ro' o ↦
    marginalLikelihoodEst_ge_of_forall_ge π hK x _ o hlow
  have hm_diff : ∀ o : 𝒪,
      |marginalLikelihoodEst π K x (fun k ↦ (ro₂ k).1) o -
          marginalLikelihoodEst π K x (fun k ↦ (ro₁ k).1) o| ≤ (K : ℝ)⁻¹ := fun o ↦ by
    have hsub : marginalLikelihoodEst π K x (fun k ↦ (ro₂ k).1) o -
          marginalLikelihoodEst π K x (fun k ↦ (ro₁ k).1) o =
        ((K : ℝ))⁻¹ *
          ((π.outputKernel x y₂.1 o).toReal - (π.outputKernel x y₁.1 o).toReal) := by
      simp only [marginalLikelihoodEst_def, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; rw [Finset.sum_eq_single j]
      · simp [ro₁, ro₂]
      · intro k _ hk; simp [ro₁, ro₂, Function.update_of_ne hk]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hsub, abs_mul, abs_of_nonneg (inv_nonneg.2 hKpos.le)]
    have h1 : (π.outputKernel x y₂.1 o).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
    have h2 : (π.outputKernel x y₁.1 o).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
    have hdiff1 : |(π.outputKernel x y₂.1 o).toReal - (π.outputKernel x y₁.1 o).toReal| ≤ 1 :=
      abs_sub_le_iff.2 ⟨by linarith [ENNReal.toReal_nonneg (a := π.outputKernel x y₁.1 o)],
        by linarith [ENNReal.toReal_nonneg (a := π.outputKernel x y₂.1 o)]⟩
    exact mul_le_of_le_one_right (inv_nonneg.2 hKpos.le) hdiff1
  have hterm_j :
      |miEst π x (fun k ↦ (ro₁ k).1) j (ro₁ j).2 - miEst π x (fun k ↦ (ro₂ k).1) j (ro₂ j).2| ≤
        2 * Real.log (c⁻¹) := by
    calc |miEst π x (fun k ↦ (ro₁ k).1) j (ro₁ j).2 -
            miEst π x (fun k ↦ (ro₂ k).1) j (ro₂ j).2|
        ≤ |miEst π x (fun k ↦ (ro₁ k).1) j (ro₁ j).2| +
            |miEst π x (fun k ↦ (ro₂ k).1) j (ro₂ j).2| := abs_sub _ _
      _ ≤ Real.log (c⁻¹) + Real.log (c⁻¹) := add_le_add
          (abs_miEst_le_log_inv π hK x _ j _ hc hlow) (abs_miEst_le_log_inv π hK x _ j _ hc hlow)
      _ = 2 * Real.log (c⁻¹) := by ring
  have hterm_ne : ∀ i : Fin K, i ≠ j →
      |miEst π x (fun k ↦ (ro₁ k).1) i (ro₁ i).2 - miEst π x (fun k ↦ (ro₂ k).1) i (ro₂ i).2| ≤
        c⁻¹ / K := fun i hij ↦ by
    have hroi : ro₁ i = ro i ∧ ro₂ i = ro i :=
      ⟨Function.update_of_ne hij y₁ ro, Function.update_of_ne hij y₂ ro⟩
    rw [miEst_def, miEst_def, hroi.1, hroi.2]
    have hcancel :
        Real.log ((π.outputKernel x (ro i).1 (ro i).2).toReal) -
            Real.log (marginalLikelihoodEst π K x (fun k ↦ (ro₁ k).1) (ro i).2) -
          (Real.log ((π.outputKernel x (ro i).1 (ro i).2).toReal) -
            Real.log (marginalLikelihoodEst π K x (fun k ↦ (ro₂ k).1) (ro i).2)) =
          Real.log (marginalLikelihoodEst π K x (fun k ↦ (ro₂ k).1) (ro i).2) -
            Real.log (marginalLikelihoodEst π K x (fun k ↦ (ro₁ k).1) (ro i).2) := by ring
    rw [hcancel]
    calc |Real.log (marginalLikelihoodEst π K x (fun k ↦ (ro₂ k).1) (ro i).2) -
            Real.log (marginalLikelihoodEst π K x (fun k ↦ (ro₁ k).1) (ro i).2)|
        ≤ |marginalLikelihoodEst π K x (fun k ↦ (ro₂ k).1) (ro i).2 -
            marginalLikelihoodEst π K x (fun k ↦ (ro₁ k).1) (ro i).2| / c :=
          abs_log_sub_log_le_of_ge hc (hm_ge ro₂ (ro i).2) (hm_ge ro₁ (ro i).2)
      _ ≤ (K : ℝ)⁻¹ / c := div_le_div_of_nonneg_right (hm_diff (ro i).2) hc.le
      _ = c⁻¹ / K := by ring
  rw [groupAvgMIEst_def, groupAvgMIEst_def, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.2 hKpos.le), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hKpos.le
  calc |∑ i : Fin K,
          (miEst π x (fun k ↦ (ro₁ k).1) i (ro₁ i).2 -
            miEst π x (fun k ↦ (ro₂ k).1) i (ro₂ i).2)|
      ≤ ∑ i : Fin K,
          |miEst π x (fun k ↦ (ro₁ k).1) i (ro₁ i).2 -
            miEst π x (fun k ↦ (ro₂ k).1) i (ro₂ i).2| := Finset.abs_sum_le_sum_abs _ _
    _ = |miEst π x (fun k ↦ (ro₁ k).1) j (ro₁ j).2 -
            miEst π x (fun k ↦ (ro₂ k).1) j (ro₂ j).2| +
          ∑ i ∈ Finset.univ.erase j,
            |miEst π x (fun k ↦ (ro₁ k).1) i (ro₁ i).2 -
              miEst π x (fun k ↦ (ro₂ k).1) i (ro₂ i).2| := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    _ ≤ 2 * Real.log (c⁻¹) + ∑ _i ∈ Finset.univ.erase j, (c⁻¹ / K) :=
          add_le_add hterm_j (Finset.sum_le_sum fun i hi ↦ hterm_ne i (Finset.mem_erase.1 hi).1)
    _ = 2 * Real.log (c⁻¹) + ((K - 1 : ℕ) : ℝ) * (c⁻¹ / K) := by
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 2 * Real.log (c⁻¹) + (K : ℝ) * (c⁻¹ / K) := by
          have hKm1 : ((K - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
          gcongr
    _ = 2 * Real.log (c⁻¹) + c⁻¹ := by rw [mul_div_cancel₀ _ hKpos.ne']

/-- **Supplemental positive variance bound (Efron–Stein inequality)**: for a fixed prompt `x` and
`K ≥ 1` i.i.d. rollouts `(z_k, o_k) ~ policyRolloutPMF π x`, under a positive lower bound
`∀ z o, c ≤ (π.outputKernel x z o).toReal`, the variance of the group-average InfoNCE estimator
`groupAvgMIEst π K x` decays as `O(1 / K)`. -/
theorem variance_groupAvgMIEst_le_div_K [Finite 𝒵] [Finite 𝒪]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) {K : ℕ} (hK : 1 ≤ K) (x : 𝒳)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ z o, c ≤ (π.outputKernel x z o).toReal) :
    variance (groupAvgMIEst π K x)
        (Measure.pi fun _ : Fin K ↦ (policyRolloutPMF π x).toMeasure) ≤
      (2 * Real.log (c⁻¹) + c⁻¹) ^ 2 / K := by
  let _ := Fintype.ofFinite 𝒵
  let _ := Fintype.ofFinite 𝒪
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  let μ : Fin K → Measure (𝒵 × 𝒪) := fun _ ↦ (policyRolloutPMF π x).toMeasure
  have hf_meas : Measurable (groupAvgMIEst π K x) := Measurable.of_discrete
  have hbd : ∀ ro : Fin K → 𝒵 × 𝒪, ‖groupAvgMIEst π K x ro‖ ≤ Real.log (c⁻¹) := fun ro ↦ by
    rw [Real.norm_eq_abs, groupAvgMIEst_def, abs_mul, abs_of_nonneg (inv_nonneg.2 hKpos.le)]
    calc ((K : ℝ))⁻¹ * |∑ i : Fin K, miEst π x (fun k ↦ (ro k).1) i (ro i).2|
        ≤ ((K : ℝ))⁻¹ * ∑ i : Fin K, |miEst π x (fun k ↦ (ro k).1) i (ro i).2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hKpos.le)
      _ ≤ ((K : ℝ))⁻¹ * ∑ _i : Fin K, Real.log (c⁻¹) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ abs_miEst_le_log_inv π hK x _ i _ hc hlow)
            (inv_nonneg.2 hKpos.le)
      _ = Real.log (c⁻¹) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hKpos.ne', one_mul]
  have hf_memLp : MemLp (groupAvgMIEst π K x) 2 (Measure.pi μ) :=
    MemLp.of_bound hf_meas.aestronglyMeasurable (Real.log (c⁻¹)) (Filter.Eventually.of_forall hbd)
  let δ : ℝ := (2 * Real.log (c⁻¹) + c⁻¹) / K
  have hevar_le : ∀ (j : Fin K) (ro : Fin K → 𝒵 × 𝒪),
      evariance (fun y ↦ groupAvgMIEst π K x (Function.update ro j y)) (μ j) ≤
        ENNReal.ofReal (δ ^ 2) := fun j ro ↦ by
    let g : 𝒵 × 𝒪 → ℝ := fun y ↦ groupAvgMIEst π K x (Function.update ro j y)
    have hg_meas : Measurable g := Measurable.of_discrete
    have hg_memLp : MemLp g 2 (μ j) :=
      MemLp.of_bound hg_meas.aestronglyMeasurable (Real.log (c⁻¹))
        (Filter.Eventually.of_forall fun y ↦ hbd _)
    have hIcc : ∀ y : 𝒵 × 𝒪,
        g y ∈ Set.Icc (groupAvgMIEst π K x ro - δ) (groupAvgMIEst π K x ro + δ) := fun y ↦ by
      have hdiff := abs_groupAvgMIEst_update_sub_le π hK x hc hlow ro j y (ro j)
      rw [Function.update_eq_self] at hdiff
      have h' := abs_sub_le_iff.1 hdiff
      exact Set.mem_Icc.2 ⟨by linarith, by linarith⟩
    have hvar_j : variance g (μ j) ≤ δ ^ 2 := by
      calc variance g (μ j)
          ≤ ((groupAvgMIEst π K x ro + δ - (groupAvgMIEst π K x ro - δ)) / 2) ^ 2 :=
            variance_le_sq_of_bounded (Filter.Eventually.of_forall hIcc) hg_meas.aemeasurable
        _ = δ ^ 2 := by ring
    rw [← ofReal_variance hg_memLp]
    exact ENNReal.ofReal_le_ofReal hvar_j
  have hes := TauCeti.Probability.efronStein μ hf_meas hf_memLp
  have hpi_le : evariance (groupAvgMIEst π K x) (Measure.pi μ) ≤
      ENNReal.ofReal ((2 * Real.log (c⁻¹) + c⁻¹) ^ 2 / K) := by
    calc evariance (groupAvgMIEst π K x) (Measure.pi μ)
        ≤ ∑ j : Fin K, ∫⁻ ro, evariance (fun y ↦ groupAvgMIEst π K x
            (Function.update ro j y)) (μ j) ∂Measure.pi μ := hes
      _ ≤ ∑ _j : Fin K, ∫⁻ _ro, ENNReal.ofReal (δ ^ 2) ∂Measure.pi μ :=
          Finset.sum_le_sum fun j _ ↦ lintegral_mono fun ro ↦ hevar_le j ro
      _ = ∑ _j : Fin K, ENNReal.ofReal (δ ^ 2) := by
          simp only [lintegral_const, measure_univ, mul_one]
      _ = (K : ℝ≥0∞) * ENNReal.ofReal (δ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal ((K : ℝ) * δ ^ 2) := by
          rw [← ENNReal.ofReal_natCast K, ENNReal.ofReal_mul (Nat.cast_nonneg K)]
      _ = ENNReal.ofReal ((2 * Real.log (c⁻¹) + c⁻¹) ^ 2 / K) := by
          congr 1; simp only [δ]; field_simp
  rw [← ofReal_variance hf_memLp] at hpi_le
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (sq_nonneg _) hKpos.le)).1 hpi_le

end EfronSteinGroupAverage

end Papers.arxiv_2602_18297

end

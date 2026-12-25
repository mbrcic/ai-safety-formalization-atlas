module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Jensen
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Operations

/-!
# Bayesian Persuasion, Splitting Kernels, and Simplex Convexification

Finite-state Bayesian persuasion (Kamenica–Gentzkow 2011; Gentzkow–Kamenica 2014) and
heterogeneous-prior information design (Alonso–Câmara 2016) over standard probability simplices
`Convexity.StdSimplex ℝ Θ`:

- **Signaling kernels and posteriors**: `GameTheory.simplexOfWeights`,
  `GameTheory.signalMarginal`, `GameTheory.bayesUpdate`,
  `GameTheory.signalMarginal_mul_bayesUpdate`, and `GameTheory.expectedPosteriorVal`.
- **Martingale property and Blackwell–Jensen bounds**:
  `GameTheory.sum_signalMarginal_smul_bayesUpdate`,
  `GameTheory.expectedPosteriorVal_le_of_concaveOn`, and
  `GameTheory.le_expectedPosteriorVal_of_convexOn`.
- **Kamenica–Gentzkow splitting theorem**: `GameTheory.IsBayesPlausible`,
  `GameTheory.splittingKernel`, exact marginal/posterior/value recovery,
  `GameTheory.uninformativeKernel`, and `GameTheory.fullRevelationKernel`.
- **Alonso–Câmara heterogeneous priors**: `GameTheory.priorRatioWeight`,
  `GameTheory.reweightPosterior`, and change-of-prior identities.
- **Simplex Fenchel duality and convexification**: `GameTheory.dotPairing`,
  `GameTheory.simplexConjugate`, `GameTheory.simplexBiconjugate`, `GameTheory.simplexExtend`,
  finite-signal attainment (`GameTheory.exists_splitting_eq_simplexBiconjugate`,
  `GameTheory.exists_kernel_card_eq_simplexBiconjugate`), value theorem
  `GameTheory.persuasionValue_eq_simplexBiconjugate`, and `Fin 2` benchmarks.

## Main declarations

- `GameTheory.simplexOfWeights`, `GameTheory.signalMarginal`, `GameTheory.bayesUpdate`,
  `GameTheory.signalMarginal_mul_bayesUpdate`, `GameTheory.expectedPosteriorVal`,
  `GameTheory.sum_signalMarginal_mul_bayesUpdate`, `GameTheory.sum_signalMarginal_smul_bayesUpdate`,
  `GameTheory.expectedPosteriorVal_le_of_concaveOn`,
  `GameTheory.le_expectedPosteriorVal_of_convexOn`
- `GameTheory.IsBayesPlausible`, `GameTheory.isBayesPlausible_bayesUpdate`,
  `GameTheory.splittingKernel`, `GameTheory.signalMarginal_splittingKernel`,
  `GameTheory.bayesUpdate_splittingKernel`, `GameTheory.expectedPosteriorVal_splittingKernel`,
  `GameTheory.uninformativeKernel`, `GameTheory.fullRevelationKernel`
- `GameTheory.priorRatioWeight`, `GameTheory.reweightPosterior`,
  `GameTheory.continuous_reweightPosterior`, `GameTheory.signalMarginal_other_prior`,
  `GameTheory.bayesUpdate_other_prior`, `GameTheory.expectedPosteriorVal_other_prior`,
  `GameTheory.expectedPosteriorVal_other_prior_reweight`,
  `GameTheory.expectedPosteriorVal_other_prior_ite`
- `GameTheory.dotPairing`, `GameTheory.simplexConjugate`, `GameTheory.simplexBiconjugate`,
  `GameTheory.simplexExtend`, `GameTheory.coe_simplexConjugate_eq_fenchelConjugate`,
  `GameTheory.coe_simplexBiconjugate_eq_fenchelBiconjugate`,
  `GameTheory.simplexBiconjugate_le_self`, `GameTheory.simplexBiconjugate_le_expectedPosteriorVal`,
  `GameTheory.convexOn_simplexBiconjugate`, `GameTheory.simplexBiconjugate_eq_self_of_convexOn`,
  `GameTheory.exists_splitting_eq_simplexBiconjugate`,
  `GameTheory.exists_kernel_card_eq_simplexBiconjugate`,
  `GameTheory.persuasionValue_eq_simplexBiconjugate`, `GameTheory.strict_persuasion_gain_fin_two`,
  `GameTheory.no_persuasion_gain_convex_fin_two`

## References

* Raj Kiriti Velicheti, Subhonmesh Bose, Tamer Başar, *Harnessing Information in Incentive
  Design*, arXiv:2509.02493 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped BigOperators Pointwise

namespace GameTheory

/-! ### 1. Signaling kernels, marginals, and Bayesian posteriors -/

section SignalingAndBayes

variable {Θ S : Type*} [Fintype Θ] [Fintype S]

/-- Construct an element of `Convexity.StdSimplex ℝ Θ` from nonnegative weights summing to `1`. -/
noncomputable def simplexOfWeights (x : Θ → ℝ) (hnn : ∀ θ, 0 ≤ x θ) (hsum : ∑ θ, x θ = 1) :
    Convexity.StdSimplex ℝ Θ where
  weights := Finsupp.equivFunOnFinite.symm x
  nonneg θ := by simpa using hnn θ
  total := by simpa [Finsupp.sum_fintype] using hsum

/-- Definitional equality for `GameTheory.simplexOfWeights`. -/
theorem simplexOfWeights_def (x : Θ → ℝ) (hnn : ∀ θ, 0 ≤ x θ) (hsum : ∑ θ, x θ = 1) :
    (simplexOfWeights x hnn hsum).weights = Finsupp.equivFunOnFinite.symm x := by rfl

/-- Pointwise evaluation of `GameTheory.simplexOfWeights`. -/
@[simp, grind =]
theorem simplexOfWeights_apply (x : Θ → ℝ) (hnn : ∀ θ, 0 ≤ x θ) (hsum : ∑ θ, x θ = 1) (θ : Θ) :
    (simplexOfWeights x hnn hsum).weights θ = x θ := by rfl

/-- Coercion of `(simplexOfWeights x hnn hsum).weights` to `Θ → ℝ` equals `x`. -/
@[simp]
theorem coe_simplexOfWeights_weights (x : Θ → ℝ) (hnn : ∀ θ, 0 ≤ x θ) (hsum : ∑ θ, x θ = 1) :
    ((simplexOfWeights x hnn hsum).weights : Θ → ℝ) = x := by rfl

/-- Marginal distribution over signals `s : S` induced by prior `μ₀` and signaling mechanism
`π : Θ → Convexity.StdSimplex ℝ S`. -/
noncomputable def signalMarginal (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ S) : Convexity.StdSimplex ℝ S :=
  simplexOfWeights (fun s ↦ ∑ θ, μ₀.weights θ * (π θ).weights s)
    (fun s ↦ Finset.sum_nonneg fun θ _ ↦ mul_nonneg (μ₀.weights_nonneg θ) ((π θ).weights_nonneg s))
    (by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (π _).total_of_fintype, mul_one, μ₀.total_of_fintype])

/-- Explicit formula for `GameTheory.signalMarginal`. -/
theorem signalMarginal_def (μ₀ : Convexity.StdSimplex ℝ Θ) (π : Θ → Convexity.StdSimplex ℝ S) :
    ((signalMarginal μ₀ π).weights : S → ℝ) = fun s ↦ ∑ θ, μ₀.weights θ * (π θ).weights s := by rfl

/-- Pointwise evaluation of `GameTheory.signalMarginal`. -/
@[simp, grind =]
theorem signalMarginal_apply (μ₀ : Convexity.StdSimplex ℝ Θ) (π : Θ → Convexity.StdSimplex ℝ S)
    (s : S) :
    (signalMarginal μ₀ π).weights s = ∑ θ, μ₀.weights θ * (π θ).weights s := by rfl

/-- Continuity of `μ₀ ↦ signalMarginal μ₀ π` on `Convexity.StdSimplex ℝ Θ`. -/
@[fun_prop]
theorem continuous_signalMarginal (π : Θ → Convexity.StdSimplex ℝ S) :
    Continuous (fun μ₀ : Convexity.StdSimplex ℝ Θ ↦ signalMarginal μ₀ π) := by
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ S).continuous_iff]
  change Continuous (fun μ₀ : Convexity.StdSimplex ℝ Θ ↦ fun s ↦ (signalMarginal μ₀ π).weights s)
  rw [continuous_pi_iff]
  intro s
  have heq : (fun μ₀ : Convexity.StdSimplex ℝ Θ ↦ (signalMarginal μ₀ π).weights s) =
      fun μ₀ ↦ ∑ θ, μ₀.weights θ * (π θ).weights s :=
    funext fun μ₀ ↦ signalMarginal_apply μ₀ π s
  rw [heq]; fun_prop

/-- Bayesian posterior belief over `Θ` given prior `μ₀`, signaling mechanism `π`, and realized
signal `s : S`, returning `μ₀` when the marginal probability of `s` vanishes. -/
noncomputable def bayesUpdate (μ₀ : Convexity.StdSimplex ℝ Θ) (π : Θ → Convexity.StdSimplex ℝ S)
    (s : S) : Convexity.StdSimplex ℝ Θ := by
  classical
  exact if h : (signalMarginal μ₀ π).weights s = 0 then μ₀
  else
    simplexOfWeights (fun θ ↦ μ₀.weights θ * (π θ).weights s / (signalMarginal μ₀ π).weights s)
      (fun θ ↦ div_nonneg (mul_nonneg (μ₀.weights_nonneg θ) ((π θ).weights_nonneg s))
        ((signalMarginal μ₀ π).weights_nonneg s))
      (by
        rw [← Finset.sum_div, ← signalMarginal_apply]
        exact div_self h)

/-- When the marginal signal probability vanishes, `GameTheory.bayesUpdate` returns `μ₀`. -/
@[simp]
theorem bayesUpdate_of_signalMarginal_eq_zero (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ S) {s : S} (hs : (signalMarginal μ₀ π).weights s = 0) :
    bayesUpdate μ₀ π s = μ₀ := by
  classical
  exact dif_pos hs

/-- Coordinate formula for `GameTheory.bayesUpdate` whenever
`(signalMarginal μ₀ π).weights s ≠ 0`. -/
theorem bayesUpdate_apply_of_ne_zero (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ S) {s : S} (hs : (signalMarginal μ₀ π).weights s ≠ 0)
    (θ : Θ) :
    (bayesUpdate μ₀ π s).weights θ =
      μ₀.weights θ * (π θ).weights s / (signalMarginal μ₀ π).weights s := by
  classical
  rw [bayesUpdate, dif_neg hs]
  rfl

/-- Coordinate formula for `GameTheory.bayesUpdate` whenever
`0 < (signalMarginal μ₀ π).weights s`. -/
theorem bayesUpdate_apply_of_pos (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ S) {s : S} (hs : 0 < (signalMarginal μ₀ π).weights s)
    (θ : Θ) :
    (bayesUpdate μ₀ π s).weights θ =
      μ₀.weights θ * (π θ).weights s / (signalMarginal μ₀ π).weights s :=
  bayesUpdate_apply_of_ne_zero μ₀ π hs.ne' θ

/-- Unconditional Bayes product identity holding for every signal `s` and state `θ`. -/
theorem signalMarginal_mul_bayesUpdate (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ S) (s : S) (θ : Θ) :
    (signalMarginal μ₀ π).weights s * (bayesUpdate μ₀ π s).weights θ =
      μ₀.weights θ * (π θ).weights s := by
  rcases ((signalMarginal μ₀ π).weights_nonneg s).lt_or_eq with hpos | hzero
  · rw [bayesUpdate_apply_of_pos μ₀ π hpos θ, mul_div_cancel₀ _ hpos.ne']
  · have hsum : ∑ θ' : Θ, μ₀.weights θ' * (π θ').weights s = 0 := by
      simpa only [signalMarginal_apply] using hzero.symm
    have hzero' : μ₀.weights θ * (π θ).weights s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun θ' _ ↦
        mul_nonneg (μ₀.weights_nonneg θ') ((π θ').weights_nonneg s)).mp hsum θ (Finset.mem_univ θ)
    rw [← hzero, zero_mul, hzero']

/-- Expected posterior objective `∑ s, P(s) * φ(μ_s)` induced by prior `μ₀` and mechanism `π`. -/
noncomputable def expectedPosteriorVal (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ S) (φ : (Θ → ℝ) → ℝ) : ℝ :=
  ∑ s, (signalMarginal μ₀ π).weights s * φ (bayesUpdate μ₀ π s).weights

/-- Explicit summation formula for `GameTheory.expectedPosteriorVal`. -/
theorem expectedPosteriorVal_def (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ S) (φ : (Θ → ℝ) → ℝ) :
    expectedPosteriorVal μ₀ π φ =
      ∑ s, (signalMarginal μ₀ π).weights s * φ (bayesUpdate μ₀ π s).weights := by rfl

/-- Evaluation formula for `GameTheory.expectedPosteriorVal`. -/
@[grind =]
theorem expectedPosteriorVal_apply (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ S) (φ : (Θ → ℝ) → ℝ) :
    expectedPosteriorVal μ₀ π φ =
      ∑ s, (signalMarginal μ₀ π).weights s * φ (bayesUpdate μ₀ π s).weights := by rfl

/-- `GameTheory.expectedPosteriorVal` of a constant functional equals that constant. -/
@[simp]
theorem expectedPosteriorVal_const (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ S) (c : ℝ) :
    expectedPosteriorVal μ₀ π (fun _ ↦ c) = c := by
  simp only [expectedPosteriorVal_def, ← Finset.sum_mul,
    (signalMarginal μ₀ π).total_of_fintype, one_mul]

/-- Additivity of `GameTheory.expectedPosteriorVal`. -/
@[simp]
theorem expectedPosteriorVal_add (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ S) (φ ψ : (Θ → ℝ) → ℝ) :
    expectedPosteriorVal μ₀ π (fun x ↦ φ x + ψ x) =
      expectedPosteriorVal μ₀ π φ + expectedPosteriorVal μ₀ π ψ := by
  simp only [expectedPosteriorVal_def, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `GameTheory.expectedPosteriorVal`. -/
@[simp]
theorem expectedPosteriorVal_sub (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ S) (φ ψ : (Θ → ℝ) → ℝ) :
    expectedPosteriorVal μ₀ π (fun x ↦ φ x - ψ x) =
      expectedPosteriorVal μ₀ π φ - expectedPosteriorVal μ₀ π ψ := by
  simp only [expectedPosteriorVal_def, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `GameTheory.expectedPosteriorVal`. -/
@[simp]
theorem expectedPosteriorVal_smul (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ S) (c : ℝ) (φ : (Θ → ℝ) → ℝ) :
    expectedPosteriorVal μ₀ π (fun x ↦ c * φ x) = c * expectedPosteriorVal μ₀ π φ := by
  simp only [expectedPosteriorVal_def, mul_left_comm, ← Finset.mul_sum]

/-- Monotonicity of `GameTheory.expectedPosteriorVal` on simplex beliefs. -/
theorem expectedPosteriorVal_mono {μ₀ : Convexity.StdSimplex ℝ Θ}
    {π : Θ → Convexity.StdSimplex ℝ S} {φ ψ : (Θ → ℝ) → ℝ}
    (h : ∀ μ : Convexity.StdSimplex ℝ Θ, φ μ.weights ≤ ψ μ.weights) :
    expectedPosteriorVal μ₀ π φ ≤ expectedPosteriorVal μ₀ π ψ :=
  Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (h (bayesUpdate μ₀ π s)) ((signalMarginal μ₀ π).weights_nonneg s)

end SignalingAndBayes

/-! ### 2. Martingale property and Blackwell–Jensen inequalities -/

section MartingaleAndJensen

variable {Θ S : Type*} [Fintype Θ] [Fintype S]

/-- Coordinatewise martingale property: the marginal-weighted average of posterior beliefs
recovers the prior `μ₀` at every state `θ : Θ`. -/
theorem sum_signalMarginal_mul_bayesUpdate (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ S) (θ : Θ) :
    ∑ s, (signalMarginal μ₀ π).weights s * (bayesUpdate μ₀ π s).weights θ = μ₀.weights θ := by
  simp_rw [signalMarginal_mul_bayesUpdate, ← Finset.mul_sum, (π θ).total_of_fintype, mul_one]

/-- Vector martingale property: the marginal-weighted convex combination of Bayesian posteriors in
`Θ → ℝ` equals the prior weight vector `μ₀.weights`. -/
theorem sum_signalMarginal_smul_bayesUpdate (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ S) :
    (∑ s, (signalMarginal μ₀ π).weights s • (bayesUpdate μ₀ π s).weights : Θ → ℝ) = μ₀.weights := by
  ext θ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_signalMarginal_mul_bayesUpdate]

/-- Blackwell–Jensen upper bound: for any function `V` concave on the standard simplex, the
expected posterior value is bounded above by `V μ₀.weights`. -/
theorem expectedPosteriorVal_le_of_concaveOn {V : (Θ → ℝ) → ℝ}
    (hV : ConcaveOn ℝ (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) V)
    (μ₀ : Convexity.StdSimplex ℝ Θ) (π : Θ → Convexity.StdSimplex ℝ S) :
    expectedPosteriorVal μ₀ π V ≤ V μ₀.weights := by
  have h := hV.le_map_sum (t := Finset.univ)
    (w := fun s ↦ (signalMarginal μ₀ π).weights s)
    (p := fun s ↦ ((bayesUpdate μ₀ π s).weights : Θ → ℝ))
    (fun s _ ↦ (signalMarginal μ₀ π).weights_nonneg s)
    (signalMarginal μ₀ π).total_of_fintype
    (fun s _ ↦ ⟨bayesUpdate μ₀ π s, rfl⟩)
  rw [expectedPosteriorVal_def]
  simp only [smul_eq_mul, sum_signalMarginal_smul_bayesUpdate] at h
  exact h

/-- Blackwell–Jensen lower bound: for any function `φ` convex on the standard simplex, the
expected posterior value is bounded below by `φ μ₀.weights`. -/
theorem le_expectedPosteriorVal_of_convexOn {φ : (Θ → ℝ) → ℝ}
    (hφ : ConvexOn ℝ (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) φ)
    (μ₀ : Convexity.StdSimplex ℝ Θ) (π : Θ → Convexity.StdSimplex ℝ S) :
    φ μ₀.weights ≤ expectedPosteriorVal μ₀ π φ := by
  have h := hφ.map_sum_le (t := Finset.univ)
    (w := fun s ↦ (signalMarginal μ₀ π).weights s)
    (p := fun s ↦ ((bayesUpdate μ₀ π s).weights : Θ → ℝ))
    (fun s _ ↦ (signalMarginal μ₀ π).weights_nonneg s)
    (signalMarginal μ₀ π).total_of_fintype
    (fun s _ ↦ ⟨bayesUpdate μ₀ π s, rfl⟩)
  rw [expectedPosteriorVal_def]
  simp only [smul_eq_mul, sum_signalMarginal_smul_bayesUpdate] at h
  exact h

end MartingaleAndJensen

/-! ### 3. Kamenica–Gentzkow splitting theorem and canonical kernels -/

section BayesPlausibleDef

variable {Θ S : Type*} [Fintype S]

/-- A distribution `α` over posterior beliefs `ν : S → Convexity.StdSimplex ℝ Θ` is Bayes
plausible for prior `μ₀` if its mean equals `μ₀`. -/
def IsBayesPlausible (μ₀ : Convexity.StdSimplex ℝ Θ) (α : Convexity.StdSimplex ℝ S)
    (ν : S → Convexity.StdSimplex ℝ Θ) : Prop :=
  (∑ s, α.weights s • (ν s).weights : Θ → ℝ) = μ₀.weights

/-- Unfolding formula for `GameTheory.IsBayesPlausible`. -/
theorem isBayesPlausible_def (μ₀ : Convexity.StdSimplex ℝ Θ) (α : Convexity.StdSimplex ℝ S)
    (ν : S → Convexity.StdSimplex ℝ Θ) :
    IsBayesPlausible μ₀ α ν = ((∑ s, α.weights s • (ν s).weights : Θ → ℝ) = μ₀.weights) := by rfl

/-- Coordinatewise characterization of `GameTheory.IsBayesPlausible`. -/
theorem isBayesPlausible_iff (μ₀ : Convexity.StdSimplex ℝ Θ) (α : Convexity.StdSimplex ℝ S)
    (ν : S → Convexity.StdSimplex ℝ Θ) :
    IsBayesPlausible μ₀ α ν ↔ ∀ θ, ∑ s, α.weights s * (ν s).weights θ = μ₀.weights θ := by
  rw [IsBayesPlausible, funext_iff]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Inverse Bayes rule (Kamenica–Gentzkow splitting kernel): constructs a signaling mechanism
`Θ → Convexity.StdSimplex ℝ S` realizing a Bayes-plausible posterior distribution `(α, ν)`. -/
noncomputable def splittingKernel (μ₀ : Convexity.StdSimplex ℝ Θ) (α : Convexity.StdSimplex ℝ S)
    (ν : S → Convexity.StdSimplex ℝ Θ) (hbp : IsBayesPlausible μ₀ α ν) :
    Θ → Convexity.StdSimplex ℝ S := fun θ ↦
  by
    classical
    exact if hθ : μ₀.weights θ = 0 then α
    else
      simplexOfWeights (fun s ↦ α.weights s * (ν s).weights θ / μ₀.weights θ)
        (fun s ↦ div_nonneg (mul_nonneg (α.weights_nonneg s) ((ν s).weights_nonneg θ))
          (μ₀.weights_nonneg θ))
        (by
          rw [← Finset.sum_div, (isBayesPlausible_iff μ₀ α ν).mp hbp θ]
          exact div_self hθ)

/-- Unconditional product identity for `GameTheory.splittingKernel`:
`μ₀(θ) * π(θ)(s) = α(s) * ν_s(θ)` for all `θ` and `s`. -/
theorem mul_splittingKernel_apply (μ₀ : Convexity.StdSimplex ℝ Θ) (α : Convexity.StdSimplex ℝ S)
    (ν : S → Convexity.StdSimplex ℝ Θ) (hbp : IsBayesPlausible μ₀ α ν) (θ : Θ) (s : S) :
    μ₀.weights θ * (splittingKernel μ₀ α ν hbp θ).weights s = α.weights s * (ν s).weights θ := by
  classical
  by_cases hθ : μ₀.weights θ = 0
  · have hsum : ∑ s' : S, α.weights s' * (ν s').weights θ = 0 := by
      simpa only [hθ] using (isBayesPlausible_iff μ₀ α ν).mp hbp θ
    have hzero : α.weights s * (ν s).weights θ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
        mul_nonneg (α.weights_nonneg s') ((ν s').weights_nonneg θ)).mp hsum s (Finset.mem_univ s)
    rw [hθ, zero_mul, hzero]
  · simp only [splittingKernel, dif_neg hθ, simplexOfWeights_apply]
    exact mul_div_cancel₀ _ hθ

end BayesPlausibleDef

section SplittingAndCanonicalKernels

variable {Θ S : Type*} [Fintype Θ] [Fintype S]

/-- The signal marginal and Bayesian posterior pair induced by any mechanism `π` is Bayes
plausible for `μ₀`. -/
theorem isBayesPlausible_bayesUpdate (μ₀ : Convexity.StdSimplex ℝ Θ)
    (π : Θ → Convexity.StdSimplex ℝ S) :
    IsBayesPlausible μ₀ (signalMarginal μ₀ π) (bayesUpdate μ₀ π) :=
  sum_signalMarginal_smul_bayesUpdate μ₀ π

/-- `GameTheory.splittingKernel` has signal marginal equal to `α`. -/
@[simp]
theorem signalMarginal_splittingKernel (μ₀ : Convexity.StdSimplex ℝ Θ)
    (α : Convexity.StdSimplex ℝ S) (ν : S → Convexity.StdSimplex ℝ Θ)
    (hbp : IsBayesPlausible μ₀ α ν) :
    signalMarginal μ₀ (splittingKernel μ₀ α ν hbp) = α := by
  ext s
  simp only [signalMarginal_apply, mul_splittingKernel_apply, ← Finset.mul_sum,
    (ν s).total_of_fintype, mul_one]

/-- On every positive-probability signal `s`, `GameTheory.splittingKernel` induces posterior
`ν s`. -/
theorem bayesUpdate_splittingKernel (μ₀ : Convexity.StdSimplex ℝ Θ)
    (α : Convexity.StdSimplex ℝ S) (ν : S → Convexity.StdSimplex ℝ Θ)
    (hbp : IsBayesPlausible μ₀ α ν) {s : S} (hs : α.weights s ≠ 0) :
    bayesUpdate μ₀ (splittingKernel μ₀ α ν hbp) s = ν s := by
  have hm : (signalMarginal μ₀ (splittingKernel μ₀ α ν hbp)).weights s ≠ 0 := by
    simpa only [signalMarginal_splittingKernel] using hs
  ext θ
  rw [bayesUpdate_apply_of_ne_zero μ₀ (splittingKernel μ₀ α ν hbp) hm θ,
    signalMarginal_splittingKernel, mul_splittingKernel_apply, mul_div_cancel_left₀ _ hs]

/-- Expected posterior value under `GameTheory.splittingKernel` equals `∑ s, α(s) * φ(ν_s)`. -/
@[simp]
theorem expectedPosteriorVal_splittingKernel (μ₀ : Convexity.StdSimplex ℝ Θ)
    (α : Convexity.StdSimplex ℝ S) (ν : S → Convexity.StdSimplex ℝ Θ)
    (hbp : IsBayesPlausible μ₀ α ν) (φ : (Θ → ℝ) → ℝ) :
    expectedPosteriorVal μ₀ (splittingKernel μ₀ α ν hbp) φ =
      ∑ s, α.weights s * φ (ν s).weights := by
  rw [expectedPosteriorVal_def, signalMarginal_splittingKernel]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : α.weights s = 0
  · simp [hs]
  · rw [bayesUpdate_splittingKernel μ₀ α ν hbp hs]

end SplittingAndCanonicalKernels

section CanonicalKernels

/-- Uninformative signaling mechanism sending every state to the point mass on `s₀ : S`. -/
noncomputable def uninformativeKernel {Θ S : Type*} (s₀ : S) : Θ → Convexity.StdSimplex ℝ S :=
  fun _ ↦ Convexity.StdSimplex.single s₀

/-- Definitional equality for `GameTheory.uninformativeKernel`. -/
theorem uninformativeKernel_def {Θ S : Type*} (s₀ : S) :
    (uninformativeKernel (Θ := Θ) s₀) = fun _ ↦ Convexity.StdSimplex.single s₀ := by rfl

/-- Evaluation formula for `GameTheory.uninformativeKernel`. -/
@[simp, grind =]
theorem uninformativeKernel_apply {Θ S : Type*} (s₀ : S) (θ : Θ) :
    uninformativeKernel s₀ θ = Convexity.StdSimplex.single s₀ := by rfl

/-- Signal marginal of `GameTheory.uninformativeKernel s₀` is the point mass at `s₀`. -/
@[simp]
theorem signalMarginal_uninformativeKernel {Θ S : Type*} [Fintype Θ] [Fintype S]
    (μ₀ : Convexity.StdSimplex ℝ Θ) (s₀ : S) :
    signalMarginal μ₀ (uninformativeKernel s₀) = Convexity.StdSimplex.single s₀ := by
  classical
  ext s
  simp only [signalMarginal_apply, uninformativeKernel_apply, Convexity.StdSimplex.weights_single,
    Finsupp.single_apply, ← Finset.sum_mul, μ₀.total_of_fintype, one_mul]

/-- Uninformative signaling yields the prior value `φ μ₀.weights`. -/
@[simp]
theorem expectedPosteriorVal_uninformativeKernel {Θ S : Type*} [Fintype Θ] [Fintype S]
    (μ₀ : Convexity.StdSimplex ℝ Θ) (s₀ : S) (φ : (Θ → ℝ) → ℝ) :
    expectedPosteriorVal μ₀ (uninformativeKernel s₀) φ = φ μ₀.weights := by
  classical
  have hupd : bayesUpdate μ₀ (uninformativeKernel s₀) s₀ = μ₀ := by
    have hpos : 0 < (signalMarginal μ₀ (uninformativeKernel s₀)).weights s₀ := by simp
    ext θ
    rw [bayesUpdate_apply_of_pos μ₀ (uninformativeKernel s₀) hpos θ]
    simp
  rw [expectedPosteriorVal_def, Finset.sum_eq_single s₀]
  · simp [hupd]
  · intro s _ hs
    simp [hs.symm]
  · intro hs₀
    exact (hs₀ (Finset.mem_univ s₀)).elim

/-- Full-revelation signaling mechanism sending each state `θ` to the point mass on `θ`. -/
noncomputable def fullRevelationKernel {Θ : Type*} : Θ → Convexity.StdSimplex ℝ Θ :=
  fun θ ↦ Convexity.StdSimplex.single θ

/-- Definitional equality for `GameTheory.fullRevelationKernel`. -/
theorem fullRevelationKernel_def {Θ : Type*} :
    (fullRevelationKernel : Θ → Convexity.StdSimplex ℝ Θ) =
      fun θ ↦ Convexity.StdSimplex.single θ := by rfl

/-- Evaluation formula for `GameTheory.fullRevelationKernel`. -/
@[simp, grind =]
theorem fullRevelationKernel_apply {Θ : Type*} (θ : Θ) :
    fullRevelationKernel θ = Convexity.StdSimplex.single θ := by rfl

/-- Signal marginal of `GameTheory.fullRevelationKernel` equals the prior `μ₀`. -/
@[simp]
theorem signalMarginal_fullRevelationKernel {Θ : Type*} [Fintype Θ]
    (μ₀ : Convexity.StdSimplex ℝ Θ) :
    signalMarginal μ₀ fullRevelationKernel = μ₀ := by
  classical
  ext θ
  simp only [signalMarginal_apply, fullRevelationKernel_apply, Convexity.StdSimplex.weights_single,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Full revelation achieves expected posterior value equal to the average over Dirac posteriors. -/
@[simp]
theorem expectedPosteriorVal_fullRevelationKernel {Θ : Type*} [Fintype Θ]
    (μ₀ : Convexity.StdSimplex ℝ Θ) (φ : (Θ → ℝ) → ℝ) :
    expectedPosteriorVal μ₀ fullRevelationKernel φ =
      ∑ θ, μ₀.weights θ * φ (Convexity.StdSimplex.single (R := ℝ) θ).weights := by
  classical
  rw [expectedPosteriorVal_def, signalMarginal_fullRevelationKernel]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  by_cases hθ : μ₀.weights θ = 0
  · simp [hθ]
  · have hm : (signalMarginal μ₀ fullRevelationKernel).weights θ ≠ 0 := by
      simpa only [signalMarginal_fullRevelationKernel] using hθ
    have hb : bayesUpdate μ₀ fullRevelationKernel θ = Convexity.StdSimplex.single θ := by
      ext θ'
      rw [bayesUpdate_apply_of_ne_zero μ₀ fullRevelationKernel hm θ',
        signalMarginal_fullRevelationKernel]
      rcases eq_or_ne θ θ' with rfl | hne
      · simp [hθ]
      · simp [Convexity.StdSimplex.weights_single, hne]
    rw [hb]

end CanonicalKernels

/-! ### 4. Alonso–Câmara heterogeneous-prior Bayes update -/

section HeterogeneousPrior

variable {Θ S : Type*} [Fintype Θ] [Fintype S]

/-- Likelihood-ratio weight `∑ θ, μ θ * (μ₀' θ / μ₀ θ)` translating beliefs from prior `μ₀` to
prior `μ₀'`. -/
noncomputable def priorRatioWeight (μ₀ μ₀' : Convexity.StdSimplex ℝ Θ) (μ : Θ → ℝ) : ℝ :=
  ∑ θ, μ θ * (μ₀'.weights θ / μ₀.weights θ)

/-- Explicit formula for `GameTheory.priorRatioWeight`. -/
theorem priorRatioWeight_def (μ₀ μ₀' : Convexity.StdSimplex ℝ Θ) (μ : Θ → ℝ) :
    priorRatioWeight μ₀ μ₀' μ = ∑ θ, μ θ * (μ₀'.weights θ / μ₀.weights θ) := by rfl

/-- Evaluation formula for `GameTheory.priorRatioWeight`. -/
@[grind =]
theorem priorRatioWeight_apply (μ₀ μ₀' : Convexity.StdSimplex ℝ Θ) (μ : Θ → ℝ) :
    priorRatioWeight μ₀ μ₀' μ = ∑ θ, μ θ * (μ₀'.weights θ / μ₀.weights θ) := by rfl

/-- Continuity of `GameTheory.priorRatioWeight μ₀ μ₀'`. -/
@[fun_prop]
theorem continuous_priorRatioWeight (μ₀ μ₀' : Convexity.StdSimplex ℝ Θ) :
    Continuous (priorRatioWeight μ₀ μ₀') := by
  have heq : priorRatioWeight μ₀ μ₀' = fun μ ↦ ∑ θ, μ θ * (μ₀'.weights θ / μ₀.weights θ) :=
    funext (priorRatioWeight_apply μ₀ μ₀')
  rw [heq]; fun_prop

/-- Nonnegativity of `GameTheory.priorRatioWeight μ₀ μ₀'` on nonnegative vectors. -/
theorem priorRatioWeight_nonneg (μ₀ μ₀' : Convexity.StdSimplex ℝ Θ) {μ : Θ → ℝ}
    (hnn : ∀ θ, 0 ≤ μ θ) :
    0 ≤ priorRatioWeight μ₀ μ₀' μ :=
  Finset.sum_nonneg fun θ _ ↦
    mul_nonneg (hnn θ) (div_nonneg (μ₀'.weights_nonneg θ) (μ₀.weights_nonneg θ))

/-- Strict positivity of `GameTheory.priorRatioWeight` for any simplex belief `μ` when `μ₀` and
`μ₀'` have full support. -/
theorem priorRatioWeight_pos {μ₀ μ₀' : Convexity.StdSimplex ℝ Θ} (hpos₀ : ∀ θ, 0 < μ₀.weights θ)
    (hpos' : ∀ θ, 0 < μ₀'.weights θ) (μ : Convexity.StdSimplex ℝ Θ) :
    0 < priorRatioWeight μ₀ μ₀' μ.weights := by
  have hex : ∃ θ : Θ, 0 < μ.weights θ := by
    by_contra! hle
    have hz : ∀ θ, μ.weights θ = 0 := fun θ ↦ le_antisymm (hle θ) (μ.weights_nonneg θ)
    have hsum : ∑ θ, μ.weights θ = 0 := Finset.sum_eq_zero fun θ _ ↦ hz θ
    linarith [μ.total_of_fintype]
  obtain ⟨θ₀, hθ₀⟩ := hex
  refine Finset.sum_pos' (fun θ _ ↦ mul_nonneg (μ.weights_nonneg θ)
    (div_nonneg (hpos' θ).le (hpos₀ θ).le)) ⟨θ₀, Finset.mem_univ θ₀, ?_⟩
  exact mul_pos hθ₀ (div_pos (hpos' θ₀) (hpos₀ θ₀))

/-- Evaluating `GameTheory.priorRatioWeight μ₀ μ₀'` at the prior `μ₀` equals `1`. -/
@[simp]
theorem priorRatioWeight_self_prior {μ₀ μ₀' : Convexity.StdSimplex ℝ Θ}
    (hpos₀ : ∀ θ, 0 < μ₀.weights θ) :
    priorRatioWeight μ₀ μ₀' μ₀.weights = 1 := by
  simp only [priorRatioWeight_def]
  calc
    ∑ θ, μ₀.weights θ * (μ₀'.weights θ / μ₀.weights θ)
      = ∑ θ, μ₀'.weights θ := Finset.sum_congr rfl fun θ _ ↦ mul_div_cancel₀ _ (hpos₀ θ).ne'
    _ = 1 := μ₀'.total_of_fintype

/-- Alonso–Câmara posterior reweighting map sending a belief `μ` under prior `μ₀` to the
corresponding belief under prior `μ₀'`. -/
noncomputable def reweightPosterior (μ₀ μ₀' : Convexity.StdSimplex ℝ Θ)
    (hpos₀ : ∀ θ, 0 < μ₀.weights θ) (hpos' : ∀ θ, 0 < μ₀'.weights θ)
    (μ : Convexity.StdSimplex ℝ Θ) : Convexity.StdSimplex ℝ Θ :=
  simplexOfWeights
    (fun θ ↦ μ.weights θ * (μ₀'.weights θ / μ₀.weights θ) / priorRatioWeight μ₀ μ₀' μ.weights)
    (fun θ ↦ div_nonneg (mul_nonneg (μ.weights_nonneg θ) (div_nonneg (hpos' θ).le (hpos₀ θ).le))
      (priorRatioWeight_pos hpos₀ hpos' μ).le)
    (by
      rw [← Finset.sum_div, ← priorRatioWeight_def]
      exact div_self (priorRatioWeight_pos hpos₀ hpos' μ).ne')

/-- Explicit weight-vector formula for `GameTheory.reweightPosterior`. -/
theorem reweightPosterior_def (μ₀ μ₀' : Convexity.StdSimplex ℝ Θ) (hpos₀ : ∀ θ, 0 < μ₀.weights θ)
    (hpos' : ∀ θ, 0 < μ₀'.weights θ) (μ : Convexity.StdSimplex ℝ Θ) :
    (reweightPosterior μ₀ μ₀' hpos₀ hpos' μ).weights =
      Finsupp.equivFunOnFinite.symm fun θ ↦
        μ.weights θ * (μ₀'.weights θ / μ₀.weights θ) / priorRatioWeight μ₀ μ₀' μ.weights := by rfl

/-- Coordinate evaluation of `GameTheory.reweightPosterior`. -/
@[simp, grind =]
theorem reweightPosterior_apply (μ₀ μ₀' : Convexity.StdSimplex ℝ Θ)
    (hpos₀ : ∀ θ, 0 < μ₀.weights θ) (hpos' : ∀ θ, 0 < μ₀'.weights θ)
    (μ : Convexity.StdSimplex ℝ Θ) (θ : Θ) :
    (reweightPosterior μ₀ μ₀' hpos₀ hpos' μ).weights θ =
      μ.weights θ * (μ₀'.weights θ / μ₀.weights θ) / priorRatioWeight μ₀ μ₀' μ.weights := by rfl

/-- Continuity of `GameTheory.reweightPosterior μ₀ μ₀' hpos₀ hpos'` on
`Convexity.StdSimplex ℝ Θ`. -/
@[fun_prop]
theorem continuous_reweightPosterior (μ₀ μ₀' : Convexity.StdSimplex ℝ Θ)
    (hpos₀ : ∀ θ, 0 < μ₀.weights θ) (hpos' : ∀ θ, 0 < μ₀'.weights θ) :
    Continuous (reweightPosterior μ₀ μ₀' hpos₀ hpos') := by
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ Θ).continuous_iff]
  change Continuous fun μ : Convexity.StdSimplex ℝ Θ ↦
    fun θ ↦ (reweightPosterior μ₀ μ₀' hpos₀ hpos' μ).weights θ
  rw [continuous_pi_iff]
  intro θ
  simp only [reweightPosterior_apply]
  have hcw : Continuous (fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ Θ).continuous
  refine Continuous.div ?_ ((continuous_priorRatioWeight μ₀ μ₀').comp hcw)
    (fun μ ↦ (priorRatioWeight_pos hpos₀ hpos' μ).ne')
  exact (Convexity.StdSimplex.continuous_weights_apply ℝ θ).mul continuous_const

/-- Signal marginal change-of-prior identity: under full-support `μ₀`, the marginal probability of
signal `s` under prior `μ₀'` factors as the `μ₀`-marginal times `priorRatioWeight`. -/
theorem signalMarginal_other_prior {μ₀ μ₀' : Convexity.StdSimplex ℝ Θ}
    (hpos₀ : ∀ θ, 0 < μ₀.weights θ) (π : Θ → Convexity.StdSimplex ℝ S) (s : S) :
    (signalMarginal μ₀' π).weights s =
      (signalMarginal μ₀ π).weights s * priorRatioWeight μ₀ μ₀' (bayesUpdate μ₀ π s).weights := by
  rw [priorRatioWeight_def, Finset.mul_sum]
  calc
    (signalMarginal μ₀' π).weights s
      = ∑ θ, μ₀'.weights θ * (π θ).weights s := signalMarginal_apply μ₀' π s
    _ = ∑ θ, (μ₀.weights θ * (π θ).weights s) * (μ₀'.weights θ / μ₀.weights θ) := by
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        field_simp [(hpos₀ θ).ne']
    _ = ∑ θ, ((signalMarginal μ₀ π).weights s * (bayesUpdate μ₀ π s).weights θ) *
          (μ₀'.weights θ / μ₀.weights θ) := by
        simp_rw [signalMarginal_mul_bayesUpdate]
    _ = ∑ θ, (signalMarginal μ₀ π).weights s *
          ((bayesUpdate μ₀ π s).weights θ * (μ₀'.weights θ / μ₀.weights θ)) :=
        Finset.sum_congr rfl fun θ _ ↦ mul_assoc _ _ _

/-- Bayes posterior change-of-prior identity: whenever signal `s` has positive `μ₀`-marginal
probability, the posterior under `μ₀'` equals `reweightPosterior` of the posterior under `μ₀`. -/
theorem bayesUpdate_other_prior {μ₀ μ₀' : Convexity.StdSimplex ℝ Θ}
    (hpos₀ : ∀ θ, 0 < μ₀.weights θ) (hpos' : ∀ θ, 0 < μ₀'.weights θ)
    (π : Θ → Convexity.StdSimplex ℝ S) {s : S} (hs : 0 < (signalMarginal μ₀ π).weights s) :
    bayesUpdate μ₀' π s = reweightPosterior μ₀ μ₀' hpos₀ hpos' (bayesUpdate μ₀ π s) := by
  have hw : 0 < priorRatioWeight μ₀ μ₀' (bayesUpdate μ₀ π s).weights :=
    priorRatioWeight_pos hpos₀ hpos' (bayesUpdate μ₀ π s)
  have hs' : 0 < (signalMarginal μ₀' π).weights s := by
    rw [signalMarginal_other_prior hpos₀ π s]
    exact mul_pos hs hw
  ext θ
  rw [bayesUpdate_apply_of_pos μ₀' π hs' θ, reweightPosterior_apply,
    bayesUpdate_apply_of_pos μ₀ π hs θ, signalMarginal_other_prior hpos₀ π s]
  field_simp [(hpos₀ θ).ne', hs.ne', hw.ne']

/-- Totalized Alonso–Câmara expected-value transfer identity: evaluates an arbitrary receiver
payoff `g` under prior `μ₀'` as an expectation under prior `μ₀`. -/
theorem expectedPosteriorVal_other_prior {μ₀ μ₀' : Convexity.StdSimplex ℝ Θ}
    (hpos₀ : ∀ θ, 0 < μ₀.weights θ) (hpos' : ∀ θ, 0 < μ₀'.weights θ)
    (π : Θ → Convexity.StdSimplex ℝ S) (g : (Θ → ℝ) → ℝ) :
    expectedPosteriorVal μ₀' π g =
      expectedPosteriorVal μ₀ π fun x ↦
        priorRatioWeight μ₀ μ₀' x *
          g (fun θ ↦ x θ * (μ₀'.weights θ / μ₀.weights θ) / priorRatioWeight μ₀ μ₀' x) := by
  simp only [expectedPosteriorVal_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rcases ((signalMarginal μ₀ π).weights_nonneg s).lt_or_eq with hpos | hzero
  · rw [signalMarginal_other_prior hpos₀ π s, bayesUpdate_other_prior hpos₀ hpos' π hpos, mul_assoc]
    have hrew : ((reweightPosterior μ₀ μ₀' hpos₀ hpos' (bayesUpdate μ₀ π s)).weights : Θ → ℝ) =
        fun θ ↦ (bayesUpdate μ₀ π s).weights θ * (μ₀'.weights θ / μ₀.weights θ) /
          priorRatioWeight μ₀ μ₀' (bayesUpdate μ₀ π s).weights :=
      funext (reweightPosterior_apply μ₀ μ₀' hpos₀ hpos' (bayesUpdate μ₀ π s))
    rw [hrew]
  · rw [signalMarginal_other_prior hpos₀ π s, ← hzero]
    simp

/-- Un-totalized `reweightPosterior` form of `GameTheory.expectedPosteriorVal_other_prior`. -/
theorem expectedPosteriorVal_other_prior_reweight {μ₀ μ₀' : Convexity.StdSimplex ℝ Θ}
    (hpos₀ : ∀ θ, 0 < μ₀.weights θ) (hpos' : ∀ θ, 0 < μ₀'.weights θ)
    (π : Θ → Convexity.StdSimplex ℝ S) (g : (Θ → ℝ) → ℝ) :
    expectedPosteriorVal μ₀' π g =
      ∑ s, (signalMarginal μ₀ π).weights s *
        (priorRatioWeight μ₀ μ₀' (bayesUpdate μ₀ π s).weights *
          g (reweightPosterior μ₀ μ₀' hpos₀ hpos' (bayesUpdate μ₀ π s)).weights) := by
  rw [expectedPosteriorVal_other_prior hpos₀ hpos' π g, expectedPosteriorVal_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hrew : ((reweightPosterior μ₀ μ₀' hpos₀ hpos' (bayesUpdate μ₀ π s)).weights : Θ → ℝ) =
      fun θ ↦ (bayesUpdate μ₀ π s).weights θ * (μ₀'.weights θ / μ₀.weights θ) /
        priorRatioWeight μ₀ μ₀' (bayesUpdate μ₀ π s).weights :=
    funext (reweightPosterior_apply μ₀ μ₀' hpos₀ hpos' (bayesUpdate μ₀ π s))
  rw [hrew]

/-- Conditional `reweightPosterior` version of `GameTheory.expectedPosteriorVal_other_prior`. -/
theorem expectedPosteriorVal_other_prior_ite {μ₀ μ₀' : Convexity.StdSimplex ℝ Θ}
    (hpos₀ : ∀ θ, 0 < μ₀.weights θ) (hpos' : ∀ θ, 0 < μ₀'.weights θ)
    [DecidablePred (· ∈ Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ))]
    (π : Θ → Convexity.StdSimplex ℝ S) (g : (Θ → ℝ) → ℝ) :
    expectedPosteriorVal μ₀' π g =
      expectedPosteriorVal μ₀ π fun x ↦
        if hx : x ∈ Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ) then
          let h := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx
          priorRatioWeight μ₀ μ₀' x *
            g (reweightPosterior μ₀ μ₀' hpos₀ hpos' (simplexOfWeights x h.1 h.2)).weights
        else 0 := by
  rw [expectedPosteriorVal_other_prior_reweight hpos₀ hpos' π g]
  simp only [expectedPosteriorVal_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmem : ((bayesUpdate μ₀ π s).weights : Θ → ℝ) ∈
      Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ) :=
    ⟨bayesUpdate μ₀ π s, rfl⟩
  simp only [hmem, ↓reduceDIte]
  have hsub : simplexOfWeights (bayesUpdate μ₀ π s).weights
      (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hmem).1
      (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hmem).2 =
      bayesUpdate μ₀ π s := by
    ext θ; rfl
  rw [hsub]

end HeterogeneousPrior

/-! ### 5. Simplex Fenchel duality and Kamenica–Gentzkow convexification theorem -/

section SimplexDualityAndConvexification

/-- Canonical Euclidean dot-product bilinear pairing `(x, y) ↦ ∑ θ, x θ * y θ` on `Θ → ℝ`. -/
def dotPairing (Θ : Type*) [Fintype Θ] : (Θ → ℝ) →ₗ[ℝ] (Θ → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ ∑ θ, x θ * y θ)
    (fun x₁ x₂ y ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (fun x y₁ y₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum])

/-- Unfolding formula for `GameTheory.dotPairing`. -/
theorem dotPairing_def (Θ : Type*) [Fintype Θ] :
    (fun x y ↦ dotPairing Θ x y) = fun x y ↦ ∑ θ, x θ * y θ := by rfl

/-- Evaluation formula for `GameTheory.dotPairing`. -/
@[simp, grind =]
theorem dotPairing_apply (Θ : Type*) [Fintype Θ] (x y : Θ → ℝ) :
    dotPairing Θ x y = ∑ θ, x θ * y θ := by rfl

/-- Flipping `GameTheory.dotPairing` yields itself. -/
@[simp, grind =]
theorem dotPairing_flip (Θ : Type*) [Fintype Θ] :
    (dotPairing Θ).flip = dotPairing Θ :=
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [mul_comm]

/-- Symmetry of `GameTheory.dotPairing`. -/
theorem dotPairing_comm (Θ : Type*) [Fintype Θ] (x y : Θ → ℝ) :
    dotPairing Θ x y = dotPairing Θ y x := by simp only [dotPairing_apply, mul_comm]

private lemma exists_dotPairing_eq_continuousLinearMap {Θ : Type*} [Fintype Θ]
    (ℓ : (Θ → ℝ) →L[ℝ] ℝ) :
    ∃ y : Θ → ℝ, ∀ x : Θ → ℝ, dotPairing Θ x y = ℓ x := by
  classical
  refine ⟨fun θ ↦ ℓ (Pi.single θ 1), fun x ↦ ?_⟩
  have hx : x = ∑ θ : Θ, x θ • Pi.single θ (1 : ℝ) := by
    ext θ'; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  simp only [map_sum, map_smul, smul_eq_mul, dotPairing_apply]

/-- Real-valued Fenchel conjugate of `φ` restricted to the standard probability simplex in
`Θ → ℝ`. -/
noncomputable def simplexConjugate {Θ : Type*} [Fintype Θ] (φ : (Θ → ℝ) → ℝ) (y : Θ → ℝ) : ℝ :=
  sSup ((fun x : Θ → ℝ ↦ dotPairing Θ x y - φ x) ''
    Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ))

/-- Definitional equality for `GameTheory.simplexConjugate`. -/
theorem simplexConjugate_def {Θ : Type*} [Fintype Θ] (φ : (Θ → ℝ) → ℝ) (y : Θ → ℝ) :
    simplexConjugate φ y = sSup ((fun x : Θ → ℝ ↦ dotPairing Θ x y - φ x) ''
      Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) := by rfl

/-- Reformulation of `GameTheory.simplexConjugate` as a supremum over
`Convexity.StdSimplex ℝ Θ`. -/
theorem simplexConjugate_eq_sSup_range {Θ : Type*} [Fintype Θ] (φ : (Θ → ℝ) → ℝ) (y : Θ → ℝ) :
    simplexConjugate φ y =
      sSup (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦
        dotPairing Θ μ.weights y - φ μ.weights) := by
  rw [simplexConjugate_def, ← Set.range_comp]; rfl

/-- Real-valued simplex biconjugate (convex lower envelope on the standard simplex). -/
noncomputable def simplexBiconjugate {Θ : Type*} [Fintype Θ] (φ : (Θ → ℝ) → ℝ) (x : Θ → ℝ) :
    ℝ :=
  sSup (Set.range fun y : Θ → ℝ ↦ dotPairing Θ x y - simplexConjugate φ y)

/-- Definitional equality for `GameTheory.simplexBiconjugate`. -/
theorem simplexBiconjugate_def {Θ : Type*} [Fintype Θ] (φ : (Θ → ℝ) → ℝ) (x : Θ → ℝ) :
    simplexBiconjugate φ x =
      sSup (Set.range fun y : Θ → ℝ ↦ dotPairing Θ x y - simplexConjugate φ y) := by rfl

/-- Extended-real extension of `φ : (Θ → ℝ) → ℝ` by `⊤` outside the standard simplex. -/
noncomputable def simplexExtend {Θ : Type*} (φ : (Θ → ℝ) → ℝ) (x : Θ → ℝ) :
    EReal := by
  classical
  exact if x ∈ Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ) then
    (φ x : EReal)
  else ⊤

/-- Definitional equality for `GameTheory.simplexExtend`. -/
theorem simplexExtend_def {Θ : Type*} (φ : (Θ → ℝ) → ℝ) (x : Θ → ℝ) :
    simplexExtend φ x = by
      classical
      exact if x ∈ Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ) then
        (φ x : EReal) else ⊤ := by rfl

/-- Value of `GameTheory.simplexExtend φ` on simplex points. -/
@[simp]
theorem simplexExtend_of_mem {Θ : Type*} (φ : (Θ → ℝ) → ℝ) {x : Θ → ℝ}
    (hx : x ∈ Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) :
    simplexExtend φ x = (φ x : EReal) := by
  classical
  simp [simplexExtend, hx]

/-- Value of `GameTheory.simplexExtend φ` off the standard simplex. -/
@[simp]
theorem simplexExtend_of_notMem {Θ : Type*} (φ : (Θ → ℝ) → ℝ) {x : Θ → ℝ}
    (hx : x ∉ Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) :
    simplexExtend φ x = ⊤ := by
  classical
  simp [simplexExtend, hx]

private lemma bddAbove_simplexConjugate_image {Θ : Type*} [Fintype Θ] {φ : (Θ → ℝ) → ℝ}
    (hbdd : BddBelow (φ '' Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)))
    (y : Θ → ℝ) :
    BddAbove ((fun x : Θ → ℝ ↦ dotPairing Θ x y - φ x) ''
      Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) := by
  obtain ⟨m, hm⟩ := hbdd
  refine ⟨(∑ θ, |y θ|) - m, ?_⟩
  rintro _ ⟨_, ⟨μ, rfl⟩, rfl⟩
  have hm' : m ≤ φ μ.weights := hm ⟨μ.weights, ⟨μ, rfl⟩, rfl⟩
  have hdot : dotPairing Θ μ.weights y ≤ ∑ θ, |y θ| := by
    rw [dotPairing_apply]
    refine Finset.sum_le_sum fun θ _ ↦ ?_
    calc
      μ.weights θ * y θ ≤ μ.weights θ * |y θ| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (μ.weights_nonneg θ)
      _ ≤ 1 * |y θ| := mul_le_mul_of_nonneg_right (μ.weights_apply_le_one θ) (abs_nonneg _)
      _ = |y θ| := one_mul _
  linarith

/-- Identification of `GameTheory.simplexConjugate` with `TauCeti.fenchelConjugate` of
`GameTheory.simplexExtend`. -/
theorem coe_simplexConjugate_eq_fenchelConjugate {Θ : Type*} [Fintype Θ] [Nonempty Θ]
    {φ : (Θ → ℝ) → ℝ}
    (hbdd : BddBelow (φ '' Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)))
    (y : Θ → ℝ) :
    (simplexConjugate φ y : EReal) =
      TauCeti.fenchelConjugate (dotPairing Θ) (simplexExtend φ) y := by
  obtain ⟨μ₀⟩ := (inferInstance : Nonempty (Convexity.StdSimplex ℝ Θ))
  have hne : ((fun x : Θ → ℝ ↦ dotPairing Θ x y - φ x) ''
      Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)).Nonempty :=
    ⟨_, μ₀.weights, ⟨μ₀, rfl⟩, rfl⟩
  have hbddA := bddAbove_simplexConjugate_image hbdd y
  refine le_antisymm ?_ ?_
  · have hfc_ne_bot : TauCeti.fenchelConjugate (dotPairing Θ) (simplexExtend φ) y ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (dotPairing Θ) (x := (μ₀.weights : Θ → ℝ)) (by simp) y
    induction hfc : TauCeti.fenchelConjugate (dotPairing Θ) (simplexExtend φ) y with
    | bot => exact absurd hfc hfc_ne_bot
    | top => exact le_top
    | coe c =>
      rw [EReal.coe_le_coe_iff]
      refine csSup_le hne ?_
      rintro _ ⟨x, hx, rfl⟩
      have hsub := TauCeti.sub_le_fenchelConjugate (dotPairing Θ) (simplexExtend φ) x y
      rw [hfc, simplexExtend_of_mem φ hx, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
      exact hsub
  · refine TauCeti.fenchelConjugate_le (dotPairing Θ) fun x ↦ ?_
    by_cases hx : x ∈ Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)
    · rw [simplexExtend_of_mem φ hx, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact le_csSup hbddA ⟨x, hx, rfl⟩
    · rw [simplexExtend_of_notMem φ hx, EReal.sub_top]
      exact bot_le

/-- Identification of `GameTheory.simplexBiconjugate` on simplex beliefs with the Fenchel
biconjugate of `GameTheory.simplexExtend`. -/
theorem coe_simplexBiconjugate_eq_fenchelBiconjugate {Θ : Type*} [Fintype Θ]
    {φ : (Θ → ℝ) → ℝ}
    (hbdd : BddBelow (φ '' Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)))
    (μ₀ : Convexity.StdSimplex ℝ Θ) :
    (simplexBiconjugate φ μ₀.weights : EReal) =
      TauCeti.fenchelConjugate (dotPairing Θ).flip
        (TauCeti.fenchelConjugate (dotPairing Θ) (simplexExtend φ)) μ₀.weights := by
  have : Nonempty Θ := μ₀.nonempty
  have hne : (Set.range fun y : Θ → ℝ ↦
      dotPairing Θ μ₀.weights y - simplexConjugate φ y).Nonempty := ⟨_, 0, rfl⟩
  have hbddA : BddAbove (Set.range fun y : Θ → ℝ ↦
      dotPairing Θ μ₀.weights y - simplexConjugate φ y) := by
    refine ⟨φ μ₀.weights, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hsup : dotPairing Θ μ₀.weights y - φ μ₀.weights ≤ simplexConjugate φ y :=
      le_csSup (bddAbove_simplexConjugate_image hbdd y) ⟨μ₀.weights, ⟨μ₀, rfl⟩, rfl⟩
    linarith
  refine le_antisymm ?_ ?_
  · have hbot : TauCeti.fenchelConjugate (dotPairing Θ).flip
        (TauCeti.fenchelConjugate (dotPairing Θ) (simplexExtend φ)) μ₀.weights ≠ ⊥ := by
      refine TauCeti.fenchelConjugate_ne_bot (dotPairing Θ).flip (x := (0 : Θ → ℝ)) ?_ μ₀.weights
      rw [← coe_simplexConjugate_eq_fenchelConjugate hbdd 0]
      exact EReal.coe_ne_top _
    induction hbi : TauCeti.fenchelConjugate (dotPairing Θ).flip
        (TauCeti.fenchelConjugate (dotPairing Θ) (simplexExtend φ)) μ₀.weights with
    | bot => exact absurd hbi hbot
    | top => exact le_top
    | coe c =>
      rw [EReal.coe_le_coe_iff]
      refine csSup_le hne ?_
      rintro _ ⟨y, rfl⟩
      have hsub := TauCeti.sub_le_fenchelConjugate (dotPairing Θ).flip
        (TauCeti.fenchelConjugate (dotPairing Θ) (simplexExtend φ)) y μ₀.weights
      rw [hbi, LinearMap.flip_apply, ← coe_simplexConjugate_eq_fenchelConjugate hbdd y,
        ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
      exact hsub
  · refine TauCeti.fenchelConjugate_le (dotPairing Θ).flip fun y ↦ ?_
    rw [LinearMap.flip_apply, ← coe_simplexConjugate_eq_fenchelConjugate hbdd y,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact le_csSup hbddA ⟨y, rfl⟩

/-- The simplex biconjugate never exceeds `φ` on the standard simplex. -/
theorem simplexBiconjugate_le_self {Θ : Type*} [Fintype Θ] {φ : (Θ → ℝ) → ℝ}
    (hbdd : BddBelow (φ '' Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)))
    (μ₀ : Convexity.StdSimplex ℝ Θ) :
    simplexBiconjugate φ μ₀.weights ≤ φ μ₀.weights := by
  have h := TauCeti.fenchelConjugate_flip_fenchelConjugate_le (dotPairing Θ)
    (simplexExtend φ) μ₀.weights
  rw [← coe_simplexBiconjugate_eq_fenchelBiconjugate hbdd μ₀,
    simplexExtend_of_mem φ ⟨μ₀, rfl⟩, EReal.coe_le_coe_iff] at h
  exact h

/-- Convexity of `GameTheory.simplexBiconjugate φ` on the standard simplex. -/
theorem convexOn_simplexBiconjugate {Θ : Type*} [Fintype Θ] {φ : (Θ → ℝ) → ℝ}
    (hbdd : BddBelow (φ '' Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ))) :
    ConvexOn ℝ (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ))
      (simplexBiconjugate φ) := by
  refine ⟨Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ Θ, ?_⟩
  rintro _ ⟨μ₁, rfl⟩ _ ⟨μ₂, rfl⟩ a b ha hb hab
  rw [simplexBiconjugate_def]
  refine csSup_le ⟨_, 0, rfl⟩ ?_
  rintro _ ⟨y, rfl⟩
  dsimp only
  have hle (μ : Convexity.StdSimplex ℝ Θ) :
      dotPairing Θ μ.weights y - simplexConjugate φ y ≤ simplexBiconjugate φ μ.weights := by
    have hbdd_y : BddAbove (Set.range fun z : Θ → ℝ ↦
        dotPairing Θ μ.weights z - simplexConjugate φ z) := by
      refine ⟨φ μ.weights, ?_⟩
      rintro _ ⟨z, rfl⟩
      have hsup : dotPairing Θ μ.weights z - φ μ.weights ≤ simplexConjugate φ z :=
        le_csSup (bddAbove_simplexConjugate_image hbdd z) ⟨μ.weights, ⟨μ, rfl⟩, rfl⟩
      linarith
    exact le_csSup hbdd_y ⟨y, rfl⟩
  have hlin : dotPairing Θ (a • (μ₁.weights : Θ → ℝ) + b • (μ₂.weights : Θ → ℝ)) y -
      simplexConjugate φ y =
      a * (dotPairing Θ μ₁.weights y - simplexConjugate φ y) +
        b * (dotPairing Θ μ₂.weights y - simplexConjugate φ y) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    calc
      a * dotPairing Θ μ₁.weights y + b * dotPairing Θ μ₂.weights y - simplexConjugate φ y
        = a * dotPairing Θ μ₁.weights y + b * dotPairing Θ μ₂.weights y -
            (a + b) * simplexConjugate φ y := by rw [hab, one_mul]
      _ = a * (dotPairing Θ μ₁.weights y - simplexConjugate φ y) +
            b * (dotPairing Θ μ₂.weights y - simplexConjugate φ y) := by ring
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left (hle μ₁) ha)
    (mul_le_mul_of_nonneg_left (hle μ₂) hb)

/-- Lower bound for persuasion: for any signaling mechanism `π`, `simplexBiconjugate φ μ₀.weights`
never exceeds `expectedPosteriorVal μ₀ π φ`. -/
theorem simplexBiconjugate_le_expectedPosteriorVal {Θ S : Type*} [Fintype Θ] [Fintype S]
    {φ : (Θ → ℝ) → ℝ}
    (hbdd : BddBelow (φ '' Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)))
    (μ₀ : Convexity.StdSimplex ℝ Θ) (π : Θ → Convexity.StdSimplex ℝ S) :
    simplexBiconjugate φ μ₀.weights ≤ expectedPosteriorVal μ₀ π φ :=
  calc
    simplexBiconjugate φ μ₀.weights
      ≤ expectedPosteriorVal μ₀ π (simplexBiconjugate φ) :=
        le_expectedPosteriorVal_of_convexOn (convexOn_simplexBiconjugate hbdd) μ₀ π
    _ ≤ expectedPosteriorVal μ₀ π φ :=
        expectedPosteriorVal_mono fun μ ↦ simplexBiconjugate_le_self hbdd μ

private lemma lowerSemicontinuous_simplexExtend {Θ : Type*} [Finite Θ] {φ : (Θ → ℝ) → ℝ}
    (hlsc : LowerSemicontinuousOn φ
      (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ))) :
    LowerSemicontinuous (simplexExtend φ) := by
  have : Fintype Θ := Fintype.ofFinite Θ
  have hΔ_closed : IsClosed
      (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) :=
    (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ Θ).isClosed_range
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  induction a with
  | bot =>
    rw [show simplexExtend φ ⁻¹' Set.Iic ⊥ = ∅ from by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, Set.mem_empty_iff_false, iff_false]
      by_cases hx : x ∈ Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ) <;>
        simp [hx]]
    exact isClosed_empty
  | top =>
    rw [show simplexExtend φ ⁻¹' Set.Iic ⊤ = Set.univ from by ext x; simp]
    exact isClosed_univ
  | coe r =>
    obtain ⟨v, hv_closed, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.1 hlsc r
    rw [show simplexExtend φ ⁻¹' Set.Iic (r : EReal) =
        (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) ∩ v from by
      rw [← hv_eq]; ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff]
      by_cases hx : x ∈ Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ) <;>
        simp [hx]]
    exact hΔ_closed.inter hv_closed

/-- On any lower semicontinuous convex function on the standard simplex, `simplexBiconjugate φ`
coincides with `φ`. -/
theorem simplexBiconjugate_eq_self_of_convexOn {Θ : Type*} [Fintype Θ] {φ : (Θ → ℝ) → ℝ}
    (hconv : ConvexOn ℝ (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) φ)
    (hlsc : LowerSemicontinuousOn φ
      (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)))
    (μ₀ : Convexity.StdSimplex ℝ Θ) :
    simplexBiconjugate φ μ₀.weights = φ μ₀.weights := by
  have hΔ_comp : IsCompact (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ Θ).continuous
  have hbddB : BddBelow (φ '' Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) :=
    hlsc.bddBelow_of_isCompact hΔ_comp
  have hepi : Convex ℝ {p : (Θ → ℝ) × ℝ | simplexExtend φ p.1 ≤ (p.2 : EReal)} := by
    classical
    simpa [simplexExtend_def] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hconv
  have hbot : ∀ x, simplexExtend φ x ≠ ⊥ := fun x ↦ by
    classical
    simpa [simplexExtend_def] using TauCeti.ite_ne_bot (u := φ)
      (Ω := Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) x
  have hfm := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
    (B := dotPairing Θ) exists_dotPairing_eq_continuousLinearMap hepi
    (lowerSemicontinuous_simplexExtend hlsc) hbot
  have hval := congrFun hfm μ₀.weights
  rw [← coe_simplexBiconjugate_eq_fenchelBiconjugate hbddB μ₀,
    simplexExtend_of_mem φ ⟨μ₀, rfl⟩, EReal.coe_eq_coe_iff] at hval
  exact hval

private lemma drop_zero_weight_combo {Θ : Type*} {φ : (Θ → ℝ) → ℝ}
    {μ₀ : Convexity.StdSimplex ℝ Θ} {B : ℝ} {k : ℕ}
    {x : Fin (k + 1) → (Θ → ℝ)} {w : Fin (k + 1) → ℝ} (i₀ : Fin (k + 1)) (hi₀ : w i₀ = 0)
    (hw_sum : ∑ i, w i = 1) (hw_mean : ∑ i, w i • x i = (μ₀.weights : Θ → ℝ))
    (hw_val : ∑ i, w i * φ (x i) ≤ B) :
    (∑ j : Fin k, w (i₀.succAbove j) = 1) ∧
    (∑ j : Fin k, w (i₀.succAbove j) • x (i₀.succAbove j) = (μ₀.weights : Θ → ℝ)) ∧
    (∑ j : Fin k, w (i₀.succAbove j) * φ (x (i₀.succAbove j)) ≤ B) := by
  refine ⟨?_, ?_, ?_⟩
  · have hs := Fin.sum_univ_succAbove w i₀
    rw [hi₀, zero_add] at hs; exact hs.symm.trans hw_sum
  · have hs := Fin.sum_univ_succAbove (fun i ↦ w i • x i) i₀
    rw [hi₀, zero_smul, zero_add] at hs; exact hs.symm.trans hw_mean
  · have hs := Fin.sum_univ_succAbove (fun i ↦ w i * φ (x i)) i₀
    rw [hi₀, zero_mul, zero_add] at hs; exact hs.symm.trans_le hw_val

private lemma shrink_convex_combo_to_card {Θ : Type*} [Fintype Θ] {φ : (Θ → ℝ) → ℝ}
    {μ₀ : Convexity.StdSimplex ℝ Θ} {B : ℝ} :
    ∀ n : ℕ, ∀ (x : Fin n → (Θ → ℝ)) (w : Fin n → ℝ),
      (∀ i, x i ∈ Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) →
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      (∑ i, w i • x i = (μ₀.weights : Θ → ℝ)) → (∑ i, w i * φ (x i) ≤ B) →
      ∃ m : ℕ, m ≤ Fintype.card Θ ∧
        ∃ (x' : Fin m → (Θ → ℝ)) (w' : Fin m → ℝ),
          (∀ j, x' j ∈ Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) ∧
          (∀ j, 0 ≤ w' j) ∧ (∑ j, w' j = 1) ∧
          (∑ j, w' j • x' j = (μ₀.weights : Θ → ℝ)) ∧ (∑ j, w' j * φ (x' j) ≤ B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x w hx hw_nn hw_sum hw_mean hw_val
    by_cases hn : n ≤ Fintype.card Θ
    · exact ⟨n, hn, x, w, hx, hw_nn, hw_sum, hw_mean, hw_val⟩
    · have hgt : Fintype.card Θ < n := Nat.lt_of_not_ge hn
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (lt_of_le_of_lt (Nat.zero_le _) hgt).ne'
      subst hk
      by_cases hzero : ∃ i : Fin (k + 1), w i = 0
      · obtain ⟨i₀, hi₀⟩ := hzero
        obtain ⟨hs, hm, hv⟩ := drop_zero_weight_combo i₀ hi₀ hw_sum hw_mean hw_val
        exact ih k (Nat.lt_succ_self k) (fun j ↦ x (i₀.succAbove j))
          (fun j ↦ w (i₀.succAbove j)) (fun j ↦ hx _) (fun j ↦ hw_nn _) hs hm hv
      · push Not at hzero
        have hnotli : ¬ LinearIndependent ℝ x := fun hli ↦ by
          have hcard := hli.fintype_card_le_finrank
          rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at hcard
          exact hgt.not_ge hcard
        rw [Fintype.not_linearIndependent_iff] at hnotli
        obtain ⟨c, hc_sum, i_ne, hc_ne⟩ := hnotli
        have hc_coeff : ∑ i : Fin (k + 1), c i = 0 := by
          calc
            ∑ i, c i = ∑ i, c i * ∑ θ : Θ, x i θ :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [(Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.1 (hx i)).2, mul_one]
            _ = ∑ θ : Θ, ∑ i, c i * x i θ := by
              simp_rw [Finset.mul_sum]; exact Finset.sum_comm
            _ = ∑ θ : Θ, (∑ i, c i • x i) θ :=
              Finset.sum_congr rfl fun θ _ ↦ by
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            _ = 0 := by simp only [hc_sum, Pi.zero_apply, Finset.sum_const_zero]
        let d : Fin (k + 1) → ℝ := if ∑ i, c i * φ (x i) ≤ 0 then c else -c
        have hd_x : ∑ i, d i • x i = 0 := by dsimp only [d]; split_ifs <;> simp [hc_sum]
        have hd_sum : ∑ i, d i = 0 := by dsimp only [d]; split_ifs <;> simp [hc_coeff]
        have hd_φ : ∑ i, d i * φ (x i) ≤ 0 := by
          dsimp only [d]
          split_ifs with hle
          · exact hle
          · have hneg : ∑ i, (-c i) * φ (x i) = -∑ i, c i * φ (x i) := by
              simp [← Finset.sum_neg_distrib]
            rw [Pi.neg_def]; linarith [not_le.mp hle, hneg]
        have hex_neg : ∃ i : Fin (k + 1), d i < 0 := by
          by_contra! hnn
          have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp hd_sum i_ne
            (Finset.mem_univ i_ne)
          dsimp only [d] at hz; split_ifs at hz
          · exact hc_ne hz
          · exact hc_ne (neg_eq_zero.mp hz)
        let S_neg : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ d i < 0
        have hS_ne : S_neg.Nonempty :=
          let ⟨i, hi⟩ := hex_neg; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := S_neg.exists_min_image (fun i ↦ w i / (-d i)) hS_ne
        have hd_i₀ : d i₀ < 0 := (Finset.mem_filter.mp hi₀_mem).2
        let t : ℝ := w i₀ / (-d i₀)
        have ht_nn : 0 ≤ t := div_nonneg (hw_nn i₀) (neg_pos.mpr hd_i₀).le
        let w' : Fin (k + 1) → ℝ := fun i ↦ w i + t * d i
        have hw'_nn : ∀ i, 0 ≤ w' i := fun i ↦ by
          by_cases hi : d i < 0
          · have hmin := hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
            have hmul : t * (-d i) ≤ w i := (le_div_iff₀ (neg_pos.mpr hi)).mp hmin
            dsimp only [w']; linarith
          · exact add_nonneg (hw_nn i) (mul_nonneg ht_nn (not_lt.mp hi))
        have hw'_i₀ : w' i₀ = 0 := by
          dsimp only [w', t]; field_simp [hd_i₀.ne]; ring
        have hw'_sum : ∑ i, w' i = 1 := by
          simp only [w', Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, mul_zero, add_zero,
            hw_sum]
        have hw'_mean : ∑ i, w' i • x i = (μ₀.weights : Θ → ℝ) := by
          simp only [w', add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hd_x,
            smul_zero, add_zero, hw_mean]
        have hw'_val : ∑ i, w' i * φ (x i) ≤ B := by
          have hlin : ∑ i, w' i * φ (x i) = ∑ i, w i * φ (x i) + t * ∑ i, d i * φ (x i) := by
            simp only [w', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          linarith [mul_nonpos_of_nonneg_of_nonpos ht_nn hd_φ]
        obtain ⟨hs, hm, hv⟩ := drop_zero_weight_combo i₀ hw'_i₀ hw'_sum hw'_mean hw'_val
        exact ih k (Nat.lt_succ_self k) (fun j ↦ x (i₀.succAbove j))
          (fun j ↦ w' (i₀.succAbove j)) (fun j ↦ hx _) (fun j ↦ hw'_nn _) hs hm hv

/-- **Kamenica–Gentzkow convexification attainment (splitting form)**: if `φ` is bounded above
and lower semicontinuous on the standard simplex, then any prior `μ₀` admits a Bayes-plausible
distribution supported on at most `Fintype.card Θ` posteriors achieving
`simplexBiconjugate φ μ₀.weights`. -/
theorem exists_splitting_eq_simplexBiconjugate {Θ : Type*} [Fintype Θ] {φ : (Θ → ℝ) → ℝ}
    (hbdd : BddAbove (φ '' Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)))
    (hlsc : LowerSemicontinuousOn φ
      (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)))
    (μ₀ : Convexity.StdSimplex ℝ Θ) :
    ∃ (α : Convexity.StdSimplex ℝ (Fin (Fintype.card Θ)))
      (ν : Fin (Fintype.card Θ) → Convexity.StdSimplex ℝ Θ),
      IsBayesPlausible μ₀ α ν ∧
      ∑ s, α.weights s * φ (ν s).weights = simplexBiconjugate φ μ₀.weights := by
  have : Nonempty Θ := μ₀.nonempty
  let Δ : Set (Θ → ℝ) := Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)
  have hΔ_comp : IsCompact Δ :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ Θ).continuous
  have hΔ_closed : IsClosed Δ := hΔ_comp.isClosed
  have hbddB : BddBelow (φ '' Δ) := hlsc.bddBelow_of_isCompact hΔ_comp
  have ⟨M, hM⟩ := hbdd
  have ⟨m, hm⟩ := hbddB
  let K : Set ((Θ → ℝ) × ℝ) := {p | p.1 ∈ Δ ∧ φ p.1 ≤ p.2 ∧ p.2 ≤ M}
  have hK_closed : IsClosed K := by
    have h1 := (lowerSemicontinuousOn_iff_isClosed_epigraph hΔ_closed).1 hlsc
    have h2 : IsClosed {p : (Θ → ℝ) × ℝ | p.2 ≤ M} := isClosed_le continuous_snd continuous_const
    rw [show K = {p : (Θ → ℝ) × ℝ | p.1 ∈ Δ ∧ φ p.1 ≤ p.2} ∩ {p | p.2 ≤ M} from by
      ext p; simp [K, and_assoc]]
    exact h1.inter h2
  have hK_comp : IsCompact K := IsCompact.of_isClosed_subset (hΔ_comp.prod isCompact_Icc)
    hK_closed fun ⟨x, t⟩ ⟨hx, hφt, htM⟩ ↦ ⟨hx, le_trans (hm ⟨x, hx, rfl⟩) hφt, htM⟩
  have hconvK_comp : IsCompact (convexHull ℝ K) := hK_comp.convexHull
  let C : Set ((Θ → ℝ) × ℝ) := convexHull ℝ K + ({(0 : Θ → ℝ)} ×ˢ Set.Ici (0 : ℝ))
  have hC_closed : IsClosed C :=
    (isClosed_singleton.prod isClosed_Ici).add_left_of_isCompact hconvK_comp
  have hC_conv : Convex ℝ C :=
    (convex_convexHull ℝ K).add ((convex_singleton (0 : Θ → ℝ)).prod (convex_Ici 0))
  have hC_iff (p : (Θ → ℝ) × ℝ) : p ∈ C ↔ ∃ q ∈ convexHull ℝ K, q.1 = p.1 ∧ q.2 ≤ p.2 := by
    constructor
    · rintro ⟨q, hq, ⟨x₀, r⟩, ⟨hx₀, hr⟩, rfl⟩
      simp only [Set.mem_singleton_iff] at hx₀
      exact ⟨q, hq, by simp [hx₀], by simpa using hr⟩
    · rintro ⟨q, hq, hq1, hq2⟩
      refine ⟨q, hq, (0, p.2 - q.2), ⟨rfl, sub_nonneg.mpr hq2⟩, ?_⟩
      ext <;> simp [hq1]
  let ψ : (Θ → ℝ) → EReal := fun x ↦ sInf ((fun t : ℝ ↦ (t : EReal)) '' {t | (x, t) ∈ C})
  have hm_convK : ∀ q ∈ convexHull ℝ K, m ≤ q.2 := by
    have hsub : convexHull ℝ K ⊆ {p : (Θ → ℝ) × ℝ | m ≤ (LinearMap.snd ℝ (Θ → ℝ) ℝ) p} :=
      convexHull_min (fun p hp ↦ le_trans (hm ⟨p.1, hp.1, rfl⟩) hp.2.1)
        (convex_halfSpace_ge (LinearMap.snd ℝ (Θ → ℝ) ℝ).isLinear m)
    exact fun q hq ↦ hsub hq
  have hψ_ne_bot : ∀ x, ψ x ≠ ⊥ := fun x hx ↦ by
    have hge : (m : EReal) ≤ ψ x := le_sInf fun a ⟨t, htC, ha⟩ ↦ by
      obtain ⟨q, hqK, -, hqt⟩ := (hC_iff (x, t)).mp htC
      rw [← ha, EReal.coe_le_coe_iff]; exact (hm_convK q hqK).trans hqt
    rw [hx] at hge; exact EReal.coe_ne_bot m (le_bot_iff.1 hge)
  have hψ_epi : {p : (Θ → ℝ) × ℝ | ψ p.1 ≤ (p.2 : EReal)} = C := by
    ext ⟨x, t⟩
    constructor
    · intro hle
      have hex_lt : ∀ ε > 0, (x, t + ε) ∈ C := fun ε hε ↦ by
        have hlt : ψ x < ((t + ε : ℝ) : EReal) :=
          lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right t hε))
        rw [sInf_lt_iff] at hlt
        obtain ⟨a, ⟨r, hrC, rfl⟩, hra⟩ := hlt
        obtain ⟨q, hqK, hqx, hqr⟩ := (hC_iff (x, r)).mp hrC
        exact (hC_iff (x, t + ε)).mpr ⟨q, hqK, hqx, hqr.trans (EReal.coe_lt_coe_iff.1 hra).le⟩
      have ht_seq : Filter.Tendsto (fun n : ℕ ↦ t + (1 : ℝ) / ((n : ℝ) + 1))
          Filter.atTop (𝓝 t) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := t)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact hC_closed.mem_of_tendsto (Filter.Tendsto.prodMk_nhds tendsto_const_nhds ht_seq)
        (Filter.Eventually.of_forall fun n ↦ hex_lt _ (by positivity))
    · intro hxC
      exact sInf_le (s := (fun r : ℝ ↦ (r : EReal)) '' {r | (x, r) ∈ C}) ⟨t, hxC, rfl⟩
  have hψ_conv : Convex ℝ {p : (Θ → ℝ) × ℝ | ψ p.1 ≤ (p.2 : EReal)} := by
    rw [hψ_epi]; exact hC_conv
  have hψ_lsc : LowerSemicontinuous ψ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a; induction a with
    | bot => rw [show ψ ⁻¹' Set.Iic ⊥ = ∅ from by ext x; simp [hψ_ne_bot x]]; exact isClosed_empty
    | top => rw [show ψ ⁻¹' Set.Iic ⊤ = Set.univ from by ext x; simp]; exact isClosed_univ
    | coe r =>
      have hpre : ψ ⁻¹' Set.Iic (r : EReal) = (fun x : Θ → ℝ ↦ (x, r)) ⁻¹' C := by
        ext x; simpa [Set.mem_preimage, Set.mem_Iic] using
          congrArg (fun S : Set ((Θ → ℝ) × ℝ) ↦ (x, r) ∈ S) hψ_epi
      rw [hpre]; exact hC_closed.preimage (continuous_id.prodMk continuous_const)
  have hψ_conj : TauCeti.fenchelConjugate (dotPairing Θ) ψ =
      TauCeti.fenchelConjugate (dotPairing Θ) (simplexExtend φ) := by
    ext y; refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (dotPairing Θ) fun x ↦ ?_
      rw [← coe_simplexConjugate_eq_fenchelConjugate hbddB y,
        EReal.coe_sub_le_comm, ← EReal.coe_sub]
      refine le_sInf ?_; rintro _ ⟨t, htC, rfl⟩
      obtain ⟨q, hqK, hqx, hqt⟩ := (hC_iff (x, t)).mp htC
      rw [EReal.coe_le_coe_iff]
      have hhalf : dotPairing Θ q.1 y - q.2 ≤ simplexConjugate φ y := by
        have hsub : convexHull ℝ K ⊆ {p : (Θ → ℝ) × ℝ |
            ((LinearMap.flip (dotPairing Θ) y).comp (LinearMap.fst ℝ (Θ → ℝ) ℝ) -
              LinearMap.snd ℝ (Θ → ℝ) ℝ) p ≤ simplexConjugate φ y} :=
          convexHull_min
            (fun p hp ↦ by
              have hsup : dotPairing Θ p.1 y - φ p.1 ≤ simplexConjugate φ y :=
                le_csSup (bddAbove_simplexConjugate_image hbddB y) ⟨p.1, hp.1, rfl⟩
              have hφp : φ p.1 ≤ p.2 := hp.2.1
              change dotPairing Θ p.1 y - p.2 ≤ simplexConjugate φ y
              linarith)
            (convex_halfSpace_le
              ((LinearMap.flip (dotPairing Θ) y).comp (LinearMap.fst ℝ (Θ → ℝ) ℝ) -
                LinearMap.snd ℝ (Θ → ℝ) ℝ).isLinear _)
        exact hsub hqK
      rw [hqx] at hhalf; linarith
    · refine TauCeti.fenchelConjugate_antitone (dotPairing Θ) (fun x ↦ ?_) y
      by_cases hx : x ∈ Δ
      · rw [simplexExtend_of_mem φ hx]
        exact sInf_le ⟨φ x, (hC_iff (x, φ x)).mpr
          ⟨(x, φ x), subset_convexHull ℝ K ⟨hx, le_rfl, hM ⟨x, hx, rfl⟩⟩, rfl, le_rfl⟩, rfl⟩
      · rw [simplexExtend_of_notMem φ hx]; exact le_top
  have hfm := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
    (B := dotPairing Θ) exists_dotPairing_eq_continuousLinearMap hψ_conv hψ_lsc hψ_ne_bot
  have hμ₀_eq : ψ μ₀.weights = (simplexBiconjugate φ μ₀.weights : EReal) := by
    have hval := congrFun hfm μ₀.weights
    rw [hψ_conj, ← coe_simplexBiconjugate_eq_fenchelBiconjugate hbddB μ₀] at hval; exact hval.symm
  have hmemC : ((μ₀.weights : Θ → ℝ), simplexBiconjugate φ μ₀.weights) ∈ C := by
    rw [← hψ_epi]; change ψ μ₀.weights ≤ (simplexBiconjugate φ μ₀.weights : EReal); rw [hμ₀_eq]
  obtain ⟨q, hqK, hqx, hqle⟩ := (hC_iff _).mp hmemC
  obtain ⟨ι, _, z, w, hzK, -, hw_pos, hw_sum, hzq⟩ := eq_pos_convex_span_of_mem_convexHull hqK
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hshrunk := shrink_convex_combo_to_card (μ₀ := μ₀) (B := simplexBiconjugate φ μ₀.weights)
    (Fintype.card ι) (fun j ↦ (z (e j)).1) (fun j ↦ w (e j))
    (fun j ↦ (hzK (Set.mem_range_self (e j))).1) (fun j ↦ (hw_pos (e j)).le)
    (by simpa [e.sum_comp] using hw_sum)
    (by
      rw [e.sum_comp fun i ↦ w i • (z i).1]
      simpa [hqx, Prod.fst_sum] using congrArg Prod.fst hzq)
    (calc
      ∑ j : Fin (Fintype.card ι), w (e j) * φ (z (e j)).1
        = ∑ i : ι, w i * φ (z i).1 := e.sum_comp fun i ↦ w i * φ (z i).1
      _ ≤ ∑ i : ι, w i * (z i).2 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hzK (Set.mem_range_self i)).2.1 (hw_pos i).le
      _ = q.2 := by simpa [Prod.snd_sum] using congrArg Prod.snd hzq
      _ ≤ simplexBiconjugate φ μ₀.weights := hqle)
  obtain ⟨m, hm_le, x', w', hx', hw'_nn, hw'_sum, hw'_mean, hw'_val⟩ := hshrunk
  let N : ℕ := Fintype.card Θ
  let α_fun : Fin N → ℝ := fun j ↦ if hj : (j : ℕ) < m then w' ⟨j, hj⟩ else 0
  let ν_fun : Fin N → Convexity.StdSimplex ℝ Θ := fun j ↦
    if hj : (j : ℕ) < m then
      let hx_mem := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.1 (hx' ⟨j, hj⟩)
      simplexOfWeights (x' ⟨j, hj⟩) hx_mem.1 hx_mem.2
    else μ₀
  have hpad_sum (g : Fin m → ℝ) :
      ∑ j : Fin N, (if hj : (j : ℕ) < m then g ⟨j, hj⟩ else 0) = ∑ k : Fin m, g k := by
    let eN : Fin (m + (N - m)) ≃ Fin N := finCongr (Nat.add_sub_of_le hm_le)
    rw [← eN.sum_comp, Fin.sum_univ_add]
    simp [eN]
  have hsum_α : ∑ j : Fin N, α_fun j = 1 := by simpa [α_fun] using (hpad_sum w').trans hw'_sum
  let α : Convexity.StdSimplex ℝ (Fin N) := simplexOfWeights α_fun (fun j ↦ by
    dsimp only [α_fun]; split_ifs; exacts [hw'_nn _, le_rfl]) hsum_α
  have hbp : IsBayesPlausible μ₀ α ν_fun := by
    rw [isBayesPlausible_iff]; intro θ
    have hsum_eq : ∑ s : Fin N, α.weights s * (ν_fun s).weights θ = ∑ k : Fin m, w' k * x' k θ := by
      simp_rw [show ∀ j : Fin N, α.weights j * (ν_fun j).weights θ =
        if hj : (j : ℕ) < m then w' ⟨j, hj⟩ * x' ⟨j, hj⟩ θ else 0 from fun j ↦ by
        by_cases hj : (j : ℕ) < m <;> simp [α, α_fun, ν_fun, hj]]
      exact hpad_sum fun k ↦ w' k * x' k θ
    rw [hsum_eq]
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hw'_mean θ
  have hval_le : ∑ s : Fin N, α.weights s * φ (ν_fun s).weights ≤
      simplexBiconjugate φ μ₀.weights := by
    simp_rw [show ∀ j : Fin N, α.weights j * φ (ν_fun j).weights =
      if hj : (j : ℕ) < m then w' ⟨j, hj⟩ * φ (x' ⟨j, hj⟩) else 0 from fun j ↦ by
      by_cases hj : (j : ℕ) < m
      · have hν : ((ν_fun j).weights : Θ → ℝ) = x' ⟨j, hj⟩ := by ext θ; simp [ν_fun, hj]
        simp [α, α_fun, hj, hν]
      · simp [α, α_fun, hj]]
    exact (hpad_sum fun k ↦ w' k * φ (x' k)).trans_le hw'_val
  have hval_ge : simplexBiconjugate φ μ₀.weights ≤
      ∑ s : Fin N, α.weights s * φ (ν_fun s).weights :=
    (simplexBiconjugate_le_expectedPosteriorVal hbddB μ₀ (splittingKernel μ₀ α ν_fun hbp)).trans_eq
      (expectedPosteriorVal_splittingKernel μ₀ α ν_fun hbp φ)
  exact ⟨α, ν_fun, hbp, le_antisymm hval_le hval_ge⟩

/-- **Kamenica–Gentzkow convexification attainment (kernel form)**: if `φ` is bounded above and
lower semicontinuous on the standard simplex, then any prior `μ₀` admits a signaling mechanism
with signal space `Fin (Fintype.card Θ)` achieving `simplexBiconjugate φ μ₀.weights`. -/
theorem exists_kernel_card_eq_simplexBiconjugate {Θ : Type*} [Fintype Θ] {φ : (Θ → ℝ) → ℝ}
    (hbdd : BddAbove (φ '' Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)))
    (hlsc : LowerSemicontinuousOn φ
      (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)))
    (μ₀ : Convexity.StdSimplex ℝ Θ) :
    ∃ π : Θ → Convexity.StdSimplex ℝ (Fin (Fintype.card Θ)),
      expectedPosteriorVal μ₀ π φ = simplexBiconjugate φ μ₀.weights := by
  obtain ⟨α, ν, hbp, hval⟩ := exists_splitting_eq_simplexBiconjugate hbdd hlsc μ₀
  exact ⟨splittingKernel μ₀ α ν hbp, by rw [expectedPosteriorVal_splittingKernel, hval]⟩

/-- **Kamenica–Gentzkow convexification value theorem**: for any lower semicontinuous objective `φ`
bounded above on the standard simplex, the infimum expected posterior value over all nonempty
finite signal alphabets equals `simplexBiconjugate φ μ₀.weights`. -/
theorem persuasionValue_eq_simplexBiconjugate {Θ : Type*} [Fintype Θ] {φ : (Θ → ℝ) → ℝ}
    (hbdd : BddAbove (φ '' Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)))
    (hlsc : LowerSemicontinuousOn φ
      (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)))
    (μ₀ : Convexity.StdSimplex ℝ Θ) :
    sInf {v : ℝ | ∃ (n : ℕ) (_ : NeZero n) (π : Θ → Convexity.StdSimplex ℝ (Fin n)),
      v = expectedPosteriorVal μ₀ π φ} = simplexBiconjugate φ μ₀.weights := by
  have : Nonempty Θ := μ₀.nonempty
  have : NeZero (Fintype.card Θ) := ⟨Fintype.card_ne_zero⟩
  have hΔ_comp : IsCompact (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ Θ).continuous
  have hbddB : BddBelow (φ '' Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) :=
    hlsc.bddBelow_of_isCompact hΔ_comp
  obtain ⟨π₀, hπ₀⟩ := exists_kernel_card_eq_simplexBiconjugate hbdd hlsc μ₀
  have hlb : ∀ v ∈ {v : ℝ | ∃ (n : ℕ) (_ : NeZero n) (π : Θ → Convexity.StdSimplex ℝ (Fin n)),
      v = expectedPosteriorVal μ₀ π φ}, simplexBiconjugate φ μ₀.weights ≤ v := by
    rintro v ⟨n, _, π, rfl⟩; exact simplexBiconjugate_le_expectedPosteriorVal hbddB μ₀ π
  exact le_antisymm
    (csInf_le ⟨simplexBiconjugate φ μ₀.weights, hlb⟩ ⟨Fintype.card Θ, inferInstance, π₀, hπ₀.symm⟩)
    (le_csInf ⟨simplexBiconjugate φ μ₀.weights, Fintype.card Θ, inferInstance, π₀, hπ₀.symm⟩ hlb)

/-! ### Concrete `Fin 2` benchmarks -/

/-- Strictly non-convex `Fin 2` benchmark: for `φ(x) = x 0 * x 1` at the uniform prior
`(1/2, 1/2)`, full revelation strictly lowers the expected value from `1 / 4` to `0`, matching
`simplexBiconjugate φ μ₀.weights = 0`. -/
theorem strict_persuasion_gain_fin_two :
    let φ : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1
    let μ₀ : Convexity.StdSimplex ℝ (Fin 2) := Convexity.StdSimplex.barycenter
    expectedPosteriorVal μ₀ fullRevelationKernel φ = simplexBiconjugate φ μ₀.weights ∧
      simplexBiconjugate φ μ₀.weights < φ μ₀.weights := by
  intro φ μ₀
  have hφ_μ₀ : φ μ₀.weights = (1 / 4 : ℝ) := by
    simp [φ, μ₀, Convexity.StdSimplex.weights_barycenter_apply]; norm_num
  have hfull : expectedPosteriorVal μ₀ fullRevelationKernel φ = 0 := by
    rw [expectedPosteriorVal_fullRevelationKernel, Fin.sum_univ_two]
    simp [φ, Convexity.StdSimplex.weights_single]
  have hbddB : BddBelow (φ '' Set.range fun μ : Convexity.StdSimplex ℝ (Fin 2) ↦
      (μ.weights : Fin 2 → ℝ)) :=
    ⟨0, by rintro _ ⟨_, ⟨μ, rfl⟩, rfl⟩; exact mul_nonneg (μ.weights_nonneg 0) (μ.weights_nonneg 1)⟩
  have hbi_le : simplexBiconjugate φ μ₀.weights ≤ 0 :=
    (simplexBiconjugate_le_expectedPosteriorVal hbddB μ₀ fullRevelationKernel).trans_eq hfull
  have hconj_zero : simplexConjugate φ 0 ≤ 0 := by
    rw [simplexConjugate_def]
    refine csSup_le ⟨_, μ₀.weights, ⟨μ₀, rfl⟩, rfl⟩ ?_
    rintro _ ⟨_, ⟨μ, rfl⟩, rfl⟩
    have hmul : 0 ≤ φ μ.weights := mul_nonneg (μ.weights_nonneg 0) (μ.weights_nonneg 1)
    simp only [dotPairing_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub]
    linarith
  have hbi_ge : 0 ≤ simplexBiconjugate φ μ₀.weights := by
    have hbdd_bi : BddAbove (Set.range fun y : Fin 2 → ℝ ↦
        dotPairing (Fin 2) μ₀.weights y - simplexConjugate φ y) := by
      refine ⟨φ μ₀.weights, ?_⟩
      rintro _ ⟨y, rfl⟩
      have hsup : dotPairing (Fin 2) μ₀.weights y - φ μ₀.weights ≤ simplexConjugate φ y :=
        le_csSup (bddAbove_simplexConjugate_image hbddB y) ⟨μ₀.weights, ⟨μ₀, rfl⟩, rfl⟩
      linarith
    have h0 := le_csSup hbdd_bi ⟨0, rfl⟩
    rw [← simplexBiconjugate_def] at h0
    simp only [dotPairing_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub] at h0
    linarith
  have hbi_eq : simplexBiconjugate φ μ₀.weights = 0 := le_antisymm hbi_le hbi_ge
  refine ⟨by rw [hfull, hbi_eq], ?_⟩
  rw [hbi_eq, hφ_μ₀]; norm_num

/-- Convex `Fin 2` benchmark: for the convex quadratic cost `φ(x) = (x 0) ^ 2` at the uniform
prior `(1/2, 1/2)`, no signaling mechanism can improve on the uninformative prior value `1 / 4`. -/
theorem no_persuasion_gain_convex_fin_two :
    let φ : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2
    let μ₀ : Convexity.StdSimplex ℝ (Fin 2) := Convexity.StdSimplex.barycenter
    simplexBiconjugate φ μ₀.weights = φ μ₀.weights ∧
      φ μ₀.weights = (1 / 4 : ℝ) ∧
      expectedPosteriorVal μ₀ (uninformativeKernel (0 : Fin 2)) φ =
        simplexBiconjugate φ μ₀.weights := by
  intro φ μ₀
  have hconv : ConvexOn ℝ
      (Set.range fun μ : Convexity.StdSimplex ℝ (Fin 2) ↦ (μ.weights : Fin 2 → ℝ)) φ := by
    refine ⟨Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin 2), ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdiff : a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2 =
        a * b * (x 0 - y 0) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0)]
  have hlsc : LowerSemicontinuousOn φ
      (Set.range fun μ : Convexity.StdSimplex ℝ (Fin 2) ↦ (μ.weights : Fin 2 → ℝ)) :=
    (by fun_prop : Continuous φ).continuousOn.lowerSemicontinuousOn
  have hbi := simplexBiconjugate_eq_self_of_convexOn hconv hlsc μ₀
  have hval : φ μ₀.weights = (1 / 4 : ℝ) := by
    simp [φ, μ₀, Convexity.StdSimplex.weights_barycenter_apply]; norm_num
  refine ⟨hbi, hval, ?_⟩
  rw [expectedPosteriorVal_uninformativeKernel, hbi]

end SimplexDualityAndConvexification

end GameTheory

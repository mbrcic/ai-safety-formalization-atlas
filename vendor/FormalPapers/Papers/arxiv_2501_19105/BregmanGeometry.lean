module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijeet Mulgund, Chirag Pabbaraju,
   "Relating Misfit to Gain in Weak-to-Strong Generalization Beyond the Squared Loss",
   arXiv:2501.19105 (v2), https://arxiv.org/abs/2501.19105. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Papers.arxiv_2501_19105.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bregman Divergence Geometry and Examples

This module develops the geometric theory of Bregman divergences and their finite-support
expectations for `arXiv:2501.19105v2` (*Relating Misfit to Gain in Weak-to-Strong Generalization
Beyond the Squared Loss*, Mulgund and Pabbaraju), using the canonical `bregmanDivergence` on
`EuclideanSpace ℝ (Fin n)` and `ℝ`:

- Core Bregman divergence properties: gradient representation, nonnegativity on open convex
  domains and their closures, positivity and zero characterization under strict convexity,
  strict convexity and smoothness in the first argument, and Legendre duality.
- Generalized Law of Cosines (`thm:cosines`): three-point identity in terms of gradients.
- Forward Bregman projections: coercivity, existence and uniqueness on closed convex subsets
  of `U` and of `closure U` under boundary steepness (`IsBoundarySteep`), and the Generalized
  Pythagorean Inequality (`thm:bg_pyth_main`).
- Finite-support expectations of Bregman divergences (`expBregman`): Fréchet derivative, dual map,
  Legendre dual, functional Bregman divergence `D_Ψ(f, g) = E[D_ψ(f(X), g(X))]`, nonnegativity,
  zero characterization, law of cosines, Pythagorean inequality, projection existence and
  uniqueness, and continuity in both arguments (`sec:exp_bregman`).
- Univariate Bregman divergence examples from Table 1: L2 loss (`l2_bregmanDivergence`,
  `l2_deriv`, `l2_legendreDual`), binary KL (`binNegEntropy_bregmanDivergence_eq_binaryKLDiv`,
  `binNegEntropy_deriv_eq_logit`, `binNegEntropy_legendreDual`), logistic loss
  (`logistic_bregmanDivergence_eq_binaryKLDiv`, `logistic_deriv_eq_sigmoid`,
  `logistic_legendreDual`), and Itakura–Saito (`itakuraSaito_bregmanDivergence`,
  `itakuraSaito_deriv_corrected`, `itakuraSaito_legendreDual_corrected`, and
  `itakuraSaito_table_erratum`).
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2501_19105

/-! ### 1. Core Bregman Divergence Properties -/

section CoreProperties

/-- For a differentiable potential on `EuclideanSpace ℝ (Fin n)`, the Bregman divergence
equals `ψ x - ψ y - ⟪gradient ψ y, x - y⟫_ℝ`. -/
theorem bregmanDivergence_eq_inner_gradient {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hy : DifferentiableAt ℝ ψ y) :
    bregmanDivergence ψ x y = ψ x - ψ y - ⟪gradient ψ y, x - y⟫_ℝ := by
  have hgrad : HasFDerivAt ψ
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient ψ y)) y :=
    hasGradientAt_iff_hasFDerivAt.mp hy.hasGradientAt
  rw [hgrad.bregmanDivergence_eq x, InnerProductSpace.toDual_apply_apply]

/-- Nonnegativity of the Bregman divergence on a convex domain where `ψ` is convex and
differentiable. -/
theorem bregmanDivergence_nonneg_of_convexOn {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_conv : Convex ℝ U) (hψ_conv : ConvexOn ℝ U ψ)
    (hdiff : ∀ z ∈ U, DifferentiableAt ℝ ψ z) :
    ∀ x ∈ U, ∀ y ∈ U, 0 ≤ bregmanDivergence ψ x y := by
  have hderiv : ∀ z ∈ U, HasFDerivWithinAt ψ (fderiv ℝ ψ z) U z :=
    fun z hz ↦ (hdiff z hz).hasFDerivAt.hasFDerivWithinAt
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt hU_conv hderiv).mp hψ_conv
  intro x hx y hy
  rw [bregmanDivergence_def]
  linarith [htan x hx y hy]

private lemma bregmanDivergence_nonneg_of_convexOn_set {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hψ_conv : ConvexOn ℝ S ψ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ S) (hy : y ∈ S) (hdiff : DifferentiableAt ℝ ψ y) :
    0 ≤ bregmanDivergence ψ x y := by
  let g : ℝ → ℝ := fun t ↦ ψ (y + t • (x - y))
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • (x - y)) (x - y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - y)).const_add y
  have hcomp : HasDerivAt g (fderiv ℝ ψ y (x - y)) 0 := by
    have h0 : y + (0 : ℝ) • (x - y) = y := by simp
    have hfd : HasFDerivAt ψ (fderiv ℝ ψ y) (y + (0 : ℝ) • (x - y)) := by
      rw [h0]; exact hdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  have htend : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ ψ y (x - y))) := by
    simpa [slope_def_field, div_eq_inv_mul] using hcomp.tendsto_slope_zero_right
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, (g t - g 0) / t ≤ ψ x - ψ y := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have hpt : y + t • (x - y) = (1 - t) • y + t • x := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hconv := hψ_conv.2 hy hx (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
    simp only [g, zero_smul, add_zero, hpt, smul_eq_mul] at hconv ⊢
    rw [div_le_iff₀ ht.1]
    linarith
  have hlim : fderiv ℝ ψ y (x - y) ≤ ψ x - ψ y := le_of_tendsto htend hle
  rw [bregmanDivergence_def]
  linarith

/-- Nonnegativity of the Bregman divergence when `x ∈ closure U` and `y ∈ U`, assuming `ψ` is
convex on `closure U` and differentiable on `U`. -/
theorem bregmanDivergence_nonneg_of_convexOn_closure {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hψ_conv : ConvexOn ℝ (closure U) ψ) (hdiff : ∀ z ∈ U, DifferentiableAt ℝ ψ z) :
    ∀ x ∈ closure U, ∀ y ∈ U, 0 ≤ bregmanDivergence ψ x y :=
  fun _ hx y hy ↦
    bregmanDivergence_nonneg_of_convexOn_set hψ_conv hx (subset_closure hy) (hdiff y hy)

/-- Strict positivity of the Bregman divergence for distinct points in a convex domain
where `ψ` is strictly convex and differentiable. -/
theorem bregmanDivergence_pos_of_strictConvexOn {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_conv : Convex ℝ U) (hψ_strict : StrictConvexOn ℝ U ψ)
    (hdiff : ∀ z ∈ U, DifferentiableAt ℝ ψ z) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    0 < bregmanDivergence ψ x y := by
  have hderiv : ∀ z ∈ U, HasFDerivWithinAt ψ (fderiv ℝ ψ z) U z :=
    fun z hz ↦ (hdiff z hz).hasFDerivAt.hasFDerivWithinAt
  have htan := (strictConvexOn_iff_tangent_lt_of_hasFDerivWithinAt hU_conv hderiv).mp hψ_strict
  rw [bregmanDivergence_def]
  linarith [htan x hx y hy hxy]

/-- Zero characterization of the Bregman divergence under strict convexity on a convex
domain. -/
theorem bregmanDivergence_eq_zero_iff {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_conv : Convex ℝ U) (hψ_strict : StrictConvexOn ℝ U ψ)
    (hdiff : ∀ z ∈ U, DifferentiableAt ℝ ψ z) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) (hy : y ∈ U) :
    bregmanDivergence ψ x y = 0 ↔ x = y := by
  constructor
  · intro hzero
    by_contra hne
    linarith [bregmanDivergence_pos_of_strictConvexOn hU_conv hψ_strict hdiff hx hy hne]
  · rintro rfl
    exact bregmanDivergence_self ψ x

private lemma fderiv_convexComb_sub {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₁ x₂ y : EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a + b = 1) :
    fderiv ℝ ψ y (a • x₁ + b • x₂ - y) =
      a * fderiv ℝ ψ y (x₁ - y) + b * fderiv ℝ ψ y (x₂ - y) := by
  have hsub : a • x₁ + b • x₂ - y = a • (x₁ - y) + b • (x₂ - y) := by
    calc a • x₁ + b • x₂ - y
        = a • x₁ + b • x₂ - (a + b) • y := by rw [hab, one_smul]
      _ = a • (x₁ - y) + b • (x₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Convexity of the Bregman divergence in its first argument on any set where `ψ` is convex. -/
theorem convexOn_bregmanDivergence_left {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hψ_conv : ConvexOn ℝ S ψ) (y : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ S (fun x ↦ bregmanDivergence ψ x y) := by
  refine ⟨hψ_conv.1, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  simp only [bregmanDivergence_def, smul_eq_mul, fderiv_convexComb_sub hab]
  have hψ := hψ_conv.2 hx₁ hx₂ ha hb hab
  simp only [smul_eq_mul] at hψ
  have hψy : (a + b) * ψ y = ψ y := by rw [hab, one_mul]
  linarith

/-- Strict convexity of the Bregman divergence in its first argument. -/
theorem strictConvexOn_bregmanDivergence_left {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hψ_strict : StrictConvexOn ℝ U ψ) (y : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ U (fun x ↦ bregmanDivergence ψ x y) := by
  refine ⟨hψ_strict.1, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab ↦ ?_⟩
  simp only [bregmanDivergence_def, smul_eq_mul, fderiv_convexComb_sub hab]
  have hψ := hψ_strict.2 hx₁ hx₂ hne ha hb hab
  simp only [smul_eq_mul] at hψ
  have hψy : (a + b) * ψ y = ψ y := by rw [hab, one_mul]
  linarith

/-- Smoothness (`C^1`) of the Bregman divergence in its first argument. -/
theorem contDiffOn_bregmanDivergence_left {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hC1 : ContDiffOn ℝ 1 ψ U) (y : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ 1 (fun x ↦ bregmanDivergence ψ x y) U := by
  have heq : (fun x ↦ bregmanDivergence ψ x y) =
      fun x ↦ ψ x - ψ y - (fderiv ℝ ψ y) (x - y) := by
    ext x; exact bregmanDivergence_def ψ x y
  rw [heq]
  have hlin : ContDiff ℝ 1 (fun x ↦ (fderiv ℝ ψ y) (x - y)) :=
    (fderiv ℝ ψ y).contDiff.comp (contDiff_id.sub contDiff_const)
  exact (hC1.sub contDiffOn_const).sub hlin.contDiffOn

/-- Continuity of the Bregman divergence in its first argument on any set where `ψ` is
continuous. -/
theorem continuousOn_bregmanDivergence_left {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hcont : ContinuousOn ψ S) (y : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun x ↦ bregmanDivergence ψ x y) S := by
  have heq : (fun x ↦ bregmanDivergence ψ x y) =
      fun x ↦ ψ x - ψ y - (fderiv ℝ ψ y) (x - y) := by
    ext x; exact bregmanDivergence_def ψ x y
  rw [heq]
  exact (hcont.sub continuousOn_const).sub
    ((fderiv ℝ ψ y).continuous.comp (continuous_id.sub continuous_const)).continuousOn

/-- Continuity of the Bregman divergence in its second argument on an open `C^1` domain. -/
theorem continuousOn_bregmanDivergence_right {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hC1 : ContDiffOn ℝ 1 ψ U) (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun y ↦ bregmanDivergence ψ x y) U := by
  have heq : (fun y ↦ bregmanDivergence ψ x y) =
      fun y ↦ ψ x - ψ y - (fderiv ℝ ψ y) (x - y) := by
    ext y; exact bregmanDivergence_def ψ x y
  rw [heq]
  have hfd_cont : ContinuousOn (fderiv ℝ ψ) U :=
    (hC1.continuousOn_fderivWithin hU_open.uniqueDiffOn le_rfl).congr
      fun y hy ↦ (fderivWithin_of_isOpen hU_open hy).symm
  exact (continuousOn_const.sub hC1.continuousOn).sub
    (hfd_cont.clm_apply (continuousOn_const.sub continuousOn_id))

/-- Legendre-dual representation `D_ψ(x, y) = ψ(x) + ψ*(∇ψ(y)) - ⟪x, ∇ψ(y)⟫`. -/
theorem bregmanDivergence_eq_add_legendreDual {n : ℕ}
    {ψ ψ_dual : EuclideanSpace ℝ (Fin n) → ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hy : DifferentiableAt ℝ ψ y)
    (hdy : ψ_dual (gradient ψ y) = ⟪y, gradient ψ y⟫_ℝ - ψ y) :
    bregmanDivergence ψ x y = ψ x + ψ_dual (gradient ψ y) - ⟪x, gradient ψ y⟫_ℝ := by
  rw [bregmanDivergence_eq_inner_gradient hy, hdy, inner_sub_right,
    real_inner_comm (gradient ψ y) y, real_inner_comm (gradient ψ y) x]
  ring

/-- Legendre duality of Bregman divergences: `D_ψ(x, y) = D_{ψ*}(∇ψ(y), ∇ψ(x))`. -/
theorem bregmanDivergence_legendreDual_eq {n : ℕ}
    {ψ ψ_dual : EuclideanSpace ℝ (Fin n) → ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hy : DifferentiableAt ℝ ψ y)
    (hdy : ψ_dual (gradient ψ y) = ⟪y, gradient ψ y⟫_ℝ - ψ y)
    (hdx : ψ_dual (gradient ψ x) = ⟪x, gradient ψ x⟫_ℝ - ψ x)
    (hgrad : HasGradientAt ψ_dual x (gradient ψ x)) :
    bregmanDivergence ψ x y = bregmanDivergence ψ_dual (gradient ψ y) (gradient ψ x) := by
  have hfd : HasFDerivAt ψ_dual
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x) (gradient ψ x) :=
    hasGradientAt_iff_hasFDerivAt.mp hgrad
  rw [bregmanDivergence_eq_add_legendreDual hy hdy, hfd.bregmanDivergence_eq,
    InnerProductSpace.toDual_apply_apply, hdx, inner_sub_right]
  ring

end CoreProperties

/-! ### 2. Fact 1: Generalized Law of Cosines -/

section LawOfCosines

/-- Generalized Law of Cosines for Bregman divergences. -/
theorem bregmanDivergence_law_of_cosines {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {x y z : EuclideanSpace ℝ (Fin n)}
    (hy : DifferentiableAt ℝ ψ y) (hz : DifferentiableAt ℝ ψ z) :
    bregmanDivergence ψ x z =
      bregmanDivergence ψ x y + bregmanDivergence ψ y z -
        ⟪x - y, gradient ψ z - gradient ψ y⟫_ℝ := by
  rw [bregmanDivergence_eq_inner_gradient hz, bregmanDivergence_eq_inner_gradient hy,
    bregmanDivergence_eq_inner_gradient hz]
  rw [real_inner_comm (x - z) (gradient ψ z), real_inner_comm (x - y) (gradient ψ y),
    real_inner_comm (y - z) (gradient ψ z)]
  have hsplit : x - z = (x - y) + (y - z) := by abel
  rw [hsplit, inner_add_left, inner_sub_right]
  ring

end LawOfCosines

/-! ### 3. Forward Bregman Projection and Generalized Pythagorean Inequality -/

section BregmanProjection

/-- Predicate characterizing `p` as a forward Bregman projection of `z` onto `W`:
`p ∈ W` and `D_ψ(p, z) ≤ D_ψ(y, z)` for all `y ∈ W`. -/
def IsBregmanProjection {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Set (EuclideanSpace ℝ (Fin n))) (z p : EuclideanSpace ℝ (Fin n)) : Prop :=
  p ∈ W ∧ ∀ y ∈ W, bregmanDivergence ψ p z ≤ bregmanDivergence ψ y z

theorem isBregmanProjection_def {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Set (EuclideanSpace ℝ (Fin n))) (z p : EuclideanSpace ℝ (Fin n)) :
    IsBregmanProjection ψ W z p =
      (p ∈ W ∧ ∀ y ∈ W, bregmanDivergence ψ p z ≤ bregmanDivergence ψ y z) := by rfl

@[simp]
theorem isBregmanProjection_iff {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin n))} {z p : EuclideanSpace ℝ (Fin n)} :
    IsBregmanProjection ψ W z p ↔
      p ∈ W ∧ ∀ y ∈ W, bregmanDivergence ψ p z ≤ bregmanDivergence ψ y z := by rfl

private lemma differentiableAt_of_contDiffOn {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hC1 : ContDiffOn ℝ 1 ψ U) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) :
    DifferentiableAt ℝ ψ u :=
  (hC1.differentiableOn one_ne_zero u hu).differentiableAt (hU_open.mem_nhds hu)

private lemma bregmanDivergence_coercive_aux {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U S : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hUS : U ⊆ S)
    (hψ_strict : StrictConvexOn ℝ U ψ) (hψ_convS : ConvexOn ℝ S ψ)
    (hcont : ContinuousOn ψ U) (hdiff : ∀ u ∈ U, DifferentiableAt ℝ ψ u)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U) :
    ∃ r > 0, ∃ m > 0, ∀ y ∈ S, r ≤ ‖y - z‖ →
      (m / r) * ‖y - z‖ ≤ bregmanDivergence ψ y z := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, one_pos, 1, one_pos, fun y _ hy ↦ ?_⟩
    have heq : y = z := Subsingleton.elim y z
    rw [heq, sub_self, norm_zero] at hy
    linarith
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open z hz
    let r : ℝ := ε / 2
    have hr : 0 < r := half_pos hε
    have hsphere_sub : Metric.sphere z r ⊆ U := fun u hu ↦ by
      apply hball
      rw [Metric.mem_ball]; rw [Metric.mem_sphere] at hu; dsimp only [r] at hu; linarith
    have hsphere_ne : (Metric.sphere z r).Nonempty := by
      let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ (1 : ℝ)
      have he : ‖e‖ = 1 := by simp [e]
      refine ⟨z + r • e, ?_⟩
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le, he, mul_one]
    have hcont_sph : ContinuousOn (fun u ↦ bregmanDivergence ψ u z) (Metric.sphere z r) :=
      (continuousOn_bregmanDivergence_left hcont z).mono hsphere_sub
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere z r).exists_isMinOn hsphere_ne hcont_sph
    let m : ℝ := bregmanDivergence ψ u₀ z
    have hu₀_ne : u₀ ≠ z := fun heq ↦ by
      rw [Metric.mem_sphere, heq, dist_self] at hu₀_mem; linarith
    have hm : 0 < m :=
      bregmanDivergence_pos_of_strictConvexOn hU_conv hψ_strict hdiff
        (hsphere_sub hu₀_mem) hz hu₀_ne
    refine ⟨r, hr, m, hm, fun y hy hry ↦ ?_⟩
    have hyz_pos : 0 < ‖y - z‖ := lt_of_lt_of_le hr hry
    let t : ℝ := r / ‖y - z‖
    have ht_pos : 0 < t := div_pos hr hyz_pos
    have ht_le : t ≤ 1 := (div_le_one hyz_pos).mpr hry
    let u : EuclideanSpace ℝ (Fin n) := (1 - t) • z + t • y
    have hu_sph : u ∈ Metric.sphere z r := by
      rw [Metric.mem_sphere, dist_eq_norm]
      have hsub : u - z = t • (y - z) := by simp only [u, sub_smul, one_smul, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact div_mul_cancel₀ r hyz_pos.ne'
    have hconvD := convexOn_bregmanDivergence_left hψ_convS z
    have hstep := hconvD.2 (hUS hz) hy (show (0 : ℝ) ≤ 1 - t by linarith) ht_pos.le (by ring)
    simp only [smul_eq_mul, bregmanDivergence_self, mul_zero, zero_add] at hstep
    have hmt : m ≤ t * bregmanDivergence ψ y z := le_trans (hu₀_min hu_sph) hstep
    calc (m / r) * ‖y - z‖
        = m / t := by simp only [t]; field_simp [hr.ne', hyz_pos.ne']
      _ ≤ bregmanDivergence ψ y z := (div_le_iff₀ ht_pos).mpr (by linarith)

/-- Linear coercivity of `y ↦ D_ψ(y, z)` on `closure U` for strictly convex `ψ` on `U`
extending convexly to `closure U`. -/
theorem bregmanDivergence_coercive {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hψ_strict : StrictConvexOn ℝ U ψ) (hψ_conv_cl : ConvexOn ℝ (closure U) ψ)
    (hcont : ContinuousOn ψ U) (hdiff : ∀ u ∈ U, DifferentiableAt ℝ ψ u)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U) :
    ∃ r > 0, ∃ m > 0, ∀ y ∈ closure U, r ≤ ‖y - z‖ →
      (m / r) * ‖y - z‖ ≤ bregmanDivergence ψ y z :=
  bregmanDivergence_coercive_aux hU_open hU_conv subset_closure hψ_strict hψ_conv_cl hcont hdiff hz

private lemma exists_bregmanProjection_aux {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U S W : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hUS : U ⊆ S)
    (hψ_strict : StrictConvexOn ℝ U ψ) (hψ_convS : ConvexOn ℝ S ψ)
    (hcontS : ContinuousOn ψ S) (hdiff : ∀ u ∈ U, DifferentiableAt ℝ ψ u)
    (hWS : W ⊆ S) (hW_ne : W.Nonempty) (hW_closed : IsClosed W)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U) :
    ∃ p, IsBregmanProjection ψ W z p := by
  obtain ⟨w₀, hw₀⟩ := hW_ne
  obtain ⟨r, hr, m, hm, hcoerc⟩ :=
    bregmanDivergence_coercive_aux hU_open hU_conv hUS hψ_strict hψ_convS (hcontS.mono hUS) hdiff hz
  let M : ℝ := bregmanDivergence ψ w₀ z
  let R : ℝ := max r (max ‖w₀ - z‖ ((M + 1) * (r / m)))
  let K : Set (EuclideanSpace ℝ (Fin n)) := W ∩ Metric.closedBall z R
  have hK_comp : IsCompact K := (isCompact_closedBall z R).inter_left hW_closed
  have hw₀K : w₀ ∈ K := ⟨hw₀, by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_trans (le_max_left _ _) (le_max_right _ _)⟩
  have hK_cont : ContinuousOn (fun y ↦ bregmanDivergence ψ y z) K :=
    (continuousOn_bregmanDivergence_left hcontS z).mono (fun y hy ↦ hWS hy.1)
  obtain ⟨p, hpK, hp_min⟩ := hK_comp.exists_isMinOn ⟨w₀, hw₀K⟩ hK_cont
  refine ⟨p, hpK.1, fun y hy ↦ ?_⟩
  by_cases hyB : y ∈ Metric.closedBall z R
  · exact hp_min ⟨hy, hyB⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hyB
    have hr_le : r ≤ ‖y - z‖ := le_trans (le_max_left _ _) hyB.le
    have hMR : (M + 1) * (r / m) ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
    have hpm : bregmanDivergence ψ p z ≤ M := hp_min hw₀K
    have h1 : M + 1 ≤ (m / r) * R := by
      have := mul_le_mul_of_nonneg_left hMR (div_pos hm hr).le
      have hcancel : (m / r) * ((M + 1) * (r / m)) = M + 1 := by field_simp [hr.ne', hm.ne']
      linarith
    have h2 : (m / r) * R < (m / r) * ‖y - z‖ := mul_lt_mul_of_pos_left hyB (div_pos hm hr)
    have h3 : (m / r) * ‖y - z‖ ≤ bregmanDivergence ψ y z := hcoerc y (hWS hy) hr_le
    linarith

private lemma unique_bregmanProjection_in_U {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U W : Set (EuclideanSpace ℝ (Fin n))}
    (hψ_strict : StrictConvexOn ℝ U ψ) (hW_conv : Convex ℝ W)
    {z p₁ p₂ : EuclideanSpace ℝ (Fin n)}
    (hp₁U : p₁ ∈ U) (hp₂U : p₂ ∈ U)
    (hp₁ : IsBregmanProjection ψ W z p₁) (hp₂ : IsBregmanProjection ψ W z p₂) :
    p₁ = p₂ := by
  by_contra hne
  let q : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
  have hqW : q ∈ W := hW_conv hp₁.1 hp₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hstrict := (strictConvexOn_bregmanDivergence_left hψ_strict z).2 hp₁U hp₂U hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  have hle₁ : bregmanDivergence ψ p₁ z ≤ bregmanDivergence ψ p₂ z := hp₁.2 p₂ hp₂.1
  have hle₂ : bregmanDivergence ψ p₂ z ≤ bregmanDivergence ψ p₁ z := hp₂.2 p₁ hp₁.1
  have hq_ge : bregmanDivergence ψ p₁ z ≤ bregmanDivergence ψ q z := hp₁.2 q hqW
  linarith

/-- Existence and uniqueness of the forward Bregman projection onto a nonempty closed convex
subset `W ⊆ U`. -/
theorem existsUnique_bregmanProjection {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U W : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hψ_strict : StrictConvexOn ℝ U ψ) (hC1 : ContDiffOn ℝ 1 ψ U)
    (hWU : W ⊆ U) (hW_ne : W.Nonempty) (hW_closed : IsClosed W) (hW_conv : Convex ℝ W)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U) :
    ∃! p, IsBregmanProjection ψ W z p := by
  have hdiff : ∀ u ∈ U, DifferentiableAt ℝ ψ u :=
    fun u hu ↦ differentiableAt_of_contDiffOn hU_open hC1 hu
  obtain ⟨p, hp⟩ := exists_bregmanProjection_aux hU_open hU_conv Subset.rfl hψ_strict
    hψ_strict.convexOn hC1.continuousOn hdiff hWU hW_ne hW_closed hz
  exact ⟨p, hp, fun q hq ↦ unique_bregmanProjection_in_U hψ_strict hW_conv
    (hWU hq.1) (hWU hp.1) hq hp⟩

/-- Boundary steepness (essential smoothness) of `ψ` on `U`: directional difference quotients
from any boundary point `b ∈ frontier U` toward any interior point `u ∈ U` diverge to `-∞`. -/
def IsBoundarySteep {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ b ∈ frontier U, ∀ u ∈ U,
    Tendsto (fun t : ℝ ↦ (ψ ((1 - t) • b + t • u) - ψ b) / t) (𝓝[>] 0) atBot

theorem isBoundarySteep_def {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsBoundarySteep ψ U =
      (∀ b ∈ frontier U, ∀ u ∈ U,
        Tendsto (fun t : ℝ ↦ (ψ ((1 - t) • b + t • u) - ψ b) / t) (𝓝[>] 0) atBot) := by rfl

theorem isBoundarySteep_iff {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} :
    IsBoundarySteep ψ U ↔
      ∀ b ∈ frontier U, ∀ u ∈ U,
        Tendsto (fun t : ℝ ↦ (ψ ((1 - t) • b + t • u) - ψ b) / t) (𝓝[>] 0) atBot := by rfl

/-- Existence and uniqueness in `U` of the forward Bregman projection onto a closed convex
subset `W ⊆ closure U` meeting `U`, when `ψ` is boundary-steep on `U`. -/
theorem existsUnique_bregmanProjection_of_steep {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U W : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hψ_strict : StrictConvexOn ℝ U ψ) (hψ_conv_cl : ConvexOn ℝ (closure U) ψ)
    (hcont_cl : ContinuousOn ψ (closure U)) (hC1 : ContDiffOn ℝ 1 ψ U)
    (hsteep : IsBoundarySteep ψ U)
    (hW_cl : W ⊆ closure U) (hWU_ne : (W ∩ U).Nonempty)
    (hW_closed : IsClosed W) (hW_conv : Convex ℝ W)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U) :
    ∃! p, p ∈ U ∧ IsBregmanProjection ψ W z p := by
  have hdiff : ∀ u ∈ U, DifferentiableAt ℝ ψ u :=
    fun u hu ↦ differentiableAt_of_contDiffOn hU_open hC1 hu
  obtain ⟨u, huW, huU⟩ := hWU_ne
  obtain ⟨p, hp⟩ := exists_bregmanProjection_aux hU_open hU_conv subset_closure hψ_strict
    hψ_conv_cl hcont_cl hdiff hW_cl ⟨u, huW⟩ hW_closed hz
  have hpU : p ∈ U := by
    by_contra hp_notU
    have hp_fr : p ∈ frontier U := ⟨hW_cl hp.1, by rwa [hU_open.interior_eq]⟩
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (ψ ((1 - t) • p + t • u) - ψ p) / t < fderiv ℝ ψ z (u - p) :=
      (tendsto_atBot.mp (hsteep p hp_fr u huU) (fderiv ℝ ψ z (u - p) - 1)).mono
        fun t ht ↦ by linarith
    have hge : ∀ᶠ t : ℝ in 𝓝[>] 0,
        fderiv ℝ ψ z (u - p) ≤ (ψ ((1 - t) • p + t • u) - ψ p) / t := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      have hxtW : (1 - t) • p + t • u ∈ W :=
        hW_conv hp.1 huW (by linarith [ht.2]) ht.1.le (by ring)
      have hmin := hp.2 _ hxtW
      rw [bregmanDivergence_def, bregmanDivergence_def] at hmin
      have hsub : (1 - t) • p + t • u - z = (p - z) + t • (u - p) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hsub, map_add, map_smul, smul_eq_mul] at hmin
      rw [le_div_iff₀ ht.1]
      linarith
    obtain ⟨t, ht1, ht2⟩ := (hlt.and hge).exists
    linarith
  exact ⟨p, ⟨hpU, hp⟩, fun q ⟨hqU, hq⟩ ↦
    unique_bregmanProjection_in_U hψ_strict hW_conv hqU hpU hq hp⟩

private lemma hasDerivAt_bregmanDivergence_line {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {p x z : EuclideanSpace ℝ (Fin n)}
    (hp : DifferentiableAt ℝ ψ p) (hz : DifferentiableAt ℝ ψ z) :
    HasDerivAt (fun t : ℝ ↦ bregmanDivergence ψ ((1 - t) • p + t • x) z)
      ⟪gradient ψ p - gradient ψ z, x - p⟫_ℝ 0 := by
  have heq : (fun t : ℝ ↦ bregmanDivergence ψ ((1 - t) • p + t • x) z) =
      fun t : ℝ ↦ ψ (p + t • (x - p)) - ψ z - ⟪gradient ψ z, p + t • (x - p) - z⟫_ℝ := by
    ext t
    have hpt : (1 - t) • p + t • x = p + t • (x - p) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hpt, bregmanDivergence_eq_inner_gradient hz]
  rw [heq]
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • (x - p)) (x - p) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - p)).const_add p
  have h1 : HasDerivAt (fun t : ℝ ↦ ψ (p + t • (x - p))) ⟪gradient ψ p, x - p⟫_ℝ 0 := by
    have h0 : p + (0 : ℝ) • (x - p) = p := by simp
    have hfd : HasFDerivAt ψ
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient ψ p))
        (p + (0 : ℝ) • (x - p)) := by
      rw [h0]; exact hasGradientAt_iff_hasFDerivAt.mp hp.hasGradientAt
    have hcomp := hfd.comp_hasDerivAt 0 hline
    rwa [InnerProductSpace.toDual_apply_apply] at hcomp
  have h2 : HasDerivAt (fun t : ℝ ↦ ⟪gradient ψ z, p + t • (x - p) - z⟫_ℝ)
      ⟪gradient ψ z, x - p⟫_ℝ 0 := by
    have hsub : (fun t : ℝ ↦ ⟪gradient ψ z, p + t • (x - p) - z⟫_ℝ) =
        fun t : ℝ ↦ ⟪gradient ψ z, p - z⟫_ℝ + t * ⟪gradient ψ z, x - p⟫_ℝ := by
      ext t
      have : p + t • (x - p) - z = (p - z) + t • (x - p) := by abel
      rw [this, inner_add_right, inner_smul_right]
    rw [hsub]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪gradient ψ z, x - p⟫_ℝ).const_add
      ⟪gradient ψ z, p - z⟫_ℝ
  have h3 := (h1.sub_const (ψ z)).fun_sub h2
  rwa [inner_sub_left]

/-- Generalized Pythagorean Inequality for any forward Bregman projection `p ∈ U`. -/
theorem bregman_pythagorean_ineq {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U W : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hC1 : ContDiffOn ℝ 1 ψ U)
    (hW_conv : Convex ℝ W) {p z : EuclideanSpace ℝ (Fin n)}
    (hpU : p ∈ U) (hzU : z ∈ U) (hproj : IsBregmanProjection ψ W z p) :
    ∀ x ∈ W, bregmanDivergence ψ x p + bregmanDivergence ψ p z ≤ bregmanDivergence ψ x z := by
  have hp_diff : DifferentiableAt ℝ ψ p := differentiableAt_of_contDiffOn hU_open hC1 hpU
  have hz_diff : DifferentiableAt ℝ ψ z := differentiableAt_of_contDiffOn hU_open hC1 hzU
  intro x hxW
  let φ : ℝ → ℝ := fun t ↦ bregmanDivergence ψ ((1 - t) • p + t • x) z
  have hderiv : HasDerivAt φ ⟪gradient ψ p - gradient ψ z, x - p⟫_ℝ 0 :=
    hasDerivAt_bregmanDivergence_line hp_diff hz_diff
  have htend : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] 0)
      (𝓝 ⟪gradient ψ p - gradient ψ z, x - p⟫_ℝ) := by
    simpa [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (φ t - φ 0) / t := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have hmem : (1 - t) • p + t • x ∈ W :=
      hW_conv hproj.1 hxW (by linarith [ht.2]) ht.1.le (by ring)
    have h0 : φ 0 = bregmanDivergence ψ p z := by simp [φ]
    exact div_nonneg (sub_nonneg.mpr (h0 ▸ hproj.2 _ hmem)) ht.1.le
  have hinner : 0 ≤ ⟪gradient ψ p - gradient ψ z, x - p⟫_ℝ := ge_of_tendsto htend hnonneg
  have hcos := bregmanDivergence_law_of_cosines (x := x) hp_diff hz_diff
  have hcomm : ⟪x - p, gradient ψ z - gradient ψ p⟫_ℝ =
      -⟪gradient ψ p - gradient ψ z, x - p⟫_ℝ := by
    rw [real_inner_comm, ← neg_sub (gradient ψ p), inner_neg_left]
  linarith

/-- Generalized Pythagorean Inequality wrapper when `W ⊆ U`. -/
theorem bregman_pythagorean_ineq_of_subset {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U W : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hC1 : ContDiffOn ℝ 1 ψ U)
    (hWU : W ⊆ U) (hW_conv : Convex ℝ W) {p z : EuclideanSpace ℝ (Fin n)}
    (hzU : z ∈ U) (hproj : IsBregmanProjection ψ W z p) :
    ∀ x ∈ W, bregmanDivergence ψ x p + bregmanDivergence ψ p z ≤ bregmanDivergence ψ x z :=
  bregman_pythagorean_ineq hU_open hC1 hW_conv (hWU hproj.1) hzU hproj

end BregmanProjection

/-! ### 4. Expectations of Bregman Divergences -/

section ExpBregman

/-- Expected Bregman divergence `E_{X ~ P}[D_ψ(f(X), g(X))]` under a finitely supported `PMF`. -/
noncomputable def expBregman {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (f g : X → EuclideanSpace ℝ (Fin n)) : ℝ :=
  expPMF P (fun x ↦ bregmanDivergence ψ (f x) (g x))

theorem expBregman_def {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    expBregman P ψ = fun f g ↦ expPMF P (fun x ↦ bregmanDivergence ψ (f x) (g x)) := by rfl

@[simp]
theorem expBregman_apply {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (f g : X → EuclideanSpace ℝ (Fin n)) :
    expBregman P ψ f g = expPMF P (fun x ↦ bregmanDivergence ψ (f x) (g x)) := by rfl

/-- Predicate characterizing `p` as a forward expected-Bregman projection of `z` onto `W`. -/
def IsExpBregmanProjection {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Set (X → EuclideanSpace ℝ (Fin n)))
    (z p : X → EuclideanSpace ℝ (Fin n)) : Prop :=
  p ∈ W ∧ ∀ y ∈ W, expBregman P ψ p z ≤ expBregman P ψ y z

theorem isExpBregmanProjection_def {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Set (X → EuclideanSpace ℝ (Fin n)))
    (z p : X → EuclideanSpace ℝ (Fin n)) :
    IsExpBregmanProjection P ψ W z p =
      (p ∈ W ∧ ∀ y ∈ W, expBregman P ψ p z ≤ expBregman P ψ y z) := by rfl

@[simp]
theorem isExpBregmanProjection_iff {X : Type*} [Fintype X] {n : ℕ} {P : PMF X}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {W : Set (X → EuclideanSpace ℝ (Fin n))}
    {z p : X → EuclideanSpace ℝ (Fin n)} :
    IsExpBregmanProjection P ψ W z p ↔
      p ∈ W ∧ ∀ y ∈ W, expBregman P ψ p z ≤ expBregman P ψ y z := by rfl

/-- Nonnegativity of expected Bregman divergence on a convex domain. -/
theorem expBregman_nonneg {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_conv : Convex ℝ U) (hψ_conv : ConvexOn ℝ U ψ)
    (hdiff : ∀ u ∈ U, DifferentiableAt ℝ ψ u)
    {f g : X → EuclideanSpace ℝ (Fin n)} (hf : ∀ x, f x ∈ U) (hg : ∀ x, g x ∈ U) :
    0 ≤ expBregman P ψ f g := by
  rw [expBregman_apply]
  exact expPMF_nonneg P fun x ↦
    bregmanDivergence_nonneg_of_convexOn hU_conv hψ_conv hdiff (f x) (hf x) (g x) (hg x)

/-- Nonnegativity of expected Bregman divergence when `f` takes values in `closure U` and `g`
takes values in `U`. -/
theorem expBregman_nonneg_of_convexOn_closure {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hψ_conv : ConvexOn ℝ (closure U) ψ)
    (hdiff : ∀ u ∈ U, DifferentiableAt ℝ ψ u)
    {f g : X → EuclideanSpace ℝ (Fin n)} (hf : ∀ x, f x ∈ closure U) (hg : ∀ x, g x ∈ U) :
    0 ≤ expBregman P ψ f g := by
  rw [expBregman_apply]
  exact expPMF_nonneg P fun x ↦
    bregmanDivergence_nonneg_of_convexOn_closure hψ_conv hdiff
      (f x) (hf x) (g x) (hg x)

/-- Zero characterization of expected Bregman divergence under full support and strict
convexity. -/
theorem expBregman_eq_zero_iff {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    (hsupp : ∀ x : X, P x ≠ 0)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_conv : Convex ℝ U) (hψ_strict : StrictConvexOn ℝ U ψ)
    (hdiff : ∀ u ∈ U, DifferentiableAt ℝ ψ u)
    {f g : X → EuclideanSpace ℝ (Fin n)} (hf : ∀ x, f x ∈ U) (hg : ∀ x, g x ∈ U) :
    expBregman P ψ f g = 0 ↔ f = g := by
  constructor
  · intro hzero
    rw [expBregman_apply, expPMF_def] at hzero
    have hterm : ∀ x ∈ (Finset.univ : Finset X),
        0 ≤ (P x).toReal * bregmanDivergence ψ (f x) (g x) := fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg
        (bregmanDivergence_nonneg_of_convexOn hU_conv hψ_strict.convexOn hdiff
          (f x) (hf x) (g x) (hg x))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hzero
    funext x
    have hPpos : 0 < (P x).toReal := ENNReal.toReal_pos (hsupp x) (P.apply_ne_top x)
    have hDzero : bregmanDivergence ψ (f x) (g x) = 0 :=
      (mul_eq_zero.mp (hall x (Finset.mem_univ x))).resolve_left hPpos.ne'
    exact (bregmanDivergence_eq_zero_iff hU_conv hψ_strict hdiff (hf x) (hg x)).mp hDzero
  · rintro rfl
    simp [expBregman_apply]

/-- Generalized Law of Cosines for expected Bregman divergences. -/
theorem expBregman_law_of_cosines {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {f g h : X → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ x, DifferentiableAt ℝ ψ (g x)) (hh : ∀ x, DifferentiableAt ℝ ψ (h x)) :
    expBregman P ψ f h =
      expBregman P ψ f g + expBregman P ψ g h -
        expPMF P (fun x ↦ ⟪f x - g x, gradient ψ (h x) - gradient ψ (g x)⟫_ℝ) := by
  simp only [expBregman_apply]
  rw [← expPMF_add, ← expPMF_sub]
  congr 1
  ext x
  exact bregmanDivergence_law_of_cosines (hg x) (hh x)

/-- Generalized Pythagorean Inequality for expected Bregman projections. -/
theorem expBregman_pythagorean_ineq {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {W : Set (X → EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hC1 : ContDiffOn ℝ 1 ψ U)
    (hW_conv : Convex ℝ W) {p z : X → EuclideanSpace ℝ (Fin n)}
    (hpU : ∀ x, p x ∈ U) (hzU : ∀ x, z x ∈ U)
    (hproj : IsExpBregmanProjection P ψ W z p) :
    ∀ f ∈ W, expBregman P ψ f p + expBregman P ψ p z ≤ expBregman P ψ f z := by
  have hp_diff : ∀ x, DifferentiableAt ℝ ψ (p x) :=
    fun x ↦ differentiableAt_of_contDiffOn hU_open hC1 (hpU x)
  have hz_diff : ∀ x, DifferentiableAt ℝ ψ (z x) :=
    fun x ↦ differentiableAt_of_contDiffOn hU_open hC1 (hzU x)
  intro f hfW
  let Φ : ℝ → ℝ := fun t ↦ expBregman P ψ ((1 - t) • p + t • f) z
  have hderiv : HasDerivAt Φ
      (expPMF P (fun x ↦ ⟪gradient ψ (p x) - gradient ψ (z x), f x - p x⟫_ℝ)) 0 := by
    have hΦ : Φ = fun t ↦ ∑ x : X, (P x).toReal *
        bregmanDivergence ψ ((1 - t) • p x + t • f x) (z x) := by
      ext t; simp [Φ, expBregman_apply, expPMF_def]
    rw [hΦ, expPMF_def]
    exact HasDerivAt.fun_sum fun x _ ↦
      (hasDerivAt_bregmanDivergence_line (hp_diff x) (hz_diff x)).const_mul (P x).toReal
  have htend : Tendsto (fun t : ℝ ↦ (Φ t - Φ 0) / t) (𝓝[>] 0)
      (𝓝 (expPMF P (fun x ↦ ⟪gradient ψ (p x) - gradient ψ (z x), f x - p x⟫_ℝ))) := by
    simpa [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (Φ t - Φ 0) / t := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have hmem : (1 - t) • p + t • f ∈ W :=
      hW_conv hproj.1 hfW (by linarith [ht.2]) ht.1.le (by ring)
    have h0 : Φ 0 = expBregman P ψ p z := by simp [Φ]
    exact div_nonneg (sub_nonneg.mpr (h0 ▸ hproj.2 _ hmem)) ht.1.le
  have hinner : 0 ≤ expPMF P (fun x ↦ ⟪gradient ψ (p x) - gradient ψ (z x), f x - p x⟫_ℝ) :=
    ge_of_tendsto htend hnonneg
  have hcos := expBregman_law_of_cosines P (f := f) hp_diff hz_diff
  have hneg : expPMF P (fun x ↦ ⟪f x - p x, gradient ψ (z x) - gradient ψ (p x)⟫_ℝ) =
      -expPMF P (fun x ↦ ⟪gradient ψ (p x) - gradient ψ (z x), f x - p x⟫_ℝ) := by
    have : (fun x ↦ ⟪f x - p x, gradient ψ (z x) - gradient ψ (p x)⟫_ℝ) =
        fun x ↦ (-1 : ℝ) * ⟪gradient ψ (p x) - gradient ψ (z x), f x - p x⟫_ℝ := by
      ext x
      rw [real_inner_comm, ← neg_sub (gradient ψ (p x)), inner_neg_left]
      ring
    rw [this, expPMF_mul_left]
    ring
  linarith

private lemma continuousOn_sum {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} {f : ι → α → ℝ} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `expBregman P ψ · g` on `{f | ∀ x, f x ∈ closure U}` when `ψ` is continuous
on `closure U`. -/
theorem continuousOn_expBregman_left {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hcont : ContinuousOn ψ (closure U)) (g : X → EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun f ↦ expBregman P ψ f g) {f | ∀ x, f x ∈ closure U} := by
  have heq : (fun f ↦ expBregman P ψ f g) =
      fun f ↦ ∑ x : X, (P x).toReal * bregmanDivergence ψ (f x) (g x) := by
    ext f; simp [expBregman_apply, expPMF_def]
  rw [heq]
  refine continuousOn_sum fun x _ ↦ continuousOn_const.mul ?_
  exact (continuousOn_bregmanDivergence_left hcont (g x)).comp (continuous_apply x).continuousOn
    (fun f hf ↦ hf x)

/-- Continuity of `expBregman P ψ f ·` on `{g | ∀ x, g x ∈ U}` when `ψ` is `C^1` on open `U`. -/
theorem continuousOn_expBregman_right {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hC1 : ContDiffOn ℝ 1 ψ U) (f : X → EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun g ↦ expBregman P ψ f g) {g | ∀ x, g x ∈ U} := by
  have heq : (fun g ↦ expBregman P ψ f g) =
      fun g ↦ ∑ x : X, (P x).toReal * bregmanDivergence ψ (f x) (g x) := by
    ext g; simp [expBregman_apply, expPMF_def]
  rw [heq]
  refine continuousOn_sum fun x _ ↦ continuousOn_const.mul ?_
  exact (continuousOn_bregmanDivergence_right hU_open hC1 (f x)).comp
    (continuous_apply x).continuousOn (fun g hg ↦ hg x)

private lemma exists_expBregmanProjection_aux {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    (hsupp : ∀ x : X, P x ≠ 0)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U S : Set (EuclideanSpace ℝ (Fin n))}
    {W : Set (X → EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hUS : U ⊆ S)
    (hψ_strict : StrictConvexOn ℝ U ψ) (hψ_convS : ConvexOn ℝ S ψ)
    (hcontS : ContinuousOn ψ S) (hdiff : ∀ u ∈ U, DifferentiableAt ℝ ψ u)
    (hWS : W ⊆ {f | ∀ x, f x ∈ S}) (hW_ne : W.Nonempty) (hW_closed : IsClosed W)
    {z : X → EuclideanSpace ℝ (Fin n)} (hz : ∀ x, z x ∈ U) :
    ∃ p, IsExpBregmanProjection P ψ W z p := by
  have : Nonempty X := P.isProbDist_toProbDist.nonempty
  obtain ⟨pmin, hpmin_pos, hpmin_le⟩ := exists_min_pmf_weight P hsupp
  obtain ⟨w₀, hw₀⟩ := hW_ne
  have hcoerc_pt : ∀ x : X, ∃ r > 0, ∃ m > 0, ∀ y ∈ S, r ≤ ‖y - z x‖ →
      (m / r) * ‖y - z x‖ ≤ bregmanDivergence ψ y (z x) := fun x ↦
    bregmanDivergence_coercive_aux hU_open hU_conv hUS hψ_strict hψ_convS (hcontS.mono hUS) hdiff
      (hz x)
  choose rx hrx mx hmx hcoerc using hcoerc_pt
  let r₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty rx
  have hr₀_ge : ∀ x : X, rx x ≤ r₀ := fun x ↦ Finset.le_sup' rx (Finset.mem_univ x)
  obtain ⟨x_min, _, hx_min⟩ := Finset.exists_min_image Finset.univ (fun x : X ↦ mx x / rx x)
    Finset.univ_nonempty
  let c₀ : ℝ := mx x_min / rx x_min
  have hc₀_pos : 0 < c₀ := div_pos (hmx x_min) (hrx x_min)
  have hc₀_le : ∀ x : X, c₀ ≤ mx x / rx x := fun x ↦ hx_min x (Finset.mem_univ x)
  let M : ℝ := expBregman P ψ w₀ z
  let R : ℝ := max r₀ (max ‖w₀ - z‖ ((M + 1) / (pmin * c₀)))
  let K : Set (X → EuclideanSpace ℝ (Fin n)) := W ∩ Metric.closedBall z R
  have hK_comp : IsCompact K := (isCompact_closedBall z R).inter_left hW_closed
  have hw₀K : w₀ ∈ K := ⟨hw₀, by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_trans (le_max_left _ _) (le_max_right _ _)⟩
  have hK_cont : ContinuousOn (fun f ↦ expBregman P ψ f z) K := by
    have heq : (fun f ↦ expBregman P ψ f z) =
        fun f ↦ ∑ x : X, (P x).toReal * bregmanDivergence ψ (f x) (z x) := by
      ext f; simp [expBregman_apply, expPMF_def]
    rw [heq]
    refine continuousOn_sum fun x _ ↦ continuousOn_const.mul ?_
    exact (continuousOn_bregmanDivergence_left hcontS (z x)).comp
      (continuous_apply x).continuousOn (fun f hf ↦ hWS hf.1 x)
  obtain ⟨p, hpK, hp_min⟩ := hK_comp.exists_isMinOn ⟨w₀, hw₀K⟩ hK_cont
  refine ⟨p, hpK.1, fun f hfW ↦ ?_⟩
  by_cases hfB : f ∈ Metric.closedBall z R
  · exact hp_min ⟨hfW, hfB⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hfB
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ (fun x : X ↦ ‖f x - z x‖)
      Finset.univ_nonempty
    have hnorm_eq : ‖f - z‖ ≤ ‖f x₀ - z x₀‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      exact fun x ↦ hx₀ x (Finset.mem_univ x)
    have hrx₀ : rx x₀ ≤ ‖f x₀ - z x₀‖ :=
      le_trans (hr₀_ge x₀) (le_trans (le_max_left _ _) (le_trans hfB.le hnorm_eq))
    have hsingle : (P x₀).toReal * bregmanDivergence ψ (f x₀) (z x₀) ≤ expBregman P ψ f z := by
      rw [expBregman_apply, expPMF_def]
      refine Finset.single_le_sum (f := fun x ↦ (P x).toReal * bregmanDivergence ψ (f x) (z x))
        (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_) (Finset.mem_univ x₀)
      exact bregmanDivergence_nonneg_of_convexOn_set hψ_convS (hWS hfW x) (hUS (hz x))
        (hdiff (z x) (hz x))
    have hcoerc_x₀ : c₀ * ‖f - z‖ ≤ bregmanDivergence ψ (f x₀) (z x₀) :=
      le_trans (mul_le_mul (hc₀_le x₀) hnorm_eq (norm_nonneg _) (div_pos (hmx x₀) (hrx x₀)).le)
        (hcoerc x₀ (f x₀) (hWS hfW x₀) hrx₀)
    have hmul : pmin * c₀ * ‖f - z‖ ≤ expBregman P ψ f z := by
      calc pmin * c₀ * ‖f - z‖
          = pmin * (c₀ * ‖f - z‖) := by ring
        _ ≤ (P x₀).toReal * bregmanDivergence ψ (f x₀) (z x₀) :=
            mul_le_mul (hpmin_le x₀) hcoerc_x₀ (mul_nonneg hc₀_pos.le (norm_nonneg _))
              ENNReal.toReal_nonneg
        _ ≤ expBregman P ψ f z := hsingle
    have hpM : expBregman P ψ p z ≤ M := hp_min hw₀K
    have hpc_pos : 0 < pmin * c₀ := mul_pos hpmin_pos hc₀_pos
    have hM1 : M + 1 ≤ pmin * c₀ * R := by
      have := mul_le_mul_of_nonneg_left
        (le_trans (le_max_right _ _) (le_max_right _ _) : (M + 1) / (pmin * c₀) ≤ R) hpc_pos.le
      rwa [mul_div_cancel₀ _ hpc_pos.ne'] at this
    have hlt : pmin * c₀ * R < pmin * c₀ * ‖f - z‖ := mul_lt_mul_of_pos_left hfB hpc_pos
    linarith

private lemma unique_expBregmanProjection_in_U {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    (hsupp : ∀ x : X, P x ≠ 0)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {W : Set (X → EuclideanSpace ℝ (Fin n))}
    (hψ_strict : StrictConvexOn ℝ U ψ) (hW_conv : Convex ℝ W)
    {z p₁ p₂ : X → EuclideanSpace ℝ (Fin n)}
    (hp₁U : ∀ x, p₁ x ∈ U) (hp₂U : ∀ x, p₂ x ∈ U)
    (hp₁ : IsExpBregmanProjection P ψ W z p₁) (hp₂ : IsExpBregmanProjection P ψ W z p₂) :
    p₁ = p₂ := by
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
  let q : X → EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
  have hqW : q ∈ W := hW_conv hp₁.1 hp₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hle_all : ∀ x ∈ (Finset.univ : Finset X),
      (P x).toReal * bregmanDivergence ψ (q x) (z x) ≤
        (P x).toReal * ((1 / 2 : ℝ) * bregmanDivergence ψ (p₁ x) (z x) +
          (1 / 2 : ℝ) * bregmanDivergence ψ (p₂ x) (z x)) := by
    intro x _
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hconv := (convexOn_bregmanDivergence_left hψ_strict.convexOn (z x)).2
      (hp₁U x) (hp₂U x) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
    simpa [q, smul_eq_mul] using hconv
  have hlt_x₀ : (P x₀).toReal * bregmanDivergence ψ (q x₀) (z x₀) <
      (P x₀).toReal * ((1 / 2 : ℝ) * bregmanDivergence ψ (p₁ x₀) (z x₀) +
        (1 / 2 : ℝ) * bregmanDivergence ψ (p₂ x₀) (z x₀)) := by
    refine mul_lt_mul_of_pos_left ?_ (ENNReal.toReal_pos (hsupp x₀) (P.apply_ne_top x₀))
    have hstrict := (strictConvexOn_bregmanDivergence_left hψ_strict (z x₀)).2
      (hp₁U x₀) (hp₂U x₀) hx₀ (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    simpa [q, smul_eq_mul] using hstrict
  have hsum_lt : expBregman P ψ q z <
      (1 / 2 : ℝ) * expBregman P ψ p₁ z + (1 / 2 : ℝ) * expBregman P ψ p₂ z := by
    have h := Finset.sum_lt_sum hle_all ⟨x₀, Finset.mem_univ x₀, hlt_x₀⟩
    have hrhs : ∑ x : X, (P x).toReal * ((1 / 2 : ℝ) * bregmanDivergence ψ (p₁ x) (z x) +
        (1 / 2 : ℝ) * bregmanDivergence ψ (p₂ x) (z x)) =
        (1 / 2 : ℝ) * expBregman P ψ p₁ z + (1 / 2 : ℝ) * expBregman P ψ p₂ z := by
      simp only [expBregman_apply, expPMF_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ by ring
    rwa [hrhs, ← expPMF_def, ← expBregman_apply] at h
  have hq_ge : expBregman P ψ p₁ z ≤ expBregman P ψ q z := hp₁.2 q hqW
  have hle₁ : expBregman P ψ p₁ z ≤ expBregman P ψ p₂ z := hp₁.2 p₂ hp₂.1
  have hle₂ : expBregman P ψ p₂ z ≤ expBregman P ψ p₁ z := hp₂.2 p₁ hp₁.1
  linarith

/-- Existence and uniqueness of the forward expected-Bregman projection onto a nonempty closed
convex subset `W ⊆ {f | ∀ x, f x ∈ U}` under full support. -/
theorem existsUnique_expBregmanProjection {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    (hsupp : ∀ x : X, P x ≠ 0)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {W : Set (X → EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hψ_strict : StrictConvexOn ℝ U ψ) (hC1 : ContDiffOn ℝ 1 ψ U)
    (hWU : W ⊆ {f | ∀ x, f x ∈ U}) (hW_ne : W.Nonempty)
    (hW_closed : IsClosed W) (hW_conv : Convex ℝ W)
    {z : X → EuclideanSpace ℝ (Fin n)} (hz : ∀ x, z x ∈ U) :
    ∃! p, IsExpBregmanProjection P ψ W z p := by
  have hdiff : ∀ u ∈ U, DifferentiableAt ℝ ψ u :=
    fun u hu ↦ differentiableAt_of_contDiffOn hU_open hC1 hu
  obtain ⟨p, hp⟩ := exists_expBregmanProjection_aux P hsupp hU_open hU_conv Subset.rfl hψ_strict
    hψ_strict.convexOn hC1.continuousOn hdiff hWU hW_ne hW_closed hz
  exact ⟨p, hp, fun q hq ↦ unique_expBregmanProjection_in_U P hsupp hψ_strict hW_conv
    (hWU hq.1) (hWU hp.1) hq hp⟩

/-- Existence and uniqueness in `{f | ∀ x, f x ∈ U}` of the forward expected-Bregman projection
onto a closed convex subset `W ⊆ {f | ∀ x, f x ∈ closure U}` meeting `{f | ∀ x, f x ∈ U}`,
when `ψ` is boundary-steep on `U`. -/
theorem existsUnique_expBregmanProjection_of_steep {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    (hsupp : ∀ x : X, P x ≠ 0)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {W : Set (X → EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hψ_strict : StrictConvexOn ℝ U ψ) (hψ_conv_cl : ConvexOn ℝ (closure U) ψ)
    (hcont_cl : ContinuousOn ψ (closure U)) (hC1 : ContDiffOn ℝ 1 ψ U)
    (hsteep : IsBoundarySteep ψ U)
    (hW_cl : W ⊆ {f | ∀ x, f x ∈ closure U})
    (hWU_ne : (W ∩ {f | ∀ x, f x ∈ U}).Nonempty)
    (hW_closed : IsClosed W) (hW_conv : Convex ℝ W)
    {z : X → EuclideanSpace ℝ (Fin n)} (hz : ∀ x, z x ∈ U) :
    ∃! p, (∀ x, p x ∈ U) ∧ IsExpBregmanProjection P ψ W z p := by
  have hdiff : ∀ u ∈ U, DifferentiableAt ℝ ψ u :=
    fun u hu ↦ differentiableAt_of_contDiffOn hU_open hC1 hu
  obtain ⟨u, huW, huU⟩ := hWU_ne
  obtain ⟨p, hp⟩ := exists_expBregmanProjection_aux P hsupp hU_open hU_conv subset_closure
    hψ_strict hψ_conv_cl hcont_cl hdiff hW_cl ⟨u, huW⟩ hW_closed hz
  have hpU : ∀ x, p x ∈ U := by
    classical
    intro x₀
    by_contra hp_notU
    have hp_fr : p x₀ ∈ frontier U := ⟨hW_cl hp.1 x₀, by rwa [hU_open.interior_eq]⟩
    have hPx₀_pos : 0 < (P x₀).toReal := ENNReal.toReal_pos (hsupp x₀) (P.apply_ne_top x₀)
    let C : ℝ := ∑ x ∈ Finset.univ.erase x₀,
        (P x).toReal * (ψ (u x) - ψ (p x) - fderiv ℝ ψ (z x) (u x - p x))
    let B : ℝ := fderiv ℝ ψ (z x₀) (u x₀ - p x₀) - C / (P x₀).toReal
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (ψ ((1 - t) • p x₀ + t • u x₀) - ψ (p x₀)) / t < B :=
      (tendsto_atBot.mp (hsteep (p x₀) hp_fr (u x₀) (huU x₀)) (B - 1)).mono fun t ht ↦ by linarith
    have hge : ∀ᶠ t : ℝ in 𝓝[>] 0,
        B ≤ (ψ ((1 - t) • p x₀ + t • u x₀) - ψ (p x₀)) / t := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      have hftW : (1 - t) • p + t • u ∈ W :=
        hW_conv hp.1 huW (by linarith [ht.2]) ht.1.le (by ring)
      have hdiff_nonneg : 0 ≤ (expBregman P ψ ((1 - t) • p + t • u) z -
          expBregman P ψ p z) / t :=
        div_nonneg (sub_nonneg.mpr (hp.2 _ hftW)) ht.1.le
      have hterm_eq : ∀ x : X,
          (bregmanDivergence ψ ((1 - t) • p x + t • u x) (z x) -
            bregmanDivergence ψ (p x) (z x)) / t =
            (ψ ((1 - t) • p x + t • u x) - ψ (p x)) / t -
              fderiv ℝ ψ (z x) (u x - p x) := by
        intro x
        rw [bregmanDivergence_def, bregmanDivergence_def]
        have hsub : (1 - t) • p x + t • u x - z x = (p x - z x) + t • (u x - p x) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [hsub, map_add, map_smul, smul_eq_mul]
        field_simp [ht.1.ne']
        ring
      have hsum_eq : (expBregman P ψ ((1 - t) • p + t • u) z - expBregman P ψ p z) / t =
          ∑ x : X, (P x).toReal * ((ψ ((1 - t) • p x + t • u x) - ψ (p x)) / t -
            fderiv ℝ ψ (z x) (u x - p x)) := by
        simp only [expBregman_apply, expPMF_def, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← mul_sub, mul_div_assoc, ← hterm_eq x]
        rfl
      rw [hsum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)] at hdiff_nonneg
      have hother_le : ∑ x ∈ Finset.univ.erase x₀, (P x).toReal *
          ((ψ ((1 - t) • p x + t • u x) - ψ (p x)) / t -
            fderiv ℝ ψ (z x) (u x - p x)) ≤ C := by
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hconv := hψ_conv_cl.2 (hW_cl hp.1 x) (subset_closure (huU x))
          (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
        simp only [smul_eq_mul] at hconv
        have hquot : (ψ ((1 - t) • p x + t • u x) - ψ (p x)) / t ≤ ψ (u x) - ψ (p x) := by
          rw [div_le_iff₀ ht.1]; linarith
        linarith
      have h1 : -C ≤ (P x₀).toReal * ((ψ ((1 - t) • p x₀ + t • u x₀) - ψ (p x₀)) / t -
          fderiv ℝ ψ (z x₀) (u x₀ - p x₀)) := by linarith
      have h2 : (-C) / (P x₀).toReal ≤ (ψ ((1 - t) • p x₀ + t • u x₀) - ψ (p x₀)) / t -
          fderiv ℝ ψ (z x₀) (u x₀ - p x₀) := (div_le_iff₀' hPx₀_pos).mpr h1
      rw [neg_div] at h2
      simp only [B]
      linarith
    obtain ⟨t, ht1, ht2⟩ := (hlt.and hge).exists
    linarith
  exact ⟨p, ⟨hpU, hp⟩, fun q ⟨hqU, hq⟩ ↦
    unique_expBregmanProjection_in_U P hsupp hψ_strict hW_conv hqU hpU hq hp⟩

/-- Weighted $L^2(P_X)$ inner product $\mathbb{E}_{X \sim P}[\langle f(X), g(X) \rangle]$ on
functions $\mathcal{X} \to \mathbb{R}^n$ (`preliminaries.tex:78-81`). -/
noncomputable def expPMFInner {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    (f g : X → EuclideanSpace ℝ (Fin n)) : ℝ :=
  expPMF P (fun x ↦ ⟪f x, g x⟫_ℝ)

theorem expPMFInner_def {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    (f g : X → EuclideanSpace ℝ (Fin n)) :
    expPMFInner P f g = expPMF P (fun x ↦ ⟪f x, g x⟫_ℝ) := by rfl

/-- Weighted $L^2(P_X)$ distance $\sqrt{\mathbb{E}_{X \sim P}[\|f(X) - g(X)\|_2^2]}$
(`preliminaries.tex:81`). -/
noncomputable def expPMFL2Dist {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    (f g : X → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (expPMF P (fun x ↦ ‖f x - g x‖ ^ 2))

theorem expPMFL2Dist_def {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    (f g : X → EuclideanSpace ℝ (Fin n)) :
    expPMFL2Dist P f g = Real.sqrt (expPMF P (fun x ↦ ‖f x - g x‖ ^ 2)) := by rfl

theorem expPMFL2Dist_sq_eq_expPMFInner {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    (f g : X → EuclideanSpace ℝ (Fin n)) :
    (expPMFL2Dist P f g) ^ 2 = expPMFInner P (f - g) (f - g) := by
  rw [expPMFL2Dist_def, Real.sq_sqrt (expPMF_nonneg P fun x ↦ sq_nonneg _), expPMFInner_def]
  congr 1
  ext x
  exact (real_inner_self_eq_norm_sq (f x - g x)).symm

/-- Convexity of the expected functional $\Psi[u] = \mathbb{E}_X[\psi(u(X))]$ when `ψ` is
convex on `S`. -/
theorem convexOn_expPMF_comp {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hψ_conv : ConvexOn ℝ S ψ) :
    ConvexOn ℝ {u : X → EuclideanSpace ℝ (Fin n) | ∀ x, u x ∈ S}
      (fun u ↦ expPMF P (fun x ↦ ψ (u x))) := by
  refine ⟨fun u hu v hv a b ha hb hab x ↦ hψ_conv.1 (hu x) (hv x) ha hb hab, ?_⟩
  intro u hu v hv a b ha hb hab
  simp only [expPMF_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hle := hψ_conv.2 (hu x) (hv x) ha hb hab
  simp only [smul_eq_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (ENNReal.toReal_nonneg (a := P x))
  have hrhs : (P x).toReal * (a * ψ (u x) + b * ψ (v x)) =
      a * ((P x).toReal * ψ (u x)) + b * ((P x).toReal * ψ (v x)) := by ring
  have hpt : (a • u + b • v) x = a • u x + b • v x := rfl
  rw [hpt]
  linarith

/-- Strict convexity of the expected functional $\Psi[u] = \mathbb{E}_X[\psi(u(X))]$ under full
support `∀ x, P x ≠ 0` when `ψ` is strictly convex on `U`. -/
theorem strictConvexOn_expPMF_comp {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    (hsupp : ∀ x : X, P x ≠ 0)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hψ_strict : StrictConvexOn ℝ U ψ) :
    StrictConvexOn ℝ {u : X → EuclideanSpace ℝ (Fin n) | ∀ x, u x ∈ U}
      (fun u ↦ expPMF P (fun x ↦ ψ (u x))) := by
  refine ⟨fun u hu v hv a b ha hb hab x ↦ hψ_strict.1 (hu x) (hv x) ha hb hab, ?_⟩
  intro u hu v hv huv a b ha hb hab
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp huv
  simp only [expPMF_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
  · have hle := hψ_strict.convexOn.2 (hu x) (hv x) ha.le hb.le hab
    simp only [smul_eq_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (ENNReal.toReal_nonneg (a := P x))
    have hrhs : (P x).toReal * (a * ψ (u x) + b * ψ (v x)) =
        a * ((P x).toReal * ψ (u x)) + b * ((P x).toReal * ψ (v x)) := by ring
    have hpt : (a • u + b • v) x = a • u x + b • v x := rfl
    rw [hpt]
    linarith
  · have hlt := hψ_strict.2 (hu x₀) (hv x₀) hx₀ ha hb hab
    simp only [smul_eq_mul] at hlt
    have hpos : 0 < (P x₀).toReal := ENNReal.toReal_pos (hsupp x₀) (P.apply_ne_top x₀)
    have hmul := mul_lt_mul_of_pos_left hlt hpos
    have hrhs : (P x₀).toReal * (a * ψ (u x₀) + b * ψ (v x₀)) =
        a * ((P x₀).toReal * ψ (u x₀)) + b * ((P x₀).toReal * ψ (v x₀)) := by ring
    have hpt : (a • u + b • v) x₀ = a • u x₀ + b • v x₀ := rfl
    rw [hpt]
    linarith

/-- Fréchet derivative of the expected potential functional
$\Psi[u] = \mathbb{E}_{X \sim P}[\psi(u(X))]$ (`sec:exp_bregman`, `arxiv/preliminaries.tex:81`).
-/
theorem hasFDerivAt_expPMF_comp {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {g : X → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ x, DifferentiableAt ℝ ψ (g x)) :
    HasFDerivAt (fun u : X → EuclideanSpace ℝ (Fin n) ↦ expPMF P (fun x ↦ ψ (u x)))
      (∑ x : X, (P x).toReal •
        ((fderiv ℝ ψ (g x)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ EuclideanSpace ℝ (Fin n)) x)))
      g := by
  have hterm : ∀ x : X,
      HasFDerivAt (fun u : X → EuclideanSpace ℝ (Fin n) ↦ (P x).toReal * ψ (u x))
        ((P x).toReal •
          ((fderiv ℝ ψ (g x)).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ EuclideanSpace ℝ (Fin n)) x)))
        g := fun x ↦ by
    have hproj :
        HasFDerivAt (fun u : X → EuclideanSpace ℝ (Fin n) ↦ u x)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ EuclideanSpace ℝ (Fin n)) x)
          g :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ EuclideanSpace ℝ (Fin n)) x).hasFDerivAt
    exact ((hg x).hasFDerivAt.comp g hproj).const_mul (P x).toReal
  have hsum :
      HasFDerivAt (fun u : X → EuclideanSpace ℝ (Fin n) ↦ ∑ x : X, (P x).toReal * ψ (u x))
        (∑ x : X, (P x).toReal •
          ((fderiv ℝ ψ (g x)).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ EuclideanSpace ℝ (Fin n)) x)))
        g :=
    HasFDerivAt.fun_sum fun x _ ↦ hterm x
  simpa only [expPMF_def] using hsum

/-- Dual-map identity for $\Psi[u] = \mathbb{E}[\psi(u(X))]$: under the weighted $L^2(P_X)$ inner
product, the directional derivative at `g` is given by `g* = ∇ψ ∘ g` (`sec:exp_bregman`). -/
theorem expPMF_inner_gradient_eq {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {g : X → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ x, DifferentiableAt ℝ ψ (g x)) (v : X → EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun u : X → EuclideanSpace ℝ (Fin n) ↦ expPMF P (fun x ↦ ψ (u x))) g v =
      expPMFInner P (fun x ↦ gradient ψ (g x)) v := by
  rw [(hasFDerivAt_expPMF_comp P hg).fderiv, expPMFInner_def, expPMF_def]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hgrad := hasGradientAt_iff_hasFDerivAt.mp (hg x).hasGradientAt
  rw [hgrad.fderiv, InnerProductSpace.toDual_apply_apply]

/-- Legendre dual identity for the expected functional $\Psi$:
$\Psi^*[g^*] = \langle g, g^* \rangle_{L^2(P)} - \Psi[g] = \mathbb{E}[\psi^*(g^*(X))]$
(`sec:exp_bregman`). -/
theorem expPMF_legendreDual_eq {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    {ψ ψ_dual : EuclideanSpace ℝ (Fin n) → ℝ} {g : X → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ x, DifferentiableAt ℝ ψ (g x))
    (hdual : ∀ x, ψ_dual (gradient ψ (g x)) = ⟪g x, gradient ψ (g x)⟫_ℝ - ψ (g x)) :
    fderiv ℝ (fun u : X → EuclideanSpace ℝ (Fin n) ↦ expPMF P (fun x ↦ ψ (u x))) g g -
        expPMF P (fun x ↦ ψ (g x)) =
      expPMF P (fun x ↦ ψ_dual ((gradient ψ ∘ g) x)) := by
  rw [expPMF_inner_gradient_eq P hg g, expPMFInner_def, ← expPMF_sub]
  congr 1
  ext x
  rw [Function.comp_apply, hdual x, real_inner_comm]

/-- Functional Bregman divergence identity
$D_\Psi(f, g) = \mathbb{E}_{X \sim P}[D_\psi(f(X), g(X))]$
(`sec:exp_bregman`, `arxiv/preliminaries.tex:81`). -/
theorem bregmanDivergence_expPMF_eq_expBregman {X : Type*} [Fintype X] {n : ℕ} (P : PMF X)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {f g : X → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ x, DifferentiableAt ℝ ψ (g x)) :
    bregmanDivergence
        (fun u : X → EuclideanSpace ℝ (Fin n) ↦ expPMF P (fun x ↦ ψ (u x))) f g =
      expBregman P ψ f g := by
  rw [bregmanDivergence_def, expPMF_inner_gradient_eq P hg (f - g), expPMFInner_def,
    expBregman_apply, ← expPMF_sub, ← expPMF_sub]
  congr 1
  ext x
  rw [bregmanDivergence_eq_inner_gradient (hg x), Pi.sub_apply]

end ExpBregman

/-! ### 5. Univariate Bregman Divergence Examples -/

section TableOneExamples

/-- Evaluation of `bregmanDivergence` on `ℝ` from a scalar derivative `HasDerivAt`. -/
theorem bregmanDivergence_real_eq {f : ℝ → ℝ} {f' : ℝ} {x y : ℝ}
    (hf : HasDerivAt f f' y) :
    bregmanDivergence f x y = f x - f y - f' * (x - y) := by
  rw [hf.hasFDerivAt.bregmanDivergence_eq x]
  simp [mul_comm]

/-! #### L2 Loss -/

/-- Derivative of the L2 generator `ψ(x) = (1/2) x^2`. -/
theorem l2_deriv (x : ℝ) :
    deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x = x := by
  have h : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x x := by
    refine ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    ring
  exact h.deriv

/-- Bregman divergence of the L2 generator `ψ(x) = (1/2) x^2`. -/
theorem l2_bregmanDivergence (x y : ℝ) :
    bregmanDivergence (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x y = (1 / 2 : ℝ) * (x - y) ^ 2 := by
  have h : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) y y := by
    refine ((hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    ring
  rw [bregmanDivergence_real_eq h]
  ring

/-- Legendre dual identity for the L2 generator. -/
theorem l2_legendreDual (x : ℝ) :
    x * x - (1 / 2 : ℝ) * x ^ 2 = (1 / 2 : ℝ) * x ^ 2 := by
  ring

/-! #### Binary KL Divergence -/

private lemma hasDerivAt_binNegEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun t ↦ -Real.binEntropy t) (logit p) p := by
  have h1p : 0 < 1 - p := by linarith
  have h := (Real.hasDerivAt_binEntropy hp0.ne' hp1.ne).fun_neg
  have hval : -(Real.log (1 - p) - Real.log p) = logit p := by
    rw [logit_def, Real.log_div hp0.ne' h1p.ne']
    ring
  rwa [hval] at h

/-- Dual map of binary negative entropy `-H(p)` is the logit function `σ⁻¹(p)`. -/
theorem binNegEntropy_deriv_eq_logit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    deriv (fun t ↦ -Real.binEntropy t) p = logit p :=
  (hasDerivAt_binNegEntropy hp0 hp1).deriv

/-- Bregman divergence of binary negative entropy `-H(p)` is the binary KL divergence. -/
theorem binNegEntropy_bregmanDivergence_eq_binaryKLDiv {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    bregmanDivergence (fun t ↦ -Real.binEntropy t) p q = InformationTheory.binaryKLDiv p q := by
  rw [bregmanDivergence_real_eq (hasDerivAt_binNegEntropy hq0 hq1), binEntropy_eq_neg_add,
    binEntropy_eq_neg_add, logit_def, InformationTheory.binaryKLDiv_def]
  have h1p : (1 - p : ℝ) ≠ 0 := by linarith
  have h1q : (1 - q : ℝ) ≠ 0 := by linarith
  rw [Real.log_div hq0.ne' h1q, Real.log_div hp0.ne' hq0.ne', Real.log_div h1p h1q]
  ring

/-- Legendre dual of binary negative entropy `-H(p)` is `log(1 + exp(logit p))`. -/
theorem binNegEntropy_legendreDual {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * logit p - (-Real.binEntropy p) = Real.log (1 + Real.exp (logit p)) := by
  have h1p : 0 < 1 - p := by linarith
  rw [binEntropy_eq_neg_add, logit_def, Real.exp_log (div_pos hp0 h1p),
    Real.log_div hp0.ne' h1p.ne']
  have hfrac : 1 + p / (1 - p) = (1 - p)⁻¹ := by
    field_simp [h1p.ne']
    ring
  rw [hfrac, Real.log_inv]
  ring

/-! #### Logistic Loss -/

private lemma hasDerivAt_logistic (x : ℝ) :
    HasDerivAt (fun t ↦ Real.log (1 + Real.exp t)) (Real.sigmoid x) x := by
  have hpos : (1 + Real.exp x : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t ↦ 1 + Real.exp t) (Real.exp x) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (Real.hasDerivAt_exp x)
  simpa only [sigmoid_eq_exp_div] using h1.log hpos

/-- Dual map of the logistic generator `log(1 + e^x)` is the sigmoid function `σ(x)`. -/
theorem logistic_deriv_eq_sigmoid (x : ℝ) :
    deriv (fun t ↦ Real.log (1 + Real.exp t)) x = Real.sigmoid x :=
  (hasDerivAt_logistic x).deriv

/-- Bregman divergence of the logistic generator `log(1 + e^x)` equals `KL(σ(y) ‖ σ(x))`. -/
theorem logistic_bregmanDivergence_eq_binaryKLDiv (x y : ℝ) :
    bregmanDivergence (fun t ↦ Real.log (1 + Real.exp t)) x y =
      InformationTheory.binaryKLDiv (Real.sigmoid y) (Real.sigmoid x) := by
  rw [bregmanDivergence_real_eq (hasDerivAt_logistic y), InformationTheory.binaryKLDiv_def]
  have hxpos : (0 : ℝ) < 1 + Real.exp x := by positivity
  have hypos : (0 : ℝ) < 1 + Real.exp y := by positivity
  have hlog1 : Real.log (Real.sigmoid y / Real.sigmoid x) =
      (y - x) + Real.log (1 + Real.exp x) - Real.log (1 + Real.exp y) := by
    rw [sigmoid_eq_exp_div, sigmoid_eq_exp_div,
      Real.log_div (div_pos (Real.exp_pos y) hypos).ne' (div_pos (Real.exp_pos x) hxpos).ne',
      Real.log_div (Real.exp_pos y).ne' hypos.ne', Real.log_div (Real.exp_pos x).ne' hxpos.ne',
      Real.log_exp, Real.log_exp]
    ring
  have hlog2 : Real.log ((1 - Real.sigmoid y) / (1 - Real.sigmoid x)) =
      Real.log (1 + Real.exp x) - Real.log (1 + Real.exp y) := by
    rw [← Real.sigmoid_neg y, ← Real.sigmoid_neg x, Real.sigmoid_def, Real.sigmoid_def,
      neg_neg, neg_neg,
      Real.log_div (inv_pos.mpr hypos).ne' (inv_pos.mpr hxpos).ne',
      Real.log_inv, Real.log_inv]
    ring
  rw [hlog1, hlog2]
  ring

/-- Legendre dual of the logistic generator `log(1 + e^x)` is `-H(σ(x))`. -/
theorem logistic_legendreDual (x : ℝ) :
    x * Real.sigmoid x - Real.log (1 + Real.exp x) = -Real.binEntropy (Real.sigmoid x) := by
  have hxpos : (0 : ℝ) < 1 + Real.exp x := by positivity
  rw [binEntropy_eq_neg_add, neg_neg]
  have hlog1 : Real.log (Real.sigmoid x) = x - Real.log (1 + Real.exp x) := by
    rw [sigmoid_eq_exp_div, Real.log_div (Real.exp_pos x).ne' hxpos.ne', Real.log_exp]
  have hlog2 : Real.log (1 - Real.sigmoid x) = -Real.log (1 + Real.exp x) := by
    rw [← Real.sigmoid_neg x, Real.sigmoid_def, neg_neg, Real.log_inv]
  rw [hlog1, hlog2]
  ring

/-! #### Itakura–Saito Divergence (with Corrected Dual Map and Legendre Dual) -/

private lemma hasDerivAt_itakuraSaito {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ -Real.log t) (-(1 / x)) x := by
  have h : HasDerivAt (fun t ↦ -Real.log t) (-x⁻¹) x := (Real.hasDerivAt_log hx.ne').fun_neg
  rwa [← one_div] at h

/-- Bregman divergence of the Itakura–Saito generator `-log x`. -/
theorem itakuraSaito_bregmanDivergence {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bregmanDivergence (fun t ↦ -Real.log t) x y = x / y - Real.log (x / y) - 1 := by
  rw [bregmanDivergence_real_eq (hasDerivAt_itakuraSaito hy), Real.log_div hx.ne' hy.ne']
  field_simp [hy.ne']
  ring

/-- Corrected dual map of the Itakura–Saito generator: `x* = -1 / x` for `x > 0`. -/
theorem itakuraSaito_deriv_corrected {x : ℝ} (hx : 0 < x) :
    deriv (fun t ↦ -Real.log t) x = -(1 / x) :=
  (hasDerivAt_itakuraSaito hx).deriv

/-- Corrected Legendre dual identity for the Itakura–Saito generator:
`x * (-1/x) - (-log x) = -1 - log(-(-1/x))` for `x > 0`. -/
theorem itakuraSaito_legendreDual_corrected {x : ℝ} (hx : 0 < x) :
    x * (-(1 / x)) - (-Real.log x) = -1 - Real.log (-(-(1 / x))) := by
  rw [neg_neg, one_div, Real.log_inv]
  field_simp [hx.ne']

/-- Counterexample at `x = 1` to the sign errors in the printed Itakura–Saito dual map
(`1 / x` instead of `-1 / x`) and Legendre dual (`1 - log x*` instead of `-1 - log(-x*)`). -/
theorem itakuraSaito_table_erratum :
    deriv (fun t : ℝ ↦ -Real.log t) 1 ≠ (1 : ℝ) / 1 ∧
      (1 : ℝ) * deriv (fun t : ℝ ↦ -Real.log t) 1 - (-Real.log 1) ≠
        1 - Real.log ((1 : ℝ) / 1) := by
  rw [itakuraSaito_deriv_corrected one_pos]
  norm_num

end TableOneExamples

end Papers.arxiv_2501_19105

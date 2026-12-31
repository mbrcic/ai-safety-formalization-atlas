/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianCopies
import ELU.Probability.Moments.AffineProductMoment
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian moment recursion

Mix two copies before differentiating the mixed moment. One factor
from the second copy becomes a covariance after differentiation.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {Ω I J : Type*} [MeasurableSpace Ω] [Finite I] {μ : Measure Ω}
    {X : Ω → I → ℝ}

/-- Orthogonality to the product of the other mixed coordinates. -/
theorem gaussian_mixed_product (h : HasGaussianLaw X μ)
    (hm : ∀ i, (∫ ω, X ω i ∂μ) = 0) (i : I) (s : Finset J) (f : J → I) (t : ℝ) :
    (∫ z, X z.2 i * ∏ j ∈ s, (X z.1 (f j) + t * X z.2 (f j)) ∂μ.prod μ) =
      t * ∫ z, X z.1 i * ∏ j ∈ s, (X z.1 (f j) + t * X z.2 (f j)) ∂μ.prod μ := by
  let := Fintype.ofFinite I
  have := h.isProbabilityMeasure
  have hg := gaussian_copies h
  have hu (k : I) := allMoments_gaussian (hg.fst.eval k)
  have hv (k : I) := allMoments_gaussian (hg.snd.eval k)
  let P (z : Ω × Ω) := ∏ j ∈ s, (X z.1 (f j) + t * X z.2 (f j))
  have hp : AllMoments (μ.prod μ) P :=
    allMoments_affine_prod (μ := μ.prod μ) (U := fun j z ↦ X z.1 (f j)) (V := fun j z ↦ X z.2 (f j))
      (fun j ↦ hu (f j)) (fun j ↦ hv (f j)) s t
  have hi := (gaussian_copies_indep_mix h t).comp (measurable_pi_apply i)
    (show Measurable (fun x : I → ℝ ↦ ∏ j ∈ s, x (f j)) by fun_prop)
  have hz : (∫ z, (X z.2 i - t * X z.1 i) * P z ∂μ.prod μ) =
      (∫ z, (X z.2 i - t * X z.1 i) ∂μ.prod μ) * ∫ z, P z ∂μ.prod μ :=
    hi.integral_fun_mul_eq_mul_integral ((hv i).sub ((hu i).const_mul t)).integrable.1
      hp.integrable.1
  rw [integral_sub (hv i).integrable ((hu i).const_mul t).integrable, integral_const_mul,
    integral_fun_snd (fun ω ↦ X ω i), integral_fun_fst (fun ω ↦ X ω i), hm,
    smul_zero, mul_zero, sub_zero, zero_mul] at hz
  simp_rw [sub_mul, mul_assoc t] at hz
  rw [integral_sub ((hv i).mul hp).integrable (((hu i).mul hp).const_mul t).integrable,
    integral_const_mul, sub_eq_zero] at hz
  exact hz

/-- The first coordinate is paired in turn with each remaining factor.
The factor labels need not be distinct. -/
theorem gaussian_moment_recursion [DecidableEq J] (h : HasGaussianLaw X μ)
    (hm : ∀ i, (∫ ω, X ω i ∂μ) = 0) (i : I) (s : Finset J) (f : J → I) :
    (∫ ω, X ω i * ∏ j ∈ s, X ω (f j) ∂μ) =
      ∑ j ∈ s, cov[fun ω ↦ X ω i, fun ω ↦ X ω (f j); μ] *
        ∫ ω, ∏ k ∈ s.erase j, X ω (f k) ∂μ := by
  let := Fintype.ofFinite I
  have := h.isProbabilityMeasure
  have hg := gaussian_copies h
  have hu (k : I) := allMoments_gaussian (hg.fst.eval k)
  have hv (k : I) := allMoments_gaussian (hg.snd.eval k)
  have hd {g : Ω × Ω → ℝ} (hg : AllMoments (μ.prod μ) g) :=
    hasDerivAt_affine_product_moment (μ := μ.prod μ)
    (U := fun j z ↦ X z.1 (f j)) (V := fun j z ↦ X z.2 (f j))
    (fun j ↦ hu (f j)) (fun j ↦ hv (f j)) hg s
  have hl := hd (hv i)
  have hr := (hasDerivAt_id' (0 : ℝ)).mul (hd (hu i))
  simp_rw [gaussian_mixed_product h hm i s f] at hl
  have he := hr.unique hl
  simp only [zero_mul, add_zero, one_mul, integral_fun_fst
    (fun ω ↦ X ω i * ∏ j ∈ s, X ω (f j)), probReal_univ, one_smul] at he
  rw [he]
  apply sum_congr rfl
  intro j _
  rw [covariance_eq_sub (h.eval i).memLp_two (h.eval (f j)).memLp_two, hm, zero_mul,
    sub_zero, mul_comm (∫ ω, _ ∂μ)]
  simp_rw [mul_comm (X _ i * X _ (f j))]
  exact integral_prod_mul (fun ω ↦ ∏ k ∈ s.erase j, X ω (f k))
    (fun ω ↦ X ω i * X ω (f j))

end ELU

/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
Modified for the atlas: one `convert` in `hasDerivAt_affine_product_moment` adapted to Mathlib v4.33.0. See vendor/ELU/PROVENANCE.md.
-/
module

public import ELU.Probability.Moments.AllMoments
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-!
# Differentiating a mixed moment of affine functions

The derivative at zero is the sum of the moments obtained by replacing
one intercept by its slope. The proof expands the product one factor
at a time. It requires no interchange of a limit and an integral.
-/

@[expose] public section
open MeasureTheory Finset
namespace ELU

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : J → Ω → ℝ} {g : Ω → ℝ}

theorem allMoments_affine_prod (hu : ∀ j, AllMoments μ (U j))
    (hv : ∀ j, AllMoments μ (V j)) (s : Finset J) (t : ℝ) :
    AllMoments μ (fun ω ↦ ∏ j ∈ s, (U j ω + t * V j ω)) :=
  allMoments_prod s (F := fun j ω ↦ U j ω + t * V j ω)
    fun j ↦ (hu j).add ((hv j).const_mul t)

/-- Derivative at zero of a weighted mixed moment, with arbitrary
dependence among the coefficients and the weight. -/
theorem hasDerivAt_affine_product_moment [DecidableEq J]
    (hu : ∀ j, AllMoments μ (U j)) (hv : ∀ j, AllMoments μ (V j))
    (hg : AllMoments μ g) (s : Finset J) :
    HasDerivAt (fun t : ℝ ↦ ∫ ω, g ω * ∏ j ∈ s, (U j ω + t * V j ω) ∂μ)
      (∑ j ∈ s, ∫ ω, g ω * V j ω * ∏ k ∈ s.erase j, U k ω ∂μ) 0 := by
  induction s using Finset.induction_on generalizing g with
  | empty => simpa using (hasDerivAt_const (0 : ℝ) (∫ ω, g ω ∂μ))
  | @insert a s ha ih =>
    have h := (ih (hg.mul (hu a))).add
      ((hasDerivAt_id' (0 : ℝ)).mul (ih (hg.mul (hv a))))
    simp only [zero_mul, add_zero, one_mul] at h
    rw [sum_insert ha, erase_insert ha, add_comm]
    convert h using 1 <;> try rfl
    · funext t
      have hp := allMoments_affine_prod hu hv s t
      simp only [Pi.add_apply, Pi.mul_apply]
      rw [← integral_const_mul, ← integral_add ((hg.mul (hu a)).mul hp).integrable
        (((hg.mul (hv a)).mul hp).integrable.const_mul t)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [prod_insert ha]
      ring
    · congr 1
      apply sum_congr rfl
      intro j hj
      have hn : a ≠ j := by rintro rfl; exact ha hj
      have hna : a ∉ s.erase j := notMem_mono (erase_subset _ _) ha
      rw [erase_insert_of_ne hn]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [prod_insert hna]
      ring

end ELU

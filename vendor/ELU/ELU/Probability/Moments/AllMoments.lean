/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
Modified for the atlas: one line of `AllMoments.mul` adapted to Mathlib v4.33.0. See vendor/ELU/PROVENANCE.md.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Finite moments of every order

Hölder's inequality gives closure under finite products without independence.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace ELU

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

/-- Membership in every finite real-exponent moment space. -/
def AllMoments (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∀ (p : ℝ≥0∞), p ≠ ∞ → MemLp X p μ

theorem allMoments_gaussian (h : HasGaussianLaw X μ) : AllMoments μ X :=
  fun _ hp ↦ h.memLp hp

theorem AllMoments.integrable (h : AllMoments μ X) : Integrable X μ :=
  memLp_one_iff_integrable.mp (h 1 (by simp))

theorem AllMoments.add (hx : AllMoments μ X) (hy : AllMoments μ Y) :
    AllMoments μ (fun ω ↦ X ω + Y ω) :=
  fun _ hp ↦ (hx _ hp).add (hy _ hp)

theorem AllMoments.sub (hx : AllMoments μ X) (hy : AllMoments μ Y) :
    AllMoments μ (fun ω ↦ X ω - Y ω) :=
  fun _ hp ↦ (hx _ hp).sub (hy _ hp)

theorem AllMoments.const_mul (hx : AllMoments μ X) (c : ℝ) :
    AllMoments μ (fun ω ↦ c * X ω) :=
  fun _ hp ↦ (hx _ hp).const_mul c

theorem AllMoments.mul (hx : AllMoments μ X) (hy : AllMoments μ Y) :
    AllMoments μ (fun ω ↦ X ω * Y ω) := by
  intro p hp
  have h2 : 2 * p ≠ ∞ := ENNReal.mul_ne_top (by simp) hp
  have : ENNReal.HolderTriple (2 * p) (2 * p) p := by
    constructor
    rw [← two_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
      ENNReal.mul_inv_cancel_left (by norm_num) (by simp)]
  exact (hy _ h2).mul' (hx _ h2)

theorem allMoments_const [IsFiniteMeasure μ] (c : ℝ) :
    AllMoments μ (fun _ : Ω ↦ c) :=
  fun _ _ ↦ memLp_const c

theorem AllMoments.pow [IsFiniteMeasure μ] (hx : AllMoments μ X) (n : ℕ) :
    AllMoments μ (fun ω ↦ X ω ^ n) := by
  induction n with
  | zero => simpa using (allMoments_const (μ := μ) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hx

theorem allMoments_prod [IsFiniteMeasure μ] (s : Finset J) {F : J → Ω → ℝ}
    (hf : ∀ j, AllMoments μ (F j)) :
    AllMoments μ (fun ω ↦ ∏ j ∈ s, F j ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (allMoments_const (μ := μ) 1)
  | @insert j s hj ih => simpa only [prod_insert hj] using (hf j).mul ih

end ELU

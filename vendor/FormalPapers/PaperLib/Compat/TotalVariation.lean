/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# More on the total variation distance at Mathlib v4.33.0

Statements about `MeasureTheory.etvDist` that the information-theory files use. The statements are
those of Mathlib v4.36.0, `Mathlib/MeasureTheory/Measure/TotalVariation/Defs.lean`, and of Tau Ceti,
`TauCeti/MeasureTheory/Measure/TotalVariation/Basic.lean`. The proofs go through the Jordan
decomposition used in this repository's definition of `etvDist`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- The total mass of `μ - ν` is the largest excess of `μ` over `ν`. -/
private theorem sub_univ_eq_iSup [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ - ν) univ = ⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hsm := hs.measurableSet
  have e1 : (μ - ν) univ = μ sᶜ - ν sᶜ := by
    rw [← measure_add_measure_compl hsm, Measure.sub_apply_eq_zero_of_isHahnDecomposition hs,
      zero_add, ← Measure.restrict_apply_univ sᶜ,
      Measure.restrict_sub_eq_restrict_sub_restrict hsm.compl,
      Measure.sub_apply .univ hs.compl.le_on]
    simp
  refine le_antisymm (e1.trans_le
    (le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) ↦ μ A - ν A) sᶜ hsm.compl))
    (iSup₂_le fun A hA ↦ tsub_le_iff_left.2 ?_)
  have h1 : μ (A ∩ s) ≤ ν (A ∩ s) := by
    simpa [Measure.restrict_apply hA] using hs.le_on A
  have h2 : μ (A ∩ sᶜ) ≤ ν (A ∩ sᶜ) + (μ - ν) univ := by
    have h := congrArg (fun m : Measure α ↦ m A) (Measure.sub_add_cancel_of_le hs.compl.le_on)
    simp only [Measure.add_apply, Measure.restrict_apply hA,
      ← Measure.restrict_sub_eq_restrict_sub_restrict hsm.compl] at h
    rw [← h, add_comm]
    gcongr
    exact subset_univ _
  rw [← measure_inter_add_sdiff A hsm, ← measure_inter_add_sdiff (μ := ν) A hsm, sdiff_eq, add_assoc]
  exact add_le_add h1 h2

/-- The total variation distance between finite measures is the largest excess `μ A - ν A` over
measurable events plus the largest excess `ν A - μ A`. -/
theorem etvDist_eq_iSup_sub_add_iSup_sub [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    etvDist μ ν = (⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A) +
      ⨆ (A : Set α) (_ : MeasurableSet A), ν A - μ A := by
  rw [etvDist_eq_sub_add_sub, sub_univ_eq_iSup, sub_univ_eq_iSup]

/-- The total variation distance between finite measures is at most the sum of their masses. -/
theorem etvDist_le_add [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    etvDist μ ν ≤ μ univ + ν univ := by
  rw [etvDist_eq_sub_add_sub]
  exact add_le_add (Measure.sub_le univ) (Measure.sub_le univ)

/-- **Total variation as an eventwise bound.** For a finite measure and a measure of the same total
mass (e.g. two probability measures), `etvDist μ ν ≤ 2 * c` if and only if every measurable event
has `μ`-mass at most its `ν`-mass plus `c`. In other words, `etvDist μ ν` is twice the distance
`sup_A |μ A - ν A|`. -/
theorem etvDist_le_two_mul_iff [IsFiniteMeasure μ] (h : μ univ = ν univ) {c : ℝ≥0∞} :
    etvDist μ ν ≤ 2 * c ↔ ∀ A, MeasurableSet A → μ A ≤ ν A + c := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  rw [etvDist_eq_two_mul_iSup_sub h, ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top,
    iSup₂_le_iff]
  exact forall₂_congr fun A _ ↦ tsub_le_iff_left

end MeasureTheory

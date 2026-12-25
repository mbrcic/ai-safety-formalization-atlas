/-
Copyright (c) 2026 AI Safety Formalization Atlas contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub

/-!
# Total variation distance at Mathlib v4.33.0

Mathlib defines `MeasureTheory.etvDist` and `MeasureTheory.tvDist` after v4.33.0, as the variation
of the signed measure `μ - ν`. The definitions here give the same quantity through the Jordan
decomposition, whose total variation is `(μ - ν) + (ν - μ)`. As upstream, the distance between two
probability measures lies in `[0, 2]`. Only what `NeymanPearson` uses is proved.
-/

public section

open scoped ENNReal
open Set

namespace MeasureTheory

variable {X : Type*} {mX : MeasurableSpace X} {μ ν : Measure X}

open Classical in
/-- Total variation distance between two finite measures, in `ℝ≥0∞`, and `∞` when one of them is
not finite. -/
noncomputable def etvDist (μ ν : Measure X) : ℝ≥0∞ :=
  if h : IsFiniteMeasure μ ∧ IsFiniteMeasure ν then
    haveI := h.1
    haveI := h.2
    (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation univ
  else ∞

/-- Total variation distance as a real number, and `0` when one of the measures is not finite. -/
@[expose] noncomputable def tvDist (μ ν : Measure X) : ℝ := (etvDist μ ν).toReal

theorem etvDist_eq_sub_add_sub [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    etvDist μ ν = (μ - ν) univ + (ν - μ) univ := by
  rw [etvDist, dif_pos ⟨‹_›, ‹_›⟩, SignedMeasure.totalVariation,
    Measure.toJordanDecomposition_toSignedMeasure_sub]
  rfl

theorem etvDist_comm (μ ν : Measure X) : etvDist μ ν = etvDist ν μ := by
  by_cases h : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨_, _⟩ := h
    rw [etvDist_eq_sub_add_sub, etvDist_eq_sub_add_sub, add_comm]
  · rw [etvDist, etvDist, dif_neg h, dif_neg (by tauto)]

theorem tvDist_comm (μ ν : Measure X) : tvDist μ ν = tvDist ν μ := by
  rw [tvDist, tvDist, etvDist_comm]

/-- For finite measures of equal mass, the distance is twice the largest excess `μ A - ν A`. -/
theorem etvDist_eq_two_mul_iSup_sub [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ univ = ν univ) :
    etvDist μ ν = 2 * ⨆ (A : Set X) (_ : MeasurableSet A), μ A - ν A := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hsm := hs.measurableSet
  have e1 : (μ - ν) univ = μ sᶜ - ν sᶜ := by
    rw [← measure_add_measure_compl hsm, Measure.sub_apply_eq_zero_of_isHahnDecomposition hs,
      zero_add, ← Measure.restrict_apply_univ sᶜ,
      Measure.restrict_sub_eq_restrict_sub_restrict hsm.compl,
      Measure.sub_apply .univ hs.compl.le_on]
    simp
  have e2 : (ν - μ) univ = ν s - μ s := by
    rw [← measure_add_measure_compl hsm,
      Measure.sub_apply_eq_zero_of_isHahnDecomposition hs.compl, add_zero,
      ← Measure.restrict_apply_univ s, Measure.restrict_sub_eq_restrict_sub_restrict hsm,
      Measure.sub_apply .univ hs.le_on]
    simp
  have hle : μ s ≤ ν s := by simpa using hs.le_on univ
  have hle' : ν sᶜ ≤ μ sᶜ := by simpa using hs.compl.le_on univ
  have e3 : ν s - μ s = μ sᶜ - ν sᶜ := by
    have h' : μ s + μ sᶜ = ν s + ν sᶜ := by
      rw [measure_add_measure_compl hsm, measure_add_measure_compl hsm, h]
    refine ENNReal.sub_eq_of_eq_add (measure_ne_top _ _) ?_
    have : ν s + ν sᶜ = (μ sᶜ - ν sᶜ + μ s) + ν sᶜ := by
      rw [← h', add_right_comm, tsub_add_cancel_of_le hle', add_comm]
    exact (ENNReal.add_left_inj (measure_ne_top _ _)).1 this
  rw [etvDist_eq_sub_add_sub, e2, e3, e1, ← two_mul]
  congr 1
  refine le_antisymm (le_iSup₂ (f := fun (A : Set X) (_ : MeasurableSet A) ↦ μ A - ν A) sᶜ hsm.compl)
    (iSup₂_le fun A hA ↦ ?_)
  rw [← e1]
  refine tsub_le_iff_left.2 ?_
  have h1 : μ (A ∩ s) ≤ ν (A ∩ s) := by
    simpa [Measure.restrict_apply hA] using hs.le_on A
  have h2 : μ (A ∩ sᶜ) ≤ ν (A ∩ sᶜ) + (μ - ν) univ := by
    have h := congrArg (fun m : Measure X ↦ m A) (Measure.sub_add_cancel_of_le hs.compl.le_on)
    simp only [Measure.add_apply, Measure.restrict_apply hA,
      ← Measure.restrict_sub_eq_restrict_sub_restrict hsm.compl] at h
    rw [← h, add_comm]
    gcongr
    exact subset_univ _
  rw [← measure_inter_add_sdiff A hsm, ← measure_inter_add_sdiff (μ := ν) A hsm, sdiff_eq, add_assoc]
  exact add_le_add h1 h2

end MeasureTheory

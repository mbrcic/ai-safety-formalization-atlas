/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Convex.Basic

/-!
# The open probability simplex

Excerpt of `PaperLib.Analysis.Convex.CenteredLogRatio`: the open simplex, its convexity and its
relation to `ProbabilityTheory.IsProbDist`. Statements are unchanged. The centered log-ratio
transform and the truncated simplices are left out.
-/

@[expose] public section

open Set Finset

namespace Convexity

/-- The open probability simplex on a finite index type `ι`: coordinate functions `π : ι → ℝ`
with all coordinates strictly positive and total sum equal to `1`. -/
def openSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {π | (∀ i, 0 < π i) ∧ ∑ i, π i = 1}

/-- Definitional expansion of `Convexity.openSimplex`. -/
lemma openSimplex_def (ι : Type*) [Fintype ι] :
    openSimplex ι = {π | (∀ i, 0 < π i) ∧ ∑ i, π i = 1} := rfl

/-- `Convexity.openSimplex ι` is convex. -/
theorem convex_openSimplex (ι : Type*) [Fintype ι] : Convex ℝ (openSimplex ι) := by
  intro π₁ h₁ π₂ h₂ a b ha hb hab
  obtain ⟨hpos₁, hsum₁⟩ := h₁
  obtain ⟨hpos₂, hsum₂⟩ := h₂
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb' : 0 < b := by linarith
      linarith [mul_pos hb' (hpos₂ i)]
    · linarith [mul_pos ha' (hpos₁ i), mul_nonneg hb (hpos₂ i).le]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum₁, hsum₂, mul_one, hab]

variable {ι : Type*} [Fintype ι]

/-- Membership characterization for `Convexity.openSimplex`. -/
@[simp, grind =]
lemma mem_openSimplex_iff {π : ι → ℝ} :
    π ∈ openSimplex ι ↔ (∀ i, 0 < π i) ∧ ∑ i, π i = 1 := Iff.rfl

/-- Any type supporting a member of `Convexity.openSimplex` is nonempty. -/
theorem nonempty_of_mem_openSimplex {π : ι → ℝ} (hπ : π ∈ openSimplex ι) : Nonempty ι := by
  by_contra! h
  have hsum : ∑ i : ι, π i = 0 := by simp
  linarith [(mem_openSimplex_iff.mp hπ).2]

/-- Characterization of `Convexity.openSimplex` as strictly positive finite probability
distributions (`ProbabilityTheory.IsProbDist`). -/
theorem openSimplex_iff_isProbDist_pos {π : ι → ℝ} :
    π ∈ openSimplex ι ↔ ProbabilityTheory.IsProbDist π ∧ ∀ i, 0 < π i := by
  rw [mem_openSimplex_iff, ProbabilityTheory.isProbDist_iff]
  exact ⟨fun ⟨hpos, hsum⟩ ↦ ⟨⟨fun i ↦ (hpos i).le, hsum⟩, hpos⟩,
    fun ⟨⟨_, hsum⟩, hpos⟩ ↦ ⟨hpos, hsum⟩⟩

end Convexity

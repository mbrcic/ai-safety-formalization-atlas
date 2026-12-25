/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Finite-distribution Shannon entropy

Excerpt of `PaperLib.InformationTheory.Entropy.Tsallis`: Shannon entropy of a real vector on a
finite type. Statements are unchanged. Tsallis entropy and the entropy rate of Markov chains are left
out.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace InformationTheory

variable {X Y : Type*}

/-- Natural-base discrete Shannon entropy $H(\nu) = -\sum_{x \in X} \nu(x) \log \nu(x)$ of a
real-valued vector $\nu : X \to \mathbb{R}$ on a finite type $X$ (with $0 \log 0 = 0$). -/
def finiteShannonEntropy [Fintype X] (ν : X → ℝ) : ℝ := -∑ x : X, ν x * Real.log (ν x)

/-- Definitional unfolding of `InformationTheory.finiteShannonEntropy`. -/
lemma finiteShannonEntropy_def [Fintype X] (ν : X → ℝ) :
    finiteShannonEntropy ν = -∑ x : X, ν x * Real.log (ν x) := rfl

/-- Expression of `InformationTheory.finiteShannonEntropy` as a sum of `Real.negMulLog`. -/
lemma finiteShannonEntropy_eq_sum_negMulLog [Fintype X] (ν : X → ℝ) :
    finiteShannonEntropy ν = ∑ x : X, Real.negMulLog (ν x) := by
  rw [finiteShannonEntropy_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.negMulLog]; ring

@[simp, grind =] lemma finiteShannonEntropy_zero [Fintype X] :
    finiteShannonEntropy (0 : X → ℝ) = 0 := by simp [finiteShannonEntropy_def]

@[simp, grind =] lemma finiteShannonEntropy_pi_single [Fintype X] [DecidableEq X] (a : X) :
    finiteShannonEntropy (Pi.single a (1 : ℝ)) = 0 := by
  rw [finiteShannonEntropy_def, neg_eq_zero]
  exact Finset.sum_eq_zero fun x _ ↦ by by_cases h : x = a <;> simp [h]

/-- Permutation invariance of `InformationTheory.finiteShannonEntropy` along a bijection. -/
theorem finiteShannonEntropy_comp_equiv [Fintype X] [Fintype Y] (e : X ≃ Y) (ν : Y → ℝ) :
    finiteShannonEntropy (ν ∘ e) = finiteShannonEntropy ν := by
  rw [finiteShannonEntropy_def, finiteShannonEntropy_def]
  exact congrArg Neg.neg (Equiv.sum_comp e fun y ↦ ν y * Real.log (ν y))

end InformationTheory

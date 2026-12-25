module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Binary Kullback–Leibler divergence

Excerpt of `PaperLib.Statistics.Sequential.InformationBound`: the real-valued binary
Kullback–Leibler divergence. Statements are unchanged. The sequential-testing results are left out.
-/

@[expose] public section

namespace InformationTheory

/-- The binary Kullback–Leibler divergence
`kl(p ‖ q) = p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))` for `p, q : ℝ`, representing the
KL divergence between Bernoulli laws of parameters `p ∈ [0, 1]` and `q ∈ (0, 1)` (agreeing with
`0 * log 0 = 0` at `p = 0` and `p = 1`). -/
noncomputable def binaryKLDiv (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- Definitional formula for `binaryKLDiv`. -/
theorem binaryKLDiv_def (p q : ℝ) :
    binaryKLDiv p q = p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := rfl

/-- Diagonal vanishing `binaryKLDiv q q = 0` for all `q : ℝ`. -/
@[simp, grind =]
theorem binaryKLDiv_self (q : ℝ) : binaryKLDiv q q = 0 := by
  by_cases hq0 : q = 0
  · simp [binaryKLDiv, hq0]
  · by_cases hq1 : q = 1
    · simp [binaryKLDiv, hq1]
    · simp [binaryKLDiv, div_self hq0, div_self (sub_ne_zero.mpr (Ne.symm hq1))]

/-- Evaluation of `binaryKLDiv` at `p = 0`. -/
@[simp, grind =]
theorem binaryKLDiv_zero_left (q : ℝ) : binaryKLDiv 0 q = -Real.log (1 - q) := by simp [binaryKLDiv]

/-- Evaluation of `binaryKLDiv` at `p = 1`. -/
@[simp, grind =]
theorem binaryKLDiv_one_left (q : ℝ) : binaryKLDiv 1 q = -Real.log q := by simp [binaryKLDiv]

end InformationTheory

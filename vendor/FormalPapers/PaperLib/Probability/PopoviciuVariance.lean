module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Popoviciu's inequality for finite weighted averages

Excerpt of `PaperLib.Probability.PopoviciuVariance`: one inequality, statement unchanged. Upstream
derives it from Mathlib's `ProbabilityTheory.variance_le_sq_of_bounded` through a discrete measure;
the direct proof here needs no measure theory. The equality cases are left out.

## References

* Marc Stephan, *Sharpness characterizes Hill functions*, arXiv:2606.11426 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace ProbabilityTheory

/-- **Popoviciu inequality for finite-set weighted averages**: for `p, X : ι → ℝ` and
`s : Finset ι` with `∀ i ∈ s, 0 ≤ p i`, `∑ i ∈ s, p i = 1`, and `∀ i ∈ s, X i ∈ Set.Icc a b`,
`∑ i ∈ s, p i * (X i - ∑ j ∈ s, p j * X j) ^ 2 ≤ ((b - a) / 2) ^ 2`. -/
theorem finset_variance_le_sq_of_bounded {ι : Type*} {s : Finset ι} {p X : ι → ℝ} {a b : ℝ}
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hX : ∀ i ∈ s, X i ∈ Set.Icc a b) :
    ∑ i ∈ s, p i * (X i - ∑ j ∈ s, p j * X j) ^ 2 ≤ ((b - a) / 2) ^ 2 := by
  set m := ∑ j ∈ s, p j * X j with hm
  have hvar : ∑ i ∈ s, p i * (X i - m) ^ 2 = ∑ i ∈ s, p i * X i ^ 2 - m ^ 2 := by
    have h (i : ι) : p i * (X i - m) ^ 2 = p i * X i ^ 2 - 2 * m * (p i * X i) + m ^ 2 * p i := by
      ring
    simp_rw [h]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum,
      ← hm]
    ring
  have hle : ∑ i ∈ s, p i * X i ^ 2 ≤ (a + b) * m - a * b := by
    have h : ∑ i ∈ s, p i * X i ^ 2 ≤ ∑ i ∈ s, ((a + b) * (p i * X i) - a * b * p i) :=
      Finset.sum_le_sum fun i hi ↦ by
        nlinarith [mul_nonneg (hp_nn i hi)
          (mul_nonneg (sub_nonneg.mpr (hX i hi).1) (sub_nonneg.mpr (hX i hi).2))]
    rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum, ← hm, mul_one] at h
  rw [hvar]
  nlinarith [sq_nonneg (m - (a + b) / 2)]

end ProbabilityTheory

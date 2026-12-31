module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Errors that no test predicts

An estimator answers one question after another with a number in `[0, 1]`. After each estimate it is shown the truth. A *test* looks at a
question and at the estimate, and tries to say in which direction the estimate is wrong.

* `exists_rule` -- **one rule leaves no test a lasting success.** After `N` questions the errors, added up along any test, are at most
  a constant times `√N`, so their mean goes to zero like `1 / √N`. The bound holds for every sequence of questions, tests and truths.
  They may depend on the earlier estimates, and the truth may even be chosen after the estimate.
* `exists_rule_squares` -- the same with the squared errors in place of the number of questions: better estimates give a smaller bound.
* `exists_rule_features` -- the case of `K` given features, the constant one, and the estimate itself: the mean error, the correlation
  with every feature and the correlation with the estimate itself all go to zero.
* `exists_large_error_of_blind` -- without the truths, no estimates have even a small mean error for all truths.
* `sq_loss_le_corrected` -- so no correction by a test improves the squared error by more than a constant times `√N`.

The rule uses only its added-up past errors and the values of the given tests on the current question.

## Reading for heuristic estimators

Christiano, Hilton, Lincoln, Neyman and Xu ask when a heuristic estimator is good, and propose *accuracy*: the errors do not correlate with a
given set of predictors, nor with the estimate itself (Definition 3.1). `exists_rule_features` meets this on average over the
questions asked, approximately, for an estimator that uses only the given features and its earlier errors. So this average accuracy alone does not
show that an estimator reasons about the question, if it is shown the truth on the way.

## Scope

* The truth is shown after every estimate.
* The bound is for the questions that were asked. It says nothing on a question that comes later, or on a single question.
* The tests are continuous in the estimate and linear in an unknown weight `f`. In `exists_rule` they are bounded by `C`, and the constant is
  `‖f‖ C`; `exists_rule_squares` needs no such limit.
* The rule needs an exact zero of a continuous function on `[0, 1]`. How to compute it is not treated.

## Provenance

This is defensive forecasting, due to V. Vovk, A. Takemura and G. Shafer (2005); J. C. Perdomo and B. Recht (arXiv 2506.11848) give the
form with features and with a kernel; `exists_rule_squares` is the bound of their Proposition 7.1. Accuracy is from P. Christiano, J. Hilton, A. Lincoln, E. Neyman and M. Xu (arXiv 2410.01290), whose
Proposition 3.4 is the exact version of `sq_loss_le_corrected`, and is in `AISafetyAtlas.Learning.AccurateEstimates`. The proof is the known one.
-/

namespace AISafetyAtlas.Learning.UnpredictableErrors

open Finset Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The errors on the first `N` questions, added up along the tests. `φ n q` holds the values of all tests on question `n` if the
estimate is `q`; `y` is the truth and `p` are the estimates. -/
@[expose] public noncomputable def total (φ : ℕ → ℝ → E) (y p : ℕ → ℝ) (N : ℕ) : E :=
  ∑ n ∈ range N, (y n - p n) • φ n (p n)

/-- Whatever happened before, some estimate leaves no truth that pushes the errors further in the direction they already have. -/
private theorem exists_estimate (S : E) (φ : ℝ → E) (hφ : ContinuousOn φ (Icc 0 1)) :
    ∃ p ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, (y - p) * inner ℝ S (φ p) ≤ 0 := by
  have hc : ContinuousOn (fun p => inner ℝ S (φ p)) (Icc 0 1) :=
    (continuous_const.inner continuous_id).comp_continuousOn hφ
  by_cases h1 : 0 ≤ inner ℝ S (φ 1)
  · exact ⟨1, by simp, fun y hy => mul_nonpos_of_nonpos_of_nonneg (by linarith [hy.2]) h1⟩
  by_cases h0 : inner ℝ S (φ 0) ≤ 0
  · exact ⟨0, by simp, fun y hy => mul_nonpos_of_nonneg_of_nonpos (by linarith [hy.1]) h0⟩
  push Not at h1 h0
  obtain ⟨p, hp, h⟩ := intermediate_value_Icc' zero_le_one hc ⟨h1.le, h0.le⟩
  exact ⟨p, hp, fun y _ => by simp only at h; rw [h, mul_zero]⟩

/-- The added-up errors stay as small as the squares of the single errors allow. -/
private theorem sq_total_le {φ : ℕ → ℝ → E} {y p : ℕ → ℝ} (step : ∀ n, (y n - p n) * inner ℝ (total φ y p n) (φ n (p n)) ≤ 0) (N : ℕ) :
    ‖total φ y p N‖ ^ 2 ≤ ∑ n ∈ range N, (y n - p n) ^ 2 * ‖φ n (p n)‖ ^ 2 := by
  induction N with
  | zero => simp [total]
  | succ N ih =>
    have e : total φ y p (N + 1) = total φ y p N + (y N - p N) • φ N (p N) := by simp [total, sum_range_succ]
    rw [e, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sum_range_succ]
    linarith [step N]

/-- **Errors that no test predicts, with the errors themselves in the bound.** One rule finds each estimate from the added-up errors so far and
from the tests on the current question. Then the errors along any test `f` add up to at most `‖f‖` times the root of the sum of the squared
errors, each times the square of the size of the tests. So the bound is small if the estimates are good, and the tests need no common limit. -/
public theorem exists_rule_squares : ∃ rule : E → (ℝ → E) → ℝ, ∀ (φ : ℕ → ℝ → E) (y p : ℕ → ℝ),
    (∀ n, ContinuousOn (φ n) (Icc 0 1)) → (∀ n, y n ∈ Icc (0 : ℝ) 1) → (∀ n, p n = rule (total φ y p n) (φ n)) →
    (∀ n, p n ∈ Icc (0 : ℝ) 1) ∧
      ∀ (f : E) (N : ℕ), |∑ n ∈ range N, (y n - p n) * inner ℝ f (φ n (p n))| ≤ ‖f‖ * √(∑ n ∈ range N, (y n - p n) ^ 2 * ‖φ n (p n)‖ ^ 2) := by
  classical
  refine ⟨fun S ψ => if h : ContinuousOn ψ (Icc 0 1) then (exists_estimate S ψ h).choose else 0, fun φ y p hφ hy hp => ?_⟩
  have hs (n : ℕ) : p n ∈ Icc (0 : ℝ) 1 ∧ ∀ z ∈ Icc (0 : ℝ) 1, (z - p n) * inner ℝ (total φ y p n) (φ n (p n)) ≤ 0 := by
    have := (exists_estimate (total φ y p n) (φ n) (hφ n)).choose_spec
    have e : p n = (exists_estimate (total φ y p n) (φ n) (hφ n)).choose := (hp n).trans (dif_pos (hφ n))
    rwa [← e] at this
  refine ⟨fun n => (hs n).1, fun f N => ?_⟩
  have e : ∑ n ∈ range N, (y n - p n) * inner ℝ f (φ n (p n)) = inner ℝ f (total φ y p N) := by
    simp [total, inner_sum, inner_smul_right]
  rw [e]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (sq_total_le (fun n => (hs n).2 _ (hy n)) N)) (norm_nonneg _))

/-- **Errors that no test predicts.** One rule finds each estimate from the added-up errors so far and from the tests on the current
question. Then the errors along any test `f` add up to at most `‖f‖ C √N` after `N` questions. This holds for all sequences of tests `φ`
and truths `y`, also if they were chosen in reply to the estimates. -/
public theorem exists_rule : ∃ rule : E → (ℝ → E) → ℝ, ∀ (φ : ℕ → ℝ → E) (y p : ℕ → ℝ) (C : ℝ),
    (∀ n, ContinuousOn (φ n) (Icc 0 1)) → (∀ n, ∀ q ∈ Icc (0 : ℝ) 1, ‖φ n q‖ ≤ C) → (∀ n, y n ∈ Icc (0 : ℝ) 1) →
    (∀ n, p n = rule (total φ y p n) (φ n)) →
    (∀ n, p n ∈ Icc (0 : ℝ) 1) ∧
      ∀ (f : E) (N : ℕ), |∑ n ∈ range N, (y n - p n) * inner ℝ f (φ n (p n))| ≤ ‖f‖ * (C * √N) := by
  obtain ⟨rule, h⟩ := exists_rule_squares (E := E)
  refine ⟨rule, fun φ y p C hφ hC hy hp => ⟨(h φ y p hφ hy hp).1, fun f N => ((h φ y p hφ hy hp).2 f N).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))⟩⟩
  have mem := (h φ y p hφ hy hp).1
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0 (by simp))
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  calc _ ≤ ∑ _n ∈ range N, C ^ 2 := sum_le_sum fun n _ => by
        have a : (y n - p n) ^ 2 ≤ 1 := by nlinarith [(hy n).1, (hy n).2, (mem n).1, (mem n).2]
        have b := pow_le_pow_left₀ (norm_nonneg _) (hC n _ (mem n)) 2
        nlinarith [mul_le_mul a b (sq_nonneg _) zero_le_one]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- Every rule can be run: for all tests and truths there are estimates that follow it. -/
public theorem exists_run (rule : E → (ℝ → E) → ℝ) (φ : ℕ → ℝ → E) (y : ℕ → ℝ) :
    ∃ p : ℕ → ℝ, ∀ n, p n = rule (total φ y p n) (φ n) := by
  let S : ℕ → E := fun n => Nat.rec 0 (fun n s => s + (y n - rule s (φ n)) • φ n (rule s (φ n))) n
  have hS : ∀ N, total φ y (fun n => rule (S n) (φ n)) N = S N := by
    intro N
    induction N with
    | zero => simp [total, S]
    | succ N ih => simp only [total, sum_range_succ] at ih ⊢; rw [ih]
  exact ⟨fun n => rule (S n) (φ n), fun n => by rw [hS]⟩

/-- **Without the truths this fails.** Estimates that were fixed beforehand are wrong by `1 / 2` or more on average, for one of the two
constant truths. -/
public theorem exists_large_error_of_blind (p : ℕ → ℝ) (N : ℕ) :
    ∃ y ∈ ({0, 1} : Set ℝ), N / 2 ≤ |∑ n ∈ range N, (y - p n)| := by
  have h : (N : ℝ) = ∑ n ∈ range N, (1 - p n) - ∑ n ∈ range N, (0 - p n) := by
    rw [← sum_sub_distrib]; simp
  by_cases h1 : (N : ℝ) / 2 ≤ |∑ n ∈ range N, (1 - p n)|
  · exact ⟨1, by simp, h1⟩
  · refine ⟨0, by simp, ?_⟩
    have := abs_sub (∑ n ∈ range N, (1 - p n)) (∑ n ∈ range N, (0 - p n))
    rw [← h] at this
    linarith [le_abs_self (N : ℝ), not_le.1 h1]

/-- **No correction helps much.** If the errors along `f` add up to at most `B`, then adding the test `f` to the estimates lowers the total
squared error by at most `2 B`. -/
public theorem sq_loss_le_corrected (φ : ℕ → ℝ → E) (y p : ℕ → ℝ) (f : E) (N : ℕ) {B : ℝ}
    (h : |∑ n ∈ range N, (y n - p n) * inner ℝ f (φ n (p n))| ≤ B) :
    ∑ n ∈ range N, (y n - p n) ^ 2 ≤ ∑ n ∈ range N, (y n - (p n + inner ℝ f (φ n (p n)))) ^ 2 + 2 * B := by
  have e : ∑ n ∈ range N, (y n - (p n + inner ℝ f (φ n (p n)))) ^ 2 = ∑ n ∈ range N, (y n - p n) ^ 2 -
      2 * ∑ n ∈ range N, (y n - p n) * inner ℝ f (φ n (p n)) + ∑ n ∈ range N, (inner ℝ f (φ n (p n)) : ℝ) ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  have h0 : 0 ≤ ∑ n ∈ range N, (inner ℝ f (φ n (p n)) : ℝ) ^ 2 := sum_nonneg fun n _ => sq_nonneg _
  linarith [(abs_le.1 h).2]

/-- The tests made of `K` features of the question, the constant one, and the estimate itself. -/
private noncomputable def tests {K : ℕ} (x : Fin K → ℝ) (q : ℝ) : EuclideanSpace ℝ (Fin (K + 2)) :=
  WithLp.toLp 2 (Fin.cons 1 (Fin.cons q x))

/-- **Accurate on average, by learning from the answers.** One rule sees `K` features of each question, with values in `[-1, 1]`, and the
earlier answers. After `N` questions its mean error, the correlation of the error with its own estimate, and the correlation with each
feature are at most `√((K + 2) / N)`. The bounds here are the ones before the division by `N`. -/
public theorem exists_rule_features (K : ℕ) : ∃ rule : EuclideanSpace ℝ (Fin (K + 2)) → (Fin K → ℝ) → ℝ,
    ∀ (x : ℕ → Fin K → ℝ) (y : ℕ → ℝ), (∀ n i, |x n i| ≤ 1) → (∀ n, y n ∈ Icc (0 : ℝ) 1) →
      ∃ p : ℕ → ℝ, (∀ n, p n ∈ Icc (0 : ℝ) 1) ∧
        (∀ n, p n = rule (∑ j ∈ range n, (y j - p j) • WithLp.toLp 2 (Fin.cons 1 (Fin.cons (p j) (x j)))) (x n)) ∧
        ∀ N : ℕ, |∑ n ∈ range N, (y n - p n)| ≤ √(K + 2) * √N ∧ |∑ n ∈ range N, (y n - p n) * p n| ≤ √(K + 2) * √N ∧
          ∀ i, |∑ n ∈ range N, (y n - p n) * x n i| ≤ √(K + 2) * √N := by
  obtain ⟨rule, hrule⟩ := exists_rule (E := EuclideanSpace ℝ (Fin (K + 2)))
  refine ⟨fun S x => rule S (tests x), fun x y hx hy => ?_⟩
  obtain ⟨p, hp⟩ := exists_run rule (fun n => tests (x n)) y
  have hcont (n : ℕ) : ContinuousOn (tests (x n)) (Icc 0 1) := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).continuousOn
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · simpa using continuous_const
    · simpa using continuous_id'
    · simpa using continuous_const
  have hbd (n : ℕ) (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) : ‖tests (x n) q‖ ≤ √(K + 2) := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have h1 : ∑ i, ‖x n i‖ ^ 2 ≤ K := by
      calc _ ≤ ∑ _i : Fin K, (1 : ℝ) := sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _) (hx n i)
        _ = K := by simp
    have h2 : ‖q‖ ^ 2 ≤ 1 := by rw [Real.norm_of_nonneg hq.1]; exact pow_le_one₀ hq.1 hq.2
    simp only [tests, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_one, one_pow]
    linarith
  obtain ⟨hmem, h⟩ := hrule _ y p _ hcont hbd hy hp
  have hi (N : ℕ) (i : Fin (K + 2)) : |∑ n ∈ range N, (y n - p n) * tests (x n) (p n) i| ≤ √(K + 2) * √N := by
    simpa [EuclideanSpace.inner_single_left] using h (EuclideanSpace.single i 1) N
  exact ⟨p, hmem, hp, fun N => ⟨by simpa [tests] using hi N 0, by simpa [tests] using hi N 1,
    fun i => by simpa [tests] using hi N i.succ.succ⟩⟩

end AISafetyAtlas.Learning.UnpredictableErrors

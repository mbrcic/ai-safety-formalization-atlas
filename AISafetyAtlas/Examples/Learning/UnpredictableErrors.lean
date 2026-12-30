module

public import AISafetyAtlas.Learning.UnpredictableErrors

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Errors that no test predicts, in numbers

* `ten_thousand_questions` -- two features and 10,000 questions: the mean error and the correlations are at most 2 percent.
* `no_scaling_helps` -- and scaling the estimates up by a tenth lowers the mean squared error by at most 0.4 percentage points.
* `blind_half` -- the constant estimate one half, without the answers, stays wrong by one half on average.
-/

namespace AISafetyAtlas.Examples.Learning.UnpredictableErrors

open AISafetyAtlas.Learning.UnpredictableErrors Finset

private theorem inner_eq (a b : ℝ) : inner ℝ a b = a * b := by simp [mul_comm]

/-- **At most 2 percent after 10,000 questions**, with two features, whatever the truths are. -/
public theorem ten_thousand_questions (x : ℕ → Fin 2 → ℝ) (y : ℕ → ℝ) (hx : ∀ n i, |x n i| ≤ 1) (hy : ∀ n, y n ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p : ℕ → ℝ, |∑ n ∈ range 10000, (y n - p n)| ≤ 10000 * (2 / 100) ∧ |∑ n ∈ range 10000, (y n - p n) * p n| ≤ 10000 * (2 / 100) ∧
      ∀ i, |∑ n ∈ range 10000, (y n - p n) * x n i| ≤ 10000 * (2 / 100) := by
  obtain ⟨rule, h⟩ := exists_rule_features 2
  obtain ⟨p, -, -, hp⟩ := h x y hx hy
  have e : √((2 : ℕ) + 2) * √(10000 : ℕ) = 10000 * (2 / 100) := by
    rw [show ((2 : ℕ) : ℝ) + 2 = 2 ^ 2 by norm_num, show ((10000 : ℕ) : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Real.sqrt_sq (by norm_num)]
    norm_num
  have := hp 10000
  rw [e] at this
  exact ⟨p, this⟩

/-- **Scaling does not help**: estimates whose errors correlate with the estimate by at most 200 in 10,000 questions are at most 40 worse in total
squared error than the same estimates changed by a tenth. -/
public theorem no_scaling_helps (y p : ℕ → ℝ) (h : |∑ n ∈ range 10000, (y n - p n) * p n| ≤ 200) :
    ∑ n ∈ range 10000, (y n - p n) ^ 2 ≤ ∑ n ∈ range 10000, (y n - (p n + p n * (1 / 10))) ^ 2 + 40 := by
  have h' : |∑ n ∈ range 10000, (y n - p n) * inner ℝ (1 / 10 : ℝ) (p n)| ≤ 20 := by
    have e : ∑ n ∈ range 10000, (y n - p n) * inner ℝ (1 / 10 : ℝ) (p n) = (∑ n ∈ range 10000, (y n - p n) * p n) * (1 / 10) := by
      rw [sum_mul]; exact sum_congr rfl fun n _ => by rw [inner_eq]; ring
    rw [e, abs_mul]; norm_num; linarith
  have := sq_loss_le_corrected (fun _ q => q) y p (1 / 10 : ℝ) 10000 h'
  simpa [inner_eq, mul_comm, show (2 : ℝ) * 20 = 40 by norm_num] using this

/-- The rule runs on every sequence, here with the estimate itself as the only test. -/
public theorem runs (y : ℕ → ℝ) (hy : ∀ n, y n ∈ Set.Icc (0 : ℝ) 1) : ∃ p : ℕ → ℝ, ∀ N : ℕ, |∑ n ∈ range N, (y n - p n) * p n| ≤ √N := by
  obtain ⟨rule, h⟩ := exists_rule (E := ℝ)
  obtain ⟨p, hp⟩ := exists_run rule (fun _ q => q) y
  have := (h _ y p 1 (fun _ => continuousOn_id) (fun _ q hq => by simpa [abs_of_nonneg hq.1] using hq.2) hy hp).2 1
  exact ⟨p, fun N => by simpa [inner_eq] using this N⟩

/-- **The mean error is small if the squared errors are.** One rule has an added-up error of at most the root of its added-up squared errors. -/
public theorem mean_by_squares (y : ℕ → ℝ) (hy : ∀ n, y n ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p : ℕ → ℝ, ∀ N : ℕ, |∑ n ∈ range N, (y n - p n)| ≤ √(∑ n ∈ range N, (y n - p n) ^ 2) := by
  obtain ⟨rule, h⟩ := exists_rule_squares (E := ℝ)
  obtain ⟨p, hp⟩ := exists_run rule (fun _ _ => 1) y
  have := (h _ y p (fun _ => continuousOn_const) hy hp).2 1
  exact ⟨p, fun N => by simpa [inner_eq] using this N⟩

/-- **Without the answers, one half stays wrong by one half.** -/
public theorem blind_half : ∃ y ∈ ({0, 1} : Set ℝ), 50 ≤ |∑ _n ∈ range 100, (y - 1 / 2)| := by
  have := exists_large_error_of_blind (fun _ => 1 / 2) 100
  norm_num at this ⊢

end AISafetyAtlas.Examples.Learning.UnpredictableErrors

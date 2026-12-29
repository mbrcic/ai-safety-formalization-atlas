module

public import AISafetyAtlas.Goodhart.RandomChecks
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic

/-!
# The best of 1000 answers

* `best_of_1000_needs_900` -- an estimate of the quality of the winner that is wrong by `(1 - 1/e) / 2`, about 31.6 points, or more with a chance of at most 5 percent needs 900
  random checks.
* `more_for_five_percent` -- by the logarithmic bound it needs `999 log 10` of them.
* `winner_of_two` -- the winner of two outputs, half of which have a top score that is worthless.
-/

namespace AISafetyAtlas.Examples.Goodhart.RandomChecks

open AISafetyAtlas.Goodhart.RandomChecks

/-- **900 checks at least.** -/
public theorem best_of_1000_needs_900 {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (n : ℕ) (T : (Fin n → Bool × Bool) → ℝ)
    (good : off n (1 / (1000 : ℕ)) h 1 T (winner 1000 (1 / (1000 : ℕ)) h 1) ((1 - Real.exp (-1)) / 2) ≤ 1 / 20)
    (bad : off n (1 / (1000 : ℕ)) h 0 T (winner 1000 (1 / (1000 : ℕ)) h 0) ((1 - Real.exp (-1)) / 2) ≤ 1 / 20) : 900 ≤ n := by
  have := (random_checks (by norm_num) h0 h1 n T good bad).2
  norm_num at this
  exact_mod_cast this

/-- The logarithmic bound. -/
public theorem more_for_five_percent {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (n : ℕ) (T : (Fin n → Bool × Bool) → ℝ)
    (good : off n (1 / (1000 : ℕ)) h 1 T (winner 1000 (1 / (1000 : ℕ)) h 1) ((1 - Real.exp (-1)) / 2) ≤ 1 / 20)
    (bad : off n (1 / (1000 : ℕ)) h 0 T (winner 1000 (1 / (1000 : ℕ)) h 0) ((1 - Real.exp (-1)) / 2) ≤ 1 / 20) : 999 * Real.log 10 ≤ n := by
  have := random_checks_log (by norm_num) h0 h1 n T good bad
  norm_num at this
  exact this

/-- One output is good for certain unless it has a top score: with two answers and half of them hacked, the winner is good in a quarter of the cases. -/
public theorem winner_of_two : winner 2 (1 / 2) 1 0 = 1 / 4 := by rw [winner_eq]; norm_num

/-- A single random output differs by one half between the two worlds, and three quarters for the winner. -/
public theorem half_and_three_quarters :
    (∑ x, (if x.2 then draw (1 / 2) 1 1 x else 0) - ∑ x, (if x.2 then draw (1 / 2) 1 0 x else 0) = 1 / 2) ∧ winner 2 (1 / 2) 1 1 - winner 2 (1 / 2) 1 0 = 3 / 4 :=
  ⟨average_differs _ _, by rw [(two_worlds (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 0 fun _ => 0).1]; norm_num⟩

end AISafetyAtlas.Examples.Goodhart.RandomChecks

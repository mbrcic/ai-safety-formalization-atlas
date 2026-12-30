module

public import AISafetyAtlas.Knowledge.SlowDrift
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic

/-!
# A skill that falls by one point in each session

* `tests_for_twenty_points`, `tests_by_the_cubic_law` -- how many tests an alarm needs that is due before the skill has fallen by 20 points, over 1000 sessions, with 5 percent false
  alarms and 20 percent misses.
* `spacing` -- no gap between two batches of tests beats a third of the tolerated loss.
-/

namespace AISafetyAtlas.Examples.Knowledge.SlowDrift

open AISafetyAtlas.Knowledge.SlowDrift

variable {A : Type} [Fintype A] [DecidableEq A]

/-- One answer says little: a skill that has fallen by 10 points raises the chance of an alarm by at most `√(exp 0.04 - 1) / 2`. -/
public theorem one_answer {φ : (Unit → Bool) → ℝ} (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    alarmRate (fun _ => 1 / 10) φ - alarmRate (fun _ => 0) φ ≤ √(Real.exp (1 / 25) - 1) / 2 := by
  refine (alarm_le h0 h1).trans_eq ?_
  norm_num

/-- **The number of tests for a loss of one point in each session.** -/
public theorem tests_for_twenty_points {day : A → ℕ} {φ : ℕ → (A → Bool) → ℝ} (h0 : ∀ s x, 0 ≤ φ s x) (h1 : ∀ s x, φ s x ≤ 1)
    (false_alarms : ∀ s < 1000, alarmRate (fun _ => 0) (φ s) ≤ 1 / 20) (in_time : ∀ s < 1000, 1 - 1 / 5 ≤ alarmRate (loss day (1 / 100) 20 s) (φ s)) :
    1000 * Real.log (13 / 4) ≤ 4 / 100 ^ 2 * 2870 * Fintype.card A := by
  have := every_plan h0 h1 (by norm_num) false_alarms in_time
  norm_num [Finset.sum_range_succ] at this ⊢
  linarith

/-- **The same with tests that are passed nine times in ten.** The floor is `0.36` times the one for tests that are passed half of the time. -/
public theorem tests_of_a_skilled_person {day : A → ℕ} {φ : ℕ → (A → Bool) → ℝ} (h0 : ∀ s x, 0 ≤ φ s x) (h1 : ∀ s x, φ s x ≤ 1)
    (false_alarms : ∀ s < 1000, alarmRateFrom (fun _ => 9 / 10) (fun _ => 0) (φ s) ≤ 1 / 20)
    (in_time : ∀ s < 1000, 1 - 1 / 5 ≤ alarmRateFrom (fun _ => 9 / 10) (loss day (1 / 100) 20 s) (φ s)) :
    0.36 * (1000 * Real.log (13 / 4)) ≤ 4 / 100 ^ 2 * 2870 * Fintype.card A := by
  have := every_plan_from (v := 9 / 100) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) h0 h1 (by norm_num) false_alarms in_time
  norm_num [Finset.sum_range_succ] at this ⊢
  linarith

/-- The same by the cubic law. -/
public theorem tests_by_the_cubic_law {day : A → ℕ} {φ : ℕ → (A → Bool) → ℝ} (h0 : ∀ s x, 0 ≤ φ s x) (h1 : ∀ s x, φ s x ≤ 1)
    (false_alarms : ∀ s < 1000, alarmRate (fun _ => 0) (φ s) ≤ 1 / 20) (in_time : ∀ s < 1000, 1 - 1 / 5 ≤ alarmRate (loss day (1 / 100) 20 s) (φ s)) :
    30 * Real.log (13 / 4) ≤ 4 * (21 / 100) ^ 3 * Fintype.card A := by
  have := cubic_law (by norm_num) h0 h1 (by norm_num) false_alarms in_time
  norm_num at this ⊢
  linarith

/-- No gap between two batches beats a third of the tolerated loss. -/
public theorem spacing {m : ℝ} (in_time : m * (1 / 100) ≤ 1 / 5) : m * (1 / 5 - m * (1 / 100)) ^ 2 ≤ 16 / 135 := by
  have := (best_spacing (by norm_num) (by norm_num) in_time).1
  norm_num at this ⊢; linarith

end AISafetyAtlas.Examples.Knowledge.SlowDrift

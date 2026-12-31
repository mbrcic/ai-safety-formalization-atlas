/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/
module

public import AISafetyAtlas.Control.ClimbDepth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A climb with replies that are right 95 times in 100

The climb should be right at least half of the time.

* No check, or a check that cannot tell right from wrong: 13 steps and not 14 (`depth_unchecked`, `depth_blind`).
* A check that passes nine of ten right replies and one of ten wrong ones, at each step: at least 118 steps and at most 119 (`depth_checked`).
* The same check only at the end: 44 steps and not 45 (`depth_checked_at_end`).
* Two such checks with independent errors at each step: more than 1000 steps (`depth_checked_twice`).
* Up to 100 tries in a step leave the share of right replies as it is (`depth_many_tries`).
* Fifty easy steps, right 99 times in 100 and not checked, then hard steps with the check above: twenty hard steps are fine, forty are not (`depth_mixed`).
-/

namespace AISafetyAtlas.Examples.Control.ClimbDepth

open Real AISafetyAtlas.Control.ClimbDepth

private theorem log_half : log (1 / (1 / 2 : ℝ)) = log 2 := by norm_num

public theorem depth_unchecked : (1 / 2 : ℝ) ≤ soundStep (95 / 100) 1 1 ^ 13 ∧ ¬ (1 / 2 : ℝ) ≤ soundStep (95 / 100) 1 1 ^ 14 := by
  constructor
  · refine le_soundStep_pow (by norm_num) (by norm_num) one_pos one_pos (by norm_num) ?_
    rw [log_half]; norm_num [odds]; linarith [log_two_gt_d9]
  · intro h
    have := le_of_soundStep_pow (by norm_num) (by norm_num) one_pos one_pos (by norm_num) h
    rw [log_half] at this; norm_num [odds] at this; linarith [log_two_lt_d9]

/-- A check that passes right and wrong replies equally often is worth nothing. -/
public theorem depth_blind : soundStep (95 / 100) (3 / 10) (3 / 10) = soundStep (95 / 100) 1 1 := by norm_num [soundStep, pass]

public theorem depth_checked : (1 / 2 : ℝ) ≤ soundStep (95 / 100) (9 / 10) (1 / 10) ^ 118 ∧ ¬ (1 / 2 : ℝ) ≤ soundStep (95 / 100) (9 / 10) (1 / 10) ^ 120 := by
  constructor
  · refine le_soundStep_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    rw [log_half]; norm_num [odds]; linarith [log_two_gt_d9]
  · intro h
    have := le_of_soundStep_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    rw [log_half] at this; norm_num [odds] at this; linarith [log_two_lt_d9]

public theorem depth_checked_at_end : (1 / 2 : ℝ) ≤ soundEnd (95 / 100) (9 / 10) (1 / 10) 44 ∧ ¬ (1 / 2 : ℝ) ≤ soundEnd (95 / 100) (9 / 10) (1 / 10) 45 := by
  constructor <;> norm_num [soundEnd, soundStep, pass]

/-- In general: the depth with a check at the end only. -/
public theorem depth_at_end (n : ℕ) : (1 / 2 : ℝ) ≤ soundEnd (95 / 100) (9 / 10) (1 / 10) n ↔ n * log (1 / (95 / 100)) ≤ log 10 := by
  rw [le_soundEnd_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num

public theorem depth_checked_twice : (1 / 2 : ℝ) ≤ soundStep (95 / 100) ((9 / 10) ^ 2) ((1 / 10) ^ 2) ^ 1000 := by
  refine le_soundStep_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rw [log_half, odds_pow]; norm_num; linarith [log_two_gt_d9]

public theorem depth_many_tries : kept (95 / 100) (9 / 10) (1 / 10) (95 / 100 * (9 / 10)) 100 /
    (kept (95 / 100) (9 / 10) (1 / 10) (95 / 100 * (9 / 10)) 100 + kept (95 / 100) (9 / 10) (1 / 10) ((1 - 95 / 100) * (1 / 10)) 100) = (171 / 172 : ℝ) := by
  rw [kept_div (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num [soundStep, pass]

/-- Fifty easy steps, right 99 times in 100 and not checked, then hard steps, right 95 times in 100 and checked as above. -/
@[expose] public noncomputable def mixedChance (i : ℕ) : ℝ := if i < 50 then 99 / 100 else 95 / 100
/-- No check in the easy steps, the check above in the hard ones. -/
@[expose] public noncomputable def mixedPassRight (i : ℕ) : ℝ := if i < 50 then 1 else 9 / 10
/-- The chance that the check passes a wrong reply. -/
@[expose] public noncomputable def mixedPassWrong (i : ℕ) : ℝ := if i < 50 then 1 else 1 / 10

private theorem mixed_sum (m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (50 + m), f i = ∑ i ∈ Finset.range 50, f i + ∑ i ∈ Finset.range m, f (50 + i) := Finset.sum_range_add f 50 m

/-- **Steps of different difficulty.** With twenty hard steps after the fifty easy ones the whole climb is right at least half of the time; with forty it is not. -/
public theorem depth_mixed :
    (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.range (50 + 20), soundStep (mixedChance i) (mixedPassRight i) (mixedPassWrong i) ∧
      ¬ (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.range (50 + 40), soundStep (mixedChance i) (mixedPassRight i) (mixedPassWrong i) := by
  have hp (i : ℕ) : 0 < mixedChance i ∧ mixedChance i < 1 := by unfold mixedChance; split_ifs <;> norm_num
  have ha (i : ℕ) : 0 < mixedPassRight i := by unfold mixedPassRight; split_ifs <;> norm_num
  have hb (i : ℕ) : 0 < mixedPassWrong i := by unfold mixedPassWrong; split_ifs <;> norm_num
  have easy : ∀ i ∈ Finset.range 50, odds (mixedChance i) (mixedPassRight i) (mixedPassWrong i) = 99 := fun i hi => by
    have : i < 50 := Finset.mem_range.1 hi
    simp only [odds, mixedChance, mixedPassRight, mixedPassWrong, if_pos this]; norm_num
  have hard : ∀ i : ℕ, odds (mixedChance (50 + i)) (mixedPassRight (50 + i)) (mixedPassWrong (50 + i)) = 171 := fun i => by
    have : ¬ 50 + i < 50 := by omega
    simp only [odds, mixedChance, mixedPassRight, mixedPassWrong, if_neg this]; norm_num
  constructor
  · refine AISafetyAtlas.Control.ClimbDepth.le_prod_soundStep (fun i _ => (hp i).1) (fun i _ => (hp i).2) (fun i _ => ha i) (fun i _ => hb i) (by norm_num) ?_
    have s1 : ∑ i ∈ Finset.range 50, 1 / odds (mixedChance i) (mixedPassRight i) (mixedPassWrong i) = 50 / 99 := by
      rw [Finset.sum_congr rfl fun i hi => by rw [easy i hi]]; norm_num
    have s2 : ∑ i ∈ Finset.range 20, 1 / odds (mixedChance (50 + i)) (mixedPassRight (50 + i)) (mixedPassWrong (50 + i)) = 20 / 171 := by
      simp only [hard]; norm_num
    rw [mixed_sum, s1, s2, log_half]; linarith [log_two_gt_d9]
  · intro h
    have := AISafetyAtlas.Control.ClimbDepth.le_of_prod_soundStep (fun i _ => (hp i).1) (fun i _ => (hp i).2) (fun i _ => ha i) (fun i _ => hb i) (by norm_num) h
    have s1 : ∑ i ∈ Finset.range 50, 1 / (1 + odds (mixedChance i) (mixedPassRight i) (mixedPassWrong i)) = 1 / 2 := by
      rw [Finset.sum_congr rfl fun i hi => by rw [easy i hi]]; norm_num
    have s2 : ∑ i ∈ Finset.range 40, 1 / (1 + odds (mixedChance (50 + i)) (mixedPassRight (50 + i)) (mixedPassWrong (50 + i))) = 40 / 172 := by
      simp only [hard]; norm_num
    rw [mixed_sum, s1, s2, log_half] at this; linarith [log_two_lt_d9]

public theorem pass_example : 0 < pass (95 / 100 : ℝ) (9 / 10) (1 / 10) := pass_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end AISafetyAtlas.Examples.Control.ClimbDepth

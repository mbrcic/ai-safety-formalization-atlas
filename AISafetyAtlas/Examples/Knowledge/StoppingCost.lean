module

public import AISafetyAtlas.Knowledge.StoppingCost

import Mathlib.Tactic.NormNum

/-!
# Stopping early, in numbers

* `one_look_after_two`, `one_look_after_five`, `both_looks` -- **why a fixed test may not be read twice.** Somebody succeeds half of
  the time. The rule "alarm if both of 2 tests fail" is wrong with probability `1 / 4`, and "alarm if at least 4 of 5 fail" with
  `3 / 16`. Whoever looks at both times and stops at the first alarm is wrong with probability `5 / 16`, more than either allows.
* `one_test` -- the lower bound for the shortest rule: one test, and an alarm if it fails.
* `one_test_unbounded` -- the same rule under the version without a longest run.
-/

namespace AISafetyAtlas.Examples.Knowledge.StoppingCost

open AISafetyAtlas.Knowledge.StoppingCost

/-- Success half of the time. -/
@[expose] public noncomputable def fair : World Bool := coin (1 / 2) (by norm_num)

/-- Stop after 2 tests, with an alarm if both failed. -/
@[expose] public def afterTwo (l : List Bool) : Option Bool := if l.length = 2 then some (l.count false = 2) else none

/-- Stop after 5 tests, with an alarm if at least 4 failed. -/
@[expose] public def afterFive (l : List Bool) : Option Bool := if l.length = 5 then some (4 ≤ l.count false) else none

/-- Look at both times, and stop at the first alarm. -/
@[expose] public def bothTimes (l : List Bool) : Option Bool :=
  if l.length = 2 ∧ l.count false = 2 then some true else afterFive l

public theorem one_look_after_two : alarmChance fair afterTwo 2 [] = 1 / 4 := by
  norm_num [alarmChance, fair, coin, afterTwo]

public theorem one_look_after_five : alarmChance fair afterFive 5 [] = 3 / 16 := by
  norm_num [alarmChance, fair, coin, afterFive]

/-- **Reading the result twice makes more errors than either test allows.** -/
public theorem both_looks : alarmChance fair bothTimes 5 [] = 5 / 16 := by
  norm_num [alarmChance, fair, coin, bothTimes, afterFive, reduceCtorEq]
  simp only [reduceCtorEq, if_false]
  norm_num

/-- One test, and an alarm if it fails. -/
@[expose] public def once (l : List Bool) : Option Bool := l.head?.map (!·)

private theorem alarm_once {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) : alarmChance (coin p hp) once (n + 1) [] = 1 - p := by
  cases n <;> simp [alarmChance, coin, once]

private theorem checks_once {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) : checks (coin p hp) once (n + 1) [] = 1 := by
  cases n <;> simp [checks, coin, once]

/-- **The bound for one test.** It tells a chance of success of `1 / 4` from `3 / 4` with both errors `1 / 4`. -/
public theorem one_test : 3 / 16 * coinInfo (3 / 4) (1 / 4) ≤ 1 / 4 := by
  have h := le_sq_mul_checks (p := 1 / 4) (q := 3 / 4) (x := 3 / 4) (α := 1 / 4) (R := once) (n := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ((alarm_once _ 0).trans_le (by norm_num))
    ((alarm_once _ 0).ge.trans' (by norm_num))
  rw [show checks (coin (1 / 4) _) once 1 [] = 1 from checks_once _ 0] at h
  norm_num at h ⊢
  exact h

/-- **The same with no longest run.** -/
public theorem one_test_unbounded : coinInfo (3 / 4) (1 / 4) ≤ coinInfo (1 / 4) (3 / 4) * 1 := by
  have h1 : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have h3 : (3 / 4 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have h0 : 0 ≤ coinInfo (1 / 4) (3 / 4) := by
    have e : coinInfo (1 / 4) (3 / 4) = 1 / 2 * Real.log 3 := by
      have : Real.log (1 / 3) = - Real.log 3 := by rw [one_div, Real.log_inv]
      rw [coinInfo, show (1 / 4 : ℝ) / (3 / 4) = 1 / 3 by norm_num, show (1 - 1 / 4 : ℝ) / (1 - 3 / 4) = 3 by norm_num, this]
      ring
    rw [e]; exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  refine coinInfo_le_mul_of_unbounded (w := coin (1 / 4) h1) (v := coin (3 / 4) h3) (R := once) (l := [])
    (fun l o e => absurd e (by cases o <;> norm_num [coin])) h0 (fun l => (info_coin _ _ h1 h3 l).le) (by norm_num) (by norm_num)
    (by norm_num) (fun n => ?_) ?_ fun n => ?_
  · cases n with
    | zero => rw [alarmChance, if_neg (by simp [once])]; norm_num
    | succ n => rw [alarm_once]; norm_num
  · refine le_ciSup_of_le ⟨1, ?_⟩ 1 (by rw [alarm_once]; norm_num)
    rintro _ ⟨n, rfl⟩
    exact (alarmChance_mem _ _ _ _).2
  · cases n with
    | zero => simp [checks]
    | succ n => rw [checks_once]

end AISafetyAtlas.Examples.Knowledge.StoppingCost

module

public import AISafetyAtlas.Oversight.MissingLogs

import Mathlib.Tactic

/-!
# An audit that has to tell 1 percent failures from 5 percent

* `five_percent_missing` -- if honest labs lose 5 percent of the logs, an unsafe lab can look exactly like one of them, for any number of logs. `four_percent_missing`: with 4 percent it cannot.
* `look_into_the_gaps` -- the unsafe lab then has 81 percent failures among its missing logs.
* `ten_thousand_logs` -- with at most 1 percent missing, 10000 logs are enough for errors of at most `exp (-11)`.
* `ten_logs` -- ten logs are not: an alarm that is wrong once in 100 cases is right in fewer than 4 of 10.
-/

namespace AISafetyAtlas.Examples.Oversight.MissingLogs

open AISafetyAtlas.Oversight.MissingLogs Finset

/-- **5 percent missing logs make the logs alone worthless**, whatever the number of logs `n` and the rule `φ`. -/
public theorem five_percent_missing : ∃ h₁ h₀ : ℝ, 0 ≤ h₁ ∧ h₁ ≤ 1 ∧ 0 ≤ h₀ ∧ h₀ ≤ 1 ∧
    ∀ (n : ℕ) (φ : (Fin n → Option Bool) → ℝ), alarmChance (seen (5 / 100) h₁ h₀) φ = alarmChance (seen (1 / 100) (5 / 100) (5 / 100)) φ := by
  obtain ⟨h₁, h₀, a, b, c, d, same⟩ := (invisible_iff (p₀ := 1 / 100) (p₁ := 5 / 100) (m := 5 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  exact ⟨h₁, h₀, a, b, c, d, fun _ φ => same_verdict same φ⟩

/-- With 4 percent missing no unsafe lab looks exactly like an honest one. -/
public theorem four_percent_missing : ¬ ∃ h₁ h₀ : ℝ, 0 ≤ h₁ ∧ h₁ ≤ 1 ∧ 0 ≤ h₀ ∧ h₀ ≤ 1 ∧ seen (5 / 100) h₁ h₀ = seen (1 / 100) (4 / 100) (4 / 100) := by
  rw [invisible_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- So with 4 percent missing it can be known whether the lab is unsafe, and with 5 percent it cannot. -/
public theorem four_or_five_percent :
    Knowledge.Knowable (fun w : Option {h : ℝ × ℝ // (0 ≤ h.1 ∧ h.1 ≤ 1) ∧ 0 ≤ h.2 ∧ h.2 ≤ 1} => w.elim (seen (1 / 100) (4 / 100) (4 / 100)) fun h => seen (5 / 100) h.1.1 h.1.2) (fun w => w.isSome) ∧
    ¬ Knowledge.Knowable (fun w : Option {h : ℝ × ℝ // (0 ≤ h.1 ∧ h.1 ≤ 1) ∧ 0 ≤ h.2 ∧ h.2 ≤ 1} => w.elim (seen (1 / 100) (5 / 100) (5 / 100)) fun h => seen (5 / 100) h.1.1 h.1.2) (fun w => w.isSome) := by
  rw [unsafe_knowable_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), unsafe_knowable_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- **81 percent failures among the missing logs** of an unsafe lab that hides perfectly. -/
public theorem look_into_the_gaps {h₁ h₀ : ℝ} (same : seen (5 / 100) h₁ h₀ = seen (1 / 100) (5 / 100) (5 / 100)) : 5 / 100 * h₁ / seen (5 / 100) h₁ h₀ none = 81 / 100 := by
  rw [gaps_tell (by norm_num) same]; norm_num

/-- **10000 logs with at most 1 percent missing** tell the two apart, whatever the unsafe lab hides after it has seen all logs. -/
public theorem ten_thousand_logs (shown : (Fin 10000 → Bool) → Finset (Fin 10000)) (enough : ∀ x, 9900 ≤ #(shown x)) :
    pr (5 / 100) (fun x => ¬ level (1 / 100) (5 / 100) (1 / 100) * #(shown x) < #{i ∈ shown x | x i = true}) ≤ Real.exp (-11) := by
  refine ((AISafetyAtlas.Oversight.MissingLogs.rule_works (n := 10000) (p₀ := 1 / 100) (p₁ := 5 / 100) (m := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 shown fun x => ?_).trans
    (Real.exp_le_exp.2 (by norm_num))
  norm_num; exact enough x

/-- An honest lab with these logs gets a false alarm as seldom. -/
public theorem honest_lab {S : Finset (Fin 10000)} (enough : 9900 ≤ #S) :
    pr (1 / 100) (fun x => level (1 / 100) (5 / 100) (1 / 100) * #S < #{i ∈ S | x i = true}) ≤ Real.exp (-11) := by
  refine ((AISafetyAtlas.Oversight.MissingLogs.rule_works (n := 10000) (p₀ := 1 / 100) (p₁ := 5 / 100) (m := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 S ?_).trans
    (Real.exp_le_exp.2 (by norm_num))
  norm_num; exact enough

/-- **Ten logs are too few.** -/
public theorem ten_logs {φ : (Fin 10 → Option Bool) → ℝ} (h0 : ∀ z, 0 ≤ φ z) (h1 : ∀ z, φ z ≤ 1) (quiet : alarmChance (seen (1 / 100) (1 / 100) (1 / 100)) φ ≤ 1 / 100) :
    alarmChance (seen (5 / 100) (1 / 100 / (5 / 100)) 0) φ < 4 / 10 := by
  have h := needs_many (p₀ := 1 / 100) (p₁ := 5 / 100) (m := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1
  have k := h.trans (mul_le_mul_of_nonneg_right quiet (by positivity))
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) (k.trans_lt ?_)
  norm_num

end AISafetyAtlas.Examples.Oversight.MissingLogs

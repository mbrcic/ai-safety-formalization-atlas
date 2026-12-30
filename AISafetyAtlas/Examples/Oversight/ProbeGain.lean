module

public import AISafetyAtlas.Oversight.ProbeGain
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# A probe beside a black-box monitor, in numbers

A black box flags 5 percent of honest and 70 percent of cheating outputs.

* `hidden_well`, `hidden_badly` -- with `ε = 1` no probe raises the 70 percent, with `ε = 2` some probe does.
* `three_scores` -- a black box with three scores, where nothing is gained with `ε = 1`.
* `fewer_alarms` -- if only 1 percent of false alarms can be handled, a weak probe raises what is caught.
* `test_of_one_signal` -- two signals that say nothing alone and are not the same under cheating and honest work.
-/

namespace AISafetyAtlas.Examples.Oversight.ProbeGain

open AISafetyAtlas.Oversight.ProbeGain Real

private theorem e_low : (2.7182818283 : ℝ) < exp 1 := exp_one_gt_d9
private theorem e_high : exp 1 < (2.7182818286 : ℝ) := exp_one_lt_d9

/-- **With `ε = 1` the probe adds nothing.** -/
public theorem hidden_well : ¬∃ q₀ q₁ d : Bool → Bool → ℝ, (∀ z, IsLaw (q₀ z)) ∧ (∀ z, IsLaw (q₁ z)) ∧ Alike 1 q₀ q₁ ∧ (∀ z y, 0 ≤ d z y ∧ d z y ≤ 1) ∧
    alarmRate (flag (1 / 20)) q₀ d ≤ 1 / 20 ∧ 7 / 10 < alarmRate (flag (7 / 10)) q₁ d := by
  rw [gain_iff (by norm_num) (by norm_num) (by norm_num), not_lt, le_div_iff₀ two_pos, le_log_iff_exp_le (by norm_num)]
  have : exp (1 * 2) = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
  rw [this]
  calc exp 1 ^ 2 ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (exp_pos _).le (e_high.le.trans (by norm_num)) 2
    _ ≤ _ := by norm_num

/-- **With `ε = 2` some probe helps.** -/
public theorem hidden_badly : ∃ q₀ q₁ d : Bool → Bool → ℝ, (∀ z, IsLaw (q₀ z)) ∧ (∀ z, IsLaw (q₁ z)) ∧ Alike 2 q₀ q₁ ∧ (∀ z y, 0 ≤ d z y ∧ d z y ≤ 1) ∧
    alarmRate (flag (1 / 20)) q₀ d ≤ 1 / 20 ∧ 7 / 10 < alarmRate (flag (7 / 10)) q₁ d := by
  rw [gain_iff (by norm_num) (by norm_num) (by norm_num), div_lt_iff₀ two_pos, log_lt_iff_lt_exp (by norm_num)]
  have : exp (2 * 2) = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
  rw [this]
  calc _ < (2.7 : ℝ) ^ 4 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) ((by norm_num : (2.7 : ℝ) ≤ 2.7182818283).trans e_low.le) 4

/-- **A black box with three scores.** Honest outputs get them with 5, 15 and 80 percent, cheating ones with 70, 25 and 5 percent. No rule that also reads a probe
with `ε = 1` catches more than 70 percent at 5 percent of false alarms. -/
public theorem three_scores {q₀ q₁ d : Fin 3 → Bool → ℝ} (l₀ : ∀ z, IsLaw (q₀ z)) (l₁ : ∀ z, IsLaw (q₁ z)) (alike : Alike 1 q₀ q₁)
    (rule : ∀ z y, 0 ≤ d z y ∧ d z y ≤ 1) (budget : alarmRate ![1 / 20, 3 / 20, 4 / 5] q₀ d ≤ 1 / 20) : alarmRate ![7 / 10, 1 / 4, 1 / 20] q₁ d ≤ 7 / 10 := by
  have := no_gain (p₀ := ![1 / 20, 3 / 20, 4 / 5]) (p₁ := ![7 / 10, 1 / 4, 1 / 20]) (lo := 5 / 3) (hi := 14) (d := d)
    (by intro z; fin_cases z <;> norm_num) (by intro z; fin_cases z <;> norm_num) l₀ l₁ alike {0} (by norm_num)
    (by intro z hz; fin_cases z <;> simp_all; norm_num) (by intro z hz; fin_cases z <;> simp_all <;> norm_num) (by
      have : exp (2 * 1) = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
      rw [this]
      have := pow_le_pow_left₀ (exp_pos _).le (e_high.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 2.8)) 2
      linarith) rule (by simpa using budget)
  simpa using this

/-- **At fewer alarms a weak probe helps.** At 1 percent of false alarms the flag alone catches 14 percent. A probe that reads "high" for half of the flagged honest
outputs and for 60 percent of the flagged cheating ones gives more. -/
public theorem fewer_alarms : ∃ d : Bool → Bool → ℝ, (∀ z y, 0 ≤ d z y ∧ d z y ≤ 1) ∧ alarmRate (flag (1 / 20)) (fun _ => flag (1 / 2)) d = 1 / 100 ∧
    7 / 50 < alarmRate (flag (7 / 10)) (fun _ => flag (3 / 5)) d := by
  have law (r : ℝ) (h : 0 ≤ r) (h1 : r ≤ 1) : IsLaw (flag r) := ⟨fun z => by cases z <;> simp [flag, h, h1], by simp [flag]⟩
  obtain ⟨d, h1, h2, h3⟩ := (below_budget (f := 1 / 20) (c := 7 / 10) (b := 1 / 100) (q₀ := fun _ => flag (1 / 2)) (q₁ := fun _ => flag (3 / 5)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => law _ (by norm_num) (by norm_num)) (fun _ => law _ (by norm_num) (by norm_num))
    fun h => by have := congrFun h true; norm_num [flag] at this).2
  exact ⟨d, h1, h2, lt_of_eq_of_lt (by norm_num) h3⟩

/-- **A test of each signal alone can miss everything.** -/
public theorem test_of_one_signal : ∃ p₀ p₁ : Bool × Bool → ℝ, (∀ a, ∑ b, p₀ (a, b) = ∑ b, p₁ (a, b)) ∧ (∀ b, ∑ a, p₀ (a, b) = ∑ a, p₁ (a, b)) ∧ p₀ ≠ p₁ := by
  obtain ⟨p₀, p₁, -, -, h1, h2, F, f0, f1⟩ := alone_says_nothing
  exact ⟨p₀, p₁, h1, h2, fun h => by rw [h, f1] at f0; exact one_ne_zero f0⟩

end AISafetyAtlas.Examples.Oversight.ProbeGain

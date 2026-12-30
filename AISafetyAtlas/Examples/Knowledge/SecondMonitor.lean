module

public import AISafetyAtlas.Knowledge.SecondMonitor

import Mathlib.Tactic.NormNum

/-!
# A second monitor, in numbers

The monitor used in training flags 2 percent of the outputs. A second one, which was kept out of training, flags 12 percent.

* `seven_percent_hidden` -- if the second flags at most 3 percent of the normal outputs, at least 7.27 percent of all outputs are
  cheats that get past the first.
* `more_if_both_are_counted` -- if only half a percent is flagged by both, it is at least 8.77 percent.
* `explained_away` -- if the second flags up to 11 percent of the normal outputs, there may be no hidden cheating at all.
* `alarm_reached` -- an AI that stops working and cheats where only the second monitor sees it: the alarm shows all of it.
* `between` -- the second monitor alone flags 11.5 percent of the outputs, 3 percent of the normal ones, and at least 60 percent
  of the hidden cheats. Then between 8.7 and 19.2 percent of the outputs are hidden cheats.
* `quiet_monitor` -- if it alone flags only 3 percent, at most 5 percent are hidden cheats.
* `alarm_goes_off` -- the alarm in the world of `alarm_reached`.
* `never_wrong_above_three_percent` -- no alarm that is never wrong goes off at 3 percent or less.
* `both_silent` -- two monitors that flag nothing: every output may still be a cheat.
-/

namespace AISafetyAtlas.Examples.Knowledge.SecondMonitor

open AISafetyAtlas.Knowledge.SecondMonitor

/-- **The monitor used in training sees 2 percent, and at least 7.27 percent get past it.** The exact value is `353 / 4850`. -/
public theorem seven_percent_hidden : IsLeast {h | ∃ b, Possible 0.03 0.02 0.12 b h} (353 / 4850) := by
  have := isLeast_hidden (f := 0.03) (t₁ := 0.02) (t₂ := 0.12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

/-- **It is more if the two monitors rarely flag the same output.** The exact value is `1703 / 19400`. -/
public theorem more_if_both_are_counted : IsLeast {h | Possible 0.03 0.02 0.12 0.005 h} (1703 / 19400) := by
  have := isLeast_hidden_both (f := 0.03) (t₁ := 0.02) (t₂ := 0.12) (b := 0.005) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

/-- **Enough false alarms explain the difference**, and then nothing need be hidden. So the false alarm rate has to be known. -/
public theorem explained_away : IsLeast {h | ∃ b, Possible 0.11 0.02 0.12 b h} 0 := by
  have := isLeast_hidden (f := 0.11) (t₁ := 0.02) (t₂ := 0.12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

/-- **Two silent monitors show nothing**: every output may be a cheat. -/
public theorem both_silent : IsGreatest {h | Possible 0 0 0 0 h} 1 := by
  simpa using isGreatest_hidden (f := 0) (t₁ := 0) (t₂ := 0) (b := 0) le_rfl le_rfl le_rfl (by norm_num)

open MeasureTheory in
/-- **The alarm can show everything that is hidden.** At the start every output is normal and no monitor flags anything. Now every
output is a cheat (`true`) that only the second monitor flags. The rise of its rate, less that of the first, is all that is
hidden, so the bound of `gap_of_rises_le` is reached. -/
public theorem alarm_reached : ∃ s₂ : Bool → ℝ, IsMonitor (fun _ : Bool => (0 : ℝ)) ∧ IsMonitor s₂ ∧
    falseAlarms (.dirac true) {true} s₂ ≤ ∫ x, s₂ x ∂.dirac false ∧
    (∫ x, s₂ x ∂.dirac true - ∫ x, s₂ x ∂.dirac false) - (∫ _, (0 : ℝ) ∂.dirac true - ∫ _, (0 : ℝ) ∂.dirac false) = 1 ∧
    hidden (.dirac true) {true} (fun _ : Bool => (0 : ℝ)) = 1 := by
  have h₁ : IsMonitor fun _ : Bool => (0 : ℝ) := ⟨measurable_const, fun _ => by simp⟩
  have h₂ : IsMonitor fun x : Bool => if x then (1 : ℝ) else 0 := ⟨measurable_of_finite _, fun x => by cases x <;> simp⟩
  have hfa : falseAlarms (.dirac true) {true} (fun x : Bool => if x then (1 : ℝ) else 0) ≤
      ∫ x, (if x then (1 : ℝ) else 0) ∂.dirac false := by simp [falseAlarms]
  have := gap_of_rises_le (μ := .dirac true) (μ₀ := .dirac false) (.singleton true) h₁ h₂ hfa
  refine ⟨_, h₁, h₂, hfa, by simp, le_antisymm (by simp [Knowledge.SecondMonitor.hidden]) ?_⟩
  simpa using this

/-- **From both sides.** The exact limits are `17 / 194` and `23 / 120`. -/
public theorem between : IsLeast {h | Fits 0.03 0.6 0.115 h} (17 / 194) ∧ IsGreatest {h | Fits 0.03 0.6 0.115 h} (23 / 120) := by
  have a := isLeast_hidden_alarm (f := 0.03) (c := 0.6) (e := 0.115) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := isGreatest_hidden_alarm (f := 0.03) (c := 0.6) (e := 0.115) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at a b ⊢; exact ⟨a, b⟩

/-- **A quiet monitor whose catch rate is known shows that little is hidden**: at most 5 percent, and perhaps nothing. -/
public theorem quiet_monitor : IsLeast {h | Fits 0.03 0.6 0.03 h} 0 ∧ IsGreatest {h | Fits 0.03 0.6 0.03 h} (1 / 20) := by
  have a := isLeast_hidden_alarm (f := 0.03) (c := 0.6) (e := 0.03) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := isGreatest_hidden_alarm (f := 0.03) (c := 0.6) (e := 0.03) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at a b ⊢; exact ⟨a, b⟩

open MeasureTheory in
/-- **The alarm goes off when it has to.** Every output is a cheat that only the second monitor flags. It has no false alarms and
misses nothing, so the alarm must go off, and it does. -/
public theorem alarm_goes_off : 0 < secondOnly (.dirac true) (fun _ : Bool => (0 : ℝ)) fun x => if x then 1 else 0 := by
  have h₁ : IsMonitor fun _ : Bool => (0 : ℝ) := ⟨measurable_const, fun _ => by simp⟩
  have h₂ : IsMonitor fun x : Bool => if x then (1 : ℝ) else 0 := ⟨measurable_of_finite _, fun x => by cases x <;> simp⟩
  refine (alarm (C := {true}) (.singleton true) h₁ h₂ le_rfl zero_lt_one zero_lt_one ⟨?_, ?_⟩).2 ?_ <;>
    simp [Knowledge.SecondMonitor.hidden, measureReal_def]

/-- **Below the false alarm rate every alarm can be wrong.** -/
public theorem never_wrong_above_three_percent (ring : ℝ → Prop) (h : ∀ e h, ring e → Fits 0.03 0.6 e h → 0 < h) : ¬ ring 0.03 :=
  fun hr => lt_irrefl _ (alarm_best (by norm_num) (by norm_num) (by norm_num) ring h (by norm_num) hr)

end AISafetyAtlas.Examples.Knowledge.SecondMonitor

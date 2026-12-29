module

public import AISafetyAtlas.Knowledge.SkippedTests

import Mathlib.Tactic

/-!
# A study in which the skipped tests hide the loss

Without AI everybody passes the test and takes it. With AI everybody would fail and nobody takes it.

* `hides_all` -- the hidden part is the whole loss.
* `another_world` -- there is a world with the same data and no loss.
* `never_too_high` -- the bound of the study is still right.
* `complete_study_finds_it` -- if everybody takes the test, 1500 people show the loss with a chance of more than 95 percent.
-/

namespace AISafetyAtlas.Examples.Knowledge.SkippedTests

open AISafetyAtlas.Knowledge.SkippedTests

/-- Everybody who practised with AI would fail and skips. -/
@[expose] public def silent : World :=
  ⟨fun _ => 0, fun _ => 1, fun _ => false, fun _ => true, fun _ => by norm_num, fun _ => by norm_num⟩

/-- The same people, and all of them take the test. -/
@[expose] public def complete : World :=
  ⟨fun _ => 0, fun _ => 1, fun _ => true, fun _ => true, fun _ => by norm_num, fun _ => by norm_num⟩

/-- The skipped tests hide the whole loss. -/
public theorem hides_all (h : List Bool) : silent.loss h = 1 ∧ silent.hidden h = 1 := by simp [World.loss, World.hidden, silent]

/-- **A world without any loss gives the same data**, and each alarm is as likely there. -/
public theorem another_world : (∃ W : World, W.seen = silent.seen ∧ ∀ h, W.loss h = 0) ∧
    ∃ W : World, (∀ h, W.loss h = 0) ∧ ∀ (alarm : (Bool → List Bool → Option ℝ) → List Bool → Prop) (n : ℕ), ever (alarm W.seen) n [] = ever (alarm silent.seen) n [] := by
  obtain ⟨W, e, h⟩ := same_data silent
  obtain ⟨W', h', a⟩ := no_rule silent
  exact ⟨⟨W, e, fun x => by rw [h, (hides_all x).1, (hides_all x).2, sub_self]⟩, W', fun x => by rw [h', (hides_all x).1, (hides_all x).2, sub_self], a⟩

/-- The bound is too high at some look with a chance of at most 5 percent. -/
public theorem never_too_high (n : ℕ) : ever (fun h => total (fun _ h => silent.loss h) h < bound (1 / 20) (1 / 10) silent.seen h) n [] ≤ 1 / 20 :=
  valid silent (by norm_num) (by norm_num) n

private theorem total_one (h : List Bool) : total (fun _ h => complete.loss h - complete.hidden h) h = h.length := by
  induction h with
  | nil => simp [total]
  | cons a h ih => rw [total, ih]; simp [World.loss, World.hidden, complete]

/-- **With all tests taken the loss is found:** the margin is half of it, and 1500 people are enough. -/
public theorem complete_study_finds_it : after (fun h => bound (1 / 20) (1 / 2) complete.seen h ≤ (1500 : ℕ) * (1 / 2)) 1500 [] ≤ Real.exp (-(1500 / 128)) := by
  refine (found complete (by norm_num) ?_ fun h len => ?_).trans_eq (by norm_num)
  · have : Real.log (1 / (1 / 20)) ≤ 1 / (1 / 20) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    norm_num at this ⊢; linarith
  · rw [total_one, len]; norm_num

end AISafetyAtlas.Examples.Knowledge.SkippedTests

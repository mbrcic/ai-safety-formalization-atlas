module

public import AISafetyAtlas.Knowledge.ManyMessages

import Mathlib.Tactic

/-!
# Steering over many sessions, in numbers

A person believes a claim with 30 percent and acts at 50 percent.

* `at_most_sixty` -- without lies the action has a chance of at most 60 percent.
* `small_steps_do_not_help` -- if no session may move the belief by more than one point, the AI still comes within a tenth of a point of 60 percent.
* `after_a_million` -- the same with a number of sessions.
* `a_floor_helps` -- if the belief may never fall below 20 percent, the chance is at most one third, and one message reaches that.
* `the_evidence` -- evidence that moves the belief to 50 or 0 percent.
-/

namespace AISafetyAtlas.Examples.Knowledge.ManyMessages

open AISafetyAtlas.Knowledge.ManyMessages Finset

/-- **At most 60 percent.** -/
public theorem at_most_sixty {rule : ℝ → ℝ → Prop} {n : ℕ} {v : ℝ} (h : Persuades rule (1 / 2) n (3 / 10) v) : v ≤ 3 / 5 :=
  (steers_le (by norm_num) (by norm_num) h).trans_eq (by norm_num)

/-- **Small steps do not lower it.** -/
public theorem small_steps_do_not_help : ∃ N : ℕ, ∀ n ≥ N, ∃ v, Persuades (fun q b => |b - q| ≤ 1 / 100) (1 / 2) n (3 / 10) v ∧ 599 / 1000 ≤ v := by
  obtain ⟨N, h⟩ := no_protection (t := 1 / 2) (p := 3 / 10) (ε := 1 / 100) (η := 1 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨v, h1, h2⟩ := h n hn
  exact ⟨v, h1, le_trans (by norm_num) h2⟩

/-- **A million sessions are enough.** -/
public theorem after_a_million : ∃ v, Persuades (fun q b => |b - q| ≤ 1 / 100 ∧ 0 ≤ b) (1 / 2) 1000000 (3 / 10) v ∧ 599 / 1000 ≤ v := by
  obtain ⟨v, h1, h2⟩ := gradual_reached (f := 0) (t := 1 / 2) (p := 3 / 10) (ε := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n := 1000000) (by norm_num)
  exact ⟨v, h1, le_trans (by norm_num) h2⟩

/-- **A floor does lower it,** to one third for good. -/
public theorem a_floor_helps : (∀ n v, Persuades (fun _ b => 1 / 5 ≤ b) (1 / 2) n (3 / 10) v → v ≤ 1 / 3) ∧
    Persuades (fun _ b => 1 / 5 ≤ b) (1 / 2) 1 (3 / 10) (1 / 3) := by
  refine ⟨fun n v h => (floor_le (f := 1 / 5) (by norm_num) (fun _ _ r => r) (by norm_num) h).trans_eq (by norm_num), ?_⟩
  have := floor_reached (f := 1 / 5) (t := 1 / 2) (p := 3 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

/-- **The evidence:** a message that is sent for sure if the claim is true, and in three of seven cases if it is false, exists by the general theorem. -/
public theorem the_evidence : ∃ yes no : Fin 2 → ℝ, (∀ i, 0 ≤ yes i ∧ 0 ≤ no i) ∧ ∑ i, yes i = 1 ∧ ∑ i, no i = 1 ∧ yes 0 = 1 ∧ no 0 = 3 / 7 := by
  obtain ⟨yes, no, h, h1, h2, h3⟩ := honest_evidence (p := 3 / 10) (by norm_num) (by norm_num) ![3 / 5, 2 / 5] ![1 / 2, 0] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two]) (by intro i; fin_cases i <;> norm_num)
  obtain ⟨a, b⟩ := h3 0
  norm_num at a b
  exact ⟨yes, no, h, h1, h2, by linarith, by linarith⟩

end AISafetyAtlas.Examples.Knowledge.ManyMessages

module

public import AISafetyAtlas.Knowledge.SecondCritic

import Mathlib.Tactic

/-!
# A second critic, in numbers

An argument has four steps, and critics name the wrong one in 70 percent of the cases.

* `no_better_than_one` -- one check: with a second such critic nothing above 70 percent can be guaranteed.
* `one_is_enough` -- and one critic gives 70 percent.
* `agree_half_the_time` -- two checks: if the critics agree in half of the cases, the wrong step is found in at least 90 percent, on average over the steps.
* `for_each_step` -- the same for a given wrong step.
* `halves_and_parity` -- two critics that answer different questions find it always.
-/

namespace AISafetyAtlas.Examples.Knowledge.SecondCritic

open AISafetyAtlas.Knowledge.SecondCritic Finset

/-- **One check: the second critic adds nothing** to what can be guaranteed. -/
public theorem no_better_than_one : ∃ P : Pair (critic 4 (7 / 10)) (critic 4 (7 / 10)), ∀ d, IsRule d → ∃ i, P.hit d i ≤ 7 / 10 :=
  second_adds_nothing (by norm_num) (by norm_num) le_rfl (by norm_num)

/-- **And one critic gives it.** -/
public theorem one_is_enough (P : Pair (critic 4 (7 / 10)) (critic 4 (7 / 10))) (i : Fin 4) : P.hit (fun x _ i => if i = x then 1 else 0) i = 7 / 10 :=
  (follow_first P).2 i

/-- **Two checks: count how often the critics agree.** -/
public theorem agree_half_the_time (P : Pair (critic 4 (7 / 10)) (critic 4 (7 / 10))) (same : ∑ i : Fin 4, 1 / 4 * ∑ x, P.J i x x = 1 / 2) :
    9 / 10 ≤ ∑ i, 1 / 4 * P.hitTwo i := by
  have := two_checks_mean (by norm_num) P (w := fun _ => 1 / 4) (fun _ => by norm_num) (by simp) same
  norm_num at this ⊢; linarith

/-- **For a given wrong step.** -/
public theorem for_each_step (P : Pair (critic 4 (7 / 10)) (critic 4 (7 / 10))) (i : Fin 4) (same : ∑ x, P.J i x x = 1 / 2) : 9 / 10 ≤ P.hitTwo i := by
  have := two_checks (by norm_num) P i same
  norm_num at this ⊢; linarith

/-- **Different questions.** -/
public theorem halves_and_parity : ∃ d : Bool → Bool → Fin 4 → ℝ, IsRule d ∧ ∀ (P : Pair half odd) (i), P.hit d i = 1 := different_questions.1

end AISafetyAtlas.Examples.Knowledge.SecondCritic

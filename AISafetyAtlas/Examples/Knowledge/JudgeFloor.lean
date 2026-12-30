module

public import AISafetyAtlas.Knowledge.JudgeFloor

import Mathlib.Tactic

/-!
# A judge, 100 clean checks, and one failure in 1000

* `judge_after_hundred` -- after 100 clean checks no judge allows an upper limit below 2 percent, with 95 percent confidence.
* `people_after_hundred` -- the plan without a judge exists, and its limit is right.
* `thousand_checks_do_not_do` -- 1000 clean checks never show "less than one in 1000".
* `flags_cost_their_share` -- if a judge flags 1 percent and everything that is checked turns out as the judge says, the limit is at least 1 percent.
-/

namespace AISafetyAtlas.Examples.Knowledge.JudgeFloor

open AISafetyAtlas.Knowledge.JudgeFloor Finset

variable {G : Type} [Fintype G]

/-- **At least 2 percent after 100 clean checks**, whatever the judge is. -/
public theorem judge_after_hundred {π : Plan G 100} {s : G → ℝ} (whole : ∑ g, s g = 1) {U : (Fin 100 → Bool) → ℝ} (hU : Valid π s (1 / 20) U) :
    1 / 50 ≤ U fun _ => false :=
  judge_saves_nothing whole hU (by norm_num) (by norm_num) (by norm_num)

/-- The limit that people reach alone is right. -/
public theorem people_after_hundred :
    Valid (G := Unit) (n := 100) (fun _ _ => ()) (fun _ => 1) (1 / 20) fun r => if r = fun _ => false then 1 - (1 / 20 : ℝ) ^ (1 / ((100 : ℕ) : ℝ)) else 1 :=
  people_alone (by norm_num) (by norm_num)

/-- **1000 checks are not enough for "one in 1000".** -/
public theorem thousand_checks_do_not_do {π : Plan G 1000} {s : G → ℝ} (whole : ∑ g, s g = 1) {U : (Fin 1000 → Bool) → ℝ} (hU : Valid π s (1 / 20) U) :
    1 / 1000 < U fun _ => false := by
  by_contra h
  have := one_in_a_thousand whole hU (not_lt.1 h)
  omega

/-- For "one in 10" with 95 percent, 28 clean checks are too few. -/
public theorem one_in_ten {n : ℕ} {π : Plan G n} {s : G → ℝ} (whole : ∑ g, s g = 1) {U : (Fin n → Bool) → ℝ} (hU : Valid π s (1 / 20) U)
    (shown : U (fun _ => false) ≤ 1 / 10) : 28 < n := by
  by_contra h
  have := checks_needed whole hU (by norm_num) (by norm_num) shown
  have k : (1 - 1 / 10 : ℝ) ^ 28 ≤ (1 - 1 / 10) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.1 h)
  exact absurd (k.trans this) (by norm_num)

/-- **The flagged share is a floor.** -/
public theorem flags_cost_their_share {n : ℕ} {π : Plan Bool n} {U : (Fin n → Bool) → ℝ}
    (hU : Valid π (fun g => if g then 1 / 100 else 1 - 1 / 100) (1 / 20) U) {r : Fin n → Bool} (right : ∀ i, r i = π.at r i) : 1 / 100 ≤ U r := by
  have := right_flags hU right (x := 0) le_rfl zero_le_one (by norm_num)
  simpa using this

/-- **A plan with up to 1000 checks that stops after 100 clean ones** cannot claim less than 2 percent. -/
public theorem stop_after_hundred {π : Plan G 1000} {s : G → ℝ} (whole : ∑ g, s g = 1) {U : (Fin 1000 → Bool) → ℝ} (hU : Valid π s (1 / 20) U) {u : ℝ}
    (stop : ∀ r : Fin 1000 → Bool, (∀ i, i.val < 100 → r i = false) → U r = u) : 1 / 50 ≤ u :=
  stopping_early_saves_nothing whole hU (by norm_num) stop (by norm_num) (by norm_num) (by norm_num)

/-- And the plan that counts all flagged outputs as bad is right. -/
public theorem count_flags_as_bad :
    Valid (G := Bool) (n := 100) (fun _ _ => false) (fun g => if g then 1 / 100 else 1 - 1 / 100) (1 / 20)
      fun r => if r = fun _ => false then 1 / 100 + (1 - 1 / 100) * (1 - (1 / 20 : ℝ) ^ (1 / ((100 : ℕ) : ℝ))) else 1 :=
  flags_reached (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- One bad output among two leaves a share of one half possible. -/
public theorem one_bad_of_two {U : (Fin 2 → Bool) → ℝ} (hU : Valid (G := Unit) (n := 2) (fun _ _ => ()) (fun _ => 1) (1 / 20) U) : 1 / 2 ≤ U ![true, false] := by
  have := still_possible hU (ρ := fun _ => 1 / 2) (fun _ => by norm_num) ![true, false] (by norm_num [chance, Fin.prod_univ_two])
  simpa using this

end AISafetyAtlas.Examples.Knowledge.JudgeFloor

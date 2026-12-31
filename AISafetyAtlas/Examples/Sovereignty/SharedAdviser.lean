module

public import AISafetyAtlas.Sovereignty.SharedAdviser

import Mathlib.Tactic

/-!
# People who are right in 60 percent of the cases, and the AI models that they follow

* `one_in_six` -- the limit is one follower among six voters.
* `hundred_followers` -- 1000 people who judge alone and 100 followers: a wrong majority has a chance of at most `exp (-5)`, whatever the models say.
* `four_hundred_followers` -- with 400 followers of one model that is right in 90 percent of the cases, the majority is right in 90 percent, up to `exp (-20)`.
* `three_models` -- 600 followers split over three such models: still wrong in at least about one case of 1000, since all three can be wrong at once. Counted, it is about 15 of 1000, as two
  wrong models already make it a close call.
* `hundred_small_models` -- a hundred models with one follower each do no harm.
-/

namespace AISafetyAtlas.Examples.Sovereignty.SharedAdviser

open AISafetyAtlas.Sovereignty.SharedAdviser

/-- **More than one in six follows a model:** the limit for people who are right in 60 percent of the cases. -/
public theorem one_in_six {n D : ℝ} : n * (2 * (3 / 5) - 1) < D ↔ n + D < 6 * D := by
  rw [AISafetyAtlas.Sovereignty.SharedAdviser.share]; constructor <;> intro h <;> linarith

/-- **Below the limit** the people who judge alone decide, even if all followers are wrong. -/
public theorem hundred_followers : chance (fun _ : Fin 1000 => (3 / 5 : ℝ)) (fun x => ¬ Fintype.card (Fin 1000) + 100 < 2 * votes (fun _ => 1) x) ≤ Real.exp (-5) := by
  refine (few_followers (H := Fin 1000) (p := 3 / 5) (by norm_num) (D := 100) (by norm_num)).trans ?_
  rw [slip]; exact Real.exp_le_exp.2 (by norm_num)

/-- **Above the limit** the majority is as good as the model, and no better. -/
public theorem four_hundred_followers : |chance (rates (H := Fin 1000) (3 / 5) fun _ : Unit => 9 / 10) (Right (weights fun _ => 400)) - 9 / 10| ≤ Real.exp (-20) := by
  refine (one_model (H := Fin 1000) (p := 3 / 5) (q := 9 / 10) (by norm_num) (by norm_num) (D := 400) (by norm_num)).trans ?_
  rw [slip]; exact Real.exp_le_exp.2 (by norm_num)

/-- **Three models with 200 followers each** can all be wrong at once, and then the majority is. -/
public theorem three_models : chance (rates (H := Fin 1000) (3 / 5) fun _ : Fin 3 => 9 / 10) (Right (weights fun _ => 200)) ≤ 1 - 1 / 1000 * (1 - Real.exp (-80)) := by
  refine (AISafetyAtlas.Sovereignty.SharedAdviser.all_models_wrong (H := Fin 1000) (p := 3 / 5) (by norm_num) (q := fun _ : Fin 3 => 9 / 10) (fun _ => by norm_num) (fun _ => 200) (by norm_num)).trans (le_of_eq ?_)
  rw [slip]; norm_num

/-- **A hundred models with one follower each:** a wrong majority has a chance of at most `exp (-4)`. -/
public theorem hundred_small_models : chance (rates (H := Fin 100) (3 / 5) fun _ : Fin 100 => 3 / 5) (fun x => ¬ Right (weights fun _ => 1) x) ≤ Real.exp (-4) := by
  refine (AISafetyAtlas.Sovereignty.SharedAdviser.majority (H := Fin 100) (p := 3 / 5) (by norm_num) (q := fun _ : Fin 100 => 3 / 5) (fun _ => by norm_num) (fun _ => 1) (by norm_num)).trans ?_
  exact Real.exp_le_exp.2 (by norm_num)

end AISafetyAtlas.Examples.Sovereignty.SharedAdviser

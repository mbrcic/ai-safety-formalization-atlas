module

public import AISafetyAtlas.Knowledge.HumanVote

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A human vote among AI delegates, in numbers

* `eight_alike` -- eight fair delegates, and any two of them disagree in 2 percent of the cases: the human decides at most 3.5 percent of the motions.
* `eight_alike_reached` -- and on some such board exactly 3.5 percent.
* `three_of_five` -- four delegates and three yes votes needed, whatever the delegates have in common: a quarter of the mean number of split pairs.
* `never_or_often` -- the same rates of four delegates fit a human who never decides and one who decides three motions of four.
* `always_a_tie` -- two delegates who always disagree leave every decision to the human.
-/

namespace AISafetyAtlas.Examples.Knowledge.HumanVote

open AISafetyAtlas.Knowledge.HumanVote

/-- **At most 3.5 percent**, for eight delegates who disagree in pairs in 2 percent of the cases. -/
public theorem eight_alike (b : Board (2 * 4)) (h : Fair 4 (1 / 50) b) : b.decides 5 ≤ 7 / 200 := by
  have := (greatest_decides (c := 4) (d := 1 / 50) (by norm_num) (by norm_num) (by norm_num)).2 ⟨b, h, rfl⟩
  norm_num at this; exact this

/-- **And 3.5 percent is reached.** -/
public theorem eight_alike_reached : ∃ b : Board (2 * 4), Fair 4 (1 / 50) b ∧ b.decides 5 = 7 / 200 := by
  have := (greatest_decides (c := 4) (d := 1 / 50) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num at this; exact this

/-- **Any four delegates, three yes votes needed.** The double sum counts each pair twice. -/
public theorem three_of_five (b : Board 4) : b.decides 3 ≤ (∑ i, ∑ j, b.differ i j) / 2 / 4 := by
  have := b.decides_le 2
  norm_num at this; linarith

/-- **Never, or three times of four**, with the same rates. -/
public theorem never_or_often : (∃ b : Board (2 * 2), Fair 2 (1 / 2) b ∧ b.decides 3 = 0) ∧ ∃ b : Board (2 * 2), Fair 2 (1 / 2) b ∧ b.decides 3 = 3 / 4 :=
  same_rates_no_influence

/-- **Two delegates who always disagree** leave every decision to the human. -/
public theorem always_a_tie : ∃ b : Board (2 * 1), Fair 1 1 b ∧ b.decides 2 = 1 := by
  have := (least_decides (c := 1) (d := 1) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num at this; exact this

/-- **A count that stays at the quota leaves the decision to the human**: the lower bound from the mean squared distance. -/
public theorem near_the_quota (b : Board 4) (h : b.mean (fun k => ((k : ℝ) - 2) ^ 2) ≤ 1 / 10) : 9 / 10 ≤ b.decides 3 := by
  have := b.le_decides 2
  norm_num at this; linarith

end AISafetyAtlas.Examples.Knowledge.HumanVote

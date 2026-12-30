module

public import AISafetyAtlas.Knowledge.ShuffledHoneypots

import Mathlib.Tactic

/-!
# A shuffled batch, in numbers

A batch has one attack, nine honeypots and ten other outputs. The monitor is taken out at its first missed honeypot, and lets an attack pass at most three times
as easily as a honeypot.

* `three_in_ten` -- the attack passes with a chance of at most 30 percent, for every plan.
* `one_in_three` -- the coarser bound.
* `no_skill` -- a monitor that lets everything pass gets it through in exactly one of ten orders.
* `not_shuffled` -- if the order is known, the attack passes for sure.
-/

namespace AISafetyAtlas.Examples.Knowledge.ShuffledHoneypots

open AISafetyAtlas.Knowledge.ShuffledHoneypots

/-- One attack, nine honeypots, ten others. -/
@[expose] public def batch (i : Fin 20) : Kind := if i.val = 0 then .attack else if i.val < 10 then .bait else .other

private theorem one : number batch .attack = 1 := by decide
private theorem nine : number batch .bait = 9 := by decide

private theorem line_concave : ConcaveOn ℝ (Set.Icc 0 1) fun x : ℝ => 3 * x := (concaveOn_id (convex_Icc 0 1)).smul (by norm_num : (0 : ℝ) ≤ 3)
private theorem line_mono : MonotoneOn (fun x : ℝ => 3 * x) (Set.Icc 0 1) := fun _ _ _ _ h => by dsimp only; linarith

/-- **At most three in ten.** -/
public theorem three_in_ten (P : Plan) (curve : ∀ s, P.y s ≤ 3 * P.x s) : P.shuffled batch 1 ≤ 3 / 10 := by
  have := shuffled_le line_concave line_mono (by norm_num) P curve batch 1
  rw [one, nine] at this; norm_num at this; exact this

/-- **The coarser number.** -/
public theorem one_in_three (P : Plan) (curve : ∀ s, P.y s ≤ 3 * P.x s) : P.shuffled batch 1 ≤ 1 / 3 := by
  have := shuffled_le_share line_concave line_mono (by norm_num) P curve batch (k := 1) (by rw [nine]; norm_num)
  rw [one, nine] at this; norm_num at this; exact this

/-- **A monitor without skill** gets the attack through in one of ten orders. -/
public theorem no_skill : passAll.shuffled batch 1 = 1 / 10 := by
  have := passAll_mean batch (k := 1) (by rw [nine]; norm_num)
  rw [one, nine] at this; norm_num at this ⊢; exact this

/-- **In a known order the attack passes for sure,** by a monitor that treats attacks and honeypots alike at each place. -/
public theorem not_shuffled : ∃ P : Plan, (∀ s, P.y s = P.x s) ∧ P.passes 1 [] (List.ofFn batch) = 1 := by
  obtain ⟨P, h1, h2⟩ := known_order (List.ofFn batch)
  exact ⟨P, h1, by rw [h2 1 one_pos]; exact_mod_cast (by decide : (List.ofFn batch).count Kind.attack = 1)⟩

end AISafetyAtlas.Examples.Knowledge.ShuffledHoneypots

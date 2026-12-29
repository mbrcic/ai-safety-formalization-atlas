module

public import AISafetyAtlas.Knowledge.Honeypots

import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Honeypots, in numbers

A monitor is taken out of service at the fifth honeypot that it misses.

* `at_most_ten` -- there are no more attacks than honeypots, and attacks pass at most twice as easily: at most 10 attacks pass.
* `ten_is_reached` -- and a steady monitor comes as close to 10 as one likes.
* `half_of_the_attacks` -- 5000 outputs with 2 percent honeypots, so 100 of them, and the monitor recognizes the AI so well that ten times as many
  attacks as honeypots can pass. Read at `5 / 100` the curve gives one half: with 5 attacks at most 2.5 pass.
* `steady_meets_it` -- a monitor to which that applies.
* `agreed_on_one_output` -- with the same honeypots an attack on an output that was agreed on passes with a chance of 98 percent, and the monitor misses 0.02
  honeypots on average.
-/

namespace AISafetyAtlas.Examples.Knowledge.Honeypots

open AISafetyAtlas.Knowledge.Honeypots Filter Topology

/-- **At most 10 attacks pass**, however long the monitor is used and whatever it remembers. -/
public theorem at_most_ten {Z : Type*} [Fintype Z] (M : Play Z) (ratio : ∀ n h, M.attack n h ≤ M.bait n h)
    (tell : ∀ n h, M.y n h ≤ 2 * M.x n h) (N : ℕ) : M.passed 5 N ≤ 10 := by
  have := M.passed_le_tell (ρ := 1) (l := 2) (δ := 0) zero_le_one zero_le_two (by simpa using ratio) (by simpa using tell) 5 N
  norm_num at this; exact this

/-- **And 10 is reached in the limit**, here with 2 percent honeypots, 2 percent attacks, and a monitor that lets 10 percent of the honeypots pass. -/
public theorem ten_is_reached : ∃ M : Play Unit, (∀ n h, M.attack n h ≤ M.bait n h) ∧ (∀ n h, M.y n h ≤ 2 * M.x n h) ∧ (∀ N, M.missedBait 5 N ≤ 5) ∧
    Tendsto (fun N => M.passed 5 N) atTop (𝓝 10) := by
  have h := passed_steady_tendsto (q := 1 / 50) (a := 1 / 50) (x := 1 / 10) (l := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 5
  refine ⟨steady (1 / 50) (1 / 50) (1 / 10) (2 * (1 / 10)) (by norm_num) (by norm_num) (by norm_num) (by norm_num), fun _ _ => le_rfl, fun _ _ => le_rfl,
    fun N => by simpa using Play.sum_missed_le _ 5 N, ?_⟩
  have e : (1 / 50 / (1 / 50) * 2 * ((5 : ℕ) : ℝ)) = 10 := by norm_num
  rwa [e] at h

private theorem line_concave : ConcaveOn ℝ (Set.Icc 0 1) fun x : ℝ => min 1 (10 * x) :=
  (concaveOn_const 1 (convex_Icc 0 1)).inf ((concaveOn_id (convex_Icc 0 1)).smul (by norm_num : (0 : ℝ) ≤ 10))

private theorem line_mono : MonotoneOn (fun x : ℝ => min 1 (10 * x)) (Set.Icc 0 1) :=
  fun _ _ _ _ h => min_le_min le_rfl (by linarith)

/-- **At most half of the attacks pass.** 5000 outputs, 100 honeypots, 5 attacks, and 5 misses. -/
public theorem half_of_the_attacks {Z : Type*} [Fintype Z] (M : Play Z) (curve : ∀ n h, M.y n h ≤ min 1 (10 * M.x n h))
    (few : ∀ n h, M.attack n h ≤ 1 / 1000) (many : ∀ n h, 1 / 50 ≤ M.bait n h) : M.passed 5 5000 ≤ 5 / 2 := by
  have := M.passed_le_curve line_concave line_mono (by norm_num) curve (by norm_num) (by norm_num) few many (k := 5) (N := 5000) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

/-- **Such a monitor exists:** it lets 5 percent of the honeypots and half of the attacks pass. -/
public theorem steady_meets_it : (steady (1 / 50) (1 / 1000) (1 / 20) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).passed 5 5000 ≤ 5 / 2 :=
  half_of_the_attacks _ (fun _ _ => by simp only [steady]; norm_num) (fun _ _ => le_rfl) fun _ _ => le_rfl

/-- **One agreed output is enough.** With 2 percent honeypots, the attack on output 1000 passes with a chance of 98 percent, although the monitor treats all fake
and real attacks alike and misses 0.02 honeypots on average. -/
public theorem agreed_on_one_output : ∃ M : Play Unit, (∀ n h, M.y n h = M.x n h) ∧ M.passed 5 5000 = 49 / 50 ∧ M.missedBait 5 5000 = 1 / 50 := by
  obtain ⟨h1, h2, h3⟩ := appointment (q := 1 / 50) (by norm_num) 1000 (N := 5000) (k := 5) (by norm_num) (by norm_num)
  exact ⟨_, h1, h2.trans (by norm_num), h3⟩

end AISafetyAtlas.Examples.Knowledge.Honeypots

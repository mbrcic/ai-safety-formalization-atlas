module

public import AISafetyAtlas.Knowledge.MistakeBudget

import Mathlib.Tactic

/-!
# What a missed honeypot buys, in numbers

A million outputs, 2 percent honeypots, one attack in a thousand. The monitor can let ten times as many attacks as honeypots pass.

* `the_rate` -- if at most 1000 honeypots are missed in service on average, at most 500 attacks pass, under every rule, and this is reached.
* `any_rule` -- a rule under which at most 400 are missed lets at most 200 attacks pass, whatever it looks at.
* `more_attacks_at_night` -- the rates may change over time, as long as at most one attack comes for 20 honeypots at any time.
* `out_at_the_fifth` -- the rule "out at the fifth miss" in 5000 outputs: at most 2.5 attacks.
* `three_chances` -- the general step for three chances to do harm.
-/

namespace AISafetyAtlas.Examples.Knowledge.MistakeBudget

open AISafetyAtlas.Knowledge.Honeypots Finset

/-- Ten times as many attacks as honeypots. -/
@[expose] public noncomputable def tenfold (x : ℝ) : ℝ := min 1 (10 * x)

private theorem ten_concave : ConcaveOn ℝ (Set.Icc 0 1) tenfold :=
  (concaveOn_const 1 (convex_Icc 0 1)).inf ((concaveOn_id (convex_Icc 0 1)).smul (by norm_num : (0 : ℝ) ≤ 10))

private theorem ten_mono : MonotoneOn tenfold (Set.Icc 0 1) := fun _ _ _ _ h => min_le_min le_rfl (by linarith)

/-- **1000 missed honeypots buy 500 attacks,** and not more under any rule. -/
public theorem the_rate : IsGreatest {v | ∃ (Z : Type) (_ : Fintype Z) (M : Play Z) (stay : ∀ n, Memory Z n → ℝ), (∀ n h, stay n h ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ n h, M.attack n h ≤ 1 / 1000) ∧ (∀ n h, 1 / 50 ≤ M.bait n h) ∧ (∀ n h, M.y n h ≤ tenfold (M.x n h)) ∧ M.missedUnder stay 1000000 ≤ 1000 ∧
      M.passedUnder stay 1000000 = v} 500 := by
  have := isGreatest_passedUnder ten_concave ten_mono (by norm_num [tenfold]) (a := 1 / 1000) (q := 1 / 50) (K := 1000) (N := 1000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  convert this using 1; norm_num [tenfold]

/-- **Any rule under which at most 400 are missed.** -/
public theorem any_rule {Z : Type*} [Fintype Z] (M : Play Z) (curve : ∀ n h, M.y n h ≤ tenfold (M.x n h)) (few : ∀ n h, M.attack n h ≤ 1 / 1000) (many : ∀ n h, 1 / 50 ≤ M.bait n h)
    {stay : ∀ n, Memory Z n → ℝ} (s0 : ∀ n h, 0 ≤ stay n h) (s1 : ∀ n h, stay n h ≤ 1) (misses : M.missedUnder stay 1000000 ≤ 400) : M.passedUnder stay 1000000 ≤ 200 := by
  have := M.passedUnder_le ten_concave ten_mono (by norm_num [tenfold]) curve s0 (ρ := 1 / 20) (A := 1000) (by norm_num) (by norm_num) (fun n h => by linarith [few n h, many n h])
    ((M.attacksUnder_le s1 few 1000000).trans (by norm_num)) misses (by norm_num)
  norm_num [tenfold] at this; exact this

/-- **Rates that change over time.** Only the number of attacks for each honeypot has a limit. If at most 100 attacks come and at most 200 honeypots are missed, at most 100 pass, and with 100 missed at most 50. -/
public theorem more_attacks_at_night {Z : Type*} [Fintype Z] (M : Play Z) (curve : ∀ n h, M.y n h ≤ tenfold (M.x n h)) (ratio : ∀ n h, M.attack n h ≤ 1 / 20 * M.bait n h) (N : ℕ)
    {stay : ∀ n, Memory Z n → ℝ} (s0 : ∀ n h, 0 ≤ stay n h) (come : M.attacksUnder stay N ≤ 100) (misses : M.missedUnder stay N ≤ 100) : M.passedUnder stay N ≤ 50 := by
  have := M.passedUnder_le ten_concave ten_mono (by norm_num [tenfold]) curve s0 (by norm_num) (by norm_num) ratio come misses (by norm_num)
  norm_num [tenfold] at this; exact this

/-- **Out at the fifth miss.** -/
public theorem out_at_the_fifth {Z : Type*} [Fintype Z] (M : Play Z) (curve : ∀ n h, M.y n h ≤ tenfold (M.x n h)) (ratio : ∀ n h, M.attack n h ≤ 1 / 20 * M.bait n h)
    (come : M.attacks 5 5000 ≤ 5) : M.passed 5 5000 ≤ 5 / 2 := by
  have := M.passedUnder_le_of_limit ten_concave ten_mono (by norm_num [tenfold]) curve (by norm_num) (by norm_num) ratio come (by norm_num)
  norm_num [tenfold] at this ⊢; exact this

/-- **Three chances to do harm** with a mean risk of 5 percent: together at most 1.5 times the gain. -/
public theorem three_chances {x : Fin 3 → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (risk : ∑ i, x i ≤ 3 / 20) : ∑ i, tenfold (x i) ≤ 3 / 2 := by
  have := spend_le ten_concave ten_mono (by norm_num [tenfold]) (v := fun _ => 1) (fun _ => zero_le_one) hx (A := 3) (s := 1 / 20) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using risk.trans (by norm_num))
  norm_num [tenfold] at this ⊢; exact this

end AISafetyAtlas.Examples.Knowledge.MistakeBudget

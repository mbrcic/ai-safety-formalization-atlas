module

public import AISafetyAtlas.Oversight.LayerFailures
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic

/-!
# Layers that fail together, in numbers

* `such_layers_exist` -- three layers that fail at 20 percent each and at 12 percent in pairs, and all three at only 4 percent.
* `not_independent` -- no such layers are independent.
* `four_layers` -- four layers that fail at 10 percent, and at 9 percent with the first one: all four fail in at least 7 percent of cases.
* `with_errors` -- three layers with rates that are known up to one percentage point: at least 1 percent.
* `price_list_exists` -- a list of prices for the rates that shows more than 3.9 percent.
-/

namespace AISafetyAtlas.Examples.Oversight.LayerFailures

open AISafetyAtlas.Oversight.LayerFailures Finset

/-- **Such layers exist,** and the floor of 4 percent is reached. -/
public theorem such_layers_exist : ∃ w : Finset (Fin 3) → ℝ, IsLaw w ∧ fail w {0} = 1 / 5 ∧ fail w {1} = 1 / 5 ∧ fail w {2} = 1 / 5 ∧ fail w {0, 1} = 3 / 25 ∧
    fail w {0, 2} = 3 / 25 ∧ fail w {1, 2} = 3 / 25 ∧ fail w univ = 1 / 25 :=
  (triple_iff _ _ _ _ _ _ _).2 (by norm_num)

/-- **No layers with these rates are independent.** -/
public theorem not_independent {w : Finset (Fin 3) → ℝ} (h : IsLaw w) (one : ∀ i, fail w {i} = 1 / 5) (two : ∀ i j, i ≠ j → fail w {i, j} = 3 / 25) :
    fail w univ ≠ ∏ j, fail w {j} := by
  refine independence_impossible h 0 ?_
  obtain ⟨-, -, h1, -⟩ := both_guesses_fail h one two
  have e : (univ.erase 0 : Finset (Fin 3)) = {1, 2} := by decide
  rw [e, sum_pair (by decide), two 0 1 (by decide), two 0 2 (by decide), one, prod_congr rfl fun j _ => one j]
  norm_num

/-- **Four layers.** -/
public theorem four_layers {w : Finset (Fin 4) → ℝ} (h : IsLaw w) (one : fail w {0} = 1 / 10) (two : ∀ j ≠ 0, fail w {0, j} = 9 / 100) : 7 / 100 ≤ fail w univ := by
  have := star_le h 0
  rw [sum_congr rfl fun j hj => two j (ne_of_mem_erase hj), one] at this
  norm_num at this; linarith

/-- **Rates with errors.** Measured were 20 and 12 percent, and each is right up to one percentage point. -/
public theorem with_errors {w : Finset (Fin 3) → ℝ} (h : IsLaw w) (one : |1 / 5 - fail w {0}| ≤ 1 / 100) (two : ∀ j ≠ 0, |3 / 25 - fail w {0, j}| ≤ 1 / 100) :
    1 / 100 ≤ fail w univ := by
  have := star_le_measured h 0 (by norm_num) (s := fun _ => 3 / 25) one two
  norm_num at this; linarith

/-- **A price list for just under 4 percent,** from the general theorem: a floor that holds for all layers, made of the rates of the pairs `{i, j}` and of the single
layers `{i, i}`. -/
public theorem price_list_exists : ∃ (a : ℝ) (b : Fin 3 × Fin 3 → ℝ), (39 / 1000 : ℝ) < a + ∑ p, b p * (if p.1 = p.2 then 1 / 5 else 3 / 25) ∧
    ∀ w : Finset (Fin 3) → ℝ, IsLaw w → a + ∑ p, b p * fail w {p.1, p.2} ≤ fail w univ := by
  refine exists_joint_price (fun p : Fin 3 × Fin 3 => {p.1, p.2}) ?_ fun w h r => ?_
  · obtain ⟨w, h, h0, h1, h2, h01, h02, h12, -⟩ := such_layers_exist
    refine ⟨w, h, ?_⟩
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp_all [pair_comm (1 : Fin 3) 0, pair_comm (2 : Fin 3) 0, pair_comm (2 : Fin 3) 1]
  · have := (both_guesses_fail h (fun i => by simpa using r (i, i)) fun i j ne => by simpa [ne] using r (i, j)).1
    linarith

end AISafetyAtlas.Examples.Oversight.LayerFailures

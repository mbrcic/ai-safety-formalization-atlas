module

public import AISafetyAtlas.Control.ContextPrice

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Three yes-or-no questions and one bit

* `one_bit_costs` -- an agent that keeps one bit of three answers has a price of at least `(2 * log 2 - 3 * log (4 / 3)) / log 3`, about 0.48 wrong answers.
* `keep_one` -- keeping one of the answers costs at most 1 wrong answer.
* `majority_better` -- **keeping the majority costs at most 3/4,** so for decisions it can be better to keep a mixture than the most used answers.
* `one_matters` -- if only the first question matters, keeping its answer is free.
-/

namespace AISafetyAtlas.Examples.Control.ContextPrice

open Finset AISafetyAtlas.Control.PriceOfForgetting AISafetyAtlas.Control.ContextPrice

/-- Any memory of one bit. -/
public theorem one_bit_costs (m : (Fin 3 → Bool) → Bool) : 2 * Real.log 2 - 3 * Real.log (4 / 3) ≤ price (contexts fun _ : Fin 3 => Bool) (wrong fun _ => 1) m * Real.log 3 := by
  have h := price_ge (V := fun _ : Fin 3 => Bool) (f := fun _ => 1) (fun _ => zero_le_one) le_rfl (fun _ => by simp) m (t := 1) (ε := 1 / 4) zero_le_one (by norm_num) (by norm_num)
  rw [show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num, Real.log_inv]
  norm_num at h ⊢
  linarith

/-- Keep the first answer. -/
public theorem keep_one : price (contexts fun _ : Fin 3 => Bool) (wrong fun _ => 1) (fun x (i : ({0} : Finset (Fin 3))) => x i) ≤ 1 := by
  refine (price_keep_le (V := fun _ : Fin 3 => Bool) (f := fun _ => 1) (fun _ => zero_le_one) (v := 2) (fun _ => by simp) {0}).trans (le_of_eq ?_)
  rw [show ({0} : Finset (Fin 3))ᶜ = {1, 2} by decide, sum_pair (by decide)]; norm_num

/-- The answer that is given at least twice. -/
@[expose] public def majority (x : Fin 3 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

/-- Keep the majority, and answer every question with it. -/
public theorem majority_better : price (contexts fun _ : Fin 3 => Bool) (wrong fun _ => 1) majority ≤ 3 / 4 := by
  refine ((price_isLeast (contexts fun _ : Fin 3 => Bool) (wrong fun _ => 1) majority).2 ⟨fun b _ => b, rfl⟩).trans ?_
  have l : 0 ≤ least (contexts fun _ : Fin 3 => Bool) (wrong fun _ => 1) := sum_nonneg fun x _ => le_inf' _ _ fun r _ => sum_nonneg fun s _ =>
    mul_nonneg (by rw [contexts]; split_ifs <;> positivity) (sum_nonneg fun i _ => by split_ifs <;> norm_num)
  have c : ∑ x : Fin 3 → Bool, cost (contexts fun _ : Fin 3 => Bool) (wrong fun _ => 1) x (fun _ => majority x) = 3 / 4 := by
    have n : ∑ x : Fin 3 → Bool, ∑ i, (if majority x = x i then 0 else 1) = 6 := by decide
    have e : ∀ x : Fin 3 → Bool, cost (contexts fun _ : Fin 3 => Bool) (wrong fun _ => 1) x (fun _ => majority x) = 8⁻¹ * ((∑ i, if majority x = x i then 0 else 1 : ℕ) : ℝ) := fun x => by
      simp [cost, contexts, wrong]
    simp only [e, ← mul_sum]
    rw [← Nat.cast_sum, n]; norm_num
  change ∑ x : Fin 3 → Bool, cost (contexts fun _ : Fin 3 => Bool) (wrong fun _ => 1) x (fun _ => majority x) - least (contexts fun _ : Fin 3 => Bool) (wrong fun _ => 1) ≤ 3 / 4
  rw [c]; linarith

/-- Only the first question is asked. -/
public theorem one_matters : price (contexts fun _ : Fin 2 => Bool) (wrong ![1, 0]) (fun x => x 0) = 0 :=
  (price_eq_zero_iff_answers (V := fun _ : Fin 2 => Bool) (fun i => by fin_cases i <;> norm_num) _).2 fun x y e i p => by
    fin_cases i
    · exact e
    · norm_num at p

end AISafetyAtlas.Examples.Control.ContextPrice

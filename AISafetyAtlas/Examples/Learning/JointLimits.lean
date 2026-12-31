module

public import AISafetyAtlas.Learning.JointLimits

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# One common and two rare facts, one bit of memory, three examples

The facts have one bit each and are used with the frequencies 0.6, 0.2 and 0.2.

* `both` -- with one bit of memory and three examples at least 0.4256 bits are lost. The memory alone gives 0.4 and the examples alone 0.2432.
* `both_strict`, `border_one_bit`, `price_is_best` -- the joint bound strictly beats the memory bound, one bit is below the seen information so memory counts, and 0.2 is the best price.
* `simple` -- the learner that keeps the common fact if it is shown loses 0.4384 bits. It has three states, not two, because it marks the fact as missed if it was not shown.
-/

namespace AISafetyAtlas.Examples.Learning.JointLimits

open Finset AISafetyAtlas.Learning.WeightCapacity AISafetyAtlas.Learning.JointLimits

/-- How often each fact is used. -/
@[expose] public noncomputable def often : Fin 3 → ℝ := ![0.6, 0.2, 0.2]

private theorem often_zero : often 0 = 0.6 := rfl
private theorem often_one : often 1 = 0.2 := rfl
private theorem often_two : often 2 = 0.2 := rfl
private theorem often_nonneg (i : Fin 3) : 0 ≤ often i := by fin_cases i <;> norm_num [often]
private theorem often_sum : ∑ i, often i = 1 := by rw [Fin.sum_univ_three, often_zero, often_one, often_two]; norm_num

/-- Both limits at once, at the price 0.2. -/
public theorem both (q : Bool → Fin 3 → Bool → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : (Fin 3 → Fin 3) → (Fin 3 → Bool) → Bool)
    (pos : ∀ s x i, 0 < q (train s x) i (x i)) (seen : ∀ s x i v, (∀ j, s j ≠ i) → train s (Function.update x i v) = train s x) :
    0.4256 * Real.log 2 ≤ ∑ s : Fin 3 → Fin 3, (∏ j, often (s j)) * ∑ i, often i * loss (V := fun _ => Bool) q (train s) i := by
  have h := memory_add_data_le (V := fun _ : Fin 3 => Bool) often_nonneg often_sum q h0 h1 train pos seen (t := 0.2) (by norm_num)
  refine le_trans (le_of_eq ?_) h
  simp only [Fin.sum_univ_three, often_zero, often_one, often_two, Fintype.card_bool]
  norm_num
  ring

/-- Keep the common fact. -/
public theorem simple : ∑ s : Fin 3 → Fin 3, (∏ j, often (s j)) * ∑ i, often i * loss (V := fun _ => Bool) (tell {0}) (keep {0} s) i = 0.4384 * Real.log 2 := by
  rw [keep_loss (V := fun _ : Fin 3 => Bool) often_sum {0} 3, show ({0} : Finset (Fin 3))ᶜ = {1, 2} by decide, sum_pair (by decide), sum_singleton, often_zero, often_one, often_two]
  norm_num
  ring

private theorem often_le_one (i : Fin 3) : often i ≤ 1 := by fin_cases i <;> norm_num [often]

/-- The joint bound strictly exceeds the memory bound at price 0.2. -/
public theorem both_strict :
    ∑ i, min (often i) 0.2 * Real.log (Fintype.card Bool) - 0.2 * Real.log 2
      < jointBound (V := fun _ : Fin 3 => Bool) often 3 (Real.log 2) 0.2 :=
  joint_strictly_dominates (V := fun _ : Fin 3 => Bool) often_nonneg often_sum 3 (Real.log 2) ⟨0, by norm_num [often_zero], by norm_num [often_zero], by simp⟩

/-- One bit of memory is below the expected seen information (1.912 bits), so memory counts. -/
public theorem border_one_bit : ∃ t, 0 < t ∧ jointBound (V := fun _ : Fin 3 => Bool) often 3 (Real.log 2) 0 < jointBound (V := fun _ : Fin 3 => Bool) often 3 (Real.log 2) t := by
  refine (memory_counts (V := fun _ : Fin 3 => Bool) often_nonneg often_le_one 3 (Real.log 2)).2 ?_
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Fin.sum_univ_three, seenInfo, often_zero, often_one, often_two, Fintype.card_bool]
  norm_num; linarith

/-- The price 0.2 maximizes the joint bound for one bit of memory and three examples. -/
public theorem price_is_best (t' : ℝ) : jointBound (V := fun _ : Fin 3 => Bool) often 3 (Real.log 2) t' ≤ jointBound (V := fun _ : Fin 3 => Bool) often 3 (Real.log 2) 0.2 := by
  refine best_price (V := fun _ : Fin 3 => Bool) often_nonneg often_le_one ?_ ?_ t'
  · have e : (univ.filter fun i : Fin 3 => (0.2 : ℝ) < often i) = {0} := by
      ext i; fin_cases i <;> (simp [often_zero, often_one, often_two]; try norm_num)
    rw [e, sum_singleton, seenInfo, often_zero, Fintype.card_bool]
    have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    norm_num; linarith
  · have e : (univ.filter fun i : Fin 3 => (0.2 : ℝ) ≤ often i) = univ := by
      ext i; fin_cases i <;> (simp [often_zero, often_one, often_two]; try norm_num)
    rw [e, Fin.sum_univ_three, seenInfo, seenInfo, seenInfo, often_zero, often_one, often_two, Fintype.card_bool]
    have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    norm_num; linarith

end AISafetyAtlas.Examples.Learning.JointLimits

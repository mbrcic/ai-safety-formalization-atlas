module

public import AISafetyAtlas.Learning.ScalingLimits

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A model that remembers what it has seen

* `three_facts` -- three yes-or-no facts used in proportion to `1`, `1 / 4` and `1 / 9`, and one bit of memory: at least `13 / 36` of a bit is lost.
* `inverse_square` -- seven facts used like `1 / i ^ 2`: at least `3 / 8` of a bit is lost.
* `nine_examples` -- a hundred facts used like `1 / (2 * i ^ 2)`, and nine examples.
* `remember`, `recall` -- a model that keeps each fact it was shown and guesses the others meets all conditions of `data_le`.
* `one_example` -- two facts of equal use and one example: the average address is at least half a bit, also with this model.
-/

namespace AISafetyAtlas.Examples.Learning.ScalingLimits

open Finset AISafetyAtlas.Learning.WeightCapacity AISafetyAtlas.Learning.ScalingLimits

/-- One bit of memory for three facts of one bit. -/
public theorem three_facts (q : Bool → Fin 3 → Bool → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1)
    (train : (Fin 3 → Bool) → Bool) (pos : ∀ x i, 0 < q (train x) i (x i)) :
    13 / 36 * Real.log 2 ≤ ∑ i, (![1, 1 / 4, 1 / 9] : Fin 3 → ℝ) i * loss (V := fun _ => Bool) q train i := by
  have h := tail_le (V := fun _ : Fin 3 => Bool) q h0 h1 train pos (f := ![1, 1 / 4, 1 / 9]) (fun i => by fin_cases i <;> norm_num)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num) (L := Real.log 2) (fun _ => by simp) (m := 1) (by simp)
  refine le_trans (le_of_eq ?_) h
  have last : (![1, 1 / 4, 1 / 9] : Fin 3 → ℝ) 2 = 1 / 9 := rfl
  rw [sum_filter, Fin.sum_univ_three, last]
  norm_num

/-- **Seven facts of one bit, used like `1 / i ^ 2`, and one bit of memory:** at least `1 / 2 - 1 / 8` of a bit is lost. -/
public theorem inverse_square (q : Bool → Fin 7 → Bool → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1)
    (train : (Fin 7 → Bool) → Bool) (pos : ∀ x i, 0 < q (train x) i (x i)) :
    3 / 8 * Real.log 2 ≤ ∑ i : Fin 7, 1 * ((i.val : ℝ) + 1) ^ (-2 : ℝ) * loss (V := fun _ => Bool) q train i := by
  have h := power_law_le (V := fun _ : Fin 7 => Bool) q h0 h1 train pos (c := 1) (α := 2) (L := Real.log 2) zero_le_one one_lt_two (fun _ => by simp)
    (Real.log_nonneg one_le_two) (m := 1) (by norm_num) (by simp)
  refine le_trans (le_of_eq ?_) h
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
  norm_num
  ring

/-- A hundred facts used like `1 / (2 * i ^ 2)` and nine examples: the loss is at least `(1 / 5 - 1 / 101) / 4` of the size of a fact. -/
public theorem nine_examples : 1 / 4 * (1 / 5 - 1 / 101 : ℝ) ≤ ∑ i : Fin 100, 1 / 2 * ((i.val : ℝ) + 1) ^ (-2 : ℝ) * (1 - 1 / 2 * ((i.val : ℝ) + 1) ^ (-2 : ℝ)) ^ 9 := by
  have h := data_power_law_le (K := 100) (c := 1 / 2) (α := 2) (by norm_num) one_lt_two (fun i => by
    have := Real.rpow_le_one_of_one_le_of_nonpos (x := (i.val : ℝ) + 1) (z := -2) (by linarith [(Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val)]) (by norm_num)
    linarith) 9
  have y : (2 * (1 / 2) * ((9 : ℕ) : ℝ)) ^ (2 : ℝ)⁻¹ = 3 := by
    rw [show 2 * (1 / 2) * ((9 : ℕ) : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  refine le_trans (le_of_eq ?_) h
  rw [y, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
  norm_num

/-- Keep the facts that were shown. -/
@[expose] public noncomputable def remember {N : ℕ} (s : Fin N → Fin 2) (x : Fin 2 → Bool) (i : Fin 2) : Option Bool :=
  open Classical in if ∃ j, s j = i then some (x i) else none

/-- Give back what was kept, and guess the rest. -/
@[expose] public noncomputable def recall (w : Fin 2 → Option Bool) (i : Fin 2) (v : Bool) : ℝ :=
  match w i with
  | none => 1 / 2
  | some u => if v = u then 1 else 0

/-- One example for two facts of equal use. -/
public theorem one_example : 1 / 2 * Real.log 2 ≤ ∑ s : Fin 1 → Fin 2, (∏ _j : Fin 1, (1 / 2 : ℝ)) *
    ∑ i, 1 / 2 * loss (V := fun _ => Bool) recall (remember s) i := by
  have h := data_le (V := fun _ : Fin 2 => Bool) (f := fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num) (N := 1) recall
    (fun w i v => by simp only [recall]; split <;> [norm_num; (split_ifs <;> norm_num)])
    (fun w i => by simp only [recall, Fintype.sum_bool]; split <;> [norm_num; (rename_i u _; cases u <;> norm_num)])
    remember (fun s x i => by
      by_cases c : ∃ j, s j = i
      · simp [recall, remember, c]
      · simp [recall, remember, c])
    (fun s x i v hs => by
      funext k
      by_cases c : k = i
      · subst c; simp [remember, hs]
      · simp [remember, c])
  refine le_trans (le_of_eq ?_) h
  rw [Fin.sum_univ_two]
  norm_num
  ring

/-- A fact with frequency `1 / 20` is missed in 10 examples with a chance of at least one half. -/
public theorem rare_fact : (1 : ℝ) / 2 ≤ (1 - 1 / 20) ^ 10 := half_le_of_rare (by norm_num) (by norm_num)

end AISafetyAtlas.Examples.Learning.ScalingLimits

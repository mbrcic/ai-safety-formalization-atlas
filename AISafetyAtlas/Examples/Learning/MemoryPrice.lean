module

public import AISafetyAtlas.Learning.MemoryPrice

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three facts of one bit

The facts are used with the frequencies 0.5, 0.3 and 0.2.

* `one_bit`, `two_bits` -- the best loss is 0.5 bits with one bit of memory and 0.2 bits with two. The second bit is worth 0.3, the frequency of the second fact.
* `falling` -- so the price falls from between 0.5 and 0.3 to between 0.3 and 0.2.
* `kept`, `dropped` -- a model with one bit of memory that is within 0.01 bits of the best knows the first fact up to 0.1 bits and loses at least 0.9 bits of the second.
* `more_use` -- if the third fact is used `x`, the best loss with one bit of memory is `0.3 + min x 0.5` bits.
* `less_memory` -- for use like `1 / i`, one bit of memory instead of two costs the price 1/2 for the missing bit.
-/

namespace AISafetyAtlas.Examples.Learning.MemoryPrice

open Finset AISafetyAtlas.Learning.WeightCapacity AISafetyAtlas.Learning.MemoryPrice

/-- How often each fact is used. -/
@[expose] public noncomputable def use : Fin 3 → ℝ := ![0.5, 0.3, 0.2]

private theorem use_zero : use 0 = 0.5 := rfl
private theorem use_one : use 1 = 0.3 := rfl
private theorem use_two : use 2 = 0.2 := rfl
private theorem use_nonneg (i : Fin 3) : 0 ≤ use i := by fin_cases i <;> norm_num [use]

/-- One bit of memory. -/
public theorem one_bit : IsLeast {r | Reach (fun _ : Fin 3 => Bool) use 2 r} (0.5 * Real.log 2) := by
  have h := isLeast_of_price (V := fun _ : Fin 3 => Bool) {0} use use_nonneg (t := 0.4) (by norm_num) (fun i hi => by rw [mem_singleton.1 hi, use_zero]; norm_num)
    fun i hi => by fin_cases i <;> [simp at hi; norm_num [use]; norm_num [use]]
  rw [show ({0} : Finset (Fin 3))ᶜ = {1, 2} by decide, sum_pair (by decide), use_one, use_two, ← add_mul] at h
  norm_num at h ⊢; exact h

/-- Two bits of memory. -/
public theorem two_bits : IsLeast {r | Reach (fun _ : Fin 3 => Bool) use 4 r} (0.2 * Real.log 2) := by
  have h := isLeast_insert (V := fun _ : Fin 3 => Bool) {0} use use_nonneg (j := 1) (by decide) (fun i hi => by rw [mem_singleton.1 hi, use_zero, use_one]; norm_num)
    fun i hi => by fin_cases i <;> [simp at hi; norm_num [use]; norm_num [use]]
  rw [show ({0} : Finset (Fin 3))ᶜ = {1, 2} by decide, sum_pair (by decide), use_one, use_two] at h
  norm_num at h ⊢; exact h

/-- A price for two bits is at most a price for one bit. -/
public theorem falling {t t' : ℝ} (h : ∀ i ∉ ({0} : Finset (Fin 3)), use i ≤ t) (h' : ∀ i ∈ ({0, 1} : Finset (Fin 3)), t' ≤ use i) : t' ≤ t :=
  price_antitone {0} {0, 1} use (fun _ => 1) (fun _ => zero_le_one) h h' (by norm_num)

private theorem at_price : ∑ i, min (use i) 0.4 * Real.log (Fintype.card Bool) - 0.4 * Real.log (Fintype.card Bool) = 0.5 * Real.log 2 := by
  rw [Fin.sum_univ_three, use_zero, use_one, use_two]; norm_num; ring

section Near

variable (q : Bool → Fin 3 → Bool → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : (Fin 3 → Bool) → Bool)
  (pos : ∀ x i, 0 < q (train x) i (x i)) (near : ∑ i, use i * loss (V := fun _ => Bool) q train i ≤ 0.51 * Real.log 2)

include h0 h1 pos near

/-- A model near the best keeps the first fact. -/
public theorem kept : loss (V := fun _ => Bool) q train 0 ≤ 0.1 * Real.log 2 := by
  have h := above_price_le (V := fun _ : Fin 3 => Bool) q h0 h1 train pos use use_nonneg (t := 0.4) (by norm_num) 0
  rw [at_price, use_zero] at h
  linarith

/-- And it drops the second. -/
public theorem dropped : 0.9 * Real.log 2 ≤ loss (V := fun _ => Bool) q train 1 := by
  have h := below_price_le (V := fun _ : Fin 3 => Bool) q h0 h1 train pos use use_nonneg (t := 0.4) (by norm_num) 1
  rw [at_price, use_one, Fintype.card_bool] at h
  push_cast at h
  linarith

end Near

/-- The third fact is used `x` instead of 0.2. -/
public theorem more_use {x : ℝ} (hx : 0 ≤ x) :
    IsLeast {r | Reach (fun _ : Fin 3 => Bool) (Function.update use 2 x) 2 r} (0.3 * Real.log 2 + min x 0.5 * Real.log 2) := by
  have h := isLeast_of_use (V := fun _ : Fin 3 => Bool) {0} use use_nonneg (a := 2) (j := 0) (by decide) (by decide) (fun i hi => by rw [mem_singleton.1 hi])
    (fun i hi _ => by fin_cases i <;> [simp at hi; norm_num [use]; norm_num [use]]) (v := 2) (fun _ => by simp) hx
  rw [show (({0} : Finset (Fin 3))ᶜ).erase 2 = {1} by decide, sum_singleton, use_one, use_zero] at h
  simpa using h

/-- Three facts used like `1 / i`, and one bit of memory. -/
public theorem less_memory {r : ℝ} (h : Reach (fun _ : Fin 3 => Bool) (fun i : Fin 3 => 1 * ((i.val : ℝ) + 1) ^ (-1 : ℝ)) 2 r) : 5 / 6 * Real.log 2 ≤ r := by
  have b := power_law_price (V := fun _ : Fin 3 => Bool) (L := Real.log 2) zero_le_one zero_le_one (fun _ => by simp) (m := 2) (by norm_num) (by norm_num) h
  refine le_trans (le_of_eq ?_) b
  rw [sum_filter, Fin.sum_univ_three]
  norm_num [Real.rpow_neg_one]
  ring

end AISafetyAtlas.Examples.Learning.MemoryPrice

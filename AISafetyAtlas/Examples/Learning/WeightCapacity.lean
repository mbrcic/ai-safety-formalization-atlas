module

public import AISafetyAtlas.Learning.WeightCapacity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two facts and one bit of memory

Two yes-or-no facts, used with the frequencies 0.7 and 0.3, and room for one bit.

* `best_with_one_bit` -- every model has an average address of at least 0.3 bits, and one attains it: it stores the first fact and guesses the second.
* `uniform_bits` -- a model with `k` bits of memory leaves `n - k` of `n` random bits.
* `few_short`, `evens_in_one_weight` -- 4 states give at most 8 texts an address of one bit; and one real weight, read without limits, holds an infinite sequence.
* `honest_answers` -- of all tables of 4 digits, a model with 100 states answers 3 questions without a mistake for at most one table in ten.
* `two_weights_hold`, `two_weights_at_most` -- two weights in `[-1, 1]` that may each move by `1 / 4` hold 16 contents with gaps of 0.6, and never more than 25.
-/

namespace AISafetyAtlas.Examples.Learning.WeightCapacity

open Finset AISafetyAtlas.Learning.WeightCapacity

/-- The use of the two facts. -/
@[expose] public noncomputable def use : Fin 2 → ℝ := ![0.7, 0.3]

/-- Every model with one bit of memory has an average address of at least 0.3 bits. -/
public theorem best_with_one_bit (q : Bool → Fin 2 → Bool → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1)
    (train : (Fin 2 → Bool) → Bool) (pos : ∀ x i, 0 < q (train x) i (x i)) :
    0.3 * Real.log 2 ≤ ∑ i, use i * loss (V := fun _ => Bool) q train i := by
  have h := memory_price_le (V := fun _ : Fin 2 => Bool) q h0 h1 train pos use (fun i => by fin_cases i <;> norm_num [use]) (t := 0.3) (by norm_num)
  refine le_trans (le_of_eq ?_) h
  norm_num [Fin.sum_univ_two, use]

/-- Storing the fact that is used more attains it. -/
public theorem one_bit_attains : ∃ (q : ((i : ({0} : Finset (Fin 2))) → Bool) → Fin 2 → Bool → ℝ) (train : (Fin 2 → Bool) → (i : ({0} : Finset (Fin 2))) → Bool),
    (∀ x i, 0 < q (train x) i (x i)) ∧ ∑ i, use i * loss (V := fun _ => Bool) q train i = 0.3 * Real.log 2 := by
  obtain ⟨q, train, -, -, pos, e⟩ := price_attained (V := fun _ : Fin 2 => Bool) {0} use (t := 0.3)
    (fun i hi => by rw [mem_singleton.1 hi]; norm_num [use]) (fun i hi => by fin_cases i <;> simp_all [use])
  refine ⟨q, train, pos, e.trans ?_⟩
  norm_num [Fin.sum_univ_two, use]

/-- `k` bits of memory leave `n - k` of `n` random bits, in nats. -/
public theorem uniform_bits (n k : ℕ) (q : (Fin k → Bool) → (Fin n → Bool) → ℝ) (h0 : ∀ w x, 0 ≤ q w x) (h1 : ∀ w, ∑ x, q w x ≤ 1)
    (train : (Fin n → Bool) → Fin k → Bool) (pos : ∀ x, 0 < q (train x) x) :
    ((n : ℝ) - k) * Real.log 2 ≤ ∑ x, (2 ^ n : ℝ)⁻¹ * -Real.log (q (train x) x) := by
  have h := entropy_sub_le (fun _ : Fin n → Bool => (2 ^ n : ℝ)⁻¹) (fun _ => by positivity) (by simp) q h0 h1 train pos
  refine le_trans (le_of_eq ?_) h
  simp [Real.log_pow, sub_mul]

/-- With 4 states, at most 8 of the 1,024 texts of ten bits have an address of at most one bit. -/
public theorem few_short (q : Fin 4 → (Fin 10 → Bool) → ℝ) (h0 : ∀ w x, 0 ≤ q w x) (h1 : ∀ w, ∑ x, q w x ≤ 1) (train : (Fin 10 → Bool) → Fin 4) :
    #{x | Real.exp (-Real.log 2) ≤ q (train x) x} ≤ 8 := by
  have h := card_short_le q h0 h1 train (Real.log 2)
  rw [Real.exp_log (by norm_num)] at h
  exact Nat.cast_le.1 (h.trans (by norm_num))

/-- One weight holds the answers to all questions with a yes or no, for example which numbers are even. -/
public theorem evens_in_one_weight : ∃ (read : ℝ → ℕ → Bool) (w : ℝ), w ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ n, read w n = decide (n % 2 = 0) := by
  obtain ⟨read, h⟩ := one_weight_suffices
  obtain ⟨w, hw, e⟩ := h fun n => decide (n % 2 = 0)
  exact ⟨read, w, hw, fun n => by rw [e]⟩

/-- Three answers without a mistake, with 100 states. -/
public theorem honest_answers (a : Fin 100 → Fin 4 → Option (Fin 10)) (train : (Fin 4 → Fin 10) → Fin 100) :
    #{x : Fin 4 → Fin 10 | 3 ≤ #{i | a (train x) i ≠ none} ∧ #{i | a (train x) i ≠ none ∧ a (train x) i ≠ some (x i)} ≤ 0} ≤ 1000 := by
  have h := answered_le (K := 4) (v := 10) (by norm_num) a le_rfl zero_le_one 3 0 train
  rw [pow_zero, mul_one] at h
  exact Nat.cast_le.1 (h.trans (by norm_num))

/-- Sixteen contents fit in two weights and survive changes of `1 / 4`. -/
public theorem two_weights_hold : ∃ (read : (Fin 2 → ℝ) → Fin 16) (write : Fin 16 → Fin 2 → ℝ),
    (∀ t p, |write t p| ≤ 1) ∧ ∀ t w, (∀ p, |w p - write t p| ≤ 1 / 4) → read w = t :=
  exists_robust (s := 0.6) (m := 4) (by norm_num) (by norm_num) (by norm_num) (by simp)

/-- No more than 25 contents survive them. -/
public theorem two_weights_at_most {T : Type*} [Fintype T] (read : (Fin 2 → ℝ) → T) (write : T → Fin 2 → ℝ) (range : ∀ t p, |write t p| ≤ 1)
    (robust : ∀ t w, (∀ p, |w p - write t p| ≤ 1 / 4) → read w = t) : Fintype.card T ≤ 25 := by
  have h := card_le_of_robust (by norm_num) read write range robust
  norm_num at h
  exact h

/-- One yes-or-no fact in one weight: the sign gives the answer with the chance 3/4. -/
@[expose] public noncomputable def sign (w : Unit → ℝ) (_ : Unit) (v : Bool) : ℝ := if v = decide (0 < w ()) then 3 / 4 else 1 / 4

/-- With weights 1 and -1 and changes of at most `1 / 2`, no address rises, so the capacity bound of `log 3` applies. -/
public theorem sign_saves : ∑ i ∈ (univ : Finset Unit), (Real.log (Fintype.card Bool) - loss (V := fun _ => Bool) sign (fun x _ => if x () then 1 else -1) i) ≤ Real.log 3 := by
  have h := saving_le_of_precision (V := fun _ : Unit => Bool) (P := Unit) (A := 1) (δ := 1 / 2) (η := 0) (by norm_num) sign
    (fun w i v => by simp only [sign]; split_ifs <;> norm_num) (fun w i => by simp only [sign, Fintype.sum_bool]; by_cases c : 0 < w () <;> norm_num [c])
    (fun x _ => if x () then 1 else -1) (fun x p => by split_ifs <;> norm_num) (fun x w near i => by
      have n := abs_le.1 (near ())
      cases hx : x ()
      · simp only [hx] at n
        have : ¬ 0 < w () := by norm_num at n; linarith [n.2]
        norm_num [sign, hx, this]
      · simp only [hx] at n
        have : 0 < w () := by norm_num at n; linarith [n.1]
        norm_num [sign, hx, this]) univ
  norm_num at h ⊢
  exact h

end AISafetyAtlas.Examples.Learning.WeightCapacity

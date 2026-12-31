module

public import AISafetyAtlas.Learning.SharedRules

import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Three texts and two rules, and texts whose rules grow like a square root

* `rule_first` -- two texts used 0.3 each follow one rule, a third text used 0.4 follows another. With one bit of memory the best model stores the rule, and loses 0.4 bits, although the third text is used most.
* `rule_bound` -- no model with one bit loses less.
* `copies_free` -- two texts that are always equal hold one bit together.
* `square_rules` -- text `i` follows the rule `√i`, rounded down, so `m` texts have about `√m` rules and `β = 1 / 2`. If use falls like `1 / i`, the loss falls at best like `1 / k` in the memory `k`. Independent facts with this use would not give a power at all.
-/

namespace AISafetyAtlas.Examples.Learning.SharedRules

open Finset AISafetyAtlas.Learning.SharedRules

/-- The rule of each text. -/
@[expose] public def rule : Fin 3 → Fin 2 := ![0, 0, 1]

/-- The use of each text. -/
@[expose] public noncomputable def uses : Fin 3 → ℝ := ![0.3, 0.3, 0.4]

private theorem uses_nonneg (a : Fin 3) : 0 ≤ uses a := by fin_cases a <;> norm_num [uses]
private theorem total_zero : ∑ a with rule a = 0, uses a = 0.6 := by
  rw [show (univ.filter fun a => rule a = 0) = {0, 1} by decide, sum_pair (by decide), show uses 0 = 0.3 from rfl, show uses 1 = 0.3 from rfl]; norm_num
private theorem total_one : ∑ a with rule a = 1, uses a = 0.4 := by
  rw [show (univ.filter fun a => rule a = 1) = {2} by decide, sum_singleton]; rfl

/-- Store the rule. -/
public theorem rule_first : ∃ (q : Fin 2 → Fin 3 → Bool → ℝ) (train : (Fin 2 → Bool) → Fin 2), (∀ x a, 0 < q (train x) a (x (rule a))) ∧
    ∑ a, uses a * textLoss (V := fun _ => Bool) rule q train a = 0.4 * Real.log 2 := by
  obtain ⟨q, train, -, -, pos, e⟩ := shared_attained (V := fun _ : Fin 2 => Bool) rule {0} uses uses_nonneg (t := 0.5) (by norm_num)
    (fun i hi => by rw [mem_singleton.1 hi, total_zero]; norm_num) fun i hi => by
      have : i = 1 := by fin_cases i <;> simp_all
      rw [this, total_one]; norm_num
  refine ⟨q, train, pos, e.trans ?_⟩
  rw [show ({0} : Finset (Fin 2))ᶜ = {1} by decide, sum_singleton, total_one]; simp

/-- No model with one bit does better. -/
public theorem rule_bound (q : Bool → Fin 3 → Bool → ℝ) (h0 : ∀ w a v, 0 ≤ q w a v) (h1 : ∀ w a, ∑ v, q w a v ≤ 1) (train : (Fin 2 → Bool) → Bool)
    (pos : ∀ x a, 0 < q (train x) a (x (rule a))) : 0.4 * Real.log 2 ≤ ∑ a, uses a * textLoss (V := fun _ => Bool) rule q train a := by
  have h := shared_price_le (V := fun _ : Fin 2 => Bool) rule (by decide) q h0 h1 train pos uses uses_nonneg (t := 0.5) (by norm_num)
  refine le_trans (le_of_eq ?_) h
  rw [Fin.sum_univ_two, total_zero, total_one]; norm_num

/-- Two copies of one bit. -/
public theorem copies_free : jointEntropy (V := fun _ : Fin 2 => Bool) (made Bool fun _ : Fin 2 => (0 : Fin 1)) univ = Real.log 2 := by
  rw [jointEntropy_made, show (univ : Finset (Fin 2)).image (fun _ => (0 : Fin 1)) = {0} by decide]; simp

/-- The rule of text `i` is the root of `i`, rounded down. -/
@[expose] public def root (K : ℕ) (i : Fin K) : Fin K := ⟨Nat.sqrt i, (Nat.sqrt_le_self _).trans_lt i.2⟩

/-- Rules that grow like a square root. -/
public theorem square_rules {K : ℕ} {W : Type*} [Fintype W] [Nonempty W] (hW : 1 < Fintype.card W) (q : W → Fin K → Bool → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v)
    (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : (Fin K → Bool) → W) (pos : ∀ x i, 0 < q (train x) i (x i)) :
    Real.log (Fintype.card W) * (1 * ((2 * Real.log (Fintype.card W) / Real.log 2) ^ (2 : ℝ) + 1) ^ (-1 : ℝ) - 1 * ((K : ℝ) + 1) ^ (-1 : ℝ))
      ≤ ∑ i : Fin K, 1 * ((i.val : ℝ) + 1) ^ (-1 : ℝ) * meanLoss (V := fun _ => Bool) (made Bool (root K)) q train i := by
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have law := made_isLaw (B := Bool) (root K)
  have h := shared_power_le (V := fun _ : Fin K => Bool) law.1 law.2 q h0 h1 train pos (c := 1) (α := 1) (β := 1 / 2) zero_le_one zero_le_one (by norm_num) l2 (fun j hj => by
    rw [jointEntropy_made, Fintype.card_bool, mul_comm, Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_right ?_ l2.le
    have c : Nat.sqrt j + 1 ≤ #((univ.filter fun i : Fin K => i.val ≤ j).image (root K)) := by
      rw [← card_range (Nat.sqrt j + 1), ← card_image_of_injective ((univ.filter fun i : Fin K => i.val ≤ j).image (root K)) Fin.val_injective]
      refine card_le_card fun r hr => ?_
      have hr' : r ≤ Nat.sqrt j := by have := mem_range.1 hr; omega
      have rr : r * r ≤ j := Nat.le_sqrt.1 hr'
      exact mem_image.2 ⟨root K ⟨r * r, rr.trans_lt hj⟩, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, rr⟩), by simp [root, Nat.sqrt_eq]⟩
    rw [← Real.sqrt_eq_rpow]
    refine le_trans (Real.sqrt_le_left (by positivity) |>.2 ?_) (show ((Nat.sqrt j + 1 : ℕ) : ℝ) ≤ _ by exact_mod_cast c)
    exact_mod_cast (Nat.succ_le_iff.2 (Nat.lt_succ_sqrt' j))) hW
  rwa [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num] at h

end AISafetyAtlas.Examples.Learning.SharedRules

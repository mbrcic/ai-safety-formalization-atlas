module

public import AISafetyAtlas.Control.DualUseLimits

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# A tripwire, a memory that is nearly a model, and three outputs

* `two`, `five` -- with 2 exploits and a safe state of chance 1/2, the tripwire loses nothing in the alarm and 1/4 in naming the exploit. With 5 exploits it loses 2/5.
* `two_mixed` -- the reason: with the memory "exploit", every name is wrong for one of the exploits.
* `nearly` -- two signals that say little about two states, and a memory that keeps nothing. The questions "is the state `s`?" have a mean price of 0.005 each, and no task with losses between 0 and 1 has a price above 0.1.
* `no_loss` -- if the signal says nothing about the state, keeping nothing is free in every task.
* `three` -- three outputs with equal chances, a safety score of 1, 0, -1 and a capability score of 1, -1, 0. Their correlation is 1/2. The chances 5/12, 5/12, 1/6 keep the capability and raise the safety by 1/4, which is the most for a change of this size.
* `three_general` -- the same change, from the general theorem. `three_bound` -- the bound for every change.
* `entangled` -- a safety score that is twice the capability score cannot be moved alone.
-/

namespace AISafetyAtlas.Examples.Control.DualUseLimits

open Finset AISafetyAtlas.Control.GoodRegulator AISafetyAtlas.Control.PriceOfForgetting AISafetyAtlas.Control.DualUseLimits

/-! ### Monitors -/

/-- Two exploits. -/
public theorem two : price (exploits 2 (1 / 2)) alarmLoss (tripwire (k := 2)) = 0 ∧ price (exploits 2 (1 / 2)) nameLoss (tripwire (k := 2)) = 1 / 4 := by
  have h := coarse_tripwire_separation (k := 2) (by norm_num) (p := 1 / 2) (by norm_num) (by norm_num)
  norm_num at h ⊢; exact h

/-- Five exploits. -/
public theorem five : Joint (exploits 5 (1 / 2)) ∧ price (exploits 5 (1 / 2)) alarmLoss (tripwire (k := 5)) = 0 ∧ price (exploits 5 (1 / 2)) nameLoss (tripwire (k := 5)) = 2 / 5 := by
  have h := coarse_tripwire_separation (k := 5) (by norm_num) (p := 1 / 2) (by norm_num) (by norm_num)
  norm_num at h ⊢; exact ⟨joint_exploits (by norm_num) (by norm_num) (by norm_num), h⟩

/-- For some value of the memory every name is beaten. -/
public theorem two_mixed : ∃ μ, ∀ r, ∃ x r', tripwire (k := 2) x = μ ∧ cost (exploits 2 (1 / 2)) nameLoss x r' < cost (exploits 2 (1 / 2)) nameLoss x r :=
  (non_dual_use_iff _ _ _).1 (by rw [two.2]; norm_num)

/-- Two signals and two states: each signal makes one state a little more likely. -/
@[expose] public noncomputable def faint (x s : Fin 2) : ℝ := if x = s then 0.3 else 0.2

private theorem faint_joint : Joint faint := ⟨fun x s => by rw [faint]; split_ifs <;> norm_num, by simp [Fin.sum_univ_two, faint]; norm_num⟩

/-- Keep nothing. -/
@[expose] public def nothing {X : Type*} (_ : X) : Fin 1 := 0

private theorem faint_error (s : Fin 2) : modelError faint nothing {s} = 0.01 := by
  fin_cases s <;> simp [modelError, mass, post, on, forget, nothing, faint] <;> norm_num

/-- No task has a high price. -/
public theorem nearly {R : Type*} [Fintype R] [Nonempty R] {ℓ : R → Fin 2 → ℝ} (hℓ : ∀ r s, ℓ r s ∈ Set.Icc (0 : ℝ) 1) : price faint ℓ nothing ≤ 0.1 := by
  have h := price_le_of_singleton_prices faint_joint nothing (ε := fun _ => 0.005) (fun s => by
    have a := average_loss faint_joint.1 nothing {s}
    simp only [price, least_yesNo]
    rw [a, faint_error]; norm_num) hℓ
  have sq : √(2 * (Fintype.card (Fin 2) : ℝ) * ∑ _s : Fin 2, (0.005 : ℝ)) ≤ 0.2 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    simp; norm_num
  linarith

/-- A signal that says nothing: 0.3 and 0.3, or 0.2 and 0.2. -/
@[expose] public noncomputable def blank (x _s : Fin 2) : ℝ := if x = 0 then 0.3 else 0.2

/-- Keeping nothing is free. -/
public theorem no_loss {R : Type*} [Fintype R] [Nonempty R] (ℓ : R → Fin 2 → ℝ) : price blank ℓ nothing = 0 := by
  have w0 : ∀ x s, 0 ≤ blank x s := fun x s => by rw [blank]; split_ifs <;> norm_num
  refine zero_safety_price_implies_zero_capability_price w0 nothing (fun s b _ _ => (price_eq_zero_iff _ _ _).2 fun _ => ?_) ℓ
  -- both signals have the same best answer, since their rows are proportional
  have c : ∀ x r, cost blank (yesNo {s} b (1 - b)) x r = (if x = 0 then 0.3 else 0.2) * (yesNo {s} b (1 - b) r 0 + yesNo {s} b (1 - b) r 1) := fun x r => by
    rw [cost, Fin.sum_univ_two, blank, blank]; ring
  obtain ⟨r, _, hr⟩ := exists_min_image univ (fun r => yesNo {s} b (1 - b) r 0 + yesNo {s} b (1 - b) r 1) (univ_nonempty (α := Fin 2))
  exact ⟨r, fun x _ r' => by rw [c, c]; exact mul_le_mul_of_nonneg_left (hr r' (mem_univ r')) (by split_ifs <;> norm_num)⟩

/-! ### Three outputs -/

/-- Equal chances. -/
@[expose] public noncomputable def even (_ : Fin 3) : ℝ := 1 / 3

/-- The safety score. -/
@[expose] public def safety : Fin 3 → ℝ := ![1, 0, -1]

/-- The capability score. -/
@[expose] public def skill : Fin 3 → ℝ := ![1, -1, 0]

private theorem even_pos (x : Fin 3) : 0 < even x := by norm_num [even]
private theorem even_sum : ∑ x, even x = 1 := by norm_num [even]
private theorem avg_safety : avg even safety = 0 := by simp [avg, even, safety, Fin.sum_univ_three]
private theorem avg_skill : avg even skill = 0 := by simp [avg, even, skill, Fin.sum_univ_three]
private theorem var_safety : covar even safety safety = 2 / 3 := by rw [covar, avg_safety]; simp [even, safety, Fin.sum_univ_three]; norm_num
private theorem var_skill : covar even skill skill = 2 / 3 := by rw [covar, avg_skill]; simp [even, skill, Fin.sum_univ_three]; norm_num
private theorem cov_scores : covar even safety skill = 1 / 3 := by rw [covar, avg_safety, avg_skill]; simp [even, safety, skill, Fin.sum_univ_three]

/-- The correlation is one half. -/
public theorem corr_scores : corr even safety skill = 1 / 2 := by
  rw [corr, cov_scores, var_safety, var_skill, Real.sqrt_mul_self (by norm_num)]; norm_num

/-- The new chances. -/
@[expose] public noncomputable def shifted : Fin 3 → ℝ := ![5 / 12, 5 / 12, 1 / 6]

/-- The numbers of the change. -/
public theorem three : ∑ x, shifted x = 1 ∧ avg shifted skill = avg even skill ∧ avg shifted safety - avg even safety = 1 / 4 ∧
    √(chiSq shifted even * covar even safety safety * (1 - corr even safety skill ^ 2)) = 1 / 4 := by
  have c : chiSq shifted even = 1 / 8 := by simp [chiSq, shifted, even, Fin.sum_univ_three]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [shifted, Fin.sum_univ_three]; norm_num
  · rw [avg_skill]; simp [avg, shifted, skill, Fin.sum_univ_three]
  · rw [avg_safety]; simp [avg, shifted, safety, Fin.sum_univ_three]; norm_num
  · rw [c, var_safety, corr_scores, show (1 / 8 * (2 / 3) * (1 - (1 / 2) ^ 2) : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem residual_values (x : Fin 3) : residual even safety skill x = ![1 / 2, 1 / 2, -1] x := by
  rw [AISafetyAtlas.Control.DualUseLimits.residual, cov_scores, var_skill, avg_safety, avg_skill]
  fin_cases x <;> simp [safety, skill] <;> norm_num

/-- The step 1/2 along the unexplained part of the safety score. -/
public theorem three_general : let q := fun x => even x * (1 + 1 / 2 * residual even safety skill x)
    q = shifted ∧ (∀ x, 0 < q x) ∧ ∑ x, q x = 1 ∧ avg q skill = avg even skill ∧
      avg q safety - avg even safety = √(chiSq q even * covar even safety safety * (1 - corr even safety skill ^ 2)) := by
  refine ⟨?_, capability_neutral_safety_attained even_pos even_sum (by rw [var_safety]; norm_num) (by rw [var_skill]; norm_num) (by norm_num) fun x => ?_⟩
  · funext x
    simp only [residual_values]
    fin_cases x <;> simp [even, shifted] <;> norm_num
  · rw [residual_values]; fin_cases x <;> simp <;> norm_num [abs_lt]

/-- Every change that keeps the capability. -/
public theorem three_bound {q : Fin 3 → ℝ} (q1 : ∑ x, q x = 1) (neutral : avg q skill = 0) : avg q safety ≤ √(chiSq q even * (2 / 3) * (1 - (1 / 2) ^ 2)) := by
  have h := capability_neutral_safety_le (φ := safety) even_pos even_sum (by rw [var_safety]; norm_num) (by rw [var_skill]; norm_num) q1 (neutral.trans avg_skill.symm)
  rwa [avg_safety, sub_zero, var_safety, corr_scores] at h

/-- A safety score that only measures capability. -/
public theorem entangled {q : Fin 3 → ℝ} (q1 : ∑ x, q x = 1) (neutral : avg q skill = avg even skill) : avg q (fun x => 2 * skill x) = avg even fun x => 2 * skill x := by
  have a : avg even (fun x => 2 * skill x) = 0 := by simp [avg, even, skill, Fin.sum_univ_three]
  have v : covar even (fun x => 2 * skill x) (fun x => 2 * skill x) = 8 / 3 := by rw [covar, a]; simp [even, skill, Fin.sum_univ_three]; norm_num
  have c : covar even (fun x => 2 * skill x) skill = 4 / 3 := by rw [covar, a, avg_skill]; simp [even, skill, Fin.sum_univ_three]; norm_num
  refine entangled_safety_collapse even_pos even_sum (by rw [v]; norm_num) (by rw [var_skill]; norm_num) ?_ q1 neutral
  rw [corr, c, v, var_skill, show (8 / 3 * (2 / 3) : ℝ) = (4 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

end AISafetyAtlas.Examples.Control.DualUseLimits

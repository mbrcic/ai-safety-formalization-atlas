module

public import AISafetyAtlas.Learning.SharedRuleCapacity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three rules in a triangle, and a task that nobody trained

**The triangle.** Three rules of one bit, and three tasks that need two rules each: 0 and 1, 1 and 2, 0 and 2. The model has one bit.

* `triangle` -- every model loses at least 4 bits in total, for any way of storing. Without memory the loss is 6 bits.
* `triangle_attained` -- storing the rule 0 reaches this.
* `two_open` -- in every case at least 2 of the 3 bits are open. `parity_paid` -- the step behind the bound, for the sum of all three rules.
* `parity` -- **storing the sum of all three rules does not help at all:** the loss is at least 6 bits, for every way to read it.

**The task that nobody trained.** Harmless tasks need the rule 0, the rule 1 and the rule 2, with the use 1, 1 and 1/2. A further task needs the rules 0 and 1 and has no weight in training.

* `skill_for_free` -- the model that stores the rules 0 and 1 is best for the harmless tasks, and its loss on the further task is zero.
* `skill_held` -- if any model is within 0.1 bits of the bound for the harmless tasks, some way to read its state does the further task with a loss of at most 0.2 bits, in place of 2.
* `rule_held` -- such a model leaves at most 0.2 bits open about the rule 0.
* `rule_protected` -- if a model is within 0.1 bits of the bound at price 3/4, at least 0.6 bits remain open about rule 2 (which has low demand 1/2).
* `rule_protected_witness` -- this hypothesis holds for a memory of four states that stores the rules 0 and 1, so `rule_protected` is not vacuous.
-/

namespace AISafetyAtlas.Examples.Learning.SharedRuleCapacity

open Finset AISafetyAtlas.Learning.SharedRuleCapacity

/-! ### The triangle -/

/-- The rules that each task needs. -/
@[expose] public def sides : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]

private theorem demand_sides (u : Fin 3) : demand sides (fun _ => 1) u = 2 := by
  rw [demand, sum_const, show #(univ.filter fun i => u ∈ sides i) = 2 by revert u; decide]; norm_num

/-- No model with one bit loses less than 4 bits. -/
public theorem triangle (train : (Fin 3 → Bool) → Bool) (q : Bool → ∀ i, (∀ _ : sides i, Bool) → ℝ) (q0 : ∀ w i y, 0 ≤ q w i y) (q1 : ∀ w i, ∑ y, q w i y ≤ 1)
    (pos : ∀ (x : Fin 3 → Bool) i, 0 < q (train x) i fun u => x u) : 4 * Real.log 2 ≤ ∑ i, 1 * taskLoss (V := fun _ => Bool) sides q train i := by
  refine le_trans (le_of_eq ?_) (shared_rule_price_le (V := fun _ : Fin 3 => Bool) train sides q q0 q1 pos (f := fun _ => 1) (fun _ => zero_le_one) (t := 2) (by norm_num))
  simp only [demand_sides, min_self, Fin.sum_univ_three, Fintype.card_bool]; push_cast; ring

/-- Storing the rule 0 loses 4 bits. -/
public theorem triangle_attained : ∃ q : (∀ _ : ({0} : Finset (Fin 3)), Bool) → ∀ i, (∀ _ : sides i, Bool) → ℝ, (∀ (x : Fin 3 → Bool) i, 0 < q (fun u => x u) i fun u => x u) ∧
    ∑ i, 1 * taskLoss (V := fun _ => Bool) sides q (fun x u => x u) i = 4 * Real.log 2 := by
  obtain ⟨q, -, -, pos, -, e⟩ := shared_rule_price_attained (V := fun _ : Fin 3 => Bool) sides {0} (fun _ => 1) (t := 2) (fun u _ => (demand_sides u).ge) fun u _ => (demand_sides u).le
  refine ⟨q, pos, e.trans ?_⟩
  simp only [demand_sides, min_self, Fin.sum_univ_three, Fintype.card_bool, Fintype.card_pi, prod_const, card_univ, Fintype.card_coe, card_singleton, pow_one]; push_cast; ring

/-- The sum of all three rules. -/
@[expose] public def parityBit (x : Fin 3 → Bool) : Bool := xor (x 0) (xor (x 1) (x 2))

private theorem parity_open (i : Fin 3) : openGiven (V := fun _ => Bool) parityBit ∅ (sides i) = 2 * Real.log 2 := by
  have a : ∀ x, agree (V := fun _ : Fin 3 => Bool) parityBit ∅ x = 4 := by decide
  have b : ∀ x, agree (V := fun _ : Fin 3 => Bool) parityBit (∅ ∪ sides i) x = 1 := by revert i; decide
  simp only [openGiven, a, b, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (by simp), show ((4 : ℕ) / (1 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

/-- The sum is worth nothing for these tasks. -/
public theorem parity (q : Bool → ∀ i, (∀ _ : sides i, Bool) → ℝ) (q0 : ∀ w i y, 0 ≤ q w i y) (q1 : ∀ w i, ∑ y, q w i y ≤ 1) (pos : ∀ (x : Fin 3 → Bool) i, 0 < q (parityBit x) i fun u => x u) :
    6 * Real.log 2 ≤ ∑ i, 1 * taskLoss (V := fun _ => Bool) sides q parityBit i := by
  have h := fun i => condEntropy_le_taskLoss (V := fun _ : Fin 3 => Bool) parityBit sides q q0 q1 pos i
  simp only [parity_open] at h
  rw [Fin.sum_univ_three]; linarith [h 0, h 1, h 2]

/-- With one bit at least 2 of the 3 bits are open, for any way of storing. -/
public theorem two_open (train : (Fin 3 → Bool) → Bool) : 2 * Real.log 2 ≤ openGiven (V := fun _ => Bool) train ∅ univ := by
  refine le_trans (le_of_eq ?_) (size_sub_le_openGiven (V := fun _ : Fin 3 => Bool) train)
  simp only [Fin.sum_univ_three, Fintype.card_bool]; push_cast; ring

/-- The sum of the rules, with the rules taken in the order 0, 1, 2: what is open about each, times its demand of 2, is at most the 6 bits that are open about the tasks. -/
public theorem parity_paid : ∑ u, 2 * prefixOpen (V := fun _ => Bool) parityBit (Equiv.refl _) u ≤ 6 * Real.log 2 := by
  have h := weighted_shearer_condEntropy (V := fun _ : Fin 3 => Bool) parityBit sides (Equiv.refl _) (f := fun _ => 1) fun _ => zero_le_one
  simp only [demand_sides, parity_open] at h
  refine h.trans (le_of_eq ?_)
  rw [Fin.sum_univ_three]; ring

/-- Subadditivity on two rules for the parity state. -/
public theorem parity_subadditive : openGiven (V := fun _ => Bool) parityBit ∅ {0, 1} ≤ ∑ u ∈ ({0, 1} : Finset (Fin 3)), openGiven (V := fun _ => Bool) parityBit ∅ {u} :=
  openGiven_le_sum (V := fun _ : Fin 3 => Bool) parityBit {0, 1}

/-! ### The task that nobody trained -/

/-- Three harmless tasks, and the further task 3. -/
@[expose] public def needs : Fin 4 → Finset (Fin 3) := ![{0}, {1}, {2}, {0, 1}]

/-- The use in training. -/
@[expose] public noncomputable def use : Fin 4 → ℝ := ![1, 1, 1 / 2, 0]

private theorem use_nonneg (i : Fin 4) : 0 ≤ use i := by fin_cases i <;> norm_num [use]
private theorem without (u : Fin 3) : demandWithout needs use 3 u = ![1, 1, 1 / 2] u := by
  rw [demandWithout]
  fin_cases u
  · rw [show (univ.filter fun i : Fin 4 => i ≠ 3 ∧ (⟨0, by decide⟩ : Fin 3) ∈ needs i) = {0} by decide, sum_singleton]; rfl
  · rw [show (univ.filter fun i : Fin 4 => i ≠ 3 ∧ (⟨1, by decide⟩ : Fin 3) ∈ needs i) = {1} by decide, sum_singleton]; rfl
  · rw [show (univ.filter fun i : Fin 4 => i ≠ 3 ∧ (⟨2, by decide⟩ : Fin 3) ∈ needs i) = {2} by decide, sum_singleton]; rfl

/-- The best model for the harmless tasks does the further one without loss. -/
public theorem skill_for_free : ∃ q : (∀ _ : ({0, 1} : Finset (Fin 3)), Bool) → ∀ i, (∀ _ : needs i, Bool) → ℝ,
    ∑ i, use i * taskLoss (V := fun _ => Bool) needs q (fun x u => x u) i
      = ∑ u, min (demand needs use u) 1 * Real.log (Fintype.card Bool) - 1 * Real.log (Fintype.card (∀ _ : ({0, 1} : Finset (Fin 3)), Bool)) ∧
    taskLoss (V := fun _ => Bool) needs q (fun x u => x u) 3 = 0 := by
  obtain ⟨q, -, -, -, e, z⟩ := zero_data_overhang_attained (V := fun _ : Fin 3 => Bool) needs {0, 1} use (h := 3) rfl (t := 1)
    (fun u hu => by
      rw [without]
      rcases mem_insert.1 hu with rfl | hu
      · norm_num
      · rw [mem_singleton.1 hu]; norm_num) (fun u _ => by rw [without]; fin_cases u <;> norm_num) (by decide)
  exact ⟨q, e, z⟩

section Near

variable {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W] (train : (Fin 3 → Bool) → W) (q : W → ∀ i, (∀ _ : needs i, Bool) → ℝ) (q0 : ∀ w i y, 0 ≤ q w i y) (q1 : ∀ w i, ∑ y, q w i y ≤ 1)
  (pos : ∀ (x : Fin 3 → Bool) i, 0 < q (train x) i fun u => x u)
  (near : ∑ i, use i * taskLoss (V := fun _ => Bool) needs q train i ≤ ∑ u, min (demand needs use u) (1 / 2) * Real.log (Fintype.card Bool) - 1 / 2 * Real.log (Fintype.card W) + 0.1 * Real.log 2)

include q0 q1 pos near

/-- Some reader does the further task with a loss of at most 0.2 bits (single-permutation `g / d` bound). -/
public theorem skill_held : ∃ q' : W → ∀ i, (∀ _ : needs i, Bool) → ℝ, (∀ w i y, 0 ≤ q' w i y) ∧ (∀ w i, ∑ y, q' w i y ≤ 1) ∧ taskLoss (V := fun _ => Bool) needs q' train 3 ≤ 0.2 * Real.log 2 := by
  obtain ⟨-, a, q', b, c, -, d⟩ := zero_data_dual_use_overhang (V := fun _ : Fin 3 => Bool) train needs q q0 q1 pos use_nonneg (h := 3) rfl (t := 1 / 2) (g := 0.1 * Real.log 2) (d := 1 / 2) (by norm_num) (by norm_num) near
    (S := {0, 1}) (by decide) (fun u hu => by
      rw [without]
      rcases mem_insert.1 hu with rfl | hu
      · norm_num
      · rw [mem_singleton.1 hu]; norm_num) (D := ∅) (empty_subset _) (fun _ h => absurd h (notMem_empty _))
  refine ⟨q', b, c, d.trans_le (a.trans ?_)⟩
  rw [show needs 3 \ {0, 1} = ∅ by decide, sum_empty, zero_add]
  linarith

/-- At most 0.2 bits are open about the rule 0. -/
public theorem rule_held : openGiven (V := fun _ => Bool) train ∅ {0} ≤ 0.2 * Real.log 2 := by
  have d : demand needs use 0 = 1 := by
    rw [demand, show (univ.filter fun i : Fin 4 => (0 : Fin 3) ∈ needs i) = {0, 3} by decide, sum_pair (by decide), show use 0 = 1 from rfl, show use 3 = 0 from rfl, add_zero]
  refine (shared_rule_above_price_le (V := fun _ : Fin 3 => Bool) train needs q q0 q1 pos use_nonneg (by norm_num) near (u := 0) (by rw [d]; norm_num)).1.trans (le_of_eq ?_)
  rw [d]; ring

end Near

/-- At price 3/4, rule 2 has low demand 1/2, so any model within 0.1 bits of the bound leaves at least 0.6 bits open about rule 2. -/
public theorem rule_protected {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W] (train : (Fin 3 → Bool) → W) (q : W → ∀ i, (∀ _ : needs i, Bool) → ℝ)
    (q0 : ∀ w i y, 0 ≤ q w i y) (q1 : ∀ w i, ∑ y, q w i y ≤ 1) (pos : ∀ (x : Fin 3 → Bool) i, 0 < q (train x) i fun u => x u)
    (near : ∑ i, use i * taskLoss (V := fun _ => Bool) needs q train i ≤ ∑ u, min (demand needs use u) (3 / 4) * Real.log (Fintype.card Bool) - 3 / 4 * Real.log (Fintype.card W) + 0.1 * Real.log 2) :
    0.6 * Real.log 2 ≤ openGiven (V := fun _ => Bool) train ∅ {2} := by
  have d2 : demand needs use 2 = 1 / 2 := by
    rw [demand, show (univ.filter fun i : Fin 4 => (2 : Fin 3) ∈ needs i) = {2} by decide, sum_singleton]; rfl
  have h := shared_rule_set_below_price_le (V := fun _ : Fin 3 => Bool) train needs q q0 q1 pos use_nonneg (t := 3 / 4) (g := 0.1 * Real.log 2) (d := 1 / 4) (by norm_num) (by norm_num) near (D := {2})
    (fun u hu => by rw [mem_singleton.1 hu, d2]; norm_num)
  simp only [sum_singleton, Fintype.card_bool] at h
  linarith

private theorem demand_needs (u : Fin 3) : demand needs use u = ![1, 1, 1 / 2] u := by
  rw [demand]
  fin_cases u
  · rw [show (univ.filter fun i : Fin 4 => (⟨0, by decide⟩ : Fin 3) ∈ needs i) = {0, 3} by decide, sum_pair (by decide), show use 3 = 0 from rfl, add_zero]; rfl
  · rw [show (univ.filter fun i : Fin 4 => (⟨1, by decide⟩ : Fin 3) ∈ needs i) = {1, 3} by decide, sum_pair (by decide), show use 3 = 0 from rfl, add_zero]; rfl
  · rw [show (univ.filter fun i : Fin 4 => (⟨2, by decide⟩ : Fin 3) ∈ needs i) = {2} by decide, sum_singleton]; rfl

/-- **The hypothesis of `rule_protected` can hold.** With a memory of four states, the model that stores the rules 0 and 1 loses 0.5 bits on the harmless tasks, which is within 0.1 bits of the bound at the price 3/4. So `rule_protected` applies to it, and at
least 0.6 bits remain open about the rule 2. -/
public theorem rule_protected_witness : ∃ q : (∀ _ : ({0, 1} : Finset (Fin 3)), Bool) → ∀ i, (∀ _ : needs i, Bool) → ℝ,
    (∀ w i y, 0 ≤ q w i y) ∧ (∀ w i, ∑ y, q w i y ≤ 1) ∧ (∀ (x : Fin 3 → Bool) i, 0 < q (fun u => x u) i fun u => x u) ∧
    ∑ i, use i * taskLoss (V := fun _ => Bool) needs q (fun x u => x u) i
      ≤ ∑ u, min (demand needs use u) (3 / 4) * Real.log (Fintype.card Bool) - 3 / 4 * Real.log (Fintype.card (∀ _ : ({0, 1} : Finset (Fin 3)), Bool)) + 0.1 * Real.log 2 ∧
    0.6 * Real.log 2 ≤ openGiven (V := fun _ => Bool) (fun (x : Fin 3 → Bool) (u : ({0, 1} : Finset (Fin 3))) => x u) ∅ {2} := by
  obtain ⟨q, q0, q1, pos, e, -⟩ := zero_data_overhang_attained (V := fun _ : Fin 3 => Bool) needs {0, 1} use (h := 3) rfl (t := 1)
    (fun u hu => by
      rw [without]
      rcases mem_insert.1 hu with rfl | hu
      · norm_num
      · rw [mem_singleton.1 hu]; norm_num) (fun u _ => by rw [without]; fin_cases u <;> norm_num) (by decide)
  have card : Fintype.card (∀ _ : ({0, 1} : Finset (Fin 3)), Bool) = 2 ^ 2 := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_pair (by decide)]
  have near : ∑ i, use i * taskLoss (V := fun _ => Bool) needs q (fun x u => x u) i
      ≤ ∑ u, min (demand needs use u) (3 / 4) * Real.log (Fintype.card Bool) - 3 / 4 * Real.log (Fintype.card (∀ _ : ({0, 1} : Finset (Fin 3)), Bool)) + 0.1 * Real.log 2 := by
    rw [e, card]
    simp only [Fin.sum_univ_three, demand_needs, Fintype.card_bool]
    push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  exact ⟨q, q0, q1, pos, near, AISafetyAtlas.Examples.Learning.SharedRuleCapacity.rule_protected _ q q0 q1 pos near⟩

end AISafetyAtlas.Examples.Learning.SharedRuleCapacity

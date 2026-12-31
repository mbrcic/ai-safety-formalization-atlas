module

public import AISafetyAtlas.Learning.FreeEnergyScaling
public import AISafetyAtlas.Examples.Learning.ScalingLimits
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two facts, ten facts, and parts with one parameter

* `one_example_energy` -- one example for two facts of one bit, used equally often: the free energy is one bit, whatever the facts are.
* `slope` -- the second example adds half a bit.
* `without_memory` -- so a model without memory loses at least one bit.
* `two_examples`, `remember_total` -- a learner that remembers what it saw loses at least the free energy, which is 3/2 bits for two examples.
* `ten_facts` -- ten facts used like `1 / (2 * i ^ 2)`: after 50 examples the free energy is at least `(1 - 1 / e) * 5` bits and at most 11 bits.
* `line`, `line_power_le`, `line_le_power` -- parts with one parameter in `[0, 1]` and the loss `w`, so the learning coefficient is 1. With `K` parts used like `1 / i ^ 2`, the free energy is at most `1 + 4 * √N` for every `K`, and at least a positive
  constant times `√N`, rounded down, as long as there are that many parts.
* `line_fixed` -- two such parts, each used half of the time, have at most `2 * (1 + log N)`.
-/

namespace AISafetyAtlas.Examples.Learning.FreeEnergyScaling

open Finset MeasureTheory AISafetyAtlas.Learning.WeightCapacity AISafetyAtlas.Learning.FreeEnergyScaling

private theorem halves : ∑ _i : Fin 2, (1 / 2 : ℝ) = 1 := by norm_num

/-- One example shows one of the two facts. -/
public theorem one_example_energy (x : Fin 2 → Bool) :
    ∑ s : Fin 1 → Fin 2, (∏ _j : Fin 1, (1 / 2 : ℝ)) * -Real.log (evidence (V := fun _ => Bool) s x) = Real.log 2 := by
  rw [mean_neg_log_evidence (V := fun _ : Fin 2 => Bool) (f := fun _ => 1 / 2) halves x, factEnergy, Fin.sum_univ_two]
  norm_num; ring

/-- The next example adds half a bit. -/
public theorem slope : factEnergy (fun _ : Fin 2 => Bool) (fun _ => 1 / 2) 2 - factEnergy (fun _ : Fin 2 => Bool) (fun _ => 1 / 2) 1 = 1 / 2 * Real.log 2 := by
  rw [factEnergy_succ, Fin.sum_univ_two]; norm_num; ring

/-- A model with a single state. -/
public theorem without_memory (q : Unit → Fin 2 → Bool → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (pos : ∀ i v, 0 < q () i v) :
    Real.log 2 ≤ ∑ i, 1 / 2 * loss (V := fun _ => Bool) q (fun _ => ()) i := by
  have h := factEnergy_sub_le (V := fun _ : Fin 2 => Bool) q h0 h1 (fun _ => ()) (fun x i => pos i _) (f := fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => by norm_num) one_pos
  refine le_trans (le_of_eq ?_) h
  rw [factEnergy, Fin.sum_univ_two]; norm_num; ring

/-- Two examples have a free energy of 3/2 bits. -/
public theorem two_examples : factEnergy (fun _ : Fin 2 => Bool) (fun _ => 1 / 2) 2 = 3 / 2 * Real.log 2 := by
  rw [factEnergy, Fin.sum_univ_two]; norm_num; ring

/-- A learner that remembers what it was shown, over `N` examples that are asked before they are shown. -/
public theorem remember_total (N : ℕ) : factEnergy (fun _ : Fin 2 => Bool) (fun _ => 1 / 2) N ≤ ∑ n ∈ range N, ∑ s : Fin n → Fin 2, (∏ _j : Fin n, (1 / 2 : ℝ)) *
    ∑ i, 1 / 2 * loss (V := fun _ => Bool) ScalingLimits.recall (ScalingLimits.remember s) i := by
  exact factEnergy_le_total (V := fun _ : Fin 2 => Bool) (f := fun _ => 1 / 2) (fun _ => by norm_num) halves N ScalingLimits.recall
    (fun w i v => by simp only [ScalingLimits.recall]; split <;> [norm_num; (split_ifs <;> norm_num)])
    (fun w i => by simp only [ScalingLimits.recall, Fintype.sum_bool]; split <;> [norm_num; (rename_i u _; cases u <;> norm_num)])
    (fun _ => ScalingLimits.remember) (fun n s x i => by
      by_cases c : ∃ j, s j = i
      · simp [ScalingLimits.recall, ScalingLimits.remember, c]
      · simp [ScalingLimits.recall, ScalingLimits.remember, c])
    (fun n s x i v hs => by
      funext k
      by_cases c : k = i
      · subst c; simp [ScalingLimits.remember, hs]
      · simp [ScalingLimits.remember, c])

/-- Ten facts and 50 examples. -/
public theorem ten_facts :
    (1 - Real.exp (-1)) * 5 * Real.log 2 ≤ factEnergy (fun _ : Fin 10 => Bool) (fun i => 1 / 2 * ((i.val : ℝ) + 1) ^ (-2 : ℝ)) 50 ∧
      factEnergy (fun _ : Fin 10 => Bool) (fun i => 1 / 2 * ((i.val : ℝ) + 1) ^ (-2 : ℝ)) 50 ≤ 11 * Real.log 2 := by
  have y : (1 / 2 * ((50 : ℕ) : ℝ)) ^ (2 : ℝ)⁻¹ = 5 := by
    rw [show 1 / 2 * ((50 : ℕ) : ℝ) = (5 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have f1 : ∀ i : Fin 10, 1 / 2 * ((i.val : ℝ) + 1) ^ (-2 : ℝ) ≤ 1 := fun i => by
    have := Real.rpow_le_one_of_one_le_of_nonpos (x := (i.val : ℝ) + 1) (z := -2) (by linarith [(Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val)]) (by norm_num)
    linarith
  have l0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  constructor
  · have h := le_factEnergy_power (V := fun _ : Fin 10 => Bool) (c := 1 / 2) (α := 2) (by norm_num) one_lt_two l0 (fun _ => by simp) f1 50
    rw [y] at h
    norm_num at h ⊢; exact h
  · have h := factEnergy_power_le (V := fun _ : Fin 10 => Bool) (c := 1 / 2) (α := 2) (by norm_num) one_lt_two l0 (fun _ => by simp) f1 (N := 50) (by norm_num)
    rw [y] at h
    norm_num at h ⊢; exact h

/-- The loss of a part with one parameter. -/
@[expose] public def line (w : unitInterval) : ℝ := w

private theorem line_meas : Measurable line := measurable_subtype_coe
private theorem line_nonneg (w : unitInterval) : 0 ≤ line w := w.2.1

private theorem line_volume (ε : ℝ) (h : 0 < ε) (h1 : ε ≤ 1) : 1 * ε ^ (1 : ℝ) ≤ (volume : Measure unitInterval).real {w | line w ≤ ε} := by
  have e : Subtype.val '' {w : unitInterval | line w ≤ ε} = Set.Icc 0 ε := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w.2.1, hw⟩
    · intro hx; exact ⟨⟨x, hx.1, hx.2.trans h1⟩, hx.2, rfl⟩
  rw [Real.rpow_one, one_mul, measureReal_def, unitInterval.volume_def, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, e, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal h.le]

/-- Parts used like `1 / i ^ 2`: at most `1 + 4 * √N`. -/
public theorem line_power_le (K : ℕ) {N : ℝ} (hN : 0 < N) :
    freeEnergy (Measure.pi fun _ : Fin K => (volume : Measure unitInterval)) (fun w => ∑ i, 1 * ((i.val : ℝ) + 1) ^ (-2 : ℝ) * line (w i)) N ≤ 1 + 4 * √N := by
  have h := freeEnergy_power_le (K := K) (volume : Measure unitInterval) line_meas line_nonneg (B := 1) (fun w => w.2.2) one_pos le_rfl zero_le_one line_volume
    (c := 1) (α := 2) one_pos one_lt_two hN
  refine h.trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow, Real.log_one]; norm_num; ring

/-- And at least a positive constant for each of the first `√N` parts. -/
public theorem line_le_power (K : ℕ) {N : ℝ} (hN : 0 < N) : ∃ a : ℝ, 0 < a ∧ a = freeEnergy (volume : Measure unitInterval) line 1 ∧
    (min K ⌊√N⌋₊ : ℕ) * a ≤ freeEnergy (Measure.pi fun _ : Fin K => (volume : Measure unitInterval)) (fun w => ∑ i, 1 * ((i.val : ℝ) + 1) ^ (-2 : ℝ) * line (w i)) N := by
  refine ⟨_, freeEnergy_pos _ line_meas line_nonneg ?_ one_pos, rfl, ?_⟩
  · have e : {w : unitInterval | 0 < line w} = {0}ᶜ := by
      ext w
      exact ⟨fun h k => (lt_irrefl (0 : ℝ)) (by simp [line, Set.mem_singleton_iff.1 k] at h), fun h => lt_of_le_of_ne w.2.1 fun k => h (Subtype.ext k.symm)⟩
    rw [e, measure_compl (measurableSet_singleton _) (measure_ne_top _ _)]
    simp
  · have h := le_freeEnergy_power (K := K) (volume : Measure unitInterval) line_meas line_nonneg (c := 1) (α := 2) one_pos one_lt_two hN
    rwa [one_mul, ← one_div, ← Real.sqrt_eq_rpow] at h

/-- Two parts used equally often: a logarithm. -/
public theorem line_fixed {N : ℝ} (hN : 2 ≤ N) :
    freeEnergy (Measure.pi fun _ : Fin 2 => (volume : Measure unitInterval)) (fun w => ∑ i, 1 / 2 * line (w i)) N ≤ 2 * (1 + Real.log N) := by
  have h := freeEnergy_le_log_of_parts (K := 2) (volume : Measure unitInterval) line_meas line_nonneg one_pos zero_le_one line_volume (f := fun _ => 1 / 2)
    (fun _ => by norm_num) (fun _ => by norm_num) (N := N) (by linarith) fun _ => by linarith
  refine h.trans (le_of_eq ?_)
  rw [Real.log_one]; norm_num

end AISafetyAtlas.Examples.Learning.FreeEnergyScaling

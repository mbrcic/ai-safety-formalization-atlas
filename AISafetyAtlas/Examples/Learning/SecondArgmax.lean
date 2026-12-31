module

public import AISafetyAtlas.Learning.SecondArgmax

import Mathlib.Tactic

/-!
# Examples: a trained network with a known error rate

* `half_plane`, `one_eighth`, `one_eighth_left` -- shares of the full angle for two normal numbers.
* `a_mistake`, `no_mistake` -- one input that the trained network gets wrong, and one that it gets right.
* `trained_worse` -- the trained network is a little worse than one with simple weights.
-/

namespace AISafetyAtlas.Examples.Learning.SecondArgmax

open AISafetyAtlas.Learning.SecondArgmax MeasureTheory Real Set

/-- The upper half of the plane has chance one half. -/
public theorem half_plane : normalPair.real {p | 0 < p.2} = 1 / 2 := by
  rw [normalPair_cone (Θ := Ioo 0 π) (measurableSet_lt measurable_const measurable_snd) measurableSet_Ioo (Ioo_subset_Ioo_left (by linarith [pi_pos])) fun r hr θ hθ => ?_, volume_real_Ioo_of_le pi_pos.le]
  · field_simp; ring
  · simp only [mem_ofPred_eq, mem_Ioo, mul_pos_iff_of_pos_left hr]
    exact ⟨fun k => ⟨not_le.1 fun c => absurd k (not_lt.2 (sin_nonpos_of_nonpos_of_neg_pi_le c hθ.1.le)), hθ.2⟩, fun k => sin_pos_of_pos_of_lt_pi k.1 k.2⟩

/-- The points to the right, between the axis and the diagonal. -/
public theorem one_eighth : normalPair.real {p | 0 < p.1 ∧ 0 * p.1 ≤ p.2 ∧ p.2 ≤ 1 * p.1} = 1 / 8 := by
  rw [normalPair_wedge zero_le_one, arctan_one, arctan_zero]; field_simp; ring

/-- The same to the left. -/
public theorem one_eighth_left : normalPair.real {p | p.1 < 0 ∧ 1 * p.1 ≤ p.2 ∧ p.2 ≤ 0 * p.1} = 1 / 8 := by
  rw [normalPair_wedge_left zero_le_one, arctan_one, arctan_zero]; field_simp; ring

/-- The numbers `1` and `0.9999` are in the narrow strip in which the trained network is wrong. -/
public theorem a_mistake : ¬ trained.IsRight ![1, 0.9999] := by
  rw [trained_not_isRight_iff]; left; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, slopeRight]; norm_num

/-- For `1` and `0.999` it is right. -/
public theorem no_mistake : trained.IsRight ![1, 0.999] := by
  by_contra c
  rw [trained_not_isRight_iff] at c
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, slopeRight, slopeLeft] at c
  norm_num at c

/-- The network with simple weights has a lower error rate. The difference is less than one in ten thousand. -/
public theorem trained_worse : handmade.errorRate < trained.errorRate ∧ trained.errorRate - handmade.errorRate < 1 / 10000 := by
  have := errorRate_trained_mem
  rw [errorRate_handmade]
  exact ⟨lt_trans (by norm_num) this.1, by linarith [this.2, show (1 / 12914 : ℝ) < 1 / 10000 by norm_num]⟩

end AISafetyAtlas.Examples.Learning.SecondArgmax

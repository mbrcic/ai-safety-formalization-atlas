module

public import AISafetyAtlas.Learning.SignSeries
public import AISafetyAtlas.Learning.HeuristicArguments
public import AISafetyAtlas.Control.AdaptiveQuestions
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-!
# Examples: independent fair signs

The signs `f x ω = ±1`, by the coordinates of a sequence of independent fair coins.

* `fair_signs_mean_square` -- for `s = 3/4`, print's series `Σ f(x) / (x + 1)^(3/4)` converges in mean square, with mean square
  `Σ 1 / (x + 1)^(3/2)`.
* `fair_signs_positive_part` -- for `s = 3/4`, the terms with `f(x) > 0` have infinite mean.
* `fair_signs_parts_not_summable`, `fair_signs_oscillate` -- Appendix E.4, `s = 2/3`: almost surely both parts are infinite, so the
  partial sums can be pushed below `-M` and above `M` forever.
* `points_mean_square` -- E.2's mean-square limit for orthonormal functions that are not signs, on a measure of infinite mass: the
  points of `ℕ` under counting measure.
-/

namespace AISafetyAtlas.Examples.Learning.SignSeries

open MeasureTheory ProbabilityTheory Filter Topology Finset AISafetyAtlas.Control.AdaptiveQuestions

/-- Independent fair coins, one for each `x`. -/
@[expose] public noncomputable def coins : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => fairCoin

public instance : IsProbabilityMeasure coins := by unfold coins; infer_instance

/-- The sign of coin `x`. -/
@[expose] public def sign (x : ℕ) (ω : ℕ → Bool) : ℝ := if ω x then 1 else -1

private theorem sign_sq (x : ℕ) (ω : ℕ → Bool) : sign x ω * sign x ω = 1 := by
  unfold sign; split_ifs <;> norm_num

private theorem measurable_sign (x : ℕ) : Measurable (sign x) :=
  (measurable_of_finite fun b : Bool => if b then (1 : ℝ) else -1).comp (measurable_pi_apply x)

private theorem coin_half (b : Bool) : fairCoin {b} = 2⁻¹ := by cases b <;> simp [fairCoin]

private theorem map_coins (x : ℕ) : coins.map (fun ω => ω x) = fairCoin :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => fairCoin) x).map_eq

private theorem integral_sign (x : ℕ) : ∫ ω, sign x ω ∂coins = 0 := by
  have h := integral_map (μ := coins) (φ := fun ω : ℕ → Bool => ω x) (f := fun b : Bool => if b then (1 : ℝ) else -1)
    (measurable_pi_apply x).aemeasurable (measurable_of_finite _).aestronglyMeasurable
  rw [map_coins] at h
  change ∫ ω, (fun b : Bool => if b then (1 : ℝ) else -1) (ω x) ∂coins = 0
  rw [← h, integral_fintype]
  · simp [Measure.real, coin_half]
  · exact .of_finite

private theorem orthonormal (x y : ℕ) : ∫ ω, sign x ω * sign y ω ∂coins = if x = y then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [sign_sq]
  · have hind : IndepFun (sign x) (sign y) coins :=
      (iIndepFun_infinitePi (P := fun _ : ℕ => fairCoin) (X := fun _ (b : Bool) => if b then (1 : ℝ) else -1)
        fun _ => measurable_of_finite _).indepFun h
    have := IndepFun.integral_mul_eq_mul_integral hind (measurable_sign x).aestronglyMeasurable
      (measurable_sign y).aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this, integral_sign, zero_mul]

private theorem memLp_sign (x : ℕ) : MemLp (sign x) 2 coins :=
  MemLp.of_bound (measurable_sign x).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    unfold sign; split_ifs <;> norm_num)

/-- **Fair signs, `s = 3/4`: a finite mean square.** -/
public theorem fair_signs_mean_square :
    ∃ X : (ℕ → Bool) → ℝ, MemLp X 2 coins ∧
      Tendsto (fun N => ∫ ω, (X ω - ∑ x ∈ range N, sign x ω / ((x : ℝ) + 1) ^ (3 / 4 : ℝ)) ^ 2 ∂coins) atTop (𝓝 0) ∧
      ∫ ω, X ω ^ 2 ∂coins = ∑' x : ℕ, 1 / ((x : ℝ) + 1) ^ (2 * (3 / 4 : ℝ)) :=
  AISafetyAtlas.Learning.SignSeries.signs_mean_square memLp_sign orthonormal (by norm_num)

/-- **Fair signs, `s = 3/4`: the positive part has infinite mean.** Each sign is positive with chance `1/2`. -/
public theorem fair_signs_positive_part :
    ∫⁻ ω, ∑' x : ℕ, {ω | 0 < sign x ω}.indicator (fun _ => ENNReal.ofReal (1 / ((x : ℝ) + 1) ^ (3 / 4 : ℝ))) ω ∂coins = ⊤ := by
  refine AISafetyAtlas.Learning.SignSeries.signs_positive_part measurable_sign (p := 2⁻¹) (by norm_num) (fun x => ?_)
    (by norm_num)
  have e : {ω : ℕ → Bool | 0 < sign x ω} = (fun ω => ω x) ⁻¹' {true} := by
    ext ω; unfold sign; cases h : ω x <;> simp [h]
  rw [e, ← Measure.map_apply (measurable_pi_apply x) (measurableSet_singleton _), map_coins, coin_half]

private theorem coins_real_coord (x : ℕ) (b : Bool) : coins.real {ω : ℕ → Bool | ω x = b} = 1 / 2 := by
  have e : {ω : ℕ → Bool | ω x = b} = (fun ω => ω x) ⁻¹' {b} := rfl
  rw [Measure.real, e, ← Measure.map_apply (measurable_pi_apply x) (measurableSet_singleton _), map_coins, coin_half]
  norm_num

/-- **Print's series of E.4, `s = 2/3`: both parts infinite almost surely.** For independent fair signs, almost surely the negative
terms and the positive terms of `Σ f(x) / (x + 1)^(2/3)` both have infinite sum. -/
public theorem fair_signs_parts_not_summable :
    ∀ᵐ ω ∂coins, (¬ Summable fun x : ℕ => if sign x ω / ((x : ℝ) + 1) ^ (2 / 3 : ℝ) < 0 then
        -(sign x ω / ((x : ℝ) + 1) ^ (2 / 3 : ℝ)) else 0) ∧
      ¬ Summable fun x : ℕ => if 0 < sign x ω / ((x : ℝ) + 1) ^ (2 / 3 : ℝ) then sign x ω / ((x : ℝ) + 1) ^ (2 / 3 : ℝ) else 0 := by
  refine AISafetyAtlas.Learning.SignSeries.signs_parts_not_summable measurable_sign (fun x y hxy =>
    (iIndepFun_infinitePi (P := fun _ : ℕ => fairCoin) (X := fun _ (b : Bool) => if b then (1 : ℝ) else -1)
      fun _ => measurable_of_finite _).indepFun hxy) (δ := 1) (p := 1 / 2) one_pos (by norm_num) (fun x => ?_) (fun x => ?_)
    (by norm_num) (by norm_num)
  · have e : {ω : ℕ → Bool | 1 ≤ sign x ω} = {ω | ω x = true} := by
      ext ω; unfold sign; cases h : ω x <;> simp [h]
    exact (coins_real_coord x true).symm.le.trans_eq (by rw [e]; rfl)
  · have e : {ω : ℕ → Bool | sign x ω ≤ -1} = {ω | ω x = false} := by
      ext ω; unfold sign; cases h : ω x <;> simp [h]
    exact (coins_real_coord x false).symm.le.trans_eq (by rw [e]; rfl)

/-- **Print's swing, E.4, p.59.** Almost surely, from any finite set of terms already computed, one can add terms of
`Σ f(x) / (x + 1)^(2/3)` until the partial sum is below `-M`, then above `M`, and so on forever. -/
public theorem fair_signs_oscillate :
    ∀ᵐ ω ∂coins, ∀ (S : Finset ℕ) (M : ℝ), ∃ T : ℕ → Finset ℕ, Monotone T ∧ S ⊆ T 0 ∧
      ∀ k, ∑ x ∈ T (2 * k), sign x ω / ((x : ℝ) + 1) ^ (2 / 3 : ℝ) < -M ∧
        M < ∑ x ∈ T (2 * k + 1), sign x ω / ((x : ℝ) + 1) ^ (2 / 3 : ℝ) := by
  filter_upwards [fair_signs_parts_not_summable] with ω h S M
  exact AISafetyAtlas.Learning.HeuristicArguments.exists_oscillating h.1 h.2 S M

/-- The indicator of the point `x` of `ℕ`. -/
@[expose] public noncomputable def point (x ω : ℕ) : ℝ := if ω = x then 1 else 0

private theorem point_eq (x : ℕ) : point x = Set.indicator {x} 1 := by
  funext ω; by_cases h : ω = x <;> simp [point, h]

private theorem point_memLp (x : ℕ) : MemLp (point x) 2 Measure.count := by
  rw [point_eq]; exact memLp_indicator_const 2 (measurableSet_singleton x) 1 (Or.inr (by simp))

private theorem point_orth (x y : ℕ) : ∫ ω, point x ω * point y ω ∂Measure.count = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h
    rw [if_pos rfl, show (fun ω => point x ω * point x ω) = point x from funext fun ω => by unfold point; split_ifs <;> norm_num,
      point_eq, integral_indicator_one (measurableSet_singleton x)]
    simp
  · rw [if_neg h, show (fun ω => point x ω * point y ω) = fun _ => 0 from funext fun ω => by
      unfold point; split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) h | norm_num]
    simp

/-- **E.2 outside probability measures**: the points of `ℕ` under counting measure, whose total mass is infinite, are orthonormal.
With the coefficients `1 / (x + 1)` the partial sums converge in mean square to an `X` with `∫ X² = Σ 1 / (x + 1)²`. -/
public theorem points_mean_square : ∃ X : ℕ → ℝ, MemLp X 2 Measure.count ∧
    Tendsto (fun N => ∫ ω, (X ω - ∑ x ∈ range N, 1 / ((x : ℝ) + 1) * point x ω) ^ 2 ∂Measure.count) atTop (𝓝 0) ∧
      ∫ ω, X ω ^ 2 ∂Measure.count = ∑' x : ℕ, (1 / ((x : ℝ) + 1)) ^ 2 := by
  have hs : Summable fun x : ℕ => (1 / ((x : ℝ) + 1)) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine this.congr fun x => ?_
    push_cast; rw [one_div_pow]
  exact AISafetyAtlas.Learning.SignSeries.exists_tendsto_sum point_memLp point_orth hs

end AISafetyAtlas.Examples.Learning.SignSeries

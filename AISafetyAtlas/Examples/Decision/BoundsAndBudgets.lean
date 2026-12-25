module

public import AISafetyAtlas.Decision.BoundsAndBudgets
import Mathlib.Tactic.NormNum

/-!
# Paying for more work on a system with a proved error floor

A system errs on 10 percent of cases. Percentage points are the unit, and one more round of work costs
as much as three points of error.

* `floor_eight` -- if a theorem says the error cannot go below 8, the round cannot pay for itself.
* `floor_two` -- if the theorem only says 2, the limit does not decide: a plain yes or no can be wrong
  by 3 points, and paying is never wrong by more.
* `ten_rounds` -- with a floor of 2, rounds that cost 1 and at most ten of them, every rule that reads
  only errors and floors loses at least 7 points on some run, and `ten_rounds_attained` is a rule that
  never loses more.
* `twoPoint_attained` -- the bound `d * u / (d + u)` on the worth of a test is attained by a perfect
  test, for all `d` and `u`. `release_test` puts numbers in: if a release gains at most 1 and loses at
  most 4, no test beforehand is worth more than 4/5.
-/

open MeasureTheory Set
open scoped ENNReal

namespace AISafetyAtlas.Examples.Decision.BoundsAndBudgets

open AISafetyAtlas.Decision.BoundsAndBudgets

/-- With a floor of 8, a round that costs 3 loses whatever it finds, and declining is right. -/
public theorem floor_eight {after : ℚ} (h : 8 ≤ after) :
    10 - after ≤ 3 ∧ regret 0 (10 - after - 3) = 0 := by
  have hs : 10 - after ≤ 3 := saving_le_price h (by norm_num)
  exact ⟨hs, regret_zero_eq (b := 0) (by linarith) le_rfl⟩

/-- With a floor of 2, every plain yes or no can be wrong by 3, and paying is never wrong by more. -/
public theorem floor_two :
    (∀ q : ℚ, q = 0 ∨ q = 1 → ∃ after ∈ Icc (2 : ℚ) 10, 3 ≤ regret q (10 - after - 3)) ∧
      ∀ after ∈ Icc (2 : ℚ) 10, regret 1 (10 - after - 3) ≤ 3 := by
  have h := next_step_minimax (show (2 : ℚ) ≤ 10 by norm_num) 3
  have e : min (3 : ℚ)⁺ (10 - 2 - 3)⁺ = 3 := by
    rw [posPart_eq_self.2 (by norm_num), posPart_eq_self.2 (by norm_num)]; norm_num
  rw [e, if_pos (by norm_num)] at h
  exact h

/-- When the gain cannot be negative, paying is right: a free round. -/
public theorem free_round {after : ℚ} (h : after ≤ 10) : regret 1 (10 - after - 0) = 0 :=
  regret_one_eq (a := 0) (by linarith) le_rfl

/-- A coin that pays with probability `5 / 8` never loses more than `15 / 8` on average, against 3 for
a plain yes or no; and no probability does better. -/
public theorem floor_two_coin :
    (∀ after ∈ Icc (2 : ℚ) 10, regret (5 / 8) (10 - after - 3) ≤ 15 / 8) ∧
      ∀ q : ℚ, 15 / 8 ≤ max (regret q (-3)) (regret q 5) := by
  refine ⟨fun after ha => ?_, fun q => ?_⟩
  · have := regret_mix_le (d := 3) (u := 5) (g := 10 - after - 3) (by norm_num) (by norm_num)
      ⟨by linarith [ha.2], by linarith [ha.1]⟩
    norm_num at this ⊢
    exact this
  · have := le_max_regret (d := (3 : ℚ)) (u := 5) (by norm_num) (by norm_num) q
    norm_num at this ⊢
    exact this

private theorem seven : min (((10 : ℕ) : ℚ) * 1) (10 - 2 - 1)⁺ = 7 := by
  rw [posPart_eq_self.2 (by norm_num)]; norm_num

/-- **Ten rounds at price 1, from an error of 10 with a floor of 2.** Every rule loses at least 7 on
some run. -/
public theorem ten_rounds (rule : Rule ℚ) :
    ∃ r : Run ℚ, r.Sound ∧ r.U 0 = 10 ∧ (∀ t, r.L t = 2) ∧ ∃ s ≤ 10,
      7 ≤ totalCost 1 r (stopTime 10 rule r) - totalCost 1 r s := by
  simpa only [seven] using timing_lower (c := 1) (show (2 : ℚ) ≤ 10 by norm_num) 10 rule

/-- Stopping at once never loses more than 7. -/
public theorem ten_rounds_attained {r : Run ℚ} (h : r.Sound) (hU : r.U 0 = 10) (hL : r.L 0 = 2)
    {s : ℕ} (hs : s ≤ 10) :
    totalCost 1 r (stopTime 10 (bestFixedRule 10 1 (10 - 2)) r) - totalCost 1 r s ≤ 7 := by
  simpa only [hU, hL, seven] using timing_upper (c := 1) zero_le_one h hs

/-- The gain is `u` with probability `d / (d + u)` and `-d` otherwise. -/
@[expose] public noncomputable def twoPoint (d u : ℝ) : Measure Bool :=
  ENNReal.ofReal (d / (d + u)) • Measure.dirac true
    + ENNReal.ofReal (u / (d + u)) • Measure.dirac false

/-- The gain in the two cases. -/
@[expose] public def gain (d u : ℝ) (b : Bool) : ℝ := if b then u else -d

/-- The two cases have total probability one. -/
public theorem isProbabilityMeasure_twoPoint {d u : ℝ} (hd : 0 < d) (hu : 0 < u) :
    IsProbabilityMeasure (twoPoint d u) :=
  ⟨by
    have : d / (d + u) + u / (d + u) = 1 := by field_simp
    simp [twoPoint, ← ENNReal.ofReal_add (show 0 ≤ d / (d + u) by positivity)
      (show 0 ≤ u / (d + u) by positivity), this]⟩

private theorem real_twoPoint {d u : ℝ} (hd : 0 < d) (hu : 0 < u) :
    (twoPoint d u).real {true} = d / (d + u) ∧ (twoPoint d u).real {false} = u / (d + u) := by
  constructor <;> simp [twoPoint, Measure.real] <;> positivity

/-- **The bound on the worth of a test is attained**, by a test that tells which case holds. -/
public theorem twoPoint_attained {d u : ℝ} (hd : 0 < d) (hu : 0 < u) :
    ∫ b in {true}, gain d u b ∂twoPoint d u - (∫ b, gain d u b ∂twoPoint d u)⁺
      = d * u / (d + u) := by
  have := isProbabilityMeasure_twoPoint hd hu
  obtain ⟨ht, hf⟩ := real_twoPoint hd hu
  have h0 : ∫ b, gain d u b ∂twoPoint d u = 0 := by
    rw [integral_fintype .of_finite]
    simp only [Fintype.sum_bool, ht, hf, gain, smul_eq_mul, if_true, Bool.false_eq_true, if_false]
    ring
  rw [h0, integral_singleton, ht]
  simp only [gain, if_true, smul_eq_mul, posPart_zero, sub_zero]
  ring

/-- **A test before a release.** If a release gains at most 1 and loses at most 4, no test beforehand
is worth more than 4/5, for every law of the gain and every use `s` of the result. -/
public theorem release_test {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : Measurable Z) (hb : ∀ ω, Z ω ∈ Icc (-4) 1) (s : Set Ω) :
    ∫ ω in s, Z ω ∂μ - (∫ ω, Z ω ∂μ)⁺ ≤ 4 / 5 := by
  have := setIntegral_sub_posPart_le (d := 4) (u := 1) (by norm_num) (by norm_num)
    hZ.aestronglyMeasurable (ae_of_all μ hb) s
  norm_num at this ⊢
  exact this

end AISafetyAtlas.Examples.Decision.BoundsAndBudgets

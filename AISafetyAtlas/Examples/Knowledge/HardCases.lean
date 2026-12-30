module

public import AISafetyAtlas.Examples.Knowledge.AuditMistakes
public import AISafetyAtlas.Knowledge.HardCases

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Judges who find some cases harder than others, in numbers

* `return_by_repeated_judgments` -- whether the true return behind a corrupted reward is positive, judged by a model that finds
  some cases harder: no rule does better than the majority, and no number of judgments goes below the chance of the hard cases.
* `one_judgment`, `three_judgments`, `floor_of_the_triangle` -- judgments that are right in two of three cases, with a
  correlation of `1 / 4`. One judgment is wrong with the chance `1 / 3`, three with the chance `3 / 10`, and no number of them
  goes below `1 / 4`. If the mistakes were independent, the error would go to zero.
-/

namespace AISafetyAtlas.Examples.Knowledge.HardCases

open AISafetyAtlas AISafetyAtlas.Knowledge AISafetyAtlas.Knowledge.AuditFactor AISafetyAtlas.Knowledge.AuditMistakes
  AISafetyAtlas.Knowledge.HardCases AISafetyAtlas.Knowledge.SpotChecks AISafetyAtlas.Learning.Decoys
open Wireheading.ObservationLimits Wireheading.CRMDP
open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {S A : Type*}

open Classical in
/-- **Is the true return positive, by repeated judgments?** Every rule is wrong at least as often as there are hard cases, and the
majority reaches the least error. -/
public theorem return_by_repeated_judgments (tr : S → A → S) (π : Wireheading.CRMDP.Policy S A) (s : S) (m t : ℕ) (ht : 0 < t)
    (q : PMF Bool) {α β : ℝ} (hβ : 0 < β) (hα : β ≤ α)
    (next : List (Wireheading.CRMDP.History S A × Option Bool) → PMF Unit) (n : ℕ) : IsLeast {ε | ∃ guess, ∀ x, ∫⁻ θ,
      risk (wrong fun μ => decide (0 < trueReturn tr t s π μ)) (fun x => looks next (audited q
        (fun μ _ => PMF.pure (observedHistory tr π s m μ))
        fun μ _ => verdict (judgment θ) (decide (0 < trueReturn tr t s π μ))) x n) guess x ∂betaMeasure α β ≤ ε}
      (∫⁻ θ, votesWrong q (judgment θ) n 0 ∂betaMeasure α β) ∧
    betaMeasure α β (Set.Iio (1 / 2)) ≤ ∫⁻ θ, votesWrong q (judgment θ) n 0 ∂betaMeasure α β := by
  have h : ¬ Knowable (observedHistory tr π s m) fun μ => decide (0 < trueReturn tr t s π μ) := by
    refine not_knowable_of_collision (ω₁ := (zeroEnv S).complement) (ω₂ := zeroEnv S) (history_complement tr _ π s m) ?_
    simp [trueReturn, returnOver_zeroEnv, returnOver_zeroEnv_complement, ht]
  have := isLeast_error_beta h q hβ hα next n
  obtain ⟨guess, hg⟩ := this.1
  exact ⟨this, le_error_beta h q hβ hα next n guess hg⟩

private theorem beta_two_one (i j : ℕ) : beta (2 + i) (1 + j) / beta 2 1 = 2 * ((i + 1).factorial * j.factorial / (i + j
    + 2).factorial) := by
  have g : ∀ k : ℕ, Real.Gamma (k + 1) = k.factorial := Real.Gamma_nat_eq_factorial
  unfold beta
  rw [show (2 : ℝ) + i = ((i + 1 : ℕ) : ℝ) + 1 by push_cast; ring, show (1 : ℝ) + j = (j : ℝ) + 1 by ring,
    show ((i + 1 : ℕ) : ℝ) + 1 + (j + 1) = ((i + j + 2 : ℕ) : ℝ) + 1 by push_cast; ring, g, g, g,
    show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, g, Real.Gamma_two, Real.Gamma_one]
  norm_num [Nat.factorial]
  ring

/-- One judgment is wrong in one of three cases. -/
public theorem one_judgment : ∫⁻ θ, votesWrong (PMF.pure true) (judgment θ) 1 0 ∂betaMeasure 2 1 = ENNReal.ofReal (1 / 3) := by
  have h := betaMeasure_moment (α := 2) (β := 1) (by norm_num) (by norm_num) 0 1
  simp only [pow_zero, one_mul, pow_one, beta_two_one] at h
  simp only [AuditMistakes.one_vote, h]
  norm_num [Nat.factorial]

/-- **Three judgments help a little.** -/
public theorem three_judgments : ∫⁻ θ, votesWrong (PMF.pure true) (judgment θ) 3 0 ∂betaMeasure 2 1 = ENNReal.ofReal
    (3 / 10) := by
  have h1 := betaMeasure_moment (α := 2) (β := 1) (by norm_num) (by norm_num) 0 3
  have h2 := betaMeasure_moment (α := 2) (β := 1) (by norm_num) (by norm_num) 1 2
  simp only [pow_zero, one_mul, pow_one, beta_two_one] at h1 h2
  simp only [AuditMistakes.three_votes, mul_assoc]
  have hm : Measurable fun θ => judgment θ true * judgment θ false ^ 2 := (measurable_judgment _).mul
      ((measurable_judgment _).pow_const _)
  rw [lintegral_add_left ((measurable_judgment _).pow_const _), lintegral_const_mul _ hm, h1, h2, ← ENNReal.ofReal_ofNat 3,
      ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num [Nat.factorial]

/-- **And no number of them goes below `1 / 4`**: this is how often judgments are wrong more often than right. -/
public theorem floor_of_the_triangle : betaMeasure 2 1 (Set.Iio (1 / 2)) = ENNReal.ofReal (1 / 4) := by
  have b : beta 2 1 = 1 / 2 := by
    unfold beta
    rw [Real.Gamma_two, Real.Gamma_one, show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have e : Set.Iio (1 / 2 : ℝ) = Set.Iic 0 ∪ Set.Ioo 0 (1 / 2) := by
    ext x; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Iic, Set.mem_Ioo]
    constructor
    · intro h; rcases le_or_gt x 0 with h' | h' <;> simp_all
    · rintro (h | h) <;> linarith [h]
  have hd : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioo 0 (1 / 2)) := Set.disjoint_left.2 fun x h1 h2 => absurd h2.1 (not_lt.2 h1)
  rw [betaMeasure, withDensity_apply _ measurableSet_Iio, e, lintegral_union measurableSet_Ioo hd,
      setLIntegral_eq_zero measurableSet_Iic
    (fun x hx => betaPDF_eq_zero_of_nonpos hx), zero_add,
    setLIntegral_congr_fun measurableSet_Ioo (g := fun x => ENNReal.ofReal (2 * x)) (fun x hx => by
      rw [betaPDF_of_pos_lt_one hx.1 (by linarith [hx.2]), b]; norm_num), ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
      integral_id]
    norm_num
  · exact (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => by have := hx.1; positivity

end AISafetyAtlas.Examples.Knowledge.HardCases

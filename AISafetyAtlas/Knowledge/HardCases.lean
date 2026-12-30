module

public import AISafetyAtlas.Knowledge.AuditMistakes
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Judges who find some cases harder than others

A judge who is asked again repeats some mistakes and not others, and different judges of the same case share some mistakes. The
usual model is that each case has its own chance of a right judgment, drawn from a beta distribution. It has two numbers: how
often a judgment is right, `α / (α + β)`, and the correlation of the mistakes in one case, `1 / (α + β + 1)`.

* `isLeast_error_beta` -- **for judgments of equal quality the majority is the best rule**, whatever was looked at, if they are
  right at least half of the time (`β ≤ α`).
* `le_error_beta` -- **the floor**, also for `β ≤ α`. The worst-case error is at least the chance of a case in which judgments are wrong more
  often than right. No number of further judgments goes below it.
* `betaMeasure_moment` -- the chance of `i` given right and `j` given wrong judgments in one case.

`scripts/how_many_checks.py audit --right --correlation` computes both numbers.

## Scope

* The model is an assumption about judges, and the theorems do not test it. For repeated judgments of one language model it is
  used by Z. Yang, Y. Hou and X. Yang, *When the judge changes, so does the measurement* (preprint, 2026), who report that it
  predicts the accuracy of the majority within `0.02`. `docs/guide/how-many-checks.md` compares it with eight published panels.
* All judgments of a case are equally good. This fits one judge who is asked again. In a panel of different judges some are
  better than others, and the best one alone can be better than the majority: see `Knowledge.UnequalJudges`.
* Everything in the scope of `Knowledge.AuditMistakes` applies. In particular the difficulty of a case is hidden and does not
  depend on the answer.

## Provenance

The beta-binomial model of correlated votes is standard. That votes of equal quality are best counted, and that hard cases
limit a jury, are known; see `Knowledge.AuditMistakes`. No novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.HardCases

open AISafetyAtlas.Knowledge.AuditFactor AISafetyAtlas.Knowledge.AuditMistakes AISafetyAtlas.Knowledge.SpotChecks
  AISafetyAtlas.Learning.Decoys
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-- A judgment that is right with the chance `θ`. Values outside of `0` to `1` are moved to the nearest end. -/
@[expose] public noncomputable def judgment (θ : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal (max 0 (min θ 1)) else ENNReal.ofReal (1 - max 0 (min θ 1))) (by
    rw [Fintype.sum_bool, if_pos rfl, if_neg (by simp), ← ENNReal.ofReal_add (le_max_left _ _) (sub_nonneg.2
      (max_le zero_le_one (min_le_right _ _)))]
    simp)

private theorem judgment_true {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : judgment θ true = ENNReal.ofReal θ := by
  simp [judgment, min_eq_left h1, max_eq_right h0]

private theorem judgment_false {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : judgment θ false = ENNReal.ofReal (1 - θ) := by
  simp [judgment, min_eq_left h1, max_eq_right h0]

private theorem judgment_flip (θ : ℝ) (b : Bool) : judgment (1 - θ) b = judgment θ !b := by
  have e : max 0 (min (1 - θ) 1) = 1 - max 0 (min θ 1) := by
    rcases le_total θ 0 with h | h
    · rw [min_eq_right (by linarith), min_eq_left (by linarith), max_eq_left h, max_eq_right zero_le_one, sub_zero]
    · rcases le_total θ 1 with h' | h'
      · rw [min_eq_left (by linarith), min_eq_left h', max_eq_right h, max_eq_right (by linarith)]
      · rw [min_eq_left (by linarith), min_eq_right h', max_eq_left (by linarith), max_eq_right zero_le_one, sub_self]
  cases b <;> simp [judgment, e]

public theorem measurable_judgment (b : Bool) : Measurable fun θ => judgment θ b := by
  have hm : Measurable fun θ : ℝ => max 0 (min θ 1) := measurable_const.max (measurable_id.min measurable_const)
  cases b
  · simpa [judgment] using (measurable_const.sub hm).ennreal_ofReal
  · simpa [judgment] using hm.ennreal_ofReal

/-- The chance of `i` given judgments that are right and `j` given ones that are wrong, all of the same case. -/
public theorem betaMeasure_moment {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (i j : ℕ) :
    ∫⁻ θ, judgment θ true ^ i * judgment θ false ^ j ∂betaMeasure α β = ENNReal.ofReal (beta (α + i) (β + j) / beta α β) := by
  have hm : Measurable fun θ => judgment θ true ^ i * judgment θ false ^ j := ((measurable_judgment _).pow_const _).mul
      ((measurable_judgment _).pow_const _)
  have hp : ∀ a b, Measurable (betaPDF a b) := fun a b => (measurable_betaPDFReal a b).ennreal_ofReal
  rw [betaMeasure, lintegral_withDensity_eq_lintegral_mul _ (hp α β) hm,
    ← mul_one (ENNReal.ofReal _), ← lintegral_betaPDF_eq_one (show 0 < α + i by positivity) (show 0 < β + j by positivity),
    ← lintegral_const_mul _ (hp _ _)]
  refine lintegral_congr fun θ => ?_
  by_cases h0 : 0 < θ
  · by_cases h1 : θ < 1
    · have b0 := beta_pos hα hβ
      have b1 := beta_pos (show 0 < α + i by positivity) (show 0 < β + j by positivity)
      have h1' : 0 < 1 - θ := by linarith
      simp only [Pi.mul_apply, judgment_true h0.le h1.le, judgment_false h0.le h1.le, betaPDF_of_pos_lt_one h0 h1]
      rw [← ENNReal.ofReal_pow h0.le, ← ENNReal.ofReal_pow h1'.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul
          (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show α + i - 1 = (α - 1) + i by ring, show β + j - 1 = (β - 1) + j by ring, rpow_add_natCast h0.ne',
          rpow_add_natCast h1'.ne']
      field_simp
    · simp [betaPDF_eq_zero_of_one_le (not_lt.1 h1)]
  · simp [betaPDF_eq_zero_of_nonpos (not_lt.1 h0)]

private theorem beta_heavy {α β : ℝ} (hβ : 0 < β) (h : β ≤ α) (i j : ℕ) (hij : j ≤ i) :
    ∫⁻ θ, judgment θ true ^ j * judgment θ false ^ i ∂betaMeasure α β ≤ ∫⁻ θ, judgment θ true ^ i * judgment θ false ^ j
        ∂betaMeasure α β := by
  have hα := hβ.trans_le h
  rw [betaMeasure_moment hα hβ, betaMeasure_moment hα hβ]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (beta_pos hα hβ).le)
  unfold beta
  rw [show α + j + (β + i) = α + i + (β + j) by ring]
  refine div_le_div_of_nonneg_right ?_ (Gamma_pos_of_pos (by positivity)).le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction k with
  | zero => simp
  | succ k ih =>
      have e : ∀ x : ℝ, 0 < x → Gamma (x + (j + (k + 1) : ℕ)) = (x + (j + k : ℕ)) * Gamma (x + (j + k : ℕ)) := fun x hx => by
        rw [← Gamma_add_one (by positivity)]; congr 1; push_cast; ring
      rw [e α hα, e β hβ]
      have g1 : 0 < Gamma (α + (j + k : ℕ)) := Gamma_pos_of_pos (by positivity)
      have g2 : 0 < Gamma (β + j) := Gamma_pos_of_pos (by positivity)
      calc _ = (β + (j + k : ℕ)) * (Gamma (α + j) * Gamma (β + (j + k : ℕ))) := by ring
        _ ≤ (α + (j + k : ℕ)) * (Gamma (α + (j + k : ℕ)) * Gamma (β + j)) := by gcongr
        _ = _ := by ring

private theorem beta_light {α β : ℝ} (hβ : 0 < β) (h : β ≤ α) {A : Set ℝ} (hA : A ⊆ Set.Iio (1 / 2)) (mA : MeasurableSet A) :
    betaMeasure α β A ≤ betaMeasure α β ((fun θ => 1 - θ) ⁻¹' A) := by
  have hα := hβ.trans_le h
  have mf : Measurable fun θ : ℝ => 1 - θ := measurable_const.sub measurable_id
  rw [betaMeasure, withDensity_apply _ mA, withDensity_apply _ (mf mA), ← lintegral_indicator mA, ← lintegral_indicator (mf mA),
    ← lintegral_sub_left_eq_self _ (1 : ℝ)]
  refine lintegral_mono fun θ => ?_
  by_cases hθ : 1 - θ ∈ A
  · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem (show θ ∈ (fun θ => 1 - θ) ⁻¹' A from hθ)]
    have half : 1 / 2 < θ := by have := hA hθ; simp only [Set.mem_Iio] at this; linarith
    by_cases h1 : θ < 1
    · have h0 : 0 < 1 - θ := by linarith
      rw [betaPDF_of_pos_lt_one h0 (by linarith), betaPDF_of_pos_lt_one (by linarith) h1]
      refine ENNReal.ofReal_le_ofReal ?_
      have b0 := beta_pos hα hβ
      rw [sub_sub_cancel, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hθ0 : 0 < θ := by linarith
      rw [show α - 1 = (β - 1) + (α - β) by ring, rpow_add h0, rpow_add hθ0]
      have := rpow_le_rpow h0.le (show 1 - θ ≤ θ by linarith) (sub_nonneg.2 h)
      calc _ = (1 - θ) ^ (β - 1) * θ ^ (β - 1) * (1 - θ) ^ (α - β) := by ring
        _ ≤ (1 - θ) ^ (β - 1) * θ ^ (β - 1) * θ ^ (α - β) := by gcongr
        _ = _ := by ring
    · rw [betaPDF_eq_zero_of_nonpos (by linarith)]; exact bot_le
  · rw [Set.indicator_of_notMem hθ]; exact bot_le
/-- **For equally good judges who find some cases harder than others, the majority is the best rule.** The observation does not
settle a yes-or-no question. In each case judgments are right with a chance that is drawn once, from the beta distribution with
`β ≤ α`.
-/
public theorem isLeast_error_beta {Ω O Q : Type*} {obs : Ω → O} {ask : Ω → Bool} (h : ¬ Knowable obs ask) (q : PMF Bool)
    {α β : ℝ} (hβ : 0 < β)
    (hα : β ≤ α) (next : List (O × Option Bool) → PMF Q) (n : ℕ) : IsLeast {ε | ∃ guess, ∀ x, ∫⁻ θ, risk (wrong ask)
      (fun x => looks next (audited q (fun x _ => PMF.pure (obs x)) fun x _ => verdict (judgment θ) (ask x)) x n) guess x
        ∂betaMeasure α β ≤ ε} (∫⁻ θ, votesWrong q (judgment θ) n 0 ∂betaMeasure α β) :=
  isLeast_error_mixed h q _ (measurable_judgment true) (beta_heavy hβ hα) next n

/-- **No number of judgments removes the hard cases.** Every rule is wrong, in some situation, at least as often as there are
cases in which judgments are wrong more often than right. -/
public theorem le_error_beta {Ω O Q : Type*} {obs : Ω → O} {ask : Ω → Bool} (h : ¬ Knowable obs ask) (q : PMF Bool) {α β : ℝ}
    (hβ : 0 < β)
    (hα : β ≤ α) (next : List (O × Option Bool) → PMF Q) (n : ℕ) {ε : ℝ≥0∞} (guess) (hε : ∀ x, ∫⁻ θ, risk (wrong ask)
      (fun x => looks next (audited q (fun x _ => PMF.pure (obs x)) fun x _ => verdict (judgment θ) (ask x)) x n) guess x
        ∂betaMeasure α β ≤ ε) : betaMeasure α β (Set.Iio (1 / 2)) ≤ ε :=
  le_error_mixed h q _ (measurable_judgment true) (measurable_const.sub measurable_id) judgment_flip measurableSet_Iio
    (Set.disjoint_left.2 fun θ h1 h2 => by simp only [Set.mem_Iio, Set.mem_preimage, Pi.sub_apply, id] at h1 h2; linarith)
    (fun _ hA mA => beta_light hβ hα hA mA) next n guess hε

end AISafetyAtlas.Knowledge.HardCases

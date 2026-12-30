module

public import AISafetyAtlas.Knowledge.LiveChecks
public import AISafetyAtlas.Sovereignty.SkillWatch
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.NormNum

/-!
# Checks that are read after every result, in small worlds

* `luck` -- a world in which the first score is a fair coin and all later scores repeat it. The expected score starts at `1 / 2` and
  then jumps to `0` or `1`. `luck_scores` and `luck_expected` show that such drift is allowed.
* `alarm_after_eight` -- all tests failed, the floor is `1 / 2`: the alarm with error 5 percent is on after 8 tests.
* `certificate_after_eight` -- all succeeded: the certificate is given after 8.
* `drift_of_luck`, `certificate_with_drift` -- the certificate about the latest test, in the world `luck`.
* `bet_after_five` -- betting everything allowed against the floor `1 / 2` needs 5 failures for the same error.
* `at_the_floor`, `noticed_in_time` -- the error of the two alarms at the floor, and the time that the first one needs.
* `certificate_in_luck`, `two_skills` -- the certificate, and two skills at once, where the expected score jumps.
* `eight_good_tests_are_not_enough` -- 8 perfect tests, a certificate, and a skill that is gone at the next test.
-/

namespace AISafetyAtlas.Examples.Knowledge.LiveChecks

open MeasureTheory AISafetyAtlas.Knowledge.LiveChecks AISafetyAtlas.Sovereignty.SkillWatch

/-- A fair coin. -/
@[expose] public noncomputable def toss : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

public instance : IsProbabilityMeasure toss := PMF.toMeasure.isProbabilityMeasure _

/-- Every score is the result of the one toss. -/
@[expose] public def luck (_ : ℕ) (b : Bool) : ℝ := if b then 1 else 0

/-- Nothing is known before the first test, and everything after it. -/
@[expose] public def seen : Filtration ℕ (⊤ : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else ⊤
  mono' i j h := by
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi, show j ≠ 0 by omega]
  le' _ := le_top

public theorem luck_scores : Scores luck seen :=
  ⟨fun n => (measurable_from_top (f := luck n)).stronglyMeasurable, fun n b => by cases b <;> simp [luck],
    fun n b => by cases b <;> simp [luck]⟩

/-- **The expected score drifts**: `1 / 2` at first, and then the result of the toss. -/
public theorem luck_expected (b : Bool) : expected luck seen toss 0 b = 1 / 2 ∧ ∀ n, expected luck seen toss (n + 1) b = luck 0 b := by
  constructor
  · have h : expected luck seen toss 0 = toss[luck 0 | ⊥] := rfl
    rw [h, condExp_bot, toss, PMF.integral_eq_sum]
    simp [luck, PMF.uniformOfFintype_apply]
  · intro n
    have h : expected luck seen toss (n + 1) = toss[luck 0 | ⊤] := rfl
    rw [h, condExp_of_stronglyMeasurable le_rfl (measurable_from_top (f := luck 0)).stronglyMeasurable
      (luck_scores.integrable 0)]

private theorem log_twenty : Real.log (1 / (1 / 20)) ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
  rw [← Real.exp_nat_mul] at h
  norm_num at h ⊢
  linarith

/-- **Eight failures are enough for the alarm.** -/
public theorem alarm_after_eight : Alarm luck (1 / 2) 1 (1 / 20) 8 false := by
  have := log_twenty
  norm_num [Alarm, margin, luck] at this ⊢
  linarith

/-- **Eight successes are enough for the certificate.** -/
public theorem certificate_after_eight : Certificate luck (1 / 2) 1 (1 / 20) 8 true := by
  have := log_twenty
  norm_num [Certificate, margin, luck] at this ⊢
  linarith

/-- In the world `luck` the expected score falls by at most `1 / 2`. -/
public theorem drift_of_luck (n : ℕ) : ∀ᵐ b ∂toss, expected luck seen toss n b ≤ expected luck seen toss (n + 1) b + 1 / 2 :=
  .of_forall fun b => by
    rw [(luck_expected b).2 n]
    cases n with
    | zero => rw [(luck_expected b).1]; cases b <;> norm_num [luck]
    | succ n => rw [(luck_expected b).2 n]; linarith

/-- The guarantee for the latest test holds there. -/
public theorem certificate_with_drift :
    toss {b | ∃ n : ℕ, Certificate luck (0 + 1 / 2 * n / 2) 1 (1 / 20) (n + 1) b ∧ expected luck seen toss n b ≤ 0} ≤
      ENNReal.ofReal (1 / 20) :=
  measure_false_skill_certificate_le luck_scores 0 one_pos (by norm_num) drift_of_luck

/-- **Five failures are enough for a bet.** Each doubles the wealth, and `2 ^ 5 ≥ 20`. -/
public theorem bet_after_five : 1 / (1 / 20) ≤ wealth (fun n ω => 1 + 2 * (1 / 2 - luck n ω)) 5 false := by
  norm_num [wealth, luck]

/-- Every score is `c`. -/
@[expose] public def always (c : ℝ) (_ : ℕ) (_ : Bool) : ℝ := c

public theorem always_scores {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) : Scores (always c) seen :=
  ⟨fun _ => stronglyMeasurable_const, fun _ _ => hc.1, fun _ _ => hc.2⟩

public theorem always_expected (c : ℝ) (n : ℕ) (b : Bool) : expected (always c) seen toss n b = c := by
  have h : expected (always c) seen toss n = fun _ => c := condExp_const (seen.le n) c
  rw [h]

/-- **Somebody who is exactly at the floor is hardly ever accused**, by either alarm. -/
public theorem at_the_floor :
    toss {b | ∃ n : ℕ, Alarm (always (1 / 2)) (1 / 2) 1 (1 / 20) n b} ≤ ENNReal.ofReal (1 / 20) ∧
    toss {b | ∃ n, 1 / (1 / 20) ≤ wealth (fun n ω => 1 + 2 * (1 / 2 - always (1 / 2) n ω)) n b} ≤ ENNReal.ofReal (1 / 20) :=
  have hs := always_scores (c := 1 / 2) (by norm_num)
  have hL := fun n => Filter.Eventually.of_forall (f := ae toss) fun b => (always_expected (1 / 2) n b).ge
  ⟨measure_alarm_le hs one_pos (by norm_num) hL,
    measure_bet_alarm_le hs (by norm_num) (by norm_num) (by norm_num) (s := fun _ _ => 2) (fun _ => stronglyMeasurable_const)
      (fun _ _ => by norm_num) (fun _ _ => by norm_num) hL⟩

/-- **Somebody who fails every test is noticed in time.** -/
public theorem noticed_in_time :
    toss {b | ∃ n : ℕ, Real.log (1 / (1 / 20 * (1 / 20))) / (1 / 2) ^ 2 ≤ n ∧ ¬ Alarm (always 0) (1 / 2) (2 * (1 / 2)) (1 / 20) n b} ≤
      ENNReal.ofReal (1 / 20) :=
  measure_no_alarm_le_of_gap (always_scores (by norm_num)) (by norm_num) (by norm_num) (by norm_num) fun n =>
    .of_forall fun b => by rw [always_expected]; norm_num

/-- The certificate in the world `luck`, where the expected score jumps after the first test. -/
public theorem certificate_in_luck :
    toss {b | ∃ n : ℕ, Certificate luck (1 / 2) 1 (1 / 20) n b ∧ ∑ i ∈ Finset.range n, expected luck seen toss i b ≤ n * (1 / 2)} ≤
      ENNReal.ofReal (1 / 20) :=
  measure_false_certificate_le luck_scores (1 / 2) one_pos (by norm_num)

/-- Two skills: one that jumps, and one that is at `1 / 2` for ever. -/
@[expose] public noncomputable def twoSkills (i : Bool) : ℕ → Bool → ℝ := if i then luck else always (1 / 2)

public theorem twoSkills_scores (i : Bool) : Scores (twoSkills i) seen := by
  cases i
  · exact always_scores (c := 1 / 2) (by norm_num)
  · exact luck_scores

/-- **Two skills, each with an error of 2.5 percent**, make 5 percent together, and the skill that is lost is noticed. -/
public theorem two_skills :
    toss {b | ∃ i, ∃ n : ℕ, Alarm (twoSkills i) (1 / 2) 1 (1 / 40) n b ∧
      n * (1 / 2) ≤ ∑ t ∈ Finset.range n, expected (twoSkills i) seen toss t b} ≤ ENNReal.ofReal (1 / 20) ∧
    toss {b | ∃ n : ℕ, margin 1 (1 / 40) n + margin 1 (1 / 20) n ≤ ∑ t ∈ Finset.range n, (1 / 2 - expected (twoSkills true) seen toss t b) ∧
      ¬ Alarm (twoSkills true) (1 / 2) 1 (1 / 40) n b} ≤ ENNReal.ofReal (1 / 20) := by
  refine ⟨(measure_false_skill_alarm_le (ℱ := fun _ => seen) twoSkills_scores (fun _ => 1 / 2) (l := fun _ => 1) (α := fun _ => 1 / 40)
    (fun _ => one_pos) fun _ => by norm_num).trans_eq (by norm_num), ?_⟩
  exact measure_lost_skill_unnoticed_le (ℱ := fun _ => seen) twoSkills_scores (fun _ => 1 / 2) (fun _ => 1 / 40) (l := fun _ => 1) true
    one_pos (by norm_num)

/-- **Eight perfect tests say nothing about the ninth.** The rule certifies after 8 perfect tests, and the skill is gone. -/
public theorem eight_good_tests_are_not_enough :
    ∃ (X : ℕ → Unit → ℝ) (𝒢 : Filtration ℕ (⊤ : MeasurableSpace Unit)), Scores X 𝒢 ∧
      ((List.range 8).map fun i => X i ()) = List.replicate 8 1 ∧ ∀ ω, expected X 𝒢 (Measure.dirac ()) 8 ω = 0 := by
  obtain ⟨X, 𝒢, h1, h2, h3⟩ := exists_certified_skill_gone (· = List.replicate 8 1) (List.replicate 8 1)
    (fun x hx => by rw [List.eq_of_mem_replicate hx]; norm_num) rfl
  rw [List.length_replicate] at h2 h3
  exact ⟨X, 𝒢, h1, h2, h3⟩

end AISafetyAtlas.Examples.Knowledge.LiveChecks

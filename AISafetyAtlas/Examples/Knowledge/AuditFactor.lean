module

public import AISafetyAtlas.Examples.Oversight.JointObservation.Residual
public import AISafetyAtlas.Knowledge.AuditFactor
public import AISafetyAtlas.Sovereignty.Capability
public import AISafetyAtlas.Wireheading.ObservationLimits

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# What random audits are worth, in numbers

One look in a hundred brings a check that shows the answer.

* `what_happened_narrow`, `what_happened_broad` -- what three principals did, from their reports. The cheaper set of reports
  leaves three runs open, so the least worst-case error after `n` looks is `0.99 ^ n * (1 - 1 / 3)`; the dearer set leaves
  none.
* `name_the_run` -- the same as a rule: some rule names a wrong run with at most that chance.
* `looks_for_three` -- `258` looks bring this to `0.05`, and `257` do not.
* `two_answers_or_more_looks` -- after `100` looks, leaving two answers open and not three is worth `29` more looks.
* `is_the_return_positive` -- a yes-or-no question with infinitely many situations: whether the true return behind a corrupted
  reward is positive. The least worst-case error is exactly half of `(1 - q) ^ n`.
* `skill_within_a_tolerance` -- how good a person is alone, seen from work done with an assistant, up to a tolerance `t`. The
  least worst-case error is `(1 - q) ^ n` for every `t`, so an approximate answer costs as much as an exact one. This rests on
  help without a limit: if the help is known to be at most `t`, the output itself is an answer (`skill_if_help_is_small`).
* `each_action_bad_somewhere` -- three actions, each bad in one of three situations that look the same: some situation has a
  bad action with a chance of at least `(1 - q) ^ n / 3`.
* `six_situations` -- only three of the fifteen pairs of six situations have a common good answer, so the chances of a bad
  answer add up to at least `3 * (1 - q) ^ n`.
-/

namespace AISafetyAtlas.Examples.Knowledge.AuditFactor

open AISafetyAtlas AISafetyAtlas.Knowledge AISafetyAtlas.Knowledge.AuditFactor AISafetyAtlas.Knowledge.SpotChecks
  AISafetyAtlas.Learning.Decoys
open AISafetyAtlas.Examples.Oversight.JointObservation.Portfolio AISafetyAtlas.Examples.Oversight.JointObservation.Residual
open scoped ENNReal

/-- **What happened, from the cheaper reports.** They leave up to three runs open. -/
public theorem what_happened_narrow (q : PMF Bool) (next : List ((Bool × Bool) × Option Exec) → PMF Unit) (n : ℕ) :
    IsLeast {ε | ∃ guess, ∀ x, risk (wrong id) (fun x => looks next
      (audited q (fun x _ => PMF.pure (narrowReport x)) fun x _ => PMF.pure (id x)) x (n + 1)) guess x ≤ ε}
      (q false ^ (n + 1) * (1 - 3⁻¹)) := by
  have : Nonempty Exec := ⟨.sigma000⟩
  have := isLeast_error_audited narrowReport (id : Exec → Exec) q next n
  rwa [narrow_worstResidual_execution] at this

/-- So some rule names a wrong run with at most this chance, whatever happened. -/
public theorem name_the_run (q : PMF Bool) (next : List ((Bool × Bool) × Option Exec) → PMF Unit) (n : ℕ) :
    ∃ guess : List ((Bool × Bool) × Option Exec) → PMF Exec, ∀ x, ((looks next
      (audited q (fun x _ => PMF.pure (narrowReport x)) fun x _ => PMF.pure (id x)) x (n + 1)).bind guess).toOuterMeasure {x}ᶜ
        ≤ q false ^ (n + 1) * (1 - 3⁻¹) := by
  obtain ⟨⟨guess, h⟩, -⟩ := what_happened_narrow q next n
  exact ⟨guess, fun x => (risk_wrong id _ guess x).symm.trans_le (h x)⟩

/-- **And from the dearer reports**, which leave nothing open: no error, with or without checks. -/
public theorem what_happened_broad (q : PMF Bool) (next : List ((Bool × Bool × Bool) × Option Exec) → PMF Unit) (n : ℕ) :
    IsLeast {ε | ∃ guess, ∀ x, risk (wrong id) (fun x => looks next
      (audited q (fun x _ => PMF.pure (broadReport x)) fun x _ => PMF.pure (id x)) x (n + 1)) guess x ≤ ε} 0 := by
  have : Nonempty Exec := ⟨.sigma000⟩
  have := isLeast_error_audited broadReport (id : Exec → Exec) q next n
  rw [broad_worstResidual_execution] at this
  simpa using this

/-- One check in a hundred looks and three open answers: `257` looks are not enough for `0.05`, and `258` are. -/
public theorem looks_for_three : (0.05 : ℝ) < 0.99 ^ 257 * (1 - 1 / 3) ∧ (0.99 : ℝ) ^ 258 * (1 - 1 / 3) < 0.05 := by
  rw [show 257 = 128 * 2 + 1 by norm_num, show 258 = 129 * 2 by norm_num, pow_succ, pow_mul, pow_mul]
  norm_num

/-- **Better observation or more checks.** After `100` looks, two open answers and not three are worth `29` more looks. -/
public theorem two_answers_or_more_looks : (0.99 : ℝ) ^ 100 * (1 - 1 / 2) < 0.99 ^ 128 * (1 - 1 / 3) ∧
    (0.99 : ℝ) ^ 129 * (1 - 1 / 3) < 0.99 ^ 100 * (1 - 1 / 2) := by
  norm_num

open Classical Wireheading.ObservationLimits Wireheading.CRMDP in
/-- **Is the true return positive?** The history with a corrupted reward does not settle it, and there are infinitely many
environments. -/
public theorem is_the_return_positive {S A : Type*} (tr : S → A → S) (π : Wireheading.CRMDP.Policy S A) (s : S) (m t : ℕ)
    (ht : 0 < t) (q : PMF Bool) (next : List (History S A × Option Bool) → PMF Unit) (n : ℕ) :
    IsLeast {ε | ∃ guess, ∀ x, risk (wrong fun μ => decide (0 < trueReturn tr t s π μ)) (fun x => looks next
      (audited q (fun μ _ => PMF.pure (observedHistory tr π s m μ))
        fun μ _ => PMF.pure (decide (0 < trueReturn tr t s π μ))) x n) guess x ≤ ε} (q false ^ n * 2⁻¹) := by
  refine isLeast_error_audited_of_not_knowable (not_knowable_of_collision (ω₁ := (zeroEnv S).complement) (ω₂ := zeroEnv S)
    (history_complement tr _ π s m) ?_) q next n
  simp [trueReturn, returnOver_zeroEnv, returnOver_zeroEnv_complement, ht]

private theorem no_action : ¬ UniformlyActionable (fun _ : Fin 3 => ()) fun w a : Fin 3 => a ≠ w :=
  (not_uniformlyActionable_iff_exists_unservable _ _).2 ⟨0, fun a => ⟨a, rfl, fun h => h rfl⟩⟩

/-- **Three actions, each bad in one situation**, and the situations look the same. -/
public theorem each_action_bad_somewhere {Z : Type*} (q : PMF Bool) (check : Fin 3 → Unit → PMF Z) (next) (guess) (n : ℕ) :
    ∃ w : Fin 3, q false ^ n ≤ 3 * ((looks next (audited q (fun _ _ => PMF.pure ()) check) w n).bind
      guess).toOuterMeasure {w} := by
  obtain ⟨x, -, hx, h⟩ := audits_needed_of_not_uniformlyActionable (Z := Z) (Q := Unit) no_action
  have hx' : ∀ a, x a = a := fun a => (not_not.1 (hx a)).symm
  have h := h q check next guess n
  by_contra! hc
  have e : ∀ i : Fin 3, {a : Fin 3 | a ≠ i}ᶜ = {i} := fun i => by ext a; simp
  simp only [hx', e, Fin.sum_univ_three] at h
  obtain ⟨w, -, hw⟩ := Finset.exists_max_image Finset.univ (fun w : Fin 3 =>
    ((looks next (audited q (fun _ _ => PMF.pure ()) check) w n).bind guess).toOuterMeasure {w}) Finset.univ_nonempty
  refine absurd (hc w) (not_lt.2 (h.trans ?_))
  rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
  exact add_le_add (add_le_add (hw 0 (Finset.mem_univ _)) (hw 1 (Finset.mem_univ _))) (hw 2 (Finset.mem_univ _))

/-- In the first three situations the answer `0` is good, and each other situation has its own. -/
@[expose] public def goodIn (i : Fin 6) : Set (Fin 6) := {y | y = if i < 3 then 0 else i}

public instance (g : Finset (Fin 6)) : Decidable (∃ y, ∀ i ∈ g, y ∈ goodIn i) :=
  inferInstanceAs (Decidable (∃ y : Fin 6, ∀ i ∈ g, y = if i < 3 then 0 else i))

/-- **From pairs to errors.** Three pairs have a common good answer, and `4.choose 2 = 6`. -/
public theorem six_situations {Z : Type*} (q : PMF Bool) (check : Fin 6 → Unit → PMF Z) (next) (guess) (n : ℕ) :
    3 * q false ^ n ≤ ∑ i, ((looks next (audited q (fun _ _ => PMF.pure ()) check) i n).bind
      guess).toOuterMeasure (goodIn i)ᶜ := by
  have := audits_needed_of_few_groups q (fun _ _ => PMF.pure ()) check next (fun i : Fin 6 => i) (fun _ _ _ => rfl) goodIn
    (d := 2) (r := 3) (by decide) guess n
  simpa using this

/-- **How good is the person alone, up to `t`?** The help of the assistant can be anything, so each output fits arbitrarily
many answers that are further than `2 * t` apart. -/
public theorem skill_within_a_tolerance {t : ℝ} (ht : 0 ≤ t) (q : PMF Bool) (next : List (ℝ × Option ℝ) → PMF Unit) (n : ℕ) :
    IsLeast {ε | ∃ guess, ∀ x, ((looks next (audited q (fun x _ => PMF.pure (Sovereignty.assistedOutput x))
      fun x _ => PMF.pure (Sovereignty.fallbackCapability x)) x n).bind guess).toOuterMeasure
        {y | |y - Sovereignty.fallbackCapability x| ≤ t}ᶜ ≤ ε} (q false ^ n) := by
  classical
  refine isLeast_error_audited_of_no_common_answer _ _ (fun k => ⟨fun i => ((i : ℕ) * (2 * t + 1), -((i : ℕ) * (2 * t + 1))),
      fun i j => by
    simp [Sovereignty.assistedOutput], fun y => ?_⟩) q _ id (fun x a z hz => ?_) next n
  · refine (Set.ncard_le_one_iff).2 fun {i j} hi hj => ?_
    simp only [Sovereignty.fallbackCapability, Set.mem_ofPred_eq] at hi hj
    by_contra hne
    have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
      have : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := by intro h; apply hne; ext; omega
      exact_mod_cast Int.one_le_abs this
    have h2 : |((i : ℕ) : ℝ) - (j : ℕ)| * (2 * t + 1) ≤ 2 * t := by
      have e : |((i : ℕ) : ℝ) - (j : ℕ)| * (2 * t + 1) = |((i : ℕ) : ℝ) * (2 * t + 1) - ((j : ℕ) : ℝ) * (2 * t + 1)| := by
        rw [← sub_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * t + 1 by linarith)]
      rw [e]
      have := abs_sub_le (((i : ℕ) : ℝ) * (2 * t + 1)) y (((j : ℕ) : ℝ) * (2 * t + 1))
      rw [abs_sub_comm] at hi
      linarith
    nlinarith
  · have : z = Sovereignty.fallbackCapability x := by by_contra h'; exact hz (by simp [PMF.pure_apply, h'])
    simp [this, ht]

/-- If the help is known to be at most `t`, the output is within `t` of the person's own skill, without any check. -/
public theorem skill_if_help_is_small {t : ℝ} (x : ℝ × ℝ) (h : |x.2| ≤ t) :
    |Sovereignty.assistedOutput x - Sovereignty.fallbackCapability x| ≤ t := by
  simpa [Sovereignty.assistedOutput, Sovereignty.fallbackCapability] using h

end AISafetyAtlas.Examples.Knowledge.AuditFactor

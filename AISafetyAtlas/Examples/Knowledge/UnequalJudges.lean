module

public import AISafetyAtlas.Examples.Knowledge.HardCases
public import AISafetyAtlas.Knowledge.UnequalJudges

import Mathlib.Data.ENNReal.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Judges of different quality, in numbers

Three judges who make their mistakes independently say whether the true return behind a corrupted reward is positive.

* `trust_the_best` -- they are right in 90, 60 and 60 percent of the cases. No rule does better than the first judge alone.
* `majority_of_three` -- the majority of these three is wrong in 20.8 percent of the cases, about twice as often as the first judge.
* `ask_all_three` -- they are right in 70, 65 and 65 percent. Now the first judge alone is not the best rule.
* `outweighed` -- the same by weights: the two others together outweigh the first judge.
* `one_judge` -- a single judge, as the smallest panel: the least error is the smaller of the two chances.
* `two_against_one` -- two judges who repeat each other, and a third: the votes do not show who is right.
-/

namespace AISafetyAtlas.Examples.Knowledge.UnequalJudges

open AISafetyAtlas AISafetyAtlas.Knowledge AISafetyAtlas.Knowledge.AuditFactor AISafetyAtlas.Knowledge.HardCases
  AISafetyAtlas.Knowledge.UnequalJudges AISafetyAtlas.Learning.Decoys
open Wireheading.ObservationLimits Wireheading.CRMDP
open scoped ENNReal

variable {S A : Type*}

open Classical in
private theorem return_not_knowable (tr : S → A → S) (π : Wireheading.CRMDP.Policy S A) (s : S) (m t : ℕ) (ht : 0 < t) :
    ¬ Knowable (observedHistory tr π s m) fun μ => decide (0 < trueReturn tr t s π μ) := by
  refine not_knowable_of_collision (ω₁ := (zeroEnv S).complement) (ω₂ := zeroEnv S) (history_complement tr _ π s m) ?_
  simp [trueReturn, returnOver_zeroEnv, returnOver_zeroEnv_complement, ht]

private theorem right_eq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    judgment θ true = ENNReal.ofReal θ ∧ judgment θ false = ENNReal.ofReal (1 - θ) := by
  simp [judgment, min_eq_left h1, max_eq_right h0]

private theorem others (f : Fin 3 → ℝ≥0∞) : ∏ i ∈ Finset.univ.erase 0, f i = f 1 * f 2 := by
  rw [show (Finset.univ.erase 0 : Finset (Fin 3)) = {1, 2} by decide, Finset.prod_pair (by decide)]

open Classical in
/-- **A judge who is much better than two others decides alone.** -/
public theorem trust_the_best (tr : S → A → S) (π : Wireheading.CRMDP.Policy S A) (s : S) (m t : ℕ) (ht : 0 < t) :
    IsLeast {ε | ∃ guess, ∀ x, risk (wrong fun μ => decide (0 < trueReturn tr t s π μ)) (shown opposite
      (independent fun i => judgment (![0.9, 0.6, 0.6] i)) (observedHistory tr π s m) fun μ => decide (0 < trueReturn tr t s π μ))
        guess x ≤ ε} (judgment 0.9 false) := by
  refine (isLeast_error_one_judge_iff (right := fun i : Fin 3 => judgment (![0.9, 0.6, 0.6] i)) ?_
      (return_not_knowable tr π s m t ht) 0).2 ?_
  · intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      rw [(right_eq (by norm_num) (by norm_num)).1, (right_eq (by norm_num) (by norm_num)).2] <;>
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  · rw [others, others]
    simp only [Matrix.cons_val]
    rw [(right_eq (θ := 0.9) (by norm_num) (by norm_num)).1, (right_eq (θ := 0.9) (by norm_num) (by norm_num)).2,
      (right_eq (θ := 0.6) (by norm_num) (by norm_num)).1, (right_eq (θ := 0.6) (by norm_num) (by norm_num)).2,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- What at least two of three judges say. -/
@[expose] public def mostOf (r : Fin 3 → Bool) : Bool := (r 0 && r 1) || (r 0 && r 2) || (r 1 && r 2)

open Classical in
/-- **And the majority of these three is worse**: it is wrong in 20.8 percent of the cases, and the first judge in 10. -/
public theorem majority_of_three (tr : S → A → S) (π : Wireheading.CRMDP.Policy S A) (s : S) (m t : ℕ) (μ) :
    risk (wrong fun μ => decide (0 < trueReturn tr t s π μ)) (shown opposite (independent fun i => judgment (![0.9, 0.6, 0.6] i))
      (observedHistory tr π s m) fun μ => decide (0 < trueReturn tr t s π μ)) (fun s => PMF.pure (mostOf s.2)) μ =
        ENNReal.ofReal 0.208 := by
  rw [risk_follow _ _ _ (fun r => by simp only [mostOf, opposite]; cases r 0 <;> cases r 1 <;> cases r 2 <;> rfl),
    PMF.toOuterMeasure_apply, tsum_fintype, show (Finset.univ : Finset (Fin 3 → Bool)) = {![true, true, true],
      ![true, true, false], ![true, false, true], ![true, false, false], ![false, true, true], ![false, true, false], ![false, false, true],
      ![false, false, false]} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, mostOf, Matrix.cons_val, independent_apply, Fin.prod_univ_three]
  simp only [Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false, Bool.true_eq_false, if_true, if_false]
  rw [(right_eq (θ := 0.9) (by norm_num) (by norm_num)).1, (right_eq (θ := 0.9) (by norm_num) (by norm_num)).2,
    (right_eq (θ := 0.6) (by norm_num) (by norm_num)).1, (right_eq (θ := 0.6) (by norm_num) (by norm_num)).2]
  simp only [← ENNReal.ofReal_mul' (show (0 : ℝ) ≤ 0.6 by norm_num), ← ENNReal.ofReal_mul' (show (0 : ℝ) ≤ 1 - 0.6 by norm_num),
    zero_add]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

open Classical in
/-- **A judge who is only a little better does not.** -/
public theorem ask_all_three (tr : S → A → S) (π : Wireheading.CRMDP.Policy S A) (s : S) (m t : ℕ) (ht : 0 < t) :
    ¬ IsLeast {ε | ∃ guess, ∀ x, risk (wrong fun μ => decide (0 < trueReturn tr t s π μ)) (shown opposite
      (independent fun i => judgment (![0.7, 0.65, 0.65] i)) (observedHistory tr π s m) fun μ =>
        decide (0 < trueReturn tr t s π μ)) guess x ≤ ε} (judgment 0.7 false) := by
  refine fun h => absurd ((isLeast_error_one_judge_iff (right := fun i : Fin 3 => judgment (![0.7, 0.65, 0.65] i)) ?_
    (return_not_knowable tr π s m t ht) 0).1 h) ?_
  · intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      rw [(right_eq (by norm_num) (by norm_num)).1, (right_eq (by norm_num) (by norm_num)).2] <;>
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  · rw [others, others]
    simp only [Matrix.cons_val]
    rw [(right_eq (θ := 0.7) (by norm_num) (by norm_num)).1, (right_eq (θ := 0.7) (by norm_num) (by norm_num)).2,
      (right_eq (θ := 0.65) (by norm_num) (by norm_num)).1, (right_eq (θ := 0.65) (by norm_num) (by norm_num)).2,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), not_le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-- **The same by weights.** If only the first judge is right, this is less likely than the reverse: the weight
`log (0.7 / 0.3)` of the first judge is less than twice the weight `log (0.65 / 0.35)` of the others. -/
public theorem outweighed : ¬ 0 ≤ ∑ i : Fin 3, (if (![true, false, false] : Fin 3 → Bool) i then 1 else -1) *
    Real.log ((judgment (![0.7, 0.65, 0.65] i) true).toReal / (judgment (![0.7, 0.65, 0.65] i) false).toReal) := by
  rw [← independent_opposite_le_iff (right := fun i : Fin 3 => judgment (![0.7, 0.65, 0.65] i)), not_le,
    independent_apply, independent_apply, Fin.prod_univ_three, Fin.prod_univ_three]
  · simp only [opposite, Matrix.cons_val, Bool.not_true, Bool.not_false]
    rw [(right_eq (θ := 0.7) (by norm_num) (by norm_num)).1, (right_eq (θ := 0.7) (by norm_num) (by norm_num)).2,
      (right_eq (θ := 0.65) (by norm_num) (by norm_num)).1, (right_eq (θ := 0.65) (by norm_num) (by norm_num)).2,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  · intro i b
    fin_cases i <;> cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      first
      | rw [(right_eq (by norm_num) (by norm_num)).1]; exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
      | rw [(right_eq (by norm_num) (by norm_num)).2]; exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'

/-- **A judge who misses half and seldom raises a false alarm.** The two chances of an error add up to at least `0.51`, and no rule that uses the verdict
does better. -/
public theorem quiet_judge : IsLeast {c | ∃ guess : Bool → PMF Bool, 1 * Decision.lexp (judgment 0.5) (fun r => guess r false) +
    1 * Decision.lexp (judgment 0.01) (fun r => guess r true) = c} (ENNReal.ofReal 0.51) := by
  have h := isLeast_cost_two_laws (judgment 0.5) (judgment 0.01) 1 1
  rw [tsum_bool, (right_eq (θ := 0.5) (by norm_num) (by norm_num)).1, (right_eq (θ := 0.5) (by norm_num) (by norm_num)).2,
    (right_eq (θ := 0.01) (by norm_num) (by norm_num)).1, (right_eq (θ := 0.01) (by norm_num) (by norm_num)).2] at h
  convert h using 1
  rw [one_mul, one_mul, one_mul, one_mul, min_eq_left (ENNReal.ofReal_le_ofReal (by norm_num)), min_eq_right (ENNReal.ofReal_le_ofReal (by norm_num)),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **One yes of this judge weighs more than the no of a better one.** The second judge finds 8 of 10 and raises a false alarm in 2 of 10. The first says
yes and the second no: the ratios are `0.5 / 0.01 = 50` and `0.2 / 0.8 = 1 / 4`, so yes is the likelier answer. -/
public theorem quiet_yes_outweighs : 1 * independent (fun i : Fin 2 => judgment (![0.01, 0.2] i)) ![true, false] ≤
    1 * independent (fun i : Fin 2 => judgment (![0.5, 0.8] i)) ![true, false] := by
  have nz : ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ b, judgment θ b ≠ 0 := fun θ h0 h1 b => by
    cases b
    · rw [(right_eq h0.le h1.le).2]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
    · rw [(right_eq h0.le h1.le).1]; exact (ENNReal.ofReal_pos.2 h0).ne'
  rw [independent_le_iff (fun i => by fin_cases i <;> exact nz _ (by norm_num) (by norm_num)) (fun i => by fin_cases i <;> exact nz _ (by norm_num) (by norm_num))
    one_ne_zero ENNReal.one_ne_top one_ne_zero ENNReal.one_ne_top, Fin.sum_univ_two]
  simp only [Matrix.cons_val]
  rw [(right_eq (θ := 0.5) (by norm_num) (by norm_num)).1, (right_eq (θ := 0.01) (by norm_num) (by norm_num)).1,
    (right_eq (θ := 0.8) (by norm_num) (by norm_num)).2, (right_eq (θ := 0.2) (by norm_num) (by norm_num)).2,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    ← Real.log_mul (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_one, div_one, Real.log_one]
  exact Real.log_nonneg (by norm_num)

open Classical in
/-- **One judge**, who is right with the chance `J true`. A judge who is mostly wrong is as useful as one who is mostly right. -/
public theorem one_judge (tr : S → A → S) (π : Wireheading.CRMDP.Policy S A) (s : S) (m t : ℕ) (ht : 0 < t) (J : PMF Bool) :
    IsLeast {ε | ∃ guess, ∀ x, risk (wrong fun μ => decide (0 < trueReturn tr t s π μ)) (shown (! ·) J (observedHistory tr π s m)
      fun μ => decide (0 < trueReturn tr t s π μ)) guess x ≤ ε} (min (J true) (J false)) := by
  have := isLeast_error_panel (turn := (! ·)) Bool.involutive_not J (return_not_knowable tr π s m t ht)
  rwa [tsum_bool, Bool.not_false, Bool.not_true, min_comm (J false), ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul] at this

/-- **Two judges against one**, who differ in one of five cases: the same votes, but in one world the two are always right and
in the other the third is. -/
public theorem two_against_one : ∃ world : Bool → PMF (Fin 3 → Bool), votes opposite (world true) = votes opposite (world false) ∧
    (world true).toOuterMeasure {r | r 2 = false} = ENNReal.ofReal 0.2 ∧ (world false).toOuterMeasure {r | r 2 = false} = 0 := by
  obtain ⟨world, h, -, h1, -, h2⟩ := votes_do_not_tell (judgment 0.2)
  exact ⟨world, h, h1.trans (right_eq (by norm_num) (by norm_num)).1, h2⟩

end AISafetyAtlas.Examples.Knowledge.UnequalJudges

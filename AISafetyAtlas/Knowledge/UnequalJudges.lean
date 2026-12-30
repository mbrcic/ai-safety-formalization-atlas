module

public import AISafetyAtlas.Knowledge.HardCases

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-!
# Judges of different quality: vote, or trust the best one?

Several judges look at a case and say yes or no. Some are better than others, and their mistakes may go together in any way.
Counting votes is then not always the best rule: one good judge can be better than the majority.

* `isLeast_error_panel` -- **the least error of any panel.** The usual view does not settle the question. If `J` is the chance
  of each pattern of right and wrong verdicts, the least worst-case error is half of the mass that `J` shares with the opposite
  patterns. The rule `likelier` reaches it: it takes the answer for which the verdicts are more likely.
* `isLeast_error_follow_iff` -- **when a simple rule is the best one**, such as to follow one judge or an odd majority: exactly
  if each pattern in which the rule is right is at least as likely as the opposite pattern.
* `isLeast_error_one_judge_iff` -- **when one judge is enough**, for independent judges: exactly if the odds that this judge is
  right are at least the product of the odds of all others.
* `independent_opposite_le_iff` -- independent judges are weighed by the logarithm of their odds.
* `isLeast_cost_two_laws`, `independent_le_iff` -- **judges who miss more often than they raise false alarms**, or the other way round, and errors that
  cost different amounts: the least cost, and the weights of the yes and of the no of each judge.
* `votes_do_not_tell` -- **votes without labels do not show whom to trust.** Two worlds have the same votes, and different
  judges are always right in them.

`scripts/how_many_checks.py panel` computes the numbers for given judges.

## Scope

* Yes-or-no questions. In the results on the worst-case error, judges are wrong equally often for both answers. `isLeast_cost_two_laws` and
  `independent_le_iff` do not ask this; they are on the sum of the costs of the two errors.
* The best rule needs the chances of the patterns. In practice they come from cases with known answers.
* `J` does not depend on the case. If the mistakes of the judges go together, this is part of `J`, but a rule cannot see which
  cases are hard.
* The patterns can be of any type with an operation that turns verdicts round, so judges who sometimes give no verdict are
  covered.

## Provenance

That independent judges are best weighed by the logarithm of their odds is due to S. Nitzan and J. Paroush, *Optimal decision
rules in uncertain dichotomous choice situations*, International Economic Review 23 (1982), and to L. Shapley and B. Grofman,
*Optimizing group judgmental accuracy in the presence of interdependencies*, Public Choice 43 (1984), who also treat judges
whose mistakes go together; their Theorem III is the case of `isLeast_error_follow_iff` for the majority of judges who are
alike. The least error is the usual one for two hypotheses. The weights for judges with their own rates of misses and false alarms are those of
Z. Chair and P. Varshney, *Optimal data fusion in multiple sensor detection systems*, IEEE Transactions on Aerospace and Electronic Systems 22
(1986). That votes alone do not show whether to trust the majority is shown
for language models by Z. Wang et al., *When majority vote hurts* (preprint, 2026). Here the rules are compared for the worst
case behind a view that does not settle the question. No novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.UnequalJudges

open AISafetyAtlas.Decision AISafetyAtlas.Knowledge.AuditFactor AISafetyAtlas.Knowledge.HardCases AISafetyAtlas.Learning.Decoys
open scoped ENNReal

variable {Ω O R ι : Type*}

/-! ## Any panel -/

/-- **What a panel shows.** `J` is the chance of each pattern of right and wrong verdicts. If the answer is yes, the pattern is
what is seen; if it is no, each verdict is the other way round, which `turn` does. The usual view is shown as well. -/
@[expose] public noncomputable def shown (turn : R → R) (J : PMF R) (obs : Ω → O) (ask : Ω → Bool) (x : Ω) : PMF (O × R) :=
  J.map fun r => (obs x, if ask x then r else turn r)

open Classical in
/-- **The best rule**: say yes if what is seen is likelier for yes than for no, and throw a coin if it is equally likely. -/
@[expose] public noncomputable def likelier (turn : R → R) (J : PMF R) (s : O × R) : PMF Bool :=
  if J (turn s.2) < J s.2 then PMF.pure true else if J (turn s.2) = J s.2 then PMF.uniformOfFintype Bool else PMF.pure false

private theorem risk_shown (turn : R → R) (J : PMF R) (obs : Ω → O) (ask : Ω → Bool) (guess : O × R → PMF Bool) (x : Ω) :
    risk (wrong ask) (shown turn J obs ask) guess x =
      ∑' r, J r * lexp (guess (obs x, if ask x then r else turn r)) (wrong ask x) := by
  rw [risk, lexp_bind, shown, lexp_map, lexp]

private theorem wrong_add (p : PMF Bool) :
    lexp p (fun y => if y = true then 0 else 1) + lexp p (fun y => if y = false then 0 else 1) = 1 := by
  rw [← lexp_add]
  refine Eq.trans ?_ (lexp_const p 1)
  congr 1; funext y; cases y <;> simp

private theorem wrong_eq (ask : Ω → Bool) (x : Ω) : wrong ask x = fun y => if y = ask x then 0 else 1 := by funext y; simp [wrong]

private theorem tsum_turn {turn : R → R} (ht : Function.Involutive turn) (f : R → ℝ≥0∞) : ∑' r, f (turn r) = ∑' r, f r :=
  (ht.toPerm turn).tsum_eq f

private theorem two_risk_likelier {turn : R → R} (ht : Function.Involutive turn) (J : PMF R) (obs : Ω → O) (ask : Ω → Bool)
    (x : Ω) :
    2 * risk (wrong ask) (shown turn J obs ask) (likelier turn J) x = ∑' r, min (J r) (J (turn r)) := by
  classical
  have hu : ∀ b : Bool, lexp (PMF.uniformOfFintype Bool) (fun y => if y = b then 0 else 1) = 2⁻¹ := fun b => by
    rw [lexp, tsum_bool]; cases b <;> simp
  have e : ∀ r, lexp (likelier turn J (obs x, if ask x then r else turn r)) (wrong ask x) =
      if J (turn r) < J r then 0 else if J (turn r) = J r then 2⁻¹ else 1 := fun r => by
    rw [wrong_eq]
    unfold likelier
    cases ask x
    · simp only [Bool.false_eq_true, if_false, ht r]
      rcases lt_trichotomy (J (turn r)) (J r) with h | h | h
      · rw [if_neg h.not_gt, if_neg h.ne', if_pos h]; simp [lexp_pure]
      · rw [if_neg (by rw [h]; exact lt_irrefl _), if_pos h.symm, if_neg (by rw [h]; exact lt_irrefl _), if_pos h, hu]
      · rw [if_pos h, if_neg h.not_gt, if_neg h.ne']; simp [lexp_pure]
    · simp only [if_true]
      split_ifs
      · simp [lexp_pure]
      · rw [hu]
      · simp [lexp_pure]
  rw [risk_shown, two_mul]
  simp only [e]
  nth_rewrite 2 [← tsum_turn ht]
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun r => ?_
  rw [ht r]
  rcases lt_trichotomy (J (turn r)) (J r) with h | h | h
  · rw [if_pos h, if_neg h.not_gt, if_neg h.ne', min_eq_right h.le]; simp
  · rw [if_neg (by rw [h]; exact lt_irrefl _), if_pos h, if_neg (by rw [h]; exact lt_irrefl _), if_pos h.symm, h, min_self,
      ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  · rw [if_neg h.not_gt, if_neg h.ne', if_pos h, min_eq_left h.le]; simp

/-- **The least error of any panel.** The observation does not settle a yes-or-no question. The verdicts may depend on each
other in any way, and judges may differ. Then the least worst-case error is half of the mass that the patterns share with their
opposites, and `likelier` reaches it. -/
public theorem isLeast_error_panel {turn : R → R} (ht : Function.Involutive turn) (J : PMF R) {obs : Ω → O} {ask : Ω → Bool}
    (h : ¬ Knowable obs ask) : IsLeast {ε | ∃ guess, ∀ x, risk (wrong ask) (shown turn J obs ask) guess x ≤ ε}
      (2⁻¹ * ∑' r, min (J r) (J (turn r))) := by
  have half : ∀ a b : ℝ≥0∞, 2 * a = b → a = 2⁻¹ * b := fun a b hab => by
    rw [← hab, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  refine ⟨⟨likelier turn J, fun x => (half _ _ (two_risk_likelier ht J obs ask x)).le⟩, ?_⟩
  rintro ε ⟨guess, hb⟩
  obtain ⟨w⟩ := exists_witness_of_not_knowable h
  have pair : ∀ x y, obs x = obs y → ask x = true → ask y = false → ∑' r, min (J r) (J (turn r)) ≤ 2 * ε := fun x y ho hx hy => by
    refine le_trans ?_ ((add_le_add (hb x) (hb y)).trans_eq (two_mul ε).symm)
    rw [risk_shown, risk_shown, wrong_eq, wrong_eq, hx, hy, ← ho]
    simp only [if_true, Bool.false_eq_true, if_false]
    nth_rewrite 3 [← tsum_turn ht]
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun r => ?_
    rw [ht r]
    have := congrArg (min (J r) (J (turn r)) * ·) (wrong_add (guess (obs x, r)))
    simp only [mul_add, mul_one] at this
    rw [← this]
    exact add_le_add (mul_le_mul_left (min_le_left _ _) _) (mul_le_mul_left (min_le_right _ _) _)
  have key : ∑' r, min (J r) (J (turn r)) ≤ 2 * ε := by
    cases hx : ask w.left
    · exact pair _ _ w.sameObservation.symm (Bool.eq_true_of_not_eq_false fun hy => w.propertyDiffers (hx.trans hy.symm)) hx
    · exact pair _ _ w.sameObservation hx (Bool.eq_false_of_not_eq_true fun hy => w.propertyDiffers (hx.trans hy.symm))
  calc 2⁻¹ * ∑' r, min (J r) (J (turn r)) ≤ 2⁻¹ * (2 * ε) := by gcongr
    _ = ε := by rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- A rule that treats yes and no alike is wrong as often as `follow` is on the patterns of right and wrong verdicts. -/
public theorem risk_follow {turn : R → R} (J : PMF R) (obs : Ω → O) (ask : Ω → Bool) {follow : R → Bool}
    (hf : ∀ r, follow (turn r) = !follow r) (x : Ω) :
    risk (wrong ask) (shown turn J obs ask) (fun s => PMF.pure (follow s.2)) x = J.toOuterMeasure {r | follow r = false} := by
  classical
  rw [risk_shown, PMF.toOuterMeasure_apply]
  refine tsum_congr fun r => ?_
  rw [lexp_pure, wrong_eq]
  cases ask x <;> cases h : follow r <;> simp [hf, h]

/-- **When a rule is the best one.** A rule that treats yes and no alike, for instance to follow one judge or the majority of
an odd number, has the least worst-case error exactly if each pattern in which it is right is at least as likely as the
opposite pattern. -/
public theorem isLeast_error_follow_iff {turn : R → R} (ht : Function.Involutive turn) (J : PMF R) {obs : Ω → O} {ask : Ω → Bool}
    (h : ¬ Knowable obs ask) {follow : R → Bool} (hf : ∀ r, follow (turn r) = !follow r) :
    IsLeast {ε | ∃ guess, ∀ x, risk (wrong ask) (shown turn J obs ask) guess x ≤ ε} (J.toOuterMeasure {r | follow r = false}) ↔
      ∀ r, follow r = true → J (turn r) ≤ J r := by
  classical
  have two : 2 * J.toOuterMeasure {r | follow r = false} = ∑' r, if follow r then J (turn r) else J r := by
    rw [PMF.toOuterMeasure_apply, two_mul]
    nth_rewrite 2 [← tsum_turn ht]
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun r => ?_
    cases hr : follow r <;> simp [Set.indicator, hf, hr]
  have ge : ∀ r, min (J r) (J (turn r)) ≤ if follow r then J (turn r) else J r := fun r => by
    split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _
  have eq2 : ∀ a b : ℝ≥0∞, 2⁻¹ * a = b ↔ a = 2 * b := fun a b => by
    constructor
    · rintro rfl; rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    · rintro rfl; rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have least := isLeast_error_panel ht J h
  constructor
  · intro hl r hr
    by_contra! hlt
    have e := (eq2 _ _).1 (least.unique hl)
    rw [two] at e
    have fin : ∑' r, min (J r) (J (turn r)) ≠ ⊤ :=
      ((ENNReal.tsum_le_tsum fun r => min_le_left _ _).trans_lt (by rw [J.tsum_coe]; exact ENNReal.one_lt_top)).ne
    refine (ENNReal.tsum_lt_tsum fin ge (i := r) ?_).ne e
    rw [if_pos hr, min_eq_left hlt.le]; exact hlt
  · intro hr
    have : 2⁻¹ * ∑' r, min (J r) (J (turn r)) = J.toOuterMeasure {r | follow r = false} := by
      rw [eq2, two]
      refine tsum_congr fun r => ?_
      cases hh : follow r
      · have := hr (turn r) (by rw [hf, hh]; rfl)
        rw [ht r] at this
        simp [min_eq_left this]
      · simp [min_eq_right (hr r hh)]
    rwa [← this]

/-- **Judges who are wrong more often on one side.** `P` is the law of the verdicts if the answer is yes, and `N` if it is no: any two laws. A
missed yes costs `a` and a false yes costs `b`; these can also hold how often each answer comes. The least cost of a rule is the sum of the
smaller ones of `a * P r` and `b * N r`. To say yes where `a * P r` is not the smaller one reaches it. -/
public theorem isLeast_cost_two_laws (P N : PMF R) (a b : ℝ≥0∞) :
    IsLeast {c | ∃ guess : R → PMF Bool, a * lexp P (fun r => guess r false) + b * lexp N (fun r => guess r true) = c}
      (∑' r, min (a * P r) (b * N r)) := by
  classical
  have e : ∀ guess : R → PMF Bool, a * lexp P (fun r => guess r false) + b * lexp N (fun r => guess r true) =
      ∑' r, (a * P r * guess r false + b * N r * guess r true) := fun guess => by
    rw [ENNReal.tsum_add, lexp, lexp, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]; simp only [mul_assoc]
  constructor
  · refine ⟨fun r => PMF.pure (decide (b * N r ≤ a * P r)), ?_⟩
    rw [e]
    refine tsum_congr fun r => ?_
    by_cases h : b * N r ≤ a * P r
    · simp [h]
    · simp [h, (not_le.1 h).le]
  · rintro c ⟨guess, rfl⟩
    rw [e]
    refine ENNReal.tsum_le_tsum fun r => ?_
    have one : guess r false + guess r true = 1 := by
      have := (guess r).tsum_coe; rw [tsum_bool] at this; exact this
    calc min (a * P r) (b * N r) = min (a * P r) (b * N r) * guess r false + min (a * P r) (b * N r) * guess r true := by rw [← mul_add, one, mul_one]
      _ ≤ _ := by gcongr; exacts [min_le_left _ _, min_le_right _ _]

/-! ## Independent judges -/

/-- The opposite pattern: whoever was right is wrong. -/
@[expose] public def opposite (r : ι → Bool) : ι → Bool := fun i => !r i

public theorem opposite_involutive : Function.Involutive (opposite (ι := ι)) := fun r => by funext i; simp [opposite]

variable [Fintype ι] [DecidableEq ι]

/-- **A panel of independent judges**, each with their own chance of a right verdict. -/
@[expose] public noncomputable def independent (right : ι → PMF Bool) : PMF (ι → Bool) :=
  PMF.ofFintype (fun r => ∏ i, right i (r i)) (by
    have := (Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool)) fun i b => right i b).symm
    rw [Fintype.piFinset_univ] at this
    rw [this]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← tsum_fintype (L := .unconditional _), (right i).tsum_coe])

public theorem independent_apply (right : ι → PMF Bool) (r : ι → Bool) : independent right r = ∏ i, right i (r i) := rfl

/-- **When the best judge alone is as good as any rule**, for independent judges who are right at least half of the time:
exactly if this judge being right and all others wrong is at least as likely as the reverse. -/
public theorem isLeast_error_one_judge_iff {right : ι → PMF Bool} (hr : ∀ i, right i false ≤ right i true) {obs : Ω → O}
    {ask : Ω → Bool} (h : ¬ Knowable obs ask) (k : ι) :
    IsLeast {ε | ∃ guess, ∀ x, risk (wrong ask) (shown opposite (independent right) obs ask) guess x ≤ ε} (right k false) ↔
      right k false * ∏ i ∈ Finset.univ.erase k, right i true ≤ right k true * ∏ i ∈ Finset.univ.erase k, right i false := by
  have split : ∀ r : ι → Bool, independent right r = right k (r k) * ∏ i ∈ Finset.univ.erase k, right i (r i) := fun r =>
    (Finset.mul_prod_erase Finset.univ (fun i => right i (r i)) (Finset.mem_univ k)).symm
  have err : (independent right).toOuterMeasure {r | r k = false} = right k false := by
    have e : ∀ r : ι → Bool, {r | r k = false}.indicator (independent right) r =
        ∏ i, if i = k then (if r i then 0 else right i false) else right i (r i) := fun r => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), if_pos rfl, Set.indicator_apply, split,
        Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)]
      by_cases hk : r k = false
      · simp [hk]
      · simp [hk]
    rw [PMF.toOuterMeasure_apply, tsum_congr e, tsum_fintype]
    have := (Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool)) fun i b =>
      if i = k then (if b then 0 else right i false) else right i b).symm
    rw [Fintype.piFinset_univ] at this
    rw [this, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Finset.prod_eq_one, mul_one]
    · simp
    · intro i hi
      simp only [if_neg (Finset.ne_of_mem_erase hi)]
      rw [← tsum_fintype (L := .unconditional _), (right i).tsum_coe]
  have key := isLeast_error_follow_iff opposite_involutive (independent right) h (follow := fun r => r k) (fun r => rfl)
  rw [err] at key
  rw [key]
  have only : ∀ f : ι → Bool → ℝ≥0∞, ∏ i ∈ Finset.univ.erase k, f i (decide (i = k)) = ∏ i ∈ Finset.univ.erase k, f i false :=
    fun f => Finset.prod_congr rfl fun i hi => by rw [decide_eq_false (Finset.ne_of_mem_erase hi)]
  constructor
  · intro H
    have := H (fun i => decide (i = k)) (by simp)
    rw [split, split] at this
    simp only [opposite, decide_true, Bool.not_true] at this
    rwa [only fun i b => right i !b, only fun i b => right i b] at this
  · intro H r hk
    have hk : r k = true := hk
    have lo : ∀ i b, right i false ≤ right i b := fun i b => by cases b <;> simp [hr]
    have hi : ∀ i b, right i b ≤ right i true := fun i b => by cases b <;> simp [hr]
    rw [split, split, hk, show opposite r k = false by simp [opposite, hk]]
    exact ((mul_le_mul_right (Finset.prod_le_prod' fun i _ => hi i _) _).trans H).trans
      (mul_le_mul_right (Finset.prod_le_prod' fun i _ => lo i _) _)

/-- **How to weigh independent judges who are wrong more often on one side.** `hit i b` is the chance of the verdict `b` of the judge `i` if the
answer is yes, and `fa i b` if it is no. Each verdict counts with the logarithm of the ratio of these two chances, so the yes and the no of one
judge can have different weights. The costs set the bar that the sum has to reach for a yes. All four chances of each judge must be above 0. A judge who gave no false alarm in a small
sample needs a corrected estimate first. -/
public theorem independent_le_iff {hit fa : ι → PMF Bool} (h0 : ∀ i b, hit i b ≠ 0) (f0 : ∀ i b, fa i b ≠ 0) {a b : ℝ≥0∞} (a0 : a ≠ 0) (a1 : a ≠ ⊤) (b0 : b ≠ 0) (b1 : b ≠ ⊤) (r : ι → Bool) :
    b * independent fa r ≤ a * independent hit r ↔ Real.log (b.toReal / a.toReal) ≤ ∑ i, Real.log ((hit i (r i)).toReal / (fa i (r i)).toReal) := by
  have ph : ∀ i, 0 < (hit i (r i)).toReal := fun i => ENNReal.toReal_pos (h0 i _) ((hit i).apply_ne_top _)
  have pf : ∀ i, 0 < (fa i (r i)).toReal := fun i => ENNReal.toReal_pos (f0 i _) ((fa i).apply_ne_top _)
  have pa := ENNReal.toReal_pos a0 a1
  have pb := ENNReal.toReal_pos b0 b1
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top b1 ((independent fa).apply_ne_top _)) (ENNReal.mul_ne_top a1 ((independent hit).apply_ne_top _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, independent_apply, independent_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Real.log_prod fun i _ => (div_pos (ph i) (pf i)).ne', Finset.prod_div_distrib,
    Real.log_le_log_iff (div_pos pb pa) (div_pos (Finset.prod_pos fun i _ => ph i) (Finset.prod_pos fun i _ => pf i)),
    div_le_div_iff₀ pa (Finset.prod_pos fun i _ => pf i), mul_comm a.toReal]

/-- **How to weigh independent judges**: by the logarithm of the odds that a judge is right. A pattern is at least as likely as
its opposite exactly if the judges who are right have at least the weight of the others, so the best rule goes with the heavier
side. -/
public theorem independent_opposite_le_iff {right : ι → PMF Bool} (h0 : ∀ i b, right i b ≠ 0) (r : ι → Bool) :
    independent right (opposite r) ≤ independent right r ↔
      0 ≤ ∑ i, (if r i then 1 else -1) * Real.log ((right i true).toReal / (right i false).toReal) := by
  have pos : ∀ i b, 0 < (right i b).toReal := fun i b => ENNReal.toReal_pos (h0 i b) ((right i).apply_ne_top b)
  rw [← ENNReal.toReal_le_toReal ((independent right).apply_ne_top _) ((independent right).apply_ne_top _), independent_apply,
    independent_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Real.log_le_log_iff (Finset.prod_pos fun i _ => pos i _) (Finset.prod_pos fun i _ => pos i _),
    Real.log_prod fun i _ => (pos i _).ne', Real.log_prod fun i _ => (pos i _).ne', ← sub_nonneg, ← Finset.sum_sub_distrib]
  refine iff_of_eq (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
  rw [Real.log_div (pos i _).ne' (pos i _).ne']
  cases hi : r i <;> simp [opposite, hi]

/-! ## Votes without labels -/

/-- What a panel shows if yes and no are equally likely and nobody knows the answer. -/
@[expose] public noncomputable def votes (turn : R → R) (J : PMF R) : PMF R :=
  (PMF.uniformOfFintype Bool).bind fun b => J.map fun r => if b then r else turn r

/-- **Votes alone do not tell whom to trust.** Two judges agree and a third may differ. In one world the two are always right,
in the other the third is. The votes are the same in both, so no amount of unlabelled votes settles whether the majority or the
third judge is better. -/
public theorem votes_do_not_tell (d : PMF Bool) :
    ∃ world : Bool → PMF (Fin 3 → Bool), votes opposite (world true) = votes opposite (world false) ∧
      (world true).toOuterMeasure {r | r 0 = false ∨ r 1 = false} = 0 ∧ (world true).toOuterMeasure {r | r 2 = false} = d true ∧
      (world false).toOuterMeasure {r | r 0 = false ∧ r 1 = false} = d true ∧ (world false).toOuterMeasure {r | r 2 = false}
          = 0 := by
  classical
  let one : Bool → Fin 3 → Bool := fun b => ![true, true, !b]
  let two : Bool → Fin 3 → Bool := fun b => ![!b, !b, true]
  have o0 : opposite (one false) = opposite (two false) := by funext i; fin_cases i <;> rfl
  have e0 : one false = two false := by funext i; fin_cases i <;> rfl
  have o1 : opposite (one true) = two true := by funext i; fin_cases i <;> rfl
  have o2 : opposite (two true) = one true := by funext i; fin_cases i <;> rfl
  refine ⟨fun b => if b then d.map one else d.map two, ?_, ?_, ?_, ?_, ?_⟩
  · ext r
    simp only [votes, if_true, Bool.false_eq_true, if_false, PMF.map_comp, PMF.bind_apply, tsum_bool, PMF.map_apply,
        Function.comp,
      PMF.uniformOfFintype_apply, e0, o1, o2]
    ring
  all_goals
    simp only [if_true, Bool.false_eq_true, if_false, PMF.toOuterMeasure_map_apply]
    rw [PMF.toOuterMeasure_apply, tsum_bool]
    simp [one, two]

end AISafetyAtlas.Knowledge.UnequalJudges

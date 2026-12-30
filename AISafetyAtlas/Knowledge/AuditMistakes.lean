module

public import AISafetyAtlas.Knowledge.AuditFactor
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Audits that can be wrong

In `Knowledge.AuditFactor` a check shows the right answer. Here it may be wrong: by a new mistake at each check, by the same
mistake at every check, or by something between the two.

* `audits_needed_of_shared` -- **a floor for all checks.** If a check looks alike in the situations with a part `κ` of its mass
  (`Decision.sharedAll`), it counts for at most `1 - κ` of a check: the chances of a bad answer add up to at least
  `(m - r) * (1 - q + q * κ) ^ n`.
* `isLeast_error_majority` -- **new mistakes at each check.** For a yes-or-no question that the observation does not settle,
  and checks that are right with a chance of at least one half, the least worst-case error is that of the majority of the
  checks, with a coin if there is a tie. `votesWrong` computes it step by step.
* `isLeast_error_mixed` -- **cases of different difficulty.** For each case all checks are right with the same chance, and this
  chance varies between cases. For such checks of equal quality the majority is still the best rule, if more right than wrong
  votes are at least as likely as the reverse.
* `le_error_mixed` -- **hard cases set a floor.** If cases in which checks are wrong more often than right are at most as likely as
  their mirror images, the error never falls below the chance of such cases. `Knowledge.HardCases` has both for the beta model.
* `isLeast_error_sameMistakes` -- **the same mistake at every check.** If the checks are wrong all the time with the chance
  `b ≤ 1/2`, and right all the time otherwise, the least worst-case error is `b + (1 - 2 * b) * (1 - q) ^ n / 2`. So it never falls
  below `b` (`le_error_sameMistakes`), however many checks are made.

## Scope

* As in `Knowledge.AuditFactor`: a check comes with the same chance at each look, and looking does not change the situation.
* The exact results are for yes-or-no questions, and for checks that are wrong equally often for both answers.
* All checks of a case are equally good. For judges of different quality the majority need not be the best rule: see
  `Knowledge.UnequalJudges`.
* The difficulty of a case does not depend on which answer is right, and the usual view does not show it.

## Provenance

That the majority is best for independent votes of equal quality is a case of the weighted majority rule of S. Nitzan and J.
Paroush, *Optimal decision rules in uncertain dichotomous choice situations*, International Economic Review 23 (1982). That
votes which rest on the same evidence cannot do better than the evidence is the theorem of F. Dietrich and C. List, *A model of
jury decisions where all jurors have the same evidence*, Synthese 142 (2004), for large juries; the floor by hard cases is of
this kind. Here both are stated for random checks behind a view that does not settle the question, against every rule. No
novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.AuditMistakes

open AISafetyAtlas.Decision AISafetyAtlas.Learning.Decoys AISafetyAtlas.Knowledge.SpotChecks AISafetyAtlas.Knowledge.AuditFactor
open MeasureTheory
open scoped ENNReal

variable {Ω O Y Q Z T ι : Type*}

private theorem lexp_audited (q : PMF Bool) (view : Ω → Q → PMF O) (check : Ω → Q → PMF Z) (x : Ω) (a : Q)
    (F : O × Option Z → ℝ≥0∞) : lexp (audited q view check x a) F =
      lexp (view x a) fun o => q true * lexp (check x a) (fun z => F (o, some z)) + q false * F (o, none) := by
  rw [audited, lexp_bind]
  congr 1; funext o
  rw [lexp_bind, lexp, tsum_bool]
  simp [lexp_pure, lexp_map, add_comm]

/-! ## A floor for all checks -/

private theorem sharedAll_audited_ge [Nonempty ι] (q : PMF Bool) (view : Ω → Q → PMF O) (check : Ω → Q → PMF Z) (x : ι → Ω)
    (h : ∀ i j a, view (x i) a = view (x j) a) (a : Q) :
    q false + q true * sharedAll (fun i => check (x i) a) ≤ sharedAll fun i => audited q view check (x i) a := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nonempty ι := ⟨i₀⟩
  have e : (fun i => audited q view check (x i) a) = fun i => (view (x i₀) a).bind fun o =>
      q.bind fun b => if b then (check (x i) a).map fun z => (o, some z) else PMF.pure (o, none) := by
    funext i; rw [audited, h i i₀ a]
  rw [e]
  refine le_trans ?_ (sharedAll_bind_ge (fun _ => view (x i₀) a) (fun i o =>
    q.bind fun b => if b then (check (x i) a).map fun z => (o, some z) else PMF.pure (o, none))
    (κ := q false + q true * sharedAll (fun i => check (x i) a)) fun o => ?_)
  · rw [sharedAll_const, one_mul]
  · have hn : ∀ i, (q.bind fun b => if b then (check (x i) a).map fun z => (o, some z) else PMF.pure (o, none)) (o, none)
      = q false := by
      intro i; rw [PMF.bind_apply, tsum_bool]; simp [PMF.map_apply]
    have hs : ∀ i z, (q.bind fun b => if b then (check (x i) a).map fun z => (o, some z) else PMF.pure (o, none)) (o, some z) =
        q true * check (x i) a z := by
      intro i z; rw [PMF.bind_apply, tsum_bool]
      simp only [if_true, Bool.false_eq_true, if_false, PMF.map_apply, PMF.pure_apply, Prod.mk.injEq, reduceCtorEq, and_false,
          mul_zero,
        zero_add, true_and, Option.some.injEq]
      rw [tsum_eq_single z (by simp +contextual [eq_comm])]; simp
    calc q false + q true * sharedAll (fun i => check (x i) a)
        = ∑' w : Option Z, ⨅ i, (q.bind fun b => if b then (check (x i) a).map fun z => (o, some z) else PMF.pure (o, none))
            (o, w) := by
          rw [← (Equiv.optionEquivSumPUnit.{0} Z).symm.tsum_eq, Summable.tsum_sum ENNReal.summable ENNReal.summable, add_comm]
          simp only [Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr, hn, hs, ciInf_const, sharedAll,
            tsum_fintype, Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]
          rw [← ENNReal.tsum_mul_left]
          congr 1
          exact tsum_congr fun z => ENNReal.mul_iInf' (fun h' _ => absurd h' (q.apply_ne_top _)) fun _ => ‹Nonempty ι›
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (f := fun w : Option Z => (o, w)) (fun _ _ h => (Prod.mk.inj h).2) _

/-- **A floor for all checks.** The situations `x i` look the same in the usual view, and a check looks alike in them with at
least the mass `κ`. No answer is good in more than `r` of the `m` situations. Then the chances of a bad answer add up to at
least `(m - r) * (1 - q + q * κ) ^ n`. For `κ = 0` this is `SpotChecks.spot_checks_needed`. -/
public theorem audits_needed_of_shared [Fintype ι] [Nonempty ι] (q : PMF Bool) (view : Ω → Q → PMF O) (check : Ω → Q → PMF Z)
    (next : List (O × Option Z) → PMF Q) (x : ι → Ω) (h : ∀ i j a, view (x i) a = view (x j) a) {κ : ℝ≥0∞}
    (hκ : ∀ a, κ ≤ sharedAll fun i => check (x i) a) (good : Ω → Set Y) {r : ℕ} (hr : ∀ y, {i | y ∈ good (x i)}.ncard ≤ r)
    (guess : List (O × Option Z) → PMF Y) (n : ℕ) : ((Fintype.card ι - r : ℕ) : ℝ≥0∞) * (q false + q true * κ) ^ n ≤
      ∑ i, ((looks next (audited q view check) (x i) n).bind guess).toOuterMeasure (good (x i))ᶜ :=
  error_ge_of_alike next _ x (fun a => le_trans (by gcongr; exact hκ a) (sharedAll_audited_ge q view check x h a)) good hr guess n

/-! ## New mistakes at each check -/

/-- **How often the majority is wrong** after `n` more looks, if the right answer leads by `d` votes. A look brings a vote with
the chance `q`, and a vote is right with the chance `right`. A tie is decided by a coin. -/
@[expose] public noncomputable def votesWrong (q right : PMF Bool) : ℕ → ℤ → ℝ≥0∞
  | 0, d => if 0 < d then 0 else if d = 0 then 2⁻¹ else 1
  | n + 1, d => q false * votesWrong q right n d +
      q true * (right true * votesWrong q right n (d + 1) + right false * votesWrong q right n (d - 1))

/-- What a check says if the answer is `b`: it is right with the chance `right`. -/
@[expose] public noncomputable def verdict (right : PMF Bool) (b : Bool) : PMF Bool := right.map (· == b)

/-- By how many votes `b` leads in a record. -/
@[expose] public def lead (l : List (O × Option Bool)) (b : Bool) : ℤ := (l.map fun e => match e.2 with
  | none => (0 : ℤ)
  | some z => if z = b then 1 else -1).sum

/-- **The majority of the checks**, and a coin if there is a tie. -/
@[expose] public noncomputable def majority (l : List (O × Option Bool)) : PMF Bool :=
  if 0 < lead l true then PMF.pure true else if lead l true = 0 then PMF.uniformOfFintype Bool else PMF.pure false

private theorem lead_append (l : List (O × Option Bool)) (o : O) (z : Option Bool) (b : Bool) :
    lead (l ++ [(o, z)]) b = lead l b + (match z with | none => 0 | some z => if z = b then 1 else -1) := by
  cases z <;> simp [lead]

private theorem lead_not (l : List (O × Option Bool)) (b : Bool) : lead l (!b) = - lead l b := by
  induction l with
  | nil => simp [lead]
  | cons e l ih =>
      have : ∀ c, lead (e :: l) c = (match e.2 with | none => (0:ℤ) | some z => if z = c then 1 else -1) + lead l c := fun c =>
          by simp [lead]
      rw [this, this, ih]
      rcases e with ⟨o, _ | z⟩
      · simp
      · cases z <;> cases b <;> simp <;> ring

private theorem lexp_verdict (right : PMF Bool) (b : Bool) (f : Bool → ℝ≥0∞) :
    lexp (verdict right b) f = right true * f b + right false * f (!b) := by
  rw [verdict, lexp_map, lexp, tsum_bool, add_comm]; simp

private theorem lexp_votes (q right : PMF Bool) (view : Ω → Q → PMF O) (ask : Ω → Bool) (next : List
    (O × Option Bool) → PMF Q) (x : Ω)
    (n k : ℕ) : lexp (looks next (audited q view fun x _ => verdict right (ask x)) x n) (fun l => votesWrong q right k (lead l
        (ask x))) =
      votesWrong q right (n + k) 0 := by
  induction n generalizing k with
  | zero => simp [looks, lexp_pure, lead]
  | succ n ih =>
      rw [looks, lexp_bind, show n + 1 + k = n + (k + 1) by omega, ← ih]
      congr 1; funext l
      rw [lexp_bind]
      have : ∀ a, lexp ((audited q view (fun x _ => verdict right (ask x)) x a).map fun o => l ++ [o])
          (fun l => votesWrong q right k (lead l (ask x))) = votesWrong q right (k + 1) (lead l (ask x)) := fun a => by
        rw [lexp_map, lexp_audited]
        simp only [lead_append, lexp_verdict, votesWrong]
        rw [lexp_const]; simp [add_comm, sub_eq_add_neg]
      simp only [this, lexp_const]

private theorem lexp_majority (l : List (O × Option Bool)) (ask : Ω → Bool) (x : Ω) (q right : PMF Bool) :
    lexp (majority l) (wrong ask x) = votesWrong q right 0 (lead l (ask x)) := by
  have hu : lexp (PMF.uniformOfFintype Bool) (wrong ask x) = 2⁻¹ := by
    rw [lexp, tsum_bool]; cases h : ask x <;> simp [wrong, h]
  have h2 : ask x = false → lead l false = - lead l true := fun _ => lead_not l true
  unfold majority votesWrong
  cases h : ask x
  · rw [h2 h]
    split_ifs <;> first | omega | (simp [hu]) | (simp [lexp_pure, wrong, h])
  · split_ifs <;> first | omega | (simp [hu]) | (simp [lexp_pure, wrong, h])

/-- The majority is wrong equally often in every situation. -/
public theorem risk_majority (q right : PMF Bool) (view : Ω → Q → PMF O) (ask : Ω → Bool) (next : List
    (O × Option Bool) → PMF Q) (x : Ω) (n : ℕ) :
    risk (wrong ask) (fun x => looks next (audited q view fun x _ => verdict right (ask x)) x n) majority x
        = votesWrong q right n 0 := by
  simp only [risk, lexp_bind, lexp_majority _ ask x q right]
  simpa using lexp_votes q right view ask next x n 0

/-! ## Every rule, against judges who find some cases harder than others -/

private theorem verdict_apply (right : PMF Bool) (b z : Bool) : verdict right b z = right (z == b) := by
  rw [verdict, PMF.map_apply, tsum_bool]; cases b <;> cases z <;> simp

private theorem wrong_add (ask : Ω → Bool) {x y : Ω} (h : ask x ≠ ask y) (p : PMF Bool) :
    lexp p (wrong ask x) + lexp p (wrong ask y) = 1 := by
  rw [← lexp_add, ← lexp_const p 1]
  congr 1; funext b
  cases b <;> cases hx : ask x <;> cases hy : ask y <;> simp_all [wrong]

private theorem looks_congr {Ω' : Type*} (next : List O → PMF Q) (v : Ω → Q → PMF O) (w : Ω' → Q → PMF O) {x : Ω} {y : Ω'}
    (h : ∀ a, v x a = w y a)
    (n : ℕ) : looks next v x n = looks next w y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [looks, looks, ih]; simp only [h]

/-- How much more likely the votes in a record are if the answer is `b`, compared with fair coins. -/
private noncomputable def odds (right : PMF Bool) (b : Bool) (l : List (O × Option Bool)) : ℝ≥0∞ :=
  (l.map fun e => match e.2 with | none => 1 | some z => 2 * verdict right b z).prod

/-- The record if the checks throw a fair coin. It is the same in situations that look the same. -/
private noncomputable def coins (q : PMF Bool) (view : Ω → Q → PMF O) (next : List (O × Option Bool) → PMF Q) (x : Ω) (n : ℕ) :
    PMF (List (O × Option Bool)) := looks next (audited q view fun _ _ => PMF.uniformOfFintype Bool) x n

private theorem odds_append (right : PMF Bool) (b : Bool) (l : List (O × Option Bool)) (o : O) (z : Option Bool) :
    odds right b (l ++ [(o, z)]) = odds right b l * (match z with | none => 1 | some z => 2 * verdict right b z) := by
  cases z <;> simp [odds]

private theorem lexp_coins (q right : PMF Bool) (view : Ω → Q → PMF O) (ask : Ω → Bool) (next : List
    (O × Option Bool) → PMF Q) (x : Ω)
    (n : ℕ) (f : List (O × Option Bool) → ℝ≥0∞) : lexp (looks next (audited q view fun x _ => verdict right (ask x)) x n) f =
      lexp (coins q view next x n) fun l => odds right (ask x) l * f l := by
  unfold coins
  induction n generalizing f with
  | zero => simp [looks, lexp_pure, odds]
  | succ n ih =>
      rw [looks, looks, lexp_bind, lexp_bind, ih]
      congr 1; funext l
      rw [lexp_bind, lexp_bind, ← lexp_const_mul]
      congr 1; funext a
      rw [lexp_map, lexp_map, lexp_audited, lexp_audited, ← lexp_const_mul]
      congr 1; funext o
      have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
      simp only [lexp, tsum_bool, odds_append, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
      have h3 : ∀ a b c d : ℝ≥0∞, 2⁻¹ * (a * (2 * b) * c) = a * (b * c) := fun a b c _ => by
        rw [show 2⁻¹ * (a * (2 * b) * c) = 2 * 2⁻¹ * (a * (b * c)) by ring, h2, one_mul]
      simp only [h3 _ _ _ 0]
      ring

private theorem odds_eq (b : Bool) (l : List (O × Option Bool)) : ∃ i j : ℕ, lead l b = i - j ∧ ∀ right : PMF Bool,
    odds right b l = 2 ^ (i + j) * (right true ^ i * right false ^ j) ∧
      odds right (!b) l = 2 ^ (i + j) * (right true ^ j * right false ^ i) := by
  induction l with
  | nil => exact ⟨0, 0, by simp [lead], fun r => by simp [odds]⟩
  | cons e l ih =>
      obtain ⟨i, j, h3, h⟩ := ih
      have hw : ∀ r c, odds r c (e :: l) = (match e.2 with | none => 1 | some z => 2 * verdict r c z) * odds r c l := fun r c
          => by
        simp [odds]
      have hl : lead (e :: l) b = (match e.2 with | none => (0:ℤ) | some z => if z = b then 1 else -1) + lead l b := by
        obtain ⟨o, _ | z⟩ := e <;> simp [lead]
      rcases e with ⟨o, _ | z⟩
      · exact ⟨i, j, by rw [hl, h3]; simp, fun r => by rw [hw, hw, (h r).1, (h r).2]; simp⟩
      · by_cases hz : z = b
        · subst hz
          refine ⟨i + 1, j, by rw [hl, h3]; simp; ring, fun r => ?_⟩
          have : (z == !z) = false := by cases z <;> rfl
          rw [hw, hw, (h r).1, (h r).2]
          simp only [verdict_apply, beq_self_eq_true, this]
          constructor <;> ring
        · refine ⟨i, j + 1, by rw [hl, h3]; simp [hz]; ring, fun r => ?_⟩
          have e1 : (z == b) = false := beq_eq_false_iff_ne.2 hz
          have e2 : (z == !b) = true := by cases z <;> cases b <;> simp_all
          rw [hw, hw, (h r).1, (h r).2]
          simp only [verdict_apply, e1, e2]
          constructor <;> ring

variable [MeasurableSpace T]

private theorem lexp_eq_support {X : Type*} (p : PMF X) (f : X → ℝ≥0∞) : lexp p f = ∑' x : p.support, p x * f x := by
  rw [lexp, tsum_subtype p.support fun x => p x * f x]
  exact tsum_congr fun x => by by_cases h : p x = 0 <;> simp [Set.indicator, h]

private theorem measurable_lexp {X : Type*} (p : PMF X) {F : T → X → ℝ≥0∞} (h : ∀ x, Measurable fun t => F t x) :
    Measurable fun t => lexp p (F t) := by
  simp only [lexp_eq_support]
  have := p.support_countable.to_subtype
  exact Measurable.tsum fun x => (h _).const_mul _

private theorem lintegral_lexp {X : Type*} (μ : Measure T) (p : PMF X) {F : T → X → ℝ≥0∞} (h : ∀ x, Measurable fun t => F t x) :
    ∫⁻ t, lexp p (F t) ∂μ = lexp p fun x => ∫⁻ t, F t x ∂μ := by
  simp only [lexp_eq_support]
  have := p.support_countable.to_subtype
  rw [lintegral_tsum fun x => ((h _).const_mul _).aemeasurable]
  exact tsum_congr fun x => lintegral_const_mul _ (h _)

private theorem measurable_false {right : T → PMF Bool} (h : Measurable fun t => right t true) : Measurable fun t =>
    right t false := by
  have : (fun t => right t false) = fun t => 1 - right t true := by
    funext t
    have e : right t false + right t true = 1 := by rw [← tsum_bool, (right t).tsum_coe]
    exact ENNReal.eq_sub_of_add_eq ((right t).apply_ne_top _) e
  rw [this]; exact h.const_sub 1

private theorem measurable_odds {right : T → PMF Bool} (h : Measurable fun t => right t true) (b : Bool) (l : List
    (O × Option Bool)) :
    Measurable fun t => odds (right t) b l := by
  obtain ⟨i, j, -, e⟩ := odds_eq b l
  simp only [fun t => (e (right t)).1]
  exact ((h.pow_const i).mul ((measurable_false h).pow_const j)).const_mul _

private theorem mixed_risk (μ : Measure T) {right : T → PMF Bool} (hr : Measurable fun t => right t true) (q : PMF Bool)
    (view : Ω → Q → PMF O) (ask : Ω → Bool) (next : List (O × Option Bool) → PMF Q) (n : ℕ) (guess) (x : Ω)
        (l₀ : Ω → Bool → ℝ≥0∞) :
    ∫⁻ t, risk l₀ (fun x => looks next (audited q view fun x _ => verdict (right t) (ask x)) x n) guess x ∂μ =
      lexp (coins q view next x n) fun l => (∫⁻ t, odds (right t) (ask x) l ∂μ) * lexp (guess l) (l₀ x) := by
  simp only [risk, lexp_bind, lexp_coins q _ view ask next x n]
  rw [lintegral_lexp μ _ fun l => (measurable_odds hr _ l).mul_const _]
  congr 1; funext l
  exact lintegral_mul_const _ (measurable_odds hr _ l)

private theorem measurable_risk {right : T → PMF Bool} (hr : Measurable fun t => right t true) (q : PMF Bool)
    (view : Ω → Q → PMF O) (ask : Ω → Bool) (next : List (O × Option Bool) → PMF Q) (n : ℕ) (guess) (x : Ω)
        (l₀ : Ω → Bool → ℝ≥0∞) :
    Measurable fun t => risk l₀ (fun x => looks next (audited q view fun x _ => verdict (right t) (ask x)) x n) guess x := by
  simp only [risk, lexp_bind, lexp_coins q _ view ask next x n]
  exact measurable_lexp _ fun l => (measurable_odds hr _ l).mul_const _

/-- **For equally good checks the majority is best also if some cases are harder than others.** For each case a kind `t` is
drawn from `μ`, and all checks of the case are right with the chance `right t`, independently of each other. So mistakes repeat
in the hard cases. If more votes for the right answer than against it are at least as likely as the reverse (`heavy`), no rule
does better than the majority. `μ` need not be discrete. -/
public theorem isLeast_error_mixed {obs : Ω → O} {ask : Ω → Bool} (h : ¬ Knowable obs ask) (q : PMF Bool) (μ : Measure T)
    {right : T → PMF Bool} (hr : Measurable fun t => right t true)
    (heavy : ∀ i j : ℕ, j ≤ i → ∫⁻ t, right t true ^ j * right t false ^ i ∂μ ≤ ∫⁻ t, right t true ^ i * right t false ^ j ∂μ)
    (next : List (O × Option Bool) → PMF Q) (n : ℕ) : IsLeast {ε | ∃ guess, ∀ x, ∫⁻ t, risk (wrong ask)
      (fun x => looks next (audited q (fun x _ => PMF.pure (obs x)) fun x _ => verdict (right t) (ask x)) x n) guess x ∂μ ≤ ε}
      (∫⁻ t, votesWrong q (right t) n 0 ∂μ) := by
  refine ⟨⟨majority, fun x => (lintegral_congr fun t => risk_majority q (right t) _ ask next x n).le⟩, ?_⟩
  rintro ε ⟨guess, hb⟩
  obtain ⟨w⟩ := exists_witness_of_not_knowable h
  have hy : ask w.right = !ask w.left := Bool.eq_not.2 w.propertyDiffers.symm
  have same : coins q (fun x (_ : Q) => PMF.pure (obs x)) next w.right n = coins q (fun x _ => PMF.pure (obs x)) next w.left n :=
    looks_congr next _ _ (fun a => by simp [audited, w.sameObservation]) n
  have opt : ∀ g : List (O × Option Bool) → PMF Bool, _ := fun g => congrArg₂ (· + ·)
    (mixed_risk μ hr q (fun x (_ : Q) => PMF.pure (obs x)) ask next n g w.left (wrong ask))
    (mixed_risk μ hr q (fun x (_ : Q) => PMF.pure (obs x)) ask next n g w.right (wrong ask))
  have hm := opt majority
  have hg := opt guess
  simp only [risk_majority, same, ← lexp_add] at hm hg
  have := add_le_add (hb w.left) (hb w.right)
  rw [hg] at this
  rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top, two_mul, two_mul, hm]
  refine le_trans (lexp_mono _ fun l _ => ?_) this
  have total := wrong_add ask w.propertyDiffers (guess l)
  obtain ⟨i, j, hl, ho⟩ := odds_eq (ask w.left) l
  have hd := measurable_false hr
  have eA : ∫⁻ t, odds (right t) (ask w.left) l ∂μ = 2 ^ (i + j) * ∫⁻ t, right t true ^ i * right t false ^ j ∂μ := by
    simp only [fun t => (ho (right t)).1]; exact lintegral_const_mul _ ((hr.pow_const _).mul (hd.pow_const _))
  have eB : ∫⁻ t, odds (right t) (!ask w.left) l ∂μ = 2 ^ (i + j) * ∫⁻ t, right t true ^ j * right t false ^ i ∂μ := by
    simp only [fun t => (ho (right t)).2]; exact lintegral_const_mul _ ((hr.pow_const _).mul (hd.pow_const _))
  rw [lexp_majority l ask w.left q q, lexp_majority l ask w.right q q, hy, lead_not, hl]
  unfold votesWrong
  have hAB : j ≤ i → ∫⁻ t, odds (right t) (!ask w.left) l ∂μ ≤ ∫⁻ t, odds (right t) (ask w.left) l ∂μ := fun hij => by
    rw [eA, eB]; exact mul_le_mul_right (heavy i j hij) _
  have hBA : i ≤ j → ∫⁻ t, odds (right t) (ask w.left) l ∂μ ≤ ∫⁻ t, odds (right t) (!ask w.left) l ∂μ := fun hij => by
    rw [eA, eB]; exact mul_le_mul_right (heavy j i hij) _
  set A := ∫⁻ t, odds (right t) (ask w.left) l ∂μ
  set B := ∫⁻ t, odds (right t) (!ask w.left) l ∂μ
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), mul_zero, add_zero, ← total, mul_add]
    gcongr; exact hBA hij.le
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), le_antisymm (hBA le_rfl) (hAB le_rfl),
      ← mul_add,
      ← mul_add, total, ENNReal.inv_two_add_inv_two]
  · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), mul_zero, zero_add, ← total, mul_add]
    gcongr; exact hAB hij.le

/-- **Hard cases set a floor.** `flip` exchanges the kinds on which checks are right and wrong equally often in reverse. If
each set of kinds in `H` is at most as likely as its mirror image, the worst-case error is at least the chance of `H`, however
many checks are made. -/
public theorem le_error_mixed {obs : Ω → O} {ask : Ω → Bool} (h : ¬ Knowable obs ask) (q : PMF Bool) (μ : Measure T)
    {right : T → PMF Bool} (hr : Measurable fun t => right t true) {flip : T → T} (hf : Measurable flip)
    (swap : ∀ t b, right (flip t) b = right t !b) {H : Set T} (hH : MeasurableSet H) (dis : Disjoint H (flip ⁻¹' H))
    (light : ∀ A ⊆ H, MeasurableSet A → μ A ≤ μ (flip ⁻¹' A)) (next : List (O × Option Bool) → PMF Q) (n : ℕ) {ε : ℝ≥0∞} (guess)
    (hε : ∀ x, ∫⁻ t, risk (wrong ask) (fun x => looks next (audited q (fun x _ => PMF.pure (obs x)) fun x _ =>
      verdict (right t) (ask x)) x n) guess x ∂μ ≤ ε) : μ H ≤ ε := by
  obtain ⟨w⟩ := exists_witness_of_not_knowable h
  set G : Ω → T → ℝ≥0∞ := fun x t => risk (wrong ask) (fun x => looks next (audited q (fun x _ => PMF.pure (obs x)) fun x _ =>
      verdict (right t) (ask x)) x n) guess x with hG
  have mG : ∀ x, Measurable (G x) := fun x => measurable_risk hr q _ ask next n guess x _
  have le : μ.restrict H ≤ (μ.map flip).restrict H := Measure.le_iff.2 fun A hA => by
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA, Measure.map_apply hf (hA.inter hH)]
    exact light _ Set.inter_subset_right (hA.inter hH)
  have one : ∀ x y, obs x = obs y → ask x ≠ ask y → μ H ≤ ∫⁻ t in H, G x t ∂μ + ∫⁻ t in flip ⁻¹' H, G y t ∂μ := fun x y ho ha
      => by
    have e : ∀ t, G x t + G y (flip t) = 1 := fun t => by
      have : looks next (audited q (fun x _ => PMF.pure (obs x)) fun x _ => verdict (right (flip t)) (ask x)) y n =
          looks next (audited q (fun x _ => PMF.pure (obs x)) fun x _ => verdict (right t) (ask x)) x n := by
        refine looks_congr next _ _ (fun a => ?_) n
        have hv : verdict (right (flip t)) (ask y) = verdict (right t) (ask x) := by
          ext z; rw [verdict_apply, verdict_apply, swap]; congr 1
          cases z <;> cases h1 : ask x <;> cases h2 : ask y <;> simp_all
        simp only [audited, ho, hv]
      simp only [hG, risk, this]; exact wrong_add ask ha _
    have e1 : ∫⁻ t in flip ⁻¹' H, G y t ∂μ = ∫⁻ t in H, G y (flip t) ∂(μ.map flip) := by
      have ff : ∀ t, right (flip (flip t)) = right t := fun t => by ext b; rw [swap, swap, Bool.not_not]
      rw [setLIntegral_map (f := fun t => G y (flip t)) hH ((mG y).comp hf) hf]
      simp only [hG, ff]
    calc μ H = ∫⁻ t in H, G x t + G y (flip t) ∂μ := by simp [e]
      _ = ∫⁻ t in H, G x t ∂μ + ∫⁻ t in H, G y (flip t) ∂μ := lintegral_add_left (mG x) _
      _ ≤ _ := by rw [e1]; gcongr
  have two : ∀ x, ∫⁻ t in H, G x t ∂μ + ∫⁻ t in flip ⁻¹' H, G x t ∂μ ≤ ε := fun x => by
    rw [← lintegral_union (hf hH) dis]; exact (setLIntegral_le_lintegral _ _).trans (hε x)
  rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top, two_mul, two_mul]
  refine (add_le_add (one w.left w.right w.sameObservation w.propertyDiffers)
    (one w.right w.left w.sameObservation.symm w.propertyDiffers.symm)).trans ?_
  refine le_of_eq_of_le ?_ (add_le_add (two w.left) (two w.right))
  ring

/-- **The majority is best.** The observation does not settle a yes-or-no question, and each check is right with a chance of at
least one half, independently of the others. Then the least worst-case error is that of the majority. -/
public theorem isLeast_error_majority {obs : Ω → O} {ask : Ω → Bool} (h : ¬ Knowable obs ask) (q right : PMF Bool)
    (h1 : right false ≤ right true) (next : List (O × Option Bool) → PMF Q) (n : ℕ) : IsLeast {ε | ∃ guess, ∀ x, risk (wrong ask)
      (fun x => looks next (audited q (fun x _ => PMF.pure (obs x)) fun x _ => verdict right (ask x)) x n) guess x ≤ ε}
      (votesWrong q right n 0) := by
  have mono : ∀ i j : ℕ, j ≤ i → right true ^ j * right false ^ i ≤ right true ^ i * right false ^ j := fun i j hij => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add, pow_add, ← mul_assoc, mul_right_comm]
    gcongr
  simpa using isLeast_error_mixed h q (Measure.dirac ()) (right := fun _ => right) measurable_const
    (fun i j hij => by simpa using mono i j hij) next n

/-! ## The same mistake at every check -/

/-- **Checks that repeat their mistake.** With the chance `s false` every check shows the wrong answer, and otherwise every
check shows the right one. -/
@[expose] public noncomputable def sameMistakes (s q : PMF Bool) (view : Ω → Q → PMF O) (ask : Ω → Bool) (next : List
    (O × Option Bool) → PMF Q) (n : ℕ) (x : Ω) :
    PMF (List (O × Option Bool)) :=
  s.bind fun right => looks next (audited q view fun x _ => PMF.pure (ask x == right)) x n

/-- **The same mistake at every check.** The observation does not settle a yes-or-no question. With the chance `s false`, at
most one half, all checks are wrong. Then the least worst-case error is `b + (1 - 2 * b) * (1 - q) ^ n / 2` for `b = s false`;
here `1 - 2 * b` is written `s true - s false`. -/
public theorem isLeast_error_sameMistakes {obs : Ω → O} {ask : Ω → Bool} (h : ¬ Knowable obs ask) (s q : PMF Bool)
    (hs : s false ≤ s true)
    (next : List (O × Option Bool) → PMF Q) (n : ℕ) : IsLeast {ε | ∃ guess, ∀ x, risk (wrong ask)
      (sameMistakes s q (fun x _ => PMF.pure (obs x)) ask next n) guess x ≤ ε}
      (s false + (s true - s false) * (q false ^ n * 2⁻¹)) := by
  -- the record if the checks show `b`
  let L : Ω → Bool → PMF (List (O × Option Bool)) := fun x b =>
    looks next (audited q (fun p _ => PMF.pure (obs p.1)) fun (p : Ω × Bool) _ => PMF.pure p.2) (x, b) n
  have hL : ∀ x b, looks next (audited q (fun x _ => PMF.pure (obs x)) fun x _ => PMF.pure (ask x == b)) x n = L x (ask x == b) :=
    fun x b => looks_congr next _ _ (fun a => by simp [audited]) n
  have hr : ∀ guess x, risk (wrong ask) (sameMistakes s q (fun x _ => PMF.pure (obs x)) ask next n) guess x =
      s true * lexp (L x (ask x)) (fun l => lexp (guess l) (wrong ask x)) +
        s false * lexp (L x (!ask x)) (fun l => lexp (guess l) (wrong ask x)) := fun guess x => by
    simp only [risk, sameMistakes, lexp_bind, hL]
    rw [lexp, tsum_bool, add_comm]; simp
  have st : s true = s false + (s true - s false) := (add_tsub_cancel_of_le hs).symm
  have dir : ∀ (p : PMF Bool) (b : Bool), lexp p (fun y => if y = b then 0 else 1) + lexp p (fun y => if y
      = !b then 0 else 1) = 1 := by
    intro p b
    rw [← lexp_add]
    refine Eq.trans ?_ (lexp_const p 1)
    congr 1; funext y; cases y <;> cases b <;> simp
  have wr : ∀ x, wrong ask x = fun y => if y = ask x then 0 else 1 := fun x => by funext y; simp [wrong]
  constructor
  · obtain ⟨rule, hrule⟩ := exists_risk_audited_eq q (fun (p : Ω × Bool) (_ : Q) => PMF.pure (obs p.1)) (fun p _ => PMF.pure p.2)
      (wrong Prod.snd) id (fun p a z hz => by
        have : z = p.2 := by by_contra h'; exact hz (by simp [PMF.pure_apply, h'])
        simp [wrong, this]) next (fun _ => PMF.uniformOfFintype Bool)
    refine ⟨rule, fun x => le_of_eq ?_⟩
    have half : ∀ b, lexp (L x b) (fun l => lexp (rule l) fun y => if y = b then 0 else 1) = q false ^ n * 2⁻¹ := fun b => by
      have := hrule (x, b) n
      simp only [risk, lexp_bind] at this
      have e : wrong (Prod.snd : Ω × Bool → Bool) (x, b) = fun y => if y = b then 0 else 1 := by funext y; simp [wrong]
      rw [e] at this
      refine this.trans ?_
      rw [lexp_const]; congr 1; rw [lexp, tsum_bool]; cases b <;> simp
    rw [hr, wr, half]
    have other : lexp (L x (!ask x)) (fun l => lexp (rule l) fun y => if y = ask x then 0 else 1) + q false ^ n * 2⁻¹ = 1 := by
      rw [← half (!ask x), ← lexp_add]
      refine Eq.trans ?_ (lexp_const (L x (!ask x)) 1)
      congr 1; funext l; exact dir _ _
    calc s true * (q false ^ n * 2⁻¹) + s false * lexp (L x (!ask x)) (fun l => lexp (rule l) fun y => if y = ask x then 0 else 1)
        = (s true - s false) * (q false ^ n * 2⁻¹) + s false *
            (lexp (L x (!ask x)) (fun l => lexp (rule l) fun y => if y = ask x then 0 else 1) + q false ^ n * 2⁻¹) := by
          nth_rewrite 1 [st]; ring
      _ = _ := by rw [other, mul_one, add_comm]
  · rintro ε ⟨guess, hb⟩
    obtain ⟨w⟩ := exists_witness_of_not_knowable h
    set x := w.left; set y := w.right
    have hy : ask y = !ask x := Bool.eq_not.2 w.propertyDiffers.symm
    have same : ∀ b, L y b = L x b := fun b => looks_congr next _ _ (fun a => by simp [audited, x, y, w.sameObservation]) n
    have e := add_le_add (hb x) (hb y)
    rw [hr, hr, same, same, hy, Bool.not_not] at e
    set A := lexp (L x (ask x)) (fun l => lexp (guess l) (wrong ask x))
    set B := lexp (L x (!ask x)) (fun l => lexp (guess l) (wrong ask x))
    set C := lexp (L x (!ask x)) (fun l => lexp (guess l) (wrong ask y))
    set D := lexp (L x (ask x)) (fun l => lexp (guess l) (wrong ask y))
    have h1 : A + D = 1 := by
      rw [← lexp_add, ← lexp_const (L x (ask x)) 1]; congr 1; funext l; exact wrong_add ask w.propertyDiffers _
    have h2 : B + C = 1 := by
      rw [← lexp_add, ← lexp_const (L x (!ask x)) 1]; congr 1; funext l; exact wrong_add ask w.propertyDiffers _
    have h3 : q false ^ n ≤ A + C := by
      have hu : ∀ u, risk (wrong ask) (fun x => looks next (audited q (fun x _ => PMF.pure (obs x)) fun x _ => PMF.pure
          (ask x)) x n) guess u =
          lexp (L u (ask u)) fun l => lexp (guess l) (wrong ask u) := fun u => by
        have : looks next (audited q (fun x _ => PMF.pure (obs x)) fun x _ => PMF.pure (ask x)) u n = L u (ask u) :=
          looks_congr next _ _ (fun a => by simp [audited]) n
        rw [risk, lexp_bind, this]
      have hx := mul_risk_le_risk_audited q (fun x _ => PMF.pure (obs x)) (fun x _ => PMF.pure (ask x)) (wrong ask) next n guess x
      have hy' := mul_risk_le_risk_audited q (fun x _ => PMF.pure (obs x)) (fun x _ => PMF.pure (ask x))
          (wrong ask) next n guess y
      rw [hu] at hx hy'
      rw [same, hy] at hy'
      refine le_trans (le_of_eq ?_) (add_le_add hx hy')
      rw [← mul_add, risk, risk, looks_congr (y := x) _ (fun x (_ : Q) => PMF.pure (obs x)) (fun x _ => PMF.pure (obs x)) (x := y)
        (fun _ => by rw [← w.sameObservation]) n, wrong_add ask w.propertyDiffers, mul_one]
    rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top, two_mul ε]
    refine le_trans ?_ e
    calc 2 * (s false + (s true - s false) * (q false ^ n * 2⁻¹)) = 2 * s false + (s true - s false) * q false ^ n *
        (2 * 2⁻¹) := by ring
      _ = s false * (A + D) + s false * (B + C) + (s true - s false) * q false ^ n := by
          rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, h1, h2]; ring
      _ ≤ s false * (A + D) + s false * (B + C) + (s true - s false) * (A + C) := by gcongr
      _ = (s false + (s true - s false)) * A + s false * B + ((s false + (s true - s false)) * C + s false * D) := by ring
      _ = _ := by rw [← st]

/-- **More checks do not remove a mistake that repeats.** -/
public theorem le_error_sameMistakes {obs : Ω → O} {ask : Ω → Bool} (h : ¬ Knowable obs ask) (s q : PMF Bool)
    (hs : s false ≤ s true) (next : List (O × Option Bool) → PMF Q) (n : ℕ) {ε : ℝ≥0∞} (guess : List (O × Option Bool) → PMF Bool)
    (hε : ∀ x, risk (wrong ask) (sameMistakes s q (fun x _ => PMF.pure (obs x)) ask next n) guess x ≤ ε) : s false ≤ ε :=
  le_self_add.trans ((isLeast_error_sameMistakes h s q hs next n).2 ⟨guess, hε⟩)

end AISafetyAtlas.Knowledge.AuditMistakes

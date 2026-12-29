module

public import Causalean.Experimentation.Sequential.Ville
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Moments.SubGaussian

/-!
# Checks that may be read after every result

Scores `X 0, X 1, …` between `0` and `1` arrive one at a time, and somebody looks after each of them and may stop whenever
they like. `X n` can be how well a person does a task without the AI, or whether an audited answer was right. The
expected score of a check, given everything before it, is `expected X ℱ μ n`. It may drift, and it may react to earlier
results.

A test that is right with probability `1 - α` at one planned size is not right with that probability if it is read again and
again. The rules here are.

* `isTestSupermartingale_wealth` -- the engine: multiply factors that are at most `1` on average given the past.
* `measure_exists_deviation_le` -- the sum of the scores never runs ahead of the sum of the expected scores by
  `log (1 / α) / l + n * l / 8`, at any `n`, except with probability `α`. Nothing is assumed about the drift.
* `measure_false_alarm_le`, `measure_false_certificate_le` -- so an alarm says that the **average** expected score so far is
  below the floor, and a certificate that it is above. Both are wrong at some time with probability at most `α`.
* `measure_false_certificate_now_le` -- about the **latest** check a certificate says something only if the drift is
  bounded: with a drift of at most `d` per check it loses `d * (n - 1) / 2`.
* `measure_no_alarm_le` -- the alarm goes off, except with probability `β`, once the total shortfall below the floor reaches
  `log (1 / α) / l + log (1 / β) / l + n * l / 4`.
* `measure_bet_alarm_le` -- betting against the floor: any stake that depends on the past only gives a valid alarm.

## Provenance

Ville's inequality is imported from `Causalean`. The engine and the bets are the test martingales of I. Waudby-Smith and
A. Ramdas, *Estimating means of bounded random variables by betting*, JRSS-B 86 (2024). The deviation bound is Hoeffding's
inequality made uniform in time, as in S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Annals of Statistics 49 (2021). No novelty is claimed for them.
-/

namespace AISafetyAtlas.Knowledge.LiveChecks

open MeasureTheory Causalean.Experimentation.Sequential
open scoped ENNReal

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}

/-! ## The engine -/

/-- The product of the first `n` factors. -/
@[expose] public def wealth (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∏ i ∈ Finset.range n, E i ω

/-- **Factors that are at most `1` on average given the past make a test.** -/
public theorem isTestSupermartingale_wealth [IsProbabilityMeasure μ] {E : ℕ → Ω → ℝ}
    (hm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (E n)) (h0 : ∀ n ω, 0 ≤ E n ω) (hb : ∀ n, ∃ C, ∀ ω, E n ω ≤ C)
    (hE : ∀ n, μ[E n | ℱ n] ≤ᵐ[μ] 1) : IsTestSupermartingale (wealth E) ℱ μ := by
  have hsm : ∀ n, StronglyMeasurable[ℱ n] (wealth E n) := fun n =>
    Finset.stronglyMeasurable_fun_prod _ fun i hi => (hm i).mono (ℱ.mono (Finset.mem_range.1 hi))
  have hnn : ∀ n ω, 0 ≤ wealth E n ω := fun n ω => Finset.prod_nonneg fun i _ => h0 i ω
  have hbd : ∀ n, ∃ C, ∀ ω, wealth E n ω ≤ C := fun n => by
    choose C hC using hb
    exact ⟨∏ i ∈ Finset.range n, C i, fun ω => Finset.prod_le_prod (fun i _ => h0 i ω) fun i _ => hC i ω⟩
  have hint : ∀ {f : Ω → ℝ} {k}, StronglyMeasurable[ℱ k] f → (∀ ω, 0 ≤ f ω) → (∃ C, ∀ ω, f ω ≤ C) → Integrable f μ := by
    rintro f k hf h ⟨C, hC⟩
    exact Integrable.of_bound (hf.mono (ℱ.le k)).aestronglyMeasurable C
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (h ω)]; exact hC ω)
  have hW := fun n => hint (hsm n) (hnn n) (hbd n)
  refine ⟨supermartingale_nat hsm hW fun n => ?_, fun n ω => hnn n ω, by simp [wealth]⟩
  have e : wealth E (n + 1) = wealth E n * E n := funext fun ω => Finset.prod_range_succ _ _
  have h1 := condExp_mul_of_stronglyMeasurable_left (hsm n) (e ▸ hW (n + 1)) (hint (hm n) (h0 n) (hb n))
  rw [e]
  filter_upwards [h1, hE n] with ω h2 h3
  rw [h2]
  exact mul_le_of_le_one_right (hnn n ω) h3

/-! ## Scores that drift -/

/-- **The expected score of check `n`, given everything before it.** -/
@[expose] public noncomputable def expected (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (n : ℕ) : Ω → ℝ := μ[X n | ℱ n]

/-- **Scores between `0` and `1`**, each known before the next check. -/
public structure Scores (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) : Prop where
  /-- Each score is known before the next check. -/
  measurable : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n)
  /-- Scores are at least `0`. -/
  lower : ∀ n ω, 0 ≤ X n ω
  /-- Scores are at most `1`. -/
  upper : ∀ n ω, X n ω ≤ 1

/-- Counting the points that were missed instead. -/
public theorem Scores.one_sub (h : Scores X ℱ) : Scores (fun n ω => 1 - X n ω) ℱ :=
  ⟨fun n => stronglyMeasurable_const.sub (h.measurable n), fun n ω => by linarith [h.upper n ω],
    fun n ω => by linarith [h.lower n ω]⟩

public theorem Scores.integrable [IsFiniteMeasure μ] (h : Scores X ℱ) (n : ℕ) : Integrable (X n) μ :=
  Integrable.of_bound ((h.measurable n).mono (ℱ.le _)).aestronglyMeasurable 1
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (h.lower n ω)]; exact h.upper n ω)

private theorem expected_one_sub [IsProbabilityMeasure μ] (h : Scores X ℱ) (n : ℕ) :
    expected (fun n ω => 1 - X n ω) ℱ μ n =ᵐ[μ] fun ω => 1 - expected X ℱ μ n ω := by
  have h1 := condExp_sub (integrable_const (1 : ℝ)) (h.integrable (μ := μ) n) (ℱ n)
  rw [condExp_const (ℱ.le n)] at h1
  exact h1

/-- Hoeffding's lemma for a coin, as an inequality between numbers. -/
private theorem coin_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (l : ℝ) :
    1 + p * (Real.exp l - 1) ≤ Real.exp (l * p + l ^ 2 / 8) := by
  let ν : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1
  have h2 : 0 ≤ 1 - p := sub_nonneg.2 h1
  have : IsProbabilityMeasure ν := ⟨by simp [ν, ← ENNReal.ofReal_add h2 h0]⟩
  have hi : ∀ f : ℝ → ℝ, ∫ x, f x ∂ν = (1 - p) * f 0 + p * f 1 := fun f => by
    have hf : ∀ a c, Integrable f (ENNReal.ofReal c • Measure.dirac a) := fun a c =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure (hf 0 _) (hf 1 _), integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal h2, ENNReal.toReal_ofReal h0, smul_eq_mul, smul_eq_mul]
  have hb : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [ν, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by simp [ae_dirac_eq]) _, Measure.ae_smul_measure (by simp [ae_dirac_eq]) _⟩
  have h := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc aemeasurable_id hb).mgf_le l
  rw [ProbabilityTheory.mgf, hi] at h
  simp only [id, hi, mul_zero, mul_one, zero_add, sub_zero, nnnorm_one] at h
  have h3 := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (l * p))
  rw [← Real.exp_add] at h3
  refine le_of_eq_of_le ?_ (h3.trans_eq (by push_cast; ring_nf))
  have e1 : Real.exp (l * p) * Real.exp (l * (0 - p)) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have e2 : Real.exp (l * p) * Real.exp (l * (1 - p)) = Real.exp l := by rw [← Real.exp_add]; ring_nf
  calc _ = (1 - p) * 1 + p * Real.exp l := by ring
    _ = (1 - p) * (Real.exp (l * p) * Real.exp (l * (0 - p))) + p * (Real.exp (l * p) * Real.exp (l * (1 - p))) := by
        rw [e1, e2]
    _ = _ := by ring

private theorem exp_le_chord {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (l : ℝ) : Real.exp (l * x) ≤ 1 + x * (Real.exp l - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ l) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm]; linarith

/-- What is allowed for luck after `n` checks, if the error may be `α`. The number `l` is chosen in advance: a small one is
good for long records and a large one for short ones. -/
@[expose] public noncomputable def margin (l α : ℝ) (n : ℕ) : ℝ := Real.log (1 / α) / l + n * l / 8

/-- **The scores never run far ahead of what was to be expected**, however the expected score drifts. -/
public theorem measure_exists_deviation_le [IsProbabilityMeasure μ] (h : Scores X ℱ) {l α : ℝ} (hl : 0 < l) (hα : 0 < α) :
    μ {ω | ∃ n : ℕ, margin l α n ≤ ∑ i ∈ Finset.range n, (X i ω - expected X ℱ μ i ω)} ≤ ENNReal.ofReal α := by
  -- The expected score, cut to `[0, 1]` where a version of it leaves that range.
  let e : ℕ → Ω → ℝ := fun n ω => max 0 (min 1 (expected X ℱ μ n ω))
  have he0 : ∀ n ω, 0 ≤ e n ω := fun _ _ => le_max_left _ _
  have he1 : ∀ n ω, e n ω ≤ 1 := fun _ _ => max_le zero_le_one (min_le_left _ _)
  have hem : ∀ n, StronglyMeasurable[ℱ n] (e n) := fun n =>
    (continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable
      (g := fun x : ℝ => max 0 (min 1 x)) (stronglyMeasurable_condExp (m := ℱ n) (μ := μ) (f := X n))
  have hee : ∀ n, e n =ᵐ[μ] expected X ℱ μ n := fun n => by
    have h1 := condExp_mono (m := ℱ n) (integrable_const (0 : ℝ)) (h.integrable (μ := μ) n) (.of_forall (h.lower n))
    have h2 := condExp_mono (m := ℱ n) (h.integrable (μ := μ) n) (integrable_const (1 : ℝ)) (.of_forall (h.upper n))
    rw [condExp_const (ℱ.le n)] at h1 h2
    filter_upwards [h1, h2] with ω h3 h4
    simp only [e, expected]
    rw [min_eq_right h4, max_eq_right h3]
  let E : ℕ → Ω → ℝ := fun n ω => Real.exp (l * (X n ω - e n ω) - l ^ 2 / 8)
  let g : ℕ → Ω → ℝ := fun n ω => Real.exp (-(l * e n ω) - l ^ 2 / 8)
  have hgm : ∀ n, StronglyMeasurable[ℱ n] (g n) := fun n =>
    Real.continuous_exp.comp_stronglyMeasurable (((hem n).const_mul l).neg.sub stronglyMeasurable_const)
  have hEm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (E n) := fun n =>
    Real.continuous_exp.comp_stronglyMeasurable
      ((((h.measurable n).sub ((hem n).mono (ℱ.mono n.le_succ))).const_mul l).sub stronglyMeasurable_const)
  have hg0 : ∀ n ω, 0 ≤ g n ω := fun _ _ => Real.exp_nonneg _
  have hg1 : ∀ n ω, g n ω ≤ 1 := fun n ω => Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hl.le (he0 n ω), sq_nonneg l])
  have hbd : ∀ n ω, E n ω ≤ Real.exp l := fun n ω => Real.exp_le_exp.2 (by
    nlinarith [mul_nonneg hl.le (he0 n ω), sq_nonneg l, mul_le_mul_of_nonneg_left (h.upper n ω) hl.le])
  have hexp : 0 ≤ Real.exp l - 1 := by linarith [Real.add_one_le_exp l]
  have hEint : ∀ n, Integrable (E n) μ := fun n =>
    Integrable.of_bound ((hEm n).mono (ℱ.le _)).aestronglyMeasurable (Real.exp l)
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hbd n ω)
  have hcint : ∀ n, Integrable (fun ω => 1 + X n ω * (Real.exp l - 1)) μ := fun n =>
    (integrable_const _).add ((h.integrable n).mul_const _)
  have hgcint : ∀ n, Integrable (g n * fun ω => 1 + X n ω * (Real.exp l - 1)) μ := fun n =>
    (hcint n).bdd_mul ((hgm n).mono (ℱ.le n)).aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (hg0 n ω)]; exact hg1 n ω)
  have hT : IsTestSupermartingale (wealth E) ℱ μ := by
    refine isTestSupermartingale_wealth hEm (fun _ _ => Real.exp_nonneg _) (fun n => ⟨_, hbd n⟩) fun n => ?_
    have h1 : E n ≤ g n * fun ω => 1 + X n ω * (Real.exp l - 1) := fun ω => by
      have : E n ω = g n ω * Real.exp (l * X n ω) := by simp only [E, g]; rw [← Real.exp_add]; ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_left (exp_le_chord (h.lower n ω) (h.upper n ω) l) (hg0 n ω)
    have h2 := condExp_mono (m := ℱ n) (hEint n) (hgcint n) (.of_forall h1)
    have h3 := condExp_mul_of_stronglyMeasurable_left (hgm n) (hgcint n) (hcint n)
    have h4 : μ[fun ω => 1 + X n ω * (Real.exp l - 1) | ℱ n] =ᵐ[μ] fun ω => 1 + expected X ℱ μ n ω * (Real.exp l - 1) := by
      have h5 := condExp_add (integrable_const (1 : ℝ)) ((h.integrable (μ := μ) n).mul_const (Real.exp l - 1)) (ℱ n)
      have h6 := condExp_mul_of_stronglyMeasurable_right (m := ℱ n) (stronglyMeasurable_const (b := Real.exp l - 1))
        ((h.integrable (μ := μ) n).mul_const _) (h.integrable (μ := μ) n)
      rw [condExp_const (ℱ.le n)] at h5
      filter_upwards [h5, h6] with ω h7 h8
      exact h7.trans (congrArg (1 + ·) h8)
    filter_upwards [h2, h3, h4, hee n] with ω h5 h6 h7 h8
    refine h5.trans ?_
    rw [h6, Pi.mul_apply, h7, ← h8, Pi.one_apply]
    calc _ ≤ g n ω * Real.exp (l * e n ω + l ^ 2 / 8) := mul_le_mul_of_nonneg_left (coin_le (he0 n ω) (he1 n ω) l) (hg0 n ω)
      _ = 1 := by simp only [g]; rw [← Real.exp_add]; ring_nf; simp
  refine le_trans (measure_mono_ae ?_) (ville_test hT hα)
  filter_upwards [ae_all_iff.2 hee] with ω hω
  rintro ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have h1 : wealth E n ω = Real.exp (l * ∑ i ∈ Finset.range n, (X i ω - expected X ℱ μ i ω) - n * l ^ 2 / 8) := by
    simp only [wealth, E]
    rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum, nsmul_eq_mul]
    simp only [hω]; ring_nf
  rw [h1, ← Real.exp_log (show 0 < 1 / α by positivity)]
  refine Real.exp_le_exp.2 ?_
  have h2 := mul_le_mul_of_nonneg_left hn hl.le
  have h3 : l * margin l α n = Real.log (1 / α) + n * l ^ 2 / 8 := by rw [margin]; field_simp
  linarith

/-- The same in the other direction. -/
public theorem measure_exists_deviation_ge [IsProbabilityMeasure μ] (h : Scores X ℱ) {l α : ℝ} (hl : 0 < l) (hα : 0 < α) :
    μ {ω | ∃ n : ℕ, margin l α n ≤ ∑ i ∈ Finset.range n, (expected X ℱ μ i ω - X i ω)} ≤ ENNReal.ofReal α := by
  refine le_trans (measure_mono_ae ?_) (measure_exists_deviation_le (μ := μ) h.one_sub hl hα)
  filter_upwards [ae_all_iff.2 (expected_one_sub (μ := μ) h)] with ω hω
  rintro ⟨n, hn⟩
  refine ⟨n, hn.trans_eq (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [hω i]; ring

/-! ## Alarms and certificates -/

/-- **Raise the alarm** after `n` checks if the scores are below the floor `L` by more than the margin. -/
@[expose] public def Alarm (X : ℕ → Ω → ℝ) (L l α : ℝ) (n : ℕ) (ω : Ω) : Prop :=
  ∑ i ∈ Finset.range n, X i ω + margin l α n ≤ n * L

/-- **Certify** after `n` checks if the scores are above the floor `L` by more than the margin. -/
@[expose] public def Certificate (X : ℕ → Ω → ℝ) (L l α : ℝ) (n : ℕ) (ω : Ω) : Prop :=
  n * L + margin l α n ≤ ∑ i ∈ Finset.range n, X i ω

/-- **A false alarm at any time has probability at most `α`.** An alarm is false if the expected scores so far are at least
the floor on average. The result may be read after every check. -/
public theorem measure_false_alarm_le [IsProbabilityMeasure μ] (h : Scores X ℱ) (L : ℝ) {l α : ℝ} (hl : 0 < l) (hα : 0 < α) :
    μ {ω | ∃ n : ℕ, Alarm X L l α n ω ∧ n * L ≤ ∑ i ∈ Finset.range n, expected X ℱ μ i ω} ≤ ENNReal.ofReal α := by
  refine (measure_mono ?_).trans (measure_exists_deviation_ge h hl hα)
  rintro ω ⟨n, h1, h2⟩
  refine ⟨n, ?_⟩
  rw [Finset.sum_sub_distrib]
  unfold Alarm at h1
  linarith

/-- **Somebody who never falls below the floor is hardly ever accused**, however often the result is read. -/
public theorem measure_alarm_le [IsProbabilityMeasure μ] (h : Scores X ℱ) {L l α : ℝ} (hl : 0 < l) (hα : 0 < α)
    (hL : ∀ n, ∀ᵐ ω ∂μ, L ≤ expected X ℱ μ n ω) : μ {ω | ∃ n : ℕ, Alarm X L l α n ω} ≤ ENNReal.ofReal α := by
  refine le_trans (measure_mono_ae ?_) (measure_false_alarm_le h L hl hα)
  filter_upwards [ae_all_iff.2 hL] with ω hω
  rintro ⟨n, hn⟩
  exact ⟨n, hn, by simpa using Finset.card_nsmul_le_sum (Finset.range n) _ L fun i _ => hω i⟩

/-- **A false certificate at any time has probability at most `α`.** It is false if the expected scores so far are at most
the floor on average. -/
public theorem measure_false_certificate_le [IsProbabilityMeasure μ] (h : Scores X ℱ) (L : ℝ) {l α : ℝ} (hl : 0 < l)
    (hα : 0 < α) :
    μ {ω | ∃ n : ℕ, Certificate X L l α n ω ∧ ∑ i ∈ Finset.range n, expected X ℱ μ i ω ≤ n * L} ≤ ENNReal.ofReal α := by
  refine (measure_mono ?_).trans (measure_exists_deviation_le h hl hα)
  rintro ω ⟨n, h1, h2⟩
  refine ⟨n, ?_⟩
  rw [Finset.sum_sub_distrib]
  unfold Certificate at h1
  linarith

/-- **A certificate about the latest check needs a bound on the drift.** If the expected score falls by at most `d` from one
check to the next, then `n + 1` checks that are above `L + d * n / 2` by more than the margin show that it is still above
`L` at the last of them. -/
public theorem measure_false_certificate_now_le [IsProbabilityMeasure μ] (h : Scores X ℱ) (L : ℝ) {l α d : ℝ} (hl : 0 < l)
    (hα : 0 < α) (hd : ∀ n, ∀ᵐ ω ∂μ, expected X ℱ μ n ω ≤ expected X ℱ μ (n + 1) ω + d) :
    μ {ω | ∃ n : ℕ, Certificate X (L + d * n / 2) l α (n + 1) ω ∧ expected X ℱ μ n ω ≤ L} ≤ ENNReal.ofReal α := by
  refine le_trans (measure_mono_ae ?_) (measure_exists_deviation_le (μ := μ) h hl hα)
  filter_upwards [ae_all_iff.2 hd] with ω hω
  rintro ⟨n, h1, h2⟩
  refine ⟨n + 1, ?_⟩
  have h3 : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), expected X ℱ μ i ω ≤ (n + 1) * (expected X ℱ μ n ω + d * n / 2) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := mul_le_mul_of_nonneg_left (hω n) (show (0 : ℝ) ≤ n + 1 by positivity)
      push_cast; linarith
  have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ n + 1 by positivity)
  unfold Certificate at h1
  rw [Finset.sum_sub_distrib]
  push_cast at h1
  linarith [h3 n]

/-- **The alarm is not late.** As soon as the expected scores have fallen short of the floor by the two margins together, the
alarm is on, except with probability `β`. -/
public theorem measure_no_alarm_le [IsProbabilityMeasure μ] (h : Scores X ℱ) (L α : ℝ) {l β : ℝ} (hl : 0 < l) (hβ : 0 < β) :
    μ {ω | ∃ n : ℕ, margin l α n + margin l β n ≤ ∑ i ∈ Finset.range n, (L - expected X ℱ μ i ω) ∧ ¬ Alarm X L l α n ω} ≤
      ENNReal.ofReal β := by
  refine (measure_mono ?_).trans (measure_exists_deviation_le h hl hβ)
  rintro ω ⟨n, h1, h2⟩
  refine ⟨n, ?_⟩
  unfold Alarm at h2
  rw [Finset.sum_sub_distrib] at h1 ⊢
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  linarith [not_le.1 h2]

/-- **How long it takes.** If every expected score is at least `Δ` below the floor, then `log (1 / (α * β)) / Δ ^ 2` checks are
enough for the alarm, with `l = 2 * Δ`. -/
public theorem measure_no_alarm_le_of_gap [IsProbabilityMeasure μ] (h : Scores X ℱ) {L Δ α β : ℝ} (hΔ : 0 < Δ) (hα : 0 < α)
    (hβ : 0 < β) (hL : ∀ n, ∀ᵐ ω ∂μ, expected X ℱ μ n ω ≤ L - Δ) :
    μ {ω | ∃ n : ℕ, Real.log (1 / (α * β)) / Δ ^ 2 ≤ n ∧ ¬ Alarm X L (2 * Δ) α n ω} ≤ ENNReal.ofReal β := by
  refine le_trans (measure_mono_ae ?_) (measure_no_alarm_le h L α (by positivity : 0 < 2 * Δ) hβ)
  filter_upwards [ae_all_iff.2 hL] with ω hω
  rintro ⟨n, h1, h2⟩
  refine ⟨n, ?_, h2⟩
  have h3 : (n : ℝ) * Δ ≤ ∑ i ∈ Finset.range n, (L - expected X ℱ μ i ω) := by
    have := Finset.card_nsmul_le_sum (Finset.range n) (fun i => L - expected X ℱ μ i ω) Δ fun i _ => by linarith [hω i]
    rwa [Finset.card_range, nsmul_eq_mul] at this
  have h4 : Real.log (1 / (α * β)) = Real.log (1 / α) + Real.log (1 / β) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  rw [h4, div_le_iff₀ (by positivity)] at h1
  refine le_trans ?_ h3
  have h5 : margin (2 * Δ) α n + margin (2 * Δ) β n = (Real.log (1 / α) + Real.log (1 / β)) / (2 * Δ) + n * Δ / 2 := by
    simp only [margin]; field_simp; ring
  rw [h5]
  have h6 : (Real.log (1 / α) + Real.log (1 / β)) / (2 * Δ) ≤ n * Δ / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-! ## Bets against the floor -/

/-- **Any bet against the floor gives a valid alarm.** Before each check a stake `s n` is chosen from the past, between `0` and
`1 / (1 - L)`. The wealth is multiplied by `1 + s n * (L - X n)`. If the expected score never falls below `L`, the wealth
ever reaches `1 / α` with probability at most `α`. A good choice of stakes needs far fewer checks than `Alarm`, but the
alarm then says only that the expected score was below `L` at some check. -/
public theorem measure_bet_alarm_le [IsProbabilityMeasure μ] (h : Scores X ℱ) {L α : ℝ} (hL0 : 0 ≤ L) (hL1 : L < 1) (hα : 0 < α)
    {s : ℕ → Ω → ℝ} (hs : ∀ n, StronglyMeasurable[ℱ n] (s n)) (hs0 : ∀ n ω, 0 ≤ s n ω) (hs1 : ∀ n ω, s n ω ≤ 1 / (1 - L))
    (hL : ∀ n, ∀ᵐ ω ∂μ, L ≤ expected X ℱ μ n ω) :
    μ {ω | ∃ n, 1 / α ≤ wealth (fun n ω => 1 + s n ω * (L - X n ω)) n ω} ≤ ENNReal.ofReal α := by
  have hL2 : 0 < 1 - L := sub_pos.2 hL1
  have hsX : ∀ n ω, s n ω * (1 - L) ≤ 1 := fun n ω => (le_div_iff₀ hL2).1 (hs1 n ω)
  have hint : ∀ n, Integrable (fun ω => L - X n ω) μ := fun n => (integrable_const _).sub (h.integrable n)
  have hsint : ∀ n, Integrable (s n * fun ω => L - X n ω) μ := fun n =>
    (hint n).bdd_mul ((hs n).mono (ℱ.le n)).aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (hs0 n ω)]; exact hs1 n ω)
  refine ville_test (isTestSupermartingale_wealth (ℱ := ℱ) (fun n => ?_) (fun n ω => ?_) (fun n => ⟨1 + 1 / (1 - L) * L, fun ω => ?_⟩)
    fun n => ?_) hα
  · exact stronglyMeasurable_const.add (((hs n).mono (ℱ.mono n.le_succ)).mul (stronglyMeasurable_const.sub (h.measurable n)))
  · nlinarith [hsX n ω, mul_le_mul_of_nonneg_left (h.upper n ω) (hs0 n ω)]
  · have h1 := mul_nonneg (hs0 n ω) (h.lower n ω)
    have h2 := mul_le_mul_of_nonneg_right (hs1 n ω) hL0
    linarith
  · have h1 := condExp_add (integrable_const (1 : ℝ)) (hsint n) (ℱ n)
    have h2 := condExp_mul_of_stronglyMeasurable_left (hs n) (hsint n) (hint n)
    have h3 := condExp_sub (integrable_const L) (h.integrable (μ := μ) n) (ℱ n)
    rw [condExp_const (ℱ.le n)] at h1 h3
    filter_upwards [h1, h2, h3, hL n] with ω h4 h5 h6 h7
    refine h4.trans_le ?_
    rw [Pi.add_apply, h5, Pi.mul_apply, Pi.one_apply]
    have h8 : μ[fun ω => L - X n ω | ℱ n] ω ≤ 0 := h6.trans_le (sub_nonpos.2 h7)
    linarith [mul_nonpos_of_nonneg_of_nonpos (hs0 n ω) h8]

end AISafetyAtlas.Knowledge.LiveChecks

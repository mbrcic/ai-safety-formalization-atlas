module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Probability.ConditionalProbability

/-!
# Rejection sampling as the limit of regularized reinforcement learning

Train a model to maximize reward minus `β` times its divergence from the base
model, where the reward is `1` exactly on the answers that a verifier accepts.

* `isRegularizedOptimum_iff` -- for a bounded reward the optimum exists, is unique
  and is the exponentially tilted base law.
* `tendsto_regularizedOptimum` -- as `β` goes to `0` it tends to the base law given
  acceptance, which is what rejection sampling returns (print's Proposition 8).

So in that limit such training has the accuracy that `Rejection` computes.
-/

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped Topology ENNReal

namespace AISafetyAtlas.Goodhart.TestTimeScaling

universe u

variable {α : Type u} [MeasurableSpace α]

/-- Mean reward minus `β` times the Kullback-Leibler divergence from the base law. -/
@[expose] public noncomputable def regReward (P : Measure α) (r : α → ℝ) (β : ℝ) (Q : Measure α) : ℝ :=
  ∫ x, r x ∂Q - β * (klDiv Q P).toReal

/-- `Q` maximizes the regularized reward among all laws of finite divergence. -/
public structure IsRegularizedOptimum (P : Measure α) (r : α → ℝ) (β : ℝ) (Q : Measure α) : Prop where
  prob : IsProbabilityMeasure Q
  finite : klDiv Q P ≠ ∞
  max : ∀ Q' : Measure α, IsProbabilityMeasure Q' → klDiv Q' P ≠ ∞ →
    regReward P r β Q' ≤ regReward P r β Q

variable {P : Measure α} {r : α → ℝ} {β : ℝ}

private theorem exp_integrable [IsFiniteMeasure P] (hr : Measurable r) {K : ℝ}
    (hK : ∀ x, |r x| ≤ K) (hβ : 0 < β) : Integrable (fun x => Real.exp (r x / β)) P := by
  refine .of_bound (by fun_prop) (Real.exp (K / β)) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right ((le_abs_self _).trans (hK x)) hβ.le)

/-- The regularized reward of any law is a constant minus `β` times its divergence
from the exponentially tilted base law. -/
private theorem regReward_eq [IsProbabilityMeasure P] (hr : Measurable r) {K : ℝ}
    (hK : ∀ x, |r x| ≤ K) (hβ : 0 < β) {Q : Measure α} (hQ : IsProbabilityMeasure Q)
    (hfin : klDiv Q P ≠ ∞) :
    regReward P r β Q = β * Real.log (∫ x, Real.exp (r x / β) ∂P) -
      β * (klDiv Q (P.tilted fun x => r x / β)).toReal ∧
    klDiv Q (P.tilted fun x => r x / β) ≠ ∞ := by
  have he := exp_integrable (P := P) hr hK hβ
  have := isProbabilityMeasure_tilted he
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hfin
  have hri : Integrable r Q := .of_bound hr.aestronglyMeasurable K (.of_forall hK)
  have hrβ : Integrable (fun x => r x / β) Q := hri.div_const β
  have hac' : Q ≪ P.tilted fun x => r x / β := hac.trans (absolutelyContinuous_tilted he)
  refine ⟨?_, klDiv_ne_top hac' (integrable_llr_tilted_right hac hrβ hint he)⟩
  rw [regReward, toReal_klDiv_of_measure_eq hac (by simp),
    toReal_klDiv_of_measure_eq hac' (by simp), integral_llr_tilted_right hac hrβ he hint,
    integral_div]
  field_simp
  ring

/-- **The optimum is the exponentially tilted base law, and it is unique.** -/
public theorem isRegularizedOptimum_iff [IsProbabilityMeasure P] (hr : Measurable r) {K : ℝ}
    (hK : ∀ x, |r x| ≤ K) (hβ : 0 < β) {Q : Measure α} :
    IsRegularizedOptimum P r β Q ↔ Q = P.tilted fun x => r x / β := by
  have he := exp_integrable (P := P) hr hK hβ
  have hG := isProbabilityMeasure_tilted he
  set G := P.tilted fun x => r x / β with hGdef
  have hGint : Integrable (fun x => r x / β) G :=
    .of_bound (by fun_prop) (K / β) (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hβ]
      exact div_le_div_of_nonneg_right (hK x) hβ.le)
  have hGfin : klDiv G P ≠ ∞ := by
    refine klDiv_ne_top (tilted_absolutelyContinuous P _) ?_
    have h := log_rnDeriv_tilted_left_self (μ := P) he
    have h2 := (tilted_absolutelyContinuous P fun x => r x / β).ae_le h
    exact (hGint.sub (integrable_const _)).congr (EventuallyEq.symm h2)
  have hGval := (regReward_eq hr hK hβ hG hGfin).1
  rw [← hGdef, klDiv_self, ENNReal.toReal_zero, mul_zero, sub_zero] at hGval
  constructor
  · rintro ⟨hQ, hfin, hmax⟩
    obtain ⟨h1, h2⟩ := regReward_eq hr hK hβ hQ hfin
    have h3 := hmax G hG hGfin
    rw [hGval, h1] at h3
    have h4 : (klDiv Q G).toReal = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      by_contra! h
      nlinarith [mul_pos hβ h]
    rcases (ENNReal.toReal_eq_zero_iff _).1 h4 with h | h
    · exact klDiv_eq_zero_iff.1 h
    · exact absurd h h2
  · rintro rfl
    refine ⟨hG, hGfin, fun Q' hQ' hfin => ?_⟩
    rw [hGval, (regReward_eq hr hK hβ hQ' hfin).1]
    linarith [mul_nonneg hβ.le (ENNReal.toReal_nonneg (a := klDiv Q' G))]

/-- **Rejection sampling is the limit of regularized reinforcement learning**
(print's Proposition 8). The reward is `1` on the accepted set `A` and `0` off it.
As the penalty vanishes, every optimum's probability of every event tends to its
probability given acceptance. Print states this for the points of a discrete space. -/
public theorem tendsto_regularizedOptimum [IsProbabilityMeasure P] {A : Set α}
    (hA : MeasurableSet A) (hA0 : P A ≠ 0) {Q : ℝ → Measure α}
    (hQ : ∀ β, 0 < β → IsRegularizedOptimum P (A.indicator fun _ => 1) β (Q β)) {E : Set α}
    (hE : MeasurableSet E) :
    Tendsto (fun β => (Q β).real E) (𝓝[>] 0) (𝓝 ((P[|A]).real E)) := by
  have hr : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hK : ∀ x, |A.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := fun x => by
    by_cases h : x ∈ A <;> simp [h]
  have hPA : 0 < P.real A := ENNReal.toReal_pos hA0 (measure_ne_top _ _)
  -- the unnormalized mass of an event
  have hmass : ∀ β : ℝ, ∀ S : Set α, MeasurableSet S →
      ∫ x in S, Real.exp (A.indicator (fun _ => (1 : ℝ)) x / β) ∂P =
        Real.exp (1 / β) * P.real (S ∩ A) + P.real (S \ A) := fun β S hS => by
    have e : ∀ x, Real.exp (A.indicator (fun _ => (1 : ℝ)) x / β) =
        A.indicator (fun _ => Real.exp (1 / β)) x + Aᶜ.indicator (fun _ => 1) x := fun x => by
      by_cases h : x ∈ A <;> simp [h]
    simp_rw [e]
    rw [integral_add ((integrable_const _).indicator hA) ((integrable_const _).indicator hA.compl),
      integral_indicator hA, integral_indicator hA.compl, Measure.restrict_restrict hA,
      Measure.restrict_restrict hA.compl]
    simp [measureReal_restrict_apply, inter_comm, Set.sdiff_eq, mul_comm]
  have hval : ∀ β : ℝ, 0 < β → (Q β).real E =
      (P.real (E ∩ A) + Real.exp (-(1 / β)) * P.real (E \ A)) /
        (P.real A + Real.exp (-(1 / β)) * P.real Aᶜ) := fun β hβ => by
    rw [(isRegularizedOptimum_iff hr hK hβ).1 (hQ β hβ), measureReal_def,
      tilted_apply_eq_ofReal_integral' _ hE, ENNReal.toReal_ofReal (integral_nonneg fun x => by
        positivity), integral_div, hmass β E hE, ← setIntegral_univ, hmass β univ .univ,
      univ_inter, ← compl_eq_univ_sdiff, Real.exp_neg]
    have := (Real.exp_pos (1 / β)).ne'
    field_simp
  have hexp : Tendsto (fun β : ℝ => Real.exp (-(1 / β))) (𝓝[>] 0) (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_inv_nhdsGT_zero
    simpa [Function.comp_def, one_div] using this
  have hlim := ((hexp.mul_const (P.real (E \ A))).const_add (P.real (E ∩ A))).div
    ((hexp.mul_const (P.real Aᶜ)).const_add (P.real A)) (by simpa using hPA.ne')
  have htarget : (P[|A]).real E = P.real (E ∩ A) / P.real A := by
    rw [measureReal_def, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv, inter_comm,
      div_eq_inv_mul]
    rfl
  rw [htarget]
  simp only [zero_mul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  exact (hval β hβ).symm

end AISafetyAtlas.Goodhart.TestTimeScaling

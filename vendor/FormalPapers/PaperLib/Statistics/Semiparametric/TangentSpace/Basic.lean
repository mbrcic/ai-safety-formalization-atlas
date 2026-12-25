module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Differentiability in quadratic mean of a one-parameter family of measures

Excerpt of PaperLib.Statistics.Semiparametric.TangentSpace.Basic: the remainder and the score of a
family that is differentiable in quadratic mean, and the uniqueness of the score. Tangent spaces
are left out.
-/

@[expose] public section

open Filter

open scoped ENNReal Topology InnerProductSpace

namespace MeasureTheory

section DQMScore

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Squared quadratic-mean (Hellinger) remainder between measures $P$ and $Q$ at step
$t \in \mathbb{R}$ and candidate score $g \in L^2(P)$, evaluated with respect to $P + Q$:
$\int (\sqrt{\mathrm{d}Q/\mathrm{d}(P+Q)} - \sqrt{\mathrm{d}P/\mathrm{d}(P+Q)}
- \frac{t}{2} g \sqrt{\mathrm{d}P/\mathrm{d}(P+Q)})^2\,\mathrm{d}(P+Q)$. -/
noncomputable def dqmRemainderSq (P Q : Measure 𝒳) (t : ℝ) (g : Lp ℝ 2 P) : ℝ :=
  ∫ x, (√((Q.rnDeriv (P + Q) x).toReal) - √((P.rnDeriv (P + Q) x).toReal) -
    (t / 2) * g x * √((P.rnDeriv (P + Q) x).toReal)) ^ 2 ∂(P + Q)

/-- Definitional unfolding of `dqmRemainderSq`. -/
lemma dqmRemainderSq_def (P Q : Measure 𝒳) (t : ℝ) (g : Lp ℝ 2 P) :
    dqmRemainderSq P Q t g =
      ∫ x, (√((Q.rnDeriv (P + Q) x).toReal) - √((P.rnDeriv (P + Q) x).toReal) -
        (t / 2) * g x * √((P.rnDeriv (P + Q) x).toReal)) ^ 2 ∂(P + Q) :=
  rfl

/-- The squared quadratic-mean remainder is always nonnegative. -/
theorem dqmRemainderSq_nonneg (P Q : Measure 𝒳) (t : ℝ) (g : Lp ℝ 2 P) :
    0 ≤ dqmRemainderSq P Q t g :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- At $Q = P$ and $t = 0$, the squared quadratic-mean remainder vanishes. -/
@[simp]
theorem dqmRemainderSq_self_zero (P : Measure 𝒳) (g : Lp ℝ 2 P) :
    dqmRemainderSq P P 0 g = 0 := by
  rw [dqmRemainderSq_def]
  have hzero : ∀ x : 𝒳,
      (√((P.rnDeriv (P + P) x).toReal) - √((P.rnDeriv (P + P) x).toReal) -
        ((0 : ℝ) / 2) * g x * √((P.rnDeriv (P + P) x).toReal)) ^ 2 = 0 := by
    intro x
    ring
  simp_rw [hzero, integral_zero]

private lemma ac_add_left (P Q : Measure 𝒳) : P ≪ P + Q :=
  Measure.AbsolutelyContinuous.rfl.add_right Q

private lemma ac_add_right (P Q : Measure 𝒳) : Q ≪ P + Q :=
  add_comm Q P ▸ Measure.AbsolutelyContinuous.rfl.add_right P

private lemma norm_sq_eq_integral_sq {P : Measure 𝒳} (f : Lp ℝ 2 P) :
    ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- For finite measures $P$ and $Q$, the squared quadratic-mean remainder integrand in
`dqmRemainderSq P Q t g` is integrable with respect to $P + Q$. -/
theorem integrable_dqmIntegrand (P Q : Measure 𝒳) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (t : ℝ) (g : Lp ℝ 2 P) :
    Integrable
      (fun x ↦ (√((Q.rnDeriv (P + Q) x).toReal) - √((P.rnDeriv (P + Q) x).toReal) -
        (t / 2) * g x * √((P.rnDeriv (P + Q) x).toReal)) ^ 2)
      (P + Q) := by
  let μ := P + Q
  have hPμ : P ≪ μ := ac_add_left P Q
  have hP_int : Integrable (fun x ↦ (P.rnDeriv μ x).toReal) μ :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top P Set.univ))
  have hQ_int : Integrable (fun x ↦ (Q.rnDeriv μ x).toReal) μ :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top Q Set.univ))
  have hgP_int : Integrable (fun x ↦ (P.rnDeriv μ x).toReal * g x ^ 2) μ :=
    (integrable_toReal_rnDeriv_mul_iff hPμ).mpr (Lp.memLp g).integrable_sq
  have h_dom : Integrable
      (fun x ↦ 3 * (Q.rnDeriv μ x).toReal + 3 * (P.rnDeriv μ x).toReal +
        (3 * (t / 2) ^ 2) * ((P.rnDeriv μ x).toReal * g x ^ 2)) μ :=
    ((hQ_int.const_mul 3).add (hP_int.const_mul 3)).add (hgP_int.const_mul (3 * (t / 2) ^ 2))
  refine h_dom.mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · have hg_meas : Measurable (g : 𝒳 → ℝ) := g.val.measurable
    have hp_meas : Measurable (fun x ↦ √((P.rnDeriv μ x).toReal)) :=
      Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv P μ).ennreal_toReal
    have hq_meas : Measurable (fun x ↦ √((Q.rnDeriv μ x).toReal)) :=
      Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv Q μ).ennreal_toReal
    exact (((hq_meas.sub hp_meas).sub
      ((measurable_const.mul hg_meas).mul hp_meas)).pow_const 2).aestronglyMeasurable
  · set q := √((Q.rnDeriv μ x).toReal)
    set p := √((P.rnDeriv μ x).toReal)
    set c := (t / 2) * g x * p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hq2 : q ^ 2 = (Q.rnDeriv μ x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    have hp2 : p ^ 2 = (P.rnDeriv μ x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    have hc2 : c ^ 2 = (t / 2) ^ 2 * ((P.rnDeriv μ x).toReal * g x ^ 2) := by
      calc c ^ 2 = (t / 2) ^ 2 * g x ^ 2 * p ^ 2 := by ring
        _ = (t / 2) ^ 2 * ((P.rnDeriv μ x).toReal * g x ^ 2) := by rw [hp2]; ring
    nlinarith [sq_nonneg (q + p), sq_nonneg (q + c), sq_nonneg (p - c), hq2, hp2, hc2]

/-- Dominated reference-measure invariance of `dqmRemainderSq`: for any $\sigma$-finite measure
$\nu$ dominating finite measures $P$ and $Q$, `dqmRemainderSq P Q t g` equals the quadratic-mean
remainder integral computed with respect to $\nu$-densities. -/
theorem dqmRemainderSq_eq_integral_of_ac {P Q : Measure 𝒳} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {ν : Measure 𝒳} [SigmaFinite ν] (hP : P ≪ ν) (hQ : Q ≪ ν) (t : ℝ) (g : Lp ℝ 2 P) :
    dqmRemainderSq P Q t g =
      ∫ x, (√((Q.rnDeriv ν x).toReal) - √((P.rnDeriv ν x).toReal) -
        (t / 2) * g x * √((P.rnDeriv ν x).toReal)) ^ 2 ∂ν := by
  let μ := P + Q
  have hμν : μ ≪ ν := hP.add_left hQ
  have hPμ : P ≪ μ := ac_add_left P Q
  have hQμ : Q ≪ μ := ac_add_right P Q
  rw [dqmRemainderSq_def]
  change ∫ x, (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
    (t / 2) * g x * √((P.rnDeriv μ x).toReal)) ^ 2 ∂μ = _
  rw [← integral_toReal_rnDeriv_mul hμν]
  refine integral_congr_ae ?_
  have hP_chain : P.rnDeriv μ * μ.rnDeriv ν =ᵐ[ν] P.rnDeriv ν :=
    Measure.rnDeriv_mul_rnDeriv hPμ
  have hQ_chain : Q.rnDeriv μ * μ.rnDeriv ν =ᵐ[ν] Q.rnDeriv ν :=
    Measure.rnDeriv_mul_rnDeriv hQμ
  have hP_lt : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≠ 0 → P.rnDeriv μ x < ⊤ :=
    Measure.ae_rnDeriv_ne_zero_imp_of_ae ν (Measure.rnDeriv_lt_top P μ)
  have hQ_lt : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≠ 0 → Q.rnDeriv μ x < ⊤ :=
    Measure.ae_rnDeriv_ne_zero_imp_of_ae ν (Measure.rnDeriv_lt_top Q μ)
  filter_upwards [hP_chain, hQ_chain, Measure.rnDeriv_lt_top μ ν, hP_lt, hQ_lt] with
    x hPx hQx _ _ _
  simp only [Pi.mul_apply] at hPx hQx
  by_cases h0 : μ.rnDeriv ν x = 0
  · rw [h0, mul_zero] at hPx hQx
    simp [h0, ← hPx, ← hQx]
  · have hP_toReal : (P.rnDeriv ν x).toReal = (P.rnDeriv μ x).toReal * (μ.rnDeriv ν x).toReal := by
      rw [← hPx, ENNReal.toReal_mul]
    have hQ_toReal : (Q.rnDeriv ν x).toReal = (Q.rnDeriv μ x).toReal * (μ.rnDeriv ν x).toReal := by
      rw [← hQx, ENNReal.toReal_mul]
    rw [hP_toReal, hQ_toReal, Real.sqrt_mul ENNReal.toReal_nonneg,
      Real.sqrt_mul ENNReal.toReal_nonneg]
    set r := √((μ.rnDeriv ν x).toReal)
    have hr2 : r ^ 2 = (μ.rnDeriv ν x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    calc (μ.rnDeriv ν x).toReal *
          (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
            (t / 2) * g x * √((P.rnDeriv μ x).toReal)) ^ 2
        = r ^ 2 *
          (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
            (t / 2) * g x * √((P.rnDeriv μ x).toReal)) ^ 2 := by rw [hr2]
      _ = (√((Q.rnDeriv μ x).toReal) * r - √((P.rnDeriv μ x).toReal) * r -
            (t / 2) * g x * (√((P.rnDeriv μ x).toReal) * r)) ^ 2 := by ring

/-- Differentiability in quadratic mean (DQM) of a one-parameter path `P_path : ℝ → Measure 𝒳`
at $t = 0$ with base probability measure $P$ and score $g \in L^2(P)$: $P_0 = P$, $P_t$ is a
probability measure in a neighborhood of $0$, and $t^{-2}\,\mathrm{dqmRemainderSq}(P,P_t,t,g)
\to 0$ as $t \to 0$ with $t \neq 0$. -/
@[nolint unusedArguments]
def HasDQMScoreAt (P_path : ℝ → Measure 𝒳) (P : Measure 𝒳) [IsProbabilityMeasure P]
    (g : Lp ℝ 2 P) : Prop :=
  P_path 0 = P ∧
    (∀ᶠ t in 𝓝 0, IsProbabilityMeasure (P_path t)) ∧
    Tendsto (fun t ↦ t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g) (𝓝[≠] 0) (𝓝 0)

/-- Unfolding equivalence for `HasDQMScoreAt`. -/
@[simp, grind =]
theorem hasDQMScoreAt_iff {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {g : Lp ℝ 2 P} :
    HasDQMScoreAt P_path P g ↔
      P_path 0 = P ∧
        (∀ᶠ t in 𝓝 0, IsProbabilityMeasure (P_path t)) ∧
        Tendsto (fun t ↦ t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g) (𝓝[≠] 0) (𝓝 0) :=
  Iff.rfl

/-- Uniqueness of the DQM score in $L^2(P)$: any two DQM scores of the same path at $P$ are
equal. -/
theorem HasDQMScoreAt.unique {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {g₁ g₂ : Lp ℝ 2 P} (h₁ : HasDQMScoreAt P_path P g₁) (h₂ : HasDQMScoreAt P_path P g₂) :
    g₁ = g₂ := by
  have hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖g₁ - g₂‖ ^ 2 ≤
        8 * (t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g₁) +
          8 * (t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g₂) := by
    filter_upwards [nhdsWithin_le_nhds h₁.2.1, self_mem_nhdsWithin] with t ht_prob ht_ne
    have : IsProbabilityMeasure (P_path t) := ht_prob
    let Q := P_path t
    let μ := P + Q
    have hPμ : P ≪ μ := ac_add_left P Q
    have hdiff_int : Integrable (fun x ↦ (P.rnDeriv μ x).toReal * (g₁ - g₂) x ^ 2) μ :=
      (integrable_toReal_rnDeriv_mul_iff hPμ).mpr (Lp.memLp (g₁ - g₂)).integrable_sq
    have hsub_ae : ∀ᵐ x ∂μ, P.rnDeriv μ x ≠ 0 → (g₁ - g₂) x = g₁ x - g₂ x :=
      Measure.ae_rnDeriv_ne_zero_imp_of_ae μ (Lp.coeFn_sub g₁ g₂)
    let f₁ : 𝒳 → ℝ := fun x ↦
      2 * (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
        (t / 2) * g₁ x * √((P.rnDeriv μ x).toReal)) ^ 2
    let f₂ : 𝒳 → ℝ := fun x ↦
      2 * (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
        (t / 2) * g₂ x * √((P.rnDeriv μ x).toReal)) ^ 2
    have hp_ineq : ∀ᵐ x ∂μ,
        (t ^ 2 / 4) * ((P.rnDeriv μ x).toReal * (g₁ - g₂) x ^ 2) ≤ f₁ x + f₂ x := by
      filter_upwards [hsub_ae] with x hx
      dsimp only [f₁, f₂]
      by_cases h0 : P.rnDeriv μ x = 0
      · have h0r : (P.rnDeriv μ x).toReal = 0 := by simp [h0]
        rw [h0r, zero_mul, mul_zero]
        positivity
      · rw [hx h0]
        set q := √((Q.rnDeriv μ x).toReal)
        set p := √((P.rnDeriv μ x).toReal)
        set r₁ := q - p - (t / 2) * g₁ x * p
        set r₂ := q - p - (t / 2) * g₂ x * p
        have hp2 : p ^ 2 = (P.rnDeriv μ x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
        have hr_diff : r₂ - r₁ = (t / 2) * (g₁ x - g₂ x) * p := by dsimp [r₁, r₂]; ring
        have h_lhs : (t ^ 2 / 4) * ((P.rnDeriv μ x).toReal * (g₁ x - g₂ x) ^ 2) =
            (r₂ - r₁) ^ 2 := by rw [hr_diff, ← hp2]; ring
        rw [h_lhs]
        nlinarith [sq_nonneg (r₁ + r₂)]
    have hint₁ : Integrable f₁ μ := (integrable_dqmIntegrand P Q t g₁).const_mul 2
    have hint₂ : Integrable f₂ μ := (integrable_dqmIntegrand P Q t g₂).const_mul 2
    have hint_le : ∫ x, (t ^ 2 / 4) * ((P.rnDeriv μ x).toReal * (g₁ - g₂) x ^ 2) ∂μ ≤
        ∫ x, (f₁ x + f₂ x) ∂μ :=
      integral_mono_ae (hdiff_int.const_mul (t ^ 2 / 4)) (hint₁.add hint₂) hp_ineq
    rw [integral_const_mul, integral_toReal_rnDeriv_mul hPμ, ← norm_sq_eq_integral_sq,
      integral_add hint₁ hint₂] at hint_le
    have hf₁_int : ∫ x, f₁ x ∂μ = 2 * dqmRemainderSq P Q t g₁ := integral_const_mul 2 _
    have hf₂_int : ∫ x, f₂ x ∂μ = 2 * dqmRemainderSq P Q t g₂ := integral_const_mul 2 _
    rw [hf₁_int, hf₂_int] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 4 * t⁻¹ ^ 2)
    have ht0 : t ≠ 0 := ht_ne
    have hcancel : (4 * t⁻¹ ^ 2) * ((t ^ 2 / 4) * ‖g₁ - g₂‖ ^ 2) = ‖g₁ - g₂‖ ^ 2 := by
      field_simp [ht0]
    linarith
  have hlim_rhs : Tendsto
      (fun t ↦ 8 * (t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g₁) +
        8 * (t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g₂))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (h₁.2.2.const_mul 8).add (h₂.2.2.const_mul 8)
  have hle0 : ‖g₁ - g₂‖ ^ 2 ≤ 0 := ge_of_tendsto hlim_rhs hbound
  have hnorm0 : ‖g₁ - g₂‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end DQMScore

end MeasureTheory

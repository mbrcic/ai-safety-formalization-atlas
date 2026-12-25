module

public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Scores and Fisher information of a one-parameter family of measures

Excerpt of PaperLib.InformationTheory.FisherInformation.Score.Basic: the score as a derivative in
quadratic mean, its uniqueness, the Fisher information, and the chain rule. The rest of the module
is left out.
-/

public section

open Filter MeasureTheory

open scoped ENNReal Topology

namespace InformationTheory

/-- The squared `L²` norm of a real `L²` function is the integral of its square. Not upstream: it
replaces `MeasureTheory.Lp.integral_norm_sq_eq_norm_sq` of Tau Ceti. -/
private lemma norm_sq_eq_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : Lp ℝ 2 P) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

section ParametricScoreAndFisherInfo

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Parametric differentiability in quadratic mean of $P : \mathbb{R} \to \mathcal{M}(\Omega)$ at
$\theta \in \mathbb{R}$ with score $u \in L^2(P_\theta)$. -/
@[expose] def HasScoreAt (P : ℝ → Measure Ω) (θ : ℝ) (u : Lp ℝ 2 (P θ)) : Prop :=
  IsProbabilityMeasure (P θ) ∧ (∀ᶠ h in 𝓝 0, IsProbabilityMeasure (P (θ + h))) ∧
    Tendsto (fun h ↦ h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) (P (θ + h)) h u) (𝓝[≠] 0) (𝓝 0)

/-- Characterization of `HasScoreAt P θ u` by local probability-measure conditions and
quadratic-mean remainder convergence. -/
@[simp, grind =] theorem hasScoreAt_iff {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)} :
    HasScoreAt P θ u ↔ IsProbabilityMeasure (P θ) ∧
      (∀ᶠ h in 𝓝 0, IsProbabilityMeasure (P (θ + h))) ∧
      Tendsto (fun h ↦ h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) (P (θ + h)) h u)
        (𝓝[≠] 0) (𝓝 0) := Iff.rfl

/-- Equivalence between `HasScoreAt P θ u` and `MeasureTheory.HasDQMScoreAt` along
$h \mapsto P_{\theta + h}$ when $P_\theta$ is a probability measure. -/
theorem hasScoreAt_iff_hasDQMScoreAt {P : ℝ → Measure Ω} {θ : ℝ}
    [IsProbabilityMeasure (P θ)] {u : Lp ℝ 2 (P θ)} :
    HasScoreAt P θ u ↔ MeasureTheory.HasDQMScoreAt (fun h ↦ P (θ + h)) (P θ) u := by
  rw [hasScoreAt_iff, MeasureTheory.hasDQMScoreAt_iff]
  exact ⟨fun ⟨_, hprob, hlim⟩ ↦ ⟨by simp, hprob, hlim⟩,
    fun ⟨_, hprob, hlim⟩ ↦ ⟨inferInstance, hprob, hlim⟩⟩

/-- If $P$ admits a parametric score at $\theta$, then $P_\theta$ is a probability measure. -/
theorem HasScoreAt.isProbabilityMeasure {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (h : HasScoreAt P θ u) : IsProbabilityMeasure (P θ) := h.1

/-- If $P$ admits a parametric score at $\theta$, $P_{\theta + t}$ is a probability measure near
$0$. -/
theorem HasScoreAt.eventually_isProbabilityMeasure {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (h : HasScoreAt P θ u) :
    ∀ᶠ t in 𝓝 0, IsProbabilityMeasure (P (θ + t)) := h.2.1

/-- Normalized quadratic-mean remainder limit under `HasScoreAt`. -/
theorem HasScoreAt.tendsto_dqmRemainderSq {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (h : HasScoreAt P θ u) :
    Tendsto (fun t ↦ t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) (P (θ + t)) t u)
      (𝓝[≠] 0) (𝓝 0) := h.2.2

/-- Uniqueness of parametric scores in $L^2(P_\theta)$. -/
theorem HasScoreAt.unique {P : ℝ → Measure Ω} {θ : ℝ} {u₁ u₂ : Lp ℝ 2 (P θ)}
    (h₁ : HasScoreAt P θ u₁) (h₂ : HasScoreAt P θ u₂) : u₁ = u₂ := by
  have : IsProbabilityMeasure (P θ) := h₁.isProbabilityMeasure
  exact (hasScoreAt_iff_hasDQMScoreAt.mp h₁).unique (hasScoreAt_iff_hasDQMScoreAt.mp h₂)

/-- Reparametrization chain rule for parametric scores along $\varphi$. -/
theorem HasScoreAt.comp_hasDerivAt {P : ℝ → Measure Ω} {φ : ℝ → ℝ} {φ' η : ℝ}
    {u : Lp ℝ 2 (P (φ η))} (hP : HasScoreAt P (φ η) u) (hφ : HasDerivAt φ φ' η) :
    HasScoreAt (fun t ↦ P (φ t)) η (φ' • u) := by
  have hP₀ : IsProbabilityMeasure (P (φ η)) := hP.isProbabilityMeasure
  let Δ : ℝ → ℝ := fun k ↦ φ (η + k) - φ η
  have hΔ_eq : ∀ k : ℝ, φ (η + k) = φ η + Δ k := fun k ↦ by dsimp [Δ]; ring
  have hΔ_tendsto : Tendsto Δ (𝓝 0) (𝓝 0) := by
    have hshift : Tendsto (fun k : ℝ ↦ η + k) (𝓝 0) (𝓝 η) := by
      simpa only [add_zero] using (by fun_prop : Continuous fun k : ℝ ↦ η + k).tendsto 0
    simpa only [Δ, Function.comp_def, sub_self] using
      (hφ.continuousAt.tendsto.comp hshift).sub (tendsto_const_nhds (x := φ η))
  have hprob_comp : ∀ᶠ k in 𝓝 0, IsProbabilityMeasure (P (φ (η + k))) := by
    filter_upwards [hΔ_tendsto.eventually hP.eventually_isProbabilityMeasure] with k hk
    rwa [hΔ_eq k]
  refine ⟨hP₀, hprob_comp, ?_⟩
  have hslope : Tendsto (fun k : ℝ ↦ k⁻¹ * Δ k) (𝓝[≠] 0) (𝓝 φ') := by
    simpa only [Δ, smul_eq_mul] using hφ.tendsto_slope_zero
  let G : ℝ → ℝ := fun δ ↦ δ⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P (φ η)) (P (φ η + δ)) δ u
  have hG_comp : Tendsto (fun k ↦ G (Δ k)) (𝓝[≠] 0) (𝓝 0) := by
    have hG0 : G 0 = 0 := by simp [G]
    have hG_cont : ContinuousAt G 0 :=
      continuousAt_iff_punctured_nhds.mpr (hG0.symm ▸ hP.tendsto_dqmRemainderSq)
    exact (hG0 ▸ hG_cont.tendsto).comp (hΔ_tendsto.mono_left nhdsWithin_le_nhds)
  have hupper_lim : Tendsto (fun k : ℝ ↦ 2 * ((k⁻¹ * Δ k) ^ 2 * G (Δ k)) +
        (1 / 2) * (k⁻¹ * Δ k - φ') ^ 2 * ‖u‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun k : ℝ ↦ 2 * ((k⁻¹ * Δ k) ^ 2 * G (Δ k))) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [mul_zero] using ((hslope.pow 2).mul hG_comp).const_mul 2
    have hsub : Tendsto (fun k : ℝ ↦ k⁻¹ * Δ k - φ') (𝓝[≠] 0) (𝓝 0) := by
      simpa only [sub_self] using hslope.sub (tendsto_const_nhds (x := φ'))
    have h2 : Tendsto (fun k : ℝ ↦ (1 / 2) * (k⁻¹ * Δ k - φ') ^ 2 * ‖u‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, mul_zero, zero_mul] using
        ((hsub.pow 2).const_mul (1 / 2)).mul_const (‖u‖ ^ 2)
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun _ ↦
      mul_nonneg (sq_nonneg _) (MeasureTheory.dqmRemainderSq_nonneg _ _ _ _)) ?_
  filter_upwards [nhdsWithin_le_nhds hprob_comp, self_mem_nhdsWithin] with k hk_prob hk_ne
  have hk0 : k ≠ 0 := hk_ne
  have : IsProbabilityMeasure (P (φ η + Δ k)) := by rwa [← hΔ_eq k]
  let P₀ := P (φ η); let Q := P (φ η + Δ k); let μ := P₀ + Q
  have hPμ : P₀ ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right Q
  let f_lhs : Ω → ℝ := fun x ↦
    (√((Q.rnDeriv μ x).toReal) - √((P₀.rnDeriv μ x).toReal) -
      (k / 2) * (φ' • u) x * √((P₀.rnDeriv μ x).toReal)) ^ 2
  let f_rem : Ω → ℝ := fun x ↦
    (√((Q.rnDeriv μ x).toReal) - √((P₀.rnDeriv μ x).toReal) -
      (Δ k / 2) * u x * √((P₀.rnDeriv μ x).toReal)) ^ 2
  let f_lin : Ω → ℝ := fun x ↦ ((Δ k - k * φ') ^ 2 / 4) * ((P₀.rnDeriv μ x).toReal * u x ^ 2)
  have hpt : ∀ᵐ x ∂μ, f_lhs x ≤ 2 * f_rem x + 2 * f_lin x := by
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae μ (Lp.coeFn_smul φ' u)] with x hx
    dsimp only [f_lhs, f_rem, f_lin]
    by_cases h0 : P₀.rnDeriv μ x = 0
    · simp only [h0, ENNReal.toReal_zero, Real.sqrt_zero, mul_zero, zero_mul]
      nlinarith [sq_nonneg (√((Q.rnDeriv μ x).toReal))]
    · have hx' : (φ' • u) x = φ' * u x := hx h0
      rw [hx']
      set sq := √((Q.rnDeriv μ x).toReal); set sp := √((P₀.rnDeriv μ x).toReal)
      set a := sq - sp - (Δ k / 2) * u x * sp; set b := ((Δ k - k * φ') / 2) * u x * sp
      have hsp2 : sp ^ 2 = (P₀.rnDeriv μ x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
      rw [show sq - sp - (k / 2) * (φ' * u x) * sp = a + b by dsimp [a, b]; ring,
        show ((Δ k - k * φ') ^ 2 / 4) * ((P₀.rnDeriv μ x).toReal * u x ^ 2) = b ^ 2 by
          dsimp [b]; rw [← hsp2]; ring]
      nlinarith [sq_nonneg (a - b)]
  have hint_rem : Integrable f_rem μ := MeasureTheory.integrable_dqmIntegrand P₀ Q (Δ k) u
  have hint_lin : Integrable f_lin μ :=
    ((integrable_toReal_rnDeriv_mul_iff hPμ).mpr (Lp.memLp u).integrable_sq).const_mul _
  have hint_le : ∫ x, f_lhs x ∂μ ≤ ∫ x, (2 * f_rem x + 2 * f_lin x) ∂μ :=
    integral_mono_ae (MeasureTheory.integrable_dqmIntegrand P₀ Q k (φ' • u))
      ((hint_rem.const_mul 2).add (hint_lin.const_mul 2)) hpt
  rw [integral_add (hint_rem.const_mul 2) (hint_lin.const_mul 2), integral_const_mul,
    integral_const_mul] at hint_le
  change MeasureTheory.dqmRemainderSq P₀ Q k (φ' • u) ≤
    2 * MeasureTheory.dqmRemainderSq P₀ Q (Δ k) u + 2 * ∫ x, f_lin x ∂μ at hint_le
  have hlin_int : ∫ x, f_lin x ∂μ = ((Δ k - k * φ') ^ 2 / 4) * ‖u‖ ^ 2 := by
    dsimp only [f_lin]
    rw [integral_const_mul, integral_toReal_rnDeriv_mul hPμ, norm_sq_eq_integral_sq u]
  rw [hlin_int] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (sq_nonneg k⁻¹)
  have hterm1 : k⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P₀ Q (Δ k) u =
      (k⁻¹ * Δ k) ^ 2 * G (Δ k) := by
    by_cases hΔ0 : Δ k = 0 <;> dsimp only [G, P₀, Q] <;> [simp [hΔ0]; field_simp [hk0, hΔ0]]
  have hterm2 : k⁻¹ ^ 2 * (2 * (((Δ k - k * φ') ^ 2 / 4) * ‖u‖ ^ 2)) =
      (1 / 2) * (k⁻¹ * Δ k - φ') ^ 2 * ‖u‖ ^ 2 := by field_simp [hk0]; ring
  rw [hΔ_eq k]
  change k⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P₀ Q k (φ' • u) ≤ _; linarith

/-- Extended-real parametric Fisher information $I_P(\theta) \in [0, \infty]$. -/
noncomputable def fisherInfo (P : ℝ → Measure Ω) (θ : ℝ) : ℝ≥0∞ := by
  classical
  exact if h : ∃ u : Lp ℝ 2 (P θ), HasScoreAt P θ u then ENNReal.ofReal (‖h.choose‖ ^ 2) else ∞

/-- Definitional unfolding of `fisherInfo`. -/
lemma fisherInfo_def (P : ℝ → Measure Ω) (θ : ℝ) : fisherInfo P θ = (by classical
      exact if h : ∃ u : Lp ℝ 2 (P θ), HasScoreAt P θ u then
        ENNReal.ofReal (‖h.choose‖ ^ 2) else ∞) := by rfl

/-- Evaluation of `fisherInfo` when $P$ admits parametric score $u$ at $\theta$. -/
theorem HasScoreAt.fisherInfo_eq {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (h : HasScoreAt P θ u) : fisherInfo P θ = ENNReal.ofReal (‖u‖ ^ 2) := by
  classical
  have hex : ∃ v : Lp ℝ 2 (P θ), HasScoreAt P θ v := ⟨u, h⟩
  rw [fisherInfo_def, dif_pos hex, hex.choose_spec.unique h]

/-- If $P$ admits a parametric score at $\theta$, then `fisherInfo P θ ≠ ∞`. -/
theorem HasScoreAt.fisherInfo_ne_top {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (h : HasScoreAt P θ u) : fisherInfo P θ ≠ ∞ := h.fisherInfo_eq ▸ ENNReal.ofReal_ne_top

/-- If $P$ admits parametric score $u$ at $\theta$, `(fisherInfo P θ).toReal = ‖u‖ ^ 2`. -/
theorem HasScoreAt.toReal_fisherInfo {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (h : HasScoreAt P θ u) : (fisherInfo P θ).toReal = ‖u‖ ^ 2 := by
  rw [h.fisherInfo_eq, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Second-moment formula for `(fisherInfo P θ).toReal` under `HasScoreAt`. -/
theorem HasScoreAt.toReal_fisherInfo_eq_integral_sq {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (h : HasScoreAt P θ u) :
    (fisherInfo P θ).toReal = ∫ x, u x ^ 2 ∂(P θ) := by
  rw [h.toReal_fisherInfo, norm_sq_eq_integral_sq u]

/-- Reparametrization chain rule: $I_{P \circ \varphi}(\eta) = (\varphi')^2 I_P(\varphi(\eta))$. -/
theorem HasScoreAt.fisherInfo_comp_hasDerivAt {P : ℝ → Measure Ω} {φ : ℝ → ℝ}
    {φ' η : ℝ} {u : Lp ℝ 2 (P (φ η))} (hP : HasScoreAt P (φ η) u) (hφ : HasDerivAt φ φ' η) :
    fisherInfo (fun t ↦ P (φ t)) η = ENNReal.ofReal (φ' ^ 2) * fisherInfo P (φ η) := by
  rw [(hP.comp_hasDerivAt hφ).fisherInfo_eq, hP.fisherInfo_eq, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, ENNReal.ofReal_mul (sq_nonneg φ')]

end ParametricScoreAndFisherInfo

end InformationTheory

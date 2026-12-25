module

public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.Tilted

import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Probability.Moments.Tilted

/-!
# The Fisher information of a one-parameter exponential family

Excerpt of PaperLib.InformationTheory.FisherInformation.ExponentialFamily: the score of the family
of tilted measures, and its Fisher information as a variance. The rest of the module is left
out.
-/

public section

open Filter MeasureTheory

open scoped ENNReal NNReal Topology

namespace InformationTheory

section BregmanKL

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

private lemma tilted_tilted_mul {θ₁ : ℝ} (hθ₁ : Integrable (fun ω ↦ Real.exp (θ₁ * X ω)) μ)
    (δ : ℝ) :
    (μ.tilted (θ₁ * X ·)).tilted (δ * X ·) = μ.tilted ((θ₁ + δ) * X ·) := by
  rw [tilted_tilted hθ₁]
  congr with ω
  simp [add_mul]

private lemma integrable_exp_sub_tilted_mul {θ₁ θ₂ : ℝ}
    (hθ₁ : Integrable (fun ω ↦ Real.exp (θ₁ * X ω)) μ)
    (hθ₂ : Integrable (fun ω ↦ Real.exp (θ₂ * X ω)) μ) :
    Integrable (fun ω ↦ Real.exp ((θ₂ - θ₁) * X ω)) (μ.tilted (θ₁ * X ·)) := by
  rw [integrable_tilted_iff hθ₁]
  refine hθ₂.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ← Real.exp_add]
  congr 1
  ring

/-- For a nonzero measure $\mu$ and $\theta$ in the interior of the exponential-integrability domain
of $X$, the tilted measure $\mu.\mathrm{tilted}(\theta X)$ is a probability measure. -/
theorem isProbabilityMeasure_tilted_mul [NeZero μ] {θ : ℝ}
    (hθ : θ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    IsProbabilityMeasure (μ.tilted (θ * X ·)) :=
  isProbabilityMeasure_tilted
    (ProbabilityTheory.integrable_of_mem_integrableExpSet (interior_subset hθ))

end BregmanKL

section ScoreAndFisher

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- Centered sufficient statistic score $\omega \mapsto X(\omega) - \psi'(\theta_0)$ in
$L^2(\mu.\mathrm{tilted}(\theta_0 X))$ for a natural exponential family at an interior parameter
$\theta_0 \in \mathrm{int}(\Theta)$. -/
noncomputable def tiltedScore (X : Ω → ℝ) (μ : Measure Ω) {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    Lp ℝ 2 (μ.tilted (θ₀ * X ·)) :=
  ((ProbabilityTheory.memLp_tilted_mul hθ₀ 2).sub
    (memLp_const (deriv (ProbabilityTheory.cgf X μ) θ₀))).toLp
    (fun ω ↦ X ω - deriv (ProbabilityTheory.cgf X μ) θ₀)

/-- Almost-everywhere evaluation of `tiltedScore X μ hθ₀` as
$\omega \mapsto X(\omega) - \psi'(\theta_0)$. -/
theorem tiltedScore_ae_eq {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    (tiltedScore X μ hθ₀ : Ω → ℝ) =ᵐ[μ.tilted (θ₀ * X ·)]
      fun ω ↦ X ω - deriv (ProbabilityTheory.cgf X μ) θ₀ :=
  MemLp.coeFn_toLp _

private lemma exp_sub_one_sub_le (z : ℝ) :
    Real.exp z - 1 - z ≤ z ^ 2 * Real.exp |z| := by
  rcases le_total z 0 with hz | hz
  · let f : ℝ → ℝ := fun t ↦ Real.exp t - 1 - t - t ^ 2 / 2
    have hf_deriv : ∀ t : ℝ, HasDerivAt f (Real.exp t - 1 - t) t := fun t ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * t / 2) t := by
        simpa using ((hasDerivAt_id t).pow 2).div_const 2
      have hd' : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by convert hd using 1; ring
      exact (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)).sub hd'
    have hf_mono : Monotone f := monotone_of_deriv_nonneg
      (fun t ↦ (hf_deriv t).differentiableAt)
      (fun t ↦ by rw [(hf_deriv t).deriv]; linarith [Real.add_one_le_exp t])
    have hfz : f z ≤ f 0 := hf_mono hz
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0] at hfz
    have h1 : Real.exp z - 1 - z ≤ z ^ 2 / 2 := by dsimp [f] at hfz; linarith
    have hexp1 : (1 : ℝ) ≤ Real.exp |z| := Real.one_le_exp (abs_nonneg z)
    nlinarith [sq_nonneg z]
  · let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (1 - Real.exp (-t) - t * Real.exp (-t))
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * (1 - Real.exp (-t))) t := fun t ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * t / 2) t := by
        simpa using ((hasDerivAt_id t).pow 2).div_const 2
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := hd.congr_deriv (by ring)
      have hd_neg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        exact (hasDerivAt_neg t).exp.congr_deriv (by ring)
      have hd_mul : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-s))
          (1 * Real.exp (-t) + t * (-Real.exp (-t))) t :=
        (hasDerivAt_id t).mul hd_neg
      exact (hd1.sub (((hasDerivAt_const t (1 : ℝ)).sub hd_neg).sub hd_mul)).congr_deriv (by ring)
    have hg_mono : Monotone g := monotone_of_deriv_nonneg
      (fun t ↦ (hg_deriv t).differentiableAt) fun t ↦ by
        rw [(hg_deriv t).deriv]
        rcases le_total 0 t with ht | ht
        · exact mul_nonneg ht (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
        · exact mul_nonneg_of_nonpos_of_nonpos ht
            (sub_nonpos.mpr (Real.one_le_exp (neg_nonneg.mpr ht)))
    have hgz : g 0 ≤ g z := hg_mono hz
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at hgz
    have h1 : 1 - Real.exp (-z) - z * Real.exp (-z) ≤ z ^ 2 / 2 := by
      dsimp [g] at hgz; linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos z).le
    have h_lhs : Real.exp z * (1 - Real.exp (-z) - z * Real.exp (-z)) = Real.exp z - 1 - z := by
      have hexp_cancel : Real.exp z * Real.exp (-z) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc Real.exp z * (1 - Real.exp (-z) - z * Real.exp (-z))
          = Real.exp z - Real.exp z * Real.exp (-z) - z * (Real.exp z * Real.exp (-z)) := by ring
        _ = Real.exp z - 1 - z := by rw [hexp_cancel, mul_one]
    rw [h_lhs] at hmul
    rw [abs_of_nonneg hz]
    nlinarith [sq_nonneg z, Real.exp_pos z]

private lemma pow_four_le_const_mul_exp {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) :
    u ^ 4 ≤ (4 / δ) ^ 4 * Real.exp (δ * u) := by
  have h1 : u ≤ (4 / δ) * Real.exp ((δ / 4) * u) := by
    have hle : (δ / 4) * u ≤ Real.exp ((δ / 4) * u) := by
      linarith [Real.add_one_le_exp ((δ / 4) * u)]
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 / δ)
    have hcancel : (4 / δ) * ((δ / 4) * u) = u := by field_simp [hδ.ne']
    rwa [hcancel] at hmul
  calc u ^ 4
      ≤ ((4 / δ) * Real.exp ((δ / 4) * u)) ^ 4 := pow_le_pow_left₀ hu h1 4
    _ = (4 / δ) ^ 4 * (Real.exp ((δ / 4) * u)) ^ 4 := mul_pow _ _ 4
    _ = (4 / δ) ^ 4 * Real.exp (δ * u) := by
      rw [← Real.exp_nat_mul]
      congr 2
      push_cast
      field_simp [hδ.ne']

private lemma exp_dqm_pointwise_bound {δ h b x c : ℝ} (hδ : 0 < δ) (hh0 : h ≠ 0)
    (hhδ : |h| ≤ δ / 2) (hb : |b / h| ≤ 1 / 2) :
    h⁻¹ ^ 2 * (Real.exp ((h / 2) * (x - c) + b) - 1 - (h / 2) * (x - c)) ^ 2 ≤
      h ^ 2 * (2 * (4 / δ) ^ 4 * Real.exp (δ * (|c| + 1))) *
        (Real.exp (δ * x) + Real.exp (-δ * x)) + 2 * (b / h) ^ 2 := by
  set w := (x - c) / 2 + b / h
  have hz_eq : (h / 2) * (x - c) + b = h * w := by dsimp [w]; field_simp [hh0]
  have h_decomp : h⁻¹ * (Real.exp ((h / 2) * (x - c) + b) - 1 - (h / 2) * (x - c)) =
      (Real.exp (h * w) - 1 - h * w) / h + b / h := by
    rw [hz_eq, show (h / 2) * (x - c) = h * w - b by linarith [hz_eq]]
    field_simp [hh0]
    ring
  have h_lhs_eq : h⁻¹ ^ 2 * (Real.exp ((h / 2) * (x - c) + b) - 1 - (h / 2) * (x - c)) ^ 2 =
      ((Real.exp (h * w) - 1 - h * w) / h + b / h) ^ 2 := by
    rw [← mul_pow, h_decomp]
  rw [h_lhs_eq]
  have h_young : ((Real.exp (h * w) - 1 - h * w) / h + b / h) ^ 2 ≤
      2 * ((Real.exp (h * w) - 1 - h * w) / h) ^ 2 + 2 * (b / h) ^ 2 := by
    nlinarith [sq_nonneg ((Real.exp (h * w) - 1 - h * w) / h - b / h)]
  have h_pos_h : 0 < |h| := abs_pos.mpr hh0
  have h_rem_abs : |(Real.exp (h * w) - 1 - h * w) / h| ≤
      |h| * |w| ^ 2 * Real.exp (|h| * |w|) := by
    rw [abs_div, abs_of_nonneg (by linarith [Real.add_one_le_exp (h * w)]),
      div_le_iff₀ h_pos_h]
    calc Real.exp (h * w) - 1 - h * w
        ≤ (h * w) ^ 2 * Real.exp |h * w| := exp_sub_one_sub_le (h * w)
      _ = |h| * |w| ^ 2 * Real.exp (|h| * |w|) * |h| := by
        rw [abs_mul, mul_pow, ← sq_abs h, ← sq_abs w]
        ring
  have h_rem_sq : ((Real.exp (h * w) - 1 - h * w) / h) ^ 2 ≤
      h ^ 2 * (|w| ^ 4 * Real.exp (2 * |h| * |w|)) := by
    rw [← sq_abs ((Real.exp (h * w) - 1 - h * w) / h)]
    calc |(Real.exp (h * w) - 1 - h * w) / h| ^ 2
        ≤ (|h| * |w| ^ 2 * Real.exp (|h| * |w|)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h_rem_abs 2
      _ = h ^ 2 * (|w| ^ 4 * Real.exp (2 * |h| * |w|)) := by
        rw [mul_pow, mul_pow, sq_abs, ← pow_mul, ← Real.exp_nat_mul]
        ring_nf
  have hw_exp_le : |w| ^ 4 * Real.exp (2 * |h| * |w|) ≤
      (4 / δ) ^ 4 * Real.exp (2 * δ * |w|) := by
    have h4 := pow_four_le_const_mul_exp hδ (abs_nonneg w)
    have hexp_le : Real.exp (2 * |h| * |w|) ≤ Real.exp (δ * |w|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg w))
    calc |w| ^ 4 * Real.exp (2 * |h| * |w|)
        ≤ ((4 / δ) ^ 4 * Real.exp (δ * |w|)) * Real.exp (δ * |w|) :=
          mul_le_mul h4 hexp_le (Real.exp_pos _).le (by positivity)
      _ = (4 / δ) ^ 4 * Real.exp (2 * δ * |w|) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
  have h2w : 2 * |w| ≤ |x| + (|c| + 1) := by
    have htri1 : |w| ≤ |x - c| / 2 + |b / h| := by
      simpa only [abs_div, Nat.abs_ofNat] using abs_add_le ((x - c) / 2) (b / h)
    have htri2 : |x - c| ≤ |x| + |c| := abs_sub _ _
    linarith
  have hexp_w : Real.exp (2 * δ * |w|) ≤
      Real.exp (δ * (|c| + 1)) * (Real.exp (δ * x) + Real.exp (-δ * x)) := by
    have hlin : 2 * δ * |w| ≤ δ * (|c| + 1) + δ * |x| := by nlinarith
    have habs_exp : Real.exp (δ * |x|) ≤ Real.exp (δ * x) + Real.exp (-δ * x) := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
        linarith [Real.exp_pos (-δ * x)]
      · rw [abs_of_nonpos hx, mul_neg, neg_mul]
        linarith [Real.exp_pos (δ * x)]
    calc Real.exp (2 * δ * |w|)
        ≤ Real.exp (δ * (|c| + 1) + δ * |x|) := Real.exp_le_exp.mpr hlin
      _ = Real.exp (δ * (|c| + 1)) * Real.exp (δ * |x|) := Real.exp_add _ _
      _ ≤ Real.exp (δ * (|c| + 1)) * (Real.exp (δ * x) + Real.exp (-δ * x)) :=
          mul_le_mul_of_nonneg_left habs_exp (Real.exp_pos _).le
  have h_prod : |w| ^ 4 * Real.exp (2 * |h| * |w|) ≤
      (4 / δ) ^ 4 * Real.exp (δ * (|c| + 1)) * (Real.exp (δ * x) + Real.exp (-δ * x)) := by
    calc |w| ^ 4 * Real.exp (2 * |h| * |w|)
        ≤ (4 / δ) ^ 4 * Real.exp (2 * δ * |w|) := hw_exp_le
      _ ≤ (4 / δ) ^ 4 * (Real.exp (δ * (|c| + 1)) * (Real.exp (δ * x) + Real.exp (-δ * x))) :=
          mul_le_mul_of_nonneg_left hexp_w (by positivity)
      _ = (4 / δ) ^ 4 * Real.exp (δ * (|c| + 1)) * (Real.exp (δ * x) + Real.exp (-δ * x)) := by
          ring
  have h_final := mul_le_mul_of_nonneg_left (h_rem_sq.trans
    (mul_le_mul_of_nonneg_left h_prod (sq_nonneg h))) zero_le_two
  linarith

/-- **Quadratic-mean differentiability of natural exponential families**: for a nonzero measure
$\mu$ and $\theta_0$ in the interior of the exponential-integrability domain of $X$, the family
$\theta \mapsto \mu.\mathrm{tilted}(\theta X)$ admits parametric score `tiltedScore X μ hθ₀` at
$\theta_0$. -/
theorem hasScoreAt_tilted_mul [NeZero μ] {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    HasScoreAt (fun θ ↦ μ.tilted (θ * X ·)) θ₀ (tiltedScore X μ hθ₀) := by
  let P₀ := μ.tilted (θ₀ * X ·)
  have hθ₀_int : Integrable (fun ω ↦ Real.exp (θ₀ * X ω)) μ :=
    ProbabilityTheory.integrable_of_mem_integrableExpSet (interior_subset hθ₀)
  have hP₀ : IsProbabilityMeasure P₀ := isProbabilityMeasure_tilted hθ₀_int
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior θ₀ hθ₀
  let δ : ℝ := r / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hmem_of_abs : ∀ t : ℝ, |t| ≤ 2 * δ →
      θ₀ + t ∈ interior (ProbabilityTheory.integrableExpSet X μ) := fun t ht ↦ by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    dsimp [δ] at ht
    linarith
  have h_nhds_int : ∀ᶠ h in 𝓝 (0 : ℝ),
      θ₀ + h ∈ interior (ProbabilityTheory.integrableExpSet X μ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    exact hmem_of_abs h (by linarith)
  refine ⟨hP₀, h_nhds_int.mono fun h hh ↦ isProbabilityMeasure_tilted_mul hh, ?_⟩
  set ψ := ProbabilityTheory.cgf X μ
  set c := deriv ψ θ₀
  let b : ℝ → ℝ := fun h ↦ -(ψ (θ₀ + h) - ψ θ₀ - h * c) / 2
  have hb_lim : Tendsto (fun h : ℝ ↦ b h / h) (𝓝[≠] 0) (𝓝 0) := by
    have hpsi_d : HasDerivAt ψ c θ₀ :=
      (ProbabilityTheory.analyticAt_cgf hθ₀).differentiableAt.hasDerivAt
    have hsl : Tendsto (fun h : ℝ ↦ h⁻¹ * (ψ (θ₀ + h) - ψ θ₀)) (𝓝[≠] 0) (𝓝 c) := by
      simpa only [smul_eq_mul] using hpsi_d.tendsto_slope_zero
    have hsub : Tendsto (fun h : ℝ ↦ -(h⁻¹ * (ψ (θ₀ + h) - ψ θ₀) - c) / 2)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa only [sub_self, neg_zero, zero_div] using
        ((hsl.sub (tendsto_const_nhds (x := c))).neg).div_const 2
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := hh
    dsimp [b]
    field_simp [hh0]
  have h_exp_pos : Integrable (fun ω ↦ Real.exp (δ * X ω)) P₀ := by
    simpa only [add_sub_cancel_left] using integrable_exp_sub_tilted_mul hθ₀_int
      (ProbabilityTheory.integrable_of_mem_integrableExpSet
        (interior_subset (hmem_of_abs δ (by rw [abs_of_pos hδ]; linarith))))
  have h_exp_neg : Integrable (fun ω ↦ Real.exp (-δ * X ω)) P₀ := by
    simpa only [add_sub_cancel_left] using integrable_exp_sub_tilted_mul hθ₀_int
      (ProbabilityTheory.integrable_of_mem_integrableExpSet
        (interior_subset (hmem_of_abs (-δ) (by rw [abs_neg, abs_of_pos hδ]; linarith))))
  let G : Ω → ℝ := fun ω ↦ Real.exp (δ * X ω) + Real.exp (-δ * X ω)
  have hG_int : Integrable G P₀ := h_exp_pos.add h_exp_neg
  let K : ℝ := 2 * (4 / δ) ^ 4 * Real.exp (δ * (|c| + 1))
  have hupper_lim : Tendsto
      (fun h : ℝ ↦ h ^ 2 * K * (∫ ω, G ω ∂P₀) + 2 * (b h / h) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hh2 : Tendsto (fun h : ℝ ↦ h ^ 2 * K * (∫ ω, G ω ∂P₀)) (𝓝[≠] 0) (𝓝 0) := by
      have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_pow two_ne_zero, zero_mul] using
        ((hid.pow 2).mul_const K).mul_const (∫ ω, G ω ∂P₀)
    have hb2 : Tendsto (fun h : ℝ ↦ 2 * (b h / h) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, mul_zero] using (hb_lim.pow 2).const_mul 2
    simpa only [add_zero] using hh2.add hb2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun _ ↦
      mul_nonneg (sq_nonneg _) (MeasureTheory.dqmRemainderSq_nonneg _ _ _ _)) ?_
  have hh_small : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| ≤ δ / 2 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ))] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    exact hh.le
  have hb_small : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |b h / h| ≤ 1 / 2 := by
    have hball_half : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (by positivity)
    filter_upwards [hb_lim.eventually hball_half] with h hh
    change dist (b h / h) 0 < 1 / 2 at hh
    rw [dist_zero_right, Real.norm_eq_abs] at hh
    exact hh.le
  filter_upwards [hh_small, hb_small, self_mem_nhdsWithin] with h hhδ hbh hh_ne
  have hh0 : h ≠ 0 := hh_ne
  have hh_mem : θ₀ + h ∈ interior (ProbabilityTheory.integrableExpSet X μ) :=
    hmem_of_abs h (by linarith)
  have hPh_prob : IsProbabilityMeasure (μ.tilted ((θ₀ + h) * X ·)) :=
    isProbabilityMeasure_tilted_mul hh_mem
  have hPh_eq : μ.tilted ((θ₀ + h) * X ·) = P₀.tilted (h * X ·) :=
    (tilted_tilted_mul hθ₀_int h).symm
  have hPh_ac : μ.tilted ((θ₀ + h) * X ·) ≪ P₀ := by
    rw [hPh_eq]
    exact tilted_absolutelyContinuous P₀ (h * X ·)
  have hX_meas : AEMeasurable (fun ω ↦ h * X ω) P₀ :=
    (ProbabilityTheory.memLp_tilted_mul hθ₀ 1).aemeasurable.const_mul h
  have hmgf_P₀ : ∫ z, Real.exp (h * X z) ∂P₀ = Real.exp (ψ (θ₀ + h) - ψ θ₀) := by
    have hexp_h : Integrable (fun ω ↦ Real.exp (h * X ω)) P₀ := by
      simpa only [add_sub_cancel_left] using
        integrable_exp_sub_tilted_mul hθ₀_int (ProbabilityTheory.integrable_of_mem_integrableExpSet
        (interior_subset hh_mem))
    calc ∫ z, Real.exp (h * X z) ∂P₀
        = ProbabilityTheory.mgf X P₀ h := rfl
      _ = Real.exp (ProbabilityTheory.cgf X P₀ h) := (ProbabilityTheory.exp_cgf hexp_h).symm
      _ = Real.exp (ψ (θ₀ + h) - ψ θ₀) := by
          rw [TauCeti.cgf_tilted_mul hθ₀_int (ProbabilityTheory.integrable_of_mem_integrableExpSet
          (interior_subset hh_mem))]
  let f_dqm : Ω → ℝ := fun ω ↦
    (√(((μ.tilted ((θ₀ + h) * X ·)).rnDeriv P₀ ω).toReal) - √((P₀.rnDeriv P₀ ω).toReal) -
      (h / 2) * tiltedScore X μ hθ₀ ω * √((P₀.rnDeriv P₀ ω).toReal)) ^ 2
  have h_pt_ae : ∀ᵐ ω ∂P₀, h⁻¹ ^ 2 * f_dqm ω ≤ h ^ 2 * K * G ω + 2 * (b h / h) ^ 2 := by
    have hrn_h : (μ.tilted ((θ₀ + h) * X ·)).rnDeriv P₀ =ᵐ[P₀]
        fun ω ↦ ENNReal.ofReal (Real.exp (h * X ω) / ∫ z, Real.exp (h * X z) ∂P₀) := by
      rw [hPh_eq]
      exact rnDeriv_tilted_left_self hX_meas
    filter_upwards [hrn_h, Measure.rnDeriv_self P₀, tiltedScore_ae_eq hθ₀] with ω hrn1 hrn0 huω
    dsimp only [f_dqm, G, K]
    rw [hrn1, hrn0, hmgf_P₀, huω, ENNReal.toReal_one, Real.sqrt_one, mul_one,
      ENNReal.toReal_ofReal (by positivity), ← Real.exp_sub]
    have hsqrt_exp : √(Real.exp (h * X ω - (ψ (θ₀ + h) - ψ θ₀))) =
        Real.exp ((h / 2) * (X ω - c) + b h) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 1
      dsimp [b]
      ring
    rw [hsqrt_exp]
    exact exp_dqm_pointwise_bound hδ hh0 hhδ hbh
  have h_dom : Integrable (fun ω ↦ h ^ 2 * K * G ω + 2 * (b h / h) ^ 2) P₀ :=
    (hG_int.const_mul (h ^ 2 * K)).add (integrable_const _)
  have h_scaled_int : Integrable (fun ω ↦ h⁻¹ ^ 2 * f_dqm ω) P₀ := by
    have hm1 := Real.continuous_sqrt.measurable.comp
      (Measure.measurable_rnDeriv (μ.tilted ((θ₀ + h) * X ·)) P₀).ennreal_toReal
    have hm0 := Real.continuous_sqrt.measurable.comp
      (Measure.measurable_rnDeriv P₀ P₀).ennreal_toReal
    have h_meas : AEStronglyMeasurable (fun ω ↦ h⁻¹ ^ 2 * f_dqm ω) P₀ :=
      (measurable_const.mul (((hm1.sub hm0).sub
        ((measurable_const.mul (tiltedScore X μ hθ₀).val.measurable).mul hm0)).pow_const 2)
        ).aestronglyMeasurable
    exact h_dom.mono' h_meas (h_pt_ae.mono fun ω hω ↦
      (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_le hω)
  have hint_le := integral_mono_ae h_scaled_int h_dom h_pt_ae
  rw [integral_const_mul,
    ← MeasureTheory.dqmRemainderSq_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl hPh_ac h
      (tiltedScore X μ hθ₀),
    integral_add (hG_int.const_mul (h ^ 2 * K)) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_le
  exact hint_le

/-- At every interior parameter $\theta_0$ of a nonzero base measure $\mu$, the Fisher information
of $\theta \mapsto \mu.\mathrm{tilted}(\theta X)$ is not $\infty$. -/
theorem fisherInfo_tilted_mul_ne_top [NeZero μ] {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀ ≠ ∞ :=
  (hasScoreAt_tilted_mul hθ₀).fisherInfo_ne_top

/-- **Fisher information equals variance** (`ℝ` form): at an interior parameter $\theta_0$,
$(I_P(\theta_0)).\mathrm{toReal} = \mathrm{Var}_{P_{\theta_0}}(X)$. -/
theorem toReal_fisherInfo_tilted_mul_eq_variance [NeZero μ] {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    (fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀).toReal =
      ProbabilityTheory.variance X (μ.tilted (θ₀ * X ·)) := by
  rw [(hasScoreAt_tilted_mul hθ₀).toReal_fisherInfo_eq_integral_sq,
    ProbabilityTheory.variance_eq_integral (ProbabilityTheory.memLp_tilted_mul hθ₀ 1).aemeasurable,
    ProbabilityTheory.integral_tilted_mul_self hθ₀]
  refine integral_congr_ae ?_
  filter_upwards [tiltedScore_ae_eq hθ₀] with ω hω
  simp [hω]

/-- **Fisher information equals variance** (`ℝ≥0∞` form): at an interior parameter $\theta_0$,
$I_P(\theta_0) = \mathrm{ofReal}(\mathrm{Var}_{P_{\theta_0}}(X))$. -/
theorem fisherInfo_tilted_mul_eq_ofReal_variance [NeZero μ] {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀ =
      ENNReal.ofReal (ProbabilityTheory.variance X (μ.tilted (θ₀ * X ·))) := by
  rw [← ENNReal.ofReal_toReal (fisherInfo_tilted_mul_ne_top hθ₀),
    toReal_fisherInfo_tilted_mul_eq_variance hθ₀]

end ScoreAndFisher

end InformationTheory

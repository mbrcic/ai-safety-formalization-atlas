/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# What the Wishart eigenvalue files take from Tau Ceti

The files in `PaperLib/Probability/RandomMatrixUniversality/BBP` import four Tau Ceti modules, whose
import closure has several hundred files, for the declarations below. The definitions are those of
Tau Ceti at `8da081f38942` (`Probability/Distributions/ChiSquared/Basic` and `.../Chi/Basic`), and so
are the statements, with one exception: `chiMeasure_eq_withDensity` is given at scale `1`, the only
scale used. The proofs were written here. They are shorter because less is proved: the law of the
norm of a Gaussian vector comes from polar coordinates, and the eigenvalue bound from the usual
dimension count.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace

/-! ### Eigenvalues under perturbation -/

section Weyl

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {n : ℕ} {S T : E →ₗ[𝕜] E}

private theorem repr_eq_zero (b : OrthonormalBasis (Fin n) 𝕜 E) (s : Finset (Fin n)) {x : E}
    (hx : x ∈ Submodule.span 𝕜 (range fun i : s ↦ b i)) {i : Fin n} (hi : i ∉ s) :
    b.repr x i = 0 := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨j, rfl⟩ := h
    have : (j : Fin n) ≠ i := fun h ↦ hi (h ▸ j.2)
    simp [this.symm]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

private theorem finrank_span_sub (b : OrthonormalBasis (Fin n) 𝕜 E) (s : Finset (Fin n)) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (range fun i : s ↦ b i)) = s.card := by
  exact (finrank_span_eq_card (b := fun i : s ↦ b i)
    (b.orthonormal.linearIndependent.comp _ Subtype.val_injective)).trans (Fintype.card_coe s)

private theorem sum_sq (b : OrthonormalBasis (Fin n) 𝕜 E) (x : E) :
    ∑ i, ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [b.repr_apply_apply]
  exact b.sum_sq_norm_inner_right x

variable [FiniteDimensional 𝕜 E]

private theorem re_inner_eq (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (x : E) :
    RCLike.re ⟪T x, x⟫_𝕜 =
      ∑ i, hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).repr.inner_map_map (T x) x, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : ⟪(hT.eigenvectorBasis hn).repr (T x) i, (hT.eigenvectorBasis hn).repr x i⟫_𝕜 =
      ((hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.inner_apply, hT.eigenvectorBasis_apply_self_apply hn x i, map_mul,
      RCLike.conj_ofReal, mul_left_comm, RCLike.mul_conj]
    push_cast; rfl
  rw [h, RCLike.ofReal_re]

private theorem eigenvalues_sub_le (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) {ε : ℝ} (hε : ∀ x, ‖(S - T) x‖ ≤ ε * ‖x‖) (k : Fin n) :
    hS.eigenvalues hn k - hT.eigenvalues hn k ≤ ε := by
  set v := hS.eigenvectorBasis hn
  set w := hT.eigenvectorBasis hn
  set V := Submodule.span 𝕜 (range fun i : Finset.Iic k ↦ v i)
  set U := Submodule.span 𝕜 (range fun i : Finset.Ici k ↦ w i)
  have hV : Module.finrank 𝕜 V = k + 1 := by rw [finrank_span_sub, Fin.card_Iic]
  have hU : Module.finrank 𝕜 U = n - k := by rw [finrank_span_sub, Fin.card_Ici]
  have hne : V ⊓ U ≠ ⊥ := fun h ↦ by
    have h1 := Submodule.finrank_add_finrank_le_of_disjoint (disjoint_iff.2 h)
    have := k.2
    omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hz2 : 0 < ‖z‖ ^ 2 := by positivity
  have h1 : hS.eigenvalues hn k * ‖z‖ ^ 2 ≤ RCLike.re ⟪S z, z⟫_𝕜 := by
    rw [re_inner_eq hS hn, ← sum_sq v z, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ Finset.Iic k
    · exact mul_le_mul_of_nonneg_right (hS.eigenvalues_antitone hn (Finset.mem_Iic.1 hi))
        (sq_nonneg _)
    · rw [repr_eq_zero v _ hz.1 hi]; simp
  have h2 : RCLike.re ⟪T z, z⟫_𝕜 ≤ hT.eigenvalues hn k * ‖z‖ ^ 2 := by
    rw [re_inner_eq hT hn, ← sum_sq w z, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ Finset.Ici k
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn (Finset.mem_Ici.1 hi))
        (sq_nonneg _)
    · rw [repr_eq_zero w _ hz.2 hi]; simp
  have h3 : RCLike.re ⟪S z, z⟫_𝕜 - RCLike.re ⟪T z, z⟫_𝕜 ≤ ε * ‖z‖ ^ 2 := by
    rw [← map_sub, ← inner_sub_left, ← LinearMap.sub_apply]
    calc RCLike.re ⟪(S - T) z, z⟫_𝕜 ≤ ‖(S - T) z‖ * ‖z‖ :=
          (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ε * ‖z‖ * ‖z‖ := mul_le_mul_of_nonneg_right (hε z) (norm_nonneg z)
      _ = ε * ‖z‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right (by linarith) hz2

/-- Entrywise perturbations of size `ε` change every sorted eigenvalue of a Hermitian matrix
by at most `card ι * ε`. -/
theorem Matrix.IsHermitian.abs_eigenvalues₀_sub_le_of_entry_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) {ε : ℝ}
    (hentry : ∀ i j, ‖A i j - B i j‖ ≤ ε) (k : Fin (Fintype.card ι)) :
    |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ (Fintype.card ι : ℝ) * ε := by
  have hε : 0 ≤ ε := by
    have : Nonempty ι := Fintype.card_pos_iff.1 (k.pos)
    obtain ⟨i⟩ := this
    exact (norm_nonneg _).trans (hentry i i)
  have key : ∀ C : Matrix ι ι 𝕜, (∀ i j, ‖C i j‖ ≤ ε) → ∀ x : EuclideanSpace 𝕜 ι,
      ‖Matrix.toEuclideanLin C x‖ ≤ (Fintype.card ι : ℝ) * ε * ‖x‖ := fun C hC x ↦ by
    have hrow : ∀ i, ‖Matrix.toEuclideanLin C x i‖ ≤ ε * (√(Fintype.card ι) * ‖x‖) := fun i ↦ by
      have h1 : Matrix.toEuclideanLin C x i = ∑ j, C i j * x j := rfl
      have h2 : ∑ j, ‖x j‖ ≤ √(Fintype.card ι) * ‖x‖ := by
        rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul (Nat.cast_nonneg _)]
        refine Real.le_sqrt_of_sq_le ?_
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j ↦ ‖x j‖)
      calc ‖Matrix.toEuclideanLin C x i‖ ≤ ∑ j, ‖C i j * x j‖ := h1 ▸ norm_sum_le _ _
        _ ≤ ∑ j, ε * ‖x j‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC i j) (norm_nonneg _)
        _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h2 hε
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖Matrix.toEuclideanLin C x i‖ ^ 2
        ≤ ∑ _i : ι, (ε * (√(Fintype.card ι) * ‖x‖)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
      _ = ((Fintype.card ι : ℝ) * ε * ‖x‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _)]
          ring
  have hA' := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hB' := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have h1 := eigenvalues_sub_le hA' hB' finrank_euclideanSpace (fun x ↦ by
    rw [← map_sub]; exact key (A - B) hentry x) k
  have h2 := eigenvalues_sub_le hB' hA' finrank_euclideanSpace (fun x ↦ by
    rw [← map_sub]
    exact key (B - A) (fun i j ↦ by rw [Matrix.sub_apply, norm_sub_rev]; exact hentry i j) x) k
  exact abs_sub_le_iff.2 ⟨h1, h2⟩

end Weyl

namespace TauCeti.Probability

variable {k s x : ℝ}

/-! ### The chi distribution -/

/-- The chi-squared law with `k` degrees of freedom: the gamma law of shape `k / 2` and rate
`1 / 2` for `0 < k`, the point mass at the origin for `k = 0`, and the zero measure for `k < 0`. -/
def chiSquaredMeasure (k : ℝ) : Measure ℝ :=
  if k = 0 then Measure.dirac 0 else if 0 < k then gammaMeasure (k / 2) (1 / 2) else 0

/-- The chi law of degree `k` and scale `s`: the image of the chi-squared law by `s * √·`
when `s > 0`, and zero otherwise. Degree zero gives a Dirac law for positive scale. -/
def chiMeasure (k s : ℝ) : Measure ℝ :=
  if 0 < s then (chiSquaredMeasure k).map (fun x ↦ s * √x) else 0

/-- Nonnegative degrees and positive scale give a probability measure. -/
theorem isProbabilityMeasure_chiMeasure (hk : 0 ≤ k) (hs : 0 < s) :
    IsProbabilityMeasure (chiMeasure k s) := by
  have : IsProbabilityMeasure (chiSquaredMeasure k) := by
    rcases hk.eq_or_lt with rfl | hk
    · rw [chiSquaredMeasure, if_pos rfl]; infer_instance
    · rw [chiSquaredMeasure, if_neg hk.ne', if_pos hk]
      exact isProbabilityMeasure_gammaMeasure (by positivity) (by positivity)
  rw [chiMeasure, if_pos hs]
  exact Measure.isProbabilityMeasure_map (by fun_prop)

/-- The real chi density, written in standardized coordinates. It vanishes outside the positive
half-line, at degree zero, and at invalid parameters. -/
def chiPDFReal (k s x : ℝ) : ℝ :=
  if 0 < k ∧ 0 < s ∧ 0 < x then
    (2 : ℝ) ^ (1 - k / 2) / Real.Gamma (k / 2) *
      (x / s) ^ (k - 1) * exp (-(x / s) ^ 2 / 2) / s
  else 0

/-- The extended nonnegative chi density. Degree zero is singular and has no density identity. -/
def chiPDF (k s x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (chiPDFReal k s x)

/-- The extended chi density is obtained by applying `ENNReal.ofReal` to the real density. -/
theorem chiPDF_eq_ofReal (k s x : ℝ) : chiPDF k s x = ENNReal.ofReal (chiPDFReal k s x) := by
  rw [chiPDF]

/-- The chi density on the positive half-line at positive parameters. -/
@[simp]
theorem chiPDFReal_of_pos (hk : 0 < k) (hs : 0 < s) (hx : 0 < x) :
    chiPDFReal k s x = (2 : ℝ) ^ (1 - k / 2) / Real.Gamma (k / 2) *
      (x / s) ^ (k - 1) * exp (-(x / s) ^ 2 / 2) / s := if_pos ⟨hk, hs, hx⟩

/-- The extended chi density vanishes on the nonpositive half-line. -/
@[simp]
theorem chiPDF_of_nonpos (hx : x ≤ 0) : chiPDF k s x = 0 := by
  rw [chiPDF, chiPDFReal, if_neg fun h ↦ h.2.2.not_ge hx, ENNReal.ofReal_zero]

/-- The real chi density is nonnegative for every parameter value. -/
theorem chiPDFReal_nonneg (k s x : ℝ) : 0 ≤ chiPDFReal k s x := by
  rw [chiPDFReal]
  split_ifs with h
  · obtain ⟨hk, hs, hx⟩ := h
    have := Real.Gamma_pos_of_pos (half_pos hk)
    positivity
  · exact le_rfl

/-- The chi density is measurable in its coordinate. -/
@[fun_prop]
theorem measurable_chiPDF (k s : ℝ) : Measurable (chiPDF k s) := by
  unfold chiPDF chiPDFReal
  refine ENNReal.measurable_ofReal.comp (Measurable.ite ?_ (by fun_prop) measurable_const)
  simp only [← and_assoc]
  exact (MeasurableSet.const _).inter measurableSet_Ioi

/-- At positive degrees the chi law of scale `1` has its named Lebesgue density. -/
theorem chiMeasure_eq_withDensity (hk : 0 < k) :
    chiMeasure k 1 = volume.withDensity (chiPDF k 1) := by
  have hmeas : Measurable fun x : ℝ ↦ 1 * √x := by fun_prop
  ext A hA
  rw [chiMeasure, if_pos one_pos, chiSquaredMeasure, if_neg hk.ne', if_pos hk,
    Measure.map_apply hmeas hA, gammaMeasure, withDensity_apply _ (hmeas hA), withDensity_apply _ hA]
  set G : ℝ → ℝ≥0∞ := ((fun x : ℝ ↦ 1 * √x) ⁻¹' A).indicator (gammaPDF (k / 2) (1 / 2))
  have hsq : (fun t : ℝ ↦ t ^ 2) '' Ioi 0 = Ioi 0 := by
    ext x
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ pow_pos (mem_Ioi.1 ht) 2, fun hx ↦ ⟨√x, Real.sqrt_pos.2 hx, ?_⟩⟩
    exact Real.sq_sqrt (le_of_lt hx)
  have h1 : ∫⁻ x, G x = ∫⁻ x in Ioi 0, G x := by
    have h0 : ∫⁻ x in (Ioi 0)ᶜ, G x = 0 := by
      rw [compl_Ioi, setLIntegral_congr Iio_ae_eq_Iic.symm]
      refine setLIntegral_eq_zero measurableSet_Iio fun x hx ↦ ?_
      by_cases h : x ∈ (fun x : ℝ ↦ 1 * √x) ⁻¹' A
      · exact (indicator_of_mem h _).trans (gammaPDF_of_neg (mem_Iio.1 hx))
      · exact indicator_of_notMem h _
    rw [← lintegral_add_compl G measurableSet_Ioi, h0, add_zero]
  rw [← lintegral_indicator (hmeas hA), h1, ← hsq, lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioi (fun t _ ↦ (by simpa using hasDerivAt_pow 2 t :
      HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * t) t).hasDerivWithinAt)
    (fun a ha b hb h ↦ (pow_left_inj₀ (le_of_lt ha) (le_of_lt hb) two_ne_zero).1 h),
    ← lintegral_indicator hA, ← lintegral_add_compl (A.indicator _) (measurableSet_Ioi (a := (0 : ℝ))),
    setLIntegral_eq_zero (s := (Ioi (0 : ℝ))ᶜ) measurableSet_Ioi.compl, add_zero]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht : 0 < t := ht
    have hiff : t ^ 2 ∈ (fun x : ℝ ↦ 1 * √x) ⁻¹' A ↔ t ∈ A := by
      simp [Real.sqrt_sq ht.le]
    by_cases htA : t ∈ A
    · simp only [G]
      rw [indicator_of_mem (hiff.2 htA), indicator_of_mem htA, gammaPDF_of_nonneg (sq_nonneg t),
        ← ENNReal.ofReal_mul (abs_nonneg _), chiPDF, chiPDFReal_of_pos hk one_pos ht,
        abs_of_pos (by positivity)]
      congr 1
      have e1 : (t ^ 2) ^ (k / 2 - 1) = t ^ (k - 1) / t := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_sub_one ht.ne']
        congr 1; push_cast; ring
      have e2 : (2 : ℝ) ^ (1 - k / 2) = 2 * (1 / 2) ^ (k / 2) := by
        rw [Real.rpow_sub two_pos, Real.rpow_one, Real.div_rpow zero_le_one two_pos.le,
          Real.one_rpow]
        ring
      have e3 : -(1 / 2 * t ^ 2) = -(t / 1) ^ 2 / 2 := by ring
      rw [e1, e2, e3, div_one, div_one]
      field_simp
    · simp only [G]
      rw [indicator_of_notMem fun h ↦ htA (hiff.1 h), indicator_of_notMem htA, mul_zero]
  · intro x hx
    by_cases h : x ∈ A
    · exact (indicator_of_mem h _).trans (chiPDF_of_nonpos (not_lt.1 hx))
    · exact indicator_of_notMem h _

/-! ### The norm of a Gaussian vector -/

private theorem lintegral_pi_prod_fin : ∀ {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
    ∫⁻ v : Fin n → ℝ, ∏ i, f i (v i) = ∏ i, ∫⁻ x, f i x
  | 0, f, _ => by simp [volume_pi]
  | n + 1, f, hf => by
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hm : Measurable fun p : ℝ × (Fin n → ℝ) ↦ f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) :=
      ((hf 0).comp measurable_fst).mul (Finset.measurable_fun_prod _ fun j _ ↦
        (hf j.succ).comp ((measurable_pi_apply j).comp measurable_snd))
    have h : ∫⁻ v : Fin (n + 1) → ℝ, ∏ i, f i (v i) =
        ∫⁻ p : ℝ × (Fin n → ℝ), f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) ∂(volume.prod volume) := by
      rw [← Measure.volume_eq_prod, ← hmp.lintegral_comp hm]
      refine lintegral_congr fun v ↦ ?_
      rw [Fin.prod_univ_succ]
      rfl
    have hm' : Measurable fun v : Fin n → ℝ ↦ ∏ j : Fin n, f j.succ (v j) :=
      Finset.measurable_fun_prod _ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
    rw [h, lintegral_prod_mul (hf 0).aemeasurable hm'.aemeasurable,
      lintegral_pi_prod_fin (fun j ↦ f j.succ) fun j ↦ hf j.succ, Fin.prod_univ_succ]

private theorem pi_gaussian (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) =
      volume.withDensity fun v : Fin n → ℝ ↦ ∏ i, gaussianPDF 0 1 (v i) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ v : Fin n → ℝ, (univ.pi s).indicator (fun v ↦ ∏ i, gaussianPDF 0 1 (v i)) v =
      ∏ i, (s i).indicator (gaussianPDF 0 1) (v i) := fun v ↦ by
    by_cases hv : v ∈ univ.pi s
    · rw [indicator_of_mem hv]
      exact Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hv i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hv]
      simp only [mem_univ_pi, not_forall] at hv
      obtain ⟨i, hi⟩ := hv
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp only [hind]
  rw [lintegral_pi_prod_fin _ fun i ↦ (measurable_gaussianPDF 0 1).indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ (hs i),
    lintegral_indicator (hs i)]

/-- The norm of a Gaussian vector has a density proportional to the chi density. -/
private theorem exists_real_norm {n : ℕ} (hn : 0 < n) : ∃ K : ℝ, ∀ A : Set ℝ, MeasurableSet A →
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | ‖x‖ ∈ A} = K * (chiMeasure n 1).real A := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  set c : ℝ := (√(2 * π))⁻¹ ^ n
  set C : ℝ := (2 : ℝ) ^ (1 - (n : ℝ) / 2) / Real.Gamma (n / 2)
  have hC : 0 < C := div_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))
  refine ⟨n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * c / C, fun A hA ↦ ?_⟩
  have hB : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ∈ A} := measurable_norm hA
  -- the density of the Gaussian vector
  have hdens : ∀ v : Fin n → ℝ, ∏ i, gaussianPDF 0 1 (v i) =
      ENNReal.ofReal (c * exp (-‖WithLp.toLp 2 v‖ ^ 2 / 2)) := fun v ↦ by
    simp only [gaussianPDF, gaussianPDFReal]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
      EuclideanSpace.real_norm_sq_eq]
    have h : ∑ i, -(v i - 0) ^ 2 / 2 = -(∑ i, v i ^ 2) / 2 := by
      simp [Finset.sum_div, neg_div]
    simp only [NNReal.coe_one, mul_one, h, c]
  have hm : Measurable (A.indicator fun r : ℝ ↦ c * exp (-r ^ 2 / 2)) :=
    Measurable.indicator (by fun_prop) hA
  have hm1 : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (A.indicator (fun r ↦ c * exp (-r ^ 2 / 2)) ‖x‖) :=
    ENNReal.measurable_ofReal.comp (hm.comp measurable_norm)
  have h1 : stdGaussian (EuclideanSpace ℝ (Fin n)) {x | ‖x‖ ∈ A} =
      ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (A.indicator (fun r ↦ c * exp (-r ^ 2 / 2)) ‖x‖) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) hB, pi_gaussian,
      withDensity_apply _ (hB.preimage (by fun_prop)), ← lintegral_indicator
        (hB.preimage (by fun_prop)),
      ← (PiLp.volume_preserving_toLp (Fin n)).lintegral_comp hm1]
    refine lintegral_congr fun v ↦ ?_
    by_cases hv : ‖WithLp.toLp 2 v‖ ∈ A
    · rw [indicator_of_mem (show v ∈ WithLp.toLp 2 ⁻¹' {x | ‖x‖ ∈ A} from hv), hdens]
      simp only [indicator_of_mem hv]
    · rw [indicator_of_notMem (show v ∉ WithLp.toLp 2 ⁻¹' {x | ‖x‖ ∈ A} from hv)]
      simp only [indicator_of_notMem hv, ENNReal.ofReal_zero]
  have hnn : ∀ r : ℝ, 0 ≤ A.indicator (fun r ↦ c * exp (-r ^ 2 / 2)) r := fun r ↦
    indicator_nonneg (fun _ _ ↦ by positivity) r
  have h2 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | ‖x‖ ∈ A} =
      ∫ x : EuclideanSpace ℝ (Fin n), A.indicator (fun r ↦ c * exp (-r ^ 2 / 2)) ‖x‖ := by
    rw [measureReal_def, h1, integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ hnn _)
      (hm.comp measurable_norm).aestronglyMeasurable]
  have h3 : (chiMeasure n 1).real A =
      ∫ r in Ioi (0 : ℝ), A.indicator (fun r ↦ C * r ^ (n - 1) * exp (-r ^ 2 / 2)) r := by
    have hm' : Measurable (A.indicator fun r : ℝ ↦ C * r ^ (n - 1) * exp (-r ^ 2 / 2)) :=
      Measurable.indicator (by fun_prop) hA
    have hnn' : ∀ r ∈ Ioi (0 : ℝ),
        0 ≤ A.indicator (fun r ↦ C * r ^ (n - 1) * exp (-r ^ 2 / 2)) r := fun r hr ↦ by
      have hr : 0 < r := hr
      by_cases h : r ∈ A
      · rw [indicator_of_mem h]; positivity
      · rw [indicator_of_notMem h]
    rw [measureReal_def, chiMeasure_eq_withDensity hn', withDensity_apply _ hA,
      integral_eq_lintegral_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hnn')) hm'.aestronglyMeasurable,
      ← lintegral_indicator hA, ← lintegral_indicator measurableSet_Ioi]
    congr 1
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : 0 < r
    · rw [indicator_of_mem (mem_Ioi.2 hr)]
      by_cases h : r ∈ A
      · have e : r ^ ((n : ℝ) - 1) = r ^ (n - 1) := by
          rw [← Nat.cast_pred hn, Real.rpow_natCast]
        rw [indicator_of_mem h, indicator_of_mem h, chiPDF, chiPDFReal_of_pos hn' one_pos hr,
          div_one, div_one, e]
      · rw [indicator_of_notMem h, indicator_of_notMem h, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]
      by_cases h : r ∈ A
      · rw [indicator_of_mem h, chiPDF_of_nonpos (not_lt.1 hr)]
      · rw [indicator_of_notMem h]
  rw [h2, integral_fun_norm_addHaar volume, h3, finrank_euclideanSpace_fin, nsmul_eq_mul,
    smul_eq_mul, mul_div_assoc, mul_assoc, ← mul_assoc _ (c / C)]
  have e : ∀ r : ℝ, r ^ (n - 1) • A.indicator (fun r ↦ c * exp (-r ^ 2 / 2)) r =
      c / C * A.indicator (fun r ↦ C * r ^ (n - 1) * exp (-r ^ 2 / 2)) r := fun r ↦ by
    by_cases h : r ∈ A
    · rw [indicator_of_mem h, indicator_of_mem h, smul_eq_mul]; field_simp
    · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
  simp only [e]
  rw [integral_const_mul]
  ring

/-- The radius of a standard Gaussian vector has the unit-scale chi law, including in
dimension zero. -/
@[simp]
theorem stdGaussian_map_norm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).map (fun x ↦ ‖x‖) = chiMeasure (Module.finrank ℝ E) 1 := by
  have key : ∀ n : ℕ, (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x ↦ ‖x‖) =
      chiMeasure n 1 := fun n ↦ by
    have hp := isProbabilityMeasure_chiMeasure (Nat.cast_nonneg (α := ℝ) n) one_pos
    have hq : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin n))).map fun x ↦ ‖x‖) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h : (fun x : EuclideanSpace ℝ (Fin 0) ↦ ‖x‖) = fun _ ↦ 0 :=
        funext fun x ↦ by rw [Subsingleton.elim x 0, norm_zero]
      rw [h, Measure.map_const, measure_univ, one_smul, chiMeasure, if_pos one_pos,
        chiSquaredMeasure, if_pos Nat.cast_zero,
        Measure.map_dirac' (by fun_prop : Measurable fun x : ℝ ↦ 1 * √x)]
      simp
    · obtain ⟨K, hK⟩ := exists_real_norm hn
      have hK1 : K = 1 := by
        have h := hK univ MeasurableSet.univ
        simpa using h.symm
      ext A hA
      have h := hK A hA
      rw [hK1, one_mul, measureReal_def, measureReal_def] at h
      rw [Measure.map_apply (by fun_prop) hA]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h
  let e := (stdOrthonormalBasis ℝ E).repr
  have h : stdGaussian E = (stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).map
      e.symm := (stdGaussian_map e.symm).symm
  rw [h, Measure.map_map (by fun_prop) (by fun_prop), ← key]
  congr 1
  funext x
  exact e.symm.norm_map x

end TauCeti.Probability

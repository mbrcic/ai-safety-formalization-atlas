module

public import AISafetyAtlas.SingularLearning.EigenvalueLaw
import PaperLib.Probability.RandomMatrixUniversality.BBP.TridiagonalJacobian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The eigenvalue law of the real Wishart ensemble, proved

* `lintegral_eigenvalues_gram` -- the law for every measurable symmetric test function, which is
  Proposition 8.11 of the MAIS issue #3 candidate as printed.
* `eigenvalueLaw` -- `EigenvalueLawStatement`, the case that the residual-germ computation uses.

The proof is a change of units. The vendored files in
`PaperLib/Probability/RandomMatrixUniversality/BBP` prove the law for a matrix with independent
standard Gaussian entries: Householder reflections bring it to bidiagonal form
(`map_eigenvalues₀_stdRealMatrixMeasure`), and the Jacobian of the tridiagonal map gives the density
of the eigenvalues (`lintegral_bidiagChiMeasure_symm`). There the Gaussian weight is
`exp (-‖X‖² / 2)`; here it is `exp (-‖X‖²)`. The substitutions `X = Y / √2` for the matrix and
`s = x / 2` for the eigenvalues turn one into the other and change only the constant.
-/

open MeasureTheory Matrix ProbabilityTheory Set
open scoped ComplexOrder ENNReal Pointwise

namespace AISafetyAtlas.SingularLearning

/-! ### The Gaussian measure as a density -/

private theorem lintegral_pi_prod {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)] :
    ∀ {n : ℕ} (f : Fin n → E → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ v : Fin n → E, ∏ i, f i (v i) = ∏ i, ∫⁻ x, f i x
  | 0, f, _ => by simp [volume_pi]
  | n + 1, f, hf => by
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E) 0
    have hm' : Measurable fun v : Fin n → E => ∏ j : Fin n, f j.succ (v j) :=
      Finset.measurable_fun_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    have hm : Measurable fun p : E × (Fin n → E) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) :=
      ((hf 0).comp measurable_fst).mul (hm'.comp measurable_snd)
    have h : ∫⁻ v : Fin (n + 1) → E, ∏ i, f i (v i) =
        ∫⁻ p : E × (Fin n → E), f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) ∂(volume.prod volume) := by
      rw [← Measure.volume_eq_prod, ← hmp.lintegral_comp hm]
      refine lintegral_congr fun v => ?_
      rw [Fin.prod_univ_succ]
      rfl
    rw [h, lintegral_prod_mul (hf 0).aemeasurable hm'.aemeasurable,
      lintegral_pi_prod (fun j => f j.succ) fun j => hf j.succ, Fin.prod_univ_succ]

private theorem pi_withDensity {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)]
    {n : ℕ} {f : E → ℝ≥0∞} (hf : Measurable f) [SigmaFinite (volume.withDensity f)] :
    Measure.pi (fun _ : Fin n => (volume : Measure E).withDensity f) =
      volume.withDensity fun v : Fin n → E => ∏ i, f (v i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ v : Fin n → E, (univ.pi s).indicator (fun v => ∏ i, f (v i)) v =
      ∏ i, (s i).indicator f (v i) := fun v => by
    by_cases hv : v ∈ univ.pi s
    · rw [indicator_of_mem hv]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hv i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hv]
      simp only [mem_univ_pi, not_forall] at hv
      obtain ⟨i, hi⟩ := hv
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp only [hind]
  rw [lintegral_pi_prod _ fun i => hf.indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]

private theorem stdRealMatrixMeasure_eq (k d : ℕ) : stdRealMatrixMeasure k d =
    (volume : Measure (Fin k → Fin d → ℝ)).withDensity
      fun X => ∏ i, ∏ j, gaussianPDF 0 1 (X i j) := by
  have h1 : gaussianReal 0 1 = (volume : Measure ℝ).withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero _ one_ne_zero
  have : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := h1 ▸ inferInstance
  have h2 : stdRealVecMeasure d = (volume : Measure (Fin d → ℝ)).withDensity
      fun v => ∏ j, gaussianPDF 0 1 (v j) := by
    rw [stdRealVecMeasure_def, h1]
    exact pi_withDensity (measurable_gaussianPDF 0 1)
  have : SigmaFinite ((volume : Measure (Fin d → ℝ)).withDensity
      fun v => ∏ j, gaussianPDF 0 1 (v j)) := h2 ▸ inferInstance
  rw [stdRealMatrixMeasure_def, h2]
  exact pi_withDensity (Finset.measurable_fun_prod _ fun j _ =>
    (measurable_gaussianPDF 0 1).comp (measurable_pi_apply j))

/-- Rescaling the variable of a Lebesgue integral. -/
private theorem lintegral_comp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {n : ℕ} {r : ℝ} (hr : 0 < r) {f : E → ℝ≥0∞}
    (hf : Measurable f) (hn : Module.finrank ℝ E = n) :
    ENNReal.ofReal (r ^ n) * ∫⁻ x, f (r • x) = ∫⁻ x, f x := by
  rw [← lintegral_map hf (measurable_const_smul r), Measure.map_addHaar_smul _ hr.ne', hn,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- An integral against the standard Gaussian matrix, as an integral with the weight of print. -/
private theorem lintegral_stdRealMatrixMeasure (k d : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ f : (Fin k → Fin d → ℝ) → ℝ≥0∞, Measurable f → ∫⁻ Y, f Y ∂(stdRealMatrixMeasure k d) =
      ENNReal.ofReal c * ∫⁻ X : Fin k → Fin d → ℝ,
        ENNReal.ofReal (Real.exp (-∑ i, ∑ j, X i j ^ 2)) * f (√2 • X) := by
  set a : ℝ := ((√(2 * Real.pi))⁻¹ ^ d) ^ k
  have ha : 0 < a := by positivity
  set n := Module.finrank ℝ (Fin k → Fin d → ℝ)
  refine ⟨a * √2 ^ n, by positivity, fun f hf => ?_⟩
  have hdens : ∀ X : Fin k → Fin d → ℝ, ∏ i, ∏ j, gaussianPDF 0 1 (X i j) =
      ENNReal.ofReal (a * Real.exp (-(∑ i, ∑ j, X i j ^ 2) / 2)) := fun X => by
    simp only [gaussianPDF, gaussianPDFReal]
    have h1 : ∀ i, ∏ j, ENNReal.ofReal ((√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ *
        Real.exp (-(X i j - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)))) =
        ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ d * Real.exp (-(∑ j, X i j ^ 2) / 2)) := fun i => by
      rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
      simp only [NNReal.coe_one, mul_one, sub_zero, neg_div, Finset.sum_neg_distrib,
        Finset.sum_div]
    simp only [h1]
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
    simp only [neg_div, Finset.sum_neg_distrib, Finset.sum_div, a]
  have hm : Measurable fun X : Fin k → Fin d → ℝ =>
      ENNReal.ofReal (a * Real.exp (-(∑ i, ∑ j, X i j ^ 2) / 2)) := by fun_prop
  have hw : Measurable fun Y : Fin k → Fin d → ℝ =>
      ENNReal.ofReal (Real.exp (-(∑ i, ∑ j, Y i j ^ 2) / 2)) * f Y :=
    Measurable.mul (by fun_prop) hf
  have h1 : ∫⁻ Y, f Y ∂(stdRealMatrixMeasure k d) = ENNReal.ofReal a *
      ∫⁻ Y : Fin k → Fin d → ℝ, ENNReal.ofReal (Real.exp (-(∑ i, ∑ j, Y i j ^ 2) / 2)) * f Y := by
    rw [stdRealMatrixMeasure_eq, ← lintegral_const_mul _ hw]
    simp only [hdens]
    refine (lintegral_withDensity_eq_lintegral_mul volume hm hf).trans
      (lintegral_congr fun Y => ?_)
    rw [Pi.mul_apply, ENNReal.ofReal_mul ha.le, mul_assoc]
  have h2 := lintegral_comp_smul (n := n) (r := √2) (by positivity) hw rfl
  have h3 : ∀ X : Fin k → Fin d → ℝ, -(∑ i, ∑ j, (√2 • X) i j ^ 2) / 2 = -∑ i, ∑ j, X i j ^ 2 :=
    fun X => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt zero_le_two, ← Finset.mul_sum]
      ring
  simp only [h3] at h2
  rw [h1, ENNReal.ofReal_mul ha.le, mul_assoc, h2]

/-! ### The eigenvalues -/

/-- Eigenvalues in decreasing order are determined by the roots of the characteristic
polynomial. -/
private theorem eigenvalues₀_eq_of_roots {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜'] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} {B : Matrix (Fin n) (Fin n) 𝕜'} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h : A.charpoly.roots.map RCLike.re = B.charpoly.roots.map RCLike.re) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  rw [← List.ofFn_inj, ← hA.sort_roots_charpoly_eq_eigenvalues₀,
    ← hB.sort_roots_charpoly_eq_eigenvalues₀, h]

/-- The eigenvalues of the real Gram matrix `X Xᵀ` are half those that the vendored files give for
`√2 X`, up to the order in which they are listed. -/
private theorem exists_perm_eigenvalues {k d : ℕ} (X : Matrix (Fin k) (Fin d) ℝ) :
    ∃ σ : Equiv.Perm (Fin k), (isHermitian_gram X).eigenvalues =
      ((2 : ℝ)⁻¹ • fun i : Fin k => (Matrix.isHermitian_mul_conjTranspose_self
        ((√2 • X).map Complex.ofReal)).eigenvalues₀
          ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩) ∘ σ := by
  set H := Matrix.isHermitian_mul_conjTranspose_self ((√2 • X).map Complex.ofReal)
  have hG := isHermitian_gram X
  have h2 : (2 : ℝ) • (X * Xᵀ) = (√2 • X) * (√2 • X)ᵀ := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt zero_le_two]
  have hG2 : ((2 : ℝ) • (X * Xᵀ)).IsHermitian := h2 ▸ isHermitian_gram (√2 • X)
  -- from complex entries to real ones
  have hmap : (√2 • X).map Complex.ofReal * ((√2 • X).map Complex.ofReal)ᴴ =
      ((2 : ℝ) • (X * Xᵀ)).map Complex.ofRealHom := by
    rw [h2]
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun x _ => by simp
  have hC : H.eigenvalues₀ = hG2.eigenvalues₀ := by
    refine eigenvalues₀_eq_of_roots H hG2 ?_
    rw [hmap, Matrix.charpoly_map, (hG2.splits_charpoly).roots_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => rfl
  -- the factor `2`
  have hroots : ((2 : ℝ) • (X * Xᵀ)).charpoly.roots =
      Finset.univ.val.map fun i => 2 * hG.eigenvalues i := by
    have h : ((2 : ℝ) • (X * Xᵀ)).charpoly =
        ∏ i, (Polynomial.X - Polynomial.C (2 * hG.eigenvalues i)) := by
      conv_lhs => rw [hG.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Matrix.smul_mul,
        ← Matrix.mul_smul, Matrix.charpoly_mul_comm, ← mul_assoc]
      simp [Matrix.charpoly_diagonal, ← Matrix.diagonal_smul]
    rw [h, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ =>
      Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hR : hG2.eigenvalues₀ = fun i => 2 * hG.eigenvalues₀ i := by
    rw [← List.ofFn_inj, ← hG2.sort_roots_charpoly_eq_eigenvalues₀, hroots]
    have e : (Finset.univ.val.map fun i => 2 * hG.eigenvalues i).map (RCLike.re : ℝ → ℝ) =
        (List.ofFn fun i => 2 * hG.eigenvalues₀ i : Multiset ℝ) := by
      rw [Multiset.map_map, ← Fin.univ_val_map]
      have h3 := hG.roots_charpoly_eq_eigenvalues.symm.trans hG.roots_charpoly_eq_eigenvalues₀
      have h4 := congrArg (Multiset.map fun x : ℝ => 2 * x) h3
      simpa [Multiset.map_map, Function.comp_def] using h4
    rw [e]
    refine List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (Multiset.pairwise_sort _ _) ?_ ?_
    · rw [List.pairwise_ofFn]
      exact fun i j hij => mul_le_mul_of_nonneg_left (hG.eigenvalues₀_antitone hij.le) zero_le_two
    · exact Multiset.coe_eq_coe.1 (Multiset.sort_eq _ _)
  refine ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans
    (finCongr (Fintype.card_fin k)), funext fun i => ?_⟩
  simp only [hC, hR, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  rw [inv_mul_cancel_left₀ two_ne_zero]
  rfl

/-! ### The weight -/

private theorem laguerre_two_smul (m d : ℕ) : ∃ K : ℝ, 0 < K ∧
    ∀ s ∈ Set.univ.pi fun _ : Fin (m + 1) => Set.Ioi (0 : ℝ),
      laguerreBetaWeight 1 d ((2 : ℝ) • s) = K * (Real.exp (-∑ i, s i) *
        (∏ i, s i ^ (((d : ℝ) - 1) / 2)) * chamberAbsVandermonde s) := by
  refine ⟨(∏ _i : Fin (m + 1), (2 : ℝ) ^ (((d : ℝ) - 1) / 2)) *
    ∏ j : Fin (m + 1), ∏ _i ∈ Finset.Iio j, (2 : ℝ), by positivity, fun s hs => ?_⟩
  have hs' : ∀ i, 0 ≤ s i := fun i => (mem_Ioi.1 (hs i (mem_univ i))).le
  have h1 : (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, |(2 : ℝ) * s j - 2 * s i|) =
      (∏ j : Fin (m + 1), ∏ _i ∈ Finset.Iio j, (2 : ℝ)) * chamberAbsVandermonde s := by
    rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun j => Finset.Iio j) (by simp),
      chamberAbsVandermonde, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_sub, abs_mul, abs_two]
  have h2 : ∀ i, ((2 : ℝ) * s i) ^ (((d : ℝ) - 1) / 2) * Real.exp (-(2 * s i) / 2) =
      (2 : ℝ) ^ (((d : ℝ) - 1) / 2) * (s i ^ (((d : ℝ) - 1) / 2) * Real.exp (-s i)) := fun i => by
    rw [Real.mul_rpow zero_le_two (hs' i), show -(2 * s i) / 2 = -s i by ring, mul_assoc]
  rw [laguerreBetaWeight_one, laguerreLOEWeight_def]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h1, Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← Real.exp_sum, Finset.sum_neg_distrib]
  ring

private theorem posOrthant_eq (n : ℕ) :
    posOrthant n = Set.univ.pi fun _ : Fin n => Set.Ioi (0 : ℝ) := by
  ext x; simp

private theorem two_smul_orthant (n : ℕ) : (2 : ℝ) • (Set.univ.pi fun _ : Fin n => Set.Ioi (0 : ℝ)) =
    Set.univ.pi fun _ : Fin n => Set.Ioi (0 : ℝ) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ two_ne_zero]
  simp

/-! ### The law -/

/-- **The eigenvalue law of the real Wishart ensemble, for every test function.** For `k ≤ d` there
is one constant `Z > 0` such that, for every measurable `g ≥ 0` that does not depend on the order of
its arguments,
`∫ e^{-‖X‖²} g(eigenvalues of X Xᵀ) dX = Z ∫ e^{-∑ s} ∏ s^α ∏ |sᵢ - sⱼ| g(s) ds` over the positive
orthant, with `α = (d - k - 1) / 2`. This is Proposition 8.11 of the candidate as printed. Both sides
may be infinite. -/
public theorem lintegral_eigenvalues_gram {k D : ℕ} (hk : 0 < k) (hkD : k ≤ D) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ g : (Fin k → ℝ) → ℝ≥0∞, Measurable g →
      (∀ (σ : Equiv.Perm (Fin k)) (s : Fin k → ℝ), g (s ∘ σ) = g s) →
        ∫⁻ X : Fin k → Fin D → ℝ, ENNReal.ofReal (Real.exp (-∑ i, ∑ j, X i j ^ 2)) *
            g (isHermitian_gram (Matrix.of X)).eigenvalues =
          ENNReal.ofReal Z * ∫⁻ s in Set.univ.pi fun _ : Fin k => Set.Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-∑ i, s i) * (∏ i, s i ^ (((D : ℝ) - k - 1) / 2)) *
              chamberAbsVandermonde s) * g s := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, D = d + (m + 1) := ⟨D - (m + 1), by omega⟩
  obtain ⟨c, hc, hgauss⟩ := lintegral_stdRealMatrixMeasure (m + 1) (d + (m + 1))
  obtain ⟨K, hK, hweight⟩ := laguerre_two_smul m d
  set O : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun _ => Set.Ioi (0 : ℝ) with hO
  have hOm : MeasurableSet O := MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  set ZL := ∫⁻ x in posOrthant (m + 1), ENNReal.ofReal (laguerreBetaWeight 1 d x) with hZL
  obtain ⟨hZ0, hZt, -⟩ := lintegral_bidiagChiMeasure_symm (β := 1) le_rfl m d
    (φ := fun _ => 0) measurable_const fun _ _ => rfl
  have hZ : 0 < ZL.toReal := ENNReal.toReal_pos hZ0.ne' hZt
  set n := Module.finrank ℝ (Fin (m + 1) → ℝ)
  refine ⟨c⁻¹ * (ZL.toReal⁻¹ * (2 ^ n * K)), by positivity, fun g hg hgs => ?_⟩
  -- the test function in the units of the vendored law
  set φ : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun x => g ((2 : ℝ)⁻¹ • x) with hφ
  have hφm : Measurable φ := hg.comp (measurable_const_smul _)
  obtain ⟨-, -, hlaw⟩ := lintegral_bidiagChiMeasure_symm (β := 1) le_rfl m d hφm
    fun σ x => hgs σ ((2 : ℝ)⁻¹ • x)
  set r : (Fin (Fintype.card (Fin (m + 1))) → ℝ) → Fin (m + 1) → ℝ :=
    fun e i => e ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩
  have hr : Measurable r := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hF : Measurable fun e => φ (r e) := hφm.comp hr
  have hm1 : Measurable fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) =>
      (isHermitian_bidiagGram p.1 p.2).eigenvalues₀ :=
    (continuous_eigenvalues₀_of_continuous continuous_bidiagGram
      fun p => isHermitian_bidiagGram p.1 p.2).measurable
  have hm2 : Measurable fun X : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) ℝ =>
      (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀ := by
    have hcont : Continuous fun X : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) ℝ =>
        X.map Complex.ofReal := continuous_id.matrix_map Complex.continuous_ofReal
    have : OpensMeasurableSpace (Matrix (Fin (m + 1)) (Fin (d + (m + 1))) ℝ) :=
      inferInstanceAs (OpensMeasurableSpace (Fin (m + 1) → Fin (d + (m + 1)) → ℝ))
    exact (continuous_eigenvalues₀_of_continuous (hcont.matrix_mul hcont.matrix_conjTranspose)
      fun X => Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).measurable
  have h1 : ∫⁻ X, φ (r (Matrix.isHermitian_mul_conjTranspose_self
        (X.map Complex.ofReal)).eigenvalues₀) ∂(stdRealMatrixMeasure (m + 1) (d + (m + 1))) =
      (∫⁻ x in O, φ x * ENNReal.ofReal (laguerreBetaWeight 1 d x)) / ZL := by
    rw [← lintegral_map hF hm2, map_eigenvalues₀_stdRealMatrixMeasure, lintegral_map hF hm1]
    rw [posOrthant_eq] at hlaw
    rw [hZL, posOrthant_eq]
    exact hlaw
  -- change units on both sides
  have h2 := hgauss (fun X => φ (r (Matrix.isHermitian_mul_conjTranspose_self
    ((Matrix.of X).map Complex.ofReal)).eigenvalues₀)) (hF.comp hm2)
  have h3 : ∀ X : Fin (m + 1) → Fin (d + (m + 1)) → ℝ,
      φ (r (Matrix.isHermitian_mul_conjTranspose_self
        ((Matrix.of (√2 • X)).map Complex.ofReal)).eigenvalues₀) =
        g (isHermitian_gram (Matrix.of X)).eigenvalues := fun X => by
    obtain ⟨σ, hσ⟩ := exists_perm_eigenvalues (Matrix.of X)
    rw [hσ, hgs]
    rfl
  simp only [h3] at h2
  have h4 : ∫⁻ x in O, φ x * ENNReal.ofReal (laguerreBetaWeight 1 d x) =
      ENNReal.ofReal (2 ^ n * K) * ∫⁻ s in O, ENNReal.ofReal (Real.exp (-∑ i, s i) *
        (∏ i, s i ^ ((((d + (m + 1) : ℕ) : ℝ) - (m + 1 : ℕ) - 1) / 2)) *
          chamberAbsVandermonde s) * g s := by
    have hw : Measurable (O.indicator fun x => φ x * ENNReal.ofReal (laguerreBetaWeight 1 d x)) :=
      (hφm.mul (ENNReal.measurable_ofReal.comp
        (measurable_laguerreBetaWeight 1 d (m + 1)))).indicator hOm
    have h := lintegral_comp_smul (n := n) (r := 2) two_pos hw rfl
    rw [lintegral_indicator hOm] at h
    rw [← h, ENNReal.ofReal_mul (by positivity), mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hOm]
    refine lintegral_congr fun s => ?_
    have hmem : (2 : ℝ) • s ∈ O ↔ s ∈ O := by simp [hO]
    by_cases hs : s ∈ O
    · have hα : (((d + (m + 1) : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) - 1) / 2 = ((d : ℝ) - 1) / 2 := by
        push_cast; ring
      rw [indicator_of_mem (hmem.2 hs), indicator_of_mem hs, hweight s hs, hα,
        ENNReal.ofReal_mul hK.le, ← mul_assoc, mul_comm (φ _)]
      simp only [hφ, inv_smul_smul₀ (two_ne_zero (α := ℝ))]
      ring
    · rw [indicator_of_notMem (mt hmem.1 hs), indicator_of_notMem hs]
  have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have h5 := h2.symm.trans (h1.trans (congrArg (· / ZL) h4))
  rw [← ENNReal.eq_div_iff hc' ENNReal.ofReal_ne_top] at h5
  rw [h5, ENNReal.ofReal_mul (inv_nonneg.2 hc.le), ENNReal.ofReal_mul (inv_nonneg.2 hZ.le),
    ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_inv_of_pos hZ, ENNReal.ofReal_toReal hZt,
    div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- **The eigenvalue law of the real Wishart ensemble.** `EigenvalueLawStatement` holds: it is
`lintegral_eigenvalues_gram` at `g(s) = ∏ᵢ (1 + T sᵢ)^{-ρ}`. -/
public theorem eigenvalueLaw : EigenvalueLawStatement := by
  intro k d hk hkd
  obtain ⟨Z, hZ, hlaw⟩ := lintegral_eigenvalues_gram hk hkd
  refine ⟨Z, hZ, fun ρ hρ T hT => ?_⟩
  have hOm : MeasurableSet (Set.univ.pi fun _ : Fin k => Set.Ioi (0 : ℝ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have h := hlaw (fun s => ENNReal.ofReal (∏ i, (1 + T * s i) ^ (-ρ))) (by fun_prop) fun σ s =>
    congrArg ENNReal.ofReal (Equiv.prod_comp σ fun i => (1 + T * s i) ^ (-ρ))
  have hdet : ∀ X : Fin k → Fin d → ℝ, (1 + T • (Matrix.of X * (Matrix.of X)ᵀ)).det ^ (-ρ) =
      ∏ i, (1 + T * (isHermitian_gram (Matrix.of X)).eigenvalues i) ^ (-ρ) := fun X => by
    rw [det_one_add_smul_eq_prod_eigenvalues (isHermitian_gram (Matrix.of X)),
      Real.finsetProd_rpow _ _ fun i _ => ?_]
    have := (posSemidef_mul_transpose (Matrix.of X)).eigenvalues_nonneg i
    positivity
  have hdet0 : ∀ X : Fin k → Fin d → ℝ,
      0 ≤ (1 + T • (Matrix.of X * (Matrix.of X)ᵀ)).det ^ (-ρ) := fun X => by
    rw [hdet]
    refine Finset.prod_nonneg fun i _ => Real.rpow_nonneg ?_ _
    have := (posSemidef_mul_transpose (Matrix.of X)).eigenvalues_nonneg i
    positivity
  have hdetm : Measurable fun X : Fin k → Fin d → ℝ =>
      (1 + T • (Matrix.of X * (Matrix.of X)ᵀ)).det ^ (-ρ) := by
    refine Measurable.pow_const (Continuous.measurable ?_) _
    exact Continuous.matrix_det (by fun_prop)
  have hw0 : ∀ s ∈ Set.univ.pi fun _ : Fin k => Set.Ioi (0 : ℝ), 0 ≤ Real.exp (-∑ i, s i) *
      (∏ i, s i ^ (((d : ℝ) - k - 1) / 2)) * chamberAbsVandermonde s := fun s hs => by
    have hs' : ∀ i, 0 ≤ s i := fun i => (mem_Ioi.1 (hs i (mem_univ i))).le
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hs' i) _))
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
  have hJ0 : 0 ≤ᵐ[volume.restrict (Set.univ.pi fun _ : Fin k => Set.Ioi (0 : ℝ))]
      chamberPhiT k T (((d : ℝ) - k - 1) / 2) ρ :=
    (ae_restrict_iff' hOm).2 (.of_forall fun s hs => mul_nonneg (hw0 s hs)
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg
        (by have := mem_Ioi.1 (hs i (mem_univ i)); positivity) _))
  have hJm : Measurable (chamberPhiT k T (((d : ℝ) - k - 1) / 2) ρ) := by
    unfold chamberPhiT chamberAbsVandermonde
    fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun X => mul_nonneg (Real.exp_pos _).le (hdet0 X))
      (Measurable.mul (by fun_prop) hdetm).aestronglyMeasurable,
    chamberJFull, integral_eq_lintegral_of_nonneg_ae hJ0 hJm.aestronglyMeasurable]
  simp only [ENNReal.ofReal_mul (Real.exp_pos _).le, hdet]
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal hZ.le]
  congr 2
  refine setLIntegral_congr_fun hOm fun s hs => ?_
  simp only [chamberPhiT]
  rw [ENNReal.ofReal_mul (hw0 s hs)]

/-! ### Consequences -/

/-- **The normalisation is pinned by `T = 0`.** At `T = 0` the determinant factor is `1`, so the
left side is the plain Gaussian normalisation and `Z` is determined by `J(0)`. Since `Z` is only
said to exist, this shows no more than that `J(0)` is finite and positive; `eigenvalueLaw_ratio`
is the consequence that tests the weight. -/
public theorem eigenvalueLaw_normalisation
    {k d : ℕ} (hk : 0 < k) (hkd : k ≤ d) :
    ∃ Z : ℝ, 0 < Z ∧
      ∫ X : Fin k → Fin d → ℝ, Real.exp (-∑ i, ∑ j, X i j ^ 2)
        = Z * chamberJFull k 0 (((d : ℝ) - k - 1) / 2) 0 := by
  obtain ⟨Z, hZ, hlaw⟩ := eigenvalueLaw k d hk hkd
  refine ⟨Z, hZ, ?_⟩
  have h := hlaw 0 le_rfl 0 le_rfl
  rw [← h]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  simp

/-- **`J(0)` is finite and positive**, read off the law: the
Gaussian normalisation on the left is positive and finite, and `Z > 0`. -/
public theorem eigenvalueLaw_chamberJFull_pos
    {k d : ℕ} (hk : 0 < k) (hkd : k ≤ d) :
    0 < chamberJFull k 0 (((d : ℝ) - k - 1) / 2) 0 := by
  obtain ⟨Z, hZ, hnorm⟩ := eigenvalueLaw_normalisation hk hkd
  have hgauss : (0:ℝ) < ∫ X : Fin k → Fin d → ℝ, Real.exp (-∑ i, ∑ j, X i j ^ 2) := by
    have hval := integral_exp_neg_frobenius_mul (p := k) (h := d) (n := 0) 0 le_rfl 0
    simp only [neg_zero, zero_mul, zero_sub, zero_smul, add_zero, Matrix.det_one,
      Real.one_rpow, mul_one] at hval
    rw [hval]
    positivity
  nlinarith [hnorm, hgauss, hZ]

/-- **The `1 × 1` consequence.** At `k = d = 1` the left side is the one-dimensional Gaussian
`√π`, so the law says `Z · J(0) = √π` with the exponent `α = −1/2`.

Here `J(0)` is `Γ(1/2)`, so the constant is `1`. The statement only says that a constant exists, so it
does not by itself tell this exponent from another. -/
public theorem eigenvalueLaw_one_one :
    ∃ Z : ℝ, 0 < Z ∧ Z * chamberJFull 1 0 (-(1/2)) 0 = Real.sqrt Real.pi := by
  obtain ⟨Z, hZ, hnorm⟩ := eigenvalueLaw_normalisation (k := 1) (d := 1) one_pos le_rfl
  refine ⟨Z, hZ, ?_⟩
  have hα : (((1 : ℕ) : ℝ) - (1 : ℕ) - 1) / 2 = -(1/2) := by norm_num
  rw [hα] at hnorm
  rw [← hnorm]
  have hval := integral_exp_neg_frobenius_mul (p := 1) (h := 1) (n := 0) 0 le_rfl 0
  simp only [neg_zero, zero_mul, zero_sub, zero_smul, add_zero, Matrix.det_one,
    Real.one_rpow, mul_one] at hval
  rw [hval, Real.sqrt_eq_rpow]
  norm_num

/-- **A `Z`-free test of the `T`-dependence.** Every anchor above instantiates `T = 0` and
`ρ = 0`, which is the `g = 1` case: because `Z` is deliberately unpinned, that case checks
finite positive mass but cannot detect a missing overall constant, and it never exercises the
weight exponent under `T` or the factor `∏(1 + T sᵢ)^(-ρ)`.

`Z` is one constant for the whole family, quantified before `ρ` and `T`. So the *ratio* of the
law at two parameter choices is `Z`-free, and cross-multiplying gives an identity in which `Z`
does not appear at all. A transcription that dropped the Vandermonde factor, misplaced `ρ`, or
formed the weight exponent with `ℕ`-subtraction would change one side and not the other. -/
public theorem eigenvalueLaw_ratio
    {k d : ℕ} (hk : 0 < k) (hkd : k ≤ d) {ρ₁ ρ₂ T₁ T₂ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    (∫ X : Fin k → Fin d → ℝ, Real.exp (-∑ i, ∑ j, X i j ^ 2)
        * (1 + T₁ • (Matrix.of X * (Matrix.of X)ᵀ)).det ^ (-ρ₁))
      * chamberJFull k T₂ (((d : ℝ) - k - 1) / 2) ρ₂
    = (∫ X : Fin k → Fin d → ℝ, Real.exp (-∑ i, ∑ j, X i j ^ 2)
        * (1 + T₂ • (Matrix.of X * (Matrix.of X)ᵀ)).det ^ (-ρ₂))
      * chamberJFull k T₁ (((d : ℝ) - k - 1) / 2) ρ₁ := by
  obtain ⟨Z, -, hlaw⟩ := eigenvalueLaw k d hk hkd
  rw [hlaw ρ₁ hρ₁ T₁ hT₁, hlaw ρ₂ hρ₂ T₂ hT₂]
  ring

end AISafetyAtlas.SingularLearning

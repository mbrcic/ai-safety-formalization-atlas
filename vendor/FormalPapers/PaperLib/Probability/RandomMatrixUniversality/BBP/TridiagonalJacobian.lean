module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.TridiagonalSpectral

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dumitriu--Edelman Jacobian and Exact Laguerre β-Ensemble Joint Eigenvalue Densities

This module completes the Dumitriu--Edelman change of variables from independent Chi bidiagonal
entries `(x, y) ~ bidiagChiMeasure β m d` to the ordered and symmetrized eigenvalues of the
tridiagonal Gram matrix `bidiagGram x y = B(x, y) B(x, y)ᴴ`, deriving the exact Laguerre
β-ensemble joint eigenvalue density for every Dyson index `β ≥ 1`.

## Main declarations

* `ProbabilityTheory.lintegral_bidiagChiMeasure_ordered`: ordered joint eigenvalue law for
  `bidiagChiMeasure β m d` over `orderedPosChamber (m + 1)`.
* `ProbabilityTheory.lintegral_posOrthant_eq_factorial_mul_ordered`: Weyl-chamber symmetrization
  identity on `posOrthant n`.
* `ProbabilityTheory.lintegral_bidiagChiMeasure_symm`: symmetrized joint eigenvalue law for
  `bidiagChiMeasure β m d` over `posOrthant (m + 1)`.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace ProbabilityTheory

/-! ### Chi product density and exact Jacobian-density cancellation -/

section ChiDensityAndJacobian

private def xyChiDeg (β m d : ℕ) (k : Fin (2 * m + 1)) : ℝ :=
  if k.val % 2 = 0 then ((β * (d + (m + 1) - k.val / 2) : ℕ) : ℝ)
  else ((β * (m - k.val / 2) : ℕ) : ℝ)

private lemma xyChiDeg_pos {β : ℕ} (hβ : 1 ≤ β) (m d : ℕ) (k : Fin (2 * m + 1)) :
    0 < xyChiDeg β m d k := by
  unfold xyChiDeg
  split_ifs
  · exact Nat.cast_pos.mpr (Nat.mul_pos hβ (by omega))
  · exact Nat.cast_pos.mpr (Nat.mul_pos hβ (by omega))

private def xyChiConst (β m d : ℕ) : ℝ :=
  ∏ k : Fin (2 * m + 1),
    (2 : ℝ) ^ (1 - xyChiDeg β m d k / 2) / Real.Gamma (xyChiDeg β m d k / 2)

private lemma xyChiConst_pos {β : ℕ} (hβ : 1 ≤ β) (m d : ℕ) : 0 < xyChiConst β m d := by
  refine Finset.prod_pos fun k _ ↦ div_pos (Real.rpow_pos_of_pos two_pos _) ?_
  exact Real.Gamma_pos_of_pos (half_pos (xyChiDeg_pos hβ m d k))

private def xyChiDensity (β m d : ℕ) (v : Fin (2 * m + 1) → ℝ) : ℝ≥0∞ :=
  ∏ k : Fin (2 * m + 1), chiPDF (xyChiDeg β m d k) 1 (v k)

private def xyChiDensityReal (β m d : ℕ) (v : Fin (2 * m + 1) → ℝ) : ℝ :=
  ∏ k : Fin (2 * m + 1), chiPDFReal (xyChiDeg β m d k) 1 (v k)

private lemma lintegral_pi_prod_fin :
    ∀ {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ v : Fin n → ℝ, ∏ i : Fin n, f i (v i) ∂volume =
        ∏ i : Fin n, ∫⁻ x : ℝ, f i x ∂volume
  | 0, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]
      simp
  | n + 1, f, hf => by
      have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hmeas_prod :
          Measurable (fun v : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), f i (v i)) :=
        Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
      have hmeas_tail : Measurable (fun v : Fin n → ℝ ↦ ∏ j : Fin n, f j.succ (v j)) :=
        Finset.measurable_prod _ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
      have hcomp : ∀ p : ℝ × (Fin n → ℝ),
          (∏ i : Fin (n + 1), f i (e.symm p i)) = f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
        intro p
        rw [Fin.prod_univ_succ]
        simp [e]
      have h1 : ∫⁻ v : Fin (n + 1) → ℝ, ∏ i : Fin (n + 1), f i (v i) ∂volume =
          ∫⁻ p : ℝ × (Fin n → ℝ), f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
            ∂(volume.prod volume) := by
        rw [← hmp.symm.lintegral_comp hmeas_prod]
        exact lintegral_congr hcomp
      rw [h1, MeasureTheory.lintegral_prod_mul (hf 0).aemeasurable hmeas_tail.aemeasurable,
        lintegral_pi_prod_fin (fun j ↦ f j.succ) (fun j ↦ hf j.succ), Fin.prod_univ_succ]

private lemma pi_withDensity_fin {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) [∀ i, SigmaFinite (volume.withDensity (f i))] :
    Measure.pi (fun i : Fin n ↦ volume.withDensity (f i)) =
      volume.withDensity (fun v : Fin n → ℝ ↦ ∏ i : Fin n, f i (v i)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : ∫⁻ v in Set.univ.pi s, ∏ i : Fin n, f i (v i) ∂volume =
      ∫⁻ v : Fin n → ℝ, ∏ i : Fin n, (s i).indicator (f i) (v i) ∂volume := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    refine lintegral_congr fun v ↦ ?_
    by_cases hv : v ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hv]
      exact Finset.prod_congr rfl fun i _ ↦
        (Set.indicator_of_mem (hv i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hv]
      simp only [Set.mem_univ_pi, not_forall] at hv
      obtain ⟨i₀, hi₀⟩ := hv
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hind, lintegral_pi_prod_fin (fun i ↦ (s i).indicator (f i))
    (fun i ↦ (hf i).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]

private lemma sigmaFinite_chiMeasure {k σ : ℝ} (hk : 0 < k) (hσ : 0 < σ) :
    SigmaFinite (chiMeasure k σ) :=
  @IsFiniteMeasure.toSigmaFinite _ _ _
    ⟨by rw [(isProbabilityMeasure_chiMeasure hk.le hσ).measure_univ]; exact ENNReal.one_lt_top⟩

private lemma map_packXY_bidiagChiMeasure {β : ℕ} (hβ : 1 ≤ β) (m d : ℕ) :
    (bidiagChiMeasure β m d).map (fun p ↦ packXY p.1 p.2) =
      volume.withDensity (xyChiDensity β m d) := by
  have hmeas_pack :
      Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦ packXY p.1 p.2) := by
    refine measurable_pi_lambda _ fun k ↦ ?_
    simp only [packXY_def]
    split_ifs
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd
  have hsf_chi : ∀ k : Fin (2 * m + 1), SigmaFinite (chiMeasure (xyChiDeg β m d k) 1) :=
    fun k ↦ sigmaFinite_chiMeasure (xyChiDeg_pos hβ m d k) one_pos
  have hpi : (bidiagChiMeasure β m d).map (fun p ↦ packXY p.1 p.2) =
      Measure.pi (fun k : Fin (2 * m + 1) ↦ chiMeasure (xyChiDeg β m d k) 1) := by
    refine (@Measure.pi_eq _ _ _ _ (fun k ↦ chiMeasure (xyChiDeg β m d k) 1) hsf_chi _
      fun s hs ↦ ?_).symm
    rw [Measure.map_apply hmeas_pack (MeasurableSet.univ_pi hs)]
    let sE : Fin (m + 1) → Set ℝ := fun i ↦ s ⟨2 * i.val, by omega⟩
    let sO : Fin m → Set ℝ := fun j ↦ s ⟨2 * j.val + 1, by omega⟩
    have hpre :
        (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦ packXY p.1 p.2) ⁻¹' Set.univ.pi s =
          (Set.univ.pi sE) ×ˢ (Set.univ.pi sO) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, sE, sO]
      constructor
      · intro h
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · simpa [packXY_def] using h ⟨2 * i.val, by omega⟩
        · have hmod : ¬ ((2 * j.val + 1) % 2 = 0) := by omega
          have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
          simpa [packXY_def, hmod, hdiv] using h ⟨2 * j.val + 1, by omega⟩
      · rintro ⟨hx, hy⟩ k
        simp only [packXY_def]
        split_ifs with hmod
        · have hkeq : (⟨2 * (k.val / 2), by omega⟩ : Fin (2 * m + 1)) = k :=
            Fin.ext (by simp; omega)
          simpa [hkeq] using hx ⟨k.val / 2, by omega⟩
        · have hkeq : (⟨2 * (k.val / 2) + 1, by omega⟩ : Fin (2 * m + 1)) = k :=
            Fin.ext (by simp; omega)
          simpa [hkeq] using hy ⟨k.val / 2, by omega⟩
    rw [hpre, bidiagChiMeasure_def, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    let eEO : Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1) :=
      { toFun := Sum.elim (fun i ↦ ⟨2 * i.val, by omega⟩)
          (fun j ↦ ⟨2 * j.val + 1, by omega⟩)
        invFun := fun k ↦ if h : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩
          else Sum.inr ⟨k.val / 2, by omega⟩
        left_inv := fun t ↦ by
          rcases t with i | j
          · dsimp only [Sum.elim_inl]; split_ifs with h
            · congr 1; exact Fin.ext (by dsimp; omega)
            · exact absurd (by omega) h
          · dsimp only [Sum.elim_inr]; split_ifs with h
            · omega
            · congr 1; exact Fin.ext (by dsimp; omega)
        right_inv := fun k ↦ by dsimp only; split_ifs <;> exact Fin.ext (by dsimp; omega) }
    rw [← Fintype.prod_equiv eEO (fun t ↦ chiMeasure (xyChiDeg β m d (eEO t)) 1 (s (eEO t)))
      (fun k ↦ chiMeasure (xyChiDeg β m d k) 1 (s k)) (fun _ ↦ rfl), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [eEO, xyChiDeg, sE]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
      simp [eEO, xyChiDeg, hdiv, sO]
  rw [hpi]
  have heq : (fun k : Fin (2 * m + 1) ↦ chiMeasure (xyChiDeg β m d k) 1) =
      fun k : Fin (2 * m + 1) ↦ volume.withDensity (chiPDF (xyChiDeg β m d k) 1) :=
    funext fun k ↦ chiMeasure_eq_withDensity (xyChiDeg_pos hβ m d k)
  have hsf : ∀ k : Fin (2 * m + 1),
      SigmaFinite (volume.withDensity (chiPDF (xyChiDeg β m d k) 1)) := fun k ↦ by
    rw [← chiMeasure_eq_withDensity (xyChiDeg_pos hβ m d k)]
    exact hsf_chi k
  rw [heq]
  exact @pi_withDensity_fin _ (fun k ↦ chiPDF (xyChiDeg β m d k) 1)
    (fun k ↦ measurable_chiPDF _ _) hsf

private lemma xyChiDensity_eq_ofReal (β m d : ℕ) (v : Fin (2 * m + 1) → ℝ) :
    xyChiDensity β m d v = ENNReal.ofReal (xyChiDensityReal β m d v) := by
  unfold xyChiDensity xyChiDensityReal
  simp_rw [chiPDF_eq_ofReal]
  rw [ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ chiPDFReal_nonneg _ _ _)]

private lemma xyChiDensity_eq_zero_of_not_mem {β m d : ℕ} {v : Fin (2 * m + 1) → ℝ}
    (hv : v ∉ posOrthant (2 * m + 1)) : xyChiDensity β m d v = 0 := by
  simp only [mem_posOrthant, not_forall, not_lt] at hv
  obtain ⟨k, hk⟩ := hv
  exact Finset.prod_eq_zero (Finset.mem_univ k) (chiPDF_of_nonpos hk)

private lemma hasFDerivAt_xyToMoments {m : ℕ} (v : Fin (2 * m + 1) → ℝ) :
    HasFDerivAt (abToMoments (m := m) ∘ xyToAB (m := m))
      ((fderiv ℝ (abToMoments (m := m)) (xyToAB v)).comp
        (Matrix.toLin' (xyToABJac v)).toContinuousLinearMap) v :=
  (differentiableAt_abToMoments (xyToAB v)).hasFDerivAt.comp v (hasFDerivAt_xyToAB v)

private lemma det_fderiv_xyToMoments {m : ℕ} (v : Fin (2 * m + 1) → ℝ) :
    ((fderiv ℝ (abToMoments (m := m)) (xyToAB v)).comp
      (Matrix.toLin' (xyToABJac v)).toContinuousLinearMap).det =
      (2 : ℝ) ^ (2 * m + 1) * (∏ i : Fin (m + 1), unpackEven v i) *
        (∏ j : Fin m, unpackEven v j.castSucc) *
        (∏ j : Fin m, (unpackEven v j.castSucc * unpackOdd v j) ^ (4 * (m - j.val) - 1)) := by
  have hcomp : ((fderiv ℝ (abToMoments (m := m)) (xyToAB v)).comp
      (Matrix.toLin' (xyToABJac v)).toContinuousLinearMap).det =
      (fderiv ℝ (abToMoments (m := m)) (xyToAB v)).det *
        ((Matrix.toLin' (xyToABJac v)).toContinuousLinearMap).det := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det]
    exact LinearMap.det_comp _ _
  rw [hcomp, det_fderiv_abToMoments, det_toLin'_toContinuousLinearMap, det_xyToABJac]
  have hb : ∀ j : Fin m, unpackOdd (xyToAB v) j = unpackEven v j.castSucc * unpackOdd v j :=
    fun j ↦ by simp only [unpackOdd_def, xyToAB_odd, unpackEven_def]; rfl
  simp_rw [hb]
  have hpow : (2 : ℝ) ^ m * (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (2 * m + 1) := by
    rw [← pow_add]; congr 1; omega
  calc (2 : ℝ) ^ m *
        (∏ s : Fin m, (unpackEven v s.castSucc * unpackOdd v s) ^ (4 * (m - s.val) - 1)) *
        ((2 : ℝ) ^ (m + 1) * (∏ i : Fin (m + 1), unpackEven v i) *
          ∏ j : Fin m, unpackEven v j.castSucc)
      = ((2 : ℝ) ^ m * (2 : ℝ) ^ (m + 1)) * (∏ i : Fin (m + 1), unpackEven v i) *
          (∏ j : Fin m, unpackEven v j.castSucc) *
          (∏ s : Fin m, (unpackEven v s.castSucc * unpackOdd v s) ^ (4 * (m - s.val) - 1)) := by
        ring
    _ = _ := by rw [hpow]

private lemma injOn_xyToMoments (m : ℕ) :
    Set.InjOn (abToMoments (m := m) ∘ xyToAB (m := m)) (posOrthant (2 * m + 1)) := by
  have hpos_eq : posOrthant (2 * m + 1) = {v : Fin (2 * m + 1) → ℝ | ∀ k, 0 < v k} := by
    ext v; simp [mem_posOrthant]
  rw [hpos_eq]
  refine (injOn_abToMoments m).comp (injOn_xyToAB m) ?_
  intro v hv j
  rw [unpackOdd_def, xyToAB_odd]
  exact mul_pos (hv _) (hv _)

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma xyChiDensityReal_mul_det_ratio {β : ℕ} (hβ : 1 ≤ β) {m d : ℕ}
    {v u : Fin (2 * m + 1) → ℝ} (hv : v ∈ posOrthant (2 * m + 1)) (hu : u ∈ lamQDomain m)
    (hdet_lam : ∏ j : Fin (m + 1), unpackLam u j = ∏ i : Fin (m + 1), unpackEven v i ^ 2)
    (htrace : ∑ j : Fin (m + 1), unpackLam u j =
      (∑ i : Fin (m + 1), unpackEven v i ^ 2) + (∑ j : Fin m, unpackOdd v j ^ 2))
    (hkrylov : (krylovMatrix (xyToAB v)).det =
      (∏ j : Fin (m + 1), Real.sqrt (qFull u j)) * bbpVandermondeP (unpackLam u)) :
    xyChiDensityReal β m d v /
      |((fderiv ℝ (abToMoments (m := m)) (xyToAB v)).comp
        (Matrix.toLin' (xyToABJac v)).toContinuousLinearMap).det| *
      |(lamQToMomentsJac u).det| =
      (xyChiConst β m d / (2 : ℝ) ^ (2 * m + 1)) *
        (∏ j : Fin (m + 1), (qFull u j) ^ ((β : ℝ) / 2 - 1)) *
        laguerreBetaWeight β d (unpackLam u) := by
  rw [mem_lamQDomain] at hu
  have hv' := mem_posOrthant.mp hv
  set x := unpackEven v
  set y := unpackOdd v
  set b : Fin m → ℝ := fun j ↦ x j.castSucc * y j
  set lam := unpackLam u
  set q := qFull u
  have hx_pos : ∀ i : Fin (m + 1), 0 < x i := fun i ↦ by
    rw [show x i = v ⟨2 * i.val, by omega⟩ from unpackEven_def v i]
    exact hv' ⟨2 * i.val, by omega⟩
  have hy_pos : ∀ j : Fin m, 0 < y j := fun j ↦ by
    rw [show y j = v ⟨2 * j.val + 1, by omega⟩ from unpackOdd_def v j]
    exact hv' ⟨2 * j.val + 1, by omega⟩
  have hb_pos : ∀ j : Fin m, 0 < b j := fun j ↦ mul_pos (hx_pos j.castSucc) (hy_pos j)
  have hq_pos : ∀ j : Fin (m + 1), 0 < q j := hu.2.2
  have hlam_pos : ∀ j : Fin (m + 1), 0 < lam j := fun j ↦
    lt_of_lt_of_le hu.1 (hu.2.1.monotone (Fin.zero_le j))
  have hchi : xyChiDensityReal β m d v =
      xyChiConst β m d *
        ((∏ i : Fin (m + 1), (x i) ^ (((β * (d + (m + 1) - i.val) : ℕ) : ℝ) - 1)) *
          (∏ j : Fin m, (y j) ^ (((β * (m - j.val) : ℕ) : ℝ) - 1))) *
        (∏ j : Fin (m + 1), Real.exp (-lam j / 2)) := by
    unfold xyChiDensityReal xyChiConst
    have hpt : ∀ k : Fin (2 * m + 1),
        chiPDFReal (xyChiDeg β m d k) 1 (v k) =
          ((2 : ℝ) ^ (1 - xyChiDeg β m d k / 2) / Real.Gamma (xyChiDeg β m d k / 2)) *
            ((v k) ^ (xyChiDeg β m d k - 1) * Real.exp (-(v k) ^ 2 / 2)) := fun k ↦ by
      rw [chiPDFReal_of_pos (xyChiDeg_pos hβ m d k) one_pos (hv' k), div_one, div_one]
      ring
    simp_rw [hpt, Finset.prod_mul_distrib]
    rw [mul_assoc]
    congr 1
    rw [prod_fin_two_mul_add_one (fun k ↦ (v k) ^ (xyChiDeg β m d k - 1)),
      prod_fin_two_mul_add_one (fun k ↦ Real.exp (-(v k) ^ 2 / 2))]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [xyChiDeg, x, unpackEven_def]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
        simp [xyChiDeg, hdiv, y, unpackOdd_def]
    · rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_sum]
      congr 1
      simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
      rw [htrace]
      simp only [x, y, unpackEven_def, unpackOdd_def]
      ring
  have hdet1_pos : 0 < ((fderiv ℝ (abToMoments (m := m)) (xyToAB v)).comp
      (Matrix.toLin' (xyToABJac v)).toContinuousLinearMap).det := by
    rw [det_fderiv_xyToMoments]
    exact mul_pos (mul_pos (mul_pos (by positivity) (Finset.prod_pos fun i _ ↦ hx_pos i))
      (Finset.prod_pos fun j _ ↦ hx_pos j.castSucc))
      (Finset.prod_pos fun j _ ↦ pow_pos (hb_pos j) _)
  have hdet1 : |((fderiv ℝ (abToMoments (m := m)) (xyToAB v)).comp
      (Matrix.toLin' (xyToABJac v)).toContinuousLinearMap).det| =
      (2 : ℝ) ^ (2 * m + 1) * (∏ i : Fin (m + 1), x i) * (∏ j : Fin m, x j.castSucc) *
        (∏ j : Fin m, (b j) ^ (4 * (m - j.val) - 1)) := by
    rw [abs_of_pos hdet1_pos, det_fderiv_xyToMoments]
  have hdet2 : |(lamQToMomentsJac u).det| =
      (∏ j : Fin (m + 1), q j) * (bbpVandermondeP lam) ^ 4 := by
    rw [abs_det_lamQToMomentsJac]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ abs_of_pos (hq_pos j)
  -- Polynomial cancellation for `x` and `y`:
  have hxy_cancel :
      ((∏ i : Fin (m + 1), (x i) ^ (((β * (d + (m + 1) - i.val) : ℕ) : ℝ) - 1)) *
        (∏ j : Fin m, (y j) ^ (((β * (m - j.val) : ℕ) : ℝ) - 1))) /
        ((∏ i : Fin (m + 1), x i) * (∏ j : Fin m, x j.castSucc)) =
      (∏ i : Fin (m + 1), (x i) ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) - 2)) *
        (∏ j : Fin m, (b j) ^ ((β : ℝ) * ((m - j.val : ℕ) : ℝ) - 1)) := by
    have hsplit_x : ∏ i : Fin (m + 1), (x i) ^ (((β * (d + (m + 1) - i.val) : ℕ) : ℝ) - 1) =
        (∏ i : Fin (m + 1), (x i) ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) - 2) * x i) *
          (∏ j : Fin m,
            (x j.castSucc) ^ ((β : ℝ) * ((m - j.val : ℕ) : ℝ) - 1) * x j.castSucc) := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hlast : (x (Fin.last m)) ^ (((β * (d + (m + 1) - (Fin.last m).val) : ℕ) : ℝ) - 1) =
          (x (Fin.last m)) ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) - 2) * x (Fin.last m) := by
        have hsub : d + (m + 1) - (Fin.last m).val = d + 1 := by simp [Fin.val_last]; omega
        rw [hsub, ← Real.rpow_add_one (hx_pos _).ne']
        congr 1; push_cast; ring
      have hcast : ∀ j : Fin m,
          (x j.castSucc) ^ (((β * (d + (m + 1) - j.castSucc.val) : ℕ) : ℝ) - 1) =
            ((x j.castSucc) ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) - 2) * x j.castSucc) *
              ((x j.castSucc) ^ ((β : ℝ) * ((m - j.val : ℕ) : ℝ) - 1) *
                x j.castSucc) := fun j ↦ by
        have hsub : d + (m + 1) - j.castSucc.val = (d + 1) + (m - j.val) := by
          simp only [Fin.val_castSucc]; omega
        rw [hsub, ← Real.rpow_add_one (hx_pos _).ne', ← Real.rpow_add_one (hx_pos _).ne',
          ← Real.rpow_add (hx_pos _)]
        congr 1; push_cast; ring
      simp_rw [hcast, Finset.prod_mul_distrib, hlast]
      ring
    have hprod_b : (∏ j : Fin m, (x j.castSucc) ^ ((β : ℝ) * ((m - j.val : ℕ) : ℝ) - 1)) *
        (∏ j : Fin m, (y j) ^ (((β * (m - j.val) : ℕ) : ℝ) - 1)) =
        ∏ j : Fin m, (b j) ^ ((β : ℝ) * ((m - j.val : ℕ) : ℝ) - 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hcast_eq :
          (((β * (m - j.val) : ℕ) : ℝ) - 1) = (β : ℝ) * ((m - j.val : ℕ) : ℝ) - 1 := by
        push_cast; ring
      rw [hcast_eq, ← Real.mul_rpow (hx_pos j.castSucc).le (hy_pos j).le]
    have hne1 : (∏ i : Fin (m + 1), x i) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ hx_pos i).ne'
    have hne2 : (∏ j : Fin m, x j.castSucc) ≠ 0 :=
      (Finset.prod_pos fun j _ ↦ hx_pos j.castSucc).ne'
    rw [hsplit_x, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    calc ((∏ i, x i ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) - 2)) * (∏ i, x i) *
            ((∏ j : Fin m, x j.castSucc ^ ((β : ℝ) * ((m - j.val : ℕ) : ℝ) - 1)) *
              ∏ j : Fin m, x j.castSucc)) *
            (∏ j : Fin m, y j ^ (((β * (m - j.val) : ℕ) : ℝ) - 1)) /
          ((∏ i, x i) * ∏ j : Fin m, x j.castSucc)
        = (∏ i, x i ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) - 2)) *
            ((∏ j : Fin m, x j.castSucc ^ ((β : ℝ) * ((m - j.val : ℕ) : ℝ) - 1)) *
              ∏ j : Fin m, y j ^ (((β * (m - j.val) : ℕ) : ℝ) - 1)) *
            (((∏ i, x i) * ∏ j : Fin m, x j.castSucc) /
              ((∏ i, x i) * ∏ j : Fin m, x j.castSucc)) := by ring
      _ = (∏ i, x i ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) - 2)) *
            ∏ j : Fin m, b j ^ ((β : ℝ) * ((m - j.val : ℕ) : ℝ) - 1) := by
          rw [div_self (mul_ne_zero hne1 hne2), mul_one, hprod_b]
  -- Replace `∏ x_i^{β(d+1)-2}` with `∏ lam_j^{β(d+1)/2 - 1}`:
  have hlam_pow : ∏ i : Fin (m + 1), (x i) ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) - 2) =
      ∏ j : Fin (m + 1), (lam j) ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) / 2 - 1) := by
    have hsq : ∀ i : Fin (m + 1),
        (x i) ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) - 2) =
          (x i ^ 2) ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) / 2 - 1) := fun i ↦ by
      rw [← Real.rpow_natCast (x i) 2, ← Real.rpow_mul (hx_pos i).le]
      congr 1; push_cast; ring
    simp_rw [hsq]
    rw [← finset_prod_rpow _ _ _ (fun i _ ↦ (sq_pos_of_pos (hx_pos i)).le),
      ← hdet_lam, finset_prod_rpow _ _ _ (fun j _ ↦ (hlam_pos j).le)]
  -- Divide `∏ b_j^{β(m-j)-1}` by `∏ b_j^{4(m-j)-1}` to get `(det K)^{β - 4}`:
  have hb_cancel :
      (∏ j : Fin m, (b j) ^ ((β : ℝ) * ((m - j.val : ℕ) : ℝ) - 1)) /
        (∏ j : Fin m, (b j) ^ (4 * (m - j.val) - 1)) =
      (∏ j : Fin (m + 1), (q j) ^ (((β : ℝ) - 4) / 2)) *
        (bbpVandermondeP lam) ^ ((β : ℝ) - 4) := by
    rw [← Finset.prod_div_distrib]
    have hterm : ∀ j : Fin m,
        (b j) ^ ((β : ℝ) * ((m - j.val : ℕ) : ℝ) - 1) /
          (b j) ^ (4 * (m - j.val) - 1) =
          ((b j) ^ (m - j.val)) ^ ((β : ℝ) - 4) := fun j ↦ by
      rw [← Real.rpow_natCast (b j) (4 * (m - j.val) - 1), ← Real.rpow_sub (hb_pos j),
        ← Real.rpow_natCast (b j) (m - j.val), ← Real.rpow_mul (hb_pos j).le]
      congr 1
      have hge1 : 1 ≤ 4 * (m - j.val) := by have := j.isLt; omega
      rw [Nat.cast_sub hge1]; push_cast; ring
    simp_rw [hterm]
    rw [← finset_prod_rpow _ _ _ (fun j _ ↦ (pow_pos (hb_pos j) _).le)]
    have hK_eq : (∏ j : Fin m, (b j) ^ (m - j.val)) = (krylovMatrix (xyToAB v)).det := by
      rw [det_krylovMatrix]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [b, unpackOdd_def, xyToAB_odd, x, y, unpackEven_def]
    rw [hK_eq, hkrylov, Real.mul_rpow (Finset.prod_nonneg fun j _ ↦ Real.sqrt_nonneg _)
      (vandermondeProd_pos_of_strictMono hu.2.1).le]
    congr 1
    rw [finset_prod_rpow _ _ _ (fun j _ ↦ Real.sqrt_nonneg _)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hq_pos j).le]
    congr 1; ring
  -- Combine powers of `q` and `bbpVandermondeP lam`:
  have hq_comb :
      (∏ j : Fin (m + 1), (q j) ^ (((β : ℝ) - 4) / 2)) * (∏ j : Fin (m + 1), q j) =
        ∏ j : Fin (m + 1), (q j) ^ ((β : ℝ) / 2 - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_add_one (hq_pos j).ne']
    congr 1; ring
  have hv_comb : (bbpVandermondeP lam) ^ ((β : ℝ) - 4) * (bbpVandermondeP lam) ^ 4 =
      (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, |lam j - lam i|) ^ β := by
    have hVpos : 0 < bbpVandermondeP lam := vandermondeProd_pos_of_strictMono hu.2.1
    rw [abs_vandermonde_eq_of_ordered hu.2.1, ← Real.rpow_natCast (bbpVandermondeP lam) 4,
      ← Real.rpow_add hVpos, ← Real.rpow_natCast (bbpVandermondeP lam) β]
    congr 1; ring
  rw [hchi, hdet1, hdet2, laguerreBetaWeight_def, Finset.prod_mul_distrib]
  have hcomb :
      xyChiConst β m d *
        ((∏ i : Fin (m + 1), x i ^ (((β * (d + (m + 1) - i.val) : ℕ) : ℝ) - 1)) *
          ∏ j : Fin m, y j ^ (((β * (m - j.val) : ℕ) : ℝ) - 1)) *
        (∏ j : Fin (m + 1), Real.exp (-lam j / 2)) /
        ((2 : ℝ) ^ (2 * m + 1) * (∏ i : Fin (m + 1), x i) * (∏ j : Fin m, x j.castSucc) *
          ∏ j : Fin m, b j ^ (4 * (m - j.val) - 1)) *
        ((∏ j : Fin (m + 1), q j) * bbpVandermondeP lam ^ 4) =
      (xyChiConst β m d / (2 : ℝ) ^ (2 * m + 1)) *
        (((∏ i : Fin (m + 1), x i ^ (((β * (d + (m + 1) - i.val) : ℕ) : ℝ) - 1)) *
          ∏ j : Fin m, y j ^ (((β * (m - j.val) : ℕ) : ℝ) - 1)) /
          ((∏ i : Fin (m + 1), x i) * ∏ j : Fin m, x j.castSucc)) /
        (∏ j : Fin m, b j ^ (4 * (m - j.val) - 1)) *
        (∏ j : Fin (m + 1), Real.exp (-lam j / 2)) *
        ((∏ j : Fin (m + 1), q j) * bbpVandermondeP lam ^ 4) := by ring
  rw [hcomb, hxy_cancel, hlam_pow]
  calc (xyChiConst β m d / (2 : ℝ) ^ (2 * m + 1)) *
        ((∏ j : Fin (m + 1), lam j ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) / 2 - 1)) *
          ∏ j : Fin m, b j ^ ((β : ℝ) * ((m - j.val : ℕ) : ℝ) - 1)) /
        (∏ j : Fin m, b j ^ (4 * (m - j.val) - 1)) *
        (∏ j : Fin (m + 1), Real.exp (-lam j / 2)) *
        ((∏ j : Fin (m + 1), q j) * bbpVandermondeP lam ^ 4)
      = (xyChiConst β m d / (2 : ℝ) ^ (2 * m + 1)) *
        (∏ j : Fin (m + 1), lam j ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) / 2 - 1)) *
        (∏ j : Fin (m + 1), Real.exp (-lam j / 2)) *
        ((∏ j : Fin m, b j ^ ((β : ℝ) * ((m - j.val : ℕ) : ℝ) - 1)) /
          (∏ j : Fin m, b j ^ (4 * (m - j.val) - 1))) *
        ((∏ j : Fin (m + 1), q j) * bbpVandermondeP lam ^ 4) := by ring
    _ = (xyChiConst β m d / (2 : ℝ) ^ (2 * m + 1)) *
        ((∏ j : Fin (m + 1), q j ^ (((β : ℝ) - 4) / 2)) * (∏ j : Fin (m + 1), q j)) *
        ((∏ j : Fin (m + 1), lam j ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) / 2 - 1)) *
          (∏ j : Fin (m + 1), Real.exp (-lam j / 2)) *
          (bbpVandermondeP lam ^ ((β : ℝ) - 4) * bbpVandermondeP lam ^ 4)) := by
        rw [hb_cancel]; ring
    _ = (xyChiConst β m d / (2 : ℝ) ^ (2 * m + 1)) *
        (∏ j : Fin (m + 1), q j ^ ((β : ℝ) / 2 - 1)) *
        ((∏ j : Fin (m + 1), lam j ^ ((β : ℝ) * ((d + 1 : ℕ) : ℝ) / 2 - 1)) *
          (∏ j : Fin (m + 1), Real.exp (-lam j / 2)) *
          (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, |lam j - lam i|) ^ β) := by
        rw [hq_comb, hv_comb]

end ChiDensityAndJacobian

/-! ### Two-sided Jacobian change of variables and normalization cancellation -/

section OrderedJointLaw

private lemma lintegral_lamQDomain_factor {m : ℕ}
    (g₁ : (Fin (m + 1) → ℝ) → ℝ≥0∞) (g₂ : (Fin m → ℝ) → ℝ≥0∞)
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    ∫⁻ u in lamQDomain m, g₁ (unpackLam u) * g₂ (unpackQ u) ∂volume =
      (∫⁻ lam in orderedPosChamber (m + 1), g₁ lam ∂volume) *
        ∫⁻ q in {q : Fin m → ℝ | (∀ i, 0 < q i) ∧ ∑ i, q i < 1}, g₂ q ∂volume := by
  let S_q : Set (Fin m → ℝ) := {q | (∀ i, 0 < q i) ∧ ∑ i, q i < 1}
  have hSq_meas : MeasurableSet S_q := by
    have hSq_eq : S_q = (⋂ i : Fin m, {q : Fin m → ℝ | 0 < q i}) ∩
        {q : Fin m → ℝ | ∑ i, q i < 1} := by
      ext q; simp [S_q]
    rw [hSq_eq]
    exact (MeasurableSet.iInter fun i ↦
      measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
        measurable_const)
  let e : Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1) :=
    (finSumFinEquiv (m := m + 1) (n := m)).trans (finCongr (by omega))
  have he_inl : ∀ j : Fin (m + 1), (e (Sum.inl j)).val = j.val := fun j ↦ by
    simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      finSumFinEquiv_apply_left, Fin.val_castAdd]
  have he_inr : ∀ i : Fin m, (e (Sum.inr i)).val = m + 1 + i.val := fun i ↦ by
    simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      finSumFinEquiv_apply_right, Fin.val_natAdd]
  let splitEquiv : (Fin (2 * m + 1) → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) × (Fin m → ℝ) :=
    { toFun := fun u ↦ (unpackLam u, unpackQ u)
      invFun := fun p k ↦
        if h : k.val < m + 1 then p.1 ⟨k.val, h⟩
        else p.2 ⟨k.val - (m + 1), by omega⟩
      left_inv := fun u ↦ by
        funext k; dsimp only; split_ifs with h
        · rw [unpackLam_def]
        · rw [unpackQ_def]; congr 1; exact Fin.ext (by simp; omega)
      right_inv := fun ⟨lam, q⟩ ↦ by
        ext i
        · dsimp only; rw [unpackLam_def]; split_ifs with h
          · rfl
          · exact absurd i.isLt h
        · dsimp only; rw [unpackQ_def]; split_ifs with h
          · dsimp only at h; omega
          · congr 1; exact Fin.ext (by dsimp; omega)
      measurable_toFun := Measurable.prodMk
        (measurable_pi_lambda _ fun j ↦ by simp_rw [unpackLam_def]; exact measurable_pi_apply _)
        (measurable_pi_lambda _ fun i ↦ by simp_rw [unpackQ_def]; exact measurable_pi_apply _)
      measurable_invFun := measurable_pi_lambda _ fun k ↦ by
        change Measurable fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
          if h : k.val < m + 1 then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - (m + 1), by omega⟩
        split_ifs
        · exact (measurable_pi_apply _).comp measurable_fst
        · exact (measurable_pi_apply _).comp measurable_snd }
  have hsymm_app : ∀ (p : (Fin (m + 1) → ℝ) × (Fin m → ℝ)) (k : Fin (2 * m + 1)),
      splitEquiv.symm p k =
        if h : k.val < m + 1 then p.1 ⟨k.val, h⟩
        else p.2 ⟨k.val - (m + 1), by omega⟩ := fun _ _ ↦ rfl
  have hmp_symm : MeasurePreserving splitEquiv.symm (volume.prod volume) volume := by
    refine ⟨splitEquiv.symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply splitEquiv.symm.measurable (MeasurableSet.univ_pi hs)]
    let s1 : Fin (m + 1) → Set ℝ := fun j ↦ s ⟨j.val, by omega⟩
    let s2 : Fin m → Set ℝ := fun i ↦ s ⟨m + 1 + i.val, by omega⟩
    have hpre : splitEquiv.symm ⁻¹' Set.univ.pi s = (Set.univ.pi s1) ×ˢ (Set.univ.pi s2) := by
      ext ⟨lam, q⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, s1, s2]
      constructor
      · intro h
        refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
        · have hj := h ⟨j.val, by omega⟩
          rw [hsymm_app] at hj; dsimp only at hj; split_ifs at hj with hlt
          · exact hj
          · exact absurd j.isLt hlt
        · have hi := h ⟨m + 1 + i.val, by omega⟩
          rw [hsymm_app] at hi; dsimp only at hi; split_ifs at hi with hlt
          · omega
          · have hi_eq : (⟨m + 1 + i.val - (m + 1), by omega⟩ : Fin m) = i :=
              Fin.ext (by dsimp; omega)
            rwa [hi_eq] at hi
      · rintro ⟨h1, h2⟩ k
        rw [hsymm_app]
        split_ifs with hk
        · exact h1 ⟨k.val, hk⟩
        · have hkeq : (⟨m + 1 + (k.val - (m + 1)), by omega⟩ : Fin (2 * m + 1)) = k :=
            Fin.ext (by simp; omega)
          simpa [hkeq] using h2 ⟨k.val - (m + 1), by omega⟩
    rw [hpre, Measure.prod_prod, volume_pi_pi, volume_pi_pi]
    rw [← Fintype.prod_equiv e (fun t ↦ volume (s (e t))) (fun k ↦ volume (s k))
      (fun _ ↦ rfl), Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
      (Finset.prod_congr rfl fun i _ ↦ ?_)
    · exact congrArg (fun k ↦ volume (s k)) (Fin.ext (he_inl j).symm)
    · exact congrArg (fun k ↦ volume (s k)) (Fin.ext (he_inr i).symm)
  have hmp : MeasurePreserving splitEquiv volume (volume.prod volume) := hmp_symm.symm
  have hdom : splitEquiv ⁻¹' (orderedPosChamber (m + 1) ×ˢ S_q) = lamQDomain m := by
    ext u
    simp only [Set.mem_preimage, Set.mem_prod, mem_orderedPosChamber, S_q, Set.mem_ofPred,
      mem_lamQDomain, splitEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨⟨hpos, hmono⟩, hqpos, hqsum⟩
      refine ⟨hpos 0, hmono, fun j ↦ ?_⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [qFull_last]; linarith
      · rw [qFull_castSucc]; exact hqpos i
    · rintro ⟨h0, hmono, hq⟩
      refine ⟨⟨fun j ↦ lt_of_lt_of_le h0 (hmono.monotone (Fin.zero_le j)), hmono⟩,
        fun i ↦ by simpa [qFull_castSucc] using hq i.castSucc, ?_⟩
      have hlast := hq (Fin.last m)
      rw [qFull_last] at hlast
      linarith
  have hmeas_ind : Measurable fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
      (orderedPosChamber (m + 1)).indicator g₁ p.1 * S_q.indicator g₂ p.2 :=
    ((hg₁.indicator (measurableSet_orderedPosChamber (m + 1))).comp measurable_fst).mul
      ((hg₂.indicator hSq_meas).comp measurable_snd)
  calc ∫⁻ u in lamQDomain m, g₁ (unpackLam u) * g₂ (unpackQ u) ∂volume
      = ∫⁻ u, (lamQDomain m).indicator
          (fun u ↦ g₁ (unpackLam u) * g₂ (unpackQ u)) u ∂volume :=
        (lintegral_indicator (measurableSet_lamQDomain m) _).symm
    _ = ∫⁻ u, ((orderedPosChamber (m + 1)).indicator g₁ (splitEquiv u).1 *
          S_q.indicator g₂ (splitEquiv u).2) ∂volume := by
        refine lintegral_congr fun u ↦ ?_
        rw [← hdom]
        by_cases hu : splitEquiv u ∈ orderedPosChamber (m + 1) ×ˢ S_q
        · have hu' : u ∈ splitEquiv ⁻¹' (orderedPosChamber (m + 1) ×ˢ S_q) := hu
          rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu.1, Set.indicator_of_mem hu.2]; rfl
        · have hu' : u ∉ splitEquiv ⁻¹' (orderedPosChamber (m + 1) ×ˢ S_q) := hu
          rw [Set.indicator_of_notMem hu']
          rw [Set.mem_prod, not_and_or] at hu
          rcases hu with h1 | h2
          · rw [Set.indicator_of_notMem h1, zero_mul]
          · rw [Set.indicator_of_notMem h2, mul_zero]
    _ = ∫⁻ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ),
          (orderedPosChamber (m + 1)).indicator g₁ p.1 * S_q.indicator g₂ p.2
          ∂(volume.prod volume) := hmp.lintegral_comp hmeas_ind
    _ = (∫⁻ lam, (orderedPosChamber (m + 1)).indicator g₁ lam ∂volume) *
          (∫⁻ q, S_q.indicator g₂ q ∂volume) :=
        MeasureTheory.lintegral_prod_mul
          (hg₁.indicator (measurableSet_orderedPosChamber (m + 1))).aemeasurable
          (hg₂.indicator hSq_meas).aemeasurable
    _ = (∫⁻ lam in orderedPosChamber (m + 1), g₁ lam ∂volume) *
          (∫⁻ q in S_q, g₂ q ∂volume) := by
        rw [lintegral_indicator (measurableSet_orderedPosChamber (m + 1)),
          lintegral_indicator hSq_meas]

private def simplexQWeight (β m : ℕ) (q : Fin m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ i : Fin m, (q i) ^ ((β : ℝ) / 2 - 1)) *
    (1 - ∑ i : Fin m, q i) ^ ((β : ℝ) / 2 - 1))

private lemma measurable_simplexQWeight (β m : ℕ) : Measurable (simplexQWeight β m) := by
  unfold simplexQWeight
  refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
  · exact Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).pow_const _
  · exact (measurable_const.sub
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)).pow_const _

private lemma simplexQWeight_unpackQ (β m : ℕ) (u : Fin (2 * m + 1) → ℝ) :
    simplexQWeight β m (unpackQ u) =
      ENNReal.ofReal (∏ j : Fin (m + 1), (qFull u j) ^ ((β : ℝ) / 2 - 1)) := by
  unfold simplexQWeight
  congr 1
  rw [Fin.prod_univ_castSucc, qFull_last]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [qFull_castSucc]

private lemma lintegral_bidiagChiMeasure_ordered_aux {β : ℕ} (hβ : 1 ≤ β) (m d : ℕ)
    {φ : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ p, φ (fun i ↦ (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
          ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩)
        ∂(bidiagChiMeasure β m d) =
      (ENNReal.ofReal (xyChiConst β m d / (2 : ℝ) ^ (2 * m + 1)) *
        ∫⁻ q in {q : Fin m → ℝ | (∀ i, 0 < q i) ∧ ∑ i, q i < 1},
          simplexQWeight β m q ∂volume) *
      ∫⁻ lam in orderedPosChamber (m + 1),
        φ (fun i ↦ lam (Fin.rev i)) *
          ENNReal.ofReal (laguerreBetaWeight β d lam) ∂volume := by
  classical
  have hmeas_pack :
      Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦ packXY p.1 p.2) := by
    refine measurable_pi_lambda _ fun k ↦ ?_
    simp only [packXY_def]; split_ifs
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd
  have hmeas_eig : Measurable fun v : Fin (2 * m + 1) → ℝ ↦
      (fun i : Fin (m + 1) ↦
        (isHermitian_bidiagGram (unpackEven v) (unpackOdd v)).eigenvalues₀
          ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩) := by
    have hcont_unpack :
        Continuous fun v : Fin (2 * m + 1) → ℝ ↦ (unpackEven v, unpackOdd v) :=
      Continuous.prodMk
        (continuous_pi fun i ↦ by simp_rw [unpackEven_def]; exact continuous_apply _)
        (continuous_pi fun j ↦ by simp_rw [unpackOdd_def]; exact continuous_apply _)
    have hcont_eig := continuous_eigenvalues₀_of_continuous
      (continuous_bidiagGram.comp hcont_unpack)
      (fun v ↦ isHermitian_bidiagGram (unpackEven v) (unpackOdd v))
    exact measurable_pi_lambda _ fun i ↦ (continuous_apply _).measurable.comp hcont_eig.measurable
  have hmeas_phi : Measurable fun v : Fin (2 * m + 1) → ℝ ↦
      φ (fun i ↦ (isHermitian_bidiagGram (unpackEven v) (unpackOdd v)).eigenvalues₀
        ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩) := hφ.comp hmeas_eig
  have hmeas_dens : Measurable (xyChiDensity β m d) :=
    Finset.measurable_prod _ fun k _ ↦ (measurable_chiPDF _ _).comp (measurable_pi_apply k)
  have hstep1 : ∫⁻ p, φ (fun i ↦ (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
          ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩)
        ∂(bidiagChiMeasure β m d) =
      ∫⁻ v in posOrthant (2 * m + 1),
        φ (fun i ↦ (isHermitian_bidiagGram (unpackEven v) (unpackOdd v)).eigenvalues₀
          ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩) *
          xyChiDensity β m d v ∂volume := by
    have hcomp : ∫⁻ p, φ (fun i ↦ (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
            ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩)
          ∂(bidiagChiMeasure β m d) =
        ∫⁻ v, φ (fun i ↦ (isHermitian_bidiagGram (unpackEven v) (unpackOdd v)).eigenvalues₀
          ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩)
          ∂((bidiagChiMeasure β m d).map (fun p ↦ packXY p.1 p.2)) := by
      rw [lintegral_map hmeas_phi hmeas_pack]
      refine lintegral_congr fun ⟨x, y⟩ ↦ ?_
      simp [unpackEven_packXY, unpackOdd_packXY]
    rw [hcomp, map_packXY_bidiagChiMeasure hβ m d,
      lintegral_withDensity_eq_lintegral_mul volume hmeas_dens hmeas_phi]
    rw [← lintegral_indicator (measurableSet_posOrthant (2 * m + 1))]
    refine lintegral_congr fun v ↦ ?_
    simp only [Pi.mul_apply]
    by_cases hv : v ∈ posOrthant (2 * m + 1)
    · rw [Set.indicator_of_mem hv, mul_comm]
    · rw [Set.indicator_of_notMem hv, xyChiDensity_eq_zero_of_not_mem hv, zero_mul]
  let F₁ : (Fin (2 * m + 1) → ℝ) → (Fin (2 * m + 1) → ℝ) := abToMoments ∘ xyToAB
  let F₂ : (Fin (2 * m + 1) → ℝ) → (Fin (2 * m + 1) → ℝ) := lamQToMoments
  let target : (Fin (2 * m + 1) → ℝ) → ℝ≥0∞ := fun u ↦
    φ (fun i ↦ unpackLam u (Fin.rev i)) *
      ENNReal.ofReal (xyChiConst β m d / (2 : ℝ) ^ (2 * m + 1)) *
      simplexQWeight β m (unpackQ u) *
      ENNReal.ofReal (laguerreBetaWeight β d (unpackLam u))
  let G : (Fin (2 * m + 1) → ℝ) → ℝ≥0∞ := fun M ↦
    if h : ∃ u ∈ lamQDomain m, F₂ u = M then
      target h.choose / ENNReal.ofReal |(lamQToMomentsJac h.choose).det|
    else 0
  have hF₁_cov : ∫⁻ M in F₁ '' posOrthant (2 * m + 1), G M ∂volume =
      ∫⁻ v in posOrthant (2 * m + 1),
        ENNReal.ofReal |((fderiv ℝ (abToMoments (m := m)) (xyToAB v)).comp
          (Matrix.toLin' (xyToABJac v)).toContinuousLinearMap).det| * G (F₁ v) ∂volume :=
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_posOrthant (2 * m + 1))
      (fun v _ ↦ (hasFDerivAt_xyToMoments v).hasFDerivWithinAt) (injOn_xyToMoments m) G
  have hF₂_cov : ∫⁻ M in F₂ '' lamQDomain m, G M ∂volume =
      ∫⁻ u in lamQDomain m,
        ENNReal.ofReal |((Matrix.toLin' (lamQToMomentsJac u)).toContinuousLinearMap).det| *
          G (F₂ u) ∂volume :=
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_lamQDomain m)
      (fun u _ ↦ (hasFDerivAt_lamQToMoments u).hasFDerivWithinAt) (injOn_lamQToMoments m) G
  have hLHS_congr : ∫⁻ v in posOrthant (2 * m + 1),
        φ (fun i ↦ (isHermitian_bidiagGram (unpackEven v) (unpackOdd v)).eigenvalues₀
          ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩) * xyChiDensity β m d v ∂volume =
      ∫⁻ v in posOrthant (2 * m + 1),
        ENNReal.ofReal |((fderiv ℝ (abToMoments (m := m)) (xyToAB v)).comp
          (Matrix.toLin' (xyToABJac v)).toContinuousLinearMap).det| * G (F₁ v) ∂volume := by
    refine setLIntegral_congr_fun (measurableSet_posOrthant (2 * m + 1)) fun v hv ↦ ?_
    obtain ⟨u, hu, hmom, heigC, hdet_lam, htrace, hkrylov⟩ := xyToMoments_spectral_data hv
    have hu' := (mem_lamQDomain).mp hu
    have hex : ∃ u' ∈ lamQDomain m, F₂ u' = F₁ v := ⟨u, hu, hmom.symm⟩
    have hchoose : hex.choose = u :=
      injOn_lamQToMoments m hex.choose_spec.1 hu (hex.choose_spec.2.trans hmom)
    have hGval : G (F₁ v) = target u / ENNReal.ofReal |(lamQToMomentsJac u).det| := by
      simp only [G, hex, ↓reduceDIte, hchoose]
    rw [hGval]
    have hdet2_pos : 0 < |(lamQToMomentsJac u).det| := by
      rw [abs_det_lamQToMomentsJac]
      exact mul_pos (Finset.prod_pos fun j _ ↦ abs_pos.mpr (hu'.2.2 j).ne')
        (pow_pos (vandermondeProd_pos_of_strictMono hu'.2.1) 4)
    have hdet1_pos : 0 < |((fderiv ℝ (abToMoments (m := m)) (xyToAB v)).comp
        (Matrix.toLin' (xyToABJac v)).toContinuousLinearMap).det| := by
      rw [det_fderiv_xyToMoments]
      simp only [unpackEven_def, unpackOdd_def]
      have hv' := mem_posOrthant.mp hv
      refine abs_pos.mpr (mul_pos (mul_pos (mul_pos (by positivity)
        (Finset.prod_pos fun i _ ↦ hv' ⟨2 * i.val, by omega⟩))
        (Finset.prod_pos fun j _ ↦ hv' ⟨2 * j.castSucc.val, by omega⟩))
        (Finset.prod_pos fun j _ ↦ pow_pos (mul_pos (hv' _) (hv' _)) _)).ne'
    have hratio := xyChiDensityReal_mul_det_ratio hβ (d := d) hv hu hdet_lam htrace hkrylov
    have hchi_eq : xyChiDensityReal β m d v =
        |((fderiv ℝ (abToMoments (m := m)) (xyToAB v)).comp
          (Matrix.toLin' (xyToABJac v)).toContinuousLinearMap).det| *
        ((xyChiConst β m d / (2 : ℝ) ^ (2 * m + 1)) *
          (∏ j : Fin (m + 1), (qFull u j) ^ ((β : ℝ) / 2 - 1)) *
          laguerreBetaWeight β d (unpackLam u) / |(lamQToMomentsJac u).det|) := by
      have h1 : xyChiDensityReal β m d v /
          |((fderiv ℝ (abToMoments (m := m)) (xyToAB v)).comp
            (Matrix.toLin' (xyToABJac v)).toContinuousLinearMap).det| =
          (xyChiConst β m d / (2 : ℝ) ^ (2 * m + 1)) *
            (∏ j : Fin (m + 1), (qFull u j) ^ ((β : ℝ) / 2 - 1)) *
            laguerreBetaWeight β d (unpackLam u) / |(lamQToMomentsJac u).det| :=
        eq_div_of_mul_eq hdet2_pos.ne' hratio
      rw [← h1, mul_div_cancel₀ _ hdet1_pos.ne']
    have hC_nn : 0 ≤ xyChiConst β m d / (2 : ℝ) ^ (2 * m + 1) :=
      div_nonneg (xyChiConst_pos hβ m d).le (by positivity)
    have hq_nn : 0 ≤ ∏ j : Fin (m + 1), (qFull u j) ^ ((β : ℝ) / 2 - 1) :=
      Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hu'.2.2 j).le _
    have hlam_nn : 0 ≤ laguerreBetaWeight β d (unpackLam u) :=
      laguerreBetaWeight_nonneg (mem_posOrthant.mpr fun j ↦
        lt_of_lt_of_le hu'.1 (hu'.2.1.monotone (Fin.zero_le j)))
    have hfun_eq : (fun i : Fin (m + 1) ↦
        (isHermitian_bidiagGram (unpackEven v) (unpackOdd v)).eigenvalues₀
          ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩) =
        (fun i ↦ unpackLam u (Fin.rev i)) := funext heigC
    rw [hfun_eq, xyChiDensity_eq_ofReal, hchi_eq, ENNReal.ofReal_mul hdet1_pos.le,
      ENNReal.ofReal_div_of_pos hdet2_pos, ENNReal.ofReal_mul (mul_nonneg hC_nn hq_nn),
      ENNReal.ofReal_mul hC_nn, ← simplexQWeight_unpackQ]
    simp only [target, div_eq_mul_inv]
    ring
  have hRHS_congr : ∫⁻ u in lamQDomain m,
        ENNReal.ofReal |((Matrix.toLin' (lamQToMomentsJac u)).toContinuousLinearMap).det| *
          G (F₂ u) ∂volume =
      ∫⁻ u in lamQDomain m, target u ∂volume := by
    refine setLIntegral_congr_fun (measurableSet_lamQDomain m) fun u hu ↦ ?_
    have hu' := (mem_lamQDomain).mp hu
    have hex : ∃ u' ∈ lamQDomain m, F₂ u' = F₂ u := ⟨u, hu, rfl⟩
    have hchoose : hex.choose = u :=
      injOn_lamQToMoments m hex.choose_spec.1 hu hex.choose_spec.2
    have hGval : G (F₂ u) = target u / ENNReal.ofReal |(lamQToMomentsJac u).det| := by
      simp only [G, hex, ↓reduceDIte, hchoose]
    have hdet2_pos : 0 < |(lamQToMomentsJac u).det| := by
      rw [abs_det_lamQToMomentsJac]
      exact mul_pos (Finset.prod_pos fun j _ ↦ abs_pos.mpr (hu'.2.2 j).ne')
        (pow_pos (vandermondeProd_pos_of_strictMono hu'.2.1) 4)
    rw [det_toLin'_toContinuousLinearMap, hGval, div_eq_mul_inv, mul_comm (target u),
      ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hdet2_pos).ne'
        ENNReal.ofReal_ne_top, one_mul]
  have heq_target : ∫⁻ p, φ (fun i ↦ (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
          ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩)
        ∂(bidiagChiMeasure β m d) = ∫⁻ u in lamQDomain m, target u ∂volume := by
    rw [hstep1, hLHS_congr, ← hF₁_cov, image_xyToMoments_eq_image_lamQToMoments m,
      hF₂_cov, hRHS_congr]
  rw [heq_target]
  have htarget_split : ∀ u : Fin (2 * m + 1) → ℝ,
      target u =
        (φ (fun i ↦ unpackLam u (Fin.rev i)) *
          ENNReal.ofReal (laguerreBetaWeight β d (unpackLam u))) *
        (ENNReal.ofReal (xyChiConst β m d / (2 : ℝ) ^ (2 * m + 1)) *
          simplexQWeight β m (unpackQ u)) := fun u ↦ by
    simp only [target]; ring
  simp_rw [htarget_split]
  have hmeas_rev :
      Measurable fun lam : Fin (m + 1) → ℝ ↦ fun i : Fin (m + 1) ↦ lam (Fin.rev i) :=
    measurable_pi_lambda _ fun i ↦ measurable_pi_apply (Fin.rev i)
  rw [lintegral_lamQDomain_factor
    (fun lam ↦ φ (fun i ↦ lam (Fin.rev i)) * ENNReal.ofReal (laguerreBetaWeight β d lam))
    (fun q ↦ ENNReal.ofReal (xyChiConst β m d / (2 : ℝ) ^ (2 * m + 1)) * simplexQWeight β m q)
    ((hφ.comp hmeas_rev).mul
      (ENNReal.measurable_ofReal.comp (measurable_laguerreBetaWeight β d _)))
    (measurable_const.mul (measurable_simplexQWeight β m)),
    lintegral_const_mul _ (measurable_simplexQWeight β m), mul_comm]

/-- **Dumitriu--Edelman ordered joint eigenvalue law**: for every Dyson index `β ≥ 1`, matrix
size `m + 1`, excess `d`, and measurable `φ : (Fin (m + 1) → ℝ) → ℝ≥0∞`, the expectation of
`φ` of the decreasing eigenvalues of `bidiagGram x y` under `bidiagChiMeasure β m d` equals
the normalized Laguerre β-ensemble integral over the ordered positive Weyl chamber
`orderedPosChamber (m + 1)`. The ordered partition function is strictly positive and finite. -/
theorem lintegral_bidiagChiMeasure_ordered {β : ℕ} (hβ : 1 ≤ β) (m d : ℕ)
    {φ : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hφ : Measurable φ) :
    let Z := ∫⁻ lam in orderedPosChamber (m + 1),
      ENNReal.ofReal (laguerreBetaWeight β d lam) ∂volume
    0 < Z ∧ Z ≠ ⊤ ∧
    ∫⁻ p, φ (fun i ↦ (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
          ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩)
        ∂(bidiagChiMeasure β m d) =
      (∫⁻ lam in orderedPosChamber (m + 1),
        φ (fun i ↦ lam (Fin.rev i)) *
          ENNReal.ofReal (laguerreBetaWeight β d lam) ∂volume) / Z := by
  intro Z
  set C := ENNReal.ofReal (xyChiConst β m d / (2 : ℝ) ^ (2 * m + 1)) *
    ∫⁻ q in {q : Fin m → ℝ | (∀ i, 0 < q i) ∧ ∑ i, q i < 1},
      simplexQWeight β m q ∂volume
  have h1 := lintegral_bidiagChiMeasure_ordered_aux hβ m d (φ := fun _ ↦ 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one, one_mul] at h1
  change 1 = C * Z at h1
  have hZ_ne0 : Z ≠ 0 := by intro h0; rw [h0, mul_zero] at h1; exact one_ne_zero h1
  have hC_ne0 : C ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; exact one_ne_zero h1
  have hZ_netop : Z ≠ ⊤ := by
    intro htop; rw [htop, ENNReal.mul_top hC_ne0] at h1; exact ENNReal.one_ne_top h1
  have hC_eq : C = Z⁻¹ := by
    have h := congr_arg (· * Z⁻¹) h1.symm
    rw [mul_assoc, ENNReal.mul_inv_cancel hZ_ne0 hZ_netop, mul_one, one_mul] at h
    exact h
  refine ⟨pos_iff_ne_zero.mpr hZ_ne0, hZ_netop, ?_⟩
  rw [lintegral_bidiagChiMeasure_ordered_aux hβ m d hφ]
  change C * _ = _ / Z
  rw [hC_eq, div_eq_mul_inv, mul_comm]

end OrderedJointLaw

/-! ### Weyl-chamber symmetrization and symmetric Laguerre β-ensemble law -/

section WeylSymmetrization

private lemma volume_diag_eq_zero (n : ℕ) :
    volume {x : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ x i = x j} = 0 := by
  have hunion : {x : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ x i = x j} =
      ⋃ i : Fin n, ⋃ j ∈ Finset.univ.erase i, {x : Fin n → ℝ | x i = x j} := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨i, j, hne, heq⟩ ↦ ⟨i, j, hne.symm, heq⟩,
      fun ⟨i, j, hne, heq⟩ ↦ ⟨i, j, hne.symm, heq⟩⟩
  rw [hunion]
  refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
    measure_iUnion_null fun hj ↦ ?_
  have hij : j ≠ i := (Finset.mem_erase.mp hj).1
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  have hset : {x : Fin n → ℝ | x i = x j} = (LinearMap.ker L : Set (Fin n → ℝ)) := by
    ext x; simp [L, sub_eq_zero]
  rw [hset]
  refine MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker L) ?_
  intro htop
  have hmem : Pi.single i (1 : ℝ) ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
  simp [L, hij] at hmem

private lemma strictMono_perm_eq_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : StrictMono σ) :
    σ = 1 := by
  have hle : ∀ i : Fin n, i.val ≤ (σ i).val := by
    intro i
    induction h : i.val generalizing i with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        have hk : k < n := by omega
        have hlt : (⟨k, hk⟩ : Fin n) < i := by change k < i.val; omega
        have hstep := hσ hlt
        have hprev := ih ⟨k, hk⟩ rfl
        have : (σ ⟨k, hk⟩).val < (σ i).val := hstep
        omega
  have hsum : ∑ i : Fin n, (σ i).val = ∑ i : Fin n, i.val :=
    Equiv.sum_comp σ (fun i : Fin n ↦ i.val)
  refine Equiv.ext fun i ↦ ?_
  by_contra hne
  have hne' : σ i ≠ i := hne
  have hgt : i.val < (σ i).val := lt_of_le_of_ne (hle i) (fun h ↦ hne' (Fin.ext h.symm))
  have hlt_sum : ∑ k : Fin n, k.val < ∑ k : Fin n, (σ k).val :=
    Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨i, Finset.mem_univ i, hgt⟩
  omega

/-- For any measurable permutation-invariant integrand `ψ : (Fin n → ℝ) → ℝ≥0∞`, the integral
over the full positive orthant `posOrthant n` equals `n! *` the integral over the ordered
positive Weyl chamber `orderedPosChamber n`. -/
theorem lintegral_posOrthant_eq_factorial_mul_ordered {n : ℕ}
    {ψ : (Fin n → ℝ) → ℝ≥0∞} (hψ : Measurable ψ)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), ψ (x ∘ σ) = ψ x) :
    ∫⁻ x in posOrthant n, ψ x ∂volume =
      (n.factorial : ℝ≥0∞) * ∫⁻ x in orderedPosChamber n, ψ x ∂volume := by
  let D : Set (Fin n → ℝ) := {x | ∃ i j : Fin n, i ≠ j ∧ x i = x j}
  let chamber : Equiv.Perm (Fin n) → Set (Fin n → ℝ) :=
    fun σ ↦ (fun x : Fin n → ℝ ↦ x ∘ σ) ⁻¹' orderedPosChamber n
  have hch_meas : ∀ σ : Equiv.Perm (Fin n), MeasurableSet (chamber σ) := fun σ ↦
    (measurableSet_orderedPosChamber n).preimage
      (measurable_pi_lambda _ fun i ↦ measurable_pi_apply (σ i))
  have hdisj :
      Pairwise fun σ₁ σ₂ : Equiv.Perm (Fin n) ↦ Disjoint (chamber σ₁) (chamber σ₂) := by
    intro σ₁ σ₂ hne
    rw [Set.disjoint_left]
    intro x h1 h2
    have hsm1 : StrictMono (x ∘ σ₁) := (mem_orderedPosChamber.mp h1).2
    have hsm2 : StrictMono (x ∘ σ₂) := (mem_orderedPosChamber.mp h2).2
    have hmono_comp : StrictMono (σ₂.trans σ₁.symm) := fun a b hab ↦ by
      have hlt : x (σ₂ a) < x (σ₂ b) := hsm2 hab
      have hrew :
          x (σ₁ ((σ₂.trans σ₁.symm) a)) < x (σ₁ ((σ₂.trans σ₁.symm) b)) := by
        simpa [Equiv.trans_apply] using hlt
      exact hsm1.lt_iff_lt.mp hrew
    have h1eq := strictMono_perm_eq_one hmono_comp
    apply hne
    refine Equiv.ext fun i ↦ ?_
    have hval := Equiv.congr_fun h1eq i
    simp only [Equiv.trans_apply, Equiv.Perm.coe_one, id_eq] at hval
    exact ((Equiv.symm_apply_eq σ₁).mp hval).symm
  have hunion : posOrthant n \ D = ⋃ σ : Equiv.Perm (Fin n), chamber σ := by
    ext x
    simp only [Set.mem_sdiff, mem_posOrthant, D, Set.mem_ofPred, not_exists, not_and,
      Set.mem_iUnion, chamber, Set.mem_preimage, mem_orderedPosChamber]
    constructor
    · rintro ⟨hpos, hinj⟩
      refine ⟨Tuple.sort x, fun i ↦ hpos (Tuple.sort x i), ?_⟩
      refine (Tuple.monotone_sort x).strictMono_of_injective fun i j heq ↦ ?_
      by_contra hne
      exact hinj (Tuple.sort x i) (Tuple.sort x j) ((Tuple.sort x).injective.ne hne) heq
    · rintro ⟨σ, hpos, hsm⟩
      refine ⟨fun i ↦ by simpa using hpos (σ.symm i), fun i j hne heq ↦ hne ?_⟩
      have h1 : x (σ (σ.symm i)) = x (σ (σ.symm j)) := by simpa using heq
      have h2 := hsm.injective h1
      simpa using congr_arg σ h2
  have hvolD : volume D = 0 := volume_diag_eq_zero n
  have hae : (posOrthant n : Set (Fin n → ℝ)) =ᵐ[volume] posOrthant n \ D := by
    refine ae_eq_set.mpr ⟨?_, measure_mono_null (fun x hx ↦ hx.2 hx.1.1) measure_empty⟩
    have hsub : posOrthant n \ (posOrthant n \ D) ⊆ D := fun x hx ↦ by
      by_contra hnot; exact hx.2 ⟨hx.1, hnot⟩
    exact measure_mono_null hsub hvolD
  have hperm_eq : ∀ σ : Equiv.Perm (Fin n),
      ∫⁻ x in chamber σ, ψ x ∂volume =
        ∫⁻ x in orderedPosChamber n, ψ x ∂volume := fun σ ↦ by
    have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm
    have he_eq : ∀ x : Fin n → ℝ, e x = x ∘ σ := fun x ↦ by
      funext i
      simpa [e, MeasurableEquiv.coe_piCongrLeft] using
        Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ ℝ) σ.symm x (σ i)
    have hmeas_ind : Measurable ((orderedPosChamber n).indicator ψ) :=
      hψ.indicator (measurableSet_orderedPosChamber n)
    calc ∫⁻ x in chamber σ, ψ x ∂volume
        = ∫⁻ x, (chamber σ).indicator ψ x ∂volume :=
            (lintegral_indicator (hch_meas σ) _).symm
      _ = ∫⁻ x, (orderedPosChamber n).indicator ψ (e x) ∂volume := by
          refine lintegral_congr fun x ↦ ?_
          rw [he_eq x]
          by_cases hx : x ∘ σ ∈ orderedPosChamber n
          · have hx' : x ∈ chamber σ := hx
            rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, hsymm σ x]
          · have hx' : x ∉ chamber σ := hx
            rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
      _ = ∫⁻ y, (orderedPosChamber n).indicator ψ y ∂volume := hmp.lintegral_comp hmeas_ind
      _ = ∫⁻ y in orderedPosChamber n, ψ y ∂volume :=
          lintegral_indicator (measurableSet_orderedPosChamber n) _
  calc ∫⁻ x in posOrthant n, ψ x ∂volume
      = ∫⁻ x in posOrthant n \ D, ψ x ∂volume := setLIntegral_congr hae
    _ = ∫⁻ x in ⋃ σ : Equiv.Perm (Fin n), chamber σ, ψ x ∂volume := by rw [hunion]
    _ = ∑' σ : Equiv.Perm (Fin n), ∫⁻ x in chamber σ, ψ x ∂volume :=
        lintegral_iUnion hch_meas hdisj _
    _ = ∑ σ : Equiv.Perm (Fin n), ∫⁻ x in orderedPosChamber n, ψ x ∂volume := by
        rw [tsum_fintype]
        exact Finset.sum_congr rfl fun σ _ ↦ hperm_eq σ
    _ = (n.factorial : ℝ≥0∞) * ∫⁻ x in orderedPosChamber n, ψ x ∂volume := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **Dumitriu--Edelman symmetric joint eigenvalue law**: for every Dyson index `β ≥ 1`, matrix
size `m + 1`, excess `d`, and measurable permutation-invariant
`φ : (Fin (m + 1) → ℝ) → ℝ≥0∞`, the expectation of `φ` of the eigenvalues of `bidiagGram x y`
under `bidiagChiMeasure β m d` equals the normalized symmetric Laguerre β-ensemble integral
over `posOrthant (m + 1)`. -/
theorem lintegral_bidiagChiMeasure_symm {β : ℕ} (hβ : 1 ≤ β) (m d : ℕ)
    {φ : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    (hφ_symm : ∀ (σ : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1) → ℝ),
      φ (x ∘ σ) = φ x) :
    let Z := ∫⁻ x in posOrthant (m + 1), ENNReal.ofReal (laguerreBetaWeight β d x) ∂volume
    0 < Z ∧ Z ≠ ⊤ ∧
    ∫⁻ p, φ (fun i ↦ (isHermitian_bidiagGram p.1 p.2).eigenvalues₀
          ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩)
        ∂(bidiagChiMeasure β m d) =
      (∫⁻ x in posOrthant (m + 1),
        φ x * ENNReal.ofReal (laguerreBetaWeight β d x) ∂volume) / Z := by
  intro Z
  obtain ⟨hZ0_pos, hZ0_top, hord⟩ := lintegral_bidiagChiMeasure_ordered hβ m d hφ
  set Z₀ := ∫⁻ lam in orderedPosChamber (m + 1),
    ENNReal.ofReal (laguerreBetaWeight β d lam) ∂volume
  have hZ_eq : Z = ((m + 1).factorial : ℝ≥0∞) * Z₀ :=
    lintegral_posOrthant_eq_factorial_mul_ordered
      (ENNReal.measurable_ofReal.comp (measurable_laguerreBetaWeight β d (m + 1)))
      (fun σ x ↦ by rw [laguerreBetaWeight_comp_perm])
  have hfac_ne0 : ((m + 1).factorial : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_top : ((m + 1).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hnum_eq : ∫⁻ x in posOrthant (m + 1),
        φ x * ENNReal.ofReal (laguerreBetaWeight β d x) ∂volume =
      ((m + 1).factorial : ℝ≥0∞) *
        ∫⁻ lam in orderedPosChamber (m + 1),
          φ (fun i ↦ lam (Fin.rev i)) *
            ENNReal.ofReal (laguerreBetaWeight β d lam) ∂volume := by
    have hmeas_prod : Measurable fun x : Fin (m + 1) → ℝ ↦
        φ x * ENNReal.ofReal (laguerreBetaWeight β d x) :=
      hφ.mul (ENNReal.measurable_ofReal.comp (measurable_laguerreBetaWeight β d (m + 1)))
    have h1 := lintegral_posOrthant_eq_factorial_mul_ordered hmeas_prod
      (fun σ x ↦ by rw [hφ_symm σ x, laguerreBetaWeight_comp_perm])
    rw [h1]
    congr 1
    refine setLIntegral_congr_fun (measurableSet_orderedPosChamber (m + 1)) fun lam _ ↦ ?_
    let revPerm : Equiv.Perm (Fin (m + 1)) :=
      Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩
    have hrev : (fun i : Fin (m + 1) ↦ lam (Fin.rev i)) = lam ∘ revPerm := rfl
    rw [hrev, hφ_symm revPerm lam]
  refine ⟨by rw [hZ_eq]; exact ENNReal.mul_pos hfac_ne0 hZ0_pos.ne',
    by rw [hZ_eq]; exact ENNReal.mul_ne_top hfac_top hZ0_top, ?_⟩
  rw [hord, hnum_eq, hZ_eq, ENNReal.mul_div_mul_left _ _ hfac_ne0 hfac_top]

end WeylSymmetrization

end ProbabilityTheory

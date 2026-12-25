module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Compat.MatrixMeasurable
public import PaperLib.Compat.WishartSupport

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurable Householder Reflections and Gaussian Matrix Invariance

This module provides measurable Householder reflections over `RCLike 𝕜` (`ℝ` or `ℂ`), standard
real and complex i.i.d. Gaussian vector and matrix measures, unitary/orthogonal invariance, Chi
Euclidean-norm pushforwards, Fubini random unitary rotations, and row/column block splittings.

## Main declarations

* `ProbabilityTheory.vecL2Norm`, `ProbabilityTheory.householderUnit`,
  `ProbabilityTheory.householderUnit_mulVec`, `ProbabilityTheory.conjTranspose_mul_householderUnit`,
  `ProbabilityTheory.measurable_householderUnit`: measurable unitary/orthogonal Householder
  reflection sending any `v : Fin m → 𝕜` to `‖v‖₂ • e₀`.
* `ProbabilityTheory.stdRealMatrixMeasure`, `ProbabilityTheory.stdComplexGaussian`,
  `ProbabilityTheory.stdComplexMatrixMeasure`, `ProbabilityTheory.matMeasure`: standard Gaussian
  matrix measures.
* `ProbabilityTheory.map_mulVec_stdRealVecMeasure`,
  `ProbabilityTheory.map_mulVec_stdComplexVecMeasure`,
  `ProbabilityTheory.map_vecL2Norm_stdRealVecMeasure`,
  `ProbabilityTheory.map_vecL2Norm_stdComplexVecMeasure`: orthogonal/unitary invariance and Chi
  radius pushforwards.
* `ProbabilityTheory.map_prod_snd_mul_right`, `ProbabilityTheory.map_prod_snd_mul_left`,
  `ProbabilityTheory.map_splitRow0_matMeasure`, `ProbabilityTheory.map_splitCol0_matMeasure`:
  Fubini random rotations and row/column splittings for Dumitriu--Edelman bidiagonalization.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace ProbabilityTheory

/-! ### Measurable Householder reflections over `ℝ` and `ℂ` -/

section Householder

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Euclidean `ℓ²`-norm `√(∑ i, ‖v i‖ ^ 2)` of a coordinate vector `v : Fin m → 𝕜`. -/
def vecL2Norm {m : ℕ} (v : Fin m → 𝕜) : ℝ :=
  Real.sqrt (∑ i : Fin m, ‖v i‖ ^ 2)

/-- Definitional expansion of `ProbabilityTheory.vecL2Norm`. -/
theorem vecL2Norm_def {m : ℕ} (v : Fin m → 𝕜) :
    vecL2Norm v = Real.sqrt (∑ i : Fin m, ‖v i‖ ^ 2) := (rfl)

/-- `vecL2Norm v` is always nonnegative. -/
theorem vecL2Norm_nonneg {m : ℕ} (v : Fin m → 𝕜) : 0 ≤ vecL2Norm v :=
  Real.sqrt_nonneg _

/-- The square of `vecL2Norm v` equals `∑ i, ‖v i‖ ^ 2`. -/
theorem vecL2Norm_sq {m : ℕ} (v : Fin m → 𝕜) :
    vecL2Norm v ^ 2 = ∑ i : Fin m, ‖v i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `vecL2Norm v = 0` if and only if `v = 0`. -/
theorem vecL2Norm_eq_zero {m : ℕ} {v : Fin m → 𝕜} : vecL2Norm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : Fin m, ‖v i‖ ^ 2 = 0 := by
      have := congrArg (· ^ 2) h
      simpa [vecL2Norm_sq] using this
    ext i
    have hi : ‖v i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖v j‖).mp hsq i (Finset.mem_univ i)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hi)
  · rintro rfl; simp [vecL2Norm_def]

/-- `vecL2Norm v` agrees with the norm in `EuclideanSpace 𝕜 (Fin m)`. -/
theorem vecL2Norm_eq_euclideanNorm {m : ℕ} (v : Fin m → 𝕜) :
    vecL2Norm v = ‖WithLp.toLp 2 v‖ := by
  rw [vecL2Norm_def, EuclideanSpace.norm_eq]

/-- Measurable unit phase aligning `a : 𝕜` with `|a|`: returns `a / ‖a‖` when `a ≠ 0` and `1`
otherwise. -/
def unitPhase (a : 𝕜) : 𝕜 :=
  if a = 0 then 1 else ((‖a‖ : 𝕜)⁻¹) * a

/-- Definitional expansion of `ProbabilityTheory.unitPhase`. -/
theorem unitPhase_def (a : 𝕜) :
    unitPhase a = if a = 0 then 1 else ((‖a‖ : 𝕜)⁻¹) * a := (rfl)

/-- `star (unitPhase a) * unitPhase a = 1`. -/
theorem star_unitPhase_mul (a : 𝕜) : star (unitPhase a) * unitPhase a = 1 := by
  rw [unitPhase_def]
  split_ifs with ha
  · simp
  · have hpos : (‖a‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr ha
    have hkc : (‖a‖ : 𝕜) ≠ 0 := by exact_mod_cast hpos
    have hmul : star a * a = ((‖a‖ : 𝕜) ^ 2) := by
      rw [RCLike.star_def, RCLike.conj_mul]
    rw [star_mul', RCLike.star_def, map_inv₀, RCLike.conj_ofReal, ← RCLike.star_def]
    calc ((‖a‖ : 𝕜)⁻¹ * star a) * ((‖a‖ : 𝕜)⁻¹ * a)
        = (star a * a) * ((‖a‖ : 𝕜)⁻¹ * (‖a‖ : 𝕜)⁻¹) := by ring
      _ = ((‖a‖ : 𝕜) ^ 2) * ((‖a‖ : 𝕜)⁻¹ * (‖a‖ : 𝕜)⁻¹) := by rw [hmul]
      _ = 1 := by field_simp [hkc]

/-- `star (unitPhase a) * a = ‖a‖`. -/
theorem star_unitPhase_mul_self (a : 𝕜) : star (unitPhase a) * a = (‖a‖ : 𝕜) := by
  rw [unitPhase_def]
  split_ifs with ha
  · simp [ha]
  · have hpos : (‖a‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr ha
    have hkc : (‖a‖ : 𝕜) ≠ 0 := by exact_mod_cast hpos
    have hmul : star a * a = ((‖a‖ : 𝕜) ^ 2) := by
      rw [RCLike.star_def, RCLike.conj_mul]
    rw [star_mul', RCLike.star_def, map_inv₀, RCLike.conj_ofReal, ← RCLike.star_def]
    calc ((‖a‖ : 𝕜)⁻¹ * star a) * a = (star a * a) * (‖a‖ : 𝕜)⁻¹ := by ring
      _ = ((‖a‖ : 𝕜) ^ 2) * (‖a‖ : 𝕜)⁻¹ := by rw [hmul]
      _ = (‖a‖ : 𝕜) := by field_simp [hkc]

/-- Measurable unitary (resp. orthogonal) Householder matrix `U(v)` mapping `v : Fin (m + 1) → 𝕜`
to `(vecL2Norm v : 𝕜) • Pi.single 0 1`. -/
def householderUnit {m : ℕ} (v : Fin (m + 1) → 𝕜) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  if v = 0 then 1
  else
    let r : ℝ := vecL2Norm v
    let α : 𝕜 := unitPhase (v 0)
    let u : Fin (m + 1) → 𝕜 := v + (α * (r : 𝕜)) • Pi.single (0 : Fin (m + 1)) (1 : 𝕜)
    let β : 𝕜 := ((2 * r * (r + ‖v 0‖) : ℝ) : 𝕜)⁻¹
    (-star α) • ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) -
      (2 : 𝕜) • (β • Matrix.vecMulVec u (star u)))

/-- Definitional expansion of `ProbabilityTheory.householderUnit`. -/
theorem householderUnit_def {m : ℕ} (v : Fin (m + 1) → 𝕜) :
    householderUnit v =
      if v = 0 then 1
      else
        let r : ℝ := vecL2Norm v
        let α : 𝕜 := unitPhase (v 0)
        let u : Fin (m + 1) → 𝕜 := v + (α * (r : 𝕜)) • Pi.single (0 : Fin (m + 1)) (1 : 𝕜)
        let β : 𝕜 := ((2 * r * (r + ‖v 0‖) : ℝ) : 𝕜)⁻¹
        (-star α) • ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) -
          (2 : 𝕜) • (β • Matrix.vecMulVec u (star u))) := (rfl)

private lemma star_dotProduct_self_eq_vecL2Norm_sq {m : ℕ} (v : Fin m → 𝕜) :
    star v ⬝ᵥ v = ((vecL2Norm v ^ 2 : ℝ) : 𝕜) := by
  rw [vecL2Norm_sq, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]

private lemma householder_u_inner {m : ℕ} {v : Fin (m + 1) → 𝕜} :
    let r : ℝ := vecL2Norm v
    let α : 𝕜 := unitPhase (v 0)
    let u : Fin (m + 1) → 𝕜 := v + (α * (r : 𝕜)) • Pi.single (0 : Fin (m + 1)) (1 : 𝕜)
    star u ⬝ᵥ v = ((r * (r + ‖v 0‖) : ℝ) : 𝕜) ∧
      star u ⬝ᵥ u = ((2 * r * (r + ‖v 0‖) : ℝ) : 𝕜) := by
  intro r α u
  have he0 : ∀ w : Fin (m + 1) → 𝕜,
      star (Pi.single (0 : Fin (m + 1)) (1 : 𝕜)) ⬝ᵥ w = w 0 := fun w ↦ by
    simp [dotProduct, Pi.single_apply]
  have he0_r : ∀ w : Fin (m + 1) → 𝕜,
      w ⬝ᵥ Pi.single (0 : Fin (m + 1)) (1 : 𝕜) = w 0 := fun w ↦ by
    simp [dotProduct, Pi.single_apply]
  have hstar_u : star u =
      star v + (star α * (r : 𝕜)) • star (Pi.single (0 : Fin (m + 1)) (1 : 𝕜)) := by
    ext i
    simp only [u, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul',
      RCLike.star_def, RCLike.conj_ofReal]
  have huv : star u ⬝ᵥ v = ((r * (r + ‖v 0‖) : ℝ) : 𝕜) := by
    rw [hstar_u, add_dotProduct, smul_dotProduct, he0, star_dotProduct_self_eq_vecL2Norm_sq,
      smul_eq_mul]
    have hαv : star α * v 0 = (‖v 0‖ : 𝕜) := star_unitPhase_mul_self (v 0)
    calc ((r ^ 2 : ℝ) : 𝕜) + (star α * (r : 𝕜)) * v 0
        = (r : 𝕜) * (r : 𝕜) + (r : 𝕜) * (star α * v 0) := by push_cast; ring
      _ = (r : 𝕜) * (r : 𝕜) + (r : 𝕜) * (‖v 0‖ : 𝕜) := by rw [hαv]
      _ = ((r * (r + ‖v 0‖) : ℝ) : 𝕜) := by push_cast; ring
  have hvu : star v ⬝ᵥ (Pi.single (0 : Fin (m + 1)) (1 : 𝕜)) = star (v 0) := by
    simp [Pi.star_apply]
  have hαstar : star (v 0) * α = (‖v 0‖ : 𝕜) := by
    have h := congrArg star (star_unitPhase_mul_self (v 0))
    have hs : star (star α * v 0) = star (v 0) * α := by
      rw [star_mul', star_star, mul_comm]
    rw [hs, RCLike.star_def, RCLike.conj_ofReal] at h
    exact h
  have huu : star u ⬝ᵥ u = ((2 * r * (r + ‖v 0‖) : ℝ) : 𝕜) := by
    rw [dotProduct_add, huv, dotProduct_smul, hstar_u, add_dotProduct, smul_dotProduct,
      hvu, he0_r, Pi.star_apply, Pi.single_eq_same, star_one, smul_eq_mul, smul_eq_mul, mul_one]
    have hα1 : star α * α = 1 := star_unitPhase_mul (v 0)
    calc ((r * (r + ‖v 0‖) : ℝ) : 𝕜) + (α * (r : 𝕜)) * (star (v 0) + star α * (r : 𝕜))
        = ((r * (r + ‖v 0‖) : ℝ) : 𝕜) + (r : 𝕜) * (star (v 0) * α) +
            (star α * α) * ((r : 𝕜) * (r : 𝕜)) := by ring
      _ = ((r * (r + ‖v 0‖) : ℝ) : 𝕜) + (r : 𝕜) * (‖v 0‖ : 𝕜) + 1 * ((r : 𝕜) * (r : 𝕜)) := by
            rw [hαstar, hα1]
      _ = ((2 * r * (r + ‖v 0‖) : ℝ) : 𝕜) := by push_cast; ring
  exact ⟨huv, huu⟩

/-- `householderUnit v` maps `v` to `(vecL2Norm v : 𝕜) • Pi.single 0 1`. -/
theorem householderUnit_mulVec {m : ℕ} (v : Fin (m + 1) → 𝕜) :
    (householderUnit v) *ᵥ v = ((vecL2Norm v : ℝ) : 𝕜) • Pi.single (0 : Fin (m + 1)) (1 : 𝕜) := by
  rw [householderUnit_def]
  split_ifs with hv
  · subst hv; simp [vecL2Norm_def]
  · set r : ℝ := vecL2Norm v
    set α : 𝕜 := unitPhase (v 0)
    set u : Fin (m + 1) → 𝕜 := v + (α * (r : 𝕜)) • Pi.single (0 : Fin (m + 1)) (1 : 𝕜)
    set d : ℝ := 2 * r * (r + ‖v 0‖)
    have hr_pos : 0 < r :=
      lt_of_le_of_ne (vecL2Norm_nonneg v) (Ne.symm (mt vecL2Norm_eq_zero.mp hv))
    have hd_pos : 0 < d := by positivity
    have hdk : (d : 𝕜) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have ⟨huv, _⟩ := householder_u_inner (v := v)
    have hmv : Matrix.vecMulVec u (star u) *ᵥ v = (star u ⬝ᵥ v) • u := by
      ext i
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, Pi.star_apply,
        smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, hmv, huv, smul_smul, smul_smul]
    have hcoeff : (2 : 𝕜) * (d : 𝕜)⁻¹ * ((r * (r + ‖v 0‖) : ℝ) : 𝕜) = 1 := by
      have hd_eq : (d : 𝕜) = (2 : 𝕜) * ((r * (r + ‖v 0‖) : ℝ) : 𝕜) := by
        dsimp only [d]; push_cast; ring
      rw [hd_eq] at hdk ⊢
      have hne : ((r * (r + ‖v 0‖) : ℝ) : 𝕜) ≠ 0 := by
        have : 0 < r * (r + ‖v 0‖) := by positivity
        exact_mod_cast this.ne'
      field_simp [hne]
    rw [hcoeff, one_smul]
    have hsub : v - u = -((α * (r : 𝕜)) • Pi.single (0 : Fin (m + 1)) (1 : 𝕜)) := by
      simp [u]
    rw [hsub, smul_neg, neg_smul, neg_neg, smul_smul]
    have hα1 : star α * α = 1 := star_unitPhase_mul (v 0)
    rw [← mul_assoc, hα1, one_mul]

/-- `householderUnit v` is unitary: `(householderUnit v)ᴴ * householderUnit v = 1`. -/
theorem conjTranspose_mul_householderUnit {m : ℕ} (v : Fin (m + 1) → 𝕜) :
    (householderUnit v)ᴴ * householderUnit v = 1 := by
  rw [householderUnit_def]
  split_ifs with hv
  · simp
  · set r : ℝ := vecL2Norm v
    set α : 𝕜 := unitPhase (v 0)
    set u : Fin (m + 1) → 𝕜 := v + (α * (r : 𝕜)) • Pi.single (0 : Fin (m + 1)) (1 : 𝕜)
    set d : ℝ := 2 * r * (r + ‖v 0‖)
    have hr_pos : 0 < r :=
      lt_of_le_of_ne (vecL2Norm_nonneg v) (Ne.symm (mt vecL2Norm_eq_zero.mp hv))
    have hd_pos : 0 < d := by positivity
    have hdk : (d : 𝕜) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have ⟨_, huu⟩ := householder_u_inner (v := v)
    set P : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := Matrix.vecMulVec u (star u)
    have hP_herm : Pᴴ = P := by
      ext i j; simp [P, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    have hP_sq : P * P = (d : 𝕜) • P := by
      ext i j
      simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
      calc ∑ k, u i * star (u k) * (u k * star (u j))
          = (∑ k, star (u k) * u k) * (u i * star (u j)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (star u ⬝ᵥ u) * (u i * star (u j)) := rfl
        _ = (d : 𝕜) * (u i * star (u j)) := by rw [huu]
    set H : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := 1 - (2 : 𝕜) • ((d : 𝕜)⁻¹ • P)
    have hH_herm : Hᴴ = H := by
      have hdstar : star ((d : 𝕜)⁻¹) = (d : 𝕜)⁻¹ := by
        rw [RCLike.star_def, map_inv₀, RCLike.conj_ofReal]
      simp [H, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hP_herm, hdstar]
    have hH_sq : H * H = 1 := by
      set c : 𝕜 := (2 : 𝕜) * (d : 𝕜)⁻¹
      have hH_eq : H = 1 - c • P := by simp [H, c, smul_smul]
      rw [hH_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, hP_sq, smul_smul,
        smul_smul]
      have hc : c * c * (d : 𝕜) = c + c := by
        dsimp only [c]; field_simp [hdk]; ring
      rw [hc, add_smul]
      abel
    rw [Matrix.conjTranspose_smul, hH_herm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hH_sq]
    have hα : star (-star α) * (-star α) = 1 := by
      rw [star_neg, star_star, neg_mul_neg]
      have h := congrArg star (star_unitPhase_mul (v 0))
      simpa [star_mul'] using h
    rw [hα, one_smul]

/-- `householderUnit v` is also right-unitary: `householderUnit v * (householderUnit v)ᴴ = 1`. -/
theorem householderUnit_mul_conjTranspose {m : ℕ} (v : Fin (m + 1) → 𝕜) :
    householderUnit v * (householderUnit v)ᴴ = 1 := by
  have h1 := conjTranspose_mul_householderUnit v
  have hdet : (householderUnit v)ᴴ.det * (householderUnit v).det = 1 := by
    rw [← Matrix.det_mul, h1, Matrix.det_one]
  have hu : IsUnit (householderUnit v).det :=
    isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet)
  have hinv : (householderUnit v)ᴴ = (householderUnit v)⁻¹ := by
    calc (householderUnit v)ᴴ
        = (householderUnit v)ᴴ * 1 := (Matrix.mul_one _).symm
      _ = (householderUnit v)ᴴ * (householderUnit v * (householderUnit v)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hu]
      _ = ((householderUnit v)ᴴ * householderUnit v) * (householderUnit v)⁻¹ := by
            rw [Matrix.mul_assoc]
      _ = (householderUnit v)⁻¹ := by rw [h1, Matrix.one_mul]
  rw [hinv, Matrix.mul_nonsing_inv _ hu]

/-- Entrywise measurability of `householderUnit` over `ℝ` and `ℂ`. -/
theorem measurable_householderUnit {m : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    Measurable (householderUnit (𝕜 := 𝕜) (m := m)) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  have hzero : MeasurableSet ({0} : Set (Fin (m + 1) → 𝕜)) := measurableSet_singleton 0
  have h0 : Measurable (fun v : Fin (m + 1) → 𝕜 ↦ v 0) := measurable_pi_apply 0
  have hα : Measurable (fun v : Fin (m + 1) → 𝕜 ↦ unitPhase (v 0)) := by
    refine Measurable.ite (h0 (measurableSet_singleton 0)) measurable_const ?_
    exact (RCLike.continuous_ofReal.measurable.comp h0.norm).inv.mul h0
  have hr : Measurable (fun v : Fin (m + 1) → 𝕜 ↦ vecL2Norm v) := by
    simp_rw [vecL2Norm_def]
    exact Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum Finset.univ fun k _ ↦ ((measurable_pi_apply k).norm).pow_const 2)
  let e0 : Fin (m + 1) → 𝕜 := Pi.single (0 : Fin (m + 1)) (1 : 𝕜)
  have hu : ∀ k : Fin (m + 1), Measurable (fun v : Fin (m + 1) → 𝕜 ↦
      (v + (unitPhase (v 0) * (vecL2Norm v : 𝕜)) • e0) k) := by
    intro k
    refine (measurable_pi_apply k).add ?_
    exact (hα.mul (RCLike.continuous_ofReal.measurable.comp hr)).mul measurable_const
  have hβ : Measurable (fun v : Fin (m + 1) → 𝕜 ↦
      ((2 * vecL2Norm v * (vecL2Norm v + ‖v 0‖) : ℝ) : 𝕜)⁻¹) :=
    (RCLike.continuous_ofReal.measurable.comp
      ((measurable_const.mul hr).mul (hr.add h0.norm))).inv
  have hmain : Measurable (fun v : Fin (m + 1) → 𝕜 ↦
      ((-star (unitPhase (v 0))) • ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) -
        (2 : 𝕜) • ((((2 * vecL2Norm v * (vecL2Norm v + ‖v 0‖) : ℝ) : 𝕜)⁻¹) •
          Matrix.vecMulVec
            (v + (unitPhase (v 0) * (vecL2Norm v : 𝕜)) • e0)
            (star (v + (unitPhase (v 0) * (vecL2Norm v : 𝕜)) • e0))))) i j) := by
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      smul_eq_mul]
    exact (continuous_star.measurable.comp hα).neg.mul
      (measurable_const.sub
        (measurable_const.mul (hβ.mul ((hu i).mul (continuous_star.measurable.comp (hu j))))))
  have hfun : (fun v : Fin (m + 1) → 𝕜 ↦ householderUnit v i j) =
      fun v ↦ if v ∈ ({0} : Set (Fin (m + 1) → 𝕜))
        then (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) i j
      else ((-star (unitPhase (v 0))) • ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) -
        (2 : 𝕜) • ((((2 * vecL2Norm v * (vecL2Norm v + ‖v 0‖) : ℝ) : 𝕜)⁻¹) •
          Matrix.vecMulVec
            (v + (unitPhase (v 0) * (vecL2Norm v : 𝕜)) • e0)
            (star (v + (unitPhase (v 0) * (vecL2Norm v : 𝕜)) • e0))))) i j := by
    ext v
    rw [householderUnit_def]
    by_cases hv : v = 0
    · simp [hv]
    · have hmem : v ∉ ({0} : Set (Fin (m + 1) → 𝕜)) := by simpa using hv
      simp only [hv, hmem, ↓reduceIte, e0]
  rw [hfun]
  exact Measurable.ite hzero measurable_const hmain

end Householder

/-! ### Standard Gaussian matrix laws and unitary/orthogonal invariance -/

section GaussianMatrices

/-- Standard real Gaussian measure on `Fin m → ℝ` (`m` i.i.d. `N(0, 1)` entries). -/
def stdRealVecMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ gaussianReal 0 1

/-- Definitional expansion of `ProbabilityTheory.stdRealVecMeasure`. -/
theorem stdRealVecMeasure_def (m : ℕ) :
    stdRealVecMeasure m = Measure.pi fun _ : Fin m ↦ gaussianReal 0 1 := (rfl)

/-- `stdRealVecMeasure m` is a probability measure. -/
instance isProbabilityMeasure_stdRealVecMeasure (m : ℕ) :
    IsProbabilityMeasure (stdRealVecMeasure m) := by
  rw [stdRealVecMeasure_def]; infer_instance

/-- Standard real Gaussian matrix measure on `Matrix (Fin p) (Fin n) ℝ` (i.i.d. `N(0, 1)`). -/
def stdRealMatrixMeasure (p n : ℕ) : Measure (Matrix (Fin p) (Fin n) ℝ) :=
  Measure.pi fun _ : Fin p ↦ stdRealVecMeasure n

/-- Definitional expansion of `ProbabilityTheory.stdRealMatrixMeasure`. -/
theorem stdRealMatrixMeasure_def (p n : ℕ) :
    stdRealMatrixMeasure p n = Measure.pi fun _ : Fin p ↦ stdRealVecMeasure n := (rfl)

/-- `stdRealMatrixMeasure p n` is a probability measure. -/
instance isProbabilityMeasure_stdRealMatrixMeasure (p n : ℕ) :
    IsProbabilityMeasure (stdRealMatrixMeasure p n) := by
  refine ⟨?_⟩
  change (Measure.pi fun _ : Fin p ↦ stdRealVecMeasure n) Set.univ = 1
  simp

private lemma continuous_complexPair : Continuous fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ) := by
  have h : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) =
      fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    ext ⟨a, b⟩; simp [Complex.ext_iff]
  rw [h]
  exact (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

/-- Standard complex Gaussian law on `ℂ` with independent `N(0, 1)` real and imaginary parts
(so `‖z‖² ~ χ₂²` and `E[‖z‖²] = 2`). -/
def stdComplexGaussian : Measure ℂ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)

/-- Definitional expansion of `ProbabilityTheory.stdComplexGaussian`. -/
theorem stdComplexGaussian_def :
    stdComplexGaussian =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ) := (rfl)

/-- `stdComplexGaussian` is a probability measure on `ℂ`. -/
instance isProbabilityMeasure_stdComplexGaussian : IsProbabilityMeasure stdComplexGaussian :=
  ⟨by rw [stdComplexGaussian_def,
      Measure.map_apply continuous_complexPair.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Standard complex Gaussian vector measure on `Fin m → ℂ`. -/
def stdComplexVecMeasure (m : ℕ) : Measure (Fin m → ℂ) :=
  Measure.pi fun _ : Fin m ↦ stdComplexGaussian

/-- Definitional expansion of `ProbabilityTheory.stdComplexVecMeasure`. -/
theorem stdComplexVecMeasure_def (m : ℕ) :
    stdComplexVecMeasure m = Measure.pi fun _ : Fin m ↦ stdComplexGaussian := (rfl)

/-- `stdComplexVecMeasure m` is a probability measure. -/
instance isProbabilityMeasure_stdComplexVecMeasure (m : ℕ) :
    IsProbabilityMeasure (stdComplexVecMeasure m) := by
  rw [stdComplexVecMeasure_def]; infer_instance

/-- Standard complex Gaussian matrix measure on `Matrix (Fin p) (Fin n) ℂ`. -/
def stdComplexMatrixMeasure (p n : ℕ) : Measure (Matrix (Fin p) (Fin n) ℂ) :=
  Measure.pi fun _ : Fin p ↦ stdComplexVecMeasure n

/-- Definitional expansion of `ProbabilityTheory.stdComplexMatrixMeasure`. -/
theorem stdComplexMatrixMeasure_def (p n : ℕ) :
    stdComplexMatrixMeasure p n = Measure.pi fun _ : Fin p ↦ stdComplexVecMeasure n := (rfl)

/-- `stdComplexMatrixMeasure p n` is a probability measure. -/
instance isProbabilityMeasure_stdComplexMatrixMeasure (p n : ℕ) :
    IsProbabilityMeasure (stdComplexMatrixMeasure p n) := by
  refine ⟨?_⟩
  change (Measure.pi fun _ : Fin p ↦ stdComplexVecMeasure n) Set.univ = 1
  simp

/-- Real-orthogonal invariance of `stdRealVecMeasure m`: left-multiplication by an orthogonal
matrix `Q` (`Qᴴ * Q = 1`) preserves `stdRealVecMeasure m`. -/
theorem map_mulVec_stdRealVecMeasure {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Qᴴ * Q = 1) :
    (stdRealVecMeasure m).map (Q.mulVec) = stdRealVecMeasure m := by
  have hpi : stdRealVecMeasure m =
      (stdGaussian (EuclideanSpace ℝ (Fin m))).map (WithLp.ofLp (p := 2)) := by
    rw [stdRealVecMeasure_def, ← map_pi_eq_stdGaussian,
      Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable]
    have hid : (WithLp.ofLp (p := 2) (V := Fin m → ℝ)) ∘ WithLp.toLp 2 = id := funext fun _ ↦ rfl
    rw [hid, Measure.map_id]
  have hQ_norm : ∀ x : EuclideanSpace ℝ (Fin m), ‖WithLp.toLp 2 (Q *ᵥ x.ofLp)‖ = ‖x‖ := by
    intro x
    have hsq : ‖WithLp.toLp 2 (Q *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have h1 : (∑ i, ‖(Q *ᵥ x.ofLp) i‖ ^ 2) = (Q *ᵥ x.ofLp) ⬝ᵥ (Q *ᵥ x.ofLp) := by
        simp [dotProduct, sq]
      have h2 : (∑ i, ‖x.ofLp i‖ ^ 2) = x.ofLp ⬝ᵥ x.ofLp := by
        simp [dotProduct, sq]
      rw [h1, h2, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec]
      have hQt : Qᵀ * Q = 1 := by simpa using hQ
      rw [hQt, Matrix.vecMul_one]
    nlinarith [norm_nonneg (WithLp.toLp 2 (Q *ᵥ x.ofLp)), norm_nonneg x]
  let iso : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toLinearMap :=
        { toFun := fun x ↦ WithLp.toLp 2 (Q *ᵥ x.ofLp)
          map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
          map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul] }
      norm_map' := hQ_norm }
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    iso.toLinearIsometryEquiv rfl
  have hQmeas : Measurable Q.mulVec := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  rw [hpi, Measure.map_map hQmeas (PiLp.continuous_ofLp 2 _).measurable]
  have hcomp : Q.mulVec ∘ WithLp.ofLp (p := 2) = (WithLp.ofLp (p := 2)) ∘ e := rfl
  rw [hcomp, ← Measure.map_map (PiLp.continuous_ofLp 2 _).measurable e.continuous.measurable,
    stdGaussian_map e]

/-- Pushforward of `vecL2Norm` under `stdRealVecMeasure m` is `chiMeasure m 1`. -/
theorem map_vecL2Norm_stdRealVecMeasure (m : ℕ) :
    (stdRealVecMeasure m).map (vecL2Norm (𝕜 := ℝ)) = chiMeasure (m : ℝ) 1 := by
  have hpi : stdRealVecMeasure m =
      (stdGaussian (EuclideanSpace ℝ (Fin m))).map (WithLp.ofLp (p := 2)) := by
    rw [stdRealVecMeasure_def, ← map_pi_eq_stdGaussian,
      Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable]
    have hid : (WithLp.ofLp (p := 2) (V := Fin m → ℝ)) ∘ WithLp.toLp 2 = id := funext fun _ ↦ rfl
    rw [hid, Measure.map_id]
  have hmeas : Measurable (vecL2Norm (𝕜 := ℝ) (m := m)) := by
    change Measurable fun v : Fin m → ℝ ↦ Real.sqrt (∑ i : Fin m, ‖v i‖ ^ 2)
    exact Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum Finset.univ fun k _ ↦ ((measurable_pi_apply k).norm).pow_const 2)
  rw [hpi, Measure.map_map hmeas (PiLp.continuous_ofLp 2 _).measurable]
  have hcomp : (vecL2Norm (𝕜 := ℝ) (m := m)) ∘ WithLp.ofLp (p := 2) = norm :=
    funext fun x ↦ vecL2Norm_eq_euclideanNorm x.ofLp
  rw [hcomp, stdGaussian_map_norm, finrank_euclideanSpace_fin]

/-- Equivalence between `Fin m → ℂ` and `EuclideanSpace ℝ (Fin m × Fin 2)` sending `v i` to
`(Re (v i), Im (v i))`. -/
private def complexToRealEuclid (m : ℕ) : (Fin m → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin m × Fin 2) :=
  { toFun := fun v ↦ WithLp.toLp 2 fun p : Fin m × Fin 2 ↦
      if p.2 = 0 then (v p.1).re else (v p.1).im
    invFun := fun x i ↦ ⟨x.ofLp (i, 0), x.ofLp (i, 1)⟩
    left_inv := fun v ↦ by ext i; simp
    right_inv := fun x ↦ by
      ext ⟨i, j⟩
      fin_cases j <;> simp
    map_add' := fun u v ↦ by ext ⟨i, j⟩; fin_cases j <;> simp
    map_smul' := fun c v ↦ by ext ⟨i, j⟩; fin_cases j <;> simp
    continuous_toFun := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ⟨i, j⟩ ↦ ?_)
      fin_cases j
      · exact Complex.continuous_re.comp (continuous_apply i)
      · exact Complex.continuous_im.comp (continuous_apply i)
    continuous_invFun := by
      refine continuous_pi fun i ↦ ?_
      exact continuous_complexPair.comp (f := fun a : EuclideanSpace ℝ (Fin m × Fin 2) ↦
        (a.ofLp (i, 0), a.ofLp (i, 1)))
        (((continuous_apply (i, (0 : Fin 2))).comp (PiLp.continuous_ofLp 2 _)).prodMk
          ((continuous_apply (i, (1 : Fin 2))).comp (PiLp.continuous_ofLp 2 _))) }

private lemma norm_complexToRealEuclid {m : ℕ} (v : Fin m → ℂ) :
    ‖complexToRealEuclid m v‖ = vecL2Norm v := by
  have hsq : ‖complexToRealEuclid m v‖ ^ 2 = vecL2Norm v ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, vecL2Norm_sq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [complexToRealEuclid, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [h10, ↓reduceIte]
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  nlinarith [norm_nonneg (complexToRealEuclid m v), vecL2Norm_nonneg v]

private lemma stdComplexVecMeasure_eq_map_stdGaussian (m : ℕ) :
    stdComplexVecMeasure m =
      (stdGaussian (EuclideanSpace ℝ (Fin m × Fin 2))).map (complexToRealEuclid m).symm := by
  have h1 : stdGaussian (EuclideanSpace ℝ (Fin m × Fin 2)) =
      (Measure.pi fun _ : Fin m × Fin 2 ↦ gaussianReal 0 1).map (WithLp.toLp 2) :=
    (map_pi_eq_stdGaussian (ι := Fin m × Fin 2)).symm
  rw [h1, Measure.map_map (complexToRealEuclid m).symm.continuous.measurable
    (PiLp.continuous_toLp 2 _).measurable, stdComplexVecMeasure_def]
  set f : (Fin m × Fin 2 → ℝ) → (Fin m → ℂ) :=
    (complexToRealEuclid m).symm ∘ WithLp.toLp 2
  have hf_meas : Measurable f :=
    (complexToRealEuclid m).symm.continuous.measurable.comp (PiLp.continuous_toLp 2 _).measurable
  refine Measure.pi_eq (μ := fun _ : Fin m ↦ stdComplexGaussian) fun s hs ↦ ?_
  rw [Measure.map_apply hf_meas (MeasurableSet.univ_pi hs)]
  let pre (i : Fin m) : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) ⁻¹' (s i)
  have hpre_meas : ∀ i, MeasurableSet (pre i) := fun i ↦ continuous_complexPair.measurable (hs i)
  let g : (Fin m × Fin 2 → ℝ) → (Fin m → ℝ × ℝ) := fun x i ↦ (x (i, 0), x (i, 1))
  have hg_meas : Measurable g :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (i, (0 : Fin 2))).prodMk
      (measurable_pi_apply (i, (1 : Fin 2)))
  have hset : f ⁻¹' (Set.univ.pi s) = g ⁻¹' (Set.univ.pi pre) := by
    ext x; rfl
  have hg_map : (Measure.pi fun _ : Fin m × Fin 2 ↦ gaussianReal 0 1).map g =
      Measure.pi fun _ : Fin m ↦ (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    let gInv : (Fin m → ℝ × ℝ) → (Fin m × Fin 2 → ℝ) :=
      fun y p ↦ if p.2 = 0 then (y p.1).1 else (y p.1).2
    have hgInv_meas : Measurable gInv := by
      refine measurable_pi_iff.mpr fun ⟨i, j⟩ ↦ ?_
      fin_cases j
      · exact measurable_fst.comp (measurable_pi_apply i)
      · exact measurable_snd.comp (measurable_pi_apply i)
    have hinv_map :
        (Measure.pi fun _ : Fin m ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)).map gInv =
        Measure.pi fun _ : Fin m × Fin 2 ↦ gaussianReal 0 1 := by
      symm
      refine Measure.pi_eq fun r hr ↦ ?_
      rw [Measure.map_apply hgInv_meas (MeasurableSet.univ_pi hr)]
      have hpre : gInv ⁻¹' (Set.univ.pi r) =
          Set.univ.pi fun i : Fin m ↦ r (i, 0) ×ˢ r (i, 1) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, gInv]
        constructor
        · intro h i; exact ⟨by simpa using h (i, 0), by simpa using h (i, 1)⟩
        · intro h ⟨i, j⟩; fin_cases j <;> [exact (h i).1; exact (h i).2]
      rw [hpre, Measure.pi_pi, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Measure.prod_prod, Fin.prod_univ_two]
    rw [← hinv_map, Measure.map_map hg_meas hgInv_meas]
    have hcomp : g ∘ gInv = id := by ext y i <;> simp [g, gInv]
    rw [hcomp, Measure.map_id]
  rw [hset, ← Measure.map_apply hg_meas (MeasurableSet.univ_pi hpre_meas), hg_map,
    Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [stdComplexGaussian_def, Measure.map_apply continuous_complexPair.measurable (hs i)]

/-- Unitary invariance of `stdComplexVecMeasure m`: multiplication by a unitary matrix `U`
(`Uᴴ * U = 1`) preserves `stdComplexVecMeasure m`. -/
theorem map_mulVec_stdComplexVecMeasure {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : Uᴴ * U = 1) :
    (stdComplexVecMeasure m).map (U.mulVec) = stdComplexVecMeasure m := by
  have hU_norm : ∀ x : EuclideanSpace ℝ (Fin m × Fin 2),
      ‖complexToRealEuclid m (U *ᵥ (complexToRealEuclid m).symm x)‖ = ‖x‖ := by
    intro x
    set v : Fin m → ℂ := (complexToRealEuclid m).symm x
    have hx : ‖x‖ = vecL2Norm v := by
      have h := norm_complexToRealEuclid v
      simpa [v] using h
    rw [norm_complexToRealEuclid, hx]
    have hsq : vecL2Norm (U *ᵥ v) ^ 2 = vecL2Norm v ^ 2 := by
      have h1 : ((vecL2Norm (U *ᵥ v) ^ 2 : ℝ) : ℂ) = star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) :=
        (star_dotProduct_self_eq_vecL2Norm_sq (U *ᵥ v)).symm
      have h2 : ((vecL2Norm v ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v :=
        (star_dotProduct_self_eq_vecL2Norm_sq v).symm
      have hstar : star (U *ᵥ v) = star v ᵥ* Uᴴ := by
        ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
          mul_comm]
      have heq : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
        rw [hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
      exact Complex.ofReal_injective (h1.trans (heq.trans h2.symm))
    nlinarith [vecL2Norm_nonneg (U *ᵥ v), vecL2Norm_nonneg v]
  let f : EuclideanSpace ℝ (Fin m × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin 2) :=
    { toFun := fun x ↦ complexToRealEuclid m (U *ᵥ (complexToRealEuclid m).symm x)
      map_add' := fun x y ↦ by
        simp [map_add, Matrix.mulVec_add]
      map_smul' := fun c x ↦ by
        simp only [map_smul, RingHom.id_apply]
        have hsmul : U *ᵥ (c • (complexToRealEuclid m).symm x) =
            c • (U *ᵥ (complexToRealEuclid m).symm x) := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsmul, map_smul] }
  let iso : EuclideanSpace ℝ (Fin m × Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m × Fin 2) :=
    ⟨f, hU_norm⟩
  let e : EuclideanSpace ℝ (Fin m × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m × Fin 2) :=
    iso.toLinearIsometryEquiv rfl
  have hUmeas : Measurable U.mulVec := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  rw [stdComplexVecMeasure_eq_map_stdGaussian,
    Measure.map_map hUmeas (complexToRealEuclid m).symm.continuous.measurable]
  have hcomp : U.mulVec ∘ (complexToRealEuclid m).symm = (complexToRealEuclid m).symm ∘ e := by
    ext x i; simp [e, iso, f]
  rw [hcomp, ← Measure.map_map (complexToRealEuclid m).symm.continuous.measurable
    e.continuous.measurable, stdGaussian_map e]

/-- Pushforward of `vecL2Norm` under `stdComplexVecMeasure m` is `chiMeasure (2 * m) 1`. -/
theorem map_vecL2Norm_stdComplexVecMeasure (m : ℕ) :
    (stdComplexVecMeasure m).map (vecL2Norm (𝕜 := ℂ)) = chiMeasure ((2 * m : ℕ) : ℝ) 1 := by
  have hmeas : Measurable (vecL2Norm (𝕜 := ℂ) (m := m)) := by
    change Measurable fun v : Fin m → ℂ ↦ Real.sqrt (∑ i : Fin m, ‖v i‖ ^ 2)
    exact Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum Finset.univ fun k _ ↦ ((measurable_pi_apply k).norm).pow_const 2)
  rw [stdComplexVecMeasure_eq_map_stdGaussian,
    Measure.map_map hmeas (complexToRealEuclid m).symm.continuous.measurable]
  have hcomp : (vecL2Norm (𝕜 := ℂ) (m := m)) ∘ (complexToRealEuclid m).symm = norm := by
    ext x
    have h := norm_complexToRealEuclid ((complexToRealEuclid m).symm x)
    simpa using h.symm
  rw [hcomp, stdGaussian_map_norm, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, mul_comm]

end GaussianMatrices

/-! ### Unified matrix-level invariance, Fubini random rotations, and block splitting -/

section MatrixInvariance

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- Product matrix measure on `Matrix (Fin p) (Fin n) 𝕜` with i.i.d. entries of law `μ₀`. -/
def matMeasure (μ₀ : Measure 𝕜) (p n : ℕ) : Measure (Matrix (Fin p) (Fin n) 𝕜) :=
  Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ μ₀

omit [RCLike 𝕜] [BorelSpace 𝕜] in
/-- Definitional expansion of `ProbabilityTheory.matMeasure`. -/
theorem matMeasure_def (μ₀ : Measure 𝕜) (p n : ℕ) :
    matMeasure μ₀ p n = Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ μ₀ := (rfl)

/-- `matMeasure μ₀ p n` is a probability measure whenever `μ₀` is. -/
instance isProbabilityMeasure_matMeasure (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀] (p n : ℕ) :
    IsProbabilityMeasure (matMeasure μ₀ p n) := by
  refine ⟨?_⟩
  change (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ μ₀) Set.univ = 1
  simp

/-- `stdRealMatrixMeasure p n` coincides with `matMeasure (gaussianReal 0 1) p n`. -/
theorem stdRealMatrixMeasure_eq_matMeasure (p n : ℕ) :
    stdRealMatrixMeasure p n = matMeasure (gaussianReal 0 1) p n := (rfl)

/-- `stdComplexMatrixMeasure p n` coincides with `matMeasure stdComplexGaussian p n`. -/
theorem stdComplexMatrixMeasure_eq_matMeasure (p n : ℕ) :
    stdComplexMatrixMeasure p n = matMeasure stdComplexGaussian p n := (rfl)

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- The transpose of a unitary/orthogonal matrix satisfies `(Vᵀ)ᴴ * Vᵀ = 1`. -/
theorem unitary_transpose {m : ℕ} {V : Matrix (Fin m) (Fin m) 𝕜} (hV : Vᴴ * V = 1) :
    (Vᵀ)ᴴ * Vᵀ = 1 := by
  have hdet : Vᴴ.det * V.det = 1 := by rw [← Matrix.det_mul, hV, Matrix.det_one]
  have hu : IsUnit V.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet)
  have hright : V * Vᴴ = 1 := by
    have hinv : Vᴴ = V⁻¹ := by
      calc Vᴴ = Vᴴ * 1 := (Matrix.mul_one _).symm
        _ = Vᴴ * (V * V⁻¹) := by rw [Matrix.mul_nonsing_inv _ hu]
        _ = (Vᴴ * V) * V⁻¹ := by rw [Matrix.mul_assoc]
        _ = V⁻¹ := by rw [hV, Matrix.one_mul]
    rw [hinv, Matrix.mul_nonsing_inv _ hu]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have h := congr_fun (congr_fun hright j) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
  calc ∑ k, star (V i k) * V j k = ∑ k, V j k * star (V i k) :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    _ = (1 : Matrix (Fin m) (Fin m) 𝕜) j i := h
    _ = (1 : Matrix (Fin m) (Fin m) 𝕜) i j := by simp [Matrix.one_apply, eq_comm]

/-- `vecL2Norm` is measurable on `Fin m → 𝕜`. -/
theorem measurable_vecL2Norm {m : ℕ} : Measurable (vecL2Norm (𝕜 := 𝕜) (m := m)) := by
  change Measurable fun v : Fin m → 𝕜 ↦ Real.sqrt (∑ i : Fin m, ‖v i‖ ^ 2)
  exact Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum Finset.univ fun k _ ↦ ((measurable_pi_apply k).norm).pow_const 2)

omit [RCLike 𝕜] [BorelSpace 𝕜] in
/-- Evaluating a matrix entry `(i, j)` is measurable. -/
theorem measurable_matrix_entry {p n : ℕ} (i : Fin p) (j : Fin n) :
    Measurable fun A : Matrix (Fin p) (Fin n) 𝕜 ↦ A i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma measurable_matrix_mul_right {p n : ℕ} (V : Matrix (Fin n) (Fin n) 𝕜) :
    Measurable fun A : Matrix (Fin p) (Fin n) 𝕜 ↦ A * V := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (measurable_matrix_entry i k).mul measurable_const

private lemma measurable_matrix_mul_left {p n : ℕ} (U : Matrix (Fin p) (Fin p) 𝕜) :
    Measurable fun A : Matrix (Fin p) (Fin n) 𝕜 ↦ U * A := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.mul (measurable_matrix_entry k j)

omit [RCLike 𝕜] [BorelSpace 𝕜] in
/-- Matrix transpose is measurable. -/
theorem measurable_matrix_transpose {p n : ℕ} :
    Measurable (Matrix.transpose : Matrix (Fin p) (Fin n) 𝕜 → Matrix (Fin n) (Fin p) 𝕜) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ measurable_matrix_entry i j

omit [BorelSpace 𝕜] in
private lemma map_uncurry_matMeasure (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀] (p n : ℕ) :
    (matMeasure μ₀ p n).map (fun A (q : Fin p × Fin n) ↦ A q.1 q.2) =
      Measure.pi fun _ : Fin p × Fin n ↦ μ₀ := by
  have hmeas : Measurable (fun (A : Matrix (Fin p) (Fin n) 𝕜) (q : Fin p × Fin n) ↦ A q.1 q.2) :=
    measurable_pi_iff.mpr fun q ↦ measurable_matrix_entry q.1 q.2
  symm
  refine Measure.pi_eq (μ := fun _ : Fin p × Fin n ↦ μ₀) fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (A : Matrix (Fin p) (Fin n) 𝕜) (q : Fin p × Fin n) ↦ A q.1 q.2) ⁻¹'
      (Set.univ.pi s) = Set.univ.pi fun i : Fin p ↦ Set.univ.pi fun j : Fin n ↦ s (i, j) := by
    ext A
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun h i _ j _ ↦ h (i, j), fun h ⟨i, j⟩ ↦ h i trivial j trivial⟩
  change (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ μ₀) _ = _
  rw [hpre, Measure.pi_pi, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.pi_pi]

omit [BorelSpace 𝕜] in
/-- Transpose invariance of `matMeasure μ₀ p n`. -/
theorem map_transpose_matMeasure (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀] (p n : ℕ) :
    (matMeasure μ₀ p n).map Matrix.transpose = matMeasure μ₀ n p := by
  let unc₁ : Matrix (Fin p) (Fin n) 𝕜 → (Fin p × Fin n → 𝕜) := fun A q ↦ A q.1 q.2
  let cur₂ : (Fin p × Fin n → 𝕜) → Matrix (Fin n) (Fin p) 𝕜 := fun f ↦ Matrix.of fun j i ↦ f (i, j)
  have hunc₁ : Measurable unc₁ := measurable_pi_iff.mpr fun q ↦ measurable_matrix_entry q.1 q.2
  have hcur₂ : Measurable cur₂ :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i, j)
  have hcomp : (Matrix.transpose : Matrix (Fin p) (Fin n) 𝕜 → Matrix (Fin n) (Fin p) 𝕜) =
      cur₂ ∘ unc₁ := rfl
  rw [hcomp, ← Measure.map_map hcur₂ hunc₁, map_uncurry_matMeasure]
  let unc₂ : Matrix (Fin n) (Fin p) 𝕜 → (Fin n × Fin p → 𝕜) := fun B q ↦ B q.1 q.2
  let inv₂ : (Fin n × Fin p → 𝕜) → Matrix (Fin n) (Fin p) 𝕜 := fun g ↦ Matrix.of fun j i ↦ g (j, i)
  let swap : (Fin p × Fin n → 𝕜) → (Fin n × Fin p → 𝕜) := fun f q ↦ f (q.2, q.1)
  have hswap : Measurable swap :=
    measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (q.2, q.1)
  have hunc₂ : Measurable unc₂ := measurable_pi_iff.mpr fun q ↦ measurable_matrix_entry q.1 q.2
  have hinv₂ : Measurable inv₂ :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (j, i)
  have hcur_eq : (Measure.pi fun _ : Fin n × Fin p ↦ μ₀).map inv₂ = matMeasure μ₀ n p := by
    rw [← map_uncurry_matMeasure μ₀ n p, Measure.map_map hinv₂ hunc₂]
    have hid : inv₂ ∘ unc₂ = id := funext fun _ ↦ rfl
    rw [hid, Measure.map_id]
  have hswap_map : (Measure.pi fun _ : Fin p × Fin n ↦ μ₀).map swap =
      Measure.pi fun _ : Fin n × Fin p ↦ μ₀ := by
    symm
    refine Measure.pi_eq (μ := fun _ : Fin n × Fin p ↦ μ₀) fun s hs ↦ ?_
    rw [Measure.map_apply hswap (MeasurableSet.univ_pi hs)]
    have hpre : swap ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun q : Fin p × Fin n ↦ s (q.2, q.1) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, swap]
      exact ⟨fun h ⟨i, j⟩ ↦ h (j, i), fun h ⟨j, i⟩ ↦ h (i, j)⟩
    rw [hpre, Measure.pi_pi]
    exact Fintype.prod_equiv (Equiv.prodComm (Fin p) (Fin n)) _ _ fun _ ↦ rfl
  have hcur_comp : cur₂ = inv₂ ∘ swap := rfl
  rw [hcur_comp, ← Measure.map_map hinv₂ hswap, hswap_map, hcur_eq]

/-- Right unitary/orthogonal invariance of `matMeasure μ₀ p n`. -/
theorem map_mul_right_matMeasure {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀]
    (hinv : ∀ m (U : Matrix (Fin m) (Fin m) 𝕜), Uᴴ * U = 1 →
      (Measure.pi fun _ : Fin m ↦ μ₀).map U.mulVec = Measure.pi fun _ : Fin m ↦ μ₀)
    {p n : ℕ} {V : Matrix (Fin n) (Fin n) 𝕜} (hV : Vᴴ * V = 1) :
    (matMeasure μ₀ p n).map (· * V) = matMeasure μ₀ p n := by
  have hVt : (Vᵀ)ᴴ * Vᵀ = 1 := unitary_transpose hV
  have hrow : ∀ A : Matrix (Fin p) (Fin n) 𝕜, (A * V) = fun i ↦ (Vᵀ) *ᵥ (A i) := fun A ↦ by
    ext i j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hmeas_mv : Measurable (Vᵀ).mulVec := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hfn : (fun A : Matrix (Fin p) (Fin n) 𝕜 ↦ A * V) =
      fun A i ↦ (Vᵀ) *ᵥ (A i) := funext hrow
  rw [hfn]
  change (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ μ₀).map
      (fun A i ↦ (Vᵀ) *ᵥ (A i)) = Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ μ₀
  rw [Measure.pi_map_pi fun _ : Fin p ↦ hmeas_mv.aemeasurable]
  congr 1; funext _; exact hinv n Vᵀ hVt

/-- Left unitary/orthogonal invariance of `matMeasure μ₀ p n`. -/
theorem map_mul_left_matMeasure {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀]
    (hinv : ∀ m (U : Matrix (Fin m) (Fin m) 𝕜), Uᴴ * U = 1 →
      (Measure.pi fun _ : Fin m ↦ μ₀).map U.mulVec = Measure.pi fun _ : Fin m ↦ μ₀)
    {p n : ℕ} {U : Matrix (Fin p) (Fin p) 𝕜} (hU : Uᴴ * U = 1) :
    (matMeasure μ₀ p n).map (U * ·) = matMeasure μ₀ p n := by
  have hUt : (Uᵀ)ᴴ * Uᵀ = 1 := unitary_transpose hU
  have hcomp : (fun A : Matrix (Fin p) (Fin n) 𝕜 ↦ U * A) =
      Matrix.transpose ∘ (· * Uᵀ) ∘ Matrix.transpose := by
    ext A i j
    simp only [Function.comp_apply, Matrix.transpose_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hcomp, ← Measure.map_map measurable_matrix_transpose
    ((measurable_matrix_mul_right Uᵀ).comp measurable_matrix_transpose),
    ← Measure.map_map (measurable_matrix_mul_right Uᵀ) measurable_matrix_transpose,
    map_transpose_matMeasure, map_mul_right_matMeasure hinv hUt, map_transpose_matMeasure]

/-- Fubini random right-unitary invariance: if `Q a` is unitary for every `a`, multiplying an
independent Gaussian matrix on the right by `Q a` preserves the joint product law. -/
theorem map_prod_snd_mul_right {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀]
    (hinv : ∀ m (U : Matrix (Fin m) (Fin m) 𝕜), Uᴴ * U = 1 →
      (Measure.pi fun _ : Fin m ↦ μ₀).map U.mulVec = Measure.pi fun _ : Fin m ↦ μ₀)
    {p n : ℕ} {Q : α → Matrix (Fin n) (Fin n) 𝕜} (hQ_meas : Measurable Q)
    (hQ_unit : ∀ a, (Q a)ᴴ * Q a = 1) :
    (ν.prod (matMeasure μ₀ p n)).map (fun x ↦ (x.1, x.2 * Q x.1)) =
      ν.prod (matMeasure μ₀ p n) := by
  have hf : Measurable fun x : α × Matrix (Fin p) (Fin n) 𝕜 ↦ (x.1, x.2 * Q x.1) := by
    refine measurable_fst.prodMk ?_
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_matrix_entry i k).comp measurable_snd).mul
        ((measurable_matrix_entry k j).comp (hQ_meas.comp measurable_fst))
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hf hS, Measure.prod_apply (hf hS), Measure.prod_apply hS]
  refine lintegral_congr fun a ↦ ?_
  have hsec : Prod.mk a ⁻¹' ((fun x : α × Matrix (Fin p) (Fin n) 𝕜 ↦ (x.1, x.2 * Q x.1)) ⁻¹' S) =
      (· * Q a) ⁻¹' (Prod.mk a ⁻¹' S) := rfl
  rw [hsec, ← Measure.map_apply (measurable_matrix_mul_right (Q a)) (measurable_prodMk_left hS),
    map_mul_right_matMeasure hinv (hQ_unit a)]

/-- Fubini random left-unitary invariance: if `Q a` is unitary for every `a`, multiplying an
independent Gaussian matrix on the left by `Q a` preserves the joint product law. -/
theorem map_prod_snd_mul_left {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀]
    (hinv : ∀ m (U : Matrix (Fin m) (Fin m) 𝕜), Uᴴ * U = 1 →
      (Measure.pi fun _ : Fin m ↦ μ₀).map U.mulVec = Measure.pi fun _ : Fin m ↦ μ₀)
    {p n : ℕ} {Q : α → Matrix (Fin p) (Fin p) 𝕜} (hQ_meas : Measurable Q)
    (hQ_unit : ∀ a, (Q a)ᴴ * Q a = 1) :
    (ν.prod (matMeasure μ₀ p n)).map (fun x ↦ (x.1, Q x.1 * x.2)) =
      ν.prod (matMeasure μ₀ p n) := by
  have hf : Measurable fun x : α × Matrix (Fin p) (Fin n) 𝕜 ↦ (x.1, Q x.1 * x.2) := by
    refine measurable_fst.prodMk ?_
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_matrix_entry i k).comp (hQ_meas.comp measurable_fst)).mul
        ((measurable_matrix_entry k j).comp measurable_snd)
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hf hS, Measure.prod_apply (hf hS), Measure.prod_apply hS]
  refine lintegral_congr fun a ↦ ?_
  have hsec : Prod.mk a ⁻¹' ((fun x : α × Matrix (Fin p) (Fin n) 𝕜 ↦ (x.1, Q x.1 * x.2)) ⁻¹' S) =
      (Q a * ·) ⁻¹' (Prod.mk a ⁻¹' S) := rfl
  rw [hsec, ← Measure.map_apply (measurable_matrix_mul_left (Q a)) (measurable_prodMk_left hS),
    map_mul_left_matMeasure hinv (hQ_unit a)]

/-- Splitting row `0` from the remaining `p` rows of a `(p + 1) × n` matrix. -/
def splitRow0 {p n : ℕ} (A : Matrix (Fin (p + 1)) (Fin n) 𝕜) :
    (Fin n → 𝕜) × Matrix (Fin p) (Fin n) 𝕜 :=
  (A 0, Matrix.of fun i j ↦ A i.succ j)

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- First component of `splitRow0 A` is row `0`. -/
@[simp] theorem splitRow0_fst {p n : ℕ} (A : Matrix (Fin (p + 1)) (Fin n) 𝕜) :
    (splitRow0 A).1 = A 0 := (rfl)

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- Entries of the second component of `splitRow0 A` are rows `i.succ`. -/
@[simp] theorem splitRow0_snd {p n : ℕ} (A : Matrix (Fin (p + 1)) (Fin n) 𝕜)
    (i : Fin p) (j : Fin n) : (splitRow0 A).2 i j = A i.succ j := (rfl)

/-- Splitting column `0` from the remaining `n` columns of a `p × (n + 1)` matrix. -/
def splitCol0 {p n : ℕ} (A : Matrix (Fin p) (Fin (n + 1)) 𝕜) :
    (Fin p → 𝕜) × Matrix (Fin p) (Fin n) 𝕜 :=
  (fun i ↦ A i 0, Matrix.of fun i j ↦ A i j.succ)

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- First component of `splitCol0 A` is column `0`. -/
@[simp] theorem splitCol0_fst {p n : ℕ} (A : Matrix (Fin p) (Fin (n + 1)) 𝕜) (i : Fin p) :
    (splitCol0 A).1 i = A i 0 := (rfl)

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- Entries of the second component of `splitCol0 A` are columns `j.succ`. -/
@[simp] theorem splitCol0_snd {p n : ℕ} (A : Matrix (Fin p) (Fin (n + 1)) 𝕜)
    (i : Fin p) (j : Fin n) : (splitCol0 A).2 i j = A i j.succ := (rfl)

omit [RCLike 𝕜] [BorelSpace 𝕜] in
/-- `splitRow0` is measurable. -/
theorem measurable_splitRow0 {p n : ℕ} :
    Measurable (splitRow0 (𝕜 := 𝕜) (p := p) (n := n)) :=
  (measurable_pi_apply (0 : Fin (p + 1))).prodMk
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ)

omit [RCLike 𝕜] [BorelSpace 𝕜] in
/-- `splitCol0` is measurable. -/
theorem measurable_splitCol0 {p n : ℕ} :
    Measurable (splitCol0 (𝕜 := 𝕜) (p := p) (n := n)) :=
  (measurable_pi_iff.mpr fun i ↦ measurable_matrix_entry i (0 : Fin (n + 1))).prodMk
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_matrix_entry i j.succ)

omit [BorelSpace 𝕜] in
/-- `splitRow0` pushes `matMeasure μ₀ (p + 1) n` forward to the product of row `0` and the
remaining `p × n` block. -/
theorem map_splitRow0_matMeasure (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀] (p n : ℕ) :
    (matMeasure μ₀ (p + 1) n).map splitRow0 =
      (Measure.pi fun _ : Fin n ↦ μ₀).prod (matMeasure μ₀ p n) := by
  have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (p + 1) ↦ Measure.pi fun _ : Fin n ↦ μ₀) (0 : Fin (p + 1))).map_eq
  have heq : (splitRow0 (𝕜 := 𝕜) (p := p) (n := n) :
      (Fin (p + 1) → Fin n → 𝕜) → (Fin n → 𝕜) × (Fin p → Fin n → 𝕜)) =
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ Fin n → 𝕜) (0 : Fin (p + 1)) := by
    funext A
    refine Prod.ext rfl ?_
    funext i j
    rfl
  change (Measure.pi fun _ : Fin (p + 1) ↦ Measure.pi fun _ : Fin n ↦ μ₀).map splitRow0 =
    (Measure.pi fun _ : Fin n ↦ μ₀).prod (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ μ₀)
  rw [heq]
  exact hmp

omit [BorelSpace 𝕜] in
/-- `splitCol0` pushes `matMeasure μ₀ p (n + 1)` forward to the product of column `0` and the
remaining `p × n` block. -/
theorem map_splitCol0_matMeasure (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀] (p n : ℕ) :
    (matMeasure μ₀ p (n + 1)).map splitCol0 =
      (Measure.pi fun _ : Fin p ↦ μ₀).prod (matMeasure μ₀ p n) := by
  let g : (Fin p → 𝕜) × Matrix (Fin n) (Fin p) 𝕜 → (Fin p → 𝕜) × Matrix (Fin p) (Fin n) 𝕜 :=
    fun x ↦ (x.1, x.2ᵀ)
  have hg : Measurable g :=
    measurable_fst.prodMk (measurable_matrix_transpose.comp measurable_snd)
  have hcomp : (splitCol0 (𝕜 := 𝕜) (p := p) (n := n)) = g ∘ splitRow0 ∘ Matrix.transpose := by
    ext A <;> rfl
  rw [hcomp, ← Measure.map_map hg (measurable_splitRow0.comp measurable_matrix_transpose),
    ← Measure.map_map measurable_splitRow0 measurable_matrix_transpose,
    map_transpose_matMeasure, map_splitRow0_matMeasure]
  have hprod : ((Measure.pi fun _ : Fin p ↦ μ₀).prod (matMeasure μ₀ n p)).map g =
      ((Measure.pi fun _ : Fin p ↦ μ₀).map id).prod ((matMeasure μ₀ n p).map Matrix.transpose) :=
    (Measure.map_prod_map _ _ measurable_id measurable_matrix_transpose).symm
  rw [hprod, Measure.map_id, map_transpose_matMeasure]

end MatrixInvariance

end ProbabilityTheory

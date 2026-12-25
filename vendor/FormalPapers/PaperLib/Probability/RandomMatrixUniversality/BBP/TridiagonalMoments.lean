module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.WishartBidiagonal
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tridiagonal Moment Maps and Bidiagonal-to-Tridiagonal Jacobians

This module establishes the tridiagonal side of the Dumitriu--Edelman change of variables on
`Fin (2 * m + 1) → ℝ`:

* `ProbabilityTheory.triMatrix`, `ProbabilityTheory.packXY`, `ProbabilityTheory.unpackEven`,
  `ProbabilityTheory.unpackOdd`: real symmetric tridiagonal matrices and interleaved packing.
* `ProbabilityTheory.xyToAB`, `ProbabilityTheory.hasFDerivAt_xyToAB`,
  `ProbabilityTheory.det_xyToABJac`, `ProbabilityTheory.injOn_xyToAB`: bidiagonal-to-tridiagonal
  map `(x, y) ↦ (a, b)` with lower-triangular Jacobian determinant
  `2^{m+1} (∏ x_i) (∏_{i < m} x_i)`.
* `ProbabilityTheory.triPowVec`, `ProbabilityTheory.krylovMatrix`,
  `ProbabilityTheory.det_krylovMatrix`: Krylov vectors `T^r e₀` and determinant
  `∏_{s < m} b_s^{m - s}`.
* `ProbabilityTheory.abToMoments`, `ProbabilityTheory.det_fderiv_abToMoments`,
  `ProbabilityTheory.injOn_abToMoments`: tridiagonal moment map `(a, b) ↦ (⟨e₀, T^k e₀⟩)` with
  lower-triangular Jacobian determinant `2^m ∏_{s < m} b_s^{4(m - s) - 1}`.
-/

public section

noncomputable section

open scoped Matrix
open Finset Function

namespace ProbabilityTheory

/-! ### Real symmetric tridiagonal matrices and coordinate packing -/

section TridiagonalPacking

/-- Real symmetric `(m + 1) × (m + 1)` tridiagonal matrix with diagonal `a` and sub/superdiagonal
`b`. -/
def triMatrix {m : ℕ} (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then a i
    else if h : j.val + 1 = i.val then b ⟨j.val, by omega⟩
    else if h : i.val + 1 = j.val then b ⟨i.val, by omega⟩
    else 0

/-- Definitional expansion of `ProbabilityTheory.triMatrix`. -/
theorem triMatrix_def {m : ℕ} (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) :
    triMatrix a b = Matrix.of fun i j ↦
      if i = j then a i
      else if h : j.val + 1 = i.val then b ⟨j.val, by omega⟩
      else if h : i.val + 1 = j.val then b ⟨i.val, by omega⟩
      else 0 := (rfl)

/-- Diagonal entry of `triMatrix a b`. -/
@[simp]
theorem triMatrix_apply_diag {m : ℕ} (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) (i : Fin (m + 1)) :
    triMatrix a b i i = a i := by
  simp [triMatrix_def]

/-- Subdiagonal entry `(j + 1, j)` of `triMatrix a b`. -/
@[simp]
theorem triMatrix_apply_subdiag {m : ℕ} (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) (j : Fin m) :
    triMatrix a b j.succ j.castSucc = b j := by
  have hne : j.succ ≠ j.castSucc := fun h ↦ by have := congr_arg Fin.val h; simp at this
  simp [triMatrix_def, hne]

/-- Superdiagonal entry `(j, j + 1)` of `triMatrix a b`. -/
@[simp]
theorem triMatrix_apply_superdiag {m : ℕ} (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) (j : Fin m) :
    triMatrix a b j.castSucc j.succ = b j := by
  have hne : j.castSucc ≠ j.succ := fun h ↦ by have := congr_arg Fin.val h; simp at this
  have h1 : ¬ (j.succ.val + 1 = j.castSucc.val) := by simp [Fin.val_succ, Fin.val_castSucc]; omega
  have h2 : j.castSucc.val + 1 = j.succ.val := by simp [Fin.val_succ, Fin.val_castSucc]
  simp only [triMatrix_def, Matrix.of_apply, hne, h1, h2, ↓reduceIte, ↓reduceDIte]
  rfl

/-- Entries of `triMatrix a b` vanish whenever `|i - j| ≥ 2`. -/
theorem triMatrix_apply_of_dist_ge_two {m : ℕ} (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ)
    {i j : Fin (m + 1)} (hdist : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    triMatrix a b i j = 0 := by
  have h1 : i ≠ j := by rintro rfl; omega
  have h2 : j.val + 1 ≠ i.val := by omega
  have h3 : i.val + 1 ≠ j.val := by omega
  simp [triMatrix_def, h1, h2, h3]

/-- `triMatrix a b` is symmetric. -/
theorem triMatrix_transpose {m : ℕ} (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) :
    (triMatrix a b)ᵀ = triMatrix a b := by
  ext i j
  simp only [Matrix.transpose_apply, triMatrix_def, Matrix.of_apply]
  by_cases h1 : j = i
  · subst h1; simp
  · have h1' : i ≠ j := Ne.symm h1
    by_cases h2 : i.val + 1 = j.val
    · have h3 : j.val + 1 ≠ i.val := by omega
      simp [h1, h1', h2, h3]
    · by_cases h3 : j.val + 1 = i.val
      · simp [h1, h1', h2, h3]
      · simp [h1, h1', h2, h3]

/-- Three-term action of `triMatrix a b` on a vector `v`. -/
theorem triMatrix_mulVec_apply {m : ℕ} (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ)
    (v : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (triMatrix a b *ᵥ v) i =
      (if h : 0 < i.val then b ⟨i.val - 1, by omega⟩ * v ⟨i.val - 1, by omega⟩ else 0) +
      a i * v i +
      (if h : i.val < m then b ⟨i.val, h⟩ * v ⟨i.val + 1, by omega⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin (m + 1), triMatrix a b i j * v j =
      (if j.val + 1 = i.val then
        (if h : 0 < i.val then b ⟨i.val - 1, by omega⟩ * v ⟨i.val - 1, by omega⟩ else 0)
      else 0) +
      (if i = j then a i * v i else 0) +
      (if i.val + 1 = j.val then
        (if h : i.val < m then b ⟨i.val, h⟩ * v ⟨i.val + 1, by omega⟩ else 0)
      else 0) := by
    intro j
    by_cases h1 : i = j
    · subst h1
      have ha : ¬ (i.val + 1 = i.val) := by omega
      simp only [triMatrix_apply_diag, ↓reduceIte, ha, zero_add, add_zero]
    · by_cases h2 : j.val + 1 = i.val
      · have h3 : ¬ (i.val + 1 = j.val) := by omega
        have hpos : 0 < i.val := by omega
        have hj : j = ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        have hsub : triMatrix a b i j = b ⟨i.val - 1, by omega⟩ := by
          have := triMatrix_apply_subdiag a b ⟨i.val - 1, by omega⟩
          convert this using 2 <;> exact Fin.ext (by simp; omega)
        simp only [h1, h2, h3, hpos, ↓reduceIte, ↓reduceDIte, add_zero]
        rw [hsub]
        exact congr_arg (b ⟨i.val - 1, by omega⟩ * v ·) hj
      · by_cases h3 : i.val + 1 = j.val
        · have hlt : i.val < m := by omega
          have hsup : triMatrix a b i j = b ⟨i.val, hlt⟩ := by
            have := triMatrix_apply_superdiag a b ⟨i.val, hlt⟩
            rw [show (⟨i.val, hlt⟩ : Fin m).castSucc = i from Fin.ext rfl,
              show (⟨i.val, hlt⟩ : Fin m).succ = j from Fin.ext (by simp [h3])] at this
            exact this
          simp only [h1, h2, h3, hlt, ↓reduceIte, ↓reduceDIte, zero_add]
          rw [hsup]
        · have hdist : i.val + 1 < j.val ∨ j.val + 1 < i.val := by
            have : i.val ≠ j.val := fun h ↦ h1 (Fin.ext h)
            omega
          simp only [h1, h2, h3, ↓reduceIte, zero_add, triMatrix_apply_of_dist_ge_two a b hdist,
            zero_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · by_cases hpos : 0 < i.val
      · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin (m + 1))]
        · simp [hpos, show i.val - 1 + 1 = i.val by omega]
        · intro j _ hj
          have hne : j.val + 1 ≠ i.val := fun h ↦ hj (Fin.ext (by simp; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hpos, ↓reduceDIte]
        exact Finset.sum_eq_zero fun j _ ↦ by
          have : j.val + 1 ≠ i.val := by omega
          simp [this]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hlt : i.val < m
    · rw [Finset.sum_eq_single (⟨i.val + 1, by omega⟩ : Fin (m + 1))]
      · simp [hlt]
      · intro j _ hj
        have hne : i.val + 1 ≠ j.val := fun h ↦ hj (Fin.ext (by simp; omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hlt, ↓reduceDIte]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have : i.val + 1 ≠ j.val := by omega
        simp [this]

/-- Diagonal entries `a` of the Gram matrix `B(x, y) B(x, y)ᴴ`. -/
def bidiagDiag {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases (x 0 ^ 2) (fun i ↦ y i ^ 2 + x i.succ ^ 2)

/-- Definitional expansion of `ProbabilityTheory.bidiagDiag`. -/
theorem bidiagDiag_def {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) :
    bidiagDiag x y = Fin.cases (x 0 ^ 2) (fun i ↦ y i ^ 2 + x i.succ ^ 2) := (rfl)

/-- Subdiagonal entries `b` of the Gram matrix `B(x, y) B(x, y)ᴴ`. -/
def bidiagSubdiag {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ x i.castSucc * y i

/-- Definitional expansion of `ProbabilityTheory.bidiagSubdiag`. -/
theorem bidiagSubdiag_def {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) (i : Fin m) :
    bidiagSubdiag x y i = x i.castSucc * y i := (rfl)

/-- `bidiagGram x y` is the complexification of `triMatrix (bidiagDiag x y) (bidiagSubdiag x y)`. -/
theorem map_ofReal_triMatrix_bidiag {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) :
    (triMatrix (bidiagDiag x y) (bidiagSubdiag x y)).map Complex.ofReal = bidiagGram x y := by
  ext i j
  simp only [Matrix.map_apply]
  by_cases h1 : i = j
  · subst h1
    rw [triMatrix_apply_diag]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp [bidiagDiag]
    · simp [bidiagDiag]
  · by_cases h2 : j.val + 1 = i.val
    · have hjlt : j.val < m := by omega
      set k : Fin m := ⟨j.val, hjlt⟩
      have hi : i = k.succ := Fin.ext h2.symm
      have hj : j = k.castSucc := Fin.ext rfl
      rw [hi, hj, triMatrix_apply_subdiag, bidiagGram_apply_succ_castSucc]
      simp [bidiagSubdiag, mul_comm]
    · by_cases h3 : i.val + 1 = j.val
      · have hilt : i.val < m := by omega
        set k : Fin m := ⟨i.val, hilt⟩
        have hi : i = k.castSucc := Fin.ext rfl
        have hj : j = k.succ := Fin.ext h3.symm
        rw [hi, hj, triMatrix_apply_superdiag, bidiagGram_apply_castSucc_succ]
        simp [bidiagSubdiag]
      · have hdist : i.val + 1 < j.val ∨ j.val + 1 < i.val := by
          have : i.val ≠ j.val := fun h ↦ h1 (Fin.ext h)
          omega
        rw [triMatrix_apply_of_dist_ge_two _ _ hdist, bidiagGram_apply_of_dist_ge_two _ _ hdist,
          Complex.ofReal_zero]

/-- Interleave `x : Fin (m + 1) → ℝ` (even coordinates) and `y : Fin m → ℝ` (odd coordinates) into
a single vector in `Fin (2 * m + 1) → ℝ`. -/
def packXY {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) : Fin (2 * m + 1) → ℝ :=
  fun k ↦ if h : k.val % 2 = 0 then x ⟨k.val / 2, by omega⟩ else y ⟨k.val / 2, by omega⟩

/-- Definitional expansion of `ProbabilityTheory.packXY`. -/
theorem packXY_def {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) (k : Fin (2 * m + 1)) :
    packXY x y k =
      if h : k.val % 2 = 0 then x ⟨k.val / 2, by omega⟩ else y ⟨k.val / 2, by omega⟩ := (rfl)

/-- Extract the even coordinates (`0, 2, ..., 2m`) of `v : Fin (2 * m + 1) → ℝ`. -/
def unpackEven {m : ℕ} (v : Fin (2 * m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ v ⟨2 * i.val, by omega⟩

/-- Definitional expansion of `ProbabilityTheory.unpackEven`. -/
theorem unpackEven_def {m : ℕ} (v : Fin (2 * m + 1) → ℝ) (i : Fin (m + 1)) :
    unpackEven v i = v ⟨2 * i.val, by omega⟩ := (rfl)

/-- Extract the odd coordinates (`1, 3, ..., 2m - 1`) of `v : Fin (2 * m + 1) → ℝ`. -/
def unpackOdd {m : ℕ} (v : Fin (2 * m + 1) → ℝ) : Fin m → ℝ :=
  fun j ↦ v ⟨2 * j.val + 1, by omega⟩

/-- Definitional expansion of `ProbabilityTheory.unpackOdd`. -/
theorem unpackOdd_def {m : ℕ} (v : Fin (2 * m + 1) → ℝ) (j : Fin m) :
    unpackOdd v j = v ⟨2 * j.val + 1, by omega⟩ := (rfl)

/-- Unpacking even coordinates recovers `x` from `packXY x y`. -/
@[simp]
theorem unpackEven_packXY {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) :
    unpackEven (packXY x y) = x := by
  funext i; simp [unpackEven, packXY]

/-- Unpacking odd coordinates recovers `y` from `packXY x y`. -/
@[simp]
theorem unpackOdd_packXY {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) :
    unpackOdd (packXY x y) = y := by
  funext j
  simp only [unpackOdd, packXY]
  have hmod : ¬ ((2 * j.val + 1) % 2 = 0) := by omega
  have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
  simp only [hmod, ↓reduceDIte, hdiv]

/-- Repacking unpacked even and odd coordinates recovers `v`. -/
@[simp]
theorem packXY_unpack {m : ℕ} (v : Fin (2 * m + 1) → ℝ) :
    packXY (unpackEven v) (unpackOdd v) = v := by
  funext k
  simp only [packXY, unpackEven, unpackOdd]
  split_ifs with h
  · congr 1; exact Fin.ext (by simp; omega)
  · congr 1; exact Fin.ext (by simp; omega)

/-- Helper connecting a coordinatewise Fréchet derivative to a matrix linear map. -/
theorem hasFDerivAt_of_coord {n : ℕ} {Φ : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (J : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i, HasFDerivAt (fun v ↦ Φ v i)
      (∑ j : Fin n, J i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x) :
    HasFDerivAt Φ (Matrix.toLin' J).toContinuousLinearMap x := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  refine (h i).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp [Matrix.mulVec, dotProduct]

/-- The determinant of `(Matrix.toLin' J).toContinuousLinearMap` equals `J.det`. -/
theorem det_toLin'_toContinuousLinearMap {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.toLin' J).toContinuousLinearMap.det = J.det := by
  rw [ContinuousLinearMap.det]
  simp

/-- Product over `Fin (2 * m + 1)` splits into even (`Fin (m + 1)`) and odd (`Fin m`) factors. -/
theorem prod_fin_two_mul_add_one {m : ℕ} (f : Fin (2 * m + 1) → ℝ) :
    ∏ k : Fin (2 * m + 1), f k =
      (∏ i : Fin (m + 1), f ⟨2 * i.val, by omega⟩) *
        (∏ j : Fin m, f ⟨2 * j.val + 1, by omega⟩) := by
  let e : Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1) :=
    { toFun := Sum.elim (fun i ↦ ⟨2 * i.val, by omega⟩) (fun j ↦ ⟨2 * j.val + 1, by omega⟩)
      invFun := fun k ↦
        if h : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩ else Sum.inr ⟨k.val / 2, by omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl i => simp
        | inr j =>
            have h1 : ¬ ((2 * j.val + 1) % 2 = 0) := by omega
            have h2 : (2 * j.val + 1) / 2 = j.val := by omega
            simp only [Sum.elim_inr, h1, ↓reduceDIte, h2]
      right_inv := fun k ↦ by
        by_cases h : k.val % 2 = 0
        · simp only [h, ↓reduceDIte, Sum.elim_inl]; exact Fin.ext (by simp; omega)
        · simp only [h, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by simp; omega) }
  rw [← Fintype.prod_equiv e (fun s ↦ f (e s)) f (fun _ ↦ rfl), Fintype.prod_sum_type]
  rfl

end TridiagonalPacking

/-! ### Bidiagonal-to-tridiagonal map `(x, y) ↦ (a, b)` -/

section BidiagToTridiag

/-- Packed bidiagonal-to-tridiagonal map `(x, y) ↦ (a, b)` on `Fin (2 * m + 1) → ℝ`. -/
def xyToAB {m : ℕ} (v : Fin (2 * m + 1) → ℝ) : Fin (2 * m + 1) → ℝ :=
  packXY (bidiagDiag (unpackEven v) (unpackOdd v)) (bidiagSubdiag (unpackEven v) (unpackOdd v))

/-- Explicit coordinate formula for `xyToAB v` at even coordinate `0`. -/
@[simp]
theorem xyToAB_zero {m : ℕ} (v : Fin (2 * m + 1) → ℝ) :
    xyToAB v 0 = v 0 ^ 2 := by
  have h := congr_fun (unpackEven_packXY (bidiagDiag (unpackEven v) (unpackOdd v))
    (bidiagSubdiag (unpackEven v) (unpackOdd v))) 0
  simpa [xyToAB, unpackEven, bidiagDiag] using h

/-- Explicit coordinate formula for `xyToAB v` at even coordinate `2 * (i + 1)`. -/
theorem xyToAB_even_succ {m : ℕ} (v : Fin (2 * m + 1) → ℝ) (i : Fin m) :
    xyToAB v ⟨2 * i.succ.val, by omega⟩ =
      v ⟨2 * i.val + 1, by omega⟩ ^ 2 + v ⟨2 * i.succ.val, by omega⟩ ^ 2 := by
  have h := congr_fun (unpackEven_packXY (bidiagDiag (unpackEven v) (unpackOdd v))
    (bidiagSubdiag (unpackEven v) (unpackOdd v))) i.succ
  simpa [xyToAB, unpackEven, unpackOdd, bidiagDiag] using h

/-- Explicit coordinate formula for `xyToAB v` at odd coordinate `2 * i + 1`. -/
theorem xyToAB_odd {m : ℕ} (v : Fin (2 * m + 1) → ℝ) (i : Fin m) :
    xyToAB v ⟨2 * i.val + 1, by omega⟩ =
      v ⟨2 * i.val, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ := by
  have h := congr_fun (unpackOdd_packXY (bidiagDiag (unpackEven v) (unpackOdd v))
    (bidiagSubdiag (unpackEven v) (unpackOdd v))) i
  simpa [xyToAB, unpackEven, unpackOdd, bidiagSubdiag] using h

/-- Explicit lower-triangular Jacobian matrix of `xyToAB` at `v`. -/
def xyToABJac {m : ℕ} (v : Fin (2 * m + 1) → ℝ) : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
  Matrix.of fun k j ↦
    if k.val = 0 then
      if j.val = 0 then 2 * v 0 else 0
    else if k.val % 2 = 0 then
      if j.val + 1 = k.val then 2 * v ⟨k.val - 1, by omega⟩
      else if j = k then 2 * v k
      else 0
    else
      if j.val + 1 = k.val then v k
      else if j = k then v ⟨k.val - 1, by omega⟩
      else 0

private lemma hasFDerivAt_proj_sq {n : ℕ} (k : Fin n) (v : Fin n → ℝ) :
    HasFDerivAt (fun w : Fin n → ℝ ↦ w k ^ 2)
      ((2 * v k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k) v := by
  have hp := hasFDerivAt_apply (𝕜 := ℝ) k v
  have hsq : (fun w : Fin n → ℝ ↦ w k ^ 2) = fun w ↦ w k * w k := funext fun w ↦ pow_two _
  rw [hsq]
  simpa [two_mul, add_smul] using hp.fun_mul hp

private lemma hasFDerivAt_proj_mul {n : ℕ} (a b : Fin n) (v : Fin n → ℝ) :
    HasFDerivAt (fun w : Fin n → ℝ ↦ w a * w b)
      (v b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a +
        v a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) b) v := by
  have ha := hasFDerivAt_apply (𝕜 := ℝ) a v
  have hb := hasFDerivAt_apply (𝕜 := ℝ) b v
  simpa [add_comm] using ha.fun_mul hb

/-- `xyToAB` has Fréchet derivative `xyToABJac v` everywhere on `Fin (2 * m + 1) → ℝ`. -/
theorem hasFDerivAt_xyToAB {m : ℕ} (v : Fin (2 * m + 1) → ℝ) :
    HasFDerivAt (xyToAB (m := m)) (Matrix.toLin' (xyToABJac v)).toContinuousLinearMap v := by
  refine hasFDerivAt_of_coord (xyToABJac v) fun k ↦ ?_
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext hk0
    subst hk
    have hfun : (fun w : Fin (2 * m + 1) → ℝ ↦ xyToAB w 0) = fun w ↦ w 0 ^ 2 :=
      funext fun w ↦ xyToAB_zero w
    rw [hfun]
    have hsum : ∑ j : Fin (2 * m + 1), xyToABJac v 0 j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * m + 1) ↦ ℝ) j =
        (2 * v 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * m + 1) ↦ ℝ) 0 := by
      rw [Finset.sum_eq_single (0 : Fin (2 * m + 1))]
      · simp [xyToABJac]
      · intro j _ hj
        simp [xyToABJac, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    exact hasFDerivAt_proj_sq (0 : Fin (2 * m + 1)) v
  · by_cases hmod : k.val % 2 = 0
    · set i : Fin m := ⟨k.val / 2 - 1, by omega⟩
      have hkeq : k = ⟨2 * i.succ.val, by omega⟩ := Fin.ext (by simp [i]; omega)
      set kprev : Fin (2 * m + 1) := ⟨k.val - 1, by omega⟩
      have hprev_eq : kprev = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by simp [kprev, i]; omega)
      have hfun : (fun w : Fin (2 * m + 1) → ℝ ↦ xyToAB w k) =
          fun w ↦ w kprev ^ 2 + w k ^ 2 := funext fun w ↦ by
        rw [hkeq, xyToAB_even_succ, ← hkeq, ← hprev_eq]
      rw [hfun]
      have hne : kprev ≠ k := fun h ↦ by have := congr_arg Fin.val h; simp [kprev] at this; omega
      have hsum : ∑ j : Fin (2 * m + 1), xyToABJac v k j •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * m + 1) ↦ ℝ) j =
          (2 * v kprev) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) kprev +
            (2 * v k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k := by
        rw [← Finset.sum_subset (s₁ := {kprev, k}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne]
          have h1 : kprev.val + 1 = k.val := by simp [kprev]; omega
          have h2 : ¬ (k.val + 1 = k.val) := by omega
          simp only [xyToABJac, Matrix.of_apply, hk0, hmod, h1, h2, ↓reduceIte, kprev]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have h1 : ¬ (j.val + 1 = k.val) := fun h ↦ hj.1 (Fin.ext (by simp [kprev]; omega))
          simp only [xyToABJac, Matrix.of_apply, hk0, hmod, h1, hj.2, ↓reduceIte, zero_smul]
      rw [hsum]
      exact (hasFDerivAt_proj_sq kprev v).fun_add (hasFDerivAt_proj_sq k v)
    · set i : Fin m := ⟨k.val / 2, by omega⟩
      have hkeq : k = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
      set kprev : Fin (2 * m + 1) := ⟨k.val - 1, by omega⟩
      have hprev_eq : kprev = ⟨2 * i.val, by omega⟩ := Fin.ext (by simp [kprev, i]; omega)
      have hfun : (fun w : Fin (2 * m + 1) → ℝ ↦ xyToAB w k) =
          fun w ↦ w kprev * w k := funext fun w ↦ by
        rw [hkeq, xyToAB_odd, ← hkeq, ← hprev_eq]
      rw [hfun]
      have hne : kprev ≠ k := fun h ↦ by have := congr_arg Fin.val h; simp [kprev] at this; omega
      have hsum : ∑ j : Fin (2 * m + 1), xyToABJac v k j •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * m + 1) ↦ ℝ) j =
          v k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) kprev +
            v kprev • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k := by
        rw [← Finset.sum_subset (s₁ := {kprev, k}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne]
          have h1 : kprev.val + 1 = k.val := by simp [kprev]; omega
          have h2 : ¬ (k.val + 1 = k.val) := by omega
          simp only [xyToABJac, Matrix.of_apply, hk0, hmod, h1, h2, ↓reduceIte, kprev]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have h1 : ¬ (j.val + 1 = k.val) := fun h ↦ hj.1 (Fin.ext (by simp [kprev]; omega))
          simp only [xyToABJac, Matrix.of_apply, hk0, hmod, h1, hj.2, ↓reduceIte, zero_smul]
      rw [hsum]
      exact hasFDerivAt_proj_mul kprev k v

/-- Exact determinant of the bidiagonal-to-tridiagonal Jacobian:
`2 ^ (m + 1) * (∏ x_i) * (∏_{j < m} x_j)`. -/
theorem det_xyToABJac {m : ℕ} (v : Fin (2 * m + 1) → ℝ) :
    (xyToABJac v).det =
      (2 : ℝ) ^ (m + 1) * (∏ i : Fin (m + 1), unpackEven v i) *
        (∏ j : Fin m, unpackEven v j.castSucc) := by
  have hlow : (xyToABJac v).IsLowerTriangular := by
    intro k j hlt
    have hlt' : k.val < j.val := hlt
    have hne : j ≠ k := fun h ↦ by subst h; omega
    have h1 : ¬ (j.val + 1 = k.val) := by omega
    by_cases hk0 : k.val = 0
    · have hk : k = 0 := Fin.ext hk0
      have hj_ne : j ≠ 0 := fun h ↦ by subst h; subst hk; omega
      simp [xyToABJac, hk, hj_ne]
    · have hk_ne : k ≠ 0 := fun h ↦ hk0 (by rw [h]; rfl)
      by_cases hmod : k.val % 2 = 0 <;> simp [xyToABJac, hk_ne, hmod, hne, h1]
  rw [Matrix.det_of_isLowerTriangular _ hlow, prod_fin_two_mul_add_one]
  have heven : ∏ i : Fin (m + 1), xyToABJac v ⟨2 * i.val, by omega⟩ ⟨2 * i.val, by omega⟩ =
      (2 : ℝ) ^ (m + 1) * ∏ i : Fin (m + 1), unpackEven v i := by
    rw [show (2 : ℝ) ^ (m + 1) = ∏ _ : Fin (m + 1), (2 : ℝ) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0; simp [xyToABJac, unpackEven]
    · have h20 : ¬ (2 * i.val = 0) := by omega
      have hmod : (2 * i.val) % 2 = 0 := by omega
      simp [xyToABJac, unpackEven, h20, hmod]
  have hodd : ∏ j : Fin m, xyToABJac v ⟨2 * j.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ =
      ∏ j : Fin m, unpackEven v j.castSucc := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hne0 : ¬ (2 * j.val + 1 = 0) := by omega
    have hmod : ¬ ((2 * j.val + 1) % 2 = 0) := by omega
    have h1 : ¬ (2 * j.val + 1 + 1 = 2 * j.val + 1) := by omega
    simp only [xyToABJac, Matrix.of_apply, hne0, ↓reduceIte, hmod, h1, unpackEven, Fin.val_castSucc]
    rfl
  rw [heven, hodd]

/-- `xyToAB` is injective on the strictly positive orthant `{v | ∀ k, 0 < v k}`. -/
theorem injOn_xyToAB (m : ℕ) :
    Set.InjOn (xyToAB (m := m)) {v : Fin (2 * m + 1) → ℝ | ∀ k, 0 < v k} := by
  intro v hv w hw hEq
  have hcoord : ∀ n (hn : n < 2 * m + 1), v ⟨n, hn⟩ = w ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro hn
        by_cases h0 : n = 0
        · subst h0
          change v 0 = w 0
          have hsq : v 0 ^ 2 = w 0 ^ 2 := by
            have := congr_fun hEq 0; simpa [xyToAB_zero] using this
          have hv0 : 0 < v 0 := hv 0
          have hw0 : 0 < w 0 := hw 0
          nlinarith
        · by_cases hmod : n % 2 = 0
          · set i : Fin m := ⟨n / 2 - 1, by omega⟩
            have hne : (⟨n, hn⟩ : Fin (2 * m + 1)) = ⟨2 * i.succ.val, by omega⟩ :=
              Fin.ext (by simp [i]; omega)
            have hprev := ih (2 * i.val + 1) (by simp [i]; omega) (by omega)
            have hsum : v ⟨2 * i.val + 1, by omega⟩ ^ 2 + v ⟨2 * i.succ.val, by omega⟩ ^ 2 =
                w ⟨2 * i.val + 1, by omega⟩ ^ 2 + w ⟨2 * i.succ.val, by omega⟩ ^ 2 := by
              have hval := congr_fun hEq ⟨2 * i.succ.val, by omega⟩
              rw [xyToAB_even_succ, xyToAB_even_succ] at hval
              exact hval
            rw [hprev] at hsum
            have hsq : v ⟨n, hn⟩ ^ 2 = w ⟨n, hn⟩ ^ 2 := by rw [hne]; linarith
            have hvn : 0 < v ⟨n, hn⟩ := hv _
            have hwn : 0 < w ⟨n, hn⟩ := hw _
            nlinarith
          · set i : Fin m := ⟨n / 2, by omega⟩
            have hne : (⟨n, hn⟩ : Fin (2 * m + 1)) = ⟨2 * i.val + 1, by omega⟩ :=
              Fin.ext (by simp [i]; omega)
            have hprev := ih (2 * i.val) (by simp [i]; omega) (by omega)
            have hmul : v ⟨2 * i.val, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ =
                w ⟨2 * i.val, by omega⟩ * w ⟨2 * i.val + 1, by omega⟩ := by
              have := congr_fun hEq ⟨2 * i.val + 1, by omega⟩
              simpa [xyToAB_odd] using this
            rw [hprev] at hmul
            have hpos : 0 < w ⟨2 * i.val, by omega⟩ := hw _
            rw [hne]
            exact mul_left_cancel₀ hpos.ne' hmul
  exact funext fun k ↦ hcoord k.val k.isLt

end BidiagToTridiag

/-! ### Krylov vectors and the tridiagonal moment map `(a, b) ↦ (⟨e₀, T^k e₀⟩)` -/

section TridiagonalMomentMap

/-- The `r`-th Krylov vector `T(u)^r e₀` of the symmetric tridiagonal matrix encoded by `u`. -/
def triPowVec {m : ℕ} (u : Fin (2 * m + 1) → ℝ) (r : ℕ) : Fin (m + 1) → ℝ :=
  (triMatrix (unpackEven u) (unpackOdd u) ^ r) *ᵥ Pi.single (M := fun _ ↦ ℝ) (0 : Fin (m + 1)) 1

/-- Definitional expansion of `ProbabilityTheory.triPowVec`. -/
theorem triPowVec_def {m : ℕ} (u : Fin (2 * m + 1) → ℝ) (r : ℕ) :
    triPowVec u r =
      (triMatrix (unpackEven u) (unpackOdd u) ^ r) *ᵥ
        Pi.single (M := fun _ ↦ ℝ) (0 : Fin (m + 1)) 1 := (rfl)

/-- Recurrence `triPowVec u (r + 1) = T(u) *ᵥ triPowVec u r`. -/
theorem triPowVec_succ {m : ℕ} (u : Fin (2 * m + 1) → ℝ) (r : ℕ) :
    triPowVec u (r + 1) = triMatrix (unpackEven u) (unpackOdd u) *ᵥ triPowVec u r := by
  simp only [triPowVec, pow_succ', Matrix.mulVec_mulVec]

/-- Base Krylov vector `triPowVec u 0 = e₀`. -/
@[simp]
theorem triPowVec_zero {m : ℕ} (u : Fin (2 * m + 1) → ℝ) :
    triPowVec u 0 = Pi.single (M := fun _ ↦ ℝ) (0 : Fin (m + 1)) 1 := by
  rw [triPowVec, pow_zero, Matrix.one_mulVec]

/-- Support bound: `(T(u)^r e₀)_i = 0` whenever `r < i`. -/
theorem triPowVec_eq_zero_of_lt {m : ℕ} (u : Fin (2 * m + 1) → ℝ) :
    ∀ (r : ℕ) (i : Fin (m + 1)), r < i.val → triPowVec u r i = 0
  | 0, i, hlt => by
      have hne : i ≠ 0 := fun h ↦ by subst h; simp at hlt
      simp [triPowVec_zero, Pi.single_eq_of_ne hne]
  | r + 1, i, hlt => by
      rw [triPowVec_succ, triMatrix_mulVec_apply]
      have h1 : (if h : 0 < i.val then
          unpackOdd u ⟨i.val - 1, by omega⟩ * triPowVec u r ⟨i.val - 1, by omega⟩ else 0) = 0 := by
        split_ifs with h
        · rw [triPowVec_eq_zero_of_lt u r ⟨i.val - 1, by omega⟩ (by simp; omega), mul_zero]
        · rfl
      have h2 : triPowVec u r i = 0 := triPowVec_eq_zero_of_lt u r i (by omega)
      have h3 : (if h : i.val < m then
          unpackOdd u ⟨i.val, h⟩ * triPowVec u r ⟨i.val + 1, by omega⟩ else 0) = 0 := by
        split_ifs with h
        · rw [triPowVec_eq_zero_of_lt u r ⟨i.val + 1, by omega⟩ (by simp; omega), mul_zero]
        · rfl
      rw [h1, h2, h3]; ring

/-- Diagonal Krylov entry `(T(u)^r e₀)_r = ∏_{s < r} b_s`. -/
theorem triPowVec_diag {m : ℕ} (u : Fin (2 * m + 1) → ℝ) :
    ∀ (r : ℕ) (hr : r < m + 1),
      triPowVec u r ⟨r, hr⟩ = ∏ s : Fin r, unpackOdd u ⟨s.val, by omega⟩
  | 0, hr => by simp [triPowVec_zero]
  | r + 1, hr => by
      rw [triPowVec_succ, triMatrix_mulVec_apply]
      have hpos : 0 < (⟨r + 1, hr⟩ : Fin (m + 1)).val := by simp
      have hmid : triPowVec u r ⟨r + 1, hr⟩ = 0 := triPowVec_eq_zero_of_lt u r _ (by simp)
      have htop : (if h : r + 1 < m then
          unpackOdd u ⟨r + 1, h⟩ * triPowVec u r ⟨r + 2, by omega⟩ else 0) = 0 := by
        split_ifs with h
        · rw [triPowVec_eq_zero_of_lt u r ⟨r + 2, by omega⟩ (by simp), mul_zero]
        · rfl
      simp only [hpos, ↓reduceDIte, hmid, mul_zero, add_zero]
      rw [show (if h : r + 1 < m then
          unpackOdd u ⟨r + 1, h⟩ * triPowVec u r ⟨r + 1 + 1, by omega⟩ else 0) = 0 from htop,
        add_zero]
      have hprev := triPowVec_diag u r (by omega)
      simp only [Nat.add_sub_cancel]
      rw [hprev, Fin.prod_univ_castSucc, mul_comm]
      rfl

/-- Krylov matrix `K(u)` whose `r`-th column is `T(u)^r e₀`. -/
def krylovMatrix {m : ℕ} (u : Fin (2 * m + 1) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i r ↦ triPowVec u r.val i

/-- Definitional expansion of `ProbabilityTheory.krylovMatrix`. -/
theorem krylovMatrix_def {m : ℕ} (u : Fin (2 * m + 1) → ℝ) :
    krylovMatrix u = Matrix.of fun i r ↦ triPowVec u r.val i := (rfl)

/-- Exact determinant of the upper-triangular Krylov matrix:
`det K(u) = ∏_{s < m} b_s ^ (m - s)`. -/
theorem det_krylovMatrix {m : ℕ} (u : Fin (2 * m + 1) → ℝ) :
    (krylovMatrix u).det = ∏ s : Fin m, (unpackOdd u s) ^ (m - s.val) := by
  have hup : (krylovMatrix u).IsUpperTriangular := fun i r hlt ↦
    triPowVec_eq_zero_of_lt u r.val i hlt
  rw [Matrix.det_of_isUpperTriangular hup]
  have hdiag : ∏ r : Fin (m + 1), krylovMatrix u r r =
      ∏ r : Fin (m + 1), ∏ s ∈ Finset.univ.filter (fun s : Fin m ↦ s.val < r.val),
        unpackOdd u s := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [krylovMatrix, Matrix.of_apply, triPowVec_diag u r.val r.isLt]
    refine Finset.prod_bij (fun (s : Fin r.val) _ ↦ (⟨s.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro s _; simp [s.isLt]
    · intro s₁ _ s₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact ⟨⟨s.val, hs⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro _ _; rfl
  rw [hdiag, Finset.prod_comm'
    (s' := fun s : Fin m ↦ Finset.univ.filter (fun r : Fin (m + 1) ↦ s.val < r.val))]
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_const]
    congr 1
    have hbij : Finset.univ.filter (fun r : Fin (m + 1) ↦ s.val < r.val) =
        (Finset.Ioo s.val (m +
          1)).attach.image (fun x ↦ ⟨x.val, (Finset.mem_Ioo.mp x.property).2⟩) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_Ioo]
      exact ⟨fun h ↦ ⟨r.val, ⟨h, r.isLt⟩, Fin.ext rfl⟩,
        fun ⟨x, ⟨hx, _⟩, hx'⟩ ↦ by subst hx'; exact hx⟩
    rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (congr_arg Fin.val h)),
      Finset.card_attach, Nat.card_Ioo]
    omega
  · intro r s; simp

/-- Dependency of `triPowVec u r`: it only depends on coordinates `< 2 * r` of `u`. -/
theorem triPowVec_congr {m : ℕ} :
    ∀ (r : ℕ) {u v : Fin (2 * m + 1) → ℝ},
      (∀ k : Fin (2 * m + 1), k.val < 2 * r → u k = v k) →
      triPowVec u r = triPowVec v r
  | 0, _, _, _ => by simp [triPowVec_zero]
  | r + 1, u, v, h => by
      have hIH := triPowVec_congr r (u := u) (v := v) fun k hk ↦ h k (by omega)
      funext i
      by_cases hgt : r + 1 < i.val
      · rw [triPowVec_eq_zero_of_lt u (r + 1) i hgt, triPowVec_eq_zero_of_lt v (r + 1) i hgt]
      · rw [triPowVec_succ, triPowVec_succ, triMatrix_mulVec_apply, triMatrix_mulVec_apply, hIH]
        congr 1
        · congr 1
          · split_ifs with hpos
            · rw [show unpackOdd u ⟨i.val - 1, by omega⟩ = unpackOdd v ⟨i.val - 1, by omega⟩ from
                h ⟨2 * (i.val - 1) + 1, by omega⟩ (by simp; omega)]
            · rfl
          · by_cases hi : i.val ≤ r
            · rw [show unpackEven u i = unpackEven v i from
                h ⟨2 * i.val, by omega⟩ (by simp; omega)]
            · have hz : triPowVec v r i = 0 := triPowVec_eq_zero_of_lt v r i (by omega)
              simp [hz]
        · split_ifs with hlt
          · by_cases hi : i.val + 1 ≤ r
            · rw [show unpackOdd u ⟨i.val, hlt⟩ = unpackOdd v ⟨i.val, hlt⟩ from
                h ⟨2 * i.val + 1, by omega⟩ (by simp; omega)]
            · have hz : triPowVec v r ⟨i.val + 1, by omega⟩ = 0 :=
                triPowVec_eq_zero_of_lt v r ⟨i.val + 1, by omega⟩ (by simp; omega)
              simp [hz]
          · rfl

/-- Refined dependency: for `i ≤ r`, `(T(u)^{r+1} e₀)_i` depends only on coordinates `< 2*r + 1`. -/
theorem triPowVec_succ_congr_of_le {m : ℕ} (r : ℕ) {u v : Fin (2 * m + 1) → ℝ}
    (h : ∀ k : Fin (2 * m + 1), k.val < 2 * r + 1 → u k = v k)
    {i : Fin (m + 1)} (hi : i.val ≤ r) :
    triPowVec u (r + 1) i = triPowVec v (r + 1) i := by
  have hprev := triPowVec_congr r (u := u) (v := v) fun k hk ↦ h k (by omega)
  rw [triPowVec_succ, triPowVec_succ, triMatrix_mulVec_apply, triMatrix_mulVec_apply, hprev]
  congr 1
  · congr 1
    · split_ifs with hpos
      · rw [show unpackOdd u ⟨i.val - 1, by omega⟩ = unpackOdd v ⟨i.val - 1, by omega⟩ from
          h ⟨2 * (i.val - 1) + 1, by omega⟩ (by simp; omega)]
      · rfl
    · rw [show unpackEven u i = unpackEven v i from h ⟨2 * i.val, by omega⟩ (by simp; omega)]
  · split_ifs with hlt
    · by_cases hir : i.val < r
      · rw [show unpackOdd u ⟨i.val, hlt⟩ = unpackOdd v ⟨i.val, hlt⟩ from
          h ⟨2 * i.val + 1, by omega⟩ (by simp; omega)]
      · have hz : triPowVec v r ⟨i.val + 1, by omega⟩ = 0 :=
          triPowVec_eq_zero_of_lt v r ⟨i.val + 1, by omega⟩ (by simp; omega)
        simp [hz]
    · rfl

private lemma differentiableAt_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    {g : ι → (Fin n → ℝ) → ℝ} {u : Fin n → ℝ} (hg : ∀ a ∈ s, DifferentiableAt ℝ (g a) u) :
    DifferentiableAt ℝ (fun w ↦ ∏ a ∈ s, g a w) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfun : (fun w ↦ ∏ b ∈ insert a s, g b w) = fun w ↦ g a w * ∏ b ∈ s, g b w :=
        funext fun w ↦ Finset.prod_insert ha
      rw [hfun]
      exact (hg a (Finset.mem_insert_self a s)).fun_mul
        (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

/-- Every coordinate of `triPowVec u r` is differentiable in `u`. -/
theorem differentiableAt_triPowVec {m : ℕ} (u : Fin (2 * m + 1) → ℝ) :
    ∀ (r : ℕ) (i : Fin (m + 1)), DifferentiableAt ℝ (fun v ↦ triPowVec v r i) u
  | 0, i => by simp only [triPowVec_zero]; exact differentiableAt_const _
  | r + 1, i => by
      have hfun : (fun v ↦ triPowVec v (r + 1) i) = fun v ↦
          (if h : 0 < i.val then
            unpackOdd v ⟨i.val - 1, by omega⟩ * triPowVec v r ⟨i.val - 1, by omega⟩ else 0) +
          unpackEven v i * triPowVec v r i +
          (if h : i.val < m then
            unpackOdd v ⟨i.val, h⟩ * triPowVec v r ⟨i.val + 1, by omega⟩ else 0) :=
        funext fun v ↦ by rw [triPowVec_succ, triMatrix_mulVec_apply]
      rw [hfun]
      have h1 : DifferentiableAt ℝ (fun v ↦ if h : 0 < i.val then
          unpackOdd v ⟨i.val - 1, by omega⟩ * triPowVec v r ⟨i.val - 1, by omega⟩ else 0) u := by
        split_ifs with h
        · exact (show DifferentiableAt ℝ (fun v : Fin (2 * m + 1) → ℝ ↦
              v ⟨2 * (i.val - 1) + 1, by omega⟩) u from
            (hasFDerivAt_apply (𝕜 := ℝ) _ u).differentiableAt).fun_mul
            (differentiableAt_triPowVec u r _)
        · exact differentiableAt_const 0
      have h2 : DifferentiableAt ℝ (fun v ↦ unpackEven v i * triPowVec v r i) u :=
        (show DifferentiableAt ℝ (fun v : Fin (2 * m + 1) → ℝ ↦
            v ⟨2 * i.val, by omega⟩) u from
          (hasFDerivAt_apply (𝕜 := ℝ) _ u).differentiableAt).fun_mul
          (differentiableAt_triPowVec u r i)
      have h3 : DifferentiableAt ℝ (fun v ↦ if h : i.val < m then
          unpackOdd v ⟨i.val, h⟩ * triPowVec v r ⟨i.val + 1, by omega⟩ else 0) u := by
        split_ifs with h
        · exact (show DifferentiableAt ℝ (fun v : Fin (2 * m + 1) → ℝ ↦
              v ⟨2 * i.val + 1, by omega⟩) u from
            (hasFDerivAt_apply (𝕜 := ℝ) _ u).differentiableAt).fun_mul
            (differentiableAt_triPowVec u r _)
        · exact differentiableAt_const 0
      exact (h1.fun_add h2).fun_add h3

/-- The tridiagonal moment map `u ↦ ((T(u)^{k+1})_{0,0})_{k=0}^{2m}`. -/
def abToMoments {m : ℕ} (u : Fin (2 * m + 1) → ℝ) : Fin (2 * m + 1) → ℝ :=
  fun k ↦ (triMatrix (unpackEven u) (unpackOdd u) ^ (k.val + 1)) 0 0

/-- Definitional expansion of `ProbabilityTheory.abToMoments`. -/
theorem abToMoments_def {m : ℕ} (u : Fin (2 * m + 1) → ℝ) (k : Fin (2 * m + 1)) :
    abToMoments u k = (triMatrix (unpackEven u) (unpackOdd u) ^ (k.val + 1)) 0 0 := (rfl)

private lemma triMatrix_pow_zero_zero_eq_dot {m : ℕ} (u : Fin (2 * m + 1) → ℝ) (p q : ℕ) :
    (triMatrix (unpackEven u) (unpackOdd u) ^ (p + q)) 0 0 =
      dotProduct (triPowVec u p) (triPowVec u q) := by
  set T := triMatrix (unpackEven u) (unpackOdd u)
  set e₀ : Fin (m + 1) → ℝ := Pi.single (M := fun _ ↦ ℝ) (0 : Fin (m + 1)) 1
  have hTpsym : (T ^ p)ᵀ = T ^ p := by rw [Matrix.transpose_pow, triMatrix_transpose]
  have h1 : dotProduct (triPowVec u p) (triPowVec u q) =
      dotProduct e₀ ((T ^ p)ᵀ *ᵥ ((T ^ q) *ᵥ e₀)) := by
    calc dotProduct (triPowVec u p) (triPowVec u q)
        = dotProduct ((T ^ p) *ᵥ e₀) ((T ^ q) *ᵥ e₀) := rfl
      _ = dotProduct (e₀ ᵥ* (T ^ p)ᵀ) ((T ^ q) *ᵥ e₀) := by rw [Matrix.vecMul_transpose]
      _ = dotProduct e₀ ((T ^ p)ᵀ *ᵥ ((T ^ q) *ᵥ e₀)) := (Matrix.dotProduct_mulVec _ _ _).symm
  rw [h1, hTpsym, Matrix.mulVec_mulVec, ← pow_add]
  simp [e₀, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Even-index (`2*r`) decomposition of `abToMoments`: linear in `a_r = u (2*r)` with coefficient
`(∏_{s < r} b_s) ^ 2` plus a differentiable remainder depending only on coordinates `< 2*r`. -/
theorem abToMoments_even_decomp {m : ℕ} (r : Fin (m + 1)) :
    ∃ R : (Fin (2 * m + 1) → ℝ) → ℝ,
      (∀ u, DifferentiableAt ℝ R u) ∧
      (∀ u v, (∀ k : Fin (2 * m + 1), k.val < 2 * r.val → u k = v k) → R u = R v) ∧
      (∀ u, abToMoments u ⟨2 * r.val, by omega⟩ =
        R u + (∏ s : Fin r.val, unpackOdd u ⟨s.val, by omega⟩) ^ 2 *
          u ⟨2 * r.val, by omega⟩) := by
  let R : (Fin (2 * m + 1) → ℝ) → ℝ := fun u ↦
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if i = r ∧ j = r then 0
      else triPowVec u r.val i * triMatrix (unpackEven u) (unpackOdd u) i j * triPowVec u r.val j
  refine ⟨R, ?_, ?_, ?_⟩
  · intro u
    refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
    split_ifs with h
    · exact differentiableAt_const 0
    · have hT : DifferentiableAt ℝ
          (fun w : Fin (2 * m + 1) → ℝ ↦ triMatrix (unpackEven w) (unpackOdd w) i j) u := by
        simp only [triMatrix_def, Matrix.of_apply]
        split_ifs
        · exact (hasFDerivAt_apply (𝕜 := ℝ) _ u).differentiableAt
        · exact (hasFDerivAt_apply (𝕜 := ℝ) _ u).differentiableAt
        · exact (hasFDerivAt_apply (𝕜 := ℝ) _ u).differentiableAt
        · exact differentiableAt_const 0
      exact ((differentiableAt_triPowVec u r.val i).fun_mul hT).fun_mul
        (differentiableAt_triPowVec u r.val j)
  · intro u v h
    have hvec := triPowVec_congr r.val h
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · rfl
    · rw [hvec]
      by_cases hi : r.val < i.val
      · simp [triPowVec_eq_zero_of_lt v r.val i hi]
      · by_cases hj : r.val < j.val
        · simp [triPowVec_eq_zero_of_lt v r.val j hj]
        · have hTeq : triMatrix (unpackEven u) (unpackOdd u) i j =
              triMatrix (unpackEven v) (unpackOdd v) i j := by
            simp only [triMatrix_def, Matrix.of_apply]
            split_ifs with h1 h2 h3
            · subst h1
              have hne : i ≠ r := fun hr ↦ hij ⟨hr, hr⟩
              have hilt : i.val < r.val := lt_of_le_of_ne (not_lt.mp hi) (fun h' ↦ hne (Fin.ext h'))
              exact h ⟨2 * i.val, by omega⟩ (by simp; omega)
            · exact h ⟨2 * j.val + 1, by omega⟩ (by simp; omega)
            · exact h ⟨2 * i.val + 1, by omega⟩ (by simp; omega)
            · rfl
          rw [hTeq]
  · intro u
    have hpow : 2 * r.val + 1 = r.val + (r.val + 1) := by omega
    simp only [abToMoments, hpow, triMatrix_pow_zero_zero_eq_dot, triPowVec_succ,
      dotProduct, Matrix.mulVec]
    have hsum : ∑ i : Fin (m + 1), triPowVec u r.val i *
          ∑ j : Fin (m + 1), triMatrix (unpackEven u) (unpackOdd u) i j * triPowVec u r.val j =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          triPowVec u r.val i * triMatrix (unpackEven u) (unpackOdd u) i j *
            triPowVec u r.val j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    have hsplit : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          triPowVec u r.val i * triMatrix (unpackEven u) (unpackOdd u) i j * triPowVec u r.val j =
        R u + triPowVec u r.val r * triMatrix (unpackEven u) (unpackOdd u) r r *
          triPowVec u r.val r := by
      simp only [R]
      rw [← Finset.sum_product', ← Finset.sum_product']
      have hmem : (r, r) ∈ (Finset.univ : Finset (Fin (m + 1))) ×ˢ Finset.univ :=
        Finset.mem_product.mpr ⟨Finset.mem_univ r, Finset.mem_univ r⟩
      rw [← Finset.add_sum_erase _ _ hmem, add_comm]
      congr 1
      rw [← Finset.add_sum_erase _ _ hmem]
      simp only [and_self, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : ¬ (p.1 = r ∧ p.2 = r) := fun h ↦ by
        have : p = (r, r) := Prod.ext h.1 h.2
        exact (Finset.mem_erase.mp hp).1 this
      simp [hne]
    rw [hsplit, triMatrix_apply_diag, triPowVec_diag u r.val r.isLt]
    simp only [unpackEven]
    ring

/-- Odd-index (`2*r + 1`) decomposition of `abToMoments`: quadratic in `b_r = u (2*r + 1)` with
leading term `(∏_{s < r} b_s)^2 * b_r^2` plus a differentiable remainder depending only on
coordinates `< 2*r + 1`. -/
theorem abToMoments_odd_decomp {m : ℕ} (r : Fin m) :
    ∃ R : (Fin (2 * m + 1) → ℝ) → ℝ,
      (∀ u, DifferentiableAt ℝ R u) ∧
      (∀ u v, (∀ k : Fin (2 * m + 1), k.val < 2 * r.val + 1 → u k = v k) → R u = R v) ∧
      (∀ u, abToMoments u ⟨2 * r.val + 1, by omega⟩ =
        R u + (∏ s : Fin r.val, unpackOdd u ⟨s.val, by omega⟩) ^ 2 *
          u ⟨2 * r.val + 1, by omega⟩ ^ 2) := by
  let R : (Fin (2 * m + 1) → ℝ) → ℝ := fun u ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.val ≤ r.val),
      triPowVec u (r.val + 1) i ^ 2
  refine ⟨R, ?_, ?_, ?_⟩
  · intro u
    exact DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_triPowVec u (r.val + 1) i).fun_pow 2
  · intro u v h
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [triPowVec_succ_congr_of_le r.val h hi]
  · intro u
    have hpow : 2 * r.val + 1 + 1 = (r.val + 1) + (r.val + 1) := by omega
    simp only [abToMoments, hpow, triMatrix_pow_zero_zero_eq_dot, dotProduct]
    have hsq : ∑ i : Fin (m + 1), triPowVec u (r.val + 1) i * triPowVec u (r.val + 1) i =
        ∑ i : Fin (m + 1), triPowVec u (r.val + 1) i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (pow_two _).symm
    rw [hsq]
    have hpart : ∑ i : Fin (m + 1), triPowVec u (r.val + 1) i ^ 2 =
        R u + triPowVec u (r.val + 1) r.succ ^ 2 := by
      simp only [R]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (m + 1) ↦ i.val ≤ r.val)]
      congr 1
      rw [Finset.sum_eq_single r.succ]
      · intro i hi hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
        have hgt : r.val + 1 < i.val := by
          have : i.val ≠ r.val + 1 := fun h ↦ hne (Fin.ext h)
          omega
        simp [triPowVec_eq_zero_of_lt u (r.val + 1) i hgt]
      · intro h; simp at h
    have hsucc : r.succ = (⟨r.val + 1, r.succ.isLt⟩ : Fin (m + 1)) := Fin.ext rfl
    rw [hpart, hsucc, triPowVec_diag u (r.val + 1) r.succ.isLt, Fin.prod_univ_castSucc]
    simp only [unpackOdd, Fin.val_castSucc, Fin.val_last]
    ring

/-- Every coordinate of `abToMoments` is differentiable on `Fin (2 * m + 1) → ℝ`. -/
theorem differentiableAt_abToMoments {m : ℕ} (u : Fin (2 * m + 1) → ℝ) :
    DifferentiableAt ℝ (abToMoments (m := m)) u := by
  refine differentiableAt_pi.mpr fun k ↦ ?_
  by_cases hmod : k.val % 2 = 0
  · set r : Fin (m + 1) := ⟨k.val / 2, by omega⟩
    have hkeq : k = ⟨2 * r.val, by omega⟩ := Fin.ext (by simp [r]; omega)
    obtain ⟨R, hRdiff, _, hReq⟩ := abToMoments_even_decomp (m := m) r
    have hfun : (fun w ↦ abToMoments w k) = fun w ↦
        R w + (∏ s : Fin r.val, unpackOdd w ⟨s.val, by omega⟩) ^ 2 * w ⟨2 * r.val, by omega⟩ :=
      funext fun w ↦ (congr_arg (abToMoments w) hkeq).trans (hReq w)
    rw [hfun]
    have hprod := differentiableAt_finset_prod (u := u) Finset.univ
      (g := fun (s : Fin r.val) (w : Fin (2 * m + 1) → ℝ) ↦ unpackOdd w ⟨s.val, by omega⟩)
      fun s _ ↦ show DifferentiableAt ℝ (fun w : Fin (2 * m + 1) → ℝ ↦
        w ⟨2 * s.val + 1, by omega⟩) u from (hasFDerivAt_apply (𝕜 := ℝ) _ u).differentiableAt
    exact (hRdiff u).fun_add
      ((hprod.fun_pow 2).fun_mul (hasFDerivAt_apply (𝕜 := ℝ) _ u).differentiableAt)
  · set r : Fin m := ⟨k.val / 2, by omega⟩
    have hkeq : k = ⟨2 * r.val + 1, by omega⟩ := Fin.ext (by simp [r]; omega)
    obtain ⟨R, hRdiff, _, hReq⟩ := abToMoments_odd_decomp (m := m) r
    have hfun : (fun w ↦ abToMoments w k) = fun w ↦
        R w + (∏ s : Fin r.val, unpackOdd w ⟨s.val, by omega⟩) ^ 2 *
          w ⟨2 * r.val + 1, by omega⟩ ^ 2 :=
      funext fun w ↦ (congr_arg (abToMoments w) hkeq).trans (hReq w)
    rw [hfun]
    have hprod := differentiableAt_finset_prod (u := u) Finset.univ
      (g := fun (s : Fin r.val) (w : Fin (2 * m + 1) → ℝ) ↦ unpackOdd w ⟨s.val, by omega⟩)
      fun s _ ↦ show DifferentiableAt ℝ (fun w : Fin (2 * m + 1) → ℝ ↦
        w ⟨2 * s.val + 1, by omega⟩) u from (hasFDerivAt_apply (𝕜 := ℝ) _ u).differentiableAt
    exact (hRdiff u).fun_add
      ((hprod.fun_pow 2).fun_mul ((hasFDerivAt_apply (𝕜 := ℝ) _ u).differentiableAt.fun_pow 2))

private lemma fderiv_single_eq_zero_of_congr {n : ℕ} {g : (Fin n → ℝ) → ℝ} {u : Fin n → ℝ}
    {j : Fin n} (hdiff : DifferentiableAt ℝ g u)
    (hconst : ∀ t : ℝ, g (u + t • Pi.single (M := fun _ ↦ ℝ) j 1) = g u) :
    (fderiv ℝ g u) (Pi.single (M := fun _ ↦ ℝ) j 1) = 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ u + t • Pi.single (M := fun _ ↦ ℝ) j 1)
      (Pi.single (M := fun _ ↦ ℝ) j 1) (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (M := fun _ ↦ ℝ) j 1) |>.const_add u
  have hg : HasFDerivAt g (fderiv ℝ g u) (u + (0 : ℝ) • Pi.single (M := fun _ ↦ ℝ) j 1) := by
    simpa using hdiff.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ g (u + t • Pi.single (M := fun _ ↦ ℝ) j 1))
      ((fderiv ℝ g u) (Pi.single (M := fun _ ↦ ℝ) j 1)) (0 : ℝ) :=
    hg.comp_hasDerivAt (0 : ℝ) h1
  have hzero : HasDerivAt (fun t : ℝ ↦ g (u + t • Pi.single (M := fun _ ↦ ℝ) j 1)) 0 (0 : ℝ) := by
    have : (fun t : ℝ ↦ g (u + t • Pi.single (M := fun _ ↦ ℝ) j 1)) = fun _ ↦ g u :=
      funext hconst
    rw [this]; exact hasDerivAt_const (0 : ℝ) (g u)
  exact hcomp.unique hzero

private lemma fderiv_coord_single {n : ℕ} {Φ : (Fin n → ℝ) → (Fin n → ℝ)} {u : Fin n → ℝ}
    (hΦ : DifferentiableAt ℝ Φ u) (i j : Fin n) :
    (fderiv ℝ Φ u (Pi.single j 1)) i = fderiv ℝ (fun w ↦ Φ w i) u (Pi.single j 1) := by
  have hproj : HasFDerivAt (fun w : Fin n → ℝ ↦ Φ w i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp (fderiv ℝ Φ u)) u :=
    (hasFDerivAt_apply (𝕜 := ℝ) i (Φ u)).comp u hΦ.hasFDerivAt
  rw [hproj.fderiv]
  rfl

/-- Exact determinant of the Fréchet derivative of the tridiagonal moment map:
`det (fderiv ℝ abToMoments u) = 2 ^ m * ∏_{s < m} b_s ^ (4 * (m - s) - 1)`. -/
theorem det_fderiv_abToMoments {m : ℕ} (u : Fin (2 * m + 1) → ℝ) :
    (fderiv ℝ (abToMoments (m := m)) u).det =
      (2 : ℝ) ^ m * ∏ s : Fin m, (unpackOdd u s) ^ (4 * (m - s.val) - 1) := by
  have hdiff := differentiableAt_abToMoments u
  set J : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
    LinearMap.toMatrix' (fderiv ℝ (abToMoments (m := m)) u).toLinearMap
  have hdet : (fderiv ℝ (abToMoments (m := m)) u).det = J.det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  rw [hdet]
  have hJ_apply : ∀ i j : Fin (2 * m + 1),
      J i j = fderiv ℝ (fun w ↦ abToMoments w i) u (Pi.single j 1) := fun i j ↦ by
    change ((fderiv ℝ (abToMoments (m := m)) u) (Pi.single j 1)) i = _
    exact fderiv_coord_single hdiff i j
  have hlow : J.IsLowerTriangular := by
    intro k j hlt
    rw [hJ_apply]
    have hlt' : k.val < j.val := hlt
    by_cases hmod : k.val % 2 = 0
    · set r : Fin (m + 1) := ⟨k.val / 2, by omega⟩
      have hkeq : k = ⟨2 * r.val, by omega⟩ := Fin.ext (by simp [r]; omega)
      obtain ⟨R, _, hRcongr, hReq⟩ := abToMoments_even_decomp (m := m) r
      refine fderiv_single_eq_zero_of_congr (differentiableAt_pi.mp hdiff k) fun t ↦ ?_
      have hagree : ∀ l : Fin (2 * m + 1), l.val < 2 * r.val →
          (u + t • Pi.single (M := fun _ ↦ ℝ) j 1) l = u l := fun l hl ↦ by
        have hne : l ≠ j := fun h ↦ by subst h; simp [r] at hl; omega
        simp [Pi.single_eq_of_ne hne]
      rw [hkeq, hReq, hReq, hRcongr _ _ hagree]
      have hprod : ∏ s : Fin r.val,
            unpackOdd (u + t • Pi.single (M := fun _ ↦ ℝ) j 1) ⟨s.val, by omega⟩ =
          ∏ s : Fin r.val, unpackOdd u ⟨s.val, by omega⟩ :=
        Finset.prod_congr rfl fun s _ ↦ hagree ⟨2 * s.val + 1, by omega⟩ (by dsimp; omega)
      have hne_kr : (⟨2 * r.val, by omega⟩ : Fin (2 * m + 1)) ≠ j := fun h ↦ by
        have := congr_arg Fin.val h; simp [r] at this; omega
      rw [hprod, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hne_kr, smul_zero, add_zero]
    · set r : Fin m := ⟨k.val / 2, by omega⟩
      have hkeq : k = ⟨2 * r.val + 1, by omega⟩ := Fin.ext (by simp [r]; omega)
      obtain ⟨R, _, hRcongr, hReq⟩ := abToMoments_odd_decomp (m := m) r
      refine fderiv_single_eq_zero_of_congr (differentiableAt_pi.mp hdiff k) fun t ↦ ?_
      have hagree : ∀ l : Fin (2 * m + 1), l.val < 2 * r.val + 1 →
          (u + t • Pi.single (M := fun _ ↦ ℝ) j 1) l = u l := fun l hl ↦ by
        have hne : l ≠ j := fun h ↦ by subst h; simp [r] at hl; omega
        simp [Pi.single_eq_of_ne hne]
      rw [hkeq, hReq, hReq, hRcongr _ _ hagree]
      have hprod : ∏ s : Fin r.val,
            unpackOdd (u + t • Pi.single (M := fun _ ↦ ℝ) j 1) ⟨s.val, by omega⟩ =
          ∏ s : Fin r.val, unpackOdd u ⟨s.val, by omega⟩ :=
        Finset.prod_congr rfl fun s _ ↦ hagree ⟨2 * s.val + 1, by omega⟩ (by dsimp; omega)
      have hne_kr : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m + 1)) ≠ j := fun h ↦ by
        have := congr_arg Fin.val h; simp [r] at this; omega
      rw [hprod, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hne_kr, smul_zero, add_zero]
  rw [Matrix.det_of_isLowerTriangular _ hlow, prod_fin_two_mul_add_one]
  have heven : ∀ r : Fin (m + 1),
      J ⟨2 * r.val, by omega⟩ ⟨2 * r.val, by omega⟩ =
        (∏ s : Fin r.val, unpackOdd u ⟨s.val, by omega⟩) ^ 2 := fun r ↦ by
    rw [hJ_apply]
    obtain ⟨R, hRdiff, hRcongr, hReq⟩ := abToMoments_even_decomp (m := m) r
    set k : Fin (2 * m + 1) := ⟨2 * r.val, by omega⟩
    let P : (Fin (2 * m + 1) → ℝ) → ℝ :=
      fun w ↦ (∏ s : Fin r.val, unpackOdd w ⟨s.val, by omega⟩) ^ 2
    have hPdiff : DifferentiableAt ℝ P u :=
      (differentiableAt_finset_prod (u := u) Finset.univ
        (g := fun (s : Fin r.val) (w : Fin (2 * m + 1) → ℝ) ↦ unpackOdd w ⟨s.val, by omega⟩)
        fun s _ ↦ show DifferentiableAt ℝ (fun w : Fin (2 * m + 1) → ℝ ↦
          w ⟨2 * s.val + 1, by omega⟩) u from
            (hasFDerivAt_apply (𝕜 := ℝ) _ u).differentiableAt).fun_pow 2
    have hP0 : fderiv ℝ P u (Pi.single k 1) = 0 :=
      fderiv_single_eq_zero_of_congr hPdiff fun t ↦ by
        simp only [P]; congr 1
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hne : (⟨2 * s.val + 1, by omega⟩ : Fin (2 * m + 1)) ≠ k := fun h ↦ by
          have := congr_arg Fin.val h; simp [k] at this; omega
        simp [unpackOdd, Pi.single_eq_of_ne hne]
    have hR0 : fderiv ℝ R u (Pi.single k 1) = 0 :=
      fderiv_single_eq_zero_of_congr (hRdiff u) fun t ↦ hRcongr _ _ fun l hl ↦ by
        have hne : l ≠ k := fun h ↦ by subst h; simp [k] at hl
        simp [Pi.single_eq_of_ne hne]
    have hfun : (fun w ↦ abToMoments w k) = fun w ↦ R w + P w * w k := funext hReq
    have hf := (hRdiff u).hasFDerivAt.fun_add
      (hPdiff.hasFDerivAt.fun_mul (hasFDerivAt_apply (𝕜 := ℝ) k u))
    rw [hfun, hf.fderiv]
    simp [hR0, hP0, P]
  have hodd : ∀ r : Fin m,
      J ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 1, by omega⟩ =
        2 * unpackOdd u r * (∏ s : Fin r.val, unpackOdd u ⟨s.val, by omega⟩) ^ 2 := fun r ↦ by
    rw [hJ_apply]
    obtain ⟨R, hRdiff, hRcongr, hReq⟩ := abToMoments_odd_decomp (m := m) r
    set k : Fin (2 * m + 1) := ⟨2 * r.val + 1, by omega⟩
    let P : (Fin (2 * m + 1) → ℝ) → ℝ :=
      fun w ↦ (∏ s : Fin r.val, unpackOdd w ⟨s.val, by omega⟩) ^ 2
    have hPdiff : DifferentiableAt ℝ P u :=
      (differentiableAt_finset_prod (u := u) Finset.univ
        (g := fun (s : Fin r.val) (w : Fin (2 * m + 1) → ℝ) ↦ unpackOdd w ⟨s.val, by omega⟩)
        fun s _ ↦ show DifferentiableAt ℝ (fun w : Fin (2 * m + 1) → ℝ ↦
          w ⟨2 * s.val + 1, by omega⟩) u from
            (hasFDerivAt_apply (𝕜 := ℝ) _ u).differentiableAt).fun_pow 2
    have hP0 : fderiv ℝ P u (Pi.single k 1) = 0 :=
      fderiv_single_eq_zero_of_congr hPdiff fun t ↦ by
        simp only [P]; congr 1
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hne : (⟨2 * s.val + 1, by omega⟩ : Fin (2 * m + 1)) ≠ k := fun h ↦ by
          have := congr_arg Fin.val h; simp [k] at this; omega
        simp [unpackOdd, Pi.single_eq_of_ne hne]
    have hR0 : fderiv ℝ R u (Pi.single k 1) = 0 :=
      fderiv_single_eq_zero_of_congr (hRdiff u) fun t ↦ hRcongr _ _ fun l hl ↦ by
        have hne : l ≠ k := fun h ↦ by subst h; simp [k] at hl
        simp [Pi.single_eq_of_ne hne]
    have hfun : (fun w ↦ abToMoments w k) = fun w ↦ R w + P w * w k ^ 2 := funext hReq
    have hf := (hRdiff u).hasFDerivAt.fun_add
      (hPdiff.hasFDerivAt.fun_mul (hasFDerivAt_proj_sq k u))
    rw [hfun, hf.fderiv]
    simp only [add_apply, smul_apply, hR0, hP0, zero_add, smul_eq_mul, mul_zero, add_zero,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same, mul_one]
    simp only [P, unpackOdd, k]
    ring
  simp_rw [heven, hodd]
  have hprod_even : ∏ r : Fin (m + 1), (∏ s : Fin r.val, unpackOdd u ⟨s.val, by omega⟩) ^ 2 =
      ∏ s : Fin m, (unpackOdd u s) ^ (2 * (m - s.val)) := by
    have hk := det_krylovMatrix u
    have hsq : (krylovMatrix u).det ^ 2 =
        ∏ r : Fin (m + 1), (∏ s : Fin r.val, unpackOdd u ⟨s.val, by omega⟩) ^ 2 := by
      have hup : (krylovMatrix u).IsUpperTriangular := fun i r hlt ↦
        triPowVec_eq_zero_of_lt u r.val i hlt
      rw [Matrix.det_of_isUpperTriangular hup, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [krylovMatrix, triPowVec_diag u r.val r.isLt]
    rw [← hsq, hk, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [← pow_mul, mul_comm]
  have hprod_odd : ∏ r : Fin m,
      (2 * unpackOdd u r * (∏ s : Fin r.val, unpackOdd u ⟨s.val, by omega⟩) ^ 2) =
      (2 : ℝ) ^ m * (∏ s : Fin m, unpackOdd u s) *
        ∏ s : Fin m, (unpackOdd u s) ^ (2 * (m - 1 - s.val)) := by
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hfilt : ∏ r : Fin m, (∏ s : Fin r.val, unpackOdd u ⟨s.val, by omega⟩) ^ 2 =
        ∏ r : Fin m, ∏ s ∈ Finset.univ.filter (fun s : Fin m ↦ s.val < r.val),
          (unpackOdd u s) ^ 2 := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← Finset.prod_pow]
      refine Finset.prod_bij (fun (s : Fin r.val) _ ↦ (⟨s.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
      · intro s _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact s.isLt
      · intro s₁ _ s₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact ⟨⟨s.val, hs⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hfilt, Finset.prod_comm'
      (s' := fun s : Fin m ↦ Finset.univ.filter (fun r : Fin m ↦ s.val < r.val))]
    · refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [Finset.prod_const, ← pow_mul]
      congr 1
      have hbij : Finset.univ.filter (fun r : Fin m ↦ s.val < r.val) =
          (Finset.Ioo s.val m).attach.image (fun x ↦ ⟨x.val,
            (Finset.mem_Ioo.mp x.property).2⟩) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Ioo]
        exact ⟨fun h ↦ ⟨r.val, ⟨h, r.isLt⟩, Fin.ext rfl⟩,
          fun ⟨x, ⟨hx, _⟩, hx'⟩ ↦ by subst hx'; exact hx⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (congr_arg Fin.val h)),
        Finset.card_attach, Nat.card_Ioo]
      omega
    · intro r s; simp
  rw [hprod_even, hprod_odd]
  have hcombine : (∏ s : Fin m, (unpackOdd u s) ^ (2 * (m - s.val))) *
      ((2 : ℝ) ^ m * (∏ s : Fin m, unpackOdd u s) *
        ∏ s : Fin m, (unpackOdd u s) ^ (2 * (m - 1 - s.val))) =
      (2 : ℝ) ^ m * ∏ s : Fin m,
        ((unpackOdd u s) ^ (2 * (m - s.val)) * unpackOdd u s *
          (unpackOdd u s) ^ (2 * (m - 1 - s.val))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
  rw [hcombine]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [← pow_succ, ← pow_add]
  congr 1
  have hs : s.val < m := s.isLt
  omega

/-- `abToMoments` is injective on `{u | ∀ j, 0 < unpackOdd u j}`. -/
theorem injOn_abToMoments (m : ℕ) :
    Set.InjOn (abToMoments (m := m))
      {u : Fin (2 * m + 1) → ℝ | ∀ j : Fin m, 0 < unpackOdd u j} := by
  intro u hu v hv hEq
  have hcoord : ∀ n (hn : n < 2 * m + 1), u ⟨n, hn⟩ = v ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro hn
        by_cases hmod : n % 2 = 0
        · set r : Fin (m + 1) := ⟨n / 2, by omega⟩
          have hne : (⟨n, hn⟩ : Fin (2 * m + 1)) = ⟨2 * r.val, by omega⟩ :=
            Fin.ext (by simp [r]; omega)
          obtain ⟨R, _, hRcongr, hReq⟩ := abToMoments_even_decomp (m := m) r
          have hagree : ∀ k : Fin (2 * m + 1), k.val < 2 * r.val → u k = v k :=
            fun k hk ↦ ih k.val (by simp [r] at hk; omega) k.isLt
          have hprod : ∏ s : Fin r.val, unpackOdd u ⟨s.val, by omega⟩ =
              ∏ s : Fin r.val, unpackOdd v ⟨s.val, by omega⟩ :=
            Finset.prod_congr rfl fun s _ ↦ hagree ⟨2 * s.val + 1, by omega⟩ (by simp; omega)
          have hpos : 0 < (∏ s : Fin r.val, unpackOdd v ⟨s.val, by omega⟩) ^ 2 :=
            sq_pos_of_pos (Finset.prod_pos fun s _ ↦ hv ⟨s.val, by omega⟩)
          have hmom := congr_fun hEq ⟨2 * r.val, by omega⟩
          rw [hReq, hReq, hRcongr _ _ hagree, hprod] at hmom
          rw [hne]
          exact mul_left_cancel₀ hpos.ne' (add_left_cancel hmom)
        · set r : Fin m := ⟨n / 2, by omega⟩
          have hne : (⟨n, hn⟩ : Fin (2 * m + 1)) = ⟨2 * r.val + 1, by omega⟩ :=
            Fin.ext (by simp [r]; omega)
          obtain ⟨R, _, hRcongr, hReq⟩ := abToMoments_odd_decomp (m := m) r
          have hagree : ∀ k : Fin (2 * m + 1), k.val < 2 * r.val + 1 → u k = v k :=
            fun k hk ↦ ih k.val (by simp [r] at hk; omega) k.isLt
          have hprod : ∏ s : Fin r.val, unpackOdd u ⟨s.val, by omega⟩ =
              ∏ s : Fin r.val, unpackOdd v ⟨s.val, by omega⟩ :=
            Finset.prod_congr rfl fun s _ ↦ hagree ⟨2 * s.val + 1, by omega⟩ (by dsimp; omega)
          have hpos : 0 < (∏ s : Fin r.val, unpackOdd v ⟨s.val, by omega⟩) ^ 2 :=
            sq_pos_of_pos (Finset.prod_pos fun s _ ↦ hv ⟨s.val, by omega⟩)
          have hmom := congr_fun hEq ⟨2 * r.val + 1, by omega⟩
          rw [hReq, hReq, hRcongr _ _ hagree, hprod] at hmom
          have hsq : u ⟨2 * r.val + 1, by omega⟩ ^ 2 = v ⟨2 * r.val + 1, by omega⟩ ^ 2 :=
            mul_left_cancel₀ hpos.ne' (add_left_cancel hmom)
          have hur : 0 < u ⟨2 * r.val + 1, by omega⟩ := hu r
          have hvr : 0 < v ⟨2 * r.val + 1, by omega⟩ := hv r
          rw [hne]
          nlinarith
  exact funext fun k ↦ hcoord k.val k.isLt

end TridiagonalMomentMap

end ProbabilityTheory

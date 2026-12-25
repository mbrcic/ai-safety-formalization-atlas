module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.GaussianHouseholder
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Dumitriu--Edelman Householder Bidiagonalization of Real and Complex Wishart Matrices

This module proves the Dumitriu--Edelman Householder bidiagonalization of real (`β = 1`) and
complex (`β = 2`) standard Gaussian matrices `X : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) 𝕜`,
showing that `X * Xᴴ` is unitarily/orthogonally similar to `B * Bᴴ` where `B = bidiagMatrix x y`
has independent Chi-distributed diagonal entries `x_i ~ χ_{β(d + m + 1 - i)}` and subdiagonal
entries `y_j ~ χ_{β(m - j)}`.

## Main declarations

* `ProbabilityTheory.bidiagMatrix`, `ProbabilityTheory.bidiagGram`,
  `ProbabilityTheory.bidiagReduce`, `ProbabilityTheory.bidiagChiMeasure`: lower bidiagonal
  reduction and independent Chi product measure.
* `ProbabilityTheory.bidiagUnitaries_spec`, `ProbabilityTheory.bidiagReduce_gram`: unitary
  Householder reduction and Gram congruence `U * (X * Xᴴ) * Uᴴ = B * Bᴴ`.
* `ProbabilityTheory.map_bidiagReduce_matMeasure`,
  `ProbabilityTheory.map_eigenvalues₀_stdRealMatrixMeasure`,
  `ProbabilityTheory.map_eigenvalues₀_stdComplexMatrixMeasure`: exact Dumitriu--Edelman
  pushforward laws for real and complex Wishart eigenvalues.
-/

public section

noncomputable section

open scoped Matrix ComplexOrder
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace ProbabilityTheory

/-! ### Recursive Householder bidiagonalization and independent Chi pushforward -/

section Bidiagonalization

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Block-diagonal `(m + 1) × (m + 1)` matrix with `1` at `(0, 0)` and `A` on the lower-right
`m × m` block. -/
def blockOne {m : ℕ} (A : Matrix (Fin m) (Fin m) 𝕜) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ A i' j') j) i

private lemma unitary_mul_conjTranspose {m : ℕ} {V : Matrix (Fin m) (Fin m) 𝕜}
    (hV : Vᴴ * V = 1) : V * Vᴴ = 1 := by
  have hdet : Vᴴ.det * V.det = 1 := by rw [← Matrix.det_mul, hV, Matrix.det_one]
  have hu : IsUnit V.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet)
  have hinv : Vᴴ = V⁻¹ := by
    calc Vᴴ = Vᴴ * 1 := (Matrix.mul_one _).symm
      _ = Vᴴ * (V * V⁻¹) := by rw [Matrix.mul_nonsing_inv _ hu]
      _ = (Vᴴ * V) * V⁻¹ := by rw [Matrix.mul_assoc]
      _ = V⁻¹ := by rw [hV, Matrix.one_mul]
  rw [hinv, Matrix.mul_nonsing_inv _ hu]

private lemma unitary_mul {m : ℕ} {A B : Matrix (Fin m) (Fin m) 𝕜}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A B, hA,
    Matrix.one_mul, hB]

private lemma blockOne_unitary {m : ℕ} {A : Matrix (Fin m) (Fin m) 𝕜} (hA : Aᴴ * A = 1) :
    (blockOne A)ᴴ * blockOne A = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [blockOne]
  · simp [blockOne, (Fin.succ_ne_zero j').symm]
  · simp [blockOne]
  · have h := congr_fun (congr_fun hA i') j'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
    simpa [blockOne, Matrix.one_apply] using h

private lemma blockOne_mulVec_single_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) 𝕜) :
    (blockOne A) *ᵥ (Pi.single (M := fun _ ↦ 𝕜) (0 : Fin (m + 1)) (1 : 𝕜)) =
      Pi.single (M := fun _ ↦ 𝕜) (0 : Fin (m + 1)) (1 : 𝕜) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_eq_same, mul_one]
  have htail : ∑ x : Fin m,
      blockOne A i x.succ * (Pi.single (M := fun _ ↦ 𝕜) (0 : Fin (m + 1)) (1 : 𝕜)) x.succ = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero x), mul_zero]
  rw [htail, add_zero]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp [blockOne]

private lemma blockOne_mul_apply_zero_left {p n : ℕ} (A : Matrix (Fin p) (Fin p) 𝕜)
    (M : Matrix (Fin (p + 1)) (Fin n) 𝕜) (j : Fin n) :
    (blockOne A * M) 0 j = M 0 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, blockOne]

private lemma blockOne_mul_apply_succ_left {p n : ℕ} (A : Matrix (Fin p) (Fin p) 𝕜)
    (M : Matrix (Fin (p + 1)) (Fin n) 𝕜) (i : Fin p) (j : Fin n) :
    (blockOne A * M) i.succ j = ∑ l : Fin p, A i l * M l.succ j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, blockOne]

private lemma mul_blockOne_apply_zero_right {p n : ℕ} (M : Matrix (Fin p) (Fin (n + 1)) 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (i : Fin p) :
    (M * blockOne B) i 0 = M i 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, blockOne]

private lemma mul_blockOne_apply_succ_right {p n : ℕ} (M : Matrix (Fin p) (Fin (n + 1)) 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (i : Fin p) (j : Fin n) :
    (M * blockOne B) i j.succ = ∑ l : Fin n, M i l.succ * B l j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, blockOne]

/-- Lower bidiagonal `(m + 1) × (m + 1)` matrix with real diagonal `x` and real subdiagonal `y`,
embedded into `𝕜`. -/
def bidiagMatrix {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦
    if i = j then (x i : 𝕜)
    else if h : j.val + 1 = i.val then (y ⟨j.val, by omega⟩ : 𝕜)
    else 0

/-- Definitional expansion of `ProbabilityTheory.bidiagMatrix`. -/
theorem bidiagMatrix_def {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) :
    bidiagMatrix (𝕜 := 𝕜) x y = Matrix.of fun i j ↦
      if i = j then (x i : 𝕜)
      else if h : j.val + 1 = i.val then (y ⟨j.val, by omega⟩ : 𝕜)
      else 0 := (rfl)

/-- Diagonal entry of `bidiagMatrix x y`. -/
@[simp]
theorem bidiagMatrix_apply_diag {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ)
    (i : Fin (m + 1)) : bidiagMatrix (𝕜 := 𝕜) x y i i = (x i : 𝕜) := by
  simp [bidiagMatrix_def]

/-- Subdiagonal entry `(j + 1, j)` of `bidiagMatrix x y`. -/
@[simp]
theorem bidiagMatrix_apply_subdiag {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) (j : Fin m) :
    bidiagMatrix (𝕜 := 𝕜) x y j.succ j.castSucc = (y j : 𝕜) := by
  have hne : j.succ ≠ j.castSucc := fun h ↦ by have := congr_arg Fin.val h; simp at this
  simp [bidiagMatrix_def, hne]

/-- Entries of `bidiagMatrix x y` vanish outside the diagonal and first subdiagonal. -/
theorem bidiagMatrix_apply_eq_zero {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ)
    {i j : Fin (m + 1)} (h1 : i ≠ j) (h2 : j.val + 1 ≠ i.val) :
    bidiagMatrix (𝕜 := 𝕜) x y i j = 0 := by
  simp [bidiagMatrix_def, h1, h2]

/-- Zero-pad an `(m + 1) × (m + 1)` matrix on the right with `d` zero columns to produce an
`(m + 1) × (d + (m + 1))` matrix. -/
def padBidiag (d : ℕ) {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) :
    Matrix (Fin (m + 1)) (Fin (d + (m + 1))) 𝕜 :=
  Matrix.of fun i j ↦ if h : j.val < m + 1 then B i ⟨j.val, h⟩ else 0

/-- Padding with zero columns does not change the Gram matrix `B * Bᴴ`. -/
theorem padBidiag_mul_conjTranspose (d : ℕ) {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) :
    padBidiag d B * (padBidiag d B)ᴴ = B * Bᴴ := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, padBidiag, Matrix.of_apply]
  have hfilt : ∑ j : Fin (d + (m + 1)),
      (if h : j.val < m + 1 then B i ⟨j.val, h⟩ else 0) *
        star (if h : j.val < m + 1 then B k ⟨j.val, h⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (d + (m + 1)) ↦ j.val < m + 1),
        (if h : j.val < m + 1 then B i ⟨j.val, h⟩ else 0) *
          star (if h : j.val < m + 1 then B k ⟨j.val, h⟩ else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < m + 1 <;> simp [hj]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun j _ ↦ Fin.castLE (Nat.le_add_left (m + 1) d) j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun a _ b _ hab ↦ Fin.ext (by simpa using congr_arg Fin.val hab))
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun j _ ↦ by simp [j.isLt])

/-- Recursive Dumitriu--Edelman Householder reduction extracting the lower bidiagonal entries
`(x, y)` of an `(m + 1) × (d + (m + 1))` matrix `X`. -/
def bidiagReduce : ∀ (m d : ℕ), Matrix (Fin (m + 1)) (Fin (d + (m + 1))) 𝕜 →
    (Fin (m + 1) → ℝ) × (Fin m → ℝ)
  | 0, _, X => (fun _ ↦ vecL2Norm (X 0), Fin.elim0)
  | k + 1, d, X =>
      let s₁ := splitRow0 X
      let A₁ := s₁.2 * (householderUnit s₁.1)ᵀ
      let s₂ := splitCol0 A₁
      let X' := householderUnit s₂.1 * s₂.2
      let res := bidiagReduce k d X'
      (Fin.cons (vecL2Norm s₁.1) res.1, Fin.cons (vecL2Norm s₂.1) res.2)

/-- Left and right unitary/orthogonal Householder factors `(U, V)` matching `bidiagReduce`. -/
def bidiagUnitaries : ∀ (m d : ℕ), Matrix (Fin (m + 1)) (Fin (d + (m + 1))) 𝕜 →
    Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 × Matrix (Fin (d + (m + 1))) (Fin (d + (m + 1))) 𝕜
  | 0, _, X => (1, (householderUnit (X 0))ᵀ)
  | k + 1, d, X =>
      let s₁ := splitRow0 X
      let V₀ := (householderUnit s₁.1)ᵀ
      let A₁ := s₁.2 * V₀
      let s₂ := splitCol0 A₁
      let U₀ := householderUnit s₂.1
      let X' := U₀ * s₂.2
      let uv' := bidiagUnitaries k d X'
      (blockOne (uv'.1 * U₀), V₀ * blockOne uv'.2)

private lemma mul_householderTranspose_row {p n : ℕ} (X : Matrix (Fin (p + 1)) (Fin (n + 1)) 𝕜) :
    ∀ j : Fin (n + 1), (X * (householderUnit (X 0))ᵀ) 0 j =
      (vecL2Norm (X 0) : 𝕜) * Pi.single (M := fun _ ↦ 𝕜) (0 : Fin (n + 1)) (1 : 𝕜) j := fun j ↦ by
  have hmv := congr_fun (householderUnit_mulVec (X 0)) j
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmv
  rw [← hmv]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

private lemma padBidiag_cons_succ_succ {k d : ℕ} (x₀ : ℝ) (x' : Fin (k + 1) → ℝ)
    (y₀ : ℝ) (y' : Fin k → ℝ) (i : Fin (k + 1)) (j : Fin (d + (k + 1))) :
    padBidiag d (bidiagMatrix (𝕜 := 𝕜) (Fin.cons x₀ x') (Fin.cons y₀ y')) i.succ j.succ =
      padBidiag d (bidiagMatrix (𝕜 := 𝕜) x' y') i j := by
  simp only [padBidiag, Matrix.of_apply, Fin.val_succ, Nat.add_lt_add_iff_right]
  split_ifs with hlt
  · set j₀ : Fin (k + 1) := ⟨j.val, hlt⟩
    change bidiagMatrix (𝕜 := 𝕜) (Fin.cons x₀ x') (Fin.cons y₀ y') i.succ j₀.succ =
      bidiagMatrix (𝕜 := 𝕜) x' y' i j₀
    by_cases h1 : i = j₀
    · subst h1; simp [bidiagMatrix_apply_diag]
    · by_cases h2 : j₀.val + 1 = i.val
      · have hjlt : j₀.val < k := by omega
        set j₁ : Fin k := ⟨j₀.val, hjlt⟩
        have hj₀ : j₀ = j₁.castSucc := Fin.ext rfl
        have hi : i = j₁.succ := Fin.ext h2.symm
        rw [hj₀, hi]
        have hsucc_eq : j₁.castSucc.succ = j₁.succ.castSucc := Fin.ext rfl
        rw [hsucc_eq, bidiagMatrix_apply_subdiag, bidiagMatrix_apply_subdiag]
        simp
      · have h1' : i.succ ≠ j₀.succ := fun h ↦ h1 (Fin.succ_inj.mp h)
        have h2' : j₀.succ.val + 1 ≠ i.succ.val := by simp [Fin.val_succ]; omega
        rw [bidiagMatrix_apply_eq_zero _ _ h1' h2', bidiagMatrix_apply_eq_zero _ _ h1 h2]
  · rfl

/-- `bidiagUnitaries m d X` produces unitary matrices `(U, V)` such that `U` fixes `e₀` and
`U * X * V = padBidiag d (bidiagMatrix x y)` for `(x, y) = bidiagReduce m d X`. -/
theorem bidiagUnitaries_spec : ∀ (m d : ℕ) (X : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) 𝕜),
    (bidiagUnitaries m d X).1ᴴ * (bidiagUnitaries m d X).1 = 1 ∧
    (bidiagUnitaries m d X).2ᴴ * (bidiagUnitaries m d X).2 = 1 ∧
    (bidiagUnitaries m d X).1 *ᵥ Pi.single (M := fun _ ↦ 𝕜) (0 : Fin (m + 1)) (1 : 𝕜) =
      Pi.single (M := fun _ ↦ 𝕜) (0 : Fin (m + 1)) (1 : 𝕜) ∧
    (bidiagUnitaries m d X).1 * X * (bidiagUnitaries m d X).2 =
      padBidiag d (bidiagMatrix (bidiagReduce m d X).1 (bidiagReduce m d X).2)
  | 0, d, X => by
      refine ⟨by simp [bidiagUnitaries],
        unitary_transpose (conjTranspose_mul_householderUnit (X 0)),
        by ext i; rw [Fin.eq_zero i]; simp [bidiagUnitaries], ?_⟩
      ext i j
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp only [bidiagUnitaries, Matrix.one_mul, bidiagReduce, padBidiag, Matrix.of_apply]
      rw [mul_householderTranspose_row X j]
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [bidiagMatrix_apply_diag]
      · have hne : j'.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero j'
        simp [hne]
  | k + 1, d, X => by
      set s₁ := splitRow0 X
      have hs₁_fst : s₁.1 = X 0 := splitRow0_fst X
      set V₀ := (householderUnit s₁.1)ᵀ
      set A₁ := s₁.2 * V₀
      set s₂ := splitCol0 A₁
      set U₀ := householderUnit s₂.1
      set X' := U₀ * s₂.2
      obtain ⟨hU'u, hV'u, hU'e, hIH⟩ := bidiagUnitaries_spec k d X'
      set U' := (bidiagUnitaries k d X').1
      set V' := (bidiagUnitaries k d X').2
      set x' := (bidiagReduce k d X').1
      set y' := (bidiagReduce k d X').2
      have hV₀u : V₀ᴴ * V₀ = 1 := unitary_transpose (conjTranspose_mul_householderUnit s₁.1)
      have hU₀u : U₀ᴴ * U₀ = 1 := conjTranspose_mul_householderUnit s₂.1
      refine ⟨blockOne_unitary (unitary_mul hU'u hU₀u),
        unitary_mul hV₀u (blockOne_unitary hV'u),
        blockOne_mulVec_single_zero (U' * U₀), ?_⟩
      have hX1_row0 : ∀ j : Fin (d + (k + 2)), (X * V₀) 0 j =
          (vecL2Norm s₁.1 : 𝕜) * Pi.single (M := fun _ ↦ 𝕜) (0 : Fin (d + (k + 2))) (1 : 𝕜) j :=
        fun j ↦ by
          have h := mul_householderTranspose_row X j
          simpa only [V₀, hs₁_fst] using h
      have hX1_succ : ∀ (i : Fin (k + 1)) (j : Fin (d + (k + 2))), (X * V₀) i.succ j = A₁ i j := by
        intro i j
        simp only [A₁, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [splitRow0_snd]
      let M : Matrix (Fin (k + 1 + 1)) (Fin (d + (k + 1) + 1)) 𝕜 := blockOne (U' * U₀) * (X * V₀)
      have hM : blockOne (U' * U₀) * X * (V₀ * blockOne V') = M * blockOne V' := by
        simp only [M, Matrix.mul_assoc]
      change blockOne (U' * U₀) * X * (V₀ * blockOne V') =
        padBidiag d (bidiagMatrix (Fin.cons (vecL2Norm s₁.1) x') (Fin.cons (vecL2Norm s₂.1) y'))
      rw [hM]
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [mul_blockOne_apply_zero_right]
        change (blockOne (U' * U₀) * (X * V₀)) 0 0 = _
        rw [blockOne_mul_apply_zero_left, hX1_row0 0]
        simp [padBidiag, bidiagMatrix_apply_diag]
      · rw [mul_blockOne_apply_succ_right]
        have hzero : ∑ l : Fin (d + (k + 1)), M 0 l.succ * V' l j' = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by
            rw [show M 0 l.succ = (blockOne (U' * U₀) * (X * V₀)) 0 l.succ from rfl,
              blockOne_mul_apply_zero_left, hX1_row0 l.succ,
              Pi.single_eq_of_ne (Fin.succ_ne_zero l), mul_zero, zero_mul]
        rw [hzero]
        simp only [padBidiag, Matrix.of_apply]
        split_ifs with hlt
        · exact (bidiagMatrix_apply_eq_zero _ _
            (fun h ↦ by have := congr_arg Fin.val h; simp at this) (by simp)).symm
        · rfl
      · rw [mul_blockOne_apply_zero_right]
        change (blockOne (U' * U₀) * (X * V₀)) i'.succ 0 = _
        rw [blockOne_mul_apply_succ_left]
        have hstep : ∑ l : Fin (k + 1), (U' * U₀) i' l * (X * V₀) l.succ 0 =
            ((U' * U₀) *ᵥ s₂.1) i' := by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [hX1_succ l 0, splitCol0_fst]
        rw [hstep, ← Matrix.mulVec_mulVec, householderUnit_mulVec s₂.1, Matrix.mulVec_smul,
          hU'e, Pi.smul_apply, smul_eq_mul]
        simp only [padBidiag, Matrix.of_apply, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
        refine Fin.cases ?_ (fun i'' ↦ ?_) i'
        · have hsub := bidiagMatrix_apply_subdiag (𝕜 := 𝕜)
            (Fin.cons (vecL2Norm s₁.1) x') (Fin.cons (vecL2Norm s₂.1) y') 0
          simpa using hsub.symm
        · have hz := bidiagMatrix_apply_eq_zero (𝕜 := 𝕜)
            (Fin.cons (vecL2Norm s₁.1) x') (Fin.cons (vecL2Norm s₂.1) y')
            (i := i''.succ.succ) (j := (0 : Fin (k + 2))) (Fin.succ_ne_zero _) (by simp)
          simpa [Pi.single_eq_of_ne (Fin.succ_ne_zero i'')] using hz.symm
      · rw [mul_blockOne_apply_succ_right]
        have hmid : ∀ l : Fin (d + (k + 1)), M i'.succ l.succ = (U' * X') i' l := fun l ↦ by
          change (blockOne (U' * U₀) * (X * V₀)) i'.succ l.succ = (U' * X') i' l
          rw [blockOne_mul_apply_succ_left]
          calc ∑ a : Fin (k + 1), (U' * U₀) i' a * (X * V₀) a.succ l.succ
              = ∑ a : Fin (k + 1), (∑ b : Fin (k + 1), U' i' b * U₀ b a) * s₂.2 a l :=
                Finset.sum_congr rfl fun a _ ↦ by
                  rw [hX1_succ a l.succ, splitCol0_snd, Matrix.mul_apply]
            _ = ∑ b : Fin (k + 1), U' i' b * ∑ a : Fin (k + 1), U₀ b a * s₂.2 a l := by
                simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                exact Finset.sum_comm
            _ = (U' * X') i' l := by simp [X', Matrix.mul_apply]
        have hstep : ∑ l : Fin (d + (k + 1)), M i'.succ l.succ * V' l j' =
            (U' * X' * V') i' j' :=
          calc ∑ l : Fin (d + (k + 1)), M i'.succ l.succ * V' l j'
              = ∑ l : Fin (d + (k + 1)), (U' * X') i' l * V' l j' :=
                Finset.sum_congr rfl fun l _ ↦ by rw [hmid l]
            _ = (U' * X' * V') i' j' := rfl
        rw [hstep, hIH, padBidiag_cons_succ_succ]

/-- Unitary/orthogonal Gram congruence of Dumitriu--Edelman bidiagonalization:
`U * (X * Xᴴ) * Uᴴ = B * Bᴴ`. -/
theorem bidiagReduce_gram (m d : ℕ) (X : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) 𝕜) :
    (bidiagUnitaries m d X).1 * (X * Xᴴ) * (bidiagUnitaries m d X).1ᴴ =
      bidiagMatrix (bidiagReduce m d X).1 (bidiagReduce m d X).2 *
        (bidiagMatrix (bidiagReduce m d X).1 (bidiagReduce m d X).2)ᴴ := by
  obtain ⟨_, hVu, _, hUXV⟩ := bidiagUnitaries_spec m d X
  set U := (bidiagUnitaries m d X).1
  set V := (bidiagUnitaries m d X).2
  have hVV : V * Vᴴ = 1 := unitary_mul_conjTranspose hVu
  calc U * (X * Xᴴ) * Uᴴ
      = U * (X * (V * Vᴴ) * Xᴴ) * Uᴴ := by rw [hVV, Matrix.mul_one]
    _ = (U * X * V) * (U * X * V)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = padBidiag d (bidiagMatrix (bidiagReduce m d X).1 (bidiagReduce m d X).2) *
          (padBidiag d (bidiagMatrix (bidiagReduce m d X).1 (bidiagReduce m d X).2))ᴴ := by
        rw [hUXV]
    _ = bidiagMatrix (bidiagReduce m d X).1 (bidiagReduce m d X).2 *
          (bidiagMatrix (bidiagReduce m d X).1 (bidiagReduce m d X).2)ᴴ :=
        padBidiag_mul_conjTranspose d _

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

private lemma measurable_fin_cons {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f : α → ℝ} {g : α → Fin n → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ Fin.cons (α := fun _ ↦ ℝ) (f a) (g a) :=
  measurable_pi_iff.mpr fun i ↦ Fin.cases hf (fun j ↦ (measurable_pi_apply j).comp hg) i

/-- `bidiagReduce m d` is measurable. -/
theorem measurable_bidiagReduce : ∀ (m d : ℕ),
    Measurable (bidiagReduce (𝕜 := 𝕜) m d)
  | 0, d => by
      refine (measurable_pi_iff.mpr fun _ ↦ ?_).prodMk (measurable_pi_iff.mpr fun j ↦ j.elim0)
      exact measurable_vecL2Norm.comp (measurable_pi_apply (0 : Fin 1))
  | k + 1, d => by
      have hs₁ : Measurable (splitRow0 (𝕜 := 𝕜) (p := k + 1) (n := d + (k + 2))) :=
        measurable_splitRow0
      have hV₀ : Measurable fun X : Matrix (Fin (k + 2)) (Fin (d + (k + 2))) 𝕜 ↦
          (householderUnit (splitRow0 X).1)ᵀ :=
        measurable_matrix_transpose.comp
          (measurable_householderUnit.comp (measurable_fst.comp hs₁))
      have hA₁ : Measurable fun X : Matrix (Fin (k + 2)) (Fin (d + (k + 2))) 𝕜 ↦
          (splitRow0 X).2 * (householderUnit (splitRow0 X).1)ᵀ := by
        refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
        simp only [Matrix.mul_apply]
        exact Finset.measurable_sum Finset.univ fun l _ ↦
          ((measurable_matrix_entry i l).comp (measurable_snd.comp hs₁)).mul
            ((measurable_matrix_entry l j).comp hV₀)
      have hs₂ : Measurable fun X : Matrix (Fin (k + 2)) (Fin (d + (k + 2))) 𝕜 ↦
          splitCol0 ((splitRow0 X).2 * (householderUnit (splitRow0 X).1)ᵀ) :=
        measurable_splitCol0.comp hA₁
      have hX' : Measurable fun X : Matrix (Fin (k + 2)) (Fin (d + (k + 2))) 𝕜 ↦
          householderUnit (splitCol0 ((splitRow0 X).2 * (householderUnit (splitRow0 X).1)ᵀ)).1 *
            (splitCol0 ((splitRow0 X).2 * (householderUnit (splitRow0 X).1)ᵀ)).2 := by
        refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
        simp only [Matrix.mul_apply]
        exact Finset.measurable_sum Finset.univ fun l _ ↦
          ((measurable_matrix_entry i l).comp
            (measurable_householderUnit.comp (measurable_fst.comp hs₂))).mul
            ((measurable_matrix_entry l j).comp (measurable_snd.comp hs₂))
      have hres : Measurable fun X ↦ bidiagReduce k d
          (householderUnit (splitCol0 ((splitRow0 X).2 * (householderUnit (splitRow0 X).1)ᵀ)).1 *
            (splitCol0 ((splitRow0 X).2 * (householderUnit (splitRow0 X).1)ᵀ)).2) :=
        (measurable_bidiagReduce k d).comp hX'
      exact (measurable_fin_cons (measurable_vecL2Norm.comp (measurable_fst.comp hs₁))
        (measurable_fst.comp hres)).prodMk
        (measurable_fin_cons (measurable_vecL2Norm.comp (measurable_fst.comp hs₂))
          (measurable_snd.comp hres))

/-- `chiMeasure (n : ℝ) 1` is a probability measure for every natural number `n`. -/
instance isProbabilityMeasure_chiMeasure_nat (n : ℕ) :
    IsProbabilityMeasure (chiMeasure (n : ℝ) 1) :=
  isProbabilityMeasure_chiMeasure (Nat.cast_nonneg n) one_pos

/-- Independent Chi product measure for the `(m + 1) × (m + 1)` Dumitriu--Edelman lower
bidiagonal matrix with Dyson index `β` and dimension excess `d = n - (m + 1)`. -/
def bidiagChiMeasure (β m d : ℕ) : Measure ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) :=
  (Measure.pi fun i : Fin (m + 1) ↦ chiMeasure ((β * (d + (m + 1) - i.val) : ℕ) : ℝ) 1).prod
    (Measure.pi fun j : Fin m ↦ chiMeasure ((β * (m - j.val) : ℕ) : ℝ) 1)

/-- Definitional expansion of `ProbabilityTheory.bidiagChiMeasure`. -/
theorem bidiagChiMeasure_def (β m d : ℕ) :
    bidiagChiMeasure β m d =
      (Measure.pi fun i : Fin (m + 1) ↦ chiMeasure ((β * (d + (m + 1) - i.val) : ℕ) : ℝ) 1).prod
        (Measure.pi fun j : Fin m ↦ chiMeasure ((β * (m - j.val) : ℕ) : ℝ) 1) := (rfl)

/-- `bidiagChiMeasure β m d` is a probability measure. -/
instance isProbabilityMeasure_bidiagChiMeasure (β m d : ℕ) :
    IsProbabilityMeasure (bidiagChiMeasure β m d) := by
  rw [bidiagChiMeasure_def]; infer_instance

private lemma map_cons_prod {n : ℕ} (ν : Fin (n + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] :
    ((ν 0).prod (Measure.pi fun i : Fin n ↦ ν i.succ)).map
      (fun p : ℝ × (Fin n → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) = Measure.pi ν := by
  have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove ν (0 : Fin (n + 1))).symm.map_eq
  have heq : (fun p : ℝ × (Fin n → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (0 : Fin (n + 1))).symm := by
    funext ⟨a, f⟩
    funext i
    refine Fin.cases rfl (fun j ↦ rfl) i
  rw [heq]
  exact hmp

private lemma map_prod_assoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    (μ.prod (ν.prod ρ)).map (fun x : α × (β × γ) ↦ ((x.1, x.2.1), x.2.2)) =
      (μ.prod ν).prod ρ := by
  have hmeas : Measurable (fun x : α × (β × γ) ↦ ((x.1, x.2.1), x.2.2)) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply hmeas (hs.prod ht), Measure.prod_apply (hmeas (hs.prod ht)),
    Measure.prod_apply hs]
  have hsec : ∀ a, (ν.prod ρ) (Prod.mk a ⁻¹'
      ((fun x : α × (β × γ) ↦ ((x.1, x.2.1), x.2.2)) ⁻¹' (s ×ˢ t))) =
      ν (Prod.mk a ⁻¹' s) * ρ t := fun a ↦ by
    have hpre : Prod.mk a ⁻¹' ((fun x : α × (β × γ) ↦ ((x.1, x.2.1), x.2.2)) ⁻¹' (s ×ˢ t)) =
        (Prod.mk a ⁻¹' s) ×ˢ t := by ext ⟨b, c⟩; simp
    rw [hpre, Measure.prod_prod]
  simp_rw [hsec]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs)]

private lemma map_prod_swap_middle {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ₁ : Measure α) (μ₂ : Measure β)
    (ν₁ : Measure γ) (ν₂ : Measure δ)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite ν₁] [SigmaFinite ν₂] :
    ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map
      (fun x : (α × β) × (γ × δ) ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))) =
      (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
  have hmeas : Measurable (fun x : (α × β) × (γ × δ) ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))) :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply hmeas (hs.prod ht), Measure.prod_apply (hmeas (hs.prod ht)),
    Measure.prod_apply hs, Measure.prod_apply ht]
  have hinner : ∀ p : α × β,
      (ν₁.prod ν₂) (Prod.mk p ⁻¹'
        ((fun x : (α × β) × (γ × δ) ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))) ⁻¹' (s ×ˢ t))) =
      ν₁ (Prod.mk p.1 ⁻¹' s) * ν₂ (Prod.mk p.2 ⁻¹' t) := fun p ↦ by
    have hpre : Prod.mk p ⁻¹'
        ((fun x : (α × β) × (γ × δ) ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))) ⁻¹' (s ×ˢ t)) =
        (Prod.mk p.1 ⁻¹' s) ×ˢ (Prod.mk p.2 ⁻¹' t) := by ext ⟨c, d⟩; simp
    rw [hpre, Measure.prod_prod]
  simp_rw [hinner]
  exact MeasureTheory.lintegral_prod_mul (measurable_measure_prodMk_left hs).aemeasurable
    (measurable_measure_prodMk_left ht).aemeasurable

private lemma map_bidiagReduce_zero (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀]
    {β : ℕ} (hnorm : ∀ n, (Measure.pi fun _ : Fin n ↦ μ₀).map vecL2Norm =
      chiMeasure ((β * n : ℕ) : ℝ) 1) (d : ℕ) :
    (matMeasure μ₀ 1 (d + 1)).map (bidiagReduce 0 d) = bidiagChiMeasure β 0 d := by
  let e : ℝ → (Fin 1 → ℝ) × (Fin 0 → ℝ) := fun r ↦ (fun _ ↦ r, Fin.elim0)
  have he : Measurable e :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_id).prodMk (measurable_pi_iff.mpr fun j ↦ j.elim0)
  have hcomp : bidiagReduce (𝕜 := 𝕜) 0 d =
      e ∘ vecL2Norm ∘ (fun A : Matrix (Fin 1) (Fin (d + 1)) 𝕜 ↦ A 0) := rfl
  have heval : (matMeasure μ₀ 1 (d + 1)).map (fun A : Matrix (Fin 1) (Fin (d + 1)) 𝕜 ↦ A 0) =
      Measure.pi fun _ : Fin (d + 1) ↦ μ₀ := by
    rw [matMeasure_def]
    exact (MeasureTheory.measurePreserving_eval
      (fun _ : Fin 1 ↦ Measure.pi fun _ : Fin (d + 1) ↦ μ₀) (0 : Fin 1)).map_eq
  rw [hcomp, ← Measure.map_map he (measurable_vecL2Norm.comp (measurable_pi_apply (0 : Fin 1))),
    ← Measure.map_map measurable_vecL2Norm (measurable_pi_apply (0 : Fin 1)), heval, hnorm]
  rw [bidiagChiMeasure_def]
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply he (hs.prod ht)]
  have hpi1 : (Measure.pi fun i : Fin 1 ↦ chiMeasure ((β * (d + 1 - i.val) : ℕ) : ℝ) 1) s =
      chiMeasure ((β * (d + 1) : ℕ) : ℝ) 1 {r : ℝ | (fun _ : Fin 1 ↦ r) ∈ s} := by
    have hmp := (MeasureTheory.measurePreserving_eval
      (fun i : Fin 1 ↦ chiMeasure ((β * (d + 1 - i.val) : ℕ) : ℝ) 1) (0 : Fin 1)).map_eq
    simp only [Fin.val_zero, Nat.sub_zero] at hmp
    have hev : (fun f : Fin 1 → ℝ ↦ f 0) ⁻¹' {r : ℝ | (fun _ : Fin 1 ↦ r) ∈ s} = s := by
      ext f
      change (fun _ : Fin 1 ↦ f 0) ∈ s ↔ f ∈ s
      have hf : (fun _ : Fin 1 ↦ f 0) = f := funext fun i ↦ congr_arg f (Fin.eq_zero i).symm
      rw [hf]
    have hset : MeasurableSet {r : ℝ | (fun _ : Fin 1 ↦ r) ∈ s} :=
      (measurable_pi_iff.mpr fun _ ↦ measurable_id) hs
    rw [← hmp, Measure.map_apply (measurable_pi_apply (0 : Fin 1)) hset, hev]
  rw [hpi1]
  by_cases h0 : (Fin.elim0 : Fin 0 → ℝ) ∈ t
  · have ht_univ : t = Set.univ := by
      ext f; exact ⟨fun _ ↦ trivial, fun _ ↦ (Subsingleton.elim f Fin.elim0).symm ▸ h0⟩
    rw [ht_univ, measure_univ, mul_one]
    congr 1; ext r; simp [e]
  · have ht_empty : t = ∅ := by
      ext f; exact ⟨fun hf ↦ h0 ((Subsingleton.elim f Fin.elim0) ▸ hf), False.elim⟩
    rw [ht_empty, measure_empty, mul_zero]
    have hempty : e ⁻¹' (s ×ˢ (∅ : Set (Fin 0 → ℝ))) = ∅ := by ext r; simp [e]
    rw [hempty, measure_empty]

/-- Unified Dumitriu--Edelman pushforward theorem: for any entry law `μ₀` on `𝕜` whose vector
products are unitarily invariant and have `χ_{β n}` Euclidean norms, `bidiagReduce m d` pushes
`matMeasure μ₀ (m + 1) (d + (m + 1))` forward to `bidiagChiMeasure β m d`. -/
theorem map_bidiagReduce_matMeasure {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] {β : ℕ}
    (hinv : ∀ n (U : Matrix (Fin n) (Fin n) 𝕜), Uᴴ * U = 1 →
      (Measure.pi fun _ : Fin n ↦ μ₀).map U.mulVec = Measure.pi fun _ : Fin n ↦ μ₀)
    (hnorm : ∀ n, (Measure.pi fun _ : Fin n ↦ μ₀).map vecL2Norm =
      chiMeasure ((β * n : ℕ) : ℝ) 1) :
    ∀ (m d : ℕ),
      (matMeasure μ₀ (m + 1) (d + (m + 1))).map (bidiagReduce m d) = bidiagChiMeasure β m d
  | 0, d => map_bidiagReduce_zero μ₀ hnorm d
  | k + 1, d => by
      have hIH := map_bidiagReduce_matMeasure hinv hnorm k d
      let f₁ : Matrix (Fin (k + 2)) (Fin (d + (k + 2))) 𝕜 →
          (Fin (d + (k + 2)) → 𝕜) × Matrix (Fin (k + 1)) (Fin (d + (k + 2))) 𝕜 := splitRow0
      let f₂ : (Fin (d + (k + 2)) → 𝕜) × Matrix (Fin (k + 1)) (Fin (d + (k + 2))) 𝕜 →
          (Fin (d + (k + 2)) → 𝕜) × Matrix (Fin (k + 1)) (Fin (d + (k + 2))) 𝕜 :=
        fun p ↦ (p.1, p.2 * (householderUnit p.1)ᵀ)
      let f₃ : (Fin (d + (k + 2)) → 𝕜) × Matrix (Fin (k + 1)) (Fin (d + (k + 2))) 𝕜 →
          ℝ × ((Fin (k + 1) → 𝕜) × Matrix (Fin (k + 1)) (Fin (d + (k + 1))) 𝕜) :=
        Prod.map vecL2Norm splitCol0
      let f₄ : ℝ × ((Fin (k + 1) → 𝕜) × Matrix (Fin (k + 1)) (Fin (d + (k + 1))) 𝕜) →
          (ℝ × (Fin (k + 1) → 𝕜)) × Matrix (Fin (k + 1)) (Fin (d + (k + 1))) 𝕜 :=
        fun p ↦ ((p.1, p.2.1), p.2.2)
      let f₅ : (ℝ × (Fin (k + 1) → 𝕜)) × Matrix (Fin (k + 1)) (Fin (d + (k + 1))) 𝕜 →
          (ℝ × (Fin (k + 1) → 𝕜)) × Matrix (Fin (k + 1)) (Fin (d + (k + 1))) 𝕜 :=
        fun p ↦ (p.1, householderUnit p.1.2 * p.2)
      let f₆ : (ℝ × (Fin (k + 1) → 𝕜)) × Matrix (Fin (k + 1)) (Fin (d + (k + 1))) 𝕜 →
          (ℝ × ℝ) × ((Fin (k + 1) → ℝ) × (Fin k → ℝ)) :=
        Prod.map (Prod.map id vecL2Norm) (bidiagReduce k d)
      let f₇ : (ℝ × ℝ) × ((Fin (k + 1) → ℝ) × (Fin k → ℝ)) →
          (ℝ × (Fin (k + 1) → ℝ)) × (ℝ × (Fin k → ℝ)) :=
        fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
      let f₈ : (ℝ × (Fin (k + 1) → ℝ)) × (ℝ × (Fin k → ℝ)) →
          (Fin (k + 2) → ℝ) × (Fin (k + 1) → ℝ) :=
        Prod.map (fun p ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2)
          (fun p ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2)
      have hf₁ : Measurable f₁ := measurable_splitRow0
      have hf₂ : Measurable f₂ := by
        refine measurable_fst.prodMk ?_
        refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
        simp only [Matrix.mul_apply]
        exact Finset.measurable_sum Finset.univ fun l _ ↦
          ((measurable_matrix_entry i l).comp measurable_snd).mul
            ((measurable_matrix_entry l j).comp
              (measurable_matrix_transpose.comp (measurable_householderUnit.comp measurable_fst)))
      have hf₃ : Measurable f₃ := measurable_vecL2Norm.prodMap measurable_splitCol0
      have hf₄ : Measurable f₄ :=
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)
      have hf₅ : Measurable f₅ := by
        refine measurable_fst.prodMk ?_
        refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
        simp only [Matrix.mul_apply]
        exact Finset.measurable_sum Finset.univ fun l _ ↦
          ((measurable_matrix_entry i l).comp
            (measurable_householderUnit.comp (measurable_snd.comp measurable_fst))).mul
            ((measurable_matrix_entry l j).comp measurable_snd)
      have hf₆ : Measurable f₆ :=
        (measurable_id.prodMap measurable_vecL2Norm).prodMap (measurable_bidiagReduce k d)
      have hf₇ : Measurable f₇ :=
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
      have hcons₁ : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) ↦
          Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
        measurable_fin_cons measurable_fst measurable_snd
      have hcons₂ : Measurable (fun p : ℝ × (Fin k → ℝ) ↦
          Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
        measurable_fin_cons measurable_fst measurable_snd
      have hf₈ : Measurable f₈ := hcons₁.prodMap hcons₂
      have hcomp : bidiagReduce (𝕜 := 𝕜) (k + 1) d =
          f₈ ∘ f₇ ∘ f₆ ∘ f₅ ∘ f₄ ∘ f₃ ∘ f₂ ∘ f₁ := rfl
      rw [hcomp,
        ← Measure.map_map hf₈ (hf₇.comp (hf₆.comp (hf₅.comp (hf₄.comp (hf₃.comp (hf₂.comp hf₁)))))),
        ← Measure.map_map hf₇ (hf₆.comp (hf₅.comp (hf₄.comp (hf₃.comp (hf₂.comp hf₁))))),
        ← Measure.map_map hf₆ (hf₅.comp (hf₄.comp (hf₃.comp (hf₂.comp hf₁)))),
        ← Measure.map_map hf₅ (hf₄.comp (hf₃.comp (hf₂.comp hf₁))),
        ← Measure.map_map hf₄ (hf₃.comp (hf₂.comp hf₁)),
        ← Measure.map_map hf₃ (hf₂.comp hf₁),
        ← Measure.map_map hf₂ hf₁]
      rw [map_splitRow0_matMeasure]
      have hf₂_eq : ((Measure.pi fun _ : Fin (d + (k + 2)) ↦ μ₀).prod
          (matMeasure μ₀ (k + 1) (d + (k + 2)))).map f₂ =
          (Measure.pi fun _ : Fin (d + (k + 2)) ↦ μ₀).prod
            (matMeasure μ₀ (k + 1) (d + (k + 2))) :=
        map_prod_snd_mul_right hinv (measurable_matrix_transpose.comp measurable_householderUnit)
          (fun r ↦ unitary_transpose (conjTranspose_mul_householderUnit r))
      rw [hf₂_eq]
      have hf₃_eq : ((Measure.pi fun _ : Fin (d + (k + 2)) ↦ μ₀).prod
          (matMeasure μ₀ (k + 1) (d + (k + 2)))).map f₃ =
          (chiMeasure ((β * (d + (k + 2)) : ℕ) : ℝ) 1).prod
            ((Measure.pi fun _ : Fin (k + 1) ↦ μ₀).prod
              (matMeasure μ₀ (k + 1) (d + (k + 1)))) := by
        dsimp only [f₃]
        rw [← Measure.map_prod_map _ _ measurable_vecL2Norm measurable_splitCol0, hnorm]
        congr 1
        exact map_splitCol0_matMeasure μ₀ (k + 1) (d + (k + 1))
      rw [hf₃_eq]
      have hf₄_eq : ((chiMeasure ((β * (d + (k + 2)) : ℕ) : ℝ) 1).prod
          ((Measure.pi fun _ : Fin (k + 1) ↦ μ₀).prod
            (matMeasure μ₀ (k + 1) (d + (k + 1))))).map f₄ =
          ((chiMeasure ((β * (d + (k + 2)) : ℕ) : ℝ) 1).prod
            (Measure.pi fun _ : Fin (k + 1) ↦ μ₀)).prod
              (matMeasure μ₀ (k + 1) (d + (k + 1))) :=
        map_prod_assoc _ _ _
      rw [hf₄_eq]
      have hf₅_eq : (((chiMeasure ((β * (d + (k + 2)) : ℕ) : ℝ) 1).prod
          (Measure.pi fun _ : Fin (k + 1) ↦ μ₀)).prod
            (matMeasure μ₀ (k + 1) (d + (k + 1)))).map f₅ =
          ((chiMeasure ((β * (d + (k + 2)) : ℕ) : ℝ) 1).prod
            (Measure.pi fun _ : Fin (k + 1) ↦ μ₀)).prod
              (matMeasure μ₀ (k + 1) (d + (k + 1))) :=
        map_prod_snd_mul_left hinv (measurable_householderUnit.comp measurable_snd)
          (fun p ↦ conjTranspose_mul_householderUnit p.2)
      rw [hf₅_eq]
      have hf₆_eq : (((chiMeasure ((β * (d + (k + 2)) : ℕ) : ℝ) 1).prod
          (Measure.pi fun _ : Fin (k + 1) ↦ μ₀)).prod
            (matMeasure μ₀ (k + 1) (d + (k + 1)))).map f₆ =
          ((chiMeasure ((β * (d + (k + 2)) : ℕ) : ℝ) 1).prod
            (chiMeasure ((β * (k + 1) : ℕ) : ℝ) 1)).prod (bidiagChiMeasure β k d) := by
        dsimp only [f₆]
        rw [← Measure.map_prod_map _ _ (measurable_id.prodMap measurable_vecL2Norm)
          (measurable_bidiagReduce k d),
          ← Measure.map_prod_map _ _ measurable_id measurable_vecL2Norm,
          Measure.map_id, hnorm, hIH]
      rw [hf₆_eq, bidiagChiMeasure_def]
      have hf₇_eq : (((chiMeasure ((β * (d + (k + 2)) : ℕ) : ℝ) 1).prod
          (chiMeasure ((β * (k + 1) : ℕ) : ℝ) 1)).prod
            ((Measure.pi fun i : Fin (k + 1) ↦
                chiMeasure ((β * (d + (k + 1) - i.val) : ℕ) : ℝ) 1).prod
              (Measure.pi fun j : Fin k ↦
                chiMeasure ((β * (k - j.val) : ℕ) : ℝ) 1))).map f₇ =
          ((chiMeasure ((β * (d + (k + 2)) : ℕ) : ℝ) 1).prod
            (Measure.pi fun i : Fin (k + 1) ↦
              chiMeasure ((β * (d + (k + 1) - i.val) : ℕ) : ℝ) 1)).prod
            ((chiMeasure ((β * (k + 1) : ℕ) : ℝ) 1).prod
              (Measure.pi fun j : Fin k ↦
                chiMeasure ((β * (k - j.val) : ℕ) : ℝ) 1)) :=
        map_prod_swap_middle _ _ _ _
      rw [hf₇_eq]
      dsimp only [f₈]
      rw [← Measure.map_prod_map _ _ hcons₁ hcons₂]
      rw [bidiagChiMeasure_def]
      congr 1
      · have hfun : (fun i : Fin (k + 1) ↦ chiMeasure ((β * (d + (k + 1) - i.val) : ℕ) : ℝ) 1) =
            (fun i : Fin (k + 1) ↦ chiMeasure ((β * (d + (k + 2) - i.succ.val) : ℕ) : ℝ) 1) := by
          funext i
          have hsub : d + (k + 1) - i.val = d + (k + 2) - i.succ.val := by
            simp only [Fin.val_succ]; omega
          rw [hsub]
        rw [hfun]
        exact map_cons_prod (fun i : Fin (k + 2) ↦
          chiMeasure ((β * (d + (k + 2) - i.val) : ℕ) : ℝ) 1)
      · have hfun : (fun j : Fin k ↦ chiMeasure ((β * (k - j.val) : ℕ) : ℝ) 1) =
            (fun j : Fin k ↦ chiMeasure ((β * (k + 1 - j.succ.val) : ℕ) : ℝ) 1) := by
          funext j
          have hsub : k - j.val = k + 1 - j.succ.val := by simp only [Fin.val_succ]; omega
          rw [hsub]
        rw [hfun]
        exact map_cons_prod (fun j : Fin (k + 1) ↦
          chiMeasure ((β * (k + 1 - j.val) : ℕ) : ℝ) 1)

end Bidiagonalization

/-! ### Tridiagonal Gram matrix and exact spectral pushforward for real and complex Wishart -/

section SpectralCongruence

/-- Complex Hermitian Gram matrix `B * Bᴴ` of the real lower bidiagonal matrix `B(x, y)`. -/
def bidiagGram {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  bidiagMatrix (𝕜 := ℂ) x y * (bidiagMatrix (𝕜 := ℂ) x y)ᴴ

/-- Definitional expansion of `ProbabilityTheory.bidiagGram`. -/
theorem bidiagGram_def {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) :
    bidiagGram x y = bidiagMatrix (𝕜 := ℂ) x y * (bidiagMatrix (𝕜 := ℂ) x y)ᴴ := (rfl)

/-- `bidiagGram x y` is Hermitian. -/
theorem isHermitian_bidiagGram {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) :
    (bidiagGram x y).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self (bidiagMatrix (𝕜 := ℂ) x y)

/-- Explicit entries of `bidiagGram x y` on the `(0, 0)` corner: `x 0 ^ 2`. -/
@[simp]
theorem bidiagGram_apply_zero_zero {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) :
    bidiagGram x y 0 0 = ((x 0 ^ 2 : ℝ) : ℂ) := by
  simp only [bidiagGram_def, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
  have htail : ∑ j : Fin m,
      bidiagMatrix (𝕜 := ℂ) x y 0 j.succ * star (bidiagMatrix (𝕜 := ℂ) x y 0 j.succ) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [bidiagMatrix_apply_eq_zero x y (Fin.succ_ne_zero j).symm (by simp), zero_mul]
  rw [htail, add_zero, bidiagMatrix_apply_diag]
  simp [pow_two]

/-- Explicit diagonal entries `(i + 1, i + 1)` of `bidiagGram x y`: `y i ^ 2 + x (i + 1) ^ 2`. -/
@[simp]
theorem bidiagGram_apply_succ_succ {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) (i : Fin m) :
    bidiagGram x y i.succ i.succ = ((y i ^ 2 + x i.succ ^ 2 : ℝ) : ℂ) := by
  simp only [bidiagGram_def, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hne : i.castSucc ≠ i.succ := fun h ↦ by have := congr_arg Fin.val h; simp at this
  rw [← Finset.sum_subset (s₁ := {i.castSucc, i.succ}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hne, bidiagMatrix_apply_subdiag, bidiagMatrix_apply_diag]
    simp [pow_two]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h2 : j.val + 1 ≠ i.succ.val := fun h ↦ hj.1 (Fin.ext (by simpa using h))
    rw [bidiagMatrix_apply_eq_zero x y (Ne.symm hj.2) h2, zero_mul]

/-- Explicit subdiagonal entries `(i + 1, i)` of `bidiagGram x y`: `y i * x i`. -/
@[simp]
theorem bidiagGram_apply_succ_castSucc {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) (i : Fin m) :
    bidiagGram x y i.succ i.castSucc = ((y i * x i.castSucc : ℝ) : ℂ) := by
  simp only [bidiagGram_def, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single i.castSucc]
  · rw [bidiagMatrix_apply_subdiag, bidiagMatrix_apply_diag]
    simp
  · intro j _ hj
    have h2 : j.val + 1 ≠ i.succ.val := fun h ↦ hj (Fin.ext (by simpa using h))
    by_cases hij : i.succ = j
    · subst hij
      have h3 : i.castSucc ≠ i.succ := fun h ↦ by have := congr_arg Fin.val h; simp at this
      have h4 : i.succ.val + 1 ≠ i.castSucc.val := by simp [Fin.val_succ, Fin.val_castSucc]; omega
      rw [bidiagMatrix_apply_eq_zero x y h3 h4, star_zero, mul_zero]
    · rw [bidiagMatrix_apply_eq_zero x y hij h2, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Explicit superdiagonal entries `(i, i + 1)` of `bidiagGram x y`: `x i * y i`. -/
@[simp]
theorem bidiagGram_apply_castSucc_succ {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) (i : Fin m) :
    bidiagGram x y i.castSucc i.succ = ((x i.castSucc * y i : ℝ) : ℂ) := by
  have h := congr_fun (congr_fun (isHermitian_bidiagGram x y) i.castSucc) i.succ
  simp only [Matrix.conjTranspose_apply] at h
  rw [← h, bidiagGram_apply_succ_castSucc]
  simp [mul_comm]

/-- Off-tridiagonal entries of `bidiagGram x y` vanish whenever `|i - j| ≥ 2`. -/
theorem bidiagGram_apply_of_dist_ge_two {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ)
    {i j : Fin (m + 1)} (hdist : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    bidiagGram x y i j = 0 := by
  simp only [bidiagGram_def, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hi : i = k ∨ k.val + 1 = i.val
  · have hj1 : j ≠ k := by rintro rfl; omega
    have hj2 : k.val + 1 ≠ j.val := by omega
    rw [bidiagMatrix_apply_eq_zero x y hj1 hj2, star_zero, mul_zero]
  · rw [not_or] at hi
    rw [bidiagMatrix_apply_eq_zero x y hi.1 hi.2, zero_mul]

/-- Unitary similarity preserves the decreasing eigenvalue vector `eigenvalues₀`. -/
theorem eigenvalues₀_conj_unitary {N : ℕ} {A U : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hU : Uᴴ * U = 1) (hUAU : (U * A * Uᴴ).IsHermitian) :
    hUAU.eigenvalues₀ = hA.eigenvalues₀ := by
  have hcp : (U * A * Uᴴ).charpoly = A.charpoly := by
    calc (U * A * Uᴴ).charpoly = (Uᴴ * (U * A)).charpoly := Matrix.charpoly_mul_comm (U * A) Uᴴ
      _ = ((Uᴴ * U) * A).charpoly := by rw [Matrix.mul_assoc]
      _ = A.charpoly := by rw [hU, Matrix.one_mul]
  exact List.ofFn_inj.mp (hUAU.sort_roots_charpoly_eq_eigenvalues₀.symm.trans
    (by rw [hcp]; exact hA.sort_roots_charpoly_eq_eigenvalues₀))

/-- `eigenvalues₀` varies continuously with a continuous family of complex Hermitian matrices. -/
theorem continuous_eigenvalues₀_of_continuous {α : Type*} [TopologicalSpace α] {N : ℕ}
    {f : α → Matrix (Fin N) (Fin N) ℂ} (hcont : Continuous f) (hf : ∀ a, (f a).IsHermitian) :
    Continuous fun a ↦ (hf a).eigenvalues₀ := by
  refine continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun a ↦ ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hpos : (0 : ℝ) < ε / ((N : ℝ) + 1) := div_pos hε (by positivity)
  have hent : ∀ i j, ∀ᶠ b in nhds a, ‖f b i j - f a i j‖ < ε / ((N : ℝ) + 1) := fun i j ↦ by
    have hfc : Continuous fun b ↦ f b i j :=
      (continuous_apply j).comp ((continuous_apply i).comp hcont)
    have hc := hfc.continuousAt (x := a)
    rw [ContinuousAt, Metric.tendsto_nhds] at hc
    simpa only [dist_eq_norm] using hc (ε / ((N : ℝ) + 1)) hpos
  have hall : ∀ᶠ b in nhds a, ∀ i j : Fin N, ‖f b i j - f a i j‖ ≤ ε / ((N : ℝ) + 1) := by
    have h1 : ∀ᶠ b in nhds a,
        ∀ p : Fin N × Fin N, ‖f b p.1 p.2 - f a p.1 p.2‖ < ε / ((N : ℝ) + 1) :=
      Filter.eventually_all.mpr fun p ↦ hent p.1 p.2
    exact h1.mono fun b hb i j ↦ (hb (i, j)).le
  exact hall.mono fun b hb ↦ by
    rw [Real.dist_eq]
    have hweyl := (hf b).abs_eigenvalues₀_sub_le_of_entry_le (hf a) hb k
    have hcard : (Fintype.card (Fin N) : ℝ) = (N : ℝ) := by simp
    rw [hcard] at hweyl
    have hlt : (N : ℝ) * (ε / ((N : ℝ) + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      nlinarith
    exact lt_of_le_of_lt hweyl hlt

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {g : ι → α → ℂ} (hg : ∀ k ∈ s, Continuous (g k)) :
    Continuous fun a ↦ ∑ k ∈ s, g k a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (hg k (Finset.mem_insert_self k s)).add
        (ih fun l hl ↦ hg l (Finset.mem_insert_of_mem hl))

/-- `bidiagGram` is continuous in `(x, y)`. -/
theorem continuous_bidiagGram {m : ℕ} :
    Continuous fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦ bidiagGram p.1 p.2 := by
  have hB : Continuous fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
      bidiagMatrix (𝕜 := ℂ) p.1 p.2 := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [bidiagMatrix_def, Matrix.of_apply]
    split_ifs with h1 h2
    · exact Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)
    · exact Complex.continuous_ofReal.comp
        ((continuous_apply (⟨j.val, by omega⟩ : Fin m)).comp continuous_snd)
    · exact continuous_const
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [bidiagGram_def, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact continuous_sum_finset Finset.univ fun k _ ↦
    ((continuous_apply k).comp ((continuous_apply i).comp hB)).mul
      (Complex.continuous_conj.comp ((continuous_apply k).comp ((continuous_apply j).comp hB)))

/-- Exact Dumitriu--Edelman eigenvalue pushforward for the complex Wishart / LUE ensemble
(`β = 2`): the decreasing eigenvalues of `X * Xᴴ` under
`stdComplexMatrixMeasure (m + 1) (d + m + 1)` have the exact same law as those of `bidiagGram x y`
under `bidiagChiMeasure 2 m d`. -/
theorem map_eigenvalues₀_stdComplexMatrixMeasure (m d : ℕ) :
    (stdComplexMatrixMeasure (m + 1) (d + (m + 1))).map
      (fun X ↦ (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀) =
      (bidiagChiMeasure 2 m d).map (fun p ↦ (isHermitian_bidiagGram p.1 p.2).eigenvalues₀) := by
  have heig_meas : Measurable fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
      (isHermitian_bidiagGram p.1 p.2).eigenvalues₀ :=
    (continuous_eigenvalues₀_of_continuous continuous_bidiagGram
      (fun p ↦ isHermitian_bidiagGram p.1 p.2)).measurable
  have hcomp : (fun X : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) ℂ ↦
      (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀) =
      (fun p ↦ (isHermitian_bidiagGram p.1 p.2).eigenvalues₀) ∘ bidiagReduce m d := by
    funext X
    obtain ⟨hUu, _, _, _⟩ := bidiagUnitaries_spec m d X
    have hgram := bidiagReduce_gram m d X
    have hUAU : ((bidiagUnitaries m d X).1 * (X * Xᴴ) * (bidiagUnitaries m d X).1ᴴ).IsHermitian :=
      hgram.symm ▸ isHermitian_bidiagGram _ _
    have heq1 := eigenvalues₀_conj_unitary (Matrix.isHermitian_mul_conjTranspose_self X) hUu hUAU
    have heq2 : hUAU.eigenvalues₀ =
        (isHermitian_bidiagGram (bidiagReduce m d X).1 (bidiagReduce m d X).2).eigenvalues₀ := by
      congr 1
    exact heq1.symm.trans heq2
  rw [stdComplexMatrixMeasure_eq_matMeasure, hcomp,
    ← Measure.map_map heig_meas (measurable_bidiagReduce m d)]
  congr 1
  exact map_bidiagReduce_matMeasure (β := 2)
    (fun n U hU ↦ by rw [← stdComplexVecMeasure_def]; exact map_mulVec_stdComplexVecMeasure hU)
    (fun n ↦ by rw [← stdComplexVecMeasure_def]; exact map_vecL2Norm_stdComplexVecMeasure n) m d

private lemma map_ofReal_mul {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_conjTranspose {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) :
    (Aᴴ).map Complex.ofReal = (A.map Complex.ofReal)ᴴ := by
  ext i j; simp

private lemma map_ofReal_bidiagMatrix {m : ℕ} (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) :
    (bidiagMatrix (𝕜 := ℝ) x y).map Complex.ofReal = bidiagMatrix (𝕜 := ℂ) x y := by
  ext i j
  simp only [Matrix.map_apply, bidiagMatrix_def, Matrix.of_apply]
  split_ifs <;> simp

/-- Exact Dumitriu--Edelman eigenvalue pushforward for the real Wishart / LOE ensemble
(`β = 1`): the decreasing eigenvalues of `(X.map ofReal) * (X.map ofReal)ᴴ` under
`stdRealMatrixMeasure (m + 1) (d + m + 1)` have the exact same law as those of `bidiagGram x y`
under `bidiagChiMeasure 1 m d`. -/
theorem map_eigenvalues₀_stdRealMatrixMeasure (m d : ℕ) :
    (stdRealMatrixMeasure (m + 1) (d + (m + 1))).map
      (fun X ↦ (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀) =
      (bidiagChiMeasure 1 m d).map (fun p ↦ (isHermitian_bidiagGram p.1 p.2).eigenvalues₀) := by
  have heig_meas : Measurable fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
      (isHermitian_bidiagGram p.1 p.2).eigenvalues₀ :=
    (continuous_eigenvalues₀_of_continuous continuous_bidiagGram
      (fun p ↦ isHermitian_bidiagGram p.1 p.2)).measurable
  have hcomp : (fun X : Matrix (Fin (m + 1)) (Fin (d + (m + 1))) ℝ ↦
      (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀) =
      (fun p ↦ (isHermitian_bidiagGram p.1 p.2).eigenvalues₀) ∘ bidiagReduce m d := by
    funext X
    obtain ⟨hUu, _, _, _⟩ := bidiagUnitaries_spec m d X
    have hgram := congr_arg (Matrix.map · Complex.ofReal) (bidiagReduce_gram m d X)
    simp only [map_ofReal_mul, map_ofReal_conjTranspose, map_ofReal_bidiagMatrix] at hgram
    set UC := (bidiagUnitaries m d X).1.map Complex.ofReal
    have hUCu : UCᴴ * UC = 1 := by
      have h := congr_arg (Matrix.map · Complex.ofReal) hUu
      simp only [map_ofReal_mul, map_ofReal_conjTranspose] at h
      convert h using 1
      ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
    have hUAU : (UC * (X.map Complex.ofReal * (X.map Complex.ofReal)ᴴ) * UCᴴ).IsHermitian :=
      hgram.symm ▸ isHermitian_bidiagGram _ _
    have heq1 := eigenvalues₀_conj_unitary
      (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)) hUCu hUAU
    have heq2 : hUAU.eigenvalues₀ =
        (isHermitian_bidiagGram (bidiagReduce m d X).1 (bidiagReduce m d X).2).eigenvalues₀ := by
      congr 1
    exact heq1.symm.trans heq2
  rw [stdRealMatrixMeasure_eq_matMeasure, hcomp,
    ← Measure.map_map heig_meas (measurable_bidiagReduce m d)]
  congr 1
  exact map_bidiagReduce_matMeasure (β := 1)
    (fun n U hU ↦ by rw [← stdRealVecMeasure_def]; exact map_mulVec_stdRealVecMeasure hU)
    (fun n ↦ by rw [← stdRealVecMeasure_def]; simpa using map_vecL2Norm_stdRealVecMeasure n) m d

end SpectralCongruence

end ProbabilityTheory

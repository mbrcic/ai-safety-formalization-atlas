module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.TridiagonalMoments
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Confluent Vandermonde Determinant and Spectral Moment Map

This module proves the confluent Vandermonde determinant and the Jacobian and injectivity of the
spectral moment map `(λ, q) ↦ (∑_j q_j λ_j^{k+1})_{k=0}^{2m}`:

* `ProbabilityTheory.bbpVandermondeP`, `ProbabilityTheory.confluentMat`,
  `ProbabilityTheory.det_confluentMat`: elementary unit-lower-triangular polynomial row reduction
  proving `det (confluentMat λ) = (bbpVandermondeP λ) ^ 4`.
* `ProbabilityTheory.unpackLam`, `ProbabilityTheory.unpackQ`, `ProbabilityTheory.qFull`,
  `ProbabilityTheory.lamQToMoments`, `ProbabilityTheory.hasFDerivAt_lamQToMoments`,
  `ProbabilityTheory.abs_det_lamQToMomentsJac`: Fréchet derivative of the spectral moment map with
  `|det| = (∏_j |q_j|) (bbpVandermondeP λ)^4`.
* `ProbabilityTheory.lamQDomain`, `ProbabilityTheory.injOn_lamQToMoments`: injectivity on the
  strictly ordered simplex domain via Lagrange interpolation.
-/

public section

noncomputable section

open scoped Matrix Polynomial
open Finset Function

namespace ProbabilityTheory

/-! ### Confluent Vandermonde determinant -/

section ConfluentVandermonde

/-- Standard Vandermonde product `∏_{i < j} (lam j - lam i)` matching `Matrix.det_vandermonde`. -/
def bbpVandermondeP {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lam j - lam i)

/-- Definitional expansion of `ProbabilityTheory.bbpVandermondeP`. -/
theorem vandermondeProd_def {n : ℕ} (lam : Fin n → ℝ) :
    bbpVandermondeP lam = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lam j - lam i) := (rfl)

/-- `bbpVandermondeP` equals the determinant of `Matrix.vandermonde`. -/
theorem vandermondeProd_eq_det {n : ℕ} (lam : Fin n → ℝ) :
    bbpVandermondeP lam = (Matrix.vandermonde lam).det :=
  (Matrix.det_vandermonde lam).symm

/-- `bbpVandermondeP` is strictly positive on strictly increasing tuples. -/
theorem vandermondeProd_pos_of_strictMono {n : ℕ} {lam : Fin n → ℝ} (h : StrictMono lam) :
    0 < bbpVandermondeP lam :=
  Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ hj ↦ sub_pos.mpr (h (Finset.mem_Ioi.mp hj))

/-- The `(2 * n) × (2 * n)` paired confluent Vandermonde matrix with columns
`(λ_j^r, r * λ_j^{r-1})` for `j = 0, ..., n - 1` and rows `r = 0, ..., 2n - 1`. -/
def confluentMat {n : ℕ} (lam : Fin n → ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun r c ↦
    if c.val % 2 = 0 then (lam ⟨c.val / 2, by omega⟩) ^ r.val
    else if r.val = 0 then 0
    else (r.val : ℝ) * (lam ⟨c.val / 2, by omega⟩) ^ (r.val - 1)

private lemma poly_eval_eq_sum_confluent_even {n : ℕ} (lam : Fin n → ℝ) (P : ℝ[X])
    (hdeg : P.natDegree < 2 * n) (j : Fin n) :
    ∑ r : Fin (2 * n), P.coeff r.val * confluentMat lam r ⟨2 * j.val, by omega⟩ =
      P.eval (lam j) := by
  rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [confluentMat]

private lemma poly_deriv_eval_eq_sum_confluent_odd {n : ℕ} (lam : Fin n → ℝ) (P : ℝ[X])
    (hdeg : P.natDegree < 2 * n) (j : Fin n) :
    ∑ r : Fin (2 * n), P.coeff r.val * confluentMat lam r ⟨2 * j.val + 1, by omega⟩ =
      (Polynomial.derivative P).eval (lam j) := by
  have hd : (Polynomial.derivative P).natDegree < 2 * n :=
    lt_of_le_of_lt ((Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)) hdeg
  have hLHS : ∑ r : Fin (2 * n), P.coeff r.val * confluentMat lam r ⟨2 * j.val + 1, by omega⟩ =
      ∑ r ∈ Finset.range (2 * n),
        P.coeff r * (if r = 0 then 0 else (r : ℝ) * lam j ^ (r - 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
    simp [confluentMat, hdiv]
  rw [hLHS, Polynomial.eval_eq_sum_range' hd]
  cases hn : 2 * n with
  | zero => omega
  | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [↓reduceIte, mul_zero, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      have hgt : P.natDegree < m + 1 := hn ▸ hdeg
      have hlast : (Polynomial.derivative P).coeff m * lam j ^ m = 0 := by
        rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]; simp
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coeff_derivative]
      push_cast
      ring

private lemma eval_prod_sq_zero {k : ℕ} (lam : Fin (k + 1) → ℝ) (j : Fin k) :
    (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i.castSucc)) ^ 2).eval (lam j.castSucc) =
      0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private lemma deriv_eval_prod_sq_zero {k : ℕ} (lam : Fin (k + 1) → ℝ) (j : Fin k) :
    (Polynomial.derivative
      (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i.castSucc)) ^ 2)).eval (lam j.castSucc) =
      0 := by
  rw [Polynomial.derivative_prod_finset,
    show Polynomial.eval (lam j.castSucc) = (Polynomial.evalRingHom (lam j.castSucc)) from rfl,
    map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  change Polynomial.eval (lam j.castSucc) _ = 0
  rw [Polynomial.eval_mul, Polynomial.eval_prod]
  by_cases hij : i = j
  · subst hij
    simp [Polynomial.derivative_pow]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) (by simp),
      zero_mul]

private lemma vandermondeProd_succ {k : ℕ} (lam : Fin (k + 1) → ℝ) :
    bbpVandermondeP lam =
      bbpVandermondeP (fun i : Fin k ↦ lam i.castSucc) *
        ∏ i : Fin k, (lam (Fin.last k) - lam i.castSucc) := by
  simp only [bbpVandermondeP]
  rw [Fin.prod_univ_castSucc]
  have hlast : ∏ j ∈ Finset.Ioi (Fin.last k), (lam j - lam (Fin.last k)) = 1 := by
    have : Finset.Ioi (Fin.last k) = ∅ := by
      ext j; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
      exact Fin.le_last j
    rw [this, Finset.prod_empty]
  rw [hlast, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hIoi : Finset.Ioi i.castSucc =
      insert (Fin.last k) ((Finset.Ioi i).image Fin.castSucc) := by
    ext j
    simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_image]
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [Fin.castSucc_lt_last]
    · simp [Fin.castSucc_lt_castSucc_iff]
  rw [hIoi, Finset.prod_insert (by simp),
    Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective k h), mul_comm]

/-- Elementary confluent Vandermonde determinant:
`det (confluentMat lam) = (bbpVandermondeP lam) ^ 4`. -/
theorem det_confluentMat : ∀ {n : ℕ} (lam : Fin n → ℝ),
    (confluentMat lam).det = (bbpVandermondeP lam) ^ 4
  | 0, _ => by simp [bbpVandermondeP]
  | k + 1, lam => by
      let Q : ℝ[X] := ∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i.castSucc)) ^ 2
      let R : ℝ[X] := (Polynomial.X - Polynomial.C (lam (Fin.last k))) * Q
      have hQmonic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦
        (Polynomial.monic_X_sub_C _).pow 2
      have hRmonic : R.Monic := (Polynomial.monic_X_sub_C _).mul hQmonic
      have hQdeg : Q.natDegree = 2 * k := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C _).pow 2]
        simp [Polynomial.natDegree_pow, mul_comm]
      have hRdeg : R.natDegree = 2 * k + 1 := by
        rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hQmonic.ne_zero,
          Polynomial.natDegree_X_sub_C, hQdeg, add_comm]
      let L : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ := Matrix.of fun r s ↦
        if r.val < 2 * k then if r = s then 1 else 0
        else if r.val = 2 * k then Q.coeff s.val
        else R.coeff s.val
      have hLlow : L.IsLowerTriangular := by
        intro r s hlt
        have hlt' : r.val < s.val := hlt
        have hne : r ≠ s := fun h ↦ by subst h; omega
        simp only [L, Matrix.of_apply, hne, ↓reduceIte]
        split_ifs with h1 h2
        · rfl
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hLdet : L.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular _ hLlow]
        refine Finset.prod_eq_one fun r _ ↦ ?_
        simp only [L, Matrix.of_apply]
        split_ifs with h1 h2
        · simp
        · rw [h2, ← hQdeg]; exact hQmonic.leadingCoeff
        · have hr : r.val = 2 * k + 1 := by omega
          rw [hr, ← hRdeg]; exact hRmonic.leadingCoeff
      set M := L * confluentMat lam
      have hMdet : (confluentMat lam).det = M.det := by
        rw [Matrix.det_mul, hLdet, one_mul]
      rw [hMdet]
      let e : Fin (2 * k) ⊕ Fin 2 ≃ Fin (2 * (k + 1)) :=
        (finSumFinEquiv (m := 2 * k) (n := 2)).trans (finCongr (by omega))
      have he_inl : ∀ r : Fin (2 * k), (e (Sum.inl r)).val = r.val := fun r ↦ by
        simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
          finSumFinEquiv_apply_left, Fin.val_castAdd]
      have he_inr : ∀ r : Fin 2, (e (Sum.inr r)).val = 2 * k + r.val := fun r ↦ by
        simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
          finSumFinEquiv_apply_right, Fin.val_natAdd]
      rw [← Matrix.det_submatrix_equiv_self e M]
      have hblock : M.submatrix e e =
          Matrix.fromBlocks
            (confluentMat (fun i : Fin k ↦ lam i.castSucc))
            (Matrix.of fun r c ↦ M (e (Sum.inl r)) (e (Sum.inr c)))
            0
            (Matrix.of fun r c ↦ M (e (Sum.inr r)) (e (Sum.inr c))) := by
        ext a b
        cases a with
        | inl r =>
            cases b with
            | inl c =>
                simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, M, Matrix.mul_apply]
                have hr := he_inl r
                have hc := he_inl c
                have hlt : (e (Sum.inl r)).val < 2 * k := by rw [hr]; exact r.isLt
                rw [Finset.sum_eq_single (e (Sum.inl r))]
                · simp only [L, Matrix.of_apply, hlt, ↓reduceIte, one_mul]
                  simp only [confluentMat, Matrix.of_apply, hr, hc]
                  split_ifs with hmod h0
                  · rfl
                  · rfl
                  · rfl
                · intro s _ hs
                  simp only [L, Matrix.of_apply, hlt, ↓reduceIte, hs.symm, zero_mul]
                · intro h; exact absurd (Finset.mem_univ _) h
            | inr c => simp
        | inr r =>
            cases b with
            | inl c =>
                simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
                  M, Matrix.mul_apply]
                have hc := he_inl c
                set j : Fin k := ⟨c.val / 2, by omega⟩
                fin_cases r
                · have hr : (e (Sum.inr 0)).val = 2 * k := by simpa using he_inr 0
                  have hrow : ∀ s : Fin (2 * (k + 1)), L (e (Sum.inr 0)) s = Q.coeff s.val :=
                    fun s ↦ by simp [L, hr]
                  change ∑ s, L (e (Sum.inr 0)) s * confluentMat lam s (e (Sum.inl c)) = 0
                  simp_rw [hrow]
                  by_cases hmod : c.val % 2 = 0
                  · have hceq : e (Sum.inl c) = ⟨2 * j.castSucc.val, by omega⟩ :=
                      Fin.ext (by simp [hc, j]; omega)
                    rw [hceq, poly_eval_eq_sum_confluent_even lam Q (by omega) j.castSucc]
                    exact eval_prod_sq_zero lam j
                  · have hceq : e (Sum.inl c) = ⟨2 * j.castSucc.val + 1, by omega⟩ :=
                      Fin.ext (by simp [hc, j]; omega)
                    rw [hceq, poly_deriv_eval_eq_sum_confluent_odd lam Q (by omega) j.castSucc]
                    exact deriv_eval_prod_sq_zero lam j
                · have hr : (e (Sum.inr 1)).val = 2 * k + 1 := by simpa using he_inr 1
                  have hrow : ∀ s : Fin (2 * (k + 1)), L (e (Sum.inr 1)) s = R.coeff s.val :=
                    fun s ↦ by simp [L, hr]
                  change ∑ s, L (e (Sum.inr 1)) s * confluentMat lam s (e (Sum.inl c)) = 0
                  simp_rw [hrow]
                  by_cases hmod : c.val % 2 = 0
                  · have hceq : e (Sum.inl c) = ⟨2 * j.castSucc.val, by omega⟩ :=
                      Fin.ext (by simp [hc, j]; omega)
                    rw [hceq, poly_eval_eq_sum_confluent_even lam R (by omega) j.castSucc]
                    simp [R, Q, eval_prod_sq_zero lam j]
                  · have hceq : e (Sum.inl c) = ⟨2 * j.castSucc.val + 1, by omega⟩ :=
                      Fin.ext (by simp [hc, j]; omega)
                    rw [hceq, poly_deriv_eval_eq_sum_confluent_odd lam R (by omega) j.castSucc]
                    simp [R, Q, Polynomial.derivative_mul, eval_prod_sq_zero lam j,
                      deriv_eval_prod_sq_zero lam j]
            | inr c => simp
      rw [hblock, Matrix.det_fromBlocks_zero₂₁, det_confluentMat (fun i : Fin k ↦ lam i.castSucc)]
      set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r c ↦ M (e (Sum.inr r)) (e (Sum.inr c))
      have hB00 : B 0 0 = ∏ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 := by
        simp only [B, Matrix.of_apply, M, Matrix.mul_apply]
        have hr : (e (Sum.inr 0)).val = 2 * k := by simpa using he_inr 0
        have hc : e (Sum.inr 0) = ⟨2 * (Fin.last k).val, by omega⟩ := Fin.ext (by simp [hr])
        have hrow : ∀ s, L (e (Sum.inr 0)) s = Q.coeff s.val := fun s ↦ by simp [L, hr]
        simp_rw [hrow]
        rw [hc, poly_eval_eq_sum_confluent_even lam Q (by omega) (Fin.last k)]
        simp [Q, Polynomial.eval_prod]
      have hB10 : B 1 0 = 0 := by
        simp only [B, Matrix.of_apply, M, Matrix.mul_apply]
        have hr : (e (Sum.inr 1)).val = 2 * k + 1 := by simpa using he_inr 1
        have hc : e (Sum.inr 0) = ⟨2 * (Fin.last k).val, by omega⟩ :=
          Fin.ext (by simpa using he_inr 0)
        have hrow : ∀ s, L (e (Sum.inr 1)) s = R.coeff s.val := fun s ↦ by simp [L, hr]
        simp_rw [hrow]
        rw [hc, poly_eval_eq_sum_confluent_even lam R (by omega) (Fin.last k)]
        simp [R]
      have hB11 : B 1 1 = ∏ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 := by
        simp only [B, Matrix.of_apply, M, Matrix.mul_apply]
        have hr : (e (Sum.inr 1)).val = 2 * k + 1 := by simpa using he_inr 1
        have hc : e (Sum.inr 1) = ⟨2 * (Fin.last k).val + 1, by omega⟩ := Fin.ext (by simp [hr])
        have hrow : ∀ s, L (e (Sum.inr 1)) s = R.coeff s.val := fun s ↦ by simp [L, hr]
        simp_rw [hrow]
        rw [hc, poly_deriv_eval_eq_sum_confluent_odd lam R (by omega) (Fin.last k)]
        simp [R, Polynomial.derivative_mul, Q, Polynomial.eval_prod]
      have hBdet : B.det = (∏ i : Fin k, (lam (Fin.last k) - lam i.castSucc)) ^ 4 := by
        rw [Matrix.det_fin_two, hB00, hB10, hB11, mul_zero, sub_zero, ← Finset.prod_mul_distrib,
          ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ ↦ by ring
      rw [hBdet, vandermondeProd_succ, mul_pow]

end ConfluentVandermonde

/-! ### Spectral moment map `(λ, q) ↦ (∑_j q_j λ_j^k)` -/

section SpectralMomentMap

/-- Extract the `m + 1` eigenvalue coordinates `λ_0, ..., λ_m` from `v : Fin (2 * m + 1) → ℝ`. -/
def unpackLam {m : ℕ} (v : Fin (2 * m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  fun j ↦ v ⟨j.val, by omega⟩

/-- Definitional expansion of `ProbabilityTheory.unpackLam`. -/
theorem unpackLam_def {m : ℕ} (v : Fin (2 * m + 1) → ℝ) (j : Fin (m + 1)) :
    unpackLam v j = v ⟨j.val, by omega⟩ := (rfl)

/-- Extract the `m` free weight coordinates `q_0, ..., q_{m-1}` from `v : Fin (2 * m + 1) → ℝ`. -/
def unpackQ {m : ℕ} (v : Fin (2 * m + 1) → ℝ) : Fin m → ℝ :=
  fun j ↦ v ⟨m + 1 + j.val, by omega⟩

/-- Definitional expansion of `ProbabilityTheory.unpackQ`. -/
theorem unpackQ_def {m : ℕ} (v : Fin (2 * m + 1) → ℝ) (j : Fin m) :
    unpackQ v j = v ⟨m + 1 + j.val, by omega⟩ := (rfl)

/-- Full probability weight vector `(q_0, ..., q_{m-1}, 1 - ∑ q_j)` on `Fin (m + 1)`. -/
def qFull {m : ℕ} (v : Fin (2 * m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.lastCases (1 - ∑ i : Fin m, unpackQ v i) (unpackQ v)

/-- `qFull` at `i.castSucc` equals `unpackQ v i`. -/
@[simp]
theorem qFull_castSucc {m : ℕ} (v : Fin (2 * m + 1) → ℝ) (i : Fin m) :
    qFull v i.castSucc = unpackQ v i := by
  simp [qFull]

/-- `qFull` at `Fin.last m` equals `1 - ∑ i, unpackQ v i`. -/
@[simp]
theorem qFull_last {m : ℕ} (v : Fin (2 * m + 1) → ℝ) :
    qFull v (Fin.last m) = 1 - ∑ i : Fin m, unpackQ v i := by
  simp [qFull]

/-- The weights `qFull v` sum to `1`. -/
theorem sum_qFull {m : ℕ} (v : Fin (2 * m + 1) → ℝ) :
    ∑ j : Fin (m + 1), qFull v j = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp [qFull]

/-- Spectral moment map `(λ, q) ↦ (∑_j q_j λ_j^{k+1})_{k=0}^{2m}` on `Fin (2 * m + 1) → ℝ`. -/
def lamQToMoments {m : ℕ} (v : Fin (2 * m + 1) → ℝ) : Fin (2 * m + 1) → ℝ :=
  fun k ↦ ∑ j : Fin (m + 1), qFull v j * (unpackLam v j) ^ (k.val + 1)

/-- Definitional expansion of `ProbabilityTheory.lamQToMoments`. -/
theorem lamQToMoments_def {m : ℕ} (v : Fin (2 * m + 1) → ℝ) (k : Fin (2 * m + 1)) :
    lamQToMoments v k = ∑ j : Fin (m + 1), qFull v j * (unpackLam v j) ^ (k.val + 1) := (rfl)

/-- Explicit Jacobian matrix of `lamQToMoments` at `v`. -/
def lamQToMomentsJac {m : ℕ} (v : Fin (2 * m + 1) → ℝ) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
  Matrix.of fun k c ↦
    if h : c.val < m + 1 then
      ((k.val + 1 : ℕ) : ℝ) * qFull v ⟨c.val, h⟩ * (unpackLam v ⟨c.val, h⟩) ^ k.val
    else
      (unpackLam v (⟨c.val - (m + 1), by omega⟩ : Fin m).castSucc) ^ (k.val + 1) -
        (unpackLam v (Fin.last m)) ^ (k.val + 1)

private lemma hasFDerivAt_proj_pow {n : ℕ} (k : Fin n) (v : Fin n → ℝ) :
    ∀ p : ℕ, HasFDerivAt (fun w : Fin n → ℝ ↦ w k ^ (p + 1))
      ((((p + 1 : ℕ) : ℝ) * v k ^ p) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k) v
  | 0 => by simpa using hasFDerivAt_apply (𝕜 := ℝ) k v
  | p + 1 => by
      have hpow : (fun w : Fin n → ℝ ↦ w k ^ (p + 2)) = fun w ↦ w k ^ (p + 1) * w k :=
        funext fun w ↦ pow_succ _ _
      rw [hpow]
      have h1 := hasFDerivAt_proj_pow k v p
      have h2 := hasFDerivAt_apply (𝕜 := ℝ) k v
      refine (h1.fun_mul h2).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      push_cast
      ring

/-- `lamQToMoments` has Fréchet derivative `lamQToMomentsJac v` everywhere. -/
theorem hasFDerivAt_lamQToMoments {m : ℕ} (v : Fin (2 * m + 1) → ℝ) :
    HasFDerivAt (lamQToMoments (m := m))
      (Matrix.toLin' (lamQToMomentsJac v)).toContinuousLinearMap v := by
  refine hasFDerivAt_of_coord (lamQToMomentsJac v) fun k ↦ ?_
  have hcoord : (fun w ↦ lamQToMoments w k) = fun w ↦
      (∑ i : Fin m, w ⟨m + 1 + i.val, by omega⟩ * w ⟨i.val, by omega⟩ ^ (k.val + 1)) +
      (1 - ∑ i : Fin m, w ⟨m + 1 + i.val, by omega⟩) * w ⟨m, by omega⟩ ^ (k.val + 1) := by
    funext w
    simp only [lamQToMoments, Fin.sum_univ_castSucc, qFull_castSucc, qFull_last, unpackQ, unpackLam,
      Fin.val_castSucc, Fin.val_last]
  rw [hcoord]
  have h1 : HasFDerivAt
      (fun w : Fin (2 * m + 1) → ℝ ↦
        ∑ i : Fin m, w ⟨m + 1 + i.val, by omega⟩ * w ⟨i.val, by omega⟩ ^ (k.val + 1))
      (∑ i : Fin m,
        (v ⟨m + 1 + i.val, by omega⟩ •
          (((k.val + 1 : ℕ) : ℝ) * v ⟨i.val, by omega⟩ ^ k.val) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨i.val, by omega⟩ +
        (v ⟨i.val, by omega⟩ ^ (k.val + 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨m + 1 + i.val, by omega⟩)) v := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hpow := hasFDerivAt_proj_pow (⟨i.val, by omega⟩ : Fin (2 * m + 1)) v k.val
    exact (hasFDerivAt_apply (𝕜 := ℝ) (⟨m + 1 + i.val, by omega⟩ : Fin (2 * m + 1)) v).fun_mul hpow
  have hsumQ : HasFDerivAt
      (fun w : Fin (2 * m + 1) → ℝ ↦ 1 - ∑ i : Fin m, w ⟨m + 1 + i.val, by omega⟩)
      (-(∑ i : Fin m,
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨m + 1 + i.val, by omega⟩)) v := by
    simpa using (hasFDerivAt_const (1 : ℝ) v).fun_sub
      (HasFDerivAt.fun_sum fun (i : Fin m) _ ↦
        hasFDerivAt_apply (𝕜 := ℝ) (⟨m + 1 + i.val, by omega⟩ : Fin (2 * m + 1)) v)
  have h2 : HasFDerivAt
      (fun w : Fin (2 * m + 1) → ℝ ↦
        (1 - ∑ i : Fin m, w ⟨m + 1 + i.val, by omega⟩) * w ⟨m, by omega⟩ ^ (k.val + 1))
      ((1 - ∑ i : Fin m, v ⟨m + 1 + i.val, by omega⟩) •
          (((k.val + 1 : ℕ) : ℝ) * v ⟨m, by omega⟩ ^ k.val) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨m, by omega⟩ +
        (v ⟨m, by omega⟩ ^ (k.val + 1)) •
          (-(∑ i : Fin m,
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨m + 1 + i.val, by omega⟩))) v :=
    hsumQ.fun_mul (hasFDerivAt_proj_pow (⟨m, by omega⟩ : Fin (2 * m + 1)) v k.val)
  have hsumEq : ∑ j : Fin (2 * m + 1), lamQToMomentsJac v k j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * m + 1) ↦ ℝ) j =
      (∑ i : Fin m,
        (v ⟨m + 1 + i.val, by omega⟩ •
          (((k.val + 1 : ℕ) : ℝ) * v ⟨i.val, by omega⟩ ^ k.val) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨i.val, by omega⟩ +
        (v ⟨i.val, by omega⟩ ^ (k.val + 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨m + 1 + i.val, by omega⟩)) +
      ((1 - ∑ i : Fin m, v ⟨m + 1 + i.val, by omega⟩) •
          (((k.val + 1 : ℕ) : ℝ) * v ⟨m, by omega⟩ ^ k.val) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨m, by omega⟩ +
        (v ⟨m, by omega⟩ ^ (k.val + 1)) •
          (-(∑ i : Fin m,
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨m + 1 + i.val, by omega⟩))) := by
    ext w
    simp only [add_apply, _root_.sum_apply, smul_apply, neg_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    let e : Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1) :=
      (finSumFinEquiv (m := m + 1) (n := m)).trans (finCongr (by omega))
    have he_inl : ∀ j : Fin (m + 1), (e (Sum.inl j)).val = j.val := fun j ↦ by
      simp [e, finSumFinEquiv_apply_left]
    have he_inr : ∀ i : Fin m, (e (Sum.inr i)).val = m + 1 + i.val := fun i ↦ by
      simp [e]
    rw [← Fintype.sum_equiv e (fun s ↦ lamQToMomentsJac v k (e s) * w (e s))
      (fun c ↦ lamQToMomentsJac v k c * w c) (fun _ ↦ rfl), Fintype.sum_sum_type]
    have hleft : ∑ j : Fin (m + 1), lamQToMomentsJac v k (e (Sum.inl j)) * w (e (Sum.inl j)) =
        (∑ i : Fin m, v ⟨m + 1 + i.val, by omega⟩ *
            (((k.val + 1 : ℕ) : ℝ) * v ⟨i.val, by omega⟩ ^ k.val * w ⟨i.val, by omega⟩)) +
          (1 - ∑ i : Fin m, v ⟨m + 1 + i.val, by omega⟩) *
            (((k.val + 1 : ℕ) : ℝ) * v ⟨m, by omega⟩ ^ k.val * w ⟨m, by omega⟩) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hlt : (e (Sum.inl i.castSucc)).val < m + 1 := by rw [he_inl]; exact i.castSucc.isLt
        have hval : e (Sum.inl i.castSucc) = ⟨i.val, by omega⟩ := Fin.ext (by simp [he_inl])
        simp only [lamQToMomentsJac, Matrix.of_apply, hlt, ↓reduceDIte]
        rw [show (⟨(e (Sum.inl i.castSucc)).val, hlt⟩ : Fin (m + 1)) = i.castSucc from
          Fin.ext (by simp [he_inl]), hval, qFull_castSucc]
        simp only [unpackQ, unpackLam, Fin.val_castSucc]; ring
      · have hlt : (e (Sum.inl (Fin.last m))).val < m + 1 := by rw [he_inl]; simp
        have hval : e (Sum.inl (Fin.last m)) = ⟨m, by omega⟩ := Fin.ext (by simp [he_inl])
        simp only [lamQToMomentsJac, Matrix.of_apply, hlt, ↓reduceDIte]
        rw [show (⟨(e (Sum.inl (Fin.last m))).val, hlt⟩ : Fin (m + 1)) = Fin.last m from
          Fin.ext (by simp [he_inl]), hval, qFull_last]
        simp only [unpackQ, unpackLam, Fin.val_last]; ring
    have hright : ∑ i : Fin m, lamQToMomentsJac v k (e (Sum.inr i)) * w (e (Sum.inr i)) =
        (∑ i : Fin m, v ⟨i.val, by omega⟩ ^ (k.val + 1) * w ⟨m + 1 + i.val, by omega⟩) +
          v ⟨m, by omega⟩ ^ (k.val + 1) * -(∑ i : Fin m, w ⟨m + 1 + i.val, by omega⟩) := by
      rw [mul_neg, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hval : e (Sum.inr i) = ⟨m + 1 + i.val, by omega⟩ := Fin.ext (by simp [he_inr])
      have hnotlt : ¬ m + 1 + i.val < m + 1 := by omega
      rw [hval]
      simp only [lamQToMomentsJac, Matrix.of_apply, hnotlt, ↓reduceDIte,
        Nat.add_sub_cancel_left, unpackLam, Fin.val_castSucc, Fin.val_last]
      ring
    rw [hleft, hright, Finset.sum_add_distrib]
    ring
  rw [hsumEq]
  exact h1.fun_add h2

/-- Exact absolute determinant of the spectral moment Jacobian:
`|det (lamQToMomentsJac v)| = (∏ j, |qFull v j|) * (bbpVandermondeP (unpackLam v)) ^ 4`. -/
theorem abs_det_lamQToMomentsJac {m : ℕ} (v : Fin (2 * m + 1) → ℝ) :
    |(lamQToMomentsJac v).det| =
      (∏ j : Fin (m + 1), |qFull v j|) * (bbpVandermondeP (unpackLam v)) ^ 4 := by
  let lam := unpackLam v
  let A_sub : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ := Matrix.of fun k c ↦
    if h : c.val < m + 1 then
      ((k.val + 1 : ℕ) : ℝ) * (lam ⟨c.val, h⟩) ^ k.val
    else
      (lam (⟨c.val - (m + 1), by omega⟩ : Fin m).castSucc) ^ (k.val + 1) -
        (lam (Fin.last m)) ^ (k.val + 1)
  let colScale : Fin (2 * m + 1) → ℝ := fun c ↦
    if h : c.val < m + 1 then qFull v ⟨c.val, h⟩ else 1
  have hscale : lamQToMomentsJac v = A_sub * Matrix.diagonal colScale := by
    ext k c
    simp only [lamQToMomentsJac, A_sub, colScale, Matrix.mul_diagonal, Matrix.of_apply, lam]
    split_ifs with h <;> ring
  have hdet_scale : (lamQToMomentsJac v).det = (∏ j : Fin (m + 1), qFull v j) * A_sub.det := by
    rw [hscale, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
    congr 1
    let e : Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1) :=
      (finSumFinEquiv (m := m + 1) (n := m)).trans (finCongr (by omega))
    have he_inl : ∀ i : Fin (m + 1), (e (Sum.inl i)).val = i.val := fun i ↦ by
      simp [e]
    have he_inr : ∀ j : Fin m, (e (Sum.inr j)).val = m + 1 + j.val := fun j ↦ by
      simp [e]
    rw [← Fintype.prod_equiv e (fun s ↦ colScale (e s)) colScale (fun _ ↦ rfl),
      Fintype.prod_sum_type]
    have h1 : ∏ i : Fin (m + 1), colScale (e (Sum.inl i)) = ∏ j : Fin (m + 1), qFull v j :=
      Finset.prod_congr rfl fun i _ ↦ by
        have hlt : (e (Sum.inl i)).val < m + 1 := by rw [he_inl]; exact i.isLt
        simp only [colScale, hlt, ↓reduceDIte]
        congr 1
    have h2 : ∏ j : Fin m, colScale (e (Sum.inr j)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by
        have hnotlt : ¬ (e (Sum.inr j)).val < m + 1 := by rw [he_inr]; omega
        simp only [colScale, hnotlt, ↓reduceDIte]
    rw [h1, h2, mul_one]
  let A : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ := Matrix.of fun r c ↦
    if hc0 : c.val = 0 then (lam (Fin.last m)) ^ r.val
    else if hr0 : r.val = 0 then 0
    else A_sub ⟨r.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩
  have hAdet : A.det = A_sub.det := by
    let e : Fin 1 ⊕ Fin (2 * m + 1) ≃ Fin (2 * m + 2) :=
      (finSumFinEquiv (m := 1) (n := 2 * m + 1)).trans (finCongr (by omega))
    have he_inl : (e (Sum.inl 0)).val = 0 := by simp [e]
    have he_inr : ∀ c : Fin (2 * m + 1), (e (Sum.inr c)).val = 1 + c.val := fun c ↦ by
      simp [e]; omega
    rw [← Matrix.det_submatrix_equiv_self e A]
    have hblk : A.submatrix e e =
        Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
          (Matrix.of fun r c ↦ A (e (Sum.inr r)) (e (Sum.inl c))) A_sub := by
      ext a b
      cases a with
      | inl r =>
          cases b with
          | inl c =>
              fin_cases r; fin_cases c
              change A (e (Sum.inl 0)) (e (Sum.inl 0)) = 1
              simp only [A, Matrix.of_apply, he_inl, ↓reduceDIte, pow_zero]
          | inr c =>
              fin_cases r
              change A (e (Sum.inl 0)) (e (Sum.inr c)) = 0
              have hc0 : (e (Sum.inr c)).val ≠ 0 := by rw [he_inr]; omega
              simp only [A, Matrix.of_apply, hc0, he_inl, ↓reduceDIte]
      | inr r =>
          cases b with
          | inl c => simp
          | inr c =>
              have hc0 : (e (Sum.inr c)).val ≠ 0 := by rw [he_inr]; omega
              have hr0 : (e (Sum.inr r)).val ≠ 0 := by rw [he_inr]; omega
              simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, A, Matrix.of_apply,
                hc0, hr0, ↓reduceDIte]
              congr 1 <;> exact Fin.ext (by simp [he_inr])
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  let B : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ := Matrix.of fun r c ↦
    if hc0 : c.val = 0 then (lam (Fin.last m)) ^ r.val
    else if hc1 : c.val < m + 2 then
      if r.val = 0 then 0 else (r.val : ℝ) * (lam ⟨c.val - 1, by omega⟩) ^ (r.val - 1)
    else (lam (⟨c.val - (m + 2), by omega⟩ : Fin m).castSucc) ^ r.val
  let U : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ := Matrix.of fun a c ↦
    if a = c then 1
    else if a.val = 0 ∧ m + 2 ≤ c.val then -1
    else 0
  have hUup : U.IsUpperTriangular := fun a c hlt ↦ by
    have hlt' : c.val < a.val := hlt
    have hne : a ≠ c := fun h ↦ by subst h; omega
    have ha0 : a ≠ 0 := by intro h; subst h; simp at hlt'
    simp [U, hne, ha0]
  have hUdet : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hUup]
    exact Finset.prod_eq_one fun a _ ↦ by simp [U]
  have hABU : A = B * U := by
    ext r c
    rw [Matrix.mul_apply]
    by_cases hc0 : c.val = 0
    · rw [Finset.sum_eq_single c]
      · simp only [A, B, U, Matrix.of_apply, hc0, ↓reduceDIte, ↓reduceIte, mul_one]
      · intro a _ ha
        have hlt : ¬ (m + 2 ≤ c.val) := by omega
        simp [U, ha, hlt]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hc1 : c.val < m + 2
      · rw [Finset.sum_eq_single c]
        · have h1 : c.val - 1 < m + 1 := by omega
          simp only [A, B, U, A_sub, Matrix.of_apply, hc0, hc1, h1, ↓reduceDIte, ↓reduceIte,
            mul_one]
          split_ifs with hr0
          · rfl
          · have hsub : r.val - 1 + 1 = r.val := by omega
            simp [hsub]
        · intro a _ ha
          have hlt : ¬ (m + 2 ≤ c.val) := by omega
          simp [U, ha, hlt]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hge : m + 2 ≤ c.val := by omega
        have hne0 : (0 : Fin (2 * m + 2)) ≠ c := fun h ↦ hc0 (congr_arg Fin.val h).symm
        rw [← Finset.sum_subset (s₁ := {0, c}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne0]
          have h1 : ¬ (c.val - 1 < m + 1) := by omega
          simp only [A, B, U, A_sub, Matrix.of_apply, hc0, hc1, h1, hge, Fin.val_zero,
            true_and, hne0, ↓reduceDIte, ↓reduceIte, mul_neg_one, mul_one]
          split_ifs with hr0
          · simp [hr0]
          · have hsub : r.val - 1 + 1 = r.val := by omega
            have hidx : c.val - 1 - (m + 1) = c.val - (m + 2) := by omega
            simp only [hsub, hidx]; ring
        · intro a _ ha
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
          simp [U, ha.1, ha.2]
  let σ : Fin (2 * m + 2) ≃ Fin (2 * (m + 1)) :=
    { toFun := fun c ↦
        if hc0 : c.val = 0 then ⟨2 * m, by omega⟩
        else if hc1 : c.val < m + 2 then ⟨2 * (c.val - 1) + 1, by omega⟩
        else ⟨2 * (c.val - (m + 2)), by omega⟩
      invFun := fun k ↦
        if hk : k.val % 2 = 0 then
          if hkm : k.val = 2 * m then ⟨0, by omega⟩ else ⟨m + 2 + k.val / 2, by omega⟩
        else ⟨k.val / 2 + 1, by omega⟩
      left_inv := fun c ↦ by
        by_cases hc0 : c.val = 0
        · simp only [hc0, ↓reduceDIte]
          have hm : (2 * m) % 2 = 0 := by omega
          simp only [hm, ↓reduceDIte]; exact Fin.ext hc0.symm
        · by_cases hc1 : c.val < m + 2
          · simp only [hc0, hc1, ↓reduceDIte]
            have hmod : ¬ ((2 * (c.val - 1) + 1) % 2 = 0) := by omega
            simp only [hmod, ↓reduceDIte]; exact Fin.ext (by simp; omega)
          · simp only [hc0, hc1, ↓reduceDIte]
            have hmod : (2 * (c.val - (m + 2))) % 2 = 0 := by omega
            have hne : ¬ (2 * (c.val - (m + 2)) = 2 * m) := by omega
            simp only [hmod, hne, ↓reduceDIte]; exact Fin.ext (by simp; omega)
      right_inv := fun k ↦ by
        by_cases hk : k.val % 2 = 0
        · by_cases hkm : k.val = 2 * m
          · simp only [hkm, ↓reduceDIte]; exact Fin.ext (by simp; omega)
          · simp only [hk, hkm, ↓reduceDIte]
            have h0 : ¬ (m + 2 + k.val / 2 = 0) := by omega
            have h1 : ¬ (m + 2 + k.val / 2 < m + 2) := by omega
            simp only [h0, h1, ↓reduceDIte]; exact Fin.ext (by simp; omega)
        · simp only [hk, ↓reduceDIte]
          have h0 : ¬ (k.val / 2 + 1 = 0) := by omega
          have h1 : k.val / 2 + 1 < m + 2 := by omega
          simp only [h0, h1, ↓reduceDIte]; exact Fin.ext (by simp; omega) }
  let τ : Fin (2 * m + 2) ≃ Fin (2 * (m + 1)) := finCongr (by omega)
  have hBperm : B = (confluentMat lam).submatrix τ σ := by
    ext r c
    simp only [B, confluentMat, Matrix.submatrix_apply, Matrix.of_apply, τ, σ, Equiv.coe_fn_mk,
      finCongr_apply, Fin.val_cast]
    by_cases hc0 : c.val = 0
    · simp only [hc0, ↓reduceDIte]
      have hmod : (2 * m) % 2 = 0 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      simp only [hmod, ↓reduceIte]; congr 2; exact Fin.ext (by simp [hdiv])
    · by_cases hc1 : c.val < m + 2
      · simp only [hc0, hc1, ↓reduceDIte]
        have hmod : ¬ ((2 * (c.val - 1) + 1) % 2 = 0) := by omega
        have hdiv : (2 * (c.val - 1) + 1) / 2 = c.val - 1 := by omega
        simp only [hmod, ↓reduceIte]
        split_ifs with hr0
        · rfl
        · congr 3; exact Fin.ext (by simp [hdiv])
      · simp only [hc0, hc1, ↓reduceDIte]
        have hmod : (2 * (c.val - (m + 2))) % 2 = 0 := by omega
        have hdiv : (2 * (c.val - (m + 2))) / 2 = c.val - (m + 2) := by omega
        simp only [hmod, ↓reduceIte]; congr 2; exact Fin.ext (by simp [hdiv])
  have hBabs : |B.det| = |(confluentMat lam).det| := by
    let p : Equiv.Perm (Fin (2 * (m + 1))) := τ.symm.trans σ
    have hsub : B = ((confluentMat lam).submatrix id p).submatrix τ τ := by
      ext r c; simp [hBperm, p]
    rw [hsub, Matrix.det_submatrix_equiv_self τ, Matrix.det_permute', abs_mul,
      show |(Equiv.Perm.sign p : ℝ)| = 1 by
        rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h],
      one_mul]
  rw [hdet_scale, abs_mul, Finset.abs_prod, ← hAdet, hABU, Matrix.det_mul, hUdet, mul_one,
    hBabs, det_confluentMat, abs_of_nonneg (by positivity)]

/-- Open spectral-weight domain `{v | 0 < λ_0 < ... < λ_m ∧ ∀ j, 0 < qFull v j}`. -/
def lamQDomain (m : ℕ) : Set (Fin (2 * m + 1) → ℝ) :=
  {v | 0 < unpackLam v 0 ∧ StrictMono (unpackLam v) ∧ ∀ j : Fin (m + 1), 0 < qFull v j}

/-- Definitional characterization of `ProbabilityTheory.lamQDomain`. -/
theorem mem_lamQDomain {m : ℕ} {v : Fin (2 * m + 1) → ℝ} :
    v ∈ lamQDomain m ↔
      0 < unpackLam v 0 ∧ StrictMono (unpackLam v) ∧ ∀ j : Fin (m + 1), 0 < qFull v j := Iff.rfl

/-- `lamQToMoments` is injective on `lamQDomain m` via Lagrange interpolation. -/
theorem injOn_lamQToMoments (m : ℕ) :
    Set.InjOn (lamQToMoments (m := m)) (lamQDomain m) := by
  intro u hu v hv hEq
  have hmom0 : ∀ k : ℕ, k ≤ 2 * m + 1 →
      ∑ j : Fin (m + 1), qFull u j * (unpackLam u j) ^ k =
        ∑ j : Fin (m + 1), qFull v j * (unpackLam v j) ^ k := by
    intro k hk
    cases k with
    | zero => simp [sum_qFull]
    | succ k' => exact congr_fun hEq ⟨k', by omega⟩
  have hpoly : ∀ P : ℝ[X], P.natDegree ≤ 2 * m + 1 →
      ∑ j : Fin (m + 1), qFull u j * P.eval (unpackLam u j) =
        ∑ j : Fin (m + 1), qFull v j * P.eval (unpackLam v j) := by
    intro P hdeg
    have hlt : P.natDegree < 2 * m + 2 := by omega
    simp_rw [Polynomial.eval_eq_sum_range' hlt, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc ∑ j : Fin (m + 1), qFull u j * (P.coeff k * unpackLam u j ^ k)
        = P.coeff k * ∑ j : Fin (m + 1), qFull u j * unpackLam u j ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = P.coeff k * ∑ j : Fin (m + 1), qFull v j * unpackLam v j ^ k := by rw [hmom0 k hk']
      _ = ∑ j : Fin (m + 1), qFull v j * (P.coeff k * unpackLam v j ^ k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let S : Finset ℝ :=
    (Finset.univ.image (unpackLam u)) ∪ (Finset.univ.image (unpackLam v))
  have hScard : S.card ≤ 2 * m + 2 := by
    calc S.card ≤ (Finset.univ.image (unpackLam u)).card +
            (Finset.univ.image (unpackLam v)).card := Finset.card_union_le _ _
      _ ≤ (m + 1) + (m + 1) := by
          gcongr <;> exact (Finset.card_image_le).trans (by simp)
      _ = 2 * m + 2 := by omega
  have hpoint : ∀ a ∈ S,
      (∑ j ∈ Finset.univ.filter (fun j ↦ unpackLam u j = a), qFull u j) =
        ∑ j ∈ Finset.univ.filter (fun j ↦ unpackLam v j = a), qFull v j := by
    intro a ha
    let L : ℝ[X] := ∏ b ∈ S.erase a, (Polynomial.X - Polynomial.C b)
    have hLdeg : L.natDegree ≤ 2 * m + 1 := by
      have hcard : (S.erase a).card ≤ 2 * m + 1 := by
        rw [Finset.card_erase_of_mem ha]; omega
      calc L.natDegree ≤ ∑ b ∈ S.erase a, (Polynomial.X - Polynomial.C b).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ = (S.erase a).card := by simp
        _ ≤ 2 * m + 1 := hcard
    have hLa : L.eval a ≠ 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun b hb ↦ by
        simp [sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm]
    have hLeval_u : ∀ j : Fin (m + 1),
        qFull u j * L.eval (unpackLam u j) =
          if unpackLam u j = a then qFull u j * L.eval a else 0 := fun j ↦ by
      split_ifs with h
      · rw [h]
      · have hmem : unpackLam u j ∈ S.erase a :=
          Finset.mem_erase.mpr
            ⟨h, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
        rw [Polynomial.eval_prod, Finset.prod_eq_zero hmem (by simp), mul_zero]
    have hLeval_v : ∀ j : Fin (m + 1),
        qFull v j * L.eval (unpackLam v j) =
          if unpackLam v j = a then qFull v j * L.eval a else 0 := fun j ↦ by
      split_ifs with h
      · rw [h]
      · have hmem : unpackLam v j ∈ S.erase a :=
          Finset.mem_erase.mpr
            ⟨h, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
        rw [Polynomial.eval_prod, Finset.prod_eq_zero hmem (by simp), mul_zero]
    have heq := hpoly L hLdeg
    simp_rw [hLeval_u, hLeval_v, ← Finset.sum_filter, ← Finset.sum_mul] at heq
    exact mul_right_cancel₀ hLa heq
  have himg : Finset.univ.image (unpackLam u) = Finset.univ.image (unpackLam v) := by
    ext a
    constructor
    · intro ha
      have haS : a ∈ S := Finset.mem_union_left _ ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      have hpos : 0 < ∑ i ∈ Finset.univ.filter (fun i ↦ unpackLam u i = unpackLam u j),
          qFull u i :=
        Finset.sum_pos (fun i _ ↦ hu.2.2 i) ⟨j, by simp⟩
      rw [hpoint _ haS] at hpos
      have hne : (Finset.univ.filter (fun i ↦ unpackLam v i = unpackLam u j)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨i, hi⟩ := hne
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro ha
      have haS : a ∈ S := Finset.mem_union_right _ ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      have hpos : 0 < ∑ i ∈ Finset.univ.filter (fun i ↦ unpackLam v i = unpackLam v j),
          qFull v i :=
        Finset.sum_pos (fun i _ ↦ hv.2.2 i) ⟨j, by simp⟩
      rw [← hpoint _ haS] at hpos
      have hne : (Finset.univ.filter (fun i ↦ unpackLam u i = unpackLam v j)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨i, hi⟩ := hne
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have hlam : unpackLam u = unpackLam v := by
    have hperm : List.Perm (List.ofFn (unpackLam u)) (List.ofFn (unpackLam v)) := by
      rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hu.2.1.injective)
        (List.nodup_ofFn.mpr hv.2.1.injective)]
      intro x
      have hx := congr_arg (x ∈ ·) himg
      simp only [List.mem_ofFn]
      exact Eq.to_iff (by simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hx)
    have hsort : List.ofFn (unpackLam u) = List.ofFn (unpackLam v) :=
      hperm.eq_of_pairwise'
        (List.pairwise_ofFn.mpr (fun a b hab ↦ (hu.2.1 hab).le))
        (List.pairwise_ofFn.mpr (fun a b hab ↦ (hv.2.1 hab).le))
    exact List.ofFn_inj.mp hsort
  have hq : ∀ j : Fin (m + 1), qFull u j = qFull v j := fun j ↦ by
    have hp := hpoint (unpackLam u j)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have hfu : Finset.univ.filter (fun i ↦ unpackLam u i = unpackLam u j) = {j} := by
      ext i; simp [hu.2.1.injective.eq_iff]
    have hfv : Finset.univ.filter (fun i ↦ unpackLam v i = unpackLam u j) = {j} := by
      ext i; rw [← hlam]; simp [hu.2.1.injective.eq_iff]
    simpa [hfu, hfv] using hp
  funext k
  by_cases hk : k.val < m + 1
  · exact congr_fun hlam ⟨k.val, hk⟩
  · set i : Fin m := ⟨k.val - (m + 1), by omega⟩
    have hki : k = ⟨m + 1 + i.val, by omega⟩ := Fin.ext (by simp [i]; omega)
    rw [hki]
    simpa [qFull_castSucc, unpackQ] using hq i.castSucc

end SpectralMomentMap

end ProbabilityTheory

module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Analysis.Matrix.Order

/-!
# The permanent of a positive semidefinite matrix is a sum of squares

Appendix D.7.3 of Christiano, Neyman and Xu, *Formalizing the presumption of independence* (2022). If `A i j = ⟪v i, v j⟫`, then

  `n! · perm A = ∑ over r : {1, …, n} → coordinates of (∑ over σ of ∏ i, v (σ i) (r i)) ²`,

so the permanent is not negative. Here the vectors are the columns of a matrix `B` with any number of rows, over any commutative ring with a
conjugation, so that `A = Bᴴ B`; the square is `star p * p`. For real and complex matrices this gives `0 ≤ perm A` for every positive
semidefinite `A`.

**Scope.** Print states the identity for real vectors in `ℝⁿ`; here any number of coordinates, and a commutative star ring.
-/

namespace AISafetyAtlas.Learning.PermanentSquares

open Matrix Finset Equiv

variable {n m R : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The permanent of `Bᴴ B`, written with the permanents of the square matrices made of rows of `B`. -/
private theorem permanent_eq [CommSemiring R] [StarRing R] (B : Matrix m n R) :
    (Bᴴ * B).permanent = ∑ κ : n → m, star (B.submatrix κ id).permanent * ∏ i, B (κ i) i := by
  have row (κ : n → m) : ∑ σ : Perm n, ∏ i, star (B (κ i) (σ i)) = star (B.submatrix κ id).permanent := by
    rw [← permanent_transpose, permanent, star_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [star_prod]; rfl
  rw [permanent]
  simp only [mul_apply, conjTranspose_apply, Fintype.prod_sum]
  rw [sum_comm]
  refine sum_congr rfl fun κ _ => ?_
  rw [← row κ, sum_mul]
  exact sum_congr rfl fun σ _ => prod_mul_distrib

/-- **The permanent as a sum of squares** (Appendix D.7.3). For any matrix `B` with columns indexed by `n`, `n!` times the permanent of
`Bᴴ B` is the sum, over all ways `κ` to choose a row for each column, of `star p * p`, where `p` is the permanent of the rows `κ` of `B`. -/
public theorem factorial_smul_permanent [CommSemiring R] [StarRing R] (B : Matrix m n R) :
    (Fintype.card n).factorial • (Bᴴ * B).permanent = ∑ κ : n → m, star (B.submatrix κ id).permanent * (B.submatrix κ id).permanent := by
  -- relabelling the columns of `κ` by `τ` changes neither the sum nor the permanent of the rows `κ`
  have shift (τ : Perm n) : ∑ κ : n → m, star (B.submatrix κ id).permanent * ∏ i, B (κ i) i =
      ∑ κ : n → m, star (B.submatrix κ id).permanent * ∏ i, B (κ (τ i)) i := by
    refine Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl m)) _ _ fun κ => ?_
    have e : B.submatrix (Equiv.arrowCongr τ (Equiv.refl m) κ) id = (B.submatrix κ id).submatrix τ.symm id := by
      ext a b; simp [Equiv.arrowCongr_apply]
    rw [e, permanent_permute_cols]
    congr 1
    simp [Equiv.arrowCongr_apply]
  calc (Fintype.card n).factorial • (Bᴴ * B).permanent = ∑ _τ : Perm n, (Bᴴ * B).permanent := by
        rw [sum_const, card_univ, Fintype.card_perm]
    _ = ∑ τ : Perm n, ∑ κ : n → m, star (B.submatrix κ id).permanent * ∏ i, B (κ (τ i)) i :=
        sum_congr rfl fun τ _ => (permanent_eq B).trans (shift τ)
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun κ _ => ?_
        rw [← mul_sum]; rfl

open scoped ComplexOrder MatrixOrder in
/-- **The permanent of a positive semidefinite matrix is not negative**, for real and complex matrices. -/
public theorem permanent_nonneg {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.PosSemidef) : 0 ≤ A.permanent := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have s := factorial_smul_permanent B
  rw [star_eq_conjTranspose] at *
  have h0 : 0 ≤ (Fintype.card n).factorial • (Bᴴ * B).permanent := s ▸ sum_nonneg fun κ _ => star_mul_self_nonneg _
  rw [nsmul_eq_mul] at h0
  have f0 : (0 : 𝕜) < (Fintype.card n).factorial := by exact_mod_cast Nat.factorial_pos _
  have := mul_nonneg (inv_nonneg.2 f0.le) h0
  rwa [← mul_assoc, inv_mul_cancel₀ f0.ne', one_mul] at this

end AISafetyAtlas.Learning.PermanentSquares

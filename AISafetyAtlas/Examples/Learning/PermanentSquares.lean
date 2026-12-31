module

public import AISafetyAtlas.Learning.PermanentSquares

/-!
# A positive semidefinite matrix whose observed terms sum to a negative number

Appendix D.7.3 of Christiano, Neyman and Xu (2022): the permanent of a positive semidefinite matrix is not negative, but the sum of its terms
over a set `π` of permutations, `Ẽ(perm A, π) = ∑ σ ∈ π, ∏ i, A i (σ i)`, can be. The matrix is the Laplacian of a triangle, the Gram matrix of
the vectors `(1, -1, 0)`, `(0, 1, -1)`, `(-1, 0, 1)`; the set `π` is one cyclic shift.
-/

namespace AISafetyAtlas.Examples.Learning.PermanentSquares

open Matrix AISafetyAtlas.Learning.PermanentSquares

/-- Three vectors, as the columns of a matrix. -/
@[expose] public def triangleVectors : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, -1; -1, 1, 0; 0, -1, 1]

/-- Their Gram matrix, the Laplacian of a triangle. -/
@[expose] public def triangle : Matrix (Fin 3) (Fin 3) ℝ := !![2, -1, -1; -1, 2, -1; -1, -1, 2]

public theorem triangle_eq : triangle = triangleVectorsᴴ * triangleVectors := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [triangle, triangleVectors, mul_apply, Fin.sum_univ_three] <;> norm_num

/-- **The permanent is not negative, but one observed term is.** The triangle is positive semidefinite, so its permanent is not negative, and the
estimate from the one cyclic shift `σ` is `A₀₁ A₁₂ A₂₀ = -1`. -/
public theorem triangle_estimate : triangle.PosSemidef ∧ 0 ≤ triangle.permanent ∧ ∑ σ ∈ {finRotate 3}, ∏ i, triangle i (σ i) = -1 := by
  have h : triangle.PosSemidef := triangle_eq ▸ posSemidef_conjTranspose_mul_self triangleVectors
  refine ⟨h, permanent_nonneg h, ?_⟩
  simp [triangle, Fin.prod_univ_three]

/-- **The identity on the triangle.** `3!` times its permanent is the sum of the squared permanents of the `27` ways to pick rows of the vectors. -/
public theorem triangle_squares : (6 : ℝ) * triangle.permanent = ∑ κ : Fin 3 → Fin 3, (triangleVectors.submatrix κ id).permanent ^ 2 := by
  have := factorial_smul_permanent triangleVectors
  simp only [Fintype.card_fin, Nat.factorial, nsmul_eq_mul, star_trivial, ← triangle_eq] at this
  norm_num at this
  simpa [sq] using this

end AISafetyAtlas.Examples.Learning.PermanentSquares

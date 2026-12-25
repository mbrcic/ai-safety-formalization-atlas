module

public import AISafetyAtlas.SingularLearning.ChamberIntegral
public import AISafetyAtlas.SingularLearning.GramSpectrum
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# The eigenvalue law of the real Wishart ensemble: the statement

The one classical input that the residual-germ computation of the MAIS issue #3 candidate cites
rather than reproves. `EigenvalueLawStatement` states it at the test functions the derivation uses;
`eigenvalueLaw` in `EigenvalueLawProof.lean` proves it, and `lintegral_eigenvalues_gram` there is
the law for every measurable symmetric test function, as printed.

## What the candidate cites

Proposition 8.11 (p. 36) of the candidate reads, for a real `k × d` matrix `X` with `k ≤ d`:

> There is a constant `Z = Z(k,d) ∈ (0,∞)` such that for every Borel
> `g : [0,∞)^k → [0,∞]` invariant under permutations of its arguments,
> `∫_{ℝ^{k×d}} e^{-‖X‖²_F} g(s(X)) dX = Z ∫_{(0,∞)^k} g(s) ∏ᵢ sᵢ^α ∏_{i<j} |sᵢ − sⱼ| e^{−∑ sᵢ} ds`,
> where `α = (d − k − 1)/2` and `s(X)` are the eigenvalues of the Gram matrix.

Its proof names two citations and nothing else: the real Wishart density
(Muirhead, *Aspects of Multivariate Statistical Theory*, Theorem 3.2.1; Wishart 1928) and
the eigenvalue Jacobian of a symmetric matrix (Muirhead Theorem 3.2.17).

## Why this shape

`EigenvalueLawStatement` is the identity **at the test functions the derivation consumes**,
namely `g(s) = ∏ᵢ (1 + T sᵢ)^{-ρ}` for `T ≥ 0` and `ρ ≥ 0`. Three reasons:

1. **It is what Proposition 8.13 uses.** That proposition is Proposition 8.9 (proved, as
   `integral_exp_neg_frobenius_mul`) composed with Lemma 8.10 (proved, as
   `det_one_add_smul_gram_comm`) and then Proposition 8.11 at exactly this `g`.
2. **The eigenvalue map never has to be defined.** `∏ᵢ (1 + T sᵢ(X))^{-ρ}` is
   `det(1 + T·X Xᵀ)^{-ρ}`, and the determinant is available without choosing which of `X Xᵀ`
   and `Xᵀ X` carries the spectrum, and without a `Fin (min h n)`-indexed eigenvalue vector.
   `det_one_add_smul_eq_prod_eigenvalues` below records that the two really are the same
   quantity, so nothing is hidden by the choice.
3. **It cannot be tailored.** `Z` is quantified *before* `T` and `ρ`: one constant serves the
   whole two-parameter family. A single normalisation cannot be chosen to make an arbitrary
   family of identities true, and `eigenvalueLaw_ratio` is a consequence without `Z`.

The right-hand side is `chamberJFull`, Definition 8.12's `J(T)`, so every ingredient print names
is visible in the statement: the Vandermonde factor `chamberAbsVandermonde`, the weight
`∏ sᵢ^α`, the exponential `e^{−∑ sᵢ}`, and the resolvent `∏ (1 + T sᵢ)^{-ρ}`. The domain is the
**full orthant** `(0,∞)^k`, not the ordered chamber; `chamberJFull_eq_factorial_mul_chamberI`
(Lemma 8.15) is the bridge to the chamber, and is proved.

The exponent `α = (d − k − 1)/2` is formed in `ℝ`. Writing it with `ℕ`-subtraction would give
`0` at `d = k` instead of `-1/2`, which is a different — and false — statement.
-/

namespace AISafetyAtlas.SingularLearning

open MeasureTheory Matrix

/-! ## The determinant is the eigenvalue product

Not needed to *state* the law — but needed to know that stating it through `det` hides
nothing. -/

private theorem det_one_add_smul_conj {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : U * star U = 1) (μ : Fin k → ℝ) (T : ℝ) :
    (1 + T • (U * Matrix.diagonal μ * star U)).det = ∏ i, (1 + T * μ i) := by
  classical
  have hkey : (1 : Matrix (Fin k) (Fin k) ℝ) + T • (U * Matrix.diagonal μ * star U)
      = U * (1 + T • Matrix.diagonal μ) * star U := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, Matrix.mul_smul, Matrix.smul_mul]
  have hdiag : (1 : Matrix (Fin k) (Fin k) ℝ) + T • Matrix.diagonal μ
      = Matrix.diagonal (fun i => 1 + T * μ i) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  have hdet : U.det * (star U).det = 1 := by
    rw [← Matrix.det_mul, hU, Matrix.det_one]
  rw [hkey, hdiag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hring : U.det * (∏ i, (1 + T * μ i)) * (star U).det
      = U.det * (star U).det * ∏ i, (1 + T * μ i) := by ring
  rw [hring, hdet, one_mul]

/-- **`det (1 + T·A) = ∏ (1 + T μᵢ)`** for Hermitian `A`. This is why writing the law's
test function as a determinant rather than as a product over eigenvalues loses nothing: the two
are literally the same number. -/
public theorem det_one_add_smul_eq_prod_eigenvalues {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsHermitian) (T : ℝ) :
    (1 + T • A).det = ∏ i, (1 + T * hA.eigenvalues i) := by
  classical
  have hU : (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
      * star (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) = 1 :=
    hA.eigenvectorUnitary.2.2
  have hspec : A = (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
      * Matrix.diagonal hA.eigenvalues
      * star (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [Function.comp_def] using h
  rw [show (1 + T • A) = 1 + T • ((hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
      * Matrix.diagonal hA.eigenvalues
      * star (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)) from by rw [← hspec]]
  exact det_one_add_smul_conj hU _ T

/-- The Gram matrix `X Xᵀ` of a real matrix is Hermitian, so its eigenvalues exist and
`det_one_add_smul_eq_prod_eigenvalues` applies to it. -/
public theorem isHermitian_gram {k d : ℕ} (X : Matrix (Fin k) (Fin d) ℝ) :
    (X * Xᵀ).IsHermitian := (posSemidef_mul_transpose X).1

/-! ## The statement -/

/-- The real-Wishart density together with the eigenvalue Jacobian, at the
test functions the candidate's derivation consumes.

For every wide shape `k ≤ d` there is a single positive constant `Z(k, d)` such that, for every
`ρ ≥ 0` and every `T ≥ 0`,

    ∫_{ℝ^{k×d}} e^{-‖X‖²_F} det(1 + T·X Xᵀ)^{-ρ} dX = Z · J(T) ,

where `J(T) = chamberJFull k T ((d − k − 1)/2) ρ` is Definition 8.12's integral over the full
positive orthant.

`Z` is quantified before `T` and `ρ`: one normalisation for the whole family. The
candidate cites it to Muirhead Theorems 3.2.1 and 3.2.17. Proved as
`eigenvalueLaw`. -/
@[expose] public noncomputable def EigenvalueLawStatement : Prop :=
  ∀ k d : ℕ, 0 < k → k ≤ d →
    ∃ Z : ℝ, 0 < Z ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ∀ T : ℝ, 0 ≤ T →
        ∫ X : Fin k → Fin d → ℝ,
            Real.exp (-∑ i, ∑ j, X i j ^ 2)
              * (1 + T • (Matrix.of X * (Matrix.of X)ᵀ)).det ^ (-ρ)
          = Z * chamberJFull k T (((d : ℝ) - k - 1) / 2) ρ

/-- The statement with every quantifier written out, for the statement lock: the frozen surface
is `∀ k d, 0 < k → k ≤ d → ∃ Z, 0 < Z ∧ ∀ ρ ≥ 0, ∀ T ≥ 0, …`, with the exponent
`(d − k − 1)/2` formed in `ℝ` and the domain the full orthant `(0,∞)^k`. -/
public theorem eigenvalueLawStatement_iff :
    EigenvalueLawStatement ↔
      ∀ k d : ℕ, 0 < k → k ≤ d →
        ∃ Z : ℝ, 0 < Z ∧
          ∀ ρ : ℝ, 0 ≤ ρ → ∀ T : ℝ, 0 ≤ T →
            ∫ X : Fin k → Fin d → ℝ,
                Real.exp (-∑ i, ∑ j, X i j ^ 2)
                  * (1 + T • (Matrix.of X * (Matrix.of X)ᵀ)).det ^ (-ρ)
              = Z * ∫ s in Set.univ.pi fun _ : Fin k => Set.Ioi (0:ℝ),
                  Real.exp (-∑ i, s i) * (∏ i, s i ^ (((d : ℝ) - k - 1) / 2))
                    * chamberAbsVandermonde s * ∏ i, (1 + T * s i) ^ (-ρ) :=
  Iff.rfl

end AISafetyAtlas.SingularLearning

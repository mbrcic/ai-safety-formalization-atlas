module

public import AISafetyAtlas.Learning.Isserlis
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-!
# Examples: Isserlis' theorem for a multivariate normal law

* `gaussian_hafnian` -- for `Z ∼ N(0, S)` with `S` positive semidefinite, the mean of `Z_{f 1} ⋯ Z_{f n}` is the hafnian of the
  matrix `S (f a) (f b)`. With `f = id` this is Remark 4.3 of the 2024 paper: `E[Z₁ ⋯ Zₙ] = haf(S)`.
* `gaussian_product_covariance`, `gaussian_product_variance` -- for `Z ∼ N(c, S)` with any mean `c`, the covariance of `Z_i Z_j`
  with `Z_ℓ` and the variance of `Z_i Z_j`, in the entries of `c` and `S`, as covariance propagation in Appendix D.3 of Christiano,
  Neyman and Xu (2022) computes them.
* `gaussian_moments` -- for any `S`, the same mean as a sum over pairings of the means `E[Z_a Z_b]`, as Basu and others (2026) write it.
* `pairingSum_four`, `pairingSum_three` -- the pairing sum of four factors has the three terms of the hafnian of a `4 × 4` matrix, and that
  of three factors is `0`.
-/

namespace AISafetyAtlas.Examples.Learning.Isserlis

open AISafetyAtlas.Learning.Isserlis MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinates of a point of `ℝ^ι`, as a function. -/
public def coords (x : EuclideanSpace ℝ ι) : ι → ℝ := fun i => x i

/-- For a normal law with mean zero and covariance `S`, the mean of a product of coordinates is the hafnian of the covariances. -/
public theorem gaussian_hafnian {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {n : ℕ} (f : Fin n → ι) :
    ∫ x, ∏ k, x (f k) ∂multivariateGaussian 0 S =
      hafnian (S.submatrix f f) (Matrix.IsSymm.ext fun a b => (hS.isHermitian.apply (f a) (f b))) := by
  have hX : HasGaussianLaw (coords (ι := ι)) (multivariateGaussian 0 S) :=
    IsGaussian.hasGaussianLaw_id.map_equiv (EuclideanSpace.equiv ι ℝ)
  have hm : ∀ i, ∫ x, coords x i ∂multivariateGaussian 0 S = 0 := fun i => by
    have h := (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).integral_comp_id_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S))
    simpa [coords] using h
  have := integral_prod_eq_hafnian hX hm f
  refine this.trans ?_
  unfold hafnian
  refine Finset.sum_congr rfl fun p _ => Finset.prod_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ a b => exact covariance_eval_multivariateGaussian hS (f a) (f b)

private theorem coords_gaussian (c : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    HasGaussianLaw (coords (ι := ι)) (multivariateGaussian c S) :=
  IsGaussian.hasGaussianLaw_id.map_equiv (EuclideanSpace.equiv ι ℝ)

private theorem mean_coords (c : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι) :
    ∫ x, coords x i ∂multivariateGaussian c S = c i := by
  have h := (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).integral_comp_id_comm
    (IsGaussian.integrable_id (μ := multivariateGaussian c S))
  simpa [coords] using h

/-- Covariance propagation for a normal law with mean `c` and covariance `S`: the covariance of `Z_i Z_j` with `Z_ℓ`. -/
public theorem gaussian_product_covariance (c : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j l : ι) :
    cov[fun x => x i * x j, fun x => x l; multivariateGaussian c S] = S i l * c j + c i * S j l := by
  have := covariance_mul_eq (coords_gaussian c S) i j l
  simp only [mean_coords] at this
  simpa [coords, covariance_eval_multivariateGaussian hS] using this

/-- Covariance propagation for a normal law with mean `c` and covariance `S`: the variance of `Z_i Z_j`. -/
public theorem gaussian_product_variance (c : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    Var[fun x => x i * x j; multivariateGaussian c S] =
      S i j ^ 2 + 2 * S i j * c i * c j + S i i * S j j + S i i * c j ^ 2 + S j j * c i ^ 2 := by
  have := variance_mul_eq (coords_gaussian c S) i j
  simp only [mean_coords] at this
  simpa [coords, covariance_eval_multivariateGaussian hS] using this

/-- For a normal law with mean zero, the mean of a product is a sum over pairings of the means of products of two coordinates. -/
public theorem gaussian_moments (S : Matrix ι ι ℝ) {n : ℕ} (f : Fin n → ι) :
    ∫ x, ∏ k, x (f k) ∂multivariateGaussian 0 S = ∑ p ∈ AISafetyAtlas.Learning.AccurateEstimates.pairings n, ∏ e ∈ p,
      Sym2.lift ⟨fun a b => ∫ x, x (f a) * x (f b) ∂multivariateGaussian 0 S, fun a b => by simp_rw [mul_comm]⟩ e :=
  integral_prod_eq_sum_pairings_moments (coords_gaussian 0 S) (fun i => by simpa using mean_coords 0 S i) f

/-- The pairing sum of four factors, the hafnian of a `4 × 4` matrix: three terms. -/
public theorem pairingSum_four (A : ℕ → ℕ → ℝ) :
    ELU.pairingSum A {0, 1, 2, 3} = A 0 1 * A 2 3 + A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
  simp (disch := decide) [pairingSum_insert_of_lt, pairingSum_empty, Finset.erase_insert_of_ne]
  ring

/-- Three factors cannot be paired: the pairing sum is `0`. -/
public theorem pairingSum_three (A : ℕ → ℕ → ℝ) : ELU.pairingSum A {0, 1, 2} = 0 := by
  simp (disch := decide) [pairingSum_insert_of_lt, pairingSum_singleton, Finset.erase_insert_of_ne]

end AISafetyAtlas.Examples.Learning.Isserlis

module

public import AISafetyAtlas.Learning.ImputedMoments
public import Mathlib.Probability.UniformOn

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-!
# Examples: moments that are filled in

* `print_covariances` -- print's covariances: unit variances and `0.9` between neighbours. The Gaussian of the default guess has them, with `0.81` between
  the ends, and every law with them has at least `0.6` there, so not `0`.
* `print_cumulants` -- print's cumulants `κ₂ = 1`, `κ₃ = 0`, `κ₄ = 100`: the sixth cumulant is at least `9094`, not `0`.
* `three_point_law`, `three_point_positive` -- the bound is reached: `±√103` with chance `1/206` each and `0` otherwise has these cumulants and `κ₆ = 9094`.
* `gaussian_circuit` -- the variance of a linear circuit on standard Gaussian inputs.
* `figure_eight`, `alternating_negative` -- Figure 8: dropping the far covariances gives `-2.2`, and is negative from three intermediates on; the guess
  along the chain gives `1.0562`.
* `figure_eight_chain` -- that guess is positive semidefinite, and one pass of five steps computes it.
-/

namespace AISafetyAtlas.Examples.Learning.ImputedMoments

open AISafetyAtlas.Learning.ImputedMoments MeasureTheory ProbabilityTheory Finset

/-- **Print's covariances.** Under the Gaussian of the default guess with `c = 0.9`, the coordinates have unit variances and covariance `0.9` between
neighbours; the ends have covariance `0.81`, and by `zero_fill_impossible` any law with these neighbours has at least `0.6` there. -/
public theorem print_covariances :
    let μ := multivariateGaussian 0 (markovGuess (9 / 10) (9 / 10))
    cov[fun x => x 0, fun x => x 2; μ] = 81 / 100 ∧ 6 / 10 ≤ cov[fun x => x 0, fun x => x 2; μ] := by
  intro μ
  have h : |(9 / 10 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have hS := markovGuess_posSemidef h h
  have hc := (markovGuess_realized h h).1
  have m (i : Fin 3) : MemLp (fun x : EuclideanSpace ℝ (Fin 3) => x i) 2 μ :=
    (IsGaussian.memLp_two_id (μ := μ)).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have v (i : Fin 3) : Var[fun x : EuclideanSpace ℝ (Fin 3) => x i; μ] = 1 := by
    rw [variance_eval_multivariateGaussian hS]; fin_cases i <;> simp [markovGuess]
  have e02 : cov[fun x => x 0, fun x => x 2; μ] = 81 / 100 := by rw [hc]; simp [markovGuess]; norm_num
  refine ⟨e02, ?_⟩
  have := (zero_fill_impossible (m 0) (m 1) (m 2) (v 0) (v 1) (v 2) (c := 9 / 10) (by rw [hc]; simp [markovGuess]) (by rw [hc]; simp [markovGuess])).1
  linarith

/-- **Print's cumulants.** With unit variance, third moment `0` and fourth cumulant `100`, the sixth cumulant is at least `9094`. -/
public theorem print_cumulants {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 6 μ)
    (h2 : ∫ ω, X ω ^ 2 ∂μ = 1) (h3 : ∫ ω, X ω ^ 3 ∂μ = 0) (h4 : fourthCumulant X μ = 100) : 9094 ≤ sixthCumulant X μ := by
  have := sixthCumulant_ge hX h2 h3
  rw [h4] at this
  linarith

private instance : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 206))) := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- `±√103` at two of `206` equally likely points, and `0` at the others. -/
@[expose] public noncomputable def threePoint (i : Fin 206) : ℝ := if i = 0 then √103 else if i = 1 then -√103 else 0

private theorem integral_uniform (f : Fin 206 → ℝ) : ∫ i, f i ∂uniformOn (Set.univ : Set (Fin 206)) = (∑ i, f i) / 206 := by
  rw [integral_fintype (.of_finite), sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton, smul_eq_mul]
  simp; ring

private theorem sum_pow (k : ℕ) (hk : k ≠ 0) : ∑ i, threePoint i ^ k = √103 ^ k + (-√103) ^ k := by
  have e (i : Fin 206) : threePoint i ^ k = (if i = 0 then √103 ^ k else 0) + if i = 1 then (-√103) ^ k else 0 := by
    simp only [threePoint]; split_ifs <;> simp_all
  simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

/-- **The bound is reached.** The law `threePoint` has unit variance, third moment `0`, fourth cumulant `100` and sixth cumulant exactly `9094`. -/
public theorem three_point_law :
    MemLp threePoint 6 (uniformOn Set.univ) ∧ ∫ i, threePoint i ^ 2 ∂uniformOn Set.univ = 1 ∧ ∫ i, threePoint i ^ 3 ∂uniformOn Set.univ = 0 ∧
      fourthCumulant threePoint (uniformOn Set.univ) = 100 ∧ sixthCumulant threePoint (uniformOn Set.univ) = 9094 := by
  have s : √103 ^ 2 = (103 : ℝ) := Real.sq_sqrt (by norm_num)
  have p4 : √103 ^ 4 = (103 : ℝ) ^ 2 := by rw [show 4 = 2 * 2 by rfl, pow_mul, s]
  have p6 : √103 ^ 6 = (103 : ℝ) ^ 3 := by rw [show 6 = 2 * 3 by rfl, pow_mul, s]
  have m2 : ∫ i, threePoint i ^ 2 ∂uniformOn Set.univ = 1 := by rw [integral_uniform, sum_pow 2 (by norm_num)]; rw [neg_sq, s]; norm_num
  have m3 : ∫ i, threePoint i ^ 3 ∂uniformOn Set.univ = 0 := by rw [integral_uniform, sum_pow 3 (by norm_num)]; ring
  have m4 : ∫ i, threePoint i ^ 4 ∂uniformOn Set.univ = 103 := by
    rw [integral_uniform, sum_pow 4 (by norm_num), show (-√103) ^ 4 = √103 ^ 4 by ring, p4]; norm_num
  have m6 : ∫ i, threePoint i ^ 6 ∂uniformOn Set.univ = 103 ^ 2 := by
    rw [integral_uniform, sum_pow 6 (by norm_num), show (-√103) ^ 6 = √103 ^ 6 by ring, p6]; norm_num
  refine ⟨MemLp.of_discrete, m2, m3, ?_, ?_⟩
  · simp only [fourthCumulant, m2, m4]; norm_num
  · simp only [sixthCumulant, m2, m3, m4, m6]; norm_num

/-- So for this law the guess `κ₆ = 0` is wrong, as `sixthCumulant_pos` says for every law with these cumulants. -/
public theorem three_point_positive : 0 < sixthCumulant threePoint (uniformOn Set.univ) := by
  obtain ⟨h, h2, h3, h4, -⟩ := three_point_law
  exact sixthCumulant_pos h h2 h3 (by rw [h4]; norm_num)

/-- **The variance of a linear circuit, on standard Gaussian inputs.** For `z` a standard Gaussian vector, `y = A z` and `x = B y`, the variance of `x_i` is
the sum of `m³` products. -/
public theorem gaussian_circuit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    Var[fun x : EuclideanSpace ℝ (Fin n) => ∑ j, B i j * ∑ l, A j l * x l; multivariateGaussian 0 1] = ∑ j, ∑ k, ∑ l, B i j * B i k * A j l * A k l := by
  have hS : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef := Matrix.PosSemidef.one
  refine AISafetyAtlas.Learning.ImputedMoments.variance_linear (fun l => ?_) (fun l l' => ?_) A B i
  · exact (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) l)
  · rw [covariance_eval_multivariateGaussian hS, Matrix.one_apply]

/-- **Figure 8.** With five intermediates, unit variances, `0.9` between neighbours and alternating signs, the estimate from the pairs near the diagonal is
`-2.2`, negative; print's guess along the chain, `0.9^|j-k|`, gives `1.0562`. -/
public theorem figure_eight :
    sparseEstimate (band 5) (neighbours (9 / 10)) (fun j => (-1) ^ j) = -11 / 5 ∧
      chainVariance (fun _ => 1) (fun _ => 9 / 10) (fun j => (-1) ^ j) 5 = 5281 / 5000 := by
  refine ⟨by rw [AISafetyAtlas.Learning.ImputedMoments.sparseEstimate_alternating 4]; norm_num, ?_⟩
  simp [chainVariance, chainCov, Finset.sum_range_succ]
  norm_num

/-- **Negative from three intermediates on.** For `c = 0.9`, alternating signs and `m + 1 ≥ 3` intermediates, the estimate is negative. -/
public theorem alternating_negative (m : ℕ) (hm : 2 ≤ m) : sparseEstimate (band (m + 1)) (neighbours (9 / 10)) (fun j => (-1) ^ j) < 0 := by
  rw [AISafetyAtlas.Learning.ImputedMoments.sparseEstimate_alternating]
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- **Print's guess is the covariance of a Gaussian.** For Figure 8's values the guess along the chain of five is positive semidefinite, so it is the
covariance of a Gaussian, and the pass along the chain returns its variance of the alternating sum in five steps. -/
public theorem figure_eight_chain :
    (Matrix.of fun j k : Fin 5 => chainCov (fun _ => 1) (fun _ => 9 / 10) j k).PosSemidef ∧
      (chainRun (fun _ => 1) (fun _ => 9 / 10) (fun j => (-1) ^ j) 5).ret.2 = 5281 / 5000 ∧
      (chainRun (fun _ => 1) (fun _ => 9 / 10) (fun j => (-1) ^ j) 5).time = 5 := by
  refine ⟨AISafetyAtlas.Learning.ImputedMoments.chainCov_posSemidef 5 (fun _ => one_pos) (fun _ => by norm_num), ?_⟩
  have h := AISafetyAtlas.Learning.ImputedMoments.chainRun_eq (v := fun _ => (1 : ℝ)) (c := fun _ => 9 / 10) (fun _ => one_ne_zero) (fun j => (-1) ^ j) 5
  rw [h.1, figure_eight.2]
  exact ⟨rfl, h.2⟩

end AISafetyAtlas.Examples.Learning.ImputedMoments

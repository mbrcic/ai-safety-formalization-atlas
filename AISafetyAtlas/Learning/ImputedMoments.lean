module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance
public import Cslib.Algorithms.Lean.TimeM

import Mathlib.Tactic

/-!
# Moments that are filled in can be those of no distribution

An estimator that tracks only some moments has to guess the others. If it guesses `0` for an unknown covariance or cumulant, the moments it ends up
with may belong to no random variable at all: it can then give a negative value for the mean of a square.

* `covariance_ge` -- **an unknown covariance is bounded by the known ones**: for any three random variables,
  `Cov(X, Z) ≥ 2 Cov(X, Y) + 2 Cov(Y, Z) - (Var X + 4 Var Y + Var Z) / 2`, the mean square of `X - 2Y + Z` being at least `0`.
* `zero_fill_impossible` -- with unit variances and `Cov(X, Y) = Cov(Y, Z) = c > 3/4`, the covariance of `X` and `Z` is at least `4c - 3`, so it is not `0`.
* `markovGuess_realized` -- the default guess `Cov(X, Z) = Cov(X, Y) Cov(Y, Z) / Var(Y)` is the covariance of a Gaussian, so it gives every square a mean of at least `0`.
* `sixthCumulant_ge` -- **for a variable with unit variance and no skew, the sixth cumulant is at least `κ₄² - 9κ₄ - 6`**. So if `κ₄² > 9κ₄ + 6` the guess `κ₆ = 0` is
  impossible; for `κ₄ = 100` the sixth cumulant is at least `9094`.
* `variance_linear` -- **the variance of a linear circuit is a sum of `m³` terms** when the inputs are uncorrelated with unit variance.
* `sparseEstimate_alternating` -- keeping only the covariances of neighbours, `1` and `c`, alternating signs give the estimate `m + 1 - 2cm` for `m + 1`
  intermediates, negative for `c = 0.9` once there are three.
* `chainCov_posSemidef` -- **the guess along a chain**, `Cov(y_j, y_k)` the product of the neighbour covariances over the product of the variances between,
  is positive semidefinite, so it never gives a negative variance; `chainRun_eq` computes the guessed variance of a weighted sum in one step per intermediate.

## Provenance

P. Christiano, E. Neyman and M. Xu, *Formalizing the presumption of independence*, arXiv 2211.06738 (2022), Appendix D.7.1. Print takes unit variances and `c = 0.9`,
where filling in `0` gives `E[(X - 2Y + Z)²] = -1.2`, and cumulants `0, 1, 0, 100, 0` with `κ₆ = 0`, where it gives `E[(100X - X³)²] < 0`. Print's value there is
`-8485`; with `E[X⁴] = κ₄ + 3κ₂² = 103` it is `-9085`. Here the covariances and the fourth cumulant are any for which the guess fails, and the means need not be `0`.
The cumulants are those of a variable of mean `0`, written in its moments.

Appendix D.7.2, pp. 53–54, takes independent Gaussian inputs; here they need only be uncorrelated with unit variance. Its Figure 8 has five intermediates
with unit variances and `0.9` between neighbours. The guess along the chain is print's, for any number of intermediates and any covariances a chain can have.
-/

namespace AISafetyAtlas.Learning.ImputedMoments

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ## A covariance that is not known -/

/-- **An unknown covariance is bounded by the known ones.** For any three random variables with second moments, the variance of `X - 2Y + Z` is at least `0`, so
`Cov(X, Z) ≥ 2 Cov(X, Y) + 2 Cov(Y, Z) - (Var X + 4 Var Y + Var Z) / 2`. -/
public theorem covariance_ge {X Y Z : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    2 * cov[X, Y; μ] + 2 * cov[Y, Z; μ] - (Var[X; μ] + 4 * Var[Y; μ] + Var[Z; μ]) / 2 ≤ cov[X, Z; μ] := by
  have hY2 : MemLp ((2 : ℝ) • Y) 2 μ := hY.const_smul (2 : ℝ)
  have hD : MemLp (X - (2 : ℝ) • Y) 2 μ := hX.sub hY2
  have hW : MemLp (X - (2 : ℝ) • Y + Z) 2 μ := hD.add hZ
  have right {A : Ω → ℝ} (hA : MemLp A 2 μ) : cov[A, X - (2 : ℝ) • Y + Z; μ] = cov[A, X; μ] - 2 * cov[A, Y; μ] + cov[A, Z; μ] := by
    rw [covariance_add_right hA hD hZ, covariance_sub_right hA hX hY2, covariance_smul_right]
  have h0 := variance_nonneg (X - (2 : ℝ) • Y + Z) μ
  rw [← covariance_self hW.aemeasurable, covariance_add_left hD hZ hW, covariance_sub_left hX hY2 hW, covariance_smul_left, right hX, right hY,
    right hZ, covariance_self hX.aemeasurable, covariance_self hY.aemeasurable, covariance_self hZ.aemeasurable, covariance_comm (X := Y) (Y := X),
    covariance_comm (X := Z) (Y := X), covariance_comm (X := Z) (Y := Y)] at h0
  linarith

/-- **Filling in `0` fails.** With unit variances and `Cov(X, Y) = Cov(Y, Z) = c`, the covariance of `X` and `Z` is at least `4c - 3`. So for `c > 3/4` it is
not `0`, which an estimator that guesses `0` for it would assume. Print's case is `c = 0.9`. -/
public theorem zero_fill_impossible {X Y Z : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) (vX : Var[X; μ] = 1) (vY : Var[Y; μ] = 1)
    (vZ : Var[Z; μ] = 1) {c : ℝ} (hXY : cov[X, Y; μ] = c) (hYZ : cov[Y, Z; μ] = c) : 4 * c - 3 ≤ cov[X, Z; μ] ∧ (3 / 4 < c → cov[X, Z; μ] ≠ 0) := by
  have h := covariance_ge hX hY hZ
  rw [vX, vY, vZ, hXY, hYZ] at h
  exact ⟨by linarith, fun hc e => by linarith⟩

/-- The covariances of the default guess: unit variances, `c₁` between the first two, `c₂` between the last two, and `c₁ c₂` between the first and the last. -/
@[expose] public def markovGuess (c₁ c₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, c₁, c₁ * c₂; c₁, 1, c₂; c₁ * c₂, c₂, 1]

/-- The guess is a covariance matrix whenever the known parts are. -/
public theorem markovGuess_posSemidef {c₁ c₂ : ℝ} (h₁ : |c₁| ≤ 1) (h₂ : |c₂| ≤ 1) : (markovGuess c₁ c₂).PosSemidef := by
  have e₁ : √(1 - c₁ ^ 2) * √(1 - c₁ ^ 2) = 1 - c₁ ^ 2 := Real.mul_self_sqrt (by nlinarith [abs_le.1 h₁])
  have e₂ : √(1 - c₂ ^ 2) * √(1 - c₂ ^ 2) = 1 - c₂ ^ 2 := Real.mul_self_sqrt (by nlinarith [abs_le.1 h₂])
  have := Matrix.posSemidef_self_mul_conjTranspose (!![c₁, √(1 - c₁ ^ 2), 0; 1, 0, 0; c₂, 0, √(1 - c₂ ^ 2)] : Matrix (Fin 3) (Fin 3) ℝ)
  convert this using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [markovGuess, Matrix.mul_apply, Fin.sum_univ_three, e₁, e₂] <;> ring

/-- **The default guess is realized.** For the Gaussian whose covariance is the guess, the covariances of the coordinates are those of the guess, and every
square has a mean of at least `0`: no polynomial gets a negative estimate. -/
public theorem markovGuess_realized {c₁ c₂ : ℝ} (h₁ : |c₁| ≤ 1) (h₂ : |c₂| ≤ 1) :
    (∀ i j, cov[fun x => x i, fun x => x j; multivariateGaussian 0 (markovGuess c₁ c₂)] = markovGuess c₁ c₂ i j) ∧
      ∀ p : EuclideanSpace ℝ (Fin 3) → ℝ, 0 ≤ ∫ x, p x ^ 2 ∂multivariateGaussian 0 (markovGuess c₁ c₂) :=
  ⟨fun i j => covariance_eval_multivariateGaussian (markovGuess_posSemidef h₁ h₂) i j, fun _ => integral_nonneg fun _ => sq_nonneg _⟩

/-! ## A cumulant that is not known -/

/-- The fourth cumulant of a variable of mean `0`, in its moments. -/
@[expose] public noncomputable def fourthCumulant (X : Ω → ℝ) (μ : Measure Ω) : ℝ := ∫ ω, X ω ^ 4 ∂μ - 3 * (∫ ω, X ω ^ 2 ∂μ) ^ 2

/-- The sixth cumulant of a variable of mean `0`, in its moments. -/
@[expose] public noncomputable def sixthCumulant (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  ∫ ω, X ω ^ 6 ∂μ - 15 * (∫ ω, X ω ^ 4 ∂μ) * ∫ ω, X ω ^ 2 ∂μ - 10 * (∫ ω, X ω ^ 3 ∂μ) ^ 2 + 30 * (∫ ω, X ω ^ 2 ∂μ) ^ 3

/-- The mean of `(a X - X³)²` in the moments of `X`. -/
public theorem integral_sq_sub_cube {X : Ω → ℝ} (hX : MemLp X 6 μ) (a : ℝ) :
    ∫ ω, (a * X ω - X ω ^ 3) ^ 2 ∂μ = a ^ 2 * ∫ ω, X ω ^ 2 ∂μ - 2 * a * ∫ ω, X ω ^ 4 ∂μ + ∫ ω, X ω ^ 6 ∂μ := by
  have ev (k : ℕ) (hk : Even k) : (fun ω => ‖X ω‖ ^ k) = fun ω => X ω ^ k := funext fun ω => by rw [Real.norm_eq_abs, hk.pow_abs]
  have h6 : Integrable (fun ω => ‖X ω‖ ^ 6) μ := (show MemLp X ((6 : ℕ) : ENNReal) μ by exact_mod_cast hX).integrable_norm_pow (by norm_num)
  have i6 : Integrable (fun ω => X ω ^ 6) μ := ev 6 (by decide) ▸ h6
  have i4 : Integrable (fun ω => X ω ^ 4) μ := ev 4 (by decide) ▸ integrable_norm_pow_of_le hX.1 (by norm_num) h6
  have i2 : Integrable (fun ω => X ω ^ 2) μ := ev 2 (by decide) ▸ integrable_norm_pow_of_le hX.1 (by norm_num) h6
  have e : (fun ω => (a * X ω - X ω ^ 3) ^ 2) = fun ω => a ^ 2 * X ω ^ 2 - 2 * a * X ω ^ 4 + X ω ^ 6 := funext fun ω => by ring
  rw [e, integral_add, integral_sub, integral_const_mul, integral_const_mul]
  exacts [i2.const_mul _, i4.const_mul _, (i2.const_mul _).sub (i4.const_mul _), i6]

/-- **The sixth cumulant is bounded below by the fourth.** For a variable with a sixth moment, unit second moment and third moment `0`,
`κ₆ ≥ κ₄² - 9κ₄ - 6`: the mean of `(E[X⁴] X - X³)²` is at least `0`. -/
public theorem sixthCumulant_ge {X : Ω → ℝ} (hX : MemLp X 6 μ) (h2 : ∫ ω, X ω ^ 2 ∂μ = 1) (h3 : ∫ ω, X ω ^ 3 ∂μ = 0) :
    fourthCumulant X μ ^ 2 - 9 * fourthCumulant X μ - 6 ≤ sixthCumulant X μ := by
  have h := integral_sq_sub_cube hX (∫ ω, X ω ^ 4 ∂μ)
  have h0 : 0 ≤ ∫ ω, ((∫ ω, X ω ^ 4 ∂μ) * X ω - X ω ^ 3) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [h, h2] at h0
  simp only [fourthCumulant, sixthCumulant, h2, h3]
  nlinarith

/-- **Guessing `κ₆ = 0` fails.** If `κ₄² > 9κ₄ + 6`, no variable with unit variance and third moment `0` has sixth cumulant `0`. Print's case is `κ₄ = 100`. -/
public theorem sixthCumulant_pos {X : Ω → ℝ} (hX : MemLp X 6 μ) (h2 : ∫ ω, X ω ^ 2 ∂μ = 1) (h3 : ∫ ω, X ω ^ 3 ∂μ = 0)
    (h4 : 9 * fourthCumulant X μ + 6 < fourthCumulant X μ ^ 2) : 0 < sixthCumulant X μ := by
  have := sixthCumulant_ge hX h2 h3
  linarith

/-! ## The variance of a linear circuit (Appendix D.7.2) -/

/-- **The variance of a linear circuit is a sum of `m³` terms.** If the inputs `z` are uncorrelated with unit variance, `y = A z` and `x = B y`, then
`Var(x_i) = ∑_{j,k,l} B_ij B_ik A_jl A_kl`. Print takes independent Gaussian inputs. -/
public theorem variance_linear {m n : ℕ} {z : Fin n → Ω → ℝ} (hz : ∀ l, MemLp (z l) 2 μ) (cz : ∀ l l', cov[z l, z l'; μ] = if l = l' then 1 else 0)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    Var[fun ω => ∑ j, B i j * ∑ l, A j l * z l ω; μ] = ∑ j, ∑ k, ∑ l, B i j * B i k * A j l * A k l := by
  set w : Fin n → ℝ := fun l => ∑ j, B i j * A j l
  have hx : (fun ω => ∑ j, B i j * ∑ l, A j l * z l ω) = fun ω => ∑ l, w l * z l ω := by
    funext ω; simp only [w, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hw (l : Fin n) : MemLp (fun ω => w l * z l ω) 2 μ := (hz l).const_mul (w l)
  have hm (l : Fin n) : AEMeasurable (z l) μ := (hz l).aemeasurable
  rw [hx, ← covariance_self (by fun_prop), covariance_fun_sum_fun_sum hw hw]
  simp only [covariance_const_mul_left, covariance_const_mul_right, cz, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [w, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- **Sparse covariance propagation**: of the terms `b_j b_k Cov(y_j, y_k)` of the variance of `∑ b_j y_j` keep those with `(j, k) ∈ S`, and count the
others as `0`. -/
@[expose] public def sparseEstimate (S : Finset (ℕ × ℕ)) (C : ℕ → ℕ → ℝ) (b : ℕ → ℝ) : ℝ :=
  ∑ p ∈ S, b p.1 * b p.2 * C p.1 p.2

/-- **The pairs near the diagonal** among `m` intermediates, `|j - k| ≤ 1`. -/
@[expose] public def band (m : ℕ) : Finset (ℕ × ℕ) := (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 ≤ p.2 + 1 ∧ p.2 ≤ p.1 + 1

/-- The covariances of Figure 8 that are known: `1` on the diagonal and `c` next to it. -/
@[expose] public def neighbours (c : ℝ) (j k : ℕ) : ℝ := if j = k then 1 else c

/-- The estimate from the pairs near the diagonal: the squares, and twice the products of neighbours. -/
public theorem sparseEstimate_band (m : ℕ) (c : ℝ) (b : ℕ → ℝ) :
    sparseEstimate (band (m + 1)) (neighbours c) b = ∑ j ∈ Finset.range (m + 1), b j ^ 2 + 2 * c * ∑ j ∈ Finset.range m, b j * b (j + 1) := by
  induction m with
  | zero => simp [sparseEstimate, band, neighbours, sq, Finset.filter_singleton]
  | succ m ih =>
    have e : band (m + 2) = insert (m + 1, m + 1) (insert (m, m + 1) (insert (m + 1, m) (band (m + 1)))) := by
      ext ⟨j, k⟩; simp only [band, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert, Prod.mk.injEq]; omega
    unfold sparseEstimate at ih ⊢
    rw [e, Finset.sum_insert (by simp [band]), Finset.sum_insert (by simp [band]), Finset.sum_insert (by simp [band]), ih]
    simp only [Finset.sum_range_succ, neighbours, if_true, show m ≠ m + 1 by omega, show m + 1 ≠ m by omega, if_false]
    ring

/-- **Alternating signs give a negative estimate** (Appendix D.7.2). With the row `b_j = (-1)^j` and only the covariances near the diagonal, the estimate of
the variance of `m + 1` intermediates is `m + 1 - 2cm`: for `c = 0.9` this is print's `m - 1.8(m - 1)` for `m + 1` terms, negative once there are at least
`3`, and `-2.2` for `5` (Figure 8). -/
public theorem sparseEstimate_alternating (m : ℕ) (c : ℝ) :
    sparseEstimate (band (m + 1)) (neighbours c) (fun j => (-1) ^ j) = (m + 1) - 2 * c * m := by
  have h1 (j : ℕ) : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have h2 (j : ℕ) : (-1 : ℝ) ^ j * (-1) ^ (j + 1) = -1 := by rw [pow_succ, ← mul_assoc, ← sq, h1, one_mul]
  rw [sparseEstimate_band]
  simp only [h1, h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-! ## The guess along a chain -/

/-- The product of the correlations between neighbours from `j` to `k`. -/
@[expose] public def chainProd (ρ : ℕ → ℝ) (j k : ℕ) : ℝ := ∏ t ∈ Finset.Ico (min j k) (max j k), ρ t

/-- **The guess along a chain**, which print derives from maximum entropy; that it has the largest entropy is not proved here. With unit variances and the correlation `ρ t` between neighbours `t` and `t + 1`, guess the correlation of
`j` and `k` as the product of those between them. -/
@[expose] public def chainGuess (m : ℕ) (ρ : ℕ → ℝ) : Matrix (Fin m) (Fin m) ℝ := fun j k => chainProd ρ j k

/-- The factors that build the chain from independent parts. -/
private noncomputable def chainFactor (ρ : ℕ → ℝ) (i k : ℕ) : ℝ :=
  if i ≤ k then (∏ t ∈ Finset.Ico i k, ρ t) * (if i = 0 then 1 else √(1 - ρ (i - 1) ^ 2)) else 0

private theorem chain_tele (ρ : ℕ → ℝ) (hρ : ∀ t, |ρ t| ≤ 1) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), (∏ t ∈ Finset.Ico i j, ρ t) ^ 2 * (if i = 0 then 1 else √(1 - ρ (i - 1) ^ 2)) ^ 2 = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have e (i) (hi : i ∈ Finset.range (j + 1)) : (∏ t ∈ Finset.Ico i (j + 1), ρ t) = (∏ t ∈ Finset.Ico i j, ρ t) * ρ j :=
      Finset.prod_Ico_succ_top (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) _
    rw [Finset.sum_congr rfl fun i hi => by rw [e i hi, mul_pow, mul_right_comm], ← Finset.sum_mul, ih]
    have s : (1 - ρ j ^ 2) ≥ 0 := by nlinarith [abs_le.1 (hρ j), sq_abs (ρ j)]
    simp only [Finset.Ico_self, Finset.prod_empty, one_pow, one_mul, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Real.sq_sqrt s]
    ring

private theorem chain_entry (ρ : ℕ → ℝ) (hρ : ∀ t, |ρ t| ≤ 1) (j k m : ℕ) (hj : j < m) (hk : k < m) :
    ∑ i ∈ Finset.range m, chainFactor ρ i j * chainFactor ρ i k = chainProd ρ j k := by
  wlog h : j ≤ k generalizing j k
  · have := this k j hk hj (by omega)
    rw [chainProd, min_comm, max_comm, ← chainProd, ← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : j + 1 ≤ m)) fun i _ hi => by
    simp only [chainFactor, show ¬ i ≤ j by simp at hi; omega, if_false, zero_mul]]
  have pt (i) (hi : i ∈ Finset.range (j + 1)) : chainFactor ρ i j * chainFactor ρ i k =
      (∏ t ∈ Finset.Ico i j, ρ t) ^ 2 * (if i = 0 then 1 else √(1 - ρ (i - 1) ^ 2)) ^ 2 * ∏ t ∈ Finset.Ico j k, ρ t := by
    have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simp only [chainFactor, hij, hij.trans h, if_true, ← Finset.prod_Ico_consecutive _ hij h]
    ring
  rw [Finset.sum_congr rfl pt, ← Finset.sum_mul, chain_tele ρ hρ j, one_mul, chainProd, min_eq_left h, max_eq_right h]

/-- **The guess along a chain is never negative** (Appendix D.7.2): for correlations between neighbours of size at most `1`, the guessed matrix is positive
semidefinite, so every variance it gives is at least `0`. It is the covariance of a chain built from independent unit parts. -/
public theorem chainGuess_posSemidef (m : ℕ) {ρ : ℕ → ℝ} (hρ : ∀ t, |ρ t| ≤ 1) : (chainGuess m ρ).PosSemidef := by
  let U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i k => chainFactor ρ i k
  have e : chainGuess m ρ = Matrix.conjTranspose U * U := by
    ext j k
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, chainGuess]
    rw [Fin.sum_univ_eq_sum_range (fun i => chainFactor ρ i j * chainFactor ρ i k)]
    exact (chain_entry ρ hρ j k m j.2 k.2).symm
  rw [e]; exact Matrix.posSemidef_conjTranspose_mul_self U

/-- **Print's guess along a chain**, from the variances `v` and the covariances `c t = Cov(y_t, y_{t+1})` of neighbours:
`Cov(y_j, y_k) = Cov(y_j, y_{j+1}) ⋯ Cov(y_{k-1}, y_k) / (Var(y_{j+1}) ⋯ Var(y_{k-1}))`. -/
@[expose] public noncomputable def chainCov (v c : ℕ → ℝ) (j k : ℕ) : ℝ :=
  if j = k then v j else (∏ t ∈ Finset.Ico (min j k) (max j k), c t) / ∏ t ∈ Finset.Ico (min j k + 1) (max j k), v t

/-- One more step along the chain multiplies the guess by `c k / v k`. -/
public theorem chainCov_succ {v c : ℕ → ℝ} (hv : ∀ t, v t ≠ 0) {j k : ℕ} (h : j ≤ k) : chainCov v c j (k + 1) = chainCov v c j k * c k / v k := by
  rcases h.lt_or_eq with h | rfl
  · simp only [chainCov, show j ≠ k + 1 by omega, show j ≠ k by omega, if_false, min_eq_left (by omega : j ≤ k + 1), max_eq_right (by omega : j ≤ k + 1),
      min_eq_left h.le, max_eq_right h.le, Finset.prod_Ico_succ_top (by omega : j ≤ k), Finset.prod_Ico_succ_top (by omega : j + 1 ≤ k)]
    field_simp [hv k]
  · simp [chainCov, hv j]

/-- The guess is the chain of correlations `ρ t = c t / √(v t v (t+1))`, scaled by the standard deviations. -/
private theorem chainCov_eq {v c : ℕ → ℝ} (hv : ∀ t, 0 < v t) (j k : ℕ) :
    chainCov v c j k = √(v j) * √(v k) * chainProd (fun t => c t / √(v t * v (t + 1))) j k := by
  wlog h : j ≤ k generalizing j k
  · have s : chainCov v c j k = chainCov v c k j := by
      unfold chainCov
      by_cases hjk : j = k
      · subst hjk; rfl
      · rw [if_neg hjk, if_neg (Ne.symm hjk), min_comm, max_comm]
    rw [s, this k j (by omega), chainProd, chainProd,
      min_comm, max_comm]; ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  induction n with
  | zero => simp [chainCov, chainProd, Real.mul_self_sqrt (hv j).le]
  | succ n ih =>
    rw [← add_assoc, chainCov_succ (fun t => (hv t).ne') (by omega), ih (by omega), chainProd, chainProd, min_eq_left (by omega), max_eq_right (by omega),
      min_eq_left (by omega), max_eq_right (by omega), Finset.prod_Ico_succ_top (by omega)]
    have a := Real.sqrt_pos.2 (hv (j + n)); have b := Real.sqrt_pos.2 (hv (j + n + 1))
    rw [Real.sqrt_mul (hv _).le]
    field_simp
    rw [Real.sq_sqrt (hv _).le]
    have := (hv (j + n)).ne'
    field_simp

/-- **Print's guess along a chain is never negative** (Appendix D.7.2). For positive variances and covariances of neighbours with `c t ² ≤ v t v (t+1)`,
the guessed covariance matrix is positive semidefinite, so every variance it gives is at least `0`. -/
public theorem chainCov_posSemidef (m : ℕ) {v c : ℕ → ℝ} (hv : ∀ t, 0 < v t) (hc : ∀ t, c t ^ 2 ≤ v t * v (t + 1)) :
    (Matrix.of fun j k : Fin m => chainCov v c j k).PosSemidef := by
  have hρ (t : ℕ) : |c t / √(v t * v (t + 1))| ≤ 1 := by
    have p : 0 < √(v t * v (t + 1)) := Real.sqrt_pos.2 (mul_pos (hv t) (hv (t + 1)))
    rw [abs_div, abs_of_pos p, div_le_one p, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hc t)
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j => √(v j)
  have e : (Matrix.of fun j k : Fin m => chainCov v c j k) = D * chainGuess m (fun t => c t / √(v t * v (t + 1))) * Matrix.conjTranspose D := by
    ext j k
    simp [D, Matrix.diagonal_mul, Matrix.mul_diagonal, chainGuess, chainCov_eq hv]
    ring
  rw [e]; exact (chainGuess_posSemidef m hρ).mul_mul_conjTranspose_same D

private theorem chainCov_comm (v c : ℕ → ℝ) (j k : ℕ) : chainCov v c j k = chainCov v c k j := by
  unfold chainCov
  by_cases hjk : j = k
  · subst hjk; rfl
  · rw [if_neg hjk, if_neg (Ne.symm hjk), min_comm, max_comm]

private theorem chainCov_self (v c : ℕ → ℝ) (k : ℕ) : chainCov v c k k = v k := by simp [chainCov]

/-- The variance of `∑ α_j y_j` for `m` intermediates under print's guess along the chain. -/
@[expose] public noncomputable def chainVariance (v c α : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, α j * α k * chainCov v c j k

open Cslib.Algorithms.Lean in
/-- **The guess in linear time**: one pass along the chain, keeping `u = ∑_{j ≤ k} α_j Cov(y_j, y_k)`, which the next step multiplies by `c k / v k`. Each
intermediate costs one step in the cost model of `Cslib.Algorithms.Lean.TimeM`. -/
@[expose] public noncomputable def chainRun (v c α : ℕ → ℝ) : ℕ → Cslib.Algorithms.Lean.TimeM ℕ (ℝ × ℝ)
  | 0 => pure (0, 0)
  | k + 1 => do
    let p ← chainRun v c α k
    TimeM.tick 1
    let u := α k * v k + c (k - 1) / v (k - 1) * p.1
    pure (u, p.2 + α k * (2 * u - α k * v k))

open Cslib.Algorithms.Lean in
/-- **Print's guess gives the variance of a weighted sum in linear time** (Appendix D.7.2): the pass returns the guessed variance of `∑ α_j y_j` after `m`
steps, one for each intermediate. -/
public theorem chainRun_eq {v c : ℕ → ℝ} (hv : ∀ t, v t ≠ 0) (α : ℕ → ℝ) (m : ℕ) :
    (chainRun v c α m).ret.2 = chainVariance v c α m ∧ (chainRun v c α m).time = m := by
  have inv : ∀ m, (chainRun v c α m).ret = (∑ j ∈ Finset.range m, α j * chainCov v c j (m - 1), chainVariance v c α m) ∧ (chainRun v c α m).time = m := by
    intro m
    induction m with
    | zero => simp [chainRun, chainVariance]
    | succ k ih =>
      obtain ⟨hr, ht⟩ := ih
      simp only [chainRun, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure, hr, ht, Nat.add_sub_cancel]
      have step : ∑ j ∈ Finset.range (k + 1), α j * chainCov v c j k = α k * v k + c (k - 1) / v (k - 1) * ∑ j ∈ Finset.range k, α j * chainCov v c j (k - 1) := by
        rw [Finset.sum_range_succ, Finset.mul_sum, chainCov_self, add_comm]; congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k - 1 := by simp at hj; omega
        have e := chainCov_succ (c := c) hv hjk
        rw [show k - 1 + 1 = k by simp at hj; omega] at e
        rw [e]; ring
      refine ⟨Prod.ext ?_ ?_, by omega⟩
      · exact step.symm
      · simp only
        rw [← step]
        simp only [chainVariance, Finset.sum_range_succ, Finset.sum_add_distrib, chainCov_self]
        have h1 : ∑ j ∈ Finset.range k, α j * α k * chainCov v c j k = α k * ∑ j ∈ Finset.range k, α j * chainCov v c j k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        have h2 : ∑ l ∈ Finset.range k, α k * α l * chainCov v c k l = α k * ∑ j ∈ Finset.range k, α j * chainCov v c j k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [chainCov_comm v c k j]; ring
        rw [h1, h2]
        ring
  exact ⟨by rw [(inv m).1], (inv m).2⟩

end AISafetyAtlas.Learning.ImputedMoments

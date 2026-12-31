module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Integration

import Mathlib.Tactic

/-!
# Accurate estimates, and how to merge them

An estimator gives a number `f` for an unknown number `Y`, where the question is drawn from a known law. It is *accurate* for a predictor `X` if its error does not correlate with `X`. Christiano, Hilton, Lincoln, Neyman and Xu
propose this as a test for estimators that reason from arguments and not from samples.

* `multiaccurate_tfae` -- **accurate means that no correction helps** (Proposition 3.4). `gain_le_iff` and `nearly_accurate_iff` have the amount: nearly accurate means that no correction helps much.
* `merge_selfAccurate` -- **merging the single estimates by least squares is self-accurate** (Proposition 3.7).
* `merged_estimates_lose` -- **but this rule can throw away an argument that is needed.** An argument that says nothing alone has the estimate `0`, and stays unused, also if it is what makes another argument exact.
* `NearlyMultiaccurate`, `nearlyMultiaccurate_iff` -- Definition 4.12 for a random estimator: nearly accurate up to a chance `δ`.
* `accurate_combination_unique`, `LeastSquares.eq_of_accurate` -- only one combination of the predictors is accurate for all of them, the least squares estimate. `LeastSquares.of_accurate` -- so a combination that is accurate
  for all of them is given by the least squares formula.
* `merge_accurate` -- merging the predictors, and not the estimates, does not have this fault: the estimate is accurate for all predictors that were used and for all earlier estimates. Then more arguments never hurt
  (`error_eq_add`).
* `integral_partialSum_mul`, `partialSum_accurate`, `partialSum_error` -- sums over some of the products of independent factors. `hafnian_accurate` has Claims 4.5 and 4.6 as printed.
* `accurate_of_average`, `rowSum_accurate`, `colSum_accurate` -- an average over a symmetry of the law is accurate for all that the symmetry keeps, such as the row sum and column sum estimates of the permanent (Claim 5.1).

## Scope

* Accuracy is a mean over the law of the questions. It says nothing on a single question, and nothing on the work that an estimate takes.
* The least squares formula of print has the pseudoinverse of the Gram matrix `M`. Here any `N` with `M N M = M` is allowed.
* The factors in the partial sums need only be independent with mean `0` and mean square `1`. Print has standard normal ones. For `rowSum_accurate` any law is allowed that does not change if a row is shuffled, and for `colSum_accurate` the same with columns.
* Not here: the hardness result (Theorem 4.9) and the randomized merge (Theorem 4.15).

## Provenance

P. Christiano, J. Hilton, A. Lincoln, E. Neyman and M. Xu, "Towards a Law of Iterated Expectations for Heuristic Estimators" (arXiv 2410.01290). The proofs are the ones of print or standard facts on least squares.
`merged_estimates_lose` is not in the paper; that a predictor can help only together with another one is well known in regression.
-/

namespace AISafetyAtlas.Learning.AccurateEstimates

open MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y f X : Ω → ℝ}

/-! ### Accuracy -/

/-- The estimate `f` of `Y` is accurate for `X`: its error does not correlate with `X` (Definition 3.1). -/
@[expose] public def Accurate (μ : Measure Ω) (Y f X : Ω → ℝ) : Prop := ∫ ω, (Y ω - f ω) * X ω ∂μ = 0

private theorem int_mul {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun ω => f ω * g ω) μ := hf.integrable_mul hg

private theorem int_err (hY : MemLp Y 2 μ) (hf : MemLp f 2 μ) (hX : MemLp X 2 μ) : Integrable (fun ω => (Y ω - f ω) * X ω) μ := (hY.sub hf).integrable_mul hX

private theorem sq_error (hY : MemLp Y 2 μ) (hf : MemLp f 2 μ) (hX : MemLp X 2 μ) (c : ℝ) :
    ∫ ω, (Y ω - (f ω + c * X ω)) ^ 2 ∂μ = ∫ ω, (Y ω - f ω) ^ 2 ∂μ - 2 * c * ∫ ω, (Y ω - f ω) * X ω ∂μ + c ^ 2 * ∫ ω, X ω ^ 2 ∂μ := by
  have a : Integrable (fun ω => (Y ω - f ω) ^ 2) μ := (hY.sub hf).integrable_sq
  have b : Integrable (fun ω => 2 * c * ((Y ω - f ω) * X ω)) μ := (int_err hY hf hX).const_mul _
  have ab : Integrable (fun ω => (Y ω - f ω) ^ 2 - 2 * c * ((Y ω - f ω) * X ω)) μ := a.sub b
  have d : Integrable (fun ω => c ^ 2 * X ω ^ 2) μ := hX.integrable_sq.const_mul _
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub a b, ← integral_add ab d]
  exact integral_congr_ae (.of_forall fun ω => by ring)

/-- **How much a correction by `X` can gain.** Adding a multiple of `X` to the estimate lowers the mean squared error by at most `r` for every multiple if and only if the squared mean of the error times `X` is at
most `r` times the mean square of `X`. -/
public theorem gain_le_iff (hY : MemLp Y 2 μ) (hf : MemLp f 2 μ) (hX : MemLp X 2 μ) {r : ℝ} (hr : 0 ≤ r) :
    (∀ c : ℝ, ∫ ω, (Y ω - f ω) ^ 2 ∂μ - ∫ ω, (Y ω - (f ω + c * X ω)) ^ 2 ∂μ ≤ r) ↔ (∫ ω, (Y ω - f ω) * X ω ∂μ) ^ 2 ≤ r * ∫ ω, X ω ^ 2 ∂μ := by
  simp only [sq_error hY hf hX]
  have x0 : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  generalize ∫ ω, (Y ω - f ω) * X ω ∂μ = a
  generalize ∫ ω, X ω ^ 2 ∂μ = s at x0
  constructor
  · intro h
    rcases x0.eq_or_lt with rfl | hs
    · by_contra hn
      have a0 : a ≠ 0 := fun e => hn (by simp [e])
      have := h ((r + 1) / (2 * a))
      have e : 2 * ((r + 1) / (2 * a)) * a = r + 1 := by field_simp
      rw [e] at this; linarith
    · have := h (a / s)
      have e : 2 * (a / s) * a - (a / s) ^ 2 * s = a ^ 2 / s := by field_simp; ring
      rw [← div_le_iff₀ hs]; linarith
  · intro h c
    rcases x0.eq_or_lt with rfl | hs
    · have : a = 0 := by nlinarith [sq_nonneg a]
      simp [this, hr]
    · have : 2 * c * a - c ^ 2 * s ≤ a ^ 2 / s := by
        rw [le_div_iff₀ hs]; nlinarith [sq_nonneg (c * s - a)]
      have := this.trans ((div_le_iff₀ hs).2 h); linarith

/-- **Accurate means that no correction helps** (Proposition 3.4). For a set `S` of predictors these are the same: the estimate is accurate for each of them; no multiple of one of them improves it; and no linear combination
of any of them improves it. -/
public theorem multiaccurate_tfae (hY : MemLp Y 2 μ) (hf : MemLp f 2 μ) {S : Set (Ω → ℝ)} (hS : ∀ X ∈ S, MemLp X 2 μ) :
    [∀ X ∈ S, Accurate μ Y f X, ∀ X ∈ S, ∀ c : ℝ, ∫ ω, (Y ω - f ω) ^ 2 ∂μ ≤ ∫ ω, (Y ω - (f ω + c * X ω)) ^ 2 ∂μ,
      ∀ (m : ℕ) (X : Fin m → Ω → ℝ), (∀ i, X i ∈ S) → ∀ c : Fin m → ℝ, ∫ ω, (Y ω - f ω) ^ 2 ∂μ ≤ ∫ ω, (Y ω - (f ω + ∑ i, c i * X i ω)) ^ 2 ∂μ].TFAE := by
  tfae_have 1 → 3 := by
    intro h m X hX c
    have l : MemLp (fun ω => ∑ i, c i * X i ω) 2 μ := memLp_finsetSum _ fun i _ => (hS _ (hX i)).const_mul _
    have z : ∫ ω, (Y ω - f ω) * ∑ i, c i * X i ω ∂μ = 0 := by
      simp only [mul_sum]
      rw [integral_finsetSum _ fun i _ => int_err hY hf ((hS _ (hX i)).const_mul _)]
      refine sum_eq_zero fun i _ => ?_
      have := h _ (hX i)
      simp only [Accurate] at this
      simp only [mul_left_comm _ (c i), integral_const_mul, this, mul_zero]
    have := sq_error hY hf l 1
    simp only [one_mul, z] at this
    have p : 0 ≤ ∫ ω, (∑ i, c i * X i ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    rw [this]; linarith
  tfae_have 3 → 2 := fun h X hX c => by simpa using h 1 (fun _ => X) (fun _ => hX) fun _ => c
  tfae_have 2 → 1 := by
    intro h X hX
    have := (gain_le_iff hY hf (hS X hX) le_rfl).1 fun c => sub_nonpos.2 (h X hX c)
    rw [zero_mul] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  tfae_finish

/-- **Nearly accurate means that no correction helps much.** The bound on the left is that of Definition 4.12: `f` is `(ε, X)`-accurate if and only if no multiple of `X` lowers the mean squared error by more than
`ε ^ 2` times the mean square of `f`. -/
public theorem nearly_accurate_iff (hY : MemLp Y 2 μ) (hf : MemLp f 2 μ) (hX : MemLp X 2 μ) (ε : ℝ) :
    (∫ ω, (Y ω - f ω) * X ω ∂μ) ^ 2 ≤ ε ^ 2 * (∫ ω, X ω ^ 2 ∂μ) * ∫ ω, f ω ^ 2 ∂μ ↔
      ∀ c : ℝ, ∫ ω, (Y ω - f ω) ^ 2 ∂μ - ∫ ω, (Y ω - (f ω + c * X ω)) ^ 2 ∂μ ≤ ε ^ 2 * ∫ ω, f ω ^ 2 ∂μ := by
  rw [gain_le_iff hY hf hX (mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => sq_nonneg _))]
  rw [mul_right_comm]

/-- **The best correction, and its size** (p. 23). The multiple of `X` that lowers the mean squared error most is `E[(Y − f) X] / E[X²]`. The estimate is `(ε, X)`-accurate if and only if the mean square of this correction is at most `ε ^ 2` times that of
the estimate. -/
public theorem best_correction (hY : MemLp Y 2 μ) (hf : MemLp f 2 μ) (hX : MemLp X 2 μ) (ε : ℝ) :
    (∀ c : ℝ, ∫ ω, (Y ω - (f ω + (∫ ω, (Y ω - f ω) * X ω ∂μ) / (∫ ω, X ω ^ 2 ∂μ) * X ω)) ^ 2 ∂μ ≤ ∫ ω, (Y ω - (f ω + c * X ω)) ^ 2 ∂μ) ∧
      ((∫ ω, (Y ω - f ω) * X ω ∂μ) ^ 2 ≤ ε ^ 2 * (∫ ω, X ω ^ 2 ∂μ) * ∫ ω, f ω ^ 2 ∂μ ↔
        ∫ ω, ((∫ ω, (Y ω - f ω) * X ω ∂μ) / (∫ ω, X ω ^ 2 ∂μ) * X ω) ^ 2 ∂μ ≤ ε ^ 2 * ∫ ω, f ω ^ 2 ∂μ) := by
  have x0 : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have f0 : 0 ≤ ε ^ 2 * ∫ ω, f ω ^ 2 ∂μ := mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => sq_nonneg _)
  have cs : (∫ ω, X ω ^ 2 ∂μ) = 0 → ∫ ω, (Y ω - f ω) * X ω ∂μ = 0 := fun h => by
    have := (gain_le_iff hY hf hX (r := ∫ ω, (Y ω - f ω) ^ 2 ∂μ) (integral_nonneg fun ω => sq_nonneg _)).1 fun c => sub_le_self _ (integral_nonneg fun ω => sq_nonneg _)
    rw [h, mul_zero] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  simp only [sq_error hY hf hX, mul_pow, integral_const_mul]
  generalize ∫ ω, (Y ω - f ω) * X ω ∂μ = a at cs
  generalize ∫ ω, X ω ^ 2 ∂μ = s at x0 cs
  generalize ∫ ω, f ω ^ 2 ∂μ = t at f0
  rcases x0.eq_or_lt with rfl | hs
  · simp [cs rfl, f0]
  · have e : (a / s) ^ 2 * s = a ^ 2 / s := by field_simp
    refine ⟨fun c => ?_, by rw [e, div_le_iff₀ hs, mul_right_comm]⟩
    have e' : 2 * (a / s) * a - (a / s) ^ 2 * s = a ^ 2 / s := by field_simp; ring
    have : 2 * c * a - c ^ 2 * s ≤ a ^ 2 / s := by
      rw [le_div_iff₀ hs]; nlinarith [sq_nonneg (c * s - a)]
    linarith

/-- `f` is `(ε, X)`-accurate (Definition 4.12): the mean of the error times `X` is at most the share `ε` of the sizes of `X` and `f`. -/
@[expose] public def NearlyAccurate (μ : Measure Ω) (Y f X : Ω → ℝ) (ε : ℝ) : Prop := (∫ ω, (Y ω - f ω) * X ω ∂μ) ^ 2 ≤ ε ^ 2 * (∫ ω, X ω ^ 2 ∂μ) * ∫ ω, f ω ^ 2 ∂μ

/-- **A random estimator that is nearly accurate with a high chance** (Definition 4.12). The estimator `f r` depends on a random draw `r` with the law `ρ`, and so may the set `S r` of predictors. Up to a chance of `δ` it is `(ε, X)`-accurate for all `X` in `S r`. For one predictor `X` take `S r = {X r}`. -/
@[expose] public def NearlyMultiaccurate {R : Type*} [MeasurableSpace R] (ρ : Measure R) (μ : Measure Ω) (Y : Ω → ℝ) (f : R → Ω → ℝ) (S : R → Set (Ω → ℝ)) (δ ε : ℝ) : Prop :=
  ρ {r | ¬ ∀ X ∈ S r, NearlyAccurate μ Y (f r) X ε} ≤ ENNReal.ofReal δ

/-- **What this means:** up to a chance of `δ`, no multiple of a predictor lowers the mean squared error by more than `ε ^ 2` times the size of the estimate. -/
public theorem nearlyMultiaccurate_iff {R : Type*} [MeasurableSpace R] {ρ : Measure R} (hY : MemLp Y 2 μ) {f : R → Ω → ℝ} (hf : ∀ r, MemLp (f r) 2 μ) {S : R → Set (Ω → ℝ)} (hS : ∀ r, ∀ X ∈ S r, MemLp X 2 μ) (δ ε : ℝ) :
    NearlyMultiaccurate ρ μ Y f S δ ε ↔
      ρ {r | ¬ ∀ X ∈ S r, ∀ c : ℝ, ∫ ω, (Y ω - f r ω) ^ 2 ∂μ - ∫ ω, (Y ω - (f r ω + c * X ω)) ^ 2 ∂μ ≤ ε ^ 2 * ∫ ω, f r ω ^ 2 ∂μ} ≤ ENNReal.ofReal δ := by
  have e : {r | ¬ ∀ X ∈ S r, NearlyAccurate μ Y (f r) X ε} = {r | ¬ ∀ X ∈ S r, ∀ c : ℝ, ∫ ω, (Y ω - f r ω) ^ 2 ∂μ - ∫ ω, (Y ω - (f r ω + c * X ω)) ^ 2 ∂μ ≤ ε ^ 2 * ∫ ω, f r ω ^ 2 ∂μ} := by
    ext r
    exact not_congr (forall₂_congr fun X hX => nearly_accurate_iff hY (hf r) (hS r X hX) ε)
  rw [NearlyMultiaccurate, e]

/-! ### Merging by least squares -/

variable {κ : Type*} [Fintype κ]

/-- The mean products of the predictors `g`. -/
@[expose] public noncomputable def gram (μ : Measure Ω) (g : κ → Ω → ℝ) : Matrix κ κ ℝ := Matrix.of fun i j => ∫ ω, g i ω * g j ω ∂μ

/-- `f` is the least squares estimate of `Y` from the predictors `g`, by the formula of Proposition 3.7: the coefficients are the mean products with `Y` times a pseudoinverse `N` of the Gram matrix. Of `N` only
`M N M = M` is asked. -/
@[expose] public def LeastSquares (μ : Measure Ω) (Y : Ω → ℝ) (g : κ → Ω → ℝ) (f : Ω → ℝ) : Prop :=
  ∃ N : Matrix κ κ ℝ, gram μ g * N * gram μ g = gram μ g ∧ f =ᵐ[μ] fun ω => ∑ i, ∑ j, (∫ ω, Y ω * g i ω ∂μ) * N i j * g j ω

private theorem LeastSquares.combination {g : κ → Ω → ℝ} (h : LeastSquares μ Y g f) : ∃ c : κ → ℝ, f =ᵐ[μ] fun ω => ∑ j, c j * g j ω := by
  obtain ⟨N, -, e⟩ := h
  refine ⟨fun j => ∑ i, (∫ ω, Y ω * g i ω ∂μ) * N i j, e.trans (.of_forall fun ω => ?_)⟩
  simp only [sum_mul]; exact sum_comm

/-- The least squares estimate has a finite mean square. -/
public theorem LeastSquares.memLp {g : κ → Ω → ℝ} (h : LeastSquares μ Y g f) (hg : ∀ i, MemLp (g i) 2 μ) : MemLp f 2 μ := by
  obtain ⟨c, e⟩ := h.combination
  exact (memLp_congr_ae e).2 (memLp_finsetSum _ fun j _ => (hg j).const_mul _)

/-- **Any finite list of predictors has a least squares estimate.** -/
public theorem exists_leastSquares (μ : Measure Ω) (Y : Ω → ℝ) (g : κ → Ω → ℝ) : ∃ f, LeastSquares μ Y g f := by
  classical
  let L := Matrix.toLin' (gram μ g)
  obtain ⟨s, hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨t, ht⟩ := s.exists_extend
  refine ⟨_, LinearMap.toMatrix' t, ?_, .rfl⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  ext1 v
  have a := LinearMap.congr_fun ht (L.rangeRestrict (Pi.single v 1))
  have b := congrArg Subtype.val (LinearMap.congr_fun hs (L.rangeRestrict (Pi.single v 1)))
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply, LinearMap.codRestrict_apply, LinearMap.rangeRestrict] at a b
  ext1
  simp only [LinearMap.comp_apply, LinearMap.single_apply]
  exact (congrArg L a).trans b

/-- **The least squares estimate is accurate for each of its predictors.** -/
public theorem LeastSquares.accurate {g : κ → Ω → ℝ} (h : LeastSquares μ Y g f) (hY : MemLp Y 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) (k : κ) : Accurate μ Y f (g k) := by
  classical
  obtain ⟨N, hN, e⟩ := h
  -- the combination `z` of the predictors has mean square `zᵀ M z = 0`, so it does not correlate with `Y`
  let z : κ → ℝ := fun i => (N * gram μ g) i k - (1 : Matrix κ κ ℝ) i k
  have Mz (i : κ) : ∑ j, gram μ g i j * z j = 0 := by
    have := congrFun (congrFun hN i) k
    rw [Matrix.mul_assoc, Matrix.mul_apply] at this
    simp only [z, mul_sub, sum_sub_distrib, this, ← Matrix.mul_apply, Matrix.mul_one, sub_self]
  have int (i j : κ) : Integrable (fun ω => g i ω * g j ω) μ := (hg i).integrable_mul (hg j)
  have zl : MemLp (fun ω => ∑ i, z i * g i ω) 2 μ := memLp_finsetSum _ fun i _ => (hg i).const_mul _
  have sq0 : ∫ ω, (∑ i, z i * g i ω) ^ 2 ∂μ = 0 := by
    have e (ω : Ω) : (∑ i, z i * g i ω) ^ 2 = ∑ i, ∑ j, z i * z j * (g i ω * g j ω) := by
      rw [sq, sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (int i j).const_mul _]
    refine sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (int i j).const_mul _]
    have := congrArg (z i * ·) (Mz i)
    simp only [mul_sum, mul_zero, gram, Matrix.of_apply] at this
    rw [← this]
    exact sum_congr rfl fun j _ => by rw [integral_const_mul]; ring
  have ae0 : (fun ω => ∑ i, z i * g i ω) =ᵐ[μ] 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) zl.integrable_sq).1 sq0
    filter_upwards [this] with ω h using by simpa using h
  have bz : ∑ i, (∫ ω, Y ω * g i ω ∂μ) * z i = 0 := by
    have : ∫ ω, Y ω * ∑ i, z i * g i ω ∂μ = 0 := integral_eq_zero_of_ae (by filter_upwards [ae0] with ω h using by simp [show ∑ i, z i * g i ω = 0 from h])
    simp only [mul_sum] at this
    rw [integral_finsetSum _ fun i _ => int_mul hY ((hg i).const_mul _)] at this
    rw [← this]
    exact sum_congr rfl fun i _ => by rw [← integral_mul_const]; exact integral_congr_ae (.of_forall fun ω => by ring)
  have fg : ∫ ω, f ω * g k ω ∂μ = ∑ i, (∫ ω, Y ω * g i ω ∂μ) * (N * gram μ g) i k := by
    rw [integral_congr_ae (g := fun ω => ∑ i, ∑ j, (∫ ω, Y ω * g i ω ∂μ) * N i j * (g j ω * g k ω)) (by
      filter_upwards [e] with ω h
      rw [h, sum_mul]; exact sum_congr rfl fun i _ => by rw [sum_mul]; exact sum_congr rfl fun j _ => by ring)]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (int j k).const_mul _]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (int j k).const_mul _, Matrix.mul_apply, mul_sum]
    exact sum_congr rfl fun j _ => by rw [integral_const_mul, gram, Matrix.of_apply]; ring
  have hf : MemLp f 2 μ := LeastSquares.memLp ⟨N, hN, e⟩ hg
  simp only [z, mul_sub, sum_sub_distrib, Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at bz
  simp only [Accurate, sub_mul]
  rw [integral_sub (int_mul hY (hg k)) (int_mul hf (hg k)), fg]
  linarith

/-- **Only one combination of the predictors is accurate for all of them.** Two linear combinations of the predictors `g` that are both accurate for each `g i` are equal almost surely. So the least squares estimate is the only one. -/
public theorem accurate_combination_unique {g : κ → Ω → ℝ} (hY : MemLp Y 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) {c c' : κ → ℝ} (h : ∀ k, Accurate μ Y (fun ω => ∑ j, c j * g j ω) (g k)) (h' : ∀ k, Accurate μ Y (fun ω => ∑ j, c' j * g j ω) (g k)) :
    (fun ω => ∑ j, c j * g j ω) =ᵐ[μ] fun ω => ∑ j, c' j * g j ω := by
  have l (c : κ → ℝ) : MemLp (fun ω => ∑ j, c j * g j ω) 2 μ := memLp_finsetSum _ fun j _ => (hg j).const_mul _
  set d : Ω → ℝ := fun ω => ∑ j, (c j - c' j) * g j ω with hd
  have d2 : MemLp d 2 μ := l fun j => c j - c' j
  have e (ω : Ω) : ∑ j, c j * g j ω - ∑ j, c' j * g j ω = d ω := by simp only [hd, sub_mul, sum_sub_distrib]
  have o (k : κ) : ∫ ω, d ω * g k ω ∂μ = 0 := by
    have a := h k
    have b := h' k
    unfold Accurate at a b
    have := integral_sub (int_err hY (l c') (hg k)) (int_err hY (l c) (hg k))
    rw [a, b, sub_zero] at this
    rw [← this]; exact integral_congr_ae (.of_forall fun ω => by simp only [← e]; ring)
  have z : ∫ ω, d ω ^ 2 ∂μ = 0 := by
    have : ∀ ω, d ω ^ 2 = ∑ j, (c j - c' j) * (d ω * g j ω) := fun ω => by
      rw [sq]; conv_lhs => rw [hd]
      simp only [sum_mul]; exact sum_congr rfl fun j _ => by ring
    simp only [this]
    rw [integral_finsetSum _ fun j _ => (int_mul d2 (hg j)).const_mul _]
    exact sum_eq_zero fun j _ => by rw [integral_const_mul, o, mul_zero]
  have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) d2.integrable_sq).1 z
  filter_upwards [this] with ω hω
  have : d ω = 0 := by simpa using hω
  rw [← sub_eq_zero, e, this]

/-- **The least squares estimate is the only accurate combination.** -/
public theorem LeastSquares.eq_of_accurate {g : κ → Ω → ℝ} (h : LeastSquares μ Y g f) (hY : MemLp Y 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) {c : κ → ℝ} (a : ∀ k, Accurate μ Y (fun ω => ∑ j, c j * g j ω) (g k)) :
    (fun ω => ∑ j, c j * g j ω) =ᵐ[μ] f := by
  obtain ⟨c', e⟩ := h.combination
  refine (accurate_combination_unique hY hg a fun k => ?_).trans e.symm
  refine Eq.trans (integral_congr_ae ?_) (h.accurate hY hg k)
  filter_upwards [e] with ω hω using by rw [hω]

/-- **An accurate combination is the least squares estimate.** A linear combination of the predictors that is accurate for each of them is given by the formula of Proposition 3.7. -/
public theorem LeastSquares.of_accurate {g : κ → Ω → ℝ} (hY : MemLp Y 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) {c : κ → ℝ} (e : f =ᵐ[μ] fun ω => ∑ j, c j * g j ω) (a : ∀ k, Accurate μ Y f (g k)) :
    LeastSquares μ Y g f := by
  obtain ⟨f', h⟩ := exists_leastSquares μ Y g
  have u := h.eq_of_accurate hY hg (c := c) fun k => Eq.trans (integral_congr_ae (by filter_upwards [e] with ω hω using by rw [hω])) (a k)
  obtain ⟨N, hN, e'⟩ := h
  exact ⟨N, hN, e.trans (u.trans e')⟩

variable {A : Type*}

/-- **Merging by least squares is accurate for all predictors that were used, and for all earlier estimates.** Each argument `π` gives a predictor `X π`, and `G S` is the least squares estimate from the predictors of the
arguments in `S`. -/
public theorem merge_accurate (hY : MemLp Y 2 μ) {X : A → Ω → ℝ} (hX : ∀ π, MemLp (X π) 2 μ) {G : Finset A → Ω → ℝ} (h : ∀ S : Finset A, LeastSquares μ Y (fun π : S => X π) (G S)) {S T : Finset A} (sub : S ⊆ T) :
    (∀ π ∈ T, Accurate μ Y (G T) (X π)) ∧ Accurate μ Y (G T) (G S) := by
  have a (π) (hπ : π ∈ T) : Accurate μ Y (G T) (X π) := (h T).accurate hY (fun π => hX π) ⟨π, hπ⟩
  refine ⟨a, ?_⟩
  obtain ⟨c, e⟩ := (h S).combination
  have hf := (h T).memLp fun π => hX π
  unfold Accurate
  rw [integral_congr_ae (g := fun ω => ∑ π : S, c π * ((Y ω - G T ω) * X π ω)) (by
    filter_upwards [e] with ω h
    rw [h, mul_sum]; exact sum_congr rfl fun j _ => by ring)]
  refine (integral_finsetSum _ fun (π : S) _ => (int_err hY hf (hX ↑π)).const_mul (c π)).trans ?_
  refine sum_eq_zero fun π _ => ?_
  rw [integral_const_mul, show ∫ ω, (Y ω - G T ω) * X π ω ∂μ = 0 from a π (sub π.2), mul_zero]

/-- **Merging the single estimates by least squares is self-accurate** (Proposition 3.7). Here the predictors are the estimates `G {π}` from the single arguments. -/
public theorem merge_selfAccurate (hY : MemLp Y 2 μ) {G : Finset A → Ω → ℝ} (hG : ∀ π, MemLp (G {π}) 2 μ) (h : ∀ S : Finset A, LeastSquares μ Y (fun π : S => G {↑π}) (G S)) {S T : Finset A} (sub : S ⊆ T) :
    Accurate μ Y (G T) (G S) := (merge_accurate hY hG h sub).2

/-- **More arguments never hurt, and the gain is what the estimate moves.** If the later estimate is accurate for the earlier one and for itself, the mean squared error falls by exactly the mean squared change of the
estimate. -/
public theorem error_eq_add {f f' : Ω → ℝ} (hY : MemLp Y 2 μ) (hf : MemLp f 2 μ) (hf' : MemLp f' 2 μ) (a : Accurate μ Y f' f) (a' : Accurate μ Y f' f') :
    ∫ ω, (Y ω - f ω) ^ 2 ∂μ = ∫ ω, (Y ω - f' ω) ^ 2 ∂μ + ∫ ω, (f' ω - f ω) ^ 2 ∂μ := by
  have := sq_error (X := fun ω => f ω - f' ω) hY hf' (hf.sub hf') 1
  have z : ∫ ω, (Y ω - f' ω) * (f ω - f' ω) ∂μ = 0 := by
    simp only [mul_sub]
    rw [integral_sub (int_err hY hf' hf) (int_err hY hf' hf'), show ∫ ω, (Y ω - f' ω) * f ω ∂μ = 0 from a, show ∫ ω, (Y ω - f' ω) * f' ω ∂μ = 0 from a', sub_zero]
  simp only [one_mul, z, mul_zero, sub_zero, one_pow, add_sub_cancel] at this
  rw [this]; congr 1; exact integral_congr_ae (.of_forall fun ω => by ring)

/-- **Merging estimates can lose what merging predictors keeps.** The first argument gives the noise `N`, the second the sum `Y + N`. Together they give `Y`, and the least squares estimate from both predictors has no error. But `N` alone
says nothing on `Y`, so its single estimate is `0`. The rule of Proposition 3.7 merges the single estimates, so it never uses `N`: its mean squared error is `s / (1 + s)` with `s` the mean square of the noise, where an
estimate of `0` has the error `1`. The merged estimate is self-accurate, but not accurate for `N`. -/
public theorem merged_estimates_lose [IsProbabilityMeasure μ] {N : Ω → ℝ} (hY : MemLp Y 2 μ) (hN : MemLp N 2 μ) (y : ∫ ω, Y ω ^ 2 ∂μ = 1) (yn : ∫ ω, Y ω * N ω ∂μ = 0) (n : 0 < ∫ ω, N ω ^ 2 ∂μ) :
    ∃ G : Finset (Fin 2) → Ω → ℝ, (∀ i, LeastSquares μ Y (fun _ : Unit => ![N, fun ω => Y ω + N ω] i) (G {i})) ∧
      (∀ S : Finset (Fin 2), LeastSquares μ Y (fun i : S => G {↑i}) (G S)) ∧ ∫ ω, (Y ω - G univ ω) ^ 2 ∂μ = (∫ ω, N ω ^ 2 ∂μ) / (1 + ∫ ω, N ω ^ 2 ∂μ) ∧
      ¬ Accurate μ Y (G univ) N ∧ ∀ f, LeastSquares μ Y ![N, fun ω => Y ω + N ω] f → ∫ ω, (Y ω - f ω) ^ 2 ∂μ = 0 := by
  obtain ⟨s, hs⟩ : ∃ s, s = ∫ ω, N ω ^ 2 ∂μ := ⟨_, rfl⟩
  rw [← hs] at n ⊢
  have s1 : 1 + s ≠ 0 := by positivity
  -- all mean products of combinations of `Y` and `N`
  have q (a b c d : ℝ) : ∫ ω, (a * Y ω + b * N ω) * (c * Y ω + d * N ω) ∂μ = a * c + b * d * s := by
    have i1 : Integrable (fun ω => a * c * Y ω ^ 2) μ := hY.integrable_sq.const_mul _
    have i2 : Integrable (fun ω => (a * d + b * c) * (Y ω * N ω)) μ := (hY.integrable_mul hN).const_mul _
    have i3 : Integrable (fun ω => b * d * N ω ^ 2) μ := hN.integrable_sq.const_mul _
    have i12 : Integrable (fun ω => a * c * Y ω ^ 2 + (a * d + b * c) * (Y ω * N ω)) μ := i1.add i2
    rw [integral_congr_ae (g := fun ω => a * c * Y ω ^ 2 + (a * d + b * c) * (Y ω * N ω) + b * d * N ω ^ 2) (.of_forall fun ω => by ring),
      integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, y, yn, ← hs]
    ring
  let g : Ω → ℝ := fun ω => 1 / (1 + s) * (Y ω + N ω)
  let G : Finset (Fin 2) → Ω → ℝ := fun S => if 1 ∈ S then g else 0
  have G0 : G {0} = 0 := by simp [G]
  have G1 : G {1} = g := by simp [G]
  have gg : ∫ ω, g ω * g ω ∂μ = 1 / (1 + s) := by
    have := q (1 / (1 + s)) (1 / (1 + s)) (1 / (1 + s)) (1 / (1 + s))
    rw [integral_congr_ae (g := fun ω => (1 / (1 + s) * Y ω + 1 / (1 + s) * N ω) * (1 / (1 + s) * Y ω + 1 / (1 + s) * N ω)) (.of_forall fun ω => by simp only [g]; ring), this]; field_simp
  have Yg : ∫ ω, Y ω * g ω ∂μ = 1 / (1 + s) := by
    have := q 1 0 (1 / (1 + s)) (1 / (1 + s))
    rw [integral_congr_ae (g := fun ω => (1 * Y ω + 0 * N ω) * (1 / (1 + s) * Y ω + 1 / (1 + s) * N ω)) (.of_forall fun ω => by simp only [g]; ring), this]; ring
  refine ⟨G, fun i => ?_, fun S => ?_, ?_, ?_, fun f hf => ?_⟩
  · fin_cases i
    · have e : ∫ ω, N ω * N ω ∂μ = s := by rw [hs]; exact integral_congr_ae (.of_forall fun ω => by ring)
      refine ⟨Matrix.of fun _ _ => 1 / s, ?_, .of_forall fun ω => ?_⟩
      · ext i j; simp [gram, Matrix.mul_apply, e, n.ne']
      · simp [G0, yn]
    · have e : ∫ ω, (Y ω + N ω) * (Y ω + N ω) ∂μ = 1 + s := by simpa using q 1 1 1 1
      have e' : ∫ ω, Y ω * (Y ω + N ω) ∂μ = 1 := by simpa using q 1 0 1 1
      refine ⟨Matrix.of fun _ _ => 1 / (1 + s), ?_, .of_forall fun ω => ?_⟩
      · ext i j; simp [gram, Matrix.mul_apply, e, s1]
      · simp [G1, g, e']
  · let e : S → ℝ := fun i => if (i : Fin 2) = 1 then 1 else 0
    let w : ℝ := if 1 ∈ S then 1 else 0
    have Ge (i : S) (ω : Ω) : G {↑i} ω = e i * g ω := by
      by_cases h : (i : Fin 2) = 1
      · simp [G, e, h]
      · simp [G, e, h, Ne.symm h]
    have ee : ∑ i, e i * e i = w := by
      by_cases h1 : 1 ∈ S
      · rw [sum_eq_single ⟨1, h1⟩ (fun x _ hx => by simp [e, show (x : Fin 2) ≠ 1 from fun h => hx (Subtype.ext h)]) (by simp)]; simp [e, w, h1]
      · simp only [w, if_neg h1]
        exact sum_eq_zero fun i _ => by simp [e, show (i : Fin 2) ≠ 1 from fun h => h1 (h ▸ i.2)]
    have ew (i : S) : e i * w = e i := by
      by_cases h : (i : Fin 2) = 1
      · simp [w, show 1 ∈ S from h ▸ i.2]
      · simp [e, h]
    have M (i j : S) : gram μ (fun i : S => G {↑i}) i j = e i * e j * (1 / (1 + s)) := by
      rw [← gg, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ω => by simp only [Ge]; ring)
    refine ⟨Matrix.of fun i j => e i * e j * (1 + s), ?_, .of_forall fun ω => ?_⟩
    · ext i j
      have r (x y : S) : e i * e y * (1 / (1 + s)) * (e y * e x * (1 + s)) * (e x * e j * (1 / (1 + s))) = e i * e j * (1 / (1 + s)) * (e x * e x) * (e y * e y) := by field_simp
      simp only [Matrix.mul_apply, M, Matrix.of_apply, sum_mul, r, ← mul_sum, ee]
      calc ∑ x, e i * e j * (1 / (1 + s)) * (e x * e x) * w = ∑ x, e i * e j * (1 / (1 + s)) * (e x * e x) := sum_congr rfl fun x _ => by linear_combination e j * (1 / (1 + s)) * (e x * e x) * ew i
        _ = e i * e j * (1 / (1 + s)) := by rw [← mul_sum, ee]; linear_combination e j * (1 / (1 + s)) * ew i
    · have r (i j : S) : (∫ ω, Y ω * G {↑i} ω ∂μ) * (e i * e j * (1 + s)) * G {↑j} ω = g ω * (e j * e j) * (e i * e i) := by
        rw [show ∫ ω, Y ω * G {↑i} ω ∂μ = e i * (1 / (1 + s)) by
          rw [← Yg, ← integral_const_mul]; exact integral_congr_ae (.of_forall fun ω => by simp only [Ge]; ring), Ge]
        field_simp
      change G S ω = ∑ i : S, ∑ j : S, (∫ ω, Y ω * G {↑i} ω ∂μ) * (e i * e j * (1 + s)) * G {↑j} ω
      simp only [r, ← mul_sum, ← sum_mul, ee]
      by_cases h1 : 1 ∈ S <;> simp [G, w, h1]
  · have := q (1 - 1 / (1 + s)) (-(1 / (1 + s))) (1 - 1 / (1 + s)) (-(1 / (1 + s)))
    rw [integral_congr_ae (g := fun ω => ((1 - 1 / (1 + s)) * Y ω + -(1 / (1 + s)) * N ω) * ((1 - 1 / (1 + s)) * Y ω + -(1 / (1 + s)) * N ω))
      (.of_forall fun ω => by simp only [G, mem_univ, if_true, g]; ring), this]
    field_simp; ring
  · have := q (1 - 1 / (1 + s)) (-(1 / (1 + s))) 0 1
    unfold Accurate
    rw [integral_congr_ae (g := fun ω => ((1 - 1 / (1 + s)) * Y ω + -(1 / (1 + s)) * N ω) * (0 * Y ω + 1 * N ω)) (.of_forall fun ω => by simp only [G, mem_univ, if_true, g]; ring), this]
    have : 0 < 1 / (1 + s) * s := by positivity
    linarith
  · have L : ∀ i, MemLp (![N, fun ω => Y ω + N ω] i) 2 μ := by intro i; fin_cases i; exacts [hN, hY.add hN]
    have f2 := hf.memLp L
    have a0 := hf.accurate hY L 0
    have a1 := hf.accurate hY L 1
    obtain ⟨c, e⟩ := hf.combination
    simp only [Accurate, Matrix.cons_val_zero, Matrix.cons_val_one] at a0 a1
    have i0 : Integrable (fun ω => (Y ω - f ω) * N ω) μ := (hY.sub f2).integrable_mul hN
    have i1 : Integrable (fun ω => (Y ω - f ω) * (Y ω + N ω)) μ := (hY.sub f2).integrable_mul (hY.add hN)
    rw [integral_congr_ae (g := fun ω => (1 - c 1) * ((Y ω - f ω) * (Y ω + N ω)) - (1 + c 0) * ((Y ω - f ω) * N ω)) (by
      filter_upwards [e] with ω h
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      rw [h]; ring), integral_sub (i1.const_mul _) (i0.const_mul _), integral_const_mul, integral_const_mul, a0, a1]
    ring

/-! ### Partial sums of products of independent factors -/

variable {ξ : κ → Ω → ℝ}

/-- A sum of products: each set of indices in `S` stands for the product of its factors. -/
@[expose] public def partialSum (ξ : κ → Ω → ℝ) (S : Finset (Finset κ)) (ω : Ω) : ℝ := ∑ p ∈ S, ∏ e ∈ p, ξ e ω

/-- Independent factors with mean `0` and mean square `1`, such as standard normal ones. -/
public structure Standard (μ : Measure Ω) (ξ : κ → Ω → ℝ) : Prop where
  measurable : ∀ e, Measurable (ξ e)
  indep : iIndepFun ξ μ
  mean : ∀ e, ∫ ω, ξ e ω ∂μ = 0
  sq : ∀ e, ∫ ω, ξ e ω ^ 2 ∂μ = 1

omit [Fintype κ] in
/-- Some of the factors, each once, are again independent with mean `0` and mean square `1`. -/
public theorem Standard.precomp {κ' : Type*} (h : Standard μ ξ) {g : κ' → κ} (hg : Function.Injective g) : Standard μ fun e => ξ (g e) :=
  ⟨fun e => h.measurable (g e), h.indep.precomp hg, fun e => h.mean (g e), fun e => h.sq (g e)⟩

private theorem integral_products [DecidableEq κ] [IsProbabilityMeasure μ] (h : Standard μ ξ) (p q : Finset κ) : ∫ ω, (∏ e ∈ p, ξ e ω) * ∏ e ∈ q, ξ e ω ∂μ = if p = q then 1 else 0 := by
  let φ : κ → ℝ → ℝ := fun e x => (if e ∈ p then x else 1) * if e ∈ q then x else 1
  have mφ (e) : Measurable (φ e) := by simp only [φ]; split_ifs <;> fun_prop
  have a (ω : Ω) : (∏ e ∈ p, ξ e ω) * ∏ e ∈ q, ξ e ω = ∏ e, φ e (ξ e ω) := by simp only [φ, prod_mul_distrib, prod_ite_mem, univ_inter]
  simp only [a]
  rw [h.indep.integral_fun_prod_comp (fun e => (h.measurable e).aemeasurable) fun e => (mφ e).aestronglyMeasurable]
  have b (e) : ∫ ω, φ e (ξ e ω) ∂μ = if (e ∈ p ↔ e ∈ q) then 1 else 0 := by
    by_cases x : e ∈ p <;> by_cases y : e ∈ q <;> simp [φ, x, y, h.mean]
    simpa [sq] using h.sq e
  simp only [b]
  split_ifs with pq
  · simp [pq]
  · obtain ⟨e, he⟩ : ∃ e, ¬(e ∈ p ↔ e ∈ q) := by by_contra n; push Not at n; exact pq (Finset.ext n)
    exact prod_eq_zero (mem_univ e) (if_neg he)

private theorem memLp_product [IsProbabilityMeasure μ] (h : Standard μ ξ) (p : Finset κ) : MemLp (fun ω => ∏ e ∈ p, ξ e ω) 2 μ := by
  classical
  refine (memLp_two_iff_integrable_sq (Finset.measurable_prod _ fun e _ => h.measurable e).aestronglyMeasurable).2 (.of_integral_ne_zero ?_)
  have := integral_products h p p
  simp only [if_true, ← sq] at this
  rw [this]; exact one_ne_zero

/-- Partial sums have a finite mean square. -/
public theorem memLp_partialSum [IsProbabilityMeasure μ] (h : Standard μ ξ) (S : Finset (Finset κ)) : MemLp (partialSum ξ S) 2 μ :=
  memLp_finsetSum _ fun p _ => memLp_product h p

/-- **The mean product of two partial sums is the number of products that they share** (Claim 4.6). -/
public theorem integral_partialSum_mul [DecidableEq κ] [IsProbabilityMeasure μ] (h : Standard μ ξ) (S T : Finset (Finset κ)) : ∫ ω, partialSum ξ S ω * partialSum ξ T ω ∂μ = #(S ∩ T) := by
  simp only [partialSum, sum_mul_sum]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => int_mul (memLp_product h p) (memLp_product h q)]
  rw [sum_congr rfl fun p _ => (integral_finsetSum _ fun q _ => int_mul (memLp_product h p) (memLp_product h q)).trans (sum_congr rfl fun q _ => integral_products h p q)]
  simp only [sum_ite_eq, ← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]

/-- **A partial sum is accurate for each of its own parts** (Claim 4.5). `T` holds all products, and the estimate adds up those in `S`. It is accurate for each sum over a part `U` of `S`, so also for itself, and for `1` if
no product is empty. -/
public theorem partialSum_accurate [IsProbabilityMeasure μ] (h : Standard μ ξ) {S T U : Finset (Finset κ)} (hS : S ⊆ T) (hU : U ⊆ S) : Accurate μ (partialSum ξ T) (partialSum ξ S) (partialSum ξ U) := by
  classical
  unfold Accurate
  simp only [sub_mul]
  rw [integral_sub (int_mul (memLp_partialSum h T) (memLp_partialSum h U)) (int_mul (memLp_partialSum h S) (memLp_partialSum h U)), integral_partialSum_mul h, integral_partialSum_mul h,
    inter_eq_right.2 hU, inter_eq_right.2 (hU.trans hS), sub_self]

/-- A partial sum has the right mean, if no product is empty. -/
public theorem partialSum_accurate_one [IsProbabilityMeasure μ] (h : Standard μ ξ) {S T : Finset (Finset κ)} (hS : ∅ ∉ S) (hT : ∅ ∉ T) : Accurate μ (partialSum ξ T) (partialSum ξ S) fun _ => 1 := by
  classical
  have one : (fun _ : Ω => (1 : ℝ)) = partialSum ξ {∅} := by funext ω; simp [partialSum]
  unfold Accurate
  rw [one]
  simp only [sub_mul]
  rw [integral_sub (int_mul (memLp_partialSum h T) (memLp_partialSum h _)) (int_mul (memLp_partialSum h S) (memLp_partialSum h _)), integral_partialSum_mul h, integral_partialSum_mul h,
    inter_singleton_of_notMem hT, inter_singleton_of_notMem hS, sub_self]

/-- **The mean squared error of a partial sum is the number of products that it leaves out.** So each product that is added lowers it by the same amount, whichever it is. -/
public theorem partialSum_error [DecidableEq κ] [IsProbabilityMeasure μ] (h : Standard μ ξ) {S T : Finset (Finset κ)} (hS : S ⊆ T) : ∫ ω, (partialSum ξ T ω - partialSum ξ S ω) ^ 2 ∂μ = #(T \ S) := by
  have e (ω : Ω) : partialSum ξ T ω - partialSum ξ S ω = partialSum ξ (T \ S) ω := by simp only [partialSum]; rw [← sum_sdiff hS]; ring
  simp only [e, sq]
  rw [integral_partialSum_mul h, inter_self]

open Classical in
/-- The pairings of `n` things: sets of pairs of different things, with each thing in exactly one pair (Definition 4.1). -/
public noncomputable def pairings (n : ℕ) : Finset (Finset (Sym2 (Fin n))) := univ.filter fun p => (∀ e ∈ p, ¬ e.IsDiag) ∧ ∀ i, ∃! e, e ∈ p ∧ i ∈ e

/-- What a set of pairs must do to be a pairing. -/
public theorem mem_pairings {n : ℕ} {p : Finset (Sym2 (Fin n))} : p ∈ pairings n ↔ (∀ e ∈ p, ¬ e.IsDiag) ∧ ∀ i, ∃! e, e ∈ p ∧ i ∈ e := by simp [pairings]

/-- The hafnian: the sum over all pairings of the product of the entries at the pairs. For a covariance matrix it is the mean of the product of the coordinates of a normal vector with mean `0` (Isserlis, `AISafetyAtlas.Learning.Isserlis`). -/
@[expose] public noncomputable def hafnian {n : ℕ} (ξ : Sym2 (Fin n) → Ω → ℝ) : Ω → ℝ := partialSum ξ (pairings n)

/-- **Claims 4.5 and 4.6 as printed.** The entries of a symmetric matrix off the diagonal are independent with mean `0` and mean square `1`. Nothing is asked of the entries on the diagonal, which print makes large enough for a covariance matrix. The
sum over any set `S` of pairings is an estimate of the hafnian that is accurate for `1` and for itself, and its mean product with the sum over a set `S'` of pairings is the number of pairings in both. -/
public theorem hafnian_accurate {n : ℕ} (hn : 0 < n) [IsProbabilityMeasure μ] {ξ : Sym2 (Fin n) → Ω → ℝ} (h : Standard μ fun e : {e : Sym2 (Fin n) // ¬ e.IsDiag} => ξ e) {S S' : Finset (Finset (Sym2 (Fin n)))} (hS : S ⊆ pairings n)
    (hS' : S' ⊆ pairings n) :
    Accurate μ (hafnian ξ) (partialSum ξ S) (fun _ => 1) ∧ Accurate μ (hafnian ξ) (partialSum ξ S) (partialSum ξ S) ∧ ∫ ω, partialSum ξ S ω * partialSum ξ S' ω ∂μ = #(S ∩ S') := by
  classical
  let r : Finset (Sym2 (Fin n)) → Finset {e : Sym2 (Fin n) // ¬ e.IsDiag} := Finset.subtype _
  have back {p} (hp : p ∈ pairings n) : (r p).map (Function.Embedding.subtype _) = p := subtype_map_of_mem (mem_pairings.1 hp).1
  have inj {T : Finset (Finset (Sym2 (Fin n)))} (hT : T ⊆ pairings n) : Set.InjOn r T := fun p hp q hq hpq => by rw [← back (hT hp), ← back (hT hq), hpq]
  have key {T : Finset (Finset (Sym2 (Fin n)))} (hT : T ⊆ pairings n) : partialSum ξ T = partialSum (fun e : {e : Sym2 (Fin n) // ¬ e.IsDiag} => ξ e) (T.image r) := by
    funext ω
    simp only [partialSum]
    rw [sum_image (inj hT)]
    refine sum_congr rfl fun p hp => ?_
    conv_lhs => rw [← back (hT hp), prod_map]
    rfl
  have e : ∅ ∉ (pairings n).image r := fun m => by
    obtain ⟨p, hp, hr⟩ := mem_image.1 m
    have := back hp
    rw [hr, map_empty] at this
    obtain ⟨x, hx, -⟩ := (mem_pairings.1 hp).2 ⟨0, hn⟩
    exact absurd (this ▸ hx.1) (notMem_empty x)
  have sub : S.image r ⊆ (pairings n).image r := image_subset_image hS
  rw [hafnian, key hS, key hS', key subset_rfl]
  refine ⟨partialSum_accurate_one h (fun m => e (sub m)) e, partialSum_accurate h sub subset_rfl, ?_⟩
  rw [integral_partialSum_mul h, ← image_inter_of_injOn _ _ (by rw [← coe_union]; exact inj (union_subset hS hS')), card_image_of_injOn (inj (inter_subset_left.trans hS))]

/-! ### Estimates that average over what is not known -/

/-- **Averaging over a symmetry of the law is accurate for all that the symmetry keeps.** The law does not change under any of the maps `T g`, and the estimate is the mean of `Y` over them. -/
public theorem accurate_of_average {G : Type*} [Fintype G] [Nonempty G] {T : G → Ω → Ω} (hT : ∀ g, MeasurePreserving (T g) μ μ) (hX : ∀ g ω, X (T g ω) = X ω) (hi : Integrable (fun ω => Y ω * X ω) μ) :
    Accurate μ Y (fun ω => (∑ g, Y (T g ω)) / Fintype.card G) X := by
  have i (g : G) : Integrable (fun ω => Y (T g ω) * X ω) μ := by
    have := (hT g).integrable_comp_of_integrable hi
    simpa only [Function.comp_def, hX] using this
  have e (g : G) : ∫ ω, Y (T g ω) * X ω ∂μ = ∫ ω, Y ω * X ω ∂μ := by
    have := integral_map (μ := μ) (φ := T g) (hT g).measurable.aemeasurable (f := fun ω => Y ω * X ω) (by rw [(hT g).map_eq]; exact hi.aestronglyMeasurable)
    rw [(hT g).map_eq] at this
    simpa only [hX] using this.symm
  have c : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have i' : Integrable (fun ω => (∑ g, Y (T g ω) * X ω) / Fintype.card G) μ := (integrable_finsetSum _ fun g _ => i g).div_const _
  unfold Accurate
  rw [integral_congr_ae (g := fun ω => Y ω * X ω - (∑ g, Y (T g ω) * X ω) / Fintype.card G) (.of_forall fun ω => by simp only [← sum_mul]; ring),
    integral_sub hi i', integral_div, integral_finsetSum _ fun g _ => i g]
  simp only [e, sum_const, card_univ, nsmul_eq_mul]
  field_simp; ring

variable {n : ℕ}

/-- The permanent of the matrix with the entries `a`. -/
@[expose] public def permanent (a : Fin n → Fin n → ℝ) : ℝ := (Matrix.of a).permanent

/-- The row sum estimate of the permanent: `n! / n ^ n` times the product of the sums of the rows. -/
@[expose] public noncomputable def rowSum (a : Fin n → Fin n → ℝ) : ℝ := n.factorial / (n : ℝ) ^ n * ∏ i, ∑ j, a i j

/-- The matrix sum estimate of the permanent: `n! / n ^ (2 n)` times the `n`-th power of the sum of all entries. -/
@[expose] public noncomputable def matrixSum (a : Fin n → Fin n → ℝ) : ℝ := n.factorial / (n : ℝ) ^ (2 * n) * (∑ i, ∑ j, a i j) ^ n

private theorem sum_perm (f : Fin n → ℝ) (k : Fin n) : ∑ t : Equiv.Perm (Fin n), f (t k) = n.factorial / n * ∑ j, f j := by
  have e (k' : Fin n) : ∑ t : Equiv.Perm (Fin n), f (t k') = ∑ t : Equiv.Perm (Fin n), f (t k) := by
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap k k')) fun t => f (t k)]
    exact sum_congr rfl fun t _ => by simp
  have s : ∑ k' : Fin n, ∑ t : Equiv.Perm (Fin n), f (t k') = n.factorial * ∑ j, f j := by
    rw [sum_comm, sum_congr rfl fun t _ => Equiv.sum_comp t f]; simp [Fintype.card_perm]
  simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos k).ne'
  field_simp; linarith

/-- The row sum estimate is the mean of the permanent over all shuffles of each row. -/
public theorem rowSum_eq (a : Fin n → Fin n → ℝ) :
    rowSum a = (∑ τ : Fin n → Equiv.Perm (Fin n), permanent fun i j => a i (τ i j)) / Fintype.card (Fin n → Equiv.Perm (Fin n)) := by
  have p (b : Fin n → Fin n → ℝ) : permanent b = ∑ σ : Equiv.Perm (Fin n), ∏ i, b i (σ i) := by
    rw [permanent, ← Matrix.permanent_transpose]; rfl
  simp only [p]
  rw [sum_comm]
  have e (σ : Equiv.Perm (Fin n)) : ∑ τ : Fin n → Equiv.Perm (Fin n), ∏ i, a i (τ i (σ i)) = ∏ i, (n.factorial / n * ∑ j, a i j) := by
    rw [prod_congr rfl fun i _ => (sum_perm (a i) (σ i)).symm, prod_univ_sum, Fintype.piFinset_univ]
  simp only [e, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, prod_mul_distrib, prod_const, Fintype.card_pi, rowSum, Nat.cast_pow]
  have : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [div_pow]; field_simp

/-- **The row sum estimate is accurate for all that only depends on what is in each row, and not on the order** (Claim 5.1). The law of the matrix is any that does not change if a row is shuffled. In particular the estimate is accurate
for `1`, for itself and for the matrix sum estimate, if these have finite mean products with the permanent. -/
public theorem rowSum_accurate {ν : Measure (Fin n → Fin n → ℝ)} (hν : ∀ τ : Fin n → Equiv.Perm (Fin n), MeasurePreserving (fun a i j => a i (τ i j)) ν ν) {X : (Fin n → Fin n → ℝ) → ℝ}
    (hX : ∀ (τ : Fin n → Equiv.Perm (Fin n)) a, X (fun i j => a i (τ i j)) = X a) (hi : Integrable (fun a => permanent a * X a) ν) : Accurate ν permanent rowSum X := by
  have := accurate_of_average (Y := permanent) hν hX hi
  rwa [show rowSum = _ from funext rowSum_eq]

/-- The estimates of the permanent that are used here do not change if a row is shuffled. -/
public theorem rowSum_shuffle (τ : Fin n → Equiv.Perm (Fin n)) (a : Fin n → Fin n → ℝ) :
    rowSum (fun i j => a i (τ i j)) = rowSum a ∧ matrixSum (fun i j => a i (τ i j)) = matrixSum a := by
  have (i : Fin n) : ∑ j, a i (τ i j) = ∑ j, a i j := Equiv.sum_comp (τ i) (a i)
  simp [rowSum, matrixSum, this]

/-- The column sum estimate of the permanent: `n! / n ^ n` times the product of the sums of the columns. -/
@[expose] public noncomputable def colSum (a : Fin n → Fin n → ℝ) : ℝ := n.factorial / (n : ℝ) ^ n * ∏ j, ∑ i, a i j

private theorem permanent_flip (a : Fin n → Fin n → ℝ) : permanent (fun i j => a j i) = permanent a := Matrix.permanent_transpose (Matrix.of a)

/-- **The column sum estimate is accurate for all that only depends on what is in each column, and not on the order** (Claim 5.1). The law of the matrix is any that does not change if a column is shuffled. -/
public theorem colSum_accurate {ν : Measure (Fin n → Fin n → ℝ)} (hν : ∀ τ : Fin n → Equiv.Perm (Fin n), MeasurePreserving (fun a i j => a (τ j i) j) ν ν) {X : (Fin n → Fin n → ℝ) → ℝ}
    (hX : ∀ (τ : Fin n → Equiv.Perm (Fin n)) a, X (fun i j => a (τ j i) j) = X a) (hi : Integrable (fun a => permanent a * X a) ν) : Accurate ν permanent colSum X := by
  have e (a : Fin n → Fin n → ℝ) : colSum a = (∑ τ : Fin n → Equiv.Perm (Fin n), permanent fun i j => a (τ j i) j) / Fintype.card (Fin n → Equiv.Perm (Fin n)) := by
    have := rowSum_eq fun i j => a j i
    simp only [← permanent_flip fun i j => a (_ : Fin n) j]
    exact this
  rw [show colSum = _ from funext e]
  exact accurate_of_average hν hX hi

/-- The column sum estimate and the matrix sum estimate do not change if a column is shuffled. -/
public theorem colSum_shuffle (τ : Fin n → Equiv.Perm (Fin n)) (a : Fin n → Fin n → ℝ) :
    colSum (fun i j => a (τ j i) j) = colSum a ∧ matrixSum (fun i j => a (τ j i) j) = matrixSum a := by
  have (j : Fin n) : ∑ i, a (τ j i) j = ∑ i, a i j := Equiv.sum_comp (τ j) fun i => a i j
  refine ⟨by simp only [colSum, this], ?_⟩
  simp only [matrixSum]
  rw [sum_comm, sum_congr rfl fun j _ => this j, sum_comm]

end AISafetyAtlas.Learning.AccurateEstimates

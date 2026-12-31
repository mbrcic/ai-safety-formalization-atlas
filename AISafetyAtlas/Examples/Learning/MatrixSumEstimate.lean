module

public import AISafetyAtlas.Examples.Learning.AccurateEstimates
public import AISafetyAtlas.Learning.MatrixSumEstimate

import Mathlib.Tactic

/-!
# Examples: the matrix sum estimate of the permanent

* `standardNormal_pi` -- independent standard normal entries, as a product of Gaussians.
* `fourth_moment` -- `E[X⁴] = 3` for a standard normal `X`.
* `two_by_two` -- for `2 × 2` matrices the estimate is neither self-accurate nor `1`-accurate, and equation (15) is accurate.
* `two_by_two_means` -- the means for `2 × 2` matrices: `E[perm · S²] = 4`, `E[perm] = 0`, `E[S⁴] = 48`.
* `three_by_three` -- for `3 × 3` matrices it is `1`-accurate but not self-accurate.
* `single_entry_negative`, `signed_entries_negative` -- equation (16) is negative on a single entry `1` for every odd `n ≥ 3`, and on
  a `3 × 3` matrix with entries `5` and `−1`.
* `normal_msOLS_leastSquares` -- equation (15) is the least squares estimate from `1` and the matrix sum estimate.
* `signs_row_col` -- the merge of the row sum and column sum estimates for a matrix of independent fair signs.
* `merge_three` -- the merges for `3 × 3` normal matrices, where equation (16) as printed is not accurate for the row sum estimate.
* `merge_single_entry` -- footnote 26 for the merge that is accurate.
-/

namespace AISafetyAtlas.Examples.Learning.MatrixSumEstimate

open AISafetyAtlas.Learning AISafetyAtlas.Learning.MatrixSumEstimate MeasureTheory ProbabilityTheory

/-- `n × n` independent standard normal numbers. -/
public noncomputable def normalEntries (n : ℕ) : Measure (Fin n × Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- The entries of a sample from `normalEntries n` are independent standard normal numbers. -/
public theorem standardNormal_pi (n : ℕ) : StandardNormal (normalEntries n) fun x i j => x (i, j) where
  law e := ⟨(measurable_pi_apply e).aemeasurable, (measurePreserving_eval (fun _ : Fin n × Fin n => gaussianReal 0 1) e).map_eq⟩
  indep := iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id

/-- **The fourth moment of a standard normal number is `3`.** -/
public theorem fourth_moment : ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h := AISafetyAtlas.Learning.MatrixSumEstimate.integral_pow_of_hasGaussianLaw (Y := id) (μ := gaussianReal 0 1)
    IsGaussian.hasGaussianLaw_id (by simp [integral_id_gaussianReal]) 4
  rw [variance_id_gaussianReal, show 4 = 2 * 2 by rfl, pairCount_even] at h
  simpa [Nat.doubleFactorial] using h

/-- **`2 × 2` matrices.** The matrix sum estimate is neither self-accurate nor `1`-accurate, and equation (15) is accurate for `1`, for the estimate and for
itself. -/
public theorem two_by_two :
    ¬ AccurateEstimates.Accurate (normalEntries 2) (fun x => AccurateEstimates.permanent fun i j => x (i, j)) (fun x => AccurateEstimates.matrixSum fun i j => x (i, j))
        (fun x => AccurateEstimates.matrixSum fun i j => x (i, j)) ∧
      ¬ AccurateEstimates.Accurate (normalEntries 2) (fun x => AccurateEstimates.permanent fun i j => x (i, j)) (fun x => AccurateEstimates.matrixSum fun i j => x (i, j))
        (fun _ => 1) ∧
      AccurateEstimates.Accurate (normalEntries 2) (fun x => AccurateEstimates.permanent fun i j => x (i, j)) (fun x => msOLS fun i j => x (i, j))
        (fun x => msOLS fun i j => x (i, j)) := by
  refine ⟨fun h => ?_, fun h => ?_, (AISafetyAtlas.Learning.MatrixSumEstimate.msOLS_accurate (standardNormal_pi 2) (by norm_num)).2.2⟩
  · have := (AISafetyAtlas.Learning.MatrixSumEstimate.matrixSum_selfAccurate_iff (standardNormal_pi 2)).1 h
    omega
  · rcases (AISafetyAtlas.Learning.MatrixSumEstimate.matrixSum_accurate_one_iff (standardNormal_pi 2)).1 h with h | h
    · omega
    · exact absurd h (by decide)

/-- **The means for `2 × 2` matrices.** `E[perm · S²] = 4`, `E[perm] = 0` and `E[S⁴] = 48`, where `S` is the sum of the four entries; the estimate is never
negative. -/
public theorem two_by_two_means :
    ∫ x, (AccurateEstimates.permanent fun i j => x (i, j)) * entrySum (fun i j => x (i, j)) ^ 2 ∂normalEntries 2 = 4 ∧
      ∫ x, AccurateEstimates.permanent (fun i j => x (i, j)) ∂normalEntries 2 = 0 ∧
      ∫ x, entrySum (fun i j => x (i, j)) ^ 4 ∂normalEntries 2 = 48 ∧
      ∀ x : Fin 2 × Fin 2 → ℝ, 0 ≤ AccurateEstimates.matrixSum fun i j => x (i, j) := by
  refine ⟨?_, AISafetyAtlas.Learning.MatrixSumEstimate.integral_permanent (standardNormal_pi 2) (by norm_num), ?_,
    fun x => AISafetyAtlas.Learning.MatrixSumEstimate.matrixSum_nonneg (by decide) _⟩
  · rw [AISafetyAtlas.Learning.MatrixSumEstimate.integral_permanent_mul_pow (standardNormal_pi 2)]; norm_num [Nat.factorial]
  · rw [AISafetyAtlas.Learning.MatrixSumEstimate.integral_entrySum_pow (standardNormal_pi 2), show 4 = 2 * 2 by rfl, pairCount_even]
    norm_num [Nat.doubleFactorial]

/-- **`3 × 3` matrices.** The matrix sum estimate is `1`-accurate but not self-accurate. -/
public theorem three_by_three :
    AccurateEstimates.Accurate (normalEntries 3) (fun x => AccurateEstimates.permanent fun i j => x (i, j)) (fun x => AccurateEstimates.matrixSum fun i j => x (i, j))
        (fun _ => 1) ∧
      ¬ AccurateEstimates.Accurate (normalEntries 3) (fun x => AccurateEstimates.permanent fun i j => x (i, j))
        (fun x => AccurateEstimates.matrixSum fun i j => x (i, j)) (fun x => AccurateEstimates.matrixSum fun i j => x (i, j)) := by
  refine ⟨(AISafetyAtlas.Learning.MatrixSumEstimate.matrixSum_accurate_one_iff (standardNormal_pi 3)).2 (Or.inr (by decide)), fun h => ?_⟩
  have := (AISafetyAtlas.Learning.MatrixSumEstimate.matrixSum_selfAccurate_iff (standardNormal_pi 3)).1 h
  omega

/-- **Footnote 26 as printed**: for every odd `n ≥ 3`, the matrix with a single entry `1` gets a negative estimate from equation (16). -/
public theorem single_entry_negative {n : ℕ} (hodd : ¬ Even n) (hn : 2 ≤ n) :
    AISafetyAtlas.Learning.MatrixSumEstimate.rowColMs
      (fun i j : Fin n => if i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩ then (1 : ℝ) else 0) < 0 :=
  AISafetyAtlas.Learning.MatrixSumEstimate.rowColMs_neg hodd hn (i₀ := ⟨1, by omega⟩) (j₀ := ⟨1, by omega⟩)
    (fun j => by simp [Fin.ext_iff]) (fun i => by simp [Fin.ext_iff])
    (by simp [ite_and])

/-- **A matrix with a negative entry**, outside print's nonnegative matrices: entries `5` and `−1`, sum `4`. -/
public theorem signed_entries_negative :
    AISafetyAtlas.Learning.MatrixSumEstimate.rowColMs
      (fun i j : Fin 3 => if i = 1 ∧ j = 1 then (5 : ℝ) else if i = 1 ∧ j = 2 then -1 else 0) < 0 :=
  AISafetyAtlas.Learning.MatrixSumEstimate.rowColMs_neg (n := 3) (by decide) (by norm_num) (i₀ := 0) (j₀ := 0)
    (fun j => by simp) (fun i => by fin_cases i <;> simp) (by simp [Fin.sum_univ_succ])

/-! ### Merges -/

/-- **Equation (15) is the least squares estimate** from `1` and the matrix sum estimate, for standard normal entries and `n ≥ 1`. -/
public theorem normal_msOLS_leastSquares {n : ℕ} (hn : 1 ≤ n) :
    AccurateEstimates.LeastSquares (normalEntries n) (fun x => AccurateEstimates.permanent fun i j => x (i, j))
      ![fun _ => 1, fun x => AccurateEstimates.matrixSum fun i j => x (i, j)] (fun x => msOLS fun i j => x (i, j)) :=
  AISafetyAtlas.Learning.MatrixSumEstimate.msOLS_leastSquares (standardNormal_pi n) hn

/-- **The merge of the row sum and column sum estimates for fair signs**, a law that is not normal: it is accurate for `1`, for both estimates and for
itself, and it is the least squares estimate from them. -/
public theorem signs_row_col (n : ℕ) :
    AccurateEstimates.Accurate (AccurateEstimates.signs (Fin n × Fin n)) (fun x => AccurateEstimates.permanent fun i j => x (i, j)) (fun x => rowColOLS fun i j => x (i, j))
        (fun x => rowColOLS fun i j => x (i, j)) ∧
      AccurateEstimates.LeastSquares (AccurateEstimates.signs (Fin n × Fin n)) (fun x => AccurateEstimates.permanent fun i j => x (i, j))
        ![fun _ => 1, fun x => AccurateEstimates.rowSum fun i j => x (i, j), fun x => AccurateEstimates.colSum fun i j => x (i, j)] (fun x => rowColOLS fun i j => x (i, j)) :=
  ⟨(AISafetyAtlas.Learning.MatrixSumEstimate.rowColOLS_accurate AccurateEstimates.standard_signs).2.2.2,
    AISafetyAtlas.Learning.MatrixSumEstimate.rowColOLS_leastSquares AccurateEstimates.standard_signs⟩

/-- **The merges for `3 × 3` normal matrices.** The merge of the row sum and column sum estimates is not accurate for the matrix sum estimate. The merge
of all three is, and it is the least squares estimate. Equation (16) as printed is not accurate for the row sum estimate. -/
public theorem merge_three :
    ¬ AccurateEstimates.Accurate (normalEntries 3) (fun x => AccurateEstimates.permanent fun i j => x (i, j)) (fun x => rowColOLS fun i j => x (i, j))
        (fun x => AccurateEstimates.matrixSum fun i j => x (i, j)) ∧
      AccurateEstimates.Accurate (normalEntries 3) (fun x => AccurateEstimates.permanent fun i j => x (i, j)) (fun x => rowColMsOLS fun i j => x (i, j))
        (fun x => AccurateEstimates.matrixSum fun i j => x (i, j)) ∧
      AccurateEstimates.LeastSquares (normalEntries 3) (fun x => AccurateEstimates.permanent fun i j => x (i, j))
        ![fun _ => 1, fun x => AccurateEstimates.rowSum fun i j => x (i, j), fun x => AccurateEstimates.colSum fun i j => x (i, j),
          fun x => AccurateEstimates.matrixSum fun i j => x (i, j)] (fun x => rowColMsOLS fun i j => x (i, j)) ∧
      ¬ AccurateEstimates.Accurate (normalEntries 3) (fun x => AccurateEstimates.permanent fun i j => x (i, j)) (fun x => rowColMs fun i j => x (i, j))
        (fun x => AccurateEstimates.rowSum fun i j => x (i, j)) := by
  have h := standardNormal_pi 3
  refine ⟨fun a => ?_, (AISafetyAtlas.Learning.MatrixSumEstimate.rowColMsOLS_accurate h (by norm_num)).2.2.2.1,
    AISafetyAtlas.Learning.MatrixSumEstimate.rowColMsOLS_leastSquares h (by norm_num), fun a => ?_⟩
  · have := (AISafetyAtlas.Learning.MatrixSumEstimate.rowColOLS_accurate_matrixSum_iff h).1 a
    omega
  · have := (AISafetyAtlas.Learning.MatrixSumEstimate.rowColMs_accurate_iff h (by norm_num)).1 a
    omega

/-- **Footnote 26 for the merge that is accurate**: for every odd `n ≥ 3`, the matrix with a single entry `1` gets a negative estimate. -/
public theorem merge_single_entry {n : ℕ} (hodd : ¬ Even n) (hn : 2 ≤ n) :
    rowColMsOLS (fun i j : Fin n => if i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩ then (1 : ℝ) else 0) < 0 :=
  AISafetyAtlas.Learning.MatrixSumEstimate.rowColMsOLS_neg hodd hn (i₀ := ⟨1, by omega⟩) (j₀ := ⟨1, by omega⟩)
    (fun j => by simp [Fin.ext_iff]) (fun i => by simp [Fin.ext_iff])
    (by simp [ite_and])

end AISafetyAtlas.Examples.Learning.MatrixSumEstimate

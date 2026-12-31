import AISafetyAtlas.Examples.Learning.MatrixSumEstimate

/-!
# Christiano and others 2024, equation (16): the printed formula is not the merge

Paul Christiano, Jacob Hilton, Andrea Lincoln, Eric Neyman and Mark Xu, *Towards a law of
iterated expectations for heuristic estimators*, arXiv 2410.01290, version 1 (2024),
Section 5, pp. 27 and 28.

The paper merges the row sum, column sum and matrix sum estimates of the permanent of an
`n × n` matrix with standard normal entries by least squares, and gives the result as
equation (16). The row and column sum estimates have the coefficient `(1 − n!/nⁿ) b` there.
It also says that the merge of the row and column sum estimates alone is not accurate for
the matrix sum estimate.

**The slip.** With `r = n!/nⁿ` the coefficient must be `1 − r b`, as in the denominator of
the same formula. A least squares merge is accurate for each estimate that it merges, and
the printed formula is accurate for the row sum estimate only if `n = 2`.

**The second sentence** fails for `n = 1`, where the three estimates are the matrix itself.

**What is true.** `repaired`: for every `n ≥ 2`, the formula with `1 − r b` is the least
squares merge, and the merge of two is not accurate for the matrix sum estimate.
-/

open AISafetyAtlas.Learning AISafetyAtlas.Learning.MatrixSumEstimate
  AISafetyAtlas.Examples.Learning.MatrixSumEstimate MeasureTheory

/-- What equation (16) must meet to be the least squares merge: it is accurate for the row
sum estimate, for every `n ≥ 2`. -/
def LiteralEquation16 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    AccurateEstimates.Accurate (normalEntries n) (fun x => AccurateEstimates.permanent fun i j => x (i, j))
      (fun x => rowColMs fun i j => x (i, j)) (fun x => AccurateEstimates.rowSum fun i j => x (i, j))

theorem not_literalEquation16 : ¬ LiteralEquation16 := fun h =>
  absurd ((rowColMs_accurate_iff (standardNormal_pi 3) (by norm_num)).1 (h 3 (by norm_num))) (by norm_num)

/-- For a `1 × 1` matrix the merge of the row and column sum estimates is accurate for the
matrix sum estimate. -/
theorem merge_of_two_accurate_one :
    AccurateEstimates.Accurate (normalEntries 1) (fun x => AccurateEstimates.permanent fun i j => x (i, j))
      (fun x => rowColOLS fun i j => x (i, j)) (fun x => AccurateEstimates.matrixSum fun i j => x (i, j)) :=
  (rowColOLS_accurate_matrixSum_iff (standardNormal_pi 1)).2 le_rfl

theorem repaired {n : ℕ} (hn : 2 ≤ n) :
    AccurateEstimates.LeastSquares (normalEntries n) (fun x => AccurateEstimates.permanent fun i j => x (i, j))
        ![fun _ => 1, fun x => AccurateEstimates.rowSum fun i j => x (i, j), fun x => AccurateEstimates.colSum fun i j => x (i, j),
          fun x => AccurateEstimates.matrixSum fun i j => x (i, j)]
        (fun x => rowColMsOLS fun i j => x (i, j)) ∧
      ¬ AccurateEstimates.Accurate (normalEntries n) (fun x => AccurateEstimates.permanent fun i j => x (i, j))
        (fun x => rowColOLS fun i j => x (i, j)) (fun x => AccurateEstimates.matrixSum fun i j => x (i, j)) :=
  ⟨rowColMsOLS_leastSquares (standardNormal_pi n) hn, fun h =>
    absurd ((rowColOLS_accurate_matrixSum_iff (standardNormal_pi n)).1 h) (by omega)⟩

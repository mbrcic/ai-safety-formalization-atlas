# The matrix sum estimate of the permanent

Result: `LAND-MATRIX-SUM-ESTIMATE-001`, module `AISafetyAtlas.Learning.MatrixSumEstimate`.

## Source

P. Christiano, J. Hilton, A. Lincoln, E. Neyman and M. Xu, *Towards a law of iterated expectations for heuristic estimators*, arXiv 2410.01290,
version 1 (2024), §5.1, pp. 26–27. Page 27 was read as an image.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| The law | `n × n` matrices of independent `N(0, 1)` entries | The same, on any probability space (`StandardNormal`) |
| The estimate | `E_ms(A) = n!/n^(2n) (Σ A_ij)^n` | `AccurateEstimates.matrixSum` |
| `1`-accuracy | Only for odd `n`; for even `n` it is never negative | Accurate for `1` if and only if `n` is odd or `0` (`matrixSum_accurate_one_iff`); `matrixSum_nonneg` |
| Self-accuracy | Not self-accurate for `n > 2` | Self-accurate if and only if `n ≤ 1` (`matrixSum_selfAccurate_iff`), so also not at `n = 2` |
| Equation (15) | The least squares estimate from `1` and `E_ms` | Print's formula is accurate for `1`, for `E_ms` and for itself, for every `n ≥ 1` (`msOLS_accurate`), and is that estimate (`msOLS_leastSquares`) |
| The merge of `E_row` and `E_col` | `nⁿ/(nⁿ + n!) (E_row + E_col)`, by least squares | The same, for any independent entries with mean `0` and mean square `1` (`rowColOLS_accurate`, `rowColOLS_leastSquares`) |
| It is not accurate for `E_ms` | Said without a proof | Accurate for `E_ms` if and only if `n ≤ 1` (`rowColOLS_accurate_matrixSum_iff`) |
| Equation (16) | The merge of the three | Misprinted, see below. The least squares merge is `rowColMsOLS`, for every `n ≥ 2` (`rowColMsOLS_accurate`, `rowColMsOLS_leastSquares`) |
| Footnote 26 | For odd `n` the merge is negative on a matrix with a single entry `1` | For odd `n ≥ 3` on every matrix with a zero row, a zero column and a positive sum, for the printed formula and the corrected one (`rowColMs_neg`, `rowColMsOLS_neg`) |

The means behind these: `E[perm(A) Sⁿ] = (n!)²` for `S` the sum of the entries (`integral_permanent_mul_pow`), from independence and a count of
the maps that hit each entry of a permutation once; `S` is Gaussian with variance `n²`, and a Gaussian `Y` of mean `0` has `E[Y²ᵏ] = Var(Y)ᵏ (2k − 1)‼`
and odd moments `0` (`integral_pow_of_hasGaussianLaw`), which is Isserlis' theorem with every factor the same.

`E[(perm − E_ms) E_ms] = (n!)² (n! − (2n − 1)‼) / n^(2n)`, and `n! < (2n − 1)‼` from `n = 2` on.

The relation is `RELATED`: print's claims as exact conditions on `n`.

## The misprint in equation (16)

Let `r = n!/nⁿ` and let `b` be the coefficient of equation (15). Print has

`((1 − r) b (E_row + E_col) − (1 − r) E'_ms) / (2 (1 − r b) − (1 − r))`.

The first coefficient must be `1 − r b`. The mean products are `E[E_row²] = E[perm E_row] = r n!` and
`E[E_row E_col] = E[E_row E_ms] = E[perm E_ms] = r² n!`, so accuracy for `E_row` and for `E_ms` gives `α = (1 − r b)/(2 (1 − r b) − (1 − r))` for the
row and column sum estimates and `1 − 2α` for `E'_ms`. The denominator of print and its coefficient of `E'_ms` agree with this. The printed formula is
accurate for `E_row` if and only if `b = 1`, which for `n ≥ 2` is `n = 2` (`rowColMs_accurate_iff`).

`refutations/christiano-2024-equation-16-literal.lean` states the printed formula and refutes it, and has the case `n = 1`, where print's sentence that the
merge of two is not accurate for `E_ms` fails.

## Not formalized

- The estimate `E_row E_col / E_ms` with its moments, the estimate from distinct sums, and the discussion of nonnegative estimates in the rest of §5.2.

# Moments that are filled in can be those of no distribution

Result: `LAND-IMPUTED-MOMENTS-001`, module `AISafetyAtlas.Learning.ImputedMoments`.

## Source

P. Christiano, E. Neyman and M. Xu, *Formalizing the presumption of independence*, arXiv 2211.06738, version 1 (2022), Appendix D.7.1, pp. 51–52, and D.7.2, pp. 53–54. The pages
were read as images.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| Covariances | Unit variances, `Cov(X, Y) = Cov(Y, Z) = 0.9`, `Cov(X, Z)` unknown | Any three variables with second moments (`covariance_ge`) |
| Filling in `0` | `E[(X − 2Y + Z)²] = −1.2 + 2 Cov(X, Z) < 0` | `Cov(X, Z) ≥ 4c − 3` for unit variances, so not `0` if `c > 3/4` (`zero_fill_impossible`). The means need not be `0` |
| The default guess | `Cov(X, Y) Cov(Y, Z) / Var(Y)`, which keeps `E[p²] ≥ 0` | It is the covariance of a Gaussian, for any `|c₁|, |c₂| ≤ 1` (`markovGuess_posSemidef`, `markovGuess_realized`) |
| Cumulants | `0, 1, 0, 100, 0`, and `κ₆ = 0` assumed | Unit variance, third moment `0`, any fourth cumulant: `κ₆ ≥ κ₄² − 9κ₄ − 6` (`sixthCumulant_ge`), so `κ₆ > 0` if `κ₄² > 9κ₄ + 6` (`sixthCumulant_pos`) |
| The value | `E[(100X − X³)²] = −8485` | With `E[X⁴] = κ₄ + 3κ₂² = 103` the value is `−9085`; it is still negative |
| Linear circuit | Independent Gaussian inputs `z`, `y = Az`, `x = By`: `Var(x_i) = Σ B_ij B_ik A_jl A_kl` | Uncorrelated inputs of unit variance, any `A`, `B` (`variance_linear`; `gaussian_circuit` in the examples) |
| Dropping far covariances | Figure 8: `−2.2`; alternating signs give `m − 1.8(m − 1) < 0` | `m + 1 − 2cm` for `m + 1` intermediates and every `c` (`sparseEstimate_alternating`); `−11/5` and negativity from three on (`figure_eight`, `alternating_negative`) |
| The guess along the chain | Never negative, linear time, about `+1` for Figure 8 | Positive semidefinite for every `m` and every valid chain (`chainCov_posSemidef`); one `TimeM` step per intermediate (`chainRun_eq`); `5281/5000` (`figure_eight_chain`) |
| Sharpness | — | For `κ₄ = 100` the bound `9094` is reached by `±√103` with chance `1/206` each (`three_point_law` in the examples) |

The cumulants are those of a variable of mean `0`, written in its moments; the bounds hold for these expressions whatever the mean.

The relation is `RELATED`: print's two examples, for any covariances and any fourth cumulant for which the guess fails.

## Not formalized

- The claim that no distribution of largest entropy has the cumulants: there is no differential entropy here.
- That the guesses for the unknown covariances are those of largest entropy, which is how print finds them.
- The times `O(m²)` for the sparse estimate and `O(m)` for covariances known along a tree.
- The permanent of D.7.3 is `LAND-PERMANENT-SQUARES-001`.

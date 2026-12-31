# Accurate estimates, and how to merge arguments

Result: `LAND-ACCURATE-ESTIMATES-001`, module `AISafetyAtlas.Learning.AccurateEstimates`.

## Source

P. Christiano, J. Hilton, A. Lincoln, E. Neyman and M. Xu, *Towards a Law of Iterated Expectations for Heuristic Estimators*, [arXiv:2410.01290](https://arxiv.org/abs/2410.01290), version 1, 2024. Sections 1 to 5 were read as text, the
pages of Propositions 3.4 and 3.7 and of Claims 4.5 and 4.6 also as images. A short search found no published version.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| Accuracy | Definition 3.1: the mean of `(Y - f) X` is `0` | `Accurate`, the same, on any measure space. It is not transitive, as print says in Remark 3.3 (`not_transitive` in the examples) |
| No correction helps | Proposition 3.4, (1) to (3) | `multiaccurate_tfae`, the same. Print writes that the best multiple *is* `0`. If `X` is `0` almost surely every multiple is best, so Lean says that `0` is *a* best multiple; the proof in print treats this case in the same way. The mean square of the estimate is asked to be finite; print does not say this, and it is needed |
| Nearly accurate | Definition 4.12, with a remark that it bounds the best correction; the same with a chance `δ` for a random algorithm | `NearlyAccurate`, `nearly_accurate_iff`: the two are the same. `NearlyMultiaccurate`, `nearlyMultiaccurate_iff` for a random estimator, whose set of predictors may depend on the draw too. `best_correction` has the best multiple of `X` and its size, print's explanation on p. 23 |
| Merging single estimates | Proposition 3.7: with formula (11) for every set of arguments the estimator is self-accurate | `merge_selfAccurate`. Formula (11) is `LeastSquares`; for the pseudoinverse only `M N M = M` is asked, and equality almost surely. Every finite set of arguments, of any type |
| Merging predictors | Named as the least squares estimator after Proposition 3.4; no other combination of the predictors is accurate for all of them | `merge_accurate`, `exists_leastSquares`, `error_eq_add`; `accurate_combination_unique` and `LeastSquares.eq_of_accurate`: two such combinations agree almost surely |
| Partial sums | Claims 4.5 and 4.6, for pairings and standard normal entries | `integral_partialSum_mul`, `partialSum_accurate` for sums of products over any sets of indices, and `hafnian_accurate` for pairings. Independent entries off the diagonal with mean `0` and mean square `1`; the diagonal is free, so covariance matrices are included (`covariance_hafnian` in the examples) |
| Row and column sums | Claim 5.1, standard normal entries: both are accurate for `1`, themselves and the matrix sum estimate | `rowSum_accurate`: accurate for all that does not change if a row is shuffled, for any law with the same symmetry. `colSum_accurate`: the same for columns. A single law may have only one of the two symmetries |

The examples have the printed normal laws: `normal_hafnian`, `normal_permanent`, `normal_permanent_columns`.

## What the merging rule of Proposition 3.7 can lose

The rule merges the *estimates* `G(Y | π)` from the single arguments. Let `Y` have mean square `1`, and let `N` be noise with mean square `s` that does not correlate with `Y`. The first argument gives `N`, the second `Y + N`. Together
they give `Y`. Alone the first one says nothing on `Y`, so its best estimate is `0`, and the rule never uses it. The estimate from both arguments then has the error `s / (1 + s)`, as from the second one alone (`merged_estimates_lose`). It is
self-accurate, as Proposition 3.7 says, but not accurate for `N`. So self-accuracy does not show that all arguments were used.

If the *predictors* are merged instead, the estimate is accurate for all of them (`merge_accurate`). Both ways need the mean products of all pairs, which can be hard to compute (Theorem 4.9 in print, not formalized here).

Formula (11) also covers a single argument, so it asks that each single estimate is already accurate for itself. Section 5.2 of the paper uses the rule with the matrix sum estimate, which is not self-accurate for `n > 2`, as Section 5.1 notes.
`merge_accurate` covers this use, as it asks nothing of the predictors but a finite mean square.

## Iterated estimation (`AISafetyAtlas.Learning.IteratedEstimation`)

| Point | Print | Lean |
|---|---|---|
| Definitions 2.1, 2.4 | Iterated estimation and error orthogonality for `𝔾(Y \| Π)` | `HasIteratedEstimation`, `HasErrorOrthogonality`, for expressions and estimates of any type, with the expression that stands for an estimate. Conditional expectation satisfies both (`iteratedEstimation_condExp`, `errorOrthogonality_condExp`), and so does an estimator that takes polynomials and gives numbers (`zero_until_known` in the examples) |
| Proposition 2.3 | `E[(Y − E[Y \| ℋ]) E[X \| ℋ] \| ℋ'] = 0` for `X, Y` square integrable | `condExp_error_mul_eq_zero`: any `ℋ`-measurable factor whose product with the error is integrable; `condExp_projection_law` in print's form |
| Definition 3.5 | `X`-accurate through a short argument; `S`-multiaccurate | `Accurate'`, `Multiaccurate`, with what counts as short as a parameter; `multiaccurate_merge` |

## What is not shown

That the hafnian is the mean of a product of normal variables (Theorem 4.2) is in `AISafetyAtlas.Learning.Isserlis`.

- Theorem 4.9 (counting shared pairings is hard), Theorem 4.15 (a randomized merge) and Conjectures 4.10 and 4.11.
- Anything on a single question: accuracy is a mean over a known law.

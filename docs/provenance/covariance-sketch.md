# A short message for all covariances

Result: `LAND-COVARIANCE-SKETCH-001`, module `AISafetyAtlas.Learning.CovarianceSketch`.

## Source

A. Basu and others, *Outperforming Monte Carlo in the average case using mechanistic estimators*, Alignment Research Center, dated August 2026, linked from
[this post](https://www.alignment.org/blog/on-cumulative-squared-error-for-mechanistic-estimators/). Theorem 5.18 and Lemma 5.19, read as images of the pages. It is not a reviewed paper.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| Lemma 5.19 | For `σ_1 ≥ … ≥ σ_N ≥ 0` the tails of the squares add up to at most `(∑ σ)²` | At most `((∑ σ)² - ∑ σ²) / 2`, and this is reached if all `σ` are the same (`sum_tails_le`) |
| Matrix | The covariance `Q Qᵀ` of the outputs of a deep linear network | Any positive semidefinite matrix (`exists_messages`). The network is `deep_linear` in the examples |
| Message | A random program with a bound on its time | Two vectors of length `m` for each output, which are shown to exist |
| Errors over all lengths | At most `(tr C)² / N²` | At most `((tr C)² - ∑ C_ij²) / (2 N²)` |
| Sampling, eq. (13) | The mean squared error of `m` samples is `((tr C)² + tr C²) / (m N²)` | The same for standard normal inputs and any matrix (`gaussian_covariance_sampling_error`, in `AISafetyAtlas.Learning.SamplingError`). For other independent inputs with fourth moments `κ_i`, `∑_i (κ_i − 3) (∑_a Q_ai²)²` is added to the numerator (`covariance_sampling_error`), so random signs give less |
| Time | `O(m ∑ N_i N_{i+1})` for the message, `O(m)` for an answer | **Not formalized.** `m` is the length of the vectors, so an answer takes `m` products |

The relation is `RELATED`: a better bound on the errors, for a message that is not found within a budget.

## The proof

`σ_j²` is in the tails for `m = 1, …, j - 1`, so once for each earlier `i`, and `σ_j² ≤ σ_i σ_j`. The products `σ_i σ_j` with `i < j` add up to half of `(∑ σ)² - ∑ σ²`. The message is made of the `m` main
directions of `C`. Its error is the sum of the squares of the eigenvalues that are left out.

## What is not shown

- How long it takes to find the main directions. Print uses a random method and cites a known bound for it.
- Networks that are not linear.

## Examples

`AISafetyAtlas.Examples.Learning.CovarianceSketch`: `deep_linear` (any weights, any inputs with mean squares `1` and mean products `0`) and `equal_tails` (the bound is reached). `AISafetyAtlas.Examples.Learning.SamplingError`: `normal_inputs` and `sign_inputs` (any matrix), `one_sign` (one random sign is sampled without error).

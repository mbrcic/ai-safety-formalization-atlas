# Estimates that chosen arguments can make worse

Result: `LAND-HEURISTIC-ARGUMENTS-001`, modules `AISafetyAtlas.Learning.SignSeries`, `AISafetyAtlas.Learning.HeuristicArguments`, `AISafetyAtlas.Learning.DebateValue` and
`AISafetyAtlas.Learning.RandomDebate`.

## Source

P. Christiano, E. Neyman and M. Xu, *Formalizing the presumption of independence*, arXiv 2211.06738, version 1 (2022), §3.1 (p. 6),
§4.1 (p. 8), Appendix C.5 (p. 38) and Appendix E.1 to E.4 (pp. 56 to 59). Pages 38 and 56 to 59 were read as images, the others by
text extraction.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| §3.1 | The estimate that takes the middle of the best proven bounds is not linear: four products of `A, B ∈ {0, 1}` get `1/2` each, their sum `1` gets `1` | `midrange_add_iff`: over a finite set of possible worlds the middle of the least and largest value is additive exactly when there are at most two worlds. `products_midrange` is print's case |
| §4.1, E.1 | An argument can push an estimate the wrong way (`A + B + C`); computing all terms of the sign opposite to `X` makes the estimate arbitrarily bad | `abs_sub_sum_eq`: for any finite real sum, computing terms of the opposite sign misses by `\|X\|` plus their sizes; `abs_sum_lt`: worse than `0` after one; `abs_sub_sum_eq_card`: `\|X\|` plus their number for signs `±1` |
| E.2 | For `Σ f(x)/x^s` with random signs and `1/2 < s < 1`, `E[X²]` is finite and the positive terms have infinite mean | `exists_tendsto_sum`: functions orthonormal in `L²` on any measure space, partial sums converging in mean square, for every `s > 1/2`; `lintegral_tsum_positive_eq_top`: infinite positive part for every `s ≤ 1` once each sign is positive with chance at least some `p > 0`. `exists_sum_mean_square`: for independent signs the series also converges almost surely, to the same `X` |
| E.3 | With values `2` and `−1` at positions roughly `3k` and `(3/2)k`, the value `max min max …` of a debate goes to `+∞` | `debateValue` is this value over the terms not yet computed, and `debateValue_eq`: if the positive and the negative terms can be listed by size, it equals greedy play, in which each side takes its largest term. `debate_tendsto_atTop`: greedy play goes to `+∞` for any values `u` and `−v`, positions with `p_i / i → α` and `m_i / i → β`, and every `s ≤ 1` with `v α^s < u β^s` |
| E.3, almost surely | `X` converges ("easy to see"), and the positions are "roughly" `3k` and `(3/2)k` | `random_debate`: both, and the value of the debate goes to `+∞`, almost surely, for any values `0 < v < u` with mean zero. `ae_exists_tendsto_sum`: any independent terms with mean zero and summable variances. `ae_tendsto_nth`: the `k`-th draw in a set of chance `p > 0` is at about `k / p` |
| E.4 | One can always add terms until the partial sum is below `−100` or above `100` | `exists_superset_sum_lt`, `exists_oscillating`: any real terms whose negative and positive parts both have infinite sums, any bound. Print's random signs meet this almost surely, for pairwise independent signs and `0 ≤ s ≤ 1` (`signs_parts_not_summable`, `ae_tendsto_sum_indicator`; print's case is `fair_signs_oscillate`) |
| C.5 | No estimator has `inf sup Ẽ(φ) = 1` for every true sentence, nor the stronger `sup inf Ẽ(φ) = 1`, by diagonalization | The first is false: an estimate that goes up and down forever has `inf sup = 1` for each sentence and its negation (`sure_of_every_truth` in the examples, and `refutations/christiano-2022-c5-literal.lean`). From `Ẽ(¬φ) = 1 − Ẽ(φ)` follows `inf sup Ẽ(φ) + sup inf Ẽ(¬φ) = 1` (`infSup_add_supInf_neg`), and not the same with two `inf sup`. It holds if the estimate of print's sentence `G` does not swing over the whole range, `inf sup Ẽ(G) < sup inf Ẽ(G) + 1` (`not_all_infSup_eq_one`), and an estimator that is sure of every truth in this sense swings from `0` to `1` on `G` (`swings_of_all_infSup_eq_one`). The second is true, for print's own sentence (`not_all_supInf_eq_one`, from `not_complete`) |

The relation is `RELATED`.

## Not formalized

- The estimates `≈ ±1` of E.4, which are properties of an estimator print does not define.

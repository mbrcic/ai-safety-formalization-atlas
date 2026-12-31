# Ask where many paths meet

Result: `LAND-HEAVY-QUERIES-001`, module `AISafetyAtlas.Learning.HeavyQueries`.

## Source

A. Basu and others, *Outperforming Monte Carlo in the average case using mechanistic estimators*, Alignment Research Center, dated August 2026, linked from
[this post](https://www.alignment.org/blog/on-cumulative-squared-error-for-mechanistic-estimators/). Theorem 1.2 and its proof in section 4.2.2. It is not a reviewed paper. Theorem 1.2 and Lemma 4.5 were read as images of
the pages, the rest of the section as text.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| Graph | Any graph of depth `k` without cycles, with a set of sources | The same (`IsGraph`, `exists_graph_estimates`). Several sources may start at one vertex, so weights that are fractions are covered |
| End values | `1` and `-1` | Any in `[-1, 1]` |
| Random map | Each vertex goes to an evenly drawn child | Any known chances for each vertex, independent between vertices. The printed case is `random_graph` in the examples |
| Questions for budget `m` | At most `m k` | The same, in every run, asked in order: which vertices of a level are asked depends only on the answers at the levels before it (`exists_graph_estimates`, `exists_capped`) |
| The estimate | A procedure that uses a simulated map, so it is random | A function of the true map only: for each budget one simulated map is fixed |
| Errors over all budgets | `O(1)` | At most `17`; at most `6` if `m k` is met on average only (`exists_thresholds`) |
| One stage | Threshold `α`: at most `6 α`, and `7 α` with the cap (Lemma 4.5) | The same (`stage_error_le`); for a threshold of `a` of `N` points at most `6 a / N` (`error_le`) |
| A stop | Chance at most `ν` to ask more than `3 (μ + k log (e / ν))` (Lemma 4.4) | The same, for the real threshold (`chance_over_le`) |

The relation is `RELATED`: wider than print in the laws and the end values, with explicit constants.

## The budget

Over all thresholds together, a vertex with `c` points is asked `c` times, so the mean numbers of questions add up to `k N`. For each budget the smallest threshold is taken that asks at most half of `m k` on average. A run stops with the answer `0` before a layer
that would take it over `m k`.

A stop must be rare. Print has Lemma 4.4 for this (`chance_over_le` here), which rests on the fact that the vertices of one layer are not more often heavy together than if they were independent; footnote 9 gives the reason by disjoint sets of paths. Here this is shown by induction from the
last layer (`one_prod_le`, `expect_prod_le`): each vertex sends its points to one place, so for functions that grow with the set of points at each vertex, the mean of the product is at most the product of the means. With the factors `2` for heavy vertices and `1` for all
others, the number of questions `C` has a mean of `2^(C / k)` of at most `exp (μ / k)`, where `μ` is its mean (print has the same with `e` and Hölder's inequality). So the chance of a stop is at most `exp (-0.193 m)`.

All budgets are treated at once, and not in stages for `α = 1, 1/2, 1/4, …` as in print.

## The proof of the error

The first steps are those of print. The error is twice the difference between two mean products, and only pairs whose paths first meet where few points are add to it. Print then exchanges the true path of `y` for its simulated path, as an
equality of two probabilities. Here this step is an inequality, with another event on the simulated side, and the simulated and true ends of `x` are never negatively correlated, which keeps the constant of print: until the two paths meet, at most `a` points join the group of `y` in each step (`light_le_slow`). The points other than those in the
group of `y` take the same steps in both cases. The pairs with this event are then counted by an account over the steps (`stay_pays`, `sum_slow_le`), which plays the part of the inflow tree in print.

## What the result says about sampling

To follow `m` random points costs `m k` questions, and its mean squared error is a constant divided by `m`. Over all budgets this adds up to infinity for a constant other than `0`. Here the sum is at most `6`, for any numbers of vertices, points and
layers.

## What is not shown

- The time. The estimator follows all points, which can cost much more than the questions.
- Anything about one given map: the errors are means over the draw of the map, whose chances are known.
- Decision trees beyond graphs. The source leaves them open (Remark 4.6).
- The best constant.

## Examples

`AISafetyAtlas.Examples.Learning.HeavyQueries`: `random_graph` (the printed case), `one_percent` (at most `100` questions in each layer for a mean squared error of at most `0.06`), `random_functions` (a chain of evenly drawn functions) and `capped_stage` (one stage of such a chain with a cap: a stop with a chance of at most one percent, and a mean squared error of at most `0.07`).

# An estimator that is never worse than sampling, at any budget

Result: `LAND-ERROR-OVER-BUDGETS-001`, modules `AISafetyAtlas.Learning.ErrorOverAllBudgets`, `AISafetyAtlas.Learning.ClauseSteps` and `AISafetyAtlas.Learning.ExtremeDegrees`.

## Source

A. Basu and others, *Outperforming Monte Carlo in the average case using mechanistic estimators*, Alignment Research Center, dated August 2026, linked from
[this post](https://www.alignment.org/blog/on-cumulative-squared-error-for-mechanistic-estimators/). Theorem 5.1 and the error part of its proof, Lemma 5.3. It is not a reviewed paper. The
statements were read as images of the pages.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| What is estimated | The share of inputs that meet a random formula: `L` clauses, each with `k` distinct bits drawn uniformly and random signs | The mean over all inputs of a product of independent random functions of bits whose second moments do not change under shifts (`exists_estimates`). The printed case is `random_formula_uniform` in the examples |
| Errors over all budgets | `∑_{m ≥ 1}` of the mean squared errors is at most `(1 - 2^(-k))^L` | At most the mean squared error of one sample, which is at most `(1 - 2^(-k))^L` for formulas |
| Exact | For `m ≥ 2^N` | The same |
| At each budget | Not stated | At most the error of `m` samples, and it does not grow with `m` |
| Labels | Sets of bits | Elements of any finite commutative group (`exists_labels`) |
| The sets kept | `C_i^{(m)}` of Lemma 5.3, the `m` sets of largest weight | The same, by `topLabels` (`error_topLabels`, `error_topParities`, and `random_formula_topParities` in the examples) |
| Time | `O(m k L)` (Lemma 5.2) | At most `10 m k L` steps, in the cost model of Cslib's `TimeM`: a program counts its own steps, a chosen number for each entry of the table, proportional to the bits of its label. The constant depends on this choice. The kept sets are given: finding them is not counted, as in print (*"fixed precomputed sets"*). The program follows the proof of print (`ClauseSteps.estimate_ret`, `ClauseSteps.estimate_time_le`, and `random_formula_steps` in the examples) |

Without the symmetry the sum is still finite, with the constant `4` in place of `1`: `LAND-BUDGET-LEVELS-001`.

The relation is `RELATED`: wider than print in the functions. The time is counted for clauses, as in print. The sets that are kept are those of print.

## Lowest and highest degrees

W. Wu's note *Products of symmetric random functions* (Alignment Research Center, 2026) treats random clauses of three literals in section 2.5. There the kept
sets of bits are the smallest and the largest ones, so no weight has to be computed.

| Point | Print | Lean |
|---|---|---|
| Clauses | Three literals, bits drawn evenly with replacement, each negated with probability one half | The same in `random_3cnf`. In `random_literals` any number of literals, and any law of the bits that treats all bits alike, which may differ from clause to clause |
| What is kept | The `m` coefficients of lowest and highest degree, in whole degrees | Any `m` of lowest and highest degree, so one degree may be kept in part (`Extreme`) |
| Error | `O((7/8)^k / m)` for `k` clauses, as long as `log₂ m / n` is bounded away from `1` | At most `K (7/8)^k / m` for all `m ≤ 2^((1 - δ) n)`, where `K` depends on `δ` only |
| Time and space | `O(km)` and `O(m)` | At most `30 k m` steps, and at most `m` entries that are not `0` in each table (`estimateFormula_time_le`, `table_sizes`) |

Print derives the error from its Theorem 20 for compact Gelfand pairs. The proof here is elementary: if bits can be moved, all sets of one size have the same
weight, so a set that is dropped has at most one part in `n.choose d` of the whole (`coefficientError_le_of_symmetry`, `error_degrees`).

## The general conjecture

The source conjectures that estimators with a finite sum of errors exist for every random computation. The page that links to it reports a counterexample to Conjecture 4.2,
which makes the main conjecture very likely false. Theorem 5.1 does not rest on it. So the result is about products of random functions with this symmetry, and is not a
sign that sampling can always be beaten.

## What is not shown

- How to find the parities of largest weight. If all bits are treated alike, those of lowest and highest degree will do.
- Anything about one given formula or about a trained network: the errors are means over the draw of the functions.
- The theorems of the source on tensor contractions and communication are not formalized. For random oracles see `LAND-HEAVY-QUERIES-001`, and for deep linear networks `LAND-COVARIANCE-SKETCH-001`.

# An estimator that is never worse than sampling, at any budget

Result: `LAND-ERROR-OVER-BUDGETS-001`, module `AISafetyAtlas.Learning.ErrorOverAllBudgets`.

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
| Time | `O(m k L)` | **Not formalized.** `m` counts the parities that are kept |

The relation is `RELATED`: wider than print in the functions, and without the bound on the time. In print the estimator is an algorithm that is given; here projections are shown to exist.

## The general conjecture

The source conjectures that estimators with a finite sum of errors exist for every random computation. The page that links to it reports a counterexample to Conjecture 4.2,
which makes the main conjecture very likely false. Theorem 5.1 does not rest on it. So the result is about products of random functions with this symmetry, and is not a
sign that sampling can always be beaten.

## What is not shown

- How long the estimate takes, and how to find the parities to keep.
- Anything about one given formula or about a trained network: the errors are means over the draw of the functions.
- The other theorems of the source, on random oracles, tensor contractions and communication, are not formalized.

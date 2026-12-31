# Errors over all budgets add up to a finite sum, without symmetry

Result: `LAND-BUDGET-LEVELS-001`, module `AISafetyAtlas.Learning.BudgetLevels`.

## Source

A. Basu and others, *Outperforming Monte Carlo in the average case using mechanistic estimators*, Alignment Research Center, dated August 2026, linked from
[this post](https://www.alignment.org/blog/on-cumulative-squared-error-for-mechanistic-estimators/). It is not a reviewed paper. The errors added up over all budgets are its measure for a method that should beat
sampling. The estimator is the one of `LAND-STEPWISE-SIMPLIFICATION-001`.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| What is computed | Theorem 1.1: a function of what two parties hold and of a shared input, by one message. Theorem 5.1: random formulas | Any number of independent random linear steps (`exists_simplifications`), and means of products of independent random functions |
| Laws | Theorem 1.1: any. Theorem 5.1: evenly drawn clauses | Any, with finite mean squares |
| What a budget counts | Theorem 1.1: bits that are sent, `m k` of them. Theorem 5.1: time | The directions that are kept after each step |
| Errors over all budgets | Theorem 1.1: `O(1)`. Theorem 5.1: at most the mean of the squared product | At most `4` times the scale; for products the scale can be the mean of the squared product (`exists_product_estimates`) |
| At each budget | Not stated | At most `1 / (m + 1)` of the scale, and `0` once `m` is the length of the state |

The relation is `RELATED`. The Lean statements are not special cases of the printed ones, and do not contain them.

## The proof

Let `W` be the weights of the steps still to come, and `κ l` the sum of its `l` largest eigenvalues.

1. The budgets are put into levels. Level `j` keeps what level `j - 1` keeps, and of the rest the part that the `2 ^ j` main directions of `W` tell about the state (`exists_tell`). So level `j` keeps at most
   `2 ^ (j + 1) - 1` directions, and what it drops has no part in the `2 ^ j` main directions. Hence it costs at most `(κ (2 ^ j) - κ (2 ^ j / 2)) / (2 ^ j - 2 ^ j / 2)` for each unit of mean squared length that is
   dropped.
2. The sum of the levels is a mixture of projections and not a projection. The set of such mixtures grows with the second moments of the state (`Held`), and a cost that is linear in what is kept has a projection
   that does as well (`Held.exists_fit`). Going back from the last step gives projections for all steps (`exists_real`).
3. The costs of all levels and steps are paid from one account (`account`). It starts with the scale, no step adds to it, and it does not go below zero.
4. Budgets from `2 ^ (j + 1) - 1` to `2 ^ (j + 2) - 2` use level `j`. That is `2 ^ (j + 1)` budgets, at most `4` times the number of weights that pay for the level. This gives the factor `4`.

Nested levels are needed because, without symmetry, the projections that are best for each budget alone need not keep more when the budget grows.

## What the result says about sampling

The mean squared error of `m` random inputs is a constant divided by `m`, which adds up to infinity unless the constant is `0`. For `m` fixed inputs, chosen well, the error is at most that of `m` random ones, and it is `0` when all
inputs are read. So their sum is finite on a finite set, but the general bound on it grows with the logarithm of the number of inputs. Here the bound does not depend on the number of inputs.

## What is not shown

- Nothing about time, or about how to find the projections.
- Whether `4` can be replaced by `1`. With symmetry the sum is at most the error of one sample (`LAND-ERROR-OVER-BUDGETS-001`). A numerical search without symmetry, with 2 to 32 factors on 4 to 12 inputs, found no sum above `0.87` of
  the scale less the mean square of the answer.
- Steps that depend on each other. The source has a conjecture for all random computations, and reports a counterexample to a form of it (4 December 2026), so the result here is not a sign of a general rule.
- The errors are means over the draw of the steps. Nothing holds for one given computation, or for a trained network.

## Examples

`AISafetyAtlas.Examples.Learning.BudgetLevels`: `any_rotations` (random orthogonal maps), `any_formula` (random formulas whose patterns have any laws) and `any_permanent` (matrices with independent columns).

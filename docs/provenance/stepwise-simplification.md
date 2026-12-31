# Simplify a long computation step by step

Result: `LAND-STEPWISE-SIMPLIFICATION-001`, module `AISafetyAtlas.Learning.StepwiseSimplification`.

## Sources

Three notes of the Alignment Research Center, published with the post
[*Mechanistic estimation for expectations of random products*](https://www.alignment.org/blog/mechanistic-estimation-for-expectations-of-random-products/) (May 2026):

- W. Wu, *Products of symmetric random functions*, sections 2.3 and 2.4, Theorem 20.
- J. Hilton, *Deductive estimation for random halfspace intersections*, Theorem 3.1 (called informal there) and section 7.
- W. Wu, *Deduction-projection for the permanent*, sections 1 and 2, read as text (sha256 `590ef67a5fbde48d23951caf003fbbf9596d49f113100a8045fd5be398b2cdcd`).

They are notes and not reviewed papers. The statements were read as text, the pages of Theorem 20 also as images.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| One simplification | Projection on the `m` directions with the largest eigenvalues; loses at most `trace / (m + 1)` for each unit of squared length | `exists_keep`: the directions with an eigenvalue above `trace / (m + 1)`, which are at most `m`. Same bound |
| Errors of the steps with symmetry | Uncorrelated (Theorem 20, proof) | `meanError_eq`: the mean error is exactly the sum of the costs of the steps |
| Total with symmetry | At most `c_D (tr K)^k`, with `c_D ≤ 1 / m` in the ordered case (Example 18) | `exists_simplification_of_symmetry`: at most `1 / (m + 1)` of the scale. Example 18 itself, with any listed parts in place of the ordered ones, is `mean_error_le_of_decreasing` in `LAND-GELFAND-PAIRS-001` |
| Total without symmetry | For halfspaces a bound with `k ^ 2 / m`, before symmetry is used; section 7 there and section 2.3 of the first note say that the steps share one budget | `exists_simplification`: `k / (m + 1)`, for any independent steps |
| The same with other projections | Not in the notes | `exists_simplification_of_moment`: `1 / (m + 1)`, for any independent steps. The projections are in general not orthogonal |
| Products without symmetry | Not in the notes; see below for how little it says | `exists_product_estimate_le_sampling`: at most `1 / (m + 1)` times the mean of the squared product |
| Sampling as the baseline | `m` random inputs: for halfspaces the mean of `p (1 - p) / m` (Hilton, section 1) | `exists_inputs`, `exists_product_estimate_of_inputs`, and `halfspaces` in the examples: `m` *fixed* inputs reach it, for any random functions |
| Random permanents | W. Wu, *Deduction-projection for the permanent*: `O(1/m)` for independent entries with one law, by the representation theory of the Johnson scheme; called a rough sketch there | `random_permanent` in the examples: `∏ b / (m + 1)` for independent columns with any laws, without representation theory |
| Symmetry | A compact Gelfand pair and a law that the group keeps | A commutative algebra of forms that the means over each step keep. For products: a finite commutative group and shifts |
| Factors | Independent, with one common law | Independent, each with its own law |
| Spaces | Square-integrable functions on a homogeneous space, also the sphere | Finite sets of inputs. The sphere and random halfspaces are in `LAND-SYMMETRIC-PRODUCTS-001`. `exists_inputs` holds on any probability space |
| Projections | One fixed space for all steps | Chosen for each step; without symmetry and without the factor `k` also from the start and the earlier steps |

So the Lean statements here are wider than print in the laws and the steps, and narrower in the spaces. The relation is `RELATED`.

## How much the bounds for products say

Less than they seem to. A mean over the choice of `m` random inputs is at least the best case, so some `m` fixed inputs have a mean squared error of at most `1 / m` times the scale, less the
part that comes from the answer (`exists_inputs`). This needs neither independence nor symmetry. Reading fixed inputs is itself a projection of rank at most `m`
(`exists_product_estimate_of_inputs`). So for products the existence of projections with an error of `1 / (m + 1)` is nearly free, and the fixed inputs are often better. What the theorems on
products add is the constant, and with symmetry that the projections are orthogonal and depend on the later factors alone. `exists_simplification_of_moment` for general linear steps does not follow
in this way.

What sets a method apart from sampling is a bound on the errors of all budgets added up, as `1 / m` adds up to infinity. With symmetry this is `LAND-ERROR-OVER-BUDGETS-001`, and without it
`LAND-BUDGET-LEVELS-001`, where the sum is at most `4` times the scale.

## What is not shown

- Nothing about time. A state is stored as a vector with an entry for each input, and the theorems count the directions that are kept. The notes give algorithms
  for special cases; none is formalized.
- The errors are means over the draw of the factors. Nothing holds for one given product, or for a trained network.
- It is open here whether *orthogonal* projections can do without a factor that grows with `k`. The choice of `exists_keep` can exceed `1 / (m + 1)` of the scale: a numerical
  search found a case with two steps at 1.057 times that. No growth with `k` was seen.

## Why the factor `k` goes away

Let `S` be the second moments of the state before a simplification and `W` the weights of the steps still to come. If the projection `P` meets `P S = S Pᵀ`, what it drops is
uncorrelated with what it keeps. This stays so after every later independent step, for every form, so the cross terms of the errors vanish without any symmetry
(`meanError_eq_of_moment`). With `S = Bᵀ B`, `c = trace W / (m + 1)` and `C = B (W - c) Bᵀ`, take `P = Bᵀ X B (W - c)`, where `X` is the inverse of the positive part of `C`.
Its rank is at most the number of eigenvalues of `W` above `c`, so at most `m`, and it loses at most `c` for each unit of mean squared length that it removes. The rest of the
proof is the shared budget of the notes. For products, dividing each factor by the root of its mean square at each input gives the bound with the squared product.

## Example

`AISafetyAtlas.Examples.Learning.StepwiseSimplification.random_signs`: a formula of `k` clauses in `n` bits, where the bits of each clause are fixed in any way and the
pattern that fails is random. The share of inputs that meet all clauses is found with a mean squared error of at most `∏ (1 - 2 ^ (-|S i|)) / (m + 1)`. For
clauses of three bits this is like the `O((7/8)^k / m)` of section 2.5 of the first note, which also draws the bits at random and asks that `log₂ m / n` stays away from 1.

`any_patterns` is the case without symmetry: the patterns are independent, but drawn from any laws. With orthogonal projections the bound has the number of clauses as a factor;
`any_patterns_of_moment` has no such factor.

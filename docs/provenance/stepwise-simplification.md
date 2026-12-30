# Simplify a long computation step by step

Result: `LAND-STEPWISE-SIMPLIFICATION-001`, module `AISafetyAtlas.Learning.StepwiseSimplification`.

## Sources

Two notes of the Alignment Research Center, published with the post
[*Mechanistic estimation for expectations of random products*](https://www.alignment.org/blog/mechanistic-estimation-for-expectations-of-random-products/) (May 2026):

- W. Wu, *Products of symmetric random functions*, sections 2.3 and 2.4, Theorem 20.
- J. Hilton, *Deductive estimation for random halfspace intersections*, Theorem 3.1 (called informal there) and section 7.

They are notes and not reviewed papers. The statements were read as text, the pages of Theorem 20 also as images.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| One simplification | Projection on the `m` directions with the largest eigenvalues; loses at most `trace / (m + 1)` for each unit of squared length | `exists_keep`: the directions with an eigenvalue above `trace / (m + 1)`, which are at most `m`. Same bound |
| Errors of the steps with symmetry | Uncorrelated (Theorem 20, proof) | `meanError_eq`: the mean error is exactly the sum of the costs of the steps |
| Total with symmetry | At most `c_D (tr K)^k`, with `c_D ≤ 1 / m` in the ordered case (Example 18) | `exists_simplification_of_symmetry`: at most `1 / (m + 1)` of the scale |
| Total without symmetry | For halfspaces a bound with `k ^ 2 / m`, before symmetry is used; section 7 there and section 2.3 of the first note say that the steps share one budget | `exists_simplification`: `k / (m + 1)`, for any independent steps |
| Symmetry | A compact Gelfand pair and a law that the group keeps | A commutative algebra of forms that the means over each step keep. For products: a finite commutative group and shifts |
| Factors | Independent, with one common law | Independent, each with its own law |
| Spaces | Square-integrable functions on a homogeneous space, also the sphere | Finite sets of inputs. **The sphere, and so random halfspaces, are not covered with symmetry** |
| Projections | One fixed space for all steps | Chosen for each step |

So the Lean statements are wider than print in the laws and the steps, and narrower in the spaces. The relation is `RELATED`.

## What is not shown

- Nothing about time. A state is stored as a vector with an entry for each input, and the theorems count the directions that are kept. The notes give algorithms
  for special cases; none is formalized.
- The errors are means over the draw of the factors. Nothing holds for one given product, or for a trained network.
- It is open here whether the factor `k` is needed without symmetry.

## Example

`AISafetyAtlas.Examples.Learning.StepwiseSimplification.random_signs`: a formula of `k` clauses in `n` bits, where the bits of each clause are fixed in any way and the
pattern that fails is random. The share of inputs that meet all clauses is found with a mean squared error of at most `∏ (1 - 2 ^ (-|S i|)) / (m + 1)`. For
clauses of three bits this is like the `O((7/8)^k / m)` of section 2.5 of the first note, which also draws the bits at random and asks that `log₂ m / n` stays away from 1.

`any_patterns` is the case without symmetry: the patterns are independent, but drawn from any laws. The bound then has the number of clauses as a factor.

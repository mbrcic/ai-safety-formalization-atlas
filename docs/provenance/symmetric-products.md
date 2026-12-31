# Products of random functions on any space of inputs

Results: `LAND-SYMMETRIC-PRODUCTS-001`, modules `AISafetyAtlas.Learning.SymmetricProducts`, `AISafetyAtlas.Learning.RandomHalfspaces` and `AISafetyAtlas.Learning.Sketch`; `LAND-GELFAND-PAIRS-001`, modules `AISafetyAtlas.Learning.GelfandPairs`, `AISafetyAtlas.Learning.MultiplicityFree`, `AISafetyAtlas.Learning.MergedParts` and `AISafetyAtlas.Learning.CommutingKernels`.

## Sources

Two notes of the Alignment Research Center, published with the post
[*Mechanistic estimation for expectations of random products*](https://www.alignment.org/blog/mechanistic-estimation-for-expectations-of-random-products/) (May 2026):

- W. Wu, *Products of symmetric random functions*, sections 1 and 2, Definition 1, Examples 6 and 19, Remark 7, Theorem 20. Section 2.5 is in `error-over-all-budgets.md`.
- J. Hilton, *Deductive estimation for random halfspace intersections*, Theorem 3.1 (called informal there) and section 7.

The statements were read as images of the pages. The full analysis of the errors for halfspaces is in another document that Hilton's note links to; section 35 of the coverage audit names it.

The case of finitely many inputs is `LAND-STEPWISE-SIMPLIFICATION-001`.

## Theorem 20

| Point | Print | Lean: `gelfand_pair_error` |
|---|---|---|
| Inputs | `G / H` for a compact group `G` and a closed subgroup `H` | The same. `G` is Hausdorff, and its measure is the regular one |
| Symmetry | Definition 1: the square integrable functions are a direct sum of irreducible parts, of which no two are isomorphic | `IsGelfandDecomposition`, the same. The parts are closed; that their dimension is finite is proved (`finiteDimensional_part`), and also that they are orthogonal (`isGelfandDecomposition_of_irreducible`) |
| Random functions | One law on the square integrable functions, invariant under `G`, with a finite trace | The same (`SymmetricElements`). The functions may be unbounded and complex, and their values matter only up to null sets |
| Directions | The first `D + 1` irreducible parts | Any finite set of parts |
| Bound | `c_D (tr K)^k`, where `c_D` is the largest share of an eigenvalue of a part that is left out, over all powers | `c * t ^ k` for every `c` that bounds these shares |

The same proof gives more than print:

- `mean_error_le_of_symmetricElements`: any family of maps that keep the measure of any probability space, factors of different laws, other parts in each step and any square integrable start.
- `mean_error_le_of_multiplicityFree`: symmetry is needed for the second moments only, and not for the laws.
- `gelfand_pair_error_of_large_parts`: the share `1 / d` if each dropped part has at least `d` dimensions, as in Example 19.

**Without a decomposition.** `AISafetyAtlas.Learning.SymmetricProducts` asks instead that bounded invariant kernels commute (`Commuting`). It is enough that some symmetry swaps any two inputs, up to a fixed map (`commuting_of_swap`). `mean_error_le` is the bound for given directions, and
`exists_directions_of_symmetry` finds at most `m` directions for each step with `c = 1 / (m + 1)`. Here the factors are functions with values at each input, and the mean square is bounded at each input.

That commuting kernels are the same as a Gelfand pair is Lemma 9 of the note. One direction is in Lean (`IsMultiplicityFree.comm`), the other is not.

## Hilton's note

| Point | Print | Lean |
|---|---|---|
| One simplification (Theorem 3.1, informal) | For any random function: an error below `ε²` of the mean size of `f` times the size of `g`, with `O(1 / ε²)` bits; proved in finite dimension | `exists_sketch_lt`: below `ε²`, wherever that bound is positive, with at most `⌈1 / ε²⌉` real numbers, as ruled by the author: "bits" counts the numbers kept about `g`. `exists_sketch`: at most `1 / (m + 1)` with `m` real numbers. `exists_finite_sketch`: at most `2 / (m + 1)` with `3 m` bits and the size of `g`. Any probability space, any random function that is square integrable on inputs and draws together |
| Halfspaces (section 7) | First `k² ε² / 2^k`, then `O(ε² / 2^k)` with a pointer to the full analysis | `exists_halfspace_directions`: `2^(-k) / (m + 1)`, for any dimension above `0`. For the harmonic polynomials of degree at most `D`, as in print: `harmonic_halfspace_error`, `2^(-k) / N` with `N` the number of degree `D + 1`, and `harmonic_halfspace_error_le_kept`, `2^(-k) / m` with `m` the number that is kept, if `D + 2 ≤ n` |

The size of `g` has to be given apart from the bits. No finite list of summaries serves all `g`, since `g` may be multiplied by any number.

The relation of all these results is `RELATED`. The time that a step takes is not treated anywhere here.

## The proof

A kernel is a function of two inputs. The second moments of each factor are an invariant kernel, and so are their products. For the product of the remaining factors the trace is at most the scale, so at most `m` eigenvalues are above `1 / (m + 1)` of it. The operator is compact because its
trace is finite, and Mathlib has the spectral theorem for compact operators. The eigenfunctions have values at each input, and the projection on them is again an invariant kernel (`projection_invariant`).

The error is bounded by an induction from the last factor (`mean_error_le_of_algebra`). After one more factor the state splits into a part that is kept and a part that is dropped. The mean of exact answer times estimate is given by an invariant kernel. It commutes with the projection, so the two parts do
not mix.

For Gelfand pairs the kernels commute by Schur's lemma: on each irreducible part an operator that commutes with the group is a number, since the part has a finite dimension and occurs only once. The parts have a finite dimension because the mean of a projection over the group is a compact operator. A random
element of L² is first given values at each input, and it is cut off where its mean square is large; the bound passes to the limit.

For the bits, the kept numbers of a function of size `1` lie in a ball, and an error in one of them costs its eigenvalue. By volume `8 ^ m` ellipsoids cover the ball.

On the sphere a reflection swaps any two points, so the bound with `m` numbers needs no harmonic polynomials. To name the directions as the note does, the spherical harmonics are shown to be the parts of L² of the sphere (`AISafetyAtlas.Learning.SphericalHarmonics`). Values at points and the fact that two
harmonic polynomials that the rotations about an axis keep are proportional give irreducibility. The same fact, with the parity of the degree and the squared length, shows that no two parts are alike, so no count of dimensions is needed and every dimension is covered under all linear maps that keep lengths. Under
rotations alone, as in Example 4 of Wu's note, dimension at least three is needed. In the form of Definition 1 the rotations, with the topology of the operator norm, are a compact group, and the coset `g H` of the rotations fixing `u` goes to the point `g u`; this identifies L² of the cosets with L² of the sphere (`isGelfandDecomposition_sphere`). Then the bound of the linked analysis follows from `mean_error_le_of_multiplicityFree`: each part of degree above `D` has at least as many dimensions as the part of degree `D + 1` (`harmonic_halfspace_error`).

The note states its algorithm on the sphere with the uniform measure (sections 4 and 5), and so does the Lean. The linked analysis writes its inner products with Gaussian inputs; the bound it proves is the one shown here.

## How much the bound says

`m` well chosen fixed inputs have a mean squared error of at most `1 / m` of the scale, on any probability space (`exists_inputs`). So the number of directions alone does not show an advantage over sampling. What this result adds is that fixed directions, known before the factors are drawn, are
enough for a step by step estimate on infinite spaces. Bounds on the errors of all budgets added up are shown for products of any number of factors on finite sets of inputs (`LAND-ERROR-OVER-BUDGETS-001`, `LAND-BUDGET-LEVELS-001`), and for one factor on any probability space: one list of functions serves every length, and the errors of all lengths add up to at most the scale (`exists_list_sketch`, Section 3.1 of Basu and others, 2026).

The error of sampling itself is the scale less the mean square of the true mean, over the number of samples (`SymmetricElements.sampling_error`, p. 10 of Wu's note). The note writes "about", for a mean square that is bounded away from the scale; `SymmetricElements.sampling_error_bounds` has the two bounds.

## What is not shown

- How fast the eigenvalues fall. The note has numerical results on this.
- The time it takes to compute the inner products.
- The case without symmetry for infinitely many inputs, apart from one simplification.
- Anything about one given product or a trained network: the errors are means over the draw of the factors.

## Examples

`AISafetyAtlas.Examples.Learning.SymmetricProducts`: `hundred_directions` (weights in ten dimensions, at most `99` numbers per neuron, an error of at most one percent of `2^(-k)`), `sphere_parts` and `harmonic_directions` (the harmonic polynomials of degree at most `2` in ten dimensions, an error of at most `2^(-k) / 210`), `shifted_waves` (one function on a circle, turned by random angles) and `one_turn`
(one simplification) and `thirty_bits`.

`AISafetyAtlas.Examples.Learning.GelfandPairs`: `shuffled_copies` (the product of shuffled copies of one function on `n` points, estimated from the means alone) `frequencies_error` (complex functions on a circle, turned by random angles, with a few frequencies), `frequencies_step_errors` (the errors of the steps add up), `turning_operator_frequencies` (Lemma 3 on the circle), `constants_by_growth` (Example 19 with two parts) and `cube_monomials` (Example 5).

`AISafetyAtlas.Examples.Learning.CubeSymmetries`: the cube with changes of sign and permutations of the coordinates, whose parts are the homogeneous polynomials of each degree (`isGelfandDecomposition_octahedral`, Example 6; `reflections_eigenfunctions` and `octahedral_eigenvalues`, Remark 7).

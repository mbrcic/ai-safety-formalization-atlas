# Diagram summation for cumulants

Result: `LAND-DIAGRAM-SUMMATION-001`, module `AISafetyAtlas.Learning.DiagramSummation`.

## Source

W. Wu, V. Lecomte, M. Winer, G. Robinson, J. Hilton and P. Christiano, *Estimating the expected output of wide random MLPs more efficiently
than sampling*, arXiv 2605.05179, version 3 (2026): Definition A.1 (p. 15), Theorem S.2.1 (p. 35, restated p. 58), equation (23) and
Lemma S.7.1 (p. 59). The pages were read as images.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| Diagrams | A partition of *V = {(v, w) : 1 ≤ w ≤ k_v}*, connected if any two elements are joined by steps inside one *v* or one part; with some *k_v = 0* only when *r = 1* | `diagramBlock`, `IsConnected`. `isConnected_iff_isCutConnected`: for disjoint blocks this is the same as that every split of the blocks is crossed by a part, which is decidable; print has the form by steps and, in Lemma S.7.1, the join of two partitions. `IsMixed`: print's *[≤ M]*-mixed diagrams |
| Products | Lemma S.7.1, for powers of *Z_{j_v}* | `jointCumulant_prod`: products of any variables over any disjoint finite blocks, no moment assumption. `cumulant_biUnion`: the same for any moment function with value *1* at the empty set |
| Multilinearity | Equation (23) | `cumulant_multilinear`, for any moment function that expands in coefficients; for random variables, `jointCumulant_eval` with `jointCumulant_prod` |
| Theorem S.2.1 | *Z ∈ ℝⁿ* with finite moments, one polynomial *φ*, sum over *k ∈ ℕ^r* of *∏ φ^{(k_v)}(0)/k_v!* | `jointCumulant_eval`: any family of real variables on any probability space, positions in any nonempty finite type, a polynomial *φ_v* for each position, coefficients in place of derivatives, and only the moments of *∏ Z_{j_v}^{k_v}* with *k_v ≤ deg φ_v* finite. `jointCumulant_eval_deriv`: print's form, as a sum over all of *ℕ^r* |

The relation is `RELATED`.

## Witnesses

In `AISafetyAtlas.Examples.Learning.DiagramSummation`: the connected diagrams on *(1, 2)* by computation (three of the five partitions),
none on *(0, 2)*, the empty diagram on *k = 0* with one block. For a variable that is *1* with chance *1/3* and *0* otherwise, at
*r = 2* with *φ₁ = X* and *φ₂ = X²*, the formula gives *κ₃ + 2κ₂κ₁ = 2/27 + 4/27*, the covariance *2/9* computed directly; without the
third cumulant it would be *4/27*. At *r = 1* with *φ = X + 3* the empty diagram carries the constant term.

## Not formalized

- Theorem A.2 and its restatement S.3.5, with Hermite coefficients and *[≤ 2]*-mixed diagrams, and Corollary A.3.
- The results on random MLPs: Theorems 5.1, 5.2 and the growth bounds of section S.2.

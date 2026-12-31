# The permanent of a positive semidefinite matrix is a sum of squares

Result: `LAND-PERMANENT-SQUARES-001`, module `AISafetyAtlas.Learning.PermanentSquares`.

## Source

P. Christiano, E. Neyman and M. Xu, *Formalizing the presumption of independence*, arXiv 2211.06738, version 1 (2022), Appendix D.7.3, pp. 55–56. The
pages were read as images.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| Sum of squares | `A_ij = ⟨vⁱ, vʲ⟩` for `vⁱ ∈ ℝⁿ`: `perm(A) = (1/n!) ∑_r (∑_σ ∏_i v^{σ(i)}_{r_i})²` | `n! • perm(Bᴴ B) = ∑_κ star(p_κ) p_κ`, with `p_κ` the permanent of the rows `κ` of `B` (`factorial_smul_permanent`). Any number of rows, any commutative star ring |
| Not negative | `perm(A) ≥ 0` for positive semidefinite `A` | For every real or complex positive semidefinite matrix (`permanent_nonneg`) |
| Observed terms | `Ẽ(perm(A), π) = ∑_{σ ∈ π} ∏_i A_{iσ(i)}` can be negative | The Laplacian of a triangle, with one cyclic shift: `−1` (`triangle_estimate` in the examples) |
| Gaussian moments | `E[(X₁ ⋯ X_n)²]` is the same sum with the weight `2^{|σ|}` for `|σ|` cycles | Not formalized. The weight is `2^{n − |σ|}`: for `n = 1`, `E[X₁²] = A₁₁`, not `2A₁₁` |

The relation is `RELATED`: print's identity, for any number of coordinates and over any commutative star ring.

## Not formalized

- The weighted sum for `E[(X₁ ⋯ X_n)²]`. It follows from Isserlis' theorem (`LAND-ACCURATE-ESTIMATES-001` has it) by counting the pairings of
  `{1, 1, 2, 2, …, n, n}` by the cycles they form.
- The better estimator for permutations that commute.

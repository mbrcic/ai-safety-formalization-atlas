# Joint cumulants

Result: `LAND-JOINT-CUMULANTS-001`, modules `AISafetyAtlas.Learning.JointCumulants` and `AISafetyAtlas.Learning.CumulantIndependence`.

## Source

P. Christiano, E. Neyman and M. Xu, *Formalizing the presumption of independence*, arXiv 2211.06738, version 1 (2022), Appendix D.5,
p. 48. The page was read as an image.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| Definition | Equation (4): `E[X₁ ⋯ X_n]` is the sum over partitions of products of cumulants | `cumulant`, `moment_eq_sum_finpartition`, and `cumulant_unique`: equation (4) fixes them |
| Variables | `X₁, …, X_n` | Any finite family at positions, so a variable may repeat (`jointCumulant`) |
| Low orders | `κ(X) = E[X]`, `κ(X, Y) = Cov(X, Y)`, equation (5) | `jointCumulant_singleton`, `jointCumulant_pair`, `jointCumulant_triple`; only the products in the formulas need a mean |
| Independence | A cumulant involving two independent variables and no others is `0` | `jointCumulant_union_eq_zero`: two independent groups of any size, no moment assumption |
| Gaussians | No cumulant past the second | `jointCumulant_gaussian_eq_zero`: any finite Gaussian vector, any means, from Isserlis' theorem |
| Sums and products | Used by cumulant propagation | `cumulant_add`, `cumulant_mul` |
| Converse | For bounded variables, vanishing of every cumulant involving both `X` and `Y` is equivalent to independence | `indepFun_iff_jointCumulant_eq_zero`: two finite families of variables bounded by one constant. `moment_union_eq_mul` and `integral_prod_mul_prod`: with no mixed cumulant the mixed moments factor, with no bound. The proof compares characteristic functions. `copied_sign_cumulant` applies it to two copies of a fair sign against a third |

The relation is `RELATED`.

## Not formalized

- Cumulants as the coefficients of the logarithm of the moment generating function, and their characterization by additivity.

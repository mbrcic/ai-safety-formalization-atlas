# Estimating a circuit by assuming that all nodes are independent

Result: `LAND-INDEPENDENT-GATES-001`, module `AISafetyAtlas.Learning.IndependentGates`.

## Source

P. Christiano, E. Neyman and M. Xu, *Formalizing the presumption of independence*, arXiv 2211.06738, version 1 (2022), sections 6.1 and 6.2 and
Figures 1 and 2, pp. 10–12. The pages were read as images.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| Circuits | Nodes that are inputs `z_{i_k}` or binary gates `f_k(x_{a_k}, x_{b_k})` with `a_k, b_k < k`; the output is the last node | `Node`, `run`; positions count from `0` |
| `P(C)` | The chance that `C(z) = 1` for uniform `z` | `trueChance` |
| The estimate | Inputs `1/2`; AND `p q`, OR `1 − (1 − p)(1 − q)`, "and similarly for other functions" | `estimate` with `chance` for every operation on two bits; `chance_and`, `chance_or`, `chance_xor` |
| When it is right | "would be correct if the two AND gates were independent" | `chance_eq_of_indepFun`: exact for independent inputs on any probability space |
| Figure 1 | `C(1, 1, 0) = 0` | `figure_run` |
| Figure 2 | Estimates `3/4, 1/2, 3/4, 3/8, 3/8, 30/64`; `P(C) = 2/8` | `figure_estimate`, `figure_rules` |

The relation is `RELATED`: print's definitions and figures.

## Not formalized

- The estimators of Appendix D that track correlations between nodes.

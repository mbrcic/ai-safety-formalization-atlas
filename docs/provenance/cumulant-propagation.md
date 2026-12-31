# Cumulant propagation

Result: `LAND-CUMULANT-PROPAGATION-001`, module `AISafetyAtlas.Learning.CumulantPropagation`.

## Source

P. Christiano, E. Neyman and M. Xu, *Formalizing the presumption of independence*, arXiv 2211.06738, version 1 (2022), Appendix D.6 and
Algorithm 1, pp. 48–50, with the circuit model of D.1, p. 44. The pages were read as images.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| Tuples | Sorted tuples of wires, an argument `π` of tuples | Sets of positions `(wire, copy)`, with `wires` their tuple; `π` a set of tuples |
| Rules | Constant, input, sum and product, the product summing over splits of positions `2, …, r` | `estimate`, by recursion on a weight that each rule lowers |
| Exactness | The rules follow from equation (4) | `estimate_eq`: if every cumulant outside `π` is `0`, every tuple gets its joint cumulant |
| Every tuple kept | — | `estimate_univ`: the estimate of a wire is its mean |
| Time | `Õ(|π|²)` after speeding up | Not formalized |

The hypotheses are D.1's: independent standard normal inputs, gates that read earlier wires, and one input wire for each label.

The pseudocode writes `N = 1` and `N = 2` where the length `r` of the tuple is meant, and `x_a` for the second factor of the product rule
where `x_b` is meant. The formalization follows the text and equation (4).

The relation is `RELATED`.

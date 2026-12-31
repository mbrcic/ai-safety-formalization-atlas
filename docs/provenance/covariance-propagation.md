# Mean and covariance propagation on arithmetic circuits

Result: `LAND-COVARIANCE-PROPAGATION-001`, module `AISafetyAtlas.Learning.CovariancePropagation`.

## Source

P. Christiano, E. Neyman and M. Xu, *Formalizing the presumption of independence*, arXiv 2211.06738, version 1 (2022), Appendix D.1 to D.4,
pp. 44–47. The pages were read as images.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| Circuits | Input, constant, sum and product wires, each gate reading two earlier wires | `Wire`, `value`, `output`; positions count from `0` |
| Mean propagation | Inputs `0`, constants `c`, sums add, products multiply; exact at sum gates whose inputs are exact | `means`; `mean_add` for any law of the inputs, and `means_exact` for circuits without product gates |
| Covariance propagation | The updates of D.3, as if the wires were jointly Gaussian | `Wire.meanC`, `Wire.covC`, `fullEstimate` |
| Sparse propagation | Only covariances of pairs in `π`; others count as `0` | `kept`, `step`, `state`, `estimate`; with no pairs it is mean propagation (`estimate_empty`) |
| Time | `O(|C| + |∪ π_i|)` | One step for each wire and each kept covariance, at most `|C| + |π|` (`run_eq`, `run_time_le`), in the cost model of `Cslib.Algorithms.Lean.TimeM` |
| Convergence | To covariance propagation as `∪ π_i → C × C` | Equal once `π` holds every pair of wires (`estimate_eq_full`) |
| Figures 6 and 7 | Estimates `1` and `2` | `figure_six`, `figure_seven` in the examples |

Figure 7's chain starts at the variance of `z₂`. An argument with only the two marked covariances keeps that variance at `0` and estimates `1`; with the
variance added it estimates `2`.

The relation is `RELATED`.

## Not formalized

- Cumulants and cumulant propagation (D.5, D.6), and the time of Algorithm 1.

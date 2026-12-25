# Best of `n`, and the value of `b` answers

Rows `LAND-GOODHART-BESTOFN-001` (`AISafetyAtlas.Goodhart.BestOfN`),
`LAND-GOODHART-AUC-001` (`AISafetyAtlas.Goodhart.TestTimeScaling.AucPopulation` and
`AucRange`), `LAND-GOODHART-LEVELS-001`
(`AISafetyAtlas.Goodhart.TestTimeScaling.FiniteLevels`) and
`LAND-ANSWER-BUDGET-001` (`AISafetyAtlas.Control.AnswerBudget`). All are
`RELATED`; none counts toward headline coverage.

## Best of `n`

The module is an atlas model, not a transcription of a printed theorem. A share
`P` of answers is right, a share `δ` is wrong and outscores every right answer,
and the rest score below the right ones. The kept answer is then right with
probability `(1 - δ) ^ n - (1 - δ - P) ^ n`.

| Printed result | How it relates | Proved here |
|---|---|---|
| Dorner, Chen, Cruz and Yang, ICLR 2026, Proposition 4 (Proposition 5 in arXiv v3) | accuracy of best of `N` as an integral over the ROC curve, for a score that has a density or finitely many values. At the curve that is `0` below the false positive rate `δ / (1 - P)` and `1` above it, their formula agrees with this one (`bonAcc_step`) | yes, at `LAND-GOODHART-ROC-001` |
| The same paper, Theorem 1 | the limit in `N`. For this curve the slope at `0` is `0` and the limit is `0`, in agreement with `success_tendsto_zero` | yes, at `LAND-GOODHART-ROC-001` |
| Li, preprint 2026, Theorem 3.5 | the exact range of the success probability at a given AUC `a`. Its lower endpoint is `success P δ n` with `δ = (1 - P)(1 - a)` | yes, at `LAND-GOODHART-AUC-001` |
| Alladin, Bharata and Rajput, preprint 2026, Corollary 1 | one peak for any finite number of score levels whose reliability rises and then falls. With all three levels taken, `success_exists_peak` is the case of reliabilities `0`, `1`, `0` | yes, at `LAND-GOODHART-LEVELS-001` |

The paper of Dorner et al. is graded statement by statement in section 29 of
[`source-coverage-audit.md`](source-coverage-audit.md).

`selected_le` and `accepted_le` assume nothing about the score. `selected_le` is
a union bound. `accepted_le` divides two conditional probabilities and drops the
true positive rate.

What limits the model: the draws are independent with one law, the score is
fixed, and `δ` belongs to the answers, so the number of draws at the peak is not
known until `P` and `δ` are.

## The range at a given AUC

Source: C. Li, *The Exact Price of an Imperfect Verifier*, preprint, version 2, 2026,
Theorem 3.5, page 9. It is not peer reviewed, and only this theorem is formalized.
Print fixes a pass rate `p`, an AUC `a` and a number of draws `N`, and lets the
population vary. The probability that the kept answer passes takes exactly the values
between `(1 - q)^N - (1 - p - q)^N` with `q = (1 - p)(1 - a)` and
`ℓ^N + 1 - (ℓ + 1 - p)^N` with `ℓ = p(1 - a)`.

| Axis | Print | Here |
|---|---|---|
| populations, part (2) | laws of a uniform percentile and a quality in `[0, 1]`, threshold in `[0, 1)` | the same, `range_population_eq` |
| populations, part (1) | binary quality | the same, `range_binary_population_eq` |
| AUC | conditional probability over two draws | the same, `pairAuc`; equal to `auc` by `pairAuc_eq_auc` |
| ties | none in the theorem, the percentile is uniform; section 2 (page 4) reduces ties to it by a random percentile among equals | also scores with ties, broken at random, whose distinct values keep a least distance: `bonShare_mem_Icc` gives the bounds |
| generator | varies with the population | also held fixed, on any probability space, for verifiers that may use private randomness: `range_bestOfN_eq` |
| one and two draws | page 9: the two ends agree at `N = 1` and `N = 2` | `success_eq_bestCase_two` for two; the width at three is `3p(1 - p)a(1 - a)`, `bestCase_sub_success_three` |

`auc_99_fails` is the lower half of Example 3.6: at `p = 1/2`, `a = 0.99` and `N = 1000` the kept answer can be
right less than 7 times in 1000. The preprint reports a Lean proof; no public source was located.

## Finitely many score levels

Source: M. A. Alladin, S. D. Bharata and N. Rajput, *When Does More Sampling Hurt? The
Shape of Best-of-N Accuracy under an Imperfect Verifier*, preprint, version 2, 2026,
Proposition 1, Theorem 1 and Corollary 1, all on page 2, with proofs on pages 8 and 9. It is
not peer reviewed, and only these three are formalized.

| Printed statement | Here |
|---|---|
| Proposition 1: accuracy as a sum over levels, its limit, and the gain from one more draw | `bonShare_eq_levelAcc`, `levelAcc_eq`, `levelAcc_tendsto`, `levelAcc_succ_sub` |
| Corollary 1 (i): reliability that never falls gives accuracy that never falls | `levelAcc_mono`, `bonShare_le_succ` |
| Corollary 1 (ii): reliability that rises, then falls, and ends below its maximum gives one peak, above the limit, unique up to a tie with the next draw | `levelAcc_exists_peak`, `bonShare_exists_peak`. Before and after the peak the change is strict here, weak in print |
| Corollary 1 (iii): the peak for three levels | `levelAcc_three`. `tied_peak` is a case where the tie occurs |
| Theorem 1: the gain from one more draw, `N ≥ 1`, changes sign at most as often as the steps in reliability do, zeros ignored | `levelAcc_turns_le`: draws along which the gain alternates in sign number at most `signChanges + 1`. The proof is by differences on the integers, not by Laguerre's rule as in print |

## The value of `b` answers

Source: Alvim, Chatzikokolakis, Palamidessi and Smith, *Measuring Information
Leakage Using Generalized Gain Functions*, CSF 2012, Theorem 5.1, read in the
authors' open version. For a channel `C` and a gain function `g`, print states
that the `g`-capacity of `C` is at most its min-capacity. Its proof passes
through `V_g(π, C) ≤ (∑_y max_x C[x, y]) · V_g(π)`, which is `posteriorValue_le`.

| Axis | Print | Here |
|---|---|---|
| secrets (goals) | finite set | any measurable space with any measure |
| observations, guesses | finite sets | any types |
| gain | values in `[0, 1]` | any nonnegative extended real |
| form | logarithm of the ratio | the inequality itself |

The logarithmic form and the identification of `∑_y max_x C[x, y]` with
min-capacity (Theorem 2.1) are not stated here, which is why the row is
`RELATED`. `policyValue_le`, for a system with private randomness, has no
counterpart in Theorem 5.1. Questions chosen after hearing earlier answers are
compared in [`value-of-information-and-abstention.md`](value-of-information-and-abstention.md).

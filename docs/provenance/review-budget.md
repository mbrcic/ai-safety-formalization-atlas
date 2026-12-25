# When a proved limit rules out paying for more work, and how much review pays

Rows `LAND-BUDGET-BOUNDS-001` (`AISafetyAtlas.Decision.BoundsAndBudgets`) and `LAND-REVIEW-BUDGET-001`
(`AISafetyAtlas.Control.ReviewBudget`). Both are `RELATED` and do not count toward headline coverage.
No novelty is claimed.

## Sources

- C. F. Manski, *Adaptive partial policy innovation: coping with ambiguity through diversification*,
  cemmap working paper CWP10/08, 2008, equations (4) to (7), printed pages 9 and 10, and (21) and (22), pages 17 and 18. The related article
  in International Economic Review 50(4), 2009, was not compared.
- I. Klebanov, *Graph convex hull bounds as generalized Jensen inequalities*, Bull. London Math. Soc.
  56(10), 2024, Theorem 3.4, in arXiv:2304.04856v2. The journal file was not compared.
- A. Xu and M. Raginsky, NeurIPS 2017, Lemma 1, and T. M. Cover and J. A. Thomas, *Elements of
  Information Theory*, 2nd ed., Theorem 7.12.1, as in
  [`value-of-information-and-abstention.md`](value-of-information-and-abstention.md).
- `mbrcic/algodesign` (Apache-2.0, same author), `lean/AlgoDesign/Approx/Stopping/Bracket.lean`,
  `Timing.lean` and `TestValue.lean`, from which `BoundsAndBudgets` is adapted.

The idea that a limit theorem tells you where not to spend effort is in M. Brcic and R. V. Yampolskiy,
*Impossibility Results in AI: A Survey*, arXiv:2109.00484v2, section 3: such results circumscribe what is
possible, "which enables us to direct our efforts better and do better risk management".

## One purchase

| Axis | Manski, (4) to (6b) | Here |
|---|---|---|
| states | any set `S`, with welfare `α_s` and `β_s` | the gain `β_s - α_s` as one number in `[a, b]`, in any linearly ordered field |
| choice | fraction `δ` of people given `b` | probability `q` of buying |
| largest regret | `δ M(a)` and `(1 - δ) M(b)` | `regret_le`, with `M(a) = a⁻` and `M(b) = b⁺` |
| best choice | (5): `δ = M(b) / (M(a) + M(b))` | `regret_mix_le`, `le_max_regret` |
| plain yes or no | page 10, `R(1, a) = M(a)` and `R(0, b) = M(b)`; pages 17 and 18, (21) and (22), with fixed costs | `min_le_max_regret`, `regret_le_min`, `next_step_minimax` |

## When to stop, and what a test is worth

`timing_lower` and `timing_upper` are adapted from `Timing.lean`. No printed source is cited for them.

`integral_posPart_sub_le` integrates the chord above `z ↦ z⁺` on `[-d, u]`, which is the upper envelope in
Klebanov's Theorem 3.4 for that function, and then takes the worst mean. Z. Drezner, *The Maximum Possible
EVPI*, INFORMS Transactions on Education 1(3), 2001, treats the largest value of perfect information over
all laws. Only its abstract was read, so it is not graded against these statements.

| Axis | `algodesign` | Here |
|---|---|---|
| numbers | rationals | any linearly ordered field; for tests, the reals |
| test | perfect, finitely many outcomes | any event on which one says yes, any probability space |

## How much review pays

| Step | Source | Here |
|---|---|---|
| information adds up over rounds | Cover and Thomas, Theorem 7.12.1 | `klDiv_law_le_expectedAsked`: counted by the answers bought, when the overseer decides as it goes |
| information bounds the gain | Xu and Raginsky, Lemma 1 | `exists_blind_integral_ge_of_asked` |
| the price of the answers | none cited | `exists_blind_net_gain_le`, `exists_blind_net_gain_nonpos` |

Write `m` for the expected number of answers bought, `c` for the most one carries and `k` for its price.
The gain is at most `√(m c / 2)` and the cost is `m k`. The difference is at most `c / (8 k)`, and it is not
positive once `m ≥ c / (2 k²)`.

Both constants are best possible, by `eighth_is_sharp` and `half_is_sharp` in
`AISafetyAtlas.Examples.Control.ReviewBudget`. The examples that show it use weak answers. Since a gain
in `[0, 1]` cannot pay for more than `1 / k` answers anyway, the bound on `m` says something new only when
`c < 2 k`.

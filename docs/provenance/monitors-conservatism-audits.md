# Monitors that fail together, an agent kept cautious by its losses, and audits of strategic agents

Rows `LAND-APPROVAL-MONITORS-001` (`AISafetyAtlas.Oversight.ApprovalMonitors`),
`LAND-CALIBRATED-CONSERVATISM-001` (`AISafetyAtlas.Oversight.CalibratedConservatism`) and
`LAND-STRATEGIC-AUDITS-001` (`AISafetyAtlas.Oversight.StrategicAudits`). All are `RELATED` and do not count
toward headline coverage. No novelty is claimed.

## Sources

- L. Zanolini, *Correlated Failures of AI Approval Monitors*, arXiv:2610.29178v1, 2026.
- W. Overman and M. Bayati, *Calibrating Conservatism for Scalable Oversight*, arXiv:2605.28807v1, 2026.
- S. Das, F.-Y. Yu and Y. Zhang, *Optimally Auditing Adversarial Agents*, AAAI 2026, 40(20), 16787-16794,
  doi:10.1609/aaai.v40i20.38722. The budgeted setting is only in the full version, arXiv:2604.25085v1.

## Monitors that fail together

| Printed | Here |
|---|---|
| Definition 4, with factual checks and an asynchronous network | `BadExecution`, `GoodExecution`: infinite sequences of approvals, rejections and clock ticks |
| Proposition 5 (i), (ii) | `safe_ofFamily_iff`, `live_ofFamily_iff`: derived from the executions, not taken as definitions |
| Proposition 5 (iii), for every decision rule | `exists_safe_live_iff`: a rule is any predicate on the events so far. Print says "in any timing model"; `crossCover_of_prompt` shows that the condition is needed even when every honest verdict comes in within the first events |
| Proposition 5 (iv) | `safe_and_live_iff_between`, `safe_iff_subset_kernelRule`, `live_iff_survivorRule_subset`, `kernelRule_live_iff`, `survivorRule_safe_iff` |
| Proposition 5 (v), and the remark on pooled families | `noTwoCover_union_iff`; the strict case is `pooled_fails` in the example module |
| Proposition 3, for approvals | `exists_safe_live_same_iff`. The printed rule also decides rejections; that half is not here |
| Threshold case, and majority at `n = 2f + 1` | `threshold_safe_and_live_iff`, `threshold_exists_iff`, `majority_of_safe_of_live` |
| Proposition 8, criterion | `exists_counting_iff`: no counting rule exactly when some `y`, `z` have `y(m) + z(m) ≥ 1` for every `m`, which is `ν ≥ 1`. The value `ν` itself, the best margin `1 - ν` and weights on rejections are not here |
| Proposition 8 (iii), for `r = m - 1` | `grid_exists_counting_iff`. Print's `m ≤ r c / (c - 1)` becomes `c ≤ m` |

The families need not be antichains. Propositions 6 and 7 and the measurements are not here.

## An agent kept cautious by its losses

| Printed | Here |
|---|---|
| Lemma 4.8 | `act_eq_base` |
| Theorem 4.10 | `average_loss_le`. Print has `α` in `[0, 1]`; only `0 ≤ α` is used |
| Lemma A.2 with Definition 3.1, any window `K` | `level_le_of_window`, `average_le_of_window`. The loss need only average at most `α` over the window |
| Proposition A.3 | `transient_is_sharp`, in the example module |
| Lemma B.1 and equation (11) | `average_le_of_noise`: any bound `b` on how far the running sum of errors falls. The probability bound of Proposition B.2 is not here |
| Proposition B.4 | `average_le_of_delay` |
| Proposition C.2 | `loss_act_eq_zero`, and `average_loss_le_of_margin` for the loss over time. The second half, that above the threshold every maximizer is harmless whatever the tie-break, is not here |
| Lemma C.3 | `penalty_ge_of_error`. Corollary C.4 is this with `loss_act_eq_zero` |
| Proposition C.6, Corollary C.7 | `loss_act_lt`, `loss_act_eq_zero_of_gap`. The second half of C.6, about every maximizer, is not here |

States and actions need not be finite, except where the threshold is a maximum over them.

## Audits of strategic agents

| Printed | Here |
|---|---|
| Lemma 1 | `bestReports_of_lt`, `bestReports_of_gt`, `bestReports_of_eq`, by the pay of a type instead of its index |
| Proposition 1 | `optimum_not_attained`, in the example module, on the game of Figure 1 |
| Lemma 6 | `isAdaptiveEquilibrium_dictator_iff` |
| Theorem 4 (equality), and the first equality of the remark on welfare | `exists_adaptive_unique`, `adaptive_isLUB_iff`, `adaptive_welfare_isLUB_iff` |
| Lemma 7 | not here. It finds a best equilibrium in which one type pools, for the *same* audit plan. `exists_adaptive_unique` takes its place in the proof of Theorem 4 and changes the plan |
| Lemma 8 | `pooling_top_isAdaptiveEquilibrium`, `revenue_pooling_top_le`, with a stronger budget condition (below). Print leaves out the factor `n` |
| Lemma 9 | `isAdaptiveEquilibrium_budgetDictator_iff` |
| Lemma 10 and Theorem 5 (equality) | `budget_isLUB_iff` for large budgets, `threat_isLUB_iff` for every budget under the printed definition |

The algorithms and their running times (Theorems 1, 3, 4 and 5), the learning result (Theorem 2),
Proposition 2, Theorem 6, Lemmas 2 to 5 and 11, and the second equality of the remark on welfare are not
here.

### The budget in the full version

Section 5.1 defines the budgeted strategies as those with an equilibrium and with at most `B` audits at each
of their equilibria. The report distributions that are not equilibria carry no condition.

- Under that definition Lemma 8 is false. In the game of Figure 1 with `n = 1` and `B = 1/8`, which is below
  the lemma's `nβ = 1/4`, a strategy that audits everybody when all agents report the high type has
  truth-telling as its only equilibrium. It uses `1/8` audits there and gives the principal `2`, while the
  lemma's bound is `1/2` (`small_budget_threat`).
- If the budget must hold for every report distribution, as the lemma's proof uses and as the source's
  footnote 7 suggests, the lemma is true. Then the equality of Theorem 5 fails for the same game and
  budget: the left side is at most `1/2` and the right side is `2` (`small_budget_no_equality`).

Under the first reading the equality holds for every budget, but the strategy that the source returns for
`B ≤ nβ`, which spends the budget on the highest report, is not optimal. Under the second the equality holds
for `B > nβ`. The AAAI paper does not contain this section.

### One type pools, not another

The source pools all misreporting types at the lowest best false report. Here they pool at the lowest type
that is willing to be truthful, with all false reports made equally good. The principal gains at least as
much, needs no more audits, and no other equilibrium has the same distribution of reports. So Theorem 4's
equality holds with every value reached, without the `ε` of slack in the source's proof.

## What none of these say

Which monitors can be fooled together, whether the overseers notice harm, and what agents gain from a false
report are inputs. The theorems say what follows from them.

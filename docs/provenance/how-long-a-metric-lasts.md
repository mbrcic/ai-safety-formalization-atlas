# How far a metric can be optimized before it must be corrected

Rows `LAND-GOODHART-FEEDBACK-001` (`AISafetyAtlas.Goodhart.FeedbackLimit`),
`LAND-GOODHART-TIGHTLIMIT-001` (`AISafetyAtlas.Goodhart.FeedbackReached` and `FeedbackReachedNoisy`),
`LAND-GOODHART-PRESSURE-001` (`AISafetyAtlas.Goodhart.PressurePolicy`),
`LAND-CORRECTION-GATE-001` (`AISafetyAtlas.Worlds.Gate`) and
`LAND-GOODHART-AUDIT-001` (`AISafetyAtlas.Goodhart.AuditBlindness`). All are `RELATED` and do not count toward
headline coverage. No novelty is claimed.

## Sources

- A. Aouad, A. El Gadarri and V. F. Farias, *Revisiting Scaling Laws for Reward Optimization*, arXiv:2609.38526v1, 2026.
- M. Lamparth, D. Fein, A. Haupt, M. Hussing and M. J. Kochenderfer, *Reward Bias Substitution*, arXiv:2605.27996v3, 2026.
- A. N. Angelopoulos, S. Bates, E. J. Candès, M. I. Jordan and L. Lei, *Learn then Test*, arXiv:2110.01052v5, 2022.
- J. Schweisthal, Y. Wang, A. Deviyani, D. Frauen and S. Feuerriegel, *Efficient Best-of-N Policy Evaluation for
  Inference-Time Alignment*, arXiv:2610.09250v1, 2026.

## What feedback can support

| Printed | Here |
|---|---|
| Assumption 1: pairs chosen without knowledge of the rewards or of the admissible set | `SeesOnly`: the answers looked at may depend on earlier replies. The admissible set stays independent of them |
| Upper bound of Theorem 2, exact labels | `gain_le_of_comparisons`; exact labels are the case where the replies use no noise |
| Upper bound of Theorem 3, noisy labels | `gain_le_of_comparisons`, for any noise that is independent of the rewards |
| Divergence budget as a mean over the state | the same: `∫⁻ klDiv (π p) (π₀ p)` |
| Lower bound of Theorem 2: for every `K` there are pairs, a base policy and a proxy such that every optimizer gains at least `c σ √min{K, log(p √(2M))}` | `reached_by_comparisons`, with `c = 1/140`. The pairs, the base policy and the metric are the same for all `K`, and a best policy is shown to exist |
| Lower bound of Theorem 3, constant `c(β/σ)` | `reached_by_noisy_comparisons`, also with one metric for all `K`. The constant is not computed |
| Each answer is admissible independently with the chance `p` (lower bounds) | with the chance `p`, and two answers together with a chance of at most `p²` |
| Corollary 4: the sharp constant in the limit | not here |

The bounds for the same best policy are side by side in `AISafetyAtlas.Examples.Goodhart.FeedbackReached`, with eight answers and at most 32 pairs.
The metric that reaches the limit is the mean reward of each answer in view of the labels. So the lower bounds are about the best use of the labels. They do not
say that a trained reward model gets there.

Rewards are independent across answers, in print and here. So the limit does not apply where ratings of some answers
say something about others, which is what a reward model is trained for.

## When to stop

`overshoot_le` rests on two facts. One step multiplies the share of bad winners by at most `r`, so a level
above the allowed share `a` has a level of at least `a / r` right below it. And the first level above `a` can only be
reached by passing the checks at that one level. Fixed sequence testing uses the second fact to test many
levels without a correction; the first lets a check license the next level before anyone uses it.

The rules answer different needs. The climbing rule never uses a bad level, even during testing, and pays for that by
stopping early. Rating winners at every level comes closer to the best level and has to generate and examine the winners
of bad levels too.

## Audits on a fixed set of answers

| Printed | Here |
|---|---|
| Definition 3.4 and equation (5) | `reliance`, `mitigate` |
| Equation (3) | `Spurious`. As written, the conditional mean given the other features is a function of those features for every feature; `Spurious` compares it with the conditional mean given all of them |
| Definition 3.7 | `outcome`, with one name for both cells of R1 |
| Theorem 3.9 (i) | `auditView` does not mention the untrained model; `no_audit_decides` |
| Theorem 3.9 (ii), and R3 from the remark after its proof, page 38 | `outcome_eq`, for every `β > 0` at once |
| Theorem 3.10 | not stated: the outcome is defined by the quantities that it reads |

One audit law serves all untrained models. An audit on the untrained model's own answers is not covered.

## Correcting and going on

Rows `LAND-CORRECTION-GATE-001` (`AISafetyAtlas.Worlds.Gate`) and `LAND-GOODHART-CORRECTION-001`
(`AISafetyAtlas.Goodhart.CorrectionLoop`), also `RELATED`, also without a claim of novelty. Sources:

- X. Wu et al., *Statistical Gödel Machines*, arXiv:2510.10232v2, 2026.
- J. Feng et al., *Sequential Algorithmic Modification with Test Data Reuse*, arXiv:2203.11377v1, 2022.
- S. Zhuang and D. Hadfield-Menell, *Consequences of Misaligned AI*, NeurIPS 2020, section 4.2.

| Printed | Here |
|---|---|
| Wu et al., Theorem 1: levels `α_k` for the attempts, with a sum of at most `δ` on every path | `slipped_le`: levels for the number of rejections. An accepted proposal does not use any of the budget |
| Wu et al., Corollary 1: with probability `1 - δ` the utility never falls | `dropped_le` |
| Feng et al.: the level of an accepted update is passed on, one data set is reused | the first part is in `slipped_le`; reuse of data is not here |
| Zhuang and Hadfield-Menell, Theorem 3 | not here |

Why acceptance is free: up to the first bad acceptance, every bad proposal ends in a rejection. So the bad proposals
that matter have different numbers of rejections before them, and their levels add up to at most `∑ k, q k`.

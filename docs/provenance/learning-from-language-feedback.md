# Learning from language feedback

Row `LAND-LANGUAGE-FEEDBACK-001`, modules `AISafetyAtlas.Learning.LanguageFeedback.*`. The row is `RELATED` and does not
count toward headline coverage.

Source: W. Xu, A. Nie, R. Zheng, A. Modi, A. Swaminathan and C.-A. Cheng, *Formalizing Learning from Language Feedback
with Provable Guarantees*, ICML 2026, PMLR 306:141565-141599 (sha256
`a6437bccf62c15a86a6c8a9d641ddf835319e8fc76de7534e8c3fcaf75c6b8a8`). Pages 4 to 6, 18 and 21 to 24 were read as images. The
places named below read the same in arXiv:2506.10341v2. Searches found no erratum and no later version (checked 2026-12-28).

## Statement by statement

| Printed | Here | Relation |
|---|---|---|
| Sections 2.2 and 2.3, Assumptions 2 and 3 | `Problem`, `Unbiased`, `Bounded` | as printed; actions, replies and hypotheses of any type |
| Definitions 2 and 3, transfer eluder dimension | `Dependent`, `Independent`, `dim` | as printed |
| Definition 4, eluder dimension | `EluderIndependent`, `eluderDim` | as printed |
| Definition 5 and Proposition 1 | `Discriminative`, `dim_scaled_le_eluderDim` | **stronger hypothesis**: the condition is asked of every hypothesis and not only of the true one, see below |
| Algorithm 1, HELiX | `IsHELiX`, `exists_isHELiX` | stated for the actions a policy may take; Lemma 5 is `consensus_of_mixed` |
| Proposition 3 and Lemma 2 | `card_surprises_le`, `sum_errors_le` | repaired |
| Theorem 1, expanded statement in appendix B.3 | `PrintedTheorem` | **false**: `not_printedTheorem` |
| the same at the scale `1 / T ^ 2` | `regret_le_of_dim` | repaired: `2` in place of `1` as the constant term |
| Table 1, yes or no | `card_le_dimAt_yesNo` | the matching lower bound, `|S| ^ L - 1` |
| Table 1, index of the first mistake, `O(L * |S|)` | `card_pow_le_dim`, `dimAt_firstWrong_le`, `sq_le_dimAt_placeLoss` | **false** as defined; at the truth it holds for the loss `contradicts`, and is false for the loss of appendix C.4 |
| Table 1, correction of the first mistake, `O(L)` | `card_pow_le_dim`, `dimAt_correction_le` | **false** as defined; at the truth it holds for the loss `contradicts` |
| Table 1, demonstration; Example 2, bitwise feedback | `dim_le_one` | holds for the loss `contradicts`; with the printed loss of Example 2 the dimension is `L` and not `1` (by hand) |
| Theorem 3, squared losses; appendix E | | not here. Theorem 3 is stated at the same scale as Theorem 1; it was not examined |

Not in the paper: `dimAt`, `regret_le_of_dimAt`, `dimAt_firstWrong_le_of_loss`, `dimAt_correction_le_of_loss`, `follow`, `regret_follow_le`, `regret_correction_le`,
`exists_regret_yesNo_ge`, `exists_regret_steps_ge`.

## Why Theorem 1 fails

The scale is `ε = max (1 / T ^ 2) g`, where `g` is the smallest difference in reward between the truth and another
hypothesis. Two steps of the proof do not hold when `g` is the larger one.

- Lemma 2 says that widths of at most `ε` never occur. A width can be exactly `g`. The dimension counts widths that are
  strictly larger than `ε`, so an action with that width costs nothing in the bound, and it can be taken forever.
- The last step says that `ε ≤ 1 / T ^ 2` by definition. The definition gives `ε ≥ 1 / T ^ 2`.

In `trap`, one action is worth `0.9` under the wrong hypothesis and `0.4` under the right one, and another is worth
`0` and `0.5`. Both differences are `0.5`. A third action would settle the matter, and no hypothesis finds it best. After a
first random action that is not the third, the algorithm takes the first action forever and loses `0.1` each time.

The printed `max` may be a slip. With `min` in its place the last step is right, and `regret_le_of_cover` gives the bound with `2` in
place of `1`, if its cover is taken at that scale and its dimension at `1 / T ^ 2`. `max` is printed in Theorem 1, in equation (2) and in
Theorem 3. A dimension measured at a scale strictly below `g` would do as well, if the confidence width stays at `1 / T ^ 2`: then every
width that is not `0` is counted. If the width takes the larger scale too, it grows like `ε * T`, and a wrong hypothesis may never be
ruled out. These remarks are by hand. Where `g ≤ 1 / T ^ 2`, as in the example of the hidden sequence, print and repair agree up to the
constant.

The failure is one for long times. By a calculation outside Lean, the regret in `trap` passes the printed explicit bound at about
`T = 10 ^ 9` at the latest.

## Why two entries of Table 1 fail

The definition asks, for each action in the sequence, for some pair of hypotheses that agrees on what came before. The pair
may change from action to action. Take the attempts that end in the same step `s`, one for each beginning, and compare the
hypotheses "this beginning, then `s`" and "this beginning, then another step". They differ in the reward of that attempt. At every other of
these attempts the first mistake is in the beginning, so both give the same feedback there. There are `|S| ^ (L - 1)` beginnings.

The proof of the second entry compares hypotheses with the truth, and the proof of the third fixes one pair. In appendix C.1 the paper
itself takes a pair for each action.

The regret bound compares a remaining hypothesis with the truth and never two others. So it holds with `dimAt`, and the
paper's conclusion for corrections is recovered.

How much a loss charges matters too. Definition 3 allows any scale above `ε`, so small losses add up slowly and an attempt can be
repeated. The loss of appendix C.4 for the place of the first mistake charges `1 / L ^ 2` for a contradiction by one step. With it the
dimension is at least `L ^ 2`, even at the truth (`sq_le_dimAt_placeLoss`), and at most `L ^ 2 * (L * |S| + 1)`. In general a
loss that charges at least `1 / n` costs a factor of at most `n`. So the exponential gain stays, and the exact entries depend on the loss.
Appendix C.4 and Example 2 hold the scale at `ε` where Definition 3 allows larger ones. At a fixed scale below `1 / (2 * L)` the second
entry holds at the truth with the loss of the paper. The regret bound is not derived here for `placeLoss`, because the replies are any
numbers and the loss is then not bounded by `1`.

The losses printed in appendix C.4 for corrections and demonstrations count agreements, so they are not unbiased and
`card_pow_le_dim` does not speak about them. For corrections, the loss read literally makes things worse: a hypothesis that is wrong
at every step has loss `0`, and all `|S| ^ L` attempts are independent if `|S| ≥ 2`. This is an argument by hand, not in Lean.

A sequence may repeat an action, as in the paper, where feedback that says nothing gives an infinite dimension. Without repeats the two
entries still fail as defined, but the bound `L ^ 2` can fail for small `L`, and no scale would repair Theorem 1.

## Why Proposition 1 has a stronger hypothesis

Definition 5 calls a problem discriminative if the true feedback and reward satisfy the condition. The proof in appendix C.1 uses the
condition for whichever hypothesis gives the feedback. With the true one only, the statement fails: take one action with the rewards `0`,
`0.5` and `1`, where the first is true and the two others give the same reply, unlike the first. The eluder dimension is `1` and the
transfer eluder dimension is infinite. This example is by hand, not in Lean.

## Limits

The counterexamples are to the statements as transcribed here. Lean checks the proofs and not the reading of the definitions; the
table above says where each one is taken from.

The lower bound for yes or no is the known one for search with a membership test. The hidden sequence is a model of
reasoning steps with one right answer and a truthful teacher. Wrong or misleading corrections are not covered.

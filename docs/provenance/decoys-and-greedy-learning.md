# Decoys: when a learner that never explores corrects itself

Row `LAND-DECOYS-001`, modules `AISafetyAtlas.Learning.Decoys.*`. The row is `RELATED` and does not count toward headline
coverage.

Source: A. Slivkins, Y. Xu and S. Zuo, *Greedy Algorithm for Structured Bandits: A Sharp Characterization of Asymptotic
Success / Failure*, NeurIPS 2025, from proceedings.neurips.cc (sha256
`0f38c587f0a60ccf56d7b20d83f1000e7ebc0a10a854c60976e680dbeeb3fc18`). Pages 5, 7, 8 and 37 were read as images, sections 2
to 5 and appendices A, E and G as text.

## Statement by statement

| Printed | Here | Relation |
|---|---|---|
| Section 5, the setting | `LanguageFeedback.Problem` | wider: the reward need not be seen, replies may be infinitely many |
| GreedyMLE, (5.1) and (5.2) | `likelihood`, `IsGreedy`, `total_le_total_iff` | the first steps may depend on what was seen; ties are allowed |
| Definitions 5 and 6, Claim 2 | `SelfIdentifiable`, `IsDecoy`, `selfIdentifiable_iff` | as printed |
| Assumption 1 and the model gap | `RatioLE`, `GapGE`, `kl_eq_klDiv` | as printed, for any lower bound `Γ` of the gap |
| Theorem 3(a) | `regret_le_of_selfIdentifiable` | **stronger**: the bound does not grow with time |
| Theorem 3(b) | `stuck_of_decoy` | with constants, for the gap of the decoy; see below |
| Regret after Theorem 3, "if and only if" | `stuck_regret_ge`, `bounded_or_linear` | bounded for ever, or linear |
| Theorem 1(a), least squares | `regret_leastSquares_le` | **stronger** in the same way; rewards in `[0, 1]` in place of Gaussian noise |
| Theorem 1(b) | `lead_le_stuck_leastSquares` | another statement: the chance is read off the data. The printed bound, for Gaussian noise and one sample of each arm, is not here |
| Theorem 2, contexts; Theorem 4, infinitely many functions; appendices C and D | | not here |

Not in the paper: `lead_le_stuck`, and all of `AISafetyAtlas.Learning.Decoys.Audits`,
`AISafetyAtlas.Learning.Decoys.PerfectAudits` and `AISafetyAtlas.Learning.Decoys.Price`.

## Why the bound does not grow

The paper bounds, for each time, the chance that a wrong hypothesis still looks best, and adds up. Here the weight
`exp (x * (loss of the truth - loss of the wrong one))` is followed along the run. A mistake is an action that tells
the two apart, and it multiplies the average weight by a factor `ρ < 1`. So the sum over all mistakes of the weight at that
time is at most `1 / (1 - ρ)`, and at a mistake the weight is at least `1`.

That greedy learners can have bounded regret is known in other settings: Atan, Tekin and van der Schaar, *Global
Multi-armed Bandits with Hölder Continuity* (AISTATS 2015), of which the abstract and the introduction were read. No claim is made that the bound here is new.

## The gap in Theorem 3(b)

The theorem says `Γ = Γ(M*, M)`, the gap of the truth. Its proof (Lemmas 25 and 26) uses `Γ(M_dec)`, the gap of the
decoy, as Theorem 1(b) does in its statement. `stuck_of_decoy` has the gap of the decoy. Whether the theorem holds with the
other one is not decided here.

## Use on worlds of the atlas

`Decoys.Audits` takes the environments of `Wireheading.CRMDP` and the box of `Wireheading.DelusionBox`, with an action
chosen anew at each step and without their dynamics. A state that looks best and is not is a decoy, and so is a box that shows
the same whatever happens, if some hypothesis takes its use for best. For an environment and its complement every agent
has regrets that add up to a constant for each step. A random audit that tells the truth from the hypotheses that recommend
wrong actions bounds the regret by `T₀ + |H| / (q * (1 - ρ))` for all time.

`Decoys.Price` bounds the same regret from below, for any learner, in two worlds with the same usual feedback:
about `Δ / (4 * q * (1 - ρ))` together, and about `Δ / q` for audits of any quality. The first has the same `q * (1 - ρ)` as the
bound from above, if audits are equally good at every action. `|H|` and `1 / Δ` stand between the two. If one action has better
audits than the others, a learner that tries it first can do much better than a greedy one.

`Decoys.PerfectAudits` covers audits that never err. In Lean `log 0 = 0`, so for the learner that adds up `-log` of the
likelihood a reply that a hypothesis rules out costs nothing, and it can stay wrong for ever. A learner that takes the most
likely hypothesis has the same bound, with no condition on what is possible.

## Limits

The truth is one of finitely many hypotheses. If it is not, nothing here bounds the regret. The audit bound needs an
audit that works at the wrong actions too, and does not count what audits cost.

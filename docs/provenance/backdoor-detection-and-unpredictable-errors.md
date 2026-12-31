# Backdoor detection, and errors that no test predicts

Rows `LAND-BACKDOOR-DETECTION-001` and `LAND-UNPREDICTABLE-ERRORS-001`, modules `AISafetyAtlas.Oversight.BackdoorDetection` and
`AISafetyAtlas.Learning.UnpredictableErrors`. Both rows are `RELATED` and do not count toward headline coverage. They are building material
for the programme of the Alignment Research Center (ARC) on explaining the behaviour of neural networks mechanistically.

## Backdoor detection

Source: P. Christiano, J. Hilton, V. Lecomte and M. Xu, *Backdoor Defense, Learnability and Obfuscation*, ITCS 2025, LIPIcs 325, 38:1-38:21
(sha256 `c835ef125be4e547c313a07db1ce1c5f41c348b70c64cab5e06b27e0a8a414e9`). The published version refers to an appendix for the proof. It is in
arXiv:2409.03077 (sha256 `b97edb51dc7fd6359dcab40bf51b336917f0e0684e42dd362c3217468279e5a4`), of which pages 5 and 25 were read as images,
and pages 4, 6 and 26 as text. Theorem 4.1 reads the same in both. Its
authors say that the proof is closely modeled on that of S. Hanneke, A. Karbasi, M. Mahmoody, I. Mehalel and S. Moran, *On Optimal Learning Under Targeted Data
Poisoning*, NeurIPS 2022 (arXiv:2210.02713), Theorem 3.1.

| Printed | Here | Relation |
|---|---|---|
| Definition 3.1, the game | `IsValid`, `winProb`, `Detector`, `Detector.WinsWith` | **wider** in the inputs: a countable set, where print has `{0, 1}ⁿ`. A detector gets an endless list of samples, of which it may read as many as it likes, and its accepting chance may depend on them in any measurable way. A fixed number of samples is `Detector.ofSamples` |
| Theorem 4.1, part (a) of the proof | `exists_attack` | **stronger**: one distribution, fixed before the detector is known, and rules that know it exactly. So the number of samples does not matter |
| Theorem 4.1, part (b) of the proof | `vote_wins`, `majority_wins`, `exists_winsWith` | as printed, and with the numbers of samples and rounds; also for `d = 0`. The voting step holds for any learner of mean error `η`, also a random one (`vote_wins`), and on any measurable space of inputs against measurable attacks (`vote_wins_measurable`, `Detector.WinsWithMeasurable`); the predictor of print is the case `η = d / (k + 1)`, at countable inputs |
| Corollary 5.2 | `meanError_le_of_pac`, `exists_winsWith_of_pac`, `meanError_le_of_pac_measurable`, `exists_winsWith_of_pac_measurable` | the part on chance, with print's constants: error and confidence `δ / 12` give mean error `δ / 6`, and `r` the least integer above `200 log (1 / δ)` gives confidence above `1 - δ` if `k ε ≤ 1 / 5`; `r ≤ 200 / δ + 1`. `recall_vote` in the examples is a class where backdoors exist. Time is not modelled, so Definition 5.1 is not stated, and its polynomial bound on `ε` is not derived; see below |
| — | `le_integral_winProb` | not in the paper: over many rounds, samples drawn anew keep the guarantee against an attacker who has seen the earlier rounds. A secret kept over the rounds is `AISafetyAtlas.Oversight.ReusedKey` |
| Theorem 4.1 | `confidence_mem_Icc` | with the constants of the proof. Print has `Θ` as `VC(F) → ∞` |
| the remark after it, "if and only if `ε = o(1 / VC(F))`" | `tendsto_confidence_iff` | for VC dimension at least `2`; see below |
| infinite VC dimension | `confidence_eq_half_of_infinite` | not in the paper, where the inputs are finite |
| Sections 5 and 6, limits on computation | `AISafetyAtlas.Oversight.TreeBackdoors` | Theorem 6.1 only, on decision trees; the results under assumptions on computation are not here |

**The remark needs `VC(F) ≥ 2`.** The theorem is stated for `VC(F) → ∞`, and the remark does not repeat this. For the two constant classifiers the VC
dimension is `1`, and no backdoor is valid if `ε < 1`, so detection is certain for every such `ε`
(`AISafetyAtlas.Examples.Oversight.BackdoorDetection.constants_certain`). The theorem as printed is not affected.

**Why Definition 5.1 is not stated.** It asks for a detector that runs in time polynomial in `n` and `1 / δ`, with random bits and
calls to the example oracle. The step counts of `Cslib.Algorithms.Lean.TimeM` are reported by the program itself, which is enough to
check one program, as in `AISafetyAtlas.Oversight.TreeBackdoors`, but a definition that asks for some such program bounds nothing:
any detector can report zero steps. Mathlib's polynomial-time Turing machines (`Turing.TM2ComputableInPolyTime`) have no oracle, no
random bits and no rule for composing machines, which the voting detector needs. So Corollary 5.2 is graded `Partial`: its chance part
and its count of rounds are proved, and the claim about time is not.

The attacker of print chooses `f*` after seeing the trigger, which is the map `b` here. An attacker that chooses at random does not gain, since
the chance to win is linear in that choice.

The predictor of Haussler, Littlestone and Warmuth comes from [`vendor/Cslib`](../../vendor/Cslib/PROVENANCE.md).

## Errors that no test predicts

Sources: V. Vovk, A. Takemura and G. Shafer, *Defensive Forecasting*, AISTATS 2005; the version read is V. Vovk, I. Nouretdinov, A. Takemura and G. Shafer,
*Defensive Forecasting for Linear Protocols*, arXiv:cs/0506007 (sha256 `48b5d9f19b5c7a7bc56f23d35fbc63bab8a819d69f521bf8d2e4c3461ccf7967`). J. C. Perdomo and B. Recht,
*In Defense of Defensive Forecasting*, arXiv:2506.11848 (sha256 `34eb5eb7d903d0a163ac3f9d11d33ea347db42bab526e9875f569139703987d6`). Accuracy is from
P. Christiano, J. Hilton, A. Lincoln, E. Neyman and M. Xu, *Towards a Law of Iterated Expectations for Heuristic Estimators*, arXiv:2410.01290
(sha256 `dbfd95b5f0af048fc077336bd94deb193eda3be0917df10d52349fc857db843a`). All were read as text.

| Printed | Here | Relation |
|---|---|---|
| Perdomo and Recht, Section 4, the bound `M / √T` for features | `exists_rule`, `exists_rule_features` | the same, for truths in `[0, 1]` and tests with values in any real inner product space |
| their Proposition 7.1, first bound, kernels | `exists_rule_squares`, `exists_rule` | the same bound, with the squared errors added up, for tests in any real inner product space; `exists_rule` is the form with `C √N` |
| Christiano et al., Definition 3.1 | the sums in `exists_rule_features` | the average over the questions asked, and approximate; print has a distribution of questions and equality |
| their Proposition 3.4, (1) to (3) | `sq_loss_le_corrected` | an approximate version, one direction; the exact one is in `LAND-ACCURATE-ESTIMATES-001` |

The comparison with accuracy is a remark of the atlas, not a claim of either paper: a rule that only learns from the earlier answers is accurate
on average. The paper on accuracy also concludes that accuracy is not the right formal version of unpredictable errors, for other reasons: exactly
accurate estimates can be hard to compute, and in one case study they fail sanity checks.

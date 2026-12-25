# FormalPapers (vendored subset)

| Field | Value |
|---|---|
| Upstream | https://github.com/google-deepmind/formal-papers (library PaperLib), https://github.com/google-deepmind/formal-papers-2022, https://github.com/google-deepmind/formal-papers-2025 and https://github.com/google-deepmind/formal-papers-2026 |
| Pin, PaperLib | `da9b15ab8c9721efc19d9b9763e6ece65ddc7db7`, Lean `v4.37.0`; `Convex/CenteredLogRatio` from `73c76b4ba5589d4214cc55baeacc7d3984d29c86`, Lean `v4.36.0` |
| Pin, 2022 paper | `3945eb921d3385b07ded8c4eca6bd2645f624f10`, `arxiv/2212.10420`, Lean `v4.36.0` |
| Pin, 2025 paper | `2b76adaaed316373e74e4d8467083fc1f8d8b6c7`, `arxiv/2501.19105`, Lean `v4.36.0` |
| Pin, 2026 papers | `f9d1bd914e884d4f49573abc7aa3f2ba82fec413`, `arxiv/2602.18297`, `arxiv/2606.15563` and `arxiv/2606.22226`, Lean `v4.36.0` |
| Atlas toolchain | Lean `v4.33.0`, Mathlib `v4.33.0` |
| License | Apache-2.0 (text in `LICENSE`). The five source papers are CC BY 4.0; upstream's attribution header is kept in every paper file. The README that these headers name is upstream's and is not copied here |
| Upstream provenance | Written by an autonomous agent and reviewed by agents; the papers' authors were not contacted |
| Size | 58 whole upstream files, 22 excerpts, twelve compatibility files (1,965 lines), six files written here (1,255 lines) and the root module; 55,522 lines in all |
| Build target | Yes: `[[lean_lib]] FormalPapers`, a default target |

## What is here and why

This is building material: general tools, and papers on AI safety, that the pinned dependencies do not
have. Two parts have a use. The Wishart eigenvalue law in
`AISafetyAtlas.SingularLearning.EigenvalueLawProof` rests on
`PaperLib.Probability.RandomMatrixUniversality`, and `AISafetyAtlas.InformationTheory.ValueOfInformation`
and `AISafetyAtlas.Control.AdaptiveQuestions` import `PaperLib.Compat.KullbackLeibler`.

| Module | Content | Intended use |
|---|---|---|
| `PaperLib.Optimization.GameTheory.VonNeumannMorgenstern` | Expected utility on any real convex space: representation, both directions, and uniqueness up to positive affine maps | preferences, reward modelling, value learning |
| `PaperLib.Probability.Decision.AumannAgreement` | Aumann's agreement theorem for two agents on a finite space, with a counterexample when common knowledge is dropped | multi-agent epistemics |
| `PaperLib.Logic.Temporal.Monitorability` | Runtime monitors for trace properties: good and bad prefixes, safety and co-safety, monitorability, monitors built from temporal-logic formulas | runtime verification, hyperproperties |
| `PaperLib.Probability.Decision.NeymanPearson` | Neyman–Pearson for two arbitrary probability measures: most powerful tests exist at every level, least error sum and total variation, one-sided tests, tests and confidence regions | detection limits, monitoring, evaluations |
| `PaperLib.Optimization.GameTheory.BayesianPersuasion` | Signals and posteriors on finite types, splitting of the prior, the optimal value as a convex envelope, two agents with different priors | strategic disclosure, advice from a misaligned system |
| `FormalPapers.KarlinRubin` | Written here. One-sided tests for the textbook likelihood ratio | see below |
| `FormalPapers.Agreement` | Written here. Aumann's theorem on any probability space | see below |
| `FormalPapers.PersuasionEnvelope` | Written here. Which hypotheses the optimal-signal theorem needs | see below |
| `PaperLib.Probability.RandomMatrixUniversality.BBP.*` | A Gaussian matrix in bidiagonal form by Householder reflections, and the change of variables from a tridiagonal matrix to its eigenvalues and spectral weights | the Wishart eigenvalue law, singular learning theory |
| `Papers.arxiv_2501_19105.*` | Mulgund and Pabbaraju, *Relating Misfit to Gain in Weak-to-Strong Generalization Beyond the Squared Loss* (ICML 2025), whole paper: a strong model trained on a weak one's answers beats it by at least their disagreement | weak-to-strong oversight |
| `Papers.arxiv_2602_18297.*` | Anwar, Bakker, Kianfar, Pinneri and Louizos, *Analyzing and Improving Chain-of-Thought Monitorability Through Information Theory* (arXiv:2602.18297v2), whole paper: how much a monitor can gain from reading a model's reasoning | monitoring of reasoning |
| `Papers.arxiv_2606_15563.*` | Azevedo, *Minimal Oversight: Uncertainty-Aware Governance for Delegated AI Systems* (arXiv:2606.15563v1), without the first-passage part of Proposition 3: review under a budget as a noisy channel | scalable oversight, delegation chains |
| `PaperLib.InformationTheory.ChannelCapacity.*` | Discrete memoryless channels: mutual information, capacity, the coding theorem and its Fano converse, composed channels and channels with a revealed state | capacity arguments about oversight and communication |
| `PaperLib.InformationTheory.Entropy.*`, `KullbackLeibler.*` | Entropy, conditional entropy and conditional mutual information of random variables, their chain rules, and joint convexity of the divergence | information-theoretic bounds |
| `Papers.arxiv_2212_10420.*` | Bowling, Martin, Abel and Dabney, *Settling the Reward Hypothesis* (ICML 2023), whole paper | when a goal is a reward |
| `Papers.arxiv_2606_22226.*` | Yachbes and Tardos, *Quantifying Theoretical AI Alignment Guarantees* (arXiv:2606.22226v1), whole paper: what a receiver can gain from an adviser with another goal | advice from a misaligned system |
| `FormalPapers.AdviserSignals` | Written here. The adviser paper for arbitrary signals | see below |
| `FormalPapers.NeymanPearsonUnique` | Written here. Uniqueness of the most powerful test at every size, the two ends included | see below |
| `FormalPapers.RewardHypothesisConverse` | Written here. The reward hypothesis can hold when Axiom 5 fails | see below |
| `PaperLib.Optimization.LinearProgramming.StrongDuality` | Strong duality for finite linear programs, with attained optima | bounds proved by a dual certificate |

The remaining `PaperLib` files are imports of these.

## Changes from upstream

No statement was edited. Eighteen whole files are byte-identical apart from import lines that
Mathlib has since renamed. One private lemma could not keep its form: `condMutualInfoRVReal_eq_sum_fiber`
in `Entropy/Conditional` is now `condMutualInfoRVReal_eq_sum_fiber_of_eq`, with the image measure as a
variable. The proof edits are:

| File | Edit |
|---|---|
| `VonNeumannMorgenstern` | full names for `Finsupp.add_apply` and `Finsupp.smul_apply`; mixture lemma proved by `sConvexComb_convexCombPair`; one case name; one `simp` replaced by a pointwise proof |
| `PreferenceContour` | membership in `Ici 0` given by `Set.mem_Ici.2` in four places |
| `AumannAgreement` | `ENNReal.sum_le_tsum` in place of `sum_le_tsum` |
| `GaussianHouseholder`, `WishartBidiagonal` | Tau Ceti imports replaced by the two compatibility files below, or dropped |
| `TridiagonalMoments`, `TridiagonalSpectral`, `ConfluentVandermonde` | case names; derivatives stated by `congr_fderiv`; one full name |
| `TridiagonalJacobian` | measurability of a function into a product by `measurable_pi_lambda`, seven places; one null-set step |
| `arxiv_2501_19105/BregmanGeometry`, `arxiv_2501_19105/JensenGap` | derivatives stated by `congr_deriv`, three places |
| `arxiv_2501_19105/MultiClassKL` | derivatives stated by `congr_fderiv`; Pinsker's inequality for two outcomes from a new file, `Compat/BinaryPinsker` |
| `arxiv_2501_19105/BregmanMisfitGain` | a set is named in two calls |
| `arxiv_2602_18297/*`, nine files | names that Mathlib has since changed; three imports replaced by files in `Compat/`; in `VInformationAndFano` one event is written out as a set, and membership in half-lines is spelled out |
| `arxiv_2606_15563/ReturnOperator`, `WaterFilling`, `DelegationGraphs`, `SerialChannels`, `DelegationCascade`, `ProcessEntropyAndAutonomy` | changed names; a derivative stated by `congr_deriv`; one square root given as nonzero; the entropy of a function that is not measurable is handled by its zero image measure |
| `arxiv_2606_15563/DelegationCutSet` | one probability instance named; `set_option match.maxCounterExamples 0` before `diamond_cutSet_witness`, whose statement has two `match`es that this Lean searches for missing cases until it times out. The option stops the search. The matches are still checked to be complete |
| `Entropy/Shannon`, `Renyi/Entropy`, `KullbackLeibler/JointConvexity` | changed names, two of them in the proof fields of the definitions `PMF.mix` and `PMF.prod`; `Measure` lemma names |
| `Entropy/Conditional`, `KullbackLeibler/MutualInformation` | image measures are given their probability instances, with four private helper lemmas; derivatives stated by `congr_deriv` |
| `ConstructiveAlgorithm` | `dif_pos`; an inverse is named before `field_simp` in two proofs |
| `BayesianPersuasion` | `dif_pos` and `dif_neg`; one `simp` lemma; one case name; one import |
| `StrongDuality` | one import dropped, and the one lemma it supplied, `IsPrimalOptimal.dotProduct_eq_sInf`, copied in; one import added |
| `UniversalBound` | the case of zero bits is substituted before `simp` |
| `SixBitLowerBound` | six values of the prior and five inequalities of indices are decided before `norm_num` |
| `ProductStability` | `tvDist_toMeasure_eq_pmfL1Dist` has a new proof, from the total variation file described below; one import |
| `NeymanPearson` | `if_pos` and `if_neg`; membership in a set written out in six places; two `Measure` lemma names; total variation is imported from the file described below |

`PaperLib/Statistics/InferentialModel/Calibration.lean` is an excerpt: the definition of a confidence
region and four lemmas about it, out of 584 lines. The other excerpts keep the text of the
declarations used here:

- `LinearProgramming/StandardForm` (feasibility, weak duality and complementary slackness) and
  `IntegerProgramming/Basic` (Farkas' lemma);
- for the weak-to-strong paper, `FormalizedPaper/BregmanDivergence`, `Convex/CenteredLogRatio`,
  `AffineSpace/SimplexChart`, `Entropy/Tsallis`, `Sequential/InformationBound` and
  `PopoviciuVariance`, the last with a new proof of its one inequality;
- for the oversight paper, the four `ChannelCapacity` files, `Entropy/SourceCoding`,
  `Coding/CoveringRate`, the three `Digraph` files, `FisherInformation/ExponentialFamily`,
  `FisherInformation/Score/Basic` (with one private lemma written here) and
  `TangentSpace/Basic`;
- `arxiv_2606_15563/ProcessEntropyAndAutonomy`, which leaves out the 15 declarations on first-passage
  times.

What they drop would import tens of thousands of further lines.

`PaperLib/Compat/` holds what this Mathlib lacks. `AffineMapMk`, `FinsuppMapDomain` and
`MatrixMeasurable` were added to Mathlib after `v4.33.0`. `WishartSupport`, `FullSimplex`,
`StrongConvexTangent`, `KullbackLeibler`, `KernelPMF`, `ArrowWalk` and `EfronStein` are excerpts of
Tau Ceti; the last bounds the two-factor case only for square-integrable functions, by a proof written
here. `BinaryPinsker` was written here, and `TotalVariation` states three Tau Ceti lemmas with proofs
written here. Delete the folder when the pin moves.
Tau Ceti modules that these files use are kept in
[`../TauCeti`](../TauCeti/PROVENANCE.md).

Module names are upstream's. When this repository can `require` formal-papers, delete this
directory; imports stay as they are.

## What was checked

- The library builds here with warnings as errors.
- Every declaration depends on at most `propext`, `Classical.choice` and `Quot.sound`.
- The statements in the table were read against the printed pages it names, from page images. Every
  other statement in this directory was not read against print. The reward paper was read in full
  (ICML text, pages 2 to 8 and 11 to 18); its rows follow this table.

| Lean | Print | Result |
|---|---|---|
| `markov_reward_theorem` | Bowling, Martin, Abel and Dabney, ICML 2023, Theorem 4.1, page 5 | Agrees. Print's distributions have finite support (footnote 4), and so do these. Lean allows any type of transitions, print a countable one. Uniqueness of the reward is a separate theorem, `markov_reward_unique_pos_scale` |
| `IsVNMPreference` | the same paper, Axioms 1 to 4, page 3 | Agrees |
| `aumann_agreement` | Aumann, *Agreeing to Disagree*, Annals of Statistics 4 (1976), pages 1236 and 1237 | Narrower: finite state space, where print has any probability space. `FormalPapers.Agreement` proves the printed Proposition. On finite spaces the vendored theorem also allows null cells, which print excludes |
| `IsMonitorableAt`, `IsExistentiallyPZMonitorable`, `IsUniversallyPZMonitorable`, `IsSafetyProperty` | Ferrando and Cardoso, EPTCS 348 (2021), Definitions 2 to 5, pages 42 to 44 | Agree. Lean states them for any set of infinite traces, print for temporal-logic properties |
| `bayesUpdate`, `signalMarginal`, `IsBayesPlausible` and the splitting theorems | Kamenica and Gentzkow, *Bayesian Persuasion*, American Economic Review 101 (2011), pages 2594 to 2596 | Agree. Lean gives a signal of probability zero the prior as its posterior; print leaves it undefined |
| `simplexConjugate`, `simplexBiconjugate`, `exists_splitting_eq_simplexBiconjugate` | Velicheti, Bose and Başar, arXiv:2509.02493v1, page 9, with Lemma 2 | The definitions agree. The theorem assumes a cost that is lower semicontinuous and bounded above; print states no condition. `FormalPapers.PersuasionEnvelope` removes the upper bound, and proves that the identity fails for some bounded cost that is not lower semicontinuous |
| `IsUMPTest`, `exists_isMostPowerfulTest_and_testPower_eq` | Shao, lecture 14 of Statistics 710 (2019), Definition 6.1 and Theorem 6.1 (i), slides 2 and 3 | Agree, except that Lean's level may exceed the size of the test |
| `testPower_eq_and_ae_eq_of_npTest` | the same lecture, Theorem 6.1 (ii), slide 3 | Narrower: Lean asks for a threshold strictly between zero and infinity, print allows both ends. `FormalPapers.NeymanPearsonUnique` proves uniqueness at every threshold in `[0, ∞]`, and existence and uniqueness together at every size in `[0, 1]` |
| `HasMonotoneLikelihoodRatio`, `isUMPTest_statThresholdTest` | the same lecture, Definition 6.2 and Theorem 6.2, slides 11 and 14 | Narrower: part (i) only, for a given threshold. Not here: a threshold for every size, and parts (ii) to (iv), on the increase of the power, on least power below `θ₀` and on uniqueness. Lean also asks for a finite ratio, which leaves out families whose support moves with the parameter, such as the uniform laws on `(0, θ)`. `FormalPapers.KarlinRubin` proves that it is strictly narrower, proves the one-sided theorem for the printed ratio at every positive size, and proves that size zero must be excluded. That failure is known: Ferguson's solution to his Exercise 5.2.2 gives it for the uniform laws on `(θ, θ + 1)` |
| `map_eigenvalues₀_stdRealMatrixMeasure`, `lintegral_bidiagChiMeasure_symm` | none | The two results used from `RandomMatrixUniversality/BBP`. Not read against print; what the Atlas proves from them, `eigenvalueLaw`, is stated there in full |
| `receiverPayoff`, `senderPayoff`, `IsDirectScheme`, `IsObedientOn`, `senderOptVal`, `receiverMaxVal`, `bitMarginal`, `priorReceiverUtility` | Yachbes and Tardos, arXiv:2606.22226v1, Section 3, PDF pages 4 and 5 | Agree. Print passes from arbitrary signals to direct recommendations by a remark; `FormalPapers.AdviserSignals` proves that step |
| `universal_upper_bound`, with Lemmas 4.1 to 4.4 | the same paper, Theorem 4.5, PDF pages 5 to 7 | Agree |
| `product_prior_sender_value`, `sender_value_deficit`, `product_no_receiver_gain`, `sender_value_lipschitz`, `tv_stability`, `mixture_lower_bound`, `pointwise_domination_stability` | the same paper, 4.6 to 4.12, PDF pages 7 to 10 | Agree. Lean's `tvDist` is twice print's distance, so its constant is `n / δ` where print has `2n / δ` |
| `six_bit_primal`, `six_bit_dual`, `six_bit_lower_bound` | the same paper, 4.13 to 4.15, PDF pages 10 to 12 | Agree, including the table of the prior |

One result here is not in the papers. `priorReceiverUtility_le` (written here) says that a receiver who
best responds does at least as well as on the prior alone, a standard fact about information.

### The weak-to-strong paper

Mulgund and Pabbaraju, ICML 2025, PMLR 267:45129-45150. Upstream worked from arXiv v2. The
statements are the same in both.

| Lean | Print | Result |
|---|---|---|
| `bregmanDivergence`, `expBregman`, `multiCrossEntropy` | Section 3, pages 3 and 4 | Agree. Finite support is print's own assumption |
| Law of cosines and Pythagorean inequality, `BregmanGeometry` | Facts 3.2 and 3.4, page 4 | Agree |
| `bregman_misfit_gain_literal_counterexample` | Theorem 4.1, page 5 | **False as printed.** For `ψ(x, y) = x²/y + x² + y²`, with value 0 at the origin, all three hypotheses hold and the conclusion fails. The proof projects onto a closure that may leave the interior of the domain of `ψ` |
| `bregman_misfit_gain_of_steep`, `bregman_misfit_gain_of_closure_subset`, `bregman_misfit_gain_of_isMin` | Theorem 4.1 | Two repairs and the exact form for a minimizer. The first asks that `ψ` be continuous and convex on the closure of its domain and steep at the boundary, which leaves out `-log x`; the second that the closure of the models stay inside the domain |
| `crossEntropy_misfit_gain_convex`, `crossEntropy_misfit_gain_exact`, `existsUnique_crossEntropy_minimizer_of_isClosed` | Corollary 4.2 and the remark after it, page 5 | Agree. The error in Theorem 4.1 does not reach them, because negative entropy is steep |
| `binary_misfit_gain_nonconvex`, `multiClass_misfit_gain_nonconvex` | Theorem 4.3, page 6, and Theorem A.2, page 16 | Agree. The constant in `O(√(c/k))` does not depend on `k` |
| `multiClass_misfit_gain_convex` | Corollary A.1, page 16 | Agrees |
| `JensenGap` and `sup_abs_log_sub_le_of_discreteKLDiv` | Lemmas A.4, A.5 and A.7 and Corollary A.6, pages 17 to 19 | Agree, with a boundedness hypothesis in A.4 and the gap taken on the convex hull |
| `itakuraSaito_table_erratum`, `itakuraSaito_deriv_corrected`, `itakuraSaito_legendreDual_corrected` | Table 2, page 14 (Table 1 in arXiv v2) | Sign errors in the last row. The dual map of `-log x` is `-1/x`, and the dual is `-1 - log(-x*)` |

### The monitorability paper

Anwar, Bakker, Kianfar, Pinneri and Louizos, arXiv:2602.18297v2, from page images of pages 3, 4, 45,
48, 50 to 52, 54, 55, 57 and 58. Prompts, reasoning, outputs and labels range over finite types in Lean.

| Lean | Print | Result |
|---|---|---|
| `OutputMonitor`, `CoTMonitor`, `PromptMonitor`, `bayesOptimalCoTMonitor`, `approxCoTMonitor`, `uplift` | Definitions 2.1 to 2.6, page 3 | Agree |
| `uplift_nonneg`, `uplift_le_sqrt_two_cmi`, `condMutualInfoRVReal_label_pos_of_uplift_pos` | Proposition 2.7 and Corollary 2.8, page 3 | Agree |
| `condMutualInfoRVReal_output_cot_eq_add`, `condMutualInfoRVReal_output_pos_of_uplift_pos`, `exists_positive_output_cmi_zero_uplift` | Lemma 2.9 and Proposition 2.10, pages 3 and 4 | Agree |
| `abs_accuracy_sub_approx_le_ennreal`, `misspecErrorENNReal_le_infoGapENNReal_add_elicitationErrorENNReal`, `misspecErrorENNReal_policy_as_monitor_le` | Lemma 2.12, Proposition 2.13 and Corollary 2.14, page 4 | Agree. The versions over the real numbers ask for finite divergences |
| `abs_ciSup_sub_ciSup_le_sum_abs` | Lemma H.1, page 45 | Agrees |
| `bayesOptimalCoTMonitor_expectedLogLoss_le_preCoT`, `exists_binary_attr_strict_improvement_of_refinement` | Proposition H.2, page 48 | Agree |
| `condVInfoCoTLogLoss`, `practicalCoT_surpasses_output`, `vInfo_not_dpi` | Definition H.4, Remark H.5 and Proposition H.6, page 50 | Agree, for log-loss. Print has one class of predictors for three kinds of input; Lean has one class for each |
| `fano_inequality_cot`, `cmi_ge_condEntropy_sub_fanoThreshold` | Lemma I.1 and Proposition I.2, page 51 | Agree |
| `uplift_pos_of_fanoThreshold_lt`, `not_forall_fanoThreshold_lt_of_uplift_pos` | Remark I.3, page 52 | **One direction false.** The remark calls `H(Y \| X) > T_α` equivalent to positive uplift. It implies positive uplift; the converse fails for three labels, even with `α` equal to the accuracy of the best monitor |
| `bayesGap_action_cot_nonneg`, `bayesGap_action_cot_le_sqrt_two_cmi` | Proposition I.4, page 52 | Agree |
| `deltaInfo_eq_sub_klDiv`, `deltaInfo_nonneg` | Proposition I.5, page 54 | Agree, where the practical monitor gives positive probability to every label that can occur. Print does not say so |
| `bayesGap_activation_cot_le_sqrt_two_cmi` | Proposition I.6, page 55 | Agrees |
| `miEst_eq_condInfoNCE`, `expectedMIEst_le_cmi`, `expectedMIEst_le_log_card` | Proposition J.1 and Corollaries J.2 and J.3 (1), pages 57 and 58 | Agree |
| `not_forall_inv_K_rate_miEstVariance`, `not_forall_antitone_miEstVariance` | Corollary J.3 (2), page 58 | **False as printed.** The estimator is constant at group size 1, so its variance starts at 0. For the witness it rises from size 1 to size 2, and stays above a positive constant after that, so it does not have rate `1/K`. `variance_groupAvgMIEst_le_div_K` proves the rate for the group average at a fixed prompt, when every output has probability bounded below |

### The oversight paper

Azevedo, arXiv:2606.15563v1, from page images of pages 4 to 15.

| Lean | Print | Result |
|---|---|---|
| `msoGovernanceBurden`, `msoDeliveredQuality`, `waterFillingAlloc`, `waterFillingAlloc_isGlobalMin_integral` | Equations (2), (3) and (8), pages 4, 5 and 7 | Agree for an allocation that does not change with time. Print derives the solution as a stationary point; Lean proves that it is a minimum |
| `returnDynamicsRhs`, `returnFixedPoint`, `returnSolution_unique`, `tendsto_returnSolution_atTop`, `correctedSupport`, `correctorCapacityThreshold` | Equations (4) to (6), pages 5 to 7 | Agree |
| `supermultiplicative_chain_masking`, `diamond_fragility_ratio_gt_one`, `chainCorrectedQuality` | "The masking index compounds super-multiplicatively", page 6, and equation (11), page 9 | Agree |
| `governanceOverhead_le_iff_le_operationalCeiling` | The duality on page 10 | Narrower: finitely many policies, at least one of them feasible on each side |
| `governedNodeChannel`, `delegationCapacity`, `infoCapacity_governedNodeChannel` | Definition 1 and equation (13), pages 10 and 11 | Agree, for the stationary policies to which print restricts itself |
| `delegationCapacity_achievability_maxRate`, `delegationCapacity_achievability_avgRate` | Theorem 1, achievability, page 11 | Agree. Lean speaks of equally likely messages at a given rate, print of a source with a given entropy rate |
| `delegationCapacity_converse_liminf_pos`, `delegationCapacity_converse_avgRate` | Theorem 1, converse, page 11 | Agree: the first is print's `liminf P_e > 0`, with a review fraction that may change with the block length; the second says only that the error does not tend to 0. As for achievability, Lean speaks of equally likely messages at a given rate, print of a source with a given entropy rate |
| `infoCapacity_governedCascadeChannel_le_min` | Theorem 1, cascade, page 11 | Agrees for the inequality |
| `governedCascade_theorem1_equality_counterexample`, `governedCascade_capacity_strict_lt_min_of_noisy_stages`, `governedCascade_capacity_eq_min_of_other_noiseless` | Theorem 1, "with equality in the binary memoryless cascade", page 11 | **False as printed.** With two stages that can err, the capacity of the cascade is strictly below the smallest stage capacity. Equality holds when every other stage is free of error |
| `qualityTargetMutualInfo_lt_iff` | Corollary, page 12 | Narrower: the equivalence of the two inequalities, not the claim that they decide whether a quality target can be reached |
| `dag_cutSet_mutualInfo_bound`, `dag_cutSet_rate_bound` | Remark (DAGs), page 12 | Agree. Lean spells out the independence that print asks for in words |
| `workflowProcessEntropy`, `workflowProcessEntropy_eq_joint_of_iIndepFun` | Equation (14), page 13 | Agree, except that print has decisions independent given the input, and Lean decisions that are independent |
| `local_processComplexity_revealed_channel`, `local_processComplexity_unrevealed`, `unrevealed_routing_processComplexity_counterexample` | Proposition 2, pages 13 and 14 | Print's proof bounds `I(X; Y)` where it has bounded `I(X; Y, R)`. The bound holds for mutual information when the routing `R` is seen. When it is not, the constant is `λ + 1`, and with `λ` it fails. Lean bounds information, not print's quality `σ`, and `r₀` must be the most likely route |
| `effectiveAutonomyBuffer_pos_iff`, `autonomyTime` | Equations (16) and (17), pages 14 and 15 | `autonomyTime` is only the printed formula. That it is the mean first-passage time of a Brownian motion with drift (Proposition 3) is proved upstream and was left out |

### The reward paper

Bowling, Martin, Abel and Dabney, ICML 2023. Upstream worked from arXiv v2, whose appendix sections
are numbered 8 to 14 where the ICML text has A to H.

| Lean | Print | Result |
|---|---|---|
| `inducedHistDist`, `nStepValue`, `PolicyPrefGoal`, `PolicyPrefReward`, `RewardHypothesisHolds` | Assumptions 1 to 4, pages 2 and 3 | Agree. Print starts the union that defines the set of histories at length 1 but uses the empty history throughout; Lean includes it |
| `vnm_utility_theorem`, `vnm_utility_unique_pos_affine`, `historyRewardHypothesis_of_isVNMPreference` | Theorem 3.1 and the paragraph after it, page 4 | Agree |
| `IsTemporalGammaIndifferent`, `sub_eq_sub_iff_indiff_half_mix`, `sub_eq_mul_sub_iff_indiff_scaled_mix` | Section 4 up to Example 1, page 4 | Agree |
| `markov_discount_unique_of_reward_ne_zero` | Theorem 4.1, "`γ` is the function for which Axiom 5 is satisfied", page 5 | Lean asks for a transition with nonzero reward. It is needed: if every history is as good as any other, Axiom 5 holds for every `γ` |
| `rewardHypothesisHolds_of_axioms` | Section 8, page 8: the hypothesis "holds if and only if Axioms 1-5 are satisfied" | One direction. The other is false for the hypothesis as Assumption 4 states it, for policies: `FormalPapers.RewardHypothesisConverse` has a preference that satisfies Axioms 1 to 4, for which the hypothesis holds, and for which Axiom 5 fails for every discount. Theorem 4.1 itself, which is about distributions, is an equivalence and is right |
| `ObjectivePolicyPrefReward`, `prediscountedStepReward`, `objective_reward_hypothesis_of_axioms`, `pomdp_objective_markov_reward`, `constant_discount_markov_reward` | Section 5, page 5, and Appendices E and H, pages 16 and 18 | Agree, after upstream's first correction below |
| `strategicallyEquivalent_iff_exists_pos_affine` | Lemma B.1, page 13 | Agrees. Print's proof picks a best and a worst distribution, which need not exist when there are infinitely many histories; Lean's does not |
| `memoryless_iff_temporalGammaIndifferent_pos` | Axiom 6 and Theorem 6.1, page 6 | Agrees after the second correction |
| `additivity_iff_temporalGammaIndifferent_const_one`, `indiff_mix_prependTrans_swap` | Axiom 7 and Theorem 6.2, page 6, Lemma B.2, page 14 | Agree. Axiom 7 has to include the empty history: `not_temporalGammaIndifferent_one_of_half_discount` |
| `steadyState_inducedHistDist_eq`, `steadyState_no_strict_policyPrefReward` | Section 6.2, Figure 1 (a), pages 6 and 7 | Agree |
| `not_isTemporalGammaIndifferent_entailmentPref`, `entailmentEnv_opposing_policies_preferred` | Section 6.2, Figure 1 (b), page 7 | Agree after the third correction. Lean compares the policies at two steps only, not in the sense of Assumption 2 |
| `not_isIndependentPref_cmdpPref`, `not_isContinuousPref_cmdpPref` | Section 7.2, Figure 2, page 8 | Agree, the second after the fourth correction. Print does not say how two infeasible distributions compare; Lean makes them equally good |
| `riskPref_two_step_opposite_beats_all_markov`, `riskPref_not_isTemporalGammaIndifferent`, `riskPref_not_isIndependentPref` | Section 7.2, Risk, page 8 | Agree, for a variance penalty above 2. Print names Axiom 5 as what fails and a larger state as the remedy. Lean proves that Axiom 3 fails too, and Theorem 4.1 needs it |
| `exists_nStepValue_lt_of_hasAverageReward_lt`, `HasBiasValue`, `exists_nStepValue_lt_of_hasBiasValue_lt` | Propositions C.1 and C.2 and Definition 2, page 15 | Agree |
| `prefSort`, `prefScaleBisect`, `algUtility`, `algReward`, `algDiscount` | Algorithms 1 to 3, pages 16 to 18 | Corrected versions, see the fifth item. The running time is not formalized, and there is no error bound for the discount |
| `IsSequentiallyConsistentPref`, `isSequentiallyConsistentPref_of_isIndependentPref`, `not_isSequentiallyConsistentPref_cmdpPref` | Appendix F, Axiom 8, pages 17 and 18 | Agree after the sixth correction |

Upstream's README lists six places where the printed text needs a correction. All six are in the ICML
text as well, and each is right:

1. Assumption 6 (page 5) defines a weak preference by a strict inequality. No policy is then
   preferred to itself, so it cannot match a complete preference.
2. Theorem 6.1 (page 6) allows `γ(t) = 0`. The memoryless axiom then fails unless everything is
   equally good. The printed proof assumes `γ(t) > 0`.
3. The entailment example (page 7) argues from one first action. `γ = 1` satisfies Axiom 5 there; two
   first actions with opposite preferences are needed.
4. The continuity example (page 8) calls `C = RR` infeasible. By Figure 2 it is feasible. `C = LL`
   makes the example work.
5. Algorithm 2 (page 17) keeps the pivot in the upper part, so it does not terminate on two items
   already in order.
   Algorithm 3 (page 18) can raise a probability from 1 to 3/2, and its two updates go the wrong way:
   when the item is better than the mixture, the weight of the worst outcome has to fall, and print
   raises it. Upstream lists the first of these and corrects both. Algorithm 1 (page 17) divides by the
   reward, which may be zero. It also divides by the utility of the empty history, which is always
   zero; upstream does not list that.
6. Axiom 8 (page 17) also speaks of prefixes that never occur. Replacing one changes nothing, so
   the axiom fails for every preference that is strict after such a prefix.

No Atlas grade is attached to anything in this directory, and it is not counted in the coverage
figures.

arXiv version 3 of the paper (2 December 2026) links a Lean file by the authors,
https://github.com/jdmartin86/reward-hypothesis (MIT). At commit `836c246` it covers Theorem 4.1,
takes the utility theorem as an unproved assumption, and works with all distributions over histories
rather than those with finite support.

## Left out

| Upstream file | Reason |
|---|---|
| `GameTheory.SimpleGame` | `AISafetyAtlas.Sovereignty.VotingPower` has its own simple games and indices |
| `Decision.BlackwellComparison` | needs newer Mathlib modules; `AISafetyAtlas.Analysis.Blackwell` exists |
| `GameTheory.ZeroSum`, `KullbackLeibler.GibbsVariational`, `Performative.Stability` | each imports 60,000 to 300,000 lines of Tau Ceti |
| *Hallucination, Abstention, and Computable Inseparability* (arXiv:2604.28067), with `TuringDegree.*` and `Halting.EffectiveInseparability` | about 18,000 lines, most of them on computation with an oracle. `AISafetyAtlas.Verification.TheoryAbstention` proves the case without an oracle, for theories of arithmetic, on two short files of Tau Ceti |
| `Asymptotics.RegularVariation` | slowly varying functions, for heavy-tailed Goodhart results that the Atlas does not have |
| the first-passage part of arXiv:2606.15563, in `ProcessEntropyAndAutonomy` | needs Tau Ceti's Brownian motion |
| the two Goodhart papers (2410.09638, 2505.23445) | case studies rather than general tools; cited instead |

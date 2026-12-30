# State of the 92 MAIS problems

Read on 2026-12-30 from [MAIS](https://github.com/Math-for-AI-Safety/MAIS) at
`52521e70`, its issues, and [pull request #105](https://github.com/Math-for-AI-Safety/MAIS/pull/105).
This is a dated reading, not a live view. The rows this repository grades are in
[`conjectures.yaml`](../../conjectures.yaml), and what checking submitted
solutions found is in [MAIS submitted solutions](../status/mais-solutions.md).

## In short

- **MAIS counts one problem as resolved**: O60. No submission carries its
  `verified` label; the one for O60 is marked `recorded`.
- **A full solution is claimed for 83 of the 92**, all of them in pull request
  #105 by Seinari's AI-assisted research group, and many also in
  earlier issues by other people. The pull request is open and calls its entries
  candidates.
- **For 9 of the 83 the authors say that everything is proved in Lean**: O23, O31,
  O33, O42, O48, O60, O62, O85 and O89. For 5 some parts are, for 66 the main
  argument is in prose, and 3 are numerical.
- **For 9 problems nobody claims a full solution**: O1, O8, O9, O10, O12, O18, O52,
  O64 and O92.

A claim is not a proof. This repository has not compiled the Lean files of the
pull request and has not checked its written proofs.

## Rows of this repository that the claims reach

| Row | Problem | What is claimed | Effect if it holds |
|---|---|---|---|
| `CONJ-006` | O25 | Queries chosen in advance need `Θ(1/ε)`, adaptive ones `Θ(log(1/ε))`, on each fixed class ([#77](https://github.com/Math-for-AI-Safety/MAIS/issues/77), recorded by MAIS as progress; also #105) | The row says that the two differ by at most a constant factor, so it would be **false** |
| `CONJ-016` | O29(b) | The risk up to constants, for adaptive and for fixed queries, on every nonempty margin class (#105, main argument in prose) | The row would be answered |
| `CONJ-013` | O27 | A dichotomy for (a) and characterizations for (b) and (c) ([#98](https://github.com/Math-for-AI-Safety/MAIS/issues/98), #105, main argument in prose) | The row would be answered |
| `CONJ-010`, `CONJ-017` | O31 | The full classification (#105, in Lean by its authors) | `CONJ-017` would be answered. `CONJ-010` transcribes issue #8 and needs a comparison with it |
| `CONJ-026` | O70 | The full table (#105, main argument in prose) | The row would be answered |

These rows stay `OPEN`: a row changes when this repository has checked a proof.
The same facts are in the `upstream` field of every MAIS row in `conjectures.yaml`,
and the [source report](../status/sources/mais-2026.md) shows them next to `Status`.

## All problems

"Full solution in #105" says how much of the claimed solution its authors have
proved in Lean, in their own words. "Issues" lists every issue about the problem,
including partial results and corrections.

| Problem | Title | MAIS says | Full solution in #105 | Issues | Here |
|---|---|---|---|---|---|
| O1 | Quantitative bounded Löb | open | none | [#71](https://github.com/Math-for-AI-Safety/MAIS/issues/71) | — |
| O2 | Recovering world-models from behavior | open | supporting lemmas in Lean, main argument in prose | [#69](https://github.com/Math-for-AI-Safety/MAIS/issues/69) | — |
| O3 | The geometry and identifiability of superposition | open | supporting lemmas in Lean, main argument in prose | [#70](https://github.com/Math-for-AI-Safety/MAIS/issues/70) | — |
| O4 | Training for interpretability | open | supporting lemmas in Lean, main argument in prose | [#63](https://github.com/Math-for-AI-Safety/MAIS/issues/63) | — |
| O5 | Representation theory of learned circuits | open | supporting lemmas in Lean, main argument in prose | [#41](https://github.com/Math-for-AI-Safety/MAIS/issues/41) | — |
| O6 | Does geometric simplicity force a legible mechanism? | open | supporting lemmas in Lean, main argument in prose | [#21](https://github.com/Math-for-AI-Safety/MAIS/issues/21) | — |
| O7 | Opposing staircases | open, full solution pending review | supporting lemmas in Lean, main argument in prose | [#5](https://github.com/Math-for-AI-Safety/MAIS/issues/5) | `CONJ-027` RESOLVED; #5 CHECKED |
| O8 | A predictive theory of out-of-distribution generalization | open | none | [#72](https://github.com/Math-for-AI-Safety/MAIS/issues/72) | — |
| O9 | Steering Conway's Life from a small seed | open | none | — | — |
| O10 | Polynomial overhead for Löb's theorem | open | none | — | — |
| O11 | Does Löb's rule shorten proofs? | open | supporting lemmas in Lean, main argument in prose | — | — |
| O12 | Expansion and diagonalization costs in Peano arithmetic | open | none | — | — |
| O13 | Provable comparisons between exp-log terms in arithmetic | open | supporting lemmas in Lean, main argument in prose | [#90](https://github.com/Math-for-AI-Safety/MAIS/issues/90) | — |
| O14 | Bounded Löb at logarithmic proof budgets | open | supporting lemmas in Lean, main argument in prose | — | — |
| O15 | Explicit thresholds in parametric bounded Löb | open | supporting lemmas in Lean, main argument in prose | — | — |
| O16 | The FairBot cooperation threshold | open | supporting lemmas in Lean, main argument in prose | [#23](https://github.com/Math-for-AI-Safety/MAIS/issues/23) [#56](https://github.com/Math-for-AI-Safety/MAIS/issues/56) | — |
| O17 | Cooperation thresholds over families of bounded agents | open | supporting lemmas in Lean, main argument in prose | — | — |
| O18 | Admissible budgets for a bounded Löb axiom | open | none | — | — |
| O19 | Soundness of Gödel–Löb logic under polynomial budgets | open | supporting lemmas in Lean, main argument in prose | — | — |
| O20 | A bounded Payor lemma and its cooperation threshold | open | supporting lemmas in Lean, main argument in prose | [#54](https://github.com/Math-for-AI-Safety/MAIS/issues/54) | — |
| O21 | Is the Löb overhead invariant under polynomial simulation? | open | supporting lemmas in Lean, main argument in prose | [#104](https://github.com/Math-for-AI-Safety/MAIS/issues/104) | — |
| O22 | A bounded analogue of Solovay's completeness theorem | open | supporting lemmas in Lean, main argument in prose | [#96](https://github.com/Math-for-AI-Safety/MAIS/issues/96) | — |
| O23 | Do margins imply behavioral identifiability of causal models? | open, full solution pending review | all in Lean | [#6](https://github.com/Math-for-AI-Safety/MAIS/issues/6) | `CONJ-004` RESOLVED; #6 PARTIAL |
| O24 | Explicit polynomial margins replacing generic causal identifiability | open, full solution pending review | some parts in Lean, rest in prose | [#7](https://github.com/Math-for-AI-Safety/MAIS/issues/7) [#31](https://github.com/Math-for-AI-Safety/MAIS/issues/31) | `CONJ-012` RESOLVED; #7 CHECKED |
| O25 | Query complexity of causal model extraction from optimal policies | open, progress recorded | supporting lemmas in Lean, main argument in prose | [#77](https://github.com/Math-for-AI-Safety/MAIS/issues/77) | `CONJ-006` OPEN |
| O26 | Bisection attains optimal query complexity for causal model extraction | open | supporting lemmas in Lean, main argument in prose | [#31](https://github.com/Math-for-AI-Safety/MAIS/issues/31) | `CONJ-003` RESOLVED |
| O27 | How agent regret limits causal model identifiability | open | supporting lemmas in Lean, main argument in prose | [#98](https://github.com/Math-for-AI-Safety/MAIS/issues/98) | `CONJ-013` OPEN |
| O28 | Causal model identifiability under average-case regret | open | supporting lemmas in Lean, main argument in prose | [#45](https://github.com/Math-for-AI-Safety/MAIS/issues/45) | — |
| O29 | Estimation rates and query design for Boltzmann agents | open | supporting lemmas in Lean, main argument in prose | [#24](https://github.com/Math-for-AI-Safety/MAIS/issues/24) | `CONJ-008` RESOLVED; `CONJ-016` OPEN |
| O30 | Which interventions identify which parts of the causal graph? | open | supporting lemmas in Lean, main argument in prose | [#75](https://github.com/Math-for-AI-Safety/MAIS/issues/75) | — |
| O31 | What one intervenable variable reveals about a causal chain | open, full solution pending review | all in Lean | [#8](https://github.com/Math-for-AI-Safety/MAIS/issues/8) | `CONJ-010` OPEN; `CONJ-017` OPEN; #8 PARTIAL |
| O32 | Tightness of the 1/n rate for depth-n goal agents | open | supporting lemmas in Lean, main argument in prose | [#47](https://github.com/Math-for-AI-Safety/MAIS/issues/47) | — |
| O33 | Tolerable corruption fraction for goal-based model extraction | open, full solution pending review | all in Lean | [#9](https://github.com/Math-for-AI-Safety/MAIS/issues/9) | `CONJ-023` RESOLVED; #9 CONDITIONAL |
| O34 | Exact identified set for two-variable causal models | open, partial solution pending review | supporting lemmas in Lean, main argument in prose | [#4](https://github.com/Math-for-AI-Safety/MAIS/issues/4) | `CONJ-005` RESOLVED; `CONJ-009` RESOLVED; #4 CHECKED, part (a) |
| O35 | Finite-sample recovery of two-variable causal models | open | supporting lemmas in Lean, main argument in prose | [#51](https://github.com/Math-for-AI-Safety/MAIS/issues/51) | — |
| O36 | Global ℓ¹ dictionary recovery under independent supports | open | supporting lemmas in Lean, main argument in prose | [#36](https://github.com/Math-for-AI-Safety/MAIS/issues/36) | — |
| O37 | Two smeared features: recover, merge, or split | open | supporting lemmas in Lean, main argument in prose | — | — |
| O38 | Polynomial sample complexity for dictionary uniqueness with growing sparsity | open | supporting lemmas in Lean, main argument in prose | [#30](https://github.com/Math-for-AI-Safety/MAIS/issues/30) | `CONJ-025` RESOLVED; #30 CHECKED |
| O39 | Does the amortized encoder change the learned dictionary? | open | supporting lemmas in Lean, main argument in prose | [#48](https://github.com/Math-for-AI-Safety/MAIS/issues/48) | — |
| O40 | Regular pentagon as global minimizer of a ReLU autoencoder | open | supporting lemmas in Lean, main argument in prose | [#33](https://github.com/Math-for-AI-Safety/MAIS/issues/33) | — |
| O41 | Two-feature phase diagram for ℓ¹ dictionary learning | open | supporting lemmas in Lean, main argument in prose | [#15](https://github.com/Math-for-AI-Safety/MAIS/issues/15) | — |
| O42 | Pentagon optimality for a pure ReLU packing energy | open | all in Lean | [#17](https://github.com/Math-for-AI-Safety/MAIS/issues/17) | — |
| O43 | Measure the sparse-autoencoder recovery–merging phase diagram | open | numerical, with some Lean | [#34](https://github.com/Math-for-AI-Safety/MAIS/issues/34) | — |
| O44 | Does penalizing average interference lower coherence? | open | some parts in Lean, rest in prose | [#64](https://github.com/Math-for-AI-Safety/MAIS/issues/64) | — |
| O45 | Does penalizing interference make features recoverable by dictionary learning? | open | supporting lemmas in Lean, main argument in prose | [#62](https://github.com/Math-for-AI-Safety/MAIS/issues/62) | — |
| O46 | Does lower coherence imply better dictionary recovery? | open | some parts in Lean, rest in prose | [#20](https://github.com/Math-for-AI-Safety/MAIS/issues/20) | — |
| O47 | Uniqueness of ReLU toy-model minimizers up to symmetry | open | some parts in Lean, rest in prose | [#37](https://github.com/Math-for-AI-Safety/MAIS/issues/37) [#52](https://github.com/Math-for-AI-Safety/MAIS/issues/52) | `IN-001` to `IN-006` OPEN ([intake](../../intake.yaml), not graded) |
| O48 | Loss frontier for neuron-feature alignment under a bottleneck | open | all in Lean | [#58](https://github.com/Math-for-AI-Safety/MAIS/issues/58) | — |
| O49 | Exact cost of weight sparsity in the ReLU toy model | open | supporting lemmas in Lean, main argument in prose | [#60](https://github.com/Math-for-AI-Safety/MAIS/issues/60) | — |
| O50 | Which minima does gradient flow select from random initialization? | open | supporting lemmas in Lean, main argument in prose | [#61](https://github.com/Math-for-AI-Safety/MAIS/issues/61) | — |
| O51 | The regularized phase diagram of the smallest model | open | supporting lemmas in Lean, main argument in prose | [#65](https://github.com/Math-for-AI-Safety/MAIS/issues/65) [#109](https://github.com/Math-for-AI-Safety/MAIS/issues/109) | — |
| O52 | How many Fourier frequencies do modular-addition networks use? | open | none | [#59](https://github.com/Math-for-AI-Safety/MAIS/issues/59) | — |
| O53 | Law of large numbers for neuron representation multiplicities | open | supporting lemmas in Lean, main argument in prose | [#43](https://github.com/Math-for-AI-Safety/MAIS/issues/43) | — |
| O54 | Are selection probabilities proportional to squared representation dimension? | open | supporting lemmas in Lean, main argument in prose | [#44](https://github.com/Math-for-AI-Safety/MAIS/issues/44) | — |
| O55 | Neuron purity and representation selection for S_3 networks | open | supporting lemmas in Lean, main argument in prose | [#66](https://github.com/Math-for-AI-Safety/MAIS/issues/66) | — |
| O56 | Vanishing weight decay selects both S_3 representations | open | supporting lemmas in Lean, main argument in prose | [#53](https://github.com/Math-for-AI-Safety/MAIS/issues/53) | — |
| O57 | Does gradient flow on S_5 select randomly among representation sets? | open | some parts in Lean, rest in prose | [#67](https://github.com/Math-for-AI-Safety/MAIS/issues/67) | — |
| O58 | Exchangeability of learned frequencies beyond multiplicative symmetry | open | supporting lemmas in Lean, main argument in prose | [#38](https://github.com/Math-for-AI-Safety/MAIS/issues/38) | — |
| O59 | Two neurons learning mod-5 addition: which frequencies win? | open | supporting lemmas in Lean, main argument in prose | [#27](https://github.com/Math-for-AI-Safety/MAIS/issues/27) | — |
| O60 | Does a single ReLU neuron align to one frequency? | **resolved** (negative) | all in Lean | [#1](https://github.com/Math-for-AI-Safety/MAIS/issues/1) | — |
| O61 | Pilot measurement of representation selection in small trained networks | open | numerical, with some Lean | [#46](https://github.com/Math-for-AI-Safety/MAIS/issues/46) | — |
| O62 | Minimal network width for exact modular addition | open, progress recorded | all in Lean | [#2](https://github.com/Math-for-AI-Safety/MAIS/issues/2) [#94](https://github.com/Math-for-AI-Safety/MAIS/issues/94) [#102](https://github.com/Math-for-AI-Safety/MAIS/issues/102) | — |
| O63 | Learning coefficients of modular addition | open | supporting lemmas in Lean, main argument in prose | [#22](https://github.com/Math-for-AI-Safety/MAIS/issues/22) | — |
| O64 | Marginal cost of width for modular-addition networks | open | none | — | — |
| O65 | Learning coefficients of modular addition under cross-entropy | open | supporting lemmas in Lean, main argument in prose | [#76](https://github.com/Math-for-AI-Safety/MAIS/issues/76) | — |
| O66 | Generic constancy of learning coefficients over attention teachers | open | supporting lemmas in Lean, main argument in prose | [#29](https://github.com/Math-for-AI-Safety/MAIS/issues/29) | — |
| O67 | Learning coefficients of one-head softmax attention | open | supporting lemmas in Lean, main argument in prose | [#50](https://github.com/Math-for-AI-Safety/MAIS/issues/50) | — |
| O68 | Learning coefficients of linear attention | open | supporting lemmas in Lean, main argument in prose | [#42](https://github.com/Math-for-AI-Safety/MAIS/issues/42) | — |
| O69 | When does the localized posterior estimate the local learning coefficient? | open, full solution pending review | supporting lemmas in Lean, main argument in prose | [#10](https://github.com/Math-for-AI-Safety/MAIS/issues/10) | — |
| O70 | Local learning coefficients of reduced-rank regression | open, full solution pending review | supporting lemmas in Lean, main argument in prose | [#3](https://github.com/Math-for-AI-Safety/MAIS/issues/3) | `CONJ-026` OPEN; #3 CONDITIONAL |
| O71 | Free energy asymptotics for continuous-input ReLU networks | open | supporting lemmas in Lean, main argument in prose | [#49](https://github.com/Math-for-AI-Safety/MAIS/issues/49) | — |
| O72 | Finiteness and frontier condition for learning-coefficient strata | open, full solution pending review | supporting lemmas in Lean, main argument in prose | [#11](https://github.com/Math-for-AI-Safety/MAIS/issues/11) | — |
| O73 | Eyring–Kramers law for singular wells | open | supporting lemmas in Lean, main argument in prose | [#107](https://github.com/Math-for-AI-Safety/MAIS/issues/107) | — |
| O74 | Eyring–Kramers prefactor for a singular well and Morse gate | open | supporting lemmas in Lean, main argument in prose | [#95](https://github.com/Math-for-AI-Safety/MAIS/issues/95) | — |
| O75 | Entropic selection between two flat strata on the torus | open, progress recorded | supporting lemmas in Lean, main argument in prose | [#73](https://github.com/Math-for-AI-Safety/MAIS/issues/73) | — |
| O76 | SGD limit diffusions on a singular set of minimizers | open | supporting lemmas in Lean, main argument in prose | [#108](https://github.com/Math-for-AI-Safety/MAIS/issues/108) | — |
| O77 | Learning coefficients on the matrix factorization fiber and saddles | open, full solution pending review | supporting lemmas in Lean, main argument in prose | [#12](https://github.com/Math-for-AI-Safety/MAIS/issues/12) | `CONJ-028` RESOLVED; #12 CHECKED |
| O78 | A time-sample correspondence for the deep linear network | open | supporting lemmas in Lean, main argument in prose | [#99](https://github.com/Math-for-AI-Safety/MAIS/issues/99) | — |
| O79 | Saddles as effective minima under coarse-graining | open | supporting lemmas in Lean, main argument in prose | [#93](https://github.com/Math-for-AI-Safety/MAIS/issues/93) | — |
| O80 | Is leap complexity determined by singularity data? | open | supporting lemmas in Lean, main argument in prose | [#97](https://github.com/Math-for-AI-Safety/MAIS/issues/97) | — |
| O81 | Does a saddle have a well-defined free energy? | open | supporting lemmas in Lean, main argument in prose | [#100](https://github.com/Math-for-AI-Safety/MAIS/issues/100) | — |
| O82 | Wide networks select the proxy policy with probability one | open | supporting lemmas in Lean, main argument in prose | [#26](https://github.com/Math-for-AI-Safety/MAIS/issues/26) | — |
| O83 | Does some finite-width network favor the intended goal? | open | supporting lemmas in Lean, main argument in prose | [#25](https://github.com/Math-for-AI-Safety/MAIS/issues/25) | — |
| O84 | The crossover time and its asymptotics | open | supporting lemmas in Lean, main argument in prose | [#16](https://github.com/Math-for-AI-Safety/MAIS/issues/16) | — |
| O85 | Which feature maps make the max-margin classifier misgeneralize? | open, full solution pending review | all in Lean | [#13](https://github.com/Math-for-AI-Safety/MAIS/issues/13) | — |
| O86 | Does gradient descent match the Gaussian process posterior? | open | supporting lemmas in Lean, main argument in prose | [#28](https://github.com/Math-for-AI-Safety/MAIS/issues/28) | — |
| O87 | Does policy gradient stay misgeneralized despite training diversity? | open | supporting lemmas in Lean, main argument in prose | [#35](https://github.com/Math-for-AI-Safety/MAIS/issues/35) | — |
| O88 | Misgeneralization versus diversity for reinforcement learning | open | supporting lemmas in Lean, main argument in prose | [#89](https://github.com/Math-for-AI-Safety/MAIS/issues/89) | — |
| O89 | Boundary-state residual of max-margin gradient descent | open, full solution pending review | all in Lean | [#14](https://github.com/Math-for-AI-Safety/MAIS/issues/14) | — |
| O90 | Does finite-width training inherit the kernel flow's selection? | open | supporting lemmas in Lean, main argument in prose | [#101](https://github.com/Math-for-AI-Safety/MAIS/issues/101) | — |
| O91 | Numerical atlas of misgeneralization across widths and diversity | open | numerical, with some Lean | [#19](https://github.com/Math-for-AI-Safety/MAIS/issues/19) | — |
| O92 | The outcome law of one rectifier neuron | open | none | [#68](https://github.com/Math-for-AI-Safety/MAIS/issues/68) | — |

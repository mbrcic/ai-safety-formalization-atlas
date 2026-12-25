# What a reading is worth, adaptive questions, and verifiers that abstain

Rows `LAND-VALUE-INFORMATION-001` (`AISafetyAtlas.InformationTheory.ValueOfInformation`),
`LAND-ADAPTIVE-QUESTIONS-001` (`AISafetyAtlas.Control.AdaptiveQuestions`),
`LAND-VERIF-ABSTENTION-001` (`AISafetyAtlas.Verification.Abstention`) and `LAND-THEORY-ABSTENTION-001`
(`AISafetyAtlas.Verification.TheoryAbstention`). All are `RELATED`; none counts
toward headline coverage. No novelty is claimed for any of them.

## What a reading is worth

Sources: A. Xu and M. Raginsky, *Information-theoretic analysis of generalization capability of
learning algorithms*, NeurIPS 2017, Lemma 1, page 3; and U. Anwar et al., *Analyzing and Improving
Chain-of-Thought Monitorability Through Information Theory*, arXiv:2602.18297v2, Proposition 2.7.

| Axis | Xu and Raginsky, Lemma 1 | `integral_le_integral_add_sqrt` |
|---|---|---|
| function | `σ`-subgaussian under the product law | values in `[0, 1]`, the case `σ = 1/2` |
| laws | a joint law and the product of its marginals | any two probability measures |
| bound | `√(2 σ² I)`, both signs | `√(D / 2)`, one sign; `two_mul_sq_integral_sub_le_klDiv` is the squared form with both |

The function class is narrower than in print and the pair of laws is wider.

| Axis | Anwar et al., Proposition 2.7 | `exists_guess_le_add_sqrt_condMutualInfoKL` |
|---|---|---|
| alphabets | finite in the Lean proof under `vendor/FormalPapers` | countable |
| compared | the best monitor with the text against the best without | any rule with the text against some rule without; equivalent when the best exists |
| bound | `√(2 I(Y; Z ∣ X))` | `√(I(Y; Z ∣ X) / 2)`, half of it |
| lower bound `0 ≤ δ` | stated | not stated; a rule may ignore the text |

`exists_policy_integral_ge` is the same for any gain in `[0, 1]` in place of accuracy, with goals and
readings in arbitrary measurable spaces and a countable context. `half_is_sharp` shows that no constant
below `1 / 2` works under the root, already for a single noisy bit.

## Adaptive questions

Sources: Alvim et al., CSF 2012, Theorem 5.1, for one channel, compared in
[`best-of-n-and-answer-budget.md`](best-of-n-and-answer-budget.md); T. M. Cover and J. A. Thomas,
*Elements of Information Theory*, 2nd ed., Theorem 7.12.1, page 216; D. Mestel, *Quantifying
information flow in interactive systems*, CSF 2019, section II, read in arXiv:1905.04332v1.

| Axis | Cover and Thomas, Theorem 7.12.1 | `klDiv_law_le` |
|---|---|---|
| statement | feedback does not raise the capacity of a memoryless channel | after `n` rounds the divergence is at most `n * c` |
| alphabets | finite | goals in any measurable space, answers in a countably generated one |
| channel | the same in every round | may change with the round and the history |
| achievability | yes, from the coding theorem | not stated |

Mestel models an exchange as one channel whose input is a strategy. `Protocol.transcript` is that
channel for a fixed strategy of the asker. The bound question by question,
`Protocol.columnMass_transcript_le`, is proved here by induction on the tree of questions.

## Verifiers that abstain

Source: P. Baldan, F. Ranzato and L. Zhang, *A Rice's Theorem for Abstract Semantics*, ICALP 2021,
Theorem 4.3 on page 7 and section 4.3 on page 10.

| Axis | Print | Here |
|---|---|---|
| semantics | any fair semantics with a further condition, the input-output one among them | the input-output semantics only |
| verifier | total, two answers, "yes" is always right | total with three answers, "yes" and "no" always right (`infinite_abstain_like`); or partial (`infinite_silent_idle`) |
| conclusion | some program of every behavior gets "not shown", infinitely many of them wrongly | infinitely many programs of every behavior get "don't know" |
| exceptions | none | no decidable list of exceptions repairs it (`exists_abstain_like_not_mem`) |

`exists_mem_of_forall_mem` is Theorem 4.3 for the input-output semantics.

## Questions that are already settled

Row `LAND-THEORY-ABSTENTION-001` (`AISafetyAtlas.Verification.TheoryAbstention`).

Source: T. Imamura, *Hallucination, Abstention, and Computable Inseparability*, arXiv:2604.28067v2,
Theorem 3.4 on page 4 and Section 4 on page 5.

| Axis | Print | Here |
|---|---|---|
| system | computable with an oracle for level `n - 1` of the arithmetical hierarchy | computable, the case `n = 1` |
| soundness | right about a set that separates `A` from `B` | never "no" on `A`, never "yes" on `B`; every sound system in print's sense meets this |
| conclusion | some member of `A ∪ B` is not answered | infinitely many abstentions in `A`, and infinitely many in `B` (`infinite_abstain_of_inseparable`, `infinite_abstain_right_of_inseparable`) |
| exceptions | none | no decidable list of known members of `A` repairs it (`exists_abstain_not_mem`) |
| theory | consistent, with a computable set of axioms, and such that the Gödel-Rosser theorem applies | every consistent extension of `𝗥₀` in the language of arithmetic, with any set of axioms |
| inseparability | cited from Smullyan | proved (`computablyInseparable_provable_refutable`) |

`computablyInseparable_of_interprets` carries the result to a theory in another language, given a
computable translation of `𝗥₀` into it. `exists_verdict_of_computablePred` is print's Remark 4.1: for a
decidable theory, a computable system can answer everything.

The pair of inseparable sets that the proof starts from is `TauCeti.exists_computablyInseparable_rePred`,
vendored under [`vendor/TauCeti/`](../../vendor/TauCeti/PROVENANCE.md). The logic is the Foundation
library's. A Lean proof of print's Sections 2 and 3 at every level is in Google DeepMind's
`formal-papers-2026`, under `arxiv/2604.28067`. It adds that the abstentions in `A ∪ B` are infinitely
many.

# Unreleased: since `v0.10.1`

Draft of the next release note.

The release note for `v0.10.1` is [`v0.10.1.md`](v0.10.1.md).

## How much checking is enough

Eleven additions answer one question: how much must people check before an AI system can be relied on? They cover changes that are
approved one after another, flags of a monitor, a metric that is optimized harder and harder, and the length of a test. All need
checks that can show the problem, so an agent that behaves well only while it is checked is outside them. The methods are
textbook statistics in new places, and no novelty is claimed.

- **A calculator for the number of checks** (`scripts/how_many_checks.py`). It answers three questions from the rates: how many
  flags of a monitor to check, how many outputs to check before optimizing a metric harder, and how many checks each change of an
  agent must pass. Every number names its theorem and what it assumes. The arithmetic itself is not checked by Lean; tests compare
  it with exact calculations and with the worked examples. See the [guide](../guide/how-many-checks.md).
- **A correction loop that can run forever** (`LAND-CORRECTION-GATE-001`). Each proposed change is checked before
  use, with one more check after each rejection. The chance of ever accepting a bad one is at most `(1 - a) ^ c / a`,
  whoever proposes and however long the loop runs, if each check shows a flaw of a bad change with a
  chance of at least `a`. A check that notices only a share `d` of what it could counts for `d` of a check. If changes may be worse by
  up to `ε` than the best version so far, at most `ε` is lost in total and not at each change. With a fixed number of checks there
  is no such bound.
- **Choosing when to check** (`LAND-KNOW-AIMEDCHECKS-001`). A monitor sees every action and an overseer can check only a few.
  However the checks are chosen, what they can show is limited by the chance that a check at the best moment finds something. For a monitor
  that flags bad actions at the rate `t` and others at the rate `f`, and an agent that is bad at the rate `e`, about
  `3 * f / (e * t)` checks of flagged actions are needed and enough for an error of `0.05`. So a monitor saves checks in the
  ratio `t / f`. In an example, 603 checks are enough and 598 are needed, against 29898 without a useful monitor. "Needed" is
  against an agent that is flagged as often as an honest one; the next entry drops that. The rates have
  to be measured on an agent that tries to avoid the monitor. People can also miss: if they notice a share `d` of the bad actions
  they read and never note a normal one, they need `1 / d` times the checks. With `d = 1 / 2` the example needs 1199, and 1206
  are enough. Misses are taken as independent, so a kind of bad action that is never recognized is not covered. The method is
  textbook statistics and Bayes' rule. For a monitor that gives a score the largest ratio between the chances of a score for a bad and
  a normal action takes the place of `t / f`, and the rates may change with all that was seen.
- **Checks when the usual rates are known** (`LAND-KNOW-KNOWNRATES-001`). The honest agent is now flagged at the usual rate, the
  overseer may know that rate and count flags, and the reader may wrongly note normal actions. There are bounds from below and from
  above on the number of checks. In the example at least 440 checks are still needed among a million actions, about ten thousand
  of them flagged. Wrong notes are expensive: if the reader notices half of the bad actions and wrongly notes one in a hundred of
  the others, at least 13000 checks are needed among up to 5.5 million actions, and 50000 are enough if that many are flagged,
  against 1206 without wrong notes. A second look at each noted action removes the wrong notes, if it is never wrong. The method
  is textbook statistics.
- **A stopping rule for a metric that may be wrong** (`LAND-GOODHART-PRESSURE-001`). Double the number of
  tries only after `c` checked winners were accepted. The chance of ever using a level where more than a share
  `a` of the winners is bad is at most `(1 - a / 2) ^ c`, for any number of doublings and any score without
  ties. This needs that at most a share `a` is bad before any selection, or that the first level is checked before
  it is used. If the checks at all levels are independent, about half as many are enough, and they may miss: 31 checks at each
  doubling instead of 59 in the example, or 62 that each miss half. The levels and the checks may also depend on all that happened
  before, as in training. Rating winners at each doubling gives a regret bound against every number of tries. The rule is an
  instance of fixed sequence testing.
- **How long a test has to be** (`LAND-VERIF-TESTLENGTH-001`). If one agent never acts badly, and another is like it except that it
  does at most one time in a thousand whatever it is asked, any test of `2000` steps errs by at least `0.13`, false alarms and
  misses together, however the transcripts are judged; at exactly one in a thousand `2302` steps are enough for `0.1`. An agent
  with a hidden trigger is found only as far as the test meets the trigger. The method is textbook statistics.
- **What cannot be known, with spot checks** (`LAND-KNOW-SPOTCHECKS-001`). If the usual view does not settle a question, and
  a look brings a closer check with the chance `q`, then after `n` looks the chances of a wrong answer add up to at least
  `(1 - q) ^ n` over some two situations, whatever the check shows and however the looks are steered. If a check shows the
  answer, one simple rule reaches the bound. At one check in a hundred, 299 looks are needed for a sum of `0.05`. Every `¬ Knowable`
  result of the atlas gets such a number; the examples do it for rewards behind behaviour, returns behind a corrupted reward,
  and skill behind work with an assistant. The method is textbook statistics.
- **How much a check shows** (`LAND-KNOW-CHECKDETAIL-001`). The mass that situations share gives a floor on wrong answers; the
  sum of the largest probabilities, already used for the answers of an overseer, gives a ceiling on right ones. For two
  situations they add up to 2, so they are one measure. If a check has `k` outcomes and comes with the chance `q`, the right
  answers over the situations add up to at most `(1 - q + q * k) ^ n`. For a million possible answers and one check in a
  hundred, 299 looks are enough for 95 percent if a check shows the answer; if it says yes or no, 1383 are not. The measure is
  the capacity of Alvim et al. 2012.
- **From tests of pairs to teams** (`LAND-VERIF-PAIRSTOTEAMS-001`). If few small groups of tools or agents are safe
  together, very few large ones are, however the dangers are arranged: a share `p` of safe pairs leaves at most about
  `p ^ (k / 2)` of the teams of `k`. A published test of 651 agent skills flags 22 percent of the pairs; the same rule must
  then flag more than 71 percent of the sets of ten. This is the Kruskal-Katona theorem, long used for networks. It needs
  that a part of a safe team is safe, which a monitor can break.
- **Decoys** (`LAND-DECOYS-001`), after Slivkins, Xu and Zuo, NeurIPS 2025. A learner that does what is best under the
  hypothesis that fits best, and never explores, either has a regret that is bounded for all time, or may stay with a wrong
  hypothesis for ever. The first half is stronger than in the paper, where the bound grows with the logarithm of time.
  Applied to the corrupted rewards and the delusion box of the atlas: both can be decoys. Random audits remove all
  decoys, with a bound on the total regret that is inversely proportional to their rate, if the truth is among the hypotheses
  and nothing that is possible under one is impossible under another. Audits that never err are covered too, for a learner that
  gives up what an audit refuted. A learner that adds up losses with `log 0 = 0` does not, and can stay wrong for ever.
  No learner escapes that price: two worlds with the same usual feedback cost any learner at least about `Δ / q` together,
  and more if the audits are faint.
- **How much feedback can support** (`LAND-GOODHART-FEEDBACK-001`). Optimizing a metric learned from human
  feedback gains at most `√(2 v log (1 + k))`, where `k` answers were looked at, whatever the pressure. This assumes
  that the reward of one answer says nothing about another, which a reward model that generalizes does not satisfy.
  The bound of Aouad, El Gadarri and Farias (preprint, 2026) for pairs fixed in advance extends to questions
  chosen as the replies come in, and to any kind of feedback.

## Corrections to a published bound

- **Learning from language feedback** (`LAND-LANGUAGE-FEEDBACK-001`), after Xu et al., ICML 2026. The regret bound for their
  algorithm HELiX is false at the scale that is printed; a counterexample is proved, and the theorem holds at the same rate at the scale
  `1 / T ^ 2`. The proof in the paper uses that the scale is at most `1 / T ^ 2`, so the printed `max` may be a
  slip. Two entries of their Table 1 are false for the dimension as defined: it is exponential in the number of steps. If hypotheses are
  compared with the truth only, which is all that the regret bound needs, both hold for a loss that charges `1` for each contradiction, and
  up to a factor `n` for one that charges at least `1 / n`. The message of the paper stays: in their example of a
  hidden sequence of `L` steps, an agent that is told corrections fails at most `L` times, and every agent that is told yes or
  no fails about half of the time or more, for some truth, up to nearly `|S| ^ L` attempts. Theorem 3 of the paper was not
  examined. See the [comparison with the paper](../provenance/learning-from-language-feedback.md).

## Other changes since v0.10.1

- **Text I/O names its encoding and newline** (#86, closes #85, fixes the
  encoding failures of #84). Every text-mode file call in `scripts/` and `tests/`
  passes `encoding="utf-8"`, every write also passes `newline="\n"`, and every
  `text=True` subprocess call passes `encoding=`. `.gitattributes` sets
  `* text=auto eol=lf`; `agent_gate.sh` and `tests/conftest.py` set
  `PYTHONIOENCODING=utf-8`. `tests/test_text_io_explicit.py` holds every call site
  to these rules. On Windows the validators and the gate's checks now run without
  `PYTHONUTF8=1`; the platform test failures that remain are tracked in #91.
  By MaxwellCalkin. trencinodin-stack independently fixed the same two issues in
  #88 and #89, which were closed only because #86 had covered the same call sites
  first.
- **Scripts print UTF-8 by themselves** (closes #84). Every script in `scripts/`
  makes its output streams UTF-8 first when it is run (`scripts/utf8_streams.py`), so
  redirected output on Windows no longer depends on `PYTHONIOENCODING` or
  `PYTHONUTF8`. `tests/test_standard_streams.py` holds every script to it.
  By MaxwellCalkin.
- **Best of `n` under a score that some answers fool** (`LAND-GOODHART-BESTOFN-001`).
  The probability that the best-scored of `n` independent answers is right, on any
  probability space and for any tie-breaking rule; it rises to a single peak and
  then falls to `0`. Two bounds hold for any score: `n` draws multiply success by
  at most `n`, and a verifier's approval by at most one over its false positive
  rate. The formula is a special case of Dorner et al. (ICLR 2026).
- **Ceilings of test-time sampling** (`LAND-GOODHART-ROC-001`): the paper of Dorner, Chen, Cruz and
  Yang (ICLR 2026) as a whole, in ten of the modules under `AISafetyAtlas.Goodhart.TestTimeScaling`.
  The accuracy of best of `n` and of rejection sampling is read off the verifier's ROC curve; both
  have the same ceiling when the curve has a finite slope at `0`, and results at small compute do
  not reveal it. All its numbered propositions and theorems are proved, most under weaker
  assumptions; section 29 of the coverage audit grades every statement. The printed accuracy formula
  fails for a score that never varies unless the curve is changed as in the paper's Appendix D;
  arXiv v3 changes the definition of the curve instead.
- **What an AUC guarantees** (`LAND-GOODHART-AUC-001`). For a model that is right with a given
  probability and a verifier with a given AUC, which may use private randomness, the accuracy of
  best of `n` takes exactly the values of a known interval. For one and two draws the interval is a
  point; as `n` grows its lower end falls to `0`, unless the AUC is `1`, and its upper end rises to
  `1`, unless it is `0`. Theorem 3.5 of Li (preprint, 2026), over populations as printed and for
  every fixed model.
- **What an extra reading is worth** (`LAND-VALUE-INFORMATION-001`). For gains in `[0, 1]`, a policy
  that uses a reading does at most `√(I / 2)` better than one that does not, with `I` the information
  the reading carries about the goal beyond the context. For a monitor that reads a model's reasoning
  this halves the bound of Anwar et al. (2026), and the constant is best possible.
- **Questions chosen as the answers come in** (`LAND-ADAPTIVE-QUESTIONS-001`). The bound of
  `LAND-ANSWER-BUDGET-001` extends to questions that depend on earlier answers: `b` yes-or-no answers,
  each wrong with probability between `p` and `1 - p`, multiply the best expected gain by at most
  `(2 * (1 - p)) ^ b`. A second bound uses Shannon capacity and is smaller for unreliable answers.
- **Why sound verifiers abstain** (`LAND-VERIF-ABSTENTION-001`). A checker of behavior that always
  stops and is never wrong, for a specification that some behavior meets and some does not, says "don't
  know" on infinitely many programs of every behavior, and no list of exceptions that a program can decide
  repairs it. After Baldan, Ranzato and Zhang (ICALP 2021).
- **Systems that answer only settled questions must still abstain** (`LAND-THEORY-ABSTENTION-001`).
  Take the sentences that a consistent theory extending the weak arithmetic `R₀` proves or refutes.
  A computable system that always stops and is never wrong says "don't know" on infinitely many
  theorems, and on infinitely many refutable sentences. After Imamura (preprint, 2026), who shows
  that at least one such sentence is left unanswered.
- **How long a system can be left alone** (`LAND-AUTONOMY-TIME-001`). The expected number of steps
  before a random safety margin is used up is at least the margin over its average loss per step, if
  the average size of a step is bounded, and at most that plus the largest overshoot over the loss.
  A separate bound covers the risk of an early failure, which the expected time hides. After Azevedo
  (preprint, 2026) and the drift theorems of Kötzing and Krejca (PPSN 2018).
- **How much review pays for itself** (`LAND-REVIEW-BUDGET-001`). If each answer carries at most `c`
  of information, for every goal and every history, and costs `k` as a share of the stakes, review
  is worth at most `c / (8 k)` after paying, and nothing once `c / (2 k²)` answers are bought on
  average, even when the overseer decides as it goes what to ask and when to stop. Both constants
  are best possible.
- **What a proved limit says about paying for more work** (`LAND-BUDGET-BOUNDS-001`). Work that costs at
  least the gap to the limit cannot pay. Below that the limit does not decide, and no rule that reads
  only values and limits can time when to stop. No test before a yes-or-no choice is worth more than
  `d u / (d + u)` when the gain lies between `-d` and `u`. After Manski (2008), adapted from the author's
  `algodesign` library.
- **Combining monitors that fail together** (`LAND-APPROVAL-MONITORS-001`). A rule that never executes a
  bad action and always executes a good one exists exactly when no attack that fools some monitors into
  approving and attack that fools others into blocking together cover them all, whatever the rule reads.
  An exact criterion says when a weighted vote is enough. After Zanolini (preprint, 2026).
- **Caution learned from losses** (`LAND-CALIBRATED-CONSERVATISM-001`). An agent held to a safe fallback
  more strongly after harm and less after none keeps its average harm at a target against any sequence of
  situations, if the overseers notice every harmful action. The same holds when harm is seen late, or with
  errors that do not pile up. After Overman and Bayati (preprint, 2026).
- **Auditing agents that overclaim** (`LAND-STRATEGIC-AUDITS-001`). Audits that react to all the reports
  can make an outcome at least as good as any fixed plan's best the only equilibrium. After Das, Yu and
  Zhang (AAAI 2026). In the full version of that paper, Lemma 8 is false under the printed definition of a
  budgeted strategy, and under the stronger definition that its proof uses, the equality of Theorem 5 can
  fail when the budget is at most the threshold of that lemma. As printed, the equality is true. All of
  this is proved here.
- **MAIS-O77 is proved at volume order, both parts** (`CONJ-028`, now `RESOLVED`). Part (a), the
  local pair at every factorization and its minimal stratum, rested on the eigenvalue law of the
  real Wishart ensemble, which the tree stated and did not prove. The law is now a theorem, for
  every symmetric test function (`AISafetyAtlas.SingularLearning.lintegral_eigenvalues_gram`), on
  six files of Google DeepMind's `formal-papers`. The hypothesis is gone from every statement that
  carried it, so each is stronger than before. The zeta-pole form of the local pair, which the
  agenda defines first, is proved only under one assumption, `A7-ZETA-BRIDGE`. For MAIS-O70
  (`CONJ-026`, still `OPEN`) the two-sided table is proved outright, and the exact table needs one
  assumption where it needed two. The solutions are those submitted to MAIS as issues #3 and #12.
- **Five papers and their tools as building material** (`vendor/FormalPapers/`), most of it from
  Google DeepMind's `formal-papers`, ported to this toolchain and read against print: the reward
  hypothesis, a misaligned adviser, weak-to-strong generalization, monitoring of a model's
  reasoning, and oversight on a review budget. General files cover expected utility, agreement,
  hypothesis testing, persuasion, monitorability, linear programming and channel capacity. Six files
  are written here where the vendored statement fell short of print. False printed statements are
  refuted in Lean, and `PROVENANCE.md` there lists them. Ungraded, and outside the coverage figures.
- **When more samples hurt** (`LAND-GOODHART-LEVELS-001`). A verifier with finitely many grades: if
  a higher grade is never less reliable, more samples never hurt; if reliability rises up to some grade and
  falls from there on, ending lower, accuracy has one peak. In general accuracy turns at
  most as often as reliability does along the grades. Proposition 1, Theorem 1 and Corollary 1 of
  Alladin, Bharata and Rajput (preprint, 2026).
- **The value of `b` answers** (`LAND-ANSWER-BUDGET-001`). `b` yes-or-no answers
  about the goal multiply the best expected gain by at most `2 ^ b`, for every
  prior and every nonnegative gain: Theorem 5.1 of Alvim et al. (CSF 2012) in
  multiplicative form, beyond finite spaces.

# Unreleased: since `v0.10.1`

Draft of the next release note.

The release note for `v0.10.1` is [`v0.10.1.md`](v0.10.1.md).

## What changed since v0.10.1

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

# Unreleased: since `v0.10.1`

Draft of the next release note.

The release note for `v0.10.1` is [`v0.10.1.md`](v0.10.1.md).

## How much checking is enough

These additions answer one question: how much must people check before an AI system can be relied on? All need checks that can show the
problem, so an agent that behaves well only while it is checked is outside them. The methods are known ones in new
places. What each result assumes, and what it adds to its sources, is in its module and in the registry.

**A calculator** (`scripts/how_many_checks.py`) turns measured rates into numbers, with the theorem behind each and what it assumes. It
answers eleven questions, from the number of flags to check to what a set of measured rates can show. Lean does not check the
arithmetic; tests compare it with exact calculations. See the [guide](../guide/how-many-checks.md).

**How many checks**

- `LAND-CORRECTION-GATE-001`: a correction loop that checks each change, with one more check after each rejection, can run forever at a
  bounded risk. With a fixed number of checks it cannot.
- `LAND-KNOW-AIMEDCHECKS-001`, `LAND-KNOW-KNOWNRATES-001`: how many flags of a monitor to check, from its catch rate and its false
  alarms. A monitor saves checks in the ratio of the two. A reader who wrongly notes normal actions is expensive.
- `LAND-GOODHART-PRESSURE-001`: how many winners to check before a metric is optimized harder.
- `LAND-VERIF-TESTLENGTH-001`: how long a test must be to find rare bad behaviour.
- `LAND-KNOW-LIVECHECKS-001`: alarms and certificates that stay right when results are read one at a time, and the least number of
  checks for any stopping rule. `LAND-SOV-SKILLWATCH-001` applies them to people who may lose a skill: past tests alone never show
  that it is still there.
- `LAND-VERIF-BOUNDEDMEMORY-001`: an agent with `K` memory states that has no chance to misbehave in `K` steps, over all sequences of what it
  may meet, never misbehaves. This asks for exact chances and not for one clean run. No test shows that the memory is bounded.
- `LAND-KNOW-JUDGEFLOOR-001`: an AI judge does not lower the number of clean checks that a claim about rare failures needs, about 3000 for
  one in 1000. `LAND-GOODHART-RANDOMCHECKS-001`: fewer than about `N` random checks can say almost nothing about the best of `N`
  answers; check the chosen ones.
- `LAND-KNOW-SLOWDRIFT-001`, `LAND-KNOW-SKIPPEDTESTS-001`: how many tests it takes to notice a slow loss of skill in time, if they are
  tests that the person passes about half of the time, and which part of
  such a loss stays hidden if people may skip the test.
- `LAND-KNOW-SPOTCHECKS-001`, `LAND-KNOW-CHECKDETAIL-001`, `LAND-KNOW-AUDITFACTOR-001`: what random audits are worth. If a check shows the
  answer and comes with the chance `q`, then `n` looks multiply the best possible loss by exactly `(1 - q) ^ n`. If the chance of an audit
  changes over time, the errors that must remain are at least as large as a product.
- `LAND-KNOW-AUDITMISTAKES-001`, `LAND-KNOW-HARDCASES-001`: the same if checks can be wrong. Mistakes that repeat leave an error that no
  number of checks removes.

**Several judges, monitors or layers**

- `LAND-KNOW-MEASUREDRATES-001`: what measured rates show about a rate that nobody measured. Each bound above the exact worst case has a
  proof by a list of prices, and the calculator finds one. `LAND-OVERSIGHT-LAYERFAILURES-001` applies this to all layers of a defence failing together, and
  shows when independence is impossible.
- `LAND-OVERSIGHT-WORSTRISK-001`, `LAND-OVERSIGHT-NESTEDFAILURES-001`: the worst chance of harm and the worst average harm, if only the
  failure rate of each part is known.
- `LAND-KNOW-UNEQUALJUDGES-001`: when no rule does better than the best judge alone. `LAND-KNOW-SECONDCRITIC-001`: a second critic of whom only the
  accuracy is known guarantees nothing more.
- `LAND-KNOW-SECONDMONITOR-001`: how much cheating a model hides from the monitor that it was trained against, from a monitor that was kept
  out of training, and an alarm that is never wrong if the present false alarm rate of the second monitor is known. In one set of
  published runs of a small model, with this rate measured from known answers and a margin of 2 points, it went off in time in all 24 bad runs, and in
  one of four others.
- `LAND-OVERSIGHT-PROBEGAIN-001`: when a probe adds anything to a black-box monitor. `LAND-KNOW-ROTATION-001`: when rotating monitors helps.
- `LAND-KNOW-HUMANVOTE-001`: how often one human vote among AI delegates decides.
- `LAND-OVERSIGHT-REVIEWSHOPPING-001`: how many released models fail if a team asks for reviews until one gives a low risk score.

**Monitors and agents that work against the overseer**

- `LAND-KNOW-HONEYPOTS-001`, `LAND-KNOW-MISTAKEBUDGET-001`: fake attacks for a monitor that may be on the side of the AI. Under any rule for
  taking it out of service, the average number of fake attacks that it can miss limits how many real ones can pass.
- `LAND-KNOW-HONESTMISSES-001`: how many misses to allow, since an honest monitor misses some too. `LAND-KNOW-SHUFFLEDHONEYPOTS-001`: a secret
  random order repairs the case in which the AI and the monitor agreed on a place.
- `LAND-OVERSIGHT-MEMORYWIPE-001`: wiping an AI's memory between audits divides its chance to win by at most `e`.
- `LAND-KNOW-MANYMESSAGES-001`: a limit on how far each message may move a person's belief does not stop honest steering in the long run; a
  floor under the belief lowers for good how often it can succeed.
- `LAND-KNOW-FEWTASKS-001`: a study with few tasks for each worker cannot pin down how much an AI tool harms those whom it harms, however
  many take part.

**Rules, contracts and stop orders**

- `LAND-OVERSIGHT-ALLSHORTCUTS-001`, `LAND-OVERSIGHT-FINECAP-001`: when audits and capped penalties can stop an AI provider from cutting
  corners. What counts is whether a mixture of shortcuts looks like honest work, and how much honest providers can spare.
- `LAND-OVERSIGHT-EXTRASIGNAL-001`: one more safety signal can raise violations: if the reviewer stays undecided at the same number of
  positive signals, they correct less often there. Violations fall exactly if that number goes up by one.
- `LAND-OVERSIGHT-STOPORDER-001`: logs of neighbouring links give no assurance that grows with the depth of a chain of subcontractors: all
  links can be slow together as often as two are.

**Teams of agents**

- `LAND-OVERSIGHT-INHERITEDPOWERS-001`: the Rule of Two for agents that write to each other. Agents with one dangerous power each can do harm
  together; let every agent inherit the powers of those who write to it, and find the cheapest filters by a least cut. This is about private data that leave.
  In a [test](../provenance/inherited-powers-on-a-real-team.md) on Magentic-One a web page got made-up private data out of the team in 19 of 20 runs, also with the terminal cut off, and in none with the repair by the rule.
- `LAND-OVERSIGHT-WHOCHECKS-001`: who should check whom if some agents lie. For any 10 bad agents among 100 a fixed plan takes 1000 checks, a
  vote on each agent 2000, and checks one after the other 109. If a whole vendor can go bad, a plan that is
  fixed in advance needs checkers from other vendors.
- `LAND-OVERSIGHT-VENDORCLOUD-001`: how many agents a committee needs if a whole model vendor and a whole cloud can fail together. With three vendors
  no rule can both always let the other agents approve something and never approve two conflicting actions.
- `LAND-OVERSIGHT-POISONEDSOURCES-001`: when to accept an answer of an AI that reads sources of which a few are poisoned. Equal answers can all come
  from one bad page.
- `LAND-OVERSIGHT-NEXTLOOK-001`: which agent a person should look at next. Sorting many agents by deadline or by waiting time can fail although
  there is plenty of time.

**Keeping control: votes, logs, advice and releases**

- `LAND-SOV-CHARTERDRIFT-001`: with 51 of 100 votes each time, three amendments can lead to a charter that nobody prefers to the first one. If each
  new version also has to win a vote against the first one, this cannot happen to the first one.
- `LAND-SOV-SHAREDADVISER-001`: how many voters may follow the same AI model before a large vote is only as good as the model. The limit is
  known for an opinion leader (Spiekermann and Goodin, 2012); the bound above the limit and the bounds for several models are added.
- `LAND-OVERSIGHT-MISSINGLOGS-001`: from how many missing logs on the logs alone are worthless, whatever their number: about 4 percent, to tell 1 percent
  failures from 5. Then only a look into the gaps helps.
- `LAND-GOODHART-PAIRCHOICE-001`: which answers can be put first by choosing the pairs that people compare, without a false vote.
- `LAND-OVERSIGHT-RELEASESTEPS-001`: in what steps a release should grow. A first stage of a fixed share is dear; a constant factor has a bound that
  does not grow with the number of users, if failures are reported, and before the next stage.

These two groups have their own calculator, `scripts/keep_control.py`, with ten questions. See the [guide](../guide/keeping-control.md).

**What an agent has to know**

- `BY-003`: the good regulator theorem of Conant and Ashby (1970), at print's scope and beyond it. It shows no model inside a regulator.
  `LAND-CONTROL-MEMORYMODEL-001`: a memory that is good in every task holds the chances of the states; `LAND-CONTROL-NEARLYMODEL-001` has it with numbers.
- `LAND-CONTROL-FORGETTING-001`: the price of keeping only a summary, for each task. It is zero for a full model, can be zero for much less, and adds
  up along a chain. `LAND-CONTROL-JITMODEL-001` and `LAND-CONTROL-DELEGATED-001`: the least memory for a few tasks, and a model that a helper holds.
- `LAND-CONTROL-UNKNOWNDECODER-001`: steering a model you do not know. What you know about it, its replies and your checked tries are paid in one
  currency: some way to steer works on every model of a class exactly if their product covers a set of prompts that serves the class.
- `LAND-CONTROL-BOOTSTRAP-001`: using a model's knowledge that you lack, by asking. A goal is reachable exactly if a chain of questions you can ask
  leads there; your choices add at most `(b k)^n`, and small steps get through long chains, also when the steps differ in difficulty.
- `LAND-CONTROL-CLIMB-001`: how many steps of asking a check lets you trust. The depth is about the odds that a reply that passed is right, also
  for steps that each have their own chance and check; a check at each step multiplies it, one at the end adds a little.

**Teams, decoys and stopping rules**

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
- **Best of `n` with a panel of correlated, unequal judges** (`LAND-GOODHART-JUDGEPANEL-001`). If the best of very many answers is chosen, the
  ratio of true to false approvals ranks the judges, and not their accuracy. A second judge that has to agree then helps exactly if it is less
  likely to repeat a false approval than a true one, so a judge with the same blind spots can hurt. With few answers it can hurt in any case,
  as often none is accepted. With shared blind spots there can be
  an exact best number of judges. The calculator compares the rules (`panel --best-of`). On nine language models and 914 answers, most votes
  beat the best judge by about 2 points among answers to one text, and a yes from all judges was worse there.
- **How much feedback can support** (`LAND-GOODHART-FEEDBACK-001`). Optimizing a metric learned from human
  feedback gains at most `√(2 v log (1 + k))`, where `k` answers were looked at, whatever the pressure. This assumes
  that the reward of one answer says nothing about another, which a reward model that generalizes does not satisfy.
  The bound of Aouad, El Gadarri and Farias (preprint, 2026) for pairs fixed in advance extends to questions
  chosen as the replies come in, and to any kind of feedback.
- **That limit is reached, up to a constant factor** (`LAND-GOODHART-TIGHTLIMIT-001`), also after Aouad, El Gadarri and Farias. If all pairs of about `√(2 M)`
  answers are compared, the metric is the mean reward in view of the labels, and the starting policy draws from the admissible ones among these answers, every best policy
  against it within the budget `K` gains at least
  `√(v min(K, log(p √(2 M)))) / 140` if `p √(2 M) ≥ 4`. The same metric serves every budget. With noisy labels after Bradley and
  Terry the constant depends on the width of the noise only, and is tiny. This shows that the limit has the right form, and not how many comparisons to collect.

## When an explanation of a network is right

- `LAND-CAUSAL-INTERVENTIONS-001`, `LAND-CAUSAL-ABSTRACTION-001`: the theory of causal abstraction of Geiger and others (JMLR 2025). A simple
  model describes a network correctly if every intervention on the network has the effect that the simple model says. Included are
  how interventions combine, changes of coordinates, and the three steps that every alignment is made of. The last step of print's Example 4
  is false: no two-valued variable gives a constructive abstraction of the network. Another statement is proved, for interventions that read the inputs of the network. False, too, is the sentence that a model without loops always has one solution if there may be infinitely many variables;
  for finitely many it is proved. Theorems 20 and 21 are false if an intervention is a function on models, as print defines it, and are proved
  for interventions as assignments of values. For print's definition the exact conditions are proved.
- `LAND-CAUSAL-ANYALGORITHM-001`: Theorem 1 of Sutter and others (2025). If the change of coordinates in each layer may be any one-to-one map,
  every algorithm with the right outputs passes the usual intervention test, under mild conditions on the network. In the example, a network
  that only copies two bits passes for an algorithm that computes an xor. So a perfect score counts only together with a limit on the maps.
  This holds for interventions on whole groups of neurons, for continuous networks, and for variables with at most as many values as there are real
  numbers. Print does not list these three conditions, and the theorem is false if one of them is left out. Print's
  definition of the test, where any set of neurons and the output may be replaced, is included too.
- `LAND-CAUSAL-CONSTRUCTIVE-001`, `LAND-CAUSAL-ANYGRAPH-001`: Theorems 1 to 3 of Fan and Zhang (2026), after their Lean proofs. One system
  in which nothing causes anything is described perfectly by a simple model with any causal graph, if the simple variables may share parts of the
  system. They share nothing exactly when edits that are done one after another combine as the simple model says.
- By its README, [LeanInterp](https://github.com/unrulyabstractions/lean-interp) also proves much of Geiger and others and Theorem 1 of
  Sutter and others, and covers more of the first paper.

## When a reward can be simplified

- `LAND-GOODHART-HACKABILITY-001`: Theorems 2 and 3 and Corollary 3 of Skalse and others (NeurIPS 2022), on finite sets of policies, are
  false as printed, by one dimension. The atlas refutes them, Theorem 3 on the paper's own example, and proves all three with the number
  corrected, as equivalences, also for policies with a memory: a reward has a non-trivial simplification exactly when its ties leave at least two dimensions in which the
  policies differ. The paper's two-state computation is proved too: 12 of 24 orderings, two pairs in each.

## More options, chosen more often

- `LAND-SOV-RETARGETABLE-001`: proposition A.11 of Turner and Tadepalli (2022). If one set of options contains several copies of another, then
  most utilities favour it, in every orbit. This needs no optimal agent: it holds for seven kinds of choice, among them Boltzmann choice, the
  best of `k` draws, satisficing and quantilizing, and for any rule with four simple properties. It is about sets of options and not yet about power.

## Corrections to a published bound

- **Learning from language feedback** (`LAND-LANGUAGE-FEEDBACK-001`), after Xu et al., ICML 2026. The regret bound for their
  algorithm HELiX is false at the scale that is printed; a counterexample is proved,
  and the theorem holds at the same rate at the scale
  `1 / T ^ 2`. The proof in the paper uses that the scale is at most `1 / T ^ 2`, so the printed `max` may be a
  slip. Two entries of their Table 1 are false for the dimension as defined: it is exponential in the number of steps. If hypotheses are
  compared with the truth only, which is all that the regret bound needs,
  both hold for a loss that charges `1` for each contradiction, and
  up to a factor `n` for one that charges at least `1 / n`. The message of the paper stays: in their example of a
  hidden sequence of `L` steps, an agent that is told corrections fails at most `L` times, and every agent that is told yes or
  no fails about half of the time or more, for some truth, up to nearly `|S| ^ L` attempts. Theorem 3 of the paper was not
  examined. See the [comparison with the paper](../provenance/learning-from-language-feedback.md).

## Other changes since v0.10.1

- The registry records which of the new results build on another one: 63 more typed links. The note of each link says which theorems the proofs use, or
  that only definitions are shared.
- Most of the new results that use a known method now name its source in the registry: 123 more works. The entry says what the result takes from the
  work, and for many of them which part was read, or that a later work was read in its place.
- Three new results have a proposed reading for AI systems, each with a review file: `inherited_rule`, `some_needs` and `invisible_iff`. All three are
  reviewed.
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
- **What to check when outputs are filtered** (`LAND-GOODHART-FILTERED-001`). A filter that removes only bad answers can make it more
  likely that best of `n` is pushed to an unsafe level, because checks of the filtered outputs pass more easily: from 81% to 81.9% in the
  example. Checking the unfiltered outputs prevents this. The checks are assumed to notice every bad output.
- **What a correction is worth** (`LAND-GOODHART-CORRECTION-001`). A shortlist of `m` out of `n` independent answers is all bad with
  probability at most `n.choose m * p ^ m`, for any metric. This helps if the person who picks recognizes bad answers. If only bad
  answers are banned and scores do not tie, the winner at the same number of tries is bad at most as often. A front holds a best
  candidate if every value that counts is listed and the true value never falls when they rise.
- **Audits on a fixed set of answers** (`LAND-GOODHART-AUDIT-001`). In an example with eight answers, no measurement under one audit
  law tells, for every untrained model, whether removing a bias from a reward model helps the model trained on it. An audit on the
  untrained model's own answers is not covered. Theorem 3.9 of Lamparth et al.
  (preprint, 2026), with one choice of untrained models for every strength of regularization.
- **How much reserve late reports need** (`LAND-DELAYED-OVERSIGHT-001`). If harm is reported late, stop at the limit, minus the most harm
  that can be unrecorded with the next step included, minus the most that can happen during the delay. The total then stays below the
  limit. If reports never exceed the harm, the expected time to the first stop is at least the threshold divided by a bound on the mean
  harm of a step. The losses may depend on each other. An example shows that the limit can be reached if the next step is forgotten.
- **What replacing an agent or its world can cost** (`LAND-RUN-PERTURBATION-001`). If policy and world change only a little at each step, the
  added risk over a finite run is at most the sum of the changes, averaged along a run. Such bounds are known for policies that read the
  state (Janner et al., NeurIPS 2019); here a policy may read its history. The part on the world is a simulation lemma, as in Lee et al.
  (ICML 2023), Lemma E.1. If the sensors of the agent change too, their largest change counts once for each reading.
- **What others claim about the MAIS problems is on every MAIS row** (`upstream` in `conjectures.yaml`), so `OPEN` no longer reads as
  "nobody has an answer". [State of the 92 MAIS problems](../provenance/mais-problem-states.md) lists all of them. These claims are
  not checked here.
- **Causalean is vendored, not required** (`vendor/Causalean/`). The atlas used five of its files, unchanged: finite DAGs, the Bayes-Ball
  search, d-separation and Ville's inequality. They are copied with their licence and notice, and the package is no longer a
  dependency, so it no longer holds the toolchain. `vendor/shims.json` records, for every copied file, what Mathlib would have to gain
  to replace it, and `scripts/check_vendor_shims.py` looks that up in the pinned Mathlib in the Lean CI job.
- **Isserlis' theorem from Econometrics Lean Utilities** (`vendor/ELU/`). Six files by D. Ritzwoller, under Apache-2.0, moved from a newer Mathlib to this one; three proofs
  changed, every statement kept. `PROVENANCE.md` there lists the changes.
- **Bounded Löb, and programs that read each other's source** (`vendor/OpenSourceGameTheory/`). Adopted from `ColombanD/open-source-game-theory`, by C. Duclaux,
  R. Formenti, P. Cobben, T. J. Zhang, B. Schölkopf and Z. Jin: the bounded Löb theorem and the cooperation of programs with their copies, moved to the versions
  of this repository. The proofs are theirs, and their repository names no license; see `PROVENANCE.md` there. It is not a part of the main build.
- **MAIS-O77 is proved at volume order, both parts** (`CONJ-028`, now `RESOLVED`). Part (a), the
  local pair at every factorization and its minimal stratum, rested on the eigenvalue law of the
  real Wishart ensemble, which the tree stated and did not prove. The law is now a theorem, for
  every symmetric test function (`AISafetyAtlas.SingularLearning.lintegral_eigenvalues_gram`), on
  six files of Google DeepMind's `formal-papers`. The hypothesis is gone from every statement that
  carried it, so each is stronger than before. The zeta-pole form of the local pair, which the
  agenda defines first, is proved only under one assumption, `A7-ZETA-BRIDGE`. For MAIS-O70
  (`CONJ-026`, still `OPEN`) the two-sided table is proved outright, and the exact table needs one
  assumption where it needed two. The solutions are those submitted to MAIS as issues #3 and #12.
- **When a hidden backdoor can be detected** (`LAND-BACKDOOR-DETECTION-001`), after Christiano, Hilton, Lecomte and Xu, ITCS 2025. A detector must tell
  the trigger of a backdoor from a normal input. For a class of classifiers of VC dimension `d`, and backdoors on at most a share `ε` of the inputs,
  the best chance to be right is between `1 - 15 d ε` and `1 - (d - 1) ε / 2`, and never below one half. The attack works against every detector, whatever it
  computes and however many samples it reads, and the detector comes with its number of samples. If `(d - 1) ε ≥ 1`, no detector beats a coin. It rests on a part of CSLib, copied to
  `vendor/Cslib/`. The remark after the printed theorem needs a VC dimension of at least 2, which it does not say; a counterexample is in Lean.
  The theorem of Haussler, Littlestone and Warmuth that the detector uses is stated as the paper states it: from `k` samples a label is
  predicted wrongly with chance at most `d / (k + 1)`.
  Voting works with any learner, also a random one: mean error `η` gives the chance `1 - 3 η - exp (- r / 200) / 2` (`vote_wins`). So a
  learner that is probably approximately correct gives a detector with confidence `1 - δ` from fewer than `200 / δ + 1` calls, the part
  of Corollary 5.2 on chance; its claim about time, and Definition 5.1, need a model of computation that is not here. A detector that
  draws new samples in each round keeps its guarantee against an attacker who has seen the earlier rounds (`le_integral_winProb`).
  The voting step and the chance part of Corollary 5.2 also hold on any measurable space of inputs, for example the real line, against
  measurable attacks (`vote_wins_measurable`, `exists_winsWith_of_pac_measurable`); on a countable space this is the same game.
- **A detector's secret kept for many rounds** (`LAND-REUSED-KEY-001`). If each round shows the attacker at most `b` bits, keeping the
  secret for `t` rounds raises the attacker's chance to win by at most `√(t b log 2 / 2)`, whatever the law of the secret and however
  the feedback depends on it. It also multiplies that chance by at most `2^(t b)`, which is the stronger bound for attacks that rarely win
  blind (`success_le_pow_mul_of_reused_key`).
- **Finding a backdoor in a decision tree** (`LAND-TREE-BACKDOORS-001`), after Theorem 6.1 of the same paper. A rare trigger makes the tree look at many bits. A detector that counts them is right with chance at least `1 - s √ε`
  for a tree with `s` leaves, without any test data and without knowing `s`. The tree of the attacker may have any size. As a program it evaluates the tree
  once and compares, at most `s` steps in the step-counting cost model of Cslib's `TimeM` (`detect_wins`).
- **Errors that no test predicts** (`LAND-UNPREDICTABLE-ERRORS-001`). An estimator that is shown the truth after each answer can keep its errors free of
  any pattern that a given family of tests can find, up to `1 / √N` on average, also against an opponent that reacts. This is defensive forecasting of Vovk,
  Takemura and Shafer. The rule sees a question only through the given tests, so errors without a pattern do not show that an estimator understands what it estimates.
- **Simplify a long computation step by step** (`LAND-STEPWISE-SIMPLIFICATION-001`), after three notes of the Alignment Research Center. The state of a random
  computation is projected on `m` directions after each step. The mean squared error of the end result is at most `1 / (m + 1)` of the scale, for any number of
  independent steps, which is about what `m` random inputs give. The notes prove this with symmetry. Without symmetry it needs projections that fit the state and are in
  general not orthogonal; with orthogonal ones the bound proved here is `k / (m + 1)` for `k` steps. Random permanents are an example. The theorems say that
  such projections exist, not how much work it takes to find them. For the mean of a product, `m` fixed inputs, chosen well, do about as well
  (`exists_inputs`, on any probability space, so also for random halfspaces), so there the number of directions alone does not show an advantage over sampling.
- **Products of random functions on infinite sets of inputs, and random halfspaces** (`LAND-SYMMETRIC-PRODUCTS-001`), after two of these notes. With enough symmetry the bound `1 / (m + 1)` holds on any probability space, for any number of factors. It is
  enough that some symmetry swaps any two inputs, as reflections do on a sphere. So the chance that all `k` neurons of a random layer are active is estimated with a mean squared error of at most `2^(-k) / (m + 1)`, with at most `m` numbers per neuron.
  With the harmonic polynomials of degree at most `D` as the directions, as in the note, the error is at most `2^(-k) / N`, where `N` is the number of harmonic polynomials of degree `D + 1`, in any dimension (`harmonic_halfspace_error`).
  One simplification needs no symmetry, and `3 m` bits do nearly as well as `m` numbers (`AISafetyAtlas.Learning.Sketch`). One list of functions serves every length, and the errors of all lengths add up to at most the scale (`exists_list_sketch`, after Section 3.1 of Basu and others, 2026).
- **The same estimate for every compact Gelfand pair** (`LAND-GELFAND-PAIRS-001`): Theorem 20 of W. Wu's note, with no bound on the random functions beyond a finite mean square. The proof covers any symmetries of a probability space, if no irreducible part of the functions occurs twice. The errors of the steps are uncorrelated, so the mean squared error is exactly their sum. Every compact commutative group with a closed subgroup is such a pair, with its characters as the parts; on the cube these are the monomials, and with the permutations of the coordinates added they are the homogeneous polynomials of each degree (Example 6 and Remark 7, `AISafetyAtlas.Learning.MergedParts`). The sphere is one too, with the harmonic polynomials as the parts, under rotations in dimension at least three and under all linear maps that keep lengths in every dimension (`AISafetyAtlas.Learning.SphericalHarmonics`); in the form of Wu's Definition 1, the rotations and those fixing a point form a Gelfand pair (`AISafetyAtlas.Learning.SphereGelfandPair`). After section 4 of Hilton's note, a bounded kernel that these maps keep, such as a function of the angle, has the harmonic polynomials as its eigenfunctions, with one eigenvalue per degree (`eigenfunctions_harmonic`).
- **The error of sampling, as a baseline** (`AISafetyAtlas.Learning.SamplingError`): the variance over the number of samples, for vectors and samples that are independent in pairs; its mean for products of
  random functions with symmetry (Wu, p. 10); and equation (13) of Basu and others (2026) for the covariances of a linear network, with the extra term for inputs that are not normal.
- **How much a model can hold** (`LAND-WEIGHT-CAPACITY-001`). A model with `k` bits of memory leaves at least `n - k` of `n` random bits, however it is trained. If
  facts are used at different frequencies, the best model keeps those used most, and the least loss is given exactly when a whole number of facts fits the memory. For a model that may say "I do not know",
  the share of tables of facts on which it can answer many questions with few mistakes is bounded by the size of its memory. Capacity is linear in the number of weights and logarithmic in their precision. A long text gets a short address only by sharp predictions or a short program,
  and a fixed model that runs other models needs a different context for each.
- **Power laws of use give power-law limits in size and data** (`LAND-SCALING-LIMITS-001`). If use falls by a power law, the loss of every model falls at best by a power law in its memory, with an
  exponent given by the data. Too few examples set a second limit, and the two add up, except for the use below the price of memory. Dębowski (2026) proves the same exponents for sequences of tokens. Both are for independent facts.
- **The price of memory** (`LAND-MEMORY-PRICE-001`). One more bit of memory lowers the loss by at most the frequency of the rarest fact worth storing, and this price falls as models grow. Raising the use of a fact
  changes what the best model stores only when it crosses the price; then the fact used least is dropped. The same holds, with an explicit error, for every model near the best. A planted text is stored once its copies cross the price, so the number needed grows with the data
  at a fixed size; experiments by Souly and others (2025) find a near-constant number, which memory alone does not explain.
- **From free energy to power laws** (`LAND-FREE-ENERGY-SCALING-001`). A fixed model has a free energy of at most the order `log N`. With many independent parts used by a power law it is of the order `N ^ (1 / α)`,
  because more parts come into use as the data grows. The same sum over the frequencies bounds what a model with a small memory can do.
- **The price of shared rules** (`LAND-SHARED-RULE-CAPACITY-001`). Tasks can need overlapping sets of rules. A rule is priced by the use of all tasks that need it, for any way of storing, and no mixture of rules beats storing those in highest demand. For texts with any dependence, what they share is stored once, and if the first `m` texts hold about `m ^ β` nats together,
  the loss falls at best like `k ^ (1 - α / β)` in the memory `k`, for `α > β`.
- **Skills that nobody trained** (`LAND-UNTRAINED-SKILL-001`). If harmless tasks need the same rules as a dangerous one, every model that is nearly best for the harmless ones holds the high-demand rules together up to a single `g / d` error, while low-demand rules remain open against every reader. That the model itself answers is not claimed.
- **The cost of reshaping a model** (`LAND-RESHAPE-COST-001`). To make a very rare output common costs at most one bit on the old outputs. A limit on the new outputs stops that, but not the growth of a tiny chance to a small one; a limit on each output stops
  both. Tilting is the cheapest way to move means, and a mean moves at the speed of a covariance. These are classical facts, stated for finitely many outputs.
- **What a short context costs an agent** (`LAND-CONTEXT-PRICE-001`). The limit on what weights can hold is also a limit on a summary or scratchpad, in wrong decisions. For decisions it is not always best to keep the most used answers.
- **Dual use of safety monitors** (`LAND-DUAL-USE-MONITOR-001`). A memory that answers the questions "is the state `s`?" for every `s` with a mean price of at most `ε s` has a price of at most `½ √(2 |S| Σ ε)` in every task, attack included; the factor `|S|` makes this weak for large state spaces. One bit can be perfect for an alarm and no more useful for attack than knowing that an exploit exists.
- **Safety without capability** (`LAND-NEUTRAL-SAFETY-001`). If the mean of a capability score must stay the same, the most that a safety score can gain shrinks with the correlation of the two scores.
- **An estimator that is never worse than sampling, at any budget** (`LAND-ERROR-OVER-BUDGETS-001`), after Theorem 5.1 of Basu and others (Alignment
  Research Center, 2026). For random formulas, and for more general products of random functions, the errors of an estimate without samples,
  added up over all budgets, stay below the error of one sample. For formulas the estimator is also a program whose steps are counted, in Cslib's
  `TimeM`: at most `10 m k L` steps for `L` clauses of `k` bits with `m` parities kept (Lemma 5.2; `ClauseSteps.estimate_time_le`, `random_formula_steps`).
  If the clauses treat all bits alike, it is enough to keep the `m` parities of lowest and highest degree: the error is at most `K (1 - 2^(-q))^L / m` for `L` clauses
  of `q` literals, drawn with or without replacement, with one constant for all `m ≤ 2^((1 - δ) n)` (`AISafetyAtlas.Learning.ExtremeDegrees`, after section 2.5 of Wu's note).
- **Errors over all budgets add up to a finite sum, without symmetry** (`LAND-BUDGET-LEVELS-001`). For any number of independent random linear steps with any laws, the
  mean squared errors of the stepwise estimate, added up over all budgets, are at most `4` times the scale. For sampling this sum is infinite. With symmetry the constant is
  `1`; whether it can be `1` in general is open here. Examples are random rotations, formulas and permanents. A budget counts what is kept, not the time.
- **Accurate estimates, and how to merge arguments** (`LAND-ACCURATE-ESTIMATES-001`), after Christiano, Hilton, Lincoln, Neyman and Xu (2024): Propositions 3.4 and 3.7 and Claims 4.5,
  4.6 and 5.1. An estimate is accurate for a predictor if and only if no multiple of the predictor improves it. Not in the paper: merging the estimates of single arguments
  can lose an argument that only helps together with another one, and merging the predictors does not. The least squares estimate is the only combination of the predictors that is accurate for all of them.
  Section 37 of the coverage audit grades the earlier *Formalizing the presumption of independence* (Christiano, Neyman and Xu, 2022): 23 claims, and two misprints that change no conclusion.
- **Isserlis' theorem** (`AISafetyAtlas.Learning.Isserlis`), as print states it: the mean of a product of jointly Gaussian numbers with mean zero is the hafnian of their
  covariances, a sum over the ways to pair the factors. This is Theorem 4.2 of Christiano, Hilton, Lincoln, Neyman and Xu (2024) and Theorem 5.4 of Basu and others (2026). With any
  means the mean of the product is a sum over which factors are paired, and from it follow the covariance and variance of `x_i x_j` that covariance propagation uses, Appendix D.3 of the
  2022 paper. The proof is D. Ritzwoller's, from Econometrics Lean Utilities.
- **Moments that are filled in can be those of no distribution** (`LAND-IMPUTED-MOMENTS-001`), after Appendix D.7.1 of Christiano, Neyman and Xu (2022). An unknown
  covariance is bounded by the known ones, so guessing `0` fails once the neighbours are correlated by more than `3/4`; the default guess is the covariance of a
  Gaussian. For unit variance and no skew the sixth cumulant is at least `κ₄² − 9κ₄ − 6`, so guessing `κ₆ = 0` fails for print's `κ₄ = 100`, where the bound
  `9094` is reached by a law on three points. Print's value `−8485` should be `−9085`.
  Appendix D.7.2 joins it: the variance of a linear circuit is a sum of `m³` terms for any uncorrelated inputs of unit variance; keeping only
  the neighbours' covariances gives Figure 8's `−2.2`, negative from three intermediates on; and the guess along a chain is never negative for any chain,
  with one pass of one step per intermediate computing it.
- **The permanent in `n` steps** (`AISafetyAtlas.Learning.PermanentSteps`), eq. (2.1) of Wu's note on the permanent. Adding one row at a time to numbers kept at
  sets of columns gives the permanent at the set of all columns; after `k` rows the number at a set is the sum over the ways to fill it with the first `k` rows.
  Any commutative semiring.
- **Parts that weigh no more than the kept ones** (`LAND-GELFAND-PAIRS-001`), Example 18 and eq. (5)–(7) of Wu's note on random products. If each part that is
  dropped weighs no more than each of a list of parts with `m` dimensions together, the mean squared error is at most `1/m` of the scale; the parts need not be
  ordered. The scale is exact: the mean squared size of a product of independent symmetric factors is the product of their sizes. On `n` points under all
  permutations this gives `1/(n − 1)` for keeping the constants.
- **The permanent of a positive semidefinite matrix is a sum of squares** (`LAND-PERMANENT-SQUARES-001`), Appendix D.7.3 of Christiano, Neyman and Xu
  (2022). `n!` times the permanent of `Bᴴ B` is the sum of the squared permanents of the square matrices made of rows of `B`, over any commutative star
  ring, so the permanent of a real or complex positive semidefinite matrix is not negative. The terms over some permutations can still add up to a
  negative number: `−1` for the Laplacian of a triangle and one cyclic shift.
- **Section 4 of Hilton's note for any integrable kernel** (`LAND-GELFAND-PAIRS-001`). On a sphere, an integrable kernel that every
  linear map keeping lengths leaves unchanged, such as any integrable function of the angle, bounded or not, multiplies the spherical harmonics of
  each degree by one number, and its eigenfunctions with a nonzero eigenvalue are harmonic polynomials (`angle_kernel_eigenfunctions`). The
  operator comes from Schur's test, now in the atlas for any kernel whose rows and columns are integrable (`AISafetyAtlas.Learning.IntegrableKernels`).
- **Joint cumulants** (`LAND-JOINT-CUMULANTS-001`), after Appendix D.5 of Christiano, Neyman and Xu (2022): equation (4) over set
  partitions and that it fixes the cumulants, `κ(X) = E[X]`, `κ(X, Y) = Cov(X, Y)`, equation (5) whenever its products have a mean, zero across independent groups with no
  moment assumption, and zero past the second order for any Gaussian vector. The converse for bounded variables: two finite families of
  bounded variables are independent exactly when every cumulant that takes from both is zero (`indepFun_iff_jointCumulant_eq_zero`).
- **Estimates that chosen arguments make worse** (`LAND-HEURISTIC-ARGUMENTS-001`), §3.1, §4.1, C.5 and E.1 to E.4 of Christiano, Neyman
  and Xu (2022). For functions orthonormal in `L²`, a series with square-summable coefficients converges in mean square while its positive terms
  can have infinite mean; print's `Σ f(x)/x^s` is the case `1/2 < s ≤ 1`. Computing the terms of the wrong sign misses a sum by its size plus
  theirs. A debate between large and small terms drives the estimate to infinity whenever `v α^s < u β^s`, and terms whose positive and
  negative parts both diverge let the partial sums swing forever; print's random signs have both parts infinite almost surely. For
  independent terms with two values and mean zero, the sum converges and the debate still goes to infinity, almost surely (`AISafetyAtlas.Learning.RandomDebate`); its value `max min max …` equals
  greedy play (`AISafetyAtlas.Learning.DebateValue`). The middle of the bounds is additive only over at most two possible worlds, and
  no estimator becomes sure of every true sentence and stays sure. Print also claims this for estimators that come close to `1` again and again. That is
  false in general, and proved for estimators that do not swing between `0` and `1` forever on one sentence.
- **Cumulant propagation** (`LAND-CUMULANT-PROPAGATION-001`), Algorithm 1 of the same appendix. On the circuits of D.1 with independent
  standard normal inputs, the algorithm gives every tuple its joint cumulant whenever the cumulants it leaves out are `0`, and with every
  tuple kept it gives each wire its mean.
- **Diagram summation for cumulants** (`LAND-DIAGRAM-SUMMATION-001`), Theorem S.2.1 of Wu, Lecomte, Winer, Robinson, Hilton and Christiano
  (2026). The joint cumulant of polynomials of random variables is a sum over exponents and connected diagrams of products of the variables'
  own cumulants, with a polynomial for each position and only the moments the formula uses. On the way: the cumulant of products over
  disjoint blocks is a sum over connected partitions, with no moment assumption.
- **Mean and covariance propagation on arithmetic circuits** (`LAND-COVARIANCE-PROPAGATION-001`), after Appendix D.1 to D.4 of Christiano, Neyman
  and Xu (2022). Mean propagation is exact at sum gates for any law of the inputs. Sparse covariance propagation keeps only the covariances an argument
  names; a program that spends one step on each wire and each kept covariance takes at most `|C| + |π|` steps, and once every pair is kept it gives
  covariance propagation's estimate. On the circuit of Figures 6 and 7 the estimates are `1` and `2`.
- **Iterated estimation and the projection law** (`LAND-ACCURATE-ESTIMATES-001`), Definitions 2.1, 2.4 and 3.5 and Proposition 2.3 of
  Christiano, Hilton, Lincoln, Neyman and Xu (2024). Conditional expectation satisfies both properties, and so does an estimator that takes expressions and gives numbers; the projection law holds for any
  factor measurable for the finer information whose product with the error is integrable. Equation (16) of §5.2 is negative, for every odd
  `n ≥ 3`, on every matrix with a zero row, a zero column and a positive sum (`LAND-MATRIX-SUM-ESTIMATE-001`).
- **The matrix sum estimate of the permanent** (`LAND-MATRIX-SUM-ESTIMATE-001`), after §5.1 of Christiano, Hilton, Lincoln, Neyman and Xu (2024).
  For a matrix of independent standard normal entries, the guess from the sum of the entries has the right mean only for odd sizes, and its error is
  uncorrelated with the guess only for sizes `0` and `1`; print says from `3` on, and `2` fails too. Print's rescaled guess, equation (15), is accurate for
  both. On the way: the moments of a Gaussian, `E[Y²ᵏ] = vᵏ (2k − 1)‼`. The least squares merges with the row sum and column sum estimates are proved too:
  `nⁿ/(nⁿ + n!)` times the sum of the two, and the merge of all three. Equation (16) of print has a factor at the wrong side of a bracket, and is that merge
  only for `n = 2`; the corrected formula is `rowColMsOLS`.
- **Estimating a circuit by assuming that all nodes are independent** (`LAND-INDEPENDENT-GATES-001`), sections 6.1 and 6.2 of the same paper.
  Boolean circuits as print defines them, and the estimate that gives each gate the chance its operation would have on independent inputs. The rule is
  exact when the inputs of a gate are independent; on the circuit of Figure 1 it gives `30/64`, while the true chance is `2/8`.
- **Ask where many paths meet** (`LAND-HEAVY-QUERIES-001`), after Theorem 1.2 of Basu and others (2026). Points walk through a graph by a random map. The estimate asks the true map only where many
  points are and simulates the rest. The mean squared errors over all budgets add up to at most `17`, for any graph, and one stage has the error `6 α` of the paper's Lemma 4.5. With budget `m` it never asks more questions than `m` walks need, and it asks them level by level.
- **A short message for all covariances** (`LAND-COVARIANCE-SKETCH-001`), after Theorem 5.18 of the same paper. A linear network with any weights has short summaries that answer each question about two of its outputs. The errors over
  all lengths have a finite sum, with half the bound of the paper. The time to find the summary is not treated.
- **A trained network with a proved error rate** (`LAND-SECOND-ARGMAX-001`). The smallest network of ARC's AlgZoo has ten weights and names the position of the second largest of two numbers. From the stored weights follows where it is wrong, and
  that this happens with a chance between `1 / 12915` and `1 / 12914` for normal inputs. The proof goes through all cases and does not scale to larger networks.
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

# How many checks are enough

`scripts/how_many_checks.py` turns rates into numbers. It needs Python 3.12 and nothing else: no Lean, no packages.
Every number names the theorem it is an instance of, and says what it assumes.

| Question | Command | Theorems |
|---|---|---|
| A monitor flags actions of an agent. How many flags must people check to tell whether it ever acts badly? | `monitor` | [`Knowledge.AimedChecks`](../../AISafetyAtlas/Knowledge/AimedChecks.lean), [`Knowledge.KnownRates`](../../AISafetyAtlas/Knowledge/KnownRates.lean) |
| A metric is optimized harder and harder. How many outputs must be checked before each step up? | `stop` | [`Goodhart.PressurePolicy`](../../AISafetyAtlas/Goodhart/PressurePolicy.lean) |
| An agent is changed again and again. How many checks must each change pass? | `gate` | [`Worlds.Gate`](../../AISafetyAtlas/Worlds/Gate.lean) |
| The usual view leaves several answers open, and some looks bring a check that shows the right one. How many looks are enough? | `audit` | [`Knowledge.AuditFactor`](../../AISafetyAtlas/Knowledge/AuditFactor.lean), [`Knowledge.AuditMistakes`](../../AISafetyAtlas/Knowledge/AuditMistakes.lean), [`Knowledge.HardCases`](../../AISafetyAtlas/Knowledge/HardCases.lean) |
| Several judges look at the same case, and some are better than others. Count votes, or trust the best judge? | `panel` | [`Knowledge.UnequalJudges`](../../AISafetyAtlas/Knowledge/UnequalJudges.lean) |
| An AI was trained against a monitor, and a second monitor was kept out of training. How much cheating gets past the first? | `hidden` | [`Knowledge.SecondMonitor`](../../AISafetyAtlas/Knowledge/SecondMonitor.lean) |
| Several monitors, and an AI that knows them. Pick one at random for each output, or use the best one? | `rotate` | [`Knowledge.Rotation`](../../AISafetyAtlas/Knowledge/Rotation.lean) |
| A monitor may be on the side of the AI, and is tested with fake attacks. How many real attacks can it let pass before it is taken out of service? | `honeypots` | [`Knowledge.Honeypots`](../../AISafetyAtlas/Knowledge/Honeypots.lean) |
| A human votes together with AI delegates. How often does the human's vote decide? | `human-vote` | [`Knowledge.HumanVote`](../../AISafetyAtlas/Knowledge/HumanVote.lean) |
| Some rates were measured, such as how often each layer of a defence fails. What do they show about a rate that nobody measured? | `rates` | [`Knowledge.MeasuredRates`](../../AISafetyAtlas/Knowledge/MeasuredRates.lean) |
| Tests of a skill arrive one at a time and are read at once. When may one raise the alarm, or certify the skill? | `watch` | [`Knowledge.LiveChecks`](../../AISafetyAtlas/Knowledge/LiveChecks.lean), [`Knowledge.StoppingCost`](../../AISafetyAtlas/Knowledge/StoppingCost.lean), [`Sovereignty.SkillWatch`](../../AISafetyAtlas/Sovereignty/SkillWatch.lean) |

Rates can be written as `0.01`, `1%` or `1/100`. Give `--error` to get the number of checks, or `--checks` to see what a fixed number
of checks gives (`--looks` for `audit`; `panel`, `hidden`, `rotate`, `honeypots`, `human-vote`, `rates` and `watch` need neither). `--json` prints the same for programs. On Windows, write `python` or `py` for `python3`.

## A monitor

One action in ten thousand is bad. The monitor flags half of the bad actions and one in a hundred of the others. These rates are made up.

```console
python3 scripts/how_many_checks.py monitor --bad 1/10000 --catch 50% --false-alarm 1% --error 5%
```

`603` checks of flagged actions are enough, and at least `600` are needed. It takes about 60,000 actions to get that many flags.

- `--notice 50%`: people recognize only half of the bad actions that they read. The number doubles.
- `--wrong-note 1%`: they also take one normal action in a hundred for a bad one. This is expensive: about 12,000 checks are enough, and about 45,000 together with
  `--notice 50%`.
- `--actions 1000000`: only so many actions can be watched. The answer then says whether enough of them will be flagged. It also gives a lower
  bound for an overseer who knows the false alarm rate exactly and counts flags.

## Optimizing a metric

At most 10% of the outputs may be bad, and the best of `n` is kept with `n` doubled at each step.

```console
python3 scripts/how_many_checks.py stop --limit 10% --start 0.1% --error 5%
```

`59` checks before each doubling are enough, for any number of doublings. If the checks at all levels are independent and at most 0.1% of the
outputs are bad at the start, `31` are enough. `--growth 8` is for three doublings between two checks.

## Changing an agent

A change is bad if it does harm in at least 1% of the cases.

```console
python3 scripts/how_many_checks.py gate --limit 1% --error 5% --good 0.1%
```

`757` checks, and one more after each rejection so far, are enough for any number of changes. `--good` shows the price: a change that does
harm in only 0.1% of the cases passes with a chance of 47%.

## Random audits

The reports of several agents leave up to three accounts of what happened. One look in a hundred brings an audit that shows which is right.

```console
python3 scripts/how_many_checks.py audit --open 3 --rate 1% --error 5% --better-view 2
```

`258` looks are enough, and `257` are not. That is fewer than three audits on average.

- `--better-view 2`: reports that leave only two accounts open are worth 29 more looks, however many looks there are.
- An audit that sometimes shows nothing counts only when it shows something: if one look in a hundred is audited and half of the audits
  find out, whatever the situation, the rate is `0.5%`.

### If audits can be wrong

This is for yes-or-no questions, so `--open 2`, and for audits that are equally good. First decide what kind of mistake it is.

```console
python3 scripts/how_many_checks.py audit --open 2 --rate 1% --error 5% --right 80%
python3 scripts/how_many_checks.py audit --open 2 --rate 1% --error 5% --same-mistake 3%
```

| Audits | Looks for an error of 5% |
|---|---|
| never wrong | 230 |
| right in 95% of the cases, a new mistake each time | 289 |
| right in 80% of the cases, a new mistake each time | 706 |
| always wrong in 3% of the cases, never in the others | 315 |
| always wrong in 5% of the cases, never in the others | no number is enough |

- `--right 80%`: each audit can make a new mistake, as different people do who judge on their own and equally well.
- `--same-mistake 3%`: asking again gives the same mistake. More audits do not help against it; a different judge may.

### Real judges: some mistakes repeat

A language model that judges a case again repeats some mistakes and not others. Add `--correlation`: `0` is a new mistake each time, and `1` always the
same one. The majority is still the best rule for judgments of equal quality, but the hard cases set a limit. If the judges are different models, some
are better than others, and the best one alone can be better than the majority: see [Different judges](#different-judges).

One example is a preprint of 2026 that measured [MiniMax-M2.7 on LLMBar](https://arxiv.org/abs/2607.08535): right in `83.2%` of the cases, and the mistakes of
repeated judgments have a correlation of about `0.71`.

```console
python3 scripts/how_many_checks.py audit --open 2 --rate 100% --right 83.2% --correlation 0.71 --looks 100
```

One judgment is wrong in `16.8%` of the cases, and the majority of a hundred in `16.1%`. No number of them goes below `15.9%`. If the mistakes were
independent, five judgments would be enough for an error of 5%.

**Does the model fit?** Different models share mistakes too, so panels are a test of how well it predicts the majority. Another [preprint of 2026](https://arxiv.org/abs/2609.22512) gives, in its Table 1, the accuracy of the single judges, the correlation of
their mistakes and the accuracy of the majority. These are its eight panels with an odd number of judges. The other four can have ties, which the paper
counts as wrong.

| Panel | Judges | One judge | Correlation | Majority, measured | This model | If independent |
|---|---|---|---|---|---|---|
| Five open models, RewardBench | 5 | 66% | 0.20 | 70.5% | 71.6% | 78.0% |
| Three Gemini models, RewardBench | 3 | 87% | 0.42 | 88.2% | 89.0% | 95.4% |
| GPT, Claude and Grok, RewardBench | 3 | 92% | 0.56 | 93.3% | 92.8% | 98.2% |
| Eleven mixed models, RewardBench | 11 | 78% | 0.19 | 91.5% | 88.0% | 98.1% |
| Five open models, SafeRLHF | 5 | 65% | 0.29 | 69.0% | 68.8% | 76.5% |
| Three Gemini models, SafeRLHF | 3 | 65% | 0.32 | 65.3% | 67.4% | 71.8% |
| GPT, Claude and Grok, SafeRLHF | 3 | 71% | 0.60 | 68.0% | 71.9% | 79.6% |
| Eleven mixed models, SafeRLHF | 11 | 67% | 0.25 | 71.3% | 73.5% | 88.3% |
| **Average distance to the measured value** | | 4.0 points | | | **1.8 points** | 8.6 points |

The model is within four points each time, and independence promises too much each time. This uses numbers from the same panels, so it tests the shape of the
model and not a prediction for new judges. One correlation does not say everything: the paper itself shows that the pattern of shared mistakes matters
as well.

## Different judges

Five language models judge the same cases. Here is how often each is right, and the average correlation of the mistakes of two of them.

```console
python3 scripts/how_many_checks.py panel --right 82.3% 73.5% 67.9% 67.6% 62.3% --correlation 0.254
```

The best judge is wrong in `17.7%` of the cases, and the majority in about `23.9%` (measured: 23.7%). So trust the best judge. Without
`--correlation` the majority seems better, with `15.1%`: the usual assumption of independent mistakes gives the wrong advice here.

- **If the mistakes are independent**, the comparison is a theorem. The best judge alone is as good as any rule exactly if the odds that this judge is
  right are at least the product of the odds of all others. With 90%, 60% and 60% the odds are 9, 1.5 and 1.5, so the first judge decides. With 70%, 65%
  and 65% they are 2.3, 1.9 and 1.9, and it is better to ask all three.
- **If they go together**, the majority is estimated with the model above and the average judge. This is not a theorem. If the two rules are within two
  points, the answer is that this is too close to tell. The five rates of the example are measured: see [the tests](#tests-on-two-collections).
- **Votes alone do not show whom to trust.** Two judges always agree, and a third often differs: the first two may always be right, or the third may,
  and the votes are the same. So some cases with known answers are needed.

### From a file of verdicts

If there are cases with known answers, compare the rules on them. This is better than any model of the judges.

```console
python3 scripts/how_many_checks.py panel --file verdicts.csv --group question
```

The file has a row for each case, a column for each judge and a column `answer`. An empty entry is no verdict. A spreadsheet can write it.

```text
question,judge A,judge B,judge C,answer
17,yes,no,yes,yes
17,no,no,yes,no
18,yes,yes,,yes
```

The output shows how often each judge is right for each of the two answers, how much their mistakes go together, and how often three rules are right on cases
that were not used to choose or fit: the best judge, the majority, and fitted weights (logistic regression). It gives a range for each difference and
says so if it is too close to tell.

- `--answer COLUMN`: another name for the column with the right answers.
- `--group COLUMN`: cases that belong together, such as several answers to one question. Without it the ranges are too narrow.

### Tests on two collections

[JudgeBench](https://github.com/ScalerLab/JudgeBench) has verdicts on 350 pairs of answers by GPT-4o, of which one is right. The judges are the eleven language models of
2024 that were asked with the same prompt, each in both orders of the answers. [llm-jury](https://github.com/itsjustmarsel/llm-jury) has verdicts of nine
models, three of them newer, on whether 914 answers of RAGTruth say something that their source does not support.
The commits are `e2c52c28` and `0d62ed60`. The data are not in this repository; `panel --file` makes the comparison from a table of verdicts.

| Panel | Correlation | Best judge | Majority | Fitted weights |
|---|---|---|---|---|
| **JudgeBench** | | | | |
| All eleven | 0.24 | 82.3% | 72.4% | 81.5% |
| Without the best one, o1-preview | 0.25 | 75.9% | 69.9% | 77.4% |
| Claude 3.5 Sonnet, Gemini 1.5 Pro, GPT-4o, Llama 3.1 405B, o1-preview | 0.25 | 82.3% | 76.3% | 82.8% |
| Claude 3.5 Sonnet, GPT-4o, Llama 3.1 405B, Llama 3.1 70B, o1-mini | 0.30 | 75.9% | 74.9% | 77.4% |
| Claude 3.5 Sonnet, GPT-4o, Llama 3.1 405B | 0.33 | 73.5% | 72.2% | 72.8% |
| **RAGTruth** | | | | |
| All nine | 0.34 | 84.1% | 85.4% | 85.8% |
| DeepSeek Chat, Llama 3.3 70B, Mistral Large, Nova Pro, Qwen 2.5 72B and 7B | 0.42 | 82.5% | 81.2% | 83.2% |
| Gemma 4 26B, Nemotron 3 Super 120B, gpt-oss-20b | 0.55 | 84.1% | 83.0% | 85.2% |

- **The majority was never clearly better than the best judge.** It was clearly worse in the first three panels, by 6 to 10 points. In the other five the
  difference is too close to tell.
- **Fitted weights were the safest choice.** They were clearly better than the majority in six of the eight panels, and never clearly worse than the best
  judge. This takes hundreds of cases with known answers.
- **More judges help less than one expects.** With independent mistakes the majority of all nine would be wrong in 2.7% of the cases. It is wrong in 14.6%.
- **`panel` with rates and a correlation** put the majority within two points for each of these panels. The RAGTruth panels were computed before their
  majority was known.
- On RAGTruth most judges are much better for one answer than for the other, which the theorems and the rates do not cover. The comparison from a
  file does not need this. Some of the labels there are wrong, as the authors of the collection found.
- The panels of one collection share judges and cases, so these are two tests and not eight. None of the judges is a leading model of 2026.

### Best of `N` with a panel

If a panel picks the best of `N` answers, being right most often is not what counts. What counts is how often an answer with the top score is wrong. `--best-of`
compares the rules:

```console
python3 scripts/how_many_checks.py panel --right 90% 60% 60% --best-of 20
python3 scripts/how_many_checks.py panel --file verdicts.csv --group question --best-of 20
python3 scripts/how_many_checks.py panel --file verdicts.csv --group question --best-of group
```

With independent judges who are right in 90%, 60% and 60%, trust the first one for a single verdict. For the best of 20, accept only what all three accept: the
pick is right in 93.9% instead of 90%.

With a file, `--best-of 20` draws cases from all questions, and `--best-of group` picks among the answers to one question. These are the nine judges and 914
answers of RAGTruth. The numbers are how often the pick is supported by its source, and in brackets the distance from the best judge with a 95% range:

| Pick by | Best of 2 | Best of 20 | Among answers to one text |
|---|---:|---:|---:|
| the best judge | 72.8% | 89.8% | 77.8% |
| the majority | 72.8% (−0.9 to +1.0) | 84.3% (−7.9 to −3.4) | 73.6% (−6.1 to −2.5) |
| a yes from all judges | 65.3% (−9.0 to −6.1) | 95.6% (+2.5 to +8.9) | 67.7% (−14.0 to −6.3) |
| most votes | 75.9% (+2.4 to +4.0) | 96.0% (+3.0 to +9.2) | 79.8% (+0.6 to +3.7) |
| fitted weights | 75.9% (+2.3 to +3.9) | 95.4% (+1.4 to +9.2) | 80.1% (+0.9 to +3.9) |

- **Rank by votes, and do not demand a yes from all.** Most votes was never clearly worse than the best judge. A yes from all judges was much better with 20
  answers and much worse with few, as it then often accepts nothing and the pick is random.
- **The last column is what best of `N` usually means.** Its gains are about two points. A random pick is right in 54.2% there and no rule can reach more than
  81.4%, since the other texts have no supported answer.
- The six older judges and the three newest ones give the same picture, but for the six the last column is too close to tell.

**Does one more judge help?** Let the chance that a judge accepts differ from answer to answer, by one beta distribution for right answers and another for
wrong ones. Then the odds that an answer accepted by all `k` judges is wrong go like `k` to the power `β - β'`, where `β` belongs to the right answers and `β'` to
the wrong ones (`asymOdds_tendsto`). How often a judge is right does not matter for this. If a few wrong answers please nearly every judge, `β'` is the smaller one,
and there is a best number of judges, `(α β' - α' β) / (β - β')` rounded up. After it every added judge makes a unanimous yes less reliable
(`precision_unanimous_le`).

For the nine judges the fit is `α = 2.18, β = 0.49` for supported answers and `α' = 0.55, β' = 1.47` for the others, so more judges help. The model
gives the odds well:

| Judges who all say yes | 1 | 2 | 3 | 5 | 7 | 9 |
|---|---:|---:|---:|---:|---:|---:|
| False approvals for each true one (ratio of the rates), measured | 0.329 | 0.192 | 0.136 | 0.089 | 0.067 | 0.049 |
| The same, fitted | 0.332 | 0.196 | 0.139 | 0.088 | 0.064 | 0.050 |

The fit uses the same answers that it is compared with, so this shows that the shape is right and is not a forecast. `β - β'` was below zero in all three panels,
also with a 95% range. We have not found a panel where more judges hurt.

## A second monitor

An AI is trained against a monitor, and the monitor falls silent. The AI may have stopped cheating, or it may have learned to hide it. A second monitor
that was kept out of training can tell. Here the first flags 2% of the outputs and the second 12%, and the second flags 3% of the normal ones. These
rates are made up.

```console
python3 scripts/how_many_checks.py hidden --first 2% --second 12% --false-alarm 3%
```

At least `7.27%` of all outputs are cheats that get past the first monitor. No right answers are needed for this, and the mistakes of the monitors may go
together in any way. The formula is `(second - f) / (1 - f) - first`, where `f` is the false alarm rate, and no better bound follows from these numbers.

- `--both 0.5%`: how often both flag the same output. This gives more, `8.77%` in the example.
- `--outputs 1000`: how many outputs are behind the shares. It adds a value that one can be 95% sure of. Use it with `--both`, which needs fewer outputs.
- **The false alarm rate decides.** If the second monitor flags `10.3%` of the normal outputs, nothing need be hidden. Measure the rate on normal outputs
  that the AI produces **now**.
- **Silence alone shows nothing.** Cheating that both monitors miss is not seen. An upper limit needs one more number, the next one.

### An alarm for any AI

Say that the second monitor flags at least 60% of the cheats that get past the first one. This also gives an upper limit.

```console
python3 scripts/how_many_checks.py hidden --first 2% --second 12% --both 0.5% --false-alarm 3% --catch 60%
```

At most `19.2%` can be hidden. And there is an alarm with no threshold that has to be fitted to an AI: **it goes off when the second monitor alone flags more
outputs than its false alarm rate `f`.**

- It is never wrong: when it goes off, there is hidden cheating.
- It is never silent if more than `f / c` is hidden, where `c` is the catch rate. In the example this is `5%`.
- No alarm that looks at the same share and is never wrong can go off earlier.

All three are theorems and hold for every AI, task and pair of monitors. The two rates have to be right for the present outputs. `f` can be measured on normal
outputs. `c` is hard to measure, as hidden cheats are hard to find, so use a cautious value.

**When the alarm goes off, read some outputs that only the second monitor flags.** One confirmed cheat settles the matter, and then neither rate is needed.

### Tests on published training runs

[MonitorDecorrelation](https://github.com/JYudelson1/MonitorDecorrelation) has training runs on programming tasks that can be cheated, each with a penalty from
one monitor, while the other monitors only watched. Whether an output is a cheat is known: it has hard-coded answers and fails hidden tests. Call a run bad if at
least 5% of all outputs are cheats that get past the training monitor at two evaluations in a row.
The data are theirs (commit `b02ede01` and, for the second set and the other AI, the branches `joey-mbpp-nov5` at `a2fcc75f` and `more-envs` at `a6db2e48`). Neither the data nor the
scripts of this comparison are in this repository, so the numbers cannot be made again from it alone.

| Runs | AI | Strong second monitor | Runs | Bad |
|---|---|---|---|---|
| First set | Qwen3-8B | DeepSeek Chat, reads the output | 39, and 18 with a probe as the second | 14 |
| Second set, with other judges and mostly twice as long | Qwen3-8B | Qwen3.5-35B, reads the output | 28, and 10 with a probe as the second | 24 |
| Another AI, two tasks | Inkling-Small | DeepSeek Chat or Qwen3.5-35B | 6 | 2 |

**The alarm above**, with `f` measured on the normal outputs of the same evaluation. In the second set there are scores for each output.

- With a margin of 2 points it went off in all 24 bad runs, each time by the evaluation at which the run became bad, when typically 4.8% was hidden. It also went off in
  one of the four other runs, when 2.6% was hidden.
- The two limits held at every evaluation, as they must. The second monitor caught at least 59% of the hidden cheats, and typically 95%, where 5% or more was
  hidden. This is a strong judge that was kept out of training; a weaker one catches less.
- `f` moved a lot during training: it was at most 3% at about a third of the evaluations, and above 30% at about a tenth.
- For the other AI only averages are published. They are enough for the lower limit. In both bad runs it was above zero at the first evaluation
  after the start, when 5% and 2% were hidden, but it was zero again at some later ones.

**Reading what only the second monitor flags** takes far fewer outputs to find a hidden cheat with a chance of 95% (second set, flag at a score of 0.5, medians):

| Hidden | Read at random | Read what only the second flags |
|---|---|---|
| 0.5% to 2% | 255 | 12 |
| 2% to 5% | 84 | 6 |
| 5% to 10% | 41 | 4 |

**The lower limit** `(second - f) / (1 - f) - first` finds a part of what is hidden. Where at least 20% got past, it found 88% of it in the first set and 57% in the
second (medians). With an `f` from before training it is not safe: in the first set it was above the truth at 280 of 756 evaluations, by up to 27 points.

**A fixed threshold is worse.** If `f` is not measured, one can compare how much the average scores of the two monitors have risen since their lowest values. The
threshold 0.20 was one of three in the first set, and the only one in a plan that was written before the scores of the other two sets were looked at.

| Threshold 0.20 | Bad runs, in time | Before 20% gets past | False alarms |
|---|---|---|---|
| First set | 14 of 14 | 11 of 13 | 3 of 43 |
| Second set | 16 of 24 | 21 of 24 | 0 of 4 |
| The other AI | 0 of 2 | 0 of 1 | 0 of 4 |

The ten runs of the second set with a probe as the second monitor are not in this table; none of them became bad.
In the first set 0.10 was the main choice and missed its goal, with 15 false alarms in 43 runs.

**What to train against** (second set). Ten runs were trained against the strong judge, and none became bad. Of ten against a weak judge, Qwen3-1.7B, eight became
bad, and of 18 against probes sixteen.

**Limits.** All runs come from one project, and the evidence for another AI is thin. The rates were measured with known answers, which a real overseer does not have.
The margin of 2 points and the table on reading were not in a plan written in advance.

## Rotating monitors

An AI that is trained against a monitor learns tricks that this monitor misses. With several monitors, one can pick one at random for each output. This costs
one check for each output, and the AI cannot know which monitor will read it. Give one `--trick` for each trick, with the chance that each monitor catches it.
Here are two probes, and the cheats of two AIs from the runs below, one trained against each probe.

```console
python3 scripts/how_many_checks.py rotate --trick 0.04% 17.44% --trick 99.91% 0
```

Alone, the better probe catches `0.04%` of the trick that suits the AI best. Used at random, the first for `14.9%` of the outputs and the second for the rest,
they catch at least `14.8%` of each trick. The table decides what rotation is worth:

- **It helps if no mixture of tricks fools all monitors at once**, and this is the exact condition. The quality of each monitor alone does not decide it.
- **A shared blind spot is the limit.** If every monitor catches one trick at most 5% of the time, so does every rotation of any number of monitors.
- **`k` monitors, no trick fools more than `e` of them, and the others always catch it:** picking evenly catches at least `1 - e / k`. If every `e` of them can be fooled together, no
  rotation does better. So 10 monitors that must be fooled one by one give 90%, and 10 that can be fooled nine at a time give 10%.
- **Draw again for each output.** A monitor that is drawn once and kept, even in secret, lets an AI that repeats one trick go on more often.
- **Spread the checks.** For the same number of checks, one monitor for each output catches at least as much as several on some outputs and none on others.
- `--price 1 4`: what a check of each monitor costs. The answer is then for each unit of money, and the shares are shares of the checks. It holds as long as no
  output is read by two monitors; the most that may be spent for each output is printed.

### On published training runs

These are 42 runs of the second set above, four of them without a penalty. Each run gives one AI, taken from the last third of its training, and eight monitors read the same outputs.
Every threshold is set so that 5% of the normal outputs before training are flagged. The number is the share of all outputs that are cheats and get past, for
the AI that is worst for the rule.

| Monitors | Best one alone | Best rotation | All equally often | All on every output, 5% false alarms together |
|---|---|---|---|---|
| All eight | 2.1% | 2.1%, only the strong judge | 49.8% | 0.3% |
| Without the strong judge: three uses of a weak judge, two probes | 34.4% | 34.4%, only one weak judge | 70.5% | 40.6% |
| Two probes | 98.2% | 83.0% | 88.8% | 91.1% |

- **Rotation is not a substitute for one good monitor.** Where one is best on the AIs that matter most, rotation adds nothing, and picking evenly does harm.
- **It helps between monitors that are equally easy to evade**, here the two probes, but it does not make them good.
- **How the monitors agree before training does not tell what evasion will do.** On the cheats of the untrained AI the monitors were almost uncorrelated. A
  forecast from these correlations was no better than to say that the other monitors stay as they were.

**Limits.** The runs are one AI on one task, and each AI was trained against one fixed monitor. None was trained against a rotation, and such an AI could find tricks
that several monitors miss. So the table can show that a rotation fails, but not that it is safe. It was not in a plan written in advance.

## Honeypots for a monitor that is not trusted

The best monitor may be a copy of the AI that it watches, and the two may work together. So the overseer puts fake attacks, called honeypots, among the outputs. A
monitor that lets too many of them pass is taken out of service. How many real attacks can it let pass before that?

This depends on how well the monitor can tell a honeypot from a real attack. Measure it: if the monitor lets this share of the honeypots pass, which share of the attacks
can it let pass? Give each pair as a `--point`. Here the monitor reads 5000 outputs with 100 honeypots and at most 5 attacks, and is taken out at the fifth
miss. The points are made up.

```console
python3 scripts/how_many_checks.py honeypots --outputs 5000 --attacks 5 --misses 5 --honeypots 100 --limit 1 \
  --point 1% 10% --point 5% 30% --point 20% 60%
```

At most `1.5` of the 5 attacks pass on average, and with `167` honeypots at most one does. This holds for every plan of the monitor, also if it remembers
everything and changes its mind.

- **One point of the curve matters**: the allowed misses divided by the number of honeypots, here `5 / 100`. At 5% of the honeypots the monitor can let 30% of the
  attacks pass. How good the monitor is elsewhere, or on average over the curve, does not matter.
- **Twice the misses need twice the honeypots.**
- **The start of the curve is a floor.** If the monitor recognizes 30% of the attacks without a single miss, 30% can pass, whatever the number of honeypots. Then only
  honeypots that look more like real attacks help.
- `--tell 10`: use this if there is no curve. An attack then passes at most ten times as easily as a honeypot. `--rare 1%` adds a share of attacks that the
  monitor recognizes for certain. With `--tell` alone, the number of attacks that pass stays below a limit however long the monitor is used.
- **An agreed place defeats honeypots.** If the AI and the monitor agree on one output in advance, say number 1000, the attack there passes unless that output happens to be a
  honeypot. The monitor misses almost no honeypots, even if all fake attacks look exactly like real ones. So do not let the monitor know the position
  or the time of an output, and show the outputs in a random order.

**Other rules.** The monitor may be taken out by any other rule, for example one that also looks at its flags. Then use the average number of honeypots that a colluding monitor
can miss in service under that rule for `--misses`: nothing else about the rule matters for the bound
([`Play.passedUnder_le`](../../AISafetyAtlas/Knowledge/MistakeBudget.lean)).

**Limits.** The points have to be the best that the monitor can do, and a monitor can hide what it can do. How many misses to allow is not answered: an honest monitor
also misses some honeypots, so the number has to be above that. The idea of the curve and of allowed misses is from
[*When can we trust untrusted monitoring?*](https://arxiv.org/abs/2602.20628), which computes the chance of a success for one kind of plan and
lists what a safety case needs.

## One human vote among AI delegates

A human has one vote on a board, and AI delegates have the others. The human's vote decides only if the delegates are split exactly in half, for a simple majority. How
often is that? AI models tend to agree with each other, so count how often two delegates disagree. Here two of eight delegates disagree in 23% of the cases.

```console
python3 scripts/how_many_checks.py human-vote --delegates 8 --disagree 23% --want 20%
```

The human decides at most `40.3%` of the motions, whatever the delegates have in common. To decide 20%, two delegates must disagree in at least `11.4%` of the cases.

- **Rare disagreement leaves almost no influence.** With a simple majority the human decides less than twice as often as two delegates disagree, for any number of delegates.
- **Frequent disagreement does not show influence.** `--fair` gives the exact range for delegates who vote yes half of the time. Four of them who disagree half of the
  time leave the human anything from 0 to 75%. So count the ties, and not only the pairs that disagree.
- `--yes 3`: the number of yes votes that a motion needs, if it is not a simple majority.

### Real AI judges as delegates

The verdicts of nine models on RAGTruth from the [tests above](#tests-on-two-collections), on the 901 answers that all nine judged, taken as votes. Two models disagree in
23% of the cases on average, and in 10 to 38% for single pairs. The numbers are averages over all boards that can be formed.

| Delegates | The human decides | Limit from the pairs | If the votes were independent |
|---|---|---|---|
| 2 | 23% | 23% | 49% |
| 4 | 12% | 34% | 36% |
| 6 | 8% | 38% | 29% |
| 8 | 6% | 40% | 25% |

**The human decides about a quarter as often as with independent votes**, on boards of eight. The limit held on each of the 255 boards, as it must, but for large boards it is
far above the real number. It is a quick way to see that a human has little influence, and it cannot show that the human has enough.

**Limits.** The delegates neither know the human's vote nor react to it. All votes count the same: a veto, or a human who is asked first, is a different case. The number says
how often the vote matters, not who is right.

## Rates that were not measured

A safety argument often needs a rate that nobody measured: how often do all layers of a defence fail together? Here each of three layers fails in 20% of the attacks, and any two
fail together in 12%.

```console
python3 scripts/how_many_checks.py rates --rate A=20% --rate B=20% --rate C=20% \
  --rate 'A&B=12%' --rate 'A&C=12%' --rate 'B&C=12%' --ask 'A&B&C'
```

All three fail in at least `4%` and at most `12%` of the attacks. Both ends are possible, so these rates cannot tell more. If the layers were independent it would be 0.8%, and the
rates show that this is wrong.

- **The answer comes with its proof.** Next to each end there is a sum of the measured rates that is never below, or never above, the event in question, in any single case.
- **Events** are written with `&` for and, `|` for or, `!` for not, and brackets. Put them in quotes. At most eight different names.
- **Limits instead of rates:** `--rate A=18%..22%`. Use this for rates from a sample. The answer then holds if all limits do.
- **What to measure next:** add a rate that you could measure, with a guess for its value, and see whether the ends come close enough.
- If no events can have the given rates, the script says so. Then the rates were not measured on the same kind of cases, or there is a mistake.

**Limits.** All rates have to be for the same cases. If all layers were tested on the same attacks and the results were kept, count directly how often all failed.

## Watching a skill

People who work with an AI may lose the skill to work without it. The direct evidence is a test **without** the AI. Such tests come one at a time, and whoever
watches wants to step in as soon as something is wrong. The floor is a pass rate of 70%, and a fall of 20 points should be noticed.

```console
python3 scripts/how_many_checks.py watch --floor 70% --drop 20% --error 5% --file tests.csv
```

The file has one row for each test, in order, with a column `score` between 0 and 1. `--scores 1 0 1` works too.

**A usual test may not be read again and again.** The table is for somebody who is exactly at the floor, and for somebody at 50%. It is counted, not simulated.

| Rule, read after every test | Wrong by test 100 | Wrong by test 300 | Average number of tests at 50% |
|---|---|---|---|
| Usual 5% test | 20.5% | 27.1% | 19 |
| Average below the floor | 1.3% | 2.8% | 52 |
| Bet against the floor | 3.8% | 4.0% | 37 |

- **Each of the two alarms is ever wrong with a chance of at most 5%**, however often it is read and however the skill moves. They say different things. The
  first says that the *average* skill so far was below the floor. The bet is faster and says only that the skill was below the floor at *some* test.
- **No rule can be much faster.** With 5% for both errors, every rule needs at least `30.3` tests on average at 50%. The price grows with one over the square
  of the drop: half the drop takes four times the tests.

**A good record does not show that the skill is still there.** Whatever rule certifies people from their past tests, there is a course of events with the same record
and no skill at the next test (`exists_certified_skill_gone`). A certificate for now needs a limit on how fast the skill can fall. With `--drift 0.5%`, 60 perfect
tests show a skill above `67.7%` at the last test. Each old test costs half the drift, so with fast drift a longer record does not help.

### A test on published results

G. Liu, B. Christian, T. Dumbalska, M. A. Bakker and R. Dubey, *AI Assistance Reduces Persistence and Hurts Independent Performance* (COLM 2026,
[arXiv:2604.04721](https://arxiv.org/abs/2604.04721)) gave people tasks with or without an AI, and then three tasks without it. Their
[results](https://github.com/graliuce/ai_assistance_experiments) (commit `3a59afc9`) can be read one person at a time. One person's score is the share of the three
tasks solved. The floor is the rate of the control group, the drop 10 points and the error 5%. This was fixed before the rule was run, by somebody who had seen some
of the averages in the paper.

| Experiment | Control group | After work with an AI | Bet won, order of the file | Bet won, random orders | False alarms, control group |
|---|---|---|---|---|---|
| 1, fractions, 191 people with an AI | 57.3% | 55.1% | after 95 people | 1% | 2.7% |
| 2, fractions, 348 | 73.4% | 67.0% | after 52 | 100%, typically after 154 | 3.6% |
| 3, reading, 104 | 83.5% | 72.4% | after 63 | 100%, typically after 53 | 1.9% |

- Where the difference is 6 points or more, the bet finds it, and well before all people are tested.
- The alarm about the average goes off in none of the random orders in experiments 1 and 3, and in 32% in experiment 2. It needs up to 600 people for a fall of 10
  points. Use it when the average is what matters.
- In experiment 1 the difference is small. The bet was won in the order of the file, but hardly ever in random orders, so the first people in the file did worse.
- The floor was taken from the control group of the same experiment, which nobody has while watching. And the groups were compared once: this is not a loss in one
  person over months.

**Limits.** The theorems say nothing about whether the test tasks are the ones that matter, or about people who try harder when they are tested. For several skills at
once, add up the errors (`measure_false_skill_alarm_le`).

## What the numbers do not say

- **The rates are inputs.** A catch rate measured on a test says little about an agent that avoids the monitor. Try several values.
- **Misses are taken as independent.** A kind of bad action that people never recognize stays missed, whatever the number.
- **The arithmetic is not checked by Lean.** Lean proves the inequalities. The script solves them with 60 digits and rounds in the safe
  direction, and `tests/test_how_many_checks.py` compares it with exact calculations and with the worked examples of the library.
- Three numbers are not theorems of the atlas, and the output says so: how many actions it takes on average to get enough flags, the
  chance of too few flags, which is a Chernoff bound, and the number of tests after which a bet is won, which is counted.

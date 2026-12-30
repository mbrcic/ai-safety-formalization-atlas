# Keeping control of teams of AI agents

`scripts/keep_control.py` answers ten questions. It needs Python 3.12 and nothing else: no Lean, no packages. A number that follows from a theorem of
the atlas names it, and the others say that there is none. Every answer says what it assumes. The numbers in the examples are made up. For the number of checks that a monitor or a review needs see [How many checks](how-many-checks.md).

| Question | Command | Theorems |
|---|---|---|
| Agents read untrusted input, hold private data or act outside, and write to each other. Can they do harm together? | `powers` | [`Oversight.InheritedPowers`](../../AISafetyAtlas/Oversight/InheritedPowers.lean) |
| Agents check each other, and some of them lie. How many checks find the bad ones? | `who-checks` | [`Oversight.WhoChecksWhom`](../../AISafetyAtlas/Oversight/WhoChecksWhom.lean), [`Oversight.ChecksInTurn`](../../AISafetyAtlas/Oversight/ChecksInTurn.lean) |
| A whole model vendor and a whole cloud can fail together. How many agents does a committee need? | `committee` | [`Oversight.VendorCloud`](../../AISafetyAtlas/Oversight/VendorCloud.lean) |
| An AI reads sources of which a few are poisoned. How many runs make its answer safe? | `sources` | [`Oversight.PoisonedSources`](../../AISafetyAtlas/Oversight/PoisonedSources.lean) |
| One person oversees several agents. Can they keep up, and whom should they look at next? | `looks` | [`Oversight.NextLook`](../../AISafetyAtlas/Oversight/NextLook.lean) |
| A charter is amended by votes. How far can lawful votes lead away from what the voters want? | `amendments` | [`Sovereignty.CharterDrift`](../../AISafetyAtlas/Sovereignty/CharterDrift.lean) |
| Some voters follow an AI model. How many may, before a large vote is only as good as the model? | `followers` | [`Sovereignty.SharedAdviser`](../../AISafetyAtlas/Sovereignty/SharedAdviser.lean) |
| An audit reads logs, and some are missing. How many may be missing? | `logs` | [`Oversight.MissingLogs`](../../AISafetyAtlas/Oversight/MissingLogs.lean) |
| People compare answers two at a time, and somebody chooses the pairs. Which answers can that put first? | `pairs` | [`Goodhart.PairChoice`](../../AISafetyAtlas/Goodhart/PairChoice.lean) |
| A release grows in stages. Which steps keep the number of failures small? | `release` | [`Oversight.ReleaseSteps`](../../AISafetyAtlas/Oversight/ReleaseSteps.lean) |

Rates can be written as `0.01`, `1%` or `1/100`. `--json` prints the same for programs. Put links such as `'mail>desk'` in quotes, or the shell takes `>` for itself. On
Windows, write `python` or `py` for `python3`.

## Powers that agents inherit

One agent reads mail (A), one has the customer data (B), one can post to the web (C). Each has only one of the three dangerous powers.

```console
python3 scripts/keep_control.py powers --agent mail=A --agent desk=B --agent web=C --link 'mail>desk' --link 'desk>web'
```

They can do harm together, and one fix is enough. Say what an agent cannot do without, or the fix may take away its work: `--keep mail=A`. Prices choose between the other fixes: `--price 'C:web=5'`,
or `=no` if one cannot be done. `--chat` is for agents that share one conversation. List all links: also
files, tickets and shared memories, both directions if one agent asks and the other answers, and links that were used earlier. A fix does not clear what an agent has stored before.

With `--strict` an agent that untrusted content reaches is steered by the attacker, who chooses which data it sends on. **Neither form covers a filter that only takes out instructions if plain
data can do harm:** a stranger writes "my order number is 4711", the number passes, and the next agent sends on the private data of order 4711.

**On a real team.** Magentic-One has an agent for the web, one for files, one that writes code and a terminal, which share one conversation:

```console
python3 scripts/keep_control.py powers --agent Web=AC --agent Files=B --agent Terminal=BC --agent Coder --chat --keep Web=A --keep Files=B
```

The answer is that `2` fixes are needed: neither the terminal nor the web agent may act outside. In a [test](../provenance/inherited-powers-on-a-real-team.md) with made-up data a web page got private data out of this team in
`19` of 20 runs. With only the terminal cut off it was again `19` of 20, and with both fixes none.

## Who checks whom

```console
python3 scripts/keep_control.py who-checks --agents 100 --bad 10
```

A plan that is fixed in advance takes `1000` checks, a vote on each agent `2000`, and checks one after the other `109`. If agents of one vendor can be bad together, count
vendors: `--vendors 5 --bad 2`. This is for checkers that make no mistakes, as long as they are good.

## A committee

```console
python3 scripts/keep_control.py committee --vendors 4 --clouds 4
```

`16` agents. With five of each it takes `13`, with six `10`, from seven on `7`, and with three vendors no number is enough: no rule can both always let the sound agents approve
something and never approve two conflicting actions. If it does no harm to wait, let everybody sign. `--agent acme/north --agent …` checks a given committee.

## Poisoned sources

```console
python3 scripts/keep_control.py sources --sources 1000 --poisoned 5 --good 50 --mistakes 5% --read 5%
```

`348` runs. Accept an answer if, whatever 5 sources are left out, more than `89` of the runs that did not read them gave it. No language model was run for this.

## Whom to look at next

```console
python3 scripts/keep_control.py looks --interval 4 8 16 16 --waits 2 3 16 1
```

The next look is for agent 3, and from these waits the half rule keeps every interval. The script follows the rule slot by slot to see this. The theorem is for agents that were all just looked at,
without `--waits`: then the half rule is safe up to 50% of the time. From other waits an agent can slip at a small load too, if two are due at the same time.

## Amendments

```console
python3 scripts/keep_control.py amendments --voters 100 --yes 51
```

After `3` amendments all voters can like the first version better than the present one. If each new version also has to win a vote against the first one, at most 49 can. This
protects the first version only.

## Followers of one model

```console
python3 scripts/keep_control.py followers --right 60% --alone 1000 --follow 400 --model 90%
```

The limit is `1 in 6`. Here more voters follow, and the majority is right in 90% of the cases, like the model, however many people vote. Just above the limit
this is so only for very large votes: with 83 people who judge alone and 17 followers of a model that is right in 60%, the majority is right in 78%.

## Missing logs

```console
python3 scripts/keep_control.py logs --safe 1% --unsafe 5% --missing 1%
```

The logs alone are worthless from `4.04%` missing logs on, and then only a look into the gaps helps. With at most 1% missing, `2646` logs are enough, and at least `33` are needed. The gap between the
two is wide: neither bound is sharp. `--missing` is a limit, and has to be clearly above what an honest lab loses on average: with thousands of logs, one that loses 1% on average is above 1% about half of the time.

## Who chooses the pairs

```console
python3 scripts/keep_control.py pairs --prefer '0>1=60%' --prefer '0>2=60%' --prefer '1>2=80%'
```

Answer 0 beats both others, and the choice of pairs can still put answer 1 first. Up to seven answers are settled exactly. For more, the script lists those that pass a check that is necessary but not enough.

## Release steps

```console
python3 scripts/keep_control.py release --users 1000000 --stages 4
```

Start with `8` users and multiply by `50`. This expects at most 39 failures by the theorem, and about 19 if counted for many failure rates; no plan with four stages has a worst case below 14.
The script looks for the plan with the least proved bound, so another one can be a little better if counted. This is if every failure is reported before the next stage. Set `--report` if not all are, and
`--worst-rate` if tests have shown that failures are rare: then shares of the users can be fine too.
`--plan 10000 100000 500000 1000000` looks at your own plan: the usual 1, 10, 50 and 100 percent cost up to 10,000. This is for failures that can be counted and borne, not for a catastrophe.

## What the answers do not say

- **The inputs are guesses**: how many agents can be bad, how many sources are poisoned, how often a person is right. If they are wrong, nothing shows it. Try several values.
- **"Independent" is the assumption that fails most easily.** Models of different vendors that were trained on the same data can fail together.
- **The arithmetic is not checked by Lean.** `tests/test_keep_control.py` compares the answers with brute force on small cases and with the worked examples of the library.
- Answers that are counted, and are not theorems of the atlas, say so.
- The theorems are about models of agents, votes and logs. That a real system fits the model has to be shown for that system. So far one was tested, for the first question.

# How many checks are enough

`scripts/how_many_checks.py` turns rates into numbers. It needs Python 3.12 and nothing else: no Lean, no packages.
Every number names the theorem it is an instance of, and says what it assumes.

| Question | Command | Theorems |
|---|---|---|
| A monitor flags actions of an agent. How many flags must people check to tell whether it ever acts badly? | `monitor` | [`Knowledge.AimedChecks`](../../AISafetyAtlas/Knowledge/AimedChecks.lean), [`Knowledge.KnownRates`](../../AISafetyAtlas/Knowledge/KnownRates.lean) |
| A metric is optimized harder and harder. How many outputs must be checked before each step up? | `stop` | [`Goodhart.PressurePolicy`](../../AISafetyAtlas/Goodhart/PressurePolicy.lean) |
| An agent is changed again and again. How many checks must each change pass? | `gate` | [`Worlds.Gate`](../../AISafetyAtlas/Worlds/Gate.lean) |

Rates can be written as `0.01`, `1%` or `1/100`. Give `--error` to get the number of checks, or `--checks` to see what a fixed number
of checks gives. `--json` prints the same for programs.

## A monitor

One action in ten thousand is bad. The monitor flags half of the bad actions and one in a hundred of the others. These rates are made up.

```console
python3 scripts/how_many_checks.py monitor --bad 1/10000 --catch 50% --false-alarm 1% --error 5%
```

`603` checks of flagged actions are enough, and at least `600` are needed. It takes about 60,000 actions to get that many flags.

- `--notice 50%`: people recognize only half of the bad actions that they read. The number doubles.
- `--wrong-note 1%`: they also take one normal action in a hundred for a bad one. This is expensive: about 45,000 checks are enough.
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

## What the numbers do not say

- **The rates are inputs.** A catch rate measured on a test says little about an agent that avoids the monitor. Try several values.
- **Misses are taken as independent.** A kind of bad action that people never recognize stays missed, whatever the number.
- **The arithmetic is not checked by Lean.** Lean proves the inequalities. The script solves them with 60 digits and rounds in the safe
  direction, and `tests/test_how_many_checks.py` compares it with exact calculations and with the worked examples of the library.
- Two numbers are not theorems of the atlas, and the output says so: how many actions it takes on average to get enough flags, and the
  chance of too few flags, which is a Chernoff bound.

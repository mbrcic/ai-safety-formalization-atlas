# How long a system runs before its buffer is used up

Row `LAND-AUTONOMY-TIME-001` (`AISafetyAtlas.Control.AutonomyTime`). It is `RELATED` and does not count
toward headline coverage. No novelty is claimed.

## Sources

- C. Azevedo, *Minimal Oversight: Uncertainty-Aware Governance for Delegated AI Systems*,
  arXiv:2606.15563v1, Proposition 3 with equation (17), page 15.
- T. Kötzing and M. S. Krejca, *First-Hitting Times Under Additive Drift*, PPSN XV, 2018, Theorems 5
  and 7 with Examples 6 and 8, pages 8 and 9 of arXiv:1805.09415v1. The published chapter was not
  compared with the preprint.

Both were read from rendered pages.

## The autonomy time

| Axis | Azevedo, Proposition 3 | Here |
|---|---|---|
| time | continuous | steps |
| buffer | Brownian motion with constant drift `-μ` and constant noise | any integrable process; only its average loss among the surviving runs is bounded |
| conclusion | the expected time is `B / μ` | at least `B / δ`, and at most `(B + c) / δ` when no run ends more than `c` below zero |
| early failure | not stated | `measureReal_autonomyTime_le` |

The printed formula has no counterpart as an equality in steps: a run ends at or below the threshold,
not exactly on it, so with average loss exactly `δ` the expected time can exceed `B / δ`. `gaussian` in
`AISafetyAtlas.Examples.Control.AutonomyTime` is the printed model observed in steps, with the printed
value as a lower bound for every variance. The continuous-time statement is not proved here.

In the paper `B` is the operating capacity less the required quality and a complexity charge. The
theorems here take the buffer as given and do not use that decomposition.

## The two bounds on the expected time

| Axis | Kötzing and Krejca, Theorems 5 and 7 | Here |
|---|---|---|
| history | the values `X_0, …, X_t` | any filtration to which the process is adapted; or no history, with averages over the surviving runs |
| conclusion | on `E[T ∣ X_0]` | on the integral over every event known at the start, which is the same as the printed form for the printed history |
| upper bound, lowest value | `X_t ≥ 0` until the end | `X_t ≥ -c` until the end; `c = 0` is print |
| lower bound, size of a step | `E[∣X_{t+1} - X_t∣ ∣ history] ≤ c` | the same |
| integrability | not mentioned | every `X n` is integrable |

The upper bound with `c` also follows from print by adding `c` to the process and stopping it at the
old threshold.

| Printed example | Here |
|---|---|
| Example 6: `X` stays at `1` or drops to `-n + 1`, expected time `n` | `crash_upper` with `b = 1`, `c = n - 1`, `p = 1 / n`: the bound with `c` is exact |
| Example 8: drift `δ`, expected time `2 < 2 / δ` | `jackpot_lt` |

`crash_lower` and `crash_early` show that the lower bound and the bound on an early end are attained.

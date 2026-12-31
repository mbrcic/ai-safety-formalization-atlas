# Bridge review — `Oversight.MissingLogs.invisible_iff`

**Row `LAND-OVERSIGHT-MISSINGLOGS-001` · module `AISafetyAtlas/Oversight/MissingLogs.lean` · `REVIEWED`**

Only bridge on this row.

## Decision

| | |
|---|---|
| Verdict | ☑ `REVIEWED` ☐ `STATEMENT_REVIEWED` ☐ rejected — drop the `BRIDGE` grade |
| Reviewer | Mario Brcic (mbrcic) |
| Date | 2026-12-30 |
| Note | Accepted with the allowed claim and the forbidden list as written below. |

## The statement

```lean
public theorem invisible_iff {p₀ p₁ m : ℝ} (p0 : 0 ≤ p₀) (p01 : p₀ < p₁) (p1 : p₁ ≤ 1) (m0 : 0 ≤ m) (m1 : m ≤ 1) :
    (∃ h₁ h₀, 0 ≤ h₁ ∧ h₁ ≤ 1 ∧ 0 ≤ h₀ ∧ h₀ ≤ 1 ∧ seen p₁ h₁ h₀ = seen p₀ m m) ↔ p₁ - p₀ ≤ m * (1 - p₀)
```

An AI system is used many times. A safe one fails in the share `p₀` of the uses, an unsafe one in the larger share `p₁`. For each use the auditor sees a failure, a success or a gap, and
`seen` gives the chances of the three. A failure is hidden with the chance `h₁`, a success with the chance `h₀`. The honest lab loses every log with the same chance `m`.

So: the unsafe lab can choose what it hides such that all three chances are those of the honest lab, exactly if `m ≥ (p₁ - p₀) / (1 - p₀)`. For 1% against 5% this is 4.04%.
`same_verdict` adds that every rule then gives the same verdict for both, for any number of logs.

## What to check

1. **Gaps are visible.** The auditor knows how many uses there were, and which logs are missing. If uses can be left out without a trace, less is enough to deceive.
2. **Logs that are shown are true,** and say without error if the use was a failure.
3. **The auditor uses nothing else.** No second copy, no look at why logs are missing, no other tests. With such a look the unsafe lab is found out: `gaps_tell` gives the share of failures
   that must be in its gaps.
4. **It is about one honest lab and one unsafe lab.** `m` is what honest labs lose. If they lose less, the limit is not reached, and `rule_works` gives a rule.
5. **Uses are independent and the rates do not change.** With uses that hang together, or an attack that comes once, the numbers do not apply.
6. **`p₁` is chosen by the reader of the audit.** The limit is for the unsafe lab with exactly this rate. A lab that fails more often has to hide more.

## Allowed claim

> An auditor sees which uses of an AI system failed, except for missing logs, and knows nothing about why logs are missing. If honest labs lose the share `m` of their logs at random, a lab whose
> system fails in the share `p₁` can hide logs such that everything the auditor sees has the same chances as for an honest lab with the share `p₀`, exactly if `m` is at least
> `(p₁ - p₀) / (1 - p₀)`. Then more logs of the same kind do not help.

## Forbidden

- **Not** that audits with missing logs are worthless. Below the limit a simple rule works, and above it a look into the gaps helps.
- **Not** that a lab with many missing logs hides something.
- **Not** that an audit below the limit is reliable with few logs. For this see `rule_works` and `needs_many`.
- **Not** for logs that can be changed, or for uses that were never logged and are not known to be missing.
- **Not** a number for a law or a contract. `p₀`, `p₁` and the losses of honest labs have to come from elsewhere, and nothing here measures them.
- **Not** about rare catastrophes. The statement is on rates.

## Misuse tests

| Attempted use | Blocked because |
|---|---|
| "Only 5% of the logs are missing, so the audit is fine." | for 1% against 5% the limit is 4.04% |
| "4% may be missing by theorem." | the limit depends on the two rates, and close to it very many logs are needed |
| "The lab lost 6% of its logs, so it cheats." | honest labs may lose as many |

## Witness

`AISafetyAtlas.Examples.Oversight.MissingLogs`: `five_percent_missing` (1% against 5% cannot be told apart if 5% are missing) and `four_percent_missing` (it can if 4% are missing).

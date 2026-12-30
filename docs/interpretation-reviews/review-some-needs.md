# Bridge review — `Oversight.WhoChecksWhom.some_needs`

**Row `LAND-OVERSIGHT-WHOCHECKS-001` · module `AISafetyAtlas/Oversight/WhoChecksWhom.lean` · `REVIEWED`**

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
public theorem some_needs {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K] {g : V → K}
    (all : Function.Surjective g) {C : Finset (V × V)} {s : ℕ} (s0 : 1 ≤ s)
    (h : Identifies C fun F => #(F.image g) ≤ s) :
    2 * s + 1 ≤ Fintype.card K ∧ (∀ b, s ≤ #(((checkers C b).image g).erase (g b))) ∧ Fintype.card V * s ≤ #C
```

`V` are the agents, `g a` is the vendor of `a`, and `C` is the plan: the pairs `(a, b)` such that `a` checks `b`, all fixed before any report is seen. `Identifies C P` says that no reports
fit two different bad groups with the property `P`. Reports fit a bad group if every checker outside it said the truth. The bad ones may say anything. Here `P` is: the bad agents belong to at
most `s` vendors.

So: if the plan always settles who is bad, there are at least `2 s + 1` vendors, each agent has checkers from at least `s` vendors other than its own, and there are at least `n s` checks.

## What to check

1. **It is a necessary condition.** Checkers from `s` other vendors are enough only with a further condition, that no two vendors check each other (`some_enough`).
2. **"Settles" is for every possible reports.** A plan below the bound fails for some bad group and some reports. It may still work most of the time, and the theorem gives no chance.
3. **It is about a plan that is fixed in advance.** If each check may depend on the reports before it, `n + s - 1` checks are enough (`ChecksInTurn.in_turn`), and an agent need not
   have checkers from `s` vendors.
4. **Any agents of a bad vendor may be bad, also only some.** If a bad vendor is known to be bad with all its agents, and at most one is, far fewer checks are needed (`whole_ring`).
5. **Good checkers never err.** For the bound this is on the safe side: with checkers that err, a plan that always settles the question is harder to get. What such checkers can reach with
   a small chance of error is not covered.
6. **"Vendor" stands for whatever goes bad together.** The model does not say what that is. Agents of two vendors that were trained on the same data may belong together.

## Allowed claim

> Agents check each other by a plan that is fixed in advance, and any agents of up to `s` vendors may be bad and may report anything. If the plan is to settle in every case which agents are
> bad, then agents of at least `2 s + 1` vendors are needed, and each agent must be checked by agents of at least `s` vendors other than its own. More checkers from its own
> vendor do not replace them.

## Forbidden

- **Not** that this is enough.
- **Not** that checks inside a vendor are useless. They cannot replace the ones from outside for this purpose.
- **Not** for checks that are chosen one after the other.
- **Not** for finding out only whether some agent is bad, or for finding most of the bad ones. The bound is for finding exactly the bad ones, always.
- **Not** about people or tools as checkers that are known to be good. Every checker in the model may be bad.
- **Not** that real vendors fail together or apart. This is an input, and nothing here measures it.

## Misuse tests

| Attempted use | Blocked because |
|---|---|
| "Three vendors, so our review is safe." | necessary, not enough; and only for `s = 1` |
| "Two vendors that check each other are worthless." | the theorem speaks of settling every case, not of value |
| "We need `n s` checks for each release." | not if checks may depend on earlier reports |

## Witness

`AISafetyAtlas.Examples.Oversight.WhoChecksWhom.twelve_agents`: twelve agents of three vendors, a plan with twelve checks that settles every case with one bad vendor, and the bound applied
to it. `two_vendors` shows that with two vendors no plan works, also if a bad vendor is bad with all its agents.

# Bridge review — `Oversight.InheritedPowers.inherited_rule`

**Row `LAND-OVERSIGHT-INHERITEDPOWERS-001` · module `AISafetyAtlas/Oversight/InheritedPowers.lean` · `REVIEWED`**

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
public theorem inherited_rule (link : V → V → Prop) (A B C : Finset V) :
    ¬ Harm link A B C ∅ ↔ ∀ c ∈ C, ¬ (Inherits link A c ∧ Inherits link B c)
```

In words. There are agents, and some can send messages to others (`link`). Three groups are given:

- `A`: agents that read untrusted input, such as e-mail from strangers.
- `B`: agents that hold private data.
- `C`: agents that can act outside, such as post on the web.

`Harm` means that untrusted input and private data can both get to the same agent of `C`, directly or through other agents. `∅` means that no protection is in place yet.
`Inherits link A c` means that `c` has the power `A` in the wide sense: `c` is in `A` itself, or it gets messages from an agent that has it. The theorem says that there is no
`Harm` exactly if no agent of `C` has both powers in this wide sense.

An example, the first of the three in `one_power`. A mail agent reads e-mail from strangers. A file agent sees the customer files. A web agent can post on the web. Each has one power, so
each passes the *Rule of Two*. But the first two send notes to the web agent. A stranger's e-mail and the customer data can then meet at the agent that can post.

## What to check

1. **The proof is short.** Once `Harm` and `Inherits` are defined, the theorem is nearly immediate. So the question is if these two definitions are the right ones.
2. **"Can get to" is not "an attack works".** The model says what is possible if messages pass on everything. It gives no chance and no attack.
3. **All links must be on the list.** A forgotten one, such as a shared folder or a ticket, makes the answer "no harm" wrong, and the model does not notice.
   If one agent asks and the other answers, these are two links.
4. **Time is left out, so the list needs every link that was ever used.** Then the model can only warn too often, for example if the web agent has finished before the e-mail arrives. With a list of
   today's links it can miss a danger: the mail agent wrote to the file agent yesterday, and the file agent writes to the web agent today.

## Allowed claim

> Checking AI agents one by one is not enough when they send each other messages.
>
> Count a power for an agent also if it only gets messages from an agent that has it, directly or through others. Untrusted input and private data can meet at an agent that acts outside
> exactly when such an agent has both powers, counted in this way.
>
> This holds if all links between the agents are listed, and if each message may pass on everything that its sender knows.

## Forbidden

- **Not** "a team that breaks this rule can be attacked". The two can meet; that is all.
- **Not** "a team that keeps this rule is safe". Other harm remains, for example an e-mail that makes an agent delete files. That needs no private data.
- **Not** "Meta's *Rule of Two* is wrong". It speaks of one session of one agent.
- **Not** for a team whose links are not all known.
- **Not** about filters between agents. For these see `marks_iff` and `strict_cut`.
- **Not** about any real product. None was examined.

## Misuse tests

| Somebody says | Why it does not follow |
|---|---|
| "Each of our agents passes the Rule of Two, so the team is fine." | the example above, `one_power` |
| "Our diagram has no such path, so no data can leak." | the diagram may lack a link |
| "Our team breaks the rule, so it has been shown to be exploitable." | "can meet" is not "an attack works" |

## Witness

`AISafetyAtlas.Examples.Oversight.InheritedPowers.last_has_both`: a chain of three agents with one power each, in which the last inherits both.

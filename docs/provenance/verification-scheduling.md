# What verification runs where, and why

**What this file is.** A record of how CI verification is scheduled, and of the
reasoning behind it. Every check here could in principle run on every pull
request. Some take seconds; two take between five minutes and half an hour, and
those two are gated. This file gives the trigger for each and the coverage each
gating forgoes, so that a deliberate budget can be told apart from an oversight
and so that revisiting one of these decisions means engaging with a stated
reason.

It is not an inventory of checks.
[`workflow-validation.md`](../agent/policy/workflow-validation.md) covers what to
run before a commit; this covers what CI runs, and when.

## The rule

**A check runs at the frequency of the cause it detects, not at the frequency of
the files it reads.**

A file-extension trigger is the natural first choice, and it misallocates cost.
A check wired to "any `.lean` file changed" runs most often on the pull requests
least able to trigger it, while the event that genuinely produces its failure —
a moved pin, a rebuilt dependency — gets no additional attention. Matching the
trigger to the cause corrects both halves at once.

Two properties follow.

**Throughput.** An ordinary pull request should complete in minutes. The
30-minute budget on the `lean` job is a ceiling rather than a target, and a
single 342-second step consumes a fifth of it.

**Contained risk, rather than no risk.** Gating a check does not prevent the
failure it looks for. What it does is bound the time such a failure can go
unnoticed, and each gating below states that bound explicitly. A gating with no
stated bound would amount to dropping the check, and neither of the two here
does that.

## The ladder

Measured figures, not estimates. Times vary by runner; the ratios do not.

| Check | Cost | Runs on | Cause it detects |
|---|---|---|---|
| `agent_gate.sh` (schema, views, paths, shape suite) | seconds | **everything**, unfiltered | a ledger, view or path that no longer matches the tree |
| `check_elaboration_drift.py --classify` (inside the cheap gate) | ~1 s, no toolchain | **everything** | a substitution class widened or a committed dump edited |
| no-op `lake build` | ~4 s | any Lean-touching change | a broken tree |
| `check_print_axioms.py`, `axiom-audit` | ~40 s | any Lean-touching change | a declaration that stopped being proved |
| elaboration adjudication anchors (`.lean`) | ~4 s | any Lean-touching change | a later toolchain breaking an equality a recorded verdict rests on |
| `report_consumers.py` | ~2 s | any Lean-touching change | a stale reuse report |
| **`check_elaboration_drift.py --dump --pp-against` + `--compare --fatal silent`** | **76 s on the self-hosted runner; 336 s at 3 in parallel on a computer (2678 s as one process, 613 modules)** | **migration, both schedules, release tags, manual** | a declaration whose printed type is unchanged and whose *elaborated* type moved |
| **kernel replay (`kernel_replay.sh`)** | **865 s over 546 modules, 3.8 GB peak, 3 in parallel on a computer** | **nightly cron, release tags, manual** | an environment built by metaprogramming rather than by proving |

The two bold rows are the gated ones. Everything above them is cheap enough that
gating would cost more in reasoning than it saves in runtime.

Runner and budget follow the same split: workflow dispatch, release tags and
both crons get the self-hosted `leanchecker` runner and a 75-minute budget;
everything else gets `ubuntu-latest` and 30 minutes. A **whole** dependency
migration (below) on a push or on a pull request from a branch of this
repository also gets the self-hosted runner and 75 minutes. A pull request from a
fork never does, because its code would run on that machine; it stays hosted and
gets 150 minutes. The `decide` job takes this decision before the Lean job starts,
because a job's runner and budget are fixed before its first step.

**2026-10-19: the drift dump, made parallel without changing its answer.** At
613 modules one process took 2678 s: about 830 s rendering fingerprints (some
types expand to megabytes once their shared subterms are written out) and about
1730 s pretty-printing every type, a printed form `--compare` reads only for a
declaration whose fingerprint moved. The dump now runs in two passes. The first
fingerprints in parallel shards, each importing only its own modules; a
fingerprint renders the stored type, so what else a shard loads cannot change
it, and the rendering memoizes shared subterms. The second loads every module
exactly as the single sweep did and prints only what `--compare` will read
(`--pp-against`); it also supplies module and fingerprint for every
compiler-generated declaration, because a constant Lean creates on demand (a
`congr_simp` lemma) can sit in several modules and only the full environment
says which copy a single sweep reports. The dump stops if the shards and the
full environment disagree on a hand-written declaration or on the set of
declarations. Measured against the single-process output at 613 modules: every
fingerprint, kind, module and generated flag identical, every printed form it
writes identical, and `--compare` output identical. A baseline is still written
without `--pp-against`, and `--compare` refuses a `--pp-against` dump as its
old side. A scoped dump keeps the single sweep.

**2026-10-07 to 2026-10-12: every scheduled run timed out.** #72 took the tree
from 389 to 612 modules. The nightly run was killed at its 75-minute limit with
375 of 546 modules replayed after 58 minutes, and the weekly cron, then hosted
with 30 minutes, never finished the whole-environment drift dump. The cause of
the first was not the kernel: `leanchecker M` replays every module whose name
has M as a prefix, in one process, so the per-module loop replayed each parent
module's subtree a second time -- 918 module-replays for 612 modules, and the
~18 GB peak came from parents with fifty-odd children. The replay is now
`scripts/kernel_replay.lean`, the toolchain's own `replayFromImports` applied to
exactly one module, run in parallel; the weekly cron moved to the self-hosted
runner. Effectiveness is pinned by `tests/test_kernel_replay.py`: a theorem of
`False` added with the kernel switched off is rejected (and `#print axioms`
reports it as axiom-free), and the copied function must match the installed
toolchain's byte for byte.

## The decision this file was written for

### `check_elaboration_drift` — dump and compare

| | |
|---|---|
| **Initial** | `if: steps.filter.outputs.run_lean == 'true'` — every pull request that touched a `.lean` file, a `lakefile`, a manifest, or one of several scripts. |
| **Final** | Toolchain migrations, both schedules, release tags, and `workflow_dispatch`. Migration is decided from the diff: `lean-toolchain` or a baseline dump moved, an existing package's `rev` in `lake-manifest.json` changed, or Lean options in `lakefile.toml` changed. Adding a new dependency is not a migration (2026-10-02: adding Causalean ran the step past the 30-minute pull-request budget). Since 2026-10-06 a migration is **whole** or **scoped** (`scripts/dependency_reach.py`): the toolchain, a baseline dump, Lean options, Mathlib, or a package that arrives through another one (`inherited` in the manifest) make it whole, and the whole environment is elaborated on the self-hosted runner; a moved package this repository requires directly (PFR and Foundation; Causalean until it was vendored on 2026-12-31) makes it scoped, and only the modules whose imports reach that package are elaborated and compared. Repinning Causalean (#73) is what forced this: the whole-environment dump ran past the 30-minute budget on a hosted runner for a package that about a dozen modules import. |
| **Reason** | The check was **built for a migration**. It exists because on a toolchain bump the dangerous change is the one where the source does not move — an upstream rename behind an alias, a different instance chosen, a definition made reducible — and every other check here reads source. Its cost matches that origin: it elaborates the whole environment, about six minutes on the self-hosted runner against an already-built tree, slower on a two-core hosted runner. That made it the largest single step on an ordinary pull request, and it was triggered by a file extension rather than by the event it was built for. |
| **Check** | `python3 -c "import yaml; yaml.safe_load(open('.github/workflows/ci.yml'))"` parses; the step's `if:` names `run_migration`, `schedule`, `workflow_dispatch` and `refs/tags/v`; `python3 scripts/dependency_reach.py decide BASE HEAD` prints the kind, and `tests/test_dependency_reach.py` holds its rules. |

**Why a scoped move may skip most of the environment.** A module's elaboration
depends on the toolchain, the Lean options and its own import closure, and on
nothing else. A package that no import chain of a module reaches cannot change
what that module's statements mean. The reach is computed after `lake` fetches
the packages: a fetched package whose own manifest lists the moved one carries
the move too, and if Mathlib is among the carriers the move is treated as whole.
Import lines are read with a pattern that over-approximates (an `import` line in
a docstring counts), so the error it can make keeps a module in scope rather than
dropping one. Mathlib and the packages that arrive through it stay whole on
purpose: nearly every module imports Mathlib, so scoping would save nothing.

**Why Lean options in `lakefile.toml` count on their own account.** The
manifest records resolved revisions, so a `rev` change reaches it. `leanOptions`
— `autoImplicit`, `pp.*`, `maxHeartbeats` — do not: they change elaboration with
no manifest movement at all. A pattern that trusted the manifest alone would
gate out the one edit in that file most likely to move an elaborated type.

**What the change forgoes.** Silent drift arises predominantly from the
environment moving beneath unchanged source, and every cause of that kind
remains gated. An ordinary pull request can nonetheless produce it: adding a
typeclass instance alters resolution for declarations nobody edited, as can a
new attribute, a notation, or a change to a definition's implicit arguments. In
each case the printed type is unchanged while the elaborated type is not.

Those cases now surface on the nightly run rather than blocking the pull request
that introduced them, which puts **the detection window at one day**. No such
case has been observed here, and 342 s on every Lean-touching pull request is a
certain cost weighed against an uncertain one.

**What would overturn this.** If the nightly run begins reporting silent changes
traceable to a pull request, rather than to a toolchain or dependency movement,
the balance assumed here does not hold and the step should return to running on
every Lean pull request. That is the observation worth watching, and the one
that should settle the question.

### `leanchecker` — the same decision, taken earlier

Gated to the nightly cron, release tags and manual runs since before this file
existed, for the same reason and with the same shape of window. Its own comment
carries the argument that release tags alone would leave it effectively unrun,
which is why the nightly cron is what keeps it honest. The elaboration-drift
gating above deliberately mirrors it, with `run_migration` added because that is
the event the drift check answers to and the kernel replay does not.

## Applying this to a future check

Two gated checks, two stated windows, one rule.

**Adding an expensive check.** Identify the cause it detects and gate on that.
If no cause can be named more precisely than "the tree changed", the check is
either cheap enough for the standard gate or does not belong in CI at all.

**Removing a gating.** State which window closes as a result, and what the check
costs on every pull request. Both numbers belong in the change that makes it, so
that the next reader can weigh the same trade this file weighed.

## What the axiom audit can and cannot tell you

`check_print_axioms.py` reports that every audited declaration rests only on
`{propext, Classical.choice, Quot.sound}`. That is a real and useful fact: no
declaration in the tree rests on a custom axiom, and none is `sorry`-backed.

It is **not** a measure of how a theorem was proved, and it must not be read as
one. `#print axioms` traverses a declaration's *type as well as its value*, so a
declaration whose statement mentions a classically-built object reports that
object's axioms whatever its proof does.

Measured, 2026-09-07: a **freshly written, entirely pure** definition placed in
the `AISafetyAtlas.Oversight.JointObservation` namespace reports
`[propext, Classical.choice, Quot.sound]`. The dependency traces to
`CandidateObservation.observe`, which reads a `Finset` coalition, and `Finset` is
built as a `Quotient` of `List`. Every declaration in that cluster therefore
reports choice through its own statement, and no proof route can remove it.

Three consequences, in decreasing obviousness.

1. **A dirty axiom line is not evidence of a classical proof.** It may be
   entirely a fact about the statement's import closure. Anywhere a statement
   mentions `Finset`, `Real`, a quotient or a `Classical.dec`-derived instance,
   the audit is reporting the vocabulary rather than the argument.
2. **A clean axiom line is not evidence of a checked proof** either — the
   converse limitation, already recorded elsewhere in this repository and the one
   `scripts/kernel_replay.sh` exists to close. An environment built by
   metaprogramming reports whatever axioms it likes; `leanchecker` replays the
   declarations through the kernel instead of asking them.
3. **Constructivity claims need a different instrument.** A module wanting to say
   "this proof is choice-free" cannot show it with `#print axioms` unless the
   statement is choice-free too. Where the atlas makes such a claim it must name
   the mechanism, not cite the audit; where it cannot, it should say so. The
   worked instance is in
   `AISafetyAtlas/Oversight/JointObservation/Coverage.lean`, whose docstring
   declines the constructivity claim for exactly this reason.

The audit's headline count is therefore a statement about *absence of custom
axioms across a named set*, and `check_audit_coverage.py` is what bounds that
set — 5545 public declarations reachable from the environment against 4441 in the
regex audit's stated scope, with 11 documented exclusions. Neither number grades
a proof.


<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/aisfa-logo-dark.svg">
    <img src="docs/assets/aisfa-logo.svg" alt="AISFA: AI Safety Formalization Atlas. Two quotation corners above a solid gold square, the end-of-proof mark." width="310">
  </picture>
</p>

# AI Safety Formalization Atlas

[![CI](https://github.com/mbrcic/ai-safety-formalization-atlas/actions/workflows/ci.yml/badge.svg)](https://github.com/mbrcic/ai-safety-formalization-atlas/actions/workflows/ci.yml)
[![Open in GitHub Codespaces](https://github.com/codespaces/badge.svg)](https://codespaces.new/mbrcic/ai-safety-formalization-atlas?quickstart=1)
[![Software DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.21483033.svg)](https://doi.org/10.5281/zenodo.21483033)
[![Whitepaper DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23088951.svg)](https://doi.org/10.5281/zenodo.23088951)

**Machine-checked mathematical infrastructure for AI safety.**

AISFA is an open Lean 4 library for formalizing, reproducing, auditing and
extending mathematical results relevant to AI safety: shared definitions,
theorems, counterexamples, open conjectures, and reviewed bridges from the
mathematics to AI systems.

- **Whitepaper:** [*The AI Safety Formalization Atlas: a machine-checked memory
  for AI safety mathematics*](https://doi.org/10.5281/zenodo.23088951) (preprint,
  2026; DOI for all versions)
- **Software:** [DOI for all versions](https://doi.org/10.5281/zenodo.21483033);
  latest release v0.10.1
- **Start:** [Open in Codespaces](https://codespaces.new/mbrcic/ai-safety-formalization-atlas?quickstart=1)
  — the toolchain provisions itself and one example compiles in minutes — then
  pick a [first task](docs/guide/contributor-tasks.md#open-now). Prefer local?
  `scripts/setup.sh --pointer` (docs only, no Lean) or `scripts/setup.sh --quick`
  (one example). Full detail: [Get started](#get-started).

## At a glance

<!-- BEGIN GENERATED REGISTRY SCOPE -->
| Metric | Current |
|---|---:|
| Declarations recorded in the registry | **965** |
| Results stating a source claim | **49** |
| Results recording a formalization only | **215** (206 on root import) |
| AI-system bridges (`BRIDGE` declarations) | **40**: 33 interpretation-reviewed, 7 statement-reviewed only |
| Source-claim rows with a reviewed AI interpretation | **3** (+1 statement-reviewed only) |
| Open conjectures | **3** |
| Claim results with statement-match | **17** |
| Claim results with `RELATED`-only formalization | **9** |

`EXACT`/`EQUIVALENT` = conservative citation grade (completely
formalization-covered source statements). `RELATED` = value-based scoped
formalization, with documented deltas; it does **not by itself** mean
unfinished, but postponed until justified (paper residuals stay in
provenance). The two grade rows count **claim results**, not
formalization records: one result may carry several, and an artifact
row's own grade is never in these numbers. Detail:
[formalization status](docs/status/formalization-status.md);
[by mathematical area](docs/status/by-area.md);
per-source reports under [`docs/status/sources/`](docs/status/sources/).
<!-- END GENERATED REGISTRY SCOPE -->

Statement coverage of the 41 graded sources is **483 `Yes` / 7 `Partial` / 304
`No` / 56 `Beyond`**, graded against the printed text under
[SPEC v6](docs/guide/scope-grading.md) in
[`source-coverage-audit.md`](docs/provenance/source-coverage-audit.md). Builds
are reproducible against pinned Lean and Mathlib, and CI checks the axioms of
every headline declaration. What the atlas does **not** have is counted too:
[Library status](#library-status).

## Why AISFA

AI-safety mathematics lives in papers, prose, scattered proofs and incompatible
formalisms, so every citation rebuilds the model and words it a little
differently. AISFA turns claims into reusable, machine-checked objects with
explicit assumptions, provenance and interpretation boundaries.

It keeps three questions apart, because they fail independently:

1. **Is the proof valid?** The Lean kernel decides this.
2. **Is the formal statement the claim in the source?** Graded per statement,
   by hand, in the coverage audit.
3. **Does the result say anything about a real AI system?** Only through a
   separately reviewed bridge, and a kernel-checked proof does not by itself
   establish it.

## Explore

| If you want to | Go to |
|---|---|
| read the idea | [Whitepaper](https://doi.org/10.5281/zenodo.23088951) |
| inspect the evidence | [Formalization status](docs/status/formalization-status.md), [source coverage audit](docs/provenance/source-coverage-audit.md) |
| browse results | [Landscape index](docs/status/landscape-index.md), [by mathematical area](docs/status/by-area.md) |
| work on an open problem | [Conjectures](docs/guide/conjectures.md), [open work](docs/guide/open-work.md) |
| see how grading works | [Methodology](docs/guide/methodology.md) |
| use the library | [Get started](#get-started), [depending on the Atlas](#depending-on-the-atlas-from-your-own-project) |
| contribute | [First tasks](docs/guide/contributor-tasks.md#open-now), [contributing](#contributing) |
| see where it is going | [Roadmap](ROADMAP.md) |

## The longer argument

**The situation.** AI systems are gaining capability faster than anyone is
gaining understanding of them, and they are being deployed on the near side of
that gap. Decisions about what is safe to build and release are being made now.

**Why mathematics.** Most of the evidence behind those decisions is empirical —
evaluations, red-teaming, incident review. That evidence is one-sided by
construction: testing can show that a system fails, never that it cannot. As
capability grows the space of behaviors grows with it, so the fraction any test
suite covers shrinks. A proof is the only form of evidence that speaks about
every case. Its assumptions can still stop matching the system, which is why
nothing here is read as a claim about a real system without a separate reviewed
step.

**Why now.** The same systems that make this urgent are what make it tractable.
Autoformalization has turned mechanization from a specialist craft into ordinary
work: models draft the Lean, and a kernel that does not care who wrote it decides
whether the proof holds. Trust never routes through the model. What this
accelerates is implementation, not discovery — stating the right property, and
reviewing whether it matches the system, still move at human speed. AI is the
subject, the instrument, and the deadline at once.

What the kernel settles is whether a proof is valid. Whether it is the right
statement stays a human question — and that is the bottleneck. Stating a safety
property exactly enough to be checkable is the hard part, and it does not require
knowing what a proof assistant is.

**Bring a question.** Alignment, control, oversight, interpretability,
robustness—if you can make a safety property precise, this is where you turn it
into something machine-checked. Impossibility and possibility both count (e.g.
DeepMind debate reproduced as
[`LAND-DEBATE-001`](docs/provenance/debate-reproduction.md); continuous free
lunches BY-022 [open](docs/guide/contributor-tasks.md#open-now)).

**If the question is causal identifiability**, the `AISafetyAtlas.Causal.*` modules carry
finite categorical Bayesian networks over an ordered field, interventions and
regret, Everitt's structural models and influence diagrams, and the objects the
MAIS-A2 agenda phrases its query problems over — a semialgebraic class, the
`K(G)` parameter chart, and a rational-weight query layer. Two behaviourally
identical models with different graphs are exhibited, not assumed.

**If the question is whether an explanation of a network is right**, `AISafetyAtlas.Causal.Abstraction` has
the theory of causal abstraction of Geiger and others: when every intervention on a detailed model has the
effect that the simple model says. `Causal.AnyAlgorithm` proves the limit found by Sutter and others: if the
change of coordinates may be any one-to-one map, then, under mild conditions, every algorithm with the right
outputs passes the usual test. `Causal.ConstructiveMap` and `Causal.AnyGraph` carry Theorems 1 to 3 of Fan and
Zhang, on concepts that share neurons and on causal links that are only in the description.

**If the question is what a random computation does on average, without running it on samples**, the
`AISafetyAtlas.Learning.*` modules follow seven texts of the Alignment Research Center: products of random
functions, random formulas, halfspaces, permanents, arithmetic circuits, cumulants, and how to merge
arguments. `Learning.StepwiseSimplification` goes further than its source: without any symmetry, the error of
simplifying a long computation step by step does not grow with the number of steps.

**If the question is hidden backdoors or proxy rewards**, `AISafetyAtlas.Oversight.BackdoorDetection`,
`Oversight.TreeBackdoors` and `Oversight.ReusedKey` say when a detector can find a backdoor and what an attacker
learns when its secret is used again. `AISafetyAtlas.Goodhart.FiniteHackability` says, for a finite set of
policies, when a reward has a partner that it cannot be hacked against.

**If you want an open question instead of a theorem**,
[`conjectures.yaml`](conjectures.yaml) tracks precise statements — mostly
causal-identifiability questions from
[MAIS](https://github.com/lionellevine/MAIS)'s open-problems agenda, together
with three singular-learning problems from its A6 and A7 agendas, plus one
question from an information-theory survey. Every conjecture entry names a closed, compiling `Prop`, and the ledger also holds determine-problem specifications and printed problems with no Lean object at all;
defining one asserts nothing about its truth, and the rows that are settled
say so and name the proof. Worked models establish that the hypotheses can be met
where a row says so, and the rows whose antecedents still have no witness
disclose it — the MAIS-O26 row needs a solution to MAIS-O24, and no such
solution is exhibited in this tree, so that statement may hold vacuously. See
[conjectures](docs/guide/conjectures.md).

**Solutions other people submitted to those problems** are transcribed and
checked here too, and what checking them found is a generated table:
[MAIS submitted solutions](docs/status/mais-solutions.md). It separates two
facts a reader will otherwise merge — whether the mathematics checks, and which
artifact the ledger row is graded against — because a submission can be fully
proved and still be graded against the printed problem rather than against
itself. Checking someone's mathematics is not peer review and not co-authorship,
and no row says a submission is accepted upstream.

**If the question is singular learning**, the `AISafetyAtlas.SingularLearning.*`
modules carry the local-pair machinery for the two-layer linear network
`x ↦ BAx` against the square loss: the local invariant in the volume form
`vol{|L(w') − L(w)| < ε} ≍ ε^λ (log 1/ε)^(m−1)` that MAIS-A7 gives beside its
zeta-function definition, together with
the elimination chart, the orbit reduction and the chamber calculus that the
reduced-rank fibre needs. It is an off-root facade, so `import
AISafetyAtlas.SingularLearning` is explicit rather than carried by the root.
Three MAIS problems sit on top of it, and two are answered with nothing assumed:
**MAIS-O7 is false** — `isO7Counterexample` refutes the opposing-staircases
conjecture at every positive scalar target — and **MAIS-O77 is solved**, at the
volume-order definition it prints: the table of local pairs on the fibre, its minimal
stratum, and the pair `(1,1)` at every point of every nonterminal critical set. Both
answers were submitted by others; the machine-check is ours. The zeta-pole form is
proved only under one assumption, `A7-ZETA-BRIDGE`. The Morse lemma this
rests on is not ours: eight modules of the Tau Ceti development are vendored
under [`vendor/TauCeti/`](vendor/TauCeti/PROVENANCE.md), Apache-2.0 and pinned.

**Building material from elsewhere.** [`vendor/FormalPapers/`](vendor/FormalPapers/PROVENANCE.md)
carries expected utility, Aumann agreement, hypothesis testing, Bayesian persuasion, runtime
monitorability, linear programming duality, channel capacity, and five papers: *Settling the Reward
Hypothesis*, bounds on what one can gain from a misaligned adviser, weak-to-strong generalization,
what a monitor gains from a model's reasoning, and oversight on a review budget. Where a printed statement is false, the
counterexample is in Lean. Most of it is from Google DeepMind's formal-papers. It is ungraded.
Three Atlas modules rest on it: the Wishart eigenvalue law in `AISafetyAtlas.SingularLearning.EigenvalueLawProof`,
`AISafetyAtlas.InformationTheory.ValueOfInformation` and `AISafetyAtlas.Control.AdaptiveQuestions`.
[`vendor/Cslib/`](vendor/Cslib/PROVENANCE.md) carries the VC dimension, one predictor and a way to count steps from CSLib and
cslib-frontier; `AISafetyAtlas.Oversight.BackdoorDetection`, `Oversight.TreeBackdoors` and three `Learning` modules rest on it.
[`vendor/ELU/`](vendor/ELU/PROVENANCE.md) carries six files of D. Ritzwoller's Econometrics Lean Utilities, for Isserlis' theorem in
`AISafetyAtlas.Learning.Isserlis` and for `Learning.CumulantPropagation`.
[`vendor/Causalean/`](vendor/Causalean/PROVENANCE.md) carries five files of J. Tan's Causalean, unchanged: finite DAGs, the
Bayes-Ball search, d-separation and Ville's inequality, for `AISafetyAtlas.Causal.DSep` and `AISafetyAtlas.Knowledge.LiveChecks`.
[`vendor/shims.json`](vendor/shims.json) records what Mathlib would have to gain to replace each copied file, and CI looks it
up in the pinned Mathlib.
[`vendor/OpenSourceGameTheory/`](vendor/OpenSourceGameTheory/PROVENANCE.md) is adopted from the repository
[`ColombanD/open-source-game-theory`](https://github.com/ColombanD/open-source-game-theory) of C. Duclaux, R. Formenti, P. Cobben,
T. J. Zhang, B. Schölkopf and Z. Jin: Löb's theorem for proofs of bounded length, and programs that cooperate after reading each
other's source. The proofs are theirs. Their repository names no license.

**Some results in that layer are conditional, and the atlas says which.**
The clauses of MAIS-O70 ask for exact asymptotics, and are proved over a
proposition this tree states and does **not** prove: that exact local pairs exist.
Their two-sided form is proved outright. A theorem `frontier → X` reads exactly as strong whether the
frontier is true or false, and neither a green build nor a clean axiom audit
tells the two apart, so each assumption is named, frozen, given unconditional
stress artifacts, and recorded with who it is owed to and what discharging it
would cost. One is owed to the *candidate solution*, which cites it rather than
deriving it; two are owed to the printed source. The table is
[the MAIS source report](docs/status/sources/mais-2026.md), and
`scripts/check_frontier_evidence.py` prints the whole debt on every run.
Passing that check is not evidence a frontier is true.

**If the question is control**, `AISafetyAtlas.Control` carries Ashby's variety
bounds and Touchette–Lloyd's information limits at their printed quantifiers: a
regulator cannot hold an outcome steadier than its own repertoire allows, and
feedback improves on open loop by at most the information the sensor actually
supplied. **If it is the reach of a no-free-lunch argument**,
`AISafetyAtlas.Learning.Sharp` proves the characterization in both directions —
performance is algorithm-independent *exactly* on priors closed under relabelling
the search space — together with the count saying almost no prior is one. Several
of the survey's control rows are still empty; see
[open work](docs/guide/open-work.md). Reading these across domains:
[symmetry and impossibility](docs/guide/symmetry-and-impossibility.md).

## Who this is for

- **Lean formalizers and AI-safety theory researchers** (and proof agents)
  developing, reproducing, or auditing formal claims.
- **Formal-methods and safety engineers** using cores as reference
  specifications or to pressure-test assumptions in a larger assurance
  argument.
- **Contributors** willing to make a claim precise, including with help from
  formal-methods collaborators or agents.

A theorem is **not** a system safety case. Applying it to a real system needs a
scoped reviewed bridge where relevant, implementation evidence, and the rest of
the assurance argument. Bridge review validates a scoped interpretation; it does
not by itself prove operational safety.

## Library status

**Primary goal:** develop, reproduce, and machine-check formal AI-safety results
(including using shared foundations to discover new ones), for AI safety and
related computable governance/ethics. **Also:** keep cores usable as reference
specifications downstream. **Not a goal:** growing counts, or growing a product
monorepo in-tree. Reusable structure and honest grading over volume.

The counts are under [At a glance](#at-a-glance).

**What the atlas does not have, stated here rather than left to be found.** The
table above counts registry rows, not the tree: the working tree pins far more
public names than it records results. Three ratios a reader is entitled to
before reading further:

- **Statement coverage of the graded sources: 483 `Yes` / 7 `Partial` / 304
  `No` / 56 `Beyond`,** across 41 sources. A `No` is a printed statement the
  atlas does not have. The per-statement grading is
  [`source-coverage-audit.md`](docs/provenance/source-coverage-audit.md).
- **Scope debt: 9 cells**, seven `Mixed`, one `None` and one `Refuted`. Each
  is owed a closure, a regrade, an unclosability proof or a cost, and each
  declares one; 2 more record a closure. The standing rule is
  scope ≥ print, so each cell is a defect until discharged.
  `scripts/check_coverage_audit.py` computes both figures.
- **Witness debt: 3 theorems of 5,007 are ungrounded and 31 reach no worked
  application** under `AISafetyAtlas/Examples/`. The second is the number that
  says how much of the library the build actually exercises; the first also
  counts a registry citation, and a citation is not built. Two of the three are
  leaves, and both **cannot be witnessed at all**: their antecedent is a type the
  tree proves empty. They are recorded in `docs/status/witness-vacuity.json` with
  the emptiness proof named, stay inside both counts, and leave the work queue.

None of these is an argument against the results that are here. They are the
numbers that make the results legible, and they are generated rather than
asserted.

Published units must rebuild under documented commands and the axiom policy
([Validation](#validation)).

## Depending on the Atlas from your own project

Add it to your `lakefile.toml`. There is no Reservoir entry, so require it by git:

```toml
[[require]]
name = "ai-safety-formalization-atlas"
git = "https://github.com/mbrcic/ai-safety-formalization-atlas.git"
rev = "v0.10.1"
```

`v0.10.1` is the published release and is what that stanza gets you. **The module
list below describes the working tree, which is ahead of it** — anything added
since the tag is not in `v0.10.1`, so check the tag's own module list before
depending on a name you read here.

Then `import AISafetyAtlas.Knowledge` (or whichever module below) and instantiate
the statements at your own types — they are unbundled maps, not an atlas-specific
agent structure, so your `State` does not have to be one of ours.

Three things worth knowing before you do:

- **Your toolchain has to match, exactly.** Lean `v4.33.0`, Mathlib at the
  `v4.33.0` tag, and Foundation and PFR pinned by commit — PFR is a research
  development whose API is not stable across revisions, which is why it is pinned
  that way. If your project already sits on a different Mathlib, this is not a
  drop-in.
- **You inherit every dependency**, Mathlib, Foundation and PFR, because Lake
  resolves requirements per package rather than per import. Splitting the counting
  half of Ashby's law out of the PFR-importing module (`Control.VarietyCounting`)
  means less has to be *elaborated*, not less fetched.
- **`warningAsError` is this package's option and does not reach yours** —
  verified, not assumed.

## Domain imports

Prefer a facade over the full root import when starting a proof. Some parents
re-export their domain (`Wireheading`, `Compositional`, `Control`,
`Oversight.JointObservation`); the kernels do not, so `Knowledge` and
`Preference` specializations are imported one by one, and `Verification`
supplies its mathematical base without the `AgentBehavior` and `Robot` bridges.
`Inference` re-exports its own subtree, so one import carries the whole Wolpert
development; `Knowledge.Devices` is the transport between the two and imports
both. `InformationTheory` deliberately has **no** parent — each module is one
result and none is built on the others, so there is no surface for a facade to
aggregate. **`Causal` has no parent either, for a stronger reason**: the domain
holds two different objects, and an aggregating import would force a consumer of
one to take the other. `Causal.Model` is a causal Bayesian network — a graph with
conditional probability tables. `Causal.StructuralModel` is Everitt's structural
causal model, influence diagram and SCIM, where the randomness sits in exogenous
variables and the endogenous variables are related deterministically. Neither is
a special case of the other as rendered here. `Causal.Abstraction` and the modules
around it have a third: deterministic models that may have loops, and so no
solution or several. Import contracts per module:
[`AISafetyAtlas.lean`](AISafetyAtlas.lean).

**Two senses of "control" live in this tree.** `Inference` has Wolpert's, which
is a device controlling another device; `Control` has Ashby's and
Touchette–Lloyd's, which is a regulator against a disturbance. No theorem
identifies them.

```lean
import AISafetyAtlas.Control       -- Ashby variety bounds + Touchette–Lloyd limits (facade)
import AISafetyAtlas.Control.RequisiteVariety -- or one module at a time
import AISafetyAtlas.InformationTheory.Fano   -- peers, no facade: import the one needed
import AISafetyAtlas.InformationTheory.DataProcessing
import AISafetyAtlas.InformationTheory.ChannelCapacity
import AISafetyAtlas.Combinatorics.PermInvariance -- relabelling-invariance machinery
import AISafetyAtlas.SingularLearning         -- local pairs for the two-layer linear network (off-root facade)
import AISafetyAtlas.Learning      -- finite NFL cores
import AISafetyAtlas.Learning.Sharp -- the permutation-closed characterization, both directions
import AISafetyAtlas.Learning.StepwiseSimplification -- estimates without sampling: one of many modules, no facade
import AISafetyAtlas.Learning.HeuristicArguments -- merging arguments, and what goes wrong
import AISafetyAtlas.Causal.Abstraction   -- when a simple model of a network is right
import AISafetyAtlas.Causal.AnyAlgorithm  -- with free maps, every algorithm explains every network
import AISafetyAtlas.Goodhart.FiniteHackability -- reward hacking on finite sets of policies
import AISafetyAtlas.Oversight.BackdoorDetection -- when a hidden backdoor can be detected
import AISafetyAtlas.Preference    -- planner/reward unidentifiability (kernel)
import AISafetyAtlas.Preference.Override -- overriding human reward functions
import AISafetyAtlas.Preference.Regret   -- half-maximal regret not ruled out
import AISafetyAtlas.Wireheading   -- reward channels, self-modification
import AISafetyAtlas.Compositional -- rectangles, hyperproperties, networks
import AISafetyAtlas.Oversight.JointObservation -- coalition evidence, coverage, collision
import AISafetyAtlas.Knowledge     -- exact knowability, decoders, indistinguishability (kernel)
import AISafetyAtlas.Knowledge.Embedded -- restriction, meshing, self-measurement limits
import AISafetyAtlas.Knowledge.Embedded.Composition -- complement ⇒ proper inclusion; positive boundary
import AISafetyAtlas.Knowledge.Embedded.Finite -- finite cardinality gap ⇒ proper inclusion
import AISafetyAtlas.Knowledge.Temporal -- time-indexed knowability, collisions, delay
import AISafetyAtlas.Knowledge.Ambiguity -- finite fibre ambiguity, counting obstruction
import AISafetyAtlas.Knowledge.SelfReference -- model as part of the state it models
import AISafetyAtlas.Knowledge.Accumulation -- window ambiguity bounds over time
import AISafetyAtlas.Knowledge.Devices -- transports between the kernel and inference devices
import AISafetyAtlas.Knowledge.Check -- executable checkers, each with an agreement theorem
import AISafetyAtlas.Inference     -- Wolpert devices: weak/strong inference, control, physical knowledge
import AISafetyAtlas.SelfAwareness -- process composition and complete-awareness limits
import AISafetyAtlas.Oversight.Debate -- doubly-efficient debate (vendored; NOT on the root import)
```

Cross-surface consumer pattern (compositional boundary + nonzero regret +
preference certificate): `AISafetyAtlas.Examples.WorkbenchConsumers`. Primary
names live in each facade docstring; root `import AISafetyAtlas` remains
available.

`Oversight.Debate` is the one facade root `import AISafetyAtlas` does **not**
bring in: it wraps a vendored development that declares its names in the root
namespace, so it is imported on its own and audited separately. Its module
docstring gives the reason.

## Epistemic scope

A machine-checked proof establishes its encoded mathematical statement. It does
not by itself establish that the statement fully captures an informal AI-safety
claim. Math results and AI-system bridges are separate layers; bridges need
human review.

**Citation grades stay conservative:** do not raise `EXACT`/`EQUIVALENT` by
weakening fidelity. `RELATED` is a useful core with an explicit scope delta; it
does not by itself mean unfinished, and residual paper gaps remain documented.
A bridge may be `REVIEWED` while the formalization stays `RELATED` (e.g. robot).
See the [`v0.10 release non-claims`](docs/releases/v0.10.md#critical-non-claims) and
[`docs/guide/methodology.md`](docs/guide/methodology.md).

## Repository contents

- [`registry.yaml`](registry.yaml) records every result: claim rows carrying
  source provenance, and artifact rows for formalizations and public Lean
  surface the library develops or reproduces on its own account.
- [`AISafetyAtlas/`](AISafetyAtlas/) contains attributed Lean integrations.
- [`Main.lean`](Main.lean) is `atlas-check`: it reads a finite model as JSON and
  prints the verdict together with the declaration that certifies it, so a
  question about a particular model can be answered without writing Lean. Every
  checker behind it is paired with a theorem saying it agrees with the `Prop`.
  See the [guide](docs/guide/atlas-check.md) — including what the output is
  *not*, which is a proof term the kernel has checked for that instance.
- [`scripts/how_many_checks.py`](scripts/how_many_checks.py) turns the rates of a
  monitor or a review into the number of checks that is enough, and names the
  theorem behind each number. See the [guide](docs/guide/how-many-checks.md).
- [`scripts/keep_control.py`](scripts/keep_control.py) answers ten questions about
  teams of agents, votes, logs and releases, with the theorem where there is one. See the
  [guide](docs/guide/keeping-control.md).
- [`CONTRIBUTING.md`](CONTRIBUTING.md) explains how to propose and verify changes.
- [`ROADMAP.md`](ROADMAP.md) presents the public strategy and contributor entry points.
- [`STATE.md`](STATE.md) reports the current phase, blockers, and next tasks.
- [`conjectures.yaml`](conjectures.yaml) records source-faithful conjecture
  statements that compile in Lean without a proof, together with settled rows;
  an open row asserts nothing, and a settled one names its proof.
- [`tasks.yaml`](tasks.yaml) is the maintained task board;
  [`docs/guide/contributor-tasks.md`](docs/guide/contributor-tasks.md) is
  generated from it.
- [`docs/`](docs/README.md) is split by role — start with the [documentation map](docs/README.md):
  - [`docs/guide/`](docs/guide/) — methodology, open work, model notes, tasks
  - [`docs/status/`](docs/status/) — generated coverage tables and indexes
  - [`docs/provenance/`](docs/provenance/) — discovery search + external reproduction
  - [`docs/interpretation-reviews/`](docs/interpretation-reviews/) — bridge review packages and evidence
  - [`docs/releases/`](docs/releases/) — release evidence notes

## Lean API

Downstream proofs need only the root import:

```lean
import AISafetyAtlas
```

The stable entry points are conventional theorem names under domain namespaces:

- `AISafetyAtlas.Computability.rice` and `rice_code_iff`
- `AISafetyAtlas.Computability.halting_problem`
- `AISafetyAtlas.SocialChoice.arrow`
- `AISafetyAtlas.SocialChoice.Utility.arrow`
- `AISafetyAtlas.Logic.chaitin_incompleteness` and `chaitin_bound`
- `AISafetyAtlas.Logic.godel_first_incompleteness` and `godel_second_incompleteness`
- `AISafetyAtlas.Logic.tarski_undefinability`
- `AISafetyAtlas.Logic.loeb`
- `AISafetyAtlas.Verification.rice`
- `AISafetyAtlas.Verification.AgentBehavior.no_behavioral_safety_verifier`
- `AISafetyAtlas.Verification.Robot.action_safety_unverifiable`
- `AISafetyAtlas.Composition.independent_iff_rectangular` and
  `not_independent_of_failed_splice`
- `AISafetyAtlas.Observability.factors_through_iff_fiber_invariant` and
  `no_perfect_monitor_of_collision`
- `AISafetyAtlas.Compositional` — rectangularity, hyperproperties, and network symmetry
- `AISafetyAtlas.Wireheading` — objective, corruption, and goal-preservation cores
- `AISafetyAtlas.Preference` — preference-unidentifiability and override cores
- `AISafetyAtlas.Oversight.JointObservation` — `covers_iff_no_collision`, the certified
  finite checker `decideCoverage`, the repair boundary, and the bounded portfolio target
  (landscape `LAND-JOINTOBS-001`; see the
  [joint observation model](docs/guide/joint-observation-model.md))
- `AISafetyAtlas.Logic.lawvere_fixed_point` — the types-and-functions Lawvere
  fixed-point wrapper (not the categorical statement; see `CLM-LAWVERE-CCC-001`)
- `AISafetyAtlas.Learning.no_free_lunch` and `no_free_lunch_supervised` — finite NFL cores
- `AISafetyAtlas.Learning.Sharp.nfl_adaptive_iff_permInvariant` — the sharp form:
  performance is algorithm-independent **iff** the prior is closed under
  relabelling the search space. With `card_closedUnderPermutation_nonempty`
  (almost no prior is) this is the result that says where an NFL argument may be
  used at all
- `AISafetyAtlas.Control` — Ashby and Touchette–Lloyd behind one import.
  `ashby_variety_ge` and `ashby_logVariety_ge` are the law in
  counting and logarithmic form, `ashby_variety_ge_isSharp` says it is attained;
  `outcome_eq_comp` and `exists_strategy_forcing` are §11/14;
  `controlLoss_eq_condMutualInfo` identifies control loss with
  a conditional mutual information and `entropyReduction_le_of_openLoopBound`
  bounds feedback's advantage over open loop. Every one of those is in
  `namespace AISafetyAtlas.Control`, whichever of the ten modules declares it, so
  each is importable one at a time; see the facade docstring for the map
- `AISafetyAtlas.InformationTheory.Fano` and `.DataProcessing` — Fano's
  inequality at printed constants and the data-processing inequality with its
  equality case, both over an arbitrary probability space.
  `.ChannelCapacity` is the noiseless capacity, owned by neither
- `AISafetyAtlas.Combinatorics.PermInvariance` — what relabelling-invariance
  forces. `spectrum_eq_iff_mem_permOrbit` (the multiset of values is the complete
  invariant), `closedUnderPermutationEquivSet` (invariant families *are* families
  of multisets), and `exists_perm_rel_not_iff` (no non-trivial relation survives).
  Domain-neutral, reusable, and the shared half of the NFL result above
- `AISafetyAtlas.Knowledge` — start with the
  [knowability model](docs/guide/knowledge-model.md).
  `Knowable` in decoder form, `knowable_iff_no_collision`,
  `IndistinguishabilityWitness`, and the informativeness boundary `Knowable.mono` /
  `not_knowable_comp`. `JointObservation`'s coverage laws are this kernel applied to
  `q.observe`
- `AISafetyAtlas.Knowledge.Embedded` — restriction, inference maps, meshing, and the
  abstract self-measurement no-gos (`EQUIVALENT` to Breuer 1995 §3.5; see `LAND-SELFMEAS-002`)
- `AISafetyAtlas.Knowledge.Temporal` — `KnowableFrom` / `KnowableAt`,
  `CollisionAt`, `EvidenceMonotone`, `DelayedKnowable`. Keeps *knowing the state
  as of `s` from evidence at `t`* apart from *knowing the current state at `t`*, which
  is the difference distributed snapshots exploit
- `AISafetyAtlas.Knowledge.Ambiguity` — `ambiguity` counts the target values one
  observation leaves open. `card_image_le_of_knowable` is a counting obstruction that
  never names a colliding pair; `ambiguity_le_of_comp` says coarsening never lowers the
  shortfall. Finite counting only — no probability or entropy
- `AISafetyAtlas.Knowledge.SelfReference` — where the observation stops being an
  arbitrary map: the observer's model is a *component* of the state. Complete
  self-knowledge holds **iff** nothing else is in the state
  (`selfComplete_iff_subsingleton_rest`), so it is achievable only degenerately
- `AISafetyAtlas.Knowledge.Accumulation` — ambiguity about a *window* of targets.
  Widening never reduces it and never exceeds the product of the steps. Growth itself
  is not a theorem: it depends on dynamics, and both extremes are exhibited
- `AISafetyAtlas.SelfAwareness` — active observation-and-predictive-modelling of
  internal processes during a bounded horizon. `process_not_self_aware` is the
  local strict-extension result; `limited_self_awareness` lifts it through
  recursive process composition without assuming the awareness graph is acyclic

Every facade above carries a short primary-surface table and explicit non-claims
in its module docstring; read that before the declarations. Residual gaps are
recorded per cluster, not in one place: `Compositional`, `Wireheading`,
`Preference` and `Oversight.JointObservation` in the
[A1–A3/B1–B3/B7 re-verification](docs/provenance/a1-a3-b1-b3-b7-reverification.md),
and the `Knowledge` facades in the
[self-measurement kernel note](docs/provenance/self-measurement-kernel.md) and the
[landscape sweep](docs/provenance/embedded-self-knowledge-landscape.md). The
process-compositional BY-044 interpretation has its own
[source map and fidelity residual](docs/provenance/limited-self-awareness.md).

**Landscape declarations** — results the library develops or reproduces on its
own account rather than as coverage of a catalogued source. Most carry
`root_import: true` — the count is in the table above; most are the `Knowledge`, `Oversight` and `Compositional`
entry points listed above. The full list, with the declarations each row owns, is
generated: [landscape index](docs/status/landscape-index.md), and how the rows
stand to one another is [relations](docs/status/relations.md).

The one that has no facade bullet above:

- `AISafetyAtlas.Explainability.attribution_impossibility` (DASH trilemma;
  not BY-029/BY-042 without a separate statement map)
- `AISafetyAtlas.Composition.independent_iff_rectangular` (`LAND-COMP-001`,
  native): a global safe set decomposes into independent per-agent contracts
  iff it is splice-closed; certified multi-agent counterexamples in
  [`AISafetyAtlas/Examples/Composition/`](AISafetyAtlas/Examples/Composition/)
- `AISafetyAtlas.Observability.no_perfect_monitor_of_collision`
  (`LAND-OBS-001`, native): perfect monitoring is exactly hazard
  observability; see
  [compositional boundaries](docs/provenance/compositional-boundaries.md)

Reproduced external formalizations that carry no Lean interface are pinned in
`registry.yaml`, listed in the
[landscape index](docs/status/landscape-index.md), and rebuilt with
`scripts/reproduce_isabelle.sh`:

- `Gibbard_Satterthwaite` (`LAND-GS-001`, Isabelle/HOL; Arrow-session
  provenance related to BY-007). Lean consumer interface:
  `AISafetyAtlas.SocialChoice.gibbard_satterthwaite` (`LAND-GS-002`, vendored
  SocialChoiceLean GS closure)
- `no_free_lunch_ML` (`LAND-NFL-001`, Isabelle/HOL; the Shalev-Shwartz–Ben-David
  PAC no-free-lunch — the formal core of "generalization needs inductive bias" —
  distinct from the Wolpert NFL survey rows BY-020/BY-021; see
  [CT-2 triage](docs/provenance/ct2-nfl-triage.md))

The Rice verification bridge concerns properties of partial input/output
behavior; `AgentBehavior` is a downstream consumer that models encoded agents
and total behavioral safety verifiers. The independent Robot bridge concerns
total reactive action traces under an explicit effective switching certificate
and reduces directly to the halting problem. The Logic layer covers Chaitin
(BY-015, vendored KolmogorovMathlib), classical Gödel I/II (BY-013, Foundation),
Tarski undefinability (BY-016), and Löb (BY-027); see
[logic incompleteness](docs/guide/logic-incompleteness.md). Neither classical nor
bridge theorem asserts that a particular AI system or practical verification
task satisfies its model. Generated checks in
`AISafetyAtlas.Examples.Registry` compile every registry-listed declaration
through the root import. The hand-written examples in
`AISafetyAtlas.Examples.PublicAPI` additionally protect the intended theorem
signatures; the explicit targets in `scripts/lean_build_targets.txt` also build
worked examples, most of which are intentionally outside the public root
import. The twelve `AISafetyAtlas.Examples.Causal.*` modules are the exception
and are on the root import.
Kernel axiom cleanliness of the headline surface is checked by
`scripts/check_print_axioms.py`.

External reproduction of the Kolmogorov pin (upstream checkout, not the
vendored tree):

```console
scripts/reproduce_chaitin.sh
```

## Get started

<!-- BEGIN GENERATED ROUTING -->
<!-- Generated by scripts/generate_registry_views.py; do not edit by hand. -->

| I have… | It goes in | Then |
|---|---|---|
| a pointer to a result, or a proof, that is not recorded here | the [discovery issue form](https://github.com/mbrcic/ai-safety-formalization-atlas/issues/new?template=known-formalization.yml) — we classify it and place it | nothing to install |
| a correction to a record you have already found | the ledger file that holds it | `scripts/setup.sh --pointer` |
| an open question and no proof | the [conjecture issue form](https://github.com/mbrcic/ai-safety-formalization-atlas/issues/new?template=conjecture.yml) | no Lean needed; the statement enters the ledger after it compiles |
| a proof to write, or any Lean change | the facade for your area (see Domain imports); for new coverage, dependencies, or public API, start with the [formalization proposal](https://github.com/mbrcic/ai-safety-formalization-atlas/issues/new?template=formalization-proposal.yml) | `scripts/setup.sh`, then build + gate + `check_print_axioms.py` |
| a change to a contributor task | `tasks.yaml` — never the generated Markdown | regenerate + gate |
| evidence that something does not exist | `novelty_checks` in `docs/provenance/formalization-search.json` | update search evidence, then regenerate + gate |
| a new source to catalogue | `source_catalog` in `registry.yaml`, with its `role`; add a `CLM-*` row with `original_source_refs` if it states a result | regenerate + gate |

**regenerate** `python3 scripts/generate_registry_views.py` · **gate** `./scripts/agent_gate.sh` · **build** `lake build`

Nothing here needs the whole picture: take the row that matches what you
have and ignore the rest.
<!-- END GENERATED ROUTING -->

No toolchain needed for the first row — the validators need only Python 3.12 or
newer and its standard library. One check reads a ledger through PyYAML and is
skipped with a notice if that is absent; `pytest` and `ty` are likewise optional
locally. CI installs all three, so none of them is optional on a pull request:

```console
scripts/setup.sh --pointer   # cheap validators only; no Lean toolchain
```

For anything touching Lean, one command provisions everything — it installs
[`elan`](https://lean-lang.org/install/manual/) if it's missing, fetches the
prebuilt Mathlib, builds, and runs the validators:

```console
scripts/setup.sh --quick   # fast path: toolchain + Mathlib cache + one example compiling
scripts/setup.sh           # full: whole build closure + validators (run before a Lean PR)
```

Zero local install: open the repo in **GitHub Codespaces** — or any editor's
[Dev Container](.devcontainer/devcontainer.json) — and the toolchain provisions
itself on first boot (via `--quick`, so the cold start stays short; run the full
`scripts/setup.sh` before submitting a Lean change).

<details>
<summary>What <code>scripts/setup.sh</code> runs, to do it by hand</summary>

```console
lake exe cache get   # fetch prebuilt Mathlib — skips an hours-long local compile
lake build
xargs lake build < scripts/lean_build_targets.txt
./scripts/agent_gate.sh
```
</details>

The repository pins Lean, Mathlib, and every transitive dependency:
[`lake-manifest.json`](lake-manifest.json) is the lock. Build from it directly —
do **not** run `lake update` unless you are deliberately bumping a dependency, as
it re-resolves floating revisions off the pinned set. Released Lean files follow
the [strict-trust and build-closure policy](docs/guide/methodology.md#new-proofs-and-bridges).

## Contributing

**There is always something to do.** [Get started](#get-started) routes what you
have to the one file it belongs in; bounded units are in
[contributor tasks](docs/guide/contributor-tasks.md).

Working with an LLM or agent: draft against a facade, then `lake build` →
`agent_gate.sh` → `check_print_axioms.py` (see [CONTRIBUTING](CONTRIBUTING.md)).
Green Lean is kernel validity of the encoding — not source match, model
adequacy, or system interpretation.

Full tracks and rungs: [CONTRIBUTING.md](CONTRIBUTING.md). Issue forms for
proposals that change coverage, dependencies, or the public Lean interface.

### Tooling an agent may use

None of this is required to contribute, and none of it is a dependency — the
gate and CI use only what `lake-manifest.json` pins. It is listed because an
agent that does not know these exist re-derives things the ecosystem already
has.

| tool | what it is | how to get it |
|---|---|---|
| [lean-lsp-mcp](https://github.com/oOo0oOo/lean-lsp-mcp) | the Lean language server over MCP: diagnostics, goal state, hover, references. Answers per file in seconds what `lake build` reports in minutes, which is the right tool after a rename | `uvx lean-lsp-mcp`, wired through a `.mcp.json` in the repository root. That file is **gitignored**, so each contributor writes their own: `{"mcpServers":{"lean-lsp":{"type":"stdio","command":"uvx","args":["lean-lsp-mcp"]}}}` |
| [lean-explore](https://github.com/justincasher/lean-explore) | semantic search over Lean 4 declarations — by meaning, not by name | an MCP server; install per its README |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient) | [leansearch](https://leansearch.net) and [loogle](https://loogle.lean-lang.org) queries from inside Lean | **already a dependency** — in `lake-manifest.json`, no setup |
| [lean4-skills](https://github.com/cameronfreer/lean4-skills) | "Lean 4 theorem proving skill and workflow pack for AI coding agents" — proof repair, golfing, axiom elimination. MIT | install into your agent harness; not published by this project and not required |

**A semantic search is not evidence.** These indexes are not pinned by this
repository, so a miss is not reproducible and cannot support a claim that a
result does not exist.
[`docs/agent/policy/lean-reuse-sources.md`](docs/agent/policy/lean-reuse-sources.md)
says what such a claim may cite, and lists the libraries worth searching before
you write a proof of your own.

## License

Apache-2.0. Individual external formalizations remain subject to their own
licenses; the registry records those licenses when verified. `vendor/OpenSourceGameTheory/`
is the exception without a license: its authors keep all rights, see its [`PROVENANCE.md`](vendor/OpenSourceGameTheory/PROVENANCE.md).

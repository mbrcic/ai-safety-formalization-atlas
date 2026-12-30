# Open-source game theory: bounded Löb (vendored)

| Field | Value |
|---|---|
| Upstream | https://github.com/ColombanD/open-source-game-theory |
| Pin | `cd0c37b20598861e5b9a68f9f33617a51cef45cc` |
| Authors | Colomban Duclaux, Riccardo Formenti, Pepijn Cobben, Terry Jingchen Zhang, Bernhard Schölkopf and Zhijing Jin |
| Paper | *Formalization, Transparency, and Collusion in Open-Source Game Theory* (2026), [arXiv:2611.33193](https://arxiv.org/abs/2611.33193) |
| Upstream toolchain | Lean `v4.33.1`, Foundation `58c76ac8b26cfda45d0d5430511750489d39b25a` |
| Atlas toolchain | Lean `v4.33.0`, Mathlib `v4.33.0`, Foundation `30a16ffa93d79d73ab4d02427fa00f50e039bf29` |
| License | **None at that revision.** See below |
| Principal declarations | `ArithS.family_found`, `ArithS.boundedInnerNec_sixteen`, `ArithS.dupoc_self_coop`; restated in `BoundedLoeb.lean` |
| Scope | The 110 files that `ArithS.PBLT` needs, whole: 105 of `arith/` and 5 of `engine/`, about 120,500 lines |

## License

**This directory is adopted from the authors' repository; the proofs are theirs.** Upstream has no license file and names no license at that revision, so its
authors keep all rights. The maintainer of this repository decided to include this copy and answers for that decision. If you are one of the authors and do not
want it here, please open an issue on this repository, and it will be removed. The Apache-2.0 or BSD terms of other parts of this repository do not cover `ArithS/` and `PrisonersDilemma/`. Do not
reuse these files elsewhere without asking their authors. `FoundationBackport/` is from Foundation, under Apache-2.0.

## What is here and why

Löb's theorem for proofs of bounded length, after A. Critch, *A Parametric, Resource-Bounded Generalization of Löb's Theorem, and a Robust Cooperation Criterion
for Open-Source Game Theory*, Journal of Symbolic Logic 84(4), 2019, and the cooperation of programs that search for a proof about each other: Theorems 3.7 and 3.4 of
A. Critch, M. Dennis and S. Russell, *Cooperative and Uncooperative Institution Designs* (2022, [arXiv:2208.07006](https://arxiv.org/abs/2208.07006)). Comments in
upstream's files call the first one Critch's. The theory is Peano arithmetic with two constants for the two actions.
The rest of upstream, with the matrix of outcomes between programs, is not here.

| Path | Origin |
|---|---|
| `ArithS/` | upstream `arith/ArithS/` |
| `PrisonersDilemma/` | upstream `engine/PrisonersDilemma/` |
| `FoundationBackport/` | lemmas and one instance from the later Foundation, two files. Delete them when the pin of Foundation moves |
| `BoundedLoeb.lean` | this repository: the two results restated, with a check of their axioms |

## The backport

| Change | Where |
|---|---|
| Root namespace `FFL` to `LO`, the older name in Foundation | 165 lines in 104 files |
| `import …Incompleteness.Definability` to `…Incompleteness.Delta1`, the older name of that file | `Theory/TheoryAct` |
| `import FoundationBackport.QuoteDerivation` added | `Length/MetaLength` |
| `import FoundationBackport.Schemata` added | `Box/CutV` |
| `E_trans`, `E_symm`, `iff_of_E` to `E!_trans`, `E!_symm`, `iff_of_E!`, the older names | `Box/Bew` |
| `Entailment.mdp` to `Entailment.mdp!`, the older name | `Loeb/Diag` |
| `proof_of_quote_proof2 _` to `proof_of_quote_proof b`, in a proof | `Assembly/Prep` |

No statement changed, apart from the namespace.

## Build

These are not `module` files, so no `module` file of the atlas can import them. Files outside the module system can.

Every file compiles, and the two results in `BoundedLoeb.lean` use only `propext`, `Classical.choice` and `Quot.sound`. No file has a `sorry`, an `axiom` or
`native_decide`. The compiler gives a few hundred warnings, so the library is built without `warningAsError`.

| Measure | Value |
|---|---|
| Files | 113 Lean files, about 120,600 lines, 7.9 MB |
| Time | 69 minutes for one file after the other with two threads each |
| Longest chain of imports | 47 minutes, so the build takes at least about that long on any number of cores |
| Memory | up to 6.6 GB for one file (`ArithS.Necessitation.Cert`) |
| Compiled files | 390 MB |

For this reason the library is not a default target. Build it with `lake build OpenSourceGameTheory`.

## After an upgrade

If upstream gets a license and its versions of Lean and Foundation meet those of this repository, a `require` can replace this directory. The module
names are upstream's.

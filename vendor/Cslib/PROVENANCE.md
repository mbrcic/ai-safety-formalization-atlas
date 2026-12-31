# CSLib: VC dimension and the one-inclusion graph (vendored)

| Field | Value |
|---|---|
| Upstream | https://github.com/leanprover/cslib (`Cslib/`) and https://github.com/cslib-community/cslib-frontier (`CslibFrontier/`) |
| Pin, CSLib | `b4c4db6e49352b4aafc625fd2a1e793002aca4dd`, the revision that the second one requires |
| Pin, cslib-frontier | `4603bcca1e8ee352611a81fcfa7de67c8d0f3fa9` |
| Upstream toolchain | Lean `v4.38.0-rc2` |
| Atlas toolchain | Lean `v4.33.0`, Mathlib `v4.33.0` |
| License | Apache-2.0 (text in `LICENSE`). Upstream's `NOTICE` names other files only |
| Authors | in the header of each file |
| Principal declaration | `Cslib.MachineLearning.PACLearning.lintegral_error_oneInclusionLearner_le` |
| Scope | Two whole files and seven excerpts, about 1,070 lines. Not the rest of either library |
| Build target | Yes: `[[lean_lib]] Cslib`, a default target |

## What is here and why

The Vapnik-Chervonenkis dimension of a class of functions into `Bool`, and the predictor of Haussler, Littlestone and Warmuth:
from `m` examples it predicts the label of a new input with a mean error of at most `d / (m + 1)`, on a countable domain.
`AISafetyAtlas.Oversight.BackdoorDetection` rests on it. The pinned dependencies do not have it: Mathlib has shattering for families
of finite sets, and Causalean, a dependency at the time, has packing bounds.

| File, under `MachineLearning/PACLearning/` | What was kept |
|---|---|
| `Cslib/`: `VCDimension` | whole, byte-identical |
| `CslibFrontier/`: `VCDimension` | whole, one name changed |
| `Cslib/`: `Defs` | concept classes, samples, learners, the prediction error |
| `Cslib/`: `VersionSpace` | `Realizable` |
| `CslibFrontier/`: `DualVCDimension` | shattering through a map |
| `CslibFrontier/`: `HausslerPacking` | the weighted edge inequality of the hypercube |
| `CslibFrontier/`: `Realizable`, `RealizableSample` | distributions and samples that some concept labels correctly |
| `CslibFrontier/`: `OneInclusionGraph` | all but the two results on sample complexity |
| `Cslib/Algorithms/Lean/TimeM.lean` | all but `isMonadHom_pure_ret`, whose import `Cslib.Foundations.Control.Monad.IsMonadHom` is dropped; `Mathlib.Algebra.Group.Monoid` becomes `Mathlib.Algebra.Group.Defs` |

An excerpt keeps upstream's module name and the text of the declarations it has. Its imports and its module docstring are changed.

## The backport

| File | Upstream | Here |
|---|---|---|
| `CslibFrontier/`: `VCDimension` | `Set.ne_empty_iff_nonempty.mp` | `Set.nonempty_iff_ne_empty.mpr` |
| `HausslerPacking` | `cast_linarith`, `cast_nlinarith`, tactics of cslib-frontier | `push_cast` and `linarith` |
| `HausslerPacking` | `simp only [Fin.consEquiv_apply, sum_add_distrib]` | `simp only [sum_add_distrib]` |

No statement changed. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.

## Read against print

The definitions that `BackdoorDetection` uses were read: `SetShatters`, `vcDim` and `HasFiniteVCDim` are the usual ones. `vcDim` is `0` if the
shattered sets have no largest size, so every statement of the atlas on `vcDim` also asks for `HasFiniteVCDim`. Upstream marks its
references into the paper of Haussler, Littlestone and Warmuth (1994) as unverified. They were checked here: Lemma 2.4 and Theorem 2.3 are
the right places.

## Why vendored rather than required

Upstream pins Lean `v4.38.0-rc2`, and this repository `v4.33.0` through PFR, Foundation and AddCombi. Lake resolves one Mathlib for the whole
build. The module names are upstream's, so after an upgrade a `require` can replace this directory.

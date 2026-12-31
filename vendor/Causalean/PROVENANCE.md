# Causalean: d-separation and Ville's inequality (vendored)

| Field | Value |
|---|---|
| Upstream | https://github.com/Jiyuan-Tan/CausalSmith (the `Causalean` package) |
| Pin revision | `e298f64908520f29348e3f480b72db63d37dd574` (2026-10-05) |
| Upstream toolchain | Lean `v4.33.0`, Mathlib `db584cd6d46c`, the commit of Mathlib `v4.33.0` |
| Atlas toolchain | Lean `v4.33.0`, Mathlib `v4.33.0` |
| License | Apache-2.0 (text in `LICENSE`; the parts of upstream's `NOTICE` that apply are in `NOTICE`) |
| Authors | Jiyuan Tan, in the header of each file |
| Principal declarations | `Causalean.Graph.DAG.dSep`, `Causalean.Graph.DAG.bbReachableVertices_iff_activeWalk`, `Causalean.Experimentation.Sequential.ville_test` |
| Scope | Five whole files, 2,774 lines, no `sorry`. Not the rest of Causalean (2,608 files, about 585k lines) |
| Build target | Yes: `[[lean_lib]] Causalean`, a default target |
| Replacement watch | `vendor/shims.json`, checked by `scripts/check_vendor_shims.py` |

## What is here and why

Until this copy the atlas required the whole package and imported two of its modules. `AISafetyAtlas.Causal.DSep` takes the
graph layer, and `AISafetyAtlas.Knowledge.LiveChecks` takes Ville's inequality. Their import closures are these five files and
nothing else of Causalean. The structural causal models, interventions and estimation of the package were never used; why
its `SCM` does not transfer to the atlas's is in `docs/provenance/d-separation-build-or-depend.md`, section 8.3.

The copy removes a dependency that kept the atlas on its own toolchain: Causalean is the only required package whose newest
revision is still on Lean `v4.33.0`. The module names are upstream's, so a later `require` replaces this copy without touching an
import.

| File | Lines | What it holds |
|---|---|---|
| `Causalean/Graph/DAG.lean` | 481 | finite directed acyclic graphs, parents, ancestors, descendants |
| `Causalean/Graph/DSep/BayesBall.lean` | 460 | the Bayes-Ball search |
| `Causalean/Graph/DSep/ActivePath.lean` | 795 | active walks, and that Bayes-Ball finds exactly the vertices an active walk reaches |
| `Causalean/Graph/DSep/Separation.lean` | 859 | d-separation, defined by the Bayes-Ball search, its symmetry, and that it survives smaller sets and fewer edges |
| `Causalean/Experimentation/Sequential/Ville.lean` | 179 | test supermartingales, a maximal inequality for supermartingales, and Ville's inequality; imports only Mathlib |

All five are byte-identical to upstream at the pinned revision:

| File | sha256 |
|---|---|
| `Causalean/Graph/DAG.lean` | `765fa78afd052d8552b5f784d75611e4bf8186246b5addeafd517f4de1259568` |
| `Causalean/Graph/DSep/BayesBall.lean` | `0af07e7d4e782ac362742704248437bdca0aa5deb7f08cba321473d91853d5a8` |
| `Causalean/Graph/DSep/ActivePath.lean` | `903c8b88afb23883d6ba08391937751502612cdf8492584ea131b08593d28459` |
| `Causalean/Graph/DSep/Separation.lean` | `907b9b6168aedefc58bbb18476c16a6a41259c05c301998b2edb47b14a6bc071` |
| `Causalean/Experimentation/Sequential/Ville.lean` | `0d8652cf49a628fd039089bb888efe7d9e61f8fabb575b9c43a09d9bb855b2da` |

Upstream builds them with `maxSynthPendingDepth = 3` and `relaxedAutoImplicit = false`, and with warnings as warnings; the library entry here sets the same. That keeps five warnings, all for names this Mathlib deprecates: `Set.mem_setOf_eq` four times in `Ville.lean` and `push_neg` once in `DAG.lean`. The rest of the atlas treats warnings as errors.

## History

The four graph files were converted to the module system for the atlas and offered upstream, where the conversion landed
(Jiyuan-Tan/CausalSmith#14). `docs/provenance/d-separation-build-or-depend.md` records that conversion, the one change of
visibility it forced, and why the atlas took d-separation from a shared library instead of building it.

## When to remove this copy

When Mathlib gains d-separation or Ville's inequality, `scripts/check_vendor_shims.py` reports it, and the atlas should move to
Mathlib's version. When Causalean itself moves past the atlas's toolchain, nothing has to happen: this copy stays until the atlas
upgrades, and then either a `require` of Causalean or a refreshed copy replaces it.

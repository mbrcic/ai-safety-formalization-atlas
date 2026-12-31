# ELU: Isserlis' theorem (vendored)

| Field | Value |
|---|---|
| Upstream | https://github.com/DavidRitzwoller/EconometricsLeanUtilities (Econometrics Lean Utilities, version 0.2.3) |
| Pin revision | `63309b8c9b7b944137a11bae3ac6cb81d1d1d677` (2026-12-21) |
| Upstream toolchain | Lean `v4.37.0`, Mathlib `b19a33db3379` |
| Atlas toolchain | Lean `v4.33.0`, Mathlib `v4.33.0` |
| License | Apache-2.0 (text in `LICENSE`). Upstream has no `NOTICE` file |
| Authors | David Ritzwoller, in the header of each file |
| Principal declaration | `ELU.isserlis` |
| Scope | Six whole files, 393 lines, no `sorry`. Not the rest of ELU (532 files) |
| Build target | Yes: `[[lean_lib]] ELU`, a default target |
| Replacement watch | `vendor/shims.json`, checked by `scripts/check_vendor_shims.py` |

## What is here and why

`AISafetyAtlas.Learning.Isserlis` states Isserlis' theorem as a sum over pairings and takes the proof from `ELU.isserlis`. These
six files are the import closure of `ELU.Literature.Isserlis.Theorem` inside ELU; everything else they import is Mathlib. The
module names are upstream's, so a later `require` of ELU replaces this copy without touching an import.

Other Lean proofs of the theorem were compared in `docs/agent/policy/lean-reuse-sources.md`. The TauCeti one is wider, since it
holds for Gaussian measures on any Banach space, but it pulls in about 1,900 files.

| File | Lines | What it holds |
|---|---|---|
| `ELU/Literature/Isserlis/Statement.lean` | 44 | `pairingSum`, which pairs the least element first, and the statement `Isserlis` |
| `ELU/Literature/Isserlis/Recursion.lean` | 86 | Gaussian integration by parts for a product, giving the recursion |
| `ELU/Literature/Isserlis/Theorem.lean` | 41 | `isserlis`, by induction on the set of factors |
| `ELU/Probability/Gaussian/Arrays/GaussianCopies.lean` | 79 | two independent copies of a Gaussian vector, and their mixtures |
| `ELU/Probability/Moments/AffineProductMoment.lean` | 68 | the derivative of the mean of a product of affine functions of a parameter |
| `ELU/Probability/Moments/AllMoments.lean` | 75 | functions with all moments finite, closed under sums and products |

## Changes

Upstream is on a newer Mathlib, and three proofs did not compile here. Each changed file says so in its header.

| File | Change |
|---|---|
| `AllMoments.lean` | In `AllMoments.mul`, `(hx _ h2).fun_mul (hy _ h2)` becomes `(hy _ h2).mul' (hx _ h2)`. |
| `GaussianCopies.lean` | The proof of `gaussian_copies`. This `HasGaussianLaw` has no measurability field, and `Measure.map_prod_map_of_aemeasurable` does not exist yet. The new proof passes to a measurable version of `X` and uses `Measure.map_prod_map`. |
| `AffineProductMoment.lean` | In `hasDerivAt_affine_product_moment`, `convert h using 1` leaves two instance goals here, closed by `<;> try rfl`. |

The statements are unchanged. The other three files are byte-identical to upstream:

| File | sha256 upstream | sha256 here |
|---|---|---|
| `ELU/Literature/Isserlis/Recursion.lean` | `75790bf0e9df034ae4e65558ec676c7bcd23c8af4128728a8a582c54568bdf91` | same |
| `ELU/Literature/Isserlis/Statement.lean` | `27938d69271ac96ff4eb02b7ec5497a3a9452fa0239198de95e577026a17cf07` | same |
| `ELU/Literature/Isserlis/Theorem.lean` | `9fdd70e0e064a066a88df6581eb08cba9580cc1cce90cfe994dedfb41ed72a82` | same |
| `ELU/Probability/Gaussian/Arrays/GaussianCopies.lean` | `fa02a92c22329df3244894b30f2277124af0cc9a8c7d5d254594c7e72037a678` | `da0ca41258609517f73a13c591e9868e666c182f9a2129f0ba4fcc520ac73a1a` |
| `ELU/Probability/Moments/AffineProductMoment.lean` | `e81203e772e02b90afc15be86f712eb9075ef019c7b9ab498cd5c4a96e6be163` | `13df84f4f82f6aa9bb557c291863c0fab544686f094e9041c7232e5b7290a741` |
| `ELU/Probability/Moments/AllMoments.lean` | `5734d0515b4b7865eadcee2313bce38a1651f0c8736641374151a6e25554ffc3` | `76530506faf26f59aef6e060b9370d58231e79ee2d387d51f8ca75dc73208a36` |

The library entry sets `maxSynthPendingDepth = 3`, `relaxedAutoImplicit = false` and `autoImplicit = false`, as upstream does.
The files build here without warnings.

## When to remove this copy

When Mathlib gains Isserlis' theorem, `scripts/check_vendor_shims.py` reports it, and the atlas should move to Mathlib's version.
When the atlas moves to upstream's toolchain, a `require` of ELU or an unchanged copy replaces this one.

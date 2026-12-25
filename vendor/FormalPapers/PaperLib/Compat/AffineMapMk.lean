/-
Text from later Mathlib, copyright of its contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.AffineMap

/-!
# `StdSimplex.affineMapMk` at Mathlib v4.33.0

Mathlib added this definition after v4.33.0. The text follows Mathlib v4.36.0,
`Mathlib/Geometry/Convex/ConvexSpace/AffineMap.lean` (Apache-2.0). Delete this file when the pin
reaches that version.
-/

@[expose] public section

namespace Convexity.StdSimplex

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R]

theorem isAffineMap_iConvexComb {M X : Type*} [ConvexSpace R X] (f : M → X) :
    IsAffineMap R fun x : StdSimplex R M ↦ iConvexComb x f where
  map_sConvexComb s := by
    simp only [iConvexComb, map_sConvexComb, sConvexComb_sConvexComb, map_map]

/-- Given a map `f : M → X` where `X` is a convex space over `R`, this is the affine
map `StdSimplex R M → X` which sends the vertex corresponding to `m : M` to `f m`. -/
noncomputable def affineMapMk {M X : Type*} [ConvexSpace R X] (f : M → X) :
    ConvexSpace.AffineMap R (StdSimplex R M) X :=
  ⟨fun x ↦ iConvexComb x f, isAffineMap_iConvexComb f⟩

theorem affineMapMk_apply {M Y : Type*} [ConvexSpace R Y] (f : M → Y) (s : StdSimplex R M) :
    affineMapMk (R := R) f s = iConvexComb s f := rfl

@[simp]
theorem affineMapMk_single {M Y : Type*} [ConvexSpace R Y] (f : M → Y) (m : M) :
    affineMapMk (R := R) f (.single m) = f m := by
  simp [affineMapMk_apply]

end Convexity.StdSimplex

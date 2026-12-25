/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import TauCeti.Compat.StdSimplexTopology

/-!
# The standard simplex as a set of weight vectors

An excerpt of the upstream module of the same name; see `PROVENANCE.md`. The declarations below are
the ones used in this repository, with upstream's text.
-/

public section

open Set Convexity

namespace Convexity.StdSimplex


/-- The weight vectors of the standard simplex form a convex set. -/
theorem convex_range_toFun_comp_weights (R : Type*) [Semiring R] [PartialOrder R]
    [IsOrderedRing R] (X : Type*) :
    Convex R (range fun t : StdSimplex R X => ⇑t.weights) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ a b ha hb hab
  refine ⟨⟨a • s.weights + b • t.weights, ?_, ?_⟩, rfl⟩
  · intro x
    simpa using add_nonneg (mul_nonneg ha (s.nonneg x)) (mul_nonneg hb (t.nonneg x))
  · simp [Finsupp.sum_add_index', Finsupp.sum_smul_index', ← Finsupp.mul_sum, s.total, t.total,
      hab]

section WeightVectors

variable {R : Type*} [AddCommMonoid R] [One R]

/-- A vector is a weight vector of the standard simplex if and only if its coordinates are
nonnegative and sum to one. Mathlib's `StdSimplex.range_toFun_comp_weights` states this over
semirings. -/
theorem mem_range_toFun_comp_weights_iff [LE R] {X : Type*} [Fintype X] {x : X → R} :
    x ∈ (Set.range fun t : StdSimplex R X => ⇑t.weights) ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  refine ⟨?_, fun ⟨h0, h1⟩ => ⟨⟨Finsupp.equivFunOnFinite.symm x, h0, ?_⟩, by simp⟩⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t.nonneg, by simpa [Finsupp.sum_fintype] using t.total⟩
  · simpa [Finsupp.sum_fintype] using h1

end WeightVectors

end Convexity.StdSimplex

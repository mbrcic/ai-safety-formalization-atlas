/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The full-dimensional standard simplex

Declarations of Tau Ceti at `8da081f38942`, unchanged: the coordinate simplex, from
`TauCeti/Analysis/Convex/CoordinateSimplex.lean`, and its Euclidean form `TauCeti.fullSimplex`, from
`TauCeti/Geometry/Convex/FullSimplex.lean`.
-/

public section

open Set Topology

namespace TauCeti

section CoordinateSimplex

variable (ι : Type*) [Fintype ι]

/-- The full-dimensional simplex spanned by the origin and the coordinate unit vectors. -/
def coordinateSimplex : Set (ι → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- Membership in the coordinate simplex is nonnegativity and a bound on total mass. -/
@[simp]
theorem mem_coordinateSimplex (x : ι → ℝ) :
    x ∈ coordinateSimplex ι ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := (Iff.rfl)

/-- The coordinate simplex is convex. -/
theorem convex_coordinateSimplex : Convex ℝ (coordinateSimplex ι) := by
  rw [coordinateSimplex, ofPred_and, ofPred_forall]
  exact (convex_iInter fun i => convex_halfSpace_ge (LinearMap.proj i).isLinear 0).inter <| by
    simpa using convex_halfSpace_le (∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)).isLinear 1

/-- The coordinate simplex is closed. -/
theorem isClosed_coordinateSimplex : IsClosed (coordinateSimplex ι) := by
  rw [coordinateSimplex, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- The interior of the coordinate simplex consists of positive vectors with mass less than
one. -/
theorem interior_coordinateSimplex : interior (coordinateSimplex ι) =
    {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1} := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [coordinateSimplex]
  classical
  let S : (ι → ℝ) →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i
  have hS : Function.Surjective S := fun r => ⟨Pi.single (Classical.arbitrary ι) r, by simp [S]⟩
  have hsum : interior {x : ι → ℝ | ∑ i, x i ≤ 1} = {x | ∑ i, x i < 1} := by
    simpa [S, interior_Iic, preimage] using S.interior_preimage hS (Iic 1)
  have hi (i : ι) : interior {x : ι → ℝ | 0 ≤ x i} = {x | 0 < x i} := by
    simpa [interior_Ici, preimage] using
      ((isOpenMap_eval (X := fun _ : ι => ℝ) i).preimage_interior_eq_interior_preimage
        (continuous_apply i) (Ici 0)).symm
  rw [coordinateSimplex, ofPred_and, ofPred_forall, interior_inter, interior_iInter_of_finite, hsum,
    ofPred_and, ofPred_forall]
  simp_rw [hi]

/-- The coordinate simplex has nonempty interior. -/
theorem nonempty_interior_coordinateSimplex : (interior (coordinateSimplex ι)).Nonempty := by
  rw [interior_coordinateSimplex]
  refine ⟨fun _ => (Fintype.card ι + 1 : ℝ)⁻¹, fun _ => by positivity, ?_⟩
  simp [← div_eq_mul_inv, div_lt_one (by positivity : (0 : ℝ) < Fintype.card ι + 1)]

end CoordinateSimplex

/-- The full-dimensional standard simplex in Euclidean `p`-space. -/
noncomputable def fullSimplex (p : ℕ) : Set (EuclideanSpace ℝ (Fin p)) :=
  (EuclideanSpace.equiv (Fin p) ℝ) ⁻¹' coordinateSimplex (Fin p)

/-- Membership in the full-dimensional simplex is coordinate nonnegativity and a sum bound. -/
@[simp]
theorem mem_fullSimplex_iff {p : ℕ} {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ fullSimplex p ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := by
  exact mem_coordinateSimplex _ _

/-- The full-dimensional simplex is convex. -/
theorem convex_fullSimplex (p : ℕ) : Convex ℝ (fullSimplex p) :=
  (convex_coordinateSimplex (Fin p)).linear_preimage (EuclideanSpace.equiv (Fin p) ℝ).toLinearMap

/-- The full-dimensional simplex is closed. -/
theorem isClosed_fullSimplex (p : ℕ) : IsClosed (fullSimplex p) :=
  (isClosed_coordinateSimplex (Fin p)).preimage (EuclideanSpace.equiv (Fin p) ℝ).continuous

/-- The full-dimensional simplex has nonempty interior in its Euclidean space. -/
theorem nonempty_interior_fullSimplex (p : ℕ) : (interior (fullSimplex p)).Nonempty := by
  have h :=
    (EuclideanSpace.equiv (Fin p) ℝ).toHomeomorph.preimage_interior (coordinateSimplex (Fin p))
  rw [ContinuousLinearEquiv.coe_toHomeomorph] at h
  rw [fullSimplex, ← h]
  exact (nonempty_interior_coordinateSimplex (Fin p)).preimage
    (EuclideanSpace.equiv (Fin p) ℝ).surjective

/-- The full-dimensional simplex is the closure of its interior. -/
theorem closure_interior_fullSimplex (p : ℕ) :
    closure (interior (fullSimplex p)) = fullSimplex p := by
  rw [(convex_fullSimplex p).closure_interior_eq_closure_of_nonempty_interior
    (nonempty_interior_fullSimplex p), (isClosed_fullSimplex p).closure_eq]

end TauCeti

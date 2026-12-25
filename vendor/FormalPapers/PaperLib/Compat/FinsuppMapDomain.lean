/-
Text from later Mathlib, copyright of its contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# `Finsupp.mapDomain` and point-mass lemmas at Mathlib v4.33.0

Mathlib added these after v4.33.0, or renamed them. Delete this file when the pin reaches v4.36.0.
-/

public section

theorem Finsupp.mapDomain_apply_of_injective {α β M : Type*} [AddCommMonoid M] {f : α → β}
    (hf : Function.Injective f) (x : α →₀ M) (a : α) : Finsupp.mapDomain f x (f a) = x a :=
  Finsupp.mapDomain_apply hf x a

theorem Finsupp.support_mapDomain_of_nonneg {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
    [PartialOrder M] [IsOrderedAddMonoid M] {f : α → β} {x : α →₀ M} (hx : 0 ≤ x) :
    (Finsupp.mapDomain f x).support = x.support.image f := by
  ext b
  have hb : Finsupp.mapDomain f x b = ∑ a ∈ x.support with f a = b, x a := by
    simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_filter]
  rw [Finsupp.mem_support_iff, hb, Ne, Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hx a]
  simp only [Finset.mem_filter, Finset.mem_image, not_forall]
  constructor
  · rintro ⟨a, ⟨ha, rfl⟩, -⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ⟨ha, rfl⟩, Finsupp.mem_support_iff.mp ha⟩

theorem Convexity.StdSimplex.single_injective {R M : Type*} [PartialOrder R] [Semiring R]
    [IsStrictOrderedRing R] :
    Function.Injective (Convexity.StdSimplex.single : M → Convexity.StdSimplex R M) := by
  intro a b h
  have h' := congrArg Convexity.StdSimplex.weights h
  simp only [Convexity.StdSimplex.weights_single] at h'
  exact Finsupp.single_left_injective one_ne_zero h'

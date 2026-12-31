module

public import AISafetyAtlas.Learning.MultiplicityFree

import Mathlib.Tactic

/-!
# More symmetries, larger parts

Let a Hilbert space split into finite-dimensional irreducible parts, no two of which are isomorphic. Now add more symmetries, which carry whole parts to whole parts. Then the parts that can be carried to each other become one part.

* `IsMultiplicityFree.merge` -- **the closed sums over the orbits are irreducible under the larger family, and no two of them are isomorphic.**
* `IsMultiplicityFree.exists_scalar_merged` -- an operator that commutes with the larger family has the same number on all parts of an orbit.
* `IsMultiplicityFree.le_or_orth` -- a closed subspace that the isometries keep contains each part or is orthogonal to it.

## Provenance

Example 6 and Remark 7 of W. Wu's note "Products of symmetric random functions" (Alignment Research Center, 2026) do this for the cube, where changes of sign give the monomials and permutations of the coordinates join those of one degree. The argument is standard.
-/

namespace AISafetyAtlas.Learning.MultiplicityFree.IsMultiplicityFree

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {G ι : Type*} {U : G → E →ₗᵢ[ℂ] E} {V : ι → Submodule ℂ E} [∀ i, FiniteDimensional ℂ (V i)]

/-- **All or nothing.** A closed subspace that the isometries keep contains a part or is orthogonal to it. Each isometry has an inverse in the family. -/
public theorem le_or_orth (h : IsMultiplicityFree U V) (inv : ∀ a, ∃ b, ∀ x, U a (U b x) = x) {S : Submodule ℂ E} (cS : IsClosed (S : Set E)) (sS : ∀ a, ∀ x ∈ S, U a x ∈ S) (i : ι) : V i ≤ S ∨ V i ⟂ S := by
  have : CompleteSpace S := cS.completeSpace_coe
  have comm (a) (x : E) : S.starProjection (U a x) = U a (S.starProjection x) := by
    refine (Submodule.eq_starProjection_of_mem_orthogonal (u := U a x) (v := U a (S.starProjection x)) (sS a _ (Submodule.starProjection_apply_mem _ _)) ?_)
    rw [← map_sub]
    refine (Submodule.mem_orthogonal _ _).2 fun s hs => ?_
    obtain ⟨b, hb⟩ := inv a
    rw [← hb s, (U a).inner_map_map]
    exact (Submodule.mem_orthogonal _ _).1 (Submodule.sub_starProjection_mem_orthogonal x) _ (sS b s hs)
  obtain ⟨c, hc⟩ := h.exists_scalar comm i
  by_cases c0 : c = 0
  · right
    intro x hx
    rw [← Submodule.starProjection_apply_eq_zero_iff, hc x hx, c0, zero_smul]
  · left
    intro x hx
    have : x = c⁻¹ • S.starProjection x := by rw [hc x hx, smul_smul, inv_mul_cancel₀ c0, one_smul]
    rw [this]; exact S.smul_mem _ (Submodule.starProjection_apply_mem _ _)

variable {B κ : Type*} {W : B → E →ₗᵢ[ℂ] E} {o : ι → κ}

/-- The closed sum of the parts with the label `k`. -/
@[expose] public def merged (V : ι → Submodule ℂ E) (o : ι → κ) (k : κ) : Submodule ℂ E := (⨆ i, ⨆ _ : o i = k, V i).topologicalClosure

omit [CompleteSpace E] [∀ i, FiniteDimensional ℂ (V i)] in
private theorem le_merged (i : ι) : V i ≤ merged V o (o i) := (le_iSup₂_of_le (f := fun j (_ : o j = o i) => V j) i rfl le_rfl).trans (Submodule.le_topologicalClosure _)

omit [CompleteSpace E] [∀ i, FiniteDimensional ℂ (V i)] in
private theorem merged_le {k : κ} {S : Submodule ℂ E} (cS : IsClosed (S : Set E)) (hS : ∀ i, o i = k → V i ≤ S) : merged V o k ≤ S := Submodule.topologicalClosure_minimal _ (iSup₂_le hS) cS

/-- A closed subspace of a merged part that is kept and not zero contains a part. -/
private theorem exists_part (h : IsMultiplicityFree U V) (inv : ∀ a, ∃ b, ∀ x, U a (U b x) = x) {k : κ} {S : Submodule ℂ E} (cS : IsClosed (S : Set E)) (sS : ∀ a, ∀ x ∈ S, U a x ∈ S) (hS : S ≤ merged V o k) (S0 : S ≠ ⊥) : ∃ i, o i = k ∧ V i ≤ S := by
  by_contra no
  push Not at no
  have : merged V o k ≤ Sᗮ := merged_le (Submodule.isClosed_orthogonal _) fun i hi => (h.le_or_orth inv cS sS i).resolve_left (no i hi)
  exact S0 (Submodule.isOrtho_self.1 (hS.trans this))

/-- **Symmetries that carry parts to parts merge them.** The family `W` contains the isometries `U`, and each of its members carries each part into a part with the same label. Any two parts with the same label are joined by some member. Then the closed sums of the parts with one label are irreducible under `W`, and no two are isomorphic. -/
public theorem merge (h : IsMultiplicityFree U V) (inv : ∀ a, ∃ b, ∀ x, U a (U b x) = x) (sub : ∀ a, ∃ b, W b = U a) (ho : Function.Surjective o) (carry : ∀ b i, ∃ j, o j = o i ∧ ∀ x ∈ V i, W b x ∈ V j) (join : ∀ i j, o i = o j → ∃ b, ∀ x ∈ V i, W b x ∈ V j) :
    IsMultiplicityFree W (merged V o) := by
  have down {S : Submodule ℂ E} (sS : ∀ b, ∀ x ∈ S, W b x ∈ S) (a) (x) (hx : x ∈ S) : U a x ∈ S := by obtain ⟨b, hb⟩ := sub a; rw [← hb]; exact sS b x hx
  have cl (k) : IsClosed (merged V o k : Set E) := Submodule.isClosed_topologicalClosure _
  refine ⟨cl, fun k hk => ?_, fun k b => ?_, fun k S hS cS sS => ?_, fun k k' ne => ?_, ?_, fun k k' hT => ?_⟩
  · obtain ⟨i, rfl⟩ := ho k
    exact h.ne_bot i (le_bot_iff.1 (hk ▸ le_merged i))
  · have : merged V o k ≤ (merged V o k).comap (W b).toLinearMap := by
      refine merged_le ((cl k).preimage (W b).continuous) fun i hi x hx => ?_
      obtain ⟨j, hj, m⟩ := carry b i
      have := le_merged (o := o) j (m x hx)
      rwa [hj, hi] at this
    exact this
  · refine or_iff_not_imp_left.2 fun S0 => le_antisymm hS ?_
    obtain ⟨i, hi, le⟩ := exists_part h inv cS (down sS) hS S0
    refine merged_le cS fun j hj => ?_
    obtain ⟨b, hb⟩ := join i j (hi.trans hj.symm)
    refine (h.le_or_orth inv cS (down sS) j).resolve_right fun or => ?_
    obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 (h.ne_bot i)
    have := or.inner_eq (hb x hx) (sS b x (le hx))
    rw [(W b).inner_map_map, inner_self_eq_zero] at this
    exact x0 this
  · refine merged_le (Submodule.isClosed_orthogonal _) fun i hi => ?_
    refine Submodule.isOrtho_comm.1 (merged_le (Submodule.isClosed_orthogonal _) fun j hj => ?_)
    exact h.orth j i fun e => ne (by rw [← hi, ← hj, e])
  · have : (⨆ i, V i).topologicalClosure ≤ (⨆ k, merged V o k).topologicalClosure :=
      Submodule.topologicalClosure_mono (iSup_le fun i => (le_merged i).trans (le_iSup (merged V o) (o i)))
    exact top_le_iff.1 (h.dense ▸ this)
  · obtain ⟨T, hT⟩ := hT
    obtain ⟨i, rfl⟩ := ho k
    -- the image of a part
    let f : V i →ₗ[ℂ] E := (merged V o k').subtype ∘ₗ T.toLinearMap ∘ₗ Submodule.inclusion (le_merged i)
    have fv (x : V i) : f x = T ⟨x, le_merged i x.2⟩ := rfl
    have fi : Function.Injective f := fun x y e => Submodule.inclusion_injective (le_merged i) (T.injective (Subtype.ext e))
    have fs (a) (x : V i) : U a (f x) = f ⟨U a x, h.stable i a x x.2⟩ := by
      obtain ⟨b, hb⟩ := sub a
      have := hT b ⟨x, le_merged i x.2⟩ ⟨U a x, le_merged i (h.stable i a x x.2)⟩ (by rw [hb])
      rw [hb] at this; exact this
    have sf (a) (y) (hy : y ∈ LinearMap.range f) : U a y ∈ LinearMap.range f := by obtain ⟨x, rfl⟩ := hy; exact ⟨_, (fs a x).symm⟩
    have f0 : LinearMap.range f ≠ ⊥ := fun e => by
      obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 (h.ne_bot i)
      have : f ⟨x, hx⟩ = f 0 := by rw [LinearMap.range_eq_bot.1 e]; rfl
      exact x0 (congrArg Subtype.val (fi this))
    obtain ⟨j, hj, le⟩ := exists_part h inv (Submodule.closed_of_finiteDimensional _) sf (by rintro _ ⟨x, rfl⟩; exact (T _).2) f0
    -- the part in the image comes from the whole of the first part
    have all : V i ≤ ((V j).comap f).map (V i).subtype := by
      rcases h.irreducible i (((V j).comap f).map (V i).subtype) (Submodule.map_subtype_le _ _) (Submodule.closed_of_finiteDimensional _) (by
        rintro a _ ⟨x, hx, rfl⟩
        refine ⟨⟨U a x, h.stable i a x x.2⟩, ?_, rfl⟩
        change f _ ∈ V j; rw [← fs]; exact h.stable j a _ hx) with e | e
      · exfalso
        obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 (h.ne_bot j)
        obtain ⟨x, rfl⟩ := le hy
        have : (x : E) ∈ ((V j).comap f).map (V i).subtype := ⟨x, hy, rfl⟩
        rw [e, Submodule.mem_bot] at this
        exact y0 (by rw [show x = 0 from Subtype.ext this, map_zero])
      · exact e.ge
    have mem (x : V i) : f x ∈ V j := by
      obtain ⟨y, hy, e⟩ := all x.2
      rwa [show x = y from Subtype.ext e.symm]
    let e := LinearEquiv.ofBijective (f.codRestrict (V j) mem) ⟨fun x y hxy => fi (show f x = f y from congrArg (fun z : V j => (z : E)) hxy), fun y => by
      obtain ⟨x, hx⟩ := le y.2; exact ⟨x, Subtype.ext hx⟩⟩
    have := h.noniso i j ⟨e.toContinuousLinearEquiv, fun a x y hxy => by
      change U a (f x) = f y
      rw [fs]; congr 1; exact Subtype.ext hxy⟩
    rw [this, hj]

/-- **One number for all parts of an orbit.** An operator that commutes with the larger family acts as one number on all parts that some member joins. -/
public theorem exists_scalar_merged (h : IsMultiplicityFree U V) (sub : ∀ a, ∃ b, W b = U a) (ho : Function.Surjective o) (join : ∀ i j, o i = o j → ∃ b, ∀ x ∈ V i, W b x ∈ V j) {A : E →L[ℂ] E} (hA : ∀ b x, A (W b x) = W b (A x)) :
    ∃ c : κ → ℂ, ∀ i, ∀ x ∈ V i, A x = c (o i) • x := by
  choose l hl using fun i => h.exists_scalar (A := A) (fun a x => by obtain ⟨b, hb⟩ := sub a; rw [← hb, hA]) i
  choose s hs using ho
  refine ⟨fun k => l (s k), fun i x hx => ?_⟩
  obtain ⟨b, hb⟩ := join i (s (o i)) (hs _).symm
  have := hl _ _ (hb x hx)
  rw [hA, hl i x hx, map_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at this
  rcases this with e | e
  · rw [hl i x hx, sub_eq_zero.1 e]
  · have x0 : x = 0 := (W b).injective (by rw [e, map_zero])
    simp [x0]

end AISafetyAtlas.Learning.MultiplicityFree.IsMultiplicityFree

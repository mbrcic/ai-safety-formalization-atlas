module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import AISafetyAtlas.Learning.CommutingKernels
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic

/-!
# Symmetric random functions, when no irreducible part occurs twice

Let some maps move the inputs and keep the measure. They also move the square integrable functions. Suppose that these functions split into finite-dimensional parts that are irreducible under the maps, and that no two parts are isomorphic. Then every operator that commutes with the maps is a number on each
part, so any two such operators commute. This is what the estimate of `AISafetyAtlas.Learning.CommutingKernels` needs.

* `mean_error_le_of_multiplicityFree` -- **products of random functions with symmetric second moments:** keep any finite set of parts in each step. If each other part weighs at most a share `c` in the steps that remain, the mean squared error is at most the share `c` of the scale, for any number of steps.
* `mean_error_le_of_finrank` -- `c = 1 / d`, if each part that is dropped has at least `d` dimensions.
* `IsMultiplicityFree` -- the decomposition, for any family of isometries of a Hilbert space.
* `IsMultiplicityFree.exists_scalar`, `IsMultiplicityFree.comm` -- Schur's lemma for the whole space, and that the operators commute.
* `IsMultiplicityFree.exists_eigenvalues` -- the eigenspaces of such an operator are closed sums of whole parts, and its eigenvalues are real if it is self-adjoint (Lemma 3 of the note).
* `step_errors_of_multiplicityFree` -- the errors of the steps are uncorrelated, so their mean squares add up to the mean squared error.
* `IsMultiplicityFree.isOrtho_of_irreducible`, `IsMultiplicityFree.of_irreducible` -- finite-dimensional irreducible parts that are not isomorphic are orthogonal.
* `hasSum_weight`, `integral_sq_prod`, `integral_sq_prod_mul` -- equations (5) to (7) of the note, on the trace of the kernel.
* `exists_ae_const` -- what no symmetry changes is constant.

## Scope

* The maps are any family that keeps the measure. They need to be neither a group nor continuous, and the inputs need no topology.
* The functions may be complex, unbounded, and different in law from factor to factor. Symmetry is needed for the second moments only, and only up to null sets of inputs.
* The theorem counts directions. How to find them, and the time of a step, are not treated.

## Provenance

The setting is the one of W. Wu's note "Products of symmetric random functions" (Alignment Research Center, 2026), which treats compact Gelfand pairs; see `AISafetyAtlas.Learning.GelfandPairs` for its Theorem 20. Schur's lemma is classical.
-/

namespace AISafetyAtlas.Learning.MultiplicityFree

open MeasureTheory ProbabilityTheory Finset
open AISafetyAtlas.Learning.CommutingKernels
open scoped ComplexConjugate InnerProductSpace

set_option linter.unusedSectionVars false

/-! ### Decompositions in which nothing occurs twice -/

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {G ι : Type*} {U : G → E →ₗᵢ[ℂ] E} {V : ι → Submodule ℂ E}

/-- **Every irreducible part occurs once.** The space is the direct sum of the closed subspaces `V i`, which are orthogonal to each other. Each is irreducible under the isometries `U a`, and no two of them are isomorphic. The isometries are any family: they need not form a group. -/
public structure IsMultiplicityFree (U : G → E →ₗᵢ[ℂ] E) (V : ι → Submodule ℂ E) : Prop where
  closed : ∀ i, IsClosed (V i : Set E)
  ne_bot : ∀ i, V i ≠ ⊥
  stable : ∀ i a, ∀ x ∈ V i, U a x ∈ V i
  irreducible : ∀ i, ∀ W ≤ V i, IsClosed (W : Set E) → (∀ a, ∀ x ∈ W, U a x ∈ W) → W = ⊥ ∨ W = V i
  orth : ∀ i j, i ≠ j → V i ⟂ V j
  dense : (⨆ i, V i).topologicalClosure = ⊤
  noniso : ∀ i j, (∃ T : V i ≃L[ℂ] V j, ∀ a (x y : V i), U a x = y → U a (T x) = T y) → i = j

namespace IsMultiplicityFree

omit [CompleteSpace E] in
/-- **Parts that are not isomorphic are orthogonal** (from Lemma 3 of the note). For finite-dimensional parts, orthogonality follows from the other conditions: they are irreducible under the isometries, and no two of them are isomorphic. -/
public theorem isOrtho_of_irreducible [∀ i, FiniteDimensional ℂ (V i)] (stable : ∀ i a, ∀ x ∈ V i, U a x ∈ V i) (irreducible : ∀ i, ∀ W ≤ V i, IsClosed (W : Set E) → (∀ a, ∀ x ∈ W, U a x ∈ W) → W = ⊥ ∨ W = V i)
    (noniso : ∀ i j, (∃ T : V i ≃L[ℂ] V j, ∀ a (x y : V i), U a x = y → U a (T x) = T y) → i = j) (j i : ι) (hij : j ≠ i) : V j ⟂ V i := by
  have onto (a) (z) (hz : z ∈ V i) : ∃ w ∈ V i, U a w = z := by
    let f : V i →ₗ[ℂ] V i := (U a).toLinearMap.restrict (stable i a)
    have inj : Function.Injective f := fun x y h => Subtype.ext ((U a).injective (congrArg Subtype.val h))
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.1 inj) ⟨z, hz⟩
    exact ⟨w, w.2, congrArg Subtype.val hw⟩
  -- the projection on `V i` commutes with the isometries
  have comm (a) (y : E) : (V i).starProjection (U a y) = U a ((V i).starProjection y) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (stable i a _ (Submodule.starProjection_apply_mem _ _)) fun z hz => ?_
    obtain ⟨w, hw, rfl⟩ := onto a z hz
    rw [← map_sub, (U a).inner_map_map]
    exact Submodule.starProjection_inner_eq_zero _ _ hw
  let P : V j →ₗ[ℂ] V i := (V i).orthogonalProjectionOnto.toLinearMap ∘ₗ (V j).subtype
  have hP (y : V j) : ((P y : V i) : E) = (V i).starProjection y := rfl
  have fin (W : Submodule ℂ E) (k) (h : W ≤ V k) : IsClosed (W : Set E) := by
    have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le h
    exact W.closed_of_finiteDimensional
  have bot (k) (W : Submodule ℂ (V k)) (h : W.map (V k).subtype = ⊥) : W = ⊥ :=
    Submodule.map_injective_of_injective (V k).injective_subtype (h.trans (Submodule.map_bot _).symm)
  have ker0 (y : V j) (hy : y ∈ LinearMap.ker P) : (V i).starProjection (y : E) = 0 := by rw [← hP]; simp [LinearMap.mem_ker.1 hy]
  have le1 : (LinearMap.ker P).map (V j).subtype ≤ V j := Submodule.map_subtype_le _ _
  rcases irreducible j _ le1 (fin _ j le1) (by
    rintro a _ ⟨y, hy, rfl⟩
    refine ⟨⟨U a y, stable j a _ y.2⟩, Subtype.ext ?_, rfl⟩
    rw [hP]; change (V i).starProjection (U a y) = 0; rw [comm, ker0 y hy, map_zero]) with h | h
  · have inj : Function.Injective P := LinearMap.ker_eq_bot.1 (bot j _ h)
    have le2 : (LinearMap.range P).map (V i).subtype ≤ V i := Submodule.map_subtype_le _ _
    rcases irreducible i _ le2 (fin _ i le2) (by
      rintro a _ ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨U a y, stable j a _ y.2⟩, rfl⟩, by
        change ((P _ : V i) : E) = U a ((P y : V i) : E); rw [hP, hP]; exact comm a y⟩) with r | r
    · have r0 : LinearMap.range P = ⊥ := bot i _ r
      have z : ∀ y, P y = 0 := fun y => by have := LinearMap.mem_range_self P y; rw [r0] at this; simpa using this
      refine Submodule.isOrtho_iff_le.2 fun y hy => ?_
      have : y = 0 := congrArg Subtype.val (inj ((z ⟨y, hy⟩).trans (map_zero P).symm) : (⟨y, hy⟩ : V j) = 0)
      rw [this]; exact Submodule.zero_mem _
    · have sur : Function.Surjective P := fun x => by
        have : (x : E) ∈ (LinearMap.range P).map (V i).subtype := by rw [r]; exact x.2
        obtain ⟨_, ⟨y, rfl⟩, h⟩ := this
        exact ⟨y, Subtype.ext h⟩
      refine absurd (noniso j i ⟨(LinearEquiv.ofBijective P ⟨inj, sur⟩).toContinuousLinearEquiv, fun a x y h => ?_⟩) hij
      change U a ((P x : V i) : E) = ((P y : V i) : E)
      rw [hP, hP, ← h, comm]
  · refine Submodule.isOrtho_iff_le.2 fun y hy => ?_
    rw [← h] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    rw [Submodule.mem_orthogonal']
    intro z hz
    have := Submodule.starProjection_inner_eq_zero (K := V i) (y : E) z hz
    rwa [ker0 y hy, sub_zero] at this

omit [CompleteSpace E] in
/-- **A direct sum of irreducible parts, no two of them isomorphic, is a decomposition in this sense** (Definition 1 and Lemma 3 of the note). The parts have finite dimension, and nothing is asked about their angles: they are orthogonal by `isOrtho_of_irreducible`. -/
public theorem of_irreducible [∀ i, FiniteDimensional ℂ (V i)] (ne_bot : ∀ i, V i ≠ ⊥) (stable : ∀ i a, ∀ x ∈ V i, U a x ∈ V i)
    (irreducible : ∀ i, ∀ W ≤ V i, IsClosed (W : Set E) → (∀ a, ∀ x ∈ W, U a x ∈ W) → W = ⊥ ∨ W = V i) (dense : (⨆ i, V i).topologicalClosure = ⊤)
    (noniso : ∀ i j, (∃ T : V i ≃L[ℂ] V j, ∀ a (x y : V i), U a x = y → U a (T x) = T y) → i = j) : IsMultiplicityFree U V where
  closed i := (V i).closed_of_finiteDimensional
  ne_bot := ne_bot
  stable := stable
  irreducible := irreducible
  orth := isOrtho_of_irreducible stable irreducible noniso
  dense := dense
  noniso := noniso

private theorem copy_mem {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] (Φ : E ≃ₗᵢ[ℂ] E') {W : Submodule ℂ E} {x : E} (hx : x ∈ W) : Φ x ∈ W.comap (Φ.symm.toLinearEquiv : E' →ₗ[ℂ] E) := by
  change Φ.symm (Φ x) ∈ W; rwa [Φ.symm_apply_apply]

/-- A subspace and its isometric copy. -/
private noncomputable def copy {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] (Φ : E ≃ₗᵢ[ℂ] E') (W : Submodule ℂ E) : W ≃L[ℂ] W.comap (Φ.symm.toLinearEquiv : E' →ₗ[ℂ] E) where
  toFun x := ⟨Φ x, copy_mem Φ x.2⟩
  invFun y := ⟨Φ.symm y, y.2⟩
  map_add' x y := Subtype.ext (map_add Φ (x : E) y)
  map_smul' c x := Subtype.ext (map_smul Φ c (x : E))
  left_inv x := Subtype.ext (Φ.symm_apply_apply x)
  right_inv y := Subtype.ext (Φ.apply_symm_apply y)
  continuous_toFun := (Φ.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The parts may be numbered in another way. -/
public theorem comp_equiv (h : IsMultiplicityFree U V) {κ : Type*} (σ : κ ≃ ι) : IsMultiplicityFree U (V ∘ σ) where
  closed k := h.closed (σ k)
  ne_bot k := h.ne_bot (σ k)
  stable k := h.stable (σ k)
  irreducible k := h.irreducible (σ k)
  orth k k' hk := h.orth _ _ (σ.injective.ne hk)
  dense := by rw [← h.dense]; congr 1; exact σ.iSup_comp (g := V)
  noniso k k' hT := σ.injective (h.noniso _ _ hT)

/-- A decomposition carries over to an isometric copy of the space in which the isometries act in the same way. -/
public theorem transport (h : IsMultiplicityFree U V) {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E'] (Φ : E ≃ₗᵢ[ℂ] E') {U' : G → E' →ₗᵢ[ℂ] E'} (hU : ∀ a x, Φ (U a x) = U' a (Φ x)) :
    IsMultiplicityFree U' fun i => (V i).comap (Φ.symm.toLinearEquiv : E' →ₗ[ℂ] E) := by
  have hU' (a : G) (y : E') : Φ.symm (U' a y) = U a (Φ.symm y) := by
    rw [Φ.symm_apply_eq, hU, Φ.apply_symm_apply]
  have mem (i) (y : E') : y ∈ (V i).comap (Φ.symm.toLinearEquiv : E' →ₗ[ℂ] E) ↔ Φ.symm y ∈ V i := Iff.rfl
  refine ⟨fun i => (h.closed i).preimage Φ.symm.continuous, fun i hb => ?_, fun i a y hy => ?_, fun i W hW cW sW => ?_, fun i j hij => ?_, ?_, fun i j hT => ?_⟩
  · obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 (h.ne_bot i)
    have : Φ x ∈ (V i).comap (Φ.symm.toLinearEquiv : E' →ₗ[ℂ] E) := by rw [mem, Φ.symm_apply_apply]; exact hx
    rw [hb, Submodule.mem_bot, map_eq_zero_iff Φ Φ.injective] at this
    exact x0 this
  · rw [mem, hU']; exact h.stable i a _ hy
  · have back (y : E') : y ∈ W ↔ Φ.symm y ∈ W.comap (Φ.toLinearEquiv : E →ₗ[ℂ] E') := by
      change _ ↔ Φ (Φ.symm y) ∈ W; rw [Φ.apply_symm_apply]
    rcases h.irreducible i (W.comap (Φ.toLinearEquiv : E →ₗ[ℂ] E')) (fun x hx => by
      have := hW (show Φ x ∈ W from hx); rwa [mem, Φ.symm_apply_apply] at this) (cW.preimage Φ.continuous) (fun a x hx => by
      change Φ (U a x) ∈ W; rw [hU]; exact sW a _ hx) with e | e
    · refine Or.inl ((Submodule.eq_bot_iff _).2 fun y hy => ?_)
      rw [back, e, Submodule.mem_bot] at hy
      exact (map_eq_zero_iff Φ.symm Φ.symm.injective).1 hy
    · refine Or.inr (Submodule.ext fun y => ?_)
      rw [back, e, mem]
  · refine Submodule.isOrtho_iff_inner_eq.2 fun x hx y hy => ?_
    rw [← Φ.symm.inner_map_map]; exact (h.orth i j hij).inner_eq hx hy
  · refine Submodule.eq_top_iff'.2 fun y => ?_
    have d : Φ.symm y ∈ closure ((⨆ i, V i : Submodule ℂ E) : Set E) := by
      have : Φ.symm y ∈ (⨆ i, V i).topologicalClosure := by rw [h.dense]; trivial
      exact this
    have m := image_closure_subset_closure_image Φ.continuous ⟨_, d, Φ.apply_symm_apply y⟩
    refine closure_mono ?_ m
    rintro _ ⟨x, hx, rfl⟩
    have : ⨆ i, V i ≤ (⨆ i, (V i).comap (Φ.symm.toLinearEquiv : E' →ₗ[ℂ] E)).comap (Φ.toLinearEquiv : E →ₗ[ℂ] E') := iSup_le fun i x hx => by
      refine Submodule.mem_iSup_of_mem i ?_
      change Φ.symm (Φ x) ∈ V i; rwa [Φ.symm_apply_apply]
    exact this hx
  · obtain ⟨T, hT⟩ := hT
    let c (i) := copy Φ (V i)
    refine h.noniso i j ⟨((c i).trans T).trans (c j).symm, fun a (x y : V i) hxy => ?_⟩
    have := hT a (c i x) (c i y) (by change U' a (Φ x) = Φ y; rw [← hU, hxy])
    change U a (Φ.symm (T (c i x))) = Φ.symm (T (c i y))
    rw [← hU', this]

/-- Two operators that agree on each part are equal. -/
public theorem ext_of_parts (h : IsMultiplicityFree U V) {A B : E →L[ℂ] E} (e : ∀ i, ∀ x ∈ V i, A x = B x) : A = B := by
  have l : ⨆ i, V i ≤ LinearMap.eqLocus A.toLinearMap B.toLinearMap := iSup_le fun i x hx => e i x hx
  have c : IsClosed (LinearMap.eqLocus A.toLinearMap B.toLinearMap : Set E) := isClosed_eq A.continuous B.continuous
  have t := Submodule.topologicalClosure_minimal _ l c
  rw [h.dense] at t
  ext x; exact t (Submodule.mem_top (x := x))

private theorem eq_zero_of_orth (h : IsMultiplicityFree U V) {x : E} (o : ∀ i, x ∈ (V i)ᗮ) : x = 0 := by
  have b := Submodule.topologicalClosure_eq_top_iff.1 h.dense
  rw [← Submodule.mem_bot ℂ, ← b, ← Submodule.iInf_orthogonal]
  exact (Submodule.mem_iInf _).2 o

variable [∀ i, FiniteDimensional ℂ (V i)]

private theorem eq_bot_of_map {K : Submodule ℂ E} {W : Submodule ℂ K} (h : W.map K.subtype = ⊥) : W = ⊥ := Submodule.map_injective_of_injective K.subtype_injective (by rw [h, Submodule.map_bot])

/-- The projection on a part commutes with the isometries. -/
private theorem proj_comm (h : IsMultiplicityFree U V) (j : ι) (a : G) (x : E) : (V j).starProjection (U a x) = U a ((V j).starProjection x) := by
  have : (V j).starProjection ∘L (U a).toContinuousLinearMap = (U a).toContinuousLinearMap ∘L (V j).starProjection := by
    refine h.ext_of_parts fun i x hx => ?_
    change (V j).starProjection (U a x) = U a ((V j).starProjection x)
    by_cases hij : i = j
    · subst hij
      rw [Submodule.starProjection_eq_self_iff.2 hx, Submodule.starProjection_eq_self_iff.2 (h.stable i a x hx)]
    · have z {y : E} (hy : y ∈ V i) : (V j).starProjection y = 0 := by
        rw [Submodule.starProjection_apply_eq_zero_iff]; exact (h.orth i j hij) hy
      rw [z hx, z (h.stable i a x hx), map_zero]
  exact DFunLike.congr_fun this x

/-- **Schur's lemma, for a whole decomposition.** An operator that commutes with the isometries acts on each part as a number. -/
public theorem exists_scalar (h : IsMultiplicityFree U V) {A : E →L[ℂ] E} (hA : ∀ a x, A (U a x) = U a (A x)) (i : ι) : ∃ c : ℂ, ∀ x ∈ V i, A x = c • x := by
  -- from one part to another
  let T (j : ι) : V i →ₗ[ℂ] V j := LinearMap.codRestrict (V j) (((V j).starProjection ∘L A).toLinearMap ∘ₗ (V i).subtype) fun x => Submodule.starProjection_apply_mem _ _
  have Tv (j) (x : V i) : (T j x : E) = (V j).starProjection (A x) := rfl
  have Tc (j a) (x y : V i) (hxy : U a x = y) : U a (T j x) = T j y := by rw [Tv, Tv, ← h.proj_comm, ← hA, hxy]
  have cross (j) (hj : j ≠ i) (x : V i) : (V j).starProjection (A x) = 0 := by
    have cl {W : Submodule ℂ E} [FiniteDimensional ℂ W] : IsClosed (W : Set E) := W.closed_of_finiteDimensional
    have k := h.irreducible i ((LinearMap.ker (T j)).map (V i).subtype) (Submodule.map_subtype_le _ _) cl (by
      rintro a _ ⟨x, hx, rfl⟩
      refine ⟨⟨U a x, h.stable i a x x.2⟩, ?_, rfl⟩
      have := Tc j a x ⟨U a x, h.stable i a x x.2⟩ rfl
      rw [LinearMap.mem_ker.1 hx, Submodule.coe_zero, map_zero] at this
      exact LinearMap.mem_ker.2 (Subtype.ext this.symm))
    have r := h.irreducible j ((LinearMap.range (T j)).map (V j).subtype) (Submodule.map_subtype_le _ _) cl (by
      rintro a _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨U a x, h.stable i a x x.2⟩, rfl⟩, (Tc j a x _ rfl).symm⟩)
    have z : LinearMap.range (T j) = ⊥ → (V j).starProjection (A x) = 0 := fun b => by
      rw [← Tv, LinearMap.range_eq_bot.1 b]; rfl
    rcases r with r | r
    · exact z (eq_bot_of_map r)
    rcases k with k | k
    · exfalso
      have k' := eq_bot_of_map k
      have r' : LinearMap.range (T j) = ⊤ := Submodule.map_injective_of_injective (V j).subtype_injective (by rw [r, Submodule.map_top, Submodule.range_subtype])
      let e := LinearEquiv.ofBijective (T j) ⟨LinearMap.ker_eq_bot.1 k', LinearMap.range_eq_top.1 r'⟩
      exact hj (h.noniso i j ⟨e.toContinuousLinearEquiv, fun a x y hxy => Tc j a x y hxy⟩).symm
    · have k' : LinearMap.ker (T j) = ⊤ := Submodule.map_injective_of_injective (V i).subtype_injective (by rw [k, Submodule.map_top, Submodule.range_subtype])
      exact z (LinearMap.range_eq_bot.2 (LinearMap.ker_eq_top.1 k'))
  have mem (x : E) (hx : x ∈ V i) : A x ∈ V i := by
    have : A x - (V i).starProjection (A x) = 0 := h.eq_zero_of_orth fun j => by
      by_cases hj : j = i
      · subst hj; exact Submodule.sub_starProjection_mem_orthogonal _
      · refine Submodule.sub_mem _ ((Submodule.starProjection_apply_eq_zero_iff (V j)).1 (cross j hj ⟨x, hx⟩)) ?_
        exact (h.orth i j (Ne.symm hj)) (Submodule.starProjection_apply_mem _ _)
    rw [sub_eq_zero] at this; rw [this]; exact Submodule.starProjection_apply_mem _ _
  -- an eigenvalue
  let B : Module.End ℂ (V i) := A.toLinearMap.restrict mem
  have : Nontrivial (V i) := Submodule.nontrivial_iff_ne_bot.2 (h.ne_bot i)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue B
  refine ⟨c, fun x hx => ?_⟩
  have key := h.irreducible i ((Module.End.eigenspace B c).map (V i).subtype) (Submodule.map_subtype_le _ _) (Submodule.closed_of_finiteDimensional _) (by
    rintro a _ ⟨x, hx, rfl⟩
    refine ⟨⟨U a x, h.stable i a x x.2⟩, Module.End.mem_eigenspace_iff.2 (Subtype.ext ?_), rfl⟩
    have := congrArg (Subtype.val) (Module.End.mem_eigenspace_iff.1 hx)
    change A (U a x) = c • U a x
    change A x = c • (x : E) at this
    rw [hA, this, map_smul])
  rcases key with key | key
  · exact absurd (eq_bot_of_map key) hc
  · rw [← key] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hy)

/-- **The eigenspaces are sums of whole parts.** An operator that commutes with the isometries has one number `l i` for each part, and its eigenspace for `c` is the closed sum of the parts with `l i = c`. If the operator is self-adjoint, the numbers are real. -/
public theorem exists_eigenvalues (h : IsMultiplicityFree U V) {A : E →L[ℂ] E} (hA : ∀ a x, A (U a x) = U a (A x)) :
    ∃ l : ι → ℂ, (∀ i, ∀ x ∈ V i, A x = l i • x) ∧ (∀ c, Module.End.eigenspace (A : E →ₗ[ℂ] E) c = (⨆ i, ⨆ _ : l i = c, V i).topologicalClosure) ∧
      ((A : E →ₗ[ℂ] E).IsSymmetric → ∀ i, conj (l i) = l i) := by
  choose l hl using fun i => h.exists_scalar hA i
  have me {c : ℂ} {x : E} : x ∈ Module.End.eigenspace (A : E →ₗ[ℂ] E) c ↔ A x = c • x := Module.End.mem_eigenspace_iff
  refine ⟨l, hl, fun c => le_antisymm (fun x hx => ?_) (Submodule.topologicalClosure_minimal _ (iSup₂_le fun i hi x hx => me.2 (hi ▸ hl i x hx)) ?_), fun s i => ?_⟩
  · -- the parts of an eigenvector that belong to other numbers are zero
    have p (i) (hi : l i ≠ c) : (V i).starProjection x = 0 := by
      have a : A ((V i).starProjection x) = (V i).starProjection (A x) := by
        have : A ∘L (V i).starProjection = (V i).starProjection ∘L A := h.ext_of_parts fun j y hy => by
          change A ((V i).starProjection y) = (V i).starProjection (A y)
          rw [hl j y hy, map_smul]
          by_cases hij : j = i
          · subst hij; rw [Submodule.starProjection_eq_self_iff.2 hy, hl j y hy]
          · rw [(Submodule.starProjection_apply_eq_zero_iff (V i)).2 (h.orth j i hij hy), map_zero, smul_zero]
        exact DFunLike.congr_fun this x
      rw [hl i _ (Submodule.starProjection_apply_mem _ _), me.1 hx, map_smul, ← sub_eq_zero, ← sub_smul] at a
      exact (smul_eq_zero.1 a).resolve_left (sub_ne_zero.2 hi)
    set W := (⨆ i, ⨆ _ : l i = c, V i).topologicalClosure with hW
    have cW : IsClosed (W : Set E) := Submodule.isClosed_topologicalClosure _
    have : CompleteSpace W := cW.completeSpace_coe
    have z : x - W.starProjection x = 0 := h.eq_zero_of_orth fun i => by
      by_cases hi : l i = c
      · have le : V i ≤ W := (le_iSup₂_of_le (f := fun i (_ : l i = c) => V i) i hi le_rfl).trans (Submodule.le_topologicalClosure _)
        exact Submodule.orthogonal_le le (Submodule.sub_starProjection_mem_orthogonal _)
      · refine Submodule.sub_mem _ ((Submodule.starProjection_apply_eq_zero_iff _).1 (p i hi)) ?_
        have le : W ≤ (V i)ᗮ := Submodule.topologicalClosure_minimal _ (iSup₂_le fun j hj => h.orth j i fun e => hi (e ▸ hj)) (Submodule.isClosed_orthogonal _)
        exact le (Submodule.starProjection_apply_mem _ _)
    rw [sub_eq_zero] at z; rw [z]; exact Submodule.starProjection_apply_mem _ _
  · have : (Module.End.eigenspace (A : E →ₗ[ℂ] E) c : Set E) = {x | A x = c • x} := by ext x; exact me
    rw [this]; exact isClosed_eq A.continuous (continuous_const_smul c)
  · obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 (h.ne_bot i)
    have := s x x
    change ⟪A x, x⟫_ℂ = ⟪x, A x⟫_ℂ at this
    rw [hl i x hx, inner_smul_left, inner_smul_right] at this
    exact mul_right_cancel₀ (inner_self_ne_zero.2 x0) this

/-- **Operators that commute with the isometries commute with each other.** -/
public theorem comm (h : IsMultiplicityFree U V) {A B : E →L[ℂ] E} (hA : ∀ a x, A (U a x) = U a (A x)) (hB : ∀ a x, B (U a x) = U a (B x)) (x : E) : A (B x) = B (A x) := by
  have : A ∘L B = B ∘L A := h.ext_of_parts fun i x hx => by
    obtain ⟨a, ha⟩ := h.exists_scalar hA i
    obtain ⟨b, hb⟩ := h.exists_scalar hB i
    change A (B x) = B (A x)
    rw [ha x hx, hb x hx, map_smul, map_smul, ha x hx, hb x hx, smul_comm]
  exact DFunLike.congr_fun this x

/-- What no isometry moves is one line at most. -/
public theorem fixed_parallel (h : IsMultiplicityFree U V) {u w : E} (hu : ∀ a, U a u = u) (hw : ∀ a, U a w = w) (w1 : ‖w‖ = 1) : u = ⟪w, u⟫_ℂ • w := by
  have c (v : E) (hv : ∀ a, U a v = v) (a : G) (x : E) : (innerSL ℂ w).smulRight v (U a x) = U a ((innerSL ℂ w).smulRight v x) := by
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul, hv a]
    rw [← (U a).inner_map_map w x, hw a]
  have := h.comm (c u hu) (c w hw) w
  have ww : ⟪w, w⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, w1]; simp
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, ww, one_smul] at this
  exact this

/-- A bound on the form of `A`, checked on each part, holds for everything that is orthogonal to the other parts. -/
public theorem form_le (h : IsMultiplicityFree U V) {A : E →L[ℂ] E} (hA : ∀ a x, A (U a x) = U a (A x)) {S : Finset ι} {t : ℝ} (small : ∀ i ∉ S, ∀ x ∈ V i, (⟪x, A x⟫_ℂ).re ≤ t * ‖x‖ ^ 2) {g : E} (hg : ∀ i ∈ S, g ∈ (V i)ᗮ) :
    (⟪g, A g⟫_ℂ).re ≤ t * ‖g‖ ^ 2 := by
  have hs : IsHilbertSum ℂ (fun i => V i) fun i => (V i).subtypeₗᵢ :=
    .mkInternal V (OrthogonalFamily.of_pairwise fun i j hij => h.orth i j hij) h.dense.ge
  set w := hs.linearIsometryEquiv g with hw
  have sum : HasSum (fun i => (w i : E)) g := by
    have := hs.hasSum_linearIsometryEquiv_symm w
    rw [hw, LinearIsometryEquiv.symm_apply_apply] at this
    exact this
  -- the inner product with a part reads the component
  have comp (i) (v : E) (hv : v ∈ V i) : ⟪g, v⟫_ℂ = ⟪(w i : E), v⟫_ℂ := by
    have a := (innerSL ℂ v).hasSum sum
    have b := hasSum_single (f := fun j => ⟪v, (w j : E)⟫_ℂ) i fun j hj => (h.orth i j (Ne.symm hj)).inner_eq hv (w j).2
    have := a.unique b
    simp only [innerSL_apply_apply] at this
    rw [← inner_conj_symm, this, inner_conj_symm]
  have form := (innerSL ℂ g).hasSum (A.hasSum sum)
  have norm := (innerSL ℂ g).hasSum sum
  have f' := Complex.reCLM.hasSum form
  have n' := (Complex.reCLM.hasSum norm).mul_left t
  simp only [innerSL_apply_apply, Complex.reCLM_apply] at f' n'
  have gg : (⟪g, g⟫_ℂ).re = ‖g‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) g
  rw [gg] at n'
  refine hasSum_le (fun i => ?_) f' n'
  obtain ⟨c, hc⟩ := h.exists_scalar hA i
  have wi : (⟪(w i : E), (w i : E)⟫_ℂ).re = ‖(w i : E)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [comp i (A (w i)) (by rw [hc _ (w i).2]; exact (V i).smul_mem c (w i).2), comp i (w i) (w i).2, wi]
  by_cases hi : i ∈ S
  · have : (w i : E) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), ← comp i (w i) (w i).2]
      exact (Submodule.mem_orthogonal' _ _).1 (hg i hi) _ (w i).2
    simp [this]
  · exact small i hi _ (w i).2

end IsMultiplicityFree
end

/-! ### Kernels that the symmetries do not change -/

section
variable {X : Type*} [MeasurableSpace X] {π : Measure X} {G ι : Type*} {φ : G → X → X} {V : ι → Submodule ℂ (Lp ℂ 2 π)}

/-- Bounded measurable functions of two inputs that no symmetry changes, up to null sets. -/
@[expose] public def InvariantKernels (φ : G → X → X) (π : Measure X) : Set (X → X → ℂ) :=
  {κ | Measurable (Function.uncurry κ) ∧ (∃ C, ∀ x y, ‖κ x y‖ ≤ C) ∧ ∀ a, ∀ᵐ q ∂π.prod π, κ (φ a q.1) (φ a q.2) = κ q.1 q.2}

/-- The symmetry `φ a` moves functions: it sends `g` to `g ∘ φ a`. -/
public noncomputable abbrev moves (hφ : ∀ a, MeasurePreserving (φ a) π π) (a : G) : Lp ℂ 2 π →ₗᵢ[ℂ] Lp ℂ 2 π := Lp.compMeasurePreservingₗᵢ ℂ (φ a) (hφ a)

private theorem moves_ae (hφ : ∀ a, MeasurePreserving (φ a) π π) (a : G) (g : Lp ℂ 2 π) : moves hφ a g =ᵐ[π] fun x => g (φ a x) := Lp.coeFn_compMeasurePreserving g (hφ a)

private theorem integral_moves [SFinite π] {T : X → X} (hT : MeasurePreserving T π π) {g : X → ℂ} (hg : AEStronglyMeasurable g π) : ∫ x, g (T x) ∂π = ∫ x, g x ∂π := by
  have h := integral_map (μ := π) hT.measurable.aemeasurable (f := g) (by rw [hT.map_eq]; exact hg)
  rw [hT.map_eq] at h; exact h.symm

variable [IsProbabilityMeasure π]

/-- An invariant kernel commutes with the symmetries. -/
public theorem kernelOperator_moves (hφ : ∀ a, MeasurePreserving (φ a) π π) {κ : X → X → ℂ} (hm : Measurable (Function.uncurry κ)) {C : ℝ} (hC : ∀ x y, ‖κ x y‖ ≤ C) (inv : ∀ a, ∀ᵐ q ∂π.prod π, κ (φ a q.1) (φ a q.2) = κ q.1 q.2) (a : G) (g : Lp ℂ 2 π) :
    kernelOperator (π := π) hm hC (moves hφ a g) = moves hφ a (kernelOperator hm hC g) := by
  apply Lp.ext
  have r := (hφ a).quasiMeasurePreserving.ae_eq_comp (kernelOperator_apply (π := π) hm hC g)
  filter_upwards [kernelOperator_apply (π := π) hm hC (moves hφ a g), moves_ae hφ a (kernelOperator hm hC g), r, Measure.ae_ae_of_ae_prod (inv a)] with x h1 h2 h3 h4
  simp only [Function.comp] at h3
  rw [h1, h2, h3]
  simp only [applyKernel]
  rw [← integral_moves (hφ a) (g := fun y => κ (φ a x) y * g y) ((hm.comp measurable_prodMk_left).mul (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [h4, moves_ae hφ a g] with y k1 k2
  rw [k1, k2]

/-- **In a decomposition without repetition the invariant kernels commute.** -/
public theorem kernelAlgebra_invariantKernels [∀ i, FiniteDimensional ℂ (V i)] (hφ : ∀ a, MeasurePreserving (φ a) π π) (h : IsMultiplicityFree (moves hφ) V) : KernelAlgebra π (InvariantKernels φ π) where
  meas _ h := h.1
  bdd _ h := h.2.1
  one := ⟨measurable_const, ⟨1, fun _ _ => by simp⟩, fun _ => .of_forall fun _ => rfl⟩
  comm κ hκ l hl g hg b := by
    obtain ⟨mκ, ⟨C, hC⟩, iκ⟩ := hκ
    obtain ⟨ml, ⟨D, hD⟩, il⟩ := hl
    obtain ⟨B, hB⟩ := b
    have g2 : MemLp g 2 π := memLp_of_bdd hg hB
    have c := h.comm (kernelOperator_moves hφ mκ hC iκ) (kernelOperator_moves hφ ml hD il) g2.toLp
    have two {κ l : X → X → ℂ} (mκ : Measurable (Function.uncurry κ)) {C : ℝ} (hC : ∀ x y, ‖κ x y‖ ≤ C) (ml : Measurable (Function.uncurry l)) {D : ℝ} (hD : ∀ x y, ‖l x y‖ ≤ D) :
        kernelOperator (π := π) mκ hC (kernelOperator ml hD g2.toLp) =ᵐ[π] applyKernel π κ (applyKernel π l g) := by
      refine (kernelOperator_apply mκ hC _).trans (.of_forall fun x => integral_congr_ae ?_)
      filter_upwards [kernelOperator_apply (π := π) ml hD g2.toLp] with y hy
      rw [hy]; congr 1
      exact integral_congr_ae (by filter_upwards [g2.coeFn_toLp] with z hz; rw [hz])
    refine (two mκ hC ml hD).symm.trans ?_
    rw [c]; exact two ml hD mκ hC
  comp κ hκ l hl := by
    obtain ⟨mκ, ⟨C, hC⟩, iκ⟩ := hκ
    obtain ⟨ml, ⟨D, hD⟩, il⟩ := hl
    refine ⟨?_, ⟨C * D, fun x y => ?_⟩, fun a => ?_⟩
    · have m : Measurable fun q : (X × X) × X => κ q.1.1 q.2 * l q.2 q.1.2 :=
        (mκ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul (ml.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      exact (StronglyMeasurable.integral_prod_right (f := fun (q : X × X) z => κ q.1 z * l z q.2) m.stronglyMeasurable).measurable
    · have := norm_integral_le_of_norm_le_const (μ := π) (f := fun z => κ x z * l z y) (C := C * D) (.of_forall fun z => by
        rw [norm_mul]; exact mul_le_mul (hC x z) (hD z y) (norm_nonneg _) ((norm_nonneg _).trans (hC x z)))
      simpa only [probReal_univ, mul_one] using this
    · have sw : ∀ᵐ y ∂π, ∀ᵐ z ∂π, l (φ a z) (φ a y) = l z y := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (il a))
      have h1 := Measure.quasiMeasurePreserving_fst (μ := π) (ν := π) |>.ae (Measure.ae_ae_of_ae_prod (iκ a))
      have h2 := Measure.quasiMeasurePreserving_snd (μ := π) (ν := π) |>.ae sw
      filter_upwards [h1, h2] with q k1 k2
      rw [← integral_moves (hφ a) (g := fun z => κ (φ a q.1) z * l z (φ a q.2)) ((mκ.comp measurable_prodMk_left).mul (ml.comp measurable_prodMk_right)).aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [k1, k2] with z j1 j2
      rw [j1, j2]

/-- **What no symmetry changes is constant.** The constants are one part, and no other part looks like them. -/
public theorem exists_ae_const [∀ i, FiniteDimensional ℂ (V i)] (hφ : ∀ a, MeasurePreserving (φ a) π π) (h : IsMultiplicityFree (moves hφ) V) {F : X → ENNReal} (mF : Measurable F) (inv : ∀ a, ∀ᵐ x ∂π, F (φ a x) = F x) : ∃ c, F =ᵐ[π] fun _ => c := by
  let u : X → ℂ := fun x => ((1 + F x)⁻¹.toReal : ℂ)
  have le1 (x) : (1 + F x)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 le_self_add
  have mu : Measurable u := Complex.measurable_ofReal.comp ((measurable_const.add mF).inv.ennreal_toReal)
  have u2 : MemLp u 2 π := memLp_of_bdd (C := 1) mu fun x => by
    simp only [u, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact le1 x)
  have o2 : MemLp (fun _ : X => (1 : ℂ)) 2 π := memLp_const 1
  have fix {g : X → ℂ} (g2 : MemLp g 2 π) (hg : ∀ a, ∀ᵐ x ∂π, g (φ a x) = g x) (a : G) : moves hφ a g2.toLp = g2.toLp := by
    apply Lp.ext
    filter_upwards [moves_ae hφ a g2.toLp, (hφ a).quasiMeasurePreserving.ae_eq_comp g2.coeFn_toLp, g2.coeFn_toLp, hg a] with x h1 h2 h3 h4
    simp only [Function.comp] at h2
    rw [h1, h2, h3, h4]
  have n1 : ‖o2.toLp‖ = 1 := by
    rw [Lp.norm_toLp, eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero π)]; simp
  have := h.fixed_parallel (fix u2 fun a => by filter_upwards [inv a] with x hx; simp only [u, hx]) (fix o2 fun a => .of_forall fun _ => rfl) n1
  set c : ℂ := ⟪o2.toLp, u2.toLp⟫_ℂ
  have cu : ∀ᵐ x ∂π, u x = c := by
    filter_upwards [u2.coeFn_toLp, o2.coeFn_toLp, Lp.coeFn_smul c o2.toLp] with x h1 h2 h3
    rw [← h1, this, h3, Pi.smul_apply, h2, smul_eq_mul, mul_one]
  obtain ⟨x0, hx0⟩ := cu.exists
  refine ⟨F x0, ?_⟩
  filter_upwards [cu] with x hx
  have e := hx.trans hx0.symm
  simp only [u, Complex.ofReal_inj] at e
  have := (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top ENNReal.one_ne_top (le1 x)) (ne_top_of_le_ne_top ENNReal.one_ne_top (le1 x0))).1 e
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 (inv_injective this)

/-- The span of finitely many parts has a basis of bounded functions, and its projection is an invariant kernel. -/
private theorem exists_bounded_basis [∀ i, FiniteDimensional ℂ (V i)] (hφ : ∀ a, MeasurePreserving (φ a) π π) (h : IsMultiplicityFree (moves hφ) V) (S : Finset ι) {r : ℕ} (e : OrthonormalBasis (Fin r) ℂ (S.sup V : Submodule ℂ (Lp ℂ 2 π))) :
    ∃ e' : Fin r → X → ℂ, (∀ j, e' j =ᵐ[π] ((e j : Lp ℂ 2 π) : X → ℂ)) ∧ BoundedOrthonormal π e' ∧ projection e' ∈ InvariantKernels φ π := by
  have st (a : G) (x : Lp ℂ 2 π) (hx : x ∈ S.sup V) : moves hφ a x ∈ S.sup V := by
    have : S.sup V ≤ (S.sup V).comap (moves hφ a).toLinearMap := Finset.sup_le fun i hi x hx => (Finset.le_sup (f := V) hi) (h.stable i a x hx)
    exact this hx
  -- a symmetry turns the basis
  have turn (a : G) : ∃ O : Fin r → Fin r → ℂ, (∀ l l', ∑ j, O j l * conj (O j l') = if l = l' then 1 else 0) ∧ ∀ᵐ x ∂π, ∀ j, (e j : Lp ℂ 2 π) (φ a x) = ∑ l, O j l * (e l : Lp ℂ 2 π) x := by
    let m : Fin r → (S.sup V : Submodule ℂ (Lp ℂ 2 π)) := fun j => ⟨moves hφ a (e j), st a _ (e j).2⟩
    have mo : Orthonormal ℂ m := by
      rw [orthonormal_iff_ite]; intro i j
      have := orthonormal_iff_ite.1 e.orthonormal i j
      rw [← this]; exact (moves hφ a).inner_map_map _ _
    have card : Fintype.card (Fin r) = Module.finrank ℂ (S.sup V : Submodule ℂ (Lp ℂ 2 π)) := (Module.finrank_eq_card_basis e.toBasis).symm
    let b := OrthonormalBasis.mk mo (by
      have : Nonempty (Fin r) ∨ IsEmpty (Fin r) := (isEmpty_or_nonempty _).symm
      rw [mo.linearIndependent.span_eq_top_of_card_eq_finrank' card])
    refine ⟨fun j l => ⟪e l, m j⟫_ℂ, fun l l' => ?_, ?_⟩
    · have := b.sum_inner_mul_inner (e l) (e l')
      rw [orthonormal_iff_ite.1 e.orthonormal l l'] at this
      rw [← this]
      refine sum_congr rfl fun j _ => ?_
      rw [inner_conj_symm]; simp only [b, OrthonormalBasis.coe_mk]
    · refine ae_all_iff.2 fun j => ?_
      have ex : (moves hφ a (e j) : Lp ℂ 2 π) = ∑ l, ⟪e l, m j⟫_ℂ • (e l : Lp ℂ 2 π) := by
        have := congrArg Subtype.val (e.sum_repr (m j))
        simp only [Submodule.coe_sum, Submodule.coe_smul, e.repr_apply_apply] at this
        exact this.symm
      have sm : ∀ᵐ x ∂π, ∀ l, (⟪e l, m j⟫_ℂ • (e l : Lp ℂ 2 π) : Lp ℂ 2 π) x = ⟪e l, m j⟫_ℂ * (e l : Lp ℂ 2 π) x := ae_all_iff.2 fun l => by
        filter_upwards [Lp.coeFn_smul (⟪e l, m j⟫_ℂ) (e l : Lp ℂ 2 π)] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
      filter_upwards [moves_ae hφ a (e j : Lp ℂ 2 π), Lp.coeFn_finsetSum (E := ℂ) (p := 2) (μ := π) univ fun l => ⟪e l, m j⟫_ℂ • (e l : Lp ℂ 2 π), sm] with x h1 h2 h3
      rw [← h1, ex, h2, Finset.sum_apply]; exact sum_congr rfl fun l _ => h3 l
  have pt (a : G) : ∃ N : Set X, (∀ᵐ x ∂π, x ∈ N) ∧ ∀ x ∈ N, ∀ y ∈ N, ∑ j, (e j : Lp ℂ 2 π) (φ a x) * conj ((e j : Lp ℂ 2 π) (φ a y)) = ∑ j, (e j : Lp ℂ 2 π) x * conj ((e j : Lp ℂ 2 π) y) := by
    obtain ⟨O, hO, hx⟩ := turn a
    refine ⟨_, hx, fun x h1 y h2 => ?_⟩
    calc _ = ∑ j, (∑ l, O j l * (e l : Lp ℂ 2 π) x) * ∑ l', conj (O j l') * conj ((e l' : Lp ℂ 2 π) y) := sum_congr rfl fun j _ => by rw [h1 j, h2 j, map_sum]; simp only [map_mul]
      _ = ∑ l, ∑ l', (∑ j, O j l * conj (O j l')) * ((e l : Lp ℂ 2 π) x * conj ((e l' : Lp ℂ 2 π) y)) := by
        refine (sum_congr rfl fun j _ => sum_mul_sum _ _ _ _).trans ?_
        rw [sum_comm]; refine sum_congr rfl fun l _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun l' _ => ?_
        rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
      _ = _ := by simp [hO]
  -- the size at a point is the same at almost every point
  have me (j) : Measurable ((e j : Lp ℂ 2 π) : X → ℂ) := (Lp.stronglyMeasurable _).measurable
  let F : X → ENNReal := fun x => ENNReal.ofReal (∑ j, ‖(e j : Lp ℂ 2 π) x‖ ^ 2)
  have mF : Measurable F := (Finset.measurable_sum _ fun j _ => (me j).norm.pow_const 2).ennreal_ofReal
  obtain ⟨c, hc⟩ := exists_ae_const hφ h mF fun a => by
    obtain ⟨N, hN, hx⟩ := pt a
    filter_upwards [hN] with x hxN
    have := congrArg Complex.re (hx x hxN x hxN)
    simp only [Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at this
    simp only [F, this]
  classical
  have mG : MeasurableSet {x | F x = c} := measurableSet_eq_fun mF measurable_const
  let e' : Fin r → X → ℂ := fun j x => if F x = c then (e j : Lp ℂ 2 π) x else 0
  have ae (j) : e' j =ᵐ[π] ((e j : Lp ℂ 2 π) : X → ℂ) := by filter_upwards [hc] with x hx; simp only [e', hx, if_true]
  have me' (j) : Measurable (e' j) := Measurable.ite mG (me j) measurable_const
  have be' (j x) : ‖e' j x‖ ≤ √c.toReal := by
    by_cases hx : F x = c
    · simp only [e', hx, if_true]
      refine Real.le_sqrt_of_sq_le ?_
      rw [← hx, ENNReal.toReal_ofReal (sum_nonneg fun _ _ => sq_nonneg _)]
      exact single_le_sum (f := fun j => ‖(e j : Lp ℂ 2 π) x‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
    · simp only [e', hx, if_false, norm_zero]; exact Real.sqrt_nonneg _
  refine ⟨e', ae, ⟨me', ⟨_, be'⟩, fun i j => ?_⟩, ?_, ⟨∑ _j : Fin r, √c.toReal * √c.toReal, fun x y => ?_⟩, fun a => ?_⟩
  · have := orthonormal_iff_ite.1 e.orthonormal i j
    rw [← this, Submodule.coe_inner, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ae i, ae j] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  · exact Finset.measurable_sum (f := fun l (q : X × X) => e' l q.1 * conj (e' l q.2)) univ fun l _ => ((me' l).comp measurable_fst).mul (RCLike.continuous_conj.measurable.comp ((me' l).comp measurable_snd))
  · refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul (be' j x) (be' j y) (norm_nonneg _) (Real.sqrt_nonneg _)
  · obtain ⟨N, hN, hx⟩ := pt a
    have good : ∀ᵐ x ∂π, x ∈ N ∧ F x = c ∧ F (φ a x) = c := by
      filter_upwards [hN, hc, (hφ a).quasiMeasurePreserving.ae hc] with x h1 h2 h3
      exact ⟨h1, h2, h3⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae good, Measure.quasiMeasurePreserving_snd.ae good] with q h1 h2
    simp only [projection, e', h1.2.1, h1.2.2, h2.2.1, h2.2.2, if_true]
    exact hx _ h1.1 _ h2.1

end

/-! ### The estimate, for random functions -/

section
variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {G ι : Type*} {φ : G → X → X} {V : ι → Submodule ℂ (Lp ℂ 2 π)} {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Θ → X → ℂ} {Y : ℕ → Ω → Θ} {b : ℕ → ℝ}

/-- **Independent random functions with symmetric second moments.** The function number `i` is given by a random parameter `Y i`. It is square integrable on draws and inputs together, with total size at most `b i`. The symmetries change neither the second moments of two inputs nor the mean square at an input,
up to null sets of inputs. -/
public structure InvariantFactors (μ : Measure Ω) (f : ℕ → Θ → X → ℂ) (Y : ℕ → Ω → Θ) (φ : G → X → X) (π : Measure X) (b : ℕ → ℝ) : Prop where
  meas : ∀ i, Measurable (Function.uncurry (f i))
  param : ∀ i, Measurable (Y i)
  indep : iIndepFun Y μ
  memLp : ∀ i, MemLp (fun q : Ω × X => f i (Y i q.1) q.2) 2 (μ.prod π)
  size_le : ∀ i, ∫ q, ‖f i (Y i q.1) q.2‖ ^ 2 ∂μ.prod π ≤ b i
  inv : ∀ i a, ∀ᵐ q ∂π.prod π, secondMoment μ (fun ω => f i (Y i ω)) (φ a q.1) (φ a q.2) = secondMoment μ (fun ω => f i (Y i ω)) q.1 q.2
  diag : ∀ i a, ∀ᵐ x ∂π, ∫⁻ ω, ‖f i (Y i ω) (φ a x)‖ₑ ^ 2 ∂μ = ∫⁻ ω, ‖f i (Y i ω) x‖ₑ ^ 2 ∂μ

private theorem enorm_sq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem integral_sq_eq {α : Type*} [MeasurableSpace α] {ν : Measure α} {g : α → ℂ} (hg : AEStronglyMeasurable g ν) : ∫ x, ‖g x‖ ^ 2 ∂ν = (∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) (hg.norm.pow 2)]; simp only [enorm_sq]

private theorem memLp_of_lintegral {α : Type*} [MeasurableSpace α] {ν : Measure α} {g : α → ℂ} (hg : AEStronglyMeasurable g ν) (hf : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν ≠ ⊤) : MemLp g 2 ν := by
  rw [memLp_two_iff_integrable_sq_norm hg]
  simp only [enorm_sq] at hf
  exact (lintegral_ofReal_ne_top_iff_integrable (hg.norm.pow 2) (.of_forall fun _ => sq_nonneg _)).1 hf

/-- The form of the second moments. -/
private theorem form_eq {P : Ω → X → ℂ} {t : ℝ} (hP : BoundedSecondMoment μ P t) (g : Lp ℂ 2 π) :
    (⟪g, kernelOperator (π := π) hP.measurable_secondMoment hP.norm_secondMoment_le g⟫_ℂ).re = ∫ ω, ‖∫ x, P ω x * g x ∂π‖ ^ 2 ∂μ := by
  have mg := (Lp.stronglyMeasurable g).measurable
  have : ⟪g, kernelOperator (π := π) hP.measurable_secondMoment hP.norm_secondMoment_le g⟫_ℂ = ((∫ ω, ‖∫ x, P ω x * g x ∂π‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine Eq.trans (integral_congr_ae ?_) ((hP.integral_applyKernel mg (Lp.memLp g) mg (Lp.memLp g)).trans (integral_congr_ae (.of_forall fun ω => ?_)))
    · filter_upwards [kernelOperator_apply (π := π) hP.measurable_secondMoment hP.norm_secondMoment_le g] with x hx
      rw [hx, RCLike.inner_apply, mul_comm]
    · simp only
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this, Complex.ofReal_re]

/-- The factors may be changed on a null set of inputs, such that the mean squares are bounded at each input. -/
private theorem InvariantFactors.exists_bounded [∀ i, FiniteDimensional ℂ (V i)] (h : InvariantFactors μ f Y φ π b) (hφ : ∀ a, MeasurePreserving (φ a) π π) (hV : IsMultiplicityFree (moves hφ) V) :
    ∃ f' : ℕ → Θ → X → ℂ, (∀ i θ, f' i θ =ᵐ[π] f i θ) ∧ IndependentFactors μ f' Y b ∧ Compatible μ f' Y (InvariantKernels φ π) := by
  classical
  have mj (i) : Measurable fun q : Ω × X => f i (Y i q.1) q.2 := (h.meas i).comp (((h.param i).comp measurable_fst).prodMk measurable_snd)
  let m : ℕ → X → ENNReal := fun i x => ∫⁻ ω, ‖f i (Y i ω) x‖ₑ ^ 2 ∂μ
  have mm (i) : Measurable (m i) := ((mj i).enorm.pow_const 2).lintegral_prod_left'
  choose c hc using fun i => exists_ae_const hφ hV (mm i) (h.diag i)
  have cb (i) : c i ≤ ENNReal.ofReal (b i) := by
    have e : c i = ∫⁻ q : Ω × X, ‖f i (Y i q.1) q.2‖ₑ ^ 2 ∂μ.prod π := by
      rw [lintegral_prod_symm _ ((mj i).enorm.pow_const 2).aemeasurable]
      change _ = ∫⁻ x, m i x ∂π
      rw [lintegral_congr_ae (hc i)]; simp
    have ne : ∫⁻ q : Ω × X, ‖f i (Y i q.1) q.2‖ₑ ^ 2 ∂μ.prod π ≠ ⊤ := by
      simp only [enorm_sq]
      exact (lintegral_ofReal_ne_top_iff_integrable ((mj i).norm.pow_const 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _)).2 (h.memLp i).norm.integrable_sq
    have s := h.size_le i
    rw [integral_sq_eq (mj i).aestronglyMeasurable] at s
    rw [e, ← ENNReal.ofReal_toReal ne]; exact ENNReal.ofReal_le_ofReal s
  have b0 (i) : 0 ≤ b i := (integral_nonneg fun _ => sq_nonneg _).trans (h.size_le i)
  let f' : ℕ → Θ → X → ℂ := fun i θ x => if m i x = c i then f i θ x else 0
  have pt (i x) (hx : m i x = c i) (θ) : f' i θ x = f i θ x := by simp only [f', hx, if_true]
  have pt0 (i x) (hx : m i x ≠ c i) (θ) : f' i θ x = 0 := by simp only [f', hx, if_false]
  have sec (i x) : AEStronglyMeasurable (fun ω => f i (Y i ω) x) μ := ((mj i).comp measurable_prodMk_right).aestronglyMeasurable
  have h' : IndependentFactors μ f' Y b :=
    { meas := fun i => Measurable.ite (((mm i).comp measurable_snd) (measurableSet_singleton _)) (h.meas i) measurable_const
      param := h.param
      indep := h.indep
      memLp := fun i x => by
        by_cases hx : m i x = c i
        · simp only [pt i x hx]
          exact memLp_of_lintegral (sec i x) (by change m i x ≠ ⊤; rw [hx]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cb i))
        · simp only [pt0 i x hx]; exact memLp_const 0
      sq_le := fun i x => by
        by_cases hx : m i x = c i
        · simp only [pt i x hx]
          rw [integral_sq_eq (sec i x)]
          change (m i x).toReal ≤ _
          rw [hx]; exact ENNReal.toReal_le_of_le_ofReal (b0 i) (cb i)
        · simp only [pt0 i x hx]; simpa using b0 i }
  refine ⟨f', fun i θ => ?_, h', fun i κ hκ => ?_⟩
  · filter_upwards [hc i] with x hx using pt i x hx θ
  · obtain ⟨mκ, ⟨C, hC⟩, iκ⟩ := hκ
    have b1 := h'.bounded_one i
    refine ⟨b1.measurable_secondMoment.mul mκ, ⟨b i * C, fun x y => ?_⟩, fun a => ?_⟩
    · rw [norm_mul]; exact mul_le_mul (b1.norm_secondMoment_le x y) (hC x y) (norm_nonneg _) (b0 i)
    · have good : ∀ᵐ x ∂π, m i x = c i ∧ m i (φ a x) = c i := by
        filter_upwards [hc i, (hφ a).quasiMeasurePreserving.ae (hc i)] with x h1 h2 using ⟨h1, h2⟩
      filter_upwards [iκ a, h.inv i a, Measure.quasiMeasurePreserving_fst.ae good, Measure.quasiMeasurePreserving_snd.ae good] with q h1 h2 h3 h4
      simp only [secondMoment] at h2
      simp only [h1, secondMoment, pt i _ h3.1, pt i _ h3.2, pt i _ h4.1, pt i _ h4.2, h2]

/-- **Products of symmetric random functions.** Let square integrable functions on the inputs split into finite-dimensional parts that are irreducible under the symmetries, with no part occurring twice. For each step choose finitely many parts, and keep after this step the
orthogonal projection of the state on their span. If each other part weighs at most a share `c` in the steps that remain, the mean squared error of the estimate is at most the share `c` of the scale, for any number of steps. -/
public theorem mean_error_le_of_multiplicityFree [∀ i, FiniteDimensional ℂ (V i)] (h : InvariantFactors μ f Y φ π b) (hφ : ∀ a, MeasurePreserving (φ a) π π) (hV : IsMultiplicityFree (moves hφ) V) {c : ℝ} (c0 : 0 ≤ c) (k : ℕ) (S : ℕ → Finset ι) {r : ℕ → ℕ}
    (e : ∀ i, OrthonormalBasis (Fin (r i)) ℂ ((S i).sup V : Submodule ℂ (Lp ℂ 2 π)))
    (small : ∀ i < k, ∀ l ∉ S i, ∀ g ∈ V l, ∫ ω, ‖∫ x, (∏ j ∈ range (k - (i + 1)), f (i + 1 + j) (Y (i + 1 + j) ω) x) * g x ∂π‖ ^ 2 ∂μ ≤ c * (∏ j ∈ range (k - (i + 1)), b (i + 1 + j)) * ‖g‖ ^ 2)
    {v : X → ℂ} (v2 : MemLp v 2 π) :
    ∫ ω, ‖∫ x, (∏ i ∈ range k, f i (Y i ω) x) * v x ∂π - ∫ x, projectedState π (fun i => f i (Y i ω)) (fun i j => ((e i j : Lp ℂ 2 π) : X → ℂ)) v k x ∂π‖ ^ 2 ∂μ ≤ c * (∏ i ∈ range k, b i) * ∫ x, ‖v x‖ ^ 2 ∂π := by
  have hA := kernelAlgebra_invariantKernels hφ hV
  obtain ⟨f', ff, h', cp⟩ := h.exists_bounded hφ hV
  choose e' ee be pe using fun i => exists_bounded_basis hφ hV (S i) (e i)
  -- on almost all inputs the products are the same
  have prod_ae (s : Finset ℕ) (o : ℕ) (ω : Ω) : (fun x => ∏ j ∈ s, f' (o + j) (Y (o + j) ω) x) =ᵐ[π] fun x => ∏ j ∈ s, f (o + j) (Y (o + j) ω) x := by
    filter_upwards [ae_all_iff.2 fun j => ff j (Y j ω)] with x hx
    exact prod_congr rfl fun j _ => hx _
  have vm := v2.1.ae_eq_mk
  have main := mean_error_le_of_algebra h' hA cp c0 k (r := r) (e := e') (fun i _ => ⟨be i, pe i⟩) (fun i hi g hg g2 o => ?_) (v := v2.1.mk v) v2.1.stronglyMeasurable_mk.measurable (v2.ae_eq vm)
  · refine (le_of_eq ?_).trans (main.trans (le_of_eq ?_))
    · refine integral_congr_ae (.of_forall fun ω => ?_)
      have a1 := prod_ae (range k) 0 ω
      simp only [zero_add] at a1
      have a2 := projectedState_congr (π := π) (F := fun i => f' i (Y i ω)) (F' := fun i => f i (Y i ω)) k (fun i _ => ff i _) (fun i _ => ee i) vm.symm
      simp only
      rw [integral_congr_ae a2]
      congr 3
      refine integral_congr_ae ?_
      filter_upwards [a1, vm] with x h1 h2
      rw [h1, h2]
    · congr 1; exact integral_congr_ae (by filter_upwards [vm] with x hx; rw [hx])
  · set n := k - (i + 1) with hn
    have P := (h'.drop (i + 1)).bounded_prod n
    have mem := secondMoment_prod_mem (h'.drop (i + 1)) hA (fun j => cp (i + 1 + j)) n
    have eqP (g : X → ℂ) (ω : Ω) : ∫ x, (∏ j ∈ range n, f' (i + 1 + j) (Y (i + 1 + j) ω) x) * g x ∂π = ∫ x, (∏ j ∈ range n, f (i + 1 + j) (Y (i + 1 + j) ω) x) * g x ∂π :=
      integral_congr_ae (by filter_upwards [prod_ae (range n) (i + 1) ω] with x hx; rw [hx])
    have fl := hV.form_le (S := S i) (t := c * ∏ j ∈ range n, b (i + 1 + j)) (g := g2.toLp) (kernelOperator_moves hφ P.measurable_secondMoment P.norm_secondMoment_le mem.2.2) (fun l hl x hx => by
      rw [form_eq P]; simp only [eqP]; exact small i hi l hl x hx) (fun l hl => by
      have : (V l) ≤ (S i).sup V := Finset.le_sup hl
      refine Submodule.orthogonal_le this ((Submodule.mem_orthogonal _ _).2 fun u hu => ?_)
      have ex := congrArg Subtype.val ((e i).sum_repr ⟨u, hu⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at ex
      rw [← ex, sum_inner]
      refine sum_eq_zero fun j _ => ?_
      have z : ⟪(e i j : Lp ℂ 2 π), g2.toLp⟫_ℂ = 0 := by
        rw [L2.inner_def, ← o j]
        refine integral_congr_ae ?_
        filter_upwards [ee i j, g2.coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, mul_comm]
      rw [inner_smul_left, z, mul_zero])
    rw [form_eq P] at fl
    have e1 (ω) : ∫ x, (∏ j ∈ range n, f' (i + 1 + j) (Y (i + 1 + j) ω) x) * (g2.toLp g : X → ℂ) x ∂π = ∫ x, (∏ j ∈ range n, f' (i + 1 + j) (Y (i + 1 + j) ω) x) * g x ∂π := integral_congr_ae (by filter_upwards [g2.coeFn_toLp] with x hx; rw [hx])
    have e2 : ‖g2.toLp‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂π := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [g2.coeFn_toLp] with x hx
      rw [hx, inner_self_eq_norm_sq]
    simp only [e1, e2] at fl
    exact fl

/-- **The errors of the steps are uncorrelated and add up.** For symmetric random functions and any choice of the parts to keep, the errors that the projections make at two different steps have a mean product of zero. So the mean squared error is the sum of the mean squared errors of the steps. -/
public theorem step_errors_of_multiplicityFree [∀ i, FiniteDimensional ℂ (V i)] (h : InvariantFactors μ f Y φ π b) (hφ : ∀ a, MeasurePreserving (φ a) π π) (hV : IsMultiplicityFree (moves hφ) V) (k : ℕ) (S : ℕ → Finset ι) {r : ℕ → ℕ}
    (e : ∀ i, OrthonormalBasis (Fin (r i)) ℂ ((S i).sup V : Submodule ℂ (Lp ℂ 2 π))) {v : X → ℂ} (v2 : MemLp v 2 π) :
    let ε := fun i ω => stepError π (fun i => f i (Y i ω)) (fun i j => ((e i j : Lp ℂ 2 π) : X → ℂ)) v k i
    (∀ i < k, ∀ j < k, i ≠ j → ∫ ω, conj (ε i ω) * ε j ω ∂μ = 0) ∧
    ∫ ω, ‖∫ x, (∏ i ∈ range k, f i (Y i ω) x) * v x ∂π - ∫ x, projectedState π (fun i => f i (Y i ω)) (fun i j => ((e i j : Lp ℂ 2 π) : X → ℂ)) v k x ∂π‖ ^ 2 ∂μ = ∑ i ∈ range k, ∫ ω, ‖ε i ω‖ ^ 2 ∂μ := by
  intro ε
  have hA := kernelAlgebra_invariantKernels hφ hV
  obtain ⟨f', ff, h', cp⟩ := h.exists_bounded hφ hV
  choose e' ee be pe using fun i => exists_bounded_basis hφ hV (S i) (e i)
  have vm := v2.1.ae_eq_mk
  have mv := v2.1.stronglyMeasurable_mk.measurable
  have q (i ω) : ε i ω = stepError π (fun i => f' i (Y i ω)) e' (v2.1.mk v) k i := (stepError_congr k i (fun i => ff i _) ee vm.symm).symm
  refine ⟨fun i hi j hj ne => ?_, ?_⟩
  · simp only [q]; exact stepError_uncorrelated h' hA cp hi hj ne (fun i _ => ⟨be i, pe i⟩) mv (v2.ae_eq vm)
  · simp only [q]
    rw [← mean_error_eq_sum h' hA cp k (fun i _ => ⟨be i, pe i⟩) mv (v2.ae_eq vm)]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only
    rw [integral_congr_ae (projectedState_congr (π := π) (F := fun i => f' i (Y i ω)) (F' := fun i => f i (Y i ω)) k (fun i _ => ff i _) (fun i _ => ee i) vm.symm)]
    congr 3
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun j => ff j (Y j ω), vm] with x h1 h2
    rw [← h2, prod_congr rfl fun j _ => h1 j]

/-- **The weights of orthonormal directions add up to at most the whole** (Bessel's inequality, in the mean): the mean squared inner products of the
product of the factors `o, …, o + n - 1` with finitely many orthonormal functions add up to at most the product of the bounds. -/
public theorem sum_weight_le [∀ i, FiniteDimensional ℂ (V i)] (h : InvariantFactors μ f Y φ π b) (hφ : ∀ a, MeasurePreserving (φ a) π π) (hV : IsMultiplicityFree (moves hφ) V) (o n : ℕ)
    {κ : Type*} [Fintype κ] {w : κ → Lp ℂ 2 π} (hw : Orthonormal ℂ w) :
    ∑ k, ∫ ω, ‖∫ x, (∏ j ∈ range n, f (o + j) (Y (o + j) ω) x) * w k x ∂π‖ ^ 2 ∂μ ≤ ∏ j ∈ range n, b (o + j) := by
  obtain ⟨f', ff, h', -⟩ := h.exists_bounded hφ hV
  have P := (h'.drop o).bounded_prod n
  have eqP (g : X → ℂ) (ω : Ω) : ∫ x, (∏ j ∈ range n, f' (o + j) (Y (o + j) ω) x) * g x ∂π = ∫ x, (∏ j ∈ range n, f (o + j) (Y (o + j) ω) x) * g x ∂π :=
    integral_congr_ae (by filter_upwards [ae_all_iff.2 fun j => ff j (Y j ω)] with x hx; rw [prod_congr rfl fun j _ => hx (o + j)])
  simp only [← eqP]
  have i2 (k) : Integrable (fun ω => ‖∫ x, (∏ j ∈ range n, f' (o + j) (Y (o + j) ω) x) * w k x ∂π‖ ^ 2) μ := (P.memLp_mean (Lp.stronglyMeasurable _).measurable (Lp.memLp _)).norm.integrable_sq
  rw [← integral_finsetSum _ fun k _ => i2 k]
  have m := (P.memLp_uncurry (π := π)).norm.integrable_sq
  refine (integral_mono_ae (integrable_finsetSum _ fun k _ => i2 k) m.integral_prod_left ?_).trans P.integral_sq_le
  filter_upwards [m.prod_right_ae] with ω hω
  set p : X → ℂ := fun x => ∏ j ∈ range n, f' (o + j) (Y (o + j) ω) x with hp
  have mp : Measurable p := P.meas.comp measurable_prodMk_left
  have cp2 : MemLp (fun x => conj (p x)) 2 π := (memLp_two_iff_integrable_sq_norm (RCLike.continuous_conj.measurable.comp mp).aestronglyMeasurable).2 (by simp only [Function.comp, RCLike.norm_conj]; exact hω)
  have bs := hw.sum_inner_products_le (x := cp2.toLp) (s := univ)
  have t1 (k) : ‖⟪w k, cp2.toLp⟫_ℂ‖ = ‖∫ x, p x * w k x ∂π‖ := by
    rw [← inner_conj_symm, RCLike.norm_conj, L2.inner_def]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [cp2.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, RCLike.conj_conj, mul_comm]
  have t2 : ‖cp2.toLp‖ ^ 2 = ∫ x, ‖p x‖ ^ 2 ∂π := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [cp2.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq, RCLike.norm_conj]
  simp only [t1, t2] at bs
  exact bs

/-- **All directions of a part weigh the same**: the later factors give each direction of one part the same mean squared inner product, per squared length. -/
public theorem exists_weight [∀ i, FiniteDimensional ℂ (V i)] (h : InvariantFactors μ f Y φ π b) (hφ : ∀ a, MeasurePreserving (φ a) π π) (hV : IsMultiplicityFree (moves hφ) V) (o n : ℕ) (l : ι) :
    ∃ c : ℝ, ∀ u ∈ V l, ∫ ω, ‖∫ x, (∏ j ∈ range n, f (o + j) (Y (o + j) ω) x) * u x ∂π‖ ^ 2 ∂μ = c * ‖u‖ ^ 2 := by
  obtain ⟨f', ff, h', cp⟩ := h.exists_bounded hφ hV
  have P := (h'.drop o).bounded_prod n
  have mem := secondMoment_prod_mem (h'.drop o) (kernelAlgebra_invariantKernels hφ hV) (fun j => cp (o + j)) n
  have eqP (g : X → ℂ) (ω : Ω) : ∫ x, (∏ j ∈ range n, f' (o + j) (Y (o + j) ω) x) * g x ∂π = ∫ x, (∏ j ∈ range n, f (o + j) (Y (o + j) ω) x) * g x ∂π :=
    integral_congr_ae (by filter_upwards [ae_all_iff.2 fun j => ff j (Y j ω)] with x hx; rw [prod_congr rfl fun j _ => hx (o + j)])
  obtain ⟨c, hc⟩ := hV.exists_scalar (kernelOperator_moves hφ P.measurable_secondMoment P.norm_secondMoment_le mem.2.2) l
  refine ⟨c.re, fun u hu => ?_⟩
  simp only [← eqP]
  rw [← form_eq P, hc u hu, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

/-- **The size of a product with a fixed function** (eq. (7) of the note, for any number of factors). The product of the first `k` factors with any square integrable function `g` is square integrable,
and its mean squared size is the product of the mean squared sizes of the factors and of `g`. The mean square of each factor is the same at almost every input, since the symmetries leave no invariant function but the constants. -/
public theorem integral_sq_prod_mul [∀ i, FiniteDimensional ℂ (V i)] (h : InvariantFactors μ f Y φ π b) (hφ : ∀ a, MeasurePreserving (φ a) π π) (hV : IsMultiplicityFree (moves hφ) V) (k : ℕ) {g : X → ℂ} (hg : MemLp g 2 π) :
    MemLp (fun q : Ω × X => (∏ i ∈ range k, f i (Y i q.1) q.2) * g q.2) 2 (μ.prod π) ∧
      ∫ q, ‖(∏ i ∈ range k, f i (Y i q.1) q.2) * g q.2‖ ^ 2 ∂μ.prod π = (∏ i ∈ range k, ∫ q, ‖f i (Y i q.1) q.2‖ ^ 2 ∂μ.prod π) * ∫ x, ‖g x‖ ^ 2 ∂π := by
  have mj (i) : Measurable fun q : Ω × X => f i (Y i q.1) q.2 := (h.meas i).comp (((h.param i).comp measurable_fst).prodMk measurable_snd)
  let m : ℕ → X → ENNReal := fun i x => ∫⁻ ω, ‖f i (Y i ω) x‖ₑ ^ 2 ∂μ
  have mm (i) : Measurable (m i) := ((mj i).enorm.pow_const 2).lintegral_prod_left'
  choose c hc using fun i => exists_ae_const hφ hV (mm i) (h.diag i)
  have e (i) : ∫⁻ q : Ω × X, ‖f i (Y i q.1) q.2‖ₑ ^ 2 ∂μ.prod π = c i := by
    rw [lintegral_prod_symm _ ((mj i).enorm.pow_const 2).aemeasurable]
    change ∫⁻ x, m i x ∂π = _
    rw [lintegral_congr_ae (hc i)]; simp
  have mp : Measurable fun q : Ω × X => ∏ i ∈ range k, f i (Y i q.1) q.2 := Finset.measurable_prod _ fun i _ => mj i
  have mg : AEStronglyMeasurable (fun q : Ω × X => (∏ i ∈ range k, f i (Y i q.1) q.2) * g q.2) (μ.prod π) := mp.aestronglyMeasurable.mul hg.1.comp_snd
  have L : ∫⁻ q : Ω × X, ‖(∏ i ∈ range k, f i (Y i q.1) q.2) * g q.2‖ₑ ^ 2 ∂μ.prod π = (∏ i ∈ range k, c i) * ∫⁻ x, ‖g x‖ₑ ^ 2 ∂π := by
    rw [lintegral_prod_symm _ (mg.enorm.pow_const 2)]
    have pt : ∀ᵐ x ∂π, ∫⁻ ω, ‖∏ i ∈ range k, f i (Y i ω) x‖ₑ ^ 2 ∂μ = ∏ i ∈ range k, c i := by
      filter_upwards [ae_all_iff.2 hc] with x hx
      have mx (i) : Measurable fun θ => ‖f i θ x‖ₑ ^ 2 := ((h.meas i).comp measurable_prodMk_right).enorm.pow_const 2
      have ind := h.indep.comp (fun i θ => ‖f i θ x‖ₑ ^ 2) mx
      have := lintegral_prod_eq_prod_lintegral_of_indepFun (range k) _ ind fun i => (mx i).comp (h.param i)
      simp only [Function.comp_def] at this
      have sq (ω : Ω) : ‖∏ i ∈ range k, f i (Y i ω) x‖ₑ ^ 2 = ∏ i ∈ range k, ‖f i (Y i ω) x‖ₑ ^ 2 := by
        rw [prod_pow, enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]; simp only [enorm_eq_nnnorm]
      simp only [sq, this]
      exact prod_congr rfl fun i _ => hx i
    rw [← lintegral_const_mul'' _ (hg.1.enorm.pow_const 2)]
    refine lintegral_congr_ae ?_
    filter_upwards [pt] with x hx
    simp only [enorm_mul, mul_pow]
    have mx : Measurable fun ω => ‖∏ i ∈ range k, f i (Y i ω) x‖ₑ ^ 2 := (mp.comp (measurable_id.prodMk measurable_const)).enorm.pow_const 2
    rw [lintegral_mul_const _ mx, hx]
  have ne (i) : c i ≠ ⊤ := by
    rw [← e i]; simp only [enorm_sq]
    exact (lintegral_ofReal_ne_top_iff_integrable ((mj i).norm.pow_const 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _)).2 (h.memLp i).norm.integrable_sq
  have ng : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂π ≠ ⊤ := by
    simp only [enorm_sq]
    exact (lintegral_ofReal_ne_top_iff_integrable (hg.1.norm.pow 2) (.of_forall fun _ => sq_nonneg _)).2 hg.norm.integrable_sq
  refine ⟨memLp_of_lintegral mg (by rw [L]; exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ => ne i) ng), ?_⟩
  rw [integral_sq_eq mg, L, ENNReal.toReal_mul, ENNReal.toReal_prod, integral_sq_eq hg.1]
  refine congrArg (· * _) (prod_congr rfl fun i _ => ?_)
  rw [integral_sq_eq (mj i).aestronglyMeasurable, e]

/-- **The trace of the kernel of a product is the product of the traces** (eq. (6) of the note). The product of the first `k` factors is square integrable, and its mean
squared size is the product of their mean squared sizes. -/
public theorem integral_sq_prod [∀ i, FiniteDimensional ℂ (V i)] (h : InvariantFactors μ f Y φ π b) (hφ : ∀ a, MeasurePreserving (φ a) π π) (hV : IsMultiplicityFree (moves hφ) V) (k : ℕ) :
    MemLp (fun q : Ω × X => ∏ i ∈ range k, f i (Y i q.1) q.2) 2 (μ.prod π) ∧
      ∫ q, ‖∏ i ∈ range k, f i (Y i q.1) q.2‖ ^ 2 ∂μ.prod π = ∏ i ∈ range k, ∫ q, ‖f i (Y i q.1) q.2‖ ^ 2 ∂μ.prod π := by
  simpa using integral_sq_prod_mul h hφ hV k (memLp_const (1 : ℂ))

/-- An orthonormal basis made of bases of the parts, with Parseval's identity. -/
private theorem exists_basis {E G ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {U : G → E →ₗᵢ[ℂ] E} {V : ι → Submodule ℂ E} [∀ i, FiniteDimensional ℂ (V i)] (hV : IsMultiplicityFree U V) :
    ∃ w : (Σ l, Fin (Module.finrank ℂ (V l))) → E, Orthonormal ℂ w ∧ (∀ a, w a ∈ V a.1) ∧ ∀ y, HasSum (fun a => ‖⟪w a, y⟫_ℂ‖ ^ 2) (‖y‖ ^ 2) := by
  classical
  let e (l : ι) := stdOrthonormalBasis ℂ (V l)
  have fam : OrthogonalFamily ℂ (fun l => V l) fun l => (V l).subtypeₗᵢ := fun i j ne x y => (hV.orth i j ne).inner_eq x.2 y.2
  let w : (Σ l, Fin (Module.finrank ℂ (V l))) → E := fun a => (e a.1 a.2 : E)
  have hw : Orthonormal ℂ w := fam.orthonormal_sigma_orthonormal fun l => (e l).orthonormal
  have full : ⊤ ≤ (Submodule.span ℂ (Set.range w)).topologicalClosure := by
    rw [← hV.dense]
    refine Submodule.topologicalClosure_mono (iSup_le fun l x hx => ?_)
    have ex := congrArg Subtype.val ((e l).sum_repr ⟨x, hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at ex
    rw [← ex]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l, j⟩, rfl⟩)
  let B := HilbertBasis.mk hw full
  have Bw (a) : B a = w a := by simp [B]
  refine ⟨w, hw, fun a => (e a.1 a.2).2, fun y => ?_⟩
  have s := Complex.reCLM.hasSum (B.hasSum_inner_mul_inner y y)
  have r : Complex.reCLM ⟪y, y⟫_ℂ = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [r] at s
  refine s.congr_fun fun a => ?_
  change _ = Complex.re _
  rw [Bw, ← inner_conj_symm y (w a), Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

omit [IsProbabilityMeasure π] in
/-- Parseval's identity for the integrals of the products of a function with the basis. -/
private theorem hasSum_integral_mul {α : Type*} {w : α → Lp ℂ 2 π} (hw : ∀ y, HasSum (fun a => ‖⟪w a, y⟫_ℂ‖ ^ 2) (‖y‖ ^ 2)) {p : X → ℂ} (mp : Measurable p) (hp : MemLp p 2 π) :
    HasSum (fun a => ‖∫ x, p x * w a x ∂π‖ ^ 2) (∫ x, ‖p x‖ ^ 2 ∂π) := by
  have cp2 : MemLp (fun x => conj (p x)) 2 π := (memLp_two_iff_integrable_sq_norm (RCLike.continuous_conj.measurable.comp mp).aestronglyMeasurable).2 (by simp only [Function.comp, RCLike.norm_conj]; exact hp.norm.integrable_sq)
  have t1 (a) : ‖⟪w a, cp2.toLp⟫_ℂ‖ = ‖∫ x, p x * w a x ∂π‖ := by
    rw [← inner_conj_symm, RCLike.norm_conj, L2.inner_def]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [cp2.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, RCLike.conj_conj, mul_comm]
  have t2 : ‖cp2.toLp‖ ^ 2 = ∫ x, ‖p x‖ ^ 2 ∂π := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [cp2.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq, RCLike.norm_conj]
  have := hw cp2.toLp
  simpa only [t1, t2] using this

/-- **The trace is the sum of the eigenvalues, each as often as its part has dimensions** (eq. (5) of the note, for any number of factors). The product of the first `k` factors gives all directions of the part number `l` the same weight `c l` per squared length,
and the sum of `c l` times the dimension of the part is the mean squared size of the product. There are at most countably many parts, as in print. -/
public theorem hasSum_weight [Countable ι] [∀ i, FiniteDimensional ℂ (V i)] (h : InvariantFactors μ f Y φ π b) (hφ : ∀ a, MeasurePreserving (φ a) π π) (hV : IsMultiplicityFree (moves hφ) V) (k : ℕ) :
    ∃ c : ι → ℝ, (∀ l, ∀ u ∈ V l, ∫ ω, ‖∫ x, (∏ j ∈ range k, f j (Y j ω) x) * u x ∂π‖ ^ 2 ∂μ = c l * ‖u‖ ^ 2) ∧
      HasSum (fun l => c l * Module.finrank ℂ (V l)) (∫ q, ‖∏ j ∈ range k, f j (Y j q.1) q.2‖ ^ 2 ∂μ.prod π) := by
  classical
  choose c hc using fun l => exists_weight h hφ hV 0 k l
  simp only [zero_add] at hc
  refine ⟨c, hc, ?_⟩
  obtain ⟨w, hw, wV, parseval⟩ := exists_basis hV
  have M := (integral_sq_prod h hφ hV k).1
  have mj : Measurable fun q : Ω × X => ∏ j ∈ range k, f j (Y j q.1) q.2 := Finset.measurable_prod _ fun i _ => (h.meas i).comp (((h.param i).comp measurable_fst).prodMk measurable_snd)
  let W : (Σ l, Fin (Module.finrank ℂ (V l))) → Ω → ℝ := fun a ω => ‖∫ x, (∏ j ∈ range k, f j (Y j ω) x) * w a x ∂π‖ ^ 2
  -- Parseval, for almost every draw
  have pars : ∀ᵐ ω ∂μ, HasSum (fun a => W a ω) (∫ x, ‖∏ j ∈ range k, f j (Y j ω) x‖ ^ 2 ∂π) := by
    filter_upwards [M.norm.integrable_sq.prod_right_ae] with ω hω
    have mp : Measurable fun x => ∏ j ∈ range k, f j (Y j ω) x := mj.comp measurable_prodMk_left
    exact hasSum_integral_mul parseval mp ((memLp_two_iff_integrable_sq_norm mp.aestronglyMeasurable).2 hω)
  obtain ⟨f', ff, h', -⟩ := h.exists_bounded hφ hV
  have mW (a) : Integrable (W a) μ := by
    refine ((h'.bounded_prod k).memLp_mean (Lp.stronglyMeasurable (w a)).measurable (Lp.memLp _)).norm.integrable_sq.congr (.of_forall fun ω => ?_)
    simp only [W]
    congr 2
    exact integral_congr_ae (by filter_upwards [ae_all_iff.2 fun j => ff j (Y j ω)] with x hx; rw [prod_congr rfl fun j _ => hx j])
  have val (a) : ∫ ω, W a ω ∂μ = c a.1 := by
    have n1 : ‖w a‖ = 1 := hw.1 a
    have := hc a.1 (w a) (wV a)
    rwa [n1, one_pow, mul_one] at this
  have nW (a) : ∫ ω, ‖W a ω‖ ∂μ = c a.1 := by rw [← val a]; exact integral_congr_ae (.of_forall fun ω => Real.norm_of_nonneg (sq_nonneg _))
  have c0 (a : Σ l, Fin (Module.finrank ℂ (V l))) : 0 ≤ c a.1 := by rw [← nW a]; exact integral_nonneg fun _ => norm_nonneg _
  have sumc : Summable fun a : Σ l, Fin (Module.finrank ℂ (V l)) => c a.1 := summable_of_sum_le c0 (c := ∏ j ∈ range k, b j) fun s => by
    have := sum_weight_le h hφ hV 0 k (hw.comp (fun a : s => (a : Σ l, Fin (Module.finrank ℂ (V l)))) Subtype.val_injective)
    simp only [zero_add, Function.comp_apply] at this
    rw [← Finset.sum_coe_sort s]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) this
    exact (val a).symm
  have key := hasSum_integral_of_summable_integral_norm mW (by simpa only [nW] using sumc)
  have total : ∫ ω, ∑' a, W a ω ∂μ = ∫ q, ‖∏ j ∈ range k, f j (Y j q.1) q.2‖ ^ 2 ∂μ.prod π := by
    rw [integral_prod _ M.norm.integrable_sq]
    exact integral_congr_ae (by filter_upwards [pars] with ω hω using hω.tsum_eq)
  simp only [val, total] at key
  have := key.sigma fun l => hasSum_fintype _
  simpa [mul_comm] using this

/-- **A large part has a small share.** All directions of one part weigh the same, so each weighs at most one part in `finrank` of the whole. -/
public theorem share_le_of_finrank [∀ i, FiniteDimensional ℂ (V i)] (h : InvariantFactors μ f Y φ π b) (hφ : ∀ a, MeasurePreserving (φ a) π π) (hV : IsMultiplicityFree (moves hφ) V) (o n : ℕ) {l : ι} {g : Lp ℂ 2 π} (hg : g ∈ V l) :
    ∫ ω, ‖∫ x, (∏ j ∈ range n, f (o + j) (Y (o + j) ω) x) * g x ∂π‖ ^ 2 ∂μ ≤ 1 / Module.finrank ℂ (V l) * (∏ j ∈ range n, b (o + j)) * ‖g‖ ^ 2 := by
  obtain ⟨c, form⟩ := exists_weight h hφ hV o n l
  let e := stdOrthonormalBasis ℂ (V l)
  have d0 : (0 : ℝ) < Module.finrank ℂ (V l) := by
    have : Nontrivial (V l) := Submodule.nontrivial_iff_ne_bot.2 (hV.ne_bot l)
    exact_mod_cast Module.finrank_pos (R := ℂ) (M := V l)
  have total : c * Module.finrank ℂ (V l) ≤ ∏ j ∈ range n, b (o + j) := by
    have s := sum_weight_le h hφ hV o n (e.orthonormal.comp_linearIsometry (V l).subtypeₗᵢ)
    have n1 (j) : ‖(e j : Lp ℂ 2 π)‖ = 1 := e.orthonormal.1 j
    simp only [Function.comp_apply, Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply] at s
    rw [sum_congr rfl fun j _ => form (e j) (e j).2] at s
    simpa [n1, mul_comm] using s
  rw [form g hg]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ d0]; exact total

/-- **Parts that weigh no more than the kept ones** (Example 18 of the note). List distinct parts `p 0, …, p D`, with `m` dimensions together. If a direction `g`
weighs, per squared length, at most what each unit direction of the listed parts weighs, then `m` times its weight is at most the whole times `‖g‖²`: its share
is at most `1 / m`. -/
public theorem share_le_of_decreasing [∀ i, FiniteDimensional ℂ (V i)] (h : InvariantFactors μ f Y φ π b) (hφ : ∀ a, MeasurePreserving (φ a) π π) (hV : IsMultiplicityFree (moves hφ) V)
    (o n D : ℕ) (p : Fin (D + 1) → ι) (hp : Function.Injective p) {g : Lp ℂ 2 π}
    (dec : ∀ d, ∀ u ∈ V (p d), ‖u‖ = 1 → ∫ ω, ‖∫ x, (∏ j ∈ range n, f (o + j) (Y (o + j) ω) x) * g x ∂π‖ ^ 2 ∂μ ≤
      (∫ ω, ‖∫ x, (∏ j ∈ range n, f (o + j) (Y (o + j) ω) x) * u x ∂π‖ ^ 2 ∂μ) * ‖g‖ ^ 2) :
    (∑ d, (Module.finrank ℂ (V (p d)) : ℝ)) * ∫ ω, ‖∫ x, (∏ j ∈ range n, f (o + j) (Y (o + j) ω) x) * g x ∂π‖ ^ 2 ∂μ ≤ (∏ j ∈ range n, b (o + j)) * ‖g‖ ^ 2 := by
  let e := fun d => stdOrthonormalBasis ℂ (V (p d))
  have fam : OrthogonalFamily ℂ (fun d => V (p d)) fun d => (V (p d)).subtypeₗᵢ := orthogonalFamily_iff_pairwise.2 fun d d' hd => hV.orth _ _ (hp.ne hd)
  have hw := fam.orthonormal_sigma_orthonormal fun d => (e d).orthonormal
  have s := sum_weight_le h hφ hV o n hw
  have card : (∑ d, (Module.finrank ℂ (V (p d)) : ℝ)) = ∑ _q : (Σ d, Fin (Module.finrank ℂ (V (p d)))), (1 : ℝ) := by
    rw [Fintype.sum_sigma]; simp
  rw [card, sum_mul]
  refine le_trans (sum_le_sum fun q _ => ?_) ((sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right s (sq_nonneg _)))
  rw [one_mul]
  exact dec q.1 _ (e q.1 q.2).2 ((e q.1).orthonormal.1 q.2)

/-- **Keep all small parts.** If each part that is dropped has at least `d` dimensions, the mean squared error is at most one part in `d` of the scale. -/
public theorem mean_error_le_of_finrank [∀ i, FiniteDimensional ℂ (V i)] (h : InvariantFactors μ f Y φ π b) (hφ : ∀ a, MeasurePreserving (φ a) π π) (hV : IsMultiplicityFree (moves hφ) V) {d : ℕ} (d0 : 0 < d) (k : ℕ) (S : ℕ → Finset ι) (large : ∀ i < k, ∀ l ∉ S i, d ≤ Module.finrank ℂ (V l)) {r : ℕ → ℕ}
    (e : ∀ i, OrthonormalBasis (Fin (r i)) ℂ ((S i).sup V : Submodule ℂ (Lp ℂ 2 π))) {v : X → ℂ} (v2 : MemLp v 2 π) :
    ∫ ω, ‖∫ x, (∏ i ∈ range k, f i (Y i ω) x) * v x ∂π - ∫ x, projectedState π (fun i => f i (Y i ω)) (fun i j => ((e i j : Lp ℂ 2 π) : X → ℂ)) v k x ∂π‖ ^ 2 ∂μ ≤ 1 / d * (∏ i ∈ range k, b i) * ∫ x, ‖v x‖ ^ 2 ∂π := by
  have b0 (i) : 0 ≤ b i := (integral_nonneg fun _ => sq_nonneg _).trans (h.size_le i)
  refine mean_error_le_of_multiplicityFree h hφ hV (by positivity) k S e (fun i hi l hl g hg => (share_le_of_finrank h hφ hV (i + 1) _ hg).trans ?_) v2
  have d0' : (0 : ℝ) < d := by exact_mod_cast d0
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le d0' (by exact_mod_cast large i hi l hl)) (prod_nonneg fun _ _ => b0 _)) (sq_nonneg _)

end

end AISafetyAtlas.Learning.MultiplicityFree

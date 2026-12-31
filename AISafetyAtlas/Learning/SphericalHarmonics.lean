module

public import AISafetyAtlas.Learning.HarmonicPolynomials
public import AISafetyAtlas.Learning.MultiplicityFree
public import AISafetyAtlas.Learning.IntegrableKernels
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic

/-!
# Spherical harmonics

The square integrable functions on the unit sphere of a finite-dimensional real inner product space, for any probability measure that the symmetries keep, split into the harmonic polynomials of each degree. Each part is irreducible, and no two are alike.

* `isMultiplicityFree` -- **under rotations, in dimension at least three.** This is Example 4 of Wu's note: the sphere is a Gelfand pair, with the harmonic polynomials as its parts.
* `isMultiplicityFree_isometries` -- **under all linear maps that keep lengths, in any dimension.** The parts are the degrees that have harmonic polynomials.
* `sphericalHarmonics`, `finrank_sphericalHarmonics_eq` -- the part of degree `d`, and its dimension.
* `eigenfunctions_harmonic` -- **section 4 of Hilton's note:** a bounded kernel that every linear map keeping lengths leaves unchanged, such as a function of the angle (`inner_kernel_turn`), multiplies the spherical harmonics of each degree by one number, and its eigenfunctions with a nonzero eigenvalue are harmonic polynomials. Only finitely many degrees share a nonzero eigenvalue, by Bessel's inequality.
* `eigenfunctions_harmonic_of_integrable`, `angle_kernel_eigenfunctions` -- **the same for any integrable kernel**, such as any integrable function of the angle, bounded or not. Its operator `invariantOperator` is bounded by Schur's test (`AISafetyAtlas.Learning.IntegrableKernels`), and its truncations come as close to it as wanted.
* `exists_turn` -- in dimension at least two the rotations move any point of the sphere to any other.
* `isOpenPosMeasure_of_rotations`, `isOpenPosMeasure_of_isometries` -- such a measure charges every open set, so a continuous function is determined by its class in `L²`.

## Scope

* In dimension two the rotations alone do not suffice: there a harmonic polynomial of degree at least one splits into two parts that the rotations keep. With all linear maps that keep lengths, any dimension is covered.
* The measure is any probability measure that the symmetries keep. It is not shown here that only one such measure exists.
* In `eigenfunctions_harmonic` the kernel is bounded; `eigenfunctions_harmonic_of_integrable` asks only that it be integrable, as the Funk–Hecke formula that print cites does. A kernel that is not integrable gives no operator by this integral.

## Provenance

W. Wu, *Products of symmetric random functions*, Alignment Research Center (2026), Example 4, which states the result for rotations in dimension `n ≥ 3`. The proof here is a different one: values at points, and the fact that two harmonic polynomials that the
rotations about an axis keep are proportional, give irreducibility; the same fact, with the parity of the degree and the squared length, shows that no two parts are alike.
-/

namespace AISafetyAtlas.Learning.SphericalHarmonics

open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

/-! ### Facts about isometries of a Hilbert space -/

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {G X : Type*} {U : G → E →ₗᵢ[ℂ] E} {inv : G → G}

private theorem exists_kernel (S : Submodule ℂ E) [FiniteDimensional ℂ S] (ℓ : E →L[ℂ] ℂ) : ∃ k ∈ S, ∀ f ∈ S, ⟪k, f⟫_ℂ = ℓ f := by
  refine ⟨((InnerProductSpace.toDual ℂ S).symm (ℓ.comp S.subtypeL) : E), Submodule.coe_mem _, fun f hf => ?_⟩
  change ⟪((InnerProductSpace.toDual ℂ S).symm (ℓ.comp S.subtypeL) : E), ((⟨f, hf⟩ : S) : E)⟫_ℂ = ℓ.comp S.subtypeL ⟨f, hf⟩
  rw [← Submodule.coe_inner, InnerProductSpace.toDual_symm_apply]

private theorem inner_move (hinv : ∀ a f, U a (U (inv a) f) = f) (a : G) (f h : E) : ⟪U a f, h⟫_ℂ = ⟪f, U (inv a) h⟫_ℂ := by
  conv_lhs => rw [← hinv a h]
  exact LinearIsometry.inner_map_map _ _ _

/-- The kernel of a functional that an isometry keeps is kept. -/
private theorem fixed_of_kernel (hinv : ∀ a f, U a (U (inv a) f) = f) {S : Submodule ℂ E} (invS : ∀ a, ∀ x ∈ S, U a x ∈ S) {ℓ : E →L[ℂ] ℂ} {k : E} (hk : k ∈ S)
    (hkf : ∀ f ∈ S, ⟪k, f⟫_ℂ = ℓ f) {a : G} (hℓ : ∀ f ∈ S, ℓ (U (inv a) f) = ℓ f) : U a k = k := by
  have e : ∀ f ∈ S, ⟪U a k - k, f⟫_ℂ = 0 := fun f hf => by
    rw [inner_sub_left, inner_move hinv, hkf _ (invS _ _ hf), hℓ f hf, hkf f hf, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (e _ (S.sub_mem (invS _ _ hk) hk)))

/-- **Irreducibility from values at points.** Let the isometries move points too, transitively, and let a finite-dimensional invariant subspace have values at points, which determine its elements. If two of its elements that the stabilizer of a point fixes are always proportional, the subspace is irreducible. -/
private theorem irreducible_of_points (g : G → X → X) (hinv : ∀ a f, U a (U (inv a) f) = f) (ginv : ∀ a x, g (inv a) (g a x) = x)
    {V : Submodule ℂ E} [FiniteDimensional ℂ V] (stable : ∀ a, ∀ f ∈ V, U a f ∈ V) (ev : X → E →L[ℂ] ℂ) (x0 : X)
    (hev : ∀ a x, ∀ f ∈ V, ev x (U a f) = ev (g a x) f) (trans : ∀ y, ∃ a, g a x0 = y) (sep : ∀ f ∈ V, (∀ x, ev x f = 0) → f = 0)
    (zonal : ∀ f ∈ V, ∀ h ∈ V, (∀ a, g a x0 = x0 → U a f = f) → (∀ a, g a x0 = x0 → U a h = h) → ev x0 h • f = ev x0 f • h)
    (W : Submodule ℂ E) (hW : W ≤ V) (inv_W : ∀ a, ∀ x ∈ W, U a x ∈ W) : W = ⊥ ∨ W = V := by
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hW
  have : FiniteDimensional ℂ ((Wᗮ ⊓ V : Submodule ℂ E)) := Submodule.finiteDimensional_of_le inf_le_right
  have stab : ∀ a, g a x0 = x0 → g (inv a) x0 = x0 := fun a ha => (congrArg (g (inv a)) ha).symm.trans (ginv a x0)
  have inv_W' : ∀ a, ∀ f ∈ Wᗮ ⊓ V, U a f ∈ Wᗮ ⊓ V := fun a f hf => by
    refine ⟨(Submodule.mem_orthogonal _ _).2 fun w hw => ?_, stable a f hf.2⟩
    rw [← inner_conj_symm, inner_move hinv, ← inner_conj_symm, (Submodule.mem_orthogonal _ _).1 hf.1 _ (inv_W _ _ hw), map_zero, map_zero]
  have fixed : ∀ S ≤ V, (∀ a, ∀ x ∈ S, U a x ∈ S) → ∀ k ∈ S, (∀ f ∈ S, ⟪k, f⟫_ℂ = ev x0 f) → ∀ a, g a x0 = x0 → U a k = k :=
    fun S hS invS k hk hkf a ha => fixed_of_kernel hinv invS hk hkf fun f hf => by rw [hev _ _ _ (hS hf), stab a ha]
  have vanish : ∀ S ≤ V, (∀ a, ∀ x ∈ S, U a x ∈ S) → (∀ f ∈ S, ⟪(0 : E), f⟫_ℂ = ev x0 f) → S = ⊥ := by
    intro S hS invS hkf
    rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]
    refine sep f (hS hf) fun x => ?_
    obtain ⟨a, rfl⟩ := trans x
    rw [← hev a x0 f (hS hf), ← hkf _ (invS a f hf), inner_zero_left]
  obtain ⟨k, hk, hkf⟩ := exists_kernel W (ev x0)
  obtain ⟨k', hk', hkf'⟩ := exists_kernel (Wᗮ ⊓ V) (ev x0)
  have z := zonal k (hW hk) k' hk'.2 (fixed W hW inv_W k hk hkf) (fixed _ inf_le_right inv_W' k' hk' hkf')
  rw [← hkf k hk, ← hkf' k' hk'] at z
  have o : ⟪k, k'⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 hk'.1 k hk
  have := congrArg (fun v => ⟪k, v⟫_ℂ) z
  simp only [inner_smul_right, o, mul_zero] at this
  rcases mul_eq_zero.1 this with h | h
  · right
    have h0 : k' = 0 := inner_self_eq_zero.1 h
    subst h0
    have hp := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hW
    rwa [vanish _ inf_le_right inv_W' hkf', sup_bot_eq] at hp
  · left
    have h0 : k = 0 := inner_self_eq_zero.1 h
    subst h0
    exact vanish W hW inv_W hkf

/-- **An equivariant map keeps the values up to a factor.** In the setting of `irreducible_of_points`, a linear map to another invariant subspace with values at points, which commutes with the isometries, multiplies all values by one number. -/
private theorem values_of_equivariant (g : G → X → X) (hinv : ∀ a f, U a (U (inv a) f) = f) (ginv : ∀ a x, g (inv a) (g a x) = x)
    {V V' : Submodule ℂ E} [FiniteDimensional ℂ V] (stable : ∀ a, ∀ f ∈ V, U a f ∈ V) (ev ev' : X → E →L[ℂ] ℂ) (x0 : X)
    (hev : ∀ a x, ∀ f ∈ V, ev x (U a f) = ev (g a x) f) (hev' : ∀ a x, ∀ f ∈ V', ev' x (U a f) = ev' (g a x) f) (trans : ∀ y, ∃ a, g a x0 = y)
    (sep : ∀ f ∈ V, (∀ x, ev x f = 0) → f = 0)
    (zonal : ∀ f ∈ V, ∀ h ∈ V, (∀ a, g a x0 = x0 → U a f = f) → (∀ a, g a x0 = x0 → U a h = h) → ev x0 h • f = ev x0 f • h)
    (T : V →ₗ[ℂ] V') (hT : ∀ a (f : V), U a (T f) = T ⟨U a f, stable a f f.2⟩) : ∃ c : ℂ, ∀ (h : V) x, ev' x (T h) = c * ev x h := by
  have stab : ∀ a, g a x0 = x0 → g (inv a) x0 = x0 := fun a ha => (congrArg (g (inv a)) ha).symm.trans (ginv a x0)
  let T' : V →L[ℂ] V' := LinearMap.toContinuousLinearMap T
  let ℓ : E →L[ℂ] ℂ := (ev' x0).comp (V'.subtypeL.comp (T'.comp V.orthogonalProjectionOnto))
  have hℓ : ∀ f (hf : f ∈ V), ℓ f = ev' x0 (T ⟨f, hf⟩) := fun f hf => by
    have e : V.orthogonalProjectionOnto f = ⟨f, hf⟩ := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := V) ⟨f, hf⟩
    simp only [ℓ, ContinuousLinearMap.comp_apply, e]
    rfl
  obtain ⟨k, hk, hkf⟩ := exists_kernel V (ev x0)
  obtain ⟨kℓ, hkℓ, hkℓf⟩ := exists_kernel V ℓ
  have fk : ∀ a, g a x0 = x0 → U a k = k := fun a ha =>
    fixed_of_kernel hinv stable hk hkf fun f hf => by rw [hev _ _ _ hf, stab a ha]
  have fkℓ : ∀ a, g a x0 = x0 → U a kℓ = kℓ := fun a ha =>
    fixed_of_kernel hinv stable hkℓ hkℓf fun f hf => by
      rw [hℓ _ (stable _ _ hf), hℓ f hf, ← hT (inv a) ⟨f, hf⟩, hev' _ _ _ (T _).2, stab a ha]
  have z := zonal k hk kℓ hkℓ fk fkℓ
  by_cases hk0 : k = 0
  · refine ⟨0, fun h x => ?_⟩
    have h0 : (h : E) = 0 := sep _ h.2 fun y => by
      obtain ⟨a, rfl⟩ := trans y
      rw [← hev a x0 _ h.2, ← hkf _ (stable a _ h.2), hk0, inner_zero_left]
    rw [show h = 0 from Subtype.ext h0, map_zero, Submodule.coe_zero, map_zero, zero_mul]
  · have s0 : ev x0 k ≠ 0 := by rw [← hkf k hk]; exact inner_self_ne_zero.2 hk0
    set c := ev x0 kℓ / ev x0 k with hc
    have hkℓ' : kℓ = c • k := by
      rw [hc, div_eq_mul_inv, mul_comm, mul_smul, z, smul_smul, inv_mul_cancel₀ s0, one_smul]
    refine ⟨conj c, fun h x => ?_⟩
    obtain ⟨a, rfl⟩ := trans x
    rw [← hev' a x0 _ (T h).2, hT, ← hℓ _ (stable a _ h.2), ← hkℓf _ (stable a _ h.2), hkℓ', inner_smul_left, hkf _ (stable a _ h.2), hev a x0 _ h.2]

/-- **Invariant parts with no injective equivariant map between them are orthogonal.** The projection on the second part, restricted to the first, commutes with the isometries; its kernel is invariant, so it is zero or injective. -/
private theorem orth_of_noniso (hinv : ∀ a f, U a (U (inv a) f) = f) {V₁ V₂ : Submodule ℂ E} [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂]
    (st₁ : ∀ a, ∀ f ∈ V₁, U a f ∈ V₁) (st₂ : ∀ a, ∀ f ∈ V₂, U a f ∈ V₂) (irr₁ : ∀ W ≤ V₁, (∀ a, ∀ x ∈ W, U a x ∈ W) → W = ⊥ ∨ W = V₁)
    (noniso : ∀ T : V₁ →ₗ[ℂ] V₂, (∀ a (f : V₁), U a (T f) = T ⟨U a f, st₁ a f f.2⟩) → Function.Injective T → False) : V₁ ⟂ V₂ := by
  have comm : ∀ a f, V₂.starProjection (U a f) = U a (V₂.starProjection f) := fun a f =>
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (st₂ a _ (Submodule.starProjection_apply_mem _ _)) fun w hw => by
      rw [← map_sub, inner_move hinv]
      exact (Submodule.mem_orthogonal' _ _).1 (Submodule.sub_starProjection_mem_orthogonal f) _ (st₂ _ _ hw)
  let P : E →ₗ[ℂ] E := V₂.starProjection.toLinearMap
  have hP : ∀ x, P x = V₂.starProjection x := fun _ => rfl
  rcases irr₁ (V₁ ⊓ LinearMap.ker P) inf_le_left (fun a x hx => ⟨st₁ a x hx.1, show U a x ∈ LinearMap.ker P by
    rw [LinearMap.mem_ker, hP, comm, ← hP, LinearMap.mem_ker.1 (show x ∈ LinearMap.ker P from hx.2), map_zero]⟩) with h | h
  · let T : V₁ →ₗ[ℂ] V₂ := (P.domRestrict V₁).codRestrict V₂ fun x => Submodule.starProjection_apply_mem _ _
    refine (noniso T (fun a f => (comm a f).symm) ?_).elim
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨x, hx⟩ hk
    have m : x ∈ V₁ ⊓ LinearMap.ker P := ⟨hx, LinearMap.mem_ker.2 (congrArg Subtype.val (LinearMap.mem_ker.1 hk))⟩
    rw [h, Submodule.mem_bot] at m
    simp [m]
  · rw [Submodule.isOrtho_iff_le]
    intro x hx
    have m : x ∈ V₁ ⊓ LinearMap.ker P := by rw [h]; exact hx
    exact (Submodule.starProjection_apply_eq_zero_iff _).1 (LinearMap.mem_ker.1 m.2)

end

/-! ### Polynomials on the sphere -/

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open HarmonicPolynomials MultiplicityFree Metric

/-- **The rotations of `E`**: the linear maps that keep lengths and orientation. -/
public abbrev Rotation (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Type _ := {R : E ≃ₗᵢ[ℝ] E // LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1}

/-- The inverse of a rotation. -/
private noncomputable def Rotation.inv (R : Rotation E) : Rotation E :=
  ⟨R.1.symm, by
    have h := LinearMap.det_comp (R.1.toLinearEquiv : E →ₗ[ℝ] E) (R.1.symm.toLinearEquiv : E →ₗ[ℝ] E)
    have c : (R.1.toLinearEquiv : E →ₗ[ℝ] E) ∘ₗ (R.1.symm.toLinearEquiv : E →ₗ[ℝ] E) = LinearMap.id := by ext x; simp
    rw [c, LinearMap.det_id, R.2, one_mul] at h
    exact h.symm⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem det_reflection_line {v : E} (hv : v ≠ 0) : LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv : E →ₗ[ℝ] E) = -1 := by
  have := Submodule.det_reflection (K := (ℝ ∙ v)ᗮ)
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at this
  exact this

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Two reflections make a rotation.** Two points of the same length are moved one onto the other by a rotation, which fixes every point orthogonal to their difference and to a given nonzero vector orthogonal to the second point. -/
private theorem exists_rotation {y z w : E} (hyz : ‖y‖ = ‖z‖) (hw : w ≠ 0) (wz : ⟪w, z⟫_ℝ = 0) :
    ∃ R : Rotation E, R.1 y = z ∧ ∀ u, ⟪y - z, u⟫_ℝ = 0 → ⟪w, u⟫_ℝ = 0 → R.1 u = u := by
  by_cases h : y = z
  · exact ⟨⟨LinearIsometryEquiv.refl ℝ E, by simp⟩, h, fun _ _ _ => rfl⟩
  have hv : y - z ≠ 0 := sub_ne_zero.2 h
  refine ⟨⟨(ℝ ∙ (y - z))ᗮ.reflection.trans (ℝ ∙ w)ᗮ.reflection, ?_⟩, ?_, fun u hu hu' => ?_⟩
  · have c : (((ℝ ∙ (y - z))ᗮ.reflection.trans (ℝ ∙ w)ᗮ.reflection).toLinearEquiv : E →ₗ[ℝ] E) =
        ((ℝ ∙ w)ᗮ.reflection.toLinearEquiv : E →ₗ[ℝ] E) ∘ₗ ((ℝ ∙ (y - z))ᗮ.reflection.toLinearEquiv : E →ₗ[ℝ] E) := rfl
    rw [c, LinearMap.det_comp, det_reflection_line hw, det_reflection_line hv]; norm_num
  · simp only [LinearIsometryEquiv.trans_apply, Submodule.reflection_sub hyz]
    exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2 wz)
  · simp only [LinearIsometryEquiv.trans_apply]
    rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hu),
      Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hu')]

omit [MeasurableSpace E] [BorelSpace E] in
/-- In dimension above the size of a finite set, a nonzero vector is orthogonal to all of it. -/
private theorem exists_orthogonal (s : Finset E) (hs : s.card < Module.finrank ℝ E) : ∃ w : E, w ≠ 0 ∧ ∀ a ∈ s, ⟪w, a⟫_ℝ = 0 := by
  let K := Submodule.span ℝ (s : Set E)
  have h1 : Module.finrank ℝ K ≤ s.card := finrank_span_finset_le_card s
  have h2 := K.finrank_add_finrank_orthogonal
  have : 0 < Module.finrank ℝ Kᗮ := by omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.1 this)
  refine ⟨w, hw0, fun a ha => ?_⟩
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).1 hw a (Submodule.subset_span ha)

/-- A linear map that keeps lengths, acting on the unit sphere. -/
@[expose] public def turn (R : E ≃ₗᵢ[ℝ] E) (x : sphere (0 : E) 1) : sphere (0 : E) 1 := ⟨R x, by simp⟩

public theorem continuous_turn (R : E ≃ₗᵢ[ℝ] E) : Continuous (turn R) :=
  (R.continuous.comp continuous_subtype_val).subtype_mk _

omit [MeasurableSpace E] [BorelSpace E] in
/-- In dimension at least two the rotations move any point of the sphere to any other. -/
public theorem exists_turn (h2 : 2 ≤ Module.finrank ℝ E) (y u : sphere (0 : E) 1) : ∃ R : Rotation E, turn R.1 y = u := by
  obtain ⟨w, hw, hwu⟩ := exists_orthogonal {(u : E)} (by simp; omega)
  obtain ⟨R, hR, -⟩ := exists_rotation (y := (y : E)) (z := u) (by simp) hw (hwu _ (by simp))
  exact ⟨R, Subtype.ext hR⟩

/-- A reflection swaps any two points of the sphere. -/
private theorem reflection_turn (y u : sphere (0 : E) 1) : turn (ℝ ∙ ((y : E) - u))ᗮ.reflection y = u :=
  Subtype.ext (Submodule.reflection_sub (by simp))

variable {π : Measure (sphere (0 : E) 1)} [IsProbabilityMeasure π]

private theorem isOpenPosMeasure_of_transitive {G : Type*} (ι : G → E ≃ₗᵢ[ℝ] E) (hπ : ∀ a, MeasurePreserving (turn (ι a)) π π)
    (trans : ∀ y u, ∃ a, turn (ι a) y = u) : π.IsOpenPosMeasure := by
  refine ⟨fun U hU hne h0 => ?_⟩
  obtain ⟨u, hu⟩ := hne
  have cover : (Set.univ : Set (sphere (0 : E) 1)) ⊆ ⋃ a, turn (ι a) ⁻¹' U := fun y _ => by
    obtain ⟨a, ha⟩ := trans y u
    exact Set.mem_iUnion.2 ⟨a, by rw [Set.mem_preimage, ha]; exact hu⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ (fun a => hU.preimage (continuous_turn (ι a))) cover
  have le : π Set.univ ≤ ∑ a ∈ t, π (turn (ι a) ⁻¹' U) := (measure_mono ht).trans (measure_biUnion_finset_le _ _)
  simp only [fun a => (hπ a).measure_preimage hU.measurableSet.nullMeasurableSet, h0, sum_const_zero, measure_univ] at le
  exact one_ne_zero (le_zero_iff.1 le)

/-- **A probability measure that the rotations keep charges every open set**, in dimension at least two: finitely many turned copies of a nonempty open set cover the sphere. -/
public theorem isOpenPosMeasure_of_rotations (hπ : ∀ R : Rotation E, MeasurePreserving (turn R.1) π π) (h2 : 2 ≤ Module.finrank ℝ E) : π.IsOpenPosMeasure :=
  isOpenPosMeasure_of_transitive Subtype.val hπ (exists_turn h2)

/-- **A probability measure that all linear maps that keep lengths keep charges every open set**, in any dimension. -/
public theorem isOpenPosMeasure_of_isometries (hπ : ∀ R : E ≃ₗᵢ[ℝ] E, MeasurePreserving (turn R) π π) : π.IsOpenPosMeasure :=
  isOpenPosMeasure_of_transitive id hπ fun y u => ⟨_, reflection_turn y u⟩

/-- The coordinates of a point of `E` in the standard orthonormal basis. -/
private noncomputable abbrev coords (x : E) : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr x

/-- **A polynomial in the coordinates, as a continuous function on the sphere.** -/
@[expose] public noncomputable def poly : MvPolynomial (Fin (Module.finrank ℝ E)) ℂ →ₐ[ℂ] C(sphere (0 : E) 1, ℂ) :=
  MvPolynomial.aeval fun i => ⟨fun x => (((stdOrthonormalBasis ℝ E).repr x) i : ℂ), by fun_prop⟩

public theorem poly_apply (p : MvPolynomial (Fin (Module.finrank ℝ E)) ℂ) (x : sphere (0 : E) 1) : poly p x = value p ((stdOrthonormalBasis ℝ E).repr x) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [poly, value]
  | add p q hp hq => simp only [map_add, ContinuousMap.add_apply, hp, hq, value]
  | mul_X p j hp => simp only [map_mul, ContinuousMap.mul_apply, hp]; simp [poly, value]

/-- **A polynomial in the coordinates, as an element of `L²` of the sphere.** -/
@[expose] public noncomputable def toL2 (π : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure π] : MvPolynomial (Fin (Module.finrank ℝ E)) ℂ →ₗ[ℂ] Lp ℂ 2 π :=
  (ContinuousMap.toLp (E := ℂ) 2 π ℂ).toLinearMap ∘ₗ (poly (E := E)).toLinearMap

/-- **The spherical harmonics of degree `d`**: the harmonic polynomials of degree `d` in the coordinates, as square integrable functions on the sphere. -/
@[expose] public noncomputable def sphericalHarmonics (π : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure π] (d : ℕ) : Submodule ℂ (Lp ℂ 2 π) :=
  (harmonic (Module.finrank ℝ E) d).map (toL2 π)

public instance finiteDimensional_sphericalHarmonics (d : ℕ) : FiniteDimensional ℂ (sphericalHarmonics π d) := Module.Finite.map _ _

/-- A linear map of `E` that keeps lengths, in coordinates. -/
private noncomputable def conjugate (R : E ≃ₗᵢ[ℝ] E) : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ((stdOrthonormalBasis ℝ E).repr.symm.trans R).trans (stdOrthonormalBasis ℝ E).repr

private theorem poly_rotate (R : E ≃ₗᵢ[ℝ] E) (p : MvPolynomial (Fin (Module.finrank ℝ E)) ℂ) (x : sphere (0 : E) 1) : poly (rotate (conjugate R) p) x = poly p (turn R x) := by
  simp [poly_apply, value_rotate, conjugate, turn]

private theorem coords_turn (R : E ≃ₗᵢ[ℝ] E) (x : sphere (0 : E) 1) : conjugate R (coords (x : E)) = coords ((turn R x : sphere (0 : E) 1) : E) := by
  simp [conjugate, turn, coords]

private theorem toL2_injective [π.IsOpenPosMeasure] (n0 : 0 < Module.finrank ℝ E) {d : ℕ} {p : MvPolynomial (Fin (Module.finrank ℝ E)) ℂ} (hp : p.IsHomogeneous d) (h : toL2 π p = 0) : p = 0 := by
  have h1 : poly p = 0 := ContinuousMap.toLp_injective (E := ℂ) (p := 2) π (by simpa [toL2] using h)
  refine eq_zero_of_value_unit hp n0 fun y hy => ?_
  have := congrArg (fun f : C(sphere (0 : E) 1, ℂ) => f ⟨(stdOrthonormalBasis ℝ E).repr.symm y, by simp [hy]⟩) h1
  simpa [poly_apply] using this

private theorem range_toL2 (d : ℕ) : LinearMap.range ((toL2 π).comp (harmonic (Module.finrank ℝ E) d).subtype) = sphericalHarmonics π d := by
  rw [LinearMap.range_comp, Submodule.range_subtype]; rfl

private theorem injective_toL2 [π.IsOpenPosMeasure] (n0 : 0 < Module.finrank ℝ E) (d : ℕ) :
    Function.Injective ((toL2 π).comp (harmonic (Module.finrank ℝ E) d).subtype) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  rintro ⟨p, hp⟩ h
  rw [Submodule.mem_bot]
  exact Subtype.ext (toL2_injective n0 (mem_harmonic.1 hp).1 h)

/-- The spherical harmonics of degree `d` are a copy of the harmonic polynomials of degree `d`. -/
private noncomputable def copy [π.IsOpenPosMeasure] (n0 : 0 < Module.finrank ℝ E) (d : ℕ) : harmonic (Module.finrank ℝ E) d ≃ₗ[ℂ] sphericalHarmonics π d :=
  (LinearEquiv.ofInjective _ (injective_toL2 n0 d)).trans (LinearEquiv.ofEq _ _ (range_toL2 d))

private theorem copy_symm [π.IsOpenPosMeasure] (n0 : 0 < Module.finrank ℝ E) {d : ℕ} {p : MvPolynomial (Fin (Module.finrank ℝ E)) ℂ} (hp : p ∈ harmonic (Module.finrank ℝ E) d) :
    (copy (π := π) n0 d).symm ⟨toL2 π p, p, hp, rfl⟩ = ⟨p, hp⟩ :=
  (copy n0 d).symm_apply_eq.2 (Subtype.ext rfl)

/-- The number of spherical harmonics of degree `d` is the number of harmonic polynomials of degree `d` in as many variables as the dimension of the space, if the measure charges every open set. -/
public theorem finrank_sphericalHarmonics_eq [π.IsOpenPosMeasure] (n0 : 0 < Module.finrank ℝ E) (d : ℕ) :
    Module.finrank ℂ (sphericalHarmonics π d) = Module.finrank ℂ (harmonic (Module.finrank ℝ E) d) :=
  (copy n0 d).finrank_eq.symm

/-- The value at a point, as a linear functional on polynomials. -/
private noncomputable def valueAt (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ where
  toFun p := value p y
  map_add' p q := by simp [value]
  map_smul' c p := by simp [value, MvPolynomial.smul_eval]

/-- The value at a point of a spherical harmonic, extended to all of `L²` through the projection. -/
private noncomputable def evalAt [π.IsOpenPosMeasure] (n0 : 0 < Module.finrank ℝ E) (d : ℕ) (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : Lp ℂ 2 π →L[ℂ] ℂ :=
  (LinearMap.toContinuousLinearMap ((valueAt _ y).comp ((harmonic (Module.finrank ℝ E) d).subtype.comp (copy n0 d).symm.toLinearMap))).comp (sphericalHarmonics π d).orthogonalProjectionOnto

private theorem evalAt_toL2 [π.IsOpenPosMeasure] (n0 : 0 < Module.finrank ℝ E) {d : ℕ} (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) {p : MvPolynomial (Fin (Module.finrank ℝ E)) ℂ} (hp : p ∈ harmonic (Module.finrank ℝ E) d) :
    evalAt (π := π) n0 d y (toL2 π p) = value p y := by
  have m : toL2 π p ∈ sphericalHarmonics π d := ⟨p, hp, rfl⟩
  rw [show toL2 π p = ((⟨toL2 π p, m⟩ : sphericalHarmonics π d) : Lp ℂ 2 π) from rfl, evalAt, ContinuousLinearMap.comp_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  simp [copy_symm n0 hp, valueAt]
  rfl

/-! ### Any group of linear maps that keep lengths -/

section group
variable {G : Type*} {ι : G → E ≃ₗᵢ[ℝ] E}

private theorem moves_toL2 (hπ : ∀ a, MeasurePreserving (turn (ι a)) π π) (a : G) (p : MvPolynomial (Fin (Module.finrank ℝ E)) ℂ) :
    moves hπ a (toL2 π p) = toL2 π (rotate (conjugate (ι a)) p) := by
  have h1 : (moves hπ a (toL2 π p) : sphere (0 : E) 1 → ℂ) =ᵐ[π] (toL2 π p) ∘ turn (ι a) := Lp.coeFn_compMeasurePreserving _ _
  have h2 : ((toL2 π p : Lp ℂ 2 π) : sphere (0 : E) 1 → ℂ) ∘ turn (ι a) =ᵐ[π] poly p ∘ turn (ι a) :=
    (hπ a).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) π (poly p))
  have h3 : ((toL2 π (rotate (conjugate (ι a)) p) : Lp ℂ 2 π) : sphere (0 : E) 1 → ℂ) =ᵐ[π] poly (rotate (conjugate (ι a)) p) :=
    ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) π _
  refine Lp.ext ?_
  filter_upwards [h1, h2, h3] with x e1 e2 e3
  rw [e1, e2, e3]
  exact (poly_rotate (ι a) p x).symm

private theorem moves_moves_inv (hπ : ∀ a, MeasurePreserving (turn (ι a)) π π) {inv : G → G} (hinv : ∀ a x, ι (inv a) (ι a x) = x) (a : G) (f : Lp ℂ 2 π) :
    moves hπ a (moves hπ (inv a) f) = f := by
  have h1 : (moves hπ a (moves hπ (inv a) f) : sphere (0 : E) 1 → ℂ) =ᵐ[π] (moves hπ (inv a) f) ∘ turn (ι a) := Lp.coeFn_compMeasurePreserving _ _
  have h2 : ((moves hπ (inv a) f : Lp ℂ 2 π) : sphere (0 : E) 1 → ℂ) ∘ turn (ι a) =ᵐ[π] (f ∘ turn (ι (inv a))) ∘ turn (ι a) :=
    (hπ a).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving _ _)
  refine Lp.ext ?_
  filter_upwards [h1, h2] with x e1 e2
  rw [e1, e2]
  simp only [Function.comp_apply]
  congr 1
  exact Subtype.ext (hinv a x)

private theorem stable_moves (hπ : ∀ a, MeasurePreserving (turn (ι a)) π π) (d : ℕ) (a : G) : ∀ f ∈ sphericalHarmonics π d, moves hπ a f ∈ sphericalHarmonics π d := by
  rintro _ ⟨p, hp, rfl⟩; exact ⟨_, rotate_mem_harmonic hp _, (moves_toL2 hπ a p).symm⟩

private theorem evalAt_moves [π.IsOpenPosMeasure] (hπ : ∀ a, MeasurePreserving (turn (ι a)) π π) (n0 : 0 < Module.finrank ℝ E) (d : ℕ) (a : G) (x : sphere (0 : E) 1) :
    ∀ f ∈ sphericalHarmonics π d, evalAt n0 d (coords (x : E)) (moves hπ a f) = evalAt n0 d (coords ((turn (ι a) x : sphere (0 : E) 1) : E)) f := by
  rintro _ ⟨p, hp, rfl⟩
  rw [moves_toL2, evalAt_toL2 n0 _ (rotate_mem_harmonic hp _), evalAt_toL2 n0 _ hp, value_rotate, coords_turn]

private theorem sep_evalAt [π.IsOpenPosMeasure] (n0 : 0 < Module.finrank ℝ E) (d : ℕ) :
    ∀ f ∈ sphericalHarmonics π d, (∀ x : sphere (0 : E) 1, evalAt n0 d (coords (x : E)) f = 0) → f = 0 := by
  rintro _ ⟨p, hp, rfl⟩ h
  have : p = 0 := by
    refine eq_zero_of_value_unit (mem_harmonic.1 hp).1 n0 fun y hy => ?_
    have := h ⟨(stdOrthonormalBasis ℝ E).repr.symm y, by simp [hy]⟩
    rwa [evalAt_toL2 n0 _ hp, show coords ((stdOrthonormalBasis ℝ E).repr.symm y) = y by simp [coords]] at this
  rw [this, map_zero]

/-- The zonal condition on polynomials: two harmonic polynomials that the maps fixing `x0` fix are proportional. -/
private def Zonal (ι : G → E ≃ₗᵢ[ℝ] E) (d : ℕ) (x0 : sphere (0 : E) 1) : Prop :=
  ∀ p ∈ harmonic (Module.finrank ℝ E) d, ∀ q ∈ harmonic (Module.finrank ℝ E) d, (∀ a, ι a x0 = x0 → rotate (conjugate (ι a)) p = p) →
    (∀ a, ι a x0 = x0 → rotate (conjugate (ι a)) q = q) → value q (coords (x0 : E)) • p = value p (coords (x0 : E)) • q

private theorem zonal_L2 [π.IsOpenPosMeasure] (hπ : ∀ a, MeasurePreserving (turn (ι a)) π π) (n0 : 0 < Module.finrank ℝ E) {d : ℕ} {x0 : sphere (0 : E) 1} (hz : Zonal ι d x0) :
    ∀ f ∈ sphericalHarmonics π d, ∀ h ∈ sphericalHarmonics π d, (∀ a, turn (ι a) x0 = x0 → moves hπ a f = f) → (∀ a, turn (ι a) x0 = x0 → moves hπ a h = h) →
      evalAt n0 d (coords (x0 : E)) h • f = evalAt n0 d (coords (x0 : E)) f • h := by
  have fix : ∀ p ∈ harmonic (Module.finrank ℝ E) d, (∀ a, turn (ι a) x0 = x0 → moves hπ a (toL2 π p) = toL2 π p) → ∀ a, ι a x0 = x0 → rotate (conjugate (ι a)) p = p :=
    fun p hp hf a ha => by
      have e := hf a (Subtype.ext ha)
      rw [moves_toL2, ← sub_eq_zero, ← map_sub] at e
      exact sub_eq_zero.1 (toL2_injective n0 ((mem_harmonic.1 (rotate_mem_harmonic hp _)).1.sub (mem_harmonic.1 hp).1) e)
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ fp fq
  rw [evalAt_toL2 n0 _ hp, evalAt_toL2 n0 _ hq, ← map_smul, ← map_smul, hz p hp q hq (fix p hp fp) (fix q hq fq)]

private theorem irreducible_of_zonal [π.IsOpenPosMeasure] (hπ : ∀ a, MeasurePreserving (turn (ι a)) π π) (n0 : 0 < Module.finrank ℝ E) {inv : G → G} (hinv : ∀ a x, ι (inv a) (ι a x) = x)
    {d : ℕ} {x0 : sphere (0 : E) 1} (trans : ∀ y, ∃ a, turn (ι a) x0 = y) (hz : Zonal ι d x0)
    (W : Submodule ℂ (Lp ℂ 2 π)) (hW : W ≤ sphericalHarmonics π d) (invW : ∀ a, ∀ x ∈ W, moves hπ a x ∈ W) : W = ⊥ ∨ W = sphericalHarmonics π d :=
  irreducible_of_points (U := moves hπ) (inv := inv) (fun a => turn (ι a)) (moves_moves_inv hπ hinv) (fun a x => Subtype.ext (hinv a x)) (stable_moves hπ d)
    (fun x => evalAt n0 d (coords (x : E))) x0 (evalAt_moves hπ n0 d) trans (sep_evalAt n0 d) (zonal_L2 hπ n0 hz) W hW invW

/-- Spherical harmonics of different degrees admit no injective linear map between them that commutes with the maps. -/
private theorem no_equivariant [π.IsOpenPosMeasure] (hπ : ∀ a, MeasurePreserving (turn (ι a)) π π) (n0 : 0 < Module.finrank ℝ E) {inv : G → G} (hinv : ∀ a x, ι (inv a) (ι a x) = x)
    {i j : ℕ} (hij : i ≠ j) {x0 : sphere (0 : E) 1} (trans : ∀ y, ∃ a, turn (ι a) x0 = y) (hz : Zonal ι i x0) (ne : sphericalHarmonics π i ≠ ⊥)
    (T : sphericalHarmonics π i →ₗ[ℂ] sphericalHarmonics π j) (hT : ∀ a (f : sphericalHarmonics π i), moves hπ a (T f) = T ⟨moves hπ a f, stable_moves hπ i a f f.2⟩)
    (inj : Function.Injective T) : False := by
  obtain ⟨c, hc⟩ := values_of_equivariant (U := moves hπ) (inv := inv) (fun a => turn (ι a)) (moves_moves_inv hπ hinv) (fun a x => Subtype.ext (hinv a x)) (stable_moves hπ i)
    (fun x => evalAt n0 i (coords (x : E))) (fun x => evalAt n0 j (coords (x : E))) x0 (evalAt_moves hπ n0 i) (evalAt_moves hπ n0 j) trans (sep_evalAt n0 i) (zonal_L2 hπ n0 hz) T hT
  obtain ⟨h, hh, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨p, hp, rfl⟩ := hh
  obtain ⟨q, hq, hq'⟩ := (T ⟨toL2 π p, p, hp, rfl⟩).2
  have hT0 : T ⟨toL2 π p, p, hp, rfl⟩ ≠ 0 := fun h' => h0 (congrArg Subtype.val (inj (h'.trans (map_zero T).symm)))
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hT0 (Subtype.ext (by rw [← hq', map_zero]; rfl))
  refine hq0 (eq_zero_of_value_unit_eq n0 hij (Submodule.smul_mem _ c hp) hq fun y hy => ?_).2
  have := hc ⟨toL2 π p, p, hp, rfl⟩ ⟨(stdOrthonormalBasis ℝ E).repr.symm y, by simp [hy]⟩
  simp only [← hq'] at this
  rw [evalAt_toL2 n0 _ hq, evalAt_toL2 n0 _ hp, show coords ((stdOrthonormalBasis ℝ E).repr.symm y) = y by simp [coords]] at this
  rw [this]; simp [value, MvPolynomial.smul_eval]

end group

/-! ### Density -/

private theorem poly_sqLength (x : sphere (0 : E) 1) : poly (sqLength (Module.finrank ℝ E)) x = 1 := by
  rw [poly_apply, value_sqLength, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere x]; simp

private theorem toL2_sqLength_mul (q : MvPolynomial (Fin (Module.finrank ℝ E)) ℂ) : toL2 π (sqLength _ * q) = toL2 π q := by
  have : poly (sqLength (Module.finrank ℝ E) * q) = poly q := by
    ext x; rw [map_mul, ContinuousMap.mul_apply, poly_sqLength, one_mul]
  simp [toL2, this]

private theorem toL2_mem_iSup_of_homogeneous (n0 : 0 < Module.finrank ℝ E) (d : ℕ) : ∀ p : MvPolynomial (Fin (Module.finrank ℝ E)) ℂ, p.IsHomogeneous d → toL2 π p ∈ ⨆ i, sphericalHarmonics π i := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro p hp
    rcases Nat.lt_or_ge d 2 with h | h
    · exact Submodule.mem_iSup_of_mem d ⟨p, by rw [harmonic_eq_of_le_one (by omega)]; exact hp, rfl⟩
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
      have m : p ∈ MvPolynomial.homogeneousSubmodule (Fin (Module.finrank ℝ E)) ℂ (e + 2) := hp
      rw [← (harmonic_sup_multiples n0 e).1, Submodule.mem_sup] at m
      obtain ⟨h, hh, _, ⟨q, hq, rfl⟩, rfl⟩ := m
      rw [map_add, LinearMap.mulLeft_apply, toL2_sqLength_mul]
      exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem _ ⟨h, hh, rfl⟩) (ih e (by omega) q hq)

private theorem toL2_mem_iSup (n0 : 0 < Module.finrank ℝ E) (p : MvPolynomial (Fin (Module.finrank ℝ E)) ℂ) : toL2 π p ∈ ⨆ i, sphericalHarmonics π i := by
  rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
  exact Submodule.sum_mem _ fun i _ => toL2_mem_iSup_of_homogeneous n0 i _ (MvPolynomial.homogeneousComponent_isHomogeneous i p)

private theorem value_map_conj {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (y : EuclideanSpace ℝ (Fin n)) : value (MvPolynomial.map (starRingEnd ℂ) p) y = conj (value p y) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [value]
  | add p q hp hq => simp only [value, map_add] at *; rw [hp, hq]
  | mul_X p j hp => simp only [value, map_mul, MvPolynomial.map_X, MvPolynomial.eval_X] at *; rw [hp, Complex.conj_ofReal]

/-- The polynomials in the coordinates, as a star subalgebra of the continuous functions on the sphere. -/
private noncomputable def polyAlgebra : StarSubalgebra ℂ C(sphere (0 : E) 1, ℂ) :=
  { (poly (E := E)).range with
    star_mem' := by
      rintro _ ⟨p, rfl⟩
      refine ⟨MvPolynomial.map (starRingEnd ℂ) p, ContinuousMap.ext fun x => ?_⟩
      change poly _ x = star (poly p x)
      rw [poly_apply, value_map_conj, ← poly_apply]; rfl }

private theorem polyAlgebra_dense : (polyAlgebra (E := E)).topologicalClosure = ⊤ := by
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ fun x y hxy => ?_
  have : coords (x : E) ≠ coords (y : E) := fun h => hxy (Subtype.ext ((stdOrthonormalBasis ℝ E).repr.injective h))
  obtain ⟨i, hi⟩ : ∃ i, coords (x : E) i ≠ coords (y : E) i := by
    by_contra! h; exact this (PiLp.ext h)
  refine ⟨_, ⟨poly (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩, ?_⟩
  simp only [poly_apply, value, MvPolynomial.eval_X]
  exact fun h => hi (Complex.ofReal_injective h)

private theorem dense_toL2 (n0 : 0 < Module.finrank ℝ E) : (⨆ i, sphericalHarmonics π i).topologicalClosure = ⊤ := by
  have : π.WeaklyRegular := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure π
  have d1 : DenseRange (poly (E := E)) := by
    have h := congrArg (fun s : StarSubalgebra ℂ C(sphere (0 : E) 1, ℂ) => (s : Set C(sphere (0 : E) 1, ℂ))) (polyAlgebra_dense (E := E))
    simp only [StarSubalgebra.topologicalClosure_coe, StarSubalgebra.coe_top] at h
    exact dense_iff_closure_eq.2 h
  have d2 : DenseRange (toL2 (E := E) π) := (ContinuousMap.toLp_denseRange ℂ π ℂ (p := 2) (by norm_num)).comp d1 (ContinuousMap.toLp (E := ℂ) 2 π ℂ).continuous
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  exact d2.mono (Set.range_subset_iff.2 (toL2_mem_iSup n0))

/-! ### The two decompositions -/

/-- The first basis vector, as a point of the sphere. -/
private noncomputable def pole (n0 : 0 < Module.finrank ℝ E) : sphere (0 : E) 1 := ⟨stdOrthonormalBasis ℝ E ⟨0, n0⟩, by simp⟩

private theorem coords_pole (n0 : 0 < Module.finrank ℝ E) : coords ((pole n0 : sphere (0 : E) 1) : E) = EuclideanSpace.single ⟨0, n0⟩ 1 :=
  (stdOrthonormalBasis ℝ E).repr_self _

private theorem pole_eq (n0 : 0 < Module.finrank ℝ E) : ((pole n0 : sphere (0 : E) 1) : E) = (stdOrthonormalBasis ℝ E).repr.symm (EuclideanSpace.single ⟨0, n0⟩ 1) := by
  rw [← coords_pole n0]; simp [coords]

/-- For rotations, in dimension at least three. -/
private theorem zonal_rotations (h3 : 3 ≤ Module.finrank ℝ E) (d : ℕ) : Zonal (fun R : Rotation E => R.1) d (pole (by omega)) := by
  classical
  have n0 : 0 < Module.finrank ℝ E := by omega
  let a : Fin (Module.finrank ℝ E) := ⟨0, n0⟩
  have hab : a ≠ ⟨1, by omega⟩ := by simp [a, Fin.ext_iff]
  have fixes : ∀ p, (∀ R : Rotation E, R.1 (pole n0) = pole n0 → rotate (conjugate R.1) p = p) →
      ∀ R' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), R' (EuclideanSpace.single a 1) = EuclideanSpace.single a 1 → rotate R' p = p := by
    intro p rot R' hR'
    refine eq_of_value fun y => ?_
    rw [value_rotate]
    set y' := (stdOrthonormalBasis ℝ E).repr.symm y
    set z' := (stdOrthonormalBasis ℝ E).repr.symm (R' y)
    have nyz : ‖y'‖ = ‖z'‖ := by simp [y', z']
    have ia : ⟪R' y, EuclideanSpace.single a 1⟫_ℝ = ⟪y, EuclideanSpace.single a 1⟫_ℝ := by
      conv_lhs => rw [← hR']
      exact R'.inner_map_map _ _
    have hx : ⟪y' - z', ((pole n0 : sphere (0 : E) 1) : E)⟫_ℝ = 0 := by
      rw [inner_sub_left, pole_eq, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, ia, sub_self]
    obtain ⟨w, hw, hw'⟩ := exists_orthogonal {((pole n0 : sphere (0 : E) 1) : E), z'} ((Finset.card_le_two).trans_lt (by omega))
    obtain ⟨R, hR, hfixR⟩ := exists_rotation nyz hw (hw' z' (by simp))
    have e := congrArg (fun q => value q y) (rot R (hfixR _ hx (hw' _ (by simp))))
    simp only [value_rotate] at e
    rw [← e]
    congr 1
    change R' y = (stdOrthonormalBasis ℝ E).repr (R.1 y')
    rw [hR]; simp [z']
  intro p hp q hq fp fq
  rw [coords_pole]
  exact smul_eq_of_fixed hab hp hq (fixes p fp) (fixes q fq)

private theorem smul_eq_of_finrank_le_one {n d : ℕ} (h : Module.finrank ℂ (harmonic n d) ≤ 1) {p q : MvPolynomial (Fin n) ℂ} (hp : p ∈ harmonic n d) (hq : q ∈ harmonic n d)
    (y : EuclideanSpace ℝ (Fin n)) : value q y • p = value p y • q := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h
  obtain ⟨c₁, hc₁⟩ := hv ⟨p, hp⟩
  obtain ⟨c₂, hc₂⟩ := hv ⟨q, hq⟩
  rw [show p = c₁ • (v : MvPolynomial (Fin n) ℂ) from (congrArg Subtype.val hc₁).symm, show q = c₂ • (v : MvPolynomial (Fin n) ℂ) from (congrArg Subtype.val hc₂).symm]
  simp only [value, MvPolynomial.smul_eval, smul_smul]
  congr 1; ring

/-- For all linear maps that keep lengths, in any dimension. -/
private theorem zonal_isometries (n0 : 0 < Module.finrank ℝ E) (d : ℕ) : Zonal (fun R : E ≃ₗᵢ[ℝ] E => R) d (pole n0) := by
  intro p hp q hq fp fq
  rw [coords_pole]
  rcases Nat.lt_or_ge (Module.finrank ℝ E) 2 with h1 | h2
  · have : ∀ {n : ℕ}, n = 1 → Module.finrank ℂ (harmonic n d) ≤ 1 := fun hn => by subst hn; exact finrank_harmonic_one_le d
    exact smul_eq_of_finrank_le_one (this (by omega)) hp hq _
  · have fixes : ∀ p, (∀ R : E ≃ₗᵢ[ℝ] E, R (pole n0) = pole n0 → rotate (conjugate R) p = p) →
        ∀ R' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), R' (EuclideanSpace.single ⟨0, n0⟩ 1) = EuclideanSpace.single ⟨0, n0⟩ 1 → rotate R' p = p := by
      intro p hf R' hR'
      let R : E ≃ₗᵢ[ℝ] E := ((stdOrthonormalBasis ℝ E).repr.trans R').trans (stdOrthonormalBasis ℝ E).repr.symm
      have cR : conjugate R = R' := by ext1 y; simp [R, conjugate]
      rw [← cR]
      refine hf R ?_
      change (stdOrthonormalBasis ℝ E).repr.symm (R' ((stdOrthonormalBasis ℝ E).repr (pole n0 : E))) = pole n0
      rw [show (stdOrthonormalBasis ℝ E).repr (pole n0 : E) = EuclideanSpace.single ⟨0, n0⟩ 1 from coords_pole n0, hR', pole_eq]
    exact smul_eq_of_fixed (b := ⟨1, by omega⟩) (by simp [Fin.ext_iff]) hp hq (fixes p fp) (fixes q fq)

/-- **Spherical harmonics decompose `L²` of the sphere under rotations** (Example 4 of Wu). In dimension at least three, under any probability measure on the unit sphere that the rotations keep, the spherical harmonics of the different degrees are closed, irreducible under rotations, pairwise orthogonal and not isomorphic, and together dense. -/
public theorem isMultiplicityFree (hπ : ∀ R : Rotation E, MeasurePreserving (turn R.1) π π) (h3 : 3 ≤ Module.finrank ℝ E) :
    IsMultiplicityFree (moves hπ) (sphericalHarmonics π) := by
  have h2 : 2 ≤ Module.finrank ℝ E := by omega
  have n0 : 0 < Module.finrank ℝ E := by omega
  have := isOpenPosMeasure_of_rotations hπ h2
  have hinv : ∀ (R : Rotation E) x, (Rotation.inv R).1 (R.1 x) = x := fun R x => by simp [Rotation.inv]
  have trans := exists_turn h2 (pole n0)
  have irr := fun d W hW => irreducible_of_zonal (ι := Subtype.val) hπ n0 hinv trans (zonal_rotations h3 d) W hW
  have ne_bot : ∀ d, sphericalHarmonics π d ≠ ⊥ := fun d h => by
    have := finrank_sphericalHarmonics_eq (π := π) n0 d
    rw [h, finrank_bot] at this
    exact (finrank_harmonic_pos_of_two_le h2 d).ne this
  exact
  { closed := fun d => Submodule.closed_of_finiteDimensional _
    ne_bot := ne_bot
    stable := stable_moves hπ
    irreducible := fun d W hW _ => irr d W hW
    orth := fun i j hij => orth_of_noniso (moves_moves_inv hπ hinv) (stable_moves hπ i) (stable_moves hπ j) (irr i)
      fun T hT inj => no_equivariant hπ n0 hinv hij trans (zonal_rotations h3 i) (ne_bot i) T hT inj
    dense := dense_toL2 n0
    noniso := fun i j ⟨T, hT⟩ => by
      by_contra hij
      exact no_equivariant hπ n0 hinv hij trans (zonal_rotations h3 i) (ne_bot i) T.toLinearEquiv.toLinearMap (fun a f => hT a f _ rfl) T.injective }

/-- **Spherical harmonics decompose `L²` of the sphere under all linear maps that keep lengths**, in any dimension. The degrees that have harmonic polynomials index the parts: all degrees from dimension two on, and the degrees `0` and `1` in dimension one. -/
public theorem isMultiplicityFree_isometries (hπ : ∀ R : E ≃ₗᵢ[ℝ] E, MeasurePreserving (turn R) π π) (n0 : 0 < Module.finrank ℝ E) :
    IsMultiplicityFree (moves hπ) fun d : {d : ℕ // 0 < Module.finrank ℂ (harmonic (Module.finrank ℝ E) d)} => sphericalHarmonics π d.1 := by
  have := isOpenPosMeasure_of_isometries hπ
  have hinv : ∀ (R : E ≃ₗᵢ[ℝ] E) x, R.symm (R x) = x := fun R x => R.symm_apply_apply x
  have trans : ∀ y, ∃ R : E ≃ₗᵢ[ℝ] E, turn R (pole n0) = y := fun y => ⟨_, reflection_turn _ y⟩
  have irr := fun (d : ℕ) W hW => irreducible_of_zonal (ι := fun R => R) hπ n0 hinv trans (zonal_isometries n0 d) W hW
  have ne_bot : ∀ d : {d : ℕ // 0 < Module.finrank ℂ (harmonic (Module.finrank ℝ E) d)}, sphericalHarmonics π d.1 ≠ ⊥ := fun d h => by
    have := finrank_sphericalHarmonics_eq (π := π) n0 d.1
    rw [h, finrank_bot] at this
    exact d.2.ne this
  exact
  { closed := fun d => Submodule.closed_of_finiteDimensional _
    ne_bot := ne_bot
    stable := fun d => stable_moves hπ d.1
    irreducible := fun d W hW _ => irr d.1 W hW
    orth := fun i j hij => orth_of_noniso (moves_moves_inv hπ hinv) (stable_moves hπ i.1) (stable_moves hπ j.1) (irr i.1)
      fun T hT inj => no_equivariant hπ n0 hinv (fun h => hij (Subtype.ext h)) trans (zonal_isometries n0 i.1) (ne_bot i) T hT inj
    dense := by
      rw [← dense_toL2 (π := π) n0]
      congr 1
      refine le_antisymm (iSup_le fun d => le_iSup (fun d => sphericalHarmonics π d) d.1) (iSup_le fun d => ?_)
      by_cases h : 0 < Module.finrank ℂ (harmonic (Module.finrank ℝ E) d)
      · exact le_iSup (fun d : {d : ℕ // 0 < Module.finrank ℂ (harmonic (Module.finrank ℝ E) d)} => sphericalHarmonics π d.1) ⟨d, h⟩
      · have : harmonic (Module.finrank ℝ E) d = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
        simp [sphericalHarmonics, this]
    noniso := fun i j ⟨T, hT⟩ => by
      by_contra hij
      exact no_equivariant hπ n0 hinv (fun h => hij (Subtype.ext h)) trans (zonal_isometries n0 i.1) (ne_bot i) T.toLinearEquiv.toLinearMap (fun a f => hT a f _ rfl) T.injective }


/-! ### Eigenfunctions of kernels that the symmetries keep -/

open CommutingKernels in
/-- **Bessel's inequality for a bounded kernel**: the operator moves an orthonormal family to vectors whose squared lengths add up to at most `C ^ 2`. -/
private theorem sum_norm_sq_kernel_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {κ : X → X → ℂ} (hm : Measurable (Function.uncurry κ))
    {C : ℝ} (hC : ∀ x y, ‖κ x y‖ ≤ C) {ι' : Type*} {e : ι' → Lp ℂ 2 μ} (he : Orthonormal ℂ e) (s : Finset ι') :
    ∑ j ∈ s, ‖kernelOperator (π := μ) hm hC (e j)‖ ^ 2 ≤ C ^ 2 := by
  obtain ⟨x0⟩ := nonempty_of_isProbabilityMeasure μ
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC x0 x0)
  -- the row of the kernel at `x`, conjugated, as an element of `L²`
  have mrow (x : X) : MemLp (fun y => conj (κ x y)) 2 μ :=
    memLp_of_bdd (π := μ) (Complex.continuous_conj.measurable.comp (hm.comp measurable_prodMk_left)) (C := C) fun y => by rw [RCLike.norm_conj]; exact hC x y
  have sq (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
    rw [MeasureTheory.L2.inner_def] at h1
    simp_rw [inner_self_eq_norm_sq_to_K] at h1
    norm_cast at h1
    exact h1.symm
  have point (j : ι') : ∀ᵐ x ∂μ, (kernelOperator (π := μ) hm hC (e j) : X → ℂ) x = ⟪(mrow x).toLp _, e j⟫_ℂ := by
    filter_upwards [kernelOperator_apply (π := μ) hm hC (e j)] with x hx
    rw [hx, applyKernel, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(mrow x).coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply', RCLike.conj_conj]
  have row (x : X) : ‖(mrow x).toLp _‖ ^ 2 ≤ C ^ 2 := by
    have : ‖(mrow x).toLp _‖ ≤ C := by
      simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (μ := μ) C0 (f := (mrow x).toLp _) (by
        filter_upwards [(mrow x).coeFn_toLp] with y hy; rw [hy, RCLike.norm_conj]; exact hC x y)
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  calc ∑ j ∈ s, ‖kernelOperator (π := μ) hm hC (e j)‖ ^ 2 = ∫ x, ∑ j ∈ s, ‖(kernelOperator (π := μ) hm hC (e j) : X → ℂ) x‖ ^ 2 ∂μ := by
        rw [integral_finsetSum _ fun j _ => (Lp.memLp _).integrable_norm_pow two_ne_zero]
        exact Finset.sum_congr rfl fun j _ => sq _
    _ ≤ ∫ _, C ^ 2 ∂μ := by
        refine integral_mono_ae (integrable_finsetSum _ fun j _ => (Lp.memLp _).integrable_norm_pow two_ne_zero) (integrable_const _) ?_
        filter_upwards [(Filter.eventually_all_finset s).2 fun j _ => point j] with x hx
        calc ∑ j ∈ s, ‖(kernelOperator (π := μ) hm hC (e j) : X → ℂ) x‖ ^ 2 = ∑ j ∈ s, ‖⟪e j, (mrow x).toLp _⟫_ℂ‖ ^ 2 :=
              Finset.sum_congr rfl fun j hj => by rw [hx j hj, ← inner_conj_symm, RCLike.norm_conj]
          _ ≤ ‖(mrow x).toLp _‖ ^ 2 := Orthonormal.sum_inner_products_le _ he
          _ ≤ C ^ 2 := row x
    _ = C ^ 2 := by simp

/-- One vector of length one in each part. -/
private theorem exists_units (hπ : ∀ R : E ≃ₗᵢ[ℝ] E, MeasurePreserving (turn R) π π) (n0 : 0 < Module.finrank ℝ E) :
    ∃ x : {d : ℕ // 0 < Module.finrank ℂ (harmonic (Module.finrank ℝ E) d)} → Lp ℂ 2 π, Orthonormal ℂ x ∧ ∀ i, x i ∈ sphericalHarmonics π i.1 := by
  have h := isMultiplicityFree_isometries hπ n0
  have unit (i : {d : ℕ // 0 < Module.finrank ℂ (harmonic (Module.finrank ℝ E) d)}) : ∃ x ∈ sphericalHarmonics π i.1, ‖x‖ = 1 := by
    obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 (h.ne_bot i)
    exact ⟨(‖x‖⁻¹ : ℂ) • x, Submodule.smul_mem _ _ hx, by rw [norm_smul]; simp [x0]⟩
  choose x hx x1 using unit
  exact ⟨x, ⟨x1, fun i j hij => Submodule.inner_right_of_mem_orthogonal (hx i) (h.orth j i (Ne.symm hij) (hx j))⟩, hx⟩

/-- If an operator moves an orthonormal family to vectors whose squared lengths add up to at most `B`, only finitely many of its numbers on the family are at least `ε` in size. -/
private theorem finite_of_sum_le {ι : Type*} {x : ι → Lp ℂ 2 π} (T : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π) {B : ℝ} (hB : ∀ s : Finset ι, ∑ j ∈ s, ‖T (x j)‖ ^ 2 ≤ B)
    (x1 : ∀ i, ‖x i‖ = 1) {l : ι → ℂ} (hl : ∀ i, T (x i) = l i • x i) {ε : ℝ} (ε0 : 0 < ε) : {i | ε ≤ ‖l i‖}.Finite := by
  by_contra inf
  obtain ⟨s, hs, card⟩ := Set.Infinite.exists_subset_card_eq inf (⌊B / ε ^ 2⌋₊ + 1)
  have e : ∀ i ∈ s, ε ^ 2 ≤ ‖T (x i)‖ ^ 2 := fun i hi => by
    rw [hl i, norm_smul, x1, mul_one]; exact pow_le_pow_left₀ ε0.le (hs hi) 2
  have b := (Finset.card_nsmul_le_sum s _ _ e).trans (hB s)
  rw [card, nsmul_eq_mul] at b
  have pos : 0 < ε ^ 2 := by positivity
  have := Nat.lt_floor_add_one (B / ε ^ 2)
  rw [div_lt_iff₀ pos] at this
  push_cast at b
  linarith

/-- **From finitely many degrees for each nonzero number to harmonic eigenfunctions**, for any operator that commutes with the linear maps keeping lengths. -/
private theorem harmonic_of_finite (hπ : ∀ R : E ≃ₗᵢ[ℝ] E, MeasurePreserving (turn R) π π) (n0 : 0 < Module.finrank ℝ E) (T : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π)
    (hT : ∀ (R : E ≃ₗᵢ[ℝ] E) f, T (moves hπ R f) = moves hπ R (T f))
    (fin : ∀ l : {d : ℕ // 0 < Module.finrank ℂ (harmonic (Module.finrank ℝ E) d)} → ℂ, (∀ i, ∀ f ∈ sphericalHarmonics π i.1, T f = l i • f) →
      ∀ c : ℂ, c ≠ 0 → {i | l i = c}.Finite) :
    (∃ l : ℕ → ℂ, ∀ d, ∀ f ∈ sphericalHarmonics π d, T f = l d • f) ∧
      ∀ c : ℂ, c ≠ 0 → ∀ f : Lp ℂ 2 π, T f = c • f → ∃ p ∈ ⨆ d, harmonic (Module.finrank ℝ E) d, toL2 π p = f := by
  set ι' := {d : ℕ // 0 < Module.finrank ℂ (harmonic (Module.finrank ℝ E) d)}
  have h := isMultiplicityFree_isometries hπ n0
  obtain ⟨l, hl, eig, -⟩ := h.exists_eigenvalues hT
  have bot (d : ℕ) (hd : ¬ 0 < Module.finrank ℂ (harmonic (Module.finrank ℝ E) d)) : sphericalHarmonics π d = ⊥ := by
    rw [Nat.pos_iff_ne_zero, not_not, Submodule.finrank_eq_zero] at hd
    rw [sphericalHarmonics, hd, Submodule.map_bot]
  refine ⟨⟨fun d => if hd : 0 < Module.finrank ℂ (harmonic (Module.finrank ℝ E) d) then l ⟨d, hd⟩ else 0, fun d f hf => ?_⟩, fun c c0 f hf => ?_⟩
  · by_cases hd : 0 < Module.finrank ℂ (harmonic (Module.finrank ℝ E) d)
    · simp only [dif_pos hd]; exact hl ⟨d, hd⟩ f hf
    · rw [bot d hd, Submodule.mem_bot] at hf; simp [hf]
  have fin := fin l hl c c0
  -- the eigenspace is a finite sum of spherical harmonics, which is closed
  have : Fintype {i : ι' | l i = c} := fin.fintype
  have mem : f ∈ Module.End.eigenspace (T : Lp ℂ 2 π →ₗ[ℂ] Lp ℂ 2 π) c := Module.End.mem_eigenspace_iff.2 hf
  rw [eig c] at mem
  have eqS : (⨆ i, ⨆ _ : l i = c, sphericalHarmonics π i.1) = ⨆ i : {i : ι' | l i = c}, sphericalHarmonics π i.1.1 := by
    rw [iSup_subtype']; rfl
  rw [eqS, (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq] at mem
  have le : (⨆ i : {i : ι' | l i = c}, sphericalHarmonics π i.1.1) ≤ (⨆ d, harmonic (Module.finrank ℝ E) d).map (toL2 π) :=
    iSup_le fun i => Submodule.map_mono (le_iSup (fun d => harmonic (Module.finrank ℝ E) d) i.1.1)
  obtain ⟨p, hp, rfl⟩ := le mem
  exact ⟨p, hp, rfl⟩

open CommutingKernels in
/-- **Section 4 of Hilton's note: the eigenfunctions of a kernel that the symmetries keep are harmonic polynomials.** For a bounded measurable kernel on the sphere that every linear map keeping lengths leaves unchanged, and any probability measure those maps keep, the operator multiplies the spherical harmonics of each degree by one number. An eigenfunction with a nonzero eigenvalue is a harmonic polynomial, a sum of harmonic polynomials of finitely many degrees, restricted to the sphere. In any dimension. `eigenfunctions_harmonic_of_integrable` drops the bound. -/
public theorem eigenfunctions_harmonic (hπ : ∀ R : E ≃ₗᵢ[ℝ] E, MeasurePreserving (turn R) π π) (n0 : 0 < Module.finrank ℝ E)
    {κ : sphere (0 : E) 1 → sphere (0 : E) 1 → ℂ} (hm : Measurable (Function.uncurry κ)) {C : ℝ} (hC : ∀ x y, ‖κ x y‖ ≤ C)
    (inv : ∀ (R : E ≃ₗᵢ[ℝ] E) x y, κ (turn R x) (turn R y) = κ x y) :
    (∃ l : ℕ → ℂ, ∀ d, ∀ f ∈ sphericalHarmonics π d, kernelOperator (π := π) hm hC f = l d • f) ∧
      ∀ c : ℂ, c ≠ 0 → ∀ f : Lp ℂ 2 π, kernelOperator (π := π) hm hC f = c • f →
        ∃ p ∈ ⨆ d, harmonic (Module.finrank ℝ E) d, toL2 π p = f := by
  set T := kernelOperator (π := π) hm hC
  refine harmonic_of_finite hπ n0 T (kernelOperator_moves hπ hm hC fun R => .of_forall fun q => inv R q.1 q.2) fun l hl c c0 => ?_
  obtain ⟨x, on, hx⟩ := exists_units hπ n0
  refine (finite_of_sum_le T (sum_norm_sq_kernel_le hm hC on) on.1 (fun i => hl i _ (hx i)) (norm_pos_iff.2 c0)).subset fun i hi => ?_
  simp only [Set.mem_ofPred_eq] at hi ⊢
  rw [hi]

/-! ### Kernels that are only integrable -/

/-- A reflection moves any point of the sphere to any other. -/
public theorem exists_turn_isometry (x y : sphere (0 : E) 1) : ∃ R : E ≃ₗᵢ[ℝ] E, turn R x = y :=
  ⟨(ℝ ∙ ((x : E) - y))ᗮ.reflection, Subtype.ext (Submodule.reflection_sub (by simp))⟩

/-- An integrable kept kernel passes Schur's test, with the integral of the whole kernel as the bound. -/
private theorem invariant_bounds (hπ : ∀ R : E ≃ₗᵢ[ℝ] E, MeasurePreserving (turn R) π π) {k : sphere (0 : E) 1 → sphere (0 : E) 1 → ℂ}
    (hm : Measurable (Function.uncurry k)) (inv : ∀ (R : E ≃ₗᵢ[ℝ] E) x y, k (turn R x) (turn R y) = k x y) (fin : ∫⁻ q, ‖k q.1 q.2‖ₑ ∂π.prod π ≠ ⊤) :
    (∀ x, ∫⁻ y, ‖k x y‖ₑ ∂π ≤ (∫⁻ q, ‖k q.1 q.2‖ₑ ∂π.prod π).toNNReal) ∧ ∀ y, ∫⁻ x, ‖k x y‖ₑ ∂π ≤ (∫⁻ q, ‖k q.1 q.2‖ₑ ∂π.prod π).toNNReal := by
  rw [ENNReal.coe_toNNReal fin]
  have hk : Measurable (Function.uncurry fun x y => ‖k x y‖ₑ) := hm.enorm
  have iv : ∀ (R : E ≃ₗᵢ[ℝ] E) x y, ‖k (turn R x) (turn R y)‖ₑ = ‖k x y‖ₑ := fun R x y => by rw [inv]
  exact ⟨fun x => (IntegrableKernels.lintegral_row_eq hπ exists_turn_isometry hk iv x).le,
    fun y => (IntegrableKernels.lintegral_column_eq hπ exists_turn_isometry hk iv y).le⟩

/-- **The operator of an integrable kernel that every linear map keeping lengths leaves unchanged**, such as an integrable function of the angle. -/
public noncomputable def invariantOperator (hπ : ∀ R : E ≃ₗᵢ[ℝ] E, MeasurePreserving (turn R) π π) {κ : sphere (0 : E) 1 → sphere (0 : E) 1 → ℂ}
    (hm : Measurable (Function.uncurry κ)) (hκ : Integrable (Function.uncurry κ) (π.prod π)) (inv : ∀ (R : E ≃ₗᵢ[ℝ] E) x y, κ (turn R x) (turn R y) = κ x y) :
    Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π :=
  IntegrableKernels.integralOperator hm _ (invariant_bounds hπ hm inv hκ.2.ne).1 (invariant_bounds hπ hm inv hκ.2.ne).2

open CommutingKernels in
/-- The operator applies the kernel. -/
public theorem invariantOperator_apply (hπ : ∀ R : E ≃ₗᵢ[ℝ] E, MeasurePreserving (turn R) π π) {κ : sphere (0 : E) 1 → sphere (0 : E) 1 → ℂ}
    (hm : Measurable (Function.uncurry κ)) (hκ : Integrable (Function.uncurry κ) (π.prod π)) (inv : ∀ (R : E ≃ₗᵢ[ℝ] E) x y, κ (turn R x) (turn R y) = κ x y)
    (g : Lp ℂ 2 π) : invariantOperator hπ hm hκ inv g =ᵐ[π] applyKernel π κ g :=
  IntegrableKernels.integralOperator_apply hm _ _ g

open CommutingKernels IntegrableKernels in
/-- **Section 4 of Hilton's note, for any integrable kernel.** For an integrable measurable kernel on the sphere that every linear map keeping lengths leaves unchanged, such as any integrable function of the angle, and any probability measure those maps keep, the operator multiplies the spherical harmonics of each degree by one number, and an eigenfunction with a nonzero eigenvalue is a harmonic polynomial, a sum of harmonic polynomials of finitely many degrees, restricted to the sphere. In any dimension.
The kernel need not be bounded or square integrable: by Schur's test it gives a bounded operator, and its truncations, which are bounded, come as close to it as wanted. -/
public theorem eigenfunctions_harmonic_of_integrable (hπ : ∀ R : E ≃ₗᵢ[ℝ] E, MeasurePreserving (turn R) π π) (n0 : 0 < Module.finrank ℝ E)
    {κ : sphere (0 : E) 1 → sphere (0 : E) 1 → ℂ} (hm : Measurable (Function.uncurry κ)) (hκ : Integrable (Function.uncurry κ) (π.prod π))
    (inv : ∀ (R : E ≃ₗᵢ[ℝ] E) x y, κ (turn R x) (turn R y) = κ x y) :
    (∃ l : ℕ → ℂ, ∀ d, ∀ f ∈ sphericalHarmonics π d, invariantOperator hπ hm hκ inv f = l d • f) ∧
      ∀ c : ℂ, c ≠ 0 → ∀ f : Lp ℂ 2 π, invariantOperator hπ hm hκ inv f = c • f →
        ∃ p ∈ ⨆ d, harmonic (Module.finrank ℝ E) d, toL2 π p = f := by
  set T := invariantOperator hπ hm hκ inv
  have b := invariant_bounds hπ hm inv hκ.2.ne
  refine harmonic_of_finite hπ n0 T (integralOperator_moves hπ hm b.1 b.2 inv) fun l hl c c0 => ?_
  -- the truncations of the kernel, and what they leave out
  set κM : ℕ → sphere (0 : E) 1 → sphere (0 : E) 1 → ℂ := fun n x y => if ‖κ x y‖ ≤ n then κ x y else 0
  have mM (n : ℕ) : Measurable (Function.uncurry (κM n)) := Measurable.ite (measurableSet_le hm.norm measurable_const) hm measurable_const
  have bM (n : ℕ) (x y) : ‖κM n x y‖ ≤ (n : ℝ) := by
    simp only [κM]; split_ifs with h
    · exact h
    · simp
  have invM (n : ℕ) (R : E ≃ₗᵢ[ℝ] E) (x y) : κM n (turn R x) (turn R y) = κM n x y := by simp only [κM, inv]
  set δ : ℕ → sphere (0 : E) 1 → sphere (0 : E) 1 → ℂ := fun n x y => κ x y - κM n x y
  have mδ (n : ℕ) : Measurable (Function.uncurry (δ n)) := hm.sub (mM n)
  have invδ (n : ℕ) (R : E ≃ₗᵢ[ℝ] E) (x y) : δ n (turn R x) (turn R y) = δ n x y := by simp only [δ, inv, invM]
  have le_κ (n : ℕ) (q : sphere (0 : E) 1 × sphere (0 : E) 1) : ‖δ n q.1 q.2‖ₑ ≤ ‖κ q.1 q.2‖ₑ := by
    simp only [δ, κM]; split_ifs <;> simp
  have finδ (n : ℕ) : ∫⁻ q, ‖δ n q.1 q.2‖ₑ ∂π.prod π ≠ ⊤ := ne_top_of_le_ne_top hκ.2.ne (lintegral_mono (le_κ n))
  -- what the truncation leaves out has a small integral
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∫⁻ q, ‖δ n q.1 q.2‖ₑ ∂π.prod π < ENNReal.ofReal (‖c‖ / 2) := by
    have t := tendsto_lintegral_of_dominated_convergence (μ := π.prod π) (F := fun n q => ‖δ n q.1 q.2‖ₑ) (f := fun _ => 0) (fun q => ‖κ q.1 q.2‖ₑ)
      (fun n => (mδ n).enorm) (fun n => .of_forall (le_κ n)) hκ.2.ne (.of_forall fun q => tendsto_atTop_of_eventually_const (i₀ := ⌈‖κ q.1 q.2‖⌉₊) fun n hn => by
        have : ‖κ q.1 q.2‖ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        simp [δ, κM, this])
    rw [lintegral_zero] at t
    exact (t.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))).exists
  -- the truncated operator, and its numbers on the parts
  set TM := kernelOperator (π := π) (mM n) (bM n)
  obtain ⟨lM, hlM, -, -⟩ := (isMultiplicityFree_isometries hπ n0).exists_eigenvalues (A := TM)
    (kernelOperator_moves hπ (mM n) (bM n) fun R => .of_forall fun q => invM n R q.1 q.2)
  obtain ⟨x, on, hx⟩ := exists_units hπ n0
  have bTM := lintegral_le_of_bdd (π := π) (κ := κM n) (C := (n : NNReal)) fun x y => by simpa using bM n x y
  have bδ := invariant_bounds hπ (mδ n) (invδ n) (finδ n)
  have close : ‖T - TM‖ < ‖c‖ / 2 := by
    have sub : T - TM = integralOperator (mδ n) _ bδ.1 bδ.2 := by
      have eTM : TM = integralOperator (mM n) _ bTM.1 bTM.2 := (integralOperator_eq_kernelOperator (mM n) bTM.1 bTM.2 (bM n)).symm
      rw [eTM]
      exact integralOperator_sub hm (mM n) b.1 b.2 bTM.1 bTM.2 bδ.1 bδ.2
    rw [sub]
    refine (norm_integralOperator_le _ _ _).trans_lt ?_
    rw [ENNReal.coe_toNNReal_eq_toReal]
    exact ENNReal.toReal_lt_of_lt_ofReal hn
  have near (i) : ‖l i - lM i‖ ≤ ‖T - TM‖ := by
    have e : (T - TM) (x i) = (l i - lM i) • x i := by
      change T (x i) - TM (x i) = _
      rw [hl i _ (hx i), hlM i _ (hx i), sub_smul]
    have := (T - TM).le_opNorm (x i)
    rwa [e, norm_smul, on.1 i, mul_one, mul_one] at this
  refine (finite_of_sum_le TM (sum_norm_sq_kernel_le (mM n) (bM n) on) on.1 (fun i => hlM i _ (hx i)) (by positivity : 0 < ‖c‖ / 2)).subset fun i hi => ?_
  simp only [Set.mem_ofPred_eq] at hi ⊢
  have h1 := near i
  rw [hi] at h1
  have h2 := norm_sub_norm_le c (lM i)
  linarith

/-- **A kernel that is a function of the angle**, `h ⟪x, y⟫`, is kept by every linear map that keeps lengths. -/
public theorem inner_kernel_turn (h : ℝ → ℂ) (R : E ≃ₗᵢ[ℝ] E) (x y : sphere (0 : E) 1) :
    h ⟪((turn R x : sphere (0 : E) 1) : E), (turn R y : sphere (0 : E) 1)⟫_ℝ = h ⟪(x : E), y⟫_ℝ := by
  simp [turn, LinearIsometryEquiv.inner_map_map]

/-- A measurable function of the angle is a measurable kernel. -/
public theorem measurable_angle_kernel {h : ℝ → ℂ} (hh : Measurable h) :
    Measurable (Function.uncurry fun x y : sphere (0 : E) 1 => h ⟪(x : E), y⟫_ℝ) :=
  hh.comp (continuous_inner.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).measurable

/-- **Section 4 of Hilton's note as printed, for any integrable function of the angle.** For `h` measurable with `h ⟪x, y⟫` integrable, and any
probability measure on the sphere that the linear maps keeping lengths keep, the kernel `h ⟪x, y⟫` multiplies the spherical harmonics of each degree
by one number, and its eigenfunctions with a nonzero eigenvalue are harmonic polynomials. `h` need not be bounded. -/
public theorem angle_kernel_eigenfunctions (hπ : ∀ R : E ≃ₗᵢ[ℝ] E, MeasurePreserving (turn R) π π) (n0 : 0 < Module.finrank ℝ E) {h : ℝ → ℂ}
    (hh : Measurable h) (hi : Integrable (Function.uncurry fun x y : sphere (0 : E) 1 => h ⟪(x : E), y⟫_ℝ) (π.prod π)) :
    (∃ l : ℕ → ℂ, ∀ d, ∀ f ∈ sphericalHarmonics π d, invariantOperator hπ (measurable_angle_kernel hh) hi (inner_kernel_turn h) f = l d • f) ∧
      ∀ c : ℂ, c ≠ 0 → ∀ f : Lp ℂ 2 π, invariantOperator hπ (measurable_angle_kernel hh) hi (inner_kernel_turn h) f = c • f →
        ∃ p ∈ ⨆ d, harmonic (Module.finrank ℝ E) d, toL2 π p = f :=
  eigenfunctions_harmonic_of_integrable hπ n0 (measurable_angle_kernel hh) hi (inner_kernel_turn h)

end

end AISafetyAtlas.Learning.SphericalHarmonics

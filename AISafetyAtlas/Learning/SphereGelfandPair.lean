module

public import AISafetyAtlas.Learning.GelfandPairs
public import AISafetyAtlas.Learning.SphericalHarmonics

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-!
# The sphere as a Gelfand pair

Wu's Definition 1 calls a compact group `G` with a closed subgroup `H` a Gelfand pair if the square integrable functions on `G ⧸ H` split into irreducible parts, no two alike; `GelfandPairs.IsGelfandDecomposition` states this. Here `G` is the group of rotations of a finite-dimensional real inner product space and `H` the rotations fixing a unit vector `u`.

* `rotations`, `fixing` -- the two groups. The rotations carry the topology of the operator norm, and they form a compact topological group.
* `point`, `continuous_point` -- the coset `g H` goes to the point `g u` of the sphere.
* `cosetHarmonics` -- the harmonic polynomials of degree `d`, as the functions `g H ↦ p (g u)`.
* `isGelfandDecomposition_sphere` -- **Example 4 of Wu's note:** in dimension at least three these are the parts, for any probability measure on the rotations that left multiplication keeps.

## Proof

The map `point` identifies the cosets with the sphere and carries the measure to one the rotations keep. So the square integrable functions on the cosets are a copy of those on the sphere, where `SphericalHarmonics.isMultiplicityFree` gives the parts.

## Provenance

W. Wu, a note on the deduction-projection method for random products with symmetry, Alignment Research Center, Example 4. Print checks the Gelfand trick of its Lemma 2 and cites the harmonic polynomials as the parts; the proof here does not use the trick.
-/

namespace AISafetyAtlas.Learning.SphereGelfandPair

open MeasureTheory Metric MultiplicityFree SphericalHarmonics HarmonicPolynomials

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem det_mul (a b : E ≃ₗᵢ[ℝ] E) : LinearMap.det ((a * b).toLinearEquiv : E →ₗ[ℝ] E) = LinearMap.det (a.toLinearEquiv : E →ₗ[ℝ] E) * LinearMap.det (b.toLinearEquiv : E →ₗ[ℝ] E) := by
  rw [← LinearMap.det_comp]; rfl

/-- **The rotations of `E` as a group**: the linear maps that keep lengths and orientation. -/
public def rotations (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Subgroup (E ≃ₗᵢ[ℝ] E) where
  carrier := {R | LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1}
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [det_mul, ha, hb, one_mul]
  one_mem' := by simp only [Set.mem_ofPred_eq]; exact LinearMap.det_id
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    have := det_mul a⁻¹ a
    rw [inv_mul_cancel, ha, mul_one] at this
    rw [← this]; exact LinearMap.det_id

/-- **A rotation as a continuous linear map.** -/
@[expose] public noncomputable def toCLM (g : rotations E) : E →L[ℝ] E := ((g : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E)

/-- The rotations carry the topology of the operator norm. -/
public noncomputable instance : TopologicalSpace (rotations E) := TopologicalSpace.induced toCLM inferInstance

private theorem toCLM_injective : Function.Injective (toCLM (E := E)) := fun _ _ h =>
  Subtype.ext (LinearIsometryEquiv.ext fun x => congrArg (fun T : E →L[ℝ] E => T x) h)

private theorem isEmbedding_toCLM : Topology.IsEmbedding (toCLM (E := E)) := ⟨⟨rfl⟩, toCLM_injective⟩

private theorem toCLM_mul (a b : rotations E) : toCLM (a * b) = toCLM a * toCLM b := by
  ext; rfl

private theorem toCLM_inv (a : rotations E) : toCLM a⁻¹ = ContinuousLinearMap.adjoint (toCLM a) := by
  simp only [toCLM, LinearIsometryEquiv.adjoint_eq_symm]; rfl

private theorem continuous_toCLM : Continuous (toCLM (E := E)) := continuous_induced_dom

public instance : IsTopologicalGroup (rotations E) where
  continuous_mul := by
    refine continuous_induced_rng.2 ?_
    have : (toCLM ∘ fun p : rotations E × rotations E => p.1 * p.2) = fun p => toCLM p.1 * toCLM p.2 := funext fun p => toCLM_mul p.1 p.2
    rw [this]
    exact (continuous_toCLM.comp continuous_fst).mul (continuous_toCLM.comp continuous_snd)
  continuous_inv := by
    refine continuous_induced_rng.2 ?_
    have : (toCLM ∘ fun a : rotations E => a⁻¹) = fun a => ContinuousLinearMap.adjoint (toCLM a) := funext toCLM_inv
    rw [this]
    exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.comp continuous_toCLM

public instance : T2Space (rotations E) := isEmbedding_toCLM.t2Space

private theorem range_toCLM : Set.range (toCLM (E := E)) = {T | (∀ x, ‖T x‖ = ‖x‖) ∧ T.det = 1} := by
  ext T
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨fun x => (g : E ≃ₗᵢ[ℝ] E).norm_map x, g.2⟩
  · rintro ⟨hn, hd⟩
    let L : E →ₗᵢ[ℝ] E := ⟨(T : E →ₗ[ℝ] E), hn⟩
    let R := L.toLinearIsometryEquiv rfl
    exact ⟨⟨R, hd⟩, ContinuousLinearMap.ext fun x => rfl⟩

public instance : CompactSpace (rotations E) := by
  refine ⟨isEmbedding_toCLM.isCompact_iff.2 ?_⟩
  rw [Set.image_univ, range_toCLM]
  refine (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset ?_ ?_
  · have e : {T : E →L[ℝ] E | (∀ x, ‖T x‖ = ‖x‖) ∧ T.det = 1} = (⋂ x, {T : E →L[ℝ] E | ‖T x‖ = ‖x‖}) ∩ {T | T.det = 1} := by
      ext T; simp
    rw [e]
    refine IsClosed.inter (isClosed_iInter fun x => isClosed_eq ((ContinuousLinearMap.apply ℝ E x).continuous.norm) continuous_const) ?_
    exact isClosed_eq ContinuousLinearMap.continuous_det continuous_const
  · rintro T ⟨hn, -⟩
    rw [mem_closedBall_zero_iff]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [hn, one_mul]

/-- **The rotations that fix a point `u`**, a copy of the rotations of the space orthogonal to `u`. -/
public def fixing (u : E) : Subgroup (rotations E) where
  carrier := {g | (g : E ≃ₗᵢ[ℝ] E) u = u}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hb, ha]
  one_mem' := rfl
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Subgroup.coe_inv, LinearIsometryEquiv.coe_inv]
    conv_lhs => rw [← ha]
    exact (a : E ≃ₗᵢ[ℝ] E).symm_apply_apply u

private theorem continuous_apply (u : E) : Continuous fun g : rotations E => (g : E ≃ₗᵢ[ℝ] E) u :=
  show Continuous fun g => toCLM g u from (ContinuousLinearMap.apply ℝ E u).continuous.comp continuous_toCLM

/-- **A coset `g H` goes to the point `g u`.** For the rotations fixing `u` this identifies the cosets with the sphere. -/
@[expose] public def point (u : sphere (0 : E) 1) : rotations E ⧸ fixing (u : E) → sphere (0 : E) 1 :=
  Quotient.lift (fun g : rotations E => turn (g : E ≃ₗᵢ[ℝ] E) u) fun a b h => by
    have h' : (a⁻¹ * b : rotations E) ∈ fixing (u : E) := QuotientGroup.leftRel_apply.1 h
    change ((a⁻¹ * b : rotations E) : E ≃ₗᵢ[ℝ] E) u = u at h'
    rw [Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, Subgroup.coe_inv, LinearIsometryEquiv.coe_inv,
      LinearIsometryEquiv.symm_apply_eq] at h'
    exact Subtype.ext h'.symm

public theorem point_mk (u : sphere (0 : E) 1) (g : rotations E) : point u (QuotientGroup.mk g) = turn (g : E ≃ₗᵢ[ℝ] E) u := rfl

public theorem continuous_point (u : sphere (0 : E) 1) : Continuous (point u) :=
  continuous_quot_lift _ ((continuous_apply (u : E)).subtype_mk _)

private theorem point_smul (u : sphere (0 : E) 1) (a : rotations E) (y : rotations E ⧸ fixing (u : E)) :
    point u (a • y) = turn (a : E ≃ₗᵢ[ℝ] E) (point u y) := by
  induction y using QuotientGroup.induction_on with
  | H g => rfl

private theorem point_bijective (h2 : 2 ≤ Module.finrank ℝ E) (u : sphere (0 : E) 1) : Function.Bijective (point u) := by
  refine ⟨fun y z h => ?_, fun y => ?_⟩
  · induction y using QuotientGroup.induction_on with
    | H a =>
    induction z using QuotientGroup.induction_on with
    | H b =>
    refine QuotientGroup.eq.2 ?_
    change ((a⁻¹ * b : rotations E) : E ≃ₗᵢ[ℝ] E) u = u
    rw [Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, Subgroup.coe_inv, LinearIsometryEquiv.coe_inv,
      LinearIsometryEquiv.symm_apply_eq]
    exact (congrArg Subtype.val h).symm
  · obtain ⟨R, hR⟩ := exists_turn h2 u y
    exact ⟨QuotientGroup.mk ⟨R.1, R.2⟩, hR⟩

private theorem isMultiplicityFree_comp {G G' X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {U : G → X →ₗᵢ[ℂ] X} {ι : Type*}
    {V : ι → Submodule ℂ X} (h : IsMultiplicityFree U V) (σ : G' → G) (hσ : Function.Surjective σ) : IsMultiplicityFree (fun a => U (σ a)) V := by
  refine ⟨h.closed, h.ne_bot, fun i a => h.stable i (σ a), fun i W hW cW sW => h.irreducible i W hW cW fun b x hx => ?_, h.orth, h.dense,
    fun i j hT => h.noniso i j ?_⟩
  · obtain ⟨a, rfl⟩ := hσ b; exact sW a x hx
  · obtain ⟨T, hT⟩ := hT
    exact ⟨T, fun b x y hxy => by obtain ⟨a, rfl⟩ := hσ b; exact hT a x y hxy⟩

private theorem cmp_congr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f f' : α → β} (h : f = f')
    (hf : MeasurePreserving f μ ν) (hf' : MeasurePreserving f' μ ν) (g : Lp ℂ 2 ν) :
    Lp.compMeasurePreserving f hf g = Lp.compMeasurePreserving f' hf' g := by
  subst h; rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (rotations E)] [BorelSpace (rotations E)]

/-- **The harmonic polynomials of degree `d` as functions on the cosets**: `g H` goes to `p (g u)`. -/
@[expose] public noncomputable def cosetHarmonics (ρ : Measure (rotations E)) [IsProbabilityMeasure ρ] (u : sphere (0 : E) 1)
    [MeasurableSpace (rotations E ⧸ fixing (u : E))] [BorelSpace (rotations E ⧸ fixing (u : E))] (d : ℕ) : Submodule ℂ (Lp ℂ 2 (GelfandPairs.quotientMeasure ρ (fixing (u : E)))) :=
  (harmonic (Module.finrank ℝ E) d).map ((ContinuousMap.toLp (E := ℂ) 2 (GelfandPairs.quotientMeasure ρ (fixing (u : E))) ℂ).toLinearMap ∘ₗ
    (ContinuousMap.compRightAlgHom ℂ ℂ ⟨point u, continuous_point u⟩).toLinearMap ∘ₗ (poly (E := E)).toLinearMap)

/-- **Example 4 of Wu's note: the rotations and the rotations fixing a point form a Gelfand pair**, in dimension at least three, with the harmonic polynomials of each degree as the parts. The measure is any probability measure on the rotations that left multiplication keeps, so it covers the normalized Haar measure. -/
public theorem isGelfandDecomposition_sphere (u : sphere (0 : E) 1) [MeasurableSpace (rotations E ⧸ fixing (u : E))]
    [BorelSpace (rotations E ⧸ fixing (u : E))] (ρ : Measure (rotations E)) [ρ.IsMulLeftInvariant] [IsProbabilityMeasure ρ]
    (h3 : 3 ≤ Module.finrank ℝ E) :
    GelfandPairs.IsGelfandDecomposition ρ (fixing (u : E)) (cosetHarmonics ρ u) := by
  set q := GelfandPairs.quotientMeasure ρ (fixing (u : E))
  have h2 : 2 ≤ Module.finrank ℝ E := by omega
  have mP : Measurable (point u) := (continuous_point u).measurable
  set π : Measure (sphere (0 : E) 1) := q.map (point u)
  have : IsProbabilityMeasure π := Measure.isProbabilityMeasure_map mP.aemeasurable
  let Φ : rotations E ⧸ fixing (u : E) ≃ₜ sphere (0 : E) 1 :=
    (continuous_point u).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (point_bijective h2 u))
  have hΦ : (Φ : rotations E ⧸ fixing (u : E) → sphere (0 : E) 1) = point u := rfl
  have pres : MeasurePreserving (point u) q π := ⟨mP, rfl⟩
  have pres' : MeasurePreserving Φ.symm π q := by
    refine ⟨Φ.symm.continuous.measurable, ?_⟩
    rw [Measure.map_map Φ.symm.continuous.measurable mP, ← hΦ, Φ.symm_comp_self, Measure.map_id]
  have hπ : ∀ R : Rotation E, MeasurePreserving (turn R.1) π π := fun R => by
    let a : rotations E := ⟨R.1, R.2⟩
    have e : turn R.1 ∘ point u = point u ∘ GelfandPairs.turn (fixing (u : E)) a⁻¹ := funext fun y => by
      simp only [Function.comp_apply, GelfandPairs.turn, inv_inv]; rw [point_smul]
    refine ⟨(continuous_turn R.1).measurable, ?_⟩
    rw [Measure.map_map (continuous_turn R.1).measurable mP, e, ← Measure.map_map mP (GelfandPairs.measurePreserving_turn (ρ := ρ) a⁻¹).measurable,
      (GelfandPairs.measurePreserving_turn (ρ := ρ) a⁻¹).map_eq]
  let Ψ₀ := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) (point u) pres
  have back : ∀ g, Ψ₀ (Lp.compMeasurePreserving Φ.symm pres' g) = g := fun g => by
    change Lp.compMeasurePreserving (point u) pres (Lp.compMeasurePreserving Φ.symm pres' g) = g
    rw [← Lp.compMeasurePreserving_comp_apply, cmp_congr (f' := id) (by rw [← hΦ, Φ.symm_comp_self]) _ (.id q), Lp.compMeasurePreserving_id_apply]
  let Ψ : Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 q := LinearIsometryEquiv.ofSurjective Ψ₀ fun g => ⟨_, back g⟩
  let σ : rotations E → Rotation E := fun a => ⟨(a⁻¹ : rotations E), (a⁻¹ : rotations E).2⟩
  have hσ : Function.Surjective σ := fun R => ⟨(⟨R.1, R.2⟩ : rotations E)⁻¹, by simp [σ]⟩
  have hU : ∀ a f, Ψ (moves hπ (σ a) f) = moves (GelfandPairs.measurePreserving_turn (ρ := ρ) (H := fixing (u : E))) a (Ψ f) := fun a f => by
    change Lp.compMeasurePreserving (point u) pres (Lp.compMeasurePreserving (turn (σ a).1) (hπ (σ a)) f) =
      Lp.compMeasurePreserving (GelfandPairs.turn (fixing (u : E)) a) (GelfandPairs.measurePreserving_turn a) (Lp.compMeasurePreserving (point u) pres f)
    rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
    refine cmp_congr (funext fun y => ?_) _ _ f
    simp only [Function.comp_apply, GelfandPairs.turn]; rw [point_smul]
  have main := (isMultiplicityFree_comp (isMultiplicityFree hπ h3) σ hσ).transport Ψ hU
  have parts : (fun d => (sphericalHarmonics π d).comap (Ψ.symm.toLinearEquiv : Lp ℂ 2 q →ₗ[ℂ] Lp ℂ 2 π)) = cosetHarmonics ρ u := by
    funext d
    rw [Submodule.comap_equiv_eq_map_symm, sphericalHarmonics, ← Submodule.map_comp, cosetHarmonics]
    congr 1
  rw [parts] at main
  exact main

end AISafetyAtlas.Learning.SphereGelfandPair

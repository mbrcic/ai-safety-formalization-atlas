module

public import AISafetyAtlas.Examples.Learning.GelfandPairs
public import AISafetyAtlas.Learning.MergedParts
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-!
# The cube with all its symmetries

The symmetries of the cube `{±1}ⁿ` are the changes of sign together with the permutations of the coordinates.

* `isGelfandDecomposition_octahedral` -- **Example 6 of Wu's note: this group and its permutations form a Gelfand pair, and its parts are the homogeneous polynomials** of the degrees `0, …, n`.
* `finrank_degree_part`, `square_parts` -- the part of degree `d` has `n.choose d` dimensions; for the square these are `1`, `2` and `1`.
* `reflections_eigenfunctions` -- Remark 7, first half: an operator that commutes with the changes of sign has the monomials as its eigenfunctions.
* `octahedral_eigenvalues` -- **Remark 7, second half: if it commutes with the permutations too, two monomials of one degree have the same eigenvalue.**
-/

namespace AISafetyAtlas.Examples.Learning.CubeSymmetries

open MeasureTheory Finset
open AISafetyAtlas.Learning.MultiplicityFree AISafetyAtlas.Learning.GelfandPairs AISafetyAtlas.Examples.Learning.GelfandPairs
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- The permutation `σ` moves the coordinate `i` to the place `σ i`. -/
@[expose] public def permute (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (Cube n) where
  toFun σ :=
    { toFun := fun x => Multiplicative.ofAdd fun i => x.toAdd (σ⁻¹ i)
      invFun := fun x => Multiplicative.ofAdd fun i => x.toAdd (σ i)
      left_inv := fun x => by apply Multiplicative.toAdd.injective; funext i; simp
      right_inv := fun x => by apply Multiplicative.toAdd.injective; funext i; simp
      map_mul' := fun x y => rfl }
  map_one' := rfl
  map_mul' σ τ := by ext x; rfl

/-- **The octahedral group**, `(ℤ/2ℤ)ⁿ ⋊ Sₙ`. -/
public abbrev Octahedral (n : ℕ) := Cube n ⋊[permute n] Equiv.Perm (Fin n)

/-- A finite group with the discrete topology. -/
public instance : TopologicalSpace (Octahedral n) := ⊥
public instance : DiscreteTopology (Octahedral n) := ⟨rfl⟩
public instance : IsTopologicalGroup (Octahedral n) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology
public instance : Finite (Octahedral n) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
public instance : CompactSpace (Octahedral n) := Finite.compactSpace
public instance : MeasurableSpace (Octahedral n) := borel _
public instance : BorelSpace (Octahedral n) := ⟨rfl⟩

/-- The permutations, as a subgroup. -/
@[expose] public def permutations (n : ℕ) : Subgroup (Octahedral n) := (SemidirectProduct.inr : Equiv.Perm (Fin n) →* Octahedral n).range

/-- **The cosets are the points of the cube**: the coset of `(x, σ)` is the point `x`. -/
@[expose] public def corner : Octahedral n ⧸ permutations n → Cube n := Quotient.lift (fun g : Octahedral n => g.left) fun a b h => by
  obtain ⟨σ, hσ⟩ := QuotientGroup.leftRel_apply.1 h
  have : b = a * SemidirectProduct.inr σ := by rw [hσ]; group
  rw [this, SemidirectProduct.mul_left, SemidirectProduct.left_inr, map_one, mul_one]

public theorem corner_mk (g : Octahedral n) : corner (QuotientGroup.mk g) = g.left := rfl

private theorem corner_smul (a : Octahedral n) (y : Octahedral n ⧸ permutations n) : corner (a • y) = a.left * permute n a.right (corner y) := by
  induction y using QuotientGroup.induction_on with
  | H g => rfl

private theorem corner_bijective : Function.Bijective (corner (n := n)) := by
  refine ⟨fun y z h => ?_, fun x => ⟨QuotientGroup.mk (SemidirectProduct.inl x), SemidirectProduct.left_inl x⟩⟩
  induction y using QuotientGroup.induction_on with
  | H a =>
  induction z using QuotientGroup.induction_on with
  | H b =>
  refine QuotientGroup.eq.2 ⟨a.right⁻¹ * b.right, ?_⟩
  have h : a.left = b.left := h
  ext1
  · rw [SemidirectProduct.left_inr, SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.inv_right, ← h, ← map_mul, inv_mul_cancel, map_one]
  · rfl

section
variable (ρ : Measure (Octahedral n)) [ρ.IsMulLeftInvariant] [IsProbabilityMeasure ρ] [MeasurableSpace (Octahedral n ⧸ permutations n)] [BorelSpace (Octahedral n ⧸ permutations n)]

private theorem discrete_quotient : DiscreteTopology (Octahedral n ⧸ permutations n) := inferInstance

private theorem continuous_corner : Continuous (corner (n := n)) := continuous_of_discreteTopology

/-- The monomial `x_S` at the corner of a coset. -/
@[expose] public noncomputable def cosetMonomial (S : Finset (Fin n)) (y : Octahedral n ⧸ permutations n) : ℂ := ∏ i ∈ S, (bitSign ((corner y).toAdd i) : ℂ)

public theorem memLp_monomial (S : Finset (Fin n)) : MemLp (cosetMonomial S) 2 (quotientMeasure ρ (permutations n)) :=
  MemLp.of_bound (continuous_of_discreteTopology (f := cosetMonomial S)).aestronglyMeasurable 1 (.of_forall fun y => by
    rw [cosetMonomial, norm_prod]; exact (prod_eq_one fun i _ => Circle.norm_coe _).le)

private theorem sign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  have := (monomialHom 1 univ).map_mul (Multiplicative.ofAdd fun _ => a) (Multiplicative.ofAdd fun _ => b)
  simpa [monomialHom] using this

/-- The monomial `x_S`, as a square integrable function on the cosets. -/
@[expose] public noncomputable def monomialL2 (S : Finset (Fin n)) : Lp ℂ 2 (quotientMeasure ρ (permutations n)) := (memLp_monomial ρ S).toLp

public theorem monomialL2_ae (S : Finset (Fin n)) : monomialL2 ρ S =ᵐ[quotientMeasure ρ (permutations n)] cosetMonomial S := (memLp_monomial ρ S).coeFn_toLp

/-- **The homogeneous polynomials of degree `d`**: the span of the monomials of that degree. -/
@[expose] public noncomputable def homogeneous (d : Fin (n + 1)) : Submodule ℂ (Lp ℂ 2 (quotientMeasure ρ (permutations n))) := Submodule.span ℂ (monomialL2 ρ '' {S | #S = d})

private theorem measurePreserving_corner : MeasurePreserving (corner (n := n)) (quotientMeasure ρ (permutations n)) (cubeMeasure n) := by
  have mc : Measurable (corner (n := n)) := continuous_corner.measurable
  refine ⟨mc, ?_⟩
  have mk : Measurable (QuotientGroup.mk : Octahedral n → Octahedral n ⧸ permutations n) := continuous_quotient_mk'.measurable
  have ml : Measurable fun g : Octahedral n => g.left := (continuous_of_discreteTopology (f := fun g : Octahedral n => g.left)).measurable
  rw [quotientMeasure, Measure.map_map mc mk]
  change ρ.map (fun g : Octahedral n => g.left) = _
  have : IsProbabilityMeasure (ρ.map fun g : Octahedral n => g.left) := Measure.isProbabilityMeasure_map ml.aemeasurable
  have : (ρ.map fun g : Octahedral n => g.left).IsMulLeftInvariant := ⟨fun x => by
    have mx : Measurable fun y : Cube n => x * y := (continuous_const_mul x).measurable
    rw [Measure.map_map mx ml]
    have : (fun y : Cube n => x * y) ∘ (fun g : Octahedral n => g.left) = (fun g : Octahedral n => g.left) ∘ fun g => SemidirectProduct.inl x * g := by
      funext g; simp [SemidirectProduct.mul_left]
    rw [this, ← Measure.map_map ml (measurable_const_mul _), map_mul_left_eq_self]⟩
  have e := Measure.isMulInvariant_eq_smul_of_compactSpace (ρ.map fun g : Octahedral n => g.left) (cubeMeasure n)
  have one := congrArg (fun μ : Measure (Cube n) => μ Set.univ) e
  simp only [measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at one
  rw [e]
  have : Measure.haarScalarFactor (ρ.map fun g : Octahedral n => g.left) (cubeMeasure n) = 1 := by exact_mod_cast one.symm
  rw [this, one_smul]

private theorem cmp_congr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f f' : α → β} (h : f = f')
    (hf : MeasurePreserving f μ ν) (hf' : MeasurePreserving f' μ ν) (g : Lp ℂ 2 ν) :
    Lp.compMeasurePreserving f hf g = Lp.compMeasurePreserving f' hf' g := by
  subst h; rfl

/-- A symmetry sends a monomial to a number times a monomial of the same degree. -/
private theorem moves_monomial (a : Octahedral n) (S : Finset (Fin n)) :
    ∃ c : ℂ, moves (measurePreserving_turn (ρ := ρ) (H := permutations n)) a (monomialL2 ρ S) = c • monomialL2 ρ (S.map a.right.toEmbedding) := by
  refine ⟨∏ i ∈ S.map a.right.toEmbedding, (bitSign (a.left⁻¹.toAdd i) : ℂ), ?_⟩
  refine Lp.ext ?_
  have hT := measurePreserving_turn (ρ := ρ) (H := permutations n) a
  filter_upwards [Lp.coeFn_compMeasurePreserving (monomialL2 ρ S) hT, hT.quasiMeasurePreserving.ae (monomialL2_ae ρ S), Lp.coeFn_smul (∏ i ∈ S.map a.right.toEmbedding, (bitSign (a.left⁻¹.toAdd i) : ℂ)) (monomialL2 ρ (S.map a.right.toEmbedding)),
    monomialL2_ae ρ (S.map a.right.toEmbedding)] with y h1 h2 h3 h4
  refine h1.trans ?_
  rw [Function.comp_apply, h2, h3, Pi.smul_apply, h4, smul_eq_mul, cosetMonomial, cosetMonomial, ← prod_mul_distrib, prod_map]
  refine prod_congr rfl fun i _ => ?_
  rw [turn, corner_smul, SemidirectProduct.inv_left, SemidirectProduct.inv_right, ← map_mul]
  have (z : Cube n) : (permute n a.right⁻¹ z).toAdd i = z.toAdd (a.right i) := by
    change z.toAdd ((a.right⁻¹)⁻¹ i) = _; rw [inv_inv]
  rw [this, toAdd_mul, Pi.add_apply, sign_add, Circle.coe_mul]
  rfl

/-- The changes of sign alone have one line for each monomial. -/
private theorem lines : IsMultiplicityFree (fun x : Cube n => moves (measurePreserving_turn (ρ := ρ) (H := permutations n)) (SemidirectProduct.inl x)) fun S : Finset (Fin n) => ℂ ∙ monomialL2 ρ S := by
  let _ : MeasurableSpace (Cube n ⧸ (⊥ : Subgroup (Cube n))) := borel _
  have : BorelSpace (Cube n ⧸ (⊥ : Subgroup (Cube n))) := ⟨rfl⟩
  set q := quotientMeasure ρ (permutations n)
  set q' := quotientMeasure (cubeMeasure n) (⊥ : Subgroup (Cube n))
  let pt : Octahedral n ⧸ permutations n → Cube n ⧸ (⊥ : Subgroup (Cube n)) := fun y => QuotientGroup.mk (corner y)
  have mk : Measurable (QuotientGroup.mk : Cube n → Cube n ⧸ (⊥ : Subgroup (Cube n))) := continuous_quotient_mk'.measurable
  have pres : MeasurePreserving pt q q' := ⟨mk.comp continuous_corner.measurable, by
    change q.map (QuotientGroup.mk ∘ corner) = _
    rw [← Measure.map_map mk continuous_corner.measurable, (measurePreserving_corner ρ).map_eq]; rfl⟩
  have bij : Function.Bijective pt := by
    refine Function.Bijective.comp (g := (QuotientGroup.mk : Cube n → Cube n ⧸ (⊥ : Subgroup (Cube n)))) ⟨fun x y h => ?_, QuotientGroup.mk_surjective⟩ corner_bijective
    have := QuotientGroup.eq.1 h
    rw [Subgroup.mem_bot, inv_mul_eq_one] at this; exact this
  let e := Equiv.ofBijective pt bij
  have me : Measurable e.symm := (continuous_of_discreteTopology (f := e.symm)).measurable
  have pres' : MeasurePreserving e.symm q' q := by
    refine ⟨me, ?_⟩
    rw [← pres.map_eq, Measure.map_map me pres.measurable]
    have : e.symm ∘ pt = id := funext fun y => e.symm_apply_apply y
    rw [this, Measure.map_id]
  let Ψ₀ := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) pt pres
  have back : ∀ g, Ψ₀ (Lp.compMeasurePreserving e.symm pres' g) = g := fun g => by
    change Lp.compMeasurePreserving pt pres (Lp.compMeasurePreserving e.symm pres' g) = g
    rw [← Lp.compMeasurePreserving_comp_apply, cmp_congr (f := e.symm ∘ pt) (f' := id) (funext fun y => e.symm_apply_apply y) _ (.id q), Lp.compMeasurePreserving_id_apply]
  let Ψ : Lp ℂ 2 q' ≃ₗᵢ[ℂ] Lp ℂ 2 q := LinearIsometryEquiv.ofSurjective Ψ₀ fun g => ⟨_, back g⟩
  have main := (cube_monomials n).1.transport Ψ (U' := fun x : Cube n => moves (measurePreserving_turn (ρ := ρ) (H := permutations n)) (SemidirectProduct.inl x)) fun x f => by
    change Lp.compMeasurePreserving pt pres (Lp.compMeasurePreserving (turn ⊥ x) (measurePreserving_turn x) f) =
      Lp.compMeasurePreserving (turn (permutations n) (SemidirectProduct.inl x)) (measurePreserving_turn _) (Lp.compMeasurePreserving pt pres f)
    rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
    refine cmp_congr (funext fun y => ?_) _ _ f
    simp only [Function.comp_apply, turn, pt, ← map_inv, corner_smul, SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply]
    rfl
  have parts : (fun S : Finset (Fin n) => (ℂ ∙ character (cubeMeasure n) ⊥ (monomial n S)).comap (Ψ.symm.toLinearEquiv : Lp ℂ 2 q →ₗ[ℂ] Lp ℂ 2 q')) = fun S => ℂ ∙ monomialL2 ρ S := by
    funext S
    rw [Submodule.comap_equiv_eq_map_symm, Submodule.map_span, Set.image_singleton]
    congr 2
    change Lp.compMeasurePreserving pt pres (character (cubeMeasure n) ⊥ (monomial n S)) = _
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving (character (cubeMeasure n) ⊥ (monomial n S)) pres, pres.quasiMeasurePreserving.ae ((cube_monomials n).2 S), monomialL2_ae ρ S] with y h1 h2 h3
    rw [h1, Function.comp_apply, h2, h3, monomial_mk, cosetMonomial]
    exact map_prod Circle.coeHom _ _
  rw [parts] at main
  exact main

private def degree (S : Finset (Fin n)) : Fin (n + 1) := ⟨#S, Nat.lt_succ_of_le (by simpa using card_le_univ S)⟩

private theorem degree_surjective : Function.Surjective (degree (n := n)) := fun d => by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := d) (by simpa using Nat.lt_succ_iff.1 d.2)
  exact ⟨S, Fin.ext hS⟩

private theorem carried (a : Octahedral n) (S : Finset (Fin n)) : ∀ f ∈ ℂ ∙ monomialL2 ρ S, moves (measurePreserving_turn (ρ := ρ) (H := permutations n)) a f ∈ ℂ ∙ monomialL2 ρ (S.map a.right.toEmbedding) := by
  intro f hf
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
  obtain ⟨c', h⟩ := moves_monomial ρ a S
  rw [map_smul, h]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

private theorem joined (S T : Finset (Fin n)) (h : degree S = degree T) : ∃ a : Octahedral n, ∀ f ∈ ℂ ∙ monomialL2 ρ S, moves (measurePreserving_turn (ρ := ρ) (H := permutations n)) a f ∈ ℂ ∙ monomialL2 ρ T := by
  have h : #S = #T := congrArg Fin.val h
  let σ : Equiv.Perm (Fin n) := (Finset.equivOfCardEq h).extendSubtype
  have : S.map σ.toEmbedding = T := eq_of_subset_of_card_le (fun i hi => by
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    exact (Finset.equivOfCardEq h).extendSubtype_mem j hj) (by rw [card_map, h])
  refine ⟨SemidirectProduct.inr σ, fun f hf => ?_⟩
  have := carried ρ (SemidirectProduct.inr σ) S f hf
  rwa [SemidirectProduct.right_inr, ‹S.map σ.toEmbedding = T›] at this

private theorem inverse (x : Cube n) : ∃ y : Cube n, ∀ f, moves (measurePreserving_turn (ρ := ρ) (H := permutations n)) (SemidirectProduct.inl x) (moves (measurePreserving_turn (ρ := ρ) (H := permutations n)) (SemidirectProduct.inl y) f) = f := by
  refine ⟨x⁻¹, fun f => ?_⟩
  change Lp.compMeasurePreserving _ (measurePreserving_turn _) (Lp.compMeasurePreserving _ (measurePreserving_turn _) f) = f
  rw [← Lp.compMeasurePreserving_comp_apply, cmp_congr (f' := id) (funext fun y => ?_) _ (.id _), Lp.compMeasurePreserving_id_apply]
  simp only [Function.comp_apply, turn, map_inv, inv_inv, smul_inv_smul, id]

private theorem merged_eq : IsMultiplicityFree.merged (fun S : Finset (Fin n) => ℂ ∙ monomialL2 ρ S) degree = homogeneous ρ := by
  funext d
  have : (⨆ S : Finset (Fin n), ⨆ _ : degree S = d, ℂ ∙ monomialL2 ρ S) = homogeneous ρ d := by
    refine le_antisymm (iSup₂_le fun S hS => (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨S, congrArg Fin.val hS, rfl⟩)) (Submodule.span_le.2 ?_)
    rintro _ ⟨S, hS, rfl⟩
    exact le_iSup₂ (f := fun (S : Finset (Fin n)) (_ : degree S = d) => ℂ ∙ monomialL2 ρ S) S (Fin.ext hS) (Submodule.mem_span_singleton_self _)
  have : FiniteDimensional ℂ (homogeneous ρ d) := FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  rw [IsMultiplicityFree.merged, ‹(⨆ S : Finset (Fin n), ⨆ _ : degree S = d, ℂ ∙ monomialL2 ρ S) = homogeneous ρ d›]
  exact (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq

/-- **Example 6 of Wu's note.** The symmetries of the cube and the permutations of its coordinates form a Gelfand pair, and the parts are the homogeneous polynomials of the degrees `0, …, n`. The measure is any probability measure on the group that left multiplication keeps, which is the uniform one. -/
public theorem isGelfandDecomposition_octahedral : IsGelfandDecomposition ρ (permutations n) (homogeneous ρ) := by
  have := AISafetyAtlas.Learning.MultiplicityFree.IsMultiplicityFree.merge (lines ρ) (inverse ρ) (W := moves (measurePreserving_turn (ρ := ρ) (H := permutations n))) (fun x => ⟨SemidirectProduct.inl x, rfl⟩) degree_surjective
    (fun a S => ⟨S.map a.right.toEmbedding, Fin.ext (card_map _), carried ρ a S⟩) (joined ρ)
  rwa [merged_eq] at this

/-- The homogeneous polynomials of degree `d` have `n.choose d` dimensions. -/
public theorem finrank_degree_part (d : Fin (n + 1)) : Module.finrank ℂ (homogeneous ρ d) = n.choose d := by
  have h := lines ρ
  have li : LinearIndependent ℂ (monomialL2 ρ) := linearIndependent_of_ne_zero_of_inner_eq_zero (fun S e => h.ne_bot S (by rw [e, Submodule.span_zero_singleton]))
    fun S T ne => (h.orth S T ne).inner_eq (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton_self _)
  have li' := li.comp (fun S : {S : Finset (Fin n) // #S = d} => S.1) Subtype.val_injective
  have := finrank_span_eq_card li'
  rw [Set.range_comp, show Set.range (fun S : {S : Finset (Fin n) // #S = d} => S.1) = {S | #S = d} from Subtype.range_coe_subtype] at this
  rw [homogeneous]
  refine this.trans ?_
  rw [Fintype.card_finset_len, Fintype.card_fin]

/-- **Remark 7, the changes of sign.** The monomials are eigenfunctions of every operator that commutes with them. -/
public theorem reflections_eigenfunctions {K : Lp ℂ 2 (quotientMeasure ρ (permutations n)) →L[ℂ] Lp ℂ 2 (quotientMeasure ρ (permutations n))}
    (hK : ∀ (x : Cube n) f, K (moves (measurePreserving_turn (ρ := ρ) (H := permutations n)) (SemidirectProduct.inl x) f) = moves (measurePreserving_turn (ρ := ρ) (H := permutations n)) (SemidirectProduct.inl x) (K f)) :
    ∃ c : Finset (Fin n) → ℂ, ∀ S, K (monomialL2 ρ S) = c S • monomialL2 ρ S := by
  choose c hc using fun S => (lines ρ).exists_scalar hK S
  exact ⟨c, fun S => hc S _ (Submodule.mem_span_singleton_self _)⟩

/-- The step of print's proof that uses the changes of sign: a closed subspace that they keep contains a monomial or is orthogonal to it. -/
public theorem reflections_subspaces {S : Submodule ℂ (Lp ℂ 2 (quotientMeasure ρ (permutations n)))} (cS : IsClosed (S : Set (Lp ℂ 2 (quotientMeasure ρ (permutations n)))))
    (sS : ∀ (x : Cube n), ∀ f ∈ S, moves (measurePreserving_turn (ρ := ρ) (H := permutations n)) (SemidirectProduct.inl x) f ∈ S) (A : Finset (Fin n)) :
    monomialL2 ρ A ∈ S ∨ ∀ f ∈ S, ⟪monomialL2 ρ A, f⟫_ℂ = 0 :=
  (AISafetyAtlas.Learning.MultiplicityFree.IsMultiplicityFree.le_or_orth (lines ρ) (inverse ρ) cS sS A).imp (fun h => h (Submodule.mem_span_singleton_self _))
    fun h _ hf => h.inner_eq (Submodule.mem_span_singleton_self _) hf

/-- **Remark 7, all symmetries.** If an operator commutes with every symmetry of the cube, its eigenvalue at a monomial depends on the degree only. -/
public theorem octahedral_eigenvalues {K : Lp ℂ 2 (quotientMeasure ρ (permutations n)) →L[ℂ] Lp ℂ 2 (quotientMeasure ρ (permutations n))}
    (hK : ∀ (a : Octahedral n) f, K (moves (measurePreserving_turn (ρ := ρ) (H := permutations n)) a f) = moves (measurePreserving_turn (ρ := ρ) (H := permutations n)) a (K f)) :
    ∃ c : ℕ → ℂ, ∀ S, K (monomialL2 ρ S) = c #S • monomialL2 ρ S := by
  obtain ⟨c, hc⟩ := AISafetyAtlas.Learning.MultiplicityFree.IsMultiplicityFree.exists_scalar_merged (lines ρ) (W := moves (measurePreserving_turn (ρ := ρ) (H := permutations n))) (fun x => ⟨SemidirectProduct.inl x, rfl⟩) degree_surjective (joined ρ) hK
  refine ⟨fun d => if h : d < n + 1 then c ⟨d, h⟩ else 0, fun S => ?_⟩
  have lt : #S < n + 1 := (degree S).2
  simp only [lt, dite_true]
  exact hc S _ (Submodule.mem_span_singleton_self _)

end

/-- The square with its eight symmetries, under the uniform measure: the parts have the dimensions `1`, `2` and `1`. -/
public theorem square_parts [MeasurableSpace (Octahedral 2 ⧸ permutations 2)] [BorelSpace (Octahedral 2 ⧸ permutations 2)] :
    ∃ (ρ : Measure (Octahedral 2)) (_ : ρ.IsMulLeftInvariant) (_ : IsProbabilityMeasure ρ), IsGelfandDecomposition ρ (permutations 2) (homogeneous ρ) ∧
      Module.finrank ℂ (homogeneous ρ 0) = 1 ∧ Module.finrank ℂ (homogeneous ρ 1) = 2 ∧ Module.finrank ℂ (homogeneous ρ 2) = 1 := by
  have pr : IsProbabilityMeasure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Octahedral 2))) := ⟨by
    simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Octahedral 2)))⟩
  refine ⟨Measure.haarMeasure ⊤, inferInstance, pr, isGelfandDecomposition_octahedral _, ?_, ?_, ?_⟩ <;> rw [finrank_degree_part] <;> rfl

end AISafetyAtlas.Examples.Learning.CubeSymmetries

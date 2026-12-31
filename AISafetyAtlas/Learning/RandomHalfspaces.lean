module

public import AISafetyAtlas.Learning.SymmetricProducts
public import AISafetyAtlas.Learning.SphericalHarmonics
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
# The chance that all neurons of a random layer are active

A layer has `k` neurons with random weights, and its input is a Gaussian vector. What is the chance that all neurons are active on the same input? In other words, how much of the space lies in all of `k` random halfspaces? For three halfspaces the angles give the answer; according to the note below, no simple formula is known that works in general.

* `exists_halfspace_directions` -- **an estimate that goes through the neurons one by one and keeps at most `m` numbers has a mean squared error of at most `2⁻ᵏ / (m + 1)`,** for any number of neurons and any dimension. The numbers are inner products with fixed functions on the
  sphere, which are chosen before the weights are known.
* `harmonic_halfspace_error` -- **with the harmonic polynomials of degree at most `D` as the directions, the mean squared error is at most `2⁻ᵏ / N`,** where `N` is the number of harmonic polynomials of degree `D + 1`, in any dimension.
* `harmonic_halfspace_error_le_kept` -- if the degree is small against the dimension, `D + 2 ≤ n`, this is at most `2⁻ᵏ / r`, where `r` counts all the harmonic polynomials that are kept.
* `commuting_sphere` -- a sphere has enough symmetry for `AISafetyAtlas.Learning.SymmetricProducts`, as a reflection swaps any two points.
* `integral_active` -- only the direction of the input matters, so the chance is a mean over the sphere.

For comparison, `m` random inputs give a mean squared error of `(2⁻ᵏ - q) / m`, where `q` is the mean of the squared chance. So with at most `m` numbers per step the estimate, which draws no inputs, is about as good as `m` samples.

## Scope

* The weights are independent standard Gaussian vectors, and the error is a mean over their draw. Nothing is said about one given layer or about a trained network.
* The neurons have no bias. An input that lies on the boundary of a halfspace counts as active.
* The theorem counts the numbers that are kept. How to compute the inner products and at what cost is not treated.

## Provenance

J. Hilton's note "Deductive estimation for random halfspace intersections" (Alignment Research Center, 2025). Its section 7 has the bound with an extra factor of `k ^ 2` and says that the errors are in fact uncorrelated, which removes the factor; for the full analysis it points to another
document, *The error of the harmonic polynomials algorithm doesn't accumulate*. Here the bound has no factor, with the constant `1`. The note keeps the harmonic polynomials of degree at most `D`, and the linked document bounds the error by one part in the number `N` of harmonic polynomials of degree `D + 1`;
`harmonic_halfspace_error` shows this, through the decomposition in `AISafetyAtlas.Learning.SphericalHarmonics`. In the note itself `m` counts the harmonic polynomials of all degrees up to `D`, and it takes `m` to be `2` to a power that is small against `n`; `harmonic_halfspace_error_le_kept` has the bound with this `m`. The note works with Gaussian inputs in `ℝⁿ`; only their direction matters, as `integral_active` shows, so the functions live on the sphere.
-/

namespace AISafetyAtlas.Learning.RandomHalfspaces

open MeasureTheory ProbabilityTheory Finset SymmetricProducts CommutingKernels Metric MultiplicityFree SphericalHarmonics HarmonicPolynomials
open scoped ComplexConjugate
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The maps of the sphere that come from linear maps that keep all lengths. -/
@[expose] public def sphereMaps (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Set (sphere (0 : E) 1 → sphere (0 : E) 1) :=
  {φ | ∃ R : E ≃ₗᵢ[ℝ] E, ∀ x, (φ x : E) = R x}

private def act (R : E ≃ₗᵢ[ℝ] E) (x : sphere (0 : E) 1) : sphere (0 : E) 1 := ⟨R x, by simp⟩

variable [MeasurableSpace E]

/-- **The sphere has enough symmetry:** a reflection swaps any two points. -/
public theorem commuting_sphere {π : Measure (sphere (0 : E) 1)} [IsFiniteMeasure π] (hπ : ∀ φ ∈ sphereMaps E, MeasurePreserving φ π π) : Commuting (sphereMaps E) π := by
  refine commuting_of_swap (σ := id) (MeasurePreserving.id π) (fun x y => ?_) hπ
  have n : ‖(x : E)‖ = ‖(y : E)‖ := by simp
  refine ⟨act (Submodule.reflection (ℝ ∙ ((x : E) - y))ᗮ), ⟨_, fun _ => rfl⟩, Subtype.ext (Submodule.reflection_sub n), Subtype.ext ?_⟩
  change Submodule.reflection _ (y : E) = x
  exact (congrArg _ (Submodule.reflection_sub n).symm).trans (Submodule.reflection_reflection _ _)

variable [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem exists_unit : Nonempty (sphere (0 : E) 1) := by
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  exact ⟨⟨x, by simpa using hx⟩⟩

/-- The direction of a vector. The zero vector gets some fixed direction. -/
public noncomputable def direction (x : E) : sphere (0 : E) 1 :=
  open Classical in if h : x = 0 then exists_unit.some else ⟨‖x‖⁻¹ • x, by simp [norm_smul, h]⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem direction_of_ne {x : E} (h : x ≠ 0) : (direction x : E) = ‖x‖⁻¹ • x := by simp [direction, h]

private theorem measurable_direction : Measurable (direction (E := E)) := by
  classical
  refine (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurable_comp_iff.1 ?_
  have : (Subtype.val ∘ direction : E → E) = fun x => if x = 0 then ((exists_unit.some : sphere (0 : E) 1) : E) else ‖x‖⁻¹ • x := by
    funext x; by_cases h : x = 0
    · simp [direction, h]
    · simp [direction, h]
  rw [this]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

omit [Nontrivial E] in
private theorem map_inner {u : E} (hu : ‖u‖ = 1) : (stdGaussian E).map (fun θ => ⟪u, θ⟫) = gaussianReal 0 1 := by
  have := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ u)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian] at this
  simpa [hu] using this

private theorem ne_zero_ae : ∀ᵐ x ∂stdGaussian E, x ≠ 0 := by
  obtain ⟨u⟩ := exists_unit (E := E)
  have hu : ‖(u : E)‖ = 1 := by simp
  have z : (stdGaussian E).map (fun θ => ⟪(u : E), θ⟫) {0} = 0 := by rw [map_inner hu]; have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero; exact measure_singleton 0
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)] at z
  rw [ae_iff]
  exact measure_mono_null (fun x hx => by simp only [ne_eq, not_not, Set.mem_ofPred_eq] at hx; simp [hx]) z

/-- The law of the direction of a standard Gaussian vector: the uniform law on the sphere. -/
@[expose] public noncomputable def directionLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] : Measure (sphere (0 : E) 1) :=
  (stdGaussian E).map direction

public instance : IsProbabilityMeasure (directionLaw E) := Measure.isProbabilityMeasure_map measurable_direction.aemeasurable

/-- No rotation or reflection changes the uniform law. -/
public theorem measurePreserving_sphereMaps : ∀ φ ∈ sphereMaps E, MeasurePreserving φ (directionLaw E) (directionLaw E) := by
  rintro φ ⟨R, hR⟩
  have mφ : Measurable φ := by
    refine (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurable_comp_iff.1 ?_
    rw [show Subtype.val ∘ φ = fun x : sphere (0 : E) 1 => R x from funext hR]
    exact R.continuous.measurable.comp measurable_subtype_coe
  refine ⟨mφ, ?_⟩
  rw [directionLaw, Measure.map_map mφ measurable_direction]
  have e : φ ∘ direction =ᵐ[stdGaussian E] direction ∘ R := by
    filter_upwards [ne_zero_ae] with x hx
    refine Subtype.ext ?_
    have : R x ≠ 0 := by simpa using hx
    simp [hR, direction_of_ne hx, direction_of_ne this]
  rw [Measure.map_congr e, ← Measure.map_map measurable_direction R.continuous.measurable, stdGaussian_map]

/-- One neuron: is it active on `x`, if its weights are `v`? -/
@[expose] public noncomputable def active (v : E) (x : sphere (0 : E) 1) : ℝ := open Classical in if 0 ≤ ⟪(x : E), v⟫ then 1 else 0

omit [Nontrivial E] in
private theorem measurable_active : Measurable (Function.uncurry (active (E := E))) := by
  classical
  have m : Measurable fun q : E × sphere (0 : E) 1 => ⟪(q.2 : E), q.1⟫ := (by fun_prop : Continuous fun q : E × sphere (0 : E) 1 => ⟪(q.2 : E), q.1⟫).measurable
  exact Measurable.ite (measurableSet_le measurable_const m) measurable_const measurable_const

omit [Nontrivial E] in
private theorem half {u : E} (hu : ‖u‖ = 1) : (stdGaussian E).real {θ | 0 ≤ ⟪u, θ⟫} = 1 / 2 := by
  have m : Measurable fun θ : E => ⟪u, θ⟫ := by fun_prop
  have e : (stdGaussian E).real {θ | 0 ≤ ⟪u, θ⟫} = (gaussianReal 0 1).real (Set.Ici 0) := by
    rw [← map_inner hu, map_measureReal_apply m measurableSet_Ici]; rfl
  have s : (gaussianReal 0 1).real (Set.Iic 0) = (gaussianReal 0 1).real (Set.Ici 0) := by
    have := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at this
    conv_lhs => rw [← this]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]; congr 1; ext x; simp
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have z : (gaussianReal 0 1).real (Set.Iio 0) = (gaussianReal 0 1).real (Set.Iic 0) := measureReal_congr Iio_ae_eq_Iic
  have c := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Ici (a := (0 : ℝ)))
  rw [Set.compl_Ici, z, s] at c
  rw [e]; linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {V : ℕ → Ω → E}

/-- For a Gaussian input the chance that all neurons are active is a mean over the sphere. -/
public theorem integral_active (k : ℕ) (v : ℕ → E) : ∫ x, ∏ i ∈ range k, active (v i) x ∂directionLaw E = (stdGaussian E).real {x | ∀ i < k, 0 ≤ ⟪x, v i⟫} := by
  classical
  have m : Measurable fun x : sphere (0 : E) 1 => ∏ i ∈ range k, active (v i) x := Finset.measurable_prod _ fun i _ => measurable_active.comp (measurable_const.prodMk measurable_id)
  have ms : MeasurableSet {x : E | ∀ i < k, 0 ≤ ⟪x, v i⟫} := by
    simp only [Set.ofPred_forall]; exact .iInter fun i => .iInter fun _ => measurableSet_le measurable_const (by fun_prop)
  rw [directionLaw, integral_map measurable_direction.aemeasurable m.aestronglyMeasurable, ← integral_indicator_one ms]
  refine integral_congr_ae ?_
  filter_upwards [ne_zero_ae] with x hx
  have p : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have a (i) : active (v i) (direction x) = if 0 ≤ ⟪x, v i⟫ then 1 else 0 := by simp only [active, direction_of_ne hx, real_inner_smul_left, mul_nonneg_iff_of_pos_left p]
  simp only [a, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [prod_ite_zero, prod_const_one]; simp only [mem_range]

omit [Nontrivial E] in
private theorem factors (hV : ∀ i, Measurable (V i)) (hi : iIndepFun V μ) (law : ∀ i, μ.map (V i) = stdGaussian E) : IndependentFactors μ (fun _ => active (E := E)) V fun _ => 1 / 2 where
  meas _ := measurable_active
  param := hV
  indep := hi
  memLp i x := MemLp.of_bound (measurable_active.comp ((hV i).prodMk measurable_const)).aestronglyMeasurable 1 (.of_forall fun ω => by simp only [active]; split_ifs <;> simp)
  sq_le i x := by
    classical
    have hx : ‖(x : E)‖ = 1 := by simp
    have m : MeasurableSet {θ : E | 0 ≤ ⟪(x : E), θ⟫} := measurableSet_le measurable_const (by fun_prop)
    have e : ∀ ω, active (V i ω) x ^ 2 = Set.indicator {θ : E | 0 ≤ ⟪(x : E), θ⟫} (fun _ => (1 : ℝ)) (V i ω) := fun ω => by simp only [active, Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> simp
    simp only [Real.norm_eq_abs, sq_abs, e]
    rw [← integral_map (φ := V i) (f := Set.indicator {θ : E | 0 ≤ ⟪(x : E), θ⟫} fun _ => (1 : ℝ)) (hV i).aemeasurable (measurable_const.indicator m).aestronglyMeasurable, law]
    exact le_of_eq ((integral_indicator_one m).trans (half hx))

/-- **Random halfspaces.** A layer has `k` neurons with independent Gaussian weights, and its input is Gaussian. What is the chance that all neurons are active on the same input? For each `m` there are at most `m` fixed functions on the sphere for each neuron, chosen before the weights are
known. The estimate that goes through the neurons one by one, and keeps only the inner products with these functions, has a mean squared error of at most `2⁻ᵏ / (m + 1)`, for any number of neurons and any dimension. -/
public theorem exists_halfspace_directions (hV : ∀ i, Measurable (V i)) (hi : iIndepFun V μ) (law : ∀ i, μ.map (V i) = stdGaussian E) (k m : ℕ) :
    ∃ (r : ℕ → ℕ) (e : ∀ i, Fin (r i) → sphere (0 : E) 1 → ℝ), (∀ i, r i ≤ m ∧ Directions (directionLaw E) (sphereMaps E) (e i)) ∧
      ∫ ω, ((stdGaussian E).real {x | ∀ i < k, 0 ≤ ⟪x, V i ω⟫} - ∫ x, projectedState (directionLaw E) (fun i => active (V i ω)) e 1 k x ∂directionLaw E) ^ 2 ∂μ ≤ (1 / 2) ^ k / (m + 1) := by
  have hs : SymmetricFactors μ (fun _ => active (E := E)) V (sphereMaps E) := by
    rintro i φ ⟨R, hR⟩ x y
    have mm (x y : sphere (0 : E) 1) : Measurable fun θ : E => active θ x * active θ y := (measurable_active.comp (measurable_id.prodMk measurable_const)).mul (measurable_active.comp (measurable_id.prodMk measurable_const))
    have g (x y) : ∫ ω, active (V i ω) x * active (V i ω) y ∂μ = ∫ θ, active θ x * active θ y ∂stdGaussian E := by
      rw [← law i, integral_map (hV i).aemeasurable (mm x y).aestronglyMeasurable]
    rw [g, g]
    conv_lhs => rw [← stdGaussian_map R]
    rw [integral_map R.continuous.measurable.aemeasurable (mm _ _).aestronglyMeasurable]
    simp only [active, hR, LinearIsometryEquiv.inner_map_map]
  obtain ⟨r, e, he, b⟩ := exists_directions_of_symmetry (π := directionLaw E) (factors hV hi law) hs measurePreserving_sphereMaps (commuting_sphere measurePreserving_sphereMaps) k m
  refine ⟨r, e, he, ?_⟩
  have := b 1 measurable_one (memLp_const 1)
  simp only [Pi.one_apply, mul_one, integral_active, one_pow, integral_const, probReal_univ, smul_eq_mul, prod_const, card_range] at this
  exact this

omit [Nontrivial E] in
private theorem measurable_activeC : Measurable (Function.uncurry fun (θ : E) (x : sphere (0 : E) 1) => (active θ x : ℂ)) :=
  Complex.measurable_ofReal.comp measurable_active

omit [Nontrivial E] in
private theorem measurable_activeC_left (x : sphere (0 : E) 1) : Measurable fun θ : E => (active θ x : ℂ) :=
  measurable_activeC.comp (measurable_id.prodMk measurable_const)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
/-- Turning the weights and the input together changes nothing. -/
private theorem active_turn (R : E ≃ₗᵢ[ℝ] E) (θ : E) (x : sphere (0 : E) 1) : active (R θ) (turn R x) = active θ x := by
  simp only [active, turn, LinearIsometryEquiv.inner_map_map]

omit [Nontrivial E] [IsProbabilityMeasure μ] in
private theorem integral_turn (hV : ∀ i, Measurable (V i)) (law : ∀ i, μ.map (V i) = stdGaussian E) (i : ℕ) (R : E ≃ₗᵢ[ℝ] E) {g : E → ℂ} (mg : Measurable g) :
    ∫ ω, g (V i ω) ∂μ = ∫ ω, g (R (V i ω)) ∂μ := by
  have a (g' : E → ℂ) (m : Measurable g') : ∫ ω, g' (V i ω) ∂μ = ∫ θ, g' θ ∂stdGaussian E := by
    rw [← law i, integral_map (hV i).aemeasurable m.aestronglyMeasurable]
  rw [a g mg, a (fun θ => g (R θ)) (mg.comp R.continuous.measurable)]
  conv_lhs => rw [← stdGaussian_map R]
  exact integral_map R.continuous.measurable.aemeasurable mg.aestronglyMeasurable

omit [Nontrivial E] [IsProbabilityMeasure μ] in
private theorem lintegral_turn (hV : ∀ i, Measurable (V i)) (law : ∀ i, μ.map (V i) = stdGaussian E) (i : ℕ) (R : E ≃ₗᵢ[ℝ] E) {g : E → ENNReal} (mg : Measurable g) :
    ∫⁻ ω, g (V i ω) ∂μ = ∫⁻ ω, g (R (V i ω)) ∂μ := by
  have a (g' : E → ENNReal) (m : Measurable g') : ∫⁻ ω, g' (V i ω) ∂μ = ∫⁻ θ, g' θ ∂stdGaussian E := by
    rw [← law i, lintegral_map m (hV i)]
  rw [a g mg, a (fun θ => g (R θ)) (mg.comp R.continuous.measurable)]
  conv_lhs => rw [← stdGaussian_map R]
  exact lintegral_map mg R.continuous.measurable

private theorem invariantFactors (hV : ∀ i, Measurable (V i)) (hi : iIndepFun V μ) (law : ∀ i, μ.map (V i) = stdGaussian E) :
    InvariantFactors μ (fun _ θ x => (active θ x : ℂ)) V turn (directionLaw E) fun _ => 1 / 2 where
  meas _ := measurable_activeC
  param := hV
  indep := hi
  memLp i := MemLp.of_bound (measurable_activeC.comp ((hV i).prodMap measurable_id)).aestronglyMeasurable 1
    (.of_forall fun q => by simp only [active]; split_ifs <;> simp)
  size_le i := by
    have m : Measurable fun q : Ω × sphere (0 : E) 1 => ‖(active (V i q.1) q.2 : ℂ)‖ ^ 2 :=
      (measurable_activeC.comp ((hV i).prodMap measurable_id)).norm.pow_const 2
    have int : Integrable (fun q : Ω × sphere (0 : E) 1 => ‖(active (V i q.1) q.2 : ℂ)‖ ^ 2) (μ.prod (directionLaw E)) :=
      Integrable.of_bound m.aestronglyMeasurable 1 (.of_forall fun q => by simp only [active]; split_ifs <;> simp)
    rw [integral_prod_symm _ int]
    refine (integral_mono_of_nonneg (.of_forall fun x => integral_nonneg fun _ => sq_nonneg _) (integrable_const (1 / 2 : ℝ)) (.of_forall fun x => ?_)).trans (by simp)
    have := (factors hV hi law).sq_le i x
    simpa using this
  inv i R := .of_forall fun q => by
    have := integral_turn hV law i R (g := fun θ => conj (active θ (turn R q.1) : ℂ) * (active θ (turn R q.2) : ℂ))
      ((Complex.continuous_conj.measurable.comp (measurable_activeC_left _)).mul (measurable_activeC_left _))
    simp only [active_turn] at this
    exact this
  diag i R := .of_forall fun x => by
    have := lintegral_turn hV law i R (g := fun θ => ‖(active θ (turn R x) : ℂ)‖ₑ ^ 2) ((measurable_activeC_left _).enorm.pow_const 2)
    simp only [active_turn] at this
    exact this

/-- **Random halfspaces, with the harmonic polynomials as the directions.** A layer has `k` neurons with independent Gaussian weights, and its input is Gaussian. In each step keep the projection on the harmonic polynomials of degree at most `D`, restricted to the sphere, in any orthonormal basis.
The mean squared error of the chance that all neurons are active is at most `2⁻ᵏ / N`, where `N` is the number of harmonic polynomials of degree `D + 1`, in any dimension. Where `N = 0`, which happens only in dimension one, the error is zero. -/
public theorem harmonic_halfspace_error (hV : ∀ i, Measurable (V i)) (hi : iIndepFun V μ) (law : ∀ i, μ.map (V i) = stdGaussian E) (k D : ℕ) {r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ ((range (D + 1)).sup (sphericalHarmonics (directionLaw E)) : Submodule ℂ (Lp ℂ 2 (directionLaw E)))) :
    ∫ ω, ‖((stdGaussian E).real {x | ∀ i < k, 0 ≤ ⟪x, V i ω⟫} : ℂ) - ∫ x, projectedState (directionLaw E) (fun i x => (active (V i ω) x : ℂ)) (fun _ j => ((e j : Lp ℂ 2 (directionLaw E)) : sphere (0 : E) 1 → ℂ)) 1 k x ∂directionLaw E‖ ^ 2 ∂μ
      ≤ (1 / 2) ^ k / Module.finrank ℂ (harmonic (Module.finrank ℝ E) (D + 1)) := by
  classical
  have hφ : ∀ R : E ≃ₗᵢ[ℝ] E, MeasurePreserving (turn R) (directionLaw E) (directionLaw E) := fun R => measurePreserving_sphereMaps _ ⟨R, fun _ => rfl⟩
  have n0 : 0 < Module.finrank ℝ E := Module.finrank_pos
  have := isOpenPosMeasure_of_isometries hφ
  have hM := isMultiplicityFree_isometries hφ n0
  have hf := invariantFactors hV hi law
  let P : ℕ → Prop := fun d => 0 < Module.finrank ℂ (harmonic (Module.finrank ℝ E) d)
  let S : Finset {d // P d} := (range (D + 1)).subtype P
  have hsup : (S.sup fun d => sphericalHarmonics (directionLaw E) d.1) = (range (D + 1)).sup (sphericalHarmonics (directionLaw E)) := by
    refine le_antisymm (Finset.sup_le fun d hd => Finset.le_sup (f := sphericalHarmonics (directionLaw E)) (Finset.mem_subtype.1 hd)) (Finset.sup_le fun d hd => ?_)
    by_cases h : P d
    · exact Finset.le_sup (f := fun d : {d // P d} => sphericalHarmonics (directionLaw E) d.1) (s := S) (b := ⟨d, h⟩) (Finset.mem_subtype.2 hd)
    · have : harmonic (Module.finrank ℝ E) d = ⊥ := Submodule.finrank_eq_zero.1 (by simp only [P] at h; omega)
      simp [sphericalHarmonics, this]
  let e' := e.map (LinearIsometryEquiv.ofEq _ _ hsup.symm)
  have he' : ∀ j, ((e' j : Lp ℂ 2 (directionLaw E)) : sphere (0 : E) 1 → ℂ) = ((e j : Lp ℂ 2 (directionLaw E)) : sphere (0 : E) 1 → ℂ) := fun j => by
    simp [e']
  have b := mean_error_le_of_multiplicityFree hf hφ hM (c := 1 / Module.finrank ℂ (harmonic (Module.finrank ℝ E) (D + 1))) (by positivity) k (fun _ => S) (r := fun _ => r) (fun _ => e')
    (fun i _ l hl g hg => by
      refine (share_le_of_finrank hf hφ hM (i + 1) _ hg).trans ?_
      have lt : D < l.1 := by
        by_contra h
        exact hl (Finset.mem_subtype.2 (Finset.mem_range.2 (by omega)))
      obtain ⟨pos, le⟩ := finrank_harmonic_le_of_lt n0 lt l.2
      rw [finrank_sphericalHarmonics_eq n0]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by exact_mod_cast pos) (by exact_mod_cast le)) (prod_nonneg fun _ _ => by norm_num)) (sq_nonneg _))
    (v := 1) (memLp_const 1)
  have lhs (ω : Ω) : ∫ x, (∏ i ∈ range k, (active (V i ω) x : ℂ)) * (1 : sphere (0 : E) 1 → ℂ) x ∂directionLaw E = ((stdGaussian E).real {x | ∀ i < k, 0 ≤ ⟪x, V i ω⟫} : ℂ) := by
    simp only [Pi.one_apply, mul_one, ← Complex.ofReal_prod]
    rw [integral_complex_ofReal, integral_active]
  simp only [lhs, he'] at b
  refine b.trans (le_of_eq ?_)
  simp only [prod_const, card_range, Pi.one_apply, norm_one, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one]
  ring

/-- **One part in the number of directions that are kept.** The setting of `harmonic_halfspace_error`, with `r` for the number of harmonic polynomials of degree at most `D` that are kept, all degrees together. If the degree is small against the dimension, `D + 2 ≤ dim E`, the mean squared error is at most `2⁻ᵏ / r`.
For higher degrees `r` is larger than the number `N` of `harmonic_halfspace_error`: in the plane `r = 2 D + 1` and `N = 2`. -/
public theorem harmonic_halfspace_error_le_kept (hV : ∀ i, Measurable (V i)) (hi : iIndepFun V μ) (law : ∀ i, μ.map (V i) = stdGaussian E) (k : ℕ) {D : ℕ} (hD : D + 2 ≤ Module.finrank ℝ E) {r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ ((range (D + 1)).sup (sphericalHarmonics (directionLaw E)) : Submodule ℂ (Lp ℂ 2 (directionLaw E)))) :
    ∫ ω, ‖((stdGaussian E).real {x | ∀ i < k, 0 ≤ ⟪x, V i ω⟫} : ℂ) - ∫ x, projectedState (directionLaw E) (fun i x => (active (V i ω) x : ℂ)) (fun _ j => ((e j : Lp ℂ 2 (directionLaw E)) : sphere (0 : E) 1 → ℂ)) 1 k x ∂directionLaw E‖ ^ 2 ∂μ
      ≤ (1 / 2) ^ k / r := by
  have hφ : ∀ R : E ≃ₗᵢ[ℝ] E, MeasurePreserving (turn R) (directionLaw E) (directionLaw E) := fun R => measurePreserving_sphereMaps _ ⟨R, fun _ => rfl⟩
  have n0 : 0 < Module.finrank ℝ E := Module.finrank_pos
  have := isOpenPosMeasure_of_isometries hφ
  have sup_le (s : Finset ℕ) : Module.finrank ℂ (s.sup (sphericalHarmonics (directionLaw E)) : Submodule ℂ (Lp ℂ 2 (directionLaw E))) ≤ ∑ d ∈ s, Module.finrank ℂ (sphericalHarmonics (directionLaw E) d) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert d s hd ih =>
      rw [Finset.sup_insert, sum_insert hd]
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)
  have hr : r ≤ Module.finrank ℂ (harmonic (Module.finrank ℝ E) (D + 1)) := by
    have rk := Module.finrank_eq_card_basis e.toBasis
    rw [Fintype.card_fin] at rk
    rw [← rk]
    refine (sup_le _).trans ((le_of_eq (sum_congr rfl fun d _ => finrank_sphericalHarmonics_eq n0 d)).trans (sum_finrank_harmonic_le hD))
  rcases Nat.eq_zero_or_pos r with r0 | r0
  · -- the constants are kept, so there is at least one direction
    exfalso
    subst r0
    have rk := Module.finrank_eq_card_basis e.toBasis
    rw [Fintype.card_fin] at rk
    have le := Submodule.finrank_mono (Finset.le_sup (f := sphericalHarmonics (directionLaw E)) (Finset.mem_range.2 (Nat.succ_pos D)))
    rw [rk, finrank_sphericalHarmonics_eq n0, finrank_harmonic_zero] at le
    exact absurd le (by norm_num)
  · exact (harmonic_halfspace_error hV hi law k D e).trans (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast r0) (by exact_mod_cast hr))

end AISafetyAtlas.Learning.RandomHalfspaces

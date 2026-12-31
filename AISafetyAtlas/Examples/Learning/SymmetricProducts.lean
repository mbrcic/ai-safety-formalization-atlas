module

public import AISafetyAtlas.Learning.RandomHalfspaces
public import AISafetyAtlas.Learning.Sketch
public import AISafetyAtlas.Learning.SphereGelfandPair
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Probability.HasLawExists

import Mathlib.Tactic

/-!
# Two infinite sets of inputs: a sphere and a circle

* `hundred_directions` -- a random layer with weights in `10` dimensions: with at most `99` numbers per neuron the mean squared error is at most `1 %` of `2⁻ᵏ`, for any number `k` of neurons. The random weights are given, so nothing is assumed.
* `sphere_parts` -- the sphere in ten dimensions splits into spherical harmonics under rotations.
* `rotations_gelfand_pair` -- the rotations of ten-dimensional space and those fixing a point form a Gelfand pair, with the normalized Haar measure; `identity_coset`, the coset of the identity goes to the pole.
* `inner_kernel_eigenfunctions` -- section 4 of Hilton's note for the kernel `⟪x, y⟫`: its eigenfunctions are harmonic polynomials.
* `harmonic_directions` -- the same layer, with the harmonic polynomials of degree at most `2` as the directions: the mean squared error is at most `2⁻ᵏ / 210`. `kept_directions`: they are `65`, and the error is at most one part in their number.
* `degrees_differ`, `turned_harmonic`, `axis_fixed`, `one_variable`, `polynomial_on_sphere` -- the facts about harmonic polynomials that the decomposition uses, in three variables: two of different degrees that agree on the sphere are zero, a rotation keeps them, two that the rotations about an axis keep are proportional; in one variable each degree has at most one dimension.
* `shifted_waves` -- one function on a circle, turned by random angles and multiplied `k` times.
* `wave_moments`, `without_the_mean` -- two steps of the proof on the circle: how an inner product with a turned function varies, and what taking away the mean of a function does.
* `one_percent_turn` -- one hundred numbers for an error below one percent.
* `one_turn`, `thirty_bits` -- one simplification on the circle, with a count of numbers and a count of bits.
-/

namespace AISafetyAtlas.Examples.Learning.SymmetricProducts

open MeasureTheory ProbabilityTheory Finset Metric
open AISafetyAtlas.Learning.SymmetricProducts AISafetyAtlas.Learning.RandomHalfspaces
open AISafetyAtlas.Learning.CommutingKernels AISafetyAtlas.Learning.Sketch
open AISafetyAtlas.Learning.SphericalHarmonics AISafetyAtlas.Learning.HarmonicPolynomials AISafetyAtlas.Learning.MultiplicityFree
open AISafetyAtlas.Learning.SphereGelfandPair
open scoped RealInnerProductSpace

/-- Ten input dimensions. -/
public abbrev Input := EuclideanSpace ℝ (Fin 10)

/-- **At most `99` numbers per neuron, for a mean squared error of at most `2⁻ᵏ / 100`.** The weights `ω i` of the neurons are independent standard Gaussian vectors. -/
public theorem hundred_directions (k : ℕ) :
    ∃ (r : ℕ → ℕ) (e : ∀ i, Fin (r i) → sphere (0 : Input) 1 → ℝ), (∀ i, r i ≤ 99) ∧
      ∫ ω : ℕ → Input, ((stdGaussian Input).real {x | ∀ i < k, 0 ≤ ⟪x, ω i⟫} - ∫ x, projectedState (directionLaw Input) (fun i => active (ω i)) e 1 k x ∂directionLaw Input) ^ 2 ∂Measure.infinitePi (fun _ => stdGaussian Input) ≤
        (1 / 2) ^ k / 100 := by
  obtain ⟨r, e, he, b⟩ := exists_halfspace_directions (E := Input) (μ := Measure.infinitePi fun _ : ℕ => stdGaussian Input) (V := fun i ω => ω i) (fun i => measurable_pi_apply i)
    (iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id) (fun i => Measure.infinitePi_map_eval _ i) k 99
  refine ⟨r, e, fun i => (he i).1, b.trans (le_of_eq (by norm_num))⟩

/-- **The sphere in ten dimensions splits into spherical harmonics under rotations**, for the law of the direction of a Gaussian vector. -/
public theorem sphere_parts :
    IsMultiplicityFree (moves (fun R : Rotation Input => measurePreserving_sphereMaps (turn R.1) ⟨R.1, fun _ => rfl⟩)) (sphericalHarmonics (directionLaw Input)) :=
  isMultiplicityFree _ (by simp)

/-- The first unit vector. -/
public noncomputable def pole : sphere (0 : Input) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩

public noncomputable instance : MeasurableSpace (rotations Input) := borel _
public instance : BorelSpace (rotations Input) := ⟨rfl⟩
public noncomputable instance : MeasurableSpace (rotations Input ⧸ fixing (pole : Input)) := borel _
public instance : BorelSpace (rotations Input ⧸ fixing (pole : Input)) := ⟨rfl⟩

/-- The normalized Haar measure on the rotations. -/
public noncomputable def haar : Measure (rotations Input) := Measure.haarMeasure ⊤

public instance : IsProbabilityMeasure haar := ⟨by simpa [haar] using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (rotations Input)))⟩

public instance : haar.IsMulLeftInvariant := by unfold haar; infer_instance

/-- **The rotations of ten-dimensional space and the rotations fixing a point form a Gelfand pair** (Example 4 of Wu's note), with the normalized Haar measure; the parts are the harmonic polynomials of each degree, as functions `g H ↦ p (g u)` on the cosets. -/
public theorem rotations_gelfand_pair : AISafetyAtlas.Learning.GelfandPairs.IsGelfandDecomposition haar (fixing (pole : Input)) (cosetHarmonics haar pole) :=
  isGelfandDecomposition_sphere pole haar (by simp)

/-- **The coset of the identity goes to the pole.** -/
public theorem identity_coset : point pole (QuotientGroup.mk 1 : rotations Input ⧸ fixing (pole : Input)) = pole := by
  rw [point_mk]; rfl

/-- The kernel `⟪x, y⟫` on the sphere in ten dimensions. -/
public noncomputable def innerKernel (x y : sphere (0 : Input) 1) : ℂ := ((⟪(x : Input), (y : Input)⟫ : ℝ) : ℂ)

public theorem measurable_innerKernel : Measurable (Function.uncurry innerKernel) :=
  (Complex.continuous_ofReal.comp (continuous_inner.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))).measurable

public theorem norm_innerKernel_le (x y : sphere (0 : Input) 1) : ‖innerKernel x y‖ ≤ 1 := by
  rw [innerKernel, Complex.norm_real]
  calc ‖⟪(x : Input), (y : Input)⟫‖ ≤ ‖(x : Input)‖ * ‖(y : Input)‖ := norm_inner_le_norm _ _
    _ = 1 := by simp

/-- **Section 4 of Hilton's note for the kernel `⟪x, y⟫`**: under the law of a Gaussian direction in ten dimensions, the operator multiplies the spherical harmonics of each degree by one number, and its eigenfunctions with a nonzero eigenvalue are harmonic polynomials. -/
public theorem inner_kernel_eigenfunctions :
    (∃ l : ℕ → ℂ, ∀ d, ∀ f ∈ sphericalHarmonics (directionLaw Input) d, kernelOperator (π := directionLaw Input) measurable_innerKernel norm_innerKernel_le f = l d • f) ∧
      ∀ c : ℂ, c ≠ 0 → ∀ f, kernelOperator (π := directionLaw Input) measurable_innerKernel norm_innerKernel_le f = c • f →
        ∃ p ∈ ⨆ d, harmonic (Module.finrank ℝ Input) d, toL2 (directionLaw Input) p = f :=
  eigenfunctions_harmonic (fun R => measurePreserving_sphereMaps _ ⟨R, fun _ => rfl⟩) (by simp) measurable_innerKernel norm_innerKernel_le
    fun R x y => inner_kernel_turn (fun t => (t : ℂ)) R x y

/-- The linear maps keeping lengths keep the law of a direction. -/
public theorem turns_preserve (R : Input ≃ₗᵢ[ℝ] Input) : MeasurePreserving (turn R) (directionLaw Input) (directionLaw Input) :=
  measurePreserving_sphereMaps _ ⟨R, fun _ => rfl⟩

private theorem enorm_innerKernel_le (x y : sphere (0 : Input) 1) : ‖innerKernel x y‖ ≤ ((1 : NNReal) : ℝ) := by
  simpa using norm_innerKernel_le x y

/-- The rows and columns of `⟪x, y⟫` have integrals of `‖⟪x, y⟫‖` at most `1`. -/
public theorem inner_kernel_schur :
    (∀ x, ∫⁻ y, ‖innerKernel x y‖ₑ ∂directionLaw Input ≤ (1 : NNReal)) ∧ ∀ y, ∫⁻ x, ‖innerKernel x y‖ₑ ∂directionLaw Input ≤ (1 : NNReal) :=
  AISafetyAtlas.Learning.IntegrableKernels.lintegral_le_of_bdd enorm_innerKernel_le

/-- **Every row of `‖⟪x, y⟫‖` has the integral of the whole kernel**, and so has every column, as the linear maps keeping lengths move any point to any other. -/
public theorem inner_kernel_rows_equal (x : sphere (0 : Input) 1) :
    ∫⁻ y, ‖innerKernel x y‖ₑ ∂directionLaw Input = ∫⁻ q, ‖innerKernel q.1 q.2‖ₑ ∂(directionLaw Input).prod (directionLaw Input) ∧
      ∫⁻ y, ‖innerKernel y x‖ₑ ∂directionLaw Input = ∫⁻ q, ‖innerKernel q.1 q.2‖ₑ ∂(directionLaw Input).prod (directionLaw Input) := by
  have hφ : ∀ R : Input ≃ₗᵢ[ℝ] Input, MeasurePreserving (turn R) (directionLaw Input) (directionLaw Input) := turns_preserve
  have iv : ∀ (R : Input ≃ₗᵢ[ℝ] Input) x y, ‖innerKernel (turn R x) (turn R y)‖ₑ = ‖innerKernel x y‖ₑ := fun R x y => by
    rw [innerKernel, innerKernel, inner_kernel_turn (fun t => (t : ℂ)) R x y]
  have hk : Measurable (Function.uncurry fun x y => ‖innerKernel x y‖ₑ) := measurable_innerKernel.enorm
  exact ⟨AISafetyAtlas.Learning.IntegrableKernels.lintegral_row_eq hφ AISafetyAtlas.Learning.SphericalHarmonics.exists_turn_isometry hk iv x,
    AISafetyAtlas.Learning.IntegrableKernels.lintegral_column_eq hφ AISafetyAtlas.Learning.SphericalHarmonics.exists_turn_isometry hk iv x⟩

/-- **Schur's test for `⟪x, y⟫`**: its operator has norm at most `1`, applies the kernel, is `kernelOperator`, and commutes with the linear maps keeping lengths. -/
public theorem inner_kernel_integral_operator :
    ‖AISafetyAtlas.Learning.IntegrableKernels.integralOperator (π := directionLaw Input) measurable_innerKernel 1 inner_kernel_schur.1 inner_kernel_schur.2‖ ≤ 1 ∧
      AISafetyAtlas.Learning.IntegrableKernels.integralOperator (π := directionLaw Input) measurable_innerKernel 1 inner_kernel_schur.1 inner_kernel_schur.2 =
        kernelOperator measurable_innerKernel norm_innerKernel_le ∧
      (∀ g, AISafetyAtlas.Learning.IntegrableKernels.integralOperator (π := directionLaw Input) measurable_innerKernel 1 inner_kernel_schur.1 inner_kernel_schur.2 g
        =ᵐ[directionLaw Input] applyKernel (directionLaw Input) innerKernel g) ∧
      ∀ (R : Input ≃ₗᵢ[ℝ] Input) g,
        AISafetyAtlas.Learning.IntegrableKernels.integralOperator (π := directionLaw Input) measurable_innerKernel 1 inner_kernel_schur.1 inner_kernel_schur.2
          (moves turns_preserve R g) =
        moves turns_preserve R
          (AISafetyAtlas.Learning.IntegrableKernels.integralOperator (π := directionLaw Input) measurable_innerKernel 1 inner_kernel_schur.1 inner_kernel_schur.2 g) := by
  refine ⟨by simpa using AISafetyAtlas.Learning.IntegrableKernels.norm_integralOperator_le measurable_innerKernel inner_kernel_schur.1 inner_kernel_schur.2,
    AISafetyAtlas.Learning.IntegrableKernels.integralOperator_eq_kernelOperator _ _ _ norm_innerKernel_le,
    AISafetyAtlas.Learning.IntegrableKernels.integralOperator_apply _ _ _, ?_⟩
  exact AISafetyAtlas.Learning.IntegrableKernels.integralOperator_moves _ measurable_innerKernel _ _ (fun R x y => inner_kernel_turn (fun t => (t : ℂ)) R x y)

/-- The operator of `⟪x, y⟫ - ⟪x, y⟫` is the difference of two equal operators, so it is `0`. -/
public theorem inner_kernel_sub_self :
    AISafetyAtlas.Learning.IntegrableKernels.integralOperator (π := directionLaw Input) measurable_innerKernel 1 inner_kernel_schur.1 inner_kernel_schur.2 -
        AISafetyAtlas.Learning.IntegrableKernels.integralOperator (π := directionLaw Input) measurable_innerKernel 1 inner_kernel_schur.1 inner_kernel_schur.2 =
      AISafetyAtlas.Learning.IntegrableKernels.integralOperator (π := directionLaw Input) (measurable_innerKernel.sub measurable_innerKernel :
        Measurable (Function.uncurry fun x y => innerKernel x y - innerKernel x y)) 0
        (fun x => (by simp : ∫⁻ y, ‖innerKernel x y - innerKernel x y‖ₑ ∂directionLaw Input ≤ ((0 : NNReal) : ENNReal)))
        (fun y => (by simp : ∫⁻ x, ‖innerKernel x y - innerKernel x y‖ₑ ∂directionLaw Input ≤ ((0 : NNReal) : ENNReal))) :=
  AISafetyAtlas.Learning.IntegrableKernels.integralOperator_sub _ _ _ _ _ _ _ _

/-- `⟪x, y⟫`, as a function of the angle, is integrable. -/
public theorem integrable_angle :
    Integrable (Function.uncurry fun x y : sphere (0 : Input) 1 => ((⟪(x : Input), (y : Input)⟫ : ℝ) : ℂ)) ((directionLaw Input).prod (directionLaw Input)) :=
  Integrable.of_bound (measurable_angle_kernel Complex.measurable_ofReal).aestronglyMeasurable 1 (.of_forall fun q => by
    rw [Function.uncurry_apply_pair, Complex.norm_real]
    calc ‖⟪(q.1 : Input), (q.2 : Input)⟫‖ ≤ ‖(q.1 : Input)‖ * ‖(q.2 : Input)‖ := norm_inner_le_norm _ _
      _ = 1 := by simp)

/-- **Section 4 of Hilton's note through Schur's test**, for `⟪x, y⟫` seen as an integrable function of the angle: the same eigenfunctions, harmonic
polynomials, and the operator applies the kernel. -/
public theorem inner_kernel_eigenfunctions_integrable :
    ((∃ l : ℕ → ℂ, ∀ d, ∀ f ∈ sphericalHarmonics (directionLaw Input) d,
        invariantOperator turns_preserve (measurable_angle_kernel Complex.measurable_ofReal) integrable_angle (inner_kernel_turn _) f = l d • f) ∧
      ∀ c : ℂ, c ≠ 0 → ∀ f, invariantOperator turns_preserve (measurable_angle_kernel Complex.measurable_ofReal) integrable_angle (inner_kernel_turn _) f = c • f →
        ∃ p ∈ ⨆ d, harmonic (Module.finrank ℝ Input) d, toL2 (directionLaw Input) p = f) ∧
    ∀ g, invariantOperator turns_preserve (measurable_angle_kernel Complex.measurable_ofReal) integrable_angle (inner_kernel_turn _) g =ᵐ[directionLaw Input]
      applyKernel (directionLaw Input) (fun x y : sphere (0 : Input) 1 => ((⟪(x : Input), (y : Input)⟫ : ℝ) : ℂ)) g :=
  ⟨AISafetyAtlas.Learning.SphericalHarmonics.angle_kernel_eigenfunctions _ (by simp) Complex.measurable_ofReal integrable_angle,
    AISafetyAtlas.Learning.SphericalHarmonics.invariantOperator_apply _ _ _ _⟩

/-- The general form gives the same, for the kernel as a kept integrable kernel. -/
public theorem inner_kernel_invariant_operator :
    ∀ c : ℂ, c ≠ 0 → ∀ f, invariantOperator turns_preserve (measurable_angle_kernel Complex.measurable_ofReal) integrable_angle (inner_kernel_turn _) f = c • f →
      ∃ p ∈ ⨆ d, harmonic (Module.finrank ℝ Input) d, toL2 (directionLaw Input) p = f :=
  (AISafetyAtlas.Learning.SphericalHarmonics.eigenfunctions_harmonic_of_integrable _ (by simp) _ _ _).2

/-- **The harmonic polynomials of degree at most `2` as the directions.** With weights in ten dimensions, keep in each step the projection on the harmonic polynomials of degree at most `2`. The mean squared error is at most `2⁻ᵏ / 210`, for any number `k` of neurons, as there are `210` harmonic
polynomials of degree `3` in ten variables. -/
public theorem harmonic_directions (k : ℕ) :
    ∫ ω : ℕ → Input, ‖((stdGaussian Input).real {x | ∀ i < k, 0 ≤ ⟪x, ω i⟫} : ℂ) - ∫ x, projectedState (directionLaw Input) (fun i x => (active (ω i) x : ℂ))
        (fun _ j => ((stdOrthonormalBasis ℂ ((range 3).sup (sphericalHarmonics (directionLaw Input)) : Submodule ℂ (Lp ℂ 2 (directionLaw Input))) j : Lp ℂ 2 (directionLaw Input)) : sphere (0 : Input) 1 → ℂ)) 1 k x ∂directionLaw Input‖ ^ 2
      ∂Measure.infinitePi (fun _ => stdGaussian Input) ≤ (1 / 2) ^ k / 210 := by
  have b := harmonic_halfspace_error (E := Input) (μ := Measure.infinitePi fun _ : ℕ => stdGaussian Input) (V := fun i ω => ω i) (fun i => measurable_pi_apply i)
    (iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id) (fun i => Measure.infinitePi_map_eval _ i) k 2 (stdOrthonormalBasis ℂ _)
  have n : Module.finrank ℂ (harmonic (Module.finrank ℝ Input) (2 + 1)) = 210 := by
    rw [finrank_euclideanSpace_fin, show (10 : ℕ) = 8 + 2 from rfl, finrank_harmonic_succ]; decide
  rw [n] at b
  exact_mod_cast b

/-- **The same directions, counted all together.** The degrees `0`, `1` and `2` have `1`, `10` and `54` harmonic polynomials in ten variables, so `65` numbers are kept in each step, and the mean squared error is at most one part in the number that is kept. The degree is small against the dimension: `2 + 2 ≤ 10`. -/
public theorem kept_directions (k : ℕ) {r : ℕ} (e : OrthonormalBasis (Fin r) ℂ ((range 3).sup (sphericalHarmonics (directionLaw Input)) : Submodule ℂ (Lp ℂ 2 (directionLaw Input)))) :
    ∑ i ∈ range 3, Module.finrank ℂ (harmonic 10 i) = 65 ∧
    ∫ ω : ℕ → Input, ‖((stdGaussian Input).real {x | ∀ i < k, 0 ≤ ⟪x, ω i⟫} : ℂ) - ∫ x, projectedState (directionLaw Input) (fun i x => (active (ω i) x : ℂ))
        (fun _ j => ((e j : Lp ℂ 2 (directionLaw Input)) : sphere (0 : Input) 1 → ℂ)) 1 k x ∂directionLaw Input‖ ^ 2
      ∂Measure.infinitePi (fun _ => stdGaussian Input) ≤ (1 / 2) ^ k / r :=
  ⟨by rw [show (10 : ℕ) = 8 + 2 from rfl, show (3 : ℕ) = 1 + 2 from rfl, sum_finrank_harmonic]; decide,
    harmonic_halfspace_error_le_kept (E := Input) (μ := Measure.infinitePi fun _ : ℕ => stdGaussian Input) (V := fun i ω => ω i) (fun i => measurable_pi_apply i)
      (iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id) (fun i => Measure.infinitePi_map_eval _ i) k (D := 2) (by simp) e⟩

private theorem turned {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {V : ℕ → Ω → UnitAddCircle} (hV : ∀ i, Measurable (V i)) (hi : iIndepFun V μ)
    {g : UnitAddCircle → ℝ} (hg : Measurable g) (g1 : ∀ x, |g x| ≤ 1) : IndependentFactors μ (fun _ θ x => g (θ + x)) V fun _ => 1 :=
  { meas := fun _ => hg.comp measurable_add
    param := hV
    indep := hi
    memLp := fun i x => MemLp.of_bound (hg.comp ((hV i).add_const x)).aestronglyMeasurable 1 (.of_forall fun ω => g1 _)
    sq_le := fun i x => by
      have : ∫ ω, g (V i ω + x) ^ 2 ∂μ ≤ ∫ _ω, (1 : ℝ) ∂μ := integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const 1) (.of_forall fun ω => (sq_le_one_iff_abs_le_one _).2 (g1 _))
      simpa only [Real.norm_eq_abs, sq_abs, integral_const, probReal_univ, smul_eq_mul, mul_one] using this }

/-- **Random turns of one function on a circle.** Let `g` have values between `-1` and `1`, and turn it by independent uniform angles `V i`. The mean of the product of `k` turned copies is estimated with a mean squared error of at most `1 / (m + 1)`, with at most `m` numbers
per step, for any `k`. -/
public theorem shifted_waves {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {V : ℕ → Ω → UnitAddCircle} (hV : ∀ i, Measurable (V i)) (hi : iIndepFun V μ) (law : ∀ i, μ.map (V i) = AddCircle.haarAddCircle)
    {g : UnitAddCircle → ℝ} (hg : Measurable g) (g1 : ∀ x, |g x| ≤ 1) (k m : ℕ) :
    ∃ (r : ℕ → ℕ) (e : ∀ i, Fin (r i) → UnitAddCircle → ℝ), (∀ i, r i ≤ m) ∧
      ∫ ω, (∫ x, ∏ i ∈ range k, g (V i ω + x) ∂AddCircle.haarAddCircle - ∫ x, projectedState AddCircle.haarAddCircle (fun i x => g (V i ω + x)) e 1 k x ∂AddCircle.haarAddCircle) ^ 2 ∂μ ≤ 1 / (m + 1) := by
  have h := turned hV hi hg g1
  have hs : SymmetricFactors μ (fun _ θ x => g (θ + x)) V (Set.range fun a x : UnitAddCircle => a + x) := by
    rintro i _ ⟨a, rfl⟩ x y
    have m (x y : UnitAddCircle) : Measurable fun θ : UnitAddCircle => g (θ + x) * g (θ + y) := (hg.comp (measurable_add_const x)).mul (hg.comp (measurable_add_const y))
    have c (x y) : ∫ ω, g (V i ω + x) * g (V i ω + y) ∂μ = ∫ θ, g (θ + x) * g (θ + y) ∂AddCircle.haarAddCircle := by
      rw [← law i, integral_map (hV i).aemeasurable (m x y).aestronglyMeasurable]
    rw [c, c, ← integral_add_right_eq_self (fun θ => g (θ + x) * g (θ + y)) a]
    simp only [add_assoc]
  obtain ⟨r, e, he, b⟩ := exists_directions_of_symmetry h hs (π := AddCircle.haarAddCircle) (by rintro _ ⟨a, rfl⟩; exact measurePreserving_add_left _ a) commuting_translations k m
  refine ⟨r, e, fun i => (he i).1, ?_⟩
  have := b 1 measurable_one (memLp_const 1)
  simpa using this

/-- **How much the inner product with a turned function varies.** The mean square of the inner product of `u` with a randomly turned `g` is read off the second moments of `g`, a function of two inputs. -/
public theorem wave_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {V : ℕ → Ω → UnitAddCircle} (hV : ∀ i, Measurable (V i)) (hi : iIndepFun V μ)
    {g u : UnitAddCircle → ℝ} (hg : Measurable g) (g1 : ∀ x, |g x| ≤ 1) (hu : Measurable u) (u2 : MemLp u 2 AddCircle.haarAddCircle) (i : ℕ) :
    ∫ ω, (∫ x, g (V i ω + x) * u x ∂AddCircle.haarAddCircle) ^ 2 ∂μ = ∫ x, u x * applyKernel AddCircle.haarAddCircle (secondMoment μ fun ω x => g (V i ω + x)) u x ∂AddCircle.haarAddCircle := by
  have := BoundedSecondMoment.integral_applyKernel (IndependentFactors.bounded_one (turned hV hi hg g1) i) hu u2 hu u2
  simpa only [conj_trivial, ← sq] using this.symm

private theorem constant_direction : BoundedOrthonormal (AddCircle.haarAddCircle (T := 1)) fun (_ : Fin 1) _ => (1 : ℝ) where
  meas _ := measurable_const
  bdd := ⟨1, fun _ _ => by simp⟩
  orth i j := by simp [Subsingleton.elim i j]

/-- **Taking away the mean.** The constant is one direction. What is left of `u` without it has with `a` the covariance of `a` and `u` as its inner product. -/
public theorem without_the_mean {a u : UnitAddCircle → ℝ} (a2 : MemLp a 2 AddCircle.haarAddCircle) (u2 : MemLp u 2 AddCircle.haarAddCircle) :
    ∫ x, a x * (u x - ∫ y, u y ∂AddCircle.haarAddCircle) ∂AddCircle.haarAddCircle = ∫ x, a x * u x ∂AddCircle.haarAddCircle - (∫ x, a x ∂AddCircle.haarAddCircle) * ∫ x, u x ∂AddCircle.haarAddCircle := by
  have := integral_mul_sub_sum a2 u2 (fun _ => ∫ y, u y ∂AddCircle.haarAddCircle) (BoundedOrthonormal.memLp constant_direction)
  simpa [mul_comm] using this

/-- **One turn.** Let `f` be a square integrable function of an angle and an input, with total size at most `1`. Its values may be unbounded, also in the mean at a given input. Then `m` numbers about `u` that do not depend on the angle give the mean of `f` times `u`, up to a
mean squared error of `1 / (m + 1)` of the size of `u`. -/
public theorem one_turn {f : UnitAddCircle → UnitAddCircle → ℝ} (hf : Measurable (Function.uncurry f)) (f2 : MemLp (Function.uncurry f) 2 (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
    (f1 : ∫ θ, ∫ x, f θ x ^ 2 ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle ≤ 1) (m : ℕ) :
    ∃ (r : ℕ) (e : Fin r → UnitAddCircle → ℝ), r ≤ m ∧ ∀ u, MemLp u 2 AddCircle.haarAddCircle →
      ∫ θ, (∫ x, f θ x * u x ∂AddCircle.haarAddCircle - ∫ x, f θ x * ∑ j, (∫ y, e j y * u y ∂AddCircle.haarAddCircle) * e j x ∂AddCircle.haarAddCircle) ^ 2 ∂AddCircle.haarAddCircle ≤ 1 / (m + 1) * ∫ x, u x ^ 2 ∂AddCircle.haarAddCircle := by
  obtain ⟨r, e, hr, -, -, h⟩ := exists_sketch hf f2 m
  exact ⟨r, e, hr, fun u u2 => (h u u2).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right f1 (by positivity)) (integral_nonneg fun _ => sq_nonneg _))⟩

/-- **Thirty bits.** For the same `f`, one of at most `8 ^ 10 = 2 ^ 30` fixed functions, chosen by looking at `u`, gives the mean of `f` times `u` for a random angle up to a mean squared error of `2 / 11` of the size of `u`. The size of `u` is needed in addition. -/
public theorem thirty_bits {f : UnitAddCircle → UnitAddCircle → ℝ} (hf : Measurable (Function.uncurry f)) (f2 : MemLp (Function.uncurry f) 2 (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
    (f1 : ∫ θ, ∫ x, f θ x ^ 2 ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle ≤ 1) :
    ∃ S : Finset (UnitAddCircle → ℝ), S.card ≤ 2 ^ 30 ∧ ∀ u, MemLp u 2 AddCircle.haarAddCircle → ∃ s ∈ S,
      ∫ θ, (∫ x, f θ x * u x ∂AddCircle.haarAddCircle - ∫ x, f θ x * (√(∫ y, u y ^ 2 ∂AddCircle.haarAddCircle) * s x) ∂AddCircle.haarAddCircle) ^ 2 ∂AddCircle.haarAddCircle ≤ 2 / 11 * ∫ x, u x ^ 2 ∂AddCircle.haarAddCircle := by
  obtain ⟨S, hS, h⟩ := exists_finite_sketch hf f2 10
  refine ⟨S, hS.trans (by norm_num), fun u u2 => ?_⟩
  obtain ⟨s, hs, -, b⟩ := h u u2
  refine ⟨s, hs, b.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _))⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; linarith

/-- **One turn, to one percent.** For the same `f`, `100` numbers about `u`, which do not depend on the angle, give the mean of `f` times `u` with a mean squared error below one percent of the size of `f` times the size of `u`, for every `u` that is not zero. -/
public theorem one_percent_turn {f : UnitAddCircle → UnitAddCircle → ℝ} (hf : Measurable (Function.uncurry f)) (f2 : MemLp (Function.uncurry f) 2 (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) :
    ∃ (r : ℕ) (e : Fin r → UnitAddCircle → ℝ), r ≤ 100 ∧ ∀ u, MemLp u 2 AddCircle.haarAddCircle → 0 < (∫ θ, ∫ x, f θ x ^ 2 ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle) * ∫ x, u x ^ 2 ∂AddCircle.haarAddCircle →
      ∫ θ, (∫ x, f θ x * u x ∂AddCircle.haarAddCircle - ∫ x, f θ x * ∑ j, (∫ y, e j y * u y ∂AddCircle.haarAddCircle) * e j x ∂AddCircle.haarAddCircle) ^ 2 ∂AddCircle.haarAddCircle <
        1 / 100 * ((∫ θ, ∫ x, f θ x ^ 2 ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle) * ∫ x, u x ^ 2 ∂AddCircle.haarAddCircle) := by
  obtain ⟨r, e, hr, -, -, h⟩ := exists_sketch_lt hf f2 (ε := 1 / 10) (by norm_num)
  have c : ⌈1 / (1 / 10 : ℝ) ^ 2⌉₊ = 100 := by norm_num
  refine ⟨r, e, c ▸ hr, fun u u2 pos => ?_⟩
  have := h u u2 pos
  norm_num at this ⊢; exact this

/-! ### Harmonic polynomials in three variables -/

/-- **A harmonic polynomial of degree one and one of degree two that agree on the unit sphere are both zero.** -/
public theorem degrees_differ {p q : MvPolynomial (Fin 3) ℂ} (hp : p ∈ harmonic 3 1) (hq : q ∈ harmonic 3 2)
    (h : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → value p x = value q x) : p = 0 ∧ q = 0 :=
  eq_zero_of_value_unit_eq (by norm_num) (by norm_num) hp hq h

/-- **A linear map that keeps lengths moves a harmonic polynomial to one of the same degree**, whose value at a point is the old value at the moved point. -/
public theorem turned_harmonic {p : MvPolynomial (Fin 3) ℂ} (hp : p ∈ harmonic 3 2)
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    rotate R p ∈ harmonic 3 2 ∧ value (rotate R p) x = value p (R x) :=
  ⟨rotate_mem_harmonic hp R, value_rotate R p x⟩

/-- **Two harmonic polynomials of degree two that every map fixing the first axis keeps are proportional.** -/
public theorem axis_fixed {p q : MvPolynomial (Fin 3) ℂ} (hp : p ∈ harmonic 3 2) (hq : q ∈ harmonic 3 2)
    (fp : ∀ R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), R (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 → rotate R p = p)
    (fq : ∀ R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), R (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 → rotate R q = q) :
    value q (EuclideanSpace.single 0 1) • p = value p (EuclideanSpace.single 0 1) • q :=
  smul_eq_of_fixed (b := 1) (by decide) hp hq fp fq

/-- **In one variable the harmonic polynomials of degree five have at most one dimension.** -/
public theorem one_variable : Module.finrank ℂ (harmonic 1 5) ≤ 1 := finrank_harmonic_one_le 5

/-- **On the sphere in three dimensions a polynomial is a continuous function of the coordinates**, and a linear map that keeps lengths moves the sphere continuously. -/
public theorem polynomial_on_sphere (p : MvPolynomial (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℂ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    poly p x = value p ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))).repr x) ∧ Continuous (turn R) :=
  ⟨poly_apply p x, continuous_turn R⟩

end AISafetyAtlas.Examples.Learning.SymmetricProducts

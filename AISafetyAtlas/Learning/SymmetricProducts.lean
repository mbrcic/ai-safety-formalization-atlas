module

public import AISafetyAtlas.Learning.CommutingKernels
public import Mathlib.MeasureTheory.Group.Measure

import AISafetyAtlas.Learning.Sketch
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Products of random functions on any space of inputs

Many questions about a random system ask for the mean, over all inputs, of a product of random functions. An example is the chance that all output neurons of a random layer are active. `AISafetyAtlas.Learning.StepwiseSimplification` treats finite sets of inputs. Here
the inputs come from any probability space, such as a sphere. The estimator multiplies by one factor after the other, and after each step it keeps only the inner products with at most `m` fixed functions, the directions of this step.

* `exists_directions_of_symmetry` -- **with enough symmetry the mean squared error is at most `1 / (m + 1)` of the scale, for any number of factors.** The directions depend on the laws only.
* `mean_error_le` -- the same for any given directions: if what is orthogonal to them weighs at most a share `c` in the steps that remain, the error is at most the share `c` of the scale.
* `commuting_of_swap` -- **what enough symmetry means:** it is enough that for any two inputs some symmetry swaps them. On a sphere reflections do this (`AISafetyAtlas.Learning.RandomHalfspaces`).
* `commuting_translations` -- on a commutative group the translations are enough.

The scale is the product of bounds, one for the mean square of each factor, times the size of the start.

## Why

*One step.* The factors that remain define a form on the square integrable functions, whose trace is at most the scale. So at most `m` orthonormal eigenfunctions have an eigenvalue of more than `1 / (m + 1)` of the scale, and these are kept. A form with a finite trace is
a compact operator, so Mathlib's spectral theorem shows that nothing else has more weight.

*All steps.* Let `g` be the state after one more factor, and split it into the part that is kept and the part that is dropped. The error made by the dropped part does not correlate with the later errors made from the part that is kept: both are read by kernels that no
symmetry changes, and such kernels commute with the projection. So the mean squared errors add up like the squared lengths of the two parts, and with the same share `c` for both the bound carries over to the state before the split.

## Scope

* The factors are independent and their laws are known. The error is a mean over the draw of the factors, and nothing is said about one given product.
* The symmetries are any set of maps of the inputs that keep the measure and the second moments of each factor. It needs to be neither a group nor compact.
* Bounds on the mean square are needed at each input, and the factors are functions with values at each input. With symmetries that reach every input from every other the mean square is constant.
* The theorem counts directions. How much work it takes to find and to use them is not treated.
* One simplification needs no symmetry (`AISafetyAtlas.Learning.Sketch`).
* Without symmetry the finite case has the same bound with projections that are in general not orthogonal (`exists_simplification_of_moment` in `AISafetyAtlas.Learning.StepwiseSimplification`). This is not shown here for infinite sets.

## Provenance

This is Theorem 20 of W. Wu's note "Products of symmetric random functions" (Alignment Research Center, 2026), with another symmetry condition: the note asks for a compact Gelfand pair, which is in `AISafetyAtlas.Learning.GelfandPairs`. Here the condition is that bounded invariant kernels commute as operators (`Commuting`), and
`commuting_of_swap` gives it without representation theory. Both rest on `AISafetyAtlas.Learning.CommutingKernels`. The factors may have different laws. The note keeps the same directions in all steps; `mean_error_le` allows this and any other choice.

The rate `1 / (m + 1)` alone does not show an advantage over sampling: on any probability space `m` well chosen fixed inputs reach `1 / m` (`exists_inputs` in `AISafetyAtlas.Learning.StepwiseSimplification`).
-/

namespace AISafetyAtlas.Learning.SymmetricProducts

open MeasureTheory ProbabilityTheory Finset
open AISafetyAtlas.Learning.CommutingKernels AISafetyAtlas.Learning.Sketch
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

/-! ### Symmetry -/

variable {X : Type*} [MeasurableSpace X] {π : Measure X}

/-- A bounded measurable function of two inputs that no map in `Φ` changes. -/
@[expose] public def InvariantKernel (Φ : Set (X → X)) (κ : X → X → ℝ) : Prop :=
  Measurable (Function.uncurry κ) ∧ (∃ C, ∀ x y, |κ x y| ≤ C) ∧ ∀ φ ∈ Φ, ∀ x y, κ (φ x) (φ y) = κ x y

/-- **Enough symmetry.** Bounded functions of two inputs that are invariant under `Φ` commute as integral operators. -/
@[expose] public def Commuting (Φ : Set (X → X)) (π : Measure X) : Prop :=
  ∀ κ l : X → X → ℝ, InvariantKernel Φ κ → InvariantKernel Φ l → ∀ g, Measurable g → (∃ C, ∀ x, |g x| ≤ C) → applyKernel π κ (applyKernel π l g) =ᵐ[π] applyKernel π l (applyKernel π κ g)

/-- Two kernels one after the other are one kernel. -/
private theorem apply_apply [IsFiniteMeasure π] {κ l : X → X → ℝ} (mκ : Measurable (Function.uncurry κ)) {C D E : ℝ} (hC : ∀ x y, |κ x y| ≤ C) (ml : Measurable (Function.uncurry l)) (hD : ∀ x y, |l x y| ≤ D) {g : X → ℝ} (hg : Measurable g) (hE : ∀ x, |g x| ≤ E) (x : X) :
    applyKernel π κ (applyKernel π l g) x = ∫ y, (∫ z, κ x z * l z y ∂π) * g y ∂π := by
  have i : Integrable (fun q : X × X => κ x q.1 * (l q.1 q.2 * g q.2)) (π.prod π) := by
    refine Integrable.of_bound ((mκ.comp (measurable_const.prodMk measurable_fst)).mul (ml.mul (hg.comp measurable_snd))).aestronglyMeasurable (C * (D * E)) (.of_forall fun q => ?_)
    have D0 : 0 ≤ D := (abs_nonneg _).trans (hD q.1 q.2)
    have E0 : 0 ≤ E := (abs_nonneg _).trans (hE q.2)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (hC x _) (mul_le_mul (hD _ _) (hE _) (abs_nonneg _) D0) (by positivity) ((abs_nonneg _).trans (hC x q.1))
  calc _ = ∫ z, ∫ y, κ x z * (l z y * g y) ∂π ∂π := by simp only [applyKernel, integral_const_mul]
    _ = ∫ y, ∫ z, κ x z * (l z y * g y) ∂π ∂π := integral_integral_swap (f := fun z y => κ x z * (l z y * g y)) i
    _ = _ := by simp only [← mul_assoc, integral_mul_const]

/-- **It is enough that any two inputs can be swapped by a symmetry**, up to a fixed map `σ`: some `φ` sends `x` to `σ y` and `y` to `σ x`. With `σ` the identity this is a swap. -/
public theorem commuting_of_swap [IsFiniteMeasure π] {Φ : Set (X → X)} {σ : X → X} (hσ : MeasurePreserving σ π π) (swap : ∀ x y, ∃ φ ∈ Φ, φ x = σ y ∧ φ y = σ x)
    (hΦ : ∀ φ ∈ Φ, MeasurePreserving φ π π) : Commuting Φ π := by
  intro κ l hκ hl g hg ⟨E, hE⟩
  obtain ⟨C, hC⟩ := hκ.2.1
  obtain ⟨D, hD⟩ := hl.2.1
  refine .of_forall fun x => ?_
  rw [apply_apply hκ.1 hC hl.1 hD hg hE, apply_apply hl.1 hD hκ.1 hC hg hE]
  refine integral_congr_ae (.of_forall fun y => congrArg (· * g y) ?_)
  have mv {τ : X → X} (hτ : MeasurePreserving τ π π) (x y : X) : ∫ z, κ x (τ z) * l (τ z) y ∂π = ∫ z, κ x z * l z y ∂π := by
    conv_rhs => rw [← hτ.map_eq]
    exact (integral_map hτ.measurable.aemeasurable ((hκ.1.comp measurable_prodMk_left).mul (hl.1.comp measurable_prodMk_right)).aestronglyMeasurable).symm
  have s {κ : X → X → ℝ} (h : InvariantKernel Φ κ) (x y : X) : κ (σ y) (σ x) = κ x y := by
    obtain ⟨φ, hφ, e1, e2⟩ := swap x y
    rw [← e1, ← e2, h.2.2 φ hφ]
  obtain ⟨φ, hφ, e1, e2⟩ := swap x y
  calc ∫ z, κ x z * l z y ∂π = ∫ z, κ (φ x) (φ z) * l (φ z) (φ y) ∂π := by simp only [hκ.2.2 φ hφ, hl.2.2 φ hφ]
    _ = ∫ z, κ (σ y) z * l z (σ x) ∂π := by rw [e1, e2]; exact mv (hΦ φ hφ) _ _
    _ = ∫ z, κ (σ y) (σ z) * l (σ z) (σ x) ∂π := (mv hσ _ _).symm
    _ = _ := by simp only [s hκ, s hl]; exact integral_congr_ae (.of_forall fun z => mul_comm _ _)

/-- On a commutative group the translations are enough. -/
public theorem commuting_translations {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G] [MeasurableNeg G] {π : Measure G} [IsFiniteMeasure π] [π.IsAddLeftInvariant] [π.IsNegInvariant] :
    Commuting (Set.range fun g x : G => g + x) π :=
  commuting_of_swap (σ := fun x => -x) (Measure.measurePreserving_neg π) (fun x y => ⟨_, ⟨-(x + y), rfl⟩, by simp only; abel, by simp only; abel⟩) (by rintro _ ⟨g, rfl⟩; exact measurePreserving_add_left π g)

/-- The invariant kernels are closed under composition. -/
private theorem kernelAlgebra [IsProbabilityMeasure π] {Φ : Set (X → X)} (hΦ : ∀ φ ∈ Φ, MeasurePreserving φ π π) (hc : Commuting Φ π) : KernelAlgebra π {κ | InvariantKernel Φ κ} where
  meas _ h := h.1
  bdd _ h := h.2.1
  one := ⟨measurable_const, ⟨1, fun _ _ => by simp⟩, fun _ _ _ _ => rfl⟩
  comm κ hκ l hl g hg b := hc κ l hκ hl g hg b
  comp κ hκ l hl := by
    obtain ⟨C, hC⟩ := hκ.2.1
    obtain ⟨D, hD⟩ := hl.2.1
    refine ⟨?_, ⟨C * D, fun x y => ?_⟩, fun φ hφ x y => ?_⟩
    · have m : Measurable fun q : (X × X) × X => κ q.1.1 q.2 * l q.2 q.1.2 :=
        (hκ.1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul (hl.1.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      exact (StronglyMeasurable.integral_prod_right (f := fun (q : X × X) z => κ q.1 z * l z q.2) m.stronglyMeasurable).measurable
    · have := norm_integral_le_of_norm_le_const (μ := π) (f := fun z => κ x z * l z y) (C := C * D) (.of_forall fun z => by
        rw [norm_mul]; exact mul_le_mul (hC x z) (hD z y) (norm_nonneg _) ((abs_nonneg _).trans (hC x z)))
      simpa using this
    · have := integral_map (μ := π) (φ := φ) (hΦ φ hφ).measurable.aemeasurable (f := fun z => κ (φ x) z * l z (φ y)) ((hκ.1.comp measurable_prodMk_left).mul (hl.1.comp measurable_prodMk_right)).aestronglyMeasurable
      rw [(hΦ φ hφ).map_eq] at this
      simp only [this, hκ.2.2 φ hφ, hl.2.2 φ hφ]

/-! ### Which directions to keep -/

variable [IsProbabilityMeasure π]

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → X → ℝ} {t : ℝ}

private theorem memLp_bdd {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) : MemLp g 2 π := memLp_of_bdd hg hC

private theorem app_le {κ : X → X → ℝ} {C : ℝ} (hC : ∀ x y, |κ x y| ≤ C) {g : X → ℝ} (hg : MemLp g 2 π) (x : X) : |applyKernel π κ g x| ≤ C * √(∫ y, g y ^ 2 ∂π) := by
  have := norm_applyKernel_le hC hg x
  simpa only [Real.norm_eq_abs, sq_abs] using this

private theorem second_le (h : BoundedSecondMoment μ f t) (x y : X) : |secondMoment μ f x y| ≤ t := h.norm_secondMoment_le x y

private theorem integral_app_second (h : BoundedSecondMoment μ f t) {g g' : X → ℝ} (hg : Measurable g) (g2 : MemLp g 2 π) (hg' : Measurable g') (g2' : MemLp g' 2 π) :
    ∫ x, g x * applyKernel π (secondMoment μ f) g' x ∂π = ∫ ω, (∫ x, f ω x * g x ∂π) * (∫ x, f ω x * g' x ∂π) ∂μ := by
  have := h.integral_applyKernel hg g2 hg' g2'
  simpa only [conj_trivial] using this

private theorem inner_eq (g g' : Lp ℝ 2 π) : ⟪g, g'⟫ = ∫ x, g x * g' x ∂π := by
  rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

private theorem norm_eq (g : Lp ℝ 2 π) : ‖g‖ = √(∫ x, g x ^ 2 ∂π) := by
  rw [← Real.sqrt_sq (norm_nonneg g), ← real_inner_self_eq_norm_sq, inner_eq]; simp only [pow_two]

/-- The operator of `f` on square integrable functions. -/
private noncomputable def op (h : BoundedSecondMoment μ f t) : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π := kernelOperator h.measurable_secondMoment h.norm_secondMoment_le

private theorem op_apply (h : BoundedSecondMoment μ f t) (g : Lp ℝ 2 π) : (op h g : X → ℝ) =ᵐ[π] applyKernel π (secondMoment μ f) g := kernelOperator_apply _ _ g

private theorem inner_op (h : BoundedSecondMoment μ f t) (g g' : Lp ℝ 2 π) : ⟪g, op h g'⟫ = ∫ ω, (∫ x, f ω x * g x ∂π) * (∫ x, f ω x * g' x ∂π) ∂μ := by
  rw [← integral_app_second h (Lp.stronglyMeasurable g).measurable (Lp.memLp g) (Lp.stronglyMeasurable g').measurable (Lp.memLp g'), inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [op_apply h g'] with x hx
  rw [hx]

private theorem traced (h : BoundedSecondMoment μ f t) : Traced (op (π := π) h) t where
  symm x y := by rw [inner_op, real_inner_comm, inner_op]; exact integral_congr_ae (.of_forall fun ω => mul_comm _ _)
  nonneg x := by rw [inner_op]; exact integral_nonneg fun ω => mul_self_nonneg _
  trace_le n v hv := by
    have m := (h.memLp_uncurry (π := π)).integrable_sq
    have i (j : Fin n) : Integrable (fun ω => (∫ x, f ω x * v j x ∂π) * (∫ x, f ω x * v j x ∂π)) μ :=
      (h.memLp_mean (Lp.stronglyMeasurable (v j)).measurable (Lp.memLp _)).integrable_mul (h.memLp_mean (Lp.stronglyMeasurable (v j)).measurable (Lp.memLp _))
    simp only [inner_op]
    rw [← integral_finsetSum _ fun j _ => i j]
    have s := h.integral_sq_le (π := π)
    simp only [Real.norm_eq_abs, sq_abs] at s
    refine (integral_mono_ae (integrable_finsetSum _ fun j _ => i j) m.integral_prod_left ?_).trans s
    filter_upwards [m.prod_right_ae] with ω hω
    have fω : MemLp (f ω) 2 π := (memLp_two_iff_integrable_sq (h.meas.comp measurable_prodMk_left).aestronglyMeasurable).2 hω
    have b := hv.sum_inner_products_le (x := fω.toLp) (s := univ)
    have e (j) : ⟪v j, fω.toLp⟫ = ∫ x, f ω x * v j x ∂π := by
      rw [inner_eq]; refine integral_congr_ae ?_
      filter_upwards [fω.coeFn_toLp] with x hx
      rw [hx, mul_comm]
    have n : ‖fω.toLp‖ ^ 2 = ∫ x, f ω x ^ 2 ∂π := by
      rw [norm_eq, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      refine integral_congr_ae ?_
      filter_upwards [fω.coeFn_toLp] with x hx
      rw [hx]
    simp only [e, Real.norm_eq_abs, sq_abs, n] at b
    simp only [← pow_two]
    exact b

/-- The directions to keep. For a random function with mean square at most `t` at each input there are at most `m` orthonormal functions such that a function `g` that is orthogonal to all of them has a mean squared inner product with
the random one of at most `t / (m + 1)` of the size of `g`. They are eigenfunctions, at each input. -/
private theorem exists_directions (h : BoundedSecondMoment μ f t) (m : ℕ) : ∃ (r : ℕ) (e : Fin r → X → ℝ) (ρ : Fin r → ℝ), r ≤ m ∧ (∀ j, Measurable (e j)) ∧ (∃ C, ∀ j x, |e j x| ≤ C) ∧
    (∀ i j, ∫ x, e i x * e j x ∂π = if i = j then 1 else 0) ∧ (∀ j, t / (m + 1) < ρ j ∧ ∀ x, applyKernel π (secondMoment μ f) (e j) x = ρ j * e j x) ∧
    ∀ g, Measurable g → MemLp g 2 π → (∀ j, ∫ x, e j x * g x ∂π = 0) → ∫ ω, (∫ x, f ω x * g x ∂π) ^ 2 ∂μ ≤ t / (m + 1) * ∫ x, g x ^ 2 ∂π := by
  obtain ⟨r, e, ρ, hr, he, hρ, small⟩ := exists_top_directions (traced (π := π) h) m
  have t0 : 0 ≤ t := by
    obtain ⟨x⟩ : Nonempty X := nonempty_of_isProbabilityMeasure π
    exact (abs_nonneg _).trans (second_le h x x)
  have ρ0 (j) : 0 < ρ j := lt_of_le_of_lt (by positivity) (hρ j).1
  let e' : Fin r → X → ℝ := fun j x => (ρ j)⁻¹ * applyKernel π (secondMoment μ f) (e j) x
  have ae (j) : e' j =ᵐ[π] e j := by
    filter_upwards [op_apply h (e j), Lp.coeFn_smul (ρ j) (e j)] with x h1 h2
    rw [(hρ j).2, h2, Pi.smul_apply, smul_eq_mul] at h1
    simp only [e', ← h1]; field_simp [(ρ0 j).ne']
  refine ⟨r, e', ρ, hr, fun j => (measurable_applyKernel h.measurable_secondMoment (Lp.stronglyMeasurable _).measurable).const_mul _, ?_, fun i j => ?_, fun j => ⟨(hρ j).1, fun x => ?_⟩, fun g hg g2 o => ?_⟩
  · refine ⟨∑ j, (ρ j)⁻¹ * (t * √(∫ y, e j y ^ 2 ∂π)), fun j x => ?_⟩
    refine le_trans ?_ (single_le_sum (f := fun j => (ρ j)⁻¹ * (t * √(∫ y, e j y ^ 2 ∂π))) (fun j _ => by have := ρ0 j; positivity) (mem_univ j))
    simp only [e', abs_mul, abs_of_pos (inv_pos.2 (ρ0 j))]
    exact mul_le_mul_of_nonneg_left (app_le (second_le h) (Lp.memLp _) x) (inv_pos.2 (ρ0 j)).le
  · rw [← orthonormal_iff_ite.1 he i j, inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [ae i, ae j] with x h1 h2
    rw [h1, h2]
  · have : applyKernel π (secondMoment μ f) (e' j) x = applyKernel π (secondMoment μ f) (e j) x := by
      refine integral_congr_ae ?_
      filter_upwards [ae j] with y hy
      rw [hy]
    rw [this]; simp only [e']; field_simp [(ρ0 j).ne']
  · have s := small g2.toLp fun j => by
      rw [inner_eq, ← o j]; refine integral_congr_ae ?_
      filter_upwards [ae j, g2.coeFn_toLp] with x h1 h2
      rw [h1, h2]
    rw [inner_op, norm_eq, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at s
    have e1 (ω) : ∫ x, f ω x * (g2.toLp g : X → ℝ) x ∂π = ∫ x, f ω x * g x ∂π := integral_congr_ae (by filter_upwards [g2.coeFn_toLp] with x hx; rw [hx])
    have e2 : ∫ x, (g2.toLp g : X → ℝ) x ^ 2 ∂π = ∫ x, g x ^ 2 ∂π := integral_congr_ae (by filter_upwards [g2.coeFn_toLp] with x hx; rw [hx])
    simp only [e1, e2, ← pow_two] at s
    exact s

/-- If a symmetry does not change the second moments, it does not change the projection. -/
private theorem projection_invariant (h : BoundedSecondMoment μ f t) {m r : ℕ} {e : Fin r → X → ℝ} {ρ : Fin r → ℝ} (me : ∀ j, Measurable (e j)) (be : ∃ C, ∀ j x, |e j x| ≤ C)
    (oe : ∀ i j, ∫ x, e i x * e j x ∂π = if i = j then 1 else 0) (hρ : ∀ j, t / (m + 1) < ρ j ∧ ∀ x, applyKernel π (secondMoment μ f) (e j) x = ρ j * e j x)
    (small : ∀ g, Measurable g → MemLp g 2 π → (∀ j, ∫ x, e j x * g x ∂π = 0) → ∫ ω, (∫ x, f ω x * g x ∂π) ^ 2 ∂μ ≤ t / (m + 1) * ∫ x, g x ^ 2 ∂π)
    {φ : X → X} (hφ : MeasurePreserving φ π π) (inv : ∀ x y, secondMoment μ f (φ x) (φ y) = secondMoment μ f x y) (x y : X) : projection e (φ x) (φ y) = projection e x y := by
  obtain ⟨C, hC⟩ := be
  have t0 : 0 ≤ t := by
    obtain ⟨x⟩ : Nonempty X := nonempty_of_isProbabilityMeasure π
    exact (abs_nonneg _).trans (second_le h x x)
  have ρ0 (j) : 0 < ρ j := lt_of_le_of_lt (by positivity) (hρ j).1
  have e2 (j) : MemLp (e j) 2 π := memLp_bdd (me j) (hC j)
  have u2 (j) : MemLp (fun x => e j (φ x)) 2 π := memLp_bdd ((me j).comp hφ.measurable) fun x => hC j _
  have mv {g : X → ℝ} (hg : Measurable g) : ∫ x, g (φ x) ∂π = ∫ x, g x ∂π := by
    conv_rhs => rw [← hφ.map_eq]
    exact (integral_map hφ.measurable.aemeasurable hg.aestronglyMeasurable).symm
  have ev (j x) : applyKernel π (secondMoment μ f) (fun y => e j (φ y)) x = ρ j * e j (φ x) := by
    rw [← (hρ j).2 (φ x), applyKernel, applyKernel, ← mv (g := fun y => secondMoment μ f (φ x) y * e j y) ((h.measurable_secondMoment.comp measurable_prodMk_left).mul (me j))]
    simp only [inv]
  let O : Fin r → Fin r → ℝ := fun j l => ∫ x, e j (φ x) * e l x ∂π
  have cross (j l) : O j l * ρ j = O j l * ρ l := by
    have a1 := integral_app_second h (g' := fun x => e j (φ x)) (me l) (e2 l) ((me j).comp hφ.measurable) (u2 j)
    have a2 := integral_app_second h (g := fun x => e j (φ x)) ((me j).comp hφ.measurable) (u2 j) (me l) (e2 l)
    simp only [ev, (hρ l).2] at a1 a2
    have b1 : ∫ x, e l x * (ρ j * e j (φ x)) ∂π = O j l * ρ j := by rw [← integral_mul_const]; exact integral_congr_ae (.of_forall fun x => by ring)
    have b2 : ∫ x, e j (φ x) * (ρ l * e l x) ∂π = O j l * ρ l := by rw [← integral_mul_const]; exact integral_congr_ae (.of_forall fun x => by ring)
    rw [← b1, ← b2, a1, a2]; exact integral_congr_ae (.of_forall fun ω => mul_comm _ _)
  have comb (j x) : e j (φ x) = ∑ l, O j l * e l x := by
    set w : X → ℝ := fun x => e j (φ x) - ∑ l, O j l * e l x with hw
    have wm : Measurable w := ((me j).comp hφ.measurable).sub (Finset.measurable_sum _ fun l _ => (me l).const_mul _)
    have w2 : MemLp w 2 π := (u2 j).sub (memLp_finsetSum _ fun l _ => (e2 l).const_mul _)
    have ew (x) : applyKernel π (secondMoment μ f) w x = ρ j * w x := by
      have k2 : MemLp (fun y => secondMoment μ f x y) 2 π := memLp_bdd (h.measurable_secondMoment.comp measurable_prodMk_left) (second_le h x)
      have : applyKernel π (secondMoment μ f) w x = applyKernel π (secondMoment μ f) (fun y => e j (φ y)) x - ∑ l, O j l * applyKernel π (secondMoment μ f) (e l) x := integral_mul_sub_sum k2 (u2 j) (O j) e2
      rw [this, ev]; simp only [(hρ _).2, hw, mul_sub, mul_sum]; congr 1
      exact sum_congr rfl fun l _ => by rw [← mul_assoc, ← cross]; ring
    have ow (l) : ∫ x, e l x * w x ∂π = 0 := by
      have := integral_mul_sub_sum (e2 l) (u2 j) (O j) e2
      simp only [oe, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true] at this
      rw [this, sub_eq_zero]; exact integral_congr_ae (.of_forall fun x => mul_comm _ _)
    have s := small w wm w2 ow
    have a := integral_app_second h wm w2 wm w2
    simp only [ew, ← pow_two] at a
    rw [← a] at s
    have a' : ∫ x, w x * (ρ j * w x) ∂π = ρ j * ∫ x, w x ^ 2 ∂π := by rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x => by ring)
    rw [a'] at s
    have n0 : 0 ≤ ∫ x, w x ^ 2 ∂π := integral_nonneg fun x => sq_nonneg _
    have z : ∫ x, w x ^ 2 ∂π = 0 := by nlinarith [(hρ j).1]
    have zae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (w x)) w2.integrable_sq).1 z
    have : applyKernel π (secondMoment μ f) w x = 0 := by
      rw [applyKernel, integral_eq_zero_of_ae]
      filter_upwards [zae] with y hy
      have : w y = 0 := by simpa using hy
      simp [this]
    rw [ew] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (ρ0 j).ne')
  have OO : Matrix.of O * (Matrix.of O).transpose = 1 := by
    ext i j
    have a : ∫ x, e j (φ x) * e i (φ x) ∂π = ∑ l, O i l * O j l := by
      rw [← integral_mul_sum (u2 j) (O i) e2]
      exact integral_congr_ae (.of_forall fun x => by simp only [← comb i x])
    rw [Matrix.mul_apply, Matrix.one_apply, ← oe i j, ← mv (g := fun x => e i x * e j x) ((me i).mul (me j))]
    exact a.symm.trans (integral_congr_ae (.of_forall fun x => mul_comm _ _))
  have OO' : (Matrix.of O).transpose * Matrix.of O = 1 := mul_eq_one_comm.1 OO
  calc projection e (φ x) (φ y) = ∑ j, (∑ l, O j l * e l x) * ∑ l', O j l' * e l' y := sum_congr rfl fun j _ => by rw [← comb, ← comb, conj_trivial]
    _ = ∑ l, ∑ l', ((Matrix.of O).transpose * Matrix.of O) l l' * (e l x * e l' y) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, sum_mul, mul_sum]
        rw [sum_comm]
        refine (sum_congr rfl fun l' _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun l _ => sum_congr rfl fun l' _ => sum_congr rfl fun j _ => by ring))
    _ = _ := by rw [OO']; simp [Matrix.one_apply, projection]
end

/-! ### Products -/

section
variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Θ → X → ℝ} {V : ℕ → Ω → Θ} {b : ℕ → ℝ} {Φ : Set (X → X)}

/-- The second moments of each factor are invariant under `Φ`. -/
@[expose] public def SymmetricFactors (μ : Measure Ω) (f : ℕ → Θ → X → ℝ) (V : ℕ → Ω → Θ) (Φ : Set (X → X)) : Prop :=
  ∀ i, ∀ φ ∈ Φ, ∀ x y, ∫ ω, f i (V i ω) (φ x) * f i (V i ω) (φ y) ∂μ = ∫ ω, f i (V i ω) x * f i (V i ω) y ∂μ

/-- The directions of one step: finitely many bounded orthonormal functions whose projection no symmetry changes. -/
public structure Directions (π : Measure X) (Φ : Set (X → X)) {r : ℕ} (e : Fin r → X → ℝ) : Prop extends BoundedOrthonormal π e where
  inv : ∀ φ ∈ Φ, ∀ x y, projection e (φ x) (φ y) = projection e x y

private theorem Directions.mem {r : ℕ} {e : Fin r → X → ℝ} (d : Directions π Φ e) : projection e ∈ {κ | InvariantKernel Φ κ} := by
  obtain ⟨E, hE⟩ := d.bdd
  refine ⟨Finset.measurable_sum (f := fun l (q : X × X) => e l q.1 * e l q.2) univ fun l _ => ((d.meas l).comp measurable_fst).mul ((d.meas l).comp measurable_snd), ⟨∑ _l : Fin r, E * E, fun x y => ?_⟩, d.inv⟩
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [conj_trivial, abs_mul]; exact mul_le_mul (hE l x) (hE l y) (abs_nonneg _) ((abs_nonneg _).trans (hE l x))

private theorem compatible (h : IndependentFactors μ f V b) (hs : SymmetricFactors μ f V Φ) : Compatible μ f V {κ | InvariantKernel Φ κ} := fun i κ hκ => by
  obtain ⟨C, hC⟩ := hκ.2.1
  have b1 := h.bounded_one i
  refine ⟨b1.measurable_secondMoment.mul hκ.1, ⟨b i * C, fun x y => ?_⟩, fun φ hφ x y => ?_⟩
  · rw [abs_mul]; exact mul_le_mul (second_le b1 x y) (hC x y) (abs_nonneg _) ((abs_nonneg _).trans (second_le b1 x y))
  · have := hs i φ hφ x y
    simp only [secondMoment, conj_trivial, hκ.2.2 φ hφ, this]

/-- **Directions with enough symmetry share one budget.** Take for each step any finite orthonormal family of bounded functions whose projection is invariant under the symmetries, and suppose that what is orthogonal to it weighs at most a share `c` in the
steps that remain. Then the mean squared error of the estimate is at most the share `c` of the scale, for any number of steps. -/
public theorem mean_error_le (h : IndependentFactors μ f V b) (hs : SymmetricFactors μ f V Φ) (hΦ : ∀ φ ∈ Φ, MeasurePreserving φ π π) (hc : Commuting Φ π) {c : ℝ} (c0 : 0 ≤ c) (k : ℕ) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → ℝ} (d : ∀ i < k, Directions π Φ (e i))
    (small : ∀ i < k, ∀ g, Measurable g → MemLp g 2 π → (∀ j, ∫ x, e i j x * g x ∂π = 0) →
      ∫ ω, (∫ x, (∏ j ∈ range (k - (i + 1)), f (i + 1 + j) (V (i + 1 + j) ω) x) * g x ∂π) ^ 2 ∂μ ≤ c * (∏ j ∈ range (k - (i + 1)), b (i + 1 + j)) * ∫ x, g x ^ 2 ∂π)
    {v : X → ℝ} (hv : Measurable v) (v2 : MemLp v 2 π) :
    ∫ ω, (∫ x, (∏ i ∈ range k, f i (V i ω) x) * v x ∂π - ∫ x, projectedState π (fun i => f i (V i ω)) e v k x ∂π) ^ 2 ∂μ ≤ c * (∏ i ∈ range k, b i) * ∫ x, v x ^ 2 ∂π := by
  have := mean_error_le_of_algebra h (kernelAlgebra hΦ hc) (compatible h hs) c0 k (fun i hi => ⟨(d i hi).toBoundedOrthonormal, (d i hi).mem⟩)
    (by simpa only [conj_trivial, Real.norm_eq_abs, sq_abs] using small) hv v2
  simpa only [Real.norm_eq_abs, sq_abs] using this

/-- **Products of random functions on any space of inputs, with enough symmetry.** There are at most `m` directions for each step, chosen from the laws alone, such that the estimate has a mean squared error of at most `1 / (m + 1)` of the scale, for any
number of steps and any start `v`. -/
public theorem exists_directions_of_symmetry (h : IndependentFactors μ f V b) (hs : SymmetricFactors μ f V Φ) (hΦ : ∀ φ ∈ Φ, MeasurePreserving φ π π) (hc : Commuting Φ π) (k m : ℕ) :
    ∃ (r : ℕ → ℕ) (e : ∀ i, Fin (r i) → X → ℝ), (∀ i, r i ≤ m ∧ Directions π Φ (e i)) ∧ ∀ v, Measurable v → MemLp v 2 π →
      ∫ ω, (∫ x, (∏ i ∈ range k, f i (V i ω) x) * v x ∂π - ∫ x, projectedState π (fun i => f i (V i ω)) e v k x ∂π) ^ 2 ∂μ ≤ (∏ i ∈ range k, b i) * (∫ x, v x ^ 2 ∂π) / (m + 1) := by
  choose r e ρ h1 h2 h3 h4 h5 h6 using fun i : ℕ => exists_directions (π := π) ((h.drop (i + 1)).bounded_prod (k - (i + 1))) m
  have inv (i) (φ) (hφ : φ ∈ Φ) (x y : X) : secondMoment μ (fun ω x => ∏ j ∈ range (k - (i + 1)), f (i + 1 + j) (V (i + 1 + j) ω) x) (φ x) (φ y) = secondMoment μ (fun ω x => ∏ j ∈ range (k - (i + 1)), f (i + 1 + j) (V (i + 1 + j) ω) x) x y := by
    rw [(h.drop (i + 1)).secondMoment_prod, (h.drop (i + 1)).secondMoment_prod]
    exact prod_congr rfl fun j _ => by simpa only [secondMoment, conj_trivial] using hs (i + 1 + j) φ hφ x y
  have d (i) : Directions π Φ (e i) := ⟨⟨h2 i, h3 i, by simpa only [conj_trivial] using h4 i⟩,
    fun φ hφ => projection_invariant ((h.drop (i + 1)).bounded_prod (k - (i + 1))) (h2 i) (h3 i) (h4 i) (h5 i) (h6 i) (hΦ φ hφ) (inv i φ hφ)⟩
  refine ⟨r, e, fun i => ⟨h1 i, d i⟩, fun v hv v2 => ?_⟩
  refine (mean_error_le h hs hΦ hc (c := 1 / (m + 1)) (by positivity) k (fun i _ => d i) (fun i _ g hg g2 o => ?_) hv v2).trans (le_of_eq (by ring))
  exact (h6 i g hg g2 o).trans (le_of_eq (by ring))

end

end AISafetyAtlas.Learning.SymmetricProducts

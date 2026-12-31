module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Integration

import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Step by step estimates for products, when the kernels commute

The mean of a product of independent random functions is estimated by multiplying by one factor after the other, and keeping after each step only the inner products with a few fixed functions, the directions of this step. The errors of the steps could add up. This module shows that they do not,
if everything that reads the state commutes with the projections.

* `mean_error_le_of_algebra` -- **if the kernels in question commute, all steps share one budget.** If what is orthogonal to the directions weighs at most a share `c` in the steps that remain, the mean squared error is at most the share `c` of the scale, for any number of steps.
* `stepError_uncorrelated`, `mean_error_eq_sum` -- **the errors of the steps are uncorrelated, and their mean squares add up to the mean squared error.** Both are exact, for any choice of the directions.
* `KernelAlgebra` -- the kernels in question: bounded functions of two inputs that contain `1`, are closed under composition, and commute as integral operators.

Functions may be real or complex. Two sources of such kernels are in the atlas: symmetries that swap any two inputs (`AISafetyAtlas.Learning.SymmetricProducts`), and representations in which no irreducible part occurs twice, as for Gelfand pairs (`AISafetyAtlas.Learning.GelfandPairs`).

## Why

Let `g` be the state after one more factor, and split it into the part that is kept and the part that is dropped. The error made by the dropped part does not correlate with the later errors made from the part that is kept: both are read by kernels of the algebra, and these commute with the projection.
So the mean squared errors add up like the squared lengths of the two parts, and with the same share `c` for both the bound carries over to the state before the split.

## Provenance

The errors of the steps are uncorrelated by the argument of W. Wu's note "Products of symmetric random functions" (Alignment Research Center, 2026, section 2.3). The proof here is an induction from the last factor.
-/

namespace AISafetyAtlas.Learning.CommutingKernels

open MeasureTheory ProbabilityTheory Finset
open scoped ComplexConjugate

set_option linter.unusedSectionVars false

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [MeasurableSpace X] {π : Measure X}

/-! ### Kernels -/

/-- The kernel `κ` applied to `g`. -/
@[expose] public noncomputable def applyKernel (π : Measure X) (κ : X → X → 𝕜) (g : X → 𝕜) (x : X) : 𝕜 := ∫ y, κ x y * g y ∂π

/-- **Kernels that commute.** A set of bounded measurable functions of two inputs that contains the constant `1`, is closed under composition, and whose members commute as integral operators. -/
public structure KernelAlgebra (π : Measure X) (𝒜 : Set (X → X → 𝕜)) : Prop where
  meas : ∀ κ ∈ 𝒜, Measurable (Function.uncurry κ)
  bdd : ∀ κ ∈ 𝒜, ∃ C, ∀ x y, ‖κ x y‖ ≤ C
  one : (fun _ _ => 1) ∈ 𝒜
  comp : ∀ κ ∈ 𝒜, ∀ l ∈ 𝒜, (fun x y => ∫ z, κ x z * l z y ∂π) ∈ 𝒜
  comm : ∀ κ ∈ 𝒜, ∀ l ∈ 𝒜, ∀ g, Measurable g → (∃ C, ∀ x, ‖g x‖ ≤ C) → applyKernel π κ (applyKernel π l g) =ᵐ[π] applyKernel π l (applyKernel π κ g)

variable [IsProbabilityMeasure π]

/-- A bounded function is square integrable. -/
public theorem memLp_of_bdd {g : X → 𝕜} (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) : MemLp g 2 π := MemLp.of_bound hg.aestronglyMeasurable C (.of_forall hC)

private theorem sq_mean_le {g : X → 𝕜} (hg : MemLp g 2 π) : (∫ x, ‖g x‖ ∂π) ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 ∂π := by
  have v := variance_nonneg (fun y => ‖g y‖) π
  rw [variance_eq_sub (X := fun y => ‖g y‖) hg.norm] at v
  simp only [Pi.pow_apply] at v
  linarith

/-- A bounded kernel sends square integrable functions to bounded ones. -/
public theorem norm_applyKernel_le {κ : X → X → 𝕜} {C : ℝ} (hC : ∀ x y, ‖κ x y‖ ≤ C) {g : X → 𝕜} (hg : MemLp g 2 π) (x : X) : ‖applyKernel π κ g x‖ ≤ C * √(∫ y, ‖g y‖ ^ 2 ∂π) := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC x x)
  have i1 : Integrable (fun y => ‖g y‖) π := (hg.integrable one_le_two).norm
  have a : ‖applyKernel π κ g x‖ ≤ ∫ y, C * ‖g y‖ ∂π := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (.of_forall fun y => norm_nonneg _) (i1.const_mul C) (.of_forall fun y => ?_))
    simp only [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x y) (norm_nonneg _)
  rw [integral_const_mul] at a
  exact a.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (sq_mean_le hg)) C0)

public theorem measurable_applyKernel {κ : X → X → 𝕜} (hm : Measurable (Function.uncurry κ)) {g : X → 𝕜} (hg : Measurable g) : Measurable (applyKernel π κ g) :=
  (StronglyMeasurable.integral_prod_right (f := fun x y => κ x y * g y) (hm.mul (hg.comp measurable_snd)).stronglyMeasurable).measurable

/-- A bounded kernel as an operator on square integrable functions. -/
public noncomputable def kernelOperator {κ : X → X → 𝕜} (hm : Measurable (Function.uncurry κ)) {C : ℝ} (hC : ∀ x y, ‖κ x y‖ ≤ C) : Lp 𝕜 2 π →L[𝕜] Lp 𝕜 2 π := by
  have mm (g : Lp 𝕜 2 π) : MemLp (applyKernel π κ g) 2 π := memLp_of_bdd (measurable_applyKernel hm (Lp.stronglyMeasurable g).measurable) (norm_applyKernel_le hC (Lp.memLp g))
  have ii (g : Lp 𝕜 2 π) (x : X) : Integrable (fun y => κ x y * g y) π := by
    have : MemLp (fun y => κ x y) 2 π := memLp_of_bdd (hm.comp measurable_prodMk_left) (hC x)
    exact this.integrable_mul (Lp.memLp g)
  refine LinearMap.mkContinuous ⟨⟨fun g => (mm g).toLp, fun g g' => ?_⟩, fun c g => ?_⟩ C fun g => ?_
  · rw [← MemLp.toLp_add]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 (.of_forall fun x => ?_)
    simp only [applyKernel, Pi.add_apply]
    rw [← integral_add (ii g x) (ii g' x)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add g g'] with y hy
    rw [hy, Pi.add_apply]; ring
  · change (mm (c • g)).toLp = c • (mm g).toLp
    rw [← MemLp.toLp_const_smul]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 (.of_forall fun x => ?_)
    simp only [applyKernel, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c g] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul]; ring
  · have C0 : 0 ≤ C := by
      obtain ⟨x⟩ : Nonempty X := nonempty_of_isProbabilityMeasure π
      exact (norm_nonneg _).trans (hC x x)
    change ‖(mm g).toLp‖ ≤ _
    have n : √(∫ y, ‖g y‖ ^ 2 ∂π) = ‖g‖ := by
      rw [← Real.sqrt_sq (norm_nonneg g), ← RCLike.ofReal_re (K := 𝕜) (‖g‖ ^ 2), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), L2.inner_def, ← integral_re (L2.integrable_inner g g)]
      simp only [inner_self_eq_norm_sq]
    have b : ∀ᵐ x ∂π, ‖((mm g).toLp (applyKernel π κ g) : X → 𝕜) x‖ ≤ C * ‖g‖ := by
      filter_upwards [(mm g).coeFn_toLp] with x hx
      rw [hx, ← n]; exact norm_applyKernel_le hC (Lp.memLp g) x
    have u : measureUnivNNReal π = 1 := by rw [measureUnivNNReal, measure_univ, ENNReal.toNNReal_one]
    refine (Lp.norm_le_of_ae_bound (mul_nonneg C0 (norm_nonneg g)) b).trans (le_of_eq ?_)
    rw [u, NNReal.coe_one, Real.one_rpow, one_mul]

public theorem kernelOperator_apply {κ : X → X → 𝕜} (hm : Measurable (Function.uncurry κ)) {C : ℝ} (hC : ∀ x y, ‖κ x y‖ ≤ C) (g : Lp 𝕜 2 π) : kernelOperator (π := π) hm hC g =ᵐ[π] applyKernel π κ g := MemLp.coeFn_toLp (memLp_of_bdd (measurable_applyKernel hm (Lp.stronglyMeasurable g).measurable) (norm_applyKernel_le hC (Lp.memLp g)))

/-- The second moments of a random function `f`: the mean of `conj (f x) * f y`. -/
@[expose] public noncomputable def secondMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → X → 𝕜) (x y : X) : 𝕜 := ∫ ω, conj (f ω x) * f ω y ∂μ

private theorem measurable_conj {α : Type*} [MeasurableSpace α] {g : α → 𝕜} (h : Measurable g) : Measurable fun x => conj (g x) := RCLike.continuous_conj.measurable.comp h

private theorem memLp_conj {α : Type*} [MeasurableSpace α] {ν : Measure α} {g : α → 𝕜} (h : MemLp g 2 ν) : MemLp (fun x => conj (g x)) 2 ν :=
  h.of_le (RCLike.continuous_conj.comp_aestronglyMeasurable h.1) (.of_forall fun x => by simp)

private theorem integrable_mul_conj {α : Type*} [MeasurableSpace α] {ν : Measure α} {g h : α → 𝕜} (hg : MemLp g 2 ν) (hh : MemLp h 2 ν) : Integrable (fun x => conj (g x) * h x) ν := (memLp_conj hg).integrable_mul hh

private theorem memLp_iff {α : Type*} [MeasurableSpace α] {ν : Measure α} {g : α → 𝕜} (h : Measurable g) : MemLp g 2 ν ↔ Integrable (fun x => ‖g x‖ ^ 2) ν := memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → X → 𝕜} {t : ℝ}

/-- A random function with mean square at most `t` at each input. -/
public structure BoundedSecondMoment (μ : Measure Ω) (f : Ω → X → 𝕜) (t : ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  memLp : ∀ x, MemLp (fun ω => f ω x) 2 μ
  le : ∀ x, ∫ ω, ‖f ω x‖ ^ 2 ∂μ ≤ t

public theorem BoundedSecondMoment.measurable_secondMoment (h : BoundedSecondMoment μ f t) : Measurable (Function.uncurry (secondMoment μ f)) := by
  have m : Measurable fun q : (X × X) × Ω => conj (f q.2 q.1.1) * f q.2 q.1.2 :=
    (measurable_conj (h.meas.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))).mul (h.meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact (StronglyMeasurable.integral_prod_right (f := fun (q : X × X) ω => conj (f ω q.1) * f ω q.2) m.stronglyMeasurable).measurable

public theorem BoundedSecondMoment.norm_secondMoment_le (h : BoundedSecondMoment μ f t) (x y : X) : ‖secondMoment μ f x y‖ ≤ t := by
  have i (x) : Integrable (fun ω => ‖f ω x‖ ^ 2) μ := (h.memLp x).norm.integrable_sq
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (((i x).add (i y)).div_const 2) (.of_forall fun ω => ?_)).trans ?_)
  · simp only [Pi.add_apply, norm_mul, RCLike.norm_conj]; nlinarith [sq_nonneg (‖f ω x‖ - ‖f ω y‖)]
  · have := h.le x; have := h.le y
    simp only [Pi.add_apply]
    rw [integral_div, integral_add (i x) (i y)]; linarith

private theorem memLp_weighted (h : BoundedSecondMoment μ f t) {g : X → 𝕜} (hg : Measurable g) (g2 : MemLp g 2 π) : MemLp (fun q : Ω × X => f q.1 q.2 * g q.2) 2 (μ.prod π) := by
  have m : Measurable fun q : Ω × X => f q.1 q.2 * g q.2 := h.meas.mul (hg.comp measurable_snd)
  rw [memLp_iff m, integrable_prod_iff' (m.norm.pow_const 2).aestronglyMeasurable]
  constructor
  · refine .of_forall fun x => ?_
    simp only [norm_mul, mul_pow]; exact (h.memLp x).norm.integrable_sq.mul_const _
  · refine Integrable.mono' (g2.norm.integrable_sq.const_mul t) ((StronglyMeasurable.integral_prod_left (m.norm.pow_const 2).norm.stronglyMeasurable).aestronglyMeasurable) (.of_forall fun x => ?_)
    simp only [fun ω => Real.norm_of_nonneg (sq_nonneg ‖f ω x * g x‖)]
    simp only [norm_mul, mul_pow, integral_mul_const]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (h.le x) (sq_nonneg _)

private theorem integral_sq_weighted_le (h : BoundedSecondMoment μ f t) {g : X → 𝕜} (hg : Measurable g) (g2 : MemLp g 2 π) : ∫ ω, ∫ x, ‖f ω x * g x‖ ^ 2 ∂π ∂μ ≤ t * ∫ x, ‖g x‖ ^ 2 ∂π := by
  have i := (memLp_weighted h hg g2).norm.integrable_sq
  rw [integral_integral_swap (f := fun ω x => ‖f ω x * g x‖ ^ 2) i, ← integral_const_mul]
  refine integral_mono i.swap.integral_prod_left (g2.norm.integrable_sq.const_mul t) fun x => ?_
  simp only [norm_mul, mul_pow, integral_mul_const]
  exact mul_le_mul_of_nonneg_right (h.le x) (sq_nonneg _)

/-- A random function with bounded mean squares is square integrable on draws and inputs together. -/
public theorem BoundedSecondMoment.memLp_uncurry (h : BoundedSecondMoment μ f t) : MemLp (Function.uncurry f) 2 (μ.prod π) := by
  have := memLp_weighted (π := π) h measurable_const (memLp_const (1 : 𝕜))
  simp only [mul_one] at this
  exact this

public theorem BoundedSecondMoment.integral_sq_le (h : BoundedSecondMoment μ f t) : ∫ ω, ∫ x, ‖f ω x‖ ^ 2 ∂π ∂μ ≤ t := by
  have := integral_sq_weighted_le (π := π) h measurable_const (memLp_const (1 : 𝕜))
  simpa using this

private theorem measurable_mean (h : BoundedSecondMoment μ f t) {g : X → 𝕜} (hg : Measurable g) : Measurable fun ω => ∫ x, f ω x * g x ∂π :=
  (StronglyMeasurable.integral_prod_right (f := fun ω x => f ω x * g x) (h.meas.mul (hg.comp measurable_snd)).stronglyMeasurable).measurable

/-- The inner products with a random function are square integrable. -/
public theorem BoundedSecondMoment.memLp_mean (h : BoundedSecondMoment μ f t) {g : X → 𝕜} (hg : Measurable g) (g2 : MemLp g 2 π) : MemLp (fun ω => ∫ x, f ω x * g x ∂π) 2 μ := by
  have m := memLp_weighted h hg g2
  have ms := measurable_mean (π := π) h hg
  rw [memLp_iff ms]
  refine Integrable.mono' m.norm.integrable_sq.integral_prod_left (ms.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [m.norm.integrable_sq.prod_right_ae] with ω hω
  have w : MemLp (fun x => f ω x * g x) 2 π := (memLp_iff ((h.meas.comp measurable_prodMk_left).mul hg)).2 hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans (sq_mean_le w)

/-- The kernel of the second moments gives the mean products of inner products with `f`. -/
public theorem BoundedSecondMoment.integral_applyKernel (h : BoundedSecondMoment μ f t) {g g' : X → 𝕜} (hg : Measurable g) (g2 : MemLp g 2 π) (hg' : Measurable g') (g2' : MemLp g' 2 π) :
    ∫ x, conj (g x) * applyKernel π (secondMoment μ f) g' x ∂π = ∫ ω, conj (∫ x, f ω x * g x ∂π) * (∫ x, f ω x * g' x ∂π) ∂μ := by
  have a := memLp_weighted h hg g2
  have b := memLp_weighted h hg' g2'
  have pa : MeasurePreserving (fun q : Ω × X × X => (q.1, q.2.1)) (μ.prod (π.prod π)) (μ.prod π) := (MeasurePreserving.id μ).prod measurePreserving_fst
  have pb : MeasurePreserving (fun q : Ω × X × X => (q.1, q.2.2)) (μ.prod (π.prod π)) (μ.prod π) := (MeasurePreserving.id μ).prod measurePreserving_snd
  have i : Integrable (fun q : Ω × X × X => conj (f q.1 q.2.1 * g q.2.1) * (f q.1 q.2.2 * g' q.2.2)) (μ.prod (π.prod π)) := integrable_mul_conj (a.comp_measurePreserving pa) (b.comp_measurePreserving pb)
  have l : ∫ q : X × X, conj (g q.1) * (secondMoment μ f q.1 q.2 * g' q.2) ∂π.prod π = ∫ x, conj (g x) * applyKernel π (secondMoment μ f) g' x ∂π := by
    have e (q : X × X) : conj (g q.1) * (secondMoment μ f q.1 q.2 * g' q.2) = ∫ ω, conj (f ω q.1 * g q.1) * (f ω q.2 * g' q.2) ∂μ := by
      rw [secondMoment, ← integral_mul_const, ← integral_const_mul]; congr 1; funext ω; rw [map_mul]; ring
    rw [integral_prod _ (by simp only [e]; exact i.integral_prod_right)]
    simp only [applyKernel, integral_const_mul]
  have r (ω : Ω) : ∫ q : X × X, conj (f ω q.1 * g q.1) * (f ω q.2 * g' q.2) ∂π.prod π = conj (∫ x, f ω x * g x ∂π) * (∫ x, f ω x * g' x ∂π) := by
    rw [integral_prod_mul (fun x => conj (f ω x * g x)) fun x => f ω x * g' x, integral_conj]
  rw [← l]
  simp only [← r]
  rw [integral_integral_swap (f := fun ω (q : X × X) => conj (f ω q.1 * g q.1) * (f ω q.2 * g' q.2)) i]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [secondMoment]
  rw [← integral_mul_const, ← integral_const_mul]; congr 1; funext ω; rw [map_mul]; ring

private theorem ae_memLp_mul (h : BoundedSecondMoment μ f t) {g : X → 𝕜} (hg : Measurable g) (g2 : MemLp g 2 π) : ∀ᵐ ω ∂μ, MemLp (fun x => f ω x * g x) 2 π := by
  filter_upwards [(memLp_weighted h hg g2).norm.integrable_sq.prod_right_ae] with ω hω
  exact (memLp_iff ((h.meas.comp measurable_prodMk_left).mul hg)).2 hω
end

/-- The inner product with a linear combination. -/
public theorem integral_mul_sum {n : ℕ} {a : X → 𝕜} (a2 : MemLp a 2 π) (c : Fin n → 𝕜) {g : Fin n → X → 𝕜} (g2 : ∀ j, MemLp (g j) 2 π) :
    ∫ x, a x * ∑ j, c j * g j x ∂π = ∑ j, c j * ∫ x, a x * g j x ∂π := by
  have i (j) : Integrable (fun x => a x * g j x) π := a2.integrable_mul (g2 j)
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (i j).const_mul _]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [mul_sum]; exact sum_congr rfl fun j _ => by ring

private theorem memLp_sum {n : ℕ} (c : Fin n → 𝕜) {g : Fin n → X → 𝕜} (g2 : ∀ j, MemLp (g j) 2 π) : MemLp (fun x => ∑ j, c j * g j x) 2 π := memLp_finsetSum _ fun j _ => (g2 j).const_mul (c j)

private theorem measurable_sum {n : ℕ} (c : Fin n → 𝕜) {g : Fin n → X → 𝕜} (hg : ∀ j, Measurable (g j)) : Measurable fun x => ∑ j, c j * g j x := Finset.measurable_sum _ fun j _ => (hg j).const_mul (c j)

/-- The inner product with what is left of `u` when a linear combination is taken away. -/
public theorem integral_mul_sub_sum {n : ℕ} {a u : X → 𝕜} (a2 : MemLp a 2 π) (u2 : MemLp u 2 π) (c : Fin n → 𝕜) {g : Fin n → X → 𝕜} (g2 : ∀ j, MemLp (g j) 2 π) :
    ∫ x, a x * (u x - ∑ j, c j * g j x) ∂π = ∫ x, a x * u x ∂π - ∑ j, c j * ∫ x, a x * g j x ∂π := by
  rw [← integral_mul_sum a2 c g2]
  simp only [mul_sub]
  exact integral_sub (a2.integrable_mul u2) (a2.integrable_mul (memLp_sum c g2))

/-! ### Directions -/

/-- The kernel of the projection on the directions `e`. -/
@[expose] public noncomputable def projection {r : ℕ} (e : Fin r → X → 𝕜) (x y : X) : 𝕜 := ∑ j, e j x * conj (e j y)

/-- Project `g` on the directions `e`. -/
@[expose] public noncomputable def projectOn (π : Measure X) {r : ℕ} (e : Fin r → X → 𝕜) (g : X → 𝕜) (x : X) : 𝕜 := ∑ j, (∫ y, conj (e j y) * g y ∂π) * e j x

/-- Multiply by one factor after the other, starting from `v`, and project after each. -/
@[expose] public noncomputable def projectedState (π : Measure X) (F : ℕ → X → 𝕜) {r : ℕ → ℕ} (e : ∀ i, Fin (r i) → X → 𝕜) (v : X → 𝕜) : ℕ → X → 𝕜
  | 0 => v
  | n + 1 => projectOn π (e n) fun x => F n x * projectedState π F e v n x

/-- Changes on null sets do not change the projection. -/
public theorem projectOn_congr {r : ℕ} {e e' : Fin r → X → 𝕜} (he : ∀ j, e j =ᵐ[π] e' j) {g g' : X → 𝕜} (hg : g =ᵐ[π] g') : projectOn π e g =ᵐ[π] projectOn π e' g' := by
  have c (j) : ∫ y, conj (e j y) * g y ∂π = ∫ y, conj (e' j y) * g' y ∂π := integral_congr_ae (by filter_upwards [he j, hg] with y h1 h2; rw [h1, h2])
  filter_upwards [ae_all_iff.2 he] with x hx
  simp only [projectOn, c, hx]

/-- Changes on null sets do not change the estimate. -/
public theorem projectedState_congr {F F' : ℕ → X → 𝕜} {r : ℕ → ℕ} {e e' : ∀ i, Fin (r i) → X → 𝕜} {v v' : X → 𝕜} (n : ℕ) (hF : ∀ i < n, F i =ᵐ[π] F' i) (he : ∀ i < n, ∀ j, e i j =ᵐ[π] e' i j) (hv : v =ᵐ[π] v') :
    projectedState π F e v n =ᵐ[π] projectedState π F' e' v' n := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    refine projectOn_congr (he n (by omega)) ?_
    filter_upwards [hF n (by omega), ih (fun i hi => hF i (by omega)) fun i hi => he i (by omega)] with x h1 h2
    rw [h1, h2]

/-- Finitely many bounded functions that are orthonormal: the directions of one step. -/
public structure BoundedOrthonormal (π : Measure X) {r : ℕ} (e : Fin r → X → 𝕜) : Prop where
  meas : ∀ j, Measurable (e j)
  bdd : ∃ C, ∀ j x, ‖e j x‖ ≤ C
  orth : ∀ i j, ∫ x, conj (e i x) * e j x ∂π = if i = j then 1 else 0

public theorem BoundedOrthonormal.memLp {r : ℕ} {e : Fin r → X → 𝕜} (d : BoundedOrthonormal π e) (j : Fin r) : MemLp (e j) 2 π := by
  obtain ⟨C, hC⟩ := d.bdd; exact memLp_of_bdd (d.meas j) (hC j)

private theorem BoundedOrthonormal.memLp_mul {r : ℕ} {e : Fin r → X → 𝕜} (d : BoundedOrthonormal π e) (j : Fin r) {g : X → 𝕜} (g2 : MemLp g 2 π) : MemLp (fun x => conj (e j x) * g x) 2 π := by
  obtain ⟨C, hC⟩ := d.bdd
  exact MemLp.of_le_mul (c := C) g2 ((measurable_conj (d.meas j)).aestronglyMeasurable.mul g2.1) (.of_forall fun x => by rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul_of_nonneg_right (hC j x) (norm_nonneg _))

private theorem state_shift (F : ℕ → X → 𝕜) {r : ℕ → ℕ} (e : ∀ i, Fin (r i) → X → 𝕜) (v : X → 𝕜) (n : ℕ) :
    projectedState π F e v (n + 1) = projectedState π (fun i => F (i + 1)) (fun i => e (i + 1)) (projectOn π (e 0) fun x => F 0 x * v x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [projectedState, ih]; rfl

/-- The product of the first `k` factors. -/
private def product (k : ℕ) (F : ℕ → X → 𝕜) (x : X) : 𝕜 := ∏ i ∈ range k, F i x

private theorem product_succ (k : ℕ) (F : ℕ → X → 𝕜) (x : X) : product (k + 1) F x = F 0 x * product k (fun i => F (i + 1)) x := by rw [product, prod_range_succ', mul_comm]; rfl

/-- The estimate, read from the last factor: `k` factors with a projection after each, and then `m` factors without. -/
private noncomputable def est (π : Measure X) (m : ℕ) : (k : ℕ) → (ℕ → X → 𝕜) → {r : ℕ → ℕ} → (∀ i, Fin (r i) → X → 𝕜) → (X → 𝕜) → 𝕜
  | 0, F, _, _, s => ∫ x, product m F x * s x ∂π
  | k + 1, F, _, e, s => ∑ j, (∫ x, conj (e 0 j x) * (F 0 x * s x) ∂π) * est π m k (fun i => F (i + 1)) (fun i => e (i + 1)) (e 0 j)

private theorem memLp_product_zero (F : ℕ → X → 𝕜) : MemLp (product 0 F) 2 π := by
  have : product 0 F = fun _ : X => (1 : 𝕜) := by funext x; simp [product]
  rw [this]; exact memLp_const _

private theorem est_sum (m k : ℕ) {F : ℕ → X → 𝕜} (hF : ∀ i, MemLp (F i) 2 π) (hP : MemLp (product m fun i => F (k + i)) 2 π) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → 𝕜} (d : ∀ i < k, BoundedOrthonormal π (e i)) {n : ℕ} (c : Fin n → 𝕜) {g : Fin n → X → 𝕜} (g2 : ∀ j, MemLp (g j) 2 π) :
    est π m k F e (fun x => ∑ j, c j * g j x) = ∑ j, c j * est π m k F e (g j) := by
  cases k with
  | zero =>
    simp only [zero_add] at hP
    exact integral_mul_sum hP c g2
  | succ k =>
    have q (l) : ∫ x, conj (e 0 l x) * (F 0 x * ∑ j, c j * g j x) ∂π = ∑ j, c j * ∫ x, conj (e 0 l x) * (F 0 x * g j x) ∂π := by
      have := integral_mul_sum ((d 0 (by omega)).memLp_mul l (hF 0)) c g2
      simpa only [mul_assoc] using this
    simp only [est]
    simp only [q]
    simp only [sum_mul, mul_sum]
    rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

private theorem integral_state (m k : ℕ) {F : ℕ → X → 𝕜} (hF : ∀ i, MemLp (F i) 2 π) (hP : MemLp (product m fun i => F (k + i)) 2 π) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → 𝕜} (d : ∀ i < k, BoundedOrthonormal π (e i)) (v : X → 𝕜) :
    ∫ x, product m (fun i => F (k + i)) x * projectedState π F e v k x ∂π = est π m k F e v := by
  induction k generalizing F r v with
  | zero => simp only [zero_add]; rfl
  | succ k ih =>
    have a : (fun i => F (k + 1 + i)) = fun i => F (k + i + 1) := by funext i; congr 1; omega
    rw [a] at hP ⊢
    rw [state_shift, ih (F := fun i => F (i + 1)) (fun i => hF _) hP fun i hi => d (i + 1) (by omega)]
    exact est_sum m k (F := fun i => F (i + 1)) (fun i => hF _) hP (fun i hi => d (i + 1) (by omega)) _ (d 0 (by omega)).memLp

variable {𝒜 : Set (X → X → 𝕜)}

/-- A kernel of the algebra sends a direction to a combination of directions. -/
private theorem BoundedOrthonormal.app_eq (hA : KernelAlgebra π 𝒜) {r : ℕ} {e : Fin r → X → 𝕜} (d : BoundedOrthonormal π e) (hp : projection e ∈ 𝒜) {κ : X → X → 𝕜} (hκ : κ ∈ 𝒜) (j : Fin r) :
    applyKernel π κ (e j) =ᵐ[π] fun x => ∑ l, (∫ z, conj (e l z) * applyKernel π κ (e j) z ∂π) * e l x := by
  obtain ⟨C, hC⟩ := hA.bdd κ hκ
  obtain ⟨E, hE⟩ := d.bdd
  have p (g : X → 𝕜) (g2 : MemLp g 2 π) (x : X) : applyKernel π (projection e) g x = ∑ l, (∫ z, conj (e l z) * g z ∂π) * e l x := by
    have i (l) : Integrable (fun z => conj (e l z) * g z) π := integrable_mul_conj (d.memLp l) g2
    simp only [applyKernel, projection, sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun l _ => (i l).const_mul _]
    exact sum_congr rfl fun l _ => by rw [integral_const_mul, mul_comm]
  have pe : applyKernel π (projection e) (e j) = e j := by funext x; rw [p _ (d.memLp j)]; simp [d.orth]
  have c := hA.comm κ hκ _ hp (e j) (d.meas j) ⟨E, hE j⟩
  rw [pe] at c
  refine c.trans (.of_forall fun x => p _ ?_ x)
  exact memLp_of_bdd (measurable_applyKernel (hA.meas κ hκ) (d.meas j)) fun x => norm_applyKernel_le hC (d.memLp j) x

/-- What is dropped and what is kept do not meet under a kernel of the algebra. -/
private theorem BoundedOrthonormal.cross_sum (hA : KernelAlgebra π 𝒜) {r : ℕ} {e : Fin r → X → 𝕜} (d : BoundedOrthonormal π e) (hp : projection e ∈ 𝒜) {κ : X → X → 𝕜} (hκ : κ ∈ 𝒜) {v : X → 𝕜} (v2 : MemLp v 2 π) (hv : ∀ j, ∫ x, conj (e j x) * v x ∂π = 0) (c : Fin r → 𝕜) :
    ∫ x, conj (v x) * applyKernel π κ (fun y => ∑ j, c j * e j y) x ∂π = 0 := by
  obtain ⟨C, hC⟩ := hA.bdd κ hκ
  have a (x) : applyKernel π κ (fun y => ∑ j, c j * e j y) x = ∑ j, c j * applyKernel π κ (e j) x := integral_mul_sum (memLp_of_bdd ((hA.meas κ hκ).comp measurable_prodMk_left) (hC x)) c d.memLp
  have hv' (l) : ∫ x, conj (v x) * e l x ∂π = 0 := by
    have : ∫ x, conj (v x) * e l x ∂π = conj (∫ x, conj (e l x) * v x ∂π) := by rw [← integral_conj]; congr 1; funext x; simp [mul_comm]
    rw [this, hv, map_zero]
  simp only [a]
  rw [integral_mul_sum (memLp_conj v2) c fun j => memLp_of_bdd (measurable_applyKernel (hA.meas κ hκ) (d.meas j)) fun x => norm_applyKernel_le hC (d.memLp j) x]
  refine sum_eq_zero fun j _ => ?_
  have : ∫ x, conj (v x) * applyKernel π κ (e j) x ∂π = ∫ x, conj (v x) * ∑ l, (∫ z, conj (e l z) * applyKernel π κ (e j) z ∂π) * e l x ∂π :=
    integral_congr_ae (by filter_upwards [d.app_eq hA hp hκ j] with x hx; rw [hx])
  rw [this, integral_mul_sum (memLp_conj v2) _ d.memLp]
  simp [hv']

/-! ### Independent factors -/

section
variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] {μ : Measure Ω}

/-- Independent random functions `f i (V i)` on `X`, given by random parameters `V i`, with mean square at most `b i` at each input. -/
public structure IndependentFactors (μ : Measure Ω) (f : ℕ → Θ → X → 𝕜) (V : ℕ → Ω → Θ) (b : ℕ → ℝ) : Prop where
  meas : ∀ i, Measurable (Function.uncurry (f i))
  param : ∀ i, Measurable (V i)
  indep : iIndepFun V μ
  memLp : ∀ i x, MemLp (fun ω => f i (V i ω) x) 2 μ
  sq_le : ∀ i x, ∫ ω, ‖f i (V i ω) x‖ ^ 2 ∂μ ≤ b i

variable [IsProbabilityMeasure μ] {f : ℕ → Θ → X → 𝕜} {V : ℕ → Ω → Θ} {b : ℕ → ℝ}

private theorem IndependentFactors.shift (h : IndependentFactors μ f V b) : IndependentFactors μ (fun i => f (i + 1)) (fun i => V (i + 1)) fun i => b (i + 1) :=
  ⟨fun _ => h.meas _, fun _ => h.param _, h.indep.precomp (add_left_injective 1), fun _ => h.memLp _, fun _ => h.sq_le _⟩

/-- The factors from number `n` on. -/
public theorem IndependentFactors.drop (h : IndependentFactors μ f V b) (n : ℕ) : IndependentFactors μ (fun i => f (n + i)) (fun i => V (n + i)) fun i => b (n + i) :=
  ⟨fun _ => h.meas _, fun _ => h.param _, h.indep.precomp (add_right_injective n), fun _ => h.memLp _, fun _ => h.sq_le _⟩

private def tail (V : ℕ → Ω → Θ) (ω : Ω) (i : ℕ) : Θ := V (i + 1) ω

private theorem IndependentFactors.measurable_tail (h : IndependentFactors μ f V b) : Measurable (tail V) := measurable_pi_lambda _ fun _ => h.param _

private theorem IndependentFactors.indep_tail (h : IndependentFactors μ f V b) : IndepFun (V 0) (tail V) μ := by
  have d : Disjoint ({0} : Set ℕ) {i | i ≠ 0} := by simp
  have := indep_iSup_of_disjoint (fun i => (h.param i).comap_le) h.indep d
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right this ?_) (by simp)
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun i => ?_
  rw [MeasurableSpace.comap_comp]
  exact le_iSup₂_of_le (f := fun i (_ : i ∈ {i : ℕ | i ≠ 0}) => MeasurableSpace.comap (V i) _) (i + 1) (by simp) le_rfl

/-- The first parameter and the others may be drawn separately. -/
private theorem IndependentFactors.split (h : IndependentFactors μ f V b) {𝕂 : Type*} [RCLike 𝕂] {Ψ : Θ × (ℕ → Θ) → 𝕂} (hΨ : Measurable Ψ) (i : Integrable (fun ω => Ψ (V 0 ω, tail V ω)) μ) :
    ∫ ω, Ψ (V 0 ω, tail V ω) ∂μ = ∫ ω, ∫ ω', Ψ (V 0 ω, tail V ω') ∂μ ∂μ ∧ Integrable (fun ω => ∫ ω', Ψ (V 0 ω, tail V ω') ∂μ) μ := by
  have m0 := h.param 0
  have mt := h.measurable_tail
  have := Measure.isProbabilityMeasure_map (μ := μ) m0.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := μ) mt.aemeasurable
  have e := (indepFun_iff_map_prod_eq_prod_map_map m0.aemeasurable mt.aemeasurable).1 h.indep_tail
  have i' : Integrable Ψ ((μ.map (V 0)).prod (μ.map (tail V))) := by rw [← e]; exact (integrable_map_measure hΨ.aestronglyMeasurable (m0.prodMk mt).aemeasurable).2 i
  have inner (θ : Θ) : ∫ w, Ψ (θ, w) ∂μ.map (tail V) = ∫ ω', Ψ (θ, tail V ω') ∂μ := integral_map mt.aemeasurable (hΨ.comp measurable_prodMk_left).aestronglyMeasurable
  have ms : Measurable fun θ => ∫ w, Ψ (θ, w) ∂μ.map (tail V) := (StronglyMeasurable.integral_prod_right (f := fun θ w => Ψ (θ, w)) hΨ.stronglyMeasurable).measurable
  constructor
  · rw [← integral_map (φ := fun ω => (V 0 ω, tail V ω)) (m0.prodMk mt).aemeasurable hΨ.aestronglyMeasurable, e, integral_prod _ i', integral_map m0.aemeasurable ms.aestronglyMeasurable]
    simp only [inner]
  · have := (integrable_map_measure ms.aestronglyMeasurable m0.aemeasurable).1 i'.integral_prod_left
    simpa only [Function.comp_def, inner] using this

private theorem measurable_product (hm : ∀ i, Measurable (Function.uncurry (f i))) (k : ℕ) : Measurable fun q : (ℕ → Θ) × X => product k (fun i => f i (q.1 i)) q.2 :=
  Finset.measurable_prod _ fun i _ => (hm i).comp (g := Function.uncurry (f i)) (f := fun q : (ℕ → Θ) × X => (q.1 i, q.2)) (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)

private theorem IndependentFactors.product_mul (h : IndependentFactors μ f V b) (k : ℕ) (x y : X) :
    secondMoment μ (fun ω => product (k + 1) fun i => f i (V i ω)) x y = secondMoment μ (fun ω => f 0 (V 0 ω)) x y * secondMoment μ (fun ω => product k fun i => f (i + 1) (V (i + 1) ω)) x y := by
  have m0 : Measurable fun θ => conj (f 0 θ x) * f 0 θ y := (measurable_conj ((h.meas 0).comp measurable_prodMk_right)).mul ((h.meas 0).comp measurable_prodMk_right)
  have m1 (x) : Measurable fun w : ℕ → Θ => product k (fun i => f (i + 1) (w i)) x := (measurable_product h.shift.meas k).comp measurable_prodMk_right
  have := (h.indep_tail.comp m0 ((measurable_conj (m1 x)).mul (m1 y))).integral_fun_mul_eq_mul_integral (m0.comp (h.param 0)).aestronglyMeasurable (((measurable_conj (m1 x)).mul (m1 y)).comp h.measurable_tail).aestronglyMeasurable
  simp only [secondMoment, product_succ]
  refine Eq.trans (integral_congr_ae (.of_forall fun ω => ?_)) this
  simp only [Function.comp, Pi.mul_apply, tail, map_mul]; ring

public theorem IndependentFactors.bounded_one (h : IndependentFactors μ f V b) (i : ℕ) : BoundedSecondMoment μ (fun ω => f i (V i ω)) (b i) :=
  ⟨(h.meas i).comp (((h.param i).comp measurable_fst).prodMk measurable_snd), h.memLp i, h.sq_le i⟩

private theorem IndependentFactors.nonneg (h : IndependentFactors μ f V b) (x : X) (i : ℕ) : 0 ≤ b i := (integral_nonneg fun _ => sq_nonneg _).trans (h.sq_le i x)

private theorem IndependentFactors.bounded (h : IndependentFactors μ f V b) (k : ℕ) : BoundedSecondMoment μ (fun ω => product k fun i => f i (V i ω)) (∏ i ∈ range k, b i) := by
  have mw : Measurable fun q : Ω × X => ((fun i => V i q.1 : ℕ → Θ), q.2) := (measurable_pi_lambda _ fun i => (h.param i).comp measurable_fst).prodMk measurable_snd
  suffices ∀ x, MemLp (fun ω => product k (fun i => f i (V i ω)) x) 2 μ ∧ ∫ ω, ‖product k (fun i => f i (V i ω)) x‖ ^ 2 ∂μ ≤ ∏ i ∈ range k, b i from ⟨(measurable_product h.meas k).comp mw, fun x => (this x).1, fun x => (this x).2⟩
  clear mw
  induction k generalizing f V b with
  | zero => intro x; simpa [product] using memLp_const (1 : 𝕜)
  | succ k ih =>
    intro x
    have m0 : Measurable fun θ => f 0 θ x := (h.meas 0).comp measurable_prodMk_right
    have m1 : Measurable fun w : ℕ → Θ => product k (fun i => f (i + 1) (w i)) x := (measurable_product h.shift.meas k).comp measurable_prodMk_right
    have ind := h.indep_tail.comp (m0.norm.pow_const 2) (m1.norm.pow_const 2)
    have i := ind.integrable_mul (h.memLp 0 x).norm.integrable_sq (ih h.shift x).1.norm.integrable_sq
    have e (ω) : ‖product (k + 1) (fun i => f i (V i ω)) x‖ ^ 2 = ‖f 0 (V 0 ω) x‖ ^ 2 * ‖product k (fun i => f (i + 1) (V (i + 1) ω)) x‖ ^ 2 := by rw [product_succ, norm_mul, mul_pow]
    constructor
    · refine (memLp_two_iff_integrable_sq_norm (((m0.comp (h.param 0)).mul (m1.comp h.measurable_tail)).aestronglyMeasurable.congr (.of_forall fun ω => (product_succ k (fun i => f i (V i ω)) x).symm))).2 (i.congr (.of_forall fun ω => ?_))
      simp only [e, Pi.mul_apply, Function.comp, tail]
    · have p := ind.integral_fun_mul_eq_mul_integral ((m0.norm.pow_const 2).comp (h.param 0)).aestronglyMeasurable ((m1.norm.pow_const 2).comp h.measurable_tail).aestronglyMeasurable
      simp only [e]
      refine (le_of_eq p).trans ?_
      rw [prod_range_succ', mul_comm (∏ i ∈ range k, b (i + 1))]
      exact mul_le_mul (h.sq_le 0 x) (ih h.shift x).2 (integral_nonneg fun _ => sq_nonneg _) (h.nonneg x 0)

/-- The product of the first `k` factors has a mean square of at most the product of the bounds. -/
public theorem IndependentFactors.bounded_prod (h : IndependentFactors μ f V b) (k : ℕ) : BoundedSecondMoment μ (fun ω x => ∏ i ∈ range k, f i (V i ω) x) (∏ i ∈ range k, b i) := h.bounded k

omit [MeasurableSpace X] in
/-- **The second moments of a product of independent random functions are the products of the second moments.** Independence and measurability at each input are enough: the functions may be unbounded, and an input at which a second moment does not exist does no harm. -/
public theorem secondMoment_prod_of_iIndepFun (hf : ∀ i x, Measurable fun θ => f i θ x) (hV : ∀ i, Measurable (V i)) (hi : iIndepFun V μ) (k : ℕ) (x y : X) :
    secondMoment μ (fun ω x => ∏ i ∈ range k, f i (V i ω) x) x y = ∏ i ∈ range k, secondMoment μ (fun ω => f i (V i ω)) x y := by
  simp only [secondMoment, map_prod, ← Finset.prod_mul_distrib]
  have m (i) : Measurable fun θ => conj (f i θ x) * f i θ y := (measurable_conj (hf i x)).mul (hf i y)
  have ind : iIndepFun (fun (i : range k) ω => conj (f i (V i ω) x) * f i (V i ω) y) μ := (hi.comp (fun i θ => conj (f i θ x) * f i θ y) m).precomp Subtype.val_injective
  have := ind.integral_fun_prod_eq_prod_integral fun i => ((m i).comp (hV i)).aestronglyMeasurable
  rw [← Finset.prod_coe_sort (range k) fun i => ∫ ω, conj (f i (V i ω) x) * f i (V i ω) y ∂μ, ← this]
  exact integral_congr_ae (.of_forall fun ω => (Finset.prod_coe_sort (range k) fun i => conj (f i (V i ω) x) * f i (V i ω) y).symm)

/-- The second moments of a product of independent factors are the products of the second moments. -/
public theorem IndependentFactors.secondMoment_prod (h : IndependentFactors μ f V b) (k : ℕ) (x y : X) :
    secondMoment μ (fun ω x => ∏ i ∈ range k, f i (V i ω) x) x y = ∏ i ∈ range k, secondMoment μ (fun ω => f i (V i ω)) x y :=
  secondMoment_prod_of_iIndepFun (fun i _ => (h.meas i).comp measurable_prodMk_right) h.param h.indep k x y

/-- Multiplication by the second moments of a factor does not lead out of the algebra. -/
@[expose] public def Compatible (μ : Measure Ω) (f : ℕ → Θ → X → 𝕜) (V : ℕ → Ω → Θ) (𝒜 : Set (X → X → 𝕜)) : Prop :=
  ∀ i, ∀ κ ∈ 𝒜, (fun x y => secondMoment μ (fun ω => f i (V i ω)) x y * κ x y) ∈ 𝒜

private theorem second_mem (h : IndependentFactors μ f V b) (hA : KernelAlgebra π 𝒜) (hs : Compatible μ f V 𝒜) (k : ℕ) : secondMoment μ (fun ω => product k fun i => f i (V i ω)) ∈ 𝒜 := by
  induction k generalizing f V b with
  | zero => convert hA.one using 1; funext x y; simp [secondMoment, product]
  | succ k ih =>
    have := hs 0 _ (ih h.shift fun i => hs (i + 1))
    convert this using 1; funext x y; exact h.product_mul k x y

/-- The second moments of a product of compatible factors belong to the algebra. -/
public theorem secondMoment_prod_mem (h : IndependentFactors μ f V b) (hA : KernelAlgebra π 𝒜) (hs : Compatible μ f V 𝒜) (k : ℕ) : secondMoment μ (fun ω x => ∏ i ∈ range k, f i (V i ω) x) ∈ 𝒜 := second_mem h hA hs k

/-! ### The error of the estimate -/

private theorem IndependentFactors.ae_memLp (h : IndependentFactors μ f V b) : ∀ᵐ ω ∂μ, ∀ i, MemLp (f i (V i ω)) 2 π :=
  ae_all_iff.2 fun i => by
    filter_upwards [ae_memLp_mul (h.bounded_one i) measurable_const (memLp_const (μ := π) (1 : 𝕜))] with ω hω
    simpa only [mul_one] using hω

private theorem measurable_coefficient {g : Θ → X → 𝕜} (hg : Measurable (Function.uncurry g)) {u s : X → 𝕜} (hu : Measurable u) (hs : Measurable s) : Measurable fun θ => ∫ x, conj (u x) * (g θ x * s x) ∂π := by
  have : Measurable fun q : Θ × X => conj (u q.2) * (g q.1 q.2 * s q.2) := ((measurable_conj hu).comp measurable_snd).mul (hg.mul (hs.comp measurable_snd))
  exact (StronglyMeasurable.integral_prod_right (f := fun θ x => conj (u x) * (g θ x * s x)) this.stronglyMeasurable).measurable

private theorem measurable_est (hm : ∀ i, Measurable (Function.uncurry (f i))) (m k : ℕ) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → 𝕜} (d : ∀ i < k, BoundedOrthonormal π (e i)) {s : X → 𝕜} (hs : Measurable s) :
    Measurable fun w : ℕ → Θ => est π m k (fun i => f i (w i)) e s := by
  induction k generalizing f r s with
  | zero =>
    have : Measurable fun q : (ℕ → Θ) × X => product m (fun i => f i (q.1 i)) q.2 * s q.2 := (measurable_product hm m).mul (hs.comp measurable_snd)
    exact (StronglyMeasurable.integral_prod_right (f := fun (w : ℕ → Θ) x => product m (fun i => f i (w i)) x * s x) this.stronglyMeasurable).measurable
  | succ k ih =>
    refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ?_
    · exact (measurable_coefficient (hm 0) ((d 0 (by omega)).meas j) hs).comp (measurable_pi_apply 0)
    · exact (ih (fun i => hm _) (fun i hi => d (i + 1) (by omega)) ((d 0 (by omega)).meas j)).comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)

private theorem IndependentFactors.memLp_est (h : IndependentFactors μ f V b) (m k : ℕ) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → 𝕜} (d : ∀ i < k, BoundedOrthonormal π (e i)) {s : X → 𝕜} (hs : Measurable s) (s2 : MemLp s 2 π) :
    MemLp (fun ω => est π m k (fun i => f i (V i ω)) e s) 2 μ := by
  induction k generalizing f V b r s with
  | zero => exact (h.bounded m).memLp_mean hs s2
  | succ k ih =>
    refine memLp_finsetSum _ fun j _ => ?_
    have d0 := d 0 (by omega)
    have mE := measurable_est (f := fun i => f (i + 1)) (e := fun i => e (i + 1)) (fun i => h.meas _) m k (fun i hi => d (i + 1) (by omega)) (d0.meas j)
    have mc := measurable_coefficient (π := π) (h.meas 0) (d0.meas j) hs
    have c2 : MemLp (fun ω => ∫ x, conj (e 0 j x) * (f 0 (V 0 ω) x * s x) ∂π) 2 μ := by
      have := (h.bounded_one 0).memLp_mean ((measurable_conj (d0.meas j)).mul hs) (d0.memLp_mul j s2)
      exact this.ae_eq (.of_forall fun ω => integral_congr_ae (.of_forall fun x => by simp only [Pi.mul_apply]; ring))
    have E2 := ih h.shift (fun i hi => d (i + 1) (by omega)) (d0.meas j) (d0.memLp j)
    have i := (h.indep_tail.comp (mc.norm.pow_const 2) (mE.norm.pow_const 2)).integrable_mul c2.norm.integrable_sq E2.norm.integrable_sq
    refine (memLp_two_iff_integrable_sq_norm (c2.1.mul E2.1)).2 (i.congr (.of_forall fun ω => ?_))
    simp only [Pi.mul_apply, Function.comp, tail, norm_mul, mul_pow]

private theorem mean_product_succ (k : ℕ) (F : ℕ → X → 𝕜) (v : X → 𝕜) : ∫ x, product (k + 1) F x * v x ∂π = ∫ x, product k (fun i => F (i + 1)) x * (F 0 x * v x) ∂π :=
  integral_congr_ae (.of_forall fun x => by simp only [product_succ]; ring)

private theorem IndependentFactors.measurable_mean (h : IndependentFactors μ f V b) (k : ℕ) {v : X → 𝕜} (hv : Measurable v) :
    Measurable fun q : Θ × (ℕ → Θ) => ∫ x, product k (fun i => f (i + 1) (q.2 i)) x * (f 0 q.1 x * v x) ∂π := by
  have : Measurable fun q : (Θ × (ℕ → Θ)) × X => product k (fun i => f (i + 1) (q.1.2 i)) q.2 * (f 0 q.1.1 q.2 * v q.2) :=
    ((measurable_product h.shift.meas k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
      (((h.meas 0).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul (hv.comp measurable_snd))
  exact (StronglyMeasurable.integral_prod_right (f := fun (q : Θ × (ℕ → Θ)) x => product k (fun i => f (i + 1) (q.2 i)) x * (f 0 q.1 x * v x)) this.stronglyMeasurable).measurable

/-- The mean of exact answer times estimate is given by a kernel of the algebra. -/
private theorem IndependentFactors.exists_kernel (h : IndependentFactors μ f V b) (hA : KernelAlgebra π 𝒜) (hs : Compatible μ f V 𝒜) (m k : ℕ) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → 𝕜} (d : ∀ i < k, BoundedOrthonormal π (e i) ∧ projection (e i) ∈ 𝒜) :
    ∃ T ∈ 𝒜, ∀ v s, Measurable v → MemLp v 2 π → Measurable s → MemLp s 2 π →
      ∫ ω, conj (∫ x, product (k + m) (fun i => f i (V i ω)) x * v x ∂π) * est π m k (fun i => f i (V i ω)) e s ∂μ = ∫ x, conj (v x) * applyKernel π T s x ∂π := by
  induction k generalizing f V b r with
  | zero =>
    simp only [zero_add]
    exact ⟨_, second_mem h hA hs m, fun v s hv v2 hs' s2 => ((h.bounded m).integral_applyKernel hv v2 hs' s2).symm⟩
  | succ k ih =>
    rw [Nat.add_right_comm]
    obtain ⟨T, hT, eT⟩ := ih h.shift (fun i => hs (i + 1)) fun i hi => d (i + 1) (by omega)
    obtain ⟨d0, p0⟩ := d 0 (by omega)
    obtain ⟨C, hC⟩ := hA.bdd T hT
    have mT := hA.meas T hT
    have b0 := h.bounded_one 0
    have mh (j) : Measurable (applyKernel π T (e 0 j)) := measurable_applyKernel mT (d0.meas j)
    have bh (j x) := norm_applyKernel_le hC (d0.memLp j) x
    have vh (j) {v : X → 𝕜} (hv : Measurable v) (v2 : MemLp v 2 π) : MemLp (fun x => conj (applyKernel π T (e 0 j) x) * v x) 2 π :=
      MemLp.of_le_mul v2 ((measurable_conj (mh j)).mul hv).aestronglyMeasurable (.of_forall fun x => by rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul_of_nonneg_right (bh j x) (norm_nonneg _))
    have e1 (x y) : ∫ z, T x z * projection (e 0) z y ∂π = ∑ j, applyKernel π T (e 0 j) x * conj (e 0 j y) := by
      have := integral_mul_sum (memLp_of_bdd (π := π) (mT.comp (measurable_prodMk_left (x := x))) (hC x)) (fun l => conj (e 0 l y)) d0.memLp
      refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) (this.trans (sum_congr rfl fun l _ => mul_comm _ _))
      simp only [projection, Function.comp, Function.uncurry]; congr 1; exact sum_congr rfl fun l _ => mul_comm _ _
    refine ⟨_, hs 0 _ (hA.comp T hT _ p0), fun v s hv v2 hs' s2 => ?_⟩
    simp only [e1]
    have ds : ∀ i < k, BoundedOrthonormal π (e (i + 1)) := fun i hi => (d (i + 1) (by omega)).1
    have mE (j) := measurable_est (f := fun i => f (i + 1)) (e := fun i => e (i + 1)) (fun i => h.meas _) m k ds (d0.meas j)
    have mc (j) := measurable_coefficient (π := π) (h.meas 0) (d0.meas j) hs'
    let Ψ : Θ × (ℕ → Θ) → 𝕜 := fun q => conj (∫ x, product (k + m) (fun i => f (i + 1) (q.2 i)) x * (f 0 q.1 x * v x) ∂π) * ∑ j, (∫ x, conj (e 0 j x) * (f 0 q.1 x * s x) ∂π) * est π m k (fun i => f (i + 1) (q.2 i)) (fun i => e (i + 1)) (e 0 j)
    have mΨ : Measurable Ψ := (measurable_conj (h.measurable_mean (k + m) hv)).mul (Finset.measurable_sum _ fun j _ => ((mc j).comp measurable_fst).mul ((mE j).comp measurable_snd))
    have eΨ (ω) : conj (∫ x, product (k + m + 1) (fun i => f i (V i ω)) x * v x ∂π) * est π m (k + 1) (fun i => f i (V i ω)) e s = Ψ (V 0 ω, tail V ω) := by rw [mean_product_succ]; rfl
    have iΨ : Integrable (fun ω => Ψ (V 0 ω, tail V ω)) μ := (integrable_mul_conj ((h.bounded (k + m + 1)).memLp_mean hv v2) (h.memLp_est m (k + 1) (fun i hi => (d i hi).1) hs' s2)).congr (.of_forall eΨ)
    simp only [eΨ]
    rw [(h.split mΨ iΨ).1]
    have inner : ∀ᵐ ω ∂μ, ∫ ω', Ψ (V 0 ω, tail V ω') ∂μ = ∑ j, conj (∫ x, f 0 (V 0 ω) x * (conj (applyKernel π T (e 0 j) x) * v x) ∂π) * ∫ x, f 0 (V 0 ω) x * (conj (e 0 j x) * s x) ∂π := by
      filter_upwards [ae_memLp_mul b0 hv v2] with ω gv
      have gm : Measurable fun x => f 0 (V 0 ω) x * v x := ((h.meas 0).comp measurable_prodMk_left).mul hv
      have ij (j) := integrable_mul_conj ((h.shift.bounded (k + m)).memLp_mean gm gv) (h.shift.memLp_est m k ds (d0.meas j) (d0.memLp j))
      have : ∀ ω', Ψ (V 0 ω, tail V ω') = ∑ j, (∫ x, conj (e 0 j x) * (f 0 (V 0 ω) x * s x) ∂π) * (conj (∫ x, product (k + m) (fun i => f (i + 1) (V (i + 1) ω')) x * (f 0 (V 0 ω) x * v x) ∂π) * est π m k (fun i => f (i + 1) (V (i + 1) ω')) (fun i => e (i + 1)) (e 0 j)) := fun ω' => by
        simp only [Ψ, tail, mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [integral_congr_ae (.of_forall this)]
      refine (integral_finsetSum _ fun j _ => (ij j).const_mul _).trans (sum_congr rfl fun j _ => ?_)
      refine (integral_const_mul _ _).trans ?_
      refine (congrArg (_ * ·) (eT _ _ gm gv (d0.meas j) (d0.memLp j))).trans ?_
      rw [mul_comm, ← integral_conj]
      congr 1
      · exact integral_congr_ae (.of_forall fun x => by simp only [map_mul, RCLike.conj_conj]; ring)
      · exact integral_congr_ae (.of_forall fun x => by ring)
    have ie (j) : Integrable (fun ω => conj (∫ x, f 0 (V 0 ω) x * (conj (applyKernel π T (e 0 j) x) * v x) ∂π) * ∫ x, f 0 (V 0 ω) x * (conj (e 0 j x) * s x) ∂π) μ :=
      integrable_mul_conj (b0.memLp_mean ((measurable_conj (mh j)).mul hv) (vh j hv v2)) (b0.memLp_mean ((measurable_conj (d0.meas j)).mul hs') (d0.memLp_mul j s2))
    rw [integral_congr_ae inner, integral_finsetSum _ fun j _ => ie j]
    have k2 (x) : MemLp (fun y => secondMoment μ (fun ω => f 0 (V 0 ω)) x y) 2 π := memLp_of_bdd (b0.measurable_secondMoment.comp measurable_prodMk_left) (b0.norm_secondMoment_le x)
    have rr (x) : conj (v x) * applyKernel π (fun x y => secondMoment μ (fun ω => f 0 (V 0 ω)) x y * ∑ j, applyKernel π T (e 0 j) x * conj (e 0 j y)) s x =
        ∑ j, conj (conj (applyKernel π T (e 0 j) x) * v x) * applyKernel π (secondMoment μ fun ω => f 0 (V 0 ω)) (fun y => conj (e 0 j y) * s y) x := by
      have := integral_mul_sum (k2 x) (fun j => applyKernel π T (e 0 j) x) fun j => d0.memLp_mul j s2
      have e2 : applyKernel π (fun x y => secondMoment μ (fun ω => f 0 (V 0 ω)) x y * ∑ j, applyKernel π T (e 0 j) x * conj (e 0 j y)) s x = ∑ j, applyKernel π T (e 0 j) x * applyKernel π (secondMoment μ fun ω => f 0 (V 0 ω)) (fun y => conj (e 0 j y) * s y) x := by
        refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) this
        simp only [mul_sum, sum_mul]; exact sum_congr rfl fun j _ => by ring
      rw [e2, mul_sum]
      exact sum_congr rfl fun j _ => by simp only [map_mul, RCLike.conj_conj]; ring
    simp only [rr]
    have io (j) : Integrable (fun x => conj (conj (applyKernel π T (e 0 j) x) * v x) * applyKernel π (secondMoment μ fun ω => f 0 (V 0 ω)) (fun y => conj (e 0 j y) * s y) x) π :=
      integrable_mul_conj (vh j hv v2) (memLp_of_bdd (measurable_applyKernel b0.measurable_secondMoment ((measurable_conj (d0.meas j)).mul hs')) fun x => norm_applyKernel_le b0.norm_secondMoment_le (d0.memLp_mul j s2) x)
    rw [integral_finsetSum _ fun j _ => io j]
    exact sum_congr rfl fun j _ => (b0.integral_applyKernel ((measurable_conj (mh j)).mul hv) (vh j hv v2) ((measurable_conj (d0.meas j)).mul hs') (d0.memLp_mul j s2)).symm

private theorem norm_add_sq' (a b : 𝕜) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * RCLike.re (conj a * b) := by
  have := norm_add_sq (𝕜 := 𝕜) a b
  rw [RCLike.inner_apply, mul_comm b] at this
  linarith

private theorem integral_norm_add_sq {α : Type*} [MeasurableSpace α] {ν : Measure α} {P Q : α → 𝕜} (hP : MemLp P 2 ν) (hQ : MemLp Q 2 ν) (z : ∫ a, conj (P a) * Q a ∂ν = 0) :
    ∫ a, ‖P a + Q a‖ ^ 2 ∂ν = ∫ a, ‖P a‖ ^ 2 ∂ν + ∫ a, ‖Q a‖ ^ 2 ∂ν := by
  have i := integrable_mul_conj hP hQ
  have h1 : Integrable (fun a => ‖P a‖ ^ 2 + ‖Q a‖ ^ 2) ν := hP.norm.integrable_sq.add hQ.norm.integrable_sq
  simp only [norm_add_sq']
  rw [integral_add h1 (i.re.const_mul 2), integral_add hP.norm.integrable_sq hQ.norm.integrable_sq, integral_const_mul, integral_re i, z]
  simp

/-- One step for a fixed function `g`: the error of what is dropped and the error of what is kept do not mix. -/
private theorem IndependentFactors.step (h : IndependentFactors μ f V b) (hA : KernelAlgebra π 𝒜) (hs : Compatible μ f V 𝒜) (k : ℕ) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → 𝕜} (d : ∀ i < k, BoundedOrthonormal π (e i) ∧ projection (e i) ∈ 𝒜)
    {n : ℕ} {u : Fin n → X → 𝕜} (du : BoundedOrthonormal π u) (pu : projection u ∈ 𝒜) {B : ℝ}
    (small : ∀ g, Measurable g → MemLp g 2 π → (∀ j, ∫ x, conj (u j x) * g x ∂π = 0) → ∫ ω, ‖∫ x, product k (fun i => f i (V i ω)) x * g x ∂π‖ ^ 2 ∂μ ≤ B * ∫ x, ‖g x‖ ^ 2 ∂π)
    (ih : ∀ g, Measurable g → MemLp g 2 π → ∫ ω, ‖∫ x, product k (fun i => f i (V i ω)) x * g x ∂π - est π 0 k (fun i => f i (V i ω)) e g‖ ^ 2 ∂μ ≤ B * ∫ x, ‖g x‖ ^ 2 ∂π)
    {g : X → 𝕜} (hg : Measurable g) (g2 : MemLp g 2 π) :
    ∫ ω, ‖∫ x, product k (fun i => f i (V i ω)) x * g x ∂π - ∑ j, (∫ x, conj (u j x) * g x ∂π) * est π 0 k (fun i => f i (V i ω)) e (u j)‖ ^ 2 ∂μ ≤ B * ∫ x, ‖g x‖ ^ 2 ∂π := by
  have d' : ∀ i < k, BoundedOrthonormal π (e i) := fun i hi => (d i hi).1
  set c : Fin n → 𝕜 := fun j => ∫ x, conj (u j x) * g x ∂π with hcdef
  set w : X → 𝕜 := fun x => ∑ j, c j * u j x with hw
  set v : X → 𝕜 := fun x => g x - w x with hv
  have mw : Measurable w := measurable_sum c du.meas
  have w2 : MemLp w 2 π := memLp_sum c du.memLp
  have mv : Measurable v := hg.sub mw
  have v2 : MemLp v 2 π := g2.sub w2
  have ov (j) : ∫ x, conj (u j x) * v x ∂π = 0 := by
    have := integral_mul_sub_sum (memLp_conj (du.memLp j)) g2 c du.memLp
    simp only [du.orth, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true] at this
    rw [hv, hw, this, sub_self]
  have vw : ∫ x, conj (v x) * w x ∂π = 0 := by
    have o (j) : ∫ x, conj (v x) * u j x ∂π = 0 := by
      have : ∫ x, conj (v x) * u j x ∂π = conj (∫ x, conj (u j x) * v x ∂π) := by rw [← integral_conj]; congr 1; funext x; simp [mul_comm]
      rw [this, ov, map_zero]
    rw [hw, integral_mul_sum (memLp_conj v2) c du.memLp]; simp [o]
  have norm : ∫ x, ‖g x‖ ^ 2 ∂π = ∫ x, ‖v x‖ ^ 2 ∂π + ∫ x, ‖w x‖ ^ 2 ∂π := by
    rw [← integral_norm_add_sq v2 w2 vw]; exact integral_congr_ae (.of_forall fun x => by simp only [hv, sub_add_cancel])
  have bk := h.bounded k
  let A : Ω → 𝕜 := fun ω => ∫ x, product k (fun i => f i (V i ω)) x * v x ∂π
  let W : Ω → 𝕜 := fun ω => ∫ x, product k (fun i => f i (V i ω)) x * w x ∂π
  let E : Ω → 𝕜 := fun ω => est π 0 k (fun i => f i (V i ω)) e w
  have A2 : MemLp A 2 μ := bk.memLp_mean mv v2
  have W2 : MemLp W 2 μ := bk.memLp_mean mw w2
  have E2 : MemLp E 2 μ := h.memLp_est 0 k d' mw w2
  have z1 : ∫ ω, conj (A ω) * W ω ∂μ = 0 := by
    rw [← bk.integral_applyKernel mv v2 mw w2]
    exact du.cross_sum hA pu (second_mem h hA hs k) v2 ov c
  have z2 : ∫ ω, conj (A ω) * E ω ∂μ = 0 := by
    obtain ⟨T, hT, eT⟩ := h.exists_kernel hA hs 0 k d
    refine (eT v w mv v2 mw w2).trans ?_
    exact du.cross_sum hA pu hT v2 ov c
  have z : ∫ ω, conj (A ω) * (W ω - E ω) ∂μ = 0 := by
    simp only [mul_sub]
    rw [integral_sub (integrable_mul_conj A2 W2) (integrable_mul_conj A2 E2), z1, z2, sub_zero]
  have ae : ∀ᵐ ω ∂μ, ‖∫ x, product k (fun i => f i (V i ω)) x * g x ∂π - ∑ j, c j * est π 0 k (fun i => f i (V i ω)) e (u j)‖ ^ 2 = ‖A ω + (W ω - E ω)‖ ^ 2 := by
    filter_upwards [ae_memLp_mul bk mv v2, ae_memLp_mul bk mw w2, h.ae_memLp (π := π)] with ω h1 h2 h3
    rw [← est_sum 0 k h3 (memLp_product_zero _) d' c du.memLp]
    have : ∫ x, product k (fun i => f i (V i ω)) x * g x ∂π = A ω + W ω := by
      rw [← integral_add (h1.integrable one_le_two) (h2.integrable one_le_two)]
      exact integral_congr_ae (.of_forall fun x => by simp only [hv]; ring)
    rw [this, add_sub_assoc]
  rw [integral_congr_ae ae, integral_norm_add_sq (Q := fun ω => W ω - E ω) A2 (W2.sub E2) z, norm, mul_add]
  exact add_le_add (small v mv v2 ov) (ih w mw w2)

private theorem IndependentFactors.est_error_le (h : IndependentFactors μ f V b) (hA : KernelAlgebra π 𝒜) (hs : Compatible μ f V 𝒜) {c : ℝ} (c0 : 0 ≤ c) (k : ℕ) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → 𝕜} (d : ∀ i < k, BoundedOrthonormal π (e i) ∧ projection (e i) ∈ 𝒜)
    (small : ∀ i < k, ∀ g, Measurable g → MemLp g 2 π → (∀ j, ∫ x, conj (e i j x) * g x ∂π = 0) →
      ∫ ω, ‖∫ x, (∏ j ∈ range (k - (i + 1)), f (i + 1 + j) (V (i + 1 + j) ω) x) * g x ∂π‖ ^ 2 ∂μ ≤ c * (∏ j ∈ range (k - (i + 1)), b (i + 1 + j)) * ∫ x, ‖g x‖ ^ 2 ∂π)
    {s : X → 𝕜} (ms : Measurable s) (s2 : MemLp s 2 π) :
    ∫ ω, ‖∫ x, product k (fun i => f i (V i ω)) x * s x ∂π - est π 0 k (fun i => f i (V i ω)) e s‖ ^ 2 ∂μ ≤ c * (∏ i ∈ range k, b i) * ∫ x, ‖s x‖ ^ 2 ∂π := by
  induction k generalizing f V b r s with
  | zero => simp only [product, est, range_zero, prod_empty, one_mul, sub_self]; simp; exact mul_nonneg c0 (integral_nonneg fun _ => sq_nonneg _)
  | succ k ih =>
    obtain ⟨d0, p0⟩ := d 0 (by omega)
    have ds : ∀ i < k, BoundedOrthonormal π (e (i + 1)) ∧ projection (e (i + 1)) ∈ 𝒜 := fun i hi => d (i + 1) (by omega)
    have b0 := h.bounded_one 0
    obtain ⟨x0⟩ : Nonempty X := nonempty_of_isProbabilityMeasure π
    have B0 : 0 ≤ c * ∏ i ∈ range k, b (i + 1) := mul_nonneg c0 (prod_nonneg fun i _ => h.nonneg x0 _)
    have mE (j) := measurable_est (f := fun i => f (i + 1)) (e := fun i => e (i + 1)) (fun i => h.meas _) 0 k (fun i hi => (ds i hi).1) (d0.meas j)
    have mc (j) := measurable_coefficient (π := π) (h.meas 0) (d0.meas j) ms
    let Ψ : Θ × (ℕ → Θ) → ℝ := fun q => ‖(∫ x, product k (fun i => f (i + 1) (q.2 i)) x * (f 0 q.1 x * s x) ∂π) - ∑ j, (∫ x, conj (e 0 j x) * (f 0 q.1 x * s x) ∂π) * est π 0 k (fun i => f (i + 1) (q.2 i)) (fun i => e (i + 1)) (e 0 j)‖ ^ 2
    have mΨ : Measurable Ψ := ((h.measurable_mean k ms).sub (Finset.measurable_sum _ fun j _ => ((mc j).comp measurable_fst).mul ((mE j).comp measurable_snd))).norm.pow_const 2
    have eΨ (ω) : ‖∫ x, product (k + 1) (fun i => f i (V i ω)) x * s x ∂π - est π 0 (k + 1) (fun i => f i (V i ω)) e s‖ ^ 2 = Ψ (V 0 ω, tail V ω) := by rw [mean_product_succ]; rfl
    have iΨ : Integrable (fun ω => Ψ (V 0 ω, tail V ω)) μ := (((h.bounded (k + 1)).memLp_mean ms s2).sub (h.memLp_est 0 (k + 1) (fun i hi => (d i hi).1) ms s2)).norm.integrable_sq.congr (.of_forall eΨ)
    obtain ⟨sp, isp⟩ := h.split mΨ iΨ
    rw [integral_congr_ae (.of_forall eΨ), sp]
    have q1 := (memLp_weighted b0 ms s2).norm.integrable_sq.integral_prod_left
    refine (integral_mono_ae isp (q1.const_mul (c * ∏ i ∈ range k, b (i + 1))) ?_).trans ?_
    · filter_upwards [ae_memLp_mul b0 ms s2] with ω gv
      have gm : Measurable fun x => f 0 (V 0 ω) x * s x := ((h.meas 0).comp measurable_prodMk_left).mul ms
      refine h.shift.step hA (fun i => hs (i + 1)) k ds d0 p0 (fun g hg g2 o => ?_) (fun g hg g2 => ?_) gm gv
      · have := small 0 (by omega) g hg g2 o
        simp only [zero_add, Nat.add_sub_cancel, add_comm 1] at this
        exact this
      · refine ih h.shift (fun i => hs (i + 1)) ds (fun i hi g hg g2 o => ?_) hg g2
        have := small (i + 1) (by omega) g hg g2 o
        rw [show k + 1 - (i + 1 + 1) = k - (i + 1) by omega] at this
        simpa only [show ∀ j, i + 1 + 1 + j = i + 1 + j + 1 by intro j; omega] using this
    · rw [integral_const_mul]
      have := mul_le_mul_of_nonneg_left (integral_sq_weighted_le b0 ms s2) B0
      refine this.trans (le_of_eq ?_)
      rw [prod_range_succ']; ring

/-- **If the kernels commute, all steps share one budget.** Take for each step finitely many bounded orthonormal functions whose projection belongs to the algebra, and suppose that what is orthogonal to them weighs at most a share `c` in the steps that remain. Then the mean squared error of the
estimate is at most the share `c` of the scale, for any number of steps. -/
public theorem mean_error_le_of_algebra (h : IndependentFactors μ f V b) (hA : KernelAlgebra π 𝒜) (hs : Compatible μ f V 𝒜) {c : ℝ} (c0 : 0 ≤ c) (k : ℕ) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → 𝕜} (d : ∀ i < k, BoundedOrthonormal π (e i) ∧ projection (e i) ∈ 𝒜)
    (small : ∀ i < k, ∀ g, Measurable g → MemLp g 2 π → (∀ j, ∫ x, conj (e i j x) * g x ∂π = 0) →
      ∫ ω, ‖∫ x, (∏ j ∈ range (k - (i + 1)), f (i + 1 + j) (V (i + 1 + j) ω) x) * g x ∂π‖ ^ 2 ∂μ ≤ c * (∏ j ∈ range (k - (i + 1)), b (i + 1 + j)) * ∫ x, ‖g x‖ ^ 2 ∂π)
    {v : X → 𝕜} (hv : Measurable v) (v2 : MemLp v 2 π) :
    ∫ ω, ‖∫ x, (∏ i ∈ range k, f i (V i ω) x) * v x ∂π - ∫ x, projectedState π (fun i => f i (V i ω)) e v k x ∂π‖ ^ 2 ∂μ ≤ c * (∏ i ∈ range k, b i) * ∫ x, ‖v x‖ ^ 2 ∂π := by
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (h.est_error_le hA hs c0 k d small hv v2)
  filter_upwards [h.ae_memLp (π := π)] with ω hω
  have := integral_state 0 k hω (memLp_product_zero _) (fun i hi => (d i hi).1) v
  simp only [product, range_zero, prod_empty, one_mul] at this
  rw [this]; rfl

/-! ### The errors of the steps -/

/-- The estimate with a projection after each of the first `i` factors only, and no change after that. For `i = 0` it is the exact answer, and for `i = k` the estimate. -/
@[expose] public noncomputable def partialEstimate (π : Measure X) (F : ℕ → X → 𝕜) {r : ℕ → ℕ} (e : ∀ i, Fin (r i) → X → 𝕜) (v : X → 𝕜) (k i : ℕ) : 𝕜 :=
  ∫ x, (∏ j ∈ range (k - i), F (i + j) x) * projectedState π F e v i x ∂π

/-- The error that the projection after factor `i` makes, if nothing is dropped after it. -/
@[expose] public noncomputable def stepError (π : Measure X) (F : ℕ → X → 𝕜) {r : ℕ → ℕ} (e : ∀ i, Fin (r i) → X → 𝕜) (v : X → 𝕜) (k i : ℕ) : 𝕜 :=
  partialEstimate π F e v k (i + 1) - partialEstimate π F e v k i

public theorem partialEstimate_zero (F : ℕ → X → 𝕜) {r : ℕ → ℕ} (e : ∀ i, Fin (r i) → X → 𝕜) (v : X → 𝕜) (k : ℕ) : partialEstimate π F e v k 0 = ∫ x, (∏ j ∈ range k, F j x) * v x ∂π := by
  simp only [partialEstimate, Nat.sub_zero, zero_add]; rfl

public theorem partialEstimate_self (F : ℕ → X → 𝕜) {r : ℕ → ℕ} (e : ∀ i, Fin (r i) → X → 𝕜) (v : X → 𝕜) (k : ℕ) : partialEstimate π F e v k k = ∫ x, projectedState π F e v k x ∂π := by
  simp only [partialEstimate, Nat.sub_self, range_zero, prod_empty, one_mul]

/-- Changes on null sets do not change the errors of the steps. -/
public theorem stepError_congr {F F' : ℕ → X → 𝕜} {r : ℕ → ℕ} {e e' : ∀ i, Fin (r i) → X → 𝕜} {v v' : X → 𝕜} (k i : ℕ) (hF : ∀ i, F i =ᵐ[π] F' i) (he : ∀ i j, e i j =ᵐ[π] e' i j) (hv : v =ᵐ[π] v') : stepError π F e v k i = stepError π F' e' v' k i := by
  have p (i) : partialEstimate π F e v k i = partialEstimate π F' e' v' k i := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 hF, projectedState_congr (π := π) i (fun j _ => hF j) (fun j _ => he j) hv] with x h1 h2
    rw [h2, prod_congr rfl fun j _ => h1 (i + j)]
  rw [stepError, stepError, p, p]

/-- One step error, read from the last factor. -/
private noncomputable def gap (π : Measure X) (k i : ℕ) (F : ℕ → X → 𝕜) {r : ℕ → ℕ} (e : ∀ i, Fin (r i) → X → 𝕜) (s : X → 𝕜) : 𝕜 := est π (k - (i + 1)) (i + 1) F e s - est π (k - i) i F e s

private theorem IndependentFactors.ae_product (h : IndependentFactors μ f V b) : ∀ᵐ ω ∂μ, ∀ k m, MemLp (product m fun i => f (k + i) (V (k + i) ω)) 2 π :=
  ae_all_iff.2 fun k => ae_all_iff.2 fun m => by
    filter_upwards [ae_memLp_mul ((h.drop k).bounded m) measurable_const (memLp_const (μ := π) (1 : 𝕜))] with ω hω
    simpa only [mul_one] using hω

private theorem gap_succ {k i : ℕ} {F : ℕ → X → 𝕜} (hF : ∀ i, MemLp (F (i + 1)) 2 π) (hP : ∀ k m, MemLp (product m fun i => F (k + i + 1)) 2 π) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → 𝕜} (d : ∀ j < k + 1, BoundedOrthonormal π (e j)) (hi : i < k) (s : X → 𝕜) :
    gap π (k + 1) (i + 1) F e s = gap π k i (fun i => F (i + 1)) (fun i => e (i + 1)) (projectOn π (e 0) fun x => F 0 x * s x) := by
  have g2 (l) := (d 0 (by omega)).memLp l
  have q (m n : ℕ) (hn : n ≤ k) : est π m (n + 1) F e s = est π m n (fun i => F (i + 1)) (fun i => e (i + 1)) (projectOn π (e 0) fun x => F 0 x * s x) :=
    (est_sum m n (F := fun i => F (i + 1)) hF (hP n m) (fun j hj => d (j + 1) (by omega)) _ g2).symm
  rw [gap, gap, q _ _ (by omega), q _ _ (by omega), show k + 1 - (i + 1 + 1) = k - (i + 1) by omega, show k + 1 - (i + 1) = k - i by omega]

private theorem gap_zero {k : ℕ} {F : ℕ → X → 𝕜} (p : MemLp (product k fun i => F (i + 1)) 2 π) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → 𝕜} (d : BoundedOrthonormal π (e 0)) {s : X → 𝕜} (g2 : MemLp (fun x => F 0 x * s x) 2 π) :
    gap π (k + 1) 0 F e s = -∫ x, product k (fun i => F (i + 1)) x * (F 0 x * s x - projectOn π (e 0) (fun x => F 0 x * s x) x) ∂π := by
  have := integral_mul_sub_sum p g2 (fun j => ∫ y, conj (e 0 j y) * (F 0 y * s y) ∂π) d.memLp
  simp only [projectOn]
  rw [this, neg_sub, gap]
  simp only [zero_add, Nat.add_sub_cancel, Nat.sub_zero, est, mean_product_succ]

private theorem IndependentFactors.memLp_gap (h : IndependentFactors μ f V b) (k i : ℕ) (hi : i < k) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → 𝕜} (d : ∀ i < k, BoundedOrthonormal π (e i)) {s : X → 𝕜} (hs : Measurable s) (s2 : MemLp s 2 π) :
    MemLp (fun ω => gap π k i (fun i => f i (V i ω)) e s) 2 μ :=
  (h.memLp_est _ (i + 1) (fun j hj => d j (by omega)) hs s2).sub (h.memLp_est _ i (fun j hj => d j (by omega)) hs s2)

private theorem memLp_projectOn {r : ℕ} {e : Fin r → X → 𝕜} (d : BoundedOrthonormal π e) (g : X → 𝕜) : Measurable (projectOn π e g) ∧ MemLp (projectOn π e g) 2 π := ⟨measurable_sum _ d.meas, memLp_sum _ d.memLp⟩

/-- What is dropped at the first step does not correlate with any error made later. -/
private theorem IndependentFactors.gap_first (h : IndependentFactors μ f V b) (hA : KernelAlgebra π 𝒜) (hs : Compatible μ f V 𝒜) (k m i : ℕ) (hk : m + i = k) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → 𝕜} (d : ∀ j < i, BoundedOrthonormal π (e j) ∧ projection (e j) ∈ 𝒜)
    {n : ℕ} {u : Fin n → X → 𝕜} (du : BoundedOrthonormal π u) (pu : projection u ∈ 𝒜) {g : X → 𝕜} (mg : Measurable g) (g2 : MemLp g 2 π) :
    ∫ ω, conj (∫ x, product k (fun i => f i (V i ω)) x * (g x - projectOn π u g x) ∂π) * est π m i (fun i => f i (V i ω)) e (projectOn π u g) ∂μ = 0 := by
  obtain ⟨T, hT, eT⟩ := h.exists_kernel hA hs m i d
  obtain ⟨mp, p2⟩ := memLp_projectOn du g
  rw [show i + m = k by omega] at eT
  refine (eT _ _ (mg.sub mp) (g2.sub p2) mp p2).trans (du.cross_sum hA pu hT (g2.sub p2) (fun j => ?_) _)
  have := integral_mul_sub_sum (memLp_conj (du.memLp j)) g2 (fun l => ∫ y, conj (u l y) * g y ∂π) du.memLp
  simp only [du.orth, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true] at this
  refine Eq.trans ?_ (this.trans (sub_self _)); rfl

/-- A sequence with a new first element. -/
private def before (a : Θ) (w : ℕ → Θ) : ℕ → Θ
  | 0 => a
  | n + 1 => w n

/-- It is enough to look at one value of the first factor at a time. -/
private theorem IndependentFactors.gap_split (h : IndependentFactors μ f V b) {k i j : ℕ} (hi : i < k) (hj : j < k) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → 𝕜} (d : ∀ i < k, BoundedOrthonormal π (e i)) {s : X → 𝕜} (ms : Measurable s) (s2 : MemLp s 2 π)
    (z : ∀ᵐ ω ∂μ, ∫ ω', conj (gap π k i (fun n => f n (before (V 0 ω) (tail V ω') n)) e s) * gap π k j (fun n => f n (before (V 0 ω) (tail V ω') n)) e s ∂μ = 0) :
    ∫ ω, conj (gap π k i (fun i => f i (V i ω)) e s) * gap π k j (fun i => f i (V i ω)) e s ∂μ = 0 := by
  have mW : Measurable fun q : Θ × (ℕ → Θ) => before q.1 q.2 := measurable_pi_lambda _ fun n => by
    cases n
    exacts [measurable_fst, (measurable_pi_apply _).comp measurable_snd]
  have eW (ω) : (fun n => f n (before (V 0 ω) (tail V ω) n)) = fun n => f n (V n ω) := by funext n; cases n <;> rfl
  have mG (l) (hl : l < k) : Measurable fun w : ℕ → Θ => gap π k l (fun n => f n (w n)) e s :=
    (measurable_est h.meas _ (l + 1) (fun j hj => d j (by omega)) ms).sub (measurable_est h.meas _ l (fun j hj => d j (by omega)) ms)
  let Ψ : Θ × (ℕ → Θ) → 𝕜 := fun q => conj (gap π k i (fun n => f n (before q.1 q.2 n)) e s) * gap π k j (fun n => f n (before q.1 q.2 n)) e s
  have mΨ : Measurable Ψ := (measurable_conj ((mG i hi).comp mW)).mul ((mG j hj).comp mW)
  have eΨ (ω) : conj (gap π k i (fun i => f i (V i ω)) e s) * gap π k j (fun i => f i (V i ω)) e s = Ψ (V 0 ω, tail V ω) := by simp only [Ψ, eW]
  have iΨ : Integrable (fun ω => Ψ (V 0 ω, tail V ω)) μ := (integrable_mul_conj (h.memLp_gap k i hi d ms s2) (h.memLp_gap k j hj d ms s2)).congr (.of_forall eΨ)
  simp only [eΨ]
  rw [(h.split mΨ iΨ).1]
  exact (integral_congr_ae z).trans (integral_zero _ _)

private theorem IndependentFactors.gap_uncorrelated (h : IndependentFactors μ f V b) (hA : KernelAlgebra π 𝒜) (hs : Compatible μ f V 𝒜) {k i j : ℕ} (hij : i < j) (hj : j < k) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → 𝕜} (d : ∀ i < k, BoundedOrthonormal π (e i) ∧ projection (e i) ∈ 𝒜)
    {s : X → 𝕜} (ms : Measurable s) (s2 : MemLp s 2 π) : ∫ ω, conj (gap π k i (fun i => f i (V i ω)) e s) * gap π k j (fun i => f i (V i ω)) e s ∂μ = 0 := by
  induction i generalizing f V b k j r s with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨d0, p0⟩ := d 0 (by omega)
    have ds : ∀ i < k, BoundedOrthonormal π (e (i + 1)) ∧ projection (e (i + 1)) ∈ 𝒜 := fun i hi => d (i + 1) (by omega)
    refine h.gap_split (by omega) hj (fun i hi => (d i hi).1) ms s2 ?_
    filter_upwards [ae_memLp_mul (h.bounded_one 0) ms s2] with ω gv
    have gm : Measurable fun x => f 0 (V 0 ω) x * s x := ((h.meas 0).comp measurable_prodMk_left).mul ms
    obtain ⟨mp, p2⟩ := memLp_projectOn d0 fun x => f 0 (V 0 ω) x * s x
    have a1 := h.shift.gap_first hA (fun i => hs (i + 1)) k (k - (j + 1)) (j + 1) (by omega) (fun l hl => ds l (by omega)) d0 p0 gm gv
    have a2 := h.shift.gap_first hA (fun i => hs (i + 1)) k (k - j) j (by omega) (fun l hl => ds l (by omega)) d0 p0 gm gv
    have A2 := (h.shift.bounded k).memLp_mean (gm.sub mp) (gv.sub p2)
    have i1 := integrable_mul_conj A2 (h.shift.memLp_est (k - (j + 1)) (j + 1) (fun l hl => (ds l (by omega)).1) mp p2)
    have i2 := integrable_mul_conj A2 (h.shift.memLp_est (k - j) j (fun l hl => (ds l (by omega)).1) mp p2)
    have z := (integral_sub i2 i1).trans ((congrArg₂ (· - ·) a2 a1).trans (sub_zero _))
    refine Eq.trans (integral_congr_ae ?_) z
    filter_upwards [h.shift.ae_memLp (π := π), h.shift.ae_product (π := π)] with ω' h3 h4
    have g0 := gap_zero (k := k) (F := fun n => f n (before (V 0 ω) (tail V ω') n)) (e := e) (s := s) (by have := h4 0 k; simp only [zero_add] at this; exact this) d0 gv
    have g1 := gap_succ (k := k) (i := j) (F := fun n => f n (before (V 0 ω) (tail V ω') n)) (e := e) h3 h4 (fun l hl => (d l hl).1) (by omega) s
    rw [g0, g1, map_neg, neg_mul, ← mul_neg, gap, neg_sub, mul_sub]; rfl
  | succ i ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨d0, p0⟩ := d 0 (by omega)
    have ds : ∀ i < k, BoundedOrthonormal π (e (i + 1)) ∧ projection (e (i + 1)) ∈ 𝒜 := fun i hi => d (i + 1) (by omega)
    refine h.gap_split (by omega) hj (fun i hi => (d i hi).1) ms s2 (.of_forall fun ω => ?_)
    obtain ⟨mp, p2⟩ := memLp_projectOn d0 fun x => f 0 (V 0 ω) x * s x
    refine Eq.trans (integral_congr_ae ?_) (ih h.shift (fun i => hs (i + 1)) (k := k) (j := j) (by omega) (by omega) ds mp p2)
    filter_upwards [h.shift.ae_memLp (π := π), h.shift.ae_product (π := π)] with ω' h3 h4
    have g0 := gap_succ (k := k) (i := i) (F := fun n => f n (before (V 0 ω) (tail V ω') n)) (e := e) h3 h4 (fun l hl => (d l hl).1) (by omega) s
    have g1 := gap_succ (k := k) (i := j) (F := fun n => f n (before (V 0 ω) (tail V ω') n)) (e := e) h3 h4 (fun l hl => (d l hl).1) (by omega) s
    rw [g0, g1]; rfl

private theorem stepError_eq {k i : ℕ} (hi : i < k) {F : ℕ → X → 𝕜} (hF : ∀ i, MemLp (F i) 2 π) (hP : ∀ k m, MemLp (product m fun i => F (k + i)) 2 π) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → 𝕜} (d : ∀ i < k, BoundedOrthonormal π (e i)) (v : X → 𝕜) :
    stepError π F e v k i = gap π k i F e v := by
  have a := integral_state (k - (i + 1)) (i + 1) hF (hP _ _) (fun j hj => d j (by omega)) v
  have b := integral_state (k - i) i hF (hP _ _) (fun j hj => d j (by omega)) v
  rw [gap, ← a, ← b]; rfl

/-- **The errors of the steps are uncorrelated,** if the kernels commute. -/
public theorem stepError_uncorrelated (h : IndependentFactors μ f V b) (hA : KernelAlgebra π 𝒜) (hs : Compatible μ f V 𝒜) {k i j : ℕ} (hi : i < k) (hj : j < k) (hij : i ≠ j) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → 𝕜} (d : ∀ i < k, BoundedOrthonormal π (e i) ∧ projection (e i) ∈ 𝒜)
    {v : X → 𝕜} (hv : Measurable v) (v2 : MemLp v 2 π) : ∫ ω, conj (stepError π (fun i => f i (V i ω)) e v k i) * stepError π (fun i => f i (V i ω)) e v k j ∂μ = 0 := by
  have q : ∫ ω, conj (stepError π (fun i => f i (V i ω)) e v k i) * stepError π (fun i => f i (V i ω)) e v k j ∂μ = ∫ ω, conj (gap π k i (fun i => f i (V i ω)) e v) * gap π k j (fun i => f i (V i ω)) e v ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h.ae_memLp (π := π), h.ae_product (π := π)] with ω h1 h2
    rw [stepError_eq hi h1 h2 (fun l hl => (d l hl).1), stepError_eq hj h1 h2 (fun l hl => (d l hl).1)]
  rw [q]
  rcases lt_or_gt_of_ne hij with c | c
  · exact h.gap_uncorrelated hA hs c hj d hv v2
  · have := congrArg conj (h.gap_uncorrelated hA hs c hi d hv v2)
    rw [map_zero, ← integral_conj] at this
    rw [← this]; exact integral_congr_ae (.of_forall fun ω => by simp [mul_comm])

/-- **The mean squared error is the sum of the errors of the steps,** if the kernels commute. This is an equality, for each choice of the directions and any number of steps. -/
public theorem mean_error_eq_sum (h : IndependentFactors μ f V b) (hA : KernelAlgebra π 𝒜) (hs : Compatible μ f V 𝒜) (k : ℕ) {r : ℕ → ℕ} {e : ∀ i, Fin (r i) → X → 𝕜} (d : ∀ i < k, BoundedOrthonormal π (e i) ∧ projection (e i) ∈ 𝒜)
    {v : X → 𝕜} (hv : Measurable v) (v2 : MemLp v 2 π) :
    ∫ ω, ‖∫ x, (∏ i ∈ range k, f i (V i ω) x) * v x ∂π - ∫ x, projectedState π (fun i => f i (V i ω)) e v k x ∂π‖ ^ 2 ∂μ = ∑ i ∈ range k, ∫ ω, ‖stepError π (fun i => f i (V i ω)) e v k i‖ ^ 2 ∂μ := by
  have L2 (i) (hi : i < k) : MemLp (fun ω => stepError π (fun i => f i (V i ω)) e v k i) 2 μ := by
    refine (h.memLp_gap k i hi (fun l hl => (d l hl).1) hv v2).ae_eq ?_
    filter_upwards [h.ae_memLp (π := π), h.ae_product (π := π)] with ω h1 h2 using (stepError_eq hi h1 h2 (fun l hl => (d l hl).1) v).symm
  have sum (n) (hn : n ≤ k) : ∫ ω, ‖∑ i ∈ range n, stepError π (fun i => f i (V i ω)) e v k i‖ ^ 2 ∂μ = ∑ i ∈ range n, ∫ ω, ‖stepError π (fun i => f i (V i ω)) e v k i‖ ^ 2 ∂μ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have S2 : MemLp (fun ω => ∑ i ∈ range n, stepError π (fun i => f i (V i ω)) e v k i) 2 μ := memLp_finsetSum _ fun i hi => L2 i (by have := mem_range.1 hi; omega)
      simp only [sum_range_succ]
      rw [integral_norm_add_sq S2 (L2 n (by omega)), ih (by omega)]
      simp only [map_sum, sum_mul]
      rw [integral_finsetSum _ fun i hi => integrable_mul_conj (L2 i (by have := mem_range.1 hi; omega)) (L2 n (by omega))]
      exact sum_eq_zero fun i hi => stepError_uncorrelated h hA hs (by have := mem_range.1 hi; omega) (by omega) (mem_range.1 hi).ne d hv v2
  rw [← sum k le_rfl]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [stepError, sum_range_sub, partialEstimate_zero, partialEstimate_self]
  rw [norm_sub_rev]

end

end AISafetyAtlas.Learning.CommutingKernels

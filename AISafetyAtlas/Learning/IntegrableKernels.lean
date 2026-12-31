module

public import AISafetyAtlas.Learning.MultiplicityFree

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-!
# Integral operators of kernels whose rows and columns are integrable

A kernel `κ` whose rows and columns have integrals of `‖κ‖` at most `A` acts on square integrable functions with norm at most `A`, by
Schur's test. This covers unbounded kernels, such as an integrable function of the angle on a sphere.

* `integralOperator`, `integralOperator_apply`, `norm_integralOperator_le` -- the operator, what it does, and Schur's bound.
* `integralOperator_sub` -- the operator of a difference of kernels is the difference of the operators.
* `integralOperator_eq_kernelOperator` -- for a bounded kernel it is `CommutingKernels.kernelOperator`.
* `integralOperator_moves` -- a kernel that measure preserving maps keep gives an operator that commutes with them.
* `lintegral_row_eq`, `lintegral_column_eq` -- **if the maps move any point to any other**, every row and every column of a kept kernel
  has the integral of the whole kernel. So an integrable kept kernel passes Schur's test.

## Provenance

Schur's test is classical (I. Schur, 1911).
-/

namespace AISafetyAtlas.Learning.IntegrableKernels

open MeasureTheory CommutingKernels MultiplicityFree
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [MeasurableSpace X] {π : Measure X}

/-- Cauchy–Schwarz with the weight `‖κ x ·‖`. -/
private theorem lintegral_sq_le {κ : X → X → 𝕜} (hm : Measurable (Function.uncurry κ)) {g : X → 𝕜} (hg : Measurable g) (x : X) :
    (∫⁻ y, ‖κ x y‖ₑ * ‖g y‖ₑ ∂π) ^ 2 ≤ (∫⁻ y, ‖κ x y‖ₑ ∂π) * ∫⁻ y, ‖κ x y‖ₑ * ‖g y‖ₑ ^ 2 ∂π := by
  have hk : Measurable fun y => ‖κ x y‖ₑ := (hm.comp measurable_prodMk_left).enorm
  have e : ∀ y, ‖κ x y‖ₑ * ‖g y‖ₑ = ‖κ x y‖ₑ ^ (1 / 2 : ℝ) * (‖κ x y‖ₑ * ‖g y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := fun y => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show ‖κ x y‖ₑ * (‖κ x y‖ₑ * ‖g y‖ₑ ^ 2) = (‖κ x y‖ₑ * ‖g y‖ₑ) ^ (2 : ℝ) by rw [ENNReal.rpow_two]; ring, ← ENNReal.rpow_mul]
    norm_num
  simp_rw [e]
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := π) hk.aemeasurable (hk.mul (hg.enorm.pow_const 2)).aemeasurable
    (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  calc _ ≤ ((∫⁻ y, ‖κ x y‖ₑ ∂π) ^ (1 / 2 : ℝ) * (∫⁻ y, ‖κ x y‖ₑ * ‖g y‖ₑ ^ 2 ∂π) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num

variable [IsProbabilityMeasure π]

private theorem measurable_weighted {κ : X → X → 𝕜} (hm : Measurable (Function.uncurry κ)) {g : X → 𝕜} (hg : Measurable g) :
    Measurable fun q : X × X => ‖κ q.1 q.2‖ₑ * ‖g q.2‖ₑ ^ 2 := hm.enorm.mul ((hg.comp measurable_snd).enorm.pow_const 2)

/-- The weighted squares, integrated over both points. -/
private theorem lintegral_weighted_le {κ : X → X → 𝕜} (hm : Measurable (Function.uncurry κ)) {A : ℝ≥0} (hcol : ∀ y, ∫⁻ x, ‖κ x y‖ₑ ∂π ≤ A)
    {g : X → 𝕜} (hg : Measurable g) : ∫⁻ x, ∫⁻ y, ‖κ x y‖ₑ * ‖g y‖ₑ ^ 2 ∂π ∂π ≤ A * ∫⁻ y, ‖g y‖ₑ ^ 2 ∂π := by
  rw [lintegral_lintegral_swap (measurable_weighted hm hg).aemeasurable, ← lintegral_const_mul _ (hg.enorm.pow_const 2)]
  refine lintegral_mono fun y => ?_
  rw [lintegral_mul_const (‖g y‖ₑ ^ 2) (f := fun x => ‖κ x y‖ₑ) (hm.comp measurable_prodMk_right).enorm]
  exact mul_le_mul_left (hcol y) _

private theorem lintegral_enorm_applyKernel_le {κ : X → X → 𝕜} (hm : Measurable (Function.uncurry κ)) {A : ℝ≥0} (hrow : ∀ x, ∫⁻ y, ‖κ x y‖ₑ ∂π ≤ A)
    (hcol : ∀ y, ∫⁻ x, ‖κ x y‖ₑ ∂π ≤ A) {g : X → 𝕜} (hg : Measurable g) :
    ∫⁻ x, ‖applyKernel π κ g x‖ₑ ^ 2 ∂π ≤ (A : ℝ≥0∞) ^ 2 * ∫⁻ y, ‖g y‖ₑ ^ 2 ∂π := by
  calc _ ≤ ∫⁻ x, A * ∫⁻ y, ‖κ x y‖ₑ * ‖g y‖ₑ ^ 2 ∂π ∂π := lintegral_mono fun x => by
        have a : ‖applyKernel π κ g x‖ₑ ≤ ∫⁻ y, ‖κ x y‖ₑ * ‖g y‖ₑ ∂π := by
          refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
          simp_rw [enorm_mul]
        exact (pow_le_pow_left₀ (by positivity) a 2).trans ((lintegral_sq_le hm hg x).trans (mul_le_mul_left (hrow x) _))
    _ = A * ∫⁻ x, ∫⁻ y, ‖κ x y‖ₑ * ‖g y‖ₑ ^ 2 ∂π ∂π := lintegral_const_mul _ (measurable_weighted hm hg).lintegral_prod_right'
    _ ≤ A * (A * ∫⁻ y, ‖g y‖ₑ ^ 2 ∂π) := mul_le_mul_right (lintegral_weighted_le hm hcol hg) _
    _ = _ := by rw [← mul_assoc, sq]

private theorem eLpNorm_two (f : X → 𝕜) : eLpNorm f 2 π = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂π) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp

private theorem eLpNorm_applyKernel_le {κ : X → X → 𝕜} (hm : Measurable (Function.uncurry κ)) {A : ℝ≥0} (hrow : ∀ x, ∫⁻ y, ‖κ x y‖ₑ ∂π ≤ A)
    (hcol : ∀ y, ∫⁻ x, ‖κ x y‖ₑ ∂π ≤ A) {g : X → 𝕜} (hg : Measurable g) : eLpNorm (applyKernel π κ g) 2 π ≤ A * eLpNorm g 2 π := by
  rw [eLpNorm_two, eLpNorm_two]
  calc _ ≤ ((A : ℝ≥0∞) ^ 2 * ∫⁻ y, ‖g y‖ₑ ^ 2 ∂π) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow (lintegral_enorm_applyKernel_le hm hrow hcol hg) (by norm_num)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

private theorem memLp_applyKernel {κ : X → X → 𝕜} (hm : Measurable (Function.uncurry κ)) {A : ℝ≥0} (hrow : ∀ x, ∫⁻ y, ‖κ x y‖ₑ ∂π ≤ A)
    (hcol : ∀ y, ∫⁻ x, ‖κ x y‖ₑ ∂π ≤ A) (g : Lp 𝕜 2 π) : MemLp (applyKernel π κ g) 2 π :=
  ⟨(measurable_applyKernel hm (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable,
    (eLpNorm_applyKernel_le hm hrow hcol (Lp.stronglyMeasurable g).measurable).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top g))⟩

/-- For almost every point, the kernel times a square integrable function is integrable. -/
private theorem ae_integrable {κ : X → X → 𝕜} (hm : Measurable (Function.uncurry κ)) {A : ℝ≥0} (hrow : ∀ x, ∫⁻ y, ‖κ x y‖ₑ ∂π ≤ A)
    (hcol : ∀ y, ∫⁻ x, ‖κ x y‖ₑ ∂π ≤ A) (g : Lp 𝕜 2 π) : ∀ᵐ x ∂π, Integrable (fun y => κ x y * g y) π := by
  have hg : Measurable (g : X → 𝕜) := (Lp.stronglyMeasurable g).measurable
  have fin : ∫⁻ y, ‖g y‖ₑ ^ 2 ∂π < ∞ := by
    have h := Lp.eLpNorm_lt_top g
    rw [eLpNorm_two] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h
  have tot := (lintegral_weighted_le hm hcol hg).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top fin)
  filter_upwards [ae_lt_top (measurable_weighted hm hg).lintegral_prod_right' tot.ne] with x hx
  refine ⟨((hm.comp measurable_prodMk_left).mul hg).aestronglyMeasurable, ?_⟩
  change ∫⁻ y, ‖κ x y * g y‖ₑ ∂π < ∞
  simp_rw [enorm_mul]
  have s := (lintegral_sq_le (π := π) hm hg x).trans_lt (ENNReal.mul_lt_top ((hrow x).trans_lt ENNReal.coe_lt_top) hx)
  by_contra h
  rw [not_lt, top_le_iff] at h
  rw [h] at s
  simp at s

/-- **The integral operator of a kernel whose rows and columns are integrable** (Schur's test). -/
public noncomputable def integralOperator {κ : X → X → 𝕜} (hm : Measurable (Function.uncurry κ)) (A : ℝ≥0) (hrow : ∀ x, ∫⁻ y, ‖κ x y‖ₑ ∂π ≤ A)
    (hcol : ∀ y, ∫⁻ x, ‖κ x y‖ₑ ∂π ≤ A) : Lp 𝕜 2 π →L[𝕜] Lp 𝕜 2 π := by
  refine LinearMap.mkContinuous ⟨⟨fun g => (memLp_applyKernel hm hrow hcol g).toLp, fun g g' => ?_⟩, fun c g => ?_⟩ A fun g => ?_
  · rw [← MemLp.toLp_add]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 ?_
    filter_upwards [ae_integrable hm hrow hcol g, ae_integrable hm hrow hcol g'] with x h1 h2
    simp only [applyKernel, Pi.add_apply]
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add g g'] with y hy
    rw [hy, Pi.add_apply]; ring
  · change (memLp_applyKernel hm hrow hcol (c • g)).toLp = c • (memLp_applyKernel hm hrow hcol g).toLp
    rw [← MemLp.toLp_const_smul]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 (.of_forall fun x => ?_)
    simp only [applyKernel, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c g] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul]; ring
  · change ‖(memLp_applyKernel hm hrow hcol g).toLp‖ ≤ A * ‖g‖
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.coe_toReal (r := A), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top g))
      (eLpNorm_applyKernel_le hm hrow hcol (Lp.stronglyMeasurable g).measurable)

public theorem integralOperator_apply {κ : X → X → 𝕜} (hm : Measurable (Function.uncurry κ)) {A : ℝ≥0} (hrow : ∀ x, ∫⁻ y, ‖κ x y‖ₑ ∂π ≤ A)
    (hcol : ∀ y, ∫⁻ x, ‖κ x y‖ₑ ∂π ≤ A) (g : Lp 𝕜 2 π) : integralOperator hm A hrow hcol g =ᵐ[π] applyKernel π κ g :=
  MemLp.coeFn_toLp (memLp_applyKernel hm hrow hcol g)

/-- **Schur's bound.** -/
public theorem norm_integralOperator_le {κ : X → X → 𝕜} (hm : Measurable (Function.uncurry κ)) {A : ℝ≥0} (hrow : ∀ x, ∫⁻ y, ‖κ x y‖ₑ ∂π ≤ A)
    (hcol : ∀ y, ∫⁻ x, ‖κ x y‖ₑ ∂π ≤ A) : ‖integralOperator hm A hrow hcol‖ ≤ A :=
  LinearMap.mkContinuous_norm_le _ A.2 _

/-- The operator of a difference of two kernels. -/
public theorem integralOperator_sub {κ κ' : X → X → 𝕜} (hm : Measurable (Function.uncurry κ)) (hm' : Measurable (Function.uncurry κ')) {A A' B : ℝ≥0}
    (hrow : ∀ x, ∫⁻ y, ‖κ x y‖ₑ ∂π ≤ A) (hcol : ∀ y, ∫⁻ x, ‖κ x y‖ₑ ∂π ≤ A) (hrow' : ∀ x, ∫⁻ y, ‖κ' x y‖ₑ ∂π ≤ A') (hcol' : ∀ y, ∫⁻ x, ‖κ' x y‖ₑ ∂π ≤ A')
    (hrowB : ∀ x, ∫⁻ y, ‖κ x y - κ' x y‖ₑ ∂π ≤ B) (hcolB : ∀ y, ∫⁻ x, ‖κ x y - κ' x y‖ₑ ∂π ≤ B) :
    integralOperator hm A hrow hcol - integralOperator hm' A' hrow' hcol' =
      integralOperator (hm.sub hm' : Measurable (Function.uncurry fun x y => κ x y - κ' x y)) B hrowB hcolB := by
  ext1 g
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (integralOperator hm A hrow hcol g) (integralOperator hm' A' hrow' hcol' g), integralOperator_apply hm hrow hcol g,
    integralOperator_apply hm' hrow' hcol' g,
    integralOperator_apply (hm.sub hm' : Measurable (Function.uncurry fun x y => κ x y - κ' x y)) hrowB hcolB g, ae_integrable hm hrow hcol g,
    ae_integrable hm' hrow' hcol' g] with x h0 h1 h2 h3 i1 i2
  change ((integralOperator hm A hrow hcol g - integralOperator hm' A' hrow' hcol' g : Lp 𝕜 2 π) : X → 𝕜) x = _
  rw [h0, Pi.sub_apply, h1, h2, h3]
  simp only [applyKernel]
  rw [← integral_sub i1 i2]
  exact integral_congr_ae (.of_forall fun y => by simp only; ring)

/-- For a bounded kernel the operator is `kernelOperator`. -/
public theorem integralOperator_eq_kernelOperator{κ : X → X → 𝕜} (hm : Measurable (Function.uncurry κ)) {A : ℝ≥0}
    (hrow : ∀ x, ∫⁻ y, ‖κ x y‖ₑ ∂π ≤ A) (hcol : ∀ y, ∫⁻ x, ‖κ x y‖ₑ ∂π ≤ A) {C : ℝ} (hC : ∀ x y, ‖κ x y‖ ≤ C) :
    integralOperator hm A hrow hcol = kernelOperator (π := π) hm hC := by
  ext1 g
  exact Lp.ext ((integralOperator_apply hm hrow hcol g).trans (kernelOperator_apply hm hC g).symm)

/-- A bounded kernel passes Schur's test on a probability space. -/
public theorem lintegral_le_of_bdd{κ : X → X → 𝕜} {C : ℝ≥0} (hC : ∀ x y, ‖κ x y‖ ≤ C) :
    (∀ x, ∫⁻ y, ‖κ x y‖ₑ ∂π ≤ C) ∧ ∀ y, ∫⁻ x, ‖κ x y‖ₑ ∂π ≤ C := by
  have b : ∀ x y, ‖κ x y‖ₑ ≤ C := fun x y => by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (hC x y)
  refine ⟨fun x => ?_, fun y => ?_⟩
  · calc _ ≤ ∫⁻ _, (C : ℝ≥0∞) ∂π := lintegral_mono (b x)
      _ = C := by simp
  · calc _ ≤ ∫⁻ _, (C : ℝ≥0∞) ∂π := lintegral_mono fun x => b x y
      _ = C := by simp

section moves
variable {G : Type*} {φ : G → X → X}

private theorem integral_comp_moves {T : X → X} (hT : MeasurePreserving T π π) {g : X → ℂ} (hg : AEStronglyMeasurable g π) :
    ∫ x, g (T x) ∂π = ∫ x, g x ∂π := by
  have h := integral_map (μ := π) hT.measurable.aemeasurable (f := g) (by rw [hT.map_eq]; exact hg)
  rw [hT.map_eq] at h; exact h.symm

/-- **A kept kernel commutes with the maps.** -/
public theorem integralOperator_moves(hφ : ∀ a, MeasurePreserving (φ a) π π) {κ : X → X → ℂ} (hm : Measurable (Function.uncurry κ))
    {A : ℝ≥0} (hrow : ∀ x, ∫⁻ y, ‖κ x y‖ₑ ∂π ≤ A) (hcol : ∀ y, ∫⁻ x, ‖κ x y‖ₑ ∂π ≤ A) (inv : ∀ a x y, κ (φ a x) (φ a y) = κ x y) (a : G) (g : Lp ℂ 2 π) :
    integralOperator hm A hrow hcol (moves hφ a g) = moves hφ a (integralOperator hm A hrow hcol g) := by
  apply Lp.ext
  have r := (hφ a).quasiMeasurePreserving.ae_eq_comp (integralOperator_apply hm hrow hcol g)
  have mv (f : Lp ℂ 2 π) : moves hφ a f =ᵐ[π] fun x => f (φ a x) := Lp.coeFn_compMeasurePreserving f (hφ a)
  filter_upwards [integralOperator_apply hm hrow hcol (moves hφ a g), mv (integralOperator hm A hrow hcol g), r] with x h1 h2 h3
  simp only [Function.comp] at h3
  rw [h1, h2, h3]
  simp only [applyKernel]
  rw [← integral_comp_moves (hφ a) (g := fun y => κ (φ a x) y * g y) ((hm.comp measurable_prodMk_left).mul (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [mv g] with y k2
  rw [inv, k2]

/-- **Every row of a kept kernel has the integral of the whole kernel**, if the maps move any point to any other. -/
public theorem lintegral_row_eq(hφ : ∀ a, MeasurePreserving (φ a) π π) (trans : ∀ x y, ∃ a, φ a x = y) {k : X → X → ℝ≥0∞}
    (hk : Measurable (Function.uncurry k)) (inv : ∀ a x y, k (φ a x) (φ a y) = k x y) (x : X) :
    ∫⁻ y, k x y ∂π = ∫⁻ q, k q.1 q.2 ∂π.prod π := by
  have r : ∀ x', ∫⁻ y, k x' y ∂π = ∫⁻ y, k x y ∂π := fun x' => by
    obtain ⟨a, rfl⟩ := trans x x'
    rw [← (hφ a).lintegral_comp (f := fun y => k (φ a x) y) (hk.comp measurable_prodMk_left)]
    simp only [inv]
  rw [lintegral_prod (fun q : X × X => k q.1 q.2) hk.aemeasurable]
  simp only [r]
  simp

/-- **Every column of a kept kernel has the integral of the whole kernel.** -/
public theorem lintegral_column_eq(hφ : ∀ a, MeasurePreserving (φ a) π π) (trans : ∀ x y, ∃ a, φ a x = y) {k : X → X → ℝ≥0∞}
    (hk : Measurable (Function.uncurry k)) (inv : ∀ a x y, k (φ a x) (φ a y) = k x y) (y : X) :
    ∫⁻ x, k x y ∂π = ∫⁻ q, k q.1 q.2 ∂π.prod π := by
  rw [lintegral_row_eq (k := fun y x => k x y) hφ trans (hk.comp measurable_swap) (fun a x y => inv a y x) y]
  exact lintegral_prod_swap (fun q : X × X => k q.1 q.2)

end moves

end AISafetyAtlas.Learning.IntegrableKernels

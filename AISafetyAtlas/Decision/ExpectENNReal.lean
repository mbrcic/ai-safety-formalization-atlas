module

public import AISafetyAtlas.Decision.Expect
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Moments.SubGaussian

/-!
# The average of a function with values in `[0, ∞]`

`expect` averages real functions and needs a bound on them. `lexp` averages functions with values in `[0, ∞]` and needs
nothing, which is what exponential weights and likelihood ratios call for. `lexp_ofReal` connects the two.

`lexp_exp_le` is Hoeffding's lemma for one draw.
-/

namespace AISafetyAtlas.Decision

open scoped ENNReal

universe w

variable {O : Type w}

/-- **The average of `g` under `p`**, with values in `[0, ∞]`. It needs no bound on `g`. -/
@[expose] public noncomputable def lexp {X : Type*} (p : PMF X) (g : X → ℝ≥0∞) : ℝ≥0∞ := ∑' x, p x * g x

/-- Averages of averages. -/
public theorem lexp_bind {X Y : Type*} (p : PMF X) (q : X → PMF Y) (g : Y → ℝ≥0∞) :
    lexp (p.bind q) g = lexp p fun x => lexp (q x) g := by
  simp only [lexp, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun x => tsum_congr fun y => by rw [mul_assoc]

/-- The average at a point. -/
public theorem lexp_pure {X : Type*} (x : X) (g : X → ℝ≥0∞) : lexp (PMF.pure x) g = g x := by
  classical
  rw [lexp, tsum_eq_single x fun y hy => by simp [hy]]
  simp

/-- The average after a map. -/
public theorem lexp_map {X Y : Type*} (p : PMF X) (f : X → Y) (g : Y → ℝ≥0∞) :
    lexp (p.map f) g = lexp p fun x => g (f x) := by
  rw [PMF.map, lexp_bind]; simp [lexp_pure]

/-- A larger function on the support has a larger average. -/
public theorem lexp_mono {X : Type*} (p : PMF X) {f g : X → ℝ≥0∞} (h : ∀ x ∈ p.support, f x ≤ g x) :
    lexp p f ≤ lexp p g :=
  ENNReal.tsum_le_tsum fun x => by
    by_cases hx : x ∈ p.support
    · gcongr; exact h x hx
    · simp [(PMF.apply_eq_zero_iff p x).2 hx]

/-- Averages add. -/
public theorem lexp_add {X : Type*} (p : PMF X) (f g : X → ℝ≥0∞) :
    lexp p (fun x => f x + g x) = lexp p f + lexp p g := by
  simp only [lexp, mul_add, ENNReal.tsum_add]

/-- The average of a constant. -/
public theorem lexp_const {X : Type*} (p : PMF X) (c : ℝ≥0∞) : lexp p (fun _ => c) = c := by
  rw [lexp, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

/-- A constant factor comes out. -/
public theorem lexp_const_mul {X : Type*} (p : PMF X) (c : ℝ≥0∞) (f : X → ℝ≥0∞) :
    lexp p (fun x => c * f x) = c * lexp p f := by
  rw [lexp, lexp, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun x => by ring

/-- The average of a finite sum. -/
public theorem lexp_sum {X ι : Type*} (p : PMF X) (s : Finset ι) (f : ι → X → ℝ≥0∞) :
    lexp p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, lexp p (f i) := by
  simp only [lexp, Finset.mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable

/-- For a bounded function that is not negative it is `expect`. -/
public theorem lexp_ofReal {X : Type*} (p : PMF X) {f : X → ℝ} {C : ℝ} (h0 : ∀ x, 0 ≤ f x)
    (hC : ∀ x, f x ≤ C) : lexp p (fun x => ENNReal.ofReal (f x)) = ENNReal.ofReal (expect p f) := by
  rw [expect, ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg ENNReal.toReal_nonneg (h0 x))
    (summable_of_abs_le p fun x => (abs_of_nonneg (h0 x)).le.trans (hC x))]
  exact tsum_congr fun x => by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top p x)]

/-- Hoeffding's lemma for one draw. -/
public theorem lexp_exp_le (p : PMF O) {f : O → ℝ} (hf : ∀ o, f o ∈ Set.Icc (-1 : ℝ) 1) (l : ℝ) :
    lexp p (fun o => ENNReal.ofReal (Real.exp (l * (expect p f - f o))))
      ≤ ENNReal.ofReal (Real.exp (l ^ 2 / 2)) := by
  let _ : MeasurableSpace O := ⊤
  have _ : MeasurableSingletonClass O := ⟨fun _ => trivial⟩
  have hfb : ∀ o, |f o| ≤ 1 := fun o => abs_le.2 (hf o)
  have hint : MeasureTheory.Integrable f p.toMeasure :=
    MeasureTheory.Integrable.of_bound (measurable_from_top.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall hfb)
  have hg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := p.toMeasure)
    (X := fun o => - f o) (a := -1) (b := 1) (measurable_from_top.aemeasurable)
    (Filter.Eventually.of_forall fun o => ⟨by linarith [(hf o).2], by linarith [(hf o).1]⟩)
  have h1 := hg.mgf_le l
  have hb : ∀ o, Real.exp (l * (expect p f - f o)) ≤ Real.exp (|l| * 2) := fun o => by
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    gcongr
    have := expect_le p hfb 1 fun o => (hf o).2
    have := le_expect p hfb (-1) fun o => (hf o).1
    exact abs_le.2 ⟨by linarith [(hf o).2], by linarith [(hf o).1]⟩
  rw [lexp_ofReal p (fun o => (Real.exp_pos _).le) hb]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : expect p (fun o => Real.exp (l * (expect p f - f o)))
      = ProbabilityTheory.mgf (fun o => - f o - ∫ x, - f x ∂p.toMeasure) p.toMeasure l := by
    rw [ProbabilityTheory.mgf, expect_eq_integral p _
      (MeasureTheory.Integrable.of_bound (measurable_from_top.aestronglyMeasurable) _
        (Filter.Eventually.of_forall fun o => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hb o)),
      MeasureTheory.integral_neg, expect_eq_integral p f hint]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun o => ?_)
    simp only
    congr 1; ring
  rw [h2]
  refine h1.trans (le_of_eq ?_)
  congr 1
  norm_num

end AISafetyAtlas.Decision

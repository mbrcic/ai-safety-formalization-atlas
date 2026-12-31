module

public import AISafetyAtlas.Control.AdaptiveQuestions
public import AISafetyAtlas.Learning.SamplingError
public import AISafetyAtlas.Learning.Sketch
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-!
# Examples: samples of normal numbers, of signs, and three samples from two coins

* `three_from_two` -- two fair coins and their exclusive or are three samples that are independent in pairs but not together. The mean of three has a third of the variance.
* `random_scale` -- a function with a random normal height.
* `normal_inputs` -- **equation (13) with nothing assumed**: any matrix, `m` lists of independent standard normal inputs.
* `sign_inputs` -- the same with random signs has a smaller error.
* `one_sign` -- one sign has the square `1`, so the estimate is exact. Without the last term the formula would give `2 / m`.
* `normal_products` -- the mean square of a product of two correlated normal numbers.
* `finite_questions` -- Section 3.1 as printed: functions with the values `±1` on a finite set.
* `threshold_questions` -- the same on an infinite set: the mean of `g` below a random threshold.
* `one_direction` -- a form that sees one direction only.
-/

namespace AISafetyAtlas.Examples.Learning.SamplingError

open MeasureTheory ProbabilityTheory Finset Matrix AISafetyAtlas.Control.AdaptiveQuestions AISafetyAtlas.Learning.SamplingError
open scoped RealInnerProductSpace

/-! ### Samples that are independent in pairs only -/

/-- The first coin, the second coin, and whether they differ. -/
@[expose] public def draw (j : Fin 3) (s : Bool × Bool) : Bool := if j = 0 then s.1 else if j = 1 then s.2 else xor s.1 s.2

private theorem quarter (s : Bool × Bool) : (fairCoin.prod fairCoin) {s} = 2⁻¹ * 2⁻¹ := by
  obtain ⟨a, b⟩ := s
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  cases a <;> cases b <;> simp [fairCoin]

private theorem two_draws {i j : Fin 3} (ne : i ≠ j) : MeasurePreserving (fun s => (draw i s, draw j s)) (fairCoin.prod fairCoin) (fairCoin.prod fairCoin) := by
  have m : Measurable fun s => (draw i s, draw j s) := measurable_of_finite _
  have b : ∀ i j : Fin 3, i ≠ j → ∀ t : Bool × Bool, ∃ r : Bool × Bool, ∀ s, (draw i s, draw j s) = t ↔ s = r := by unfold draw; decide
  refine ⟨m, Measure.ext_of_singleton fun t => ?_⟩
  obtain ⟨r, hr⟩ := b i j ne t
  rw [Measure.map_apply m (measurableSet_singleton t), show (fun s => (draw i s, draw j s)) ⁻¹' {t} = {r} from Set.ext hr, quarter, quarter]

/-- **Three samples from two coins.** -/
public theorem three_from_two (g : Bool → ℝ) :
    ∫ s, ‖((3 : ℕ) : ℝ)⁻¹ • ∑ j, g (draw j s) - ∫ y, g y ∂fairCoin‖ ^ 2 ∂fairCoin.prod fairCoin = (∫ y, ‖g y‖ ^ 2 ∂fairCoin - ‖∫ y, g y ∂fairCoin‖ ^ 2) / (3 : ℕ) := by
  have one (j : Fin 3) : MeasurePreserving (draw j) (fairCoin.prod fairCoin) fairCoin := by
    obtain ⟨i, ne⟩ := exists_ne j
    exact measurePreserving_fst.comp (two_draws ne.symm)
  refine AISafetyAtlas.Learning.SamplingError.sampling_error three_ne_zero one (fun i j ne => ?_) (MemLp.of_discrete)
  refine (indepFun_iff_map_prod_eq_prod_map_map (one i).measurable.aemeasurable (one j).measurable.aemeasurable).2 ?_
  rw [(one i).map_eq, (one j).map_eq]
  exact (two_draws ne).map_eq

/-! ### Independent samples -/

section
variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {m : ℕ}

private theorem sample (j : Fin m) : MeasurePreserving (fun s : Fin m → X => s j) (Measure.pi fun _ => π) π := measurePreserving_eval (fun _ => π) j

private theorem apart : Pairwise fun i j : Fin m => IndepFun (fun s : Fin m → X => s i) (fun s : Fin m → X => s j) (Measure.pi fun _ => π) := fun _ _ ne =>
  (iIndepFun_pi (μ := fun _ : Fin m => π) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun ne

/-- **A function with a random height.** The height is a standard normal number, so its mean square is `1`, and the mean squared error is that of the function itself. -/
public theorem random_scale (hm : m ≠ 0) {g : X → ℝ} (hg : MemLp g 2 π) :
    ∫ t, ∫ s : Fin m → X, ‖(m : ℝ)⁻¹ • ∑ j, t * g (s j) - ∫ y, t * g y ∂π‖ ^ 2 ∂Measure.pi (fun _ => π) ∂gaussianReal 0 1 =
      (∫ t, ∫ y, ‖t * g y‖ ^ 2 ∂π ∂gaussianReal 0 1 - ∫ t, ‖∫ y, t * g y ∂π‖ ^ 2 ∂gaussianReal 0 1) / m := by
  refine AISafetyAtlas.Learning.SamplingError.mean_sampling_error hm sample apart (G := fun t y => t * g y) ?_
  have t2 : MemLp (fun t : ℝ => t) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  refine (memLp_two_iff_integrable_sq (t2.1.comp_fst.mul hg.1.comp_snd)).2 ?_
  exact (t2.integrable_sq.mul_prod hg.integrable_sq).congr (.of_forall fun q => (mul_pow _ _ _).symm)
end

variable {ι ν : Type*} [Fintype ι] [Fintype ν] {m : ℕ}

/-- Independent standard normal numbers. -/
public noncomputable abbrev normals (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

private theorem normal_indep : iIndepFun (fun (i : ι) (y : ι → ℝ) => y i) (normals ι) := iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 1) (X := fun _ x => x) fun _ => aemeasurable_id

private theorem normal_law (i : ι) : HasLaw (fun y : ι → ℝ => y i) (gaussianReal 0 1) (normals ι) := ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).map_eq⟩

/-- **Equation (13) for every matrix**, with `m` independent lists of standard normal inputs. -/
public theorem normal_inputs (Q : Matrix ν ι ℝ) (hm : m ≠ 0) :
    (∑ a, ∑ b, ∫ s : Fin m → ι → ℝ, ((m : ℝ)⁻¹ * ∑ j, (∑ i, Q a i * s j i) * (∑ i, Q b i * s j i) - (Q * Qᵀ) a b) ^ 2 ∂Measure.pi (fun _ => normals ι)) / Fintype.card ν ^ 2 =
      ((Q * Qᵀ).trace ^ 2 + (Q * Qᵀ * (Q * Qᵀ)).trace) / (m * Fintype.card ν ^ 2) :=
  AISafetyAtlas.Learning.SamplingError.gaussian_covariance_sampling_error (σ := Measure.pi fun _ : Fin m => normals ι) (π := normals ι) (Z := fun i y => y i) (fun i => measurable_pi_apply i) normal_indep normal_law Q hm
    (x := fun j s => s j) (sample (π := normals ι)) (apart (π := normals ι))

/-- **A product of two correlated normal numbers** has the mean square `|q|² |r|² + 2 (q · r)²`. -/
public theorem normal_products (q r : ι → ℝ) : ∫ y, ((∑ i, q i * y i) * ∑ i, r i * y i) ^ 2 ∂normals ι = (∑ i, q i ^ 2) * ∑ i, r i ^ 2 + 2 * (∑ i, q i * r i) ^ 2 := by
  simpa using (AISafetyAtlas.Learning.SamplingError.output_moments (AISafetyAtlas.Learning.SamplingError.Inputs.of_gaussian (Z := fun i (y : ι → ℝ) => y i) (fun i => measurable_pi_apply i) normal_indep normal_law) q r).2.2

/-- The sign of a coin. -/
@[expose] public def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Independent fair coins. -/
public noncomputable abbrev coins (ι : Type*) [Fintype ι] : Measure (ι → Bool) := Measure.pi fun _ => fairCoin

private theorem signs : Inputs (coins ι) (fun i y => sign (y i)) fun _ => 1 := by
  have m : Measurable sign := measurable_of_finite _
  have sq (b) : sign b ^ 2 = 1 := by unfold sign; cases b <;> norm_num
  refine ⟨fun i => m.comp (measurable_pi_apply i), iIndepFun_pi (μ := fun _ : ι => fairCoin) (X := fun _ => sign) fun _ => m.aemeasurable, fun i => ?_, fun i => ?_, fun i => by simp [sq], fun i => ?_⟩
  · exact MemLp.of_bound (m.comp (measurable_pi_apply i)).aestronglyMeasurable 1 (.of_forall fun y => by unfold sign; split_ifs <;> norm_num)
  · have e := measurePreserving_eval (fun _ : ι => fairCoin) i
    rw [← integral_map (φ := fun y : ι → Bool => y i) e.measurable.aemeasurable m.aestronglyMeasurable, e.map_eq, fairCoin,
      integral_add_measure (Integrable.smul_measure .of_finite (by simp)) (Integrable.smul_measure .of_finite (by simp)), integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [sign]
  · have (y : ι → Bool) : sign (y i) ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, sq, one_pow]
    simp [this]

/-- **Random signs instead of normal numbers**: the error is smaller, by twice the sum of `(Σ_a Q_ai²)²`. -/
public theorem sign_inputs (Q : Matrix ν ι ℝ) (hm : m ≠ 0) :
    (∑ a, ∑ b, ∫ s : Fin m → ι → Bool, ((m : ℝ)⁻¹ * ∑ j, (∑ i, Q a i * sign (s j i)) * (∑ i, Q b i * sign (s j i)) - (Q * Qᵀ) a b) ^ 2 ∂Measure.pi (fun _ => coins ι)) / Fintype.card ν ^ 2 =
      ((Q * Qᵀ).trace ^ 2 + (Q * Qᵀ * (Q * Qᵀ)).trace - 2 * ∑ i, (∑ a, Q a i ^ 2) ^ 2) / (m * Fintype.card ν ^ 2) := by
  rw [AISafetyAtlas.Learning.SamplingError.covariance_sampling_error signs Q hm sample apart, ← mul_sum]; ring

/-- **One sign is sampled without error.** -/
public theorem one_sign (hm : m ≠ 0) : ∫ s : Fin m → Unit → Bool, ((m : ℝ)⁻¹ * ∑ j, sign (s j ()) * sign (s j ()) - 1) ^ 2 ∂Measure.pi (fun _ => coins Unit) = 0 := by
  have := AISafetyAtlas.Examples.Learning.SamplingError.sign_inputs (ι := Unit) (ν := Unit) 1 hm
  simp only [transpose_one, mul_one, trace_one, univ_unique, sum_singleton, one_apply_eq, one_mul, Fintype.card_unit] at this
  norm_num at this
  exact this

/-! ### One list of functions for every length -/

/-- **Section 3.1 as printed.** `f` and `g` have the values `±1` on a finite set with any chances of its points, and `f` has any law. The errors for all numbers of functions add up to at most `1`. -/
public theorem finite_questions {N : ℕ} (π : Measure (Fin N)) [IsProbabilityMeasure π] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → Fin N → ℝ} (hf : ∀ x, Measurable fun ω => f ω x) (f1 : ∀ ω x, f ω x = 1 ∨ f ω x = -1) :
    ∃ e : ℕ → Fin N → ℝ, ∀ g : Fin N → ℝ, (∀ x, g x = 1 ∨ g x = -1) → ∀ M, ∑ n ∈ range M, ∫ ω, (∫ x, f ω x * g x ∂π - ∫ x, f ω x * ∑ j ∈ range n, (∫ y, e j y * g y ∂π) * e j x ∂π) ^ 2 ∂μ ≤ 1 := by
  have mf : Measurable (Function.uncurry f) := measurable_from_prod_countable_left hf
  have sq {a : ℝ} (h : a = 1 ∨ a = -1) : a ^ 2 = 1 := by rcases h with rfl | rfl <;> norm_num
  have f2 : MemLp (Function.uncurry f) 2 (μ.prod π) := MemLp.of_bound mf.aestronglyMeasurable 1 (.of_forall fun q => by rcases f1 q.1 q.2 with h | h <;> simp [Function.uncurry, h])
  obtain ⟨e, -, -, -, -, -, -, -, h⟩ := AISafetyAtlas.Learning.Sketch.exists_list_sketch mf f2
  refine ⟨e, fun g g1 M => (h g .of_discrete M).trans (le_of_eq ?_)⟩
  simp [sq (f1 _ _), sq (g1 _)]

/-- **The mean of `g` below a random threshold.** The inputs are the numbers from `0` to `1`. -/
public theorem threshold_questions : ∃ e : ℕ → unitInterval → ℝ, (Pairwise fun i j => ∫ x, e i x * e j x = 0) ∧ ∀ g, MemLp g 2 (volume : Measure unitInterval) → ∀ M,
    ∑ n ∈ range M, ∫ t : unitInterval, ((∫ x, (if x ≤ t then 1 else 0) * g x) - ∫ x, (if x ≤ t then 1 else 0) * ∑ j ∈ range n, (∫ y, e j y * g y) * e j x) ^ 2 ≤ ∫ x, g x ^ 2 := by
  let f : unitInterval → unitInterval → ℝ := fun t x => if x ≤ t then 1 else 0
  have mf : Measurable (Function.uncurry f) := Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const measurable_const
  have b (t x) : f t x ^ 2 ≤ 1 := by simp only [f]; split_ifs <;> norm_num
  have f2 : MemLp (Function.uncurry f) 2 ((volume : Measure unitInterval).prod volume) := MemLp.of_bound mf.aestronglyMeasurable 1 (.of_forall fun q => by simp only [Function.uncurry, f]; split_ifs <;> norm_num)
  obtain ⟨e, -, -, -, o, -, -, -, h⟩ := AISafetyAtlas.Learning.Sketch.exists_list_sketch mf f2
  refine ⟨e, o, fun g g2 M => (h g g2 M).trans (mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) ?_)⟩
  have i := f2.integrable_sq
  calc ∫ t, ∫ x, f t x ^ 2 ≤ ∫ _t : unitInterval, (1 : ℝ) := integral_mono i.integral_prod_left (integrable_const _) fun t => by
        have := integral_mono_of_nonneg (μ := (volume : Measure unitInterval)) (.of_forall fun x => sq_nonneg (f t x)) (integrable_const (1 : ℝ)) (.of_forall fun x => b t x)
        simpa using this
    _ = 1 := by simp

/-- **A form that sees one direction only.** It has the trace `‖a‖²`; what is left of `g` without the first `m` directions weighs at most `c m`, and the `c m` add up to at most `‖a‖²`. -/
public theorem one_direction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (a : H) :
    ∃ (v : ℕ → H) (c : ℕ → ℝ), (∀ M, ∑ m ∈ range M, c m ≤ ‖a‖ ^ 2) ∧ ∀ m g, ⟪a, g - ∑ i ∈ range m, ⟪v i, g⟫ • v i⟫ ^ 2 ≤ c m * ‖g‖ ^ 2 := by
  have w (x : H) : ⟪x, (innerSL ℝ a).smulRight a x⟫ = ⟪a, x⟫ ^ 2 := by simp [real_inner_smul_right, real_inner_comm a x, pow_two]
  have T : AISafetyAtlas.Learning.Sketch.Traced ((innerSL ℝ a).smulRight a) (‖a‖ ^ 2) :=
    { symm := fun x y => by simp [real_inner_smul_left, real_inner_smul_right, real_inner_comm a x, mul_comm]
      nonneg := fun x => by rw [w]; positivity
      trace_le := fun n v hv => by
        simp only [w]
        have := hv.sum_inner_products_le (x := a) (s := univ)
        simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using this }
  obtain ⟨v, c, -, -, -, -, -, s, h⟩ := AISafetyAtlas.Learning.Sketch.exists_list T
  exact ⟨v, c, s, fun m g => by simpa only [w] using h m g⟩

end AISafetyAtlas.Examples.Learning.SamplingError

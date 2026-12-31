module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import AISafetyAtlas.Learning.MatrixSumEstimate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# The error of sampling

The baseline against which estimators that look inside a program are measured: run it on `m` random inputs and take the mean.

* `sampling_error` -- **the mean squared error of `m` samples is the variance of one, divided by `m`.** Outputs may be vectors, and the samples need to be independent in pairs only.
* `mean_sampling_error` -- the same for a function that is drawn first.
* `output_moments` -- the mean and the mean square of a product of two outputs of a linear map with independent inputs.
* `covariance_sampling_error` -- the outputs of a linear map with matrix `Q` have the covariance matrix `C = Q Qᵀ`. **If it is estimated from `m` random inputs, the mean squared error of an entry is `((tr C)² + tr C² + Σ_i (κ_i - 3) (Σ_a Q_ai²)²) / (m N²)`,** where `κ_i` is the fourth moment of input `i`.
* `gaussian_covariance_sampling_error` -- for standard normal inputs `κ_i = 3`, and this is `((tr C)² + tr C²) / (m N²)`.

## Scope

* The inputs of the linear map are independent, with mean zero, variance one and any fourth moments. For random signs `κ_i = 1`, so that the error is smaller than for normal inputs.
* `Q` is any matrix, such as the product of the matrices of a deep linear network.

## Provenance

A. Basu and others, "Outperforming Monte Carlo in the average case using mechanistic estimators" (Alignment Research Center, 2026), equation (13). It is stated there without a proof. The next page draws the inputs of the sampler as standard normal numbers "or Rademacher"; the formula is the one for normal numbers, and for random signs the last sum is to be added.
The mean over random functions is the baseline in W. Wu's note "Products of symmetric random functions" (Alignment Research Center, 2026), p. 10. `sampling_error` is the textbook formula.
-/

namespace AISafetyAtlas.Learning.SamplingError

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped RealInnerProductSpace

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X] {σ : Measure S} {π : Measure X} [IsProbabilityMeasure σ] [IsProbabilityMeasure π]

/-! ## One function -/

/-- **The mean squared error of `m` samples is the variance of one, divided by `m`.** The samples `x j` have the law `π` and are independent in pairs. -/
public theorem sampling_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} (hm : m ≠ 0) {x : Fin m → S → X} (hx : ∀ j, MeasurePreserving (x j) σ π)
    (hind : Pairwise fun i j => IndepFun (x i) (x j) σ) {g : X → E} (hg : MemLp g 2 π) :
    ∫ s, ‖(m : ℝ)⁻¹ • ∑ j, g (x j s) - ∫ y, g y ∂π‖ ^ 2 ∂σ = (∫ y, ‖g y‖ ^ 2 ∂π - ‖∫ y, g y ∂π‖ ^ 2) / m := by
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  set c := ∫ y, g y ∂π with hc
  let h : X → E := fun y => g y - c
  have h2 : MemLp h 2 π := hg.sub (memLp_const c)
  have h0 : ∫ y, h y ∂π = 0 := by rw [integral_sub (hg.integrable one_le_two) (integrable_const c)]; simp [hc]
  have size : ∫ y, ‖h y‖ ^ 2 ∂π = ∫ y, ‖g y‖ ^ 2 ∂π - ‖c‖ ^ 2 := by
    have e (y) : ‖h y‖ ^ 2 = ‖g y‖ ^ 2 - 2 * ⟪c, g y⟫ + ‖c‖ ^ 2 := by simp only [h]; rw [norm_sub_sq_real, real_inner_comm]
    simp only [e]
    have i1 : Integrable (fun y => ⟪c, g y⟫) π := (hg.integrable one_le_two).const_inner c
    rw [integral_add (Integrable.sub' (hg.integrable_norm_pow two_ne_zero) (i1.const_mul 2)) (integrable_const _), integral_sub (hg.integrable_norm_pow two_ne_zero) (i1.const_mul 2), integral_const_mul, integral_inner (hg.integrable one_le_two), ← hc,
      real_inner_self_eq_norm_sq]
    simp; ring
  have hj (j) : MemLp (fun s => h (x j s)) 2 σ := h2.comp_measurePreserving (hx j)
  have int (i j) : Integrable (fun s => ⟪h (x i s), h (x j s)⟫) σ := by
    refine Integrable.mono' (((hj i).integrable_norm_pow two_ne_zero).add ((hj j).integrable_norm_pow two_ne_zero)) ((hj i).1.inner (hj j).1) (.of_forall fun s => ?_)
    rw [Real.norm_eq_abs]
    have := abs_real_inner_le_norm (h (x i s)) (h (x j s))
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖h (x i s)‖ - ‖h (x j s)‖), sq_nonneg ‖h (x i s)‖, sq_nonneg ‖h (x j s)‖]
  have diag (i) : ∫ s, ⟪h (x i s), h (x i s)⟫ ∂σ = ∫ y, ‖h y‖ ^ 2 ∂π := by
    simp only [real_inner_self_eq_norm_sq]
    rw [← (hx i).map_eq, integral_map (hx i).measurable.aemeasurable (by rw [(hx i).map_eq]; exact h2.1.norm.pow 2)]
  have off (i j) (ne : i ≠ j) : ∫ s, ⟪h (x i s), h (x j s)⟫ ∂σ = 0 := by
    have law : σ.map (fun s => (x i s, x j s)) = π.prod π := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hx i).measurable.aemeasurable (hx j).measurable.aemeasurable).1 (hind ne), (hx i).map_eq, (hx j).map_eq]
    have ms : AEStronglyMeasurable (fun q : X × X => ⟪h q.1, h q.2⟫) (π.prod π) := (h2.1.comp_fst).inner (h2.1.comp_snd)
    have mp : AEMeasurable (fun s => (x i s, x j s)) σ := ((hx i).measurable.prodMk (hx j).measurable).aemeasurable
    have i2 : Integrable (fun q : X × X => ⟪h q.1, h q.2⟫) (π.prod π) := by
      rw [← law] at ms ⊢
      exact (integrable_map_measure ms mp).2 (int i j)
    calc _ = ∫ q, ⟪h q.1, h q.2⟫ ∂π.prod π := by rw [← law] at ms ⊢; exact (integral_map mp ms).symm
      _ = ∫ a, ∫ b, ⟪h a, h b⟫ ∂π ∂π := integral_prod _ i2
      _ = 0 := by simp only [integral_inner (h2.integrable one_le_two), h0, inner_zero_right, integral_zero]
  have e (s) : ‖(m : ℝ)⁻¹ • ∑ j, g (x j s) - c‖ ^ 2 = ((m : ℝ)⁻¹) ^ 2 * ∑ i, ∑ j, ⟪h (x i s), h (x j s)⟫ := by
    have : (m : ℝ)⁻¹ • ∑ j, g (x j s) - c = (m : ℝ)⁻¹ • ∑ j, h (x j s) := by
      simp only [h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, smul_sub]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ m0, one_smul]
    rw [this, norm_smul, mul_pow, ← real_inner_self_eq_norm_sq (∑ j, h (x j s)), sum_inner]
    simp only [inner_sum, norm_inv, Real.norm_natCast]
  simp only [e]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => int i j]
  have row (i) : ∫ s, ∑ j, ⟪h (x i s), h (x j s)⟫ ∂σ = ∫ y, ‖h y‖ ^ 2 ∂π := by
    rw [integral_finsetSum _ fun j _ => int i j, sum_eq_single i (fun j _ ne => off i j ne.symm) (by simp), diag]
  simp only [row, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, size]
  field_simp

/-- **The same for a random function.** Draw a function `G ω`, then estimate its mean from `m` samples. The mean squared error is the mean variance of the function, divided by `m`. -/
public theorem mean_sampling_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} (hm : m ≠ 0) {x : Fin m → S → X}
    (hx : ∀ j, MeasurePreserving (x j) σ π) (hind : Pairwise fun i j => IndepFun (x i) (x j) σ) {G : Ω → X → E} (hG : MemLp (Function.uncurry G) 2 (μ.prod π)) :
    ∫ ω, ∫ s, ‖(m : ℝ)⁻¹ • ∑ j, G ω (x j s) - ∫ y, G ω y ∂π‖ ^ 2 ∂σ ∂μ = (∫ ω, ∫ y, ‖G ω y‖ ^ 2 ∂π ∂μ - ∫ ω, ‖∫ y, G ω y ∂π‖ ^ 2 ∂μ) / m := by
  have sq : Integrable (fun q : Ω × X => ‖Function.uncurry G q‖ ^ 2) (μ.prod π) := hG.integrable_norm_pow two_ne_zero
  have mem : ∀ᵐ ω ∂μ, MemLp (G ω) 2 π := by
    filter_upwards [sq.prod_right_ae, hG.1.prodMk_left] with ω h1 h2
    exact (memLp_two_iff_integrable_sq_norm h2).2 h1
  have i1 : Integrable (fun ω => ∫ y, ‖G ω y‖ ^ 2 ∂π) μ := sq.integral_prod_left
  have i2 : Integrable (fun ω => ‖∫ y, G ω y ∂π‖ ^ 2) μ := by
    refine Integrable.mono' i1 (hG.1.integral_prod_right'.norm.pow 2) ?_
    filter_upwards [mem] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have := sampling_error one_ne_zero (σ := π) (x := fun _ : Fin 1 => id) (fun _ => MeasurePreserving.id π) (fun i j ne => absurd (Subsingleton.elim i j) ne) hω
    have p : 0 ≤ ∫ s, ‖((1 : ℕ) : ℝ)⁻¹ • ∑ _j : Fin 1, G ω (id s) - ∫ y, G ω y ∂π‖ ^ 2 ∂π := integral_nonneg fun _ => sq_nonneg _
    rw [this] at p; simp only [Nat.cast_one, div_one] at p; linarith
  rw [← integral_sub i1 i2, ← integral_div]
  exact integral_congr_ae (by filter_upwards [mem] with ω hω using sampling_error hm hx hind hω)

/-! ## The covariances of a linear map -/

section
variable {ι : Type*} {Z : ι → X → ℝ} {κ : ι → ℝ}

/-- Independent inputs with mean zero and variance one, and with the fourth moments `κ`. -/
public structure Inputs (π : Measure X) (Z : ι → X → ℝ) (κ : ι → ℝ) : Prop where
  meas : ∀ i, Measurable (Z i)
  indep : iIndepFun Z π
  memLp : ∀ i, MemLp (Z i) 4 π
  mean : ∀ i, ∫ y, Z i y ∂π = 0
  second : ∀ i, ∫ y, Z i y ^ 2 ∂π = 1
  fourth : ∀ i, ∫ y, Z i y ^ 4 ∂π = κ i

omit [IsProbabilityMeasure π] in
private theorem sq_memLp {f : X → ℝ} (hf : MemLp f 4 π) : MemLp (fun y => f y ^ 2) 2 π := by
  refine (memLp_two_iff_integrable_sq (hf.1.pow 2)).2 ?_
  have := hf.integrable_norm_pow (p := 4) (by norm_num)
  refine this.congr (.of_forall fun y => ?_)
  change |f y| ^ 4 = (f y ^ 2) ^ 2
  rw [← pow_mul]; exact Even.pow_abs (by decide) _

/-- The first four moments of a sum of independent inputs with weights. -/
private theorem moments (h : Inputs π Z κ) (c : ι → ℝ) (s : Finset ι) :
    MemLp (fun y => ∑ i ∈ s, c i * Z i y) 4 π ∧ ∫ y, ∑ i ∈ s, c i * Z i y ∂π = 0 ∧ ∫ y, (∑ i ∈ s, c i * Z i y) ^ 2 ∂π = ∑ i ∈ s, c i ^ 2 ∧
      ∫ y, (∑ i ∈ s, c i * Z i y) ^ 4 ∂π = 3 * (∑ i ∈ s, c i ^ 2) ^ 2 + ∑ i ∈ s, (κ i - 3) * c i ^ 4 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨i4, i1, i2, i4'⟩ := ih
    set Y : X → ℝ := fun y => ∑ i ∈ s, c i * Z i y with hY
    have mY : Measurable Y := Finset.measurable_fun_sum _ fun i _ => (h.meas i).const_mul _
    have ind : IndepFun Y (Z j) π := by
      -- the weight of `j` plays no part here, so take `1`
      let w : ι → ℝ := Function.update c j 1
      have := (h.indep.comp (fun i t => w i * t) fun i => measurable_const_mul (w i)).indepFun_finsetSum_of_notMem (fun i => (h.meas i).const_mul (w i)) hj
      convert this using 1
      · funext y; simp only [hY, Finset.sum_apply, Function.comp_def]
        exact sum_congr rfl fun i hi => by simp only [w]; rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
      · funext y; simp [w]
    have Y2 : MemLp Y 2 π := i4.mono_exponent (by norm_num)
    have W2 : MemLp (Z j) 2 π := (h.memLp j).mono_exponent (by norm_num)
    have Ys := sq_memLp i4
    have Ws := sq_memLp (h.memLp j)
    -- integrable powers
    have y1 : Integrable Y π := Y2.integrable one_le_two
    have w1 : Integrable (Z j) π := W2.integrable one_le_two
    have y2 : Integrable (fun y => Y y ^ 2) π := Y2.integrable_sq
    have w2 : Integrable (fun y => Z j y ^ 2) π := W2.integrable_sq
    have y3 : Integrable (fun y => Y y ^ 3) π := (Ys.integrable_mul Y2).congr (.of_forall fun y => by simp only [Pi.mul_apply]; ring)
    have w3 : Integrable (fun y => Z j y ^ 3) π := (Ws.integrable_mul W2).congr (.of_forall fun y => by simp only [Pi.mul_apply]; ring)
    have y4 : Integrable (fun y => Y y ^ 4) π := Ys.integrable_sq.congr (.of_forall fun y => by ring)
    have w4 : Integrable (fun y => Z j y ^ 4) π := Ws.integrable_sq.congr (.of_forall fun y => by ring)
    -- products
    have cross (a b : ℕ) (ha : Integrable (fun y => Y y ^ a) π) (hb : Integrable (fun y => Z j y ^ b) π) :
        Integrable (fun y => Y y ^ a * Z j y ^ b) π ∧ ∫ y, Y y ^ a * Z j y ^ b ∂π = (∫ y, Y y ^ a ∂π) * ∫ y, Z j y ^ b ∂π := by
      have := ind.comp (measurable_id.pow_const a) (measurable_id.pow_const b)
      exact ⟨this.integrable_mul ha hb, this.integral_fun_mul_eq_mul_integral ha.1 hb.1⟩
    have c11 := cross 1 1 (by simpa using y1) (by simpa using w1)
    have c31 := cross 3 1 y3 (by simpa using w1)
    have c22 := cross 2 2 y2 w2
    have c13 := cross 1 3 (by simpa using y1) w3
    simp only [pow_one, i1, h.mean, h.second, mul_zero, zero_mul, mul_one] at c11 c31 c22 c13
    have split (y) : ∑ i ∈ insert j s, c i * Z i y = Y y + c j * Z j y := by rw [sum_insert hj, add_comm]
    simp only [split, sum_insert hj]
    refine ⟨i4.add ((h.memLp j).const_mul _), ?_, ?_, ?_⟩
    · rw [integral_add y1 (w1.const_mul _), integral_const_mul, i1, h.mean]; ring
    · have e (y) : (Y y + c j * Z j y) ^ 2 = Y y ^ 2 + 2 * c j * (Y y * Z j y) + c j ^ 2 * Z j y ^ 2 := by ring
      simp only [e]
      rw [integral_add (y2.fun_add (c11.1.const_mul _)) (w2.const_mul _), integral_add y2 (c11.1.const_mul _), integral_const_mul, integral_const_mul, c11.2, i2, h.second]; ring
    · have e (y) : (Y y + c j * Z j y) ^ 4 = Y y ^ 4 + 4 * c j * (Y y ^ 3 * Z j y) + 6 * c j ^ 2 * (Y y ^ 2 * Z j y ^ 2) + 4 * c j ^ 3 * (Y y * Z j y ^ 3) + c j ^ 4 * Z j y ^ 4 := by ring
      simp only [e]
      rw [integral_add (((y4.fun_add (c31.1.const_mul _)).fun_add (c22.1.const_mul _)).fun_add (c13.1.const_mul _)) (w4.const_mul _), integral_add ((y4.fun_add (c31.1.const_mul _)).fun_add (c22.1.const_mul _)) (c13.1.const_mul _),
        integral_add (y4.fun_add (c31.1.const_mul _)) (c22.1.const_mul _), integral_add y4 (c31.1.const_mul _)]
      simp only [integral_const_mul]
      rw [c31.2, c22.2, c13.2, i4', h.fourth, show ∫ y, Y y ^ 2 ∂π = ∑ i ∈ s, c i ^ 2 from i2]; ring

variable [Fintype ι]

/-- **Second and fourth moments of two outputs of a linear map.** -/
public theorem output_moments (h : Inputs π Z κ) (q r : ι → ℝ) :
    MemLp (fun y => (∑ i, q i * Z i y) * ∑ i, r i * Z i y) 2 π ∧ ∫ y, (∑ i, q i * Z i y) * ∑ i, r i * Z i y ∂π = ∑ i, q i * r i ∧
      ∫ y, ((∑ i, q i * Z i y) * ∑ i, r i * Z i y) ^ 2 ∂π = (∑ i, q i ^ 2) * ∑ i, r i ^ 2 + 2 * (∑ i, q i * r i) ^ 2 + ∑ i, (κ i - 3) * (q i ^ 2 * r i ^ 2) := by
  have pl (y) : ∑ i, (q i + r i) * Z i y = ∑ i, q i * Z i y + ∑ i, r i * Z i y := by rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have mi (y) : ∑ i, (q i - r i) * Z i y = ∑ i, q i * Z i y - ∑ i, r i * Z i y := by rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  obtain ⟨u, -, u2, u4⟩ := moments h q univ
  obtain ⟨v, -, v2, v4⟩ := moments h r univ
  obtain ⟨p, -, p2, p4⟩ := moments h (fun i => q i + r i) univ
  obtain ⟨n, -, n2, n4⟩ := moments h (fun i => q i - r i) univ
  have I2 {f : X → ℝ} (hf : MemLp f 4 π) : Integrable (fun y => f y ^ 2) π := (hf.mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)).integrable_sq
  have I4 {f : X → ℝ} (hf : MemLp f 4 π) : Integrable (fun y => f y ^ 4) π := (sq_memLp hf).integrable_sq.congr (.of_forall fun y => by ring)
  have P2 := I2 p; have N2 := I2 n; have P4 := I4 p; have N4 := I4 n; have U4 := I4 u; have V4 := I4 v
  simp only [pl] at p2 p4 P2 P4
  simp only [mi] at n2 n4 N2 N4
  have e2 (y) : (∑ i, q i * Z i y) * ∑ i, r i * Z i y = 1 / 4 * ((∑ i, q i * Z i y + ∑ i, r i * Z i y) ^ 2 - (∑ i, q i * Z i y - ∑ i, r i * Z i y) ^ 2) := by ring
  have e4 (y) : ((∑ i, q i * Z i y) * ∑ i, r i * Z i y) ^ 2 = 1 / 12 * ((∑ i, q i * Z i y + ∑ i, r i * Z i y) ^ 4 + (∑ i, q i * Z i y - ∑ i, r i * Z i y) ^ 4 - (2 * (∑ i, q i * Z i y) ^ 4 + 2 * (∑ i, r i * Z i y) ^ 4)) := by ring
  have s2 : ∑ i, (q i + r i) ^ 2 = ∑ i, q i ^ 2 + 2 * ∑ i, q i * r i + ∑ i, r i ^ 2 := by rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have d2 : ∑ i, (q i - r i) ^ 2 = ∑ i, q i ^ 2 - 2 * ∑ i, q i * r i + ∑ i, r i ^ 2 := by rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have d4 : ∑ i, (κ i - 3) * (q i + r i) ^ 4 + ∑ i, (κ i - 3) * (q i - r i) ^ 4 - (2 * ∑ i, (κ i - 3) * q i ^ 4 + 2 * ∑ i, (κ i - 3) * r i ^ 4) = 12 * ∑ i, (κ i - 3) * (q i ^ 2 * r i ^ 2) := by
    simp only [mul_sum]; rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  have int4 : Integrable (fun y => ((∑ i, q i * Z i y) * ∑ i, r i * Z i y) ^ 2) π := by
    simp only [e4]; exact ((P4.add N4).sub ((U4.const_mul 2).add (V4.const_mul 2))).const_mul _
  refine ⟨(memLp_two_iff_integrable_sq (u.1.mul v.1)).2 int4, ?_, ?_⟩
  · simp only [e2]; rw [integral_const_mul, integral_sub P2 N2, p2, n2, s2, d2]; ring
  · simp only [e4]
    rw [integral_const_mul, integral_sub (P4.fun_add N4) ((U4.const_mul 2).fun_add (V4.const_mul 2)), integral_add P4 N4, integral_add (U4.const_mul 2) (V4.const_mul 2), integral_const_mul, integral_const_mul, p4, n4, u4, v4, s2, d2]
    linarith [d4]

variable {ν : Type*} [Fintype ν]

/-- **The error of sampling a covariance matrix.** The outputs `y_a = Σ_i Q_ai z_i` have the covariances `C = Q Qᵀ`. From `m` random inputs that are independent in pairs, `C_ab` is estimated by the mean of `y_a y_b`. The mean over all pairs `a`, `b` of the mean squared error is
`((tr C)² + tr C² + Σ_i (κ_i - 3) (Σ_a Q_ai²)²) / (m N²)`. -/
public theorem covariance_sampling_error (h : Inputs π Z κ) (Q : Matrix ν ι ℝ) {m : ℕ} (hm : m ≠ 0) {x : Fin m → S → X} (hx : ∀ j, MeasurePreserving (x j) σ π) (hind : Pairwise fun i j => IndepFun (x i) (x j) σ) :
    (∑ a, ∑ b, ∫ s, ((m : ℝ)⁻¹ * ∑ j, (∑ i, Q a i * Z i (x j s)) * (∑ i, Q b i * Z i (x j s)) - (Q * Qᵀ) a b) ^ 2 ∂σ) / Fintype.card ν ^ 2 =
      ((Q * Qᵀ).trace ^ 2 + (Q * Qᵀ * (Q * Qᵀ)).trace + ∑ i, (κ i - 3) * (∑ a, Q a i ^ 2) ^ 2) / (m * Fintype.card ν ^ 2) := by
  have C (a b) : (Q * Qᵀ) a b = ∑ i, Q a i * Q b i := by simp [Matrix.mul_apply]
  have one (a b) : ∫ s, ((m : ℝ)⁻¹ * ∑ j, (∑ i, Q a i * Z i (x j s)) * (∑ i, Q b i * Z i (x j s)) - (Q * Qᵀ) a b) ^ 2 ∂σ =
      ((Q * Qᵀ) a a * (Q * Qᵀ) b b + (Q * Qᵀ) a b * (Q * Qᵀ) b a + ∑ i, (κ i - 3) * (Q a i ^ 2 * Q b i ^ 2)) / m := by
    obtain ⟨g2, g1, gs⟩ := output_moments h (Q a) (Q b)
    have := sampling_error hm hx hind g2
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul, g1, gs] at this
    rw [C a b, this, C a a, C b b, C b a, show ∑ i, Q b i * Q a i = ∑ i, Q a i * Q b i from sum_congr rfl fun i _ => mul_comm _ _]
    simp only [← pow_two]; ring
  simp only [one]
  have tr2 : (Q * Qᵀ).trace ^ 2 = ∑ a, ∑ b, (Q * Qᵀ) a a * (Q * Qᵀ) b b := by rw [Matrix.trace, pow_two, sum_mul_sum]; rfl
  have trC : (Q * Qᵀ * (Q * Qᵀ)).trace = ∑ a, ∑ b, (Q * Qᵀ) a b * (Q * Qᵀ) b a := by
    rw [Matrix.trace]; exact sum_congr rfl fun a _ => by rw [Matrix.diag_apply, Matrix.mul_apply]
  have k : ∑ i, (κ i - 3) * (∑ a, Q a i ^ 2) ^ 2 = ∑ a, ∑ b, ∑ i, (κ i - 3) * (Q a i ^ 2 * Q b i ^ 2) := by
    have t (i) : (κ i - 3) * (∑ a, Q a i ^ 2) ^ 2 = ∑ a, ∑ b, (κ i - 3) * (Q a i ^ 2 * Q b i ^ 2) := by rw [pow_two, sum_mul_sum, mul_sum]; exact sum_congr rfl fun a _ => mul_sum _ _ _
    simp only [t]
    rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm
  rw [tr2, trC, k, ← sum_add_distrib, ← sum_add_distrib, ← div_div]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib, sum_div]

omit [Fintype ι] [IsProbabilityMeasure π] in
/-- Independent standard normal inputs have fourth moment `3`. -/
public theorem Inputs.of_gaussian (meas : ∀ i, Measurable (Z i)) (indep : iIndepFun Z π) (law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) π) : Inputs π Z fun _ => 3 where
  meas := meas
  indep := indep
  memLp i := by
    have : MemLp id 4 (π.map (Z i)) := by rw [(law i).map_eq]; exact memLp_id_gaussianReal 4
    exact (memLp_map_measure_iff aestronglyMeasurable_id (meas i).aemeasurable).1 this
  mean i := by rw [(law i).integral_eq, integral_id_gaussianReal]
  second i := by
    have m0 : ∫ y, Z i y ∂π = 0 := by rw [(law i).integral_eq, integral_id_gaussianReal]
    rw [← variance_of_integral_eq_zero (meas i).aemeasurable m0, (law i).variance_eq, variance_id_gaussianReal]; simp
  fourth i := by
    have m0 : ∫ y, Z i y ∂π = 0 := by rw [(law i).integral_eq, integral_id_gaussianReal]
    rw [MatrixSumEstimate.integral_pow_of_hasGaussianLaw (law i).hasGaussianLaw m0 4, (law i).variance_eq, variance_id_gaussianReal]
    norm_num [MatrixSumEstimate.pairCount]

/-- **Equation (13).** For standard normal inputs the mean squared error of `m` samples is `((tr C)² + tr C²) / (m N²)`. -/
public theorem gaussian_covariance_sampling_error (meas : ∀ i, Measurable (Z i)) (indep : iIndepFun Z π) (law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) π) (Q : Matrix ν ι ℝ) {m : ℕ} (hm : m ≠ 0)
    {x : Fin m → S → X} (hx : ∀ j, MeasurePreserving (x j) σ π) (hind : Pairwise fun i j => IndepFun (x i) (x j) σ) :
    (∑ a, ∑ b, ∫ s, ((m : ℝ)⁻¹ * ∑ j, (∑ i, Q a i * Z i (x j s)) * (∑ i, Q b i * Z i (x j s)) - (Q * Qᵀ) a b) ^ 2 ∂σ) / Fintype.card ν ^ 2 =
      ((Q * Qᵀ).trace ^ 2 + (Q * Qᵀ * (Q * Qᵀ)).trace) / (m * Fintype.card ν ^ 2) := by
  simpa using covariance_sampling_error (Inputs.of_gaussian meas indep law) Q hm hx hind

end

end AISafetyAtlas.Learning.SamplingError

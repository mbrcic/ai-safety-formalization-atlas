module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# A short summary of a function, for a question that is drawn later

You know a function `g`. Later a random function `f` is drawn, and you are asked for the mean of `f g` over the inputs. How much do you have to keep about `g`? The law of `f` is known, but `f` itself is not.

* `exists_sketch` -- **`m` numbers are enough for a mean squared error of at most `1 / (m + 1)`** of the mean size of `f` times the size of `g`. The numbers are inner products of `g` with functions that depend on the law of `f` only.
* `exists_sketch_lt` -- the same in the form of Theorem 3.1 of the source: below `ε²` with at most `⌈1 / ε²⌉` numbers, wherever the bound is positive.
* `exists_finite_sketch` -- **`3 m` bits are enough**, together with the size of `g`, for a mean squared error of at most `2 / (m + 1)`.
* `exists_list_sketch` -- **one list of functions serves every length `m`, and the mean squared errors for `m = 0, 1, 2, …` add up to at most the mean size of `f` times the size of `g`.** `exists_list` is the same for a form with a finite trace.
* `exists_top_directions` -- the reason: a symmetric form without negative values and with a trace of at most `t` has at most `m` directions with a weight above `t / (m + 1)`.

## Why

The mean squared error of dropping a part `v` of `g` is a quadratic form in `v`, and its trace is the mean size of `f`. A form with a finite trace is a compact operator, so Mathlib's spectral theorem gives eigenfunctions, and nothing outside the span of the largest ones has more weight.

For the bits, the `m` numbers of a function of size `1` lie in a ball. An error in one of them costs its eigenvalue. So the ball has to be covered by ellipsoids that are thin only where the eigenvalue is large. The eigenvalues add up to at most the trace, so by volume `8 ^ m` ellipsoids are enough.

## Scope

* `f` is any random function that is square integrable on inputs and draws together, and `g` any square integrable function, on any probability space of inputs.
* The size of `g` is not counted in the bits. No finite number of sketches can serve all `g` without it, since `g` may be multiplied by any number.
* The theorems count what is kept. They do not say how much work it takes to find the functions.

## Provenance

This is the sketching theorem of J. Hilton's note "Deductive estimation for random halfspace intersections" (Alignment Research Center, 2025, Theorem 3.1), which is stated there informally and proved in finite dimension. The note counts bits, up to a constant, and its proof counts eigenvectors.
The step from numbers to bits is the usual volume bound for the covering of an ellipsoid. The sum over all lengths is Section 3.1 of A. Basu and others, "Outperforming Monte Carlo in the average case using mechanistic estimators" (Alignment Research Center, 2026), which has functions with the values `±1` on a finite set.
-/

namespace AISafetyAtlas.Learning.Sketch

open MeasureTheory Finset Module.End
open scoped RealInnerProductSpace

/-! ### Which directions to keep -/

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A symmetric form without negative values. What it weighs along orthonormal directions adds up to at most `t`, so its trace is at most `t`. -/
public structure Traced (T : H →L[ℝ] H) (t : ℝ) : Prop where
  symm : ∀ x y, ⟪x, T y⟫ = ⟪T x, y⟫
  nonneg : ∀ x, 0 ≤ ⟪x, T x⟫
  trace_le : ∀ (n : ℕ) (v : Fin n → H), Orthonormal ℝ v → ∑ i, ⟪v i, T (v i)⟫ ≤ t

private theorem Traced.sq_le {T : H →L[ℝ] H} {t : ℝ} (h : Traced T t) (y : H) : ‖T y‖ ^ 2 ≤ ‖T‖ * ⟪y, T y⟫ := by
  rcases (norm_nonneg T).eq_or_lt with z | pos
  · have : T = 0 := norm_eq_zero.1 z.symm
    simp [this]
  set a := T y with ha
  have b : ⟪a, T a⟫ ≤ ‖T‖ * ‖a‖ ^ 2 := (real_inner_le_norm _ _).trans (by nlinarith [T.le_opNorm a, norm_nonneg a])
  have n := h.nonneg (y - ‖T‖⁻¹ • a)
  have e : ⟪y - ‖T‖⁻¹ • a, T (y - ‖T‖⁻¹ • a)⟫ = ⟪y, a⟫ - 2 * ‖T‖⁻¹ * ‖a‖ ^ 2 + ‖T‖⁻¹ ^ 2 * ⟪a, T a⟫ := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h.symm y a, ← ha, real_inner_self_eq_norm_sq]; ring
  rw [e] at n
  have : ‖T‖⁻¹ ^ 2 * ⟪a, T a⟫ ≤ ‖T‖⁻¹ * ‖a‖ ^ 2 := by
    calc _ ≤ ‖T‖⁻¹ ^ 2 * (‖T‖ * ‖a‖ ^ 2) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by field_simp
  have k : ‖T‖⁻¹ * ‖a‖ ^ 2 ≤ ⟪y, a⟫ := by linarith
  calc ‖a‖ ^ 2 = ‖T‖ * (‖T‖⁻¹ * ‖a‖ ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left k pos.le

/-- What is left of `x` when its parts along the directions `v` are taken away. -/
private noncomputable def rest {n : ℕ} (v : Fin n → H) (x : H) : H := x - ∑ i, ⟪v i, x⟫ • v i

private theorem inner_rest {n : ℕ} {v : Fin n → H} (hv : Orthonormal ℝ v) (x : H) (j : Fin n) : ⟪v j, rest v x⟫ = 0 := by
  rw [rest, inner_sub_right, hv.inner_right_fintype, sub_self]

private theorem norm_rest_le {n : ℕ} {v : Fin n → H} (hv : Orthonormal ℝ v) (x : H) : ‖rest v x‖ ≤ ‖x‖ := by
  have : ⟪rest v x, ∑ i, ⟪v i, x⟫ • v i⟫ = 0 := by
    rw [inner_sum]; exact sum_eq_zero fun i _ => by rw [real_inner_smul_right, real_inner_comm (v i) (rest v x), inner_rest hv, mul_zero]
  have e : ‖x‖ ^ 2 = ‖rest v x‖ ^ 2 + ‖∑ i, ⟪v i, x⟫ • v i‖ ^ 2 := by
    conv_lhs => rw [← sub_add_cancel x (∑ i, ⟪v i, x⟫ • v i)]
    rw [norm_add_sq_real]; change ‖rest v x‖ ^ 2 + 2 * ⟪rest v x, _⟫ + _ = _; rw [this]; ring
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖∑ i, ⟪v i, x⟫ • v i‖]) (norm_nonneg _)

private theorem snoc_orthonormal {n : ℕ} {v : Fin n → H} (hv : Orthonormal ℝ v) {g : H} (g1 : ‖g‖ = 1) (hg : ∀ i, ⟪v i, g⟫ = 0) : Orthonormal ℝ (Fin.snoc v g : Fin (n + 1) → H) := by
  constructor
  · intro i; refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using g1
    · simpa using hv.1 i
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · exact fun h => absurd rfl h
    · intro _; simpa [real_inner_comm] using hg j
    · intro _; simpa using hg i
    · intro ne; simpa using hv.2 fun e => ne (by rw [e])

private theorem rank_one (a b : H) : (innerSL ℝ a).smulRight b ∈ compactOperator (RingHom.id ℝ) H H := by
  have : IsCompactOperator (ContinuousLinearMap.toSpanSingleton ℝ b) := by
    refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).2 ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds _ one_pos, _, (isCompact_closedBall (0 : ℝ) 1).image (ContinuousLinearMap.toSpanSingleton ℝ b).continuous, subset_rfl⟩
  exact this.comp_clm (innerSL ℝ a)

private theorem Traced.isCompact [CompleteSpace H] {T : H →L[ℝ] H} {t : ℝ} (h : Traced T t) : IsCompactOperator T := by
  let R : Set ℝ := {s | ∃ (n : ℕ) (v : Fin n → H), Orthonormal ℝ v ∧ ∑ i, ⟪v i, T (v i)⟫ = s}
  have bd : BddAbove R := ⟨t, by rintro _ ⟨n, v, hv, rfl⟩; exact h.trace_le n v hv⟩
  have ne : R.Nonempty := ⟨0, 0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, by simp⟩
  have ex (δ : ℝ) (hδ : 0 < δ) : ∃ (n : ℕ) (v : Fin n → H), Orthonormal ℝ v ∧ ∀ g, (∀ i, ⟪v i, g⟫ = 0) → ⟪g, T g⟫ ≤ δ * ‖g‖ ^ 2 := by
    obtain ⟨_, ⟨n, v, hv, rfl⟩, hs⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup R) hδ)
    refine ⟨n, v, hv, fun g hg => ?_⟩
    rcases eq_or_ne g 0 with rfl | g0
    · simp
    have n0 : 0 < ‖g‖ := norm_pos_iff.2 g0
    have := le_csSup bd ⟨n + 1, _, snoc_orthonormal hv (g := ‖g‖⁻¹ • g) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']) (fun i => by rw [real_inner_smul_right, hg, mul_zero]), rfl⟩
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, map_smul, real_inner_smul_left, real_inner_smul_right] at this
    have k : ‖g‖⁻¹ * (‖g‖⁻¹ * ⟪g, T g⟫) ≤ δ := by linarith
    calc ⟪g, T g⟫ = (‖g‖⁻¹ * (‖g‖⁻¹ * ⟪g, T g⟫)) * ‖g‖ ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right k (sq_nonneg _)
  choose n v hv small using fun j : ℕ => ex (1 / (j + 1)) (by positivity)
  let F : ℕ → H →L[ℝ] H := fun j => ∑ i, (innerSL ℝ (v j i)).smulRight (T (v j i))
  have Fa (j x) : F j x = ∑ i, ⟪v j i, x⟫ • T (v j i) := by simp [F]
  have diff (j x) : (T - F j) x = T (rest (v j) x) := by simp [Fa, rest, map_sum]
  refine isCompactOperator_of_tendsto (F := F) (l := Filter.atTop) ?_ (Filter.Eventually.of_forall fun j => ?_)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have b (j : ℕ) : ‖F j - T‖ ≤ √(‖T‖ * (1 / (j + 1))) := by
      rw [norm_sub_rev]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      rw [diff]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      refine (h.sq_le _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((small j _ (inner_rest (hv j) x)).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_rest_le (hv j) x) 2) (by positivity)
    refine squeeze_zero (fun _ => norm_nonneg _) b ?_
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ‖T‖).sqrt
    simpa using this
  · exact Submodule.sum_mem (compactOperator (RingHom.id ℝ) H H) fun i _ => rank_one (v j i) (T (v j i))

private theorem Traced.exists_eigenvector [CompleteSpace H] {T : H →L[ℝ] H} (hT : IsCompactOperator T) (symm : ∀ x y, ⟪x, T y⟫ = ⟪T x, y⟫) (nonneg : ∀ x, 0 ≤ ⟪x, T x⟫) {c : ℝ} (hc : 0 ≤ c) {g : H} (hg : c * ‖g‖ ^ 2 < ⟪g, T g⟫) :
    ∃ (ρ : ℝ) (x : H), c < ρ ∧ ‖x‖ = 1 ∧ T x = ρ • x := by
  have sa : (T : H →ₗ[ℝ] H).IsSymmetric := fun x y => (symm x y).symm
  have big : c < ‖T‖ := by
    by_contra k
    have := (real_inner_le_norm g (T g)).trans (mul_le_mul_of_nonneg_left (T.le_opNorm g) (norm_nonneg g))
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 k) (sq_nonneg ‖g‖)]
  have r := T.spectralRadius_eq_nnnorm sa.isSelfAdjoint
  let c' : NNReal := ⟨c, hc⟩
  have big' : c' < ‖T‖₊ := big
  have lt : (c' : ENNReal) < spectralRadius ℝ T := by rw [r]; exact ENNReal.coe_lt_coe.2 big'
  rw [spectralRadius] at lt
  obtain ⟨k, hk⟩ := lt_iSup_iff.1 lt
  obtain ⟨hs, hk⟩ := lt_iSup_iff.1 hk
  have hk : c' < ‖k‖₊ := ENNReal.coe_lt_coe.1 hk
  have hk : c < |k| := hk
  have k0 : k ≠ 0 := fun e => by rw [e, abs_zero] at hk; linarith
  have ev := (hT.hasEigenvalue_iff_mem_spectrum k0).2 hs
  have kn : 0 ≤ k := eigenvalue_nonneg_of_nonneg ev nonneg
  obtain ⟨x, hx⟩ := ev.exists_hasEigenvector
  have x0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx.2
  refine ⟨k, ‖x‖⁻¹ • x, by rwa [abs_of_nonneg kn] at hk, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ x0], ?_⟩
  rw [map_smul, smul_comm]; congr 1; exact hx.apply_eq_smul

/-- **Few directions have much weight.** At most `m` orthonormal eigenvectors have an eigenvalue above `t / (m + 1)`, and what is orthogonal to them weighs at most that much. -/
public theorem exists_top_directions [CompleteSpace H] {T : H →L[ℝ] H} {t : ℝ} (h : Traced T t) (m : ℕ) : ∃ (r : ℕ) (e : Fin r → H) (ρ : Fin r → ℝ), r ≤ m ∧ Orthonormal ℝ e ∧ (∀ j, t / (m + 1) < ρ j ∧ T (e j) = ρ j • e j) ∧
    ∀ g, (∀ j, ⟪e j, g⟫ = 0) → ⟪g, T g⟫ ≤ t / (m + 1) * ‖g‖ ^ 2 := by
  have t0 : 0 ≤ t := by simpa using h.trace_le 0 Fin.elim0 ⟨fun i => i.elim0, fun i => i.elim0⟩
  have mp : (0 : ℝ) < m + 1 := by positivity
  set c := t / (m + 1) with hc
  have c0 : 0 ≤ c := by positivity
  let P : ℕ → Prop := fun r => ∃ (e : Fin r → H) (ρ : Fin r → ℝ), Orthonormal ℝ e ∧ ∀ j, c < ρ j ∧ T (e j) = ρ j • e j
  have few (r : ℕ) (hr : P r) : r ≤ m := by
    obtain ⟨e, ρ, he, hρ⟩ := hr
    by_contra k
    have k : m + 1 ≤ r := by omega
    have r0 : 0 < r := by omega
    have : Nonempty (Fin r) := ⟨⟨0, r0⟩⟩
    have s := h.trace_le r e he
    have s' : ∑ _i : Fin r, c < ∑ i, ⟪e i, T (e i)⟫ := sum_lt_sum_of_nonempty univ_nonempty fun i _ => by
      rw [(hρ i).2, real_inner_smul_right, real_inner_self_eq_norm_sq, he.1 i]; simpa using (hρ i).1
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s'
    have : (m + 1 : ℝ) * c ≤ r * c := mul_le_mul_of_nonneg_right (by exact_mod_cast k) c0
    have e : (m + 1 : ℝ) * c = t := by rw [hc]; field_simp
    linarith
  classical
  have z : P 0 := ⟨Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  have mx := Nat.findGreatest_spec (P := P) (Nat.zero_le m) z
  have no : ¬ P (Nat.findGreatest P m + 1) := fun k => by have := Nat.le_findGreatest (few _ k) k; omega
  revert no mx; generalize Nat.findGreatest P m = r
  intro mx no
  have rm := few r mx
  obtain ⟨e, ρ, he, hρ⟩ := mx
  refine ⟨r, e, ρ, rm, he, hρ, fun g hg => ?_⟩
  by_contra k
  let D : H →L[ℝ] H := T - ∑ i, (innerSL ℝ (e i)).smulRight (T (e i))
  have Da (x) : D x = T (rest e x) := by simp [D, rest, map_sum]
  have orth (x y) : ⟪rest e x, T (∑ i, ⟪e i, y⟫ • e i)⟫ = 0 := by
    rw [map_sum, inner_sum]; refine sum_eq_zero fun i _ => ?_
    rw [map_smul, (hρ i).2, real_inner_smul_right, real_inner_smul_right, real_inner_comm (e i) (rest e x), inner_rest he, mul_zero, mul_zero]
  have Di (x y) : ⟪x, D y⟫ = ⟪rest e x, T (rest e y)⟫ := by
    have := orth y x
    have e1 : x = rest e x + ∑ i, ⟪e i, x⟫ • e i := (sub_add_cancel x _).symm
    rw [Da]; conv_lhs => rw [e1, inner_add_left, h.symm (∑ i, ⟪e i, x⟫ • e i), real_inner_comm (rest e y), this, add_zero]
  have Dc : IsCompactOperator D := (compactOperator (RingHom.id ℝ) H H).sub_mem h.isCompact (Submodule.sum_mem _ fun i _ => rank_one (e i) (T (e i)))
  obtain ⟨σ, x, hσ, x1, hx⟩ := Traced.exists_eigenvector Dc (fun x y => by rw [Di, ← real_inner_comm (D x) y, Di, h.symm, real_inner_comm]) (fun x => by rw [Di]; exact h.nonneg _) c0 (g := g) (by
    have : rest e g = g := by simp [rest, hg]
    rw [Di, this]; exact not_le.1 k)
  have σ0 : σ ≠ 0 := (c0.trans_lt hσ).ne'
  have ox (i) : ⟪e i, x⟫ = 0 := by
    have : σ * ⟪e i, x⟫ = 0 := by
      rw [← real_inner_smul_right, ← hx, Da, h.symm, (hρ i).2, real_inner_smul_left, inner_rest he, mul_zero]
    exact (mul_eq_zero.1 this).resolve_left σ0
  have rx : rest e x = x := by simp [rest, ox]
  refine no ⟨Fin.snoc e x, Fin.snoc ρ σ, snoc_orthonormal he x1 ox, fun j => Fin.lastCases ?_ (fun j => ?_) j⟩
  · simp only [Fin.snoc_last]; exact ⟨hσ, by rw [← hx, Da, rx]⟩
  · simpa only [Fin.snoc_castSucc] using hρ j
end


/-! ### One simplification -/

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → X → ℝ}

omit [IsProbabilityMeasure π] in
private theorem inner_eq (g g' : Lp ℝ 2 π) : ⟪g, g'⟫ = ∫ x, g x * g' x ∂π := by
  rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

omit [IsProbabilityMeasure π] in
private theorem norm_sq_eq (g : Lp ℝ 2 π) : ‖g‖ ^ 2 = ∫ x, g x ^ 2 ∂π := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]; simp only [pow_two]

private theorem ae_memLp (hf : MemLp (Function.uncurry f) 2 (μ.prod π)) (m : Measurable (Function.uncurry f)) : ∀ᵐ ω ∂μ, MemLp (f ω) 2 π := by
  filter_upwards [hf.integrable_sq.prod_right_ae] with ω hω
  exact (memLp_two_iff_integrable_sq (m.comp measurable_prodMk_left).aestronglyMeasurable).2 hω

omit [IsProbabilityMeasure π] in
private theorem norm_toLp_sq {g : X → ℝ} (g2 : MemLp g 2 π) : ‖g2.toLp‖ ^ 2 = ∫ x, g x ^ 2 ∂π := by
  rw [norm_sq_eq]; exact integral_congr_ae (by filter_upwards [g2.coeFn_toLp] with x hx; rw [hx])

omit [IsProbabilityMeasure π] in
private theorem inner_toLp {g : X → ℝ} (g2 : MemLp g 2 π) (h : Lp ℝ 2 π) : ⟪g2.toLp, h⟫ = ∫ x, g x * h x ∂π := by
  rw [inner_eq]; exact integral_congr_ae (by filter_upwards [g2.coeFn_toLp] with x hx; rw [hx])

private theorem mean_memLp (hf : MemLp (Function.uncurry f) 2 (μ.prod π)) (m : Measurable (Function.uncurry f)) (g : Lp ℝ 2 π) : MemLp (fun ω => ∫ x, f ω x * g x ∂π) 2 μ ∧
    ∫ ω, (∫ x, f ω x * g x ∂π) ^ 2 ∂μ ≤ (∫ ω, ∫ x, f ω x ^ 2 ∂π ∂μ) * ‖g‖ ^ 2 := by
  have ms : Measurable fun ω => ∫ x, f ω x * g x ∂π := (StronglyMeasurable.integral_prod_right (m.mul ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)).stronglyMeasurable).measurable
  have i := hf.integrable_sq.integral_prod_left
  have b : ∀ᵐ ω ∂μ, (∫ x, f ω x * g x ∂π) ^ 2 ≤ (∫ x, f ω x ^ 2 ∂π) * ‖g‖ ^ 2 := by
    filter_upwards [ae_memLp hf m] with ω hω
    rw [← inner_toLp hω, ← norm_toLp_sq hω, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have i2 : Integrable (fun ω => (∫ x, f ω x * g x ∂π) ^ 2) μ := Integrable.mono' (i.mul_const (‖g‖ ^ 2)) (ms.pow_const 2).aestronglyMeasurable (by
    filter_upwards [b] with ω hω; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
  exact ⟨(memLp_two_iff_integrable_sq ms.aestronglyMeasurable).2 i2, (integral_mono_ae i2 (i.mul_const _) b).trans (le_of_eq (integral_mul_const _ _))⟩

/-- The inner product with `f`, as a map to random numbers. -/
private noncomputable def answer (hf : MemLp (Function.uncurry f) 2 (μ.prod π)) (m : Measurable (Function.uncurry f)) : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 μ := by
  refine LinearMap.mkContinuous ⟨⟨fun g => (mean_memLp hf m g).1.toLp, fun g g' => ?_⟩, fun c g => ?_⟩ √(∫ ω, ∫ x, f ω x ^ 2 ∂π ∂μ) fun g => ?_
  · rw [← MemLp.toLp_add]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 ?_
    filter_upwards [ae_memLp hf m] with ω hω
    have i1 : Integrable (fun x => f ω x * g x) π := hω.integrable_mul (Lp.memLp g)
    have i2 : Integrable (fun x => f ω x * g' x) π := hω.integrable_mul (Lp.memLp g')
    rw [Pi.add_apply, ← integral_add i1 i2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add g g'] with y hy
    rw [hy, Pi.add_apply]; ring
  · change (mean_memLp hf m (c • g)).1.toLp = c • (mean_memLp hf m g).1.toLp
    rw [← MemLp.toLp_const_smul]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 (.of_forall fun ω => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c g] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul]; ring
  · change ‖(mean_memLp hf m g).1.toLp‖ ≤ _
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_toLp_sq, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)]
    exact (mean_memLp hf m g).2

private theorem inner_answer (hf : MemLp (Function.uncurry f) 2 (μ.prod π)) (m : Measurable (Function.uncurry f)) (g g' : Lp ℝ 2 π) :
    ⟪answer hf m g, answer hf m g'⟫ = ∫ ω, (∫ x, f ω x * g x ∂π) * (∫ x, f ω x * g' x ∂π) ∂μ := by
  rw [inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [(mean_memLp hf m g).1.coeFn_toLp, (mean_memLp hf m g').1.coeFn_toLp] with ω h1 h2
  change ((mean_memLp hf m g).1.toLp : Ω → ℝ) ω * ((mean_memLp hf m g').1.toLp : Ω → ℝ) ω = _
  rw [h1, h2]

/-- The mean squared inner product with `f`, as a form. -/
private noncomputable def form (hf : MemLp (Function.uncurry f) 2 (μ.prod π)) (m : Measurable (Function.uncurry f)) : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π := (answer hf m).adjoint ∘L answer hf m

private theorem inner_form (hf : MemLp (Function.uncurry f) 2 (μ.prod π)) (m : Measurable (Function.uncurry f)) (g g' : Lp ℝ 2 π) :
    ⟪g, form hf m g'⟫ = ∫ ω, (∫ x, f ω x * g x ∂π) * (∫ x, f ω x * g' x ∂π) ∂μ := by
  rw [form, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, inner_answer]

private theorem traced_form (hf : MemLp (Function.uncurry f) 2 (μ.prod π)) (m : Measurable (Function.uncurry f)) : Traced (form hf m) (∫ ω, ∫ x, f ω x ^ 2 ∂π ∂μ) where
  symm x y := by rw [inner_form, real_inner_comm, inner_form]; exact integral_congr_ae (.of_forall fun ω => mul_comm _ _)
  nonneg x := by rw [inner_form]; exact integral_nonneg fun ω => mul_self_nonneg _
  trace_le n v hv := by
    have i (j : Fin n) : Integrable (fun ω => (∫ x, f ω x * v j x ∂π) * (∫ x, f ω x * v j x ∂π)) μ := (mean_memLp hf m _).1.integrable_mul (mean_memLp hf m _).1
    simp only [inner_form]
    rw [← integral_finsetSum _ fun j _ => i j]
    refine integral_mono_ae (integrable_finsetSum _ fun j _ => i j) hf.integrable_sq.integral_prod_left ?_
    filter_upwards [ae_memLp hf m] with ω hω
    have b := hv.sum_inner_products_le (x := hω.toLp) (s := univ)
    have e (j) : ⟪v j, hω.toLp⟫ = ∫ x, f ω x * v j x ∂π := by rw [real_inner_comm, inner_toLp]
    simp only [e, Real.norm_eq_abs, sq_abs, norm_toLp_sq] at b
    simpa only [← pow_two] using b

/-- The two parts of the error: what is dropped, and what is wrong in the numbers that are kept. -/
private theorem error_eq (hf : MemLp (Function.uncurry f) 2 (μ.prod π)) (m : Measurable (Function.uncurry f)) {r : ℕ} {e : Fin r → Lp ℝ 2 π} (he : Orthonormal ℝ e) {ρ : Fin r → ℝ} (hρ : ∀ j, form hf m (e j) = ρ j • e j)
    (g : Lp ℝ 2 π) (c : Fin r → ℝ) : ∫ ω, (∫ x, f ω x * (g - ∑ j, c j • e j : Lp ℝ 2 π) x ∂π) ^ 2 ∂μ =
      ⟪g - ∑ j, ⟪e j, g⟫ • e j, form hf m (g - ∑ j, ⟪e j, g⟫ • e j)⟫ + ∑ j, ρ j * (⟪e j, g⟫ - c j) ^ 2 := by
  set v := g - ∑ j, ⟪e j, g⟫ • e j with hv
  set w := ∑ j, (⟪e j, g⟫ - c j) • e j with hw
  have o (j) : ⟪e j, v⟫ = 0 := inner_rest he g j
  have e1 : g - ∑ j, c j • e j = v + w := by simp only [hv, hw, sub_smul, sum_sub_distrib]; abel
  have Tw : form hf m w = ∑ j, ((⟪e j, g⟫ - c j) * ρ j) • e j := by simp only [hw, map_sum, map_smul, hρ, smul_smul]
  have a : ⟪v, form hf m w⟫ = 0 := by
    rw [Tw, inner_sum]; exact sum_eq_zero fun j _ => by rw [real_inner_smul_right, real_inner_comm (e j) v, o, mul_zero]
  have b : ⟪w, form hf m v⟫ = 0 := by rw [(traced_form hf m).symm, real_inner_comm, a]
  have c' : ⟪w, form hf m w⟫ = ∑ j, ρ j * (⟪e j, g⟫ - c j) ^ 2 := by
    rw [Tw, hw, he.inner_sum]; exact sum_congr rfl fun j _ => by simp only [conj_trivial]; ring
  have : ∫ ω, (∫ x, f ω x * (v + w : Lp ℝ 2 π) x ∂π) ^ 2 ∂μ = ⟪v + w, form hf m (v + w)⟫ := by rw [inner_form]; simp only [pow_two]
  rw [e1, this, map_add, inner_add_left, inner_add_right, inner_add_right, a, b, c']; ring

omit [IsProbabilityMeasure π] in
private theorem coe_combination {r : ℕ} (e : Fin r → Lp ℝ 2 π) (c : Fin r → ℝ) : (∑ j, c j • e j : Lp ℝ 2 π) =ᵐ[π] fun x => ∑ j, c j * e j x := by
  have h : ∀ᵐ x ∂π, ∀ j, (c j • e j : Lp ℝ 2 π) x = c j * e j x := ae_all_iff.2 fun j => by
    filter_upwards [Lp.coeFn_smul (c j) (e j)] with x hx; rw [hx, Pi.smul_apply, smul_eq_mul]
  filter_upwards [Lp.coeFn_finsetSum univ fun j => c j • e j, h] with x h1 h2
  rw [h1, Finset.sum_apply]; exact sum_congr rfl fun j _ => h2 j

/-- The error for functions instead of classes of functions. -/
private theorem error_toLp (hf : MemLp (Function.uncurry f) 2 (μ.prod π)) (m : Measurable (Function.uncurry f)) {r : ℕ} (e : Fin r → Lp ℝ 2 π) {g : X → ℝ} (g2 : MemLp g 2 π) (c : Fin r → ℝ) :
    ∫ ω, (∫ x, f ω x * g x ∂π - ∫ x, f ω x * ∑ j, c j * e j x ∂π) ^ 2 ∂μ = ∫ ω, (∫ x, f ω x * (g2.toLp - ∑ j, c j • e j : Lp ℝ 2 π) x ∂π) ^ 2 ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [ae_memLp hf m] with ω hω
  have s2 : MemLp (fun x => ∑ j, c j * e j x) 2 π := memLp_finsetSum _ fun j _ => (Lp.memLp (e j)).const_mul (c j)
  have i1 : Integrable (fun x => f ω x * g x) π := hω.integrable_mul g2
  have i2 : Integrable (fun x => f ω x * ∑ j, c j * e j x) π := hω.integrable_mul s2
  rw [← integral_sub i1 i2]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub g2.toLp (∑ j, c j • e j), g2.coeFn_toLp, coe_combination e c] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]; ring

/-- **One simplification, for any random function.** Before `g` is known, at most `m` orthonormal functions are chosen from the law of `f` alone. The inner products of `g` with them are enough to give the inner product of `g` with `f`, with a mean squared error of at most `1 / (m + 1)` of the mean
size of `f` times the size of `g`. -/
public theorem exists_sketch (m : Measurable (Function.uncurry f)) (hf : MemLp (Function.uncurry f) 2 (μ.prod π)) (n : ℕ) :
    ∃ (r : ℕ) (e : Fin r → X → ℝ), r ≤ n ∧ (∀ j, Measurable (e j) ∧ MemLp (e j) 2 π) ∧ (∀ i j, ∫ x, e i x * e j x ∂π = if i = j then 1 else 0) ∧ ∀ g, MemLp g 2 π →
      ∫ ω, (∫ x, f ω x * g x ∂π - ∫ x, f ω x * ∑ j, (∫ y, e j y * g y ∂π) * e j x ∂π) ^ 2 ∂μ ≤ (∫ ω, ∫ x, f ω x ^ 2 ∂π ∂μ) / (n + 1) * ∫ x, g x ^ 2 ∂π := by
  obtain ⟨r, e, ρ, hr, he, hρ, small⟩ := exists_top_directions (traced_form hf m) n
  refine ⟨r, fun j => e j, hr, fun j => ⟨(Lp.stronglyMeasurable _).measurable, Lp.memLp _⟩, fun i j => by rw [← inner_eq]; exact orthonormal_iff_ite.1 he i j, fun g g2 => ?_⟩
  have c (j) : ∫ y, e j y * g y ∂π = ⟪e j, g2.toLp⟫ := by rw [real_inner_comm, inner_toLp]; exact integral_congr_ae (.of_forall fun y => mul_comm _ _)
  simp only [c]
  rw [error_toLp hf m e g2, error_eq hf m he (fun j => (hρ j).2)]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sum_const_zero, add_zero]
  refine (small _ (inner_rest he _)).trans ?_
  rw [← norm_toLp_sq g2]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_rest_le he _) 2) ?_
  exact div_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _) (by positivity)

/-! ### One list of functions for every length -/

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Take the heaviest direction `v` out of the form `T`. -/
private noncomputable def takeOut (T : H →L[ℝ] H) (v : H) : H →L[ℝ] H := T - ‖T‖ • (innerSL ℝ v).smulRight v

private theorem takeOut_apply (T : H →L[ℝ] H) (v x : H) : takeOut T v x = T x - (‖T‖ * ⟪v, x⟫) • v := by simp [takeOut, smul_smul]

/-- A compact form without negative values. -/
private structure Good (T : H →L[ℝ] H) : Prop where
  compact : IsCompactOperator T
  symm : ∀ x y, ⟪x, T y⟫ = ⟪T x, y⟫
  nonneg : ∀ x, 0 ≤ ⟪x, T x⟫

/-- A heaviest direction: an eigenvector for the norm. It is zero if the form is. -/
private theorem Good.exists_top [CompleteSpace H] {T : H →L[ℝ] H} (h : Good T) : ∃ v, T v = ‖T‖ • v ∧ (T = 0 ∧ v = 0 ∨ T ≠ 0 ∧ ‖v‖ = 1) := by
  rcases eq_or_ne T 0 with rfl | T0
  · exact ⟨0, by simp, .inl ⟨rfl, rfl⟩⟩
  have : Nontrivial H := by
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 T0
    exact ⟨x, 0, fun e => hx (by simp [e])⟩
  have sa : (T : H →ₗ[ℝ] H).IsSymmetric := fun x y => (h.symm x y).symm
  have r := T.spectralRadius_eq_nnnorm sa.isSelfAdjoint
  have n0 : ‖T‖ ≠ 0 := norm_ne_zero_iff.2 T0
  have ne : (spectrum ℝ T).Nonempty := by
    by_contra k
    rw [Set.not_nonempty_iff_eq_empty] at k
    rw [spectralRadius, k] at r
    simp only [Set.mem_empty_iff_false, not_false_eq_true, iSup_neg, ENNReal.bot_eq_zero, iSup_const] at r
    exact n0 (by simpa using r.symm)
  obtain ⟨k, hs, hk⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty ne
  rw [r] at hk
  have hk : |k| = ‖T‖ := congrArg NNReal.toReal (ENNReal.coe_inj.1 hk)
  have k0 : k ≠ 0 := fun e => n0 (by rw [← hk, e, abs_zero])
  have ev := (h.compact.hasEigenvalue_iff_mem_spectrum k0).2 hs
  rw [abs_of_nonneg (eigenvalue_nonneg_of_nonneg ev h.nonneg)] at hk
  obtain ⟨x, hx⟩ := ev.exists_hasEigenvector
  have x0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx.2
  refine ⟨‖x‖⁻¹ • x, ?_, .inr ⟨T0, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ x0]⟩⟩
  rw [map_smul, smul_comm, ← hk]; congr 1; exact hx.apply_eq_smul

private theorem Good.takeOut {T : H →L[ℝ] H} (h : Good T) {v : H} (e : T v = ‖T‖ • v) (u : T = 0 ∧ v = 0 ∨ T ≠ 0 ∧ ‖v‖ = 1) : Good (takeOut T v) := by
  have sy : ∀ x y, ⟪x, Sketch.takeOut T v y⟫ = ⟪Sketch.takeOut T v x, y⟫ := fun x y => by
    simp only [takeOut_apply, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h.symm x y, real_inner_comm x v]; ring
  refine ⟨(compactOperator (RingHom.id ℝ) H H).sub_mem h.compact (Submodule.smul_mem _ _ (rank_one v v)), sy, fun x => ?_⟩
  rcases u with ⟨rfl, rfl⟩ | ⟨-, v1⟩
  · simp [takeOut_apply]
  have n := h.nonneg (x - ⟪v, x⟫ • v)
  have a : ⟪v, T x⟫ = ‖T‖ * ⟪v, x⟫ := by rw [h.symm, e, real_inner_smul_left]
  have : ⟪x, Sketch.takeOut T v x⟫ = ⟪x - ⟪v, x⟫ • v, T (x - ⟪v, x⟫ • v)⟫ := by
    simp only [takeOut_apply, map_sub, map_smul, e, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, a, real_inner_self_eq_norm_sq, v1, real_inner_comm x v]; ring
  rwa [this]

/-- **The heaviest directions, one after the other.** One list of pairwise orthogonal directions, each of size one or zero, serves every length. They are eigenvectors of the form, and `c 0 ≥ c 1 ≥ …` are the eigenvalues. What the form weighs without the first `m` directions is at most `c m` times the size, and the numbers `c m` add up to at most the trace. -/
public theorem exists_list [CompleteSpace H] {T : H →L[ℝ] H} {t : ℝ} (h : Traced T t) :
    ∃ (v : ℕ → H) (c : ℕ → ℝ), (∀ i, v i = 0 ∨ ‖v i‖ = 1) ∧ (Pairwise fun i j => ⟪v i, v j⟫ = 0) ∧ (∀ i, T (v i) = c i • v i) ∧ Antitone c ∧ (∀ m, 0 ≤ c m) ∧ (∀ M, ∑ m ∈ range M, c m ≤ t) ∧
      ∀ m g, ⟪g - ∑ i ∈ range m, ⟪v i, g⟫ • v i, T (g - ∑ i ∈ range m, ⟪v i, g⟫ • v i)⟫ ≤ c m * ‖g‖ ^ 2 := by
  classical
  let next : {D : H →L[ℝ] H // Good D} → {D : H →L[ℝ] H // Good D} := fun D => ⟨takeOut D.1 D.2.exists_top.choose, D.2.takeOut D.2.exists_top.choose_spec.1 D.2.exists_top.choose_spec.2⟩
  let D : ℕ → {D : H →L[ℝ] H // Good D} := fun n => next^[n] ⟨T, h.isCompact, h.symm, h.nonneg⟩
  let v : ℕ → H := fun n => (D n).2.exists_top.choose
  have D0 : (D 0).1 = T := rfl
  have Ds (n) : (D (n + 1)).1 = takeOut (D n).1 (v n) := by simp only [D, Function.iterate_succ_apply']; rfl
  have ev (n) : (D n).1 (v n) = ‖(D n).1‖ • v n := (D n).2.exists_top.choose_spec.1
  have un (n) : (D n).1 = 0 ∧ v n = 0 ∨ (D n).1 ≠ 0 ∧ ‖v n‖ = 1 := (D n).2.exists_top.choose_spec.2
  -- directions that are out stay out
  have kill (j n : ℕ) : (D (j + 1 + n)).1 (v j) = 0 := by
    induction n with
    | zero =>
      rw [add_zero, Ds, takeOut_apply, ev, real_inner_self_eq_norm_sq]
      rcases un j with ⟨-, k⟩ | ⟨-, k⟩ <;> simp [k]
    | succ n ih =>
      rw [← add_assoc, Ds, takeOut_apply, ih]
      have : ‖(D (j + 1 + n)).1‖ * ⟪v (j + 1 + n), v j⟫ = 0 := by
        rw [← real_inner_smul_left, ← ev, ← (D (j + 1 + n)).2.symm, ih, inner_zero_right]
      simp [this]
  have orth {i j : ℕ} (hij : i < j) : ⟪v j, v i⟫ = 0 := by
    obtain ⟨n, rfl⟩ : ∃ n, j = i + 1 + n := ⟨j - (i + 1), by omega⟩
    have : ‖(D (i + 1 + n)).1‖ * ⟪v (i + 1 + n), v i⟫ = 0 := by
      rw [← real_inner_smul_left, ← ev, ← (D (i + 1 + n)).2.symm, kill, inner_zero_right]
    rcases un (i + 1 + n) with ⟨-, k⟩ | ⟨k, -⟩
    · rw [k, inner_zero_left]
    · exact (mul_eq_zero.1 this).resolve_left (norm_ne_zero_iff.2 k)
  have pw : Pairwise fun i j => ⟪v i, v j⟫ = 0 := fun i j ne => by
    rcases ne.lt_or_gt with l | l
    · rw [real_inner_comm]; exact orth l
    · exact orth l
  -- the form after `n` steps
  have sum (n) (x) : (D n).1 x = T x - ∑ i ∈ range n, (‖(D i).1‖ * ⟪v i, x⟫) • v i := by
    induction n with
    | zero => simp [D0]
    | succ n ih => rw [Ds, takeOut_apply, ih, sum_range_succ]; abel
  have Tv (n) : T (v n) = ‖(D n).1‖ • v n := by
    have := sum n (v n)
    rw [ev, sum_eq_zero fun i hi => by rw [pw (mem_range.1 hi).ne, mul_zero, zero_smul], sub_zero] at this
    exact this.symm
  have down (n) : ‖(D (n + 1)).1‖ ≤ ‖(D n).1‖ := by
    rcases un (n + 1) with ⟨k, -⟩ | ⟨-, k⟩
    · rw [k, norm_zero]; exact norm_nonneg _
    · have e : (D n).1 (v (n + 1)) = ‖(D (n + 1)).1‖ • v (n + 1) := by
        rw [sum, Tv, sum_eq_zero fun i hi => by rw [pw (show i ≠ n + 1 by have := mem_range.1 hi; omega), mul_zero, zero_smul], sub_zero]
      have := (D n).1.le_opNorm (v (n + 1))
      rwa [e, norm_smul, norm_norm, k, mul_one, mul_one] at this
  refine ⟨v, fun n => ‖(D n).1‖, fun i => (un i).imp And.right And.right, pw, Tv, antitone_nat_of_succ_le down, fun _ => norm_nonneg _, fun M => ?_, fun m g => ?_⟩
  · -- the nonzero directions are orthonormal
    let s := (range M).filter fun i => (D i).1 ≠ 0
    let e := s.equivFin
    have on : Orthonormal ℝ fun i : Fin s.card => v (e.symm i) := by
      refine ⟨fun i => ?_, fun i j ne => pw fun k => ne (e.symm.injective (Subtype.ext k))⟩
      exact ((un _).resolve_left fun k => (mem_filter.1 (e.symm i).2).2 k.1).2
    have b := h.trace_le _ _ on
    have w (i : Fin s.card) : ⟪v (e.symm i), T (v (e.symm i))⟫ = ‖(D (e.symm i)).1‖ := by rw [Tv, real_inner_smul_right, real_inner_self_eq_norm_sq, on.1 i]; ring
    simp only [w] at b
    rw [e.symm.sum_comp fun i : s => ‖(D i).1‖, sum_coe_sort s fun i => ‖(D i).1‖] at b
    refine (le_of_eq ?_).trans b
    exact (sum_filter_of_ne fun i _ k => norm_ne_zero_iff.1 k).symm
  · set w := ∑ i ∈ range m, ⟪v i, g⟫ • v i with hw
    have Dw : (D m).1 w = 0 := by
      rw [hw, map_sum]; refine sum_eq_zero fun i hi => ?_
      obtain ⟨n, rfl⟩ : ∃ n, m = i + 1 + n := ⟨m - (i + 1), by have := mem_range.1 hi; omega⟩
      rw [map_smul, kill, smul_zero]
    have ow (i) (hi : i ∈ range m) : ⟪v i, g - w⟫ = 0 := by
      rw [inner_sub_right, hw, inner_sum, sum_eq_single i (fun j _ ne => by rw [real_inner_smul_right, pw ne.symm, mul_zero]) (fun k => absurd hi k), real_inner_smul_right, real_inner_self_eq_norm_sq]
      rcases un i with ⟨-, k⟩ | ⟨-, k⟩ <;> simp [k]
    have e1 : T (g - w) = (D m).1 g := by
      have := sum m (g - w)
      rw [sum_eq_zero fun i hi => by rw [ow i hi, mul_zero, zero_smul], sub_zero, map_sub, Dw, sub_zero] at this
      exact this.symm
    rw [e1, inner_sub_left, (D m).2.symm w, Dw, inner_zero_left, sub_zero]
    calc _ ≤ ‖g‖ * ‖(D m).1 g‖ := real_inner_le_norm _ _
      _ ≤ ‖g‖ * (‖(D m).1‖ * ‖g‖) := mul_le_mul_of_nonneg_left ((D m).1.le_opNorm g) (norm_nonneg _)
      _ = _ := by ring
end

/-- **The errors of all lengths add up to at most the size of the problem** (Section 3.1 of Basu and others). One list of pairwise orthogonal functions, each of size one or zero, is chosen from the law of `f` alone: the eigenfunctions of the kernel `E[f(x) f(y)]`, from the largest eigenvalue `c 0` down. The estimate of length `m` uses the inner products of `g` with the first `m` of them.
Its mean squared error is at most the next eigenvalue `c m` times the size of `g`. For every `g`, the mean squared errors for `m = 0, 1, 2, …` add up to at most the mean size of `f` times the size of `g`. -/
public theorem exists_list_sketch (m : Measurable (Function.uncurry f)) (hf : MemLp (Function.uncurry f) 2 (μ.prod π)) :
    ∃ (e : ℕ → X → ℝ) (c : ℕ → ℝ), (∀ j, Measurable (e j) ∧ MemLp (e j) 2 π) ∧ (∀ j, ∫ x, e j x ^ 2 ∂π = 0 ∨ ∫ x, e j x ^ 2 ∂π = 1) ∧ (Pairwise fun i j => ∫ x, e i x * e j x ∂π = 0) ∧
      (∀ j g, MemLp g 2 π → ∫ ω, (∫ x, f ω x * g x ∂π) * (∫ x, f ω x * e j x ∂π) ∂μ = c j * ∫ x, g x * e j x ∂π) ∧ Antitone c ∧
      (∀ g, MemLp g 2 π → ∀ n, ∫ ω, (∫ x, f ω x * g x ∂π - ∫ x, f ω x * ∑ j ∈ range n, (∫ y, e j y * g y ∂π) * e j x ∂π) ^ 2 ∂μ ≤ c n * ∫ x, g x ^ 2 ∂π) ∧ ∀ g, MemLp g 2 π → ∀ M,
      ∑ n ∈ range M, ∫ ω, (∫ x, f ω x * g x ∂π - ∫ x, f ω x * ∑ j ∈ range n, (∫ y, e j y * g y ∂π) * e j x ∂π) ^ 2 ∂μ ≤ (∫ ω, ∫ x, f ω x ^ 2 ∂π ∂μ) * ∫ x, g x ^ 2 ∂π := by
  obtain ⟨v, c, v1, vo, eig, down, -, cs, small⟩ := exists_list (traced_form hf m)
  have one {g : X → ℝ} (g2 : MemLp g 2 π) (n) : ∫ ω, (∫ x, f ω x * g x ∂π - ∫ x, f ω x * ∑ j ∈ range n, (∫ y, v j y * g y ∂π) * v j x ∂π) ^ 2 ∂μ ≤ c n * ‖g2.toLp‖ ^ 2 := by
    have b (j) : ∫ y, v j y * g y ∂π = ⟪v j, g2.toLp⟫ := by rw [real_inner_comm, inner_toLp]; exact integral_congr_ae (.of_forall fun y => mul_comm _ _)
    simp only [b]
    simp only [← Fin.sum_univ_eq_sum_range fun j => ⟪v j, g2.toLp⟫ * v j _]
    rw [error_toLp hf m (fun j : Fin n => v j) g2, Fin.sum_univ_eq_sum_range (fun j => ⟪v j, g2.toLp⟫ • v j) n]
    refine (le_of_eq ?_).trans (small n g2.toLp)
    rw [inner_form]; simp only [pow_two]
  refine ⟨fun j => v j, c, fun j => ⟨(Lp.stronglyMeasurable _).measurable, Lp.memLp _⟩, fun j => ?_, fun i j ne => by change ∫ x, v i x * v j x ∂π = 0; rw [← inner_eq]; exact vo ne, fun j g g2 => ?_, down, fun g g2 n => ?_, fun g g2 M => ?_⟩
  · change ∫ x, v j x ^ 2 ∂π = 0 ∨ ∫ x, v j x ^ 2 ∂π = 1
    rw [← norm_sq_eq]
    rcases v1 j with k | k <;> simp [k]
  · have h := inner_form hf m g2.toLp (v j)
    rw [eig, real_inner_smul_right, inner_eq] at h
    have a : ∫ x, (g2.toLp g) x * v j x ∂π = ∫ x, g x * v j x ∂π := integral_congr_ae (by filter_upwards [g2.coeFn_toLp] with x hx; rw [hx])
    have b (ω) : ∫ x, f ω x * (g2.toLp g) x ∂π = ∫ x, f ω x * g x ∂π := integral_congr_ae (by filter_upwards [g2.coeFn_toLp] with x hx; rw [hx])
    simp only [a, b] at h
    exact h.symm
  · rw [← norm_toLp_sq g2]; exact one g2 n
  refine (sum_le_sum fun n _ => one g2 n).trans ?_
  rw [← sum_mul, ← norm_toLp_sq g2]
  exact mul_le_mul_of_nonneg_right (cs M) (sq_nonneg _)

/-! ### How many bits -/

section
variable {r : ℕ} {ρ : Fin r → ℝ} {τ : ℝ}


/-- **The sketching theorem in the form of print** (Theorem 3.1). For every `ε > 0`, at most `⌈1 / ε ^ 2⌉` orthonormal functions are chosen from the law of `f` alone. For every `g`, the inner products of `g` with them give the inner product of `g` with `f` with a mean squared error that is
smaller than `ε ^ 2` times the mean size of `f` times the size of `g`, wherever this bound is positive. -/
public theorem exists_sketch_lt (m : Measurable (Function.uncurry f)) (hf : MemLp (Function.uncurry f) 2 (μ.prod π)) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ (r : ℕ) (e : Fin r → X → ℝ), r ≤ ⌈1 / ε ^ 2⌉₊ ∧ (∀ j, Measurable (e j) ∧ MemLp (e j) 2 π) ∧ (∀ i j, ∫ x, e i x * e j x ∂π = if i = j then 1 else 0) ∧ ∀ g, MemLp g 2 π →
      0 < (∫ ω, ∫ x, f ω x ^ 2 ∂π ∂μ) * ∫ x, g x ^ 2 ∂π →
      ∫ ω, (∫ x, f ω x * g x ∂π - ∫ x, f ω x * ∑ j, (∫ y, e j y * g y ∂π) * e j x ∂π) ^ 2 ∂μ < ε ^ 2 * ((∫ ω, ∫ x, f ω x ^ 2 ∂π ∂μ) * ∫ x, g x ^ 2 ∂π) := by
  obtain ⟨r, e, hr, he, ho, h⟩ := exists_sketch m hf ⌈1 / ε ^ 2⌉₊
  refine ⟨r, e, hr, he, ho, fun g g2 pos => (h g g2).trans_lt ?_⟩
  have big : 1 / ε ^ 2 < (⌈1 / ε ^ 2⌉₊ : ℝ) + 1 := (Nat.le_ceil _).trans_lt (lt_add_one _)
  have e2 : 0 < ε ^ 2 := by positivity
  rw [div_lt_iff₀ e2] at big
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith
/-- The volume of an ellipsoid. -/
private theorem volume_scaled (a : Fin r → ℝ) (B : Set (Fin r → ℝ)) : volume ((fun c j => a j * c j) '' B) = ENNReal.ofReal |∏ j, a j| * volume B := by
  have := Measure.addHaar_image_linearMap volume (Matrix.toLin' (Matrix.diagonal a)) B
  rw [LinearMap.det_toLin', Matrix.det_diagonal] at this
  rw [← this]; congr 2
  funext c j; simp [Matrix.mulVec_diagonal]

/-- Points of the unit ball that are far from each other in the weighted distance. -/
private def Separated (ρ : Fin r → ℝ) (τ : ℝ) (S : Finset (Fin r → ℝ)) : Prop := (∀ c ∈ S, ∑ j, c j ^ 2 ≤ 1) ∧ ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → τ < ∑ j, ρ j * (c j - c' j) ^ 2

private theorem Separated.card_le (hρ : ∀ j, τ < ρ j) (τ0 : 0 ≤ τ) (pos : 0 < r → 0 < τ) {S : Finset (Fin r → ℝ)} (h : Separated ρ τ S) : (S.card : ℝ) * ∏ j, √(τ / (4 * ρ j)) ≤ (3 / 2) ^ r := by
  have ρ0 (j) : 0 < ρ j := τ0.trans_lt (hρ j)
  have a0 (j) : 0 < √(τ / (4 * ρ j)) := Real.sqrt_pos.2 (div_pos (pos (Fin.pos j)) (by have := ρ0 j; positivity))
  let B : Set (Fin r → ℝ) := {c | ∑ j, c j ^ 2 ≤ 1}
  have cB : IsClosed B := isClosed_le (by fun_prop) continuous_const
  have bB : B ⊆ Metric.closedBall 0 1 := fun c hc => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have : c j ^ 2 ≤ 1 := (single_le_sum (f := fun j => c j ^ 2) (fun j _ => sq_nonneg _) (mem_univ j)).trans hc
    rw [Real.norm_eq_abs]; exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have fin : volume B ≠ ⊤ := ((measure_mono bB).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  have vpos : 0 < volume B := by
    have o : IsOpen {c : Fin r → ℝ | ∑ j, c j ^ 2 < 1} := isOpen_lt (by fun_prop) continuous_const
    exact (o.measure_pos volume ⟨0, by simp⟩).trans_le (measure_mono fun c (hc : ∑ j, c j ^ 2 < 1) => show ∑ j, c j ^ 2 ≤ 1 from hc.le)
  -- the ellipsoid around `c`
  let D : (Fin r → ℝ) → Fin r → ℝ := fun c j => √(τ / (4 * ρ j)) * c j
  let E : (Fin r → ℝ) → Set (Fin r → ℝ) := fun c => (fun p => c + p) '' (D '' B)
  have cE (c) : MeasurableSet (E c) := by
    have k : IsCompact B := Metric.isCompact_of_isClosed_isBounded cB (Metric.isBounded_closedBall.subset bB)
    exact ((k.image (by fun_prop : Continuous D)).image (by fun_prop : Continuous fun p => c + p)).measurableSet
  have wE {c p : Fin r → ℝ} (hp : p ∈ E c) : ∑ j, ρ j * (p j - c j) ^ 2 ≤ τ / 4 := by
    obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hp
    calc _ = ∑ j, τ / 4 * b j ^ 2 := sum_congr rfl fun j _ => by
            have := ρ0 j
            simp only [Pi.add_apply, add_sub_cancel_left, D, mul_pow, Real.sq_sqrt (div_nonneg τ0 (by positivity : 0 ≤ 4 * ρ j))]; field_simp
      _ = τ / 4 * ∑ j, b j ^ 2 := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hb
  have dis : (S : Set (Fin r → ℝ)).PairwiseDisjoint E := fun c hc c' hc' ne => Set.disjoint_left.2 fun p hp hp' => by
    have f := h.2 c hc c' hc' ne
    have : ∑ j, ρ j * (c j - c' j) ^ 2 ≤ ∑ j, (2 * (ρ j * (p j - c j) ^ 2) + 2 * (ρ j * (p j - c' j) ^ 2)) := sum_le_sum fun j _ => by
      nlinarith [mul_nonneg (ρ0 j).le (sq_nonneg ((p j - c j) + (p j - c' j)))]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at this
    linarith [wE hp, wE hp']
  have sub : (⋃ c ∈ S, E c) ⊆ (fun p j => (3 / 2 : ℝ) * p j) '' B := by
    refine Set.iUnion₂_subset fun c hc p hp => ⟨fun j => 2 / 3 * p j, ?_, by funext j; ring⟩
    have a : ∑ j, (p j - c j) ^ 2 ≤ 1 / 4 := by
      rcases Nat.eq_zero_or_pos r with rfl | r0
      · simp
      have t := pos r0
      have : τ * ∑ j, (p j - c j) ^ 2 ≤ τ / 4 := by
        rw [mul_sum]; exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hρ j).le (sq_nonneg _)).trans (wE hp)
      nlinarith
    have b := h.1 c hc
    change ∑ j, (2 / 3 * p j) ^ 2 ≤ 1
    have : ∑ j, (2 / 3 * p j) ^ 2 ≤ ∑ j, (2 / 3 * c j ^ 2 + 4 / 3 * (p j - c j) ^ 2) := sum_le_sum fun j _ => by nlinarith [sq_nonneg (c j - 2 * (p j - c j))]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at this
    linarith
  have v1 (c) : volume (E c) = ENNReal.ofReal (∏ j, √(τ / (4 * ρ j))) * volume B := by
    rw [show E c = (fun p => c + p) '' (D '' B) from rfl, Set.image_add_left, measure_preimage_add, volume_scaled, abs_of_nonneg (prod_nonneg fun j _ => (a0 j).le)]
  have v := measure_mono (μ := volume) sub
  rw [measure_biUnion_finset dis fun c _ => cE c, volume_scaled] at v
  simp only [v1, sum_const, nsmul_eq_mul, prod_const, card_univ, Fintype.card_fin] at v
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left vpos.ne' fin, abs_of_nonneg (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at v
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 v

/-- The number of points that are needed, if the weights add up to at most `(m + 1) τ`. -/
private theorem Separated.card_le_pow (hρ : ∀ j, τ < ρ j) (τ0 : 0 ≤ τ) {m : ℕ} (hr : r ≤ m) (s : ∑ j, ρ j ≤ (m + 1) * τ) {S : Finset (Fin r → ℝ)} (h : Separated ρ τ S) : S.card ≤ 8 ^ m := by
  have pos (r0 : 0 < r) : 0 < τ := by
    have : Nonempty (Fin r) := ⟨⟨0, r0⟩⟩
    have : 0 < ∑ j, ρ j := sum_pos (fun j _ => τ0.trans_lt (hρ j)) univ_nonempty
    by_contra k
    rw [le_antisymm (not_lt.1 k) τ0, mul_zero] at s; linarith
  have c := h.card_le hρ τ0 pos
  rcases Nat.eq_zero_or_pos r with rfl | r0
  · have : (S.card : ℝ) ≤ 1 := by simpa using c
    exact (by exact_mod_cast this : S.card ≤ 1).trans (Nat.one_le_pow _ _ (by norm_num))
  have t := pos r0
  have ρ0 (j) : 0 < ρ j := τ0.trans_lt (hρ j)
  -- the squares of both sides
  have sq : (S.card : ℝ) ^ 2 * ∏ j, (τ / (4 * ρ j)) ≤ (9 / 4) ^ r := by
    have := pow_le_pow_left₀ (by positivity) c 2
    rw [mul_pow, ← prod_pow] at this
    have e (j) : √(τ / (4 * ρ j)) ^ 2 = τ / (4 * ρ j) := Real.sq_sqrt (div_nonneg τ0 (by have := ρ0 j; positivity))
    simp only [e] at this
    refine this.trans (le_of_eq ?_); rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have p : ∏ j, (ρ j / τ) ≤ 2 ^ (m + 1) := by
    calc _ ≤ ∏ j, (2 : ℝ) ^ (ρ j / τ) := prod_le_prod (fun j _ => by have := ρ0 j; positivity) fun j _ => by
            have n := Nat.lt_two_pow_self (n := ⌊ρ j / τ⌋₊)
            have := ρ0 j
            have q0 : 0 ≤ ρ j / τ := by positivity
            calc ρ j / τ ≤ (⌊ρ j / τ⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
              _ ≤ (2 : ℝ) ^ ⌊ρ j / τ⌋₊ := by exact_mod_cast n
              _ = (2 : ℝ) ^ ((⌊ρ j / τ⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
              _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le q0)
      _ = 2 ^ (∑ j, ρ j / τ) := (Real.rpow_sum_of_pos two_pos _ _).symm
      _ ≤ (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        rw [← sum_div, div_le_iff₀ t]; exact_mod_cast s
      _ = _ := Real.rpow_natCast _ _
  have q : (∏ j, (τ / (4 * ρ j))) * (4 ^ r * ∏ j, (ρ j / τ)) = 1 := by
    have f : (4 : ℝ) ^ r = ∏ _j : Fin r, 4 := by simp
    rw [f, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_eq_one fun j _ => by have := ρ0 j; field_simp
  have : (S.card : ℝ) ^ 2 ≤ 9 ^ r * 2 ^ (m + 1) := by
    calc (S.card : ℝ) ^ 2 = ((S.card : ℝ) ^ 2 * ∏ j, (τ / (4 * ρ j))) * (4 ^ r * ∏ j, (ρ j / τ)) := by rw [mul_assoc, q, mul_one]
      _ ≤ (9 / 4) ^ r * (4 ^ r * 2 ^ (m + 1)) := mul_le_mul sq (mul_le_mul_of_nonneg_left p (by positivity)) (mul_nonneg (by positivity) (prod_nonneg fun j _ => by have := ρ0 j; positivity)) (by positivity)
      _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
  have le : (9 : ℝ) ^ r * 2 ^ (m + 1) ≤ (8 ^ m) ^ 2 := by
    have m1 : 1 ≤ m := r0.trans_le hr
    calc (9 : ℝ) ^ r * 2 ^ (m + 1) ≤ 9 ^ m * 2 ^ (m + 1) := by gcongr; norm_num
      _ = 2 * 18 ^ m := by rw [pow_succ, show (18 : ℝ) = 9 * 2 by norm_num, mul_pow]; ring
      _ ≤ 2 ^ m * 18 ^ m := by gcongr; exact le_self_pow₀ one_le_two (by omega)
      _ = 36 ^ m := by rw [← mul_pow]; norm_num
      _ ≤ 64 ^ m := by gcongr; norm_num
      _ = _ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  exact_mod_cast le_of_sq_le_sq (this.trans le) (by positivity)

private theorem exists_net (hρ : ∀ j, τ < ρ j) (τ0 : 0 ≤ τ) {m : ℕ} (hr : r ≤ m) (s : ∑ j, ρ j ≤ (m + 1) * τ) :
    ∃ S : Finset (Fin r → ℝ), S.card ≤ 8 ^ m ∧ ∀ c : Fin r → ℝ, ∑ j, c j ^ 2 ≤ 1 → ∃ c' ∈ S, ∑ j, ρ j * (c j - c' j) ^ 2 ≤ τ := by
  classical
  let P : ℕ → Prop := fun n => ∃ S : Finset (Fin r → ℝ), Separated ρ τ S ∧ S.card = n
  have z : P 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨S, hS, e⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (8 ^ m)) z
  refine ⟨S, hS.card_le_pow hρ τ0 hr s, fun c hc => ?_⟩
  by_contra k
  push Not at k
  have n : c ∉ S := fun hs => by have := k c hs; simp at this; linarith
  have S' : Separated ρ τ (insert c S) := by
    refine ⟨fun d hd => ?_, fun d hd d' hd' ne => ?_⟩
    · rcases mem_insert.1 hd with rfl | hd; exacts [hc, hS.1 d hd]
    · rcases mem_insert.1 hd with rfl | hs <;> rcases mem_insert.1 hd' with rfl | hs'
      · exact absurd rfl ne
      · exact k d' hs'
      · have := k d hs; simpa only [sub_sq_comm] using this
      · exact hS.2 d hs d' hs' ne
  have := Nat.le_findGreatest (P := P) (S'.card_le_pow hρ τ0 hr s) ⟨_, S', rfl⟩
  rw [card_insert_of_notMem n, e] at this
  omega
end

/-- **`3 m` bits are enough, together with the size of `g`.** From the law of `f` alone `8 ^ m` functions are chosen. For any `g` one of them, multiplied by the size of `g`, gives the inner product of `g` with `f`, with a mean squared error of at most
`2 / (m + 1)` of the mean size of `f` times the size of `g`. -/
public theorem exists_finite_sketch (m : Measurable (Function.uncurry f)) (hf : MemLp (Function.uncurry f) 2 (μ.prod π)) (n : ℕ) :
    ∃ S : Finset (X → ℝ), S.card ≤ 8 ^ n ∧ ∀ g, MemLp g 2 π → ∃ s ∈ S, MemLp s 2 π ∧
      ∫ ω, (∫ x, f ω x * g x ∂π - ∫ x, f ω x * (√(∫ y, g y ^ 2 ∂π) * s x) ∂π) ^ 2 ∂μ ≤ 2 * (∫ ω, ∫ x, f ω x ^ 2 ∂π ∂μ) / (n + 1) * ∫ x, g x ^ 2 ∂π := by
  classical
  have tr := traced_form hf m
  obtain ⟨r, e, ρ, hr, he, hρ, small⟩ := exists_top_directions tr n
  set t := ∫ ω, ∫ x, f ω x ^ 2 ∂π ∂μ with ht
  have t0 : 0 ≤ t := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have n0 : (0 : ℝ) < n + 1 := by positivity
  have sum : ∑ j, ρ j ≤ (n + 1) * (t / (n + 1)) := by
    have := tr.trace_le r e he
    simp only [(hρ _).2, real_inner_smul_right, real_inner_self_eq_norm_sq, he.1, one_pow, mul_one] at this
    rwa [mul_div_cancel₀ _ n0.ne']
  obtain ⟨S, cS, net⟩ := exists_net (fun j => (hρ j).1) (by positivity) hr sum
  refine ⟨S.image fun c x => ∑ j, c j * e j x, card_image_le.trans cS, fun g g2 => ?_⟩
  set G := g2.toLp with hG
  have gn : √(∫ y, g y ^ 2 ∂π) = ‖G‖ := by rw [← norm_toLp_sq g2, Real.sqrt_sq (norm_nonneg _)]
  -- the numbers of `g`, scaled to size at most one
  obtain ⟨c, hc, close⟩ := net (fun j => ⟪e j, G⟫ / ‖G‖) (by
    simp only [div_pow, ← sum_div]
    refine div_le_one_of_le₀ ?_ (sq_nonneg _)
    simpa only [Real.norm_eq_abs, sq_abs] using he.sum_inner_products_le (x := G) (s := univ))
  refine ⟨_, mem_image_of_mem _ hc, memLp_finsetSum _ fun j _ => (Lp.memLp (e j)).const_mul (c j), ?_⟩
  have sc (x : X) : √(∫ y, g y ^ 2 ∂π) * ∑ j, c j * e j x = ∑ j, (‖G‖ * c j) * e j x := by rw [gn, mul_sum]; exact sum_congr rfl fun j _ => by ring
  simp only [sc]
  rw [error_toLp hf m e g2 fun j => ‖G‖ * c j, error_eq hf m he (fun j => (hρ j).2), ← norm_toLp_sq g2]
  have a : ⟪G - ∑ j, ⟪e j, G⟫ • e j, form hf m (G - ∑ j, ⟪e j, G⟫ • e j)⟫ ≤ t / (n + 1) * ‖G‖ ^ 2 :=
    (small _ (inner_rest he _)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_rest_le he _) 2) (by positivity))
  have b : ∑ j, ρ j * (⟪e j, G⟫ - ‖G‖ * c j) ^ 2 ≤ t / (n + 1) * ‖G‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right close (sq_nonneg _))
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rcases eq_or_ne ‖G‖ 0 with z | z
    · have : ⟪e j, G⟫ = 0 := by rw [norm_eq_zero.1 z, inner_zero_right]
      rw [this, z]; ring
    · field_simp
  calc _ ≤ t / (n + 1) * ‖G‖ ^ 2 + t / (n + 1) * ‖G‖ ^ 2 := add_le_add a b
    _ = _ := by ring

end AISafetyAtlas.Learning.Sketch

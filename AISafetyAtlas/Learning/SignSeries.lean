module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.PSeries
public import Mathlib.Probability.Moments.Variance

import Mathlib.Tactic

/-!
# A series of random signs: finite mean square, unbounded positive part

Christiano, Neyman and Xu (2022), Appendix E.2, p.57: for random signs `f(x)` and `1/2 < s < 1`, `X = Σ f(x) / x^s` has
`E[X²] = Σ 1 / x^(2s)`, which is finite, while the terms with `f(x) > 0` alone have mean `Σ 1 / (2 x^s) = ∞`. So arguments that point
at the positive terms can push an estimate of `X` as high as one likes.

* `integral_sum_sq` -- for functions that are orthonormal in `L²`, the mean square of `Σ a_x f_x` over a finite set is `Σ a_x²`.
* `exists_tendsto_sum` -- **if `Σ a_x²` is finite, the partial sums converge in mean square to some `X` with `E[X²] = Σ a_x²`.**
* `lintegral_tsum_positive`, `lintegral_tsum_positive_eq_top` -- the positive terms have mean `Σ a_x P(f_x > 0)`, which is infinite if
  `Σ a_x = ∞` and `P(f_x > 0)` stays above a positive constant.
* `signs_mean_square`, `signs_positive_part` -- print's series, with `a_x = 1 / (x + 1)^s`: for every `s > 1/2` the mean square is
  `Σ 1 / (x + 1)^(2s)`, and for every `s ≤ 1` the positive part has infinite mean.
* `ae_tendsto_sum_indicator` -- **pairwise independent events with chances above `p > 0`, and bounded weights of infinite sum: the
  weighted count is infinite almost surely.**
* `signs_parts_not_summable` -- so for pairwise independent signs and `0 ≤ s ≤ 1`, almost surely both the negative and the positive
  terms of `Σ f(x) / (x + 1)^s` have infinite sum: the hypothesis of `AISafetyAtlas.Learning.HeuristicArguments.exists_oscillating`
  (Appendix E.4, p.59, where `s = 2/3`).

## Scope

The signs need only be orthonormal in `L²` (uncorrelated, mean square `1`) on any measure space; print takes random signs. The positive
part is stated for any sign whose chance to be positive is at least some `p > 0`; print's fair signs have `p = 1/2`, and then the
mean is `Σ 1 / (2 (x + 1)^s)` as printed.
-/

namespace AISafetyAtlas.Learning.SignSeries

open MeasureTheory Finset Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℝ}

/-- **The mean square of a finite combination of orthonormal functions** is the sum of the squared coefficients. -/
public theorem integral_sum_sq (hf : ∀ x, MemLp (f x) 2 μ) (horth : ∀ x y, ∫ ω, f x ω * f y ω ∂μ = if x = y then 1 else 0)
    (a : ℕ → ℝ) (s : Finset ℕ) : ∫ ω, (∑ x ∈ s, a x * f x ω) ^ 2 ∂μ = ∑ x ∈ s, a x ^ 2 := by
  have hi : ∀ x y, Integrable (fun ω => a x * f x ω * (a y * f y ω)) μ := fun x y => by
    have := ((hf x).integrable_mul (hf y)).const_mul (a x * a y)
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.mul_apply]
    ring
  simp only [sq, sum_mul_sum]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine sum_congr rfl fun x hx => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  have e : ∀ y, ∫ ω, a x * f x ω * (a y * f y ω) ∂μ = a x * a y * (if x = y then 1 else 0) := fun y => by
    rw [← horth x y, ← integral_const_mul]
    congr 1
    funext ω
    ring
  simp only [e, mul_ite, mul_one, mul_zero, sum_ite_eq, if_pos hx]

private theorem norm_toLp_sq {g : Ω → ℝ} (hg : MemLp g 2 μ) : ‖hg.toLp g‖ ^ 2 = ∫ ω, g ω ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ((MemLp.coeFn_toLp hg).mono fun ω h => ?_)
  simp only [h, RCLike.inner_apply, conj_trivial, sq]

/-- **Square-summable coefficients give a limit in mean square.** If the `f x` are orthonormal in `L²` and `Σ a_x²` is finite, the
partial sums `Σ_{x < N} a_x f_x` converge in mean square to some `X` in `L²`, and `E[X²] = Σ a_x²`. -/
public theorem exists_tendsto_sum (hf : ∀ x, MemLp (f x) 2 μ)
    (horth : ∀ x y, ∫ ω, f x ω * f y ω ∂μ = if x = y then 1 else 0) {a : ℕ → ℝ} (ha : Summable fun x => a x ^ 2) :
    ∃ X : Ω → ℝ, MemLp X 2 μ ∧ Tendsto (fun N => ∫ ω, (X ω - ∑ x ∈ range N, a x * f x ω) ^ 2 ∂μ) atTop (𝓝 0) ∧
      ∫ ω, X ω ^ 2 ∂μ = ∑' x, a x ^ 2 := by
  have hS : ∀ N, MemLp (fun ω => ∑ x ∈ range N, a x * f x ω) 2 μ := fun N =>
    memLp_finsetSum _ fun x _ => (hf x).const_mul (a x)
  set G : ℕ → Lp ℝ 2 μ := fun N => (hS N).toLp _
  have hdist : ∀ m n, m ≤ n → dist (G n) (G m) ^ 2 = ∑ x ∈ Ico m n, a x ^ 2 := fun m n hmn => by
    rw [dist_eq_norm, ← MemLp.toLp_sub, norm_toLp_sq, ← integral_sum_sq hf horth a (Ico m n)]
    congr 1
    funext ω
    rw [Pi.sub_apply, ← sum_range_add_sum_Ico _ hmn]
    ring
  have htail : Tendsto (fun m => ∑' x, a (x + m) ^ 2) atTop (𝓝 0) := tendsto_sum_nat_add fun x => a x ^ 2
  have hIco : ∀ m n, ∑ x ∈ Ico m n, a x ^ 2 ≤ ∑' x, a (x + m) ^ 2 := fun m n => by
    rcases le_or_gt m n with h | h
    · rw [sum_Ico_eq_sum_range]
      refine (sum_congr rfl fun k _ => by rw [add_comm m k]).trans_le ?_
      exact ((summable_nat_add_iff m).2 ha).sum_le_tsum _ (fun x _ => sq_nonneg _)
    · rw [Ico_eq_empty_of_le h.le, sum_empty]
      exact tsum_nonneg fun x => sq_nonneg _
  have hcauchy : CauchySeq G := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨M, hM⟩ := (htail.eventually (gt_mem_nhds (pow_pos hε 2))).exists_forall_of_atTop
    refine ⟨M, fun n hn => ?_⟩
    have h2 : dist (G n) (G M) ^ 2 < ε ^ 2 := by
      rw [hdist M n hn]
      exact (hIco M n).trans_lt (hM M le_rfl)
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h2
  obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨V, Lp.memLp V, ?_, ?_⟩
  · have e : ∀ N, ∫ ω, (V ω - ∑ x ∈ range N, a x * f x ω) ^ 2 ∂μ = ‖V - G N‖ ^ 2 := fun N => by
      rw [← Lp.toLp_coeFn V (Lp.memLp V), ← MemLp.toLp_sub, norm_toLp_sq, Lp.toLp_coeFn V (Lp.memLp V)]
      rfl
    simp only [e]
    have := ((tendsto_iff_norm_sub_tendsto_zero.1 hV).pow 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    refine this.congr fun N => ?_
    rw [norm_sub_rev]
  · have h1 : Tendsto (fun N => ‖G N‖ ^ 2) atTop (𝓝 (‖V‖ ^ 2)) := (hV.norm).pow 2
    have h2 : (fun N => ‖G N‖ ^ 2) = fun N => ∑ x ∈ range N, a x ^ 2 := funext fun N => by
      rw [norm_toLp_sq, integral_sum_sq hf horth]
    rw [h2] at h1
    rw [← Lp.toLp_coeFn V (Lp.memLp V), norm_toLp_sq] at h1
    exact tendsto_nhds_unique h1 ha.hasSum.tendsto_sum_nat

/-- **The positive terms alone.** For measurable `f x` and nonnegative `a x`, the terms with `f x > 0` have mean `Σ a_x P(f_x > 0)`. -/
public theorem lintegral_tsum_positive (hf : ∀ x, Measurable (f x)) (a : ℕ → ENNReal) :
    ∫⁻ ω, ∑' x, {ω | 0 < f x ω}.indicator (fun _ => a x) ω ∂μ = ∑' x, a x * μ {ω | 0 < f x ω} := by
  have hm : ∀ x, MeasurableSet {ω | 0 < f x ω} := fun x => measurableSet_lt measurable_const (hf x)
  rw [lintegral_tsum fun x => (measurable_const.indicator (hm x)).aemeasurable]
  exact tsum_congr fun x => lintegral_indicator_const (hm x) _

/-- **The positive part has infinite mean** if `Σ a_x = ∞` and each `f x` is positive with chance at least `p > 0`. -/
public theorem lintegral_tsum_positive_eq_top (hf : ∀ x, Measurable (f x)) {a : ℕ → ENNReal} (ha : ∑' x, a x = ⊤) {p : ENNReal}
    (hp : p ≠ 0) (hpos : ∀ x, p ≤ μ {ω | 0 < f x ω}) :
    ∫⁻ ω, ∑' x, {ω | 0 < f x ω}.indicator (fun _ => a x) ω ∂μ = ⊤ := by
  rw [lintegral_tsum_positive hf, eq_top_iff]
  calc ⊤ = (∑' x, a x) * p := by rw [ha, ENNReal.top_mul hp]
    _ = ∑' x, a x * p := ENNReal.tsum_mul_right.symm
    _ ≤ _ := ENNReal.tsum_le_tsum fun x => mul_le_mul_right (hpos x) _

/-- **Print's series has a finite mean square.** For orthonormal signs and every `s > 1/2`, `Σ f(x) / (x + 1)^s` converges in mean square,
and its mean square is `Σ 1 / (x + 1)^(2s)`. -/
public theorem signs_mean_square (hf : ∀ x, MemLp (f x) 2 μ)
    (horth : ∀ x y, ∫ ω, f x ω * f y ω ∂μ = if x = y then 1 else 0) {s : ℝ} (hs : 1 / 2 < s) :
    ∃ X : Ω → ℝ, MemLp X 2 μ ∧
      Tendsto (fun N => ∫ ω, (X ω - ∑ x ∈ range N, f x ω / ((x : ℝ) + 1) ^ s) ^ 2 ∂μ) atTop (𝓝 0) ∧
      ∫ ω, X ω ^ 2 ∂μ = ∑' x : ℕ, 1 / ((x : ℝ) + 1) ^ (2 * s) := by
  have hsq : ∀ x : ℕ, (1 / ((x : ℝ) + 1) ^ s) ^ 2 = 1 / ((x : ℝ) + 1) ^ (2 * s) := fun x => by
    have h0 : (0 : ℝ) ≤ (x : ℝ) + 1 := by positivity
    rw [div_pow, one_pow, mul_comm, Real.rpow_mul h0, Real.rpow_two]
  have ha : Summable fun x : ℕ => (1 / ((x : ℝ) + 1) ^ s) ^ 2 := by
    simp only [hsq]
    have := (Real.summable_one_div_nat_rpow (p := 2 * s)).2 (by linarith)
    exact_mod_cast (summable_nat_add_iff 1).2 this
  obtain ⟨X, hX, hT, hI⟩ := exists_tendsto_sum hf horth ha
  refine ⟨X, hX, ?_, by rw [hI]; exact tsum_congr hsq⟩
  refine hT.congr fun N => ?_
  congr 1
  funext ω
  congr 2
  refine sum_congr rfl fun x _ => ?_
  ring

private theorem not_summable_rpow {s : ℝ} (hs : s ≤ 1) : ¬ Summable fun x : ℕ => 1 / ((x : ℝ) + 1) ^ s := fun h => by
  have e : (fun x : ℕ => 1 / ((x : ℝ) + 1) ^ s) = fun x : ℕ => 1 / (((x + 1 : ℕ) : ℝ)) ^ s := by
    funext x
    rw [Nat.cast_add, Nat.cast_one]
  rw [e] at h
  have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ s) 1).1 h
  exact absurd ((Real.summable_one_div_nat_rpow (p := s)).1 this) (by linarith)

/-- **Print's positive part is unbounded.** For measurable signs, each positive with chance at least `p > 0`, and every `s ≤ 1`, the
terms `1 / (x + 1)^s` with `f x > 0` have infinite mean. -/
public theorem signs_positive_part (hf : ∀ x, Measurable (f x)) {p : ENNReal} (hp : p ≠ 0) (hpos : ∀ x, p ≤ μ {ω | 0 < f x ω})
    {s : ℝ} (hs : s ≤ 1) :
    ∫⁻ ω, ∑' x : ℕ, {ω | 0 < f x ω}.indicator (fun _ => ENNReal.ofReal (1 / ((x : ℝ) + 1) ^ s)) ω ∂μ = ⊤ := by
  refine lintegral_tsum_positive_eq_top hf ?_ hp hpos
  have hns := not_summable_rpow hs
  by_contra h
  refine hns ((ENNReal.summable_toReal h).congr fun x => ?_)
  exact ENNReal.toReal_ofReal (by positivity)

open ProbabilityTheory in
/-- **Pairwise independent events whose chances stay above `p > 0`: the weighted count is infinite almost surely.** For bounded
nonnegative weights `w x` with `Σ w x = ∞`, almost surely `Σ_{x < N} w x 1_{A x}` tends to infinity. The proof is Chebyshev's inequality:
the mean of the partial sum is at least `p Σ_{x < N} w x`, and its variance at most `C Σ_{x < N} w x`. -/
public theorem ae_tendsto_sum_indicator [IsProbabilityMeasure μ] {A : ℕ → Set Ω} (hA : ∀ x, MeasurableSet (A x))
    (hind : Pairwise fun x y => IndepFun ((A x).indicator fun _ => (1 : ℝ)) ((A y).indicator fun _ => (1 : ℝ)) μ)
    {p : ℝ} (hp : 0 < p) (hpA : ∀ x, p ≤ μ.real (A x)) {w : ℕ → ℝ} (hw0 : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, w x ≤ C)
    (hw : ¬ Summable w) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => ∑ x ∈ range N, w x * (A x).indicator (fun _ => (1 : ℝ)) ω) atTop atTop := by
  set I : ℕ → Ω → ℝ := fun x => (A x).indicator fun _ => (1 : ℝ) with hIdef
  set Y : ℕ → Ω → ℝ := fun x ω => w x * I x ω with hYdef
  set W : ℕ → ℝ := fun N => ∑ x ∈ range N, w x with hWdef
  have hI (x : ℕ) : Measurable (I x) := measurable_const.indicator (hA x)
  have hI01 (x : ℕ) (ω : Ω) : 0 ≤ I x ω ∧ I x ω ≤ 1 := by
    simp only [hIdef]; by_cases h : ω ∈ A x <;> simp [h]
  have hY (x : ℕ) : Measurable (Y x) := (hI x).const_mul _
  have hYL (x : ℕ) : MemLp (Y x) 2 μ := MemLp.of_bound (hY x).aestronglyMeasurable (w x) (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 x) (hI01 x ω).1)]
    exact mul_le_of_le_one_right (hw0 x) (hI01 x ω).2)
  have hintI (x : ℕ) : ∫ ω, I x ω ∂μ = μ.real (A x) := by
    simp only [hIdef]; rw [integral_indicator_const _ (hA x), smul_eq_mul, mul_one]
  have hmean (N : ℕ) : p * W N ≤ ∫ ω, ∑ x ∈ range N, Y x ω ∂μ := by
    rw [integral_finsetSum _ fun x _ => (hYL x).integrable one_le_two]
    simp only [hWdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [hYdef]
    rw [integral_const_mul, hintI, mul_comm p]
    exact mul_le_mul_of_nonneg_left (hpA x) (hw0 x)
  have hvar (N : ℕ) : variance (∑ x ∈ range N, Y x) μ ≤ C * W N := by
    rw [IndepFun.variance_sum (fun x _ => hYL x)
      (fun x _ y _ hxy => (hind hxy).comp (measurable_const_mul (w x)) (measurable_const_mul (w y)))]
    simp only [hWdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hv : variance (I x) μ ≤ ((1 - 0) / 2) ^ 2 :=
      variance_le_sq_of_bounded (ae_of_all _ fun ω => ⟨(hI01 x ω).1, (hI01 x ω).2⟩) (hI x).aemeasurable
    calc variance (Y x) μ = w x ^ 2 * variance (I x) μ := variance_const_mul _ _ _
      _ ≤ w x ^ 2 * 1 := by gcongr; linarith
      _ ≤ C * w x := by nlinarith [hw0 x, hwC x]
  have hbound (M : ℝ) (N : ℕ) (hN : M < p * W N) :
      μ.real {ω | ∑ x ∈ range N, Y x ω ≤ M} ≤ C * W N / (p * W N - M) ^ 2 := by
    set Z : Ω → ℝ := ∑ x ∈ range N, Y x with hZ
    have hZω (ω : Ω) : Z ω = ∑ x ∈ range N, Y x ω := Finset.sum_apply _ _ _
    have hZL : MemLp Z 2 μ := memLp_finsetSum' _ fun x _ => hYL x
    have hm : p * W N ≤ ∫ ω, Z ω ∂μ := by simpa only [hZω] using hmean N
    have hsub : {ω | ∑ x ∈ range N, Y x ω ≤ M} ⊆ {ω | p * W N - M ≤ |Z ω - ∫ ω, Z ω ∂μ|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      rw [hZω]
      linarith
    have h := meas_ge_le_variance_div_sq hZL (c := p * W N - M) (by linarith)
    calc μ.real _ ≤ μ.real {ω | p * W N - M ≤ |Z ω - ∫ ω, Z ω ∂μ|} := measureReal_mono hsub
      _ ≤ variance Z μ / (p * W N - M) ^ 2 :=
          ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) h
      _ ≤ _ := by gcongr; exact hvar N
  have hWt : Tendsto W atTop atTop := (not_summable_iff_tendsto_nat_atTop_of_nonneg hw0).1 hw
  have hC : 0 ≤ C := (hw0 0).trans (hwC 0)
  have hnull (M : ℕ) : μ {ω | ∀ N, ∑ x ∈ range N, Y x ω ≤ M} = 0 := by
    rw [← measureReal_eq_zero_iff]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
    obtain ⟨N, hN⟩ := (hWt.eventually_ge_atTop (max (2 * M / p) (4 * C / (p ^ 2 * ε)) + 1)).exists
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have h1 : 2 * M / p + 1 ≤ W N := le_trans (by linarith [le_max_left (2 * (M : ℝ) / p) (4 * C / (p ^ 2 * ε))]) hN
    have h2 : 4 * C / (p ^ 2 * ε) + 1 ≤ W N :=
      le_trans (by linarith [le_max_right (2 * (M : ℝ) / p) (4 * C / (p ^ 2 * ε))]) hN
    have hMp : 0 ≤ 2 * (M : ℝ) / p := by positivity
    have hWpos : 0 < W N := by linarith
    have hMW : 2 * (M : ℝ) ≤ p * W N := by
      have := (div_le_iff₀ hp).1 (show 2 * (M : ℝ) / p ≤ W N by linarith)
      linarith
    have hlt : (M : ℝ) < p * W N := by nlinarith
    have h4 : 4 * C ≤ W N * (p ^ 2 * ε) := (div_le_iff₀ (by positivity)).1 (by linarith)
    have hsq : (p * W N / 2) ^ 2 ≤ (p * W N - M) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc μ.real {ω | ∀ N, ∑ x ∈ range N, Y x ω ≤ M} ≤ μ.real {ω | ∑ x ∈ range N, Y x ω ≤ M} :=
          measureReal_mono fun ω hω => hω N
      _ ≤ C * W N / (p * W N - M) ^ 2 := hbound M N hlt
      _ ≤ ε := by
          rw [div_le_iff₀ (by nlinarith)]
          nlinarith [mul_le_mul_of_nonneg_left hsq hε.le, mul_le_mul_of_nonneg_left h4 hWpos.le]
      _ ≤ 0 + ε := by rw [zero_add]
  have hnull' : μ (⋃ M : ℕ, {ω | ∀ N, ∑ x ∈ range N, Y x ω ≤ M}) = 0 := measure_iUnion_null hnull
  refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) hnull')
  simp only [Set.mem_ofPred_eq] at hω
  rw [Set.mem_iUnion]
  by_contra hcon0
  have hcon : ∀ M : ℕ, ∃ N, (M : ℝ) < ∑ x ∈ range N, Y x ω := fun M => by
    by_contra h
    push Not at h
    exact hcon0 ⟨M, h⟩
  refine hω (tendsto_atTop_atTop_of_monotone (fun a b hab => Finset.sum_le_sum_of_subset_of_nonneg (range_mono hab)
    fun x _ _ => mul_nonneg (hw0 x) (hI01 x ω).1) fun b => ?_)
  obtain ⟨N, hN⟩ := hcon ⌈b⌉₊
  exact ⟨N, (Nat.le_ceil b).trans hN.le⟩

open ProbabilityTheory in
/-- **Both parts of a series of random signs are infinite almost surely.** If the `f x` are pairwise independent, each at least `δ > 0`
with chance at least `p > 0` and at most `-δ` with chance at least `p`, then for `0 ≤ s ≤ 1` almost surely the terms of
`Σ f(x) / (x + 1)^s` that are negative, and those that are positive, both have infinite sum. -/
public theorem signs_parts_not_summable [IsProbabilityMeasure μ] (hf : ∀ x, Measurable (f x))
    (hind : Pairwise fun x y => IndepFun (f x) (f y) μ) {δ p : ℝ} (hδ : 0 < δ) (hp : 0 < p)
    (hup : ∀ x, p ≤ μ.real {ω | δ ≤ f x ω}) (hdown : ∀ x, p ≤ μ.real {ω | f x ω ≤ -δ}) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1) :
    ∀ᵐ ω ∂μ, (¬ Summable fun x : ℕ => if f x ω / ((x : ℝ) + 1) ^ s < 0 then -(f x ω / ((x : ℝ) + 1) ^ s) else 0) ∧
      ¬ Summable fun x : ℕ => if 0 < f x ω / ((x : ℝ) + 1) ^ s then f x ω / ((x : ℝ) + 1) ^ s else 0 := by
  set w : ℕ → ℝ := fun x => 1 / ((x : ℝ) + 1) ^ s with hw
  have hc (x : ℕ) : 0 < ((x : ℝ) + 1) ^ s := by positivity
  have hw0 (x : ℕ) : 0 ≤ w x := (one_div_pos.2 (hc x)).le
  have hw1 (x : ℕ) : w x ≤ 1 := by
    rw [hw]; exact (div_le_one (hc x)).2 (Real.one_le_rpow (by linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)]) hs0)
  have hns : ¬ Summable w := not_summable_rpow hs
  have side (g : ℕ → Ω → ℝ) (hg : ∀ x, Measurable (g x)) (hgi : Pairwise fun x y => IndepFun (g x) (g y) μ)
      (hgp : ∀ x, p ≤ μ.real {ω | δ ≤ g x ω}) :
      ∀ᵐ ω ∂μ, ¬ Summable fun x : ℕ => if 0 < g x ω / ((x : ℝ) + 1) ^ s then g x ω / ((x : ℝ) + 1) ^ s else 0 := by
    have hA (x : ℕ) : MeasurableSet {ω | δ ≤ g x ω} := measurableSet_le measurable_const (hg x)
    have hmi : Measurable ((Set.Ici δ).indicator fun _ : ℝ => (1 : ℝ)) := measurable_const.indicator measurableSet_Ici
    have hind' : Pairwise fun x y => IndepFun ({ω | δ ≤ g x ω}.indicator fun _ => (1 : ℝ))
        ({ω | δ ≤ g y ω}.indicator fun _ => (1 : ℝ)) μ := fun x y hxy => (hgi hxy).comp hmi hmi
    filter_upwards [ae_tendsto_sum_indicator hA hind' hp hgp hw0 hw1 hns] with ω hω hsum
    set t : ℕ → ℝ := fun x => if 0 < g x ω / ((x : ℝ) + 1) ^ s then g x ω / ((x : ℝ) + 1) ^ s else 0
    have hle (x : ℕ) : w x * {ω | δ ≤ g x ω}.indicator (fun _ => (1 : ℝ)) ω ≤ t x / δ := by
      have ht0 : 0 ≤ t x := by simp only [t]; split_ifs with h <;> linarith
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with h1
      · have hpos : 0 < g x ω / ((x : ℝ) + 1) ^ s := div_pos (by linarith) (hc x)
        simp only [t, if_pos hpos, hw, mul_one]
        rw [le_div_iff₀ hδ, one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right h1 (hc x).le
      · rw [mul_zero]; exact div_nonneg ht0 hδ.le
    have hsm : Summable fun x => w x * {ω | δ ≤ g x ω}.indicator (fun _ => (1 : ℝ)) ω :=
      Summable.of_nonneg_of_le (fun x => mul_nonneg (hw0 x) (by simp only [Set.indicator_apply]; split_ifs <;> norm_num))
        hle (hsum.div_const δ)
    exact not_tendsto_atTop_of_tendsto_nhds hsm.hasSum.tendsto_sum_nat hω
  have hneg := side (fun x ω => -f x ω) (fun x => (hf x).neg)
    (fun x y hxy => (hind hxy).comp measurable_neg measurable_neg)
    (fun x => (hdown x).trans_eq (by congr 1; ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith))
  filter_upwards [hneg, side f hf hind hup] with ω h1 h2
  refine ⟨fun h => h1 (h.congr fun x => ?_), h2⟩
  simp only [neg_div, neg_pos]

end AISafetyAtlas.Learning.SignSeries

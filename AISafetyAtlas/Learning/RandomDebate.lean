module

public import AISafetyAtlas.Learning.DebateValue
public import AISafetyAtlas.Learning.HeuristicArguments
public import AISafetyAtlas.Learning.SignSeries
public import Mathlib.Data.Nat.Nth
public import Mathlib.Probability.StrongLaw

import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Tactic

/-!
# A debate about a random sum almost surely goes to infinity, though the sum is finite

`X = Σ f(x) / x^s` has independent terms with mean zero. Two debaters compute single terms in turn, one to make the estimate large and the other to make it small. The value of this game is `debateValue`.

* `ae_exists_tendsto_sum` -- **a sum of independent terms with mean zero and summable variances converges almost surely** (Kolmogorov).
* `exists_sum_mean_square` -- E.2: for signs, the almost sure limit `X` has `E[X²] = Σ 1 / x^(2s)`.
* `ae_tendsto_nth` -- if each of a sequence of independent draws is in `B` with chance `p > 0`, **the `k`-th one in `B` is almost surely at about `k / p`**.
* `random_debate` -- **almost surely the sum `X` converges and the debate drives the estimate to `+∞`**, for terms with the two values `u` and `-v`, `v < u`, mean zero, and `1/2 < s < 1`.

## Scope

Print has `u = 2`, `v = 1`, and says that the convergence is easy to see and that the positions are "roughly" `3 k` and `(3/2) k`. For the positions the draws need to be independent in pairs only, and may have values in any space.

## Provenance

Christiano, Neyman and Xu, *Formalizing the presumption of independence*, arXiv 2211.06738 (2022), Appendix E.3. The convergence is by Mathlib's martingale convergence theorem and the positions are by its strong law of large numbers.
-/

namespace AISafetyAtlas.Learning.HeuristicArguments

open MeasureTheory ProbabilityTheory Filter Topology Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Independent terms with mean zero whose variances have a finite sum: the series converges almost surely.** -/
public theorem ae_exists_tendsto_sum {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i)) (hX : ∀ i, MemLp (X i) 2 μ) (hind : iIndepFun X μ) (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hs : Summable fun i => ∫ ω, X i ω ^ 2 ∂μ) : ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n => ∑ i ∈ range n, X i ω) atTop (𝓝 l) := by
  have sm (i) : StronglyMeasurable (X i) := (hm i).stronglyMeasurable
  let 𝒢 := Filtration.natural X sm
  let S : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ range (n + 1), X i ω
  have S2 (n) : MemLp (S n) 2 μ := memLp_finsetSum _ fun i _ => hX i
  have mart : Martingale S 𝒢 μ := by
    refine martingale_of_condExp_sub_eq_zero_nat (fun n => ?_) (fun n => (S2 n).integrable one_le_two) fun n => ?_
    · refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
      exact ((Filtration.stronglyAdapted_natural sm) i).mono (𝒢.mono (Nat.lt_succ_iff.1 (mem_range.1 hi)))
    · have e : S (n + 1) - S n = X (n + 1) := by funext ω; simp [S, sum_range_succ _ (n + 1)]
      rw [e]
      filter_upwards [hind.condExp_natural_ae_eq_of_lt sm (Nat.lt_succ_self n)] with ω hω
      rw [hω, h0]; rfl
  have size (n) : ∫ ω, S n ω ^ 2 ∂μ ≤ ∑' i, ∫ ω, X i ω ^ 2 ∂μ := by
    have v := IndepFun.variance_sum (s := range (n + 1)) (fun i _ => hX i) fun i _ j _ h => hind.indepFun h
    have m0 : ∫ ω, (∑ i ∈ range (n + 1), X i) ω ∂μ = 0 := by
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ fun i _ => (hX i).integrable one_le_two]
      exact sum_eq_zero fun i _ => h0 i
    rw [variance_of_integral_eq_zero ((memLp_finsetSum' _ fun i _ => hX i).aestronglyMeasurable.aemeasurable) m0] at v
    simp only [Finset.sum_apply] at v
    rw [v]
    calc _ = ∑ i ∈ range (n + 1), ∫ ω, X i ω ^ 2 ∂μ := sum_congr rfl fun i _ => variance_of_integral_eq_zero (hm i).aemeasurable (h0 i)
      _ ≤ _ := hs.sum_le_tsum _ fun i _ => integral_nonneg fun ω => sq_nonneg _
  have bdd (n) : eLpNorm (S n) 1 μ ≤ ((1 + ∑' i, ∫ ω, X i ω ^ 2 ∂μ).toNNReal : ENNReal) := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm ((S2 n).integrable one_le_two)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ ω, ‖S n ω‖ ∂μ ≤ ∫ ω, (1 + S n ω ^ 2) ∂μ := integral_mono ((S2 n).integrable one_le_two).norm ((integrable_const _).add (S2 n).integrable_sq) fun ω => by
          rw [Real.norm_eq_abs]; nlinarith [sq_abs (S n ω), sq_nonneg (|S n ω| - 1)]
      _ = 1 + ∫ ω, S n ω ^ 2 ∂μ := by rw [integral_add (integrable_const _) (S2 n).integrable_sq]; simp
      _ ≤ _ := by linarith [size n]
  filter_upwards [mart.submartingale.ae_tendsto_limitProcess bdd] with ω hω
  exact ⟨_, (tendsto_add_atTop_iff_nat 1).1 hω⟩

/-- **E.2: the sum of random signs is finite almost surely, and its mean square is finite.** For independent terms with mean zero and mean square one and every `s > 1/2`, the series `Σ f(x) / x^s` over `x = 1, 2, …` converges almost surely to some `X`, and
`E[X²] = Σ 1 / x^(2s)`. -/
public theorem exists_sum_mean_square {f : ℕ → Ω → ℝ} (hm : ∀ x, Measurable (f x)) (hf : ∀ x, MemLp (f x) 2 μ) (hind : iIndepFun f μ) (h0 : ∀ x, ∫ ω, f x ω ∂μ = 0) (h1 : ∀ x, ∫ ω, f x ω ^ 2 ∂μ = 1) {s : ℝ} (hs : 1 / 2 < s) :
    ∃ X : Ω → ℝ, MemLp X 2 μ ∧ (∀ᵐ ω ∂μ, Tendsto (fun N => ∑ x ∈ range N, f x ω / ((x : ℝ) + 1) ^ s) atTop (𝓝 (X ω))) ∧ ∫ ω, X ω ^ 2 ∂μ = ∑' x : ℕ, 1 / ((x : ℝ) + 1) ^ (2 * s) := by
  have orth x y : ∫ ω, f x ω * f y ω ∂μ = if x = y then 1 else 0 := by
    split_ifs with h
    · subst h; simpa only [sq] using h1 x
    · exact (IndepFun.integral_mul_eq_mul_integral (hind.indepFun h) (hm x).aestronglyMeasurable (hm y).aestronglyMeasurable).trans (by rw [h0, zero_mul])
  obtain ⟨X, hX, hT, hI⟩ := AISafetyAtlas.Learning.SignSeries.signs_mean_square hf orth hs
  refine ⟨X, hX, ?_, hI⟩
  have sq (x : ℕ) : ∫ ω, (f x ω / ((x : ℝ) + 1) ^ s) ^ 2 ∂μ = 1 / ((x : ℝ) + 1) ^ (2 * s) := by
    simp only [div_pow]
    rw [integral_div, h1, mul_comm 2 s, Real.rpow_mul (by positivity), Real.rpow_two]
  have conv := ae_exists_tendsto_sum (μ := μ) (X := fun x ω => f x ω / ((x : ℝ) + 1) ^ s) (fun x => (hm x).div_const _) (fun x => by simpa only [div_eq_mul_inv] using (hf x).mul_const _)
    (hind.comp (fun x y => y / ((x : ℝ) + 1) ^ s) fun x => measurable_id.div_const _) (fun x => by rw [integral_div, h0, zero_div]) (by
      simp only [sq]
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by linarith : 1 < 2 * s))
      simpa using this)
  have S2 (N : ℕ) : MemLp (fun ω => ∑ x ∈ range N, f x ω / ((x : ℝ) + 1) ^ s) 2 μ := memLp_finsetSum _ fun x _ => by simpa only [div_eq_mul_inv] using (hf x).mul_const _
  -- the limit in mean square is the limit almost surely
  have lim : Tendsto (fun N => eLpNorm ((fun ω => ∑ x ∈ range N, f x ω / ((x : ℝ) + 1) ^ s) - X) 2 μ) atTop (𝓝 0) := by
    have e (N : ℕ) : eLpNorm ((fun ω => ∑ x ∈ range N, f x ω / ((x : ℝ) + 1) ^ s) - X) 2 μ = ENNReal.ofReal ((∫ ω, (X ω - ∑ x ∈ range N, f x ω / ((x : ℝ) + 1) ^ s) ^ 2 ∂μ) ^ (2 : ℝ)⁻¹) := by
      rw [((S2 N).sub hX).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      congr 2
      exact integral_congr_ae (.of_forall fun ω => by ring)
    simp only [e]
    have := (hT.rpow_const (p := (2 : ℝ)⁻¹) (.inr (by norm_num)))
    rw [Real.zero_rpow (by norm_num)] at this
    have := (ENNReal.continuous_ofReal.tendsto 0).comp this
    rwa [ENNReal.ofReal_zero] at this
  obtain ⟨ns, mono, h⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun N => (S2 N).aestronglyMeasurable) hX.aestronglyMeasurable lim).exists_seq_tendsto_ae
  filter_upwards [conv, h] with ω ⟨l, hl⟩ h
  rwa [← tendsto_nhds_unique (hl.comp mono.tendsto_atTop) h]

/-- **The `k`-th draw in `B` is at about `k / p`.** The draws are independent in pairs, have one law, and are in `B` with chance `p > 0`. Then almost surely infinitely many are in `B`, and the position of the `k`-th one, counted from `1`, over `k` goes to `1 / p`. -/
public theorem ae_tendsto_nth {E : Type*} [MeasurableSpace E] {f : ℕ → Ω → E} (hind : Pairwise fun i j => IndepFun (f i) (f j) μ) (hid : ∀ i, IdentDistrib (f i) (f 0) μ μ) {B : Set E}
    (hB : MeasurableSet B) (hp : 0 < μ.real (f 0 ⁻¹' B)) :
    ∀ᵐ ω ∂μ, {x | f x ω ∈ B}.Infinite ∧ Tendsto (fun k : ℕ => ((Nat.nth (fun x => f x ω ∈ B) k : ℝ) + 1) / (k + 1)) atTop (𝓝 (1 / μ.real (f 0 ⁻¹' B))) := by
  classical
  set p := μ.real (f 0 ⁻¹' B)
  let g : E → ℝ := B.indicator fun _ => 1
  have mg : Measurable g := measurable_const.indicator hB
  have hm : NullMeasurableSet (f 0 ⁻¹' B) μ := (hid 0).aemeasurable_fst.nullMeasurableSet_preimage hB
  have g0 : (fun ω => g (f 0 ω)) = (f 0 ⁻¹' B).indicator fun _ => 1 := rfl
  have int : Integrable (fun ω => g (f 0 ω)) μ := by rw [g0]; exact (integrable_const _).indicator₀ hm
  have mean : ∫ ω, g (f 0 ω) ∂μ = p := by rw [g0, integral_indicator₀ hm]; simp [p]
  have law := strong_law_ae_real (fun i ω => g (f i ω)) int (fun i j h => (hind h).comp mg mg) fun i => (hid i).comp mg
  rw [mean] at law
  filter_upwards [law] with ω hω
  have cnt (n : ℕ) : ∑ i ∈ range n, g (f i ω) = Nat.count (fun x => f x ω ∈ B) n := by
    rw [Nat.count_eq_card_filter_range, card_filter, Nat.cast_sum]
    exact sum_congr rfl fun i _ => by by_cases h : f i ω ∈ B <;> simp [g, h]
  simp only [cnt] at hω
  have inf : {x | f x ω ∈ B}.Infinite := fun fin => by
    have b (n : ℕ) : (Nat.count (fun x => f x ω ∈ B) n : ℝ) ≤ fin.toFinset.card := by
      rw [Nat.count_eq_card_filter_range]
      exact_mod_cast card_le_card fun x hx => by simpa using (mem_filter.1 hx).2
    have z : Tendsto (fun n : ℕ => (Nat.count (fun x => f x ω ∈ B) n : ℝ) / n) atTop (𝓝 0) :=
      squeeze_zero (fun n => by positivity) (fun n => div_le_div_of_nonneg_right (b n) (Nat.cast_nonneg n)) (tendsto_const_div_atTop_nhds_zero_nat _)
    exact hp.ne' (tendsto_nhds_unique hω z)
  refine ⟨inf, ?_⟩
  have up : Tendsto (fun k => Nat.nth (fun x => f x ω ∈ B) k + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp (Nat.nth_strictMono inf).tendsto_atTop
  have := (hω.comp up).inv₀ hp.ne'
  rw [one_div]
  refine this.congr fun k => ?_
  simp only [Function.comp, Nat.count_nth_succ_of_infinite inf]
  push_cast
  rw [inv_div]

/-- **E.3: the sum is finite and the debate goes to infinity, almost surely.** The terms are independent, with one law of mean zero on the two values `u` and `-v`, where `0 < v < u`, and `1/2 < s < 1`. The sum `Σ f(x) / x^s` over `x = 1, 2, …` converges almost surely.
In the debate one side computes terms to make the estimate large and the other to make it small. With `N` rounds the value of this game, `max min max min …` of the sum of the computed terms, is what greedy play gives: the first `N` terms with value `u` and the
first `N` with value `-v`. This value goes to `+∞` with `N`. -/
public theorem random_debate {f : ℕ → Ω → ℝ} {u v s : ℝ} (hf : ∀ x, Measurable (f x)) (hind : iIndepFun f μ) (hid : ∀ x, IdentDistrib (f x) (f 0) μ μ) (h0 : ∫ ω, f 0 ω ∂μ = 0)
    (hval : ∀ᵐ ω ∂μ, f 0 ω = u ∨ f 0 ω = -v) (hv : 0 < v) (hvu : v < u) (hs : 1 / 2 < s) (hs1 : s < 1) :
    ∀ᵐ ω ∂μ, (∃ l, Tendsto (fun n => ∑ x ∈ range n, f x ω / ((x : ℝ) + 1) ^ s) atTop (𝓝 l)) ∧
      (∀ N, debateValue (fun x => f x ω / ((x : ℝ) + 1) ^ s) N ∅ = ∑ i ∈ range N, (f (Nat.nth (fun x => f x ω = u) i) ω / ((Nat.nth (fun x => f x ω = u) i : ℝ) + 1) ^ s +
        f (Nat.nth (fun x => f x ω = -v) i) ω / ((Nat.nth (fun x => f x ω = -v) i : ℝ) + 1) ^ s)) ∧
      Tendsto (fun N => debateValue (fun x => f x ω / ((x : ℝ) + 1) ^ s) N ∅) atTop atTop := by
  have hu : 0 < u := hv.trans hvu
  have ne : u ≠ -v := by linarith
  -- the chances of the two values
  set p := μ.real (f 0 ⁻¹' {u}) with hp
  set q := μ.real (f 0 ⁻¹' {-v}) with hq
  have mu : MeasurableSet (f 0 ⁻¹' {u}) := hf 0 (measurableSet_singleton u)
  have mv : MeasurableSet (f 0 ⁻¹' {-v}) := hf 0 (measurableSet_singleton _)
  have dis : Disjoint (f 0 ⁻¹' {u}) (f 0 ⁻¹' {-v}) := Set.disjoint_left.2 fun ω h h' => ne (Eq.trans (Eq.symm h) h')
  have pq : p + q = 1 := by
    rw [hp, hq, ← measureReal_union dis mv, ← probReal_univ (μ := μ)]
    refine measureReal_congr ?_
    filter_upwards [hval] with ω hω
    exact propext ⟨fun _ => trivial, fun _ => hω⟩
  have bal : u * p = v * q := by
    have e : f 0 =ᵐ[μ] fun ω => (f 0 ⁻¹' {u}).indicator (fun _ => u) ω + (f 0 ⁻¹' {-v}).indicator (fun _ => -v) ω := by
      filter_upwards [hval] with ω hω
      rcases hω with h | h <;> simp [Set.indicator, h, ne, ne.symm]
    rw [integral_congr_ae e, integral_add ((integrable_const _).indicator mu) ((integrable_const _).indicator mv), integral_indicator mu, integral_indicator mv] at h0
    simp only [setIntegral_const, smul_eq_mul] at h0
    linarith
  have p0 : 0 < p := by
    refine (measureReal_nonneg).lt_of_ne' fun h => ?_
    have : q = 1 := by linarith
    rw [show p = 0 from h, this] at bal; linarith
  have q0 : 0 < q := by
    refine (measureReal_nonneg).lt_of_ne' fun h => ?_
    rw [show q = 0 from h, mul_zero] at bal
    exact (mul_pos hu p0).ne' bal
  -- the debate wins
  have key : v * (1 / p) ^ s < u * (1 / q) ^ s := by
    have r1 : v / u < 1 := (div_lt_one hu).2 hvu
    have r0 : 0 < v / u := div_pos hv hu
    have e : p = v / u * q := by field_simp; linarith
    have lt : v / u < (v / u) ^ s := by simpa using Real.rpow_lt_rpow_of_exponent_gt r0 r1 hs1
    have qs : 0 < q ^ s := Real.rpow_pos_of_pos q0 s
    have rs : 0 < (v / u) ^ s := Real.rpow_pos_of_pos r0 s
    rw [e, Real.div_rpow zero_le_one (by positivity), Real.div_rpow zero_le_one q0.le, Real.one_rpow, Real.mul_rpow r0.le q0.le, mul_one_div, mul_one_div, div_lt_div_iff₀ (by positivity) qs]
    rw [div_lt_iff₀ hu] at lt
    nlinarith
  -- the sum converges
  have pos (x : ℕ) : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have bound (x) : ∀ᵐ ω ∂μ, ‖f x ω‖ ≤ u := by
    refine (hid x).symm.ae_snd (p := fun y => ‖y‖ ≤ u) (measurableSet_le measurable_norm measurable_const) ?_
    filter_upwards [hval] with ω hω
    rcases hω with h | h
    · simp [h, abs_of_pos hu]
    · simp [h, abs_of_pos hv, hvu.le]
  have f2 (x) : MemLp (f x) 2 μ := MemLp.of_bound (hf x).aestronglyMeasurable u (bound x)
  have conv := ae_exists_tendsto_sum (μ := μ) (X := fun x ω => f x ω / ((x : ℝ) + 1) ^ s) (fun x => (hf x).div_const _) (fun x => by simpa only [div_eq_mul_inv] using (f2 x).mul_const _)
    (hind.comp (fun x y => y / ((x : ℝ) + 1) ^ s) fun x => measurable_id.div_const _) (fun x => by rw [integral_div, (hid x).integral_eq, h0, zero_div]) (by
      have base : Summable fun x : ℕ => u ^ 2 * (1 / ((x : ℝ) + 1) ^ (2 * s)) := by
        refine Summable.mul_left _ ?_
        have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by linarith : 1 < 2 * s))
        simpa using this
      refine base.of_nonneg_of_le (fun x => integral_nonneg fun ω => sq_nonneg _) fun x => ?_
      have e (ω) : (f x ω / ((x : ℝ) + 1) ^ s) ^ 2 = f x ω ^ 2 * (1 / ((x : ℝ) + 1) ^ (2 * s)) := by
        rw [div_pow, ← Real.rpow_natCast (((x : ℝ) + 1) ^ s), ← Real.rpow_mul (pos x).le, mul_comm s, div_eq_mul_one_div]; norm_num
      simp only [e]
      rw [integral_mul_const]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc ∫ ω, f x ω ^ 2 ∂μ ≤ ∫ _, u ^ 2 ∂μ := integral_mono_ae (f2 x).integrable_sq (integrable_const _) (by
            filter_upwards [bound x] with ω hω
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
        _ = u ^ 2 := by simp)
  have pw : Pairwise fun i j => IndepFun (f i) (f j) μ := fun i j h => hind.indepFun h
  have vals : ∀ᵐ ω ∂μ, ∀ x, f x ω = u ∨ f x ω = -v := by
    refine ae_all_iff.2 fun x => (hid x).symm.ae_snd (p := fun y => y = u ∨ y = -v) ?_ hval
    exact (measurableSet_singleton u).union (measurableSet_singleton (-v))
  filter_upwards [conv, vals, ae_tendsto_nth pw hid (measurableSet_singleton u) p0, ae_tendsto_nth pw hid (measurableSet_singleton (-v)) q0] with ω h1 hω h2 h3
  simp only [Set.mem_singleton_iff] at h2 h3
  have a i : f (Nat.nth (fun x => f x ω = u) i) ω = u := Nat.nth_mem_of_infinite h2.1 i
  have b i : f (Nat.nth (fun x => f x ω = -v) i) ω = -v := Nat.nth_mem_of_infinite h3.1 i
  have ps (x : ℕ) : 0 < ((x : ℝ) + 1) ^ s := Real.rpow_pos_of_pos (pos x) s
  have grow {g : ℕ → ℕ} (hg : StrictMono g) {i j : ℕ} (h : i ≤ j) : ((g i : ℝ) + 1) ^ s ≤ ((g j : ℝ) + 1) ^ s :=
    Real.rpow_le_rpow (pos _).le (by have : (g i : ℝ) ≤ g j := Nat.cast_le.2 (hg.monotone h); linarith) (by linarith)
  have su : StrictMono (Nat.nth fun x => f x ω = u) := Nat.nth_strictMono h2.1
  have sv : StrictMono (Nat.nth fun x => f x ω = -v) := Nat.nth_strictMono h3.1
  have value (N : ℕ) := debateValue_eq (t := fun x => f x ω / ((x : ℝ) + 1) ^ s) su.injective sv.injective
    (fun i j h => by simp only [Function.comp, a]; exact div_le_div_of_nonneg_left hu.le (ps _) (grow su h))
    (fun i j h => by simp only [Function.comp, b, neg_div]; exact neg_le_neg (div_le_div_of_nonneg_left hv.le (ps _) (grow sv h)))
    (fun i => by simp only [a]; exact (div_pos hu (ps _)).le) (fun i => by simp only [b, neg_div]; exact neg_nonpos.2 (div_pos hv (ps _)).le)
    (fun x hx => by
      rcases hω x with h | h
      · exact ⟨_, Nat.nth_count h⟩
      · simp only [h, neg_div] at hx; exact absurd (div_pos hv (ps x)) (by linarith))
    (fun x hx => by
      rcases hω x with h | h
      · simp only [h] at hx; exact absurd (div_pos hu (ps x)) (by linarith)
      · exact ⟨_, Nat.nth_count h⟩) N
  refine ⟨h1, value, ?_⟩
  simp only [value]
  refine (debate_tendsto_atTop hs1.le (one_div_pos.2 p0) (one_div_pos.2 q0) key h2.2 h3.2).congr fun N => sum_congr rfl fun i _ => ?_
  rw [a, b]; ring

end AISafetyAtlas.Learning.HeuristicArguments

module

public import AISafetyAtlas.Goodhart.TestTimeScaling.Curve
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Best of `N` when the ROC curve is concave

* `bonAcc_mono` -- under a concave curve another sample never lowers the accuracy
  (print's Proposition 4, second part, and Proposition 9). So best of `N` can get
  worse with more samples only when the curve is not concave.
* `le_integral_of_reject_eq` -- the inequality behind print's Proposition 5, which
  `Rejection` turns into a comparison of the two strategies.

Print proves the first by approximating with piecewise linear curves. Here it
follows directly from convexity of the rejection probability.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace AISafetyAtlas.Goodhart.TestTimeScaling

variable {π : ℝ} {T : ℝ → ℝ}

/-- A concave ROC curve has a convex rejection probability. -/
public theorem reject_convexOn (hc : ConcaveOn ℝ (Icc 0 1) T) (h0 : 0 ≤ π) :
    ConvexOn ℝ (Icc 0 1) (reject π T) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have h := mul_le_mul_of_nonneg_left (hc.2 hx hy ha hb hab) h0
  simp only [smul_eq_mul, reject] at h ⊢
  obtain rfl : b = 1 - a := by linarith
  nlinarith

/-- A convex function on `[0, 1]` that is nonnegative and vanishes at `1` is
continuous on `(0, 1]`. -/
private theorem reject_continuousOn (hT : IsRocCurve T) (hc : ConcaveOn ℝ (Icc 0 1) T)
    (h0 : 0 ≤ π) (h1 : π ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (reject π T) (Icc ε 1) := by
  have hconv := reject_convexOn hc h0
  intro x hx
  rcases hx.2.lt_or_eq with hlt | rfl
  · have : ContinuousOn (reject π T) (Ioo 0 1) := by
      simpa using ConvexOn.continuousOn_interior hconv
    exact ((this.continuousAt (Ioo_mem_nhds (hε.trans_le hx.1) hlt))).continuousWithinAt
  · -- squeeze between `0` and the chord
    have hub : ∀ y ∈ Icc ε 1, reject π T y ≤ (1 - y) / (1 - 0) * 1 := by
      intro y hy
      have hy0 : (0 : ℝ) ≤ y := hε.le.trans hy.1
      have h := hconv.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
        (sub_nonneg.2 hy.2) hy0 (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, reject_one hT, add_zero] at h
      have := mul_le_mul_of_nonneg_left
        (reject_le_one hT h0 h1 (left_mem_Icc.2 zero_le_one)) (sub_nonneg.2 hy.2)
      simpa using h.trans this
    rw [ContinuousWithinAt, reject_one hT]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun y : ℝ => (1 - y) / (1 - 0) * 1) ?_ ?_ ?_
    · have : Tendsto (fun y : ℝ => (1 - y) / (1 - 0) * 1) (𝓝 1) (𝓝 ((1 - 1) / (1 - 0) * 1)) :=
        Continuous.tendsto (by fun_prop) 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact reject_nonneg hT h0 h1 ⟨hε.le.trans hy.1, hy.2⟩
    · filter_upwards [self_mem_nhdsWithin] with y hy using hub y hy

/-- The derivative of `t ^ n * (1 - t)`. -/
private noncomputable def bump (n : ℕ) (t : ℝ) : ℝ := n * t ^ (n - 1) - (n + 1) * t ^ n

private theorem hasDerivAt_bump (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ n - t ^ (n + 1)) (bump n t) t := by
  have h := (hasDerivAt_pow n t).sub (hasDerivAt_pow (n + 1) t)
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at h
  exact h

private theorem bump_continuous (n : ℕ) : Continuous (bump n) := by unfold bump; fun_prop

private theorem bump_eq {n : ℕ} (hn : 0 < n) (t : ℝ) :
    bump n t = t ^ (n - 1) * (n - (n + 1) * t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [bump, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  ring

/-- **One sign change is enough.** If the slope of the rejection probability
passes `-m` where `bump` changes sign, the integral that decides whether one more
draw helps is nonnegative. -/
private theorem bump_integral_nonneg (hT : IsRocCurve T) (hc : ConcaveOn ℝ (Icc 0 1) T)
    (h0 : 0 ≤ π) (h1 : π ≤ 1) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {m : ℝ} (hm : 0 < m)
    (hslope : ∀ F ∈ Ico ε 1, 0 ≤ (m + derivWithin (reject π T) (Ioi F) F) * bump n (reject π T F)) :
    0 ≤ ∫ F in ε..1, bump n (reject π T F) := by
  have hcont := reject_continuousOn hT hc h0 h1 hε
  have hbc : ContinuousOn (fun F => bump n (reject π T F)) (Icc ε 1) :=
    (bump_continuous n).comp_continuousOn hcont
  have hint : ∀ x ∈ Icc ε 1, IntervalIntegrable (fun F => bump n (reject π T F)) volume ε x :=
    fun x hx => (hbc.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
      ).intervalIntegrable
  have hat : ∀ x ∈ Ico ε 1, ContinuousAt (reject π T) x := fun x hx =>
    (reject_continuousOn hT hc h0 h1 (half_pos hε)).continuousAt
      (Icc_mem_nhds ((half_lt_self hε).trans_le hx.1) hx.2)
  have key := image_le_of_deriv_right_le_deriv_boundary
    (f := fun x => (reject π T ε ^ n - reject π T ε ^ (n + 1)) -
      (reject π T x ^ n - reject π T x ^ (n + 1)))
    (f' := fun x => -(bump n (reject π T x) * derivWithin (reject π T) (Ioi x) x))
    (B := fun x => m * ∫ F in ε..x, bump n (reject π T F))
    (B' := fun x => m * bump n (reject π T x)) (a := ε) (b := 1)
    (continuousOn_const.sub ((hcont.pow n).sub (hcont.pow (n + 1)))) ?_ (by simp) ?_ ?_ ?_
    (right_mem_Icc.2 hε1.le)
  · have hg : 0 ≤ reject π T ε ^ n - reject π T ε ^ (n + 1) := by
      have hε' : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.le, hε1.le⟩
      rw [pow_succ, ← mul_one_sub]
      exact mul_nonneg (pow_nonneg (reject_nonneg hT h0 h1 hε') _)
        (sub_nonneg.2 (reject_le_one hT h0 h1 hε'))
    simp only [reject_one hT, zero_pow hn.ne', zero_pow n.succ_ne_zero, sub_zero] at key
    exact nonneg_of_mul_nonneg_right (hg.trans key) hm
  · intro x hx
    have hxi : x ∈ interior (Icc (0 : ℝ) 1) := by
      rw [interior_Icc]; exact ⟨hε.trans_le hx.1, hx.2⟩
    have hd := (hasDerivWithinAt_Ioi_iff_Ici.1
      ((reject_convexOn hc h0).hasDerivWithinAt_rightDeriv_of_mem_interior hxi))
    exact ((hasDerivAt_bump n _).comp_hasDerivWithinAt x hd).const_sub _
  · exact continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval'
      (hint 1 (right_mem_Icc.2 hε1.le)) (by simp) |>.mono (by rw [uIcc_of_le hε1.le]))
  · intro x hx
    refine (HasDerivAt.const_mul m ?_).hasDerivWithinAt
    refine intervalIntegral.integral_hasDerivAt_right (hint x (Ico_subset_Icc_self hx)) ?_
      ((bump_continuous n).continuousAt.comp (hat x hx))
    refine ContinuousAt.stronglyMeasurableAtFilter (s := Ioo (ε / 2) 1) isOpen_Ioo
      (fun y hy => (bump_continuous n).continuousAt.comp ?_) x
      ⟨(half_lt_self hε).trans_le hx.1, hx.2⟩
    exact (reject_continuousOn hT hc h0 h1 (half_pos hε)).continuousAt (Icc_mem_nhds hy.1 hy.2)
  · intro x hx
    have := hslope x hx
    linarith

/-- **For a concave ROC curve more draws never hurt.** -/
public theorem bonAcc_mono (hT : IsRocCurve T) (hc : ConcaveOn ℝ (Icc 0 1) T) (h0 : 0 ≤ π)
    (h1 : π ≤ 1) {N : ℕ} (hN : 1 ≤ N) : bonAcc π T N ≤ bonAcc π T (N + 1) := by
  have hI := fun n => reject_pow_intervalIntegrable hT h0 h1 n (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  have hint : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun F => bump N (reject π T F)) volume a b := fun a ha b hb =>
    ((reject_pow_intervalIntegrable hT h0 h1 (N - 1) ha hb).const_mul _).sub
      ((reject_pow_intervalIntegrable hT h0 h1 N ha hb).const_mul _)
  have hdiff : bonAcc π T (N + 1) - bonAcc π T N =
      (1 - π) * ∫ F in (0 : ℝ)..1, bump N (reject π T F) := by
    simp only [bump]
    rw [intervalIntegral.integral_sub ((hI _).const_mul _) ((hI _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [bonAcc, Nat.add_sub_cancel]
    push_cast
    ring
  rw [← sub_nonneg, hdiff]
  refine mul_nonneg (sub_nonneg.2 h1) ?_
  have hanti := reject_antitoneOn hT h0 h1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsign_pos : ∀ F ∈ Icc (0 : ℝ) 1, reject π T F ≤ N / (N + 1) →
      0 ≤ bump N (reject π T F) := fun F hF h => by
    rw [bump_eq hN]
    rw [le_div_iff₀ (by linarith)] at h
    exact mul_nonneg (pow_nonneg (reject_nonneg hT h0 h1 hF) _) (by linarith)
  have hsign_neg : ∀ F ∈ Icc (0 : ℝ) 1, N / (N + 1) ≤ reject π T F →
      bump N (reject π T F) ≤ 0 := fun F hF h => by
    rw [bump_eq hN]
    rw [div_le_iff₀ (by linarith)] at h
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (reject_nonneg hT h0 h1 hF) _) (by linarith)
  -- the part below `ε` is at least `-(N + 1) * ε`
  have hlow : ∀ ε ∈ Ioo (0 : ℝ) 1, -((N + 1) * ε) ≤ ∫ F in (0 : ℝ)..ε, bump N (reject π T F) := by
    intro ε hε
    have h := intervalIntegral.integral_mono_on (μ := volume) hε.1.le
      (intervalIntegrable_const (c := -((N : ℝ) + 1)))
      (hint 0 (left_mem_Icc.2 zero_le_one) ε ⟨hε.1.le, hε.2.le⟩) fun F hF => by
        have hF' : F ∈ Icc (0 : ℝ) 1 := ⟨hF.1, hF.2.trans hε.2.le⟩
        have h2 := pow_le_one₀ (n := N) (reject_nonneg hT h0 h1 hF') (reject_le_one hT h0 h1 hF')
        have h3 := pow_nonneg (reject_nonneg hT h0 h1 hF') (N - 1)
        unfold bump
        nlinarith [mul_nonneg hN0.le h3]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    linarith
  suffices H : ∀ ε ∈ Ioo (0 : ℝ) 1, 0 ≤ ∫ F in ε..1, bump N (reject π T F) by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set ε := min (1 / 2) (δ / (N + 1)) with hεd
    have hε : ε ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
    have h2 : (N + 1) * ε ≤ δ := by
      have := min_le_right (1 / 2) (δ / ((N : ℝ) + 1))
      rwa [← hεd, le_div_iff₀' (by linarith)] at this
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (left_mem_Icc.2 zero_le_one) ε ⟨hε.1.le, hε.2.le⟩)
      (hint ε ⟨hε.1.le, hε.2.le⟩ 1 (right_mem_Icc.2 zero_le_one))]
    linarith [hlow ε hε, H ε hε]
  intro ε hε
  by_cases hA : ∀ F ∈ Ioo (0 : ℝ) 1, reject π T F ≤ N / (N + 1)
  · refine intervalIntegral.integral_nonneg hε.2.le fun F hF => ?_
    have hF' : F ∈ Icc (0 : ℝ) 1 := ⟨hε.1.le.trans hF.1, hF.2⟩
    rcases hF.2.lt_or_eq with h | rfl
    · exact hsign_pos F hF' (hA F ⟨hε.1.trans_le hF.1, h⟩)
    · exact hsign_pos _ hF' (by rw [reject_one hT]; positivity)
  push Not at hA
  obtain ⟨F₁, hF₁, hgt⟩ := hA
  obtain ⟨Fs, hFs, hval⟩ : (N : ℝ) / (N + 1) ∈ reject π T '' Icc F₁ 1 :=
    intermediate_value_Icc' hF₁.2.le (reject_continuousOn hT hc h0 h1 hF₁.1)
      ⟨by rw [reject_one hT]; positivity, hgt.le⟩
  have hFs1 : Fs < 1 := by
    refine hFs.2.lt_of_ne fun h => ?_
    rw [h, reject_one hT] at hval
    have : (0 : ℝ) < N / (N + 1) := by positivity
    linarith
  have hFs0 : 0 < Fs := hF₁.1.trans_le hFs.1
  have hconv := reject_convexOn hc h0
  have hint' : ∀ F ∈ Ioo (0 : ℝ) 1, F ∈ interior (Icc (0 : ℝ) 1) := fun F hF => by
    rwa [interior_Icc]
  have hm : 0 < -derivWithin (reject π T) (Ioi Fs) Fs := by
    have h := hconv.rightDeriv_le_slope_of_mem_interior (hint' Fs ⟨hFs0, hFs1⟩)
      (right_mem_Icc.2 zero_le_one) hFs1
    rw [slope_def_field, reject_one hT, hval, zero_sub, neg_div] at h
    have : (0 : ℝ) < N / (N + 1) / (1 - Fs) := div_pos (by positivity) (by linarith)
    linarith
  refine bump_integral_nonneg hT hc h0 h1 hN hε.1 hε.2 hm fun F hF => ?_
  have hF0 : F ∈ Ioo (0 : ℝ) 1 := ⟨hε.1.trans_le hF.1, hF.2⟩
  have hFI := Ioo_subset_Icc_self hF0
  rcases le_total F Fs with h | h
  · refine mul_nonneg_of_nonpos_of_nonpos ?_
      (hsign_neg F hFI (hval ▸ hanti hFI ⟨hFs0.le, hFs1.le⟩ h))
    have := hconv.monotoneOn_rightDeriv (hint' F hF0) (hint' Fs ⟨hFs0, hFs1⟩) h
    simp only at this
    linarith
  · refine mul_nonneg ?_ (hsign_pos F hFI (hval ▸ hanti ⟨hFs0.le, hFs1.le⟩ hFI h))
    have := hconv.monotoneOn_rightDeriv (hint' Fs ⟨hFs0, hFs1⟩) (hint' F hF0) h
    simp only at this
    linarith

/-! ## Rejection sampling at the same number of samples (print's Proposition 5) -/

/-- **At equal compute rejection sampling is at least as accurate.** If the
rejection probability at `F` is `1 - 1 / N`, so that rejection sampling draws `N`
answers on average, its error `(1 - π) * F * N` is at most that of best of `N`. -/
public theorem le_integral_of_reject_eq (hT : IsRocCurve T) (hc : ConcaveOn ℝ (Icc 0 1) T)
    (h0 : 0 ≤ π) (h1 : π ≤ 1) {N : ℕ} (hN : 1 ≤ N) {F : ℝ} (hF : F ∈ Icc (0 : ℝ) 1)
    (hcost : reject π T F = 1 - 1 / N) : F ≤ ∫ x in (0 : ℝ)..1, reject π T x ^ (N - 1) := by
  have hI0 : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      0 ≤ ∫ x in a..b, reject π T x ^ (N - 1) := fun a ha b hb hab =>
    intervalIntegral.integral_nonneg hab fun x hx =>
      pow_nonneg (reject_nonneg hT h0 h1 ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩) _
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rcases hF.1.eq_or_lt with rfl | hF0
  · exact hI0 0 h01 1 h11 zero_le_one
  rcases hN.eq_or_lt with rfl | hN2
  · simpa using hF.2
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNi : (1 : ℝ) / N ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hN'
  have hF1 : F < 1 := by
    refine hF.2.lt_of_ne fun h => ?_
    rw [h, reject_one hT] at hcost
    linarith
  have hconv := reject_convexOn hc h0
  have hFi : F ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact ⟨hF0, hF1⟩
  -- a supporting line at `F`
  set m := -derivWithin (reject π T) (Ioi F) F with hmd
  have hline : ∀ x ∈ Icc (0 : ℝ) 1, reject π T F + m * (F - x) ≤ reject π T x := by
    intro x hx
    rcases lt_trichotomy x F with h | rfl | h
    · have h2 := (hconv.slope_le_leftDeriv_of_mem_interior hx hFi h).trans
        (hconv.leftDeriv_le_rightDeriv_of_mem_interior hFi)
      rw [slope_def_field, div_le_iff₀ (by linarith)] at h2
      rw [hmd]; linarith
    · simp
    · have h2 := hconv.rightDeriv_le_slope_of_mem_interior hFi hx h
      rw [slope_def_field, le_div_iff₀ (by linarith)] at h2
      rw [hmd]; linarith
  have hψ : 0 < reject π T F := by rw [hcost]; linarith
  have hend := hline 1 h11
  rw [reject_one hT] at hend
  have hm : 0 < m := by
    by_contra h
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) (sub_nonneg.2 hF1.le)]
  set z := F + reject π T F / m with hz
  have hmz : m * z = m * F + reject π T F := by rw [hz, mul_add, mul_div_cancel₀ _ hm.ne']
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ hm
    rw [hmz]; linarith
  have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz0.le, hz1⟩
  have hint := fun a (ha : a ∈ Icc (0 : ℝ) 1) b (hb : b ∈ Icc (0 : ℝ) 1) =>
    reject_pow_intervalIntegrable hT h0 h1 (N - 1) ha hb
  have hcalc : ∫ x in (0 : ℝ)..z, (m * (z - x)) ^ (N - 1) = (m * z) ^ N / (m * N) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := z)
      (fun y => (m * y) ^ (N - 1)) z
    rw [h, sub_self, sub_zero]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, mul_pow]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    simp only [ne_eq, k.succ_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    ring
  have hlow : (m * z) ^ N / (m * N) ≤ ∫ x in (0 : ℝ)..1, reject π T x ^ (N - 1) := by
    rw [← hcalc, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 h01 z hzI)
      (hint z hzI 1 h11)]
    refine le_add_of_le_of_nonneg ?_ (hI0 z hzI 1 h11 hz1)
    refine intervalIntegral.integral_mono_on hz0.le
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hint 0 h01 z hzI) fun x hx => ?_
    refine pow_le_pow_left₀ (mul_nonneg hm.le (by linarith [hx.2])) ?_ _
    have := hline x ⟨hx.1, hx.2.trans hz1⟩
    linarith
  refine le_trans ?_ hlow
  have hN0 : (0 : ℝ) < N := by linarith
  rw [le_div_iff₀ (by positivity)]
  -- Bernoulli
  have hb := one_add_mul_le_pow (a := (m * F * N - 1) / N) (by
    rw [le_div_iff₀ hN0]
    have := mul_pos (mul_pos hm hF0) hN0
    linarith) N
  have he : 1 + (m * F * N - 1) / N = m * z := by rw [hmz, hcost]; field_simp; ring
  rw [he, mul_div_cancel₀ _ hN0.ne'] at hb
  linarith

end AISafetyAtlas.Goodhart.TestTimeScaling

module

public import AISafetyAtlas.Goodhart.TestTimeScaling.Concave
public import AISafetyAtlas.Goodhart.TestTimeScaling.Roc

/-!
# Rejection sampling

Draw answers until one scores above a threshold and return it. The threshold is
named by its false positive rate `F`.

* `cost`, `rsAcc` -- the mean number of draws and the accuracy (print's equations
  (4) and (5)); `hasSum_samples` and `cond_accept_eq_rsAcc` derive them from the
  score. `accAtCost` is accuracy as a function of cost.
* `accAtCost_hasDerivWithinAt`, `accAtCost_slope_nonneg`, `accAtCost_slope_pos` --
  the slope of accuracy in cost and its sign (print's Proposition 1).
* `rsAcc_tendsto_slope`, `accAtCost_tendsto_one` -- the ceiling (print's
  Proposition 2). It is the ceiling of best of `N`.
* `bonAcc_le_rsAcc` -- under a concave curve rejection sampling is at least as
  accurate as best of `N` at the same mean number of draws (print's Proposition 5).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace AISafetyAtlas.Goodhart.TestTimeScaling

/-- The share of base answers that the threshold at false positive rate `F` accepts. -/
@[expose] public def acceptRate (π : ℝ) (T : ℝ → ℝ) (F : ℝ) : ℝ := π * T F + (1 - π) * F

/-- Print's `C(F)`: the mean number of samples until one is accepted. -/
@[expose] public noncomputable def cost (π : ℝ) (T : ℝ → ℝ) (F : ℝ) : ℝ := (acceptRate π T F)⁻¹

/-- Print's `Ā(F)`: the accuracy of the accepted answer. -/
@[expose] public noncomputable def rsAcc (π : ℝ) (T : ℝ → ℝ) (F : ℝ) : ℝ :=
  π * T F / acceptRate π T F

variable {π : ℝ} {T : ℝ → ℝ}

public theorem acceptRate_eq (π : ℝ) (T : ℝ → ℝ) (F : ℝ) :
    acceptRate π T F = 1 - reject π T F := by unfold acceptRate reject; ring

public theorem acceptRate_strictMonoOn (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π < 1) :
    StrictMonoOn (acceptRate π T) (Icc 0 1) := fun x hx y hy hxy =>
  add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hT.mono hx hy hxy.le) h0)
    (mul_lt_mul_of_pos_left hxy (by linarith))

public theorem acceptRate_pos (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π < 1) {F : ℝ}
    (hF : F ∈ Ioc (0 : ℝ) 1) : 0 < acceptRate π T F :=
  add_pos_of_nonneg_of_pos (mul_nonneg h0 (hT.nonneg ⟨hF.1.le, hF.2⟩))
    (mul_pos (by linarith) hF.1)

/-- Accuracy is cost times the accepted right answers (print's equation (6)). -/
public theorem rsAcc_eq (π : ℝ) (T : ℝ → ℝ) (F : ℝ) :
    rsAcc π T F = cost π T F * π * T F := by unfold rsAcc cost; ring

/-- The curve's domain where the cost is finite. -/
@[expose] public def finiteCost (π : ℝ) (T : ℝ → ℝ) : Set ℝ := {F ∈ Icc 0 1 | 0 < acceptRate π T F}

public theorem cost_strictAntiOn (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π < 1) :
    StrictAntiOn (cost π T) (finiteCost π T) := fun _ hx _ hy hxy =>
  inv_strictAnti₀ hx.2 (acceptRate_strictMonoOn hT h0 h1 hx.1 hy.1 hxy)

/-- Print's `A(C)`: accuracy as a function of the mean number of samples. -/
@[expose] public noncomputable def accAtCost (π : ℝ) (T : ℝ → ℝ) (c : ℝ) : ℝ :=
  rsAcc π T (Function.invFunOn (cost π T) (finiteCost π T) c)

public theorem accAtCost_cost (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π < 1) {F : ℝ}
    (hF : F ∈ finiteCost π T) : accAtCost π T (cost π T F) = rsAcc π T F := by
  rw [accAtCost, (cost_strictAntiOn hT h0 h1).injOn.leftInvOn_invFunOn hF]

/-- A strictly antitone function has a continuous inverse on its image. -/
private theorem nhdsWithin_image_le {g : ℝ → ℝ} {S : Set ℝ} (hS : OrdConnected S)
    (hg : StrictAntiOn g S) {F : ℝ} (hF : F ∈ S) {U : Set ℝ} (hU : U ⊆ S) :
    𝓝[g '' U] (g F) ≤ map g (𝓝[U] F) := by
  intro V hV
  rw [mem_map, Metric.mem_nhdsWithin_iff] at hV
  obtain ⟨δ, hδ, hV⟩ := hV
  have hl : ∀ᶠ c in 𝓝 (g F), F - δ ∈ S → c < g (F - δ) := by
    by_cases h : F - δ ∈ S
    · filter_upwards [gt_mem_nhds (hg h hF (by linarith))] with c hc _ using hc
    · exact .of_forall fun c h' => absurd h' h
  have hr : ∀ᶠ c in 𝓝 (g F), F + δ ∈ S → g (F + δ) < c := by
    by_cases h : F + δ ∈ S
    · filter_upwards [lt_mem_nhds (hg hF h (by linarith))] with c hc _ using hc
    · exact .of_forall fun c h' => absurd h' h
  have : ∀ᶠ c in 𝓝[g '' U] (g F), c ∈ V := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hl, mem_nhdsWithin_of_mem_nhds hr,
      self_mem_nhdsWithin] with c h1 h2 ⟨x, hx, hxc⟩
    subst hxc
    refine hV ⟨?_, hx⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · by_contra! h
      have hm : F - δ ∈ S := hS.out (hU hx) hF ⟨by linarith, by linarith⟩
      exact (h1 hm).not_ge (hg.antitoneOn (hU hx) hm (by linarith))
    · by_contra! h
      have hm : F + δ ∈ S := hS.out hF (hU hx) ⟨by linarith, by linarith⟩
      exact (h2 hm).not_ge (hg.antitoneOn hm (hU hx) (by linarith))
  exact this

private theorem finiteCost_ordConnected (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π < 1) :
    OrdConnected (finiteCost π T) := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  have hz' : z ∈ Icc (0 : ℝ) 1 := ⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩
  exact ⟨hz', hx.2.trans_le ((acceptRate_strictMonoOn hT h0 h1).monotoneOn hx.1 hz' hz.1)⟩

/-- **The slope of accuracy in compute** (print's Proposition 1). `S` is any part
of the curve's domain, so one-sided slopes are included. -/
public theorem accAtCost_hasDerivWithinAt (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π < 1)
    {F t : ℝ} (hF : F ∈ finiteCost π T) {S : Set ℝ} (hS : S ⊆ finiteCost π T)
    (ht : HasDerivWithinAt T t S F) (ht0 : 0 ≤ t) :
    HasDerivWithinAt (accAtCost π T) (π * ((1 - π) * (T F - F * t) / (1 + π * t - π)))
      (cost π T '' S) (cost π T F) := by
  have hD : acceptRate π T F ≠ 0 := hF.2.ne'
  have hd : 1 + π * t - π ≠ 0 := by nlinarith [mul_nonneg h0 ht0]
  have hR : HasDerivWithinAt (acceptRate π T) (π * t + (1 - π) * 1) S F :=
    (ht.const_mul π).add ((hasDerivWithinAt_id F S).const_mul (1 - π))
  have hc : HasDerivWithinAt (cost π T) (-(π * t + (1 - π) * 1) / acceptRate π T F ^ 2) S F :=
    hR.fun_inv hD
  have hA : HasDerivWithinAt (rsAcc π T)
      ((π * t * acceptRate π T F - π * T F * (π * t + (1 - π) * 1)) / acceptRate π T F ^ 2) S F :=
    (ht.const_mul π).fun_div hR hD
  have hanti := cost_strictAntiOn hT h0 h1
  rw [hasDerivWithinAt_iff_tendsto_slope] at hc hA ⊢
  have hq := hA.div hc (div_ne_zero (by
    rw [neg_ne_zero]; intro h; exact hd (by linarith)) (pow_ne_zero 2 hD))
  have himg : cost π T '' S \ {cost π T F} = cost π T '' (S \ {F}) := by
    ext c; constructor
    · rintro ⟨⟨x, hx, rfl⟩, hne⟩
      exact ⟨x, ⟨hx, fun h => hne (by rw [mem_singleton_iff] at h ⊢; rw [h])⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun h => hne (hanti.injOn (hS hx) hF h)⟩
  rw [himg]
  refine Tendsto.mono_left ?_ (nhdsWithin_image_le (finiteCost_ordConnected hT h0 h1) hanti hF
    (sdiff_subset.trans hS))
  rw [tendsto_map'_iff]
  refine (hq.congr' ?_).trans_eq ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have h2 : x - F ≠ 0 := sub_ne_zero.2 hx.2
    simp only [Pi.div_apply, slope_def_field, Function.comp]
    rw [accAtCost_cost hT h0 h1 (hS hx.1), accAtCost_cost hT h0 h1 hF, div_div_div_cancel_right₀ h2]
  · congr 1
    have h3 : -(π * t + (1 - π) * 1) ≠ 0 := by rw [neg_ne_zero]; intro h; exact hd (by linarith)
    rw [div_div_div_cancel_right₀ (pow_ne_zero 2 hD)]
    rw [div_eq_iff h3]
    field_simp
    unfold acceptRate; ring

/-- A concave curve lies below its tangent at `0`. -/
public theorem tangent_nonneg (hT : IsRocCurve T) (hc : ConcaveOn ℝ (Icc 0 1) T) {F t : ℝ}
    (hF : F ∈ Icc (0 : ℝ) 1) (ht : HasDerivWithinAt T t (Icc 0 1) F) : 0 ≤ T F - F * t := by
  rcases hF.1.eq_or_lt with rfl | hpos
  · simpa using hT.nonneg_zero
  have h := hc.le_slope_of_hasDerivWithinAt (left_mem_Icc.2 zero_le_one) hF hpos ht
  rw [slope_def_field, sub_zero, le_div_iff₀ hpos] at h
  linarith [hT.nonneg_zero]


/-- A strictly concave curve lies strictly below its tangent at `0`, wherever the
cost is finite. -/
public theorem tangent_pos (hT : IsRocCurve T) (hc : StrictConcaveOn ℝ (Icc 0 1) T) (h0 : 0 < π)
    {F t : ℝ} (hF : F ∈ finiteCost π T) (ht : HasDerivWithinAt T t (Icc 0 1) F) :
    0 < T F - F * t := by
  rcases hF.1.1.eq_or_lt with rfl | hpos
  · have h := hF.2
    rw [acceptRate, mul_zero, add_zero] at h
    simpa using pos_of_mul_pos_right h h0.le
  have h := hc.lt_slope_of_hasDerivWithinAt (left_mem_Icc.2 zero_le_one) hF.1 hpos ht
  rw [slope_def_field, sub_zero, lt_div_iff₀ hpos] at h
  linarith [hT.nonneg_zero]

/-- A ROC curve never slopes down. -/
public theorem slope_nonneg (hT : IsRocCurve T) {F t : ℝ} (hF : F ∈ Icc (0 : ℝ) 1)
    (ht : HasDerivWithinAt T t (Icc 0 1) F) : 0 ≤ t := by
  have hu := (uniqueDiffOn_Icc_zero_one F hF)
  rw [← ht.derivWithin hu]
  exact hT.mono.derivWithin_nonneg

/-- **More compute never hurts rejection sampling under a concave ROC curve**
(print's Proposition 1, second part). -/
public theorem accAtCost_slope_nonneg (hT : IsRocCurve T) (hc : ConcaveOn ℝ (Icc 0 1) T)
    (h0 : 0 ≤ π) (h1 : π < 1) {F t : ℝ} (hF : F ∈ finiteCost π T)
    (ht : HasDerivWithinAt T t (Icc 0 1) F) :
    0 ≤ π * ((1 - π) * (T F - F * t) / (1 + π * t - π)) :=
  mul_nonneg h0 (div_nonneg (mul_nonneg (by linarith) (tangent_nonneg hT hc hF.1 ht))
    (by nlinarith [mul_nonneg h0 (slope_nonneg hT hF.1 ht)]))

/-- **Under a strictly concave ROC curve more compute always helps** (print's
Proposition 1, strict part), at every finite cost. -/
public theorem accAtCost_slope_pos (hT : IsRocCurve T) (hc : StrictConcaveOn ℝ (Icc 0 1) T)
    (h0 : 0 < π) (h1 : π < 1) {F t : ℝ} (hF : F ∈ finiteCost π T)
    (ht : HasDerivWithinAt T t (Icc 0 1) F) :
    0 < π * ((1 - π) * (T F - F * t) / (1 + π * t - π)) :=
  mul_pos h0 (div_pos (mul_pos (by linarith) (tangent_pos hT hc h0 hF ht))
    (by nlinarith [mul_nonneg h0.le (slope_nonneg hT hF.1 ht)]))

/-- **The first gain from rejection** (print's equation (7)): the slope of
accuracy in compute where every answer is accepted. -/
public theorem accAtCost_hasDerivWithinAt_one (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π < 1)
    {t : ℝ} (ht : HasDerivWithinAt T t (Icc 0 1) 1) :
    HasDerivWithinAt (accAtCost π T) (π * ((π - 1) * (1 - t) / (π - 1 - π * t)))
      (cost π T '' finiteCost π T) 1 := by
  have hF : (1 : ℝ) ∈ finiteCost π T :=
    ⟨right_mem_Icc.2 zero_le_one, acceptRate_pos hT h0 h1 ⟨zero_lt_one, le_rfl⟩⟩
  have ht0 := slope_nonneg hT hF.1 ht
  have h := accAtCost_hasDerivWithinAt hT h0 h1 hF subset_rfl (ht.mono fun x hx => hx.1) ht0
  have hc : cost π T 1 = 1 := by rw [cost, acceptRate, hT.one]; norm_num
  rw [hc, hT.one] at h
  convert h using 1
  have h2 : 1 + π * t - π ≠ 0 := by nlinarith [mul_nonneg h0 ht0]
  have h3 : π - 1 - π * t ≠ 0 := by intro h; apply h2; linarith
  field_simp
  ring

/-! ## Unlimited compute -/

/-- **The ceiling of rejection sampling** (print's Proposition 2, equation (8)),
along decreasing false positive rate. -/
public theorem rsAcc_tendsto_slope (h1 : π < 1) (h0 : 0 ≤ π) (hT : IsRocCurve T) (hT0 : T 0 = 0)
    {t : ℝ} (ht : HasDerivWithinAt T t (Ici 0) 0) :
    Tendsto (rsAcc π T) (𝓝[>] 0) (𝓝 (t * π / (t * π + (1 - π)))) := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    (hasDerivWithinAt_Ioi_iff_Ici.2 ht)
  · have ht0 : 0 ≤ t := by
      refine ge_of_tendsto hs ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      rw [slope_def_field, hT0, sub_zero, sub_zero]
      exact div_nonneg (hT.nonneg ⟨hx.1.le, hx.2.le⟩) hx.1.le
    have hd : t * π + (1 - π) ≠ 0 := by nlinarith [mul_nonneg ht0 h0]
    refine ((hs.mul_const π).div ((hs.mul_const π).add_const (1 - π)) hd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    simp only [Pi.div_apply, slope_def_field, hT0, sub_zero, rsAcc, acceptRate]
    rw [← mul_div_mul_left _ _ hx0]
    congr 1 <;> field_simp

/-- With a nonzero true positive rate at false positive rate `0`, rejection
sampling reaches accuracy `1` (print's Proposition 2, second part). -/
public theorem rsAcc_tendsto_one (h0 : 0 < π) (h1 : π < 1) (hT : IsRocCurve T) (hT0 : 0 < T 0) :
    Tendsto (rsAcc π T) (𝓝[>] 0) (𝓝 1) := by
  have hp : 0 < π * T 0 := mul_pos h0 hT0
  have hl : Tendsto (fun F : ℝ => 1 - (1 - π) * F / (π * T 0)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun F : ℝ => 1 - (1 - π) * F / (π * T 0)) (𝓝 0)
        (𝓝 (1 - (1 - π) * 0 / (π * T 0))) := Continuous.tendsto (by fun_prop) 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  all_goals filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with F hF
  all_goals have hD := acceptRate_pos hT h0.le h1 ⟨hF.1, hF.2.le⟩
  all_goals have hb : 0 ≤ (1 - π) * F := mul_nonneg (by linarith) hF.1.le
  · have hA : rsAcc π T F = 1 - (1 - π) * F / acceptRate π T F := by
      rw [rsAcc, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hD.ne', acceptRate]
    have hle : π * T 0 ≤ acceptRate π T F := by
      have := mul_le_mul_of_nonneg_left (hT.mono (left_mem_Icc.2 zero_le_one)
        ⟨hF.1.le, hF.2.le⟩ hF.1.le) h0.le
      unfold acceptRate; linarith
    rw [hA]
    exact sub_le_sub_left (div_le_div_of_nonneg_left hb hp hle) 1
  · rw [rsAcc, div_le_one hD, acceptRate]; linarith

/-- At false positive rate `0` itself the accuracy is `1` and the cost is finite. -/
public theorem rsAcc_zero (h0 : 0 < π) (hT0 : 0 < T 0) :
    rsAcc π T 0 = 1 ∧ cost π T 0 = (π * T 0)⁻¹ := by
  have : π * T 0 ≠ 0 := (mul_pos h0 hT0).ne'
  constructor
  · rw [rsAcc, acceptRate, mul_zero, add_zero, div_self this]
  · rw [cost, acceptRate, mul_zero, add_zero]

/-- A limit along decreasing false positive rate is a limit along increasing cost.
`L` is the filter of costs, for instance `atTop` or the neighbourhoods of a finite
largest cost. -/
public theorem accAtCost_tendsto (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π < 1) {a : ℝ}
    (h : Tendsto (rsAcc π T) (𝓝[>] 0) (𝓝 a)) {L : Filter ℝ}
    (hL : ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ c in L, cost π T δ < c) :
    Tendsto (accAtCost π T) (L ⊓ 𝓟 (cost π T '' Ioc 0 1)) (𝓝 a) := by
  have hsub : Ioc (0 : ℝ) 1 ⊆ finiteCost π T := fun x hx =>
    ⟨⟨hx.1.le, hx.2⟩, acceptRate_pos hT h0 h1 hx⟩
  intro V hV
  have hV' := h hV
  rw [mem_map, mem_nhdsGT_iff_exists_Ioo_subset] at hV'
  obtain ⟨u, hu, hV'⟩ := hV'
  replace hu : 0 < u := hu
  have hδ : min u 1 / 2 ∈ Ioo (0 : ℝ) 1 := by
    have : 0 < min u 1 := lt_min hu zero_lt_one
    exact ⟨by linarith, by linarith [min_le_right u 1]⟩
  have hδu : min u 1 / 2 < u := by linarith [min_le_left u 1, lt_min hu zero_lt_one]
  have : ∀ᶠ c in L ⊓ 𝓟 (cost π T '' Ioc 0 1), accAtCost π T c ∈ V := by
    rw [eventually_inf_principal]
    filter_upwards [hL _ hδ] with c hc ⟨F, hF, hFc⟩
    subst hFc
    rw [accAtCost_cost hT h0 h1 (hsub hF)]
    refine hV' ⟨hF.1, lt_of_not_ge fun hle => ?_⟩
    exact hc.not_ge ((cost_strictAntiOn hT h0 h1).antitoneOn (hsub ⟨hδ.1, hδ.2.le⟩) (hsub hF)
      (hδu.le.trans hle))
  exact this

/-- **At the largest finite cost the accuracy reaches `1`** (print's Proposition 2,
second part, in terms of cost). -/
public theorem accAtCost_tendsto_one (hT : IsRocCurve T) (h0 : 0 < π) (h1 : π < 1)
    (hT0 : 0 < T 0) :
    accAtCost π T (cost π T 0) = 1 ∧
      Tendsto (accAtCost π T) (𝓝[cost π T '' Ioc 0 1] (cost π T 0)) (𝓝 1) := by
  have hz : (0 : ℝ) ∈ finiteCost π T :=
    ⟨left_mem_Icc.2 zero_le_one, by unfold acceptRate; simpa using mul_pos h0 hT0⟩
  refine ⟨by rw [accAtCost_cost hT h0.le h1 hz, (rsAcc_zero h0 hT0).1], ?_⟩
  refine accAtCost_tendsto hT h0.le h1 (rsAcc_tendsto_one h0 h1 hT hT0) fun δ hδ => ?_
  exact lt_mem_nhds (cost_strictAntiOn hT h0.le h1 hz
    ⟨⟨hδ.1.le, hδ.2.le⟩, acceptRate_pos hT h0.le h1 ⟨hδ.1, hδ.2.le⟩⟩ hδ.1)

/-- **On a straight piece of the curve, accuracy is an affine function of cost**, so
a piecewise linear curve gives a piecewise linear trade-off (print, after
Proposition 1). A piece through the origin, `c = 0`, gives a plateau. -/
public theorem rsAcc_of_affine {F c m : ℝ} (hF : 0 < acceptRate π T F) (hl : T F = c + m * F)
    (hm : 1 + π * m - π ≠ 0) :
    rsAcc π T F = π * m / (1 + π * m - π) +
      π * c * ((1 - π) / (1 + π * m - π)) * cost π T F := by
  have hD := hF.ne'
  rw [rsAcc, cost]
  field_simp
  rw [acceptRate, hl]
  ring

/-! ## Rejection sampling and best of `N` at the same compute -/

/-- **At equal compute, rejection sampling is at least as accurate as best of `N`**
when the ROC curve is concave (print's Proposition 5). -/
public theorem bonAcc_le_rsAcc (hT : IsRocCurve T) (hc : ConcaveOn ℝ (Icc 0 1) T) (h0 : 0 ≤ π)
    (h1 : π < 1) {N : ℕ} (hN : 1 ≤ N) {F : ℝ} (hF : F ∈ Icc (0 : ℝ) 1) (hC : cost π T F = N) :
    bonAcc π T N ≤ rsAcc π T F := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hD : acceptRate π T F = 1 / N := by rw [← hC, cost, one_div, inv_inv]
  have hr : reject π T F = 1 - 1 / N := by rw [← hD, acceptRate_eq]; ring
  have h := le_integral_of_reject_eq hT hc h0 h1.le hN hF hr
  have hA : rsAcc π T F = 1 - (1 - π) * N * F := by
    have h2 : π * T F = 1 / N - (1 - π) * F := by rw [← hD, acceptRate]; ring
    rw [rsAcc, hD, h2]; field_simp
  rw [hA, bonAcc]
  have := mul_le_mul_of_nonneg_left h (mul_nonneg (sub_nonneg.2 h1.le) hN'.le)
  linarith

/-! ## The sampling process -/

section Process

universe u

variable {α : Type u} [MeasurableSpace α] {μ : Measure α} {R : Set α} {s : α → ℝ}

/-- **The accuracy of an accepted answer** (print's equation (5)), from the score. -/
public theorem cond_accept_eq_rsAcc [IsProbabilityMeasure μ] (hR : MeasurableSet R)
    (hR0 : μ R ≠ 0) (hRc : μ Rᶜ ≠ 0) (hs : Measurable s) {τ : ℝ}
    (hτ : roc μ R s (fpr μ R s τ) = tpr μ R s τ) :
    (μ[|{x | τ ≤ s x}]).real R = rsAcc (μ.real R) (roc μ R s) (fpr μ R s τ) := by
  have hm : MeasurableSet {x | τ ≤ s x} := measurableSet_le measurable_const hs
  have h1 : μ.real R ≠ 0 := by simpa [measureReal_def, ENNReal.toReal_eq_zero_iff] using hR0
  have h2 : μ.real R * tpr μ R s τ = μ.real ({x | τ ≤ s x} ∩ R) := by
    rw [tpr, accept, measureReal_def (μ[|R]), cond_apply hR, ENNReal.toReal_mul,
      ENNReal.toReal_inv, inter_comm]
    exact mul_inv_cancel_left₀ h1 _
  rw [rsAcc, acceptRate, hτ, ← accept_eq hR hR0 hRc hs, h2, measureReal_def, cond_apply hm,
    ENNReal.toReal_mul, ENNReal.toReal_inv, accept, div_eq_inv_mul]
  rfl

/-- The chance that the first `k` samples are rejected and the next one is accepted. -/
public theorem draws_first_accepted [IsProbabilityMeasure μ] {A : Set α} (hA : MeasurableSet A)
    (k : ℕ) : (BestOfN.draws μ (k + 1)).real
      {v | (∀ i : Fin k, v i.castSucc ∈ Aᶜ) ∧ v (Fin.last k) ∈ A} = (1 - μ.real A) ^ k * μ.real A := by
  have h : {v : Fin (k + 1) → α | (∀ i : Fin k, v i.castSucc ∈ Aᶜ) ∧ v (Fin.last k) ∈ A} =
      univ.pi (Fin.snoc (fun _ => Aᶜ) A : Fin (k + 1) → Set α) := by
    ext v
    simp only [mem_ofPred_eq, mem_univ_pi, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
  rw [h, measureReal_def, BestOfN.draws, Measure.pi_pi, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow]
  rw [← measureReal_def, ← measureReal_def, probReal_compl_eq_one_sub hA]

/-- **The mean number of samples until acceptance** (print's equation (4)): `k + 1`
samples are drawn when the first `k` are rejected and the next is accepted. -/
public theorem hasSum_samples [IsProbabilityMeasure μ] (hR : MeasurableSet R)
    (hR0 : μ R ≠ 0) (hRc : μ Rᶜ ≠ 0) (hs : Measurable s) {τ : ℝ}
    (hτ : roc μ R s (fpr μ R s τ) = tpr μ R s τ) (hpos : 0 < accept μ s τ) :
    HasSum (fun k : ℕ => (k + 1 : ℝ) * (BestOfN.draws μ (k + 1)).real
        {v | (∀ i : Fin k, v i.castSucc ∈ {x | τ ≤ s x}ᶜ) ∧ v (Fin.last k) ∈ {x | τ ≤ s x}})
      (cost (μ.real R) (roc μ R s) (fpr μ R s τ)) := by
  have hm : MeasurableSet {x | τ ≤ s x} := measurableSet_le measurable_const hs
  simp_rw [draws_first_accepted hm]
  rw [cost, acceptRate, hτ, ← accept_eq hR hR0 hRc hs]
  change HasSum (fun k : ℕ => (k + 1 : ℝ) * ((1 - accept μ s τ) ^ k * accept μ s τ)) _
  set p := accept μ s τ with hp
  have hr : ‖1 - p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith [accept_le_one μ s τ]
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_right p
  have h2 := (hasSum_geometric_of_norm_lt_one hr).mul_right p
  have e : (fun k : ℕ => (k + 1 : ℝ) * ((1 - p) ^ k * p)) =
      fun k : ℕ => (k : ℝ) * (1 - p) ^ k * p + (1 - p) ^ k * p := by funext k; ring
  have hv : p⁻¹ = (1 - p) / (1 - (1 - p)) ^ 2 * p + (1 - (1 - p))⁻¹ * p := by
    have := hpos.ne'
    rw [sub_sub_cancel]; field_simp; ring
  rw [e, hv]
  exact h1.add h2

end Process

end AISafetyAtlas.Goodhart.TestTimeScaling

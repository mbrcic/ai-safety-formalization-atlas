module

public import AISafetyAtlas.Goodhart.TestTimeScaling.Realize
public import AISafetyAtlas.Goodhart.TestTimeScaling.Ties

/-!
# What an AUC guarantees

The AUC of a verifier is the probability that a right answer outscores a wrong one, with ties
counted half. This file finds everything it says about best of `N`. For a generator that is right
with probability `P` and a verifier with AUC `a`, the kept answer is right with a probability
between

* `success P ((1 - P) * (1 - a)) N`, which tends to `0` as `N` grows unless `a = 1`, and
* `bestCase P a N`, which tends to `1` if `P` and `a` are positive,

and every value in between is taken by some verifier with that AUC, if the verifier may use private
randomness. So below `1` an AUC promises nothing about large `N`. For one and for two draws the two
ends are equal and the AUC decides the accuracy (`success_eq_bestCase_two`). From three draws on they
are apart when `P` and `a` lie strictly between `0` and `1`; `bestCase_sub_success_three` gives the
width at three.

* `bonAcc_mem_Icc`, `exists_between_eq` -- the two bounds and the values between, for ROC curves.
* `auc_eq_area` -- the AUC is the area under the curve.
* `bestOfN_mem_Icc`, `range_bestOfN_eq` -- the same for verifiers. The generator is any
  probability space, held fixed, and the scores that take the values have a density.
* `bonShare_mem_Icc` -- the bounds for scores with ties, broken at random, when distinct scores keep
  a least distance.

## Provenance

C. Li, *The Exact Price of an Imperfect Verifier*, preprint, 2026, doi:10.5281/zenodo.24693576,
Theorem 3.5. Print fixes the share `P` and the AUC and lets the population vary. `AucPopulation`
states it that way. Here the generator is fixed too, which is stronger for the values taken. The
proof is not print's: the curves of one area are compared by a single crossing.
-/

open Filter MeasureTheory ProbabilityTheory Set AISafetyAtlas.Goodhart.BestOfN
open scoped Topology ENNReal

namespace AISafetyAtlas.Goodhart.TestTimeScaling

variable {π a : ℝ} {T T' : ℝ → ℝ}

/-! ## Curves -/

/-- The most accurate best of `N` can be at AUC `a`: a share `P * (1 - a)` of right answers scores
below every wrong one, and the rest above. -/
@[expose] public def bestCase (P a : ℝ) (N : ℕ) : ℝ :=
  (P * (1 - a)) ^ N + 1 - (P * (1 - a) + 1 - P) ^ N

/-- **For two draws the AUC decides the accuracy**: the two ends of the range agree, at
`P ^ 2 + 2 * P * (1 - P) * a`. -/
public theorem success_eq_bestCase_two (P a : ℝ) :
    success P ((1 - P) * (1 - a)) 2 = P ^ 2 + 2 * P * (1 - P) * a ∧
      bestCase P a 2 = P ^ 2 + 2 * P * (1 - P) * a := by
  constructor
  · unfold success; ring
  · unfold bestCase; ring

/-- **For three draws it does not**: the range has width `3 * P * (1 - P) * a * (1 - a)`. -/
public theorem bestCase_sub_success_three (P a : ℝ) :
    bestCase P a 3 - success P ((1 - P) * (1 - a)) 3 = 3 * P * (1 - P) * a * (1 - a) := by
  unfold success bestCase; ring

/-- The upper end tends to `1`. -/
public theorem bestCase_tendsto_one {P a : ℝ} (hP : 0 < P) (hP1 : P ≤ 1) (ha : 0 < a)
    (ha1 : a ≤ 1) : Tendsto (bestCase P a) atTop (𝓝 1) := by
  have h0 : 0 < P * a := mul_pos hP ha
  have h1 : 0 ≤ P * (1 - a) := mul_nonneg hP.le (sub_nonneg.2 ha1)
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one h1
    (by linarith : P * (1 - a) < 1)).add_const 1
  have h3 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := P * (1 - a) + 1 - P) (by linarith)
    (by linarith)
  have h := h2.sub h3
  rw [zero_add, sub_zero] at h
  exact h

/-- The tangent line of a power lies below it. -/
private theorem tangent_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    y ^ (n + 1) + (n + 1) * y ^ n * (x - y) ≤ x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hx
    have h2 : 0 ≤ ((n : ℝ) + 1) * y ^ n * (x - y) ^ 2 := by positivity
    push_cast
    calc y ^ (n + 1 + 1) + ((n : ℝ) + 1 + 1) * y ^ (n + 1) * (x - y)
        = x * (y ^ (n + 1) + (n + 1) * y ^ n * (x - y)) - (n + 1) * y ^ n * (x - y) ^ 2 := by ring
      _ ≤ x ^ (n + 1 + 1) := by rw [pow_succ' x]; linarith

private theorem roc_integrable (hT : IsRocCurve T) : IntervalIntegrable T volume 0 1 := by
  apply MonotoneOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact hT.mono

/-- **Of two curves with the same area, the one that starts lower is worse.** -/
public theorem bonAcc_le_of_crossing (hT : IsRocCurve T) (hT' : IsRocCurve T') (h0 : 0 ≤ π)
    (h1 : π ≤ 1) (hA : ∫ F in (0 : ℝ)..1, T F = ∫ F in (0 : ℝ)..1, T' F) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (hlo : ∀ F ∈ Ico 0 c, T F ≤ T' F) (hhi : ∀ F ∈ Ioc c 1, T' F ≤ T F)
    (N : ℕ) : bonAcc π T N ≤ bonAcc π T' N := by
  have key : ∫ F in (0 : ℝ)..1, reject π T' F ^ (N - 1) ≤
      ∫ F in (0 : ℝ)..1, reject π T F ^ (N - 1) := by
    rcases hN : N - 1 with _ | n
    · simp
    have hi := reject_pow_intervalIntegrable hT h0 h1 (n + 1) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)
    have hi' := reject_pow_intervalIntegrable hT' h0 h1 (n + 1) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)
    have hd : IntervalIntegrable (fun F => ((n : ℝ) + 1) * reject π T' c ^ n * (π * (T' F - T F)))
        volume 0 1 := (((roc_integrable hT').sub (roc_integrable hT)).const_mul π).const_mul _
    have hz : ∫ F in (0 : ℝ)..1, ((n : ℝ) + 1) * reject π T' c ^ n * (π * (T' F - T F)) = 0 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (roc_integrable hT') (roc_integrable hT), hA]
      simp
    have hle := intervalIntegral.integral_mono_on zero_le_one (hi'.add hd) hi fun F hF => ?_
    · rw [intervalIntegral.integral_add hi' hd, hz, add_zero] at hle
      exact hle
    · have hr := reject_nonneg hT h0 h1 hF
      have hr' := reject_nonneg hT' h0 h1 hF
      have hrc := reject_nonneg hT' h0 h1 hc
      have ht := tangent_le hr hr' n
      have hsub : reject π T F - reject π T' F = π * (T' F - T F) := by unfold reject; ring
      rw [hsub] at ht
      refine le_trans ?_ ht
      have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      simp only [mul_assoc]
      refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hn) _
      rcases lt_trichotomy F c with h | rfl | h
      · exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hrc (reject_antitoneOn hT' h0 h1 hF hc h.le) n)
          (mul_nonneg h0 (sub_nonneg.2 (hlo F ⟨hF.1, h⟩)))
      · exact le_rfl
      · exact mul_le_mul_of_nonpos_right
          (pow_le_pow_left₀ hr' (reject_antitoneOn hT' h0 h1 hc hF h.le) n)
          (mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.2 (hhi F ⟨h, hF.2⟩)))
  have := mul_le_mul_of_nonneg_left key
    (mul_nonneg (sub_nonneg.2 h1) (Nat.cast_nonneg (α := ℝ) N))
  unfold bonAcc
  linarith

/-- Curves of area `a`. At `θ = 0` it is `0` up to `1 - a` and `1` after, the worst case; at
`θ = 1` it is `a` everywhere below `1`, the best case. -/
@[expose] public noncomputable def between (a θ F : ℝ) : ℝ :=
  if F < 1 - a then θ * a else if F < 1 then 1 - θ + θ * a else 1

public theorem isRocCurve_between (ha : a ∈ Icc (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsRocCurve (between a θ) := by
  have h1 : 0 ≤ θ * a := mul_nonneg hθ.1 ha.1
  have h2 : θ * a ≤ θ := mul_le_of_le_one_right hθ.1 ha.2
  have h3 := hθ.2
  have h4 := ha.1
  refine ⟨fun x _ y _ hxy => ?_, ?_, ?_⟩
  · unfold between; split_ifs <;> linarith
  · unfold between; split_ifs <;> linarith
  · unfold between; rw [if_neg (by linarith), if_neg (lt_irrefl _)]

public theorem rightCont_between (a θ : ℝ) : RightCont (between a θ) := by
  intro F hF
  by_cases h : F < 1 - a
  · refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => θ * a)
      continuousWithinAt_const ?_ (if_pos h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with x hx
    exact if_pos hx
  · refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => 1 - θ + θ * a)
      continuousWithinAt_const ?_ (by rw [between, if_neg h, if_pos hF.2])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hF.2), self_mem_nhdsWithin]
      with x hx hx'
    have h' : F ≤ x := hx'
    have h'' : x < 1 := hx
    rw [between, if_neg (by linarith), if_pos h'']

/-- Integrals over the two pieces. -/
private theorem integral_between (ha : a ∈ Icc (0 : ℝ) 1) {θ : ℝ} (g : ℝ → ℝ → ℝ)
    (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) :
    ∫ F in (0 : ℝ)..1, g F (between a θ F) =
      (∫ F in (0 : ℝ)..(1 - a), g F (θ * a)) + ∫ F in (1 - a)..1, g F (1 - θ + θ * a) := by
  have hc0 : 0 ≤ 1 - a := sub_nonneg.2 ha.2
  have hc1 : 1 - a ≤ 1 := by linarith [ha.1]
  have e1 : EqOn (fun F => g F (θ * a)) (fun F => g F (between a θ F)) (Ioo 0 (1 - a)) :=
    fun F hF => by simp only [between, if_pos hF.2]
  have e2 : EqOn (fun F => g F (1 - θ + θ * a)) (fun F => g F (between a θ F)) (Ioo (1 - a) 1) :=
    fun F hF => by simp only [between, if_neg hF.1.not_gt, if_pos hF.2]
  have c1 : Continuous fun F => g F (θ * a) := hg.comp (by fun_prop : Continuous fun F => (F, θ * a))
  have c2 : Continuous fun F => g F (1 - θ + θ * a) :=
    hg.comp (by fun_prop : Continuous fun F => (F, 1 - θ + θ * a))
  have i1 : IntervalIntegrable (fun F => g F (between a θ F)) volume 0 (1 - a) :=
    (c1.intervalIntegrable _ _).congr_uIoo (by rwa [uIoo_of_le hc0])
  have i2 : IntervalIntegrable (fun F => g F (between a θ F)) volume (1 - a) 1 :=
    (c2.intervalIntegrable _ _).congr_uIoo (by rwa [uIoo_of_le hc1])
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_Ioo_of_le hc0 e1,
    intervalIntegral.integral_congr_Ioo_of_le hc1 e2]

public theorem area_between (ha : a ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    ∫ F in (0 : ℝ)..1, between a θ F = a := by
  rw [integral_between ha (fun _ y => y) continuous_snd]
  simp; ring

/-- The accuracy at `θ = 0`. -/
public theorem bonAcc_between_zero (h0 : 0 ≤ π) (h1 : π < 1) (ha : a ∈ Icc (0 : ℝ) 1) {N : ℕ}
    (hN : 1 ≤ N) : bonAcc π (between a 0) N = success π ((1 - π) * (1 - a)) N := by
  have hq : 0 < 1 - π := sub_pos.2 h1
  rw [← bonAcc_step h0 h1 (mul_nonneg hq.le (sub_nonneg.2 ha.2))
    (mul_le_of_le_one_right hq.le (by linarith [ha.1])) hN]
  refine bonAcc_congr (fun F hF => ?_) π N
  rw [mul_div_cancel_left₀ _ hq.ne']
  unfold between
  split_ifs <;> simp

/-- The accuracy at `θ = 1`. -/
public theorem bonAcc_between_one (h1 : π < 1) (a : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    bonAcc π (between a 1) N = bestCase π a N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hq : 1 - π ≠ 0 := (sub_pos.2 h1).ne'
  have e : EqOn (fun F => (1 - π * a - (1 - π) * (F - 0)) ^ n)
      (fun F => reject π (between a 1) F ^ n) (Ioo 0 1) := fun F hF => by
    have : between a 1 F = a := by unfold between; split_ifs with h h' <;> first | simp | exact absurd hF.2 h'
    simp only [reject, this]; ring
  have h := integral_affine_pow (a := 0) (b := 1) (X := 1 - π * a) hq n
  rw [bonAcc, Nat.add_sub_cancel, ← intervalIntegral.integral_congr_Ioo_of_le zero_le_one e,
    mul_assoc, h, bestCase]
  field_simp
  ring

/-- **Accuracy is bounded by the area under the curve**, on both sides. -/
public theorem bonAcc_mem_Icc (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π < 1) {N : ℕ} (hN : 1 ≤ N) :
    bonAcc π T N ∈ Icc (success π ((1 - π) * (1 - ∫ F in (0 : ℝ)..1, T F)) N)
      (bestCase π (∫ F in (0 : ℝ)..1, T F) N) := by
  set a := ∫ F in (0 : ℝ)..1, T F with hadef
  have ha : a ∈ Icc (0 : ℝ) 1 := by
    refine ⟨intervalIntegral.integral_nonneg zero_le_one fun F hF => hT.nonneg hF, ?_⟩
    have := intervalIntegral.integral_mono_on zero_le_one (roc_integrable hT)
      (intervalIntegrable_const (c := (1 : ℝ))) fun F hF => hT.le_one hF
    simpa using this
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  constructor
  · rw [← bonAcc_between_zero h0 h1 ha hN]
    refine bonAcc_le_of_crossing (isRocCurve_between ha hz) hT h0 h1.le (area_between ha 0)
      (c := 1 - a) ⟨sub_nonneg.2 ha.2, by linarith [ha.1]⟩ (fun F hF => ?_) (fun F hF => ?_) N
    · rw [between, if_pos hF.2, zero_mul]
      exact hT.nonneg ⟨hF.1, by linarith [hF.2, ha.1]⟩
    · have : between a 0 F = 1 := by
        unfold between; rw [if_neg hF.1.not_gt]; split_ifs <;> simp
      rw [this]
      exact hT.le_one ⟨by linarith [hF.1, ha.2], hF.2⟩
  · rw [← bonAcc_between_one h1 a hN]
    set S := {F | F ∈ Icc (0 : ℝ) 1 ∧ T F ≤ a} with hS
    have hb : BddAbove S := ⟨1, fun F hF => hF.1.2⟩
    have hval : ∀ F < 1, between a 1 F = a := fun F hF => by
      unfold between; split_ifs <;> simp
    refine bonAcc_le_of_crossing hT (isRocCurve_between ha ho) h0 h1.le (area_between ha 1).symm
      (c := sSup S) ⟨Real.sSup_nonneg fun F hF => hF.1.1, Real.sSup_le (fun F hF => hF.1.2) zero_le_one⟩
      (fun F hF => ?_) (fun F hF => ?_) N
    · have hne : S.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty.1 h, Real.sSup_empty] at hF
        exact hF.1.not_gt hF.2
      obtain ⟨G, hG, hFG⟩ := exists_lt_of_lt_csSup hne hF.2
      rw [hval F (hFG.trans_le hG.1.2)]
      exact (hT.mono ⟨hF.1, (hFG.trans_le hG.1.2).le⟩ hG.1 hFG.le).trans hG.2
    · have hF0 : 0 ≤ F := (Real.sSup_nonneg fun F hF => hF.1.1).trans hF.1.le
      rcases hF.2.eq_or_lt with rfl | hlt
      · rw [hT.one, (isRocCurve_between ha ho).one]
      · rw [hval F hlt]
        by_contra! h
        exact (le_csSup hb ⟨⟨hF0, hF.2⟩, h.le⟩).not_gt hF.1

/-- **Every value in between is taken.** -/
public theorem exists_between_eq (h0 : 0 ≤ π) (h1 : π < 1) (ha : a ∈ Icc (0 : ℝ) 1) {N : ℕ}
    (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Icc (success π ((1 - π) * (1 - a)) N) (bestCase π a N)) :
    ∃ θ ∈ Icc (0 : ℝ) 1, bonAcc π (between a θ) N = x := by
  have hc : Continuous fun θ => bonAcc π (between a θ) N := by
    have e : ∀ θ, bonAcc π (between a θ) N = 1 - (1 - π) * N *
        ((∫ F in (0 : ℝ)..(1 - a), ((1 - π) * (1 - F) + π * (1 - θ * a)) ^ (N - 1)) +
          ∫ F in (1 - a)..1, ((1 - π) * (1 - F) + π * (1 - (1 - θ + θ * a))) ^ (N - 1)) := fun θ => by
      rw [bonAcc, ← integral_between ha
        (fun F y => ((1 - π) * (1 - F) + π * (1 - y)) ^ (N - 1)) (by fun_prop)]
      rfl
    simp only [e]
    refine continuous_const.sub (continuous_const.mul (Continuous.add ?_ ?_)) <;>
    · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      unfold Function.uncurry
      fun_prop
  rw [← bonAcc_between_zero h0 h1 ha hN, ← bonAcc_between_one h1 a hN] at hx
  exact intermediate_value_Icc zero_le_one hc.continuousOn hx

/-! ## Verifiers -/

section Verifier

universe u

variable {α : Type u} [MeasurableSpace α] {μ : Measure α} {R : Set α} {s : α → ℝ}

/-- The AUC of a score `s` for the right answers `R`: a wrong and a right answer are drawn
independently, and it counts how often the right one scores higher, with ties counted half. -/
@[expose] public noncomputable def auc (μ : Measure α) (R : Set α) (s : α → ℝ) : ℝ :=
  ((μ[|Rᶜ]).prod (μ[|R])).real {p | s p.1 < s p.2} +
    ((μ[|Rᶜ]).prod (μ[|R])).real {p | s p.1 = s p.2} / 2

private theorem win_measurable (hs : Measurable s) :
    MeasurableSet {p : α × α | s p.1 < s p.2} :=
  measurableSet_lt (hs.comp measurable_fst) (hs.comp measurable_snd)

private theorem tie_measurable (hs : Measurable s) :
    MeasurableSet {p : α × α | s p.1 = s p.2} :=
  measurableSet_eq_fun (hs.comp measurable_fst) (hs.comp measurable_snd)

/-- Without atoms among the wrong answers no right answer ties a wrong one. -/
public theorem auc_tie_null (ν₀ ν₁ : Measure α) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hs : Measurable s) (hna : ∀ c, ν₀ (s ⁻¹' {c}) = 0) :
    (ν₀.prod ν₁) {p | s p.1 = s p.2} = 0 := by
  rw [Measure.prod_apply_symm (tie_measurable hs)]
  exact lintegral_eq_zero_of_ae_eq_zero (.of_forall fun y => hna (s y))

/-- **The AUC is the area under the ROC curve.** -/
public theorem auc_eq_area [IsProbabilityMeasure μ] (hR : MeasurableSet R) (hs : Measurable s)
    (hR0 : μ R ≠ 0) (hRc : μ Rᶜ ≠ 0) (hna : ∀ c, μ (Rᶜ ∩ s ⁻¹' {c}) = 0) :
    auc μ R s = ∫ F in (0 : ℝ)..1, roc μ R s F := by
  have := cond_isProbabilityMeasure hR0
  have := cond_isProbabilityMeasure hRc
  have hna' : ∀ c, μ[|Rᶜ] (s ⁻¹' {c}) = 0 := fun c => by
    rw [cond_apply hR.compl, hna, mul_zero]
  have h0 := auc_tie_null (μ[|Rᶜ]) (μ[|R]) hs hna'
  have h0' : ((μ[|Rᶜ]).prod (μ[|R])).real {p | s p.1 = s p.2} = 0 := by
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  rw [← auroc_eq hs hR0 hRc hna', auc, h0', zero_div, add_zero]
  refine measureReal_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp
  exact propext ⟨le_of_lt, fun h => lt_of_le_of_ne h hp⟩

/-- The AUC is a probability. -/
public theorem auc_mem_Icc [IsProbabilityMeasure μ] (hs : Measurable s) (hR0 : μ R ≠ 0)
    (hRc : μ Rᶜ ≠ 0) : auc μ R s ∈ Icc (0 : ℝ) 1 := by
  have := cond_isProbabilityMeasure hR0
  have := cond_isProbabilityMeasure hRc
  have h : ((μ[|Rᶜ]).prod (μ[|R])).real {p | s p.1 < s p.2} +
      ((μ[|Rᶜ]).prod (μ[|R])).real {p | s p.1 = s p.2} ≤ 1 := by
    have hd : Disjoint {p : α × α | s p.1 < s p.2} {p | s p.1 = s p.2} :=
      Set.disjoint_left.2 fun p h1 h2 => (ne_of_lt h1) h2
    rw [← measureReal_union hd (tie_measurable hs)]
    exact measureReal_le_one
  have h1 := measureReal_nonneg (μ := (μ[|Rᶜ]).prod (μ[|R])) (s := {p | s p.1 < s p.2})
  have h2 := measureReal_nonneg (μ := (μ[|Rᶜ]).prod (μ[|R])) (s := {p | s p.1 = s p.2})
  unfold auc
  constructor <;> linarith

/-- **What an AUC guarantees.** For any verifier that gives no single score positive probability
among wrong answers, and any way of breaking ties. -/
public theorem bestOfN_mem_Icc [IsProbabilityMeasure μ] (hR : MeasurableSet R) (hs : Measurable s)
    (hR0 : μ R ≠ 0) (hRc : μ Rᶜ ≠ 0) (hna : ∀ c, μ (Rᶜ ∩ s ⁻¹' {c}) = 0) {N : ℕ} (hN : 1 ≤ N)
    {sel : (Fin N → α) → Fin N} (hsel : KeepsBest s sel) :
    (draws μ N).real {v | v (sel v) ∈ R} ∈
      Icc (success (μ.real R) ((1 - μ.real R) * (1 - auc μ R s)) N)
        (bestCase (μ.real R) (auc μ R s) N) := by
  rw [bestOfN_eq_bonAcc hR hs hR0 hRc hna hN hsel, auc_eq_area hR hs hR0 hRc hna]
  refine bonAcc_mem_Icc (isRocCurve_roc hs hR0 hRc) measureReal_nonneg ?_ hN
  have := probReal_compl_eq_one_sub (μ := μ) hR
  have h : 0 < μ.real Rᶜ := ENNReal.toReal_pos hRc (measure_ne_top _ _)
  linarith

/-- **The exact range at a given AUC.** The generator is fixed and the verifier varies over the
scores with a density, which may use private randomness. -/
public theorem range_bestOfN_eq (μ : Measure α) [IsProbabilityMeasure μ] (hR : MeasurableSet R)
    (hR0 : μ R ≠ 0) (hRc : μ Rᶜ ≠ 0) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    {x | ∃ (ν : Measure (ℝ × ℝ)) (s : α × (ℝ × ℝ) → ℝ), IsProbabilityMeasure ν ∧ Measurable s ∧
        (μ.prod ν).map s ≪ volume ∧ auc (μ.prod ν) (R ×ˢ univ) s = a ∧
        ∀ sel : (Fin N → α × (ℝ × ℝ)) → Fin N, KeepsBest s sel →
          (draws (μ.prod ν) N).real {v | v (sel v) ∈ R ×ˢ univ} = x} =
      Icc (success (μ.real R) ((1 - μ.real R) * (1 - a)) N) (bestCase (μ.real R) a N) := by
  have hc : (R ×ˢ (univ : Set (ℝ × ℝ)))ᶜ = Rᶜ ×ˢ univ := by ext ⟨x, y⟩; simp
  have h1 : μ.real R < 1 := by
    have := probReal_compl_eq_one_sub (μ := μ) hR
    have h : 0 < μ.real Rᶜ := ENNReal.toReal_pos hRc (measure_ne_top _ _)
    linarith
  ext x
  constructor
  · rintro ⟨ν, s, hν, hs, hac, rfl, hx⟩
    have e : (μ.prod ν).real (R ×ˢ univ) = μ.real R := by
      rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, measureReal_def]
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    choose sel hsel using fun v : Fin N → α × (ℝ × ℝ) => Finite.exists_max fun i => s (v i)
    rw [← hx sel hsel, ← e]
    exact bestOfN_mem_Icc (hR.prod .univ) hs (by rwa [Measure.prod_prod, measure_univ, mul_one])
      (by rwa [hc, Measure.prod_prod, measure_univ, mul_one]) (no_atom_of_ac hs hac _) hN hsel
  · intro hx
    obtain ⟨θ, hθ, hxθ⟩ := exists_between_eq measureReal_nonneg h1 ha hN hx
    obtain ⟨ν, s, hν, hs, -, hac, hroc, hsel⟩ := exists_verifier_bonAcc μ hR hR0 hRc
      (isRocCurve_between ha hθ) (rightCont_between a θ)
    refine ⟨ν, s, hν, hs, hac, ?_, fun sel h => (hsel N hN sel h).trans hxθ⟩
    rw [auc_eq_area (hR.prod .univ) hs (by rwa [Measure.prod_prod, measure_univ, mul_one])
      (by rwa [hc, Measure.prod_prod, measure_univ, mul_one]) (no_atom_of_ac hs hac _),
      ← area_between ha θ]
    exact intervalIntegral.integral_congr fun F hF => hroc (by rwa [uIcc_of_le zero_le_one] at hF)

private theorem smooth_no_atom (ν : Measure α) [IsProbabilityMeasure ν] (hs : Measurable s)
    {ε : ℝ} (hε : 0 < ε) (c : ℝ) : (ν.prod noise) (smooth s ε ⁻¹' {c}) = 0 := by
  rw [Measure.measure_prod_null (smooth_measurable hs ε (measurableSet_singleton c))]
  refine .of_forall fun x => ?_
  have : Prod.mk x ⁻¹' (smooth s ε ⁻¹' {c}) = {(c - s x) / (ε / 2)} := by
    ext ξ
    simp only [mem_preimage, smooth, mem_singleton_iff]
    constructor
    · rintro rfl; field_simp; ring
    · rintro rfl; field_simp; ring
  change noise (Prod.mk x ⁻¹' (smooth s ε ⁻¹' {c})) = 0
  rw [this, measure_singleton]

/-- Two independent pairs, regrouped by coordinate. -/
private theorem regroup {β γ δ : Type*} [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ) [SFinite μ₁] [SFinite μ₂]
    [SFinite μ₃] [SFinite μ₄] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μ₁.prod μ₂).prod (μ₃.prod μ₄)) ((μ₁.prod μ₃).prod (μ₂.prod μ₄)) := by
  have a1 := measurePreserving_prodAssoc μ₁ μ₂ (μ₃.prod μ₄)
  have a2 := (measurePreserving_prodAssoc μ₂ μ₃ μ₄).symm
  have a3 := (Measure.measurePreserving_swap (μ := μ₂) (ν := μ₃)).prod (.id μ₄)
  have a4 := measurePreserving_prodAssoc μ₃ μ₂ μ₄
  have a5 := (measurePreserving_prodAssoc μ₁ μ₃ (μ₂.prod μ₄)).symm
  exact a5.comp (((MeasurePreserving.id μ₁).prod (a4.comp (a3.comp a2))).comp a1)

/-- Breaking ties by a small random perturbation keeps the AUC. -/
public theorem auc_smooth (μ : Measure α) [IsProbabilityMeasure μ] {R : Set α}
    (hR0 : μ R ≠ 0) (hRc : μ Rᶜ ≠ 0) {s : α → ℝ} (hs : Measurable s) {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ x y, s x < s y → s x + ε ≤ s y) :
    auc (μ.prod noise) (R ×ˢ univ) (smooth s ε) = auc μ R s := by
  have := cond_isProbabilityMeasure hR0
  have := cond_isProbabilityMeasure hRc
  have hc : (R ×ˢ (univ : Set ℝ))ᶜ = Rᶜ ×ˢ univ := by ext ⟨x, y⟩; simp
  have hcond : ∀ S : Set α, (μ.prod noise)[|S ×ˢ univ] = (μ[|S]).prod noise := fun S => by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_prod, measure_univ, mul_one,
      ← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_smul_left]
  have hsm := smooth_measurable hs ε
  have h0 := auc_tie_null ((μ[|Rᶜ]).prod noise) ((μ[|R]).prod noise) hsm
    (smooth_no_atom (μ[|Rᶜ]) hs hε)
  -- one of two independent noises is the smaller with probability one half
  have hhalf : (noise.prod noise).real {q : ℝ × ℝ | q.1 < q.2} = 1 / 2 := by
    have hswap : (noise.prod noise).real {q : ℝ × ℝ | q.2 < q.1} =
        (noise.prod noise).real {q : ℝ × ℝ | q.1 < q.2} :=
      (Measure.measurePreserving_swap (μ := noise) (ν := noise)).measureReal_preimage
        (measurableSet_lt measurable_fst measurable_snd).nullMeasurableSet
    have hle : (noise.prod noise).real {q : ℝ × ℝ | q.1 < q.2}ᶜ =
        (noise.prod noise).real {q : ℝ × ℝ | q.2 < q.1} := by
      apply measureReal_congr
      have ht := auc_tie_null noise noise measurable_id
        (fun c => by simp)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 ht] with q hq
      refine propext ⟨fun h => ?_, fun h => ?_⟩
      · exact lt_of_le_of_ne (not_lt.1 h) (Ne.symm hq)
      · exact not_lt.2 (le_of_lt h)
    have h2 : (noise.prod noise).real {q : ℝ × ℝ | q.1 < q.2}ᶜ =
        1 - (noise.prod noise).real {q : ℝ × ℝ | q.1 < q.2} :=
      probReal_compl_eq_one_sub (win_measurable measurable_id)
    rw [hle, hswap] at h2
    linarith
  have hmp := regroup (μ[|Rᶜ]) noise (μ[|R]) noise
  have hpre : {p : (α × ℝ) × (α × ℝ) | smooth s ε p.1 < smooth s ε p.2}
      =ᵐ[((μ[|Rᶜ]).prod noise).prod ((μ[|R]).prod noise)]
      (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ⁻¹'
        ({p | s p.1 < s p.2} ×ˢ univ ∪ {p | s p.1 = s p.2} ×ˢ {q | q.1 < q.2}) := by
    have hn : ∀ᵐ p ∂((μ[|Rᶜ]).prod noise).prod ((μ[|R]).prod noise),
        p.1.2 ∈ Ioo (-1 : ℝ) 1 ∧ p.2.2 ∈ Ioo (-1 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_snd.ae noise_ae)).and
      (Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_snd.ae noise_ae))
    filter_upwards [hn] with p ⟨⟨h1, h2⟩, h3, h4⟩
    refine propext ?_
    change smooth s ε p.1 < smooth s ε p.2 ↔
      (s p.1.1 < s p.2.1 ∧ True) ∨ (s p.1.1 = s p.2.1 ∧ p.1.2 < p.2.2)
    unfold smooth
    rcases lt_trichotomy (s p.1.1) (s p.2.1) with h | h | h
    · have := hgap _ _ h
      refine iff_of_true (by nlinarith) (Or.inl ⟨h, trivial⟩)
    · rw [h]
      constructor
      · intro h'; exact Or.inr ⟨rfl, by nlinarith⟩
      · rintro (⟨h', -⟩ | ⟨-, h'⟩)
        · exact absurd h' (lt_irrefl _)
        · nlinarith
    · have := hgap _ _ h
      refine iff_of_false (by nlinarith) ?_
      rintro (⟨h', -⟩ | ⟨h', -⟩) <;> linarith
  have hm1 := win_measurable hs
  have hm2 := tie_measurable hs
  have hm3 : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} := measurableSet_lt measurable_fst measurable_snd
  have h0' : (((μ[|Rᶜ]).prod noise).prod ((μ[|R]).prod noise)).real
      {p | smooth s ε p.1 = smooth s ε p.2} = 0 := by
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  rw [auc, hc, hcond, hcond, h0',
    measureReal_congr hpre, hmp.measureReal_preimage
      ((hm1.prod .univ).union (hm2.prod hm3)).nullMeasurableSet,
    measureReal_union (Set.disjoint_left.2 fun p h1 h2 => (ne_of_lt h1.1) h2.1) (hm2.prod hm3),
    measureReal_prod_prod, measureReal_prod_prod, hhalf, auc]
  simp [div_eq_mul_inv]

/-- **What an AUC guarantees, for scores with ties.** Distinct scores are at least `ε` apart, and
ties are broken at random. -/
public theorem bonShare_mem_Icc (μ : Measure α) [IsProbabilityMeasure μ] {R : Set α}
    (hR : MeasurableSet R) (hR0 : μ R ≠ 0) (hRc : μ Rᶜ ≠ 0) {s : α → ℝ} (hs : Measurable s)
    {ε : ℝ} (hε : 0 < ε) (hgap : ∀ x y, s x < s y → s x + ε ≤ s y) {N : ℕ} (hN : 1 ≤ N) :
    bonShare μ R s N ∈ Icc (success (μ.real R) ((1 - μ.real R) * (1 - auc μ R s)) N)
      (bestCase (μ.real R) (auc μ R s) N) := by
  have hc : (R ×ˢ (univ : Set ℝ))ᶜ = Rᶜ ×ˢ univ := by ext ⟨x, y⟩; simp
  have hsm := smooth_measurable hs ε
  have hR0' : (μ.prod noise) (R ×ˢ univ) ≠ 0 := by rwa [Measure.prod_prod, measure_univ, mul_one]
  have hRc' : (μ.prod noise) (R ×ˢ univ)ᶜ ≠ 0 := by
    rwa [hc, Measure.prod_prod, measure_univ, mul_one]
  have h : 0 < μ.real Rᶜ := ENNReal.toReal_pos hRc (measure_ne_top _ _)
  have h' := probReal_compl_eq_one_sub (μ := μ) hR
  rw [bonShare_eq_bonAcc μ hR hR0 hRc hs hε hgap hN, ← auc_smooth μ hR0 hRc hs hε hgap,
    auc_eq_area (hR.prod .univ) hsm hR0' hRc'
      (fun c => measure_mono_null inter_subset_right (smooth_no_atom μ hs hε c))]
  exact bonAcc_mem_Icc (isRocCurve_roc hsm hR0' hRc') measureReal_nonneg (by linarith) hN

end Verifier

/-- For a score that never varies, best of two with ties broken at random is right as often as one
draw. -/
public theorem bonShare_const_two {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {R : Set α}
    (hR : MeasurableSet R) (hR0 : μ R ≠ 0) (hRc : μ Rᶜ ≠ 0) (c : ℝ) :
    bonShare μ R (fun _ => c) 2 = μ.real R := by
  have := cond_isProbabilityMeasure hR0
  have := cond_isProbabilityMeasure hRc
  have ha : auc μ R (fun _ => c) = 1 / 2 := by simp [auc]
  have h := bonShare_mem_Icc μ hR hR0 hRc (s := fun _ => c) measurable_const one_pos
    (fun _ _ h => absurd h (lt_irrefl _)) (N := 2) one_le_two
  rw [ha, (success_eq_bestCase_two _ _).1, (success_eq_bestCase_two _ _).2, Icc_self,
    mem_singleton_iff] at h
  rw [h]; ring

end AISafetyAtlas.Goodhart.TestTimeScaling

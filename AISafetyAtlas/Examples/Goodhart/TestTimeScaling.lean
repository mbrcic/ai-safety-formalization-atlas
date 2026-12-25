module

public import AISafetyAtlas.Examples.Goodhart.BestOfN
public import AISafetyAtlas.Goodhart.TestTimeScaling.Extrapolate
public import AISafetyAtlas.Goodhart.TestTimeScaling.PiecewiseLinear
public import AISafetyAtlas.Goodhart.TestTimeScaling.RewardLimit
public import AISafetyAtlas.Goodhart.TestTimeScaling.Ties
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# One verifier, two ways to spend samples

A model is right half the time, like a coin (`coin`). Its verifier has the ROC curve
`min 1 (2 F)`: the true positive rate is twice the false positive rate until every
right answer is accepted.

* Rejection sampling at two samples on average is right with probability `2/3`,
  and no amount of compute improves on that (`reject_at_two`, `ceiling_reject`).
* Best of two is right with probability `5/8` (`best_of_two`), and best of `N`
  climbs to the same `2/3` (`ceiling_best`).
* Another verifier of the same coin behaves like this one to within `1/100` for every
  `N ≤ 100` and still falls to accuracy `0`; a third rises to `1` (`hundred_samples`).

`kink_verifier` builds the first one. A score that never varies shows what ties do
to the definition of the curve in the ICLR text (`constant_score`). `staircase` is a
polygon with infinitely many corners, and under the square root there is no ceiling
although no right answer outscores every wrong one (`sqrt_no_ceiling`).
-/

namespace AISafetyAtlas.Examples.Goodhart.TestTimeScaling

open Filter MeasureTheory ProbabilityTheory Set
open AISafetyAtlas.Goodhart.TestTimeScaling AISafetyAtlas.Goodhart.BestOfN
open scoped ENNReal Topology

/-! ## A generator that is right half the time -/

/-- A fair coin: `true` is right. -/
@[expose] public noncomputable def coin : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false

public instance : IsProbabilityMeasure coin := by
  constructor
  simp only [coin, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem coin_true : coin {true} = ENNReal.ofReal (1 / 2) := by simp [coin]

theorem coin_compl : coin {true}ᶜ = ENNReal.ofReal (1 / 2) := by simp [coin]

public theorem coin_true_real : coin.real {true} = 1 / 2 := by
  rw [measureReal_def, coin_true, ENNReal.toReal_ofReal (by norm_num)]

public theorem coin_true_ne : coin {true} ≠ 0 := by rw [coin_true]; simp

public theorem coin_compl_ne : coin {true}ᶜ ≠ 0 := by rw [coin_compl]; simp

/-! ## The curve `min 1 (2 F)` -/

/-- Twice the false positive rate, up to `1`. -/
@[expose] public noncomputable def kink (F : ℝ) : ℝ := min 1 (2 * F)

public theorem kink_isRocCurve : IsRocCurve kink :=
  ⟨fun x _ y _ h => min_le_min_left 1 (by linarith), by simp [kink], by norm_num [kink]⟩

public theorem kink_concave : ConcaveOn ℝ (Icc 0 1) kink :=
  (concaveOn_const 1 (convex_Icc 0 1)).inf
    ((LinearMap.mulLeft ℝ (2 : ℝ)).concaveOn (convex_Icc 0 1))

public theorem kink_rightCont : RightCont kink := fun x _ =>
  Continuous.continuousWithinAt (by unfold kink; fun_prop)

theorem kink_low {F : ℝ} (h : F ≤ 1 / 2) : kink F = 2 * F := min_eq_right (by linarith)

theorem kink_high {F : ℝ} (h : 1 / 2 ≤ F) : kink F = 1 := min_eq_left (by linarith)

theorem kink_slope_zero : HasDerivWithinAt kink 2 (Ici 0) 0 := by
  have h : HasDerivWithinAt (fun F : ℝ => 2 * F) (2 * 1) (Ici 0) 0 :=
    (hasDerivWithinAt_id 0 _).const_mul 2
  rw [mul_one] at h
  refine h.congr_of_eventuallyEq ?_ (by simp [kink])
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with y hy using kink_low hy.le

theorem half_pos' : (0 : ℝ) < 1 / 2 := by norm_num
theorem half_lt_one' : (1 / 2 : ℝ) < 1 := by norm_num

/-- The area under the curve is `3/4`, so the second sample gains `1/8`. -/
public theorem best_of_two : bonAcc (1 / 2) kink 2 = 5 / 8 := by
  have hI : ∀ a b : ℝ, IntervalIntegrable kink volume a b := fun a b =>
    Continuous.intervalIntegrable (by unfold kink; fun_prop) a b
  have h1 : ∫ F in (0 : ℝ)..(1 / 2), kink F = ∫ F in (0 : ℝ)..(1 / 2), 2 * F :=
    intervalIntegral.integral_congr fun F hF => by
      rw [uIcc_of_le (by norm_num)] at hF; exact kink_low hF.2
  have h2 : ∫ F in (1 / 2 : ℝ)..1, kink F = ∫ F in (1 / 2 : ℝ)..1, (1 : ℝ) :=
    intervalIntegral.integral_congr fun F hF => by
      rw [uIcc_of_le (by norm_num)] at hF; exact kink_high hF.1
  have h := bonAcc_two_sub (π := 1 / 2) kink_isRocCurve
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (1 / 2)) (hI (1 / 2) 1), h1, h2,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    bonAcc_one] at h
  norm_num at h ⊢
  linarith

/-- At false positive rate `1/3` rejection sampling uses two samples on average and
is right with probability `2/3`. -/
public theorem reject_at_two :
    cost (1 / 2) kink (1 / 3) = 2 ∧ rsAcc (1 / 2) kink (1 / 3) = 2 / 3 := by
  have h : kink (1 / 3) = 2 / 3 := by rw [kink_low (by norm_num)]; norm_num
  constructor
  · rw [cost, acceptRate, h]; norm_num
  · rw [rsAcc, acceptRate, h]; norm_num

/-- On the straight piece from the origin the accuracy is `2/3` at every cost. -/
example {F : ℝ} (hF : F ∈ Ioc (0 : ℝ) (1 / 2)) : rsAcc (1 / 2) kink F = 2 / 3 := by
  rw [rsAcc_of_affine (c := 0) (m := 2)
    (acceptRate_pos kink_isRocCurve (by norm_num) (by norm_num) ⟨hF.1, by linarith [hF.2]⟩)
    (by rw [kink_low hF.2]; ring) (by norm_num)]
  norm_num

/-- At the same compute, rejection sampling is ahead, as the general theorem says. -/
public theorem reject_beats_best : bonAcc (1 / 2) kink 2 ≤ rsAcc (1 / 2) kink (1 / 3) :=
  bonAcc_le_rsAcc kink_isRocCurve kink_concave (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by rw [reject_at_two.1]; norm_num)

/-- More samples never hurt best of `N` here. -/
public theorem more_never_hurts {N : ℕ} (hN : 1 ≤ N) :
    bonAcc (1 / 2) kink N ≤ bonAcc (1 / 2) kink (N + 1) :=
  bonAcc_mono kink_isRocCurve kink_concave (by norm_num) (by norm_num) hN

/-- Best of `N` climbs to `2/3` and no higher. -/
public theorem ceiling_best : Tendsto (bonAcc (1 / 2) kink) atTop (𝓝 (2 / 3)) := by
  have h := bonAcc_tendsto_slope (π := 1 / 2) kink_isRocCurve (by norm_num) (by norm_num)
    (by simp [kink]) kink_slope_zero
  convert h using 2; norm_num

/-- Rejection sampling has the same ceiling as its cost grows without bound. -/
public theorem ceiling_reject :
    Tendsto (accAtCost (1 / 2) kink) (atTop ⊓ 𝓟 (cost (1 / 2) kink '' Ioc 0 1)) (𝓝 (2 / 3)) := by
  have h := rsAcc_tendsto_slope (π := 1 / 2) (by norm_num) (by norm_num) kink_isRocCurve
    (by simp [kink]) kink_slope_zero
  have h2 := accAtCost_tendsto kink_isRocCurve (by norm_num) (by norm_num) h (L := atTop)
    fun δ _ => eventually_gt_atTop _
  convert h2 using 2; norm_num

/-- The first bit of rejection gains accuracy at rate `1/2` per extra sample. -/
public theorem first_gain : HasDerivWithinAt (accAtCost (1 / 2) kink) (1 / 2)
    (cost (1 / 2) kink '' finiteCost (1 / 2) kink) 1 := by
  have h : HasDerivWithinAt kink 0 (Icc 0 1) 1 := by
    refine (hasDerivWithinAt_const (1 : ℝ) (Icc 0 1) (1 : ℝ)).congr_of_eventuallyEq ?_
      (kink_high (by norm_num))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))]
      with y hy using kink_high hy.le
  have h2 := accAtCost_hasDerivWithinAt_one (π := 1 / 2) kink_isRocCurve (by norm_num)
    (by norm_num) h
  convert h2 using 1; norm_num

/-- **A verifier of the coin with this curve exists**: best of two is right with
probability `5/8`, and a threshold that costs two samples on average gives `2/3`. -/
public theorem kink_verifier :
    ∃ (ν : Measure (ℝ × ℝ)) (s : Bool × (ℝ × ℝ) → ℝ), IsProbabilityMeasure ν ∧
      (∀ sel : (Fin 2 → Bool × (ℝ × ℝ)) → Fin 2, KeepsBest s sel →
        (draws (coin.prod ν) 2).real {v | v (sel v) ∈ {true} ×ˢ univ} = 5 / 8) ∧
      ((((coin.prod ν)[|({true} ×ˢ univ)ᶜ]).prod ((coin.prod ν)[|{true} ×ˢ univ])).real
        {p | s p.1 ≤ s p.2} = ∫ F in (0 : ℝ)..1, kink F) ∧
      RightCont (roc (coin.prod ν) ({true} ×ˢ univ) s) ∧
      ∃ τ, ((coin.prod ν)[|{x | τ ≤ s x}]).real ({true} ×ˢ univ) = 2 / 3 ∧
        HasSum (fun k : ℕ => (k + 1 : ℝ) * (draws (coin.prod ν) (k + 1)).real
          {v | (∀ i : Fin k, v i.castSucc ∈ {x | τ ≤ s x}ᶜ) ∧ v (Fin.last k) ∈ {x | τ ≤ s x}}) 2 := by
  obtain ⟨ν, s, hν, hs, -, hac, hroc⟩ := exists_verifier coin (measurableSet_singleton true)
    coin_true_ne coin_compl_ne kink_isRocCurve kink_rightCont
  have hna := no_atom_of_ac hs hac ({true} ×ˢ univ)
  have hR : MeasurableSet (({true} : Set Bool) ×ˢ (univ : Set (ℝ × ℝ))) :=
    (measurableSet_singleton true).prod .univ
  have hc : (({true} : Set Bool) ×ˢ (univ : Set (ℝ × ℝ)))ᶜ = {true}ᶜ ×ˢ univ := by
    ext ⟨x, y⟩; simp
  have hμR : (coin.prod ν).real ({true} ×ˢ univ) = 1 / 2 := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
      coin_true_real]
  have h0 : (coin.prod ν) ({true} ×ˢ univ) ≠ 0 := by
    rw [Measure.prod_prod, measure_univ, mul_one]; exact coin_true_ne
  have h1 : (coin.prod ν) ({true} ×ˢ univ)ᶜ ≠ 0 := by
    rw [hc, Measure.prod_prod, measure_univ, mul_one]; exact coin_compl_ne
  have hna' : ∀ c, (coin.prod ν)[|({true} ×ˢ univ)ᶜ] (s ⁻¹' {c}) = 0 := fun c => by
    rw [cond_apply hR.compl, hna, mul_zero]
  obtain ⟨τ, hf, ht⟩ := exists_threshold hs h0 h1 hna' (F := 1 / 3) ⟨by norm_num, by norm_num⟩
  have hm : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hon : roc (coin.prod ν) ({true} ×ˢ univ) s (fpr (coin.prod ν) ({true} ×ˢ univ) s τ) =
      tpr (coin.prod ν) ({true} ×ˢ univ) s τ := by rw [hf, ht]
  have hrate : accept (coin.prod ν) s τ = 1 / 2 := by
    rw [accept_eq hR h0 h1 hs, ht, hf, hμR, hroc hm, kink_low (by norm_num)]; norm_num
  refine ⟨ν, s, hν, fun sel hsel => ?_, ?_, rightCont_roc hs h0 h1, τ, ?_, ?_⟩
  · rw [bestOfN_eq_bonAcc hR hs h0 h1 hna (by norm_num) hsel, hμR, bonAcc_congr hroc, best_of_two]
  · rw [auroc_eq hs h0 h1 hna']
    exact intervalIntegral.integral_congr fun F hF => by
      rw [uIcc_of_le zero_le_one] at hF; exact hroc hF
  · rw [cond_accept_eq_rsAcc hR h0 h1 hs hon, hf, hμR, ← reject_at_two.2]
    simp only [rsAcc, acceptRate, hroc hm]
  · have h := hasSum_samples hR h0 h1 hs hon (by rw [hrate]; norm_num)
    have e : cost ((coin.prod ν).real ({true} ×ˢ univ)) (roc (coin.prod ν) ({true} ×ˢ univ) s)
        (fpr (coin.prod ν) ({true} ×ˢ univ) s τ) = 2 := by
      rw [hf, hμR]; simp only [cost, acceptRate, hroc hm]; exact reject_at_two.1
    rwa [e] at h

/-! ## What a hundred samples do not show -/

/-- **A hundred samples do not reveal the ceiling.** Two verifiers of the same coin match
the one above to within `1/100` for every `N ≤ 100`; one ends at accuracy `0`, the other at `1`. -/
public theorem hundred_samples :
    ∃ T₀ T₁ : ℝ → ℝ,
      (∀ N ≤ 100, |bonAcc (1 / 2) kink N - bonAcc (1 / 2) T₀ N| ≤ 1 / 100) ∧
      (∀ N ≤ 100, |bonAcc (1 / 2) kink N - bonAcc (1 / 2) T₁ N| ≤ 1 / 100) ∧
      Tendsto (bonAcc (1 / 2) T₀) atTop (𝓝 0) ∧ Tendsto (bonAcc (1 / 2) T₁) atTop (𝓝 1) ∧
      ConcaveOn ℝ (Icc 0 1) T₁ ∧
      ∀ T ∈ ({T₀, T₁} : Set (ℝ → ℝ)), ∃ (ν : Measure (ℝ × ℝ)) (s : Bool × (ℝ × ℝ) → ℝ),
        IsProbabilityMeasure ν ∧ ∀ N : ℕ, 1 ≤ N →
          ∀ sel : (Fin N → Bool × (ℝ × ℝ)) → Fin N, KeepsBest s sel →
            (draws (coin.prod ν) N).real {v | v (sel v) ∈ {true} ×ˢ univ} = bonAcc (1 / 2) T N := by
  obtain ⟨T₀, T₁, ⟨a1, a2, a3, a4⟩, b1, b2, b3, b4, b5⟩ :=
    bon_no_extrapolation (π := 1 / 2) kink_isRocCurve kink_rightCont (by norm_num) (by norm_num)
      100 (ε := 1 / 100) (by norm_num)
  have real : ∀ T, IsRocCurve T → RightCont T → ∃ (ν : Measure (ℝ × ℝ))
      (s : Bool × (ℝ × ℝ) → ℝ), IsProbabilityMeasure ν ∧ ∀ N : ℕ, 1 ≤ N →
          ∀ sel : (Fin N → Bool × (ℝ × ℝ)) → Fin N, KeepsBest s sel →
            (draws (coin.prod ν) N).real {v | v (sel v) ∈ {true} ×ˢ univ} =
              bonAcc (1 / 2) T N := fun T h1 h2 => by
    obtain ⟨ν, s, hν, -, -, -, -, h⟩ := exists_verifier_bonAcc coin (measurableSet_singleton true)
      coin_true_ne coin_compl_ne h1 h2
    rw [coin_true_real] at h
    exact ⟨ν, s, hν, h⟩
  refine ⟨T₀, T₁, a3, b4, a4, b5, b3 kink_concave, ?_⟩
  rintro T (rfl | rfl)
  · exact real _ a1 a2
  · exact real _ b1 b2

/-- The same for rejection sampling at the budget that false positive rate `1/2` costs. -/
example : ∃ T₀ T₁ : ℝ → ℝ, EqOn T₀ kink (Icc (1 / 2) 1) ∧ EqOn T₁ kink (Icc (1 / 2) 1) ∧
    Tendsto (rsAcc (1 / 2) T₀) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (rsAcc (1 / 2) T₁) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨T₀, T₁, ⟨_, _, a, b⟩, _, _, c, d⟩ :=
    rs_no_extrapolation (π := 1 / 2) kink_isRocCurve kink_rightCont (by norm_num) (by norm_num)
      (b := 1 / 2) ⟨by norm_num, by norm_num⟩
      (by rw [rsAcc, acceptRate, kink_high le_rfl]; norm_num)
  exact ⟨T₀, T₁, a, c, b, d⟩

/-- Even among concave curves: one keeps accuracy `2/3` forever, one reaches `1`. -/
example : ∃ T₀ T₁ : ℝ → ℝ, ConcaveOn ℝ (Icc 0 1) T₀ ∧ ConcaveOn ℝ (Icc 0 1) T₁ ∧
    (∀ F ∈ Ioc 0 (1 / 2), rsAcc (1 / 2) T₀ F = rsAcc (1 / 2) kink (1 / 2)) ∧
    Tendsto (rsAcc (1 / 2) T₁) (𝓝[>] 0) (𝓝 1) := by
  have h : HasDerivWithinAt kink 0 (Ici (1 / 2)) (1 / 2) :=
    (hasDerivWithinAt_const (1 / 2 : ℝ) (Ici (1 / 2)) (1 : ℝ)).congr (fun y hy => kink_high hy)
      (kink_high le_rfl)
  obtain ⟨T₀, T₁, ⟨_, _, a, _, b⟩, _, _, c, _, d⟩ :=
    rs_no_extrapolation_concave (π := 1 / 2) kink_isRocCurve kink_rightCont kink_concave
      (by norm_num) (by norm_num) (b := 1 / 2) ⟨by norm_num, by norm_num⟩ h
      (by rw [kink_high le_rfl]; norm_num)
  exact ⟨T₀, T₁, a, c, b, d⟩

/-- Below the budget's threshold the altered curve costs more than the budget. -/
example {F : ℝ} (hF : F ∈ Ioo (0 : ℝ) (1 / 2)) :
    cost (1 / 2) kink (1 / 2) < cost (1 / 2) (graft (1 / 2) (fun _ => 0) kink) F :=
  graft_cost_gt (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
    (isRocCurve_graft kink_isRocCurve ⟨by norm_num, by norm_num⟩ (fun _ _ _ _ _ => le_rfl) le_rfl
      (by rw [kink_high le_rfl]; norm_num)) hF

/-! ## Mixtures of powers -/

/-- The corners of `kink`: `1`, `1/2`, then `0`. -/
@[expose] public noncomputable def corner : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | _ + 2 => 0

/-- The slopes of `kink` between its corners. -/
@[expose] public noncomputable def slope : ℕ → ℝ
  | 0 => 0
  | _ + 1 => 2

public theorem kink_polygon : IsConcavePolygon kink corner slope where
  anti := antitone_nat_of_succ_le fun n => by rcases n with _ | _ | n <;> norm_num [corner]
  zero := rfl
  lim := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rfl)
  slope_mono := monotone_nat_of_le_succ fun n => by rcases n with _ | n <;> norm_num [slope]
  slope_nonneg := le_rfl
  segment i F hF := by
    rcases i with _ | _ | i
    · simp only [corner, slope] at hF ⊢
      rw [kink_high hF.1, kink_high le_rfl]; ring
    · simp only [corner, slope] at hF ⊢
      rw [kink_low hF.2, kink_low (by norm_num)]; ring
    · simp only [corner, slope] at hF ⊢
      rw [le_antisymm hF.2 hF.1]; ring
  cont := Continuous.continuousWithinAt (by unfold kink; fun_prop)

/-- Best-of-`N` accuracy under `kink` is a mixture of powers. -/
example : ∃ w x : ℕ → ℝ, (∀ i, 0 < w i) ∧ HasSum w 1 ∧
    ∀ N : ℕ, 1 ≤ N → HasSum (fun i => w i * x i ^ (N - 1))
      ((1 - bonAcc (1 / 2) kink N) / (1 - 1 / 2)) := by
  obtain ⟨w, x, h0, -, h, -, -, h2⟩ :=
    exists_mixture (π := 1 / 2) kink_isRocCurve (by norm_num) (by norm_num) kink_polygon
  exact ⟨w, x, h0, h, h2⟩

/-- All weight on the power of `1/2` is a perfect verifier: accuracy `1 - (1/2) ^ N`. -/
public theorem perfect_mixture : ∃ T : ℝ → ℝ, IsRocCurve T ∧ ConcaveOn ℝ (Icc 0 1) T ∧
    ∀ N : ℕ, 1 ≤ N → bonAcc (1 / 2) T N = 1 - (1 / 2) ^ N := by
  have hs : HasSum (fun i : ℕ => if i = 0 then (1 : ℝ) / (1 / 2) else 0) (1 / (1 / 2)) :=
    hasSum_ite_eq 0 _
  have e : (fun i : ℕ => (if i = 0 then (1 : ℝ) else 0) / (1 / 2)) =
      fun i : ℕ => if i = 0 then (1 : ℝ) / (1 / 2) else 0 := by
    ext i; split_ifs <;> simp
  obtain ⟨T, h1, -, h2, h3⟩ := exists_curve_of_mixture (π := 1 / 2) (by norm_num) (by norm_num)
    (w := fun i => if i = 0 then 1 else 0) (x := fun _ => 1 / 2)
    (fun i => by split_ifs <;> norm_num) (fun _ => ⟨by norm_num, by norm_num⟩) (hasSum_ite_eq 0 1)
    (by rw [e]; exact hs.summable) (by rw [e, hs.tsum_eq]; norm_num)
  refine ⟨T, h1, h2, fun N hN => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [h3 _ hN]
  have : ∀ i : ℕ, (if i = 0 then (1 : ℝ) else 0) * (1 / 2) ^ (n + 1 - 1) =
      if i = 0 then (1 / 2) ^ n else 0 := fun i => by split_ifs <;> simp
  simp_rw [this, tsum_ite_eq, pow_succ]
  ring

/-- Equal weights on the powers of `1` and `1 / 2`: accuracy tends to `3/4`, not to `1`. -/
example : ∃ T : ℝ → ℝ, IsRocCurve T ∧ ConcaveOn ℝ (Icc 0 1) T ∧
    ∀ N : ℕ, 1 ≤ N → bonAcc (1 / 2) T N = 1 - (1 / 2) * (1 / 2 + 1 / 2 * (1 / 2) ^ (N - 1)) := by
  let w : ℕ → ℝ := fun i => if i < 2 then 1 / 2 else 0
  let x : ℕ → ℝ := fun i => if i = 0 then 1 else 1 / 2
  have hsum : ∀ g : ℕ → ℝ, HasSum (fun i => w i * g i) (1 / 2 * g 0 + 1 / 2 * g 1) := fun g => by
    have h : HasSum (fun i => w i * g i) (∑ i ∈ Finset.range 2, w i * g i) :=
      hasSum_sum_of_ne_finset_zero (f := fun i => w i * g i) (s := Finset.range 2)
        (fun i hi => by
          simp only [Finset.mem_range] at hi
          simp only [w, if_neg hi, zero_mul])
    have e : ∑ i ∈ Finset.range 2, w i * g i = 1 / 2 * g 0 + 1 / 2 * g 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num [w]
    rwa [e] at h
  have h1 : HasSum w 1 := by have := hsum fun _ => 1; norm_num at this; exact this
  have h2 : HasSum (fun i => w i / x i) (3 / 2) := by
    have := hsum fun i => (x i)⁻¹
    simp only [← div_eq_mul_inv] at this
    convert this using 1; norm_num [x]
  obtain ⟨T, a, -, b, h⟩ := exists_curve_of_mixture (π := 1 / 2) (by norm_num) (by norm_num)
    (w := w) (x := x) (fun i => by simp only [w]; split_ifs <;> norm_num)
    (fun i => by simp only [x]; split_ifs <;> norm_num) h1 h2.summable (by rw [h2.tsum_eq]; norm_num)
  refine ⟨T, a, b, fun N hN => ?_⟩
  rw [h N hN, (hsum fun i => x i ^ (N - 1)).tsum_eq]
  norm_num [x]

/-! ### Infinitely many corners

The curve with corners `(1 - 2⁻ʲ, 1 - 4⁻ʲ)`. They approach `F = 1`, the end at which the pieces
accumulate in print's proof of Theorem 2. -/

/-- The line through the corners at `1 - 2⁻ⁱ` and `1 - 2⁻ⁱ⁻¹`. -/
@[expose] public noncomputable def chord (i : ℕ) (F : ℝ) : ℝ :=
  1 + 1 / 2 * ((1 / 2 : ℝ) ^ i) ^ 2 - 3 / 2 * (1 / 2 : ℝ) ^ i * (1 - F)

/-- The lower envelope of the chords. -/
@[expose] public noncomputable def staircase (F : ℝ) : ℝ := ⨅ i, chord i F

theorem halves_pos (i : ℕ) : 0 < (1 / 2 : ℝ) ^ i := by positivity

theorem halves_le_one (i : ℕ) : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem halves_tendsto : Tendsto (fun i : ℕ => (1 / 2 : ℝ) ^ i) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem halves_succ_le {i j : ℕ} (h : i < j) : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ i / 2 := by
  have h' := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, pow_succ] at h'
  linarith

theorem chord_ge (i : ℕ) (F : ℝ) : 1 - 9 / 8 * (1 - F) ^ 2 ≤ chord i F := by
  unfold chord; nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ i - 3 / 2 * (1 - F))]

theorem chord_nonneg {F : ℝ} (hF : 0 ≤ F) (i : ℕ) : 0 ≤ chord i F := by
  have h := sub_nonneg.2 (halves_le_one i)
  unfold chord; nlinarith [halves_pos i, mul_nonneg (halves_pos i).le hF, mul_nonneg h h]

theorem chord_bdd {F : ℝ} (hF : 0 ≤ F) : BddBelow (range fun i => chord i F) :=
  ⟨0, by rintro _ ⟨i, rfl⟩; exact chord_nonneg hF i⟩

public theorem staircase_isRocCurve : IsRocCurve staircase := by
  refine ⟨fun x hx y _ hxy => ciInf_mono (chord_bdd hx.1) fun i => ?_,
    le_ciInf fun i => chord_nonneg le_rfl i, le_antisymm ?_ (le_ciInf fun i => ?_)⟩
  · unfold chord; nlinarith [halves_pos i]
  · have h : Tendsto (fun i : ℕ => chord i 1) atTop (𝓝 1) := by
      have h2 := ((halves_tendsto.pow 2).const_mul (1 / 2)).const_add 1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h2
      exact h2.congr fun i => by unfold chord; ring
    exact ge_of_tendsto' h fun i => ciInf_le (chord_bdd zero_le_one) i
  · unfold chord; nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ i)]

/-- Between two neighbouring corners the curve is their chord. -/
theorem staircase_eq_chord (j : ℕ) {F : ℝ}
    (hF : F ∈ Icc (1 - (1 / 2 : ℝ) ^ j) (1 - (1 / 2) ^ (j + 1))) : staircase F = chord j F := by
  have hF0 : 0 ≤ F := (sub_nonneg.2 (halves_le_one j)).trans hF.1
  have e := pow_succ (1 / 2 : ℝ) j
  have hu1 : 1 - F ≤ (1 / 2 : ℝ) ^ j := by linarith [hF.1]
  have hu2 : (1 / 2 : ℝ) ^ j / 2 ≤ 1 - F := by have := hF.2; rw [e] at this; linarith
  refine le_antisymm (ciInf_le (chord_bdd hF0) j) (le_ciInf fun i => ?_)
  have d : chord i F - chord j F = ((1 / 2 : ℝ) ^ i - (1 / 2) ^ j) *
      (((1 / 2 : ℝ) ^ i + (1 / 2) ^ j) / 2 - 3 / 2 * (1 - F)) := by unfold chord; ring
  rcases lt_trichotomy i j with h | rfl | h
  · have h' := halves_succ_le h
    nlinarith [halves_pos j, mul_nonneg
      (by linarith [halves_pos j] : 0 ≤ (1 / 2 : ℝ) ^ i - (1 / 2) ^ j)
      (by linarith : 0 ≤ ((1 / 2 : ℝ) ^ i + (1 / 2) ^ j) / 2 - 3 / 2 * (1 - F))]
  · exact le_rfl
  · have h' := halves_succ_le h
    nlinarith [halves_pos j, mul_nonneg_of_nonpos_of_nonpos
      (by linarith [halves_pos j] : (1 / 2 : ℝ) ^ i - (1 / 2) ^ j ≤ 0)
      (by linarith : ((1 / 2 : ℝ) ^ i + (1 / 2) ^ j) / 2 - 3 / 2 * (1 - F) ≤ 0)]

public theorem staircase_polygon : IsConcavePolygonToOne staircase (fun j => 1 - (1 / 2) ^ j)
    (fun j => 3 / 2 * (1 / 2) ^ j) where
  mono := monotone_nat_of_le_succ fun n => by linarith [halves_succ_le (Nat.lt_add_one n), halves_pos n]
  zero := by norm_num
  lim := by simpa using halves_tendsto.const_sub 1
  slope_anti := antitone_nat_of_succ_le fun n => by
    linarith [halves_succ_le (Nat.lt_add_one n), halves_pos n]
  slope_nonneg i := by positivity
  segment i F hF := by
    have h : (1 - (1 / 2 : ℝ) ^ i) ∈ Icc (1 - (1 / 2 : ℝ) ^ i) (1 - (1 / 2) ^ (i + 1)) :=
      ⟨le_rfl, by linarith [halves_succ_le (Nat.lt_add_one i), halves_pos i]⟩
    rw [staircase_eq_chord i hF, staircase_eq_chord i h]; unfold chord; ring
  cont := by
    have h : Tendsto (fun F : ℝ => 1 - 9 / 8 * (1 - F) ^ 2) (𝓝[≤] 1) (𝓝 1) := by
      have : ContinuousWithinAt (fun F : ℝ => 1 - 9 / 8 * (1 - F) ^ 2) (Iic 1) 1 :=
        Continuous.continuousWithinAt (by fun_prop)
      simpa [ContinuousWithinAt] using this
    rw [ContinuousWithinAt, staircase_isRocCurve.one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
      (.of_forall fun F => le_ciInf fun i => chord_ge i F) ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one (α := ℝ)))] with F hF hF0
    rw [← staircase_isRocCurve.one]
    exact staircase_isRocCurve.mono ⟨hF0.le, hF⟩ (right_mem_Icc.2 zero_le_one) hF

/-- Its best-of-`N` accuracy is a mixture of powers. -/
example : ∃ w x : ℕ → ℝ, (∀ i, 0 < w i) ∧ HasSum w 1 ∧
    ∀ N : ℕ, 1 ≤ N → HasSum (fun i => w i * x i ^ (N - 1))
      ((1 - bonAcc (1 / 2) staircase N) / (1 - 1 / 2)) := by
  obtain ⟨w, x, h0, -, h, -, -, h2⟩ := exists_mixture_of_corners_to_one (π := 1 / 2)
    staircase_isRocCurve (by norm_num) (by norm_num) staircase_polygon
  exact ⟨w, x, h0, h, h2⟩

/-- A verifier that accepts every right answer at false positive rate `0`. -/
@[expose] public def perfect (_ : ℝ) : ℝ := 1

public theorem perfect_isRocCurve : IsRocCurve perfect :=
  ⟨fun _ _ _ _ _ => le_rfl, zero_le_one, rfl⟩

/-- It takes both strategies to accuracy `1`. -/
example : Tendsto (bonAcc (1 / 2) perfect) atTop (𝓝 1) ∧
    Tendsto (rsAcc (1 / 2) perfect) (𝓝[>] 0) (𝓝 1) ∧ rsAcc (1 / 2) perfect 0 = 1 :=
  ⟨bonAcc_tendsto_one perfect_isRocCurve (by norm_num) (by norm_num) zero_lt_one,
    rsAcc_tendsto_one (by norm_num) (by norm_num) perfect_isRocCurve zero_lt_one,
    (rsAcc_zero (by norm_num) zero_lt_one).1⟩

/-- As its cost approaches the finite largest value, `2`, the accuracy tends to `1`. -/
example : accAtCost (1 / 2) perfect (cost (1 / 2) perfect 0) = 1 :=
  (accAtCost_tendsto_one perfect_isRocCurve (by norm_num) (by norm_num) zero_lt_one).1

/-- Its inverse curve is a line, and best of `n + 2` is an integral against it. -/
example (n : ℕ) : bonAcc (1 / 2) perfect (n + 2) =
    1 - (1 - 1 / 2) * (((n + 2 : ℕ) : ℝ) ^ 2 - (n + 2 : ℕ)) *
      ∫ a in (0 : ℝ)..(1 - 1 / 2 * perfect 0), (1 - 2 * a) * a ^ n :=
  bonAcc_eq_integral_inv (G := fun a => 1 - 2 * a) perfect_isRocCurve (by norm_num) (by norm_num)
    (invertsReject_of_rightInv perfect_isRocCurve (by norm_num) (by norm_num) fun a ha => by
      simp only [perfect] at ha
      exact ⟨⟨by linarith [ha.2], by linarith [ha.1]⟩, by simp only [reject, perfect]; ring⟩) n

/-! ## A strictly concave curve -/

public theorem sqrt_isRocCurve : IsRocCurve Real.sqrt :=
  ⟨fun _ _ _ _ h => Real.sqrt_le_sqrt h, by simp, by simp⟩

/-- Under the curve `√F`, accuracy still rises with compute at `F = 1/4`. -/
example : ∃ d > 0, HasDerivWithinAt (accAtCost (1 / 2) Real.sqrt) d
    (cost (1 / 2) Real.sqrt '' finiteCost (1 / 2) Real.sqrt) (cost (1 / 2) Real.sqrt (1 / 4)) := by
  have hF : (1 / 4 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hd : HasDerivWithinAt Real.sqrt (1 / (2 * √(1 / 4))) (Icc 0 1) (1 / 4) :=
    (Real.hasDerivAt_sqrt (by norm_num)).hasDerivWithinAt
  have hsc : StrictConcaveOn ℝ (Icc 0 1) Real.sqrt :=
    Real.strictConcaveOn_sqrt.subset Icc_subset_Ici_self (convex_Icc 0 1)
  exact ⟨_, accAtCost_slope_pos sqrt_isRocCurve hsc (by norm_num) (by norm_num)
      ⟨⟨hF.1.le, hF.2⟩, acceptRate_pos sqrt_isRocCurve (by norm_num) (by norm_num) hF⟩ hd,
    accAtCost_hasDerivWithinAt sqrt_isRocCurve (by norm_num) (by norm_num)
      ⟨⟨hF.1.le, hF.2⟩, acceptRate_pos sqrt_isRocCurve (by norm_num) (by norm_num) hF⟩ subset_rfl
      (hd.mono fun x hx => hx.1) (by positivity)⟩

/-- Under a merely concave one it at least never falls. -/
example {F t : ℝ} (hF : F ∈ Ioc (0 : ℝ) 1) (ht : HasDerivWithinAt kink t (Icc 0 1) F) :
    0 ≤ 1 / 2 * ((1 - 1 / 2) * (kink F - F * t) / (1 + 1 / 2 * t - 1 / 2)) :=
  accAtCost_slope_nonneg kink_isRocCurve kink_concave (by norm_num) (by norm_num)
    ⟨⟨hF.1.le, hF.2⟩, acceptRate_pos kink_isRocCurve (by norm_num) (by norm_num) hF⟩ ht

/-- The one-in-a-thousand fooled score of `Examples.Goodhart.BestOfN` as a curve. -/
example {N : ℕ} (hN : 1 ≤ N) :
    bonAcc (1 / 100) (fun F => if F < 1 / 1000 / (1 - 1 / 100) then 0 else 1) N =
      success (1 / 100) (1 / 1000) N :=
  bonAcc_step (by norm_num) (by norm_num) (by norm_num) (by norm_num) hN

/-- A higher curve is at least as accurate. -/
theorem bonAcc_le_of_le {π : ℝ} {T T' : ℝ → ℝ} (hT : IsRocCurve T) (hT' : IsRocCurve T') (h0 : 0 ≤ π)
    (h1 : π ≤ 1) (h : ∀ F ∈ Icc (0 : ℝ) 1, T F ≤ T' F) (N : ℕ) : bonAcc π T N ≤ bonAcc π T' N := by
  have l := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have r := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (reject_pow_intervalIntegrable hT' h0 h1 (N - 1) l r)
    (reject_pow_intervalIntegrable hT h0 h1 (N - 1) l r)
    fun F hF => pow_le_pow_left₀ (reject_nonneg hT' h0 h1 hF) (by
      have := mul_le_mul_of_nonneg_left (h F hF) h0
      unfold reject; linarith) (N - 1)
  have := mul_le_mul_of_nonneg_left this (mul_nonneg (sub_nonneg.2 h1) (Nat.cast_nonneg (α := ℝ) N))
  unfold bonAcc; linarith

/-- **The slope at `0` has to be finite for a ceiling.** Under the square root no right answer
outscores every wrong one (`√0 = 0`), and best of `N` still tends to `1`. -/
public theorem sqrt_no_ceiling {π : ℝ} (h0 : 0 < π) (h1 : π < 1) :
    Real.sqrt 0 = 0 ∧ Tendsto (bonAcc π Real.sqrt) atTop (𝓝 1) := by
  refine ⟨by simp, ?_⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    have hl : Tendsto (fun m : ℕ => 1 - (1 - π) / (((m : ℝ)+1) * π + (1 - π))) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub (Tendsto.div_atTop tendsto_const_nhds ?_)
      exact tendsto_atTop_add_const_right _ _ ((tendsto_atTop_add_const_right _ _
        tendsto_natCast_atTop_atTop).atTop_mul_const h0)
    rw [sub_zero] at hl
    obtain ⟨m, hm⟩ := ((tendsto_order.1 hl).1 a ha).exists
    set k : ℝ := m + 1
    have hk : 1 ≤ k := by simp [k]
    have hk0 : 0 < k := by linarith
    set b : ℝ := (k⁻¹) ^ 2 with hb
    have hb0 : 0 < b := by positivity
    have hb1 : b ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hk)
    have hsb : Real.sqrt b = k⁻¹ := Real.sqrt_sq (by positivity)
    have hG : IsRocCurve (graft b (fun x => k * x) Real.sqrt) :=
      isRocCurve_graft sqrt_isRocCurve ⟨hb0.le, hb1⟩ (fun x _ y _ h => mul_le_mul_of_nonneg_left h hk0.le)
        (by simp) (by rw [hsb, hb]; field_simp; exact le_rfl)
    have hs : HasDerivWithinAt (graft b (fun x => k * x) Real.sqrt) k (Ici 0) 0 := by
      have h : HasDerivWithinAt (fun F : ℝ => k * F) (k * 1) (Ici 0) 0 :=
        (hasDerivWithinAt_id 0 _).const_mul k
      rw [mul_one] at h
      refine h.congr_of_eventuallyEq ?_ (graft_of_lt _ _ hb0)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb0)] with y hy using graft_of_lt _ _ hy
    have hlim := bonAcc_tendsto_slope hG h0.le h1 (by rw [graft_of_lt _ _ hb0, mul_zero]) hs
    have e : k * π / (k * π + (1 - π)) = 1 - (1 - π) / (k * π + (1 - π)) := by
      have : 0 < k * π + (1 - π) := by have := mul_pos hk0 h0; linarith
      field_simp; ring
    rw [e] at hlim
    filter_upwards [(tendsto_order.1 hlim).1 a hm] with N hN
    refine hN.trans_le (bonAcc_le_of_le hG sqrt_isRocCurve h0.le h1.le (fun F hF => ?_) N)
    rcases lt_or_ge F b with h | h
    · rw [graft_of_lt _ _ h]
      refine Real.le_sqrt_of_sq_le ?_
      have : k ^ 2 * F ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ k ^ 2)
        have e : k ^ 2 * b = 1 := by rw [hb]; field_simp
        linarith
      nlinarith [hF.1]
    · rw [graft_of_ge _ _ h]
  · intro a ha
    refine .of_forall fun N => lt_of_le_of_lt ?_ ha
    have : 0 ≤ ∫ F in (0 : ℝ)..1, reject π Real.sqrt F ^ (N - 1) :=
      intervalIntegral.integral_nonneg zero_le_one fun F hF =>
        pow_nonneg (reject_nonneg sqrt_isRocCurve h0.le h1.le hF) _
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 h1.le) (Nat.cast_nonneg (α := ℝ) N)) this
    unfold bonAcc; linarith

/-! ## Ties -/

/-- **A score that never varies breaks the printed definition.** The curve of
Definition 1 predicts `1/4` for best of two; the kept answer is right half the time. -/
public theorem constant_score :
    bonAcc (coin.real {true}) (roc coin {true} fun _ => 0) 2 = 1 / 4 ∧
      (draws coin 2).real {v | v 0 ∈ ({true} : Set Bool)} = 1 / 2 := by
  obtain ⟨h1, -, h2⟩ := constant_score_roc coin (measurableSet_singleton true) coin_true_ne
    coin_compl_ne 0
  rw [coin_true_real] at h1 h2 ⊢
  exact ⟨by rw [h1]; norm_num, h2⟩

/-- With the smoothed curve the formula is right for the same score. -/
public theorem constant_score_smooth (N : ℕ) (hN : 1 ≤ N) :
    bonShare coin {true} (fun _ => 0) N =
      bonAcc (1 / 2) (roc (coin.prod noise) ({true} ×ˢ univ) (smooth (fun _ => 0) 1)) N := by
  rw [← coin_true_real]
  exact bonShare_eq_bonAcc coin (measurableSet_singleton true) coin_true_ne coin_compl_ne
    measurable_const one_pos (fun _ _ h => absurd h (lt_irrefl _)) hN

/-- A score that separates the coin's faces. -/
@[expose] public noncomputable def face (b : Bool) : ℝ := if b then 1 else 0

public theorem face_gap (x y : Bool) (h : face x < face y) : face x + 1 ≤ face y := by
  cases x <;> cases y <;> first | (norm_num [face] at h; done) | norm_num [face]

/-- Smoothing it leaves best of `N` unchanged, and a threshold halfway through the
noise around `1` accepts half of the right answers. -/
example (n : ℕ) (sel : (Fin (n + 1) → Bool × ℝ) → Fin (n + 1))
    (hsel : KeepsBest (smooth face 1) sel) :
    (draws (coin.prod noise) (n + 1)).real {v | v (sel v) ∈ {true} ×ˢ univ} =
      bonShare coin {true} face (n + 1) :=
  bestOfN_smooth coin (measurableSet_singleton true) (measurable_of_finite face) one_pos face_gap
    hsel

example : accept (coin.prod noise) (smooth face 1) (1 + 1 / 2 * 0) = 1 / 4 := by
  rw [accept_smooth coin (measurable_of_finite face) one_pos
    (fun x h => by cases x <;> first | (norm_num [face] at h; done) | norm_num [face])
    (fun x h => by cases x <;> norm_num [face] at h)
    (r := 0) ⟨by norm_num, by norm_num⟩]
  have h1 : {x | 1 ≤ face x} = {true} := by ext x; cases x <;> simp [face]
  have h2 : {x | 1 < face x} = ∅ := by ext x; cases x <;> simp [face]
  rw [h1, h2, coin_true_real, measureReal_empty]; norm_num

/-- The noise turns the step of a constant score into the diagonal. -/
example {q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) :
    roc (coin.prod noise) ({true} ×ˢ univ) (smooth (fun _ => 0) 1) q = q := by
  have := cond_isProbabilityMeasure coin_true_ne
  have := cond_isProbabilityMeasure coin_compl_ne
  have a : {x : Bool | (0 : ℝ) < (fun _ => 0) x} = ∅ :=
    eq_empty_of_forall_notMem fun _ h => lt_irrefl (0 : ℝ) h
  have b : {x : Bool | (0 : ℝ) ≤ (fun _ => 0) x} = univ := eq_univ_of_forall fun _ => le_refl (0 : ℝ)
  have h := roc_smooth coin coin_true_ne coin_compl_ne (s := fun _ => (0 : ℝ)) (c := 0)
    measurable_const one_pos (fun _ h => absurd h (lt_irrefl _))
    (fun _ h => absurd h (lt_irrefl _)) (by rw [a, b, measureReal_empty, probReal_univ]; norm_num) hq
  rwa [a, b, measureReal_empty, measureReal_empty, probReal_univ, probReal_univ, mul_one, mul_zero,
    add_zero] at h

/-! ## Reinforcement learning with a vanishing penalty -/

/-- Rewarding only `true`, the optimum puts all its mass on `true` in the limit. -/
public theorem coin_reward_limit {Q : ℝ → Measure Bool}
    (hQ : ∀ β, 0 < β → IsRegularizedOptimum coin (({true} : Set Bool).indicator fun _ => 1) β (Q β)) :
    Tendsto (fun β => (Q β).real {true}) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_regularizedOptimum (measurableSet_singleton true) coin_true_ne hQ
    (measurableSet_singleton true)
  have := cond_isProbabilityMeasure coin_true_ne
  have e : (coin[|{true}]).real {true} = 1 := by
    rw [measureReal_def, cond_apply_self coin_true_ne (measure_ne_top _ _), ENNReal.toReal_one]
  rwa [e] at h

/-- For every penalty the optimum exists and is unique. -/
example (β : ℝ) (hβ : 0 < β) : ∃! Q : Measure Bool,
    IsRegularizedOptimum coin (({true} : Set Bool).indicator fun _ => 1) β Q := by
  have hK : ∀ x, |({true} : Set Bool).indicator (fun _ => (1 : ℝ)) x| ≤ 1 := fun x => by
    cases x <;> simp
  exact ⟨_, (isRegularizedOptimum_iff (measurable_of_finite _) hK hβ).2 rfl,
    fun Q hQ => (isRegularizedOptimum_iff (measurable_of_finite _) hK hβ).1 hQ⟩

open BestOfN in
/-- **The limit is the law given acceptance.** For the answers of `BestOfN`, reward the right one
and the one that fools the score. With a vanishing penalty the optimum is right with probability
`10/11`: the share of right answers among the rewarded ones. -/
public theorem fooled_reward_limit {Q : ℝ → Measure Answer}
    (hQ : ∀ β, 0 < β → IsRegularizedOptimum law (({1, 2} : Set Answer).indicator fun _ => 1) β (Q β)) :
    Tendsto (fun β => (Q β).real {1}) (𝓝[>] 0) (𝓝 (10 / 11)) := by
  have h : law ({1, 2} : Set Answer) ≠ 0 := by
    intro h0
    have h1 : law.real ({1} : Set Answer) ≤ law.real {1, 2} := measureReal_mono (by simp)
    rw [law_right, measureReal_def, h0] at h1; norm_num at h1
  have := tendsto_regularizedOptimum (P := law) (.of_discrete) h hQ (E := {1}) .of_discrete
  rwa [accepted_right] at this

open BestOfN in
/-- Such optima exist. -/
public theorem fooled_reward_exists : ∃ Q : ℝ → Measure Answer, ∀ β, 0 < β →
    IsRegularizedOptimum law (({1, 2} : Set Answer).indicator fun _ => 1) β (Q β) :=
  ⟨fun β => law.tilted fun x => ({1, 2} : Set Answer).indicator (fun _ => 1) x / β, fun β hβ =>
    (isRegularizedOptimum_iff (measurable_of_finite _) (K := 1) (fun x => by
      by_cases h : x ∈ ({1, 2} : Set Answer) <;>
        simp only [indicator_of_mem, indicator_of_notMem, h, not_false_eq_true] <;> norm_num)
      hβ).2 rfl⟩

/-! ## Small facts, applied -/

/-- At a third of the wrong answers, accuracy is cost times `1/2` times the share of
right answers let through: `2 * (1/2) * (2/3)`. -/
example : rsAcc (1 / 2) kink (1 / 3) = 2 * (1 / 2) * (2 / 3) := by
  rw [rsAcc_eq, reject_at_two.1, kink_low (by norm_num)]; norm_num

/-- The square root rises at `1/4`, and any slope it has there is nonnegative. -/
example {t : ℝ} (h : HasDerivWithinAt Real.sqrt t (Icc 0 1) (1 / 4)) :
    0 ≤ t ∧ 0 ≤ Real.sqrt (1 / 4) :=
  ⟨AISafetyAtlas.Goodhart.TestTimeScaling.slope_nonneg sqrt_isRocCurve
      ⟨by norm_num, by norm_num⟩ h,
    IsRocCurve.nonneg sqrt_isRocCurve ⟨by norm_num, by norm_num⟩⟩

/-- Some verifier of the coin has the curve `min 1 (2 F)`, and among two draws it
almost never gives a wrong answer the same score as the other draw. -/
example : ∃ (ν : Measure (ℝ × ℝ)) (s : Bool × (ℝ × ℝ) → ℝ),
    EqOn (roc (coin.prod ν) ({true} ×ˢ univ) s) kink (Icc 0 1) ∧
      draws (coin.prod ν) 2 {v | v 0 ∈ ({true} ×ˢ univ)ᶜ ∧ s (v 0) = s (v 1)} = 0 := by
  obtain ⟨ν, s, hν, hs, -, hac, hroc⟩ := exists_verifier coin (measurableSet_singleton true)
    coin_true_ne coin_compl_ne kink_isRocCurve kink_rightCont
  exact ⟨ν, s, hroc, AISafetyAtlas.Goodhart.TestTimeScaling.tie_null
    ((measurableSet_singleton true).prod .univ) hs (no_atom_of_ac hs hac _) 0 0⟩

/-- Of the scores `1, 3, 3` the second and third are highest. -/
example : (1 : Fin 3) ∈ top ![(1 : ℝ), 3, 3] ∧ (0 : Fin 3) ∉ top ![(1 : ℝ), 3, 3] := by
  rw [AISafetyAtlas.Goodhart.TestTimeScaling.mem_top,
    AISafetyAtlas.Goodhart.TestTimeScaling.mem_top]
  refine ⟨fun j => by fin_cases j <;> norm_num, fun h => ?_⟩
  have := h 1
  norm_num at this

end AISafetyAtlas.Examples.Goodhart.TestTimeScaling

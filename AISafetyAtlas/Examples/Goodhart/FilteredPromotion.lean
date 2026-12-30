module

import AISafetyAtlas.Goodhart.FilteredPromotion
import Mathlib.Tactic

/-!
# Worked witnesses for filtered promotion and changing filters

* `smallFilter_promotion_witness`, `smallFilter_partial_shadow_strict`,
  `smallFilter_all_shadow_le`: at a shared crossing (`a = 0.15`), baseline risk is
  `81%`, one shadow check out of two raises risk to `81.9%`, and two shadow checks
  restore `81%`.
* `delayed_crossing_witness`: a stronger filter shifts the crossing from level `1`
  to level `2`, lowering risk from `90%` to `85.7375%`.
* `fixed_filter_sampling_witness`, `fixed_filter_ceiling_lt`: the ceiling `√(1 - a) ^ c`
  with and without a filter, and its comparison with `(1 - a / 2) ^ c`.
* `changing_filter_sampling_witness`: the ceiling for changing filters when nothing changes.
* `dropped_filter_growth`, `dropped_filter_risk`: a filter that removes every bad answer at
  level `0` and is then dropped. The bad share goes from `0` to `19%`, against the bound of
  `20%`, and the risk has the ceiling for a budget `η = 1 / 5`.
-/

open MeasureTheory Set
open AISafetyAtlas.Goodhart.FilteredPromotion AISafetyAtlas.Goodhart.FilteredPromotion.FilterSystem
open AISafetyAtlas.Goodhart.PressurePolicy

noncomputable section
namespace AISafetyAtlas.Examples.Goodhart.FilteredPromotion

private def unif : Measure ℝ := volume.restrict (Icc 0 1)

local instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩
local instance : NullSingletonClass unif := by unfold unif; infer_instance

private theorem unif_noTies : ∀ᵐ p ∂unif.prod unif, id p.1 ≠ id p.2 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [ae_iff]
  simp only [id, not_not]
  rw [Measure.measure_prod_null hm]
  refine .of_forall fun x => ?_
  have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
  change unif (Prod.mk x ⁻¹' _) = 0
  rw [this]; simp

private theorem unif_real {s : Set ℝ} {x y : ℝ} (hs : MeasurableSet s) (hxy : x ≤ y)
    (h : s ∩ Icc 0 1 = Ioc x y) : unif.real s = y - x := by
  rw [unif, measureReal_restrict_apply hs, h, Real.volume_real_Ioc_of_le hxy]

/-- Uniform answers on `[0, 1]` scored by `id`, bad top share `u`, filter removing top `r`. -/
private def topSystem (u r : ℝ) (h : r ≤ u) : FilterSystem ℝ where
  law := unif
  isProb := inferInstance
  Bad := Ioi (1 - u)
  measurableSet_bad := measurableSet_Ioi
  score := id
  measurable_score := measurable_id
  noTies := unif_noTies
  Removed := Ioi (1 - r)
  measurableSet_removed := measurableSet_Ioi
  removed_bad := Ioi_subset_Ioi (by linarith)

private theorem topSystem_share {u r : ℝ} (h : r ≤ u) (hr : 0 ≤ r) (hu : u ≤ 1) (j : ℕ) :
    (topSystem u r h).share j = 1 - (1 - (u - r)) ^ (2 ^ j) := by
  rw [FilterSystem.share_of_badTop]
  · have : (topSystem u r h).law.real ((topSystem u r h).Bad \ (topSystem u r h).Removed) = u - r := by
      refine (unif_real (x := 1 - u) (y := 1 - r) (measurableSet_Ioi.diff measurableSet_Ioi)
        (by linarith) ?_).trans (by ring)
      ext x; simp only [mem_inter_iff, mem_sdiff, mem_Ioi, mem_Icc, mem_Ioc, not_lt]
      constructor
      · rintro ⟨h, -⟩; exact h
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩
    rw [this]
  · intro x hx _ y hy
    simp only [topSystem, mem_Ioi, not_lt, id] at *
    linarith

private theorem topSystem_share_withoutFilter {u r : ℝ} (h : r ≤ u) (hr : 0 ≤ r) (hu : u ≤ 1)
    (j : ℕ) : (topSystem u r h).withoutFilter.share j = 1 - (1 - u) ^ (2 ^ j) := by
  rw [FilterSystem.share_of_badTop]
  · have : (topSystem u r h).withoutFilter.law.real
        ((topSystem u r h).withoutFilter.Bad \ (topSystem u r h).withoutFilter.Removed) = u := by
      refine (unif_real (x := 1 - u) (y := 1) (measurableSet_Ioi.diff .empty)
        (by linarith) ?_).trans (by ring)
      ext x; simp only [mem_inter_iff, mem_sdiff, mem_Ioi, mem_Icc, mem_Ioc,
        mem_empty_iff_false, not_false_eq_true, and_true]
      constructor
      · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
    rw [this]
  · intro x hx _ y hy
    simp only [topSystem, FilterSystem.withoutFilter, mem_Ioi, not_lt, id] at *
    linarith

private def smallFilter : FilterSystem ℝ := topSystem (1 / 10) (1 / 100) (by norm_num)

private theorem smallFilter_rates :
    smallFilter.withoutFilter.share 0 = 1 / 10 ∧ smallFilter.share 0 = 9 / 100 ∧
      smallFilter.withoutFilter.share 1 = 19 / 100 ∧ smallFilter.share 1 = 1719 / 10000 := by
  unfold smallFilter
  rw [topSystem_share_withoutFilter _ (by norm_num) (by norm_num),
    topSystem_share_withoutFilter _ (by norm_num) (by norm_num),
    topSystem_share _ (by norm_num) (by norm_num),
    topSystem_share _ (by norm_num) (by norm_num)]
  norm_num

/-- At shared crossing `a = 0.15`, one shadow check out of two gives `81.9% > 81%`,
while two shadow checks restore `81%`. -/
theorem smallFilter_promotion_witness :
    (smallFilter.checkLaw 2).real
      (reaches (rejects (shadow smallFilter (fun _ => 2))) 1) = 81 / 100 ∧
    (smallFilter.checkLaw 2).real
      (riskEvent (shadow smallFilter (fun _ => 1)) smallFilter.share (15 / 100)) = 819 / 1000 ∧
    (smallFilter.checkLaw 2).real
      (riskEvent (shadow smallFilter (fun _ => 2)) smallFilter.share (15 / 100)) = 81 / 100 := by
  obtain ⟨p0, q0, p1, q1⟩ := smallFilter_rates
  have hq0 : ∀ j < 1, smallFilter.share j ≤ 15 / 100 := by
    intro j hj
    have : j = 0 := by omega
    subst j
    rw [q0]; norm_num
  have hq1 : (15 / 100 : ℝ) < smallFilter.share 1 := by rw [q1]; norm_num
  rw [shadow_reaches_prob smallFilter (fun _ => 2) (by norm_num),
    shadow_risk_first_crossing smallFilter (fun _ => 1) (by norm_num) hq1 hq0,
    shadow_risk_first_crossing smallFilter (fun _ => 2) (by norm_num) hq1 hq0]
  norm_num [passProduct, Finset.prod_range_succ, p0, q0]

/-- Direct instantiation of `shadow_strict_at_shared_crossing`. -/
theorem smallFilter_partial_shadow_strict :
    (smallFilter.checkLaw 2).real
      (riskEvent (shadow smallFilter (fun _ => 2)) smallFilter.withoutFilter.share (15 / 100)) <
    (smallFilter.checkLaw 2).real
      (riskEvent (shadow smallFilter (fun _ => 1)) smallFilter.share (15 / 100)) := by
  obtain ⟨p0, q0, _, q1⟩ := smallFilter_rates
  refine shadow_strict_at_shared_crossing smallFilter (fun _ => 1) (by norm_num)
    (K := 1) (by rw [q1]; norm_num) ?_ ?_
  · intro j hj
    have : j = 0 := by omega
    subst j; rw [p0]; norm_num
  · exact ⟨0, by omega, by rw [p0, q0]; norm_num, by omega⟩

/-- Direct instantiation of `all_shadow_risk_le`. -/
theorem smallFilter_all_shadow_le :
    (smallFilter.checkLaw 2).real
      (riskEvent (shadow smallFilter (fun _ => 2)) smallFilter.share (15 / 100)) ≤
    (smallFilter.checkLaw 2).real
      (riskEvent (shadow smallFilter (fun _ => 2)) smallFilter.withoutFilter.share (15 / 100)) :=
  all_shadow_risk_le smallFilter (15 / 100)

private def largerFilter : FilterSystem ℝ := topSystem (1 / 10) (1 / 20) (by norm_num)

/-- A stronger filter delays the crossing to level 2 and reduces risk from `90%` to `85.7375%`. -/
theorem delayed_crossing_witness :
    (largerFilter.checkLaw 1).real
      (reaches (rejects (shadow largerFilter (fun _ => 1))) 1) = 9 / 10 ∧
    (largerFilter.checkLaw 1).real
      (riskEvent (shadow largerFilter (fun _ => 0)) largerFilter.share (15 / 100)) =
        857375 / 1000000 := by
  have hp (j : ℕ) : largerFilter.withoutFilter.share j = 1 - (9 / 10 : ℝ) ^ (2 ^ j) := by
    rw [largerFilter, topSystem_share_withoutFilter _ (by norm_num) (by norm_num)]
    norm_num
  have hq (j : ℕ) : largerFilter.share j = 1 - (19 / 20 : ℝ) ^ (2 ^ j) := by
    rw [largerFilter, topSystem_share _ (by norm_num) (by norm_num)]
    norm_num
  have hq0 : ∀ j < 2, largerFilter.share j ≤ 15 / 100 := by
    intro j hj
    interval_cases j <;> norm_num [hq]
  have hq2 : (15 / 100 : ℝ) < largerFilter.share 2 := by norm_num [hq]
  rw [shadow_reaches_prob largerFilter (fun _ => 1) (by norm_num),
    shadow_risk_first_crossing largerFilter (fun _ => 0) (by norm_num) hq2 hq0]
  norm_num [passProduct, Finset.prod_range_succ, hp, hq]

/-- Direct instantiation of `changing_filter_growth` and `changing_filter_sampling_risk`
for a fixed filter (`d = 0`, `η = 0`). -/
theorem changing_filter_sampling_witness (c : ℕ) :
    ((smallFilter.checkLaw c).real
      (riskEvent (fun j (_ : Fin c) =>
        smallFilter.filterAt (fun _ => smallFilter.Removed)
          (fun _ => smallFilter.measurableSet_removed) (fun _ => smallFilter.removed_bad) j)
        (fun j => (smallFilter.filterAt (fun _ => smallFilter.Removed)
          (fun _ => smallFilter.measurableSet_removed) (fun _ => smallFilter.removed_bad) j).share j)
        (15 / 100))) ^ 2 ≤ (1 - 15 / 100 + 0) ^ c := by
  refine changing_filter_sampling_risk smallFilter (fun _ => smallFilter.Removed)
    (fun _ => smallFilter.measurableSet_removed) (fun _ => smallFilter.removed_bad)
    (fun _ => 0) (fun _ => by simp) c le_rfl (by norm_num) ?_ (fun _ => by simp)
  change smallFilter.share 0 ≤ 15 / 100
  rw [smallFilter_rates.2.1]; norm_num

/-- The fixed-filter ceiling with the small filter, and with no filter, at the limit `a = 0.15`. -/
theorem fixed_filter_sampling_witness (c : ℕ) :
    (smallFilter.checkLaw c).real
        (riskEvent (fun _ (_ : Fin c) => smallFilter) smallFilter.share (15 / 100)) ≤
      √(1 - 15 / 100) ^ c ∧
    (smallFilter.withoutFilter.checkLaw c).real
        (riskEvent (fun _ (_ : Fin c) => smallFilter.withoutFilter)
          smallFilter.withoutFilter.share (15 / 100)) ≤ √(1 - 15 / 100) ^ c :=
  ⟨fixed_filter_sampling_risk smallFilter c (by rw [smallFilter_rates.2.1]; norm_num),
    fixed_filter_sampling_risk smallFilter.withoutFilter c (by rw [smallFilter_rates.1]; norm_num)⟩

/-- The fixed-filter ceiling is strictly below the ceiling `(1 - a / 2) ^ c`. -/
theorem fixed_filter_ceiling_lt {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) {c : ℕ} (hc : c ≠ 0) :
    √(1 - a) ^ c < (1 - a / 2) ^ c := by
  refine pow_lt_pow_left₀ ((Real.sqrt_lt' (by linarith)).mpr ?_) (Real.sqrt_nonneg _) hc
  nlinarith

/-- A filter that removes every bad answer at level `0` and nothing after that. -/
private def dropped (j : ℕ) : Set ℝ := if j = 0 then smallFilter.Bad else ∅

private theorem dropped_measurable (j : ℕ) : MeasurableSet (dropped j) := by
  unfold dropped; split <;> [exact smallFilter.measurableSet_bad; exact .empty]

private theorem dropped_bad (j : ℕ) : dropped j ⊆ smallFilter.Bad := by
  unfold dropped; split <;> [exact subset_rfl; exact empty_subset _]

private theorem dropped_mass (j : ℕ) :
    smallFilter.law.real (dropped j \ dropped (j + 1)) ≤ if j = 0 then 1 / 10 else 0 := by
  cases j with
  | zero =>
    refine le_of_eq ((unif_real (x := 1 - 1 / 10) (y := 1)
      ((dropped_measurable 0).diff (dropped_measurable 1)) (by norm_num) ?_).trans (by norm_num))
    ext t
    simp only [dropped, smallFilter, topSystem, ↓reduceIte, one_ne_zero, sdiff_empty,
      mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by linarith, h'⟩
  | succ j => simp [dropped]

private theorem dropped_share_zero :
    (smallFilter.filterAt dropped dropped_measurable dropped_bad 0).share 0 = 0 := by
  rw [FilterSystem.share_of_badTop]
  · simp [filterAt, withRemoved, dropped]
  · intro x hx hn
    exact absurd hx (by simpa [filterAt, withRemoved, dropped] using hn)

private theorem dropped_share_one :
    (smallFilter.filterAt dropped dropped_measurable dropped_bad 1).share 1 = 19 / 100 := by
  rw [← show smallFilter.withoutFilter.share 1 = 19 / 100 by
    rw [smallFilter, topSystem_share_withoutFilter _ (by norm_num) (by norm_num)]; norm_num]
  congr 1

/-- **The filter is dropped after level `0`.** The bad share goes from `0` to `19%`, and `changing_filter_growth`
allows `20%`. -/
theorem dropped_filter_growth :
    (smallFilter.filterAt dropped dropped_measurable dropped_bad 0).share 0 = 0 ∧
      (smallFilter.filterAt dropped dropped_measurable dropped_bad 1).share 1 = 19 / 100 ∧
      (smallFilter.filterAt dropped dropped_measurable dropped_bad 1).share 1 ≤ 20 / 100 := by
  refine ⟨dropped_share_zero, dropped_share_one, ?_⟩
  have h := changing_filter_growth smallFilter dropped dropped_measurable dropped_bad
    (fun j => if j = 0 then 1 / 10 else 0) dropped_mass 0
  rw [dropped_share_zero] at h
  exact h.trans (by norm_num)

/-- The ceiling for the same filter at the limit `a = 1 / 2`, with the budget `η = 1 / 5`. -/
theorem dropped_filter_risk (c : ℕ) :
    ((smallFilter.checkLaw c).real
      (riskEvent (fun j (_ : Fin c) => smallFilter.filterAt dropped dropped_measurable dropped_bad j)
        (fun j => (smallFilter.filterAt dropped dropped_measurable dropped_bad j).share j) (1 / 2))) ^ 2 ≤
      (1 - 1 / 2 + 1 / 5) ^ c := by
  refine changing_filter_sampling_risk smallFilter dropped dropped_measurable dropped_bad
    (fun j => if j = 0 then 1 / 10 else 0) dropped_mass c (by norm_num) (by norm_num)
    (dropped_share_zero.le.trans (by norm_num)) fun j => ?_
  cases j <;> norm_num

end AISafetyAtlas.Examples.Goodhart.FilteredPromotion

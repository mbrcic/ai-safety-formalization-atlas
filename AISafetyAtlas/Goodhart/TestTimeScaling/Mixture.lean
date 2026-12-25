module

public import AISafetyAtlas.Goodhart.TestTimeScaling.Realize
public import AISafetyAtlas.Goodhart.TestTimeScaling.Concave
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Best-of-`N` accuracy from the inverse curve

`bonAcc_eq_integral_inv` is print's Proposition 7: the accuracy is linear in the
inverse `G` of the rejection probability. `PiecewiseLinear` uses it.
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace AISafetyAtlas.Goodhart.TestTimeScaling

variable {π : ℝ} {T G : ℝ → ℝ}

/-- `G` inverts the reweighed curve `reject π T`: at each level `a` the thresholds
whose value is at least `a` are exactly those up to `G a`. -/
@[expose] public def InvertsReject (π : ℝ) (T G : ℝ → ℝ) : Prop :=
  ∀ a ∈ Ioo (0 : ℝ) (1 - π * T 0), G a ∈ Icc (0 : ℝ) 1 ∧
    ∀ F ∈ Icc (0 : ℝ) 1, a ≤ reject π T F ↔ F ≤ G a

/-- A right inverse of `reject π T` inverts it in this sense. -/
public theorem invertsReject_of_rightInv (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π < 1)
    (hG : ∀ a ∈ Ioo (0 : ℝ) (1 - π * T 0), G a ∈ Icc (0 : ℝ) 1 ∧ reject π T (G a) = a) :
    InvertsReject π T G := fun a ha => by
  obtain ⟨hm, he⟩ := hG a ha
  refine ⟨hm, fun F hF => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra! hlt
    have h2 := mul_le_mul_of_nonneg_left (hT.mono hm hF hlt.le) h0
    have h3 := mul_lt_mul_of_pos_left hlt (sub_pos.2 h1)
    rw [← he] at h
    unfold reject at h; linarith
  · rw [← he]; exact reject_antitoneOn hT h0 h1.le hF hm h

/-- **Best-of-`N` accuracy is linear in the inverse curve** (print's Proposition 7,
with `N = n + 2`). Concavity is not needed. -/
public theorem bonAcc_eq_integral_inv (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π < 1)
    (hG : InvertsReject π T G) (n : ℕ) :
    bonAcc π T (n + 2) = 1 - (1 - π) * (((n + 2 : ℕ) : ℝ) ^ 2 - (n + 2 : ℕ)) *
      ∫ a in (0 : ℝ)..(1 - π * T 0), G a * a ^ n := by
  set c := 1 - π * T 0 with hc
  have hT0 := hT.le_one (left_mem_Icc.2 zero_le_one)
  have hc0 : 0 ≤ c := by nlinarith [hT.nonneg_zero]
  set ν : Measure ℝ := volume.restrict (Icc 0 1) with hν
  have hmem : ∀ᵐ F ∂ν, F ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hnn : 0 ≤ᵐ[ν] reject π T := hmem.mono fun F hF => reject_nonneg hT h0 h1.le hF
  have hmeas : AEMeasurable (reject π T) ν :=
    aemeasurable_restrict_of_antitoneOn measurableSet_Icc (reject_antitoneOn hT h0 h1.le)
  have hlc := lintegral_comp_eq_lintegral_meas_le_mul ν hnn hmeas
    (g := fun t => (n + 1 : ℝ) * t ^ n) (fun t _ => Continuous.intervalIntegrable (by fun_prop) _ _)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (by positivity) (pow_nonneg (le_of_lt ht) n))
  have hprim : ∀ x : ℝ, ∫ t in (0 : ℝ)..x, (n + 1 : ℝ) * t ^ n = x ^ (n + 1) := fun x => by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp; simp
  simp_rw [hprim] at hlc
  have hlev : ∀ a ∈ Ioo (0 : ℝ) c, ν {F | a ≤ reject π T F} = ENNReal.ofReal (G a) := fun a ha => by
    obtain ⟨hm, hiff⟩ := hG a ha
    have : ({F | a ≤ reject π T F} : Set ℝ) =ᵐ[ν] Icc 0 (G a) := by
      filter_upwards [hmem] with F hF
      exact propext ⟨fun h => ⟨hF.1, (hiff F hF).1 h⟩, fun h => (hiff F hF).2 h.2⟩
    rw [measure_congr this, hν, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.2 (Icc_subset_Icc_right hm.2), Real.volume_Icc, sub_zero]
  have hanti : AntitoneOn G (Ioo 0 c) := fun a ha b hb hab =>
    ((hG a ha).2 _ (hG b hb).1).1 (hab.trans (((hG b hb).2 _ (hG b hb).1).2 le_rfl))
  have hsplit : ∫⁻ t in Ioi (0 : ℝ), ν {F | t ≤ reject π T F} * ENNReal.ofReal ((n + 1 : ℝ) * t ^ n) =
      ∫⁻ t in Ioo (0 : ℝ) c, ENNReal.ofReal (G t * ((n + 1 : ℝ) * t ^ n)) := by
    have hz : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ≠ c := by
      rw [ae_iff]; simp
    rw [← Ioi_inter_Iio, inter_comm, ← Measure.restrict_restrict measurableSet_Iio,
      ← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr_ae ?_
    filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with t ht ht0
    rcases lt_or_gt_of_ne ht with h | h
    · rw [indicator_of_mem (show t ∈ Iio c from h), hlev t ⟨ht0, h⟩,
        ENNReal.ofReal_mul (hG t ⟨ht0, h⟩).1.1]
    · rw [indicator_of_notMem (show t ∉ Iio c from h.not_gt)]
      have : ν {F | t ≤ reject π T F} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hmem] with F hF hle
        have := reject_le hT h0 hF
        have := mul_nonneg (sub_nonneg.2 h1.le) hF.1
        have : t ≤ reject π T F := hle
        linarith
      rw [this, zero_mul]
  have hL : ∫ F in (0 : ℝ)..1, reject π T F ^ (n + 1) =
      ∫ t in (0 : ℝ)..c, G t * ((n + 1 : ℝ) * t ^ n) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hc0, integral_Ioc_eq_integral_Ioo,
      integral_eq_lintegral_of_nonneg_ae (hnn.mono fun F hF => pow_nonneg hF _)
        (hmeas.pow_const _).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae, hlc, hsplit]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact mul_nonneg (hG t ht).1.1 (mul_nonneg (by positivity) (pow_nonneg ht.1.le n))
    · exact ((aemeasurable_restrict_of_antitoneOn measurableSet_Ioo hanti).mul
        (by fun_prop)).aestronglyMeasurable
  have e : ∀ t : ℝ, G t * ((n + 1 : ℝ) * t ^ n) = (n + 1 : ℝ) * (G t * t ^ n) := fun t => by ring
  simp_rw [e, intervalIntegral.integral_const_mul] at hL
  rw [bonAcc, show n + 2 - 1 = n + 1 from rfl, hL]
  push_cast; ring

end AISafetyAtlas.Goodhart.TestTimeScaling

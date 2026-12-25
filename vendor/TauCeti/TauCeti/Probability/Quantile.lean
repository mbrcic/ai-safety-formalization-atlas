/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF

/-!
# The quantile function of a measure on the line

An excerpt of the upstream module of the same name; see `PROVENANCE.md`. The declarations below are
the ones used in this repository, with upstream's text.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Function Topology

namespace ProbabilityTheory

/-- The left limit of the cumulative distribution function of a real probability law at a point is
the mass of the open ray to the left of that point. -/
theorem leftLim_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    leftLim (cdf ν) x = ν.real (Iio x) := by
  have h := (cdf ν).measure_Iio (tendsto_cdf_atBot ν) x
  rw [measure_cdf, sub_zero] at h
  have hnonneg : 0 ≤ leftLim (cdf ν) x :=
    (cdf_nonneg ν (x - 1)).trans ((cdf ν).mono.le_leftLim (by linarith))
  rw [measureReal_def, h, ENNReal.toReal_ofReal hnonneg]

/-- Below the level `1` some point has cumulative mass at least the level, because the cumulative
distribution function tends to `1` at `+∞`. -/
theorem nonempty_setOf_le_cdf (μ : Measure ℝ) {t : ℝ} (ht : t < 1) :
    {x : ℝ | t ≤ cdf μ x}.Nonempty :=
  ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds ht)).exists.imp fun _ h ↦ h.le

/-- Above the level `0` the points whose cumulative mass reaches the level are bounded below,
because the cumulative distribution function tends to `0` at `-∞`. -/
theorem bddBelow_setOf_le_cdf (μ : Measure ℝ) {t : ℝ} (ht : 0 < t) :
    BddBelow {x : ℝ | t ≤ cdf μ x} := by
  obtain ⟨a, ha⟩ :=
    eventually_atBot.mp ((tendsto_cdf_atBot μ).eventually (eventually_lt_nhds ht))
  refine ⟨a, fun x hx ↦ ?_⟩
  by_contra hxa
  exact absurd (ha x (not_le.mp hxa).le) (not_lt.mpr hx)

/-- The mass of the open ray to the left of a point is at most a level exactly when the cumulative
distribution function stays at most that level at every point strictly to the left. -/
theorem measureReal_Iio_le_iff_forall_cdf_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {x t : ℝ} : ν.real (Iio x) ≤ t ↔ ∀ y < x, cdf ν y ≤ t := by
  rw [← leftLim_cdf]
  exact ⟨fun h y hy ↦ ((cdf ν).mono.le_leftLim hy).trans h, fun h ↦
    le_of_tendsto ((cdf ν).mono.tendsto_leftLim x) (eventually_nhdsWithin_of_forall h)⟩

end ProbabilityTheory

namespace MeasureTheory.Measure

variable {t x : ℝ}

/-- The **quantile function** of a measure on `ℝ`: the least point at which its cumulative
distribution function reaches the level `t`.

This is the honest generalized inverse of `ProbabilityTheory.cdf μ` for `t` in `Set.Ioo 0 1`. At
levels `t ≤ 0` and `1 < t` the defining infimum ranges over all of `ℝ` or over the empty set, and
the value is the junk value `0` (`quantile_of_nonpos`, `quantile_of_one_lt`). At the endpoint
level `t = 1` the value is the least point where the cumulative distribution function reaches `1`
if there is one, and `0` otherwise. -/
def quantile (μ : Measure ℝ) (t : ℝ) : ℝ := sInf {x : ℝ | t ≤ cdf μ x}

/-- The quantile function is the infimum of the points at which the cumulative distribution
function reaches the level. The definition's body is not exposed, so this is the lemma downstream
modules should rewrite with. -/
theorem quantile_def (μ : Measure ℝ) (t : ℝ) :
    μ.quantile t = sInf {x : ℝ | t ≤ cdf μ x} := (rfl)

/-- The cumulative distribution function at the quantile reaches the level whenever some point
reaches it, the endpoint level `1` included. -/
theorem le_cdf_quantile_of_nonempty (μ : Measure ℝ) (hne : {x : ℝ | t ≤ cdf μ x}.Nonempty) :
    t ≤ cdf μ (μ.quantile t) := by
  have key : ∀ r : Ioi (μ.quantile t), t ≤ cdf μ r := by
    rintro ⟨r, hr⟩
    rw [mem_Ioi, quantile_def] at hr
    obtain ⟨y, hy, hyr⟩ := exists_lt_of_csInf_lt hne hr
    exact hy.trans (monotone_cdf μ hyr.le)
  have h := le_ciInf key
  rwa [StieltjesFunction.iInf_Ioi_eq] at h

/-- The cumulative distribution function at the quantile reaches every level strictly below
`1`. -/
theorem le_cdf_quantile (μ : Measure ℝ) (h1 : t < 1) : t ≤ cdf μ (μ.quantile t) :=
  le_cdf_quantile_of_nonempty μ (nonempty_setOf_le_cdf μ h1)

/-- The Galois characterization of the quantile at a positive level that some point reaches. This
covers the endpoint level `1` for a law reaching full cumulative mass, such as a law carried by a
finite set. -/
theorem quantile_le_iff_of_nonempty (μ : Measure ℝ) (h0 : 0 < t)
    (hne : {x : ℝ | t ≤ cdf μ x}.Nonempty) : μ.quantile t ≤ x ↔ t ≤ cdf μ x :=
  ⟨fun h ↦ (le_cdf_quantile_of_nonempty μ hne).trans (monotone_cdf μ h),
    fun h ↦ by rw [quantile_def]; exact csInf_le (bddBelow_setOf_le_cdf μ h0) h⟩

/-- **The Galois characterization of the quantile.** For a level strictly between `0` and `1`,
the quantile lies below a point exactly when the cumulative distribution function at that point
reaches the level. -/
@[simp]
theorem quantile_le_iff (μ : Measure ℝ) (h0 : 0 < t) (h1 : t < 1) :
    μ.quantile t ≤ x ↔ t ≤ cdf μ x :=
  quantile_le_iff_of_nonempty μ h0 (nonempty_setOf_le_cdf μ h1)

/-- At a positive level that some point reaches, the endpoint level `1` included, a point lies
strictly below the quantile exactly when its cumulative mass has not yet reached that level. -/
theorem lt_quantile_iff_of_nonempty (μ : Measure ℝ) (h0 : 0 < t)
    (hne : {x : ℝ | t ≤ cdf μ x}.Nonempty) : x < μ.quantile t ↔ cdf μ x < t := by
  simpa only [not_le] using (quantile_le_iff_of_nonempty (x := x) μ h0 hne).not

/-- A point lies strictly below the quantile at a level exactly when its cumulative mass has not
yet reached that level. -/
@[simp]
theorem lt_quantile_iff (μ : Measure ℝ) (h0 : 0 < t) (h1 : t < 1) :
    x < μ.quantile t ↔ cdf μ x < t :=
  lt_quantile_iff_of_nonempty μ h0 (nonempty_setOf_le_cdf μ h1)

/-- The mass strictly to the left of the quantile does not exceed the level: every point below
the quantile has cumulative mass below the level. For `0 < t < 1`, together with
`le_cdf_quantile` this traps the level between the left limit and the value of the cumulative
distribution function at the quantile; the mass bound itself holds for every positive level. -/
theorem measureReal_Iio_quantile_le (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ] (h0 : 0 < t) :
    μ.real (Iio (μ.quantile t)) ≤ t := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | h
  · simpa using h0.le
  rcases lt_or_ge t 1 with h1 | h1
  · exact (measureReal_Iio_le_iff_forall_cdf_le μ).mpr fun _ hy ↦
      ((lt_quantile_iff μ h0 h1).mp hy).le
  · exact measureReal_le_one.trans h1

end MeasureTheory.Measure

namespace Set.OrdConnected

/-- A point `q` at which the level `t` lies between the left limit and the value of the cumulative
distribution function lies in every interval of full mass: otherwise the interval lies entirely
on one side of `q`, and the mass on that side is `0` or `1`. -/
theorem mem_of_measureReal_Iio_le_of_le_cdf {μ : Measure ℝ} {s : Set ℝ} {t : ℝ}
    [IsProbabilityMeasure μ] (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s) {q : ℝ}
    (hIio : μ.real (Iio q) ≤ t) (hIic : t ≤ cdf μ q) (h0 : 0 < t) (h1 : t < 1) : q ∈ s := by
  by_contra hq
  have hside : (∀ x ∈ s, x < q) ∨ ∀ x ∈ s, q < x := by
    by_contra! h
    obtain ⟨⟨a, ha, hqa⟩, b, hb, hbq⟩ := h
    exact hq (hs.out hb ha ⟨hbq, hqa⟩)
  rcases hside with hlt | hgt
  · have hfull : μ (Iio q) = μ univ :=
      (ae_mem_iff_measure_eq measurableSet_Iio.nullMeasurableSet).1 (hμs.mono hlt)
    rw [measureReal_def, hfull, measure_univ, ENNReal.toReal_one] at hIio
    exact hIio.not_gt h1
  · have hnull : μ (Iic q) = 0 :=
      measure_eq_zero_iff_ae_notMem.2 (hμs.mono fun x hx hxq ↦ (hgt x hx).not_ge hxq)
    rw [cdf_eq_real, measureReal_def, hnull, ENNReal.toReal_zero] at hIic
    exact hIic.not_gt h0

/-- **Interior quantiles lie in every interval of full mass.** -/
theorem quantile_mem {μ : Measure ℝ} {s : Set ℝ} {t : ℝ} [IsProbabilityMeasure μ]
    (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s) (h0 : 0 < t) (h1 : t < 1) :
    μ.quantile t ∈ s :=
  hs.mem_of_measureReal_Iio_le_of_le_cdf hμs (μ.measureReal_Iio_quantile_le h0)
    (μ.le_cdf_quantile h1) h0 h1

end Set.OrdConnected

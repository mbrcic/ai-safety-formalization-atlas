/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import PaperLib.Compat.TotalVariation

import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Relative-entropy lemmas used by the information-theory files

Excerpts of Tau Ceti modules, with their statements unchanged. Each section names the file its
declarations come from:

* `TauCeti/MeasureTheory/Measure/Decomposition/Lebesgue.lean`
* `TauCeti/MeasureTheory/Measure/AbsolutelyContinuous.lean`
* `TauCeti/MeasureTheory/Measure/WithDensity.lean`
* `TauCeti/InformationTheory/KullbackLeibler/Basic.lean`
* `TauCeti/InformationTheory/KullbackLeibler/Finite.lean`
* `TauCeti/InformationTheory/KullbackLeibler/Variational.lean`
* `TauCeti/InformationTheory/KullbackLeibler/Pinsker.lean`
* `TauCeti/InformationTheory/KullbackLeibler/Projection.lean`

The rest of those files, and the modules they import, are left out.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

/-! ### From `TauCeti/MeasureTheory/Measure/Decomposition/Lebesgue.lean` -/

namespace MeasureTheory.Measure

variable {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α} {x : α}

/-- A measure with a measurable density `f` with respect to `ν` gives a point `x` the mass
`f x * ν {x}`, whether or not the singleton `{x}` is measurable. -/
theorem withDensity_apply_singleton {f : α → ℝ≥0∞} (hf : Measurable f) (x : α) :
    ν.withDensity f {x} = f x * ν {x} := by
  refine le_antisymm ?_ ((lintegral_singleton' hf x).symm.trans_le (withDensity_apply_le _ _))
  set t := toMeasurable ν {x} ∩ f ⁻¹' {f x}
  have hxt : x ∈ t := ⟨subset_toMeasurable ν {x} rfl, rfl⟩
  have htm : MeasurableSet t :=
    (measurableSet_toMeasurable ν {x}).inter (hf (measurableSet_singleton _))
  calc ν.withDensity f {x} ≤ ν.withDensity f t := measure_mono (Set.singleton_subset_iff.2 hxt)
    _ = f x * ν t := by
        rw [withDensity_apply _ htm, setLIntegral_congr_fun htm fun y (hy : y ∈ t) ↦ hy.2,
          setLIntegral_const]
    _ ≤ f x * ν {x} := by
        have htx : ν t ≤ ν {x} := (measure_mono Set.inter_subset_left).trans_eq
          (measure_toMeasurable {x})
        gcongr

/-- At an atom `x` of `ν`, the Radon–Nikodym derivative of `μ` with respect to `ν`, weighted by the
mass of the atom, is the `μ`-mass of `x`: the singular part of `μ` does not charge `{x}`. -/
theorem rnDeriv_mul_measure_singleton [μ.HaveLebesgueDecomposition ν] (hx : ν {x} ≠ 0) :
    μ.rnDeriv ν x * ν {x} = μ {x} := by
  have hsing : μ.singularPart ν {x} = 0 := by
    have hs := mutuallySingular_singularPart μ ν
    by_cases hxs : x ∈ hs.nullSet
    · exact measure_mono_null (Set.singleton_subset_iff.2 hxs) hs.measure_nullSet
    · exact absurd (measure_mono_null (Set.singleton_subset_iff.2 hxs) hs.measure_compl_nullSet)
        hx
  conv_rhs => rw [haveLebesgueDecomposition_add μ ν]
  rw [add_apply, hsing, zero_add, withDensity_apply_singleton (measurable_rnDeriv μ ν)]

/-- At an atom `x` of finite positive `ν`-mass, the Radon–Nikodym derivative of `μ` with respect to
`ν` is the ratio `μ {x} / ν {x}` of the masses. -/
theorem rnDeriv_eq_measure_singleton_div [μ.HaveLebesgueDecomposition ν] (hx : ν {x} ≠ 0)
    (hx' : ν {x} ≠ ∞) : μ.rnDeriv ν x = μ {x} / ν {x} := by
  rw [ENNReal.eq_div_iff hx hx', mul_comm, rnDeriv_mul_measure_singleton hx]

end MeasureTheory.Measure

/-! ### From `TauCeti/MeasureTheory/Measure/AbsolutelyContinuous.lean` -/

namespace TauCeti

open Set in
/-- A measure positive on every singleton dominates every measure: a null set cannot contain
any point. No finiteness or countability assumption is needed. -/
theorem absolutelyContinuous_of_forall_singleton_ne_zero
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α} (hν : ∀ x : α, ν {x} ≠ 0) : μ ≪ ν := fun s hs ↦ by
  obtain rfl : s = ∅ := eq_empty_of_forall_notMem fun y hy ↦
    hν y (measure_mono_null (singleton_subset_iff.2 hy) hs)
  exact measure_empty

end TauCeti

/-! ### From `TauCeti/MeasureTheory/Measure/WithDensity.lean` -/

namespace MeasurableEmbedding

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **A pulled-back weight is pushed forward along a measurable embedding.** Unlike
`MeasureTheory.Measure.map_withDensity_comp`, no measurability of the weight `g` is needed. -/
theorem map_withDensity_comp {μ : Measure α} {f : α → β}
    (hf : MeasurableEmbedding f) (g : β → ℝ≥0∞) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (hf.measurable hs), ← lintegral_indicator hs,
    hf.lintegral_map]
  exact lintegral_congr fun x ↦ Set.indicator_comp_right f

end MeasurableEmbedding

namespace MeasurableEquiv

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **A weight travels with the measure it weights.** Pushing `μ.withDensity f` forward along a
measurable equivalence `e` gives the pushforward of `μ` weighted by `f ∘ e.symm`. The weight `f`
is arbitrary; no measurability of it is required. -/
theorem map_withDensity (e : α ≃ᵐ β) (μ : Measure α) (f : α → ℝ≥0∞) :
    (μ.withDensity f).map e = (μ.map e).withDensity fun y => f (e.symm y) := by
  simpa [Function.comp_def] using e.measurableEmbedding.map_withDensity_comp (μ := μ) (f ∘ e.symm)

end MeasurableEquiv

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The measurable case of `map_withDensity_eq_withDensity`. -/
private theorem map_withDensity_eq_withDensity_of_measurable {μ : Measure α} {ν : Measure β}
    {f : α → β} {jac h : α → ℝ≥0∞} {g : β → ℝ≥0∞} (hf : Measurable f)
    (hjac : AEMeasurable jac μ) (hg : Measurable g) (hmap : (μ.withDensity jac).map f = ν)
    (hh : ∀ᵐ z ∂μ, jac z * g (f z) = h z) :
    (μ.withDensity h).map f = ν.withDensity g := by
  ext q hq
  have hcomp : Measurable fun z => q.indicator g (f z) := (hg.indicator hq).comp hf
  rw [Measure.map_apply hf hq, withDensity_apply _ (hf hq), withDensity_apply _ hq,
    ← lintegral_indicator (hf hq), ← lintegral_indicator hq, ← hmap,
    lintegral_map (hg.indicator hq) hf,
    lintegral_withDensity_eq_lintegral_mul₀ hjac hcomp.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hh] with z hz
  by_cases hzq : f z ∈ q
  · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hzq), Pi.mul_apply,
      Set.indicator_of_mem hzq, hz]
  · rw [Set.indicator_of_notMem (Set.mem_preimage.not.mpr hzq), Pi.mul_apply,
      Set.indicator_of_notMem hzq, mul_zero]

/-- **A Jacobian identity transports a weight.** Suppose `f` carries `μ` weighted by `jac` to `ν`,
which is the Jacobian formula for `f` when `μ` and `ν` are the restrictions of a Haar measure to
the two regions `f` maps onto each other. If a weight `h` upstairs factors almost everywhere as
`jac` times a weight `g` downstairs, then `f` carries `μ.withDensity h` to `ν.withDensity g`: the
change of variables for measures upgrades to one for densities.

This is the step that turns a pointwise density computation into an identity of measures, so the
work in an application is the factorization hypothesis alone. The map `f` is only required to be
`μ`-almost everywhere measurable and the weight `g` almost everywhere measurable for the image
measure `ν`. -/
theorem map_withDensity_eq_withDensity {μ : Measure α} {ν : Measure β} {f : α → β}
    {jac h : α → ℝ≥0∞} {g : β → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hjac : AEMeasurable jac μ) (hg : AEMeasurable g ν) (hmap : (μ.withDensity jac).map f = ν)
    (hh : ∀ᵐ z ∂μ, jac z * g (f z) = h z) :
    (μ.withDensity h).map f = ν.withDensity g := by
  obtain ⟨f', hf', hff'⟩ := hf
  obtain ⟨g', hg', hgg'⟩ := hg
  have hmap' : (μ.withDensity jac).map f' = ν :=
    (Measure.map_congr ((withDensity_absolutelyContinuous μ jac).ae_eq hff')).symm.trans hmap
  have hgf : ∀ᵐ z ∂μ, jac z ≠ 0 → g (f' z) = g' (f' z) :=
    (ae_withDensity_iff' hjac).1 (ae_of_ae_map hf'.aemeasurable (hmap' ▸ hgg'))
  rw [Measure.map_congr ((withDensity_absolutelyContinuous μ h).ae_eq hff'),
    withDensity_congr_ae hgg']
  refine map_withDensity_eq_withDensity_of_measurable hf' hjac hg' hmap' ?_
  filter_upwards [hh, hgf, hff'] with z hz hz' hz''
  by_cases hj : jac z = 0
  · rw [hj, zero_mul, ← hz, hj, zero_mul]
  · rw [← hz, hz'', hz' hj]

/-- **A pulled-back weight is pushed forward.** If `f` is `μ`-almost everywhere measurable and `g`
is almost everywhere measurable with respect to `μ.map f`, the image under `f` of `μ` weighted by
`g ∘ f` is the image of `μ` weighted by `g`. This is the case of
`map_withDensity_eq_withDensity` with trivial Jacobian. -/
theorem map_withDensity_comp {μ : Measure α} {f : α → β} {g : β → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g (μ.map f)) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g :=
  map_withDensity_eq_withDensity (jac := fun _ => 1) hf aemeasurable_const hg (by simp) (by simp)

end MeasureTheory.Measure

/-! ### From `TauCeti/InformationTheory/KullbackLeibler/Basic.lean` -/

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- On a singleton of nonzero finite reference mass, the log-likelihood ratio is the
logarithm of the quotient of the two real singleton masses. -/
theorem llr_eq_log_real_div_real_singleton (π R : Measure α) [π.HaveLebesgueDecomposition R]
    (x : α)
    (hR : R {x} ≠ 0) (hRtop : R {x} ≠ ∞) :
    llr π R x = Real.log (π.real {x} / R.real {x}) := by
  rw [llr, rnDeriv_eq_measure_singleton_div hR hRtop, ENNReal.toReal_div]
  rw [Measure.real, Measure.real]

/-- Relative entropy between σ-finite measures is invariant under a measurable equivalence:
the Radon–Nikodym derivative is transported along the equivalence. -/
theorem klDiv_map_measurableEquiv (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν]
    (e : α ≃ᵐ β) : klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  by_cases hac : μ ≪ ν
  swap
  · refine (klDiv_of_not_ac hac).symm ▸ klDiv_of_not_ac fun h ↦ hac ?_
    simpa [Measure.map_map e.symm.measurable e.measurable] using h.map e.symm.measurable
  have hllr : (fun x ↦ llr (μ.map e) (ν.map e) (e x)) =ᵐ[μ] llr μ ν :=
    hac.ae_le <| by
      filter_upwards [e.measurableEmbedding.rnDeriv_map μ ν] with x hx
      simp [llr, hx]
  have hint : Integrable (llr (μ.map e) (ν.map e)) (μ.map e) ↔ Integrable (llr μ ν) μ := by
    rw [integrable_map_equiv]
    exact integrable_congr hllr
  by_cases hi : Integrable (llr μ ν) μ
  · rw [klDiv_of_ac_of_integrable (hac.map e.measurable) (hint.2 hi),
      klDiv_of_ac_of_integrable hac hi, integral_map_equiv, integral_congr_ae hllr]
    simp [measureReal_def, e.map_apply]
  · rw [klDiv_of_not_integrable hi, klDiv_of_not_integrable (mt hint.1 hi)]

end MeasureTheory.Measure

/-! ### From `TauCeti/InformationTheory/KullbackLeibler/Finite.lean` -/

namespace TauCeti

section Finite

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {μ ν : Measure α}

/-- The log-ratio form of finite relative entropy. The last two terms are Mathlib's
finite-measure mass correction, and cancel when the measures have the same mass. -/
theorem klDiv_eq_ofReal_sum_log_singleton [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : ∀ x : α, ν {x} ≠ 0) :
    klDiv μ ν = ENNReal.ofReal
      ((∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) +
        ν.real Set.univ - μ.real Set.univ) := by
  have hac : μ ≪ ν := absolutelyContinuous_of_forall_singleton_ne_zero hν
  rw [klDiv_of_ac_of_integrable hac (Integrable.of_finite),
    integral_fintype (f := llr μ ν) (μ := μ) (Integrable.of_finite)]
  have hsum : (∑ x : α, μ.real {x} • llr μ ν x) =
      ∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν.real {x}) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [smul_eq_mul, llr]
    rw [Measure.rnDeriv_eq_measure_singleton_div (hν x) (measure_ne_top ν _),
      ENNReal.toReal_div]
    rfl
  rw [hsum]

end Finite

end TauCeti

/-! ### From `TauCeti/InformationTheory/KullbackLeibler/Variational.lean` -/

namespace TauCeti

section Variational

open Real Filter Set Topology

/-- The **Fenchel–Young inequality** for `klFun`: the convex conjugate of
`klFun x = x log x + 1 - x` on `[0, ∞)` is `y ↦ exp y - 1`. -/
theorem mul_sub_exp_sub_one_le_klFun {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    x * y - (exp y - 1) ≤ klFun x := by
  rw [klFun_apply]
  rcases hx.eq_or_lt with rfl | hx
  · simp [(exp_pos y).le]
  · -- `exp (y - log x) ≥ 1 + y - log x`, multiplied by `x`.
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y - log x)) hx.le
    rw [exp_sub, exp_log hx, mul_div_cancel₀ _ hx.ne'] at h
    linarith

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {f : α → ℝ}

/-- For `μ ≪ ν`, the variational objective with the truncated exponential `s.indicator (exp ∘ f)`
is a single `ν`-integral against the density. -/
theorem integral_sub_integral_indicator_exp_sub_one_eq [SigmaFinite μ]
    [IsFiniteMeasure ν] {s : Set α} (hμν : μ ≪ ν) (hf : Integrable f μ)
    (hef : Integrable (s.indicator fun x ↦ exp (f x)) ν) :
    ∫ x, f x ∂μ - ∫ x, (s.indicator (fun x ↦ exp (f x)) x - 1) ∂ν =
      ∫ x, ((μ.rnDeriv ν x).toReal * f x - (s.indicator (fun x ↦ exp (f x)) x - 1)) ∂ν := by
  have hef' : Integrable (fun x ↦ s.indicator (fun x ↦ exp (f x)) x - 1) ν :=
    hef.sub (integrable_const 1)
  rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff hμν).2 hf) hef',
    integral_toReal_rnDeriv_mul hμν]

/-- Off `s` the density vanishes, so the integrand of the truncated variational objective is
`1 = klFun 0` there; on `s` it is bounded by the Fenchel–Young inequality. -/
theorem ae_mul_sub_indicator_exp_sub_one_le_klFun {s : Set α} (hs : ∀ᵐ x ∂μ, x ∈ s) :
    ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal * f x - (s.indicator (fun x ↦ exp (f x)) x - 1) ≤
      klFun (μ.rnDeriv ν x).toReal := by
  have hs' : ∀ᵐ x ∂ν.withDensity (μ.rnDeriv ν), x ∈ s :=
    Measure.absolutelyContinuous_of_le (Measure.withDensity_rnDeriv_le μ ν) hs
  filter_upwards [(ae_withDensity_iff (Measure.measurable_rnDeriv μ ν)).1 hs'] with x hx
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs]
    exact mul_sub_exp_sub_one_le_klFun ENNReal.toReal_nonneg _
  · simp [Set.indicator_of_notMem hxs, not_ne_iff.1 (mt hx hxs), klFun_zero]

/-- **Variational lower bound with a truncated exponential.** If `μ` is concentrated on `s`,
then `∫ f dμ - ∫ (s.indicator (exp ∘ f) - 1) dν ≤ klDiv μ ν`. The truncation reads `f` as `-∞`
off `s`, where `exp (-∞) = 0`. -/
theorem ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {s : Set α} (hs : ∀ᵐ x ∂μ, x ∈ s) (hf : Integrable f μ)
    (hef : Integrable (s.indicator fun x ↦ exp (f x)) ν) :
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, (s.indicator (fun x ↦ exp (f x)) x - 1) ∂ν) ≤
      klDiv μ ν := by
  by_cases h : klDiv μ ν = ∞
  · simp [h]
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.1 h
  rw [klDiv_eq_integral_klFun, if_pos ⟨hμν, hllr⟩,
    integral_sub_integral_indicator_exp_sub_one_eq hμν hf hef]
  exact ENNReal.ofReal_le_ofReal (integral_mono_ae
    (((integrable_toReal_rnDeriv_mul_iff hμν).2 hf).sub (hef.sub (integrable_const 1)))
    ((integrable_klFun_rnDeriv_iff hμν).2 hllr) (ae_mul_sub_indicator_exp_sub_one_le_klFun hs))

/-- **Variational lower bound** for relative entropy between finite measures, with the mass
correction built in: `∫ f dμ - ∫ (exp f - 1) dν ≤ klDiv μ ν`. -/
theorem ofReal_integral_sub_integral_exp_sub_one_le_klDiv [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hf : Integrable f μ) (hef : Integrable (fun x ↦ exp (f x)) ν) :
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, (exp (f x) - 1) ∂ν) ≤ klDiv μ ν := by
  simpa only [indicator_univ] using
    ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv (s := univ)
      (ae_of_all _ (mem_univ ·)) hf (by simpa only [indicator_univ] using hef)

/-- The **Donsker–Varadhan lower bound** (Gibbs variational inequality) for probability measures:
`∫ f dμ - log ∫ exp f dν ≤ klDiv μ ν`. -/
theorem ofReal_integral_sub_log_integral_exp_le_klDiv [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hf : Integrable f μ) (hef : Integrable (fun x ↦ exp (f x)) ν) :
    ENNReal.ofReal (∫ x, f x ∂μ - log (∫ x, exp (f x) ∂ν)) ≤ klDiv μ ν := by
  set Z := ∫ x, exp (f x) ∂ν
  have hZ : 0 < Z := integral_exp_pos hef
  have hexp : (fun x ↦ exp (f x - log Z)) = fun x ↦ exp (f x) / Z := by
    ext x; rw [exp_sub, exp_log hZ]
  have hef' : Integrable (fun x ↦ exp (f x - log Z)) ν := hexp ▸ hef.div_const Z
  have hf' : Integrable (fun x ↦ f x - log Z) μ := hf.sub (integrable_const _)
  convert ofReal_integral_sub_integral_exp_sub_one_le_klDiv hf' hef' using 2
  rw [integral_sub hf (integrable_const _), integral_sub hef' (integrable_const _), hexp,
    integral_div, div_self hZ.ne']
  simp

end Variational

/-! ### From `TauCeti/InformationTheory/KullbackLeibler/Pinsker.lean` -/

section Pinsker

open ProbabilityTheory Real Set

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- **Pinsker's inequality for events**, with natural logarithms. The extended-valued right
side includes infinite relative entropy, without an absolute-continuity hypothesis. -/
theorem two_mul_sq_measureReal_sub_le_klDiv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) :
    ENNReal.ofReal (2 * (μ.real s - ν.real s) ^ 2) ≤ klDiv μ ν := by
  let X : α → ℝ := s.indicator (fun _ ↦ 1)
  have hX : Measurable X := measurable_const.indicator hs
  have hXint (ρ : Measure α) [IsFiniteMeasure ρ] : Integrable X ρ :=
    (integrable_const 1).indicator hs
  have hXmean (ρ : Measure α) : ∫ x, X x ∂ρ = ρ.real s := by
    simp [X, integral_indicator_const _ hs]
  have hsg := hasSubgaussianMGF_of_mem_Icc (μ := ν) hX.aemeasurable
    (a := 0) (b := 1) (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ s <;> simp [X, hx])
  let t := 4 * (μ.real s - ν.real s)
  have hcgf := hsg.cgf_le t
  have hDV := ofReal_integral_sub_log_integral_exp_le_klDiv
    (((hXint μ).sub (integrable_const (∫ x, X x ∂ν))).const_mul t)
    (hsg.integrable_exp_mul t)
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) hDV
  simp only [Pi.sub_apply]
  rw [integral_const_mul, integral_sub (hXint μ) (integrable_const _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, hXmean μ, hXmean ν]
  simp only [cgf, mgf, sub_zero, nnnorm_one, NNReal.coe_pow, NNReal.coe_div,
    NNReal.coe_ofNat, hXmean ν] at hcgf
  dsimp [t] at *
  nlinarith

/-- The event form of **Pinsker's inequality** for finite measures of equal mass `M`:
`2 * (μ s - ν s)² ≤ M * klDiv μ ν`. This also covers zero mass and infinite entropy. -/
theorem two_mul_sq_measureReal_sub_le_mul_klDiv [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ univ = ν univ) {s : Set α} (hs : MeasurableSet s) :
    ENNReal.ofReal (2 * (μ.real s - ν.real s) ^ 2) ≤ μ univ * klDiv μ ν := by
  by_cases hμ : μ univ = 0
  · have hν := hmass.symm.trans hμ
    simp [Measure.measure_univ_eq_zero.mp hμ, Measure.measure_univ_eq_zero.mp hν]
  let c : ℝ≥0 := (μ univ).toNNReal
  have hc : (c : ℝ≥0∞) = μ univ := ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by rwa [hc]
  have hcN : c ≠ 0 := by exact_mod_cast hc0
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc0
  have hprob (ρ : Measure α) (hρ : ρ univ = μ univ) :
      IsProbabilityMeasure (c⁻¹ • ρ) := by
    constructor
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv hcN, hρ, ← hc]
    exact ENNReal.inv_mul_cancel hc0 ENNReal.coe_ne_top
  let := hprob μ rfl
  let := hprob ν hmass.symm
  have hp := two_mul_sq_measureReal_sub_le_klDiv (μ := c⁻¹ • μ) (ν := c⁻¹ • ν) hs
  simp only [measureReal_nnreal_smul_apply, NNReal.coe_inv, klDiv_smul_same] at hp
  calc
    ENNReal.ofReal (2 * (μ.real s - ν.real s) ^ 2) =
        (c : ℝ≥0∞) ^ 2 * ENNReal.ofReal
          (2 * ((c : ℝ)⁻¹ * μ.real s - (c : ℝ)⁻¹ * ν.real s) ^ 2) := by
      rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [NNReal.coe_pow]
      field_simp [hcR]
    _ ≤ (c : ℝ≥0∞) ^ 2 * ((c⁻¹ : ℝ≥0) * klDiv μ ν) := by gcongr
    _ = μ univ * klDiv μ ν := by
      rw [ENNReal.coe_inv hcN, pow_two, mul_assoc, ← mul_assoc (c : ℝ≥0∞) _ (klDiv μ ν),
        ENNReal.mul_inv_cancel hc0 ENNReal.coe_ne_top, one_mul, hc]

/-- **Pinsker's inequality** for finite measures of equal mass, using Mathlib's total variation
distance `etvDist`, the signed-measure norm. If their common mass is `M`, this says
`‖μ - ν‖² ≤ 2 * M * klDiv μ ν`. There is no finiteness assumption on relative entropy. -/
theorem etvDist_sq_le_two_mul_mass_mul_klDiv [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ univ = ν univ) :
    etvDist μ ν ^ 2 ≤ 2 * μ univ * klDiv μ ν := by
  let C : ℝ≥0∞ := (μ univ * klDiv μ ν / 2) ^ (2 : ℝ)⁻¹
  have hTV : etvDist μ ν ≤ 2 * C := by
    apply (etvDist_le_two_mul_iff hmass).2
    intro s hs
    apply tsub_le_iff_left.1
    dsimp [C]
    rw [ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two,
      ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    by_cases hle : ν s ≤ μ s
    · have hnonneg : 0 ≤ μ.real s - ν.real s :=
        sub_nonneg.2 (ENNReal.toReal_mono (measure_ne_top μ s) hle)
      have h := two_mul_sq_measureReal_sub_le_mul_klDiv hmass hs
      simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_pow hnonneg, ENNReal.ofReal_sub _ measureReal_nonneg,
        ofReal_measureReal (measure_ne_top μ s), ofReal_measureReal (measure_ne_top ν s),
        mul_comm] using h
    · simp [tsub_eq_zero_of_le (le_of_not_ge hle)]
  calc
    etvDist μ ν ^ 2 ≤ (2 * C) ^ 2 := by
      gcongr
    _ = 2 * μ univ * klDiv μ ν := by
      dsimp [C]
      rw [mul_pow, ← ENNReal.rpow_two ((μ univ * klDiv μ ν / 2) ^ (2 : ℝ)⁻¹),
        ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0)]
      simp only [div_eq_mul_inv, pow_two]
      calc
        2 * 2 * (μ univ * klDiv μ ν * 2⁻¹) =
            2 * μ univ * klDiv μ ν * (2 * 2⁻¹) := by ring
        _ = 2 * μ univ * klDiv μ ν := by
          rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- **Pinsker's inequality** for probability measures, with natural logarithms and no
absolute-continuity assumption. Mathlib's `etvDist` on the left is twice the usual distance
`dTV(μ, ν) = sup_s |μ s - ν s|`, so the bound is equivalently `2 * dTV(μ, ν)² ≤ klDiv μ ν`. -/
theorem etvDist_sq_le_two_mul_klDiv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    etvDist μ ν ^ 2 ≤ 2 * klDiv μ ν := by
  simpa using etvDist_sq_le_two_mul_mass_mul_klDiv (μ := μ) (ν := ν) (by simp)

end Pinsker

end TauCeti

/-! ### From `TauCeti/InformationTheory/KullbackLeibler/Projection.lean` -/

namespace MeasureTheory.Measure

open Set

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {π σ : Measure Ω} {f : Ω → X}
  {μ : Measure X}

/-- The measure `π` reweighted along `f` by the density `dμ/d(f₊π)` of `μ` against the law of `f`
under `π`. When `μ ≪ π.map f` and `μ` has a Lebesgue decomposition with respect to `π.map f`,
the law of `f` under `π.fitLaw f μ` is `μ`
(`MeasureTheory.Measure.map_fitLaw_of_absolutelyContinuous`). For finite measures, it is closest
to `π` in relative entropy among all measures with this law (`TauCeti.klDiv_fitLaw_le`). -/
noncomputable def fitLaw (π : Measure Ω) (f : Ω → X) (μ : Measure X) : Measure Ω :=
  π.withDensity fun ω ↦ μ.rnDeriv (π.map f) (f ω)

theorem fitLaw_def (π : Measure Ω) (f : Ω → X) (μ : Measure X) :
    π.fitLaw f μ = π.withDensity fun ω ↦ μ.rnDeriv (π.map f) (f ω) :=
  (rfl)

/-- The projection only reweights `π`, so it is absolutely continuous with respect to `π`. -/
theorem fitLaw_absolutelyContinuous : π.fitLaw f μ ≪ π :=
  withDensity_absolutelyContinuous _ _

/-- The density of the projection against `π` is the density of `μ` against the law of `f`,
evaluated at `f`. -/
theorem rnDeriv_fitLaw [SigmaFinite π] (hf : Measurable f) :
    (π.fitLaw f μ).rnDeriv π =ᵐ[π] fun ω ↦ μ.rnDeriv (π.map f) (f ω) := by
  rw [fitLaw_def]
  exact rnDeriv_withDensity _ ((measurable_rnDeriv _ _).comp hf)

/-- The law of `f` under `π.fitLaw f μ` is the law of `f` under `π` reweighted by `dμ/d(f₊π)`,
which is the absolutely continuous part of `μ` when `μ` has a Lebesgue decomposition with
respect to `π.map f`. -/
theorem map_fitLaw (hf : Measurable f) :
    (π.fitLaw f μ).map f = (π.map f).withDensity (μ.rnDeriv (π.map f)) := by
  rw [fitLaw_def]
  exact map_withDensity_comp hf.aemeasurable (measurable_rnDeriv _ _).aemeasurable

/-- If `μ ≪ π.map f` and `μ` has a Lebesgue decomposition with respect to `π.map f`, then
`f` has law `μ` under `π.fitLaw f μ`. -/
@[simp]
theorem map_fitLaw_of_absolutelyContinuous [μ.HaveLebesgueDecomposition (π.map f)]
    (hf : Measurable f) (hμ : μ ≪ π.map f) : (π.fitLaw f μ).map f = μ := by
  rw [map_fitLaw hf, withDensity_rnDeriv_eq _ _ hμ]

/-- The projection of any measure onto a finite law is finite: its total mass is that of the part
of `μ` absolutely continuous with respect to `π.map f`. -/
theorem isFiniteMeasure_fitLaw [IsFiniteMeasure μ] (hf : Measurable f) :
    IsFiniteMeasure (π.fitLaw f μ) where
  measure_univ_lt_top := by
    rw [← preimage_univ (f := f), ← map_apply hf MeasurableSet.univ, map_fitLaw hf,
      withDensity_apply _ MeasurableSet.univ, restrict_univ]
    exact lintegral_rnDeriv_le.trans_lt (measure_lt_top μ univ)

/-- A measure under which `f` has law `μ` is absolutely continuous with respect to the projection
`π.fitLaw f μ` exactly when it is absolutely continuous with respect to `π`. If `σ ≪ π`, then
`μ ≪ π.map f`, so `σ` does not charge the fibres where the reweighting vanishes. -/
@[simp]
theorem absolutelyContinuous_fitLaw_iff [μ.HaveLebesgueDecomposition (π.map f)]
    (hf : Measurable f) (hσ : σ.map f = μ) : σ ≪ π.fitLaw f μ ↔ σ ≪ π := by
  refine ⟨fun h ↦ h.trans fitLaw_absolutelyContinuous, fun h ↦ ?_⟩
  have hμ : μ ≪ π.map f := hσ ▸ h.map hf
  refine AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  rw [fitLaw_def, withDensity_apply _ hs,
    setLIntegral_eq_zero_iff hs (f := fun ω ↦ μ.rnDeriv (π.map f) (f ω))
      ((measurable_rnDeriv _ _).comp hf)] at hs0
  have hpos : ∀ᵐ x ∂(σ.map f), 0 < μ.rnDeriv (π.map f) x := by
    rw [hσ]
    exact rnDeriv_pos hμ
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h.ae_le hs0, ae_of_ae_map hf.aemeasurable hpos] with ω h0 hω hωs
  exact hω.ne' (h0 hωs)

end MeasureTheory.Measure

namespace TauCeti

open Measure Set

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {π σ : Measure Ω} {f : Ω → X}
  {μ : Measure X}

/-- Along the projection, the log-likelihood ratio of `σ` against `π` splits as that of the target
measure `μ` against `f₊π`, evaluated at `f`, plus that of `σ` against the projection. This needs
only `σ ≪ π.fitLaw f μ`: `f` need not have law `μ` under `σ`, and `μ` need not be absolutely
continuous with respect to `f₊π`. -/
private theorem llr_ae_eq_llr_comp_add [IsFiniteMeasure π] [IsFiniteMeasure σ]
    [IsFiniteMeasure μ] (hf : Measurable f) (h : σ ≪ π.fitLaw f μ) :
    llr σ π =ᵐ[σ] fun ω ↦ llr μ (π.map f) (f ω) + llr σ (π.fitLaw f μ) ω := by
  have := isFiniteMeasure_fitLaw (π := π) (μ := μ) hf
  have hσπ : σ ≪ π := h.trans fitLaw_absolutelyContinuous
  filter_upwards [llr_add_llr h hσπ, hσπ.ae_le (rnDeriv_fitLaw (π := π) (μ := μ) hf)]
    with ω hω hd
  rw [← hω, Pi.add_apply, add_comm]
  simp only [llr_def, hd]

/-- **Pythagorean identity for the relative-entropy projection onto a prescribed law.** If `f` has
law `μ` under a finite measure `σ`, then
`klDiv σ π = klDiv μ (π.map f) + klDiv σ (π.fitLaw f μ)`.
The identity holds in `ℝ≥0∞` with no absolute-continuity or integrability hypothesis: each side is
infinite exactly when the other is. -/
theorem klDiv_eq_klDiv_map_add_klDiv_fitLaw [IsFiniteMeasure π] [IsFiniteMeasure σ]
    (hf : Measurable f) (hσ : σ.map f = μ) :
    klDiv σ π = klDiv μ (π.map f) + klDiv σ (π.fitLaw f μ) := by
  have : IsFiniteMeasure μ := hσ ▸ isFiniteMeasure_map σ f
  have := isFiniteMeasure_fitLaw (π := π) (μ := μ) hf
  -- If the law of `f` already has infinite relative entropy, so does `σ`, by data processing.
  by_cases hμ : klDiv μ (π.map f) = ∞
  · rw [hμ, _root_.top_add, ← top_le_iff, ← hμ, ← hσ]
    exact klDiv_map_le σ π hf
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hμ
  -- Otherwise `σ ≪ π` and `σ ≪ π.fitLaw f μ` are equivalent.
  by_cases hσπ : σ ≪ π
  swap
  · rw [klDiv_of_not_ac hσπ, klDiv_of_not_ac fun h ↦ hσπ (h.trans fitLaw_absolutelyContinuous),
      _root_.add_top]
  have hσπ' := (absolutelyContinuous_fitLaw_iff hf hσ).2 hσπ
  have hllr := llr_ae_eq_llr_comp_add hf hσπ'
  have hint_comp : Integrable (fun ω ↦ llr μ (π.map f) (f ω)) σ :=
    (integrable_map_measure (measurable_llr _ _).aestronglyMeasurable hf.aemeasurable).1
      (hσ ▸ hint)
  -- And the two log-likelihood ratios differ by an integrable function.
  by_cases hint' : Integrable (llr σ (π.fitLaw f μ)) σ
  swap
  · refine (klDiv_of_not_integrable fun h ↦ hint' ?_).trans (by rw [klDiv_of_not_integrable hint',
      _root_.add_top])
    refine (h.sub hint_comp).congr ?_
    filter_upwards [hllr] with ω hω
    simp [hω]
  have hint_σπ : Integrable (llr σ π) σ := (hint_comp.add hint').congr hllr.symm
  rw [klDiv_of_ac_of_integrable hσπ hint_σπ, klDiv_of_ac_of_integrable hac hint,
    klDiv_of_ac_of_integrable hσπ' hint',
    ← ENNReal.ofReal_add (integral_llr_add_sub_measure_univ_nonneg hac hint)
      (integral_llr_add_sub_measure_univ_nonneg hσπ' hint')]
  congr 1
  have hmass : (π.fitLaw f μ).real univ = μ.real univ := by
    conv_rhs => rw [← map_fitLaw_of_absolutelyContinuous hf hac]
    rw [map_measureReal_apply hf MeasurableSet.univ, preimage_univ]
  rw [integral_congr_ae hllr, integral_add hint_comp hint', hmass,
    ← integral_map hf.aemeasurable (measurable_llr _ _).aestronglyMeasurable, hσ,
    map_measureReal_apply hf MeasurableSet.univ, preimage_univ, ← hσ,
    map_measureReal_apply hf MeasurableSet.univ, preimage_univ]
  ring

end TauCeti

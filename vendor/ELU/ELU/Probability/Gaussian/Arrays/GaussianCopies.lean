/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
Modified for the atlas: the proof of `gaussian_copies` adapted to Mathlib v4.33.0. See vendor/ELU/PROVENANCE.md.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.HasLaw
import Mathlib.Tactic.Ring

/-!
# Mixing independent copies of a Gaussian vector

An orthogonal pair of coefficient rows makes two independent Gaussian
vectors even if the common covariance is singular.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] [Finite I] {μ : Measure Ω}
    {X : Ω → I → ℝ}

/-- Joint Gaussian law of two copies on the product space. -/
theorem gaussian_copies (h : HasGaussianLaw X μ) :
    HasGaussianLaw (fun z : Ω × Ω ↦ (X z.1, X z.2)) (μ.prod μ) := by
  let := Fintype.ofFinite I
  have := h.isProbabilityMeasure
  have := h.isGaussian_map
  change HasGaussianLaw (Prod.map X X) (μ.prod μ)
  constructor
  have hx := h.aemeasurable
  have hY : Prod.map X X =ᵐ[μ.prod μ] Prod.map (hx.mk X) (hx.mk X) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hx.ae_eq_mk,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hx.ae_eq_mk] with z h1 h2
    exact Prod.ext h1 h2
  rw [Measure.map_congr hY, ← Measure.map_prod_map _ _ hx.measurable_mk hx.measurable_mk,
    ← Measure.map_congr hx.ae_eq_mk]
  infer_instance

/-- The vectors $V-tU$ and $U+tV$ are independent for any real $t$
when $U,V$ are independent copies of a Gaussian vector. -/
theorem gaussian_copies_indep_mix (h : HasGaussianLaw X μ) (t : ℝ) :
    IndepFun (fun z : Ω × Ω ↦ fun i ↦ X z.2 i - t * X z.1 i)
      (fun z ↦ fun i ↦ X z.1 i + t * X z.2 i) (μ.prod μ) := by
  let := Fintype.ofFinite I
  have := h.isProbabilityMeasure
  let U (i : I) (z : Ω × Ω) := X z.1 i
  let V (i : I) (z : Ω × Ω) := X z.2 i
  let A := ContinuousLinearMap.fst ℝ (I → ℝ) (I → ℝ)
  let B := ContinuousLinearMap.snd ℝ (I → ℝ) (I → ℝ)
  have hg := gaussian_copies h
  have hm : HasGaussianLaw (fun z ↦ (fun i ↦ V i z - t * U i z,
      fun i ↦ U i z + t * V i z)) (μ.prod μ) :=
    hg.map ((B - t • A).prod (A + t • B))
  apply hm.indepFun_of_covariance_eval
  intro i j
  have hu (k : I) : MemLp (U k) 2 (μ.prod μ) := (hg.fst.eval k).memLp_two
  have hv (k : I) : MemLp (V k) 2 (μ.prod μ) := (hg.snd.eval k).memLp_two
  have hi (k l : I) : IndepFun (U k) (V l) (μ.prod μ) :=
    indepFun_prod₀ (h.eval k).aemeasurable (h.eval l).aemeasurable
  have he : cov[U i, U j; μ.prod μ] = cov[V i, V j; μ.prod μ] :=
    (measurePreserving_fst.hasLaw.covariance_comp (h.eval i).aemeasurable
      (h.eval j).aemeasurable).trans
    (measurePreserving_snd.hasLaw.covariance_comp (h.eval i).aemeasurable
      (h.eval j).aemeasurable).symm
  change cov[fun z ↦ V i z - t * U i z, U j + (fun z ↦ t * V j z); μ.prod μ] = 0
  rw [covariance_fun_sub_left (hv i) ((hu i).const_mul _) ((hu j).add ((hv j).const_mul _)),
    covariance_const_mul_left, covariance_add_right (hv i) (hu j) ((hv j).const_mul _),
    covariance_add_right (hu i) (hu j) ((hv j).const_mul _), covariance_const_mul_right,
    covariance_const_mul_right, he, (hi i j).covariance_eq_zero (hu i) (hv j),
    (hi j i).symm.covariance_eq_zero (hv i) (hu j)]
  ring

end ELU

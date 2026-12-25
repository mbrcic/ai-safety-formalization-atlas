/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Markov kernels from families of probability mass functions

Excerpt of `TauCeti/Probability/Kernel/PMF.lean`, with its statements unchanged: the kernel
`ProbabilityTheory.Kernel.ofPMF` and the description of `PMF.bind` as a kernel composition. The
conversion from kernels back to mass functions is left out.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

section OfPMF

variable [DiscreteMeasurableSpace α]

/-- The Markov kernel whose row at `a` is the probability mass function `p a`. -/
def ofPMF (p : α → PMF β) : Kernel α β where
  toFun a := (p a).toMeasure
  measurable' := .of_discrete

/-- The row of `ofPMF p` at `a` is the measure of the PMF `p a`. -/
theorem ofPMF_apply (p : α → PMF β) (a : α) : ofPMF p a = (p a).toMeasure := (rfl)

instance (p : α → PMF β) : IsMarkovKernel (ofPMF p) :=
  ⟨fun a => by rw [ofPMF_apply]; infer_instance⟩

end OfPMF

end ProbabilityTheory.Kernel

namespace PMF

/-- The measure of a PMF bind is the sum of the measures of the branches, weighted by the masses
of the first PMF. -/
theorem toMeasure_bind_eq_sum {α β : Type*} [MeasurableSpace β] (p : PMF α) (q : α → PMF β) :
    (p.bind q).toMeasure = Measure.sum fun a ↦ p a • (q a).toMeasure := by
  ext s hs
  rw [PMF.toMeasure_bind_apply _ _ _ hs, Measure.sum_apply _ hs]
  simp only [Measure.smul_apply, smul_eq_mul]

end PMF

namespace ProbabilityTheory.Kernel

/-- Propagating a PMF through an arbitrary kernel gives the weighted sum of its rows. -/
theorem comp_toMeasure_eq_sum {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) (p : PMF α) :
    κ ∘ₘ p.toMeasure = Measure.sum fun a ↦ p a • κ a := by
  have hp : p.toMeasure = Measure.sum fun a ↦ p a • Measure.dirac a := by
    simpa only [PMF.bind_pure, PMF.toMeasure_pure] using p.toMeasure_bind_eq_sum PMF.pure
  rw [hp, Measure.bind_sum _ _ κ.aemeasurable]
  simp_rw [Measure.bind_smul, Measure.dirac_bind κ.measurable]

end ProbabilityTheory.Kernel

namespace PMF

/-- Propagating a discrete initial law through a kernel is PMF binding. -/
theorem toMeasure_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] (p : PMF α) (q : α → PMF β) :
    (p.bind q).toMeasure = Kernel.ofPMF q ∘ₘ p.toMeasure := by
  rw [toMeasure_bind_eq_sum, Kernel.comp_toMeasure_eq_sum]
  simp_rw [Kernel.ofPMF_apply]

end PMF

namespace ProbabilityTheory.Kernel


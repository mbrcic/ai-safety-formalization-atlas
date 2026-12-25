/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-!
# Density of `μ ⊗ₘ κ` against `μ ⊗ₘ η` at Mathlib v4.33.0

Mathlib gained `ProbabilityTheory.rnDeriv_measure_compProd_right` after v4.33.0. The proof here is
independent of the Mathlib one. Delete this file when the pin reaches a version that has the lemma.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  [MeasurableSpace.CountableOrCountablyGenerated α β]

/-- The Radon-Nikodym derivative `∂(μ ⊗ₘ κ)/∂(μ ⊗ₘ η)` (with the same first measure) equals the
kernel derivative `∂κ/∂η`. -/
lemma rnDeriv_measure_compProd_right (μ : Measure α) (κ η : Kernel α β)
    [IsFiniteMeasure μ] [IsFiniteKernel κ] [IsFiniteKernel η] :
    (μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) =ᵐ[μ ⊗ₘ η] fun p ↦ κ.rnDeriv η p.1 p.2 := by
  refine (Measure.eq_rnDeriv (s := μ ⊗ₘ κ.singularPart η) (Kernel.measurable_rnDeriv κ η)
    (Measure.MutuallySingular.compProd_of_right μ μ
      (.of_forall <| Kernel.mutuallySingular_singularPart κ η)) ?_).symm
  have h := Measure.compProd_withDensity (μ := μ) (κ := η) (f := κ.rnDeriv η)
    (Kernel.measurable_rnDeriv κ η)
  rw [← h, ← Measure.compProd_add_right, add_comm, Kernel.rnDeriv_add_singularPart]

end ProbabilityTheory

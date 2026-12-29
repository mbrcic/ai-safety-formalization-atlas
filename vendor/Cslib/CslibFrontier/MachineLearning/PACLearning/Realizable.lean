/-
Copyright (c) 2026 Shaopeng Zhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shaopeng Zhu
-/

module

public import Cslib.MachineLearning.PACLearning.Defs

/-! # Realizable distributions

Excerpt of the upstream file of the same name; see `vendor/Cslib/PROVENANCE.md`.
-/

@[expose] public section

open MeasureTheory

namespace Cslib.MachineLearning.PACLearning

variable {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A distribution `D` is *realizable* by a concept class `C` if some concept in `C` has
zero true error under `D`. -/
def IsRealizableBy (D : Measure (α × β)) (C : ConceptClass α β) : Prop :=
  ∃ h ∈ C, error D h = 0

end Cslib.MachineLearning.PACLearning

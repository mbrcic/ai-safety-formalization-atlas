/-
Copyright (c) 2026 Dhruv Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dhruv Gupta
-/

module

public import Cslib.MachineLearning.PACLearning.Defs

/-! # Realizable samples

Excerpt of the upstream file of the same name; see `vendor/Cslib/PROVENANCE.md`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Cslib.MachineLearning.PACLearning

variable {α : Type*} {β : Type*}

/-! ### Realizable Samples -/

/-- A labeled sample `S` is *realizable* by concept class `C` if some concept
in `C` labels every sample point correctly. -/
def Realizable {m : ℕ} (C : ConceptClass α β) (S : LabeledSample α β m) : Prop :=
  ∃ c ∈ C, ∀ i : Fin m, (S i).2 = c (S i).1

end Cslib.MachineLearning.PACLearning

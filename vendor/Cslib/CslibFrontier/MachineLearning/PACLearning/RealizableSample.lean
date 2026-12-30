/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import CslibFrontier.MachineLearning.PACLearning.Realizable
public import Cslib.MachineLearning.PACLearning.VersionSpace

/-! # Realizable distributions give realizable samples

Excerpt of the upstream file of the same name; see `vendor/Cslib/PROVENANCE.md`.
-/

public section

open MeasureTheory

namespace Cslib.MachineLearning.PACLearning

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A hypothesis of zero true error labels almost every example correctly. -/
theorem ae_apply_eq_of_error_eq_zero {D : Measure (α × β)} {h : α → β} (hh : error D h = 0) :
    ∀ᵐ p ∂D, h p.1 = p.2 :=
  ae_iff.2 hh

/-- **Realizable distributions give realizable samples.** If `D` is realizable by `C`, then
`m` i.i.d. examples from `D` are almost surely labeled by a single concept of `C`. -/
theorem IsRealizableBy.ae_realizable {D : Measure (α × β)} [SigmaFinite D]
    {C : ConceptClass α β} (hD : IsRealizableBy D C) (m : ℕ) :
    ∀ᵐ S ∂Measure.pi (fun _ : Fin m => D), Realizable C S := by
  obtain ⟨c, hc, hc0⟩ := hD
  have hall : ∀ᵐ S ∂Measure.pi (fun _ : Fin m => D), ∀ i, c (S i).1 = (S i).2 :=
    ae_all_iff.2 fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => D) (i := i)).eventually
      (p := fun p : α × β => c p.1 = p.2) (ae_apply_eq_of_error_eq_zero hc0)
  filter_upwards [hall] with S hS
  exact ⟨c, hc, fun i => (hS i).symm⟩

end Cslib.MachineLearning.PACLearning

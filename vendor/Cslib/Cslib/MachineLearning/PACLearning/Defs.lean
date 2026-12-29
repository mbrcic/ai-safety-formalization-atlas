/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi

/-! # PAC learning: the core definitions

Excerpt of the upstream file of the same name; see `vendor/Cslib/PROVENANCE.md`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.PACLearning

/-! ### Core Definitions -/

/-- A *concept class* over domain `α` with label type `β` is a set of functions `α → β`.
For binary classification (`β = Bool`), this is equivalent to a collection of subsets of `α`
via the characteristic function. -/
abbrev ConceptClass (α β : Type*) := Set (α → β)

/-- A *labeled sample* of size `m` over domain `α` with label type `β` is a finite sequence
of `(point, label)` pairs. -/
abbrev LabeledSample (α β : Type*) (m : ℕ) := Fin m → (α × β)

/-- A *learner* using `m` samples is a function that takes a labeled sample and produces
a hypothesis (a function from the domain to the label type). -/
abbrev Learner (α β : Type*) (m : ℕ) := LabeledSample α β m → (α → β)

section
variable {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The *prediction error* (0-1 loss) of a hypothesis `h` under a joint distribution `D`
on `α × β`, defined as the probability that the prediction disagrees with the label:
`D({(x, y) | h(x) ≠ y})`. -/
noncomputable def error (D : Measure (α × β)) (h : α → β) : ℝ≥0∞ :=
  D {p : α × β | h p.1 ≠ p.2}

end

end Cslib.MachineLearning.PACLearning

/-
Text from later Mathlib, copyright of its contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# The measurable structure on matrices at Mathlib v4.33.0

Upstream uses the instance that sees a matrix as a function of two indices. Mathlib v4.33.0 has the
instance on functions, but does not find it for `Matrix`. Delete this file when the pin moves.
-/

@[expose] public section

/-- Matrices carry the product measurable structure. -/
instance Matrix.instMeasurableSpace {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs (MeasurableSpace (m → n → α))

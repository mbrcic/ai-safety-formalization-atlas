module

public import PaperLib.Combinatorics.Digraph.Basic

/-!
# The external boundary of a set of vertices

Excerpt of PaperLib.Combinatorics.Digraph.Boundary: only `Digraph.outImage` and
`Digraph.extBoundary`.
-/

@[expose] public section

open Finset Function

namespace Digraph

section ExteriorBoundary

variable {V W : Type*}

/-- The set-level out-image `{y | ∃ x ∈ X, D.Adj x y}` of a vertex subset `X` in a digraph `D`. -/
def outImage (D : Digraph V) (X : Set V) : Set V := {y | ∃ x ∈ X, D.Adj x y}

/-- Membership characterization for `Digraph.outImage`. -/
@[simp, grind =] theorem mem_outImage_iff {D : Digraph V} {X : Set V} {y : V} :
    y ∈ D.outImage X ↔ ∃ x ∈ X, D.Adj x y := .rfl

/-- The exterior boundary `D.outImage X \ X` of a vertex subset `X` in a digraph `D`. -/
def extBoundary (D : Digraph V) (X : Set V) : Set V := D.outImage X \ X

/-- Membership characterization for `Digraph.extBoundary`. -/
@[simp, grind =] theorem mem_extBoundary_iff {D : Digraph V} {X : Set V} {y : V} :
    y ∈ D.extBoundary X ↔ y ∈ D.outImage X ∧ y ∉ X := .rfl

end ExteriorBoundary

end Digraph

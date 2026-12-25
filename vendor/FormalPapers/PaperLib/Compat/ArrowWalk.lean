/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Quiver.Path.Vertices

/-!
# Directed walks along an arrow family

Excerpt of Tau Ceti, declarations unchanged: `TauCeti.ArrowWalk` with its constructors and vertex
list, from `TauCeti/Combinatorics/Network/Walk.lean`, and the adjacency arrow family
`Digraph.AdjHom` of a digraph, from `TauCeti/Combinatorics/Digraph/ArrowWalk.lean`.
-/

public section

universe u v

namespace TauCeti

variable {V : Type u} {Q : V → V → Type v}

variable (Q) in
/-- Directed walks from `s` to `t` along the arrow family `Q`: Mathlib's quiver paths for the
quiver with arrow types `Q`, supplied explicitly rather than as an instance. -/
abbrev ArrowWalk (s t : V) := @Quiver.Path V ⟨Q⟩ s t

namespace ArrowWalk

/-- The walk of length zero at `s`. -/
abbrev nil (s : V) : ArrowWalk Q s s :=
  @Quiver.Path.nil V ⟨Q⟩ s

/-- The walk `p` followed by the arrow `e`. -/
abbrev cons {s t x : V} (p : ArrowWalk Q s t) (e : Q t x) : ArrowWalk Q s x :=
  @Quiver.Path.cons V ⟨Q⟩ s t x p e

/-- The vertices visited by a walk, in order, from its source to its target. -/
abbrev vertices {s t : V} (p : ArrowWalk Q s t) : List V :=
  @Quiver.Path.vertices V ⟨Q⟩ s t p

@[simp]
theorem vertices_nil (s : V) : (nil s : ArrowWalk Q s s).vertices = [s] :=
  (rfl)

/-- The vertices of `p.cons e` are those of `p` followed by `x`. This is not a simp lemma, since
simp already rewrites its left-hand side by `Quiver.Path.vertices_cons`. -/
theorem vertices_cons {s t x : V} (p : ArrowWalk Q s t) (e : Q t x) :
    (p.cons e).vertices = p.vertices.concat x :=
  @Quiver.Path.vertices_cons V ⟨Q⟩ s t x p e

end ArrowWalk

end TauCeti

namespace Digraph

variable {V : Type u} (D : Digraph V)

/-- The adjacency arrow family of a digraph: a single arrow from `v` to `w` exactly when
`D.Adj v w`. -/
abbrev AdjHom (v w : V) : Type :=
  PLift (D.Adj v w)

end Digraph

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Basic

/-!
# Extending a real function by `⊤`

An excerpt of the upstream module of the same name; see `PROVENANCE.md`. The declarations below are
the ones used in this repository, with upstream's text.
-/

public section

namespace TauCeti

open Set

variable {E : Type*} [AddCommMonoid E] [SMul ℝ E] {f : E → EReal}

section Ite

variable {Ω : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ}

omit [AddCommMonoid E] [SMul ℝ E] in
/-- A real function extended by `⊤` never takes the value `⊥`. -/
@[simp]
theorem ite_ne_bot (x : E) : (if x ∈ Ω then (u x : EReal) else ⊤) ≠ ⊥ := by
  split_ifs <;> simp

/-- A real function `u` is convex on `Ω` if and only if its extension by `⊤` off `Ω` has convex
real epigraph. -/
theorem convexOn_iff_convex_epigraph_ite :
    ConvexOn ℝ Ω u ↔ Convex ℝ {p : E × ℝ | (if p.1 ∈ Ω then (u p.1 : EReal) else ⊤) ≤ p.2} := by
  rw [convexOn_iff_convex_epigraph]
  congr! 3 with p
  by_cases hp : p.1 ∈ Ω <;> simp [hp]

end Ite

end TauCeti

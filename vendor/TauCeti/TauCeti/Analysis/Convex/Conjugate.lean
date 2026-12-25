/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Data.EReal.Operations

/-!
# The Fenchel conjugate

An excerpt of the upstream module of the same name; see `PROVENANCE.md`. The declarations below are
the ones used in this repository, with upstream's text.
-/

public section

noncomputable section

namespace TauCeti

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The Legendre–Fenchel conjugate of `f : E → EReal` with respect to the pairing `B`, the function
`y ↦ ⨆ x, (B x y - f x)` on `F`. The subtraction is of an extended real from a real, so it is
always defined; the supremum is `⊥` exactly when `f ≡ ⊤`, and it is `⊤` as soon as `f` takes the
value `⊥`. -/
def fenchelConjugate (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (y : F) : EReal :=
  ⨆ x, ((B x y : EReal) - f x)

variable (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} {g : F → EReal} {x : E} {y : F} {a : EReal}

/-- The defining formula for the Legendre–Fenchel conjugate. -/
theorem fenchelConjugate_apply (f : E → EReal) (y : F) :
    fenchelConjugate B f y = ⨆ x, ((B x y : EReal) - f x) := (rfl)

/-- **The Fenchel–Young inequality**, in the form that holds with no hypothesis: every point of `E`
bounds the conjugate from below. -/
theorem sub_le_fenchelConjugate (f : E → EReal) (x : E) (y : F) :
    (B x y : EReal) - f x ≤ fenchelConjugate B f y :=
  le_iSup (fun x => (B x y : EReal) - f x) x

/-- An upper bound for the conjugate at a point is an upper bound for every term of the
supremum. -/
theorem fenchelConjugate_le_iff :
    fenchelConjugate B f y ≤ a ↔ ∀ x, (B x y : EReal) - f x ≤ a :=
  iSup_le_iff

/-- A bound valid for every term of the supremum bounds the conjugate. -/
theorem fenchelConjugate_le (h : ∀ x, (B x y : EReal) - f x ≤ a) : fenchelConjugate B f y ≤ a :=
  iSup_le h

/-- The conjugate takes the value `⊥` exactly when `f` is identically `⊤`. -/
@[simp]
theorem fenchelConjugate_eq_bot_iff : fenchelConjugate B f y = ⊥ ↔ ∀ x, f x = ⊤ := by
  simp only [fenchelConjugate_apply, iSup_eq_bot, sub_eq_add_neg, EReal.add_eq_bot_iff,
    EReal.coe_ne_bot, false_or, EReal.neg_eq_bot_iff]

/-- The conjugate is not `⊥` as soon as `f` is finite or `⊥` somewhere. -/
theorem fenchelConjugate_ne_bot (hx : f x ≠ ⊤) (y : F) : fenchelConjugate B f y ≠ ⊥ :=
  fun h => hx ((fenchelConjugate_eq_bot_iff B).1 h x)

/-- `f⋆ ≤ g` and `g⋆ ≤ f`, the latter for the transposed pairing, both express the Fenchel–Young
inequality for the pair `(f, g)`, so they are equivalent, with no finiteness hypothesis. -/
theorem fenchelConjugate_le_iff_fenchelConjugate_flip_le :
    fenchelConjugate B f ≤ g ↔ fenchelConjugate B.flip g ≤ f := by
  constructor
  · intro h x
    refine fenchelConjugate_le B.flip fun y => ?_
    rw [LinearMap.flip_apply]
    exact EReal.coe_sub_le_comm.1 ((sub_le_fenchelConjugate B f x y).trans (h y))
  · intro h y
    refine fenchelConjugate_le B fun x => ?_
    have hxy := (sub_le_fenchelConjugate B.flip g y x).trans (h x)
    rw [LinearMap.flip_apply] at hxy
    exact EReal.coe_sub_le_comm.1 hxy

/-- The conjugate for `B` and the conjugate for the transposed pairing `B.flip` form an antitone
Galois connection between the functions on `E` and the functions on `F`. Order reversal, the
biconjugate inequality and the triple-conjugate identity are its standard consequences. -/
theorem fenchelConjugate_galoisConnection :
    GaloisConnection (fun g : (F → EReal)ᵒᵈ => fenchelConjugate B.flip (OrderDual.ofDual g))
      (fun f : E → EReal => OrderDual.toDual (fenchelConjugate B f)) := fun _ _ =>
  (fenchelConjugate_le_iff_fenchelConjugate_flip_le B).symm

/-- The conjugate reverses the pointwise order. -/
theorem fenchelConjugate_antitone : Antitone (fenchelConjugate B) := fun _ _ h y =>
  (fenchelConjugate_galoisConnection B).monotone_u h y

/-- **The biconjugate inequality**: `f⋆⋆ ≤ f`, where the second conjugate is taken for the
transposed pairing. -/
theorem fenchelConjugate_flip_fenchelConjugate_le (f : E → EReal) :
    fenchelConjugate B.flip (fenchelConjugate B f) ≤ f :=
  (fenchelConjugate_galoisConnection B).l_u_le f

/-- Every affine minorant `x ↦ B x y + c` of `f` lies below the biconjugate `f⋆⋆`: the
minorant bounds `f⋆ y` by `-c`. -/
theorem coe_add_le_fenchelConjugate_flip_fenchelConjugate {c : ℝ}
    (h : ∀ x, ((B x y + c : ℝ) : EReal) ≤ f x) (x : E) :
    ((B x y + c : ℝ) : EReal) ≤ fenchelConjugate B.flip (fenchelConjugate B f) x := by
  have hy : fenchelConjugate B f y ≤ ((-c : ℝ) : EReal) := fenchelConjugate_le B fun x' => by
    rw [EReal.coe_sub_le_comm, ← EReal.coe_sub, sub_neg_eq_add]
    exact h x'
  have hxy := sub_le_fenchelConjugate B.flip (fenchelConjugate B f) y x
  rw [LinearMap.flip_apply] at hxy
  refine le_trans ?_ hxy
  rw [← sub_neg_eq_add, EReal.coe_sub]
  exact EReal.sub_le_sub le_rfl hy

end TauCeti

end

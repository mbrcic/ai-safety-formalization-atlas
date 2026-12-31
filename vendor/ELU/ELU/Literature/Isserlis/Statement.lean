/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Isserlis' formula for centered Gaussian random vectors

Isserlis (1918), in the form of Theorem 1 of Munthe-Kaas, Verdier and
Vilmart (2025). Positions are distinct even when they carry the same label.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU

/-- Sum over pairings, choosing the partner of the first unpaired position
at each step. The empty product is one. A singleton has no pairing. -/
noncomputable def pairingSum {J : Type*} [LinearOrder J] (A : J → J → ℝ) (s : Finset J) : ℝ :=
  if h : s.Nonempty then
    let i := s.min' h
    ∑ j ∈ s.erase i, A i j * pairingSum A ((s.erase i).erase j)
  else 1
termination_by s.card
decreasing_by
  exact lt_of_le_of_lt (card_le_card (erase_subset _ _))
    (card_erase_lt_of_mem (min'_mem _ _))

/-- All mixed moments of a centered Gaussian vector are sums of products
of covariances over the pairings of their factor positions. -/
def Isserlis (Ω I J : Type*) [MeasurableSpace Ω] [Finite I] [LinearOrder J] : Prop :=
  ∀ {μ : Measure Ω} {X : Ω → I → ℝ}, HasGaussianLaw X μ →
    (∀ i, (∫ ω, X ω i ∂μ) = 0) → ∀ (s : Finset J) (f : J → I),
      (∫ ω, ∏ j ∈ s, X ω (f j) ∂μ) =
        pairingSum (fun j k ↦ cov[fun ω ↦ X ω (f j), fun ω ↦ X ω (f k); μ]) s

end ELU

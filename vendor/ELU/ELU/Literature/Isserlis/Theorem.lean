/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.Isserlis.Statement
public import ELU.Literature.Isserlis.Recursion

/-!
# Isserlis' formula

The recursion sums over the unique partner of the least remaining position.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU

/-- Mixed moments of every order, allowing a singular covariance matrix. -/
theorem isserlis (Ω I J : Type*) [MeasurableSpace Ω] [Finite I] [LinearOrder J] :
    Isserlis Ω I J := by
  intro μ X h hm s f
  have := h.isProbabilityMeasure
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [pairingSum]
    split
    · rename_i hs
      let i := s.min' hs
      have hi : i ∈ s := min'_mem s hs
      simp_rw [← fun ω ↦ mul_prod_erase s (fun j ↦ X ω (f j)) hi]
      rw [gaussian_moment_recursion h hm (f i) (s.erase i) f]
      apply sum_congr rfl
      intro j _
      rw [ih _ (ssubset_iff_exists_subset_erase.mpr ⟨i, hi, erase_subset j _⟩)]
    · rename_i hs
      simp [not_nonempty_iff_eq_empty.mp hs]

end ELU

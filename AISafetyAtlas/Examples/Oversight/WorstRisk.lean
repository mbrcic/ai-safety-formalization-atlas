module

public import AISafetyAtlas.Oversight.WorstRisk
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic

/-!
# The worst case of shared failures, in numbers

Harm needs three layers to fail, and they fail at 10, 20 and 30 percent.

* `at_most_the_best_layer` -- harm has a chance of at most 10 percent, by prices.
* `ten_percent_happens` -- and there is a law with 10 percent, by a packing.
* `one_supplier_or_three` -- the design with one supplier is never worse than 8 percent, the one with three can reach 9.
-/

namespace AISafetyAtlas.Examples.Oversight.WorstRisk

open AISafetyAtlas.Oversight.WorstRisk Finset

/-- **At most as often as the best layer.** -/
public theorem at_most_the_best_layer (L : Law ![(1 / 10 : ℝ), 1 / 5, 3 / 10]) : ∑ A ∈ {univ}, L.w A ≤ 1 / 10 := by
  have := price_le L (Bad := {univ}) (c₀ := 0) (c := ![1, 0, 0]) le_rfl (by intro i; fin_cases i <;> simp) (by simp [Fin.sum_univ_three])
  simpa [Fin.sum_univ_three] using this

/-- **And this happens.** -/
public theorem ten_percent_happens : ∃ L : Law ![(1 / 10 : ℝ), 1 / 5, 3 / 10], 1 / 10 ≤ ∑ A ∈ {univ}, L.w A := by
  refine (worst_risk_iff (by intro i; fin_cases i <;> norm_num) (by intro A hA B hB; simp_all [Finset.univ_subset_iff]) _).2 ⟨⟨fun A => if A = univ then 1 / 10 else 0, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro A; split_ifs <;> norm_num
  · intro A hA
    have : A = univ := by by_contra h; simp [h] at hA
    subst this; exact ⟨by simp, fun B hB _ => by simp_all⟩
  · simp; norm_num
  · intro i
    have : (∑ A : Finset (Fin 3), if i ∈ A then (if A = univ then (1 / 10 : ℝ) else 0) else 0) = 1 / 10 := by
      rw [sum_eq_single univ (by intro A _ hA; simp [hA]) (by simp)]; simp
    rw [this]; fin_cases i <;> norm_num
  · simp

/-- **One supplier or three.** Three suppliers that fail at 6 percent each lose fewer tasks on average, and can lose some task more often. -/
public theorem one_supplier_or_three (L : Law fun _ : Fin 1 => (8 / 100 : ℝ)) :
    ∃ L' : Law (fun _ : Fin 3 => (6 / 100 : ℝ)), ∑ A with 0 < 2 * #A, L.w A < ∑ A with 0 < #A - 1, L'.w A ∧ ∑ A, L'.w A * (#A - 1 : ℕ) < ∑ A, L.w A * (2 * #A : ℕ) := by
  obtain ⟨h1, h2, L', h3⟩ := less_on_average_more_risk
  exact ⟨L', by rw [(h1 L).2, h3]; norm_num, by rw [(h1 L).1]; exact (h2 L').1.trans_lt (by norm_num)⟩

end AISafetyAtlas.Examples.Oversight.WorstRisk

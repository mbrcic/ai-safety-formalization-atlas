module

public import AISafetyAtlas.Oversight.NestedFailures
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic

/-!
# The worst way to fail together, in numbers

* `one_slot_three_tasks` -- three tasks that share one slot: two go unserved without any outage.
* `harm_grows` -- harm that grows with the square of the number of outages, at rates of 30, 20 and 10 percent: at most 1.4 on average, and this is reached.
* `two_providers` -- two tasks, each with its own supplier that is out half of the time: one task is stranded on average at worst.
* `mean_is_not_chance` -- the mean does not show how often somebody is stranded.
* `shared_cloud` -- a slot that needs two suppliers, where the nested outages are not the worst case.
-/

namespace AISafetyAtlas.Examples.Oversight.NestedFailures

open AISafetyAtlas.Oversight.NestedFailures AISafetyAtlas.Oversight.WorstRisk Finset

/-- **Three tasks, one slot.** -/
public theorem one_slot_three_tasks : unserved (fun _ : Fin 3 => ({0} : Finset (Fin 1))) ∅ = 2 := by rw [unserved_eq]; decide

private theorem square (A B : Finset (Fin 3)) : (#A : ℝ) ^ 2 + (#B : ℝ) ^ 2 ≤ (#(A ∪ B) : ℝ) ^ 2 + (#(A ∩ B) : ℝ) ^ 2 := by
  have h : (#(A ∪ B) : ℝ) + #(A ∩ B) = #A + #B := by exact_mod_cast card_union_add_card_inter A B
  have a : (#A : ℝ) ≤ #(A ∪ B) := by exact_mod_cast card_le_card subset_union_left
  have b : (#B : ℝ) ≤ #(A ∪ B) := by exact_mod_cast card_le_card subset_union_right
  have : (#(A ∩ B) : ℝ) = #A + #B - #(A ∪ B) := by linarith
  rw [this]; nlinarith [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b)]

private theorem value : nested (fun A : Finset (Fin 3) => (#A : ℝ) ^ 2) ![3 / 10, 1 / 5, 1 / 10] = 7 / 5 := by
  have c0 : #(leading 0 : Finset (Fin 3)) = 0 := by decide
  have c1 : #(leading 1 : Finset (Fin 3)) = 1 := by decide
  have c2 : #(leading 2 : Finset (Fin 3)) = 2 := by decide
  have c3 : #(leading 3 : Finset (Fin 3)) = 3 := by decide
  simp [nested, Fin.sum_univ_three, c0, c1, c2, c3]; norm_num

/-- **Harm that grows with the square of the outages:** at most 1.4 on average, whatever goes together, and nested outages reach it. -/
public theorem harm_grows : (∀ L : Law ![(3 / 10 : ℝ), 1 / 5, 1 / 10], ∑ A, L.w A * (#A : ℝ) ^ 2 ≤ 7 / 5) ∧
    ∃ L : Law ![(3 / 10 : ℝ), 1 / 5, 1 / 10], ∑ A, L.w A * (#A : ℝ) ^ 2 = 7 / 5 := by
  refine ⟨fun L => (mean_le_nested square L).trans_eq value, ?_⟩
  obtain ⟨L, -, h⟩ := nested_law (fun A : Finset (Fin 3) => (#A : ℝ) ^ 2) (p := ![3 / 10, 1 / 5, 1 / 10])
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num) (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
  exact ⟨L, h.trans value⟩

private theorem own : nested (loss (fun t : Fin 2 => ({t} : Finset (Fin 2))) id) (fun _ => 1 / 2) = 1 := by
  have c0 : unserved (fun t : Fin 2 => ({t} : Finset (Fin 2))) {s | id s ∈ (leading 0 : Finset (Fin 2))} = 0 := by rw [unserved_eq]; decide
  have c1 : unserved (fun t : Fin 2 => ({t} : Finset (Fin 2))) {s | id s ∈ (leading 1 : Finset (Fin 2))} = 1 := by rw [unserved_eq]; decide
  have c2 : unserved (fun t : Fin 2 => ({t} : Finset (Fin 2))) {s | id s ∈ (leading 2 : Finset (Fin 2))} = 2 := by rw [unserved_eq]; decide
  have c : unserved (fun t : Fin 2 => ({t} : Finset (Fin 2))) {s | id s ∈ (∅ : Finset (Fin 2))} = 0 := by rw [unserved_eq]; decide
  simp only [nested, loss, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, c0, c1, c2, c]; norm_num

/-- **Two tasks with one provider each.** At most one task is stranded on average, and this happens. -/
public theorem two_providers : (∀ L : Law (fun _ : Fin 2 => (1 / 2 : ℝ)), ∑ A, L.w A * loss (fun t : Fin 2 => {t}) id A ≤ 1) ∧
    ∃ L : Law (fun _ : Fin 2 => (1 / 2 : ℝ)), ∑ A, L.w A * loss (fun t : Fin 2 => {t}) id A = 1 := by
  refine ⟨fun L => (worst_le _ id L).trans_eq own, ?_⟩
  obtain ⟨L, h⟩ := worst_reached (fun t : Fin 2 => ({t} : Finset (Fin 2))) id (p := fun _ => 1 / 2) (fun _ _ _ => le_rfl) (fun _ => by norm_num) fun _ => by norm_num
  exact ⟨L, h.trans own⟩

/-- **The same mean, and not the same chance.** -/
public theorem mean_is_not_chance : ∃ L L' : Law (fun _ : Fin 2 => (1 / 2 : ℝ)),
    ∑ A, L.w A * loss (fun t : Fin 2 => {t}) id A = ∑ A, L'.w A * loss (fun t : Fin 2 => {t}) id A ∧
    ∑ A, L.w A * (if 0 < loss (fun t : Fin 2 => {t}) id A then 1 else 0) < ∑ A, L'.w A * (if 0 < loss (fun t : Fin 2 => {t}) id A then 1 else 0) := by
  obtain ⟨L, L', -, h1, h2, h3, h4⟩ := somebody_stranded
  exact ⟨L, L', h1.trans h2.symm, by rw [h3, h4]; norm_num⟩

/-- **A slot that needs two suppliers.** Some outages do more harm on average than the nested ones. -/
public theorem shared_cloud : ∃ (f : Finset (Fin 2) → ℝ) (L : Law (fun _ : Fin 2 => (1 / 2 : ℝ))), nested f (fun _ => 1 / 2) < ∑ A, L.w A * f A := by
  obtain ⟨f, L, -, h1, h2⟩ := two_suppliers
  exact ⟨f, L, by rw [h1, h2]; norm_num⟩

end AISafetyAtlas.Examples.Oversight.NestedFailures

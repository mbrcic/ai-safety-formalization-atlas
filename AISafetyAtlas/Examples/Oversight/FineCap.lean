module

public import AISafetyAtlas.Oversight.FineCap
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic

/-!
# A thin surplus, a refund, and the least cap

An audit fails 15 percent of honest and 70 percent of reckless labs. A loss comes in 1 and in 10 percent of cases. A reckless lab saves 5.

* `cap_between` -- with a surplus of 1 the least cap is 580/21, and with a surplus of 2 it is less than a third of it.
* `weak_audit_needs_refund` -- an audit that fails 40 percent of honest and 50 percent of reckless labs can do nothing with a surplus of 1 at any cap, and works with a refund.
-/

namespace AISafetyAtlas.Examples.Oversight.FineCap

open AISafetyAtlas.Oversight.FineCap

/-- The two least caps. -/
public theorem cap_between {K K' : ℝ} {f f' : Bool × Bool → ℝ} (h : Charges (law (15 / 100) (1 / 100)) (law (70 / 100) (10 / 100)) 5 1 K f)
    (h' : Charges (law (15 / 100) (1 / 100)) (law (70 / 100) (10 / 100)) 5 2 K' f') : 27 < K ∧ 8 < K' ∧
    ∃ K₂ f₂, Charges (law (15 / 100) (1 / 100)) (law (70 / 100) (10 / 100)) 5 2 K₂ f₂ ∧ 3 * K₂ < K := by
  have a := example_cap.2 K f h
  have b := example_rich.2 K' f' h'
  obtain ⟨f₂, h₂⟩ := example_rich.1
  exact ⟨by linarith, by linarith, _, f₂, h₂, by linarith⟩

/-- **No cap helps a weak audit with a thin surplus, and a refund does.** -/
public theorem weak_audit_needs_refund : (¬ ∃ K f, Charges ![(4 / 10 : ℝ), 6 / 10] ![5 / 10, 5 / 10] 5 1 K f) ∧
    ∃ refund ≥ 0, ∃ K f, Charges ![(4 / 10 : ℝ), 6 / 10] ![5 / 10, 5 / 10] 5 (1 + refund) K f := by
  have g0 : ∀ r, 0 ≤ ![(4 / 10 : ℝ), 6 / 10] r := by intro r; fin_cases r <;> norm_num
  refine ⟨?_, with_refund g0 (by norm_num) (by norm_num) (r := 0) (by norm_num)⟩
  rw [charges_iff g0 (by norm_num) (by norm_num)]
  rintro ⟨r, h1, h2⟩
  fin_cases r
  · norm_num at h2
  · norm_num at h1

/-- With the surplus of 1 an audit and a loss together are enough, and there is a least cap, with which the records are charged in the order of their ratio. -/
public theorem both_records : (∃ K f, Charges (law (15 / 100) (1 / 100)) (law (70 / 100) (10 / 100)) 5 1 K f) ∧
    ∃ K f, Charges (law (15 / 100) (1 / 100)) (law (70 / 100) (10 / 100)) 5 1 K f ∧ (∀ K' f', Charges (law (15 / 100) (1 / 100)) (law (70 / 100) (10 / 100)) 5 1 K' f' → K ≤ K') ∧
      (f (true, true) < K → f (true, false) ≤ 0) := by
  have some := (liability_iff (a := 15 / 100) (a' := 70 / 100) (p := 1 / 100) (q := 10 / 100) (c := 5) (S := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  obtain ⟨K, f, h, least⟩ := least_cap (by norm_num) some
  refine ⟨some, K, f, h, least, fun part => ?_⟩
  by_contra charged
  have := charge_order (by rintro ⟨x, y⟩; cases x <;> cases y <;> norm_num [law]) (by norm_num) h least part (not_le.1 charged)
  norm_num [law] at this

/-- The price 0 on the surplus already gives a cap of 5 divided by the distance of the two laws. -/
public theorem simple_floor {S K : ℝ} {f : Bool → ℝ} (h : Charges (fun r : Bool => if r then (15 / 100 : ℝ) else 85 / 100) (fun r => if r then 70 / 100 else 30 / 100) 5 S K f) :
    100 / 11 ≤ K := by
  have := cap_ge h le_rfl
  norm_num at this
  linarith

end AISafetyAtlas.Examples.Oversight.FineCap

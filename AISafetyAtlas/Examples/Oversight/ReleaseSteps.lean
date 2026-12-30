module

public import AISafetyAtlas.Oversight.ReleaseSteps

import Mathlib.Tactic

/-!
# A release to a million users

Every failure is reported (`q = 1`), and nothing is known about the failure rate (`P = 1`).

* `doubling` -- start with ten users and double: fewer than 13 failures are expected, for any number of stages.
* `one_percent_first` -- a first stage of 1 percent of a million users has a worst case of at least 10000 failures.
* `all_at_once` -- a release in one stage has a worst case of a million, by the floor for few stages.
* `ten_users_floor`, `ten_users` -- ten users and a system that fails half of the time: almost one failure is expected at least, and one user after the other reaches that.
-/

namespace AISafetyAtlas.Examples.Oversight.ReleaseSteps

open AISafetyAtlas.Oversight.ReleaseSteps Finset

/-- 10, 20, 40, … users. -/
@[expose] public def double : ℕ → ℕ
  | 0 => 0
  | t + 1 => 10 * 2 ^ t

private theorem double_mono : Monotone double := monotone_nat_of_le_succ fun t => by
  cases t with
  | zero => exact Nat.zero_le _
  | succ t => simp only [double, pow_succ]; omega

/-- **Doubling from ten users costs fewer than 13 failures**, for any failure rate and any number of stages. -/
public theorem doubling {p : ℝ} (p0 : 0 < p) (p1 : p ≤ 1) (T : ℕ) : cost 1 p double T < 13 := by
  have h := steady_growth (q := 1) (P := 1) one_pos le_rfl p0 p1 le_rfl rfl double_mono (a := 10) (g := 2) (by norm_num) (by norm_num [double]) (fun t ht => by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
    simp only [double, pow_succ]; push_cast; linarith) T
  have l : 1 / Real.log 2 ≤ 3 / 2 := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    have := Real.log_two_gt_d9; linarith
  have e : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by have := Real.add_one_le_exp 1; linarith)
  linarith

/-- **1 percent of a million users first:** at least 10000 failures in the worst case. -/
public theorem one_percent_first {S : ℕ → ℕ} {m : ℕ} {V : ℝ} (start : S 0 = 0) (mono : Monotone S) (first : S 1 = 10000) (worst : ∀ p, 0 < p → p ≤ 1 → cost 1 p S (m + 1) ≤ V) : 10000 ≤ V := by
  have := fixed_shares (q := 1) (P := 1) (N := 1000000) (c := 1 / 100) le_rfl one_pos le_rfl start mono (by rw [first]; norm_num) worst
  norm_num at this; exact this

/-- One stage for all: the floor for few stages gives a million. -/
public theorem all_at_once {S : ℕ → ℕ} {V : ℝ} (start : S 0 = 0) (mono : Monotone S) (all : S 1 = 1000000) (worst : ∀ p, 0 < p → p ≤ 1 → cost 1 p S 1 ≤ V) : 1000000 ≤ V := by
  have h := few_stages (q := 1) (P := 1) (m := 0) one_pos le_rfl one_pos le_rfl start mono all worst
  rw [pow_zero, mul_one] at h
  norm_num at h
  linarith

/-- With any number of stages a system that fails half of the time costs at least `1 - 2⁻¹⁰` failures over ten users. -/
public theorem ten_users_floor {S : ℕ → ℕ} {m : ℕ} (start : S 0 = 0) (mono : Monotone S) (all : S (m + 1) = 10) : 1 - (1 / 2 : ℝ) ^ 10 ≤ cost 1 (1 / 2) S (m + 1) := by
  have := any_stages (q := 1) (p := 1 / 2) one_pos le_rfl (by norm_num) (by norm_num) start mono all
  norm_num at this ⊢; exact this

/-- One user after the other reaches it. -/
public theorem ten_users : cost 1 (1 / 2) (fun t => t) 10 = 1 - (1 / 2 : ℝ) ^ 10 := by
  have := AISafetyAtlas.Oversight.ReleaseSteps.one_by_one (q := 1) (p := 1 / 2) 10
  norm_num at this ⊢; exact this

/-- **A simple plan next to any plan.** -/
public theorem simple_next_to {S : ℕ → ℕ} {V : ℝ} (start : S 0 = 0) (mono : Monotone S) (all : S 4 = 1000000) (worst : ∀ p, 0 < p → p ≤ 1 → cost 1 p S 4 ≤ V) :
    ∃ k g : ℕ, simple 1000000 k g 4 = 1000000 ∧ ∀ p, 0 < p → p ≤ 1 → cost 1 p (simple 1000000 k g) 4 ≤ 6 * V + 4 := by
  have := simple_near_best (q := 1) (P := 1) (m := 3) one_pos le_rfl one_pos le_rfl start mono all worst
  simpa using this

end AISafetyAtlas.Examples.Oversight.ReleaseSteps

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Do checks of random outputs tell how good the best of `N` is?

An AI writes `N` answers, and the one with the highest score is used. The score can be hacked, so that outputs with a top score may be bad. To find out how good the chosen answer is on
average, people check `n` random outputs, and see the score and the quality of each. Is this enough?

* `winner_eq` -- the quality of the winner, if a share `q` of the outputs has a top score.
* `two_worlds` -- **two worlds that differ only in the outputs with a top score.** Each estimate from `n` random checks is wrong by at least half of the difference between the two
  winners in one world or the other, with chances that add up to at least `(1 - q) ^ n`.
* `random_checks`, `random_checks_log` -- **so random checks cannot do it unless there are about as many as `N`.** With a top share of `1 / N` the winners in the two worlds differ by at
  least `1 - 1/e`, or 63 points. An estimate that is off by half of this with a chance of at most `δ` in both worlds needs `n ≥ (1 - 2 δ) N` checks, and also
  `n ≥ (N - 1) log (1 / (2 δ))`, which is more for small `δ`: `2.3 N` for 5 percent.
* `average_differs` -- before the choice the two worlds hardly differ: the quality of a random output differs by `1 / N`.

So the more answers the best one is picked from, the less a check of ordinary outputs says about it, in the worst case. Check winners instead: the average of `n` checked winners has a
standard error of at most `1 / (2 √n)`, whatever `N` is. That is a textbook fact and is not proved here.

## Scope

* `q = 1 / N` is the worst case: the hack sits exactly in the scores that decide for this `N`. If hacked outputs are a fixed share, a number of random checks that depends on the share, and not on `N`, sees them: some dozens for a share of 5 percent.
* To check a winner costs one human check, but `N` outputs have to be made for it.
* The method may use the scores of the checked outputs and may know the law of all scores. It may not choose which outputs to check. Checks aimed at high scores are not covered, and are
  a good idea for the same reason.
* The two worlds are extreme: top outputs are all good or all bad. If it is known that quality changes slowly with the score, fewer checks can be enough.
* The quality is good or bad, and the outputs are independent.

## Provenance

The comparison of two laws is the method of L. Le Cam. That the best of `N` by a wrong score can get worse with `N` is well known. A short search found no statement on how many
random checks show it; no novelty is claimed.
-/

namespace AISafetyAtlas.Goodhart.RandomChecks

open Finset

/-- The chance of one random output `(top score?, good?)`: the share `q` has a top score, top outputs are good with the chance `t`, the others with `h`. -/
@[expose] public def draw (q h t : ℝ) (x : Bool × Bool) : ℝ :=
  (if x.1 then q else 1 - q) * if x.2 then (if x.1 then t else h) else 1 - if x.1 then t else h

/-- The quality of the winner of `N` outputs: it has a top score if one of them has, and else it is one of the others. -/
@[expose] public noncomputable def winner (N : ℕ) (q h t : ℝ) : ℝ := ∑ s : Fin N → Bool, (∏ i, if s i then q else 1 - q) * if ∃ i, s i = true then t else h

/-- The chance that the estimate `T` from `n` random checks is off by `e` or more, if the true value is `v`. -/
@[expose] public noncomputable def off (n : ℕ) (q h t : ℝ) (T : (Fin n → Bool × Bool) → ℝ) (v e : ℝ) : ℝ :=
  ∑ data, if e ≤ |T data - v| then ∏ i, draw q h t (data i) else 0

/-- The quality of the winner. -/
public theorem winner_eq (N : ℕ) (q h t : ℝ) : winner N q h t = t + (h - t) * (1 - q) ^ N := by
  have term : ∀ s : Fin N → Bool, (∏ i, if s i then q else 1 - q) * (if ∃ i, s i = true then t else h) =
      t * (∏ i, if s i then q else 1 - q) + (h - t) * ∏ i, if s i then 0 else 1 - q := fun s => by
    split_ifs with e
    · obtain ⟨i, hi⟩ := e
      rw [prod_eq_zero (f := fun i => if s i then (0 : ℝ) else 1 - q) (mem_univ i) (if_pos hi)]; ring
    · have a : ∀ i, s i = false := fun i => by
        by_contra hh
        exact e ⟨i, by simpa using hh⟩
      simp only [a, Bool.false_eq_true, if_false]; ring
  rw [winner, sum_congr rfl fun s _ => term s, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← Fintype.sum_pow (fun b : Bool => if b then q else 1 - q) N, ← Fintype.sum_pow (fun b : Bool => if b then (0 : ℝ) else 1 - q) N]
  simp

/-- The quality of a random output in the two worlds differs by the share of top outputs only. -/
public theorem average_differs (q h : ℝ) : ∑ x, (if x.2 then draw q h 1 x else 0) - ∑ x, (if x.2 then draw q h 0 x else 0) = q := by
  simp [Fintype.sum_prod_type, draw]

/-- **Two worlds that random checks can hardly tell apart.** -/
public theorem two_worlds {q h : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) (N n : ℕ) (T : (Fin n → Bool × Bool) → ℝ) :
    winner N q h 1 - winner N q h 0 = 1 - (1 - q) ^ N ∧
      (1 - q) ^ n ≤ off n q h 1 T (winner N q h 1) ((1 - (1 - q) ^ N) / 2) + off n q h 0 T (winner N q h 0) ((1 - (1 - q) ^ N) / 2) := by
  have gap : winner N q h 1 - winner N q h 0 = 1 - (1 - q) ^ N := by rw [winner_eq, winner_eq]; ring
  refine ⟨gap, ?_⟩
  have pos : ∀ t, 0 ≤ t → t ≤ 1 → ∀ x, 0 ≤ draw q h t x := fun t t0 t1 x => by
    rw [draw]
    refine mul_nonneg ?_ ?_ <;> split_ifs <;> linarith
  -- the part of the law without any top output, which both worlds share
  let g : Bool × Bool → ℝ := fun x => if x.1 then 0 else draw q h 0 x
  have total : (1 - q) ^ n = ∑ data : Fin n → Bool × Bool, ∏ i, g (data i) := by
    rw [← Fintype.sum_pow g n]
    congr 1
    simp [g, Fintype.sum_prod_type, draw]; ring
  rw [total, off, off, ← sum_add_distrib]
  refine sum_le_sum fun data _ => ?_
  have n1 : 0 ≤ ∏ i, draw q h 1 (data i) := prod_nonneg fun i _ => pos 1 zero_le_one le_rfl _
  have n0 : 0 ≤ ∏ i, draw q h 0 (data i) := prod_nonneg fun i _ => pos 0 le_rfl zero_le_one _
  by_cases top : ∃ i, (data i).1 = true
  · obtain ⟨i, hi⟩ := top
    rw [prod_eq_zero (f := fun i => g (data i)) (mem_univ i) (by simp only [g, hi, if_true])]
    split_ifs <;> linarith
  · have a : ∀ i, (data i).1 = false := fun i => by
      by_contra hh
      exact top ⟨i, by simpa using hh⟩
    have e1 : ∏ i, g (data i) = ∏ i, draw q h 1 (data i) := prod_congr rfl fun i _ => by simp only [g, draw, a i, Bool.false_eq_true, if_false]
    have e0 : ∏ i, g (data i) = ∏ i, draw q h 0 (data i) := prod_congr rfl fun i _ => by simp only [g, a i, Bool.false_eq_true, if_false]
    rw [← e1, ← e0]
    rw [← e0] at n0
    split_ifs with c1 c2 c2
    · linarith
    · linarith
    · linarith
    · exfalso
      have b1 := (abs_lt.1 (not_le.1 c1)).1
      have b2 := (abs_lt.1 (not_le.1 c2)).2
      linarith

private theorem off_anti {n : ℕ} {q h t : ℝ} (pos : ∀ x, 0 ≤ draw q h t x) (T : (Fin n → Bool × Bool) → ℝ) (v : ℝ) {e e' : ℝ} (le : e ≤ e') :
    off n q h t T v e' ≤ off n q h t T v e := by
  refine sum_le_sum fun data _ => ?_
  have p : 0 ≤ ∏ i, draw q h t (data i) := prod_nonneg fun i _ => pos _
  split_ifs with a b b
  · exact le_rfl
  · exact absurd (le.trans a) b
  · exact p
  · exact le_rfl

/-- **Random checks have to be about as many as the outputs that the best one is picked from.** -/
public theorem random_checks {N : ℕ} (hN : 0 < N) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (n : ℕ) (T : (Fin n → Bool × Bool) → ℝ) {δ : ℝ}
    (good : off n (1 / N) h 1 T (winner N (1 / N) h 1) ((1 - Real.exp (-1)) / 2) ≤ δ)
    (bad : off n (1 / N) h 0 T (winner N (1 / N) h 0) ((1 - Real.exp (-1)) / 2) ≤ δ) :
    1 - Real.exp (-1) ≤ winner N (1 / N) h 1 - winner N (1 / N) h 0 ∧ (1 - 2 * δ) * N ≤ n := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have q0 : 0 ≤ 1 / (N : ℝ) := by positivity
  have q1 : 1 / (N : ℝ) ≤ 1 := (div_le_one N0).2 N1
  have small : (1 - 1 / (N : ℝ)) ^ N ≤ Real.exp (-1) := by
    calc _ ≤ Real.exp (-(1 / N)) ^ N := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) N
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  obtain ⟨gap, sum⟩ := two_worlds q0 q1 h0 h1 N n T
  have pos : ∀ t, 0 ≤ t → t ≤ 1 → ∀ x, 0 ≤ draw (1 / N) h t x := fun t t0 t1 x => by
    rw [draw]
    refine mul_nonneg ?_ ?_ <;> split_ifs <;> linarith
  have half : (1 - Real.exp (-1)) / 2 ≤ (1 - (1 - 1 / (N : ℝ)) ^ N) / 2 := by linarith
  refine ⟨by rw [gap]; linarith, ?_⟩
  have g := (off_anti (pos 1 zero_le_one le_rfl) T (winner N (1 / N) h 1) half).trans good
  have b := (off_anti (pos 0 le_rfl zero_le_one) T (winner N (1 / N) h 0) half).trans bad
  have ber := one_add_mul_le_pow (a := -(1 / (N : ℝ))) (by linarith) n
  rw [← sub_eq_add_neg] at ber
  have key : 1 - 2 * δ ≤ n * (1 / N) := by linarith
  calc (1 - 2 * δ) * N ≤ n * (1 / N) * N := mul_le_mul_of_nonneg_right key N0.le
    _ = n := by field_simp

/-- **The same with the logarithm,** which is a better bound for a small `δ`. -/
public theorem random_checks_log {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (n : ℕ) (T : (Fin n → Bool × Bool) → ℝ) {δ : ℝ}
    (good : off n (1 / N) h 1 T (winner N (1 / N) h 1) ((1 - Real.exp (-1)) / 2) ≤ δ)
    (bad : off n (1 / N) h 0 T (winner N (1 / N) h 0) ((1 - Real.exp (-1)) / 2) ≤ δ) : (N - 1) * Real.log (1 / (2 * δ)) ≤ n := by
  have N2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have N0 : (0 : ℝ) < N := by linarith
  have q0 : 0 ≤ 1 / (N : ℝ) := by positivity
  have q1 : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) N2
  have small : (1 - 1 / (N : ℝ)) ^ N ≤ Real.exp (-1) := by
    calc _ ≤ Real.exp (-(1 / N)) ^ N := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) N
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  obtain ⟨-, sum⟩ := two_worlds q0 (by linarith) h0 h1 N n T
  have pos : ∀ t, 0 ≤ t → t ≤ 1 → ∀ x, 0 ≤ draw (1 / N) h t x := fun t t0 t1 x => by
    rw [draw]
    refine mul_nonneg ?_ ?_ <;> split_ifs <;> linarith
  have half : (1 - Real.exp (-1)) / 2 ≤ (1 - (1 - 1 / (N : ℝ)) ^ N) / 2 := by linarith
  have g := (off_anti (pos 1 zero_le_one le_rfl) T (winner N (1 / N) h 1) half).trans good
  have b := (off_anti (pos 0 le_rfl zero_le_one) T (winner N (1 / N) h 0) half).trans bad
  have p : 0 < 1 - 1 / (N : ℝ) := by linarith
  have l := Real.log_le_log (pow_pos p n) (show (1 - 1 / (N : ℝ)) ^ n ≤ 2 * δ by linarith)
  rw [Real.log_pow] at l
  have m := Real.one_sub_inv_le_log_of_pos p
  have M : (0 : ℝ) < N - 1 := by linarith
  have e : 1 - (1 - 1 / (N : ℝ))⁻¹ = -(1 / (N - 1)) := by
    have : (1 - 1 / (N : ℝ)) = (N - 1) / N := by field_simp
    rw [this, inv_div]; field_simp; ring
  rw [e] at m
  have k : -(n * (1 / ((N : ℝ) - 1))) ≤ Real.log (2 * δ) := by nlinarith [mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) n)]
  have k2 := mul_le_mul_of_nonneg_left k M.le
  have k3 : ((N : ℝ) - 1) * -(n * (1 / ((N : ℝ) - 1))) = -n := by field_simp
  rw [one_div, Real.log_inv]
  linarith

end AISafetyAtlas.Goodhart.RandomChecks

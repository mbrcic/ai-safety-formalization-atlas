module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Real.Basic

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-!
# Can a study with few tasks per worker find harm that the average hides?

An AI tool helps some workers and hurts others. A study gives each worker `u` tasks without the tool and `n` tasks with it. The question is not the average effect, but the
gross loss: how much do the workers lose who do worse with the tool?

* `same_records` -- **for each number of tasks with the tool there are two populations of workers with exactly the same records.** All are right in half of the tasks without
  the tool, and in both populations also in half of them with the tool on average (`same_average`).
* `loss_gap` -- but their gross losses differ, for each `m`, by `C(2m - 2, m - 1) / (2m 2^(2m-1))`, if there are fewer than `2m` tasks with the tool.
* `no_study` -- **so more workers do not help.** Each way to decide from the records of `W` workers says the same thing for both populations, equally often.
* `five_tasks` -- with 5 tasks per worker, or fewer, a gross loss of 9.4 percent cannot be told from one of 6.3 percent.

So a study that asks who is harmed needs enough tasks per worker first, and then enough workers. That the average is unchanged is compatible with both populations.

## Scope

* The gap shrinks as the tasks per worker grow: 6.3 points for 3 tasks, 3.1 for 5, 2.0 for 7, 1.4 for 9. These are not the largest gaps that can be hidden.
* The populations are extreme: with `m = 3` some workers are always wrong with the tool. If the skills are known to be spread smoothly, less can be hidden.
* Each worker has a fixed chance to be right in each of the two modes, and the tasks are independent. The workers are drawn independently.
* With more tasks the records differ, but it can take very many workers to see it. No such number is proved.

## Provenance

The proof is a finite difference: the alternating binomial sum of a polynomial of low degree is 0. That mixtures of binomial laws are only known up to some moments is a
known fact; see K. Tian, W. Kong and G. Valiant, *Learning populations of parameters*, NeurIPS 2017, section 1 and Proposition 1. No novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.FewTasks

open Finset

/-- The chance of `x` right answers in `n` tasks, if each is right with the chance `q`. -/
@[expose] public def count (n : ℕ) (q : ℝ) (x : ℕ) : ℝ := n.choose x * q ^ x * (1 - q) ^ (n - x)

/-- How often a worker of level `k` is right with the tool. Without the tool each worker is right with the chance 1/2. -/
@[expose] public noncomputable def skill (m k : ℕ) : ℝ := k / (2 * m)

/-- The population with the even levels among `0, …, 2m`. -/
@[expose] public noncomputable def evenSkills (m k : ℕ) : ℝ := if Even k then (2 * m).choose k / 2 ^ (2 * m - 1) else 0

/-- The population with the odd levels among `0, …, 2m`. -/
@[expose] public noncomputable def oddSkills (m k : ℕ) : ℝ := if Even k then 0 else (2 * m).choose k / 2 ^ (2 * m - 1)

/-- The chance that a worker from the population `w` has `x` right answers in `u` tasks without the tool and `y` in `n` tasks with it. -/
@[expose] public noncomputable def record (m : ℕ) (w : ℕ → ℝ) (u n x y : ℕ) : ℝ := ∑ k ∈ range (2 * m + 1), w k * (count u (1 / 2) x * count n (skill m k) y)

/-- The gross loss: what the workers lose on average who are worse with the tool, the others counted as 0. -/
@[expose] public noncomputable def loss (m : ℕ) (w : ℕ → ℝ) : ℝ := ∑ k ∈ range (2 * m + 1), w k * max 0 (1 / 2 - skill m k)

private theorem evens_sub_odds (m k : ℕ) : evenSkills m k - oddSkills m k = (-1) ^ k * (2 * m).choose k / 2 ^ (2 * m - 1) := by
  rw [evenSkills, oddSkills]
  split_ifs with h
  · rw [h.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; ring

/-- Both populations give the same mean to each polynomial of the level whose degree is below `2m`. -/
private theorem balance {m : ℕ} {P : Polynomial ℝ} (hP : P.natDegree < 2 * m) :
    ∑ k ∈ range (2 * m + 1), evenSkills m k * P.eval (k : ℝ) = ∑ k ∈ range (2 * m + 1), oddSkills m k * P.eval (k : ℝ) := by
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP) 0
  rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at h
  rw [← sub_eq_zero, ← sum_sub_distrib]
  calc _ = ∑ k ∈ range (2 * m + 1), ((-1 : ℤ) ^ (2 * m - k) * ((2 * m).choose k : ℤ)) • P.eval (0 + k • (1 : ℝ)) / 2 ^ (2 * m - 1) := sum_congr rfl fun k hk => by
        have hk' : k ≤ 2 * m := by have := mem_range.1 hk; omega
        have e : (-1 : ℝ) ^ (2 * m - k) = (-1) ^ k := by
          rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := k)]; congr 1; omega
        rw [← sub_mul, evens_sub_odds, zsmul_eq_mul, zero_add, nsmul_one]
        push_cast
        rw [e]; ring
    _ = 0 := by rw [← sum_div, h, zero_div]

/-- Both are populations. -/
public theorem populations {m : ℕ} (hm : 0 < m) : (∀ k, 0 ≤ evenSkills m k ∧ 0 ≤ oddSkills m k) ∧ ∑ k ∈ range (2 * m + 1), evenSkills m k = 1 ∧
    ∑ k ∈ range (2 * m + 1), oddSkills m k = 1 := by
  have eq := balance (m := m) (P := 1) (by rw [Polynomial.natDegree_one]; omega)
  simp only [Polynomial.eval_one, mul_one] at eq
  have two : ∑ k ∈ range (2 * m + 1), evenSkills m k + ∑ k ∈ range (2 * m + 1), oddSkills m k = 2 := by
    rw [← sum_add_distrib]
    calc _ = ∑ k ∈ range (2 * m + 1), ((2 * m).choose k : ℝ) / 2 ^ (2 * m - 1) := sum_congr rfl fun k _ => by
          rw [evenSkills, oddSkills]; split_ifs <;> ring
      _ = 2 ^ (2 * m) / 2 ^ (2 * m - 1) := by rw [← sum_div]; congr 1; exact_mod_cast Nat.sum_range_choose (2 * m)
      _ = 2 := by
          rw [div_eq_iff (by positivity), ← pow_succ']; congr 1; omega
  refine ⟨fun k => ?_, by linarith, by linarith⟩
  rw [evenSkills, oddSkills]
  split_ifs <;> constructor <;> positivity

/-- A population that is the same when each level `k` is replaced by `2m - k` has the average 1/2. -/
private theorem average_half {m : ℕ} (hm : 0 < m) {w : ℕ → ℝ} (sym : ∀ k ≤ 2 * m, w (2 * m - k) = w k) (one : ∑ k ∈ range (2 * m + 1), w k = 1) :
    ∑ k ∈ range (2 * m + 1), w k * skill m k = 1 / 2 := by
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have r := sum_range_reflect (fun k => w k * skill m k) (2 * m + 1)
  have s : ∑ k ∈ range (2 * m + 1), w (2 * m + 1 - 1 - k) * skill m (2 * m + 1 - 1 - k) = ∑ k ∈ range (2 * m + 1), (w k - w k * skill m k) :=
    sum_congr rfl fun k hk => by
      have hk' : k ≤ 2 * m := by have := mem_range.1 hk; omega
      rw [Nat.add_sub_cancel, sym k hk', skill, skill, Nat.cast_sub hk']
      push_cast; field_simp
  rw [s, sum_sub_distrib, one] at r
  linarith

/-- In both populations the tool changes nothing on average. -/
public theorem same_average {m : ℕ} (hm : 0 < m) : ∑ k ∈ range (2 * m + 1), evenSkills m k * skill m k = 1 / 2 ∧
    ∑ k ∈ range (2 * m + 1), oddSkills m k * skill m k = 1 / 2 := by
  have par : ∀ k ≤ 2 * m, (Even (2 * m - k) ↔ Even k) := fun k hk => by rw [Nat.even_iff, Nat.even_iff]; omega
  refine ⟨average_half hm (fun k hk => ?_) (populations hm).2.1, average_half hm (fun k hk => ?_) (populations hm).2.2⟩
  · simp only [evenSkills, par k hk, Nat.choose_symm hk]
  · simp only [oddSkills, par k hk, Nat.choose_symm hk]

/-- **The same records.** With fewer than `2m` tasks with the tool, and any number without it. -/
public theorem same_records {m n : ℕ} (few : n < 2 * m) (u x y : ℕ) : record m (evenSkills m) u n x y = record m (oddSkills m) u n x y := by
  rcases lt_or_ge n y with h | h
  · simp only [record, count, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul, mul_zero]
  let L : Polynomial ℝ := Polynomial.C (1 / (2 * (m : ℝ))) * Polynomial.X
  let P : Polynomial ℝ := Polynomial.C (count u (1 / 2) x * n.choose y) * (L ^ y * (1 - L) ^ (n - y))
  have dL : L.natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have dL' : (1 - L).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (by rw [Polynomial.natDegree_one]; exact max_le (by omega) dL)
  have dP : P.natDegree < 2 * m := by
    refine lt_of_le_of_lt ?_ few
    calc P.natDegree ≤ (L ^ y * (1 - L) ^ (n - y)).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ y * 1 + (n - y) * 1 := (Polynomial.natDegree_mul_le).trans (add_le_add (Polynomial.natDegree_pow_le_of_le y dL) (Polynomial.natDegree_pow_le_of_le _ dL'))
      _ = n := by omega
  have ev : ∀ k : ℕ, P.eval (k : ℝ) = count u (1 / 2) x * count n (skill m k) y := fun k => by
    simp only [P, L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, count, skill]
    rw [one_div_mul_eq_div]; ring
  have b := balance dP
  simp only [ev] at b
  exact b

/-- The chance that a decision rule `φ` says "harm" after the records of `W` workers from the population `w`. The rule may use chance. -/
@[expose] public noncomputable def verdict (m : ℕ) (w : ℕ → ℝ) (u n W : ℕ) (φ : (Fin W → Fin (u + 1) × Fin (n + 1)) → ℝ) : ℝ :=
  ∑ data, (∏ i, record m w u n (data i).1 (data i).2) * φ data

/-- **More workers do not help.** -/
public theorem no_study {m n : ℕ} (few : n < 2 * m) (u W : ℕ) (φ : (Fin W → Fin (u + 1) × Fin (n + 1)) → ℝ) :
    verdict m (evenSkills m) u n W φ = verdict m (oddSkills m) u n W φ := by
  simp only [verdict, same_records few]

private theorem next_choose (N k : ℕ) : (N.choose (k + 1) : ℝ) * (k + 1) = N.choose k * (N - k) := by
  rcases le_or_gt k N with h | h
  · rw [← Nat.cast_sub h]; exact_mod_cast Nat.choose_succ_right_eq N k
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp

private theorem partial_sum (n j : ℕ) : ∑ k ∈ range (j + 2), (-1 : ℝ) ^ k * (2 * n + 2).choose k * (n + 1 - k) =
    (-1) ^ (j + 1) * (n + 1) * ((2 * n).choose (j + 1) - (2 * n).choose j) := by
  induction j with
  | zero => simp [sum_range_succ]; ring
  | succ j ih =>
    rw [sum_range_succ, ih]
    have a := next_choose (2 * n) (j + 1)
    have b := next_choose (2 * n) j
    have c : ((2 * n + 2).choose (j + 2) : ℝ) = (2 * n).choose j + 2 * (2 * n).choose (j + 1) + (2 * n).choose (j + 2) := by
      rw [Nat.choose_succ_succ' (2 * n + 1) (j + 1), Nat.choose_succ_succ' (2 * n) j, Nat.choose_succ_succ' (2 * n) (j + 1)]
      push_cast; ring
    rw [c]
    push_cast at a b ⊢
    rw [show j + 1 + 1 = j + 2 from rfl] at *
    linear_combination (-1 : ℝ) ^ j * (-a - b)

private theorem half_sum (n : ℕ) : ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (2 * n + 2).choose k * (n + 1 - k) = (-1) ^ n * (2 * n).choose n := by
  cases n with
  | zero => simp
  | succ i =>
    rw [partial_sum]
    have a := next_choose (2 * (i + 1)) i
    push_cast at a ⊢
    linear_combination (-1 : ℝ) ^ (i + 1) * a

/-- **The two losses are different.** Which one is larger depends on whether `m` is odd. -/
public theorem loss_gap {m : ℕ} (hm : 0 < m) :
    loss m (evenSkills m) - loss m (oddSkills m) = (-1) ^ (m - 1) * ((2 * m - 2).choose (m - 1) / (2 * m * 2 ^ (2 * m - 1))) ∧
      loss m (evenSkills m) ≠ loss m (oddSkills m) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have main : loss m (evenSkills m) - loss m (oddSkills m) = (-1) ^ (m - 1) * ((2 * m - 2).choose (m - 1) / (2 * m * 2 ^ (2 * m - 1))) := by
    rw [loss, loss, ← sum_sub_distrib]
    calc _ = ∑ k ∈ range m, (evenSkills m k * max 0 (1 / 2 - skill m k) - oddSkills m k * max 0 (1 / 2 - skill m k)) := by
          refine (sum_subset (range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
          have : (m : ℝ) ≤ k := by exact_mod_cast not_lt.1 fun h => hk (mem_range.2 h)
          rw [max_eq_left, mul_zero, mul_zero, sub_zero]
          rw [skill, sub_nonpos, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      _ = ∑ k ∈ range m, (-1 : ℝ) ^ k * (2 * m).choose k * (m - k) / (2 * m * 2 ^ (2 * m - 1)) := sum_congr rfl fun k hk => by
          have : (k : ℝ) ≤ m := by exact_mod_cast (mem_range.1 hk).le
          rw [← sub_mul, evens_sub_odds, max_eq_right]
          · rw [skill]; field_simp
          · rw [skill, sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      _ = _ := by
          obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
          have h := half_sum n
          rw [← sum_div, show 2 * (n + 1) - 2 = 2 * n by omega, Nat.add_sub_cancel, ← mul_div_assoc]
          congr 1
          rw [← h]; push_cast; rfl
  refine ⟨main, fun e => ?_⟩
  rw [e, sub_self] at main
  have : (0 : ℝ) < (2 * m - 2).choose (m - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  exact absurd main.symm (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity))

/-- Five tasks per worker, or fewer: losses of 3/32 and 1/16 cannot be told apart, whatever the number of workers. -/
public theorem five_tasks : loss 3 (evenSkills 3) = 3 / 32 ∧ loss 3 (oddSkills 3) = 1 / 16 ∧ ∀ n ≤ 5, ∀ (u W : ℕ) (φ : (Fin W → Fin (u + 1) × Fin (n + 1)) → ℝ),
    verdict 3 (evenSkills 3) u n W φ = verdict 3 (oddSkills 3) u n W φ := by
  have c2 : Nat.choose 6 2 = 15 := by decide
  refine ⟨?_, ?_, fun n hn u W φ => no_study (by omega) u W φ⟩
  · norm_num [loss, sum_range_succ, evenSkills, skill, Nat.even_iff, c2]
  · norm_num [loss, sum_range_succ, oddSkills, skill, Nat.even_iff, c2]

end AISafetyAtlas.Knowledge.FewTasks

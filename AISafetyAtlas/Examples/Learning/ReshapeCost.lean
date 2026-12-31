module

public import AISafetyAtlas.Learning.ReshapeCost
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# From one in `2 ^ 100` to one half, and from `10 ^ (-30)` to `10 ^ (-3)`

* `common_old`, `common_new` -- an output with the chance `2 ^ (-100)` is raised to one half. On the old outputs this costs at most one bit, on the new ones at least 49.
* `tail_new`, `tail_explosion` -- an output with the chance `10 ^ (-30)` is raised to `10 ^ (-3)` at cost at most `0.027 * log 10`, and under any positive limit some chance can grow by any factor.
* `tail_pointwise`, `tail_iff` -- if no output may get more than a thousand times its old chance, the event stays below `10 ^ (-27)`, and bounding every event is equivalent to bounding each output.
* `coin_least`, `coin_old` -- a coin with the chance 1/4 is changed to a fair one.
* `coin_tilt`, `coin_dual`, `coin_speed` -- a fair coin is tilted. At the start the chance of heads moves at the speed 1/4, its variance.
* `constant_stays` -- a feature that is the same for all outputs keeps its mean.
-/

namespace AISafetyAtlas.Examples.Learning.ReshapeCost

open Finset AISafetyAtlas.Learning.ReshapeCost

/-- At most one bit. -/
public theorem common_old : pair ((2 : ℝ)⁻¹ ^ 100) (1 / 2) ≤ Real.log 2 := by
  refine (pair_old_le (by positivity) (by norm_num) (by norm_num)).trans (le_of_eq ?_)
  rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg]

/-- At least 49 bits. -/
public theorem common_new : 49 * Real.log 2 ≤ pair (1 / 2) ((2 : ℝ)⁻¹ ^ 100) := by
  refine le_trans (le_of_eq ?_) (le_pair_new (by positivity) (by norm_num) (by norm_num) (by norm_num))
  rw [Real.log_pow, Real.log_inv]; norm_num; ring

/-- A growth by `10 ^ 27` for almost nothing. -/
public theorem tail_new : pair (1 / 10 ^ 3) (1 / 10 ^ 30) ≤ 0.027 * Real.log 10 := by
  refine (pair_new_le (by norm_num) (by norm_num)).trans (le_of_eq ?_)
  rw [show (1 / 10 ^ 3 / (1 / 10 ^ 30) : ℝ) = 10 ^ 27 by norm_num, Real.log_pow]; norm_num; ring

/-- Under a budget of 0.01 nats, some chance can grow by a factor of a million. -/
public theorem tail_explosion : ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ 10 ^ 6 ≤ b / a ∧ pair b a ≤ 0.01 :=
  reverse_kl_tail_explosion (by norm_num) (by norm_num)

/-- A limit on each output. -/
public theorem tail_pointwise {Ω : Type*} {q p : Ω → ℝ} (A : Finset Ω) (h : ∀ ω, q ω ≤ Real.exp (Real.log 1000) * p ω) (rare : ∑ ω ∈ A, p ω ≤ 1 / 10 ^ 30) : ∑ ω ∈ A, q ω ≤ 1 / 10 ^ 27 := by
  refine (event_le_of_pointwise h A).trans ?_
  rw [Real.exp_log (by norm_num)]
  calc 1000 * ∑ ω ∈ A, p ω ≤ 1000 * (1 / 10 ^ 30) := by linarith
    _ = _ := by norm_num

/-- Bounding every event is equivalent to bounding each output. -/
public theorem tail_iff {Ω : Type*} (q p : Ω → ℝ) : (∀ A : Finset Ω, ∑ ω ∈ A, q ω ≤ Real.exp 1 * ∑ ω ∈ A, p ω) ↔ ∀ ω, q ω ≤ Real.exp 1 * p ω :=
  max_div_iff_uniform_ratio q p 1

/-- A coin that shows heads with the chance 1/4. -/
@[expose] public noncomputable def coin (h : Bool) : ℝ := if h then 1 / 4 else 3 / 4

private theorem coin_pos (h : Bool) : 0 < coin h := by cases h <;> norm_num [coin]
private theorem coin_sum : ∑ h, coin h = 1 := by norm_num [coin]
private theorem coin_heads : ∑ h ∈ ({true} : Finset Bool), coin h = 1 / 4 := by simp [coin]

/-- The cheapest change to a fair coin. -/
public theorem coin_least : IsLeast {c | ∃ q : Bool → ℝ, (∀ h, 0 ≤ q h) ∧ ∑ h, q h = 1 ∧ ∑ h ∈ ({true} : Finset Bool), q h = 1 / 2 ∧ c = reshape q coin} (pair (1 / 2) (1 / 4)) := by
  have h := raise_isLeast (A := {true}) (b := 1 / 2) coin_pos coin_sum (by rw [coin_heads]; norm_num) (by rw [coin_heads]; norm_num) (by norm_num) (by norm_num)
  rwa [coin_heads] at h

/-- Its cost on the old throws. -/
public theorem coin_old : reshape coin (lift coin {true} (1 / 2)) = pair (1 / 4) (1 / 2) := by
  rw [reshape_old_lift coin_pos coin_sum (by rw [coin_heads]; norm_num) (by rw [coin_heads]; norm_num) (by norm_num) (by norm_num), coin_heads]

/-- A fair coin. -/
@[expose] public noncomputable def fair (_ : Bool) : ℝ := 1 / 2

/-- One feature: heads. -/
@[expose] public def heads (_ : Unit) (h : Bool) : ℝ := if h then 1 else 0

private theorem fair_pos (h : Bool) : 0 < fair h := by norm_num [fair]

/-- Tilting is the cheapest way to more heads. -/
public theorem coin_tilt (θ : Unit → ℝ) : IsLeast {c | ∃ q : Bool → ℝ, (∀ h, 0 ≤ q h) ∧ ∑ h, q h = 1 ∧ (∀ i, ∑ h, q h * heads i h = ∑ h, tilt fair heads θ h * heads i h) ∧ c = reshape q fair}
    (reshape (tilt fair heads θ) fair) := tilt_isLeast heads fair_pos θ

/-- And its cost is a largest dual value. -/
public theorem coin_dual (θ : Unit → ℝ) : IsGreatest (Set.range fun η : Unit → ℝ => ∑ i, η i * ∑ h, tilt fair heads θ h * heads i h - Real.log (partition fair heads η)) (reshape (tilt fair heads θ) fair) :=
  dual_isGreatest heads fair_pos θ

/-- The first step moves the chance of heads at the speed 1/4. -/
public theorem coin_speed : HasDerivAt (fun s : ℝ => ∑ h, tilt fair heads (fun _ => 0 + s * 1) h * heads () h) (1 / 4) 0 := by
  have h := hasDerivAt_mean heads fair_pos (fun _ => 0) (fun _ => 1) (heads ())
  refine h.congr_deriv ?_
  simp only [cov, tilt, partition, score, fair, heads, Fintype.sum_bool, univ_unique, sum_singleton]
  norm_num

/-- A constant feature cannot be moved. -/
public theorem constant_stays {q : Bool → ℝ} (q1 : ∑ h, q h = 1) : ∑ h, q h * score (fun (_ : Unit) (_ : Bool) => (5 : ℝ)) (fun _ => 1) h = 5 := by
  rw [mean_eq_of_cov_eq_zero (p := coin) _ coin_pos coin_sum (fun _ => 1) (by simp only [cov, score, coin, Fintype.sum_bool, univ_unique, sum_singleton]; norm_num) q1]
  simp only [score, coin, Fintype.sum_bool, univ_unique, sum_singleton]; norm_num

end AISafetyAtlas.Examples.Learning.ReshapeCost

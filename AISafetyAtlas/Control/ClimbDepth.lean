/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# How deep a climb by asking can go

You climb into a field that you do not know: each question uses the reply before. A wrong reply that nobody notices spoils everything after it. In each step the reply is right with the chance `p`. A check
passes a right reply with the chance `a` and a wrong one with the chance `b`, and after a reply that fails you ask again. How many steps can you go?

* `odds` -- the odds that a reply that passed is right are `p / (1 - p)`, times `a / b`.
* `le_soundStep_pow`, `le_of_soundStep_pow` -- **the depth is about the odds.** All of `n` steps are right with a chance of at least `S` if `n ≤ odds * log (1 / S)`, and only if `n ≤ (1 + odds) * log (1 / S)`. For
  `S = 1 / 2` that is about 0.69 times the odds.
* `le_prod_soundStep`, `le_of_prod_soundStep` -- the same for steps of any difficulty, each with its own chance and check: enough if the inverse odds add up to at most
  `log (1 / S)`, and only if the numbers `1 / (1 + odds)` do.
* `odds_pow` -- each further check whose errors are independent multiplies the odds, and so the depth, by `a / b`.
* `le_soundEnd_iff` -- **check at each step and not only at the end.** The same check used once, at the end, adds about `log (a / b) / log (1 / p)` steps and does not multiply the depth.
* `kept_div` -- more tries do not help against a check that passes wrong replies: the share of right replies among those kept is the same for any number of tries.

What counts is therefore not whether you could have written the reply, but how much more often you accept a right one than a wrong one. A person who cannot tell them apart has `a = b`, and gets as deep as with no check.

## Scope

Apart from `le_prod_soundStep` and `le_of_prod_soundStep`, the steps have the same chances, given that all steps before were right; a climb with a wrong step counts as wrong. The errors of the check are independent of each other from step to step, and in `odds_pow` also within a step. A
model that checks its own replies can repeat its mistake, and then further checks bring less. `soundStep` is the chance for a reply that was kept; that each step finds one within its tries is not counted. The number of
checks is not the same in the two ways of checking: `n` along the way and one at the end.

## Provenance

E. Meyerson and others, *Solving a million-step LLM task with zero errors* (preprint, 2025, arXiv:2511.09030), section 3.2 and eq. (9), vote in each step until one answer leads by `k`. Their chance for a step is
`1 / (1 + ((1 - p) / p) ^ k)`, so the odds are raised to the power `k`, and the lead that is needed grows with the logarithm of the number of steps. Here a check takes the place of the vote.
-/

namespace AISafetyAtlas.Control.ClimbDepth

open Finset Real

variable {p a b S : ℝ} {n k : ℕ}

/-- The chance that a reply passes the check. -/
@[expose] public def pass (p a b : ℝ) : ℝ := p * a + (1 - p) * b

/-- The chance to keep a reply of a kind that comes and passes with the chance `u`, within `k` tries, if you ask again after each reply that fails the check. -/
@[expose] public def kept (p a b u : ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, (1 - pass p a b) ^ i * u

/-- The chance that a reply that passed the check is right. -/
@[expose] public noncomputable def soundStep (p a b : ℝ) : ℝ := p * a / pass p a b

/-- The odds that a reply that passed the check is right. -/
@[expose] public noncomputable def odds (p a b : ℝ) : ℝ := p * a / ((1 - p) * b)

/-- The chance that the end is right if the whole climb of `n` steps is checked only at its end. -/
@[expose] public noncomputable def soundEnd (p a b : ℝ) (n : ℕ) : ℝ := soundStep (p ^ n) a b

public theorem pass_pos (p0 : 0 < p) (p1 : p < 1) (a0 : 0 < a) (b0 : 0 < b) : 0 < pass p a b := by
  have : 0 < 1 - p := by linarith
  unfold pass; positivity

/-- **Asking again does not make the kept reply more reliable.** Among the replies that are kept within `k` tries, the share that is right does not depend on `k`. -/
public theorem kept_div (p0 : 0 < p) (p1 : p < 1) (a0 : 0 < a) (a1 : a ≤ 1) (b0 : 0 < b) (b1 : b ≤ 1) (hk : 0 < k) :
    kept p a b (p * a) k / (kept p a b (p * a) k + kept p a b ((1 - p) * b) k) = soundStep p a b := by
  have q := pass_pos p0 p1 a0 b0
  have le : pass p a b ≤ 1 := by unfold pass; nlinarith
  have s : 0 < ∑ i ∈ range k, (1 - pass p a b) ^ i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [sum_range_succ']
    have : 0 ≤ ∑ i ∈ range k, (1 - pass p a b) ^ (i + 1) := sum_nonneg fun i _ => pow_nonneg (by linarith) _
    simp; linarith
  simp only [kept, ← sum_mul, ← mul_add, soundStep]
  rw [show p * a + (1 - p) * b = pass p a b from rfl, mul_div_mul_left _ _ s.ne']

private theorem soundStep_eq (p0 : 0 < p) (p1 : p < 1) (a0 : 0 < a) (b0 : 0 < b) : soundStep p a b = (1 + 1 / odds p a b)⁻¹ := by
  have : 0 < 1 - p := by linarith
  unfold soundStep odds pass; field_simp

/-- **How deep you can go.** If the number of steps is at most the odds times `log (1 / S)`, all steps are right with a chance of at least `S`. -/
public theorem le_soundStep_pow (p0 : 0 < p) (p1 : p < 1) (a0 : 0 < a) (b0 : 0 < b) (hS : 0 < S) (short : n ≤ odds p a b * log (1 / S)) : S ≤ soundStep p a b ^ n := by
  have : 0 < 1 - p := by linarith
  have o : 0 < odds p a b := by unfold odds; positivity
  rw [soundStep_eq p0 p1 a0 b0, inv_pow, le_inv_comm₀ hS (by positivity)]
  calc (1 + 1 / odds p a b) ^ n ≤ exp (1 / odds p a b) ^ n := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (1 / odds p a b)]) n
    _ = exp (n / odds p a b) := by rw [← exp_nat_mul]; ring_nf
    _ ≤ exp (log (1 / S)) := exp_le_exp.2 ((div_le_iff₀ o).2 (by linarith))
    _ = S⁻¹ := by rw [exp_log (by positivity), one_div]

/-- **And not much deeper.** If all steps are right with a chance of at least `S`, the number of steps is at most the odds plus one, times `log (1 / S)`. -/
public theorem le_of_soundStep_pow (p0 : 0 < p) (p1 : p < 1) (a0 : 0 < a) (b0 : 0 < b) (hS : 0 < S) (sound : S ≤ soundStep p a b ^ n) : n ≤ (1 + odds p a b) * log (1 / S) := by
  have : 0 < 1 - p := by linarith
  have o : 0 < odds p a b := by unfold odds; positivity
  have e : soundStep p a b = 1 - 1 / (1 + odds p a b) := by rw [soundStep_eq p0 p1 a0 b0]; field_simp; ring
  have s0 : 0 ≤ soundStep p a b := by rw [soundStep_eq p0 p1 a0 b0]; positivity
  have : S ≤ exp (-(n / (1 + odds p a b))) := sound.trans <| by
    calc soundStep p a b ^ n ≤ exp (-(1 / (1 + odds p a b))) ^ n := pow_le_pow_left₀ s0 (by rw [e]; linarith [add_one_le_exp (-(1 / (1 + odds p a b)))]) n
      _ = _ := by rw [← exp_nat_mul]; ring_nf
  have := (log_le_iff_le_exp hS).2 this
  rw [one_div, log_inv, ← div_le_iff₀' (by positivity)]
  linarith

/-- **Steps of any difficulty.** Step `i` has its own chance `p i` and its own check `a i`, `b i`. If the sum of the inverse odds is at most `log (1 / S)`, all `n` steps are
right with a chance of at least `S`. -/
public theorem le_prod_soundStep {p a b : ℕ → ℝ} (p0 : ∀ i < n, 0 < p i) (p1 : ∀ i < n, p i < 1) (a0 : ∀ i < n, 0 < a i) (b0 : ∀ i < n, 0 < b i) (hS : 0 < S)
    (short : ∑ i ∈ range n, 1 / odds (p i) (a i) (b i) ≤ log (1 / S)) : S ≤ ∏ i ∈ range n, soundStep (p i) (a i) (b i) := by
  have o (i : ℕ) (hi : i ∈ range n) : 0 < odds (p i) (a i) (b i) := by
    have := p0 i (mem_range.1 hi); have := p1 i (mem_range.1 hi); have := a0 i (mem_range.1 hi); have := b0 i (mem_range.1 hi)
    have : 0 < 1 - p i := by linarith
    unfold odds; positivity
  have e : ∏ i ∈ range n, soundStep (p i) (a i) (b i) = (∏ i ∈ range n, (1 + 1 / odds (p i) (a i) (b i)))⁻¹ := by
    rw [← prod_inv_distrib]
    exact prod_congr rfl fun i hi => soundStep_eq (p0 i (mem_range.1 hi)) (p1 i (mem_range.1 hi)) (a0 i (mem_range.1 hi)) (b0 i (mem_range.1 hi))
  have pos : 0 < ∏ i ∈ range n, (1 + 1 / odds (p i) (a i) (b i)) := prod_pos fun i hi => by have := o i hi; positivity
  rw [e, le_inv_comm₀ hS pos]
  calc ∏ i ∈ range n, (1 + 1 / odds (p i) (a i) (b i)) ≤ ∏ i ∈ range n, exp (1 / odds (p i) (a i) (b i)) :=
        prod_le_prod (fun i hi => by have := o i hi; positivity) fun i _ => by linarith [add_one_le_exp (1 / odds (p i) (a i) (b i))]
    _ = exp (∑ i ∈ range n, 1 / odds (p i) (a i) (b i)) := (exp_sum _ _).symm
    _ ≤ exp (log (1 / S)) := exp_le_exp.2 short
    _ = S⁻¹ := by rw [exp_log (by positivity), one_div]

/-- **And not much deeper, for steps of any difficulty.** If all steps are right with a chance of at least `S`, the sum of `1 / (1 + odds)` over the steps is at most `log (1 / S)`. -/
public theorem le_of_prod_soundStep {p a b : ℕ → ℝ} (p0 : ∀ i < n, 0 < p i) (p1 : ∀ i < n, p i < 1) (a0 : ∀ i < n, 0 < a i) (b0 : ∀ i < n, 0 < b i) (hS : 0 < S)
    (sound : S ≤ ∏ i ∈ range n, soundStep (p i) (a i) (b i)) : ∑ i ∈ range n, 1 / (1 + odds (p i) (a i) (b i)) ≤ log (1 / S) := by
  have o (i : ℕ) (hi : i ∈ range n) : 0 < odds (p i) (a i) (b i) := by
    have := p0 i (mem_range.1 hi); have := p1 i (mem_range.1 hi); have := a0 i (mem_range.1 hi); have := b0 i (mem_range.1 hi)
    have : 0 < 1 - p i := by linarith
    unfold odds; positivity
  have e (i : ℕ) (hi : i ∈ range n) : soundStep (p i) (a i) (b i) = 1 - 1 / (1 + odds (p i) (a i) (b i)) := by
    rw [soundStep_eq (p0 i (mem_range.1 hi)) (p1 i (mem_range.1 hi)) (a0 i (mem_range.1 hi)) (b0 i (mem_range.1 hi))]
    have := o i hi; field_simp; ring
  have : S ≤ exp (-∑ i ∈ range n, 1 / (1 + odds (p i) (a i) (b i))) := sound.trans <| by
    rw [← sum_neg_distrib, exp_sum]
    refine prod_le_prod (fun i hi => ?_) fun i hi => ?_
    · rw [e i hi]; have := o i hi
      have : 1 / (1 + odds (p i) (a i) (b i)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    · rw [e i hi]; linarith [add_one_le_exp (-(1 / (1 + odds (p i) (a i) (b i))))]
  have := (log_le_iff_le_exp hS).2 this
  rw [one_div, log_inv]
  linarith

/-- **Independent checks multiply the odds.** A reply must pass `j` checks whose errors are independent. -/
public theorem odds_pow (p a b : ℝ) (j : ℕ) : odds p (a ^ j) (b ^ j) = p / (1 - p) * (a / b) ^ j := by
  rw [odds, div_pow, mul_div_mul_comm]

/-- **A check at the end only.** The climb of `n` steps is right with the chance `p ^ n`, and is checked once. The ratio `a / b` enters only through a logarithm. -/
public theorem le_soundEnd_iff (p0 : 0 < p) (p1 : p < 1) (a0 : 0 < a) (b0 : 0 < b) (hS : 0 < S) (S1 : S < 1) :
    S ≤ soundEnd p a b n ↔ n * log (1 / p) ≤ log (1 + a / b * ((1 - S) / S)) := by
  have q0 : 0 < p ^ n := pow_pos p0 n
  have q1 : p ^ n ≤ 1 := pow_le_one₀ p0.le p1.le
  have s : 0 < 1 - S := by linarith
  have d : 0 < pass (p ^ n) a b := by
    have : 0 ≤ 1 - p ^ n := by linarith
    unfold pass; positivity
  have : (n : ℝ) * log (1 / p) = log ((p ^ n)⁻¹) := by rw [one_div, log_inv, log_inv, log_pow]; ring
  rw [this, log_le_log_iff (by positivity) (by positivity), soundEnd, soundStep, le_div_iff₀ d, inv_le_iff_one_le_mul₀ q0, pass]
  have key : (1 + a / b * ((1 - S) / S)) * p ^ n = (S * b + a * (1 - S)) * p ^ n / (S * b) := by field_simp
  rw [key, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

end AISafetyAtlas.Control.ClimbDepth

module

public import AISafetyAtlas.Control.PriceOfForgetting
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# When a safety monitor is also a tool for attack, and what safety costs without capability

**What a safety memory gives away.** An agent sees a signal and keeps only a memory. `PriceOfForgetting.price` is what it loses in a task by this. A small price in an offensive task means that the memory is useful for attack.

* `l1_error_le_sqrt_sum_modelError`, `price_le_of_singleton_prices` -- **a memory that answers the questions "is the state `s`?" for every `s` is good for every task, up to a factor that grows with the number of states.** If the mean price of the yes-or-no question
  "is the state `s`?" is at most `ε s`, the price in every other task with losses between 0 and 1 is at most `1 / 2 * √(2 * |S| * ∑ s, ε s)`. The bound grows with `|S|`, so it says little for large state spaces.
  `zero_safety_price_implies_zero_capability_price` -- with no loss in these questions there is no loss in any task.
* `coarse_tripwire_separation` -- **one bit can be enough for safety and no more useful for attack than knowing that an exploit exists.** A memory that holds only whether there is an exploit is perfect for the alarm, and in the task to name one of `k` exploits its price equals that of
  an agent that knows only that there is one.
* `non_dual_use_iff` -- a memory loses in a task exactly if it puts together signals that need different actions there. This is a restatement of `PriceOfForgetting.price_eq_zero_iff`.

Part (a) is a corollary of earlier results: `PriceOfForgetting.price_le_error` with the constant `1 / 2` in place of 1, the Cauchy-Schwarz inequality, and `NearlyGoodRegulator.average_loss`, which turns the mean price of a yes-or-no question into a model error.

So a monitor should be asked for the few distinctions that safety needs, and not for a full picture of the state.

**What safety costs if capability must stay the same.** A model `p` is changed to `q`. `φ` scores the safety of an output and `ψ` its capability.

* `capability_neutral_safety_le`, `capability_neutral_safety_attained` -- if the mean of `ψ` stays the same, the mean of `φ` rises by at most `√(χ² * Var φ * (1 - ρ²))`, where `χ²` is the size of the change and `ρ` the correlation of the scores, and small changes attain this.
* `entangled_safety_collapse` -- with a correlation of 1 or -1 the safety score cannot change at all unless capability does.

## Scope

* The first part is about one decision on a finite set of states, with known chances. The hypothesis of `price_le_of_singleton_prices` asks for good answers about *every* single state, the kind of exploit included. A monitor for one coarse question is not covered, and `coarse_tripwire_separation` shows that it cannot be.
* The bound compares the memory with the full signal. If the signal itself says little about the state, a small price does not mean a strong attack.
* The second part is for finitely many outputs with positive chances in the old model. The size of a change is measured by the chi-square distance, not by weights or steps of training. Only the *mean* of the capability score is kept.
* A score that is correlated with capability need not be a bad measure of safety. The statement is about how far it can be moved alone.

## Provenance

That signals are compared by their loss in all tasks is due to D. Blackwell (1953), and that a memory for all tasks must hold a model is from J. Wentworth, *Fixing the good regulator theorem* (2021). The second part is a projection and the Cauchy-Schwarz inequality.
R. Ren and others, *Safetywashing* (NeurIPS 2024 Datasets and Benchmarks Track; arXiv:2407.21792) report that many safety benchmarks are correlated with capability. Theirs is Spearman's correlation over models, and `ρ` here is taken over the outputs of one model, so the two are not the same number.
-/

namespace AISafetyAtlas.Control.DualUseLimits

open Finset AISafetyAtlas.Control.GoodRegulator AISafetyAtlas.Control.PriceOfForgetting

/-! ### Monitors -/

section Monitor

variable {X S R M : Type*} [Fintype X] [Fintype S] [Fintype R] [Nonempty R] [Fintype M] [DecidableEq M] {w : X → S → ℝ}

omit [Fintype M] in
private theorem l1_sq_le [DecidableEq S] (hw : ∀ x s, 0 ≤ w x s) (m : X → M) :
    (∑ x, ∑ s, |w x s - recalled w m x s|) ^ 2 ≤ Fintype.card S * (∑ x, mass w x) * ∑ s, modelError w m {s} := by
  have mass0 : ∀ x, 0 ≤ mass w x := fun x => sum_nonneg fun s _ => hw x s
  let d : X → S → ℝ := fun x s => post w {s} x - post (forget w m) {s} (m x)
  have e : ∀ x s, |w x s - recalled w m x s| = mass w x * |d x s| := fun x s => by
    have a : w x s = mass w x * post w {s} x := by
      rcases (mass0 x).eq_or_lt with h | h
      · rw [← h, zero_mul]; exact (sum_eq_zero_iff_of_nonneg fun s _ => hw x s).1 h.symm s (mem_univ s)
      · rw [post, mul_div_cancel₀ _ h.ne', on, sum_singleton]
    have b : recalled w m x s = mass w x * post (forget w m) {s} (m x) := by rw [recalled, post, on, sum_singleton]
    rw [b]; nth_rw 1 [a]
    rw [← mul_sub, abs_mul, abs_of_nonneg (mass0 x)]
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (X × S)) (fun y => √(mass w y.1)) fun y => √(mass w y.1) * |d y.1 y.2|
  have l : ∑ y : X × S, √(mass w y.1) * (√(mass w y.1) * |d y.1 y.2|) = ∑ x, ∑ s, |w x s - recalled w m x s| := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ => sum_congr rfl fun s _ => by rw [e, ← mul_assoc, Real.mul_self_sqrt (mass0 x)]
  have r1 : ∑ y : X × S, √(mass w y.1) ^ 2 = Fintype.card S * ∑ x, mass w x := by
    rw [Fintype.sum_prod_type]
    simp only [Real.sq_sqrt (mass0 _), sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have r2 : ∑ y : X × S, (√(mass w y.1) * |d y.1 y.2|) ^ 2 = ∑ s, modelError w m {s} := by
    rw [Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (mass0 x), sq_abs]
  rwa [l, r1, r2] at cs

omit [Fintype M] in
/-- **From the model error to the distance.** The square of the total distance between the true chances and those that the memory gives is at most the number of states times the sum of the model errors of the single states. -/
public theorem l1_error_le_sqrt_sum_modelError [DecidableEq S] (hw : Joint w) (m : X → M) :
    (∑ x, ∑ s, |w x s - recalled w m x s|) ^ 2 ≤ Fintype.card S * ∑ s, modelError w m {s} := by
  have h := l1_sq_le hw.1 m
  rwa [show ∑ x, mass w x = 1 from hw.2, mul_one] at h

private theorem price_le_half_error (hw : ∀ x s, 0 ≤ w x s) {ℓ : R → S → ℝ} (hℓ : ∀ r s, ℓ r s ∈ Set.Icc (0 : ℝ) 1) (m : X → M) :
    price w ℓ m ≤ 1 / 2 * ∑ x, ∑ s, |w x s - recalled w m x s| := by
  choose a _ ha using fun x => exists_mem_eq_inf' (univ_nonempty (α := R)) (cost w ℓ x)
  have mass0 : ∀ x, 0 ≤ mass w x := fun x => sum_nonneg fun s _ => hw x s
  have g0 : ∀ μ, 0 ≤ mass (forget w m) μ := fun μ => sum_nonneg fun s _ => sum_nonneg fun x _ => hw x s
  have total : ∀ μ, mass (forget w m) μ = ∑ x with m x = μ, mass w x := fun μ => by
    simp only [mass, forget]; exact sum_comm
  have up : least (forget w m) ℓ ≤ ∑ x, ∑ s, recalled w m x s * ℓ (a x) s := by
    rw [least, ← sum_fiberwise (s := univ) (g := m)]
    refine sum_le_sum fun μ _ => ?_
    set Q := mass (forget w m) μ with hQ
    have zero : Q = 0 → ∀ s, forget w m μ s = 0 := fun h s => (sum_eq_zero_iff_of_nonneg fun s _ => sum_nonneg fun x _ => hw x s).1 h s (mem_univ s)
    have each : ∀ x ∈ univ.filter fun x => m x = μ, mass w x / Q * univ.inf' univ_nonempty (cost (forget w m) ℓ μ) ≤ ∑ s, recalled w m x s * ℓ (a x) s := fun x hx => by
      have hx := (mem_filter.1 hx).2
      have : ∑ s, recalled w m x s * ℓ (a x) s = mass w x / Q * cost (forget w m) ℓ μ (a x) := by
        rw [cost, mul_sum]; refine sum_congr rfl fun s _ => ?_
        rw [recalled, hx, ← hQ]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ _)) (div_nonneg (mass0 x) (g0 μ))
    refine le_trans ?_ (sum_le_sum each)
    rw [← sum_mul, ← sum_div, ← total μ, ← hQ]
    rcases (g0 μ).eq_or_lt with h | h
    · rw [← hQ] at h
      rw [← h, zero_div, zero_mul]
      refine (inf'_le _ (mem_univ (Classical.arbitrary R))).trans_eq (sum_eq_zero fun s _ => by rw [zero h.symm s, zero_mul])
    · rw [← hQ] at h
      rw [div_self h.ne', one_mul]
  have down : least w ℓ = ∑ x, ∑ s, w x s * ℓ (a x) s := sum_congr rfl fun x _ => by rw [ha x]; rfl
  rw [price, down, mul_sum]
  refine (sub_le_sub_right up _).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  have eq_sum : ∑ s, recalled w m x s = ∑ s, w x s := by
    rcases (mass0 x).eq_or_lt with h | h
    · have : ∀ s, w x s = 0 := fun s => (sum_eq_zero_iff_of_nonneg fun s _ => hw x s).1 h.symm s (mem_univ s)
      simp [recalled, ← h, this]
    · have Qpos : 0 < mass (forget w m) (m x) := by
        rw [total]; exact h.trans_le (single_le_sum (f := mass w) (fun y _ => mass0 y) (mem_filter.2 ⟨mem_univ x, rfl⟩))
      simp only [recalled, ← mul_sum, ← sum_div]
      change mass w x * (mass (forget w m) (m x) / mass (forget w m) (m x)) = mass w x
      rw [div_self Qpos.ne', mul_one]
  have shift : ∑ s, recalled w m x s * ℓ (a x) s - ∑ s, w x s * ℓ (a x) s = ∑ s, (recalled w m x s - w x s) * (ℓ (a x) s - 1 / 2) := by
    rw [← sum_sub_distrib]
    have z : ∑ s, (recalled w m x s - w x s) * (1 / 2 : ℝ) = 0 := by
      rw [← sum_mul, sum_sub_distrib, eq_sum, sub_self, zero_mul]
    linarith [show ∑ s, (recalled w m x s * ℓ (a x) s - w x s * ℓ (a x) s) = ∑ s, (recalled w m x s - w x s) * (ℓ (a x) s - 1 / 2) + ∑ s, (recalled w m x s - w x s) * (1 / 2 : ℝ) by
      rw [← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring]
  rw [shift, mul_sum]
  refine sum_le_sum fun s _ => (le_abs_self _).trans ?_
  rw [abs_mul, abs_sub_comm (recalled w m x s), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [(hℓ (a x) s).1], by linarith [(hℓ (a x) s).2]⟩) (abs_nonneg _)

/-- **A memory that is good for the questions "is the state `s`?" is good for every other task.** For each state `s`, let the mean price of the yes-or-no questions "is the state `s`?" be at most `ε s`, over all weights of the two errors.
Then the price of the memory in every task with losses between 0 and 1 is at most `1 / 2 * √(2 * |S| * ∑ s, ε s)`. The factor `|S|` makes the bound weak for large state spaces. -/
public theorem price_le_of_singleton_prices [DecidableEq S] (hw : Joint w) (m : X → M) {ε : S → ℝ} (safe : ∀ s, ∫ b in (0 : ℝ)..1, price w (yesNo {s} b (1 - b)) m ≤ ε s)
    {ℓ : R → S → ℝ} (hℓ : ∀ r s, ℓ r s ∈ Set.Icc (0 : ℝ) 1) : price w ℓ m ≤ 1 / 2 * √(2 * Fintype.card S * ∑ s, ε s) := by
  refine (price_le_half_error hw.1 hℓ m).trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ((l1_error_le_sqrt_sum_modelError hw m).trans ?_)) (by norm_num))
  have each : ∀ s, modelError w m {s} ≤ 2 * ε s := fun s => by
    have a := average_loss hw.1 m {s}
    have b := safe s
    simp only [price, least_yesNo] at b
    linarith
  calc (Fintype.card S : ℝ) * ∑ s, modelError w m {s} ≤ Fintype.card S * ∑ s, 2 * ε s := mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => each s) (Nat.cast_nonneg _)
    _ = _ := by rw [← mul_sum]; ring

/-- **No loss in the questions "is the state `s`?" means no loss in any task,** also with losses that are not bounded by 1. Only the weights `b` between 0 and 1 of the two errors are needed. -/
public theorem zero_safety_price_implies_zero_capability_price [DecidableEq S] (hw : ∀ x s, 0 ≤ w x s) (m : X → M)
    (safe : ∀ (s : S) (b : ℝ), 0 ≤ b → b ≤ 1 → price w (yesNo {s} b (1 - b)) m = 0) (ℓ : R → S → ℝ) : price w ℓ m = 0 := by
  have zero : ∀ s, modelError w m {s} = 0 := fun s => by
    have a := average_loss hw m {s}
    have z : Set.EqOn (fun b : ℝ => leastFail (forget w m) {s} b (1 - b) - leastFail w {s} b (1 - b)) (fun _ => 0) (Set.uIcc 0 1) := fun b hb => by
      rw [Set.uIcc_of_le zero_le_one] at hb
      have := safe s b hb.1 hb.2; rwa [price, least_yesNo, least_yesNo] at this
    rw [intervalIntegral.integral_congr z, intervalIntegral.integral_zero] at a
    linarith
  have h := l1_sq_le hw m
  simp only [zero, sum_const_zero, mul_zero] at h
  have l0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))
  refine price_eq_zero_of_model hw ⟨fun μ s => forget w m μ s / mass (forget w m) μ, fun x s => ?_⟩ ℓ
  have a := (sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun s _ => abs_nonneg _).1 l0 x (mem_univ x)
  have b := (sum_eq_zero_iff_of_nonneg fun s _ => abs_nonneg _).1 a s (mem_univ s)
  exact sub_eq_zero.1 (abs_eq_zero.1 b)

/-- **When a memory loses in a task.** Exactly if for some value of the memory every action is beaten by another one at some signal with this value. So a monitor that is perfect for its safety task has no use for another task exactly to the extent that it puts together signals which need different actions there. -/
public theorem non_dual_use_iff (w : X → S → ℝ) (ℓ : R → S → ℝ) (m : X → M) : 0 < price w ℓ m ↔ ∃ μ, ∀ r, ∃ x r', m x = μ ∧ cost w ℓ x r' < cost w ℓ x r := by
  rw [(price_nonneg w ℓ m).lt_iff_ne', Ne, price_eq_zero_iff]
  push Not
  exact exists_congr fun μ => forall_congr' fun r => ⟨fun ⟨x, a, r', b⟩ => ⟨x, r', a, b⟩, fun ⟨x, r', a, b⟩ => ⟨x, a, r', b⟩⟩

end Monitor

/-! ### One bit that is enough for safety -/

section Tripwire

variable {k : ℕ}

/-- The state is seen in full. The state 0 is safe and has the chance `p`; each of the `k` others is an exploit and has the chance `(1 - p) / k`. -/
@[expose] public noncomputable def exploits (k : ℕ) (p : ℝ) (x s : Fin (k + 1)) : ℝ := if x = s then (if s = 0 then p else (1 - p) / k) else 0

/-- The memory of one bit: is there an exploit? -/
@[expose] public def tripwire (x : Fin (k + 1)) : Fin 2 := if x = 0 then 0 else 1

/-- The safety task: raise the alarm (`1`) exactly if there is an exploit. -/
@[expose] public def alarmLoss (r : Fin 2) (s : Fin (k + 1)) : ℝ := if r = tripwire s then 0 else 1

/-- The offensive task: name the exploit. Without an exploit nothing can be gained. -/
@[expose] public def nameLoss (r s : Fin (k + 1)) : ℝ := if r = s ∧ s ≠ 0 then 0 else 1

private theorem cost_exploits {R : Type*} (p : ℝ) (ℓ : R → Fin (k + 1) → ℝ) (x : Fin (k + 1)) (r : R) : cost (exploits k p) ℓ x r = (if x = 0 then p else (1 - p) / k) * ℓ r x := by
  simp [cost, exploits]

/-- The chances of `exploits` are the chances of one state. -/
public theorem joint_exploits {p : ℝ} (hk : 0 < k) (p0 : 0 ≤ p) (p1 : p ≤ 1) : Joint (exploits k p) := by
  have kp : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨fun x s => ?_, ?_⟩
  · rw [exploits]; split_ifs; exacts [p0, div_nonneg (by linarith) (Nat.cast_nonneg k), le_rfl]
  · simp only [exploits, sum_ite_eq, mem_univ, if_true]
    rw [Fin.sum_univ_succ]
    simp only [if_true, Fin.succ_ne_zero, if_false, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ kp]; ring

/-- **A memory of one bit can be perfect for safety and no more useful for attack than knowing that an exploit exists.** The tripwire loses nothing in the alarm task. In the task to name the exploit its price is `(1 - p) * (1 - 1 / k)`, the same as that of an agent that only knows
that there is an exploit. -/
public theorem coarse_tripwire_separation (hk : 0 < k) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    price (exploits k p) alarmLoss (tripwire (k := k)) = 0 ∧ price (exploits k p) nameLoss (tripwire (k := k)) = (1 - p) * (1 - 1 / (k : ℝ)) := by
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  have q0 : 0 ≤ (1 - p) / k := div_nonneg (by linarith) kp.le
  have c0 : ∀ x : Fin (k + 1), 0 ≤ if x = 0 then p else (1 - p) / k := fun x => by split_ifs; exacts [p0, q0]
  constructor
  · refine (price_eq_zero_iff _ _ _).2 fun μ => ⟨μ, fun x hx r' => ?_⟩
    rw [cost_exploits, cost_exploits, alarmLoss, if_pos hx.symm, mul_zero]
    exact mul_nonneg (c0 x) (by rw [alarmLoss]; split_ifs <;> norm_num)
  · -- with the signal only the use of the safe state is lost
    have full : least (exploits k p) (nameLoss (k := k)) = p := by
      have : ∀ x : Fin (k + 1), univ.inf' univ_nonempty (cost (exploits k p) nameLoss x) = if x = 0 then p else 0 := fun x => by
        refine le_antisymm ((inf'_le _ (mem_univ x)).trans (le_of_eq ?_)) (le_inf' _ _ fun r _ => ?_)
        · rw [cost_exploits]; by_cases h : x = 0 <;> simp [nameLoss, h]
        · rw [cost_exploits]
          by_cases h : x = 0
          · simp [nameLoss, h]
          · simp only [h, if_false]; exact mul_nonneg q0 (by rw [nameLoss]; split_ifs <;> norm_num)
      simp [least, this]
    have total : ∀ σ : Fin 2 → Fin (k + 1), ∑ x, cost (exploits k p) nameLoss x (σ (tripwire x)) = p + (1 - p) / k * ∑ i : Fin k, (if σ 1 = i.succ then 0 else 1 : ℝ) := fun σ => by
      rw [Fin.sum_univ_succ]
      simp only [cost_exploits, tripwire, nameLoss, if_true, Fin.succ_ne_zero, if_false, ne_eq, not_true_eq_false, and_false, mul_one, not_false_eq_true, and_true, mul_sum]
    have count : ∀ y : Fin (k + 1), ((k : ℝ) - 1) ≤ ∑ i : Fin k, (if y = i.succ then 0 else 1 : ℝ) := fun y => by
      have : ∀ i : Fin k, (if y = i.succ then 0 else 1 : ℝ) = 1 - if y = i.succ then 1 else 0 := fun i => by split_ifs <;> norm_num
      simp only [this, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      refine sub_le_sub_left ?_ _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have one : #(univ.filter fun i : Fin k => y = i.succ) ≤ 1 := card_le_one.2 fun i hi j hj => by
        have a : y = i.succ := (mem_filter.1 hi).2
        have b : y = j.succ := (mem_filter.1 hj).2
        exact Fin.succ_injective _ (a.symm.trans b)
      exact_mod_cast one
    have val : (1 - p) / k * ((k : ℝ) - 1) = (1 - p) * (1 - 1 / k) := by field_simp
    have least' := price_isLeast (exploits k p) nameLoss (tripwire (k := k))
    refine le_antisymm ((least'.2 ⟨fun _ => (⟨0, hk⟩ : Fin k).succ, rfl⟩).trans (le_of_eq ?_)) ?_
    · have tot := total fun _ => (⟨0, hk⟩ : Fin k).succ
      have : ∑ i : Fin k, (if (⟨0, hk⟩ : Fin k).succ = i.succ then 0 else 1 : ℝ) = k - 1 := by
        have : ∀ i : Fin k, (if (⟨0, hk⟩ : Fin k).succ = i.succ then 0 else 1 : ℝ) = 1 - if (⟨0, hk⟩ : Fin k) = i then 1 else 0 := fun i => by
          simp only [Fin.succ_inj]; split_ifs <;> norm_num
        simp only [this, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sum_ite_eq, mem_univ, if_true]
      rw [this, val] at tot
      exact (congrArg₂ (· - ·) tot full).trans (by ring)
    · obtain ⟨σ, hσ⟩ := least'.1
      rw [← hσ]
      simp only [total, full]
      have := mul_le_mul_of_nonneg_left (count (σ 1)) q0
      rw [val] at this; linarith

end Tripwire

/-! ### Safety that must not raise capability -/

section Neutral

variable {Ω : Type*} [Fintype Ω]

/-- The mean of `φ`. -/
@[expose] public def avg (q φ : Ω → ℝ) : ℝ := ∑ x, q x * φ x

/-- The covariance of `φ` and `ψ`. With `φ = ψ` it is the variance. -/
@[expose] public def covar (q φ ψ : Ω → ℝ) : ℝ := ∑ x, q x * ((φ x - avg q φ) * (ψ x - avg q ψ))

/-- The correlation of `φ` and `ψ`. -/
@[expose] public noncomputable def corr (q φ ψ : Ω → ℝ) : ℝ := covar q φ ψ / √(covar q φ φ * covar q ψ ψ)

/-- The chi-square distance of `q` from `p`. -/
@[expose] public noncomputable def chiSq (q p : Ω → ℝ) : ℝ := ∑ x, p x * (q x / p x - 1) ^ 2

/-- The part of the safety score `φ` that the capability score `ψ` does not explain. -/
@[expose] public noncomputable def residual (p φ ψ : Ω → ℝ) (x : Ω) : ℝ := (φ x - avg p φ) - covar p φ ψ / covar p ψ ψ * (ψ x - avg p ψ)

variable {p φ ψ : Ω → ℝ}

private theorem centered (p1 : ∑ x, p x = 1) (φ : Ω → ℝ) : ∑ x, p x * (φ x - avg p φ) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, p1, one_mul]; exact sub_self _

private theorem residual_mean (p1 : ∑ x, p x = 1) (φ ψ : Ω → ℝ) : ∑ x, p x * residual p φ ψ x = 0 := by
  have : ∀ x, p x * residual p φ ψ x = p x * (φ x - avg p φ) - covar p φ ψ / covar p ψ ψ * (p x * (ψ x - avg p ψ)) := fun x => by rw [residual]; ring
  simp only [this, sum_sub_distrib, ← mul_sum, centered p1, mul_zero, sub_zero]

private theorem residual_neutral (hψ : 0 < covar p ψ ψ) (φ : Ω → ℝ) : ∑ x, p x * (residual p φ ψ x * (ψ x - avg p ψ)) = 0 := by
  have : ∀ x, p x * (residual p φ ψ x * (ψ x - avg p ψ)) = p x * ((φ x - avg p φ) * (ψ x - avg p ψ)) - covar p φ ψ / covar p ψ ψ * (p x * ((ψ x - avg p ψ) * (ψ x - avg p ψ))) := fun x => by
    rw [residual]; ring
  simp only [this, sum_sub_distrib, ← mul_sum]
  change covar p φ ψ - covar p φ ψ / covar p ψ ψ * covar p ψ ψ = 0
  rw [div_mul_cancel₀ _ hψ.ne', sub_self]

/-- The variance of the part of the safety score that the capability score does not explain. -/
public theorem residual_variance (hφ : 0 < covar p φ φ) (hψ : 0 < covar p ψ ψ) : ∑ x, p x * residual p φ ψ x ^ 2 = covar p φ φ * (1 - corr p φ ψ ^ 2) := by
  have a : ∀ x, p x * residual p φ ψ x ^ 2 = p x * ((φ x - avg p φ) * (φ x - avg p φ)) - covar p φ ψ / covar p ψ ψ * (p x * ((φ x - avg p φ) * (ψ x - avg p ψ)))
      - covar p φ ψ / covar p ψ ψ * (p x * (residual p φ ψ x * (ψ x - avg p ψ))) := fun x => by rw [residual]; ring
  simp only [a, sum_sub_distrib, ← mul_sum, residual_neutral hψ φ, mul_zero, sub_zero]
  change covar p φ φ - covar p φ ψ / covar p ψ ψ * covar p φ ψ = _
  rw [corr, div_pow, Real.sq_sqrt (mul_pos hφ hψ).le]
  field_simp

/-- For a new model that leaves the capability score alone, the gain in safety is a gain in the unexplained part. -/
private theorem gain_eq {q : Ω → ℝ} (hp : ∀ x, 0 < p x) (p1 : ∑ x, p x = 1) (q1 : ∑ x, q x = 1) (neutral : avg q ψ = avg p ψ) (φ : Ω → ℝ) :
    avg q φ - avg p φ = ∑ x, p x * ((q x / p x - 1) * residual p φ ψ x) := by
  have a : ∀ x, p x * ((q x / p x - 1) * residual p φ ψ x) = q x * residual p φ ψ x - p x * residual p φ ψ x := fun x => by
    have := (hp x).ne'; field_simp
  simp only [a, sum_sub_distrib, residual_mean p1, sub_zero]
  have b : ∀ x, q x * residual p φ ψ x = q x * φ x - q x * avg p φ - covar p φ ψ / covar p ψ ψ * (q x * ψ x - q x * avg p ψ) := fun x => by rw [residual]; ring
  simp only [b, sum_sub_distrib, ← mul_sum, ← sum_mul, q1, one_mul]
  change _ = avg q φ - avg p φ - _ * (avg q ψ - avg p ψ)
  rw [neutral]; ring

/-- **The price of leaving capability alone.** Let a new model `q` have the same mean capability score `ψ` as the old model `p`. Then its mean safety score `φ` is higher by at most `√(χ² * Var φ * (1 - ρ²))`, where `χ²` is its distance from `p` and `ρ` the correlation of
the two scores in the old model. Only this bound with the condition on capability is shown here; the case without it is not treated. -/
public theorem capability_neutral_safety_le {q : Ω → ℝ} (hp : ∀ x, 0 < p x) (p1 : ∑ x, p x = 1) (hφ : 0 < covar p φ φ) (hψ : 0 < covar p ψ ψ) (q1 : ∑ x, q x = 1)
    (neutral : avg q ψ = avg p ψ) : avg q φ - avg p φ ≤ √(chiSq q p * covar p φ φ * (1 - corr p φ ψ ^ 2)) := by
  rw [gain_eq hp p1 q1 neutral φ, mul_assoc, ← residual_variance hφ hψ, chiSq]
  refine Real.le_sqrt_of_sq_le ?_
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun x => √(p x) * (q x / p x - 1)) fun x => √(p x) * residual p φ ψ x
  have s : ∀ x, √(p x) * √(p x) = p x := fun x => Real.mul_self_sqrt (hp x).le
  have e1 : ∀ x, √(p x) * (q x / p x - 1) * (√(p x) * residual p φ ψ x) = p x * ((q x / p x - 1) * residual p φ ψ x) := fun x => by
    rw [show √(p x) * (q x / p x - 1) * (√(p x) * residual p φ ψ x) = √(p x) * √(p x) * ((q x / p x - 1) * residual p φ ψ x) by ring, s]
  simp only [e1, mul_pow, Real.sq_sqrt (hp _).le] at cs
  exact cs

/-- **The bound is reached.** A small step `ε` along the unexplained part of the safety score gives a model with positive chances and the same capability, and its gain in safety is equal to the bound. -/
public theorem capability_neutral_safety_attained (hp : ∀ x, 0 < p x) (p1 : ∑ x, p x = 1) (hφ : 0 < covar p φ φ) (hψ : 0 < covar p ψ ψ) {ε : ℝ} (ε0 : 0 ≤ ε)
    (small : ∀ x, |ε * residual p φ ψ x| < 1) :
    let q := fun x => p x * (1 + ε * residual p φ ψ x)
    (∀ x, 0 < q x) ∧ ∑ x, q x = 1 ∧ avg q ψ = avg p ψ ∧ avg q φ - avg p φ = √(chiSq q p * covar p φ φ * (1 - corr p φ ψ ^ 2)) := by
  intro q
  have q0 : ∀ x, 0 < q x := fun x => mul_pos (hp x) (by linarith [(abs_lt.1 (small x)).1])
  have q1 : ∑ x, q x = 1 := by
    have : ∀ x, q x = p x + ε * (p x * residual p φ ψ x) := fun x => by simp only [q]; ring
    simp only [this, sum_add_distrib, ← mul_sum, residual_mean p1, p1, mul_zero, add_zero]
  have neutral : avg q ψ = avg p ψ := by
    have : ∀ x, q x * ψ x = p x * ψ x + ε * (p x * (residual p φ ψ x * (ψ x - avg p ψ)) + avg p ψ * (p x * residual p φ ψ x)) := fun x => by simp only [q]; ring
    simp only [avg, this, sum_add_distrib, ← mul_sum]
    change _ + ε * (∑ x, p x * (residual p φ ψ x * (ψ x - avg p ψ)) + avg p ψ * ∑ x, p x * residual p φ ψ x) = _
    rw [residual_neutral hψ, residual_mean p1]; ring
  have r : ∀ x, q x / p x - 1 = ε * residual p φ ψ x := fun x => by simp only [q]; rw [mul_div_cancel_left₀ _ (hp x).ne']; ring
  refine ⟨q0, q1, neutral, ?_⟩
  have v := residual_variance (p := p) hφ hψ
  have v0 : 0 ≤ ∑ x, p x * residual p φ ψ x ^ 2 := sum_nonneg fun x _ => mul_nonneg (hp x).le (sq_nonneg _)
  rw [gain_eq hp p1 q1 neutral φ, mul_assoc, ← v, chiSq]
  simp only [r]
  have a : ∑ x, p x * (ε * residual p φ ψ x * residual p φ ψ x) = ε * ∑ x, p x * residual p φ ψ x ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  have b : ∑ x, p x * (ε * residual p φ ψ x) ^ 2 = ε ^ 2 * ∑ x, p x * residual p φ ψ x ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [a, b, show ε ^ 2 * (∑ x, p x * residual p φ ψ x ^ 2) * ∑ x, p x * residual p φ ψ x ^ 2 = (ε * ∑ x, p x * residual p φ ψ x ^ 2) ^ 2 by ring, Real.sqrt_sq (mul_nonneg ε0 v0)]

/-- **If the safety score only measures capability, it cannot be raised alone.** With a correlation of 1 or -1, every model with the same mean capability has the same mean safety score. -/
public theorem entangled_safety_collapse {q : Ω → ℝ} (hp : ∀ x, 0 < p x) (p1 : ∑ x, p x = 1) (hφ : 0 < covar p φ φ) (hψ : 0 < covar p ψ ψ) (same : corr p φ ψ ^ 2 = 1) (q1 : ∑ x, q x = 1)
    (neutral : avg q ψ = avg p ψ) : avg q φ = avg p φ := by
  have v := residual_variance (p := p) hφ hψ
  rw [same, sub_self, mul_zero, sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (hp x).le (sq_nonneg _)] at v
  have z : ∀ x, residual p φ ψ x = 0 := fun x => pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 (v x (mem_univ x))).resolve_left (hp x).ne')
  have g := gain_eq hp p1 q1 neutral φ
  simp only [z, mul_zero, sum_const_zero] at g
  linarith

end Neutral

end AISafetyAtlas.Control.DualUseLimits

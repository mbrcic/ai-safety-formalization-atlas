module

public import AISafetyAtlas.Control.PriceOfForgetting
public import AISafetyAtlas.Learning.MemoryPrice

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# What a short context costs an agent

An agent reads a long context, keeps a short memory of it, and must then answer questions about it, some asked more often than others. `PriceOfForgetting.price` is what it loses by keeping only the memory. Here this price is bounded by the size of the memory.

* `price_ge` -- **a short context costs decisions.** The price is at least the bound of `WeightCapacity.memory_price_le`, turned from addresses into wrong answers. So the limits for what weights can hold also hold for a summary, a scratchpad or a state between calls.
* `price_keep_le` -- keeping the answers that are asked for most costs at most `1 - 1 / v` times the use of the others, with `v` answers to each question.
* `price_eq_zero_iff_answers` -- **when a short context is free:** exactly if it tells apart all contexts that differ in an answer that matters. This is the case of `JustInTimeModel.serves_iff` for all questions together.

Keeping the most used answers is best for addresses (`MemoryPrice.isLeast_of_price`), but not always for decisions. With three yes-or-no questions and one bit, keeping the majority is better; see the example.

## Scope

* The answers are independent and equally likely, so the context cannot be compressed. A context with less information counts with its information, not with its length, see `Learning.SharedRules.jointEntropy_sub_le`.
* One round: the agent does not choose what to read, and it can not look up the context later. The memory is formed before the question is known.
* The bound `price_ge` is not attained in general.

## Provenance

The step from addresses to wrong answers is that of R. Fano's inequality.
-/

namespace AISafetyAtlas.Control.ContextPrice

open Finset AISafetyAtlas.Control.PriceOfForgetting AISafetyAtlas.Learning.WeightCapacity AISafetyAtlas.Learning.MemoryPrice

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]

/-- All contexts are equally likely, and the state of the world is the context itself. -/
@[expose] public noncomputable def contexts (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (x s : ∀ i, V i) : ℝ := if x = s then (Fintype.card (∀ i, V i) : ℝ)⁻¹ else 0

/-- The action is an answer to each question, and a wrong answer to question `i` costs `f i`. -/
@[expose] public def wrong (f : ι → ℝ) (r s : ∀ i, V i) : ℝ := ∑ i, if r i = s i then 0 else f i

omit [∀ i, Nonempty (V i)] in
private theorem cost_eq (f : ι → ℝ) (x r : ∀ i, V i) : cost (contexts V) (wrong f) x r = (Fintype.card (∀ i, V i) : ℝ)⁻¹ * wrong f r x := by
  simp [cost, contexts]

private theorem least_eq {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) : least (contexts V) (wrong f) = 0 := by
  refine sum_eq_zero fun x _ => le_antisymm ((inf'_le _ (mem_univ x)).trans (by rw [cost_eq]; simp [wrong])) (le_inf' _ _ fun r _ => ?_)
  rw [cost_eq]
  exact mul_nonneg (by positivity) (sum_nonneg fun i _ => by split_ifs; exacts [le_rfl, hf i])

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- **When a short context is free.** An agent that keeps `m x` of its context loses nothing exactly if the memory tells apart all contexts that differ in the answer to a question that matters. -/
public theorem price_eq_zero_iff_answers {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (m : (∀ i, V i) → M) :
    price (contexts V) (wrong f) m = 0 ↔ ∀ x y, m x = m y → ∀ i, 0 < f i → x i = y i := by
  have n0 : (0 : ℝ) < (Fintype.card (∀ i, V i) : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Fintype.card_pos)
  have w0 : ∀ r x : ∀ i, V i, 0 ≤ wrong f r x := fun r x => sum_nonneg fun i _ => by split_ifs; exacts [le_rfl, hf i]
  have wz : ∀ r x : ∀ i, V i, wrong f r x = 0 ↔ ∀ i, 0 < f i → r i = x i := fun r x => by
    rw [wrong, sum_eq_zero_iff_of_nonneg fun i _ => by split_ifs; exacts [le_rfl, hf i]]
    refine forall_congr' fun i => ⟨fun h p => ?_, fun h _ => ?_⟩
    · by_contra c; have := h (mem_univ i); rw [if_neg c] at this; exact p.ne' this
    · split_ifs with c
      · rfl
      · exact le_antisymm (not_lt.1 fun p => c (h p)) (hf i)
  rw [price_eq_zero_iff]
  constructor
  · intro h x y e i p
    obtain ⟨r, best⟩ := h (m x)
    have z : ∀ y, m y = m x → wrong f r y = 0 := fun y hy => by
      have := best y hy y
      rw [cost_eq, cost_eq, (wz y y).2 fun _ _ => rfl, mul_zero] at this
      exact le_antisymm (by_contra fun c => absurd this (not_le.2 (mul_pos n0 (not_le.1 c)))) (w0 _ _)
    exact ((wz r x).1 (z x rfl) i p).symm.trans ((wz r y).1 (z y e.symm) i p)
  · intro h μ
    by_cases k : ∃ x, m x = μ
    · obtain ⟨x, rfl⟩ := k
      refine ⟨x, fun y hy r' => ?_⟩
      rw [cost_eq, cost_eq, (wz x y).2 (h x y hy.symm), mul_zero]
      exact mul_nonneg n0.le (w0 _ _)
    · exact ⟨Classical.arbitrary _, fun x hx => absurd ⟨x, hx⟩ k⟩

/-- The price of the best use of a memory is the use of the questions that it gets wrong. -/
private theorem exists_policy {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (m : (∀ i, V i) → M) :
    ∃ σ : M → ∀ i, V i, price (contexts V) (wrong f) m = ∑ i, f i * (#{x : ∀ i, V i | σ (m x) i ≠ x i} / Fintype.card (∀ i, V i)) := by
  obtain ⟨σ, e⟩ := (price_isLeast (contexts V) (wrong f) m).1
  refine ⟨σ, e.symm.trans ?_⟩
  simp only [least_eq hf, sub_zero, cost_eq, wrong, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [card_filter, Nat.cast_sum, sum_div, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : σ (m x) i = x i <;> simp [h, div_eq_mul_inv, mul_comm]

/-- **What a short context must cost in decisions.** Each question has `v` answers. An agent that keeps one of `|M|` memories of its context has a price of forgetting of at least the bound of `memory_price_le`, turned from addresses into wrong
answers. `ε` can be chosen freely between 0 and 1; it is the share that the agent would leave for the other answers. -/
public theorem price_ge {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {v : ℕ} (hv : 2 ≤ v) (size : ∀ i, Fintype.card (V i) = v) (m : (∀ i, V i) → M) {t ε : ℝ} (ht : 0 ≤ t) (ε0 : 0 < ε) (ε1 : ε < 1) :
    ∑ i, min (f i) t * Real.log v - t * Real.log (Fintype.card M) - (∑ i, f i) * -Real.log (1 - ε)
      ≤ price (contexts V) (wrong f) m * Real.log ((v - 1) * (1 - ε) / ε) := by
  classical
  obtain ⟨σ, e⟩ := exists_policy hf m
  have hv1 : (0 : ℝ) < v - 1 := by have : (2 : ℝ) ≤ v := by exact_mod_cast hv
                                   linarith
  have : Nonempty M := ⟨m fun i => Classical.arbitrary _⟩
  have hN : (Fintype.card (∀ i, V i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let q : M → ∀ i, V i → ℝ := fun μ i u => if σ μ i = u then 1 - ε else ε / (v - 1)
  have p0 : ∀ μ i u, 0 < q μ i u := fun μ i u => by simp only [q]; split_ifs; exacts [by linarith, div_pos ε0 hv1]
  have q1 : ∀ μ i, ∑ u, q μ i u ≤ 1 := fun μ i => by
    have : ∑ u, q μ i u = (1 - ε) + ((v : ℝ) - 1) * (ε / (v - 1)) := by
      simp only [q]
      rw [← add_sum_erase univ _ (mem_univ (σ μ i)), if_pos rfl, sum_congr rfl fun u hu => if_neg (ne_of_mem_erase hu).symm, sum_const, card_erase_of_mem (mem_univ _),
        card_univ, size, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [this, mul_div_cancel₀ _ hv1.ne']; linarith
  have b := memory_price_le q (fun μ i u => (p0 μ i u).le) q1 m (fun x i => p0 _ _ _) f hf ht
  have l : ∀ i, loss q m i = -Real.log (1 - ε) + #{x : ∀ i, V i | σ (m x) i ≠ x i} / Fintype.card (∀ i, V i) * Real.log ((v - 1) * (1 - ε) / ε) := fun i => by
    have t : ∀ x : ∀ i, V i, -Real.log (q (m x) i (x i)) = -Real.log (1 - ε) + (if σ (m x) i ≠ x i then 1 else 0) * Real.log ((v - 1) * (1 - ε) / ε) := fun x => by
      simp only [q]
      by_cases h : σ (m x) i = x i
      · simp [h]
      · rw [if_neg h, if_pos h, Real.log_div (mul_pos hv1 (by linarith)).ne' ε0.ne', Real.log_mul hv1.ne' (by linarith), Real.log_div ε0.ne' hv1.ne']; ring
    rw [loss, sum_congr rfl fun x _ => t x, sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, card_filter, Nat.cast_sum]
    push_cast
    field_simp
  simp only [size, l, mul_add, sum_add_distrib, ← sum_mul, ← mul_assoc] at b
  rw [e, ← sum_mul]; linarith

/-- **Keeping the answers that are asked for most.** With the memory for the answers to the questions of `S`, the price is at most `1 - 1 / v` times the use of the others. -/
public theorem price_keep_le {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {v : ℕ} (size : ∀ i, Fintype.card (V i) = v) (S : Finset ι) :
    price (contexts V) (wrong f) (fun x (i : S) => x i) ≤ (1 - (v : ℝ)⁻¹) * ∑ i ∈ Sᶜ, f i := by
  classical
  have hv : (v : ℝ) ≠ 0 ∨ IsEmpty ι := by
    by_cases h : Nonempty ι
    · obtain ⟨i⟩ := h; left; rw [← size i]; exact_mod_cast Fintype.card_ne_zero
    · exact Or.inr (not_nonempty_iff.1 h)
  have hN : (Fintype.card (∀ i, V i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let d : ∀ i, V i := fun i => Classical.arbitrary _
  refine ((price_isLeast (contexts V) (wrong f) _).2 ⟨fun μ i => if h : i ∈ S then μ ⟨i, h⟩ else d i, rfl⟩).trans (le_of_eq ?_)
  simp only [least_eq hf, sub_zero, cost_eq, wrong, mul_sum]
  rw [sum_comm, ← sum_add_sum_compl S, sum_eq_zero, zero_add]
  · refine sum_congr rfl fun i hi => ?_
    have hv' : (v : ℝ) ≠ 0 := hv.resolve_right fun h => h.elim i
    have hi' := mem_compl.1 hi
    simp only [hi', dif_neg, not_false_iff, ← mul_sum]
    have c : #{x : ∀ i, V i | d i = x i} * v = Fintype.card (∀ i, V i) := by
      have : (univ.filter fun x : ∀ i, V i => d i = x i) = Fintype.piFinset fun k => if h : k = i then {d k} else univ := by
        ext x
        simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · intro h k
          split_ifs with e
          · subst e; exact mem_singleton.2 h.symm
          · exact mem_univ _
        · intro h
          have := h i
          rw [dif_pos rfl] at this
          exact (mem_singleton.1 this).symm
      rw [this, Fintype.card_piFinset, Fintype.card_pi, ← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun k => Fintype.card (V k)) (mem_univ i)]
      rw [dif_pos rfl, card_singleton, one_mul, size i, mul_comm]
      congr 1
      exact prod_congr rfl fun k hk => by rw [dif_neg (ne_of_mem_erase hk), card_univ]
    have c' : (#{x : ∀ i, V i | d i = x i} : ℝ) * v = Fintype.card (∀ i, V i) := by exact_mod_cast c
    have s : ∑ x : ∀ i, V i, (if d i = x i then (0 : ℝ) else f i) = (Fintype.card (∀ i, V i) - #{x : ∀ i, V i | d i = x i}) * f i := by
      have : ∀ x : ∀ i, V i, (if d i = x i then (0 : ℝ) else f i) = f i - if d i = x i then f i else 0 := fun x => by split_ifs <;> simp
      simp only [this, sum_sub_distrib, ← sum_filter, sum_const, card_univ, nsmul_eq_mul]; ring
    have k : (#{x : ∀ i, V i | d i = x i} : ℝ) ≠ 0 := fun h => hN (by rw [← c', h, zero_mul])
    rw [s, ← c']
    field_simp
  · intro i hi
    exact sum_eq_zero fun x _ => by simp [hi]

end AISafetyAtlas.Control.ContextPrice

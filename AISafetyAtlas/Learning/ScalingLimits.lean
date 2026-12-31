module

public import AISafetyAtlas.Learning.WeightCapacity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power laws of use give power-law limits in size and data

A model learns independent random facts, some used often and some rarely. The loss is the average address of a fact in use, see `AISafetyAtlas.Learning.WeightCapacity`. Two limits hold for every way of training.

* `tail_le` -- **too little memory:** with room for `m` facts, all use of facts after the first `m` is lost.
* `power_law_le` -- if use falls like `i ^ (-α)`, the loss falls at best like `m ^ (1 - α)`. So the exponent of the scaling law is a property of the data and not of the model.
* `size_le_loss_of_unseen`, `data_le` -- **too little data:** a fact that was not seen costs its full size, with any memory. With `N` examples a fact of frequency `f` is missed with the chance `(1 - f) ^ N`.
* `half_le_of_rare`, `data_power_law_le` -- facts with frequency below `1 / (2 * N)` are lost for at least half. If use falls like `i ^ (-α)`, the loss after `N` examples falls at best like `N ^ (-(α - 1) / α)`.

The two limits meet at the rarest fact worth storing. Memory for `m` facts pays only if about `1 / f m` examples are seen.

## Scope

* Both are lower bounds on the loss for independent facts. Real text has rules, and a rule that is learned once serves many texts.
* `power_law_le` is about memory. That the memory of a network grows in proportion to its number of parameters is an assumption about the network, see `card_le_of_robust` for a fixed precision.
* The limits are proved one at a time. `AISafetyAtlas.Learning.JointLimits` treats both at once.

## Provenance

Ł. Dębowski, *From Zipf's law to neural scaling through Heaps' law and Hilberg's hypothesis* (JMLR 27, 2026; arXiv:2512.13491), Theorem 5, already bounds the loss from below with the exponents `α - 1` for size and
`(α - 1) / α` for data, for sequences of tokens and models of limited entropy. The statements here are for finite tables of facts, without a process. E. Michaud and others, *The quantization model of neural scaling*
(arXiv:2303.13506), derive the same exponents from the assumption that skills are learned in the order of use. M. Hutter, *Learning curve theory* (2021; arXiv:2102.04074), section 3, finds the exponent for data as the rate of a learner that memorizes; `data_le` bounds every learner from below. The chance to miss a fact goes back to I. J. Good (1953).
-/

namespace AISafetyAtlas.Learning.ScalingLimits

open Finset WeightCapacity

/-! ### Too little memory -/

/-- The use of all places after the first `m`, if use falls like `i ^ (-α)`. -/
public theorem tail_power_le {K m : ℕ} {c α : ℝ} (hc : 0 ≤ c) (hα : 1 < α) (hm : m ≤ K) :
    c * ((((m : ℝ) + 1) ^ (1 - α) - ((K : ℝ) + 1) ^ (1 - α)) / (α - 1)) ≤ ∑ i : Fin K with m ≤ i.val, c * ((i.val : ℝ) + 1) ^ (-α) := by
  have anti : ∀ x y : ℝ, 0 < x → x ≤ y → y ^ (-α) ≤ x ^ (-α) := fun x y hx h =>
    Real.rpow_le_rpow_of_nonpos hx h (by linarith)
  have s : ∑ i : Fin K with m ≤ i.val, c * ((i.val : ℝ) + 1) ^ (-α) = c * ∑ n ∈ Ico (m + 1) (K + 1), (n : ℝ) ^ (-α) := by
    rw [← mul_sum, sum_filter, Fin.sum_univ_eq_sum_range (fun n => if m ≤ n then ((n : ℝ) + 1) ^ (-α) else 0) K, ← sum_filter,
      ← sum_Ico_add' (fun n : ℕ => (n : ℝ) ^ (-α)) m K 1]
    congr 1
    refine sum_congr (by ext n; simp [and_comm]) fun n _ => by push_cast; rfl
  have i := AntitoneOn.integral_le_sum_Ico (f := fun x : ℝ => x ^ (-α)) (Nat.succ_le_succ hm) fun x hx y _ h =>
    anti x y (lt_of_lt_of_le (by positivity) hx.1) h
  rw [integral_rpow (Or.inr ⟨by linarith, fun h => by
    rw [Set.uIcc_of_le (by exact_mod_cast Nat.succ_le_succ hm)] at h
    exact absurd h.1 (not_le.2 (by positivity))⟩)] at i
  rw [s]
  have a : (0 : ℝ) < α - 1 := by linarith
  have e : ((K : ℝ) + 1) ^ (1 - α) - ((m : ℝ) + 1) ^ (1 - α) = -(((m : ℝ) + 1) ^ (1 - α) - ((K : ℝ) + 1) ^ (1 - α)) := by ring
  have i' : (((m : ℝ) + 1) ^ (1 - α) - ((K : ℝ) + 1) ^ (1 - α)) / (α - 1) ≤ ∑ n ∈ Ico (m + 1) (K + 1), (n : ℝ) ^ (-α) := by
    refine le_trans (le_of_eq ?_) i
    push_cast
    rw [show -α + 1 = 1 - α by ring, e, show (1 - α) = -(α - 1) by ring, neg_div_neg_eq]
  exact mul_le_mul_of_nonneg_left i' hc

section Memory

variable {W : Type*} [Fintype W] [Nonempty W] {K : ℕ} {V : Fin K → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

/-- **What does not fit is lost.** Facts of `L` nats each are sorted by how often they are used. With memory for `m` of them, the average address in use is at least
`L` times the use of all facts after the first `m`. -/
public theorem tail_le (q : W → ∀ i, V i → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : (∀ i, V i) → W)
    (pos : ∀ x i, 0 < q (train x) i (x i)) {f : Fin K → ℝ} (hf : ∀ i, 0 ≤ f i) (sorted : Antitone f) {L : ℝ}
    (size : ∀ i, Real.log (Fintype.card (V i)) = L) {m : ℕ} (memory : Real.log (Fintype.card W) ≤ m * L) :
    (∑ i with m ≤ i.val, f i) * L ≤ ∑ i, f i * loss q train i := by
  classical
  by_cases hm : m < K
  · have b := memory_price_le q h0 h1 train pos f hf (hf ⟨m, hm⟩)
    refine le_trans ?_ b
    have cnt : #(univ.filter fun i : Fin K => ¬ m ≤ i.val) = m := by
      have : (univ.filter fun i : Fin K => ¬ m ≤ i.val) = univ.filter fun i : Fin K => i.val < m := by
        ext i; simp
      rw [this, Fin.card_filter_val_lt, min_eq_right hm.le]
    have e : ∑ i, min (f i) (f ⟨m, hm⟩) * Real.log (Fintype.card (V i)) = (∑ i with m ≤ i.val, f i) * L + m * f ⟨m, hm⟩ * L := by
      simp only [size, ← sum_mul]
      rw [← sum_filter_add_sum_filter_not univ (fun i : Fin K => m ≤ i.val), add_mul]
      congr 1
      · exact congrArg (· * L) <| sum_congr rfl fun i hi => min_eq_left (sorted (Fin.mk_le_of_le_val (mem_filter.1 hi).2))
      · have same : ∑ i : Fin K with ¬ m ≤ i.val, min (f i) (f ⟨m, hm⟩) = ∑ i : Fin K with ¬ m ≤ i.val, f ⟨m, hm⟩ :=
          sum_congr rfl fun i hi => min_eq_right (sorted (Fin.le_def.2 (not_le.1 (mem_filter.1 hi).2).le))
        rw [same, sum_const, cnt, nsmul_eq_mul]
    rw [e]
    have := mul_le_mul_of_nonneg_left memory (hf ⟨m, hm⟩)
    linarith
  · have : (univ.filter fun i : Fin K => m ≤ i.val) = ∅ := filter_eq_empty_iff.2 fun i _ => by omega
    rw [this, sum_empty, zero_mul]
    have := memory_price_le q h0 h1 train pos f hf le_rfl
    simpa [min_eq_right (hf _)] using this

/-- **A power law of use gives a power law of loss.** If the fact in place `i` is used in proportion to `i ^ (-α)` with `α > 1`, memory for `m` of `K` facts leaves an average
address of at least `c * L / (α - 1) * ((m + 1) ^ (1 - α) - (K + 1) ^ (1 - α))`. -/
public theorem power_law_le (q : W → ∀ i, V i → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : (∀ i, V i) → W)
    (pos : ∀ x i, 0 < q (train x) i (x i)) {c α L : ℝ} (hc : 0 ≤ c) (hα : 1 < α)
    (size : ∀ i, Real.log (Fintype.card (V i)) = L) (hL : 0 ≤ L) {m : ℕ} (hm : m ≤ K) (memory : Real.log (Fintype.card W) ≤ m * L) :
    c * L * (((m : ℝ) + 1) ^ (1 - α) - ((K : ℝ) + 1) ^ (1 - α)) / (α - 1)
      ≤ ∑ i : Fin K, c * ((i.val : ℝ) + 1) ^ (-α) * loss q train i := by
  have anti : ∀ x y : ℝ, 0 < x → x ≤ y → y ^ (-α) ≤ x ^ (-α) := fun x y hx h =>
    Real.rpow_le_rpow_of_nonpos hx h (by linarith)
  have t := tail_le q h0 h1 train pos (f := fun i => c * ((i.val : ℝ) + 1) ^ (-α)) (fun i => by positivity)
    (fun i j h => mul_le_mul_of_nonneg_left (anti _ _ (by positivity) (by simpa using (show (i.val : ℝ) ≤ j.val by exact_mod_cast h))) hc)
    size memory
  refine le_trans ?_ t
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (tail_power_le hc hα hm) hL)

end Memory

/-! ### Too little data -/

section Data

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {Θ : Type*}

/-- **What was not seen is not known.** If the state after training does not depend on fact `i`, its average address is at least its full size, with any memory. -/
public theorem size_le_loss_of_unseen (q : Θ → ∀ i, V i → ℝ) (h1 : ∀ w i, ∑ v, q w i v ≤ 1)
    (train : (∀ i, V i) → Θ) (pos : ∀ x i, 0 < q (train x) i (x i)) (i : ι) (unseen : ∀ x v, train (Function.update x i v) = train x) :
    Real.log (Fintype.card (V i)) ≤ loss q train i := by
  classical
  have hV : (0 : ℝ) < Fintype.card (V i) := by exact_mod_cast Fintype.card_pos
  have hN : (0 : ℝ) < Fintype.card (∀ i, V i) := by exact_mod_cast Fintype.card_pos
  have row : ∀ x : ∀ i, V i, Fintype.card (V i) * Real.log (Fintype.card (V i)) ≤ ∑ v, -Real.log (q (train x) i v) := fun x => by
    have p : ∀ v, 0 < q (train x) i v := fun v => by simpa [unseen] using pos (Function.update x i v) i
    have : ∑ v, (Real.log (q (train x) i v) + Real.log (Fintype.card (V i))) ≤ ∑ v, (q (train x) i v * Fintype.card (V i) - 1) :=
      sum_le_sum fun v _ => by
        rw [← Real.log_mul (p v).ne' hV.ne']; exact Real.log_le_sub_one_of_pos (mul_pos (p v) hV)
    simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    have := mul_le_mul_of_nonneg_right (h1 (train x) i) hV.le
    rw [sum_neg_distrib]; linarith
  have swap : ∑ x : ∀ i, V i, ∑ v, -Real.log (q (train x) i v) = Fintype.card (V i) * ∑ x : ∀ i, V i, -Real.log (q (train x) i (x i)) := by
    have e : ∀ F : (∀ i, V i) → V i → ℝ, (∀ x u v, F (Function.update x i u) v = F x v) →
        ∑ x : ∀ i, V i, ∑ v, F x v = Fintype.card (V i) * ∑ x : ∀ i, V i, F x (x i) := fun F hF => by
      have : ∑ y : (∀ i, V i) × V i, F y.1 y.2 = ∑ y : (∀ i, V i) × V i, F y.1 (y.1 i) := by
        refine Fintype.sum_bijective (fun y => (Function.update y.1 i y.2, y.1 i)) ?_ _ _ fun y => by simp [hF]
        exact Function.Involutive.bijective fun y => by simp
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at this
      rw [this]; simp [mul_sum]
    exact e (fun x v => -Real.log (q (train x) i v)) fun x u v => by simp only [unseen]
  have t := sum_le_sum fun x (_ : x ∈ (univ : Finset (∀ i, V i))) => row x
  rw [swap, sum_const, card_univ, nsmul_eq_mul] at t
  rw [loss, le_div_iff₀ hN]
  nlinarith

/-- The chance that `N` examples drawn with the frequencies `f` do not show fact `i`. -/
public theorem chance_unseen {f : ι → ℝ} (hf1 : ∑ i, f i = 1) {N : ℕ} (i : ι) :
    (1 - f i) ^ N = ∑ s : Fin N → ι, if ∀ j, s j ≠ i then ∏ j, f (s j) else 0 := by
  classical
  have e : ∑ k, (if k ≠ i then f k else 0) = 1 - f i := by
    rw [← hf1, ← add_sum_erase univ f (mem_univ i), add_sub_cancel_left, ← sum_filter]
    exact sum_congr (by ext k; simp) fun _ _ => rfl
  calc (1 - f i) ^ N = ∏ _j : Fin N, ∑ k, (if k ≠ i then f k else 0) := by rw [e]; simp
    _ = ∑ s : Fin N → ι, ∏ j, if s j ≠ i then f (s j) else 0 := by rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := sum_congr rfl fun s _ => by
      split_ifs with h
      · exact prod_congr rfl fun j _ => by simp [h j]
      · push Not at h
        obtain ⟨j, hj⟩ := h
        exact prod_eq_zero (mem_univ j) (by simp [hj])

/-- **Rare facts wait for data.** From `N` examples drawn with the frequencies `f`, with any memory, the average address in use is at least the sum of
`f i * (1 - f i) ^ N * log |V i|`. The state may depend on the examples and on the facts that they show. -/
public theorem data_le {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hf1 : ∑ i, f i = 1) {N : ℕ} (q : Θ → ∀ i, V i → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v)
    (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : (Fin N → ι) → (∀ i, V i) → Θ) (pos : ∀ s x i, 0 < q (train s x) i (x i))
    (seen : ∀ s x i v, (∀ j, s j ≠ i) → train s (Function.update x i v) = train s x) :
    ∑ i, f i * (1 - f i) ^ N * Real.log (Fintype.card (V i)) ≤ ∑ s : Fin N → ι, (∏ j, f (s j)) * ∑ i, f i * loss q (train s) i := by
  classical
  have miss := chance_unseen (N := N) hf1
  have l0 : ∀ s i, 0 ≤ loss q (train s) i := fun s i => div_nonneg (sum_nonneg fun x _ => neg_nonneg.2 (Real.log_nonpos (pos s x i).le
    ((single_le_sum (f := fun v => q (train s x) i v) (fun v _ => h0 _ i v) (mem_univ _)).trans (h1 _ i)))) (Nat.cast_nonneg _)
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [miss, mul_sum, sum_mul]
  refine sum_le_sum fun s _ => ?_
  have w : 0 ≤ ∏ j, f (s j) := prod_nonneg fun j _ => hf _
  split_ifs with h
  · have := size_le_loss_of_unseen q h1 (train s) (pos s) i fun x v => seen s x i v h
    calc _ = (∏ j, f (s j)) * (f i * Real.log (Fintype.card (V i))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (hf i)) w
  · rw [mul_zero, zero_mul]; exact mul_nonneg w (mul_nonneg (hf i) (l0 s i))

/-- **About half of what is rarer than `1 / (2 N)` is lost.** Each fact with `2 * N * f i ≤ 1` counts in `data_le` with at least half of its size. -/
public theorem half_le_of_rare {x : ℝ} {N : ℕ} (h : x ≤ 1) (rare : 2 * N * x ≤ 1) : 1 / 2 ≤ (1 - x) ^ N := by
  have := one_add_mul_le_pow (a := -x) (by linarith) N
  rw [← sub_eq_add_neg] at this
  linarith

/-- **A power law of use gives a power law in the data.** If the fact in place `i` is used `c * i ^ (-α)`, the bound of `data_le` after `N` examples is at least of the order `N ^ (-(α - 1) / α)`,
as long as there are more facts than about `(2 * c * N) ^ (1 / α)`. -/
public theorem data_power_law_le {K : ℕ} {c α : ℝ} (hc : 0 ≤ c) (hα : 1 < α) (hf1 : ∀ i : Fin K, c * ((i.val : ℝ) + 1) ^ (-α) ≤ 1) (N : ℕ) :
    c / 2 * ((((2 * c * N) ^ α⁻¹ + 2) ^ (1 - α) - ((K : ℝ) + 1) ^ (1 - α)) / (α - 1))
      ≤ ∑ i : Fin K, c * ((i.val : ℝ) + 1) ^ (-α) * (1 - c * ((i.val : ℝ) + 1) ^ (-α)) ^ N := by
  have a0 : 0 < α - 1 := by linarith
  have y0 : 0 ≤ (2 * c * N) ^ α⁻¹ := by positivity
  set y := (2 * c * N) ^ α⁻¹ with hy
  have t0 : ∀ i : Fin K, 0 ≤ c * ((i.val : ℝ) + 1) ^ (-α) * (1 - c * ((i.val : ℝ) + 1) ^ (-α)) ^ N := fun i =>
    mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.2 (hf1 i)) N)
  have ceil : (⌈y⌉₊ : ℝ) ≤ y + 1 := (Nat.ceil_lt_add_one y0).le
  by_cases hm : ⌈y⌉₊ ≤ K
  · calc c / 2 * (((y + 2) ^ (1 - α) - ((K : ℝ) + 1) ^ (1 - α)) / (α - 1))
        ≤ 1 / 2 * (c * ((((⌈y⌉₊ : ℝ) + 1) ^ (1 - α) - ((K : ℝ) + 1) ^ (1 - α)) / (α - 1))) := by
          have := Real.rpow_le_rpow_of_nonpos (x := (⌈y⌉₊ : ℝ) + 1) (y := y + 2) (z := 1 - α) (by positivity) (by linarith) (by linarith)
          have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_sub_right this (((K : ℝ) + 1) ^ (1 - α))) a0.le) (by positivity : 0 ≤ c / 2)
          linarith
      _ ≤ 1 / 2 * ∑ i : Fin K with ⌈y⌉₊ ≤ i.val, c * ((i.val : ℝ) + 1) ^ (-α) := mul_le_mul_of_nonneg_left (tail_power_le hc hα hm) (by norm_num)
      _ ≤ ∑ i : Fin K with ⌈y⌉₊ ≤ i.val, c * ((i.val : ℝ) + 1) ^ (-α) * (1 - c * ((i.val : ℝ) + 1) ^ (-α)) ^ N := by
          rw [mul_sum]
          refine sum_le_sum fun i hi => ?_
          have h : y ≤ (i.val : ℝ) + 1 := by
            have : (⌈y⌉₊ : ℝ) ≤ i.val := by exact_mod_cast (mem_filter.1 hi).2
            linarith [Nat.le_ceil y]
          have rare : 2 * N * (c * ((i.val : ℝ) + 1) ^ (-α)) ≤ 1 := by
            have p := Real.rpow_le_rpow y0 h (by linarith : 0 ≤ α)
            rw [hy, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith), Real.rpow_one] at p
            rw [Real.rpow_neg (by positivity), show 2 * (N : ℝ) * (c * (((i.val : ℝ) + 1) ^ α)⁻¹) = 2 * c * N / ((i.val : ℝ) + 1) ^ α by ring]
            exact (div_le_one (by positivity)).2 p
          have := mul_le_mul_of_nonneg_left (half_le_of_rare (hf1 i) rare) (by positivity : 0 ≤ c * ((i.val : ℝ) + 1) ^ (-α))
          linarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => t0 i
  · have big : (K : ℝ) + 1 ≤ y + 2 := by
      have : (K : ℝ) ≤ ⌈y⌉₊ := by exact_mod_cast (not_le.1 hm).le
      linarith
    have := Real.rpow_le_rpow_of_nonpos (z := 1 - α) (by positivity : (0 : ℝ) < (K : ℝ) + 1) big (by linarith)
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith) a0.le)).trans (sum_nonneg fun i _ => t0 i)

end Data

end AISafetyAtlas.Learning.ScalingLimits

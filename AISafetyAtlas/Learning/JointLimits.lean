module

public import AISafetyAtlas.Learning.ScalingLimits

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Too little memory and too few examples at once

`AISafetyAtlas.Learning.ScalingLimits` bounds the loss for a small memory and for few examples one at a time. Here both hold at once.

* `price_add_unseen_le`, `memory_add_data_le` -- **the two limits add up.** For every price `t`, the loss is at least the bound for the memory at this price, plus the use above `t` of the facts that the examples miss. Only the use above the price is added, because below it
  the memory bound counts the fact as lost already.
* `joint_strictly_dominates` -- the joint bound is strictly above the memory bound as soon as one fact with at least two values is used more than `t`, but not always.
* `memory_counts`, `best_price` -- **the border between data and memory.** The best price beats the data-only bound (`t = 0`) exactly if the information expected to be seen in training exceeds the memory, and the best price is where the seen information of the more frequent facts fills the memory.
* `keep_loss` -- the exact loss of the learner that keeps the facts of a set `S` that it was shown. It loses the use of the facts outside `S`, and the use of those inside that were missed.

At the price `t` that separates `S` from the other facts the two differ by at most `t` times the size of the missed facts, and by the memory that `keep` needs to mark a fact as missed.

## Scope

Independent facts, and examples drawn independently with the frequencies that also weigh the loss. The state may depend on which facts were shown and on their values.

## Provenance

It combines `memory_price_le` with the chance to miss a fact (I. J. Good, 1953).
-/

namespace AISafetyAtlas.Learning.JointLimits

open Finset WeightCapacity ScalingLimits

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

/-- **Memory and missing facts add up,** for one set of examples. If the state does not depend on the facts of `U`, the bound of `memory_price_le` at the price `t` rises by the use above `t` of these facts. -/
public theorem price_add_unseen_le {W : Type*} [Fintype W] [Nonempty W] (q : W → ∀ i, V i → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1)
    (train : (∀ i, V i) → W) (pos : ∀ x i, 0 < q (train x) i (x i)) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {t : ℝ} (ht : 0 ≤ t) (U : Finset ι)
    (unseen : ∀ i ∈ U, ∀ x v, train (Function.update x i v) = train x) :
    ∑ i, min (f i) t * Real.log (Fintype.card (V i)) - t * Real.log (Fintype.card W) + ∑ i ∈ U, max (f i - t) 0 * Real.log (Fintype.card (V i))
      ≤ ∑ i, f i * loss q train i := by
  have b := memory_price_le q h0 h1 train pos (fun i => if i ∈ U then min (f i) t else f i) (fun i => by split_ifs; exacts [le_min (hf i) ht, hf i]) ht
  have e : ∀ i, min (if i ∈ U then min (f i) t else f i) t = min (f i) t := fun i => by split_ifs <;> simp
  simp only [e] at b
  have u : ∑ i ∈ U, max (f i - t) 0 * Real.log (Fintype.card (V i)) ≤ ∑ i ∈ U, max (f i - t) 0 * loss q train i :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (size_le_loss_of_unseen q h1 train pos i (unseen i hi)) (le_max_right _ _)
  have s : ∑ i, f i * loss q train i = ∑ i, (if i ∈ U then min (f i) t else f i) * loss q train i + ∑ i ∈ U, max (f i - t) 0 * loss q train i := by
    rw [show ∑ i ∈ U, max (f i - t) 0 * loss q train i = ∑ i, if i ∈ U then max (f i - t) 0 * loss q train i else 0 by simp, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [← add_mul]; congr 1
      rcases le_total (f i) t with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    · ring
  linarith

/-- **The two limits add up.** A model with `|W|` states learns from `N` examples drawn with the frequencies `f`. For every price `t`, its mean loss is at least the bound for its memory, plus the use above the price of the facts that the
examples miss. At `t = 0` this is `data_le`; without the last sum it is `memory_price_le`. -/
public theorem memory_add_data_le {W : Type*} [Fintype W] [Nonempty W] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hf1 : ∑ i, f i = 1) {N : ℕ} (q : W → ∀ i, V i → ℝ)
    (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : (Fin N → ι) → (∀ i, V i) → W) (pos : ∀ s x i, 0 < q (train s x) i (x i))
    (seen : ∀ s x i v, (∀ j, s j ≠ i) → train s (Function.update x i v) = train s x) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, min (f i) t * Real.log (Fintype.card (V i)) - t * Real.log (Fintype.card W) + ∑ i, (1 - f i) ^ N * (max (f i - t) 0 * Real.log (Fintype.card (V i)))
      ≤ ∑ s : Fin N → ι, (∏ j, f (s j)) * ∑ i, f i * loss q (train s) i := by
  classical
  have all : ∑ s : Fin N → ι, ∏ j, f (s j) = 1 := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum]; simp [hf1]
  have avg : ∑ i, (1 - f i) ^ N * (max (f i - t) 0 * Real.log (Fintype.card (V i)))
      = ∑ s : Fin N → ι, (∏ j, f (s j)) * ∑ i with ∀ j, s j ≠ i, max (f i - t) 0 * Real.log (Fintype.card (V i)) := by
    simp only [chance_unseen (N := N) hf1, sum_mul, mul_sum, sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [avg]
  calc _ = ∑ s : Fin N → ι, (∏ j, f (s j)) * (∑ i, min (f i) t * Real.log (Fintype.card (V i)) - t * Real.log (Fintype.card W)
          + ∑ i with ∀ j, s j ≠ i, max (f i - t) 0 * Real.log (Fintype.card (V i))) := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, all, one_mul]
    _ ≤ _ := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (price_add_unseen_le q h0 h1 (train s) (pos s) hf ht _ fun i hi x v => seen s x i v (mem_filter.1 hi).2) (prod_nonneg fun j _ => hf _)

omit [DecidableEq ι] in
/-- **Few examples always add to the bound.** If one fact with at least two values is used more than `t`, but not always, the joint bound is strictly above the memory bound. `m` is the memory in nats. This compares the two bounds, not the loss of a model. -/
public theorem joint_strictly_dominates {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hf1 : ∑ i, f i = 1) (N : ℕ) (m : ℝ) {t : ℝ}
    (some : ∃ i, t < f i ∧ f i < 1 ∧ 2 ≤ Fintype.card (V i)) :
    ∑ i, min (f i) t * Real.log (Fintype.card (V i)) - t * m
      < ∑ i, min (f i) t * Real.log (Fintype.card (V i)) - t * m + ∑ i, (1 - f i) ^ N * (max (f i - t) 0 * Real.log (Fintype.card (V i))) := by
  obtain ⟨a, ta, a1, va⟩ := some
  have le1 : ∀ i, f i ≤ 1 := fun i => hf1 ▸ single_le_sum (fun i _ => hf i) (mem_univ i)
  refine lt_add_of_pos_right _ (sum_pos' (fun i _ => ?_) ⟨a, mem_univ a, ?_⟩)
  · exact mul_nonneg (pow_nonneg (sub_nonneg.2 (le1 i)) N) (mul_nonneg (le_max_right _ _) (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)))
  · refine mul_pos (pow_pos (sub_pos.2 a1) N) (mul_pos (lt_max_of_lt_left (sub_pos.2 ta)) (Real.log_pos ?_))
    exact_mod_cast va

variable (V) in
/-- The information on fact `i` that is expected to be seen in `N` examples. -/
@[expose] public noncomputable def seenInfo (f : ι → ℝ) (N : ℕ) (i : ι) : ℝ := (1 - (1 - f i) ^ N) * Real.log (Fintype.card (V i))

variable (V) in
/-- The joint bound of `memory_add_data_le` at the price `t`, for a memory of `m` nats. -/
@[expose] public noncomputable def jointBound (f : ι → ℝ) (N : ℕ) (m t : ℝ) : ℝ :=
  ∑ i, min (f i) t * Real.log (Fintype.card (V i)) - t * m + ∑ i, (1 - f i) ^ N * (max (f i - t) 0 * Real.log (Fintype.card (V i)))

omit [Fintype ι] [DecidableEq ι] in
private theorem seenInfo_nonneg {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) (N : ℕ) (i : ι) : 0 ≤ seenInfo V f N i :=
  mul_nonneg (sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 (hf1 i)) (by linarith [hf i]))) (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := V i)))

omit [DecidableEq ι] [∀ i, Nonempty (V i)] in
private theorem jointBound_sub (f : ι → ℝ) (N : ℕ) (m t t' : ℝ) :
    jointBound V f N m t' - jointBound V f N m t = ∑ i, (min (f i) t' - min (f i) t) * seenInfo V f N i - (t' - t) * m := by
  have max_eq : ∀ a b : ℝ, max (a - b) 0 = a - min a b := fun a b => by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
  have e : ∀ x, jointBound V f N m x = ∑ i, min (f i) x * seenInfo V f N i + ∑ i, f i * (1 - f i) ^ N * Real.log (Fintype.card (V i)) - x * m := fun x => by
    simp only [jointBound, seenInfo, max_eq]
    have h1 : ∑ i, min (f i) x * Real.log (Fintype.card (V i)) + ∑ i, (1 - f i) ^ N * ((f i - min (f i) x) * Real.log (Fintype.card (V i)))
        = ∑ i, min (f i) x * ((1 - (1 - f i) ^ N) * Real.log (Fintype.card (V i))) + ∑ i, f i * (1 - f i) ^ N * Real.log (Fintype.card (V i)) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    linarith
  rw [e, e]
  simp only [sub_mul, sum_sub_distrib]
  ring

omit [DecidableEq ι] in
/-- **The border between data and memory.** A positive price beats the data-only bound (`t = 0`) exactly if the information expected to be seen in training is larger than the memory `m`. -/
public theorem memory_counts {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) (N : ℕ) (m : ℝ) :
    (∃ t, 0 < t ∧ jointBound V f N m 0 < jointBound V f N m t) ↔ m < ∑ i, seenInfo V f N i := by
  classical
  have zero : ∀ i, min (f i) 0 = 0 := fun i => min_eq_right (hf i)
  constructor
  · rintro ⟨t, t0, h⟩
    have c := jointBound_sub (V := V) f N m 0 t
    simp only [zero, sub_zero] at c
    have : ∑ i, min (f i) t * seenInfo V f N i ≤ t * ∑ i, seenInfo V f N i := by
      rw [mul_sum]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (min_le_right _ _) (seenInfo_nonneg hf hf1 N i)
    by_contra! h'
    nlinarith
  · intro h
    obtain ⟨t, t0, ht⟩ : ∃ t, 0 < t ∧ ∀ i, 0 < f i → t ≤ f i := by
      let S : Finset ι := {i | 0 < f i}
      rcases S.eq_empty_or_nonempty with e | ne
      · exact ⟨1, one_pos, fun i hi => by
          have h' : i ∈ S := mem_filter.2 ⟨mem_univ i, hi⟩
          rw [e] at h'; exact absurd h' (notMem_empty i)⟩
      · obtain ⟨i, hi, least⟩ := S.exists_min_image f ne
        exact ⟨f i, (mem_filter.1 hi).2, fun k hk => least k (mem_filter.2 ⟨mem_univ k, hk⟩)⟩
    refine ⟨t, t0, ?_⟩
    have c := jointBound_sub (V := V) f N m 0 t
    simp only [zero, sub_zero] at c
    have : ∑ i, min (f i) t * seenInfo V f N i = t * ∑ i, seenInfo V f N i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rcases (hf i).eq_or_lt with e | e
      · have : seenInfo V f N i = 0 := by simp [seenInfo, ← e]
        rw [this, mul_zero, mul_zero]
      · rw [min_eq_right (ht i e)]
    rw [this] at c
    nlinarith

omit [DecidableEq ι] in
/-- **The best price.** A price `t` maximizes `jointBound` whenever the seen information of facts more frequent than `t` is at most `m`, and of facts at least as frequent as `t` is at least `m`. -/
public theorem best_price {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) {N : ℕ} {m t : ℝ}
    (above : ∑ i with t < f i, seenInfo V f N i ≤ m) (from_on : m ≤ ∑ i with t ≤ f i, seenInfo V f N i) (t' : ℝ) :
    jointBound V f N m t' ≤ jointBound V f N m t := by
  have c := jointBound_sub (V := V) f N m t t'
  have s0 := seenInfo_nonneg (V := V) hf hf1 N
  rcases le_total t t' with h | h
  · have : ∑ i, (min (f i) t' - min (f i) t) * seenInfo V f N i ≤ (t' - t) * ∑ i with t < f i, seenInfo V f N i := by
      rw [mul_sum, sum_filter]
      refine sum_le_sum fun i _ => ?_
      split_ifs with hi
      · refine mul_le_mul_of_nonneg_right ?_ (s0 i)
        rw [min_eq_right hi.le]; linarith [min_le_right (f i) t']
      · rw [min_eq_left (not_lt.1 hi), min_eq_left ((not_lt.1 hi).trans h)]; simp
    have := mul_le_mul_of_nonneg_left above (sub_nonneg.2 h)
    linarith
  · have : ∑ i, (min (f i) t' - min (f i) t) * seenInfo V f N i ≤ (t' - t) * ∑ i with t ≤ f i, seenInfo V f N i := by
      rw [mul_sum, sum_filter]
      refine sum_le_sum fun i _ => ?_
      split_ifs with hi
      · rw [min_eq_right hi, min_eq_right (h.trans hi)]
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (min_le_min_left _ h)) (s0 i)
    have := mul_le_mul_of_nonpos_left from_on (sub_nonpos.2 h)
    linarith

open Classical in
/-- Keep the facts of `S` that were shown. -/
@[expose] public noncomputable def keep (S : Finset ι) {N : ℕ} (s : Fin N → ι) (x : ∀ i, V i) (i : S) : Option (V i) := if ∃ j, s j = i then some (x i) else none

open Classical in
/-- Give back what was kept, and guess the rest. -/
@[expose] public noncomputable def tell (S : Finset ι) (w : ∀ i : S, Option (V i)) (i : ι) (v : V i) : ℝ :=
  if h : i ∈ S then (match w ⟨i, h⟩ with | none => (Fintype.card (V i) : ℝ)⁻¹ | some u => if v = u then 1 else 0) else (Fintype.card (V i) : ℝ)⁻¹

omit [Fintype ι] [∀ i, Nonempty (V i)] in
private theorem tell_keep (S : Finset ι) {N : ℕ} (s : Fin N → ι) (x : ∀ i, V i) (i : ι) :
    tell S (keep S s x) i (x i) = if i ∈ S ∧ ∃ j, s j = i then 1 else (Fintype.card (V i) : ℝ)⁻¹ := by
  classical
  by_cases h : i ∈ S <;> by_cases k : ∃ j, s j = i <;> simp [tell, keep, h, k]

/-- **How near the bound a simple learner comes.** The learner that keeps the facts of `S` that it was shown loses the use of the facts outside `S`, and of those in `S` that the examples miss. -/
public theorem keep_loss {f : ι → ℝ} (hf1 : ∑ i, f i = 1) (S : Finset ι) (N : ℕ) :
    ∑ s : Fin N → ι, (∏ j, f (s j)) * ∑ i, f i * loss (V := V) (tell S) (keep S s) i
      = ∑ i ∈ Sᶜ, f i * Real.log (Fintype.card (V i)) + ∑ i ∈ S, (1 - f i) ^ N * (f i * Real.log (Fintype.card (V i))) := by
  classical
  have all : ∑ s : Fin N → ι, ∏ j, f (s j) = 1 := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum]; simp [hf1]
  have hN : (Fintype.card (∀ i, V i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have l : ∀ (s : Fin N → ι) i, loss (V := V) (tell S) (keep S s) i = if i ∈ S ∧ ∃ j, s j = i then 0 else Real.log (Fintype.card (V i)) := fun s i => by
    simp only [loss, tell_keep]
    split_ifs
    · simp
    · rw [Real.log_inv, neg_neg, sum_const, card_univ, nsmul_eq_mul]; field_simp
  simp only [l, mul_sum]
  rw [sum_comm, ← sum_add_sum_compl S, add_comm]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    simp only [mem_compl.1 hi, false_and, if_false, ← sum_mul, all, one_mul]
  · refine sum_congr rfl fun i hi => ?_
    rw [chance_unseen hf1, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    by_cases k : ∃ j, s j = i
    · have : ¬ ∀ j, s j ≠ i := fun h => k.elim h
      simp [hi, this]
    · have : ∀ j, s j ≠ i := fun j h => k ⟨j, h⟩
      simp [this]

end AISafetyAtlas.Learning.JointLimits

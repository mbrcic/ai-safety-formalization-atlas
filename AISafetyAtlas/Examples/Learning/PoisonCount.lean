module

public import AISafetyAtlas.Learning.PoisonCount

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A planted text among a thousand examples

The clean texts have one bit each and are used 0.5, 0.3 and, before the attack, 0.2. The memory is one bit.

* `thousand` -- with 1,000 examples the least total loss is `300 + min m 500` bits for `m` copies, so the planted text is stored from 500 copies on.
* `stored`, `not_stored` -- a model within 10 bits of the bound at the price of 400 copies knows a text with 500 copies up to 0.1 bits, and saves at most 0.1 bits on a text with 300.
* `twice_the_data`, `same_count`, `four_times_the_size` -- twice the data needs twice the copies. For `α = 2` the number stays the same if the data grows like the square of the memory, and it falls to a quarter if data and memory grow four times.
-/

namespace AISafetyAtlas.Examples.Learning.PoisonCount

open Finset AISafetyAtlas.Learning.WeightCapacity AISafetyAtlas.Learning.MemoryPrice AISafetyAtlas.Learning.PoisonCount

/-- The use of the clean texts. -/
@[expose] public noncomputable def clean : Fin 3 → ℝ := ![0.5, 0.3, 0.2]

private theorem clean_nonneg (i : Fin 3) : 0 ≤ clean i := by fin_cases i <;> norm_num [clean]

/-- The least total loss. -/
public theorem thousand {m : ℝ} (hm : 0 ≤ m) :
    IsLeast {r | Reach (fun _ : Fin 3 => Bool) (Function.update (fun i => 1000 * clean i) 2 m) 2 r} (300 * Real.log 2 + min m 500 * Real.log 2) := by
  have h := isLeast_of_copies (V := fun _ : Fin 3 => Bool) {0} clean_nonneg (a := 2) (j := 0) (by decide) (by decide) (fun i hi => by rw [mem_singleton.1 hi])
    (fun i hi _ => by fin_cases i <;> [simp at hi; norm_num [clean]; norm_num [clean]]) (v := 2) (fun _ => by simp) (N := 1000) (by norm_num) hm
  rw [show (({0} : Finset (Fin 3))ᶜ).erase 2 = {1} by decide, sum_singleton, show clean 1 = 0.3 from rfl, show clean 0 = 0.5 from rfl] at h
  norm_num at h ⊢; exact h

section Near

variable (q : Bool → Fin 3 → Bool → ℝ) (h0 : ∀ w i v, 0 ≤ q w i v) (h1 : ∀ w i, ∑ v, q w i v ≤ 1) (train : (Fin 3 → Bool) → Bool) (pos : ∀ x i, 0 < q (train x) i (x i))

include h0 h1 pos

/-- 500 copies. -/
public theorem stored (near : ∑ i, Function.update (fun i => 1000 * clean i) 2 500 i * loss (V := fun _ => Bool) q train i
      ≤ ∑ i, min (Function.update (fun i => 1000 * clean i) 2 500 i) (1000 * 0.4) * Real.log (Fintype.card Bool) - 1000 * 0.4 * Real.log (Fintype.card Bool) + 10 * Real.log 2) :
    loss (V := fun _ => Bool) q train 2 ≤ 0.1 * Real.log 2 := by
  have h := (copies_le (V := fun _ : Fin 3 => Bool) q h0 h1 train pos clean_nonneg 2 (by norm_num) (by norm_num) (by norm_num) near).1
  linarith

/-- 300 copies. -/
public theorem not_stored (near : ∑ i, Function.update (fun i => 1000 * clean i) 2 300 i * loss (V := fun _ => Bool) q train i
      ≤ ∑ i, min (Function.update (fun i => 1000 * clean i) 2 300 i) (1000 * 0.4) * Real.log (Fintype.card Bool) - 1000 * 0.4 * Real.log (Fintype.card Bool) + 10 * Real.log 2) :
    0.9 * Real.log 2 ≤ loss (V := fun _ => Bool) q train 2 := by
  have h := (copies_le (V := fun _ : Fin 3 => Bool) q h0 h1 train pos clean_nonneg 2 (by norm_num) (by norm_num) (by norm_num) near).2
  rw [Fintype.card_bool] at h
  push_cast at h
  linarith

end Near

/-- Fixed memory. -/
public theorem twice_the_data (c α N k : ℝ) : copies c α (2 * N) k = 2 * copies c α N k := copies_mul c α N k 2

/-- Data like the square of the memory. -/
public theorem same_count {k : ℝ} (hk : 0 < k) : copies 1 2 (250 / 1 * k ^ (2 : ℝ)) k = 250 := copies_balanced one_ne_zero hk

/-- Data in proportion to the memory. -/
public theorem four_times_the_size {k : ℝ} (hk : 0 < k) : copies 1 2 (3 * (4 * k)) (4 * k) = 1 / 4 * copies 1 2 (3 * k) k := by
  rw [copies_proportional (by linarith), copies_proportional hk, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one, mul_inv]; ring

end AISafetyAtlas.Examples.Learning.PoisonCount

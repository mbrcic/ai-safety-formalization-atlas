module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Minimal

import Mathlib.Order.WellFounded
import Mathlib.Tactic

/-!
# How likely can harm from shared failures be?

Several parts can fail: layers of a defence, suppliers of a fallback, delegates who should pass on a stop. For each part `i` the rate `p i` of its failure is
known, but not how the failures go together. Some sets of failures are bad, and each set that contains a bad one is bad. How likely is a bad outcome at worst?

* `worst_risk_iff` -- **the worst chance is a packing of the smallest bad sets:** give each smallest bad set some chance, so that all together have at most 1,
  and the sets that contain part `i` at most `p i`. The largest total is the worst chance. No law of the failures does worse, and the rates are met
  exactly.
* `price_le` -- a bound from prices: if each bad set costs at least 1, no law has a larger chance of a bad outcome than the cost of the rates. With the price 1
  for each part this is the usual union bound.
* `less_on_average_more_risk` -- **the design that loses less on average can have the higher worst chance of any loss.** One supplier for two tasks that fails
  at 8 percent: at worst 0.16 tasks are lost on average, and with a chance of 8 percent any is. Three suppliers for one task each that fail at 6 percent: at worst
  0.12 tasks, but any is lost with a chance of up to 9 percent.

To find the worst case it is enough to list the smallest sets of failures that do harm.

## Scope

* **The last example is no advice for a single supplier.** Its 8 percent are certain. The 9 percent of the three need failures that come exactly in pairs; the
  chance is 1 percent if the three fail independently, and 6 percent if they always fail together.
* Nothing at all is known about how the failures go together. Any such knowledge can lower the worst case.
* In the example the number of lost tasks is given as `2 * #A` and `#A - 1`, and not derived from an assignment of tasks.
* The number of smallest bad sets can grow exponentially with the number of parts. How to find them fast is not treated.
* That the best price bound equals the largest packing is the duality of linear programs. It is not proved here, and not needed for `worst_risk_iff`.

## Provenance

Worst cases of this kind are an old subject: G. Boole; T. Hailperin (1965). Smallest bad sets are the cut sets of reliability theory, which G. Molnar,
*Reliability theory for AI control* (arXiv:2609.26419, 2026), applies to AI control. No novelty is claimed.
-/

namespace AISafetyAtlas.Oversight.WorstRisk

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A law of the failures with the rates `p`. -/
public structure Law (p : ι → ℝ) where
  /-- The chance that exactly these parts fail. -/
  w : Finset ι → ℝ
  nonneg : ∀ A, 0 ≤ w A
  total : ∑ A, w A = 1
  rate : ∀ i, ∑ A, (if i ∈ A then w A else 0) = p i

/-- A packing of the smallest bad sets: chances for them that respect the rates and have a total of at most 1. -/
public structure Packing (p : ι → ℝ) (Bad : Finset (Finset ι)) where
  /-- The chance given to a set. -/
  y : Finset ι → ℝ
  nonneg : ∀ A, 0 ≤ y A
  smallest : ∀ A, y A ≠ 0 → Minimal (· ∈ Bad) A
  total : ∑ A, y A ≤ 1
  rate : ∀ i, ∑ A, (if i ∈ A then y A else 0) ≤ p i

/-- Moving the chance of each set to another set: how sums change. -/
private theorem sum_push (w : Finset ι → ℝ) (μ : Finset ι → Finset ι) (g : Finset ι → ℝ) :
    ∑ B, (∑ A, if μ A = B then w A else 0) * g B = ∑ A, w A * g (μ A) := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq univ (μ A)]; simp

/-- The rate of a part can be raised to any larger value, without a change of the other rates and without less risk. -/
private theorem raise {w : Finset ι → ℝ} (w0 : ∀ A, 0 ≤ w A) (w1 : ∑ A, w A = 1) {Bad : Finset (Finset ι)} (up : ∀ A ∈ Bad, ∀ B, A ⊆ B → B ∈ Bad) (i : ι)
    {q : ℝ} (hq : ∑ A, w A * (if i ∈ A then 1 else 0) ≤ q) (q1 : q ≤ 1) : ∃ w' : Finset ι → ℝ, (∀ A, 0 ≤ w' A) ∧ ∑ A, w' A = 1 ∧
      ∑ A, w' A * (if i ∈ A then 1 else 0) = q ∧
      (∀ j ≠ i, ∑ A, w' A * (if j ∈ A then 1 else 0) = ∑ A, w A * (if j ∈ A then 1 else 0)) ∧
      ∑ A, w A * (if A ∈ Bad then 1 else 0) ≤ ∑ A, w' A * (if A ∈ Bad then 1 else 0) := by
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ A, w A * (if i ∈ A then (1 : ℝ) else 0) := ⟨_, rfl⟩
  rw [← hx] at hq
  rcases (hq.trans q1).eq_or_lt with h | h
  · exact ⟨w, w0, w1, by rw [← hx]; linarith, fun _ _ => rfl, le_rfl⟩
  · have d : 0 < 1 - x := by linarith
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = (q - x) / (1 - x) := ⟨_, rfl⟩
    have t0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg (by linarith) d.le
    have t1 : θ ≤ 1 := by rw [hθ, div_le_one d]; linarith
    have te : θ * (1 - x) = q - x := by rw [hθ]; field_simp
    have sum (g : Finset ι → ℝ) : ∑ B, ((1 - θ) * w B + θ * ∑ A, if insert i A = B then w A else 0) * g B =
        ∑ A, w A * ((1 - θ) * g A + θ * g (insert i A)) := by
      have h := sum_push w (insert i) g
      calc _ = (1 - θ) * ∑ B, w B * g B + θ * ∑ B, (∑ A, if insert i A = B then w A else 0) * g B := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun B _ => by ring
        _ = _ := by rw [h, mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun B _ => by ring
    refine ⟨fun B => (1 - θ) * w B + θ * ∑ A, if insert i A = B then w A else 0, fun B => ?_, ?_, ?_, fun j hj => ?_, ?_⟩
    · refine add_nonneg (mul_nonneg (by linarith) (w0 B)) (mul_nonneg t0 (sum_nonneg fun A _ => ?_))
      split_ifs; exacts [w0 A, le_rfl]
    · have := sum fun _ => 1
      simp only [mul_one] at this
      rw [this]
      exact Eq.trans (sum_congr rfl fun A _ => by ring) w1
    · rw [sum]
      calc _ = (1 - θ) * ∑ A, w A * (if i ∈ A then (1 : ℝ) else 0) + θ * ∑ A, w A := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun A _ => by rw [if_pos (mem_insert_self i A)]; ring
        _ = q := by rw [← hx, w1]; linarith
    · rw [sum]
      refine sum_congr rfl fun A _ => ?_
      have : j ∈ insert i A ↔ j ∈ A := by simp [hj]
      simp only [this]; ring
    · rw [sum]
      refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (w0 A)
      by_cases hA : A ∈ Bad
      · rw [if_pos hA, if_pos (up A hA _ (subset_insert i A))]; linarith
      · rw [if_neg hA]; split_ifs <;> linarith

/-- All rates can be raised to their values. -/
private theorem raise_all {p : ι → ℝ} (p1 : ∀ i, p i ≤ 1) {Bad : Finset (Finset ι)} (up : ∀ A ∈ Bad, ∀ B, A ⊆ B → B ∈ Bad) {w : Finset ι → ℝ}
    (w0 : ∀ A, 0 ≤ w A) (w1 : ∑ A, w A = 1) (hw : ∀ i, ∑ A, w A * (if i ∈ A then 1 else 0) ≤ p i) (s : Finset ι) :
    ∃ w' : Finset ι → ℝ, (∀ A, 0 ≤ w' A) ∧ ∑ A, w' A = 1 ∧ (∀ i ∈ s, ∑ A, w' A * (if i ∈ A then 1 else 0) = p i) ∧
      (∀ i, ∑ A, w' A * (if i ∈ A then 1 else 0) ≤ p i) ∧
      ∑ A, w A * (if A ∈ Bad then 1 else 0) ≤ ∑ A, w' A * (if A ∈ Bad then 1 else 0) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨w, w0, w1, by simp, hw, le_rfl⟩
  | insert i s _ ih =>
    obtain ⟨u, u0, u1, us, ule, ur⟩ := ih
    obtain ⟨u', a, b, c, d, e⟩ := raise u0 u1 up i (ule i) (p1 i)
    refine ⟨u', a, b, fun j hj => ?_, fun j => ?_, ur.trans e⟩
    · by_cases h : j = i
      · rw [h]; exact c
      · rw [d j h]; exact us j ((mem_insert.1 hj).resolve_left h)
    · by_cases h : j = i
      · rw [h]; exact c.le
      · rw [d j h]; exact ule j

/-- **The worst chance of a bad outcome is the largest packing of the smallest bad sets.** -/
public theorem worst_risk_iff {p : ι → ℝ} (p1 : ∀ i, p i ≤ 1) {Bad : Finset (Finset ι)} (up : ∀ A ∈ Bad, ∀ B, A ⊆ B → B ∈ Bad) (v : ℝ) :
    (∃ L : Law p, v ≤ ∑ A ∈ Bad, L.w A) ↔ ∃ Y : Packing p Bad, v ≤ ∑ A, Y.y A := by
  constructor
  · rintro ⟨L, hv⟩
    have small : ∀ A, ∃ B, A ∈ Bad → B ⊆ A ∧ Minimal (· ∈ Bad) B := fun A => by
      by_cases hA : A ∈ Bad
      · obtain ⟨B, h1, h2⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ Bad) A hA
        exact ⟨B, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨A, fun h => absurd h hA⟩
    choose μ hμ using small
    have z0 : ∀ A, 0 ≤ if A ∈ Bad then L.w A else 0 := fun A => by split_ifs; exacts [L.nonneg A, le_rfl]
    have tot : ∑ B, (∑ A, if μ A = B then (if A ∈ Bad then L.w A else 0) else 0) = ∑ A ∈ Bad, L.w A := by
      have := sum_push (fun A => if A ∈ Bad then L.w A else 0) μ fun _ => 1
      simp only [mul_one] at this
      rw [this, ← sum_filter]; simp
    refine ⟨⟨fun B => ∑ A, if μ A = B then (if A ∈ Bad then L.w A else 0) else 0, fun B => ?_, fun B hB => ?_, ?_, fun i => ?_⟩, hv.trans tot.ge⟩
    · exact sum_nonneg fun A _ => by split_ifs; exacts [L.nonneg A, le_rfl, le_rfl]
    · obtain ⟨A, -, hA⟩ := exists_ne_zero_of_sum_ne_zero hB
      by_cases h1 : μ A = B
      · by_cases h2 : A ∈ Bad
        · exact h1 ▸ (hμ A h2).2
        · simp [h2] at hA
      · simp [h1] at hA
    · rw [tot, ← L.total]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun A _ _ => L.nonneg A
    · have := sum_push (fun A => if A ∈ Bad then L.w A else 0) μ fun B => if i ∈ B then 1 else 0
      simp only [mul_ite, mul_one, mul_zero] at this
      rw [this, ← L.rate i]
      refine sum_le_sum fun A _ => ?_
      by_cases h2 : A ∈ Bad
      · by_cases h3 : i ∈ μ A
        · rw [if_pos h3, if_pos h2, if_pos ((hμ A h2).1 h3)]
        · rw [if_neg h3]; split_ifs; exacts [L.nonneg A, le_rfl]
      · have := L.nonneg A
        simp only [h2, if_false, ite_self]; split_ifs <;> linarith
  · rintro ⟨Y, hv⟩
    have bad : ∀ A, Y.y A * (if A ∈ Bad then 1 else 0) = Y.y A := fun A => by
      by_cases h : Y.y A = 0
      · rw [h, zero_mul]
      · rw [if_pos (Y.smallest A h).1, mul_one]
    -- what the packing leaves over goes to the case in which nothing fails
    have sum (g : Finset ι → ℝ) : ∑ A, (Y.y A + if A = ∅ then 1 - ∑ B, Y.y B else 0) * g A = ∑ A, Y.y A * g A + (1 - ∑ B, Y.y B) * g ∅ := by
      simp only [add_mul, sum_add_distrib, ite_mul, zero_mul]
      rw [sum_ite_eq' univ ∅]; simp
    have rest : 0 ≤ 1 - ∑ B, Y.y B := by linarith [Y.total]
    obtain ⟨w, w0, w1, wr, -, wv⟩ := raise_all p1 up (w := fun A => Y.y A + if A = ∅ then 1 - ∑ B, Y.y B else 0)
      (fun A => add_nonneg (Y.nonneg A) (by split_ifs; exacts [rest, le_rfl])) (by simpa using sum fun _ => 1)
      (fun i => by
        rw [sum]
        have := Y.rate i
        simpa using this) univ
    refine ⟨⟨w, w0, w1, fun i => ?_⟩, ?_⟩
    · have := wr i (mem_univ i)
      simpa using this
    · rw [sum] at wv
      simp only [bad] at wv
      have e : ∑ A, w A * (if A ∈ Bad then (1 : ℝ) else 0) = ∑ A ∈ Bad, w A := by simp
      rw [e] at wv
      have : 0 ≤ (1 - ∑ B, Y.y B) * (if ∅ ∈ Bad then (1 : ℝ) else 0) := mul_nonneg rest (by split_ifs <;> norm_num)
      show v ≤ ∑ A ∈ Bad, w A
      linarith

/-- The mean cost of the failures is the cost of the rates. -/
private theorem mean_cost {p : ι → ℝ} (L : Law p) (c : ι → ℝ) : ∑ A, L.w A * ∑ i ∈ A, c i = ∑ i, c i * p i := by
  have e : ∀ A : Finset ι, ∑ i ∈ A, c i = ∑ i, if i ∈ A then c i else 0 := fun A => by simp
  simp only [e, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← L.rate i, mul_sum]
  exact sum_congr rfl fun A _ => by split_ifs <;> ring

/-- **Prices bound the risk.** If each bad set costs at least 1, a bad outcome is at most as likely as the cost of the rates. -/
public theorem price_le {p : ι → ℝ} (L : Law p) {Bad : Finset (Finset ι)} {c₀ : ℝ} {c : ι → ℝ} (h₀ : 0 ≤ c₀) (h : ∀ i, 0 ≤ c i)
    (cost : ∀ A ∈ Bad, 1 ≤ c₀ + ∑ i ∈ A, c i) : ∑ A ∈ Bad, L.w A ≤ c₀ + ∑ i, c i * p i := by
  calc _ ≤ ∑ A ∈ Bad, L.w A * (c₀ + ∑ i ∈ A, c i) := sum_le_sum fun A hA => le_mul_of_one_le_right (L.nonneg A) (cost A hA)
    _ ≤ ∑ A, L.w A * (c₀ + ∑ i ∈ A, c i) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun A _ _ =>
        mul_nonneg (L.nonneg A) (add_nonneg h₀ (sum_nonneg fun i _ => h i))
    _ = _ := by simp only [mul_add, sum_add_distrib]; rw [mean_cost, ← sum_mul, L.total, one_mul]

/-- **Less loss on average, and more risk.** First design: one supplier for both tasks, out at the rate 8%. Second design: three suppliers for one
task each, out at the rate 6%, so `#A - 1` tasks are lost if the suppliers `A` are out. The worst mean loss falls from 0.16 to 0.12 tasks, and
the worst chance that any task is lost rises from 8% to 9%. -/
public theorem less_on_average_more_risk :
    (∀ L : Law (fun _ : Fin 1 => (8 / 100 : ℝ)), ∑ A, L.w A * (2 * #A : ℕ) = 16 / 100 ∧ ∑ A with 0 < 2 * #A, L.w A = 8 / 100) ∧
    (∀ L : Law (fun _ : Fin 3 => (6 / 100 : ℝ)), ∑ A, L.w A * (#A - 1 : ℕ) ≤ 12 / 100 ∧ ∑ A with 0 < #A - 1, L.w A ≤ 9 / 100) ∧
    ∃ L : Law (fun _ : Fin 3 => (6 / 100 : ℝ)), ∑ A with 0 < #A - 1, L.w A = 9 / 100 := by
  refine ⟨fun L => ⟨?_, ?_⟩, fun L => ⟨?_, ?_⟩, ?_⟩
  · have := mean_cost L fun _ => 2
    simp only [sum_const, nsmul_eq_mul, univ_unique] at this
    calc _ = ∑ A, L.w A * (#A * 2) := sum_congr rfl fun A _ => by push_cast; ring
      _ = _ := by rw [this]; norm_num
  · rw [sum_filter]
    refine Eq.trans (sum_congr rfl fun A _ => ?_) (L.rate 0)
    have : 0 < 2 * #A ↔ 0 ∈ A := by revert A; decide
    simp only [this]
  · have := mean_cost L fun _ => 2 / 3
    simp only [sum_const, nsmul_eq_mul] at this
    calc _ ≤ ∑ A, L.w A * (#A * (2 / 3)) := sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (by
            have h3 : #A ≤ 3 := by simpa using card_le_univ A
            interval_cases #A <;> norm_num) (L.nonneg A)
      _ = _ := by rw [this]; norm_num
  · have := price_le L (Bad := univ.filter fun A => 0 < #A - 1) (c₀ := 0) (c := fun _ => 1 / 2) le_rfl (fun _ => by norm_num) fun A hA => by
      have h2 : 2 ≤ #A := by have := (mem_filter.1 hA).2; omega
      have : (2 : ℝ) ≤ #A := by exact_mod_cast h2
      simp only [sum_const, nsmul_eq_mul]; linarith
    refine this.trans ?_
    simp; norm_num
  · have all : (univ : Finset (Finset (Fin 3))) = {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
    have sum (g : Finset (Fin 3) → ℝ) : ∑ A, g A = g ∅ + g {0} + g {1} + g {2} + g {0, 1} + g {0, 2} + g {1, 2} + g {0, 1, 2} := by
      rw [all, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
        sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
    have k1 : #({0, 1} : Finset (Fin 3)) = 2 := by decide
    have k2 : #({0, 2} : Finset (Fin 3)) = 2 := by decide
    have k3 : #({1, 2} : Finset (Fin 3)) = 2 := by decide
    have k4 : #({0, 1, 2} : Finset (Fin 3)) = 3 := by decide
    refine ⟨⟨fun A => if #A = 2 then 3 / 100 else if #A = 0 then 91 / 100 else 0, fun A => by split_ifs <;> norm_num, ?_, fun i => ?_⟩, ?_⟩
    · rw [sum]; simp only [k1, k2, k3, k4, card_empty, card_singleton]; norm_num
    · rw [sum]; simp only [k1, k2, k3, k4, card_empty, card_singleton]; fin_cases i <;> simp (decide := true) <;> norm_num
    · rw [sum_filter, sum]; simp only [k1, k2, k3, k4, card_empty, card_singleton]; norm_num

end AISafetyAtlas.Oversight.WorstRisk

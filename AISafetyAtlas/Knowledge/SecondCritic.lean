module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# What is a second AI critic worth?

One step of an argument is wrong, and nobody knows which. AI critics each name a step, and then a person checks one step. It is measured how often each critic names
the right step, but not how their mistakes go together. How likely can it be guaranteed that the person checks the wrong step?

* `second_adds_nothing` -- **a second critic of the ordinary kind adds nothing.** Critic one is right with the chance `a`, critic two with `b ≤ a`, and each spreads its
  mistakes evenly. Then the mistakes can go together in such a way that no use of both reports does better than `a`: the second critic is a noisy echo of the first.
* `follow_first` -- to follow the better critic alone gives `a` in any case. So `a` is exactly what can be guaranteed.
* `echo` -- the general reason: if the second report could have been made from the first one, then in the worst case it was.
* `two_checks_mean` -- **if two steps can be checked and both critics are right with the chance `a`, a second critic can be worth it:** a lower limit for a simple rule depends on
  how often the two name the same step, and this can be counted without knowing the right step. Compare it with `a + (1 - a) / (N - 1)`, which one critic gives with a second check of
  any other step. `two_checks` is the same for one given wrong step.
* `different_questions` -- **critics that answer different questions can be worth much more.** With four steps, one critic says in which half the wrong step is and the
  other whether its number is odd. Each alone guarantees one half, and both together always find it.

So two accuracy numbers do not show that a pair is better than its better member. Count how often the critics agree, or give them different questions.

## Scope

* This is about what can be guaranteed when nothing is known about common mistakes. If it is known how the mistakes go together, two critics can be better than one. With one check
  and independent mistakes they are not, and the better critic is again as good as both (not proved here).
* `two_checks` is a lower limit for one simple rule. Better rules are not excluded.
* Evenly spread mistakes matter for `second_adds_nothing`. With uneven ones a pair can guarantee more. Only two critics are treated.
* There is exactly one wrong step, and a check of a step always shows whether it is wrong.
* `different_questions` is for critics that are always right.

## Provenance

The proof is the comparison of experiments of D. Blackwell (*Equivalent comparisons of experiments*, 1953, Theorems 8 and 10). For two states and two actions, H. de Oliveira, Y. Ishii and X. Lin (*Robust aggregation of correlated information*,
arXiv:2106.00088) prove that to use only the best source is best in the worst case, for any sources. No novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.SecondCritic

open Finset

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]

/-- The reports of two critics: if step `i` is wrong they say `x` and `y` with the chance `J i x y`. Each critic alone has its measured law. -/
public structure Pair (one : I → X → ℝ) (two : I → Y → ℝ) where
  /-- The chance of both reports. -/
  J : I → X → Y → ℝ
  nonneg : ∀ i x y, 0 ≤ J i x y
  left : ∀ i x, ∑ y, J i x y = one i x
  right : ∀ i y, ∑ x, J i x y = two i y

/-- A way to use the reports: after `x` and `y` the person checks step `i` with the chance `d x y i`, and checks one step in all. -/
@[expose] public def IsRule (d : X → Y → I → ℝ) : Prop := (∀ x y i, 0 ≤ d x y i) ∧ ∀ x y, ∑ i, d x y i = 1

/-- The chance that the person checks the wrong step, if this is `i`. -/
@[expose] public def Pair.hit {one : I → X → ℝ} {two : I → Y → ℝ} (P : Pair one two) (d : X → Y → I → ℝ) (i : I) : ℝ := ∑ x, ∑ y, P.J i x y * d x y i

/-- A critic who names the wrong step with the chance `a` and each other step equally often. -/
@[expose] public noncomputable def critic (N : ℕ) (a : ℝ) (i x : Fin N) : ℝ := if x = i then a else (1 - a) / (N - 1)

/-- **An echo adds nothing.** If the second report can be made from the first one by the chances `G x y`, then there is a pair with the measured laws for which
every rule hits some wrong step with at most the chance `c`, where `c` bounds the chances of the first critic and there are as many steps as reports. -/
public theorem echo [Nonempty I] {one : I → X → ℝ} {two : I → Y → ℝ} (pos : ∀ i x, 0 ≤ one i x) {G : X → Y → ℝ} (G0 : ∀ x y, 0 ≤ G x y)
    (G1 : ∀ x, ∑ y, G x y = 1) (made : ∀ i y, ∑ x, one i x * G x y = two i y) {c : ℝ} (top : ∀ i x, one i x ≤ c) (same : Fintype.card X = Fintype.card I) :
    ∃ P : Pair one two, ∀ d, IsRule d → ∃ i, P.hit d i ≤ c := by
  refine ⟨⟨fun i x y => one i x * G x y, fun i x y => mul_nonneg (pos i x) (G0 x y), fun i x => by rw [← mul_sum, G1, mul_one], made⟩, fun d hd => ?_⟩
  by_contra hn
  push Not at hn
  have lt := sum_lt_sum_of_nonempty (s := (univ : Finset I)) univ_nonempty fun i _ => hn i
  refine absurd lt (not_lt.2 ?_)
  calc ∑ i, ∑ x, ∑ y, one i x * G x y * d x y i ≤ ∑ i, ∑ x, ∑ y, c * (G x y * d x y i) :=
        sum_le_sum fun i _ => sum_le_sum fun x _ => sum_le_sum fun y _ => by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (top i x) (mul_nonneg (G0 x y) (hd.1 x y i))
    _ = ∑ x, ∑ y, c * (G x y * ∑ i, d x y i) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y _ => by rw [mul_sum, mul_sum]
    _ = ∑ x : X, c := sum_congr rfl fun x _ => by
        rw [← mul_sum, sum_congr rfl fun y _ => by rw [hd.2 x y, mul_one], G1, mul_one]
    _ = ∑ i : I, c := by rw [sum_const, sum_const, card_univ, card_univ, same]

/-- **A second critic of the ordinary kind adds nothing** to what can be guaranteed. -/
public theorem second_adds_nothing {N : ℕ} (two : 2 ≤ N) {a b : ℝ} (guess : 1 / N ≤ b) (ba : b ≤ a) (a1 : a ≤ 1) :
    ∃ P : Pair (critic N a) (critic N b), ∀ d, IsRule d → ∃ i, P.hit d i ≤ a := by
  have n2 : (2 : ℝ) ≤ N := by exact_mod_cast two
  have n0 : (0 : ℝ) < N := by linarith
  have n1 : (0 : ℝ) < N - 1 := by linarith
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have a0 : 1 / (N : ℝ) ≤ a := guess.trans ba
  -- the second critic repeats the first one with the chance `u` and guesses blindly otherwise
  obtain ⟨u, u0, u1, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ u * (a - 1 / N) = b - 1 / N := by
    rcases a0.eq_or_lt with h | h
    · exact ⟨1, zero_le_one, le_rfl, by linarith⟩
    · have d : 0 < a - 1 / N := sub_pos.2 h
      exact ⟨(b - 1 / N) / (a - 1 / N), div_nonneg (by linarith) d.le, (div_le_one d).2 (by linarith), div_mul_cancel₀ _ d.ne'⟩
  have hb : u * a + (1 - u) / N = b := by linear_combination hu
  have mass : ∀ i, ∑ x, critic N a i x = 1 := fun i => by
    have e : ∀ x, critic N a i x = (1 - a) / (N - 1) + if x = i then a - (1 - a) / (N - 1) else 0 := fun x => by rw [critic]; split_ifs <;> ring
    simp only [e, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true]
    field_simp; ring
  refine echo (G := fun x y => (if y = x then u else 0) + (1 - u) / N) (fun i x => ?_) (fun x y => ?_) (fun x => ?_) (fun i y => ?_) (fun i x => ?_) rfl
  · rw [critic]; split_ifs
    · exact le_trans (by positivity) a0
    · exact div_nonneg (by linarith) n1.le
  · exact add_nonneg (by split_ifs <;> linarith) (div_nonneg (by linarith) n0.le)
  · simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true]
    field_simp; ring
  · simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
    rw [← sum_mul, mass, one_mul, critic, critic]
    split_ifs
    · linarith
    · rw [← hb]; field_simp; ring
  · rw [critic]; split_ifs
    · exact le_rfl
    · rw [div_le_iff₀ n1]
      rw [div_le_iff₀ n0] at a0
      linarith

/-- To check the step that the first critic names hits the wrong step with the chance `a`, whatever the second one says. -/
public theorem follow_first {N : ℕ} {a : ℝ} {other : Fin N → Y → ℝ} (P : Pair (critic N a) other) :
    IsRule (fun (x : Fin N) (_ : Y) i => if i = x then (1 : ℝ) else 0) ∧ ∀ i, P.hit (fun x _ i => if i = x then 1 else 0) i = a := by
  refine ⟨⟨fun x _ i => by dsimp only; split_ifs <;> norm_num, fun x _ => by simp⟩, fun i => ?_⟩
  calc _ = ∑ x, critic N a i x * if i = x then 1 else 0 := sum_congr rfl fun x _ => by rw [← sum_mul, P.left]
    _ = a := by simp [critic]

/-- The critic who says whether the wrong step is in the second half of four steps. -/
@[expose] public def half (i : Fin 4) (x : Bool) : ℝ := if x = decide (2 ≤ i.val) then 1 else 0

/-- The critic who says whether the number of the wrong step is odd. -/
@[expose] public def odd (i : Fin 4) (y : Bool) : ℝ := if y = decide (i.val % 2 = 1) then 1 else 0

/-- **Critics with different questions.** Together they always find the wrong step. With one of them alone each rule misses some wrong step at least half of
the time. -/
public theorem different_questions : (∃ d : Bool → Bool → Fin 4 → ℝ, IsRule d ∧ ∀ (P : Pair half odd) (i), P.hit d i = 1) ∧
    (∀ d : Bool → Fin 4 → ℝ, (∀ x i, 0 ≤ d x i) → (∀ x, ∑ i, d x i = 1) → ∃ i, ∑ x, half i x * d x i ≤ 1 / 2) ∧
    ∀ d : Bool → Fin 4 → ℝ, (∀ y i, 0 ≤ d y i) → (∀ y, ∑ i, d y i = 1) → ∃ i, ∑ y, odd i y * d y i ≤ 1 / 2 := by
  refine ⟨⟨fun x y i => if x = decide (2 ≤ i.val) ∧ y = decide (i.val % 2 = 1) then 1 else 0, ⟨fun x y i => by dsimp only; split_ifs <;> norm_num, fun x y => ?_⟩,
    fun P i => ?_⟩, fun d d0 d1 => ?_, fun d d0 d1 => ?_⟩
  · cases x <;> cases y <;> simp <;> decide
  · have L := P.left i
    have R := P.right i
    have L1 := L (!decide (2 ≤ i.val))
    have L2 := L (decide (2 ≤ i.val))
    have R1 := R (!decide (i.val % 2 = 1))
    have n := P.nonneg i
    simp only [Pair.hit, Fintype.sum_bool, half, odd] at *
    generalize decide (2 ≤ i.val) = s at *
    generalize decide (i.val % 2 = 1) = t at *
    have n1 := n true true; have n2 := n true false; have n3 := n false true; have n4 := n false false
    cases s <;> cases t <;> simp at * <;> linarith
  · by_contra hn
    push Not at hn
    have h0 := hn 0; have h1 := hn 1
    have s := d1 false
    have a2 := d0 false 2; have a3 := d0 false 3
    simp [half] at h0 h1
    rw [Fin.sum_univ_four] at s
    linarith
  · by_contra hn
    push Not at hn
    have h0 := hn 0; have h2 := hn 2
    have s := d1 false
    have a1 := d0 false 1; have a3 := d0 false 3
    simp [odd] at h0 h2
    rw [Fin.sum_univ_four] at s
    linarith

/-- The chance to find the wrong step `i` with TWO checks: of both named steps if the critics differ, and else of the common one and of another one at random. -/
@[expose] public noncomputable def Pair.hitTwo {N : ℕ} {one two : Fin N → Fin N → ℝ} (P : Pair one two) (i : Fin N) : ℝ :=
  ∑ x, ∑ y, P.J i x y * if x = i ∨ y = i then 1 else if x = y then 1 / ((N : ℝ) - 1) else 0

/-- **With two checks a second critic can be worth much, if the critics often differ.** Here `s` is how often they name the same step if the
step `i` is wrong. -/
public theorem two_checks {N : ℕ} (hN : 2 ≤ N) {a s : ℝ} (P : Pair (critic N a) (critic N a)) (i : Fin N) (same : ∑ x, P.J i x x = s) :
    2 * a - min a s + (s - min a s) / (N - 1) ≤ P.hitTwo i := by
  have n1 : (1 : ℝ) ≤ N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have L : ∑ y, P.J i i y = a := by rw [P.left, critic, if_pos rfl]
  have R : ∑ x, P.J i x i = a := by rw [P.right, critic, if_pos rfl]
  have e : P.hitTwo i = 2 * a - P.J i i i + (s - P.J i i i) / (N - 1) := by
    have t : ∀ x y, P.J i x y * (if x = i ∨ y = i then 1 else if x = y then 1 / ((N : ℝ) - 1) else 0) =
        (if x = i then P.J i x y else 0) + (if y = i then P.J i x y else 0) - (if y = i then (if x = i then P.J i x y else 0) else 0) +
          ((if x = y then P.J i x y else 0) - (if y = i then (if x = i then P.J i x y else 0) else 0)) * (1 / ((N : ℝ) - 1)) := fun x y => by
      by_cases h1 : x = i <;> by_cases h2 : y = i <;> by_cases h3 : x = y <;> simp_all
    have s1 : ∑ x, ∑ y, (if x = i then P.J i x y else 0) = a := by
      rw [sum_comm]; simp only [sum_ite_eq', mem_univ, if_true]; exact L
    rw [Pair.hitTwo]
    simp only [t, sum_add_distrib, sum_sub_distrib, ← sum_mul]
    rw [s1]
    simp only [sum_ite_eq', sum_ite_eq, mem_univ, if_true]
    rw [R, same]; ring
  have z1 : P.J i i i ≤ a := (single_le_sum (f := fun y => P.J i i y) (fun y _ => P.nonneg i i y) (mem_univ i)).trans L.le
  have z2 : P.J i i i ≤ s := (single_le_sum (f := fun x => P.J i x x) (fun x _ => P.nonneg i x x) (mem_univ i)).trans same.le
  rw [e]
  exact add_le_add (by linarith [le_min z1 z2]) (div_le_div_of_nonneg_right (by linarith [le_min z1 z2]) (by linarith))

/-- **The same on average.** If step `i` is the wrong one with the chance `w i`, the average agreement `s` bounds the average chance of a hit, and `s` can be counted
without knowing the right step. -/
public theorem two_checks_mean {N : ℕ} (hN : 2 ≤ N) {a s : ℝ} (P : Pair (critic N a) (critic N a)) {w : Fin N → ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1)
    (same : ∑ i, w i * ∑ x, P.J i x x = s) : 2 * a - min a s + (s - min a s) / (N - 1) ≤ ∑ i, w i * P.hitTwo i := by
  have n1 : (1 : ℝ) ≤ N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have lin : ∀ u v : ℝ, (∀ i, u * ∑ x, P.J i x x + v ≤ P.hitTwo i) → u * s + v ≤ ∑ i, w i * P.hitTwo i := fun u v h => by
    calc u * s + v = u * ∑ i, w i * ∑ x, P.J i x x + v * ∑ i, w i := by rw [same, w1, mul_one]
      _ = ∑ i, w i * (u * ∑ x, P.J i x x + v) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w0 i)
  have m0 : (0 : ℝ) < N - 1 := by linarith
  have inv1 : 1 / ((N : ℝ) - 1) ≤ 1 := (div_le_one m0).2 n1
  have inv0 : 0 ≤ 1 / ((N : ℝ) - 1) := by positivity
  -- the bound is the larger of two straight lines in the agreement
  have b1 := lin (-1) (2 * a) fun i => by
    refine le_trans ?_ (two_checks hN P i rfl)
    set t := ∑ x, P.J i x x
    have d := div_nonneg (sub_nonneg.2 (min_le_right a t)) m0.le
    linarith [min_le_right a t]
  have b2 := lin (1 / ((N : ℝ) - 1)) (a - a / (N - 1)) fun i => by
    refine le_trans ?_ (two_checks hN P i rfl)
    set t := ∑ x, P.J i x x
    have e : 2 * a - min a t + (t - min a t) / ((N : ℝ) - 1) - (1 / ((N : ℝ) - 1) * t + (a - a / (N - 1))) = (a - min a t) * (1 + 1 / ((N : ℝ) - 1)) := by ring
    have := mul_nonneg (sub_nonneg.2 (min_le_left a t)) (by linarith : 0 ≤ 1 + 1 / ((N : ℝ) - 1))
    linarith
  rcases le_total a s with h | h
  · rw [min_eq_left h]
    calc _ = 1 / ((N : ℝ) - 1) * s + (a - a / (N - 1)) := by ring
      _ ≤ _ := b2
  · rw [min_eq_right h, sub_self, zero_div]; linarith

end AISafetyAtlas.Knowledge.SecondCritic

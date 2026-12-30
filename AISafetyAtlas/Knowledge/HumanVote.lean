module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Can a human still change a decision that is made with AI delegates?

A board has one human and `n` AI delegates. A motion passes with `t` yes votes. The human decides if the motion passes with the
human's yes and fails with the human's no, while the other votes stay as they are. How often is that, if we only know how often
the delegates disagree?

* `Board.decides_le` -- **the human decides only if the delegates are split.** The chance is at most the mean number of pairs of
  delegates that disagree, divided by `(t - 1) (n - (t - 1))`. This holds for any quota from 2 to `n` and any dependence between the votes. If one
  yes is enough, or all must agree, it says nothing: delegates who never disagree can then leave every decision to the human.
* `Board.le_decides` -- the human decides at least with the chance `1 - E (K - (t - 1))²`, for `K` yes votes of the delegates.
* `greatest_decides`, `least_decides` -- **the exact range for `2 c` fair delegates and a simple majority**, if every pair disagrees
  at the rate `d`: from `max 0 (1 - c² + c (2 c - 1) d)` to `(2 - 1 / c) d`. Both ends are reached.
* `same_rates_no_influence` -- **rates of pairs cannot show that the human has influence.** Four fair delegates that disagree half
  of the time leave the human anything from 0 to 75 percent.

So if any two delegates disagree in 2 percent of the cases, a human with an equal vote and a simple majority decides less than 4
percent of them, however many seats there are.

`scripts/how_many_checks.py human-vote` computes the numbers.

## Scope

* The human's vote does not influence the delegates, and they do not know it.
* All votes count the same. A human with a veto or with more votes is a different case.
* To decide is meant in the sense of the last vote: it says how often the vote matters, not whether the human is right.
* `AISafetyAtlas.Sovereignty.VotingPower` counts the same event with every vote pattern equally likely. Here the votes of the delegates may
  depend on each other in any way.

## Provenance

The event is the one behind the voting power of L. S. Penrose (1946) and J. F. Banzhaf (1965). The proofs are elementary:
`K (n - K)` counts the pairs that disagree. No novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.HumanVote

open Finset

variable {n : ℕ}

/-- How the delegates vote: the chance of each set of yes votes. The votes may depend on each other in any way. -/
public structure Board (n : ℕ) where
  /-- The chance of each set of yes votes. -/
  w : Finset (Fin n) → ℝ
  nonneg : ∀ S, 0 ≤ w S
  sum_one : ∑ S, w S = 1

namespace Board

variable (b : Board n)

/-- The chance that the human decides, if `t` yes votes are needed: the motion passes with the human's yes and not without it. -/
@[expose] public def decides (t : ℕ) : ℝ := ∑ S, if t ≤ S.card + 1 ∧ ¬ t ≤ S.card then b.w S else 0

/-- The chance that delegate `i` votes yes. -/
@[expose] public def yes (i : Fin n) : ℝ := ∑ S, if i ∈ S then b.w S else 0

/-- The chance that the delegates `i` and `j` disagree. -/
@[expose] public def differ (i j : Fin n) : ℝ := ∑ S, if (i ∈ S ↔ j ∈ S) then 0 else b.w S

/-- The mean of a quantity that depends on the number of yes votes. -/
@[expose] public def mean (f : ℕ → ℝ) : ℝ := ∑ S, b.w S * f S.card

private theorem mean_mono {f g : ℕ → ℝ} (h : ∀ k ≤ n, f k ≤ g k) : b.mean f ≤ b.mean g :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h _ (by simpa using card_le_univ S)) (b.nonneg S)

public theorem decides_eq (c : ℕ) : b.decides (c + 1) = b.mean fun k => if k = c then 1 else 0 :=
  sum_congr rfl fun S _ => by
    dsimp only
    by_cases h : S.card = c
    · rw [if_pos (by omega), if_pos h, mul_one]
    · rw [if_neg (by omega), if_neg h, mul_zero]

/-- With `K` yes votes, `K (n - K)` pairs disagree. -/
public theorem sum_differ : ∑ i, ∑ j, b.differ i j = 2 * b.mean fun k => (k : ℝ) * (n - k) := by
  have one (S : Finset (Fin n)) : (∑ i, ∑ j, if (i ∈ S ↔ j ∈ S) then (0 : ℝ) else 1) = 2 * (S.card * (n - S.card)) := by
    have co : ((univ.filter fun j => j ∉ S).card : ℝ) = n - S.card := by
      have e : (univ.filter fun j => j ∉ S) = Sᶜ := by ext; simp
      rw [e, card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ S)]
    have row (i) : (∑ j, if (i ∈ S ↔ j ∈ S) then (0 : ℝ) else 1) = if i ∈ S then (n - S.card : ℝ) else S.card := by
      by_cases hi : i ∈ S
      · simp only [hi, true_iff, if_true]
        rw [← co, card_filter]; push_cast; exact sum_congr rfl fun j _ => by by_cases h : j ∈ S <;> simp [h]
      · simp only [hi, false_iff, if_false]
        calc _ = ∑ j, if j ∈ S then (1 : ℝ) else 0 := sum_congr rfl fun j _ => by by_cases h : j ∈ S <;> simp [h]
          _ = _ := by simp
    simp only [row]
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, co, filter_mem_eq_inter, univ_inter]; ring
  calc ∑ i, ∑ j, b.differ i j = ∑ S, b.w S * ∑ i, ∑ j, (if (i ∈ S ↔ j ∈ S) then (0 : ℝ) else 1) := by
        simp only [differ, mul_sum]
        rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
        exact sum_congr rfl fun S _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp
    _ = _ := by simp only [one, mean, mul_sum]; exact sum_congr rfl fun S _ => by ring

/-- **The human decides only if the delegates are split.** If `c + 1` yes votes are needed, `c (n - c)` times the chance that the human decides is at most the
mean number of pairs of delegates that disagree (each pair is counted twice in the sum). This is empty for `c = 0` and `c = n`. -/
public theorem decides_le (c : ℕ) : c * (n - c) * b.decides (c + 1) ≤ (∑ i, ∑ j, b.differ i j) / 2 := by
  rw [b.sum_differ, b.decides_eq, mul_div_cancel_left₀ _ (two_ne_zero)]
  calc _ = b.mean fun k => c * (n - c) * if k = c then 1 else 0 := by
        simp only [mean, mul_sum]; exact sum_congr rfl fun S _ => by ring
    _ ≤ _ := b.mean_mono fun k hk => by
        split_ifs with h
        · rw [h, mul_one]
        · rw [mul_zero]; exact mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.2 (by exact_mod_cast hk))

/-- **If the number of yes votes stays close to the quota, the human often decides.** -/
public theorem le_decides (c : ℕ) : 1 - b.mean (fun k => ((k : ℝ) - c) ^ 2) ≤ b.decides (c + 1) := by
  have one : b.mean (fun _ => 1) = 1 := by simp [mean, b.sum_one]
  rw [b.decides_eq, sub_le_iff_le_add]
  calc (1 : ℝ) = b.mean fun _ => 1 := one.symm
    _ ≤ b.mean (fun k => (if k = c then (1 : ℝ) else 0) + ((k : ℝ) - c) ^ 2) := b.mean_mono fun k _ => by
        split_ifs with h
        · nlinarith [sq_nonneg ((k : ℝ) - c)]
        · have : (1 : ℤ) ≤ ((k : ℤ) - c) ^ 2 := by
            have : (k : ℤ) - c ≠ 0 := by omega
            have := sq_pos_of_ne_zero this; omega
          have : (1 : ℝ) ≤ ((k : ℝ) - c) ^ 2 := by exact_mod_cast this
          linarith
    _ = _ := by simp only [mean, mul_add, sum_add_distrib]

/-- The board that draws the number of yes votes by `p` and then the delegates who vote yes, all sets alike. -/
@[expose] public noncomputable def ofCount (n : ℕ) (p : ℕ → ℝ) (p0 : ∀ k, 0 ≤ p k) (p1 : ∑ k ∈ range (n + 1), p k = 1) : Board n where
  w S := p S.card / n.choose S.card
  nonneg S := div_nonneg (p0 _) (Nat.cast_nonneg _)
  sum_one := by
    have := sum_powerset_apply_card (fun k => p k / n.choose k) (x := (univ : Finset (Fin n)))
    rw [powerset_univ, card_univ, Fintype.card_fin] at this
    rw [this, ← p1]
    refine sum_congr rfl fun k hk => ?_
    have : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk))).ne'
    rw [nsmul_eq_mul]; field_simp

section OfCount

variable {p : ℕ → ℝ} (p0 : ∀ k, 0 ≤ p k) (p1 : ∑ k ∈ range (n + 1), p k = 1)

private theorem mean_ofCount (f : ℕ → ℝ) : (ofCount n p p0 p1).mean f = ∑ k ∈ range (n + 1), p k * f k := by
  have := sum_powerset_apply_card (fun k => p k / n.choose k * f k) (x := (univ : Finset (Fin n)))
  rw [powerset_univ, card_univ, Fintype.card_fin] at this
  refine this.trans (sum_congr rfl fun k hk => ?_)
  have : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk))).ne'
  rw [nsmul_eq_mul]; field_simp

private theorem ofCount_map (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : (ofCount n p p0 p1).w (σ.finsetCongr S) = (ofCount n p p0 p1).w S := by
  simp [ofCount]

private theorem yes_perm (σ : Equiv.Perm (Fin n)) (i : Fin n) : (ofCount n p p0 p1).yes (σ i) = (ofCount n p p0 p1).yes i := by
  refine (Fintype.sum_equiv σ.finsetCongr _ _ fun S => ?_).symm
  rw [ofCount_map]; simp

private theorem differ_perm (σ : Equiv.Perm (Fin n)) (i j : Fin n) : (ofCount n p p0 p1).differ (σ i) (σ j) = (ofCount n p p0 p1).differ i j := by
  refine (Fintype.sum_equiv σ.finsetCongr _ _ fun S => ?_).symm
  rw [ofCount_map]; simp

/-- All delegates say yes equally often. -/
private theorem yes_ofCount (i : Fin n) : n * (ofCount n p p0 p1).yes i = ∑ k ∈ range (n + 1), p k * k := by
  have all (j) : (ofCount n p p0 p1).yes j = (ofCount n p p0 p1).yes i := by
    simpa using yes_perm p0 p1 (Equiv.swap i j) i
  rw [← mean_ofCount p0 p1 fun k => (k : ℝ)]
  calc _ = ∑ j, (ofCount n p p0 p1).yes j := by simp [all]
    _ = _ := by
      simp only [yes, mean]; rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, nsmul_eq_mul, mul_comm]

/-- All pairs disagree equally often. -/
private theorem differ_ofCount {i j : Fin n} (hij : i ≠ j) :
    n * (n - 1) * (ofCount n p p0 p1).differ i j = 2 * ∑ k ∈ range (n + 1), p k * (k * (n - k)) := by
  have all {k l : Fin n} (hkl : k ≠ l) : (ofCount n p p0 p1).differ k l = (ofCount n p p0 p1).differ i j := by
    have h : Equiv.swap i k j ≠ k := fun h => hij (by simpa using (Equiv.swap i k).injective (h.trans (Equiv.swap_apply_left i k).symm).symm)
    rw [← differ_perm p0 p1 (Equiv.swap i k) i j, Equiv.swap_apply_left, ← differ_perm p0 p1 (Equiv.swap (Equiv.swap i k j) l) k (Equiv.swap i k j),
      Equiv.swap_apply_of_ne_of_ne h.symm hkl, Equiv.swap_apply_left]
  have row (k : Fin n) : ∑ l, (ofCount n p p0 p1).differ k l = (n - 1) * (ofCount n p p0 p1).differ i j := by
    rw [← add_sum_erase _ _ (mem_univ k), sum_congr rfl fun l hl => all (ne_of_mem_erase hl).symm, sum_const, card_erase_of_mem (mem_univ k),
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pred (Fin.pos k)]
    simp [differ]
  rw [← mean_ofCount p0 p1 fun k => (k : ℝ) * (n - k), ← sum_differ]
  simp only [row, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end OfCount

end Board

open Board

/-- `2 c` delegates who each say yes half of the time, and every pair disagrees at the rate `d`. -/
@[expose] public def Fair (c : ℕ) (d : ℝ) (b : Board (2 * c)) : Prop := (∀ i, b.yes i = 1 / 2) ∧ ∀ i j, i ≠ j → b.differ i j = d

private theorem sum_differ_fair {c : ℕ} (hc : 0 < c) {d : ℝ} {b : Board (2 * c)} (h : Fair c d b) :
    b.mean (fun k => (k : ℝ) * ((2 * c : ℕ) - k)) = c * (2 * c - 1) * d := by
  have := b.sum_differ
  have row (k : Fin (2 * c)) : ∑ l, b.differ k l = (2 * c - 1) * d := by
    rw [← add_sum_erase _ _ (mem_univ k), sum_congr rfl fun l hl => h.2 k l (ne_of_mem_erase hl).symm, sum_const, card_erase_of_mem (mem_univ k),
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pred (by omega)]
    simp [differ]
  simp only [row, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this ⊢; linarith

/-- A fair board that draws a tie with the chance `x`, one vote from a tie with the chance `y`, and the same vote from all with the chance `z`. -/
private theorem exists_fair {c : ℕ} (hc : 0 < c) {x y z d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (one : x + y + z = 1)
    (hd : x * c ^ 2 + y * (c ^ 2 - 1) = c * (2 * c - 1) * d) : ∃ b : Board (2 * c), Fair c d b ∧ b.decides (c + 1) = x := by
  let p : ℕ → ℝ := fun k => (if k = c then x else 0) + (if k = c - 1 then y / 2 else 0) + (if k = c + 1 then y / 2 else 0) +
    (if k = 0 then z / 2 else 0) + if k = 2 * c then z / 2 else 0
  have p0 (k) : 0 ≤ p k := by dsimp only [p]; split_ifs <;> linarith
  have ev (f : ℕ → ℝ) : ∑ k ∈ range (2 * c + 1), p k * f k = x * f c + y / 2 * f (c - 1) + y / 2 * f (c + 1) + z / 2 * f 0 + z / 2 * f (2 * c) := by
    simp only [p, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_range]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  have p1 : ∑ k ∈ range (2 * c + 1), p k = 1 := by have := ev fun _ => 1; simp only [mul_one] at this; rw [this]; linarith
  have c0 : (0 : ℝ) < c := by exact_mod_cast hc
  have c1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  refine ⟨ofCount (2 * c) p p0 p1, ⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩
  · have := yes_ofCount p0 p1 i
    rw [ev, Nat.cast_pred hc] at this; push_cast at this
    have : (2 * c : ℝ) * (ofCount (2 * c) p p0 p1).yes i = c := by rw [this]; linear_combination c * one
    exact mul_left_cancel₀ (mul_pos two_pos c0).ne' (this.trans (by ring))
  · have := differ_ofCount p0 p1 hij
    rw [ev, Nat.cast_pred hc] at this; push_cast at this
    have e : (2 * c * (2 * c - 1) : ℝ) * (ofCount (2 * c) p p0 p1).differ i j = 2 * c * (2 * c - 1) * d := by rw [this]; linear_combination 2 * hd
    exact mul_left_cancel₀ (mul_pos (mul_pos two_pos c0) (by linarith)).ne' e
  · rw [decides_eq, mean_ofCount, ev]
    simp [show c - 1 ≠ c by omega, show (0 : ℕ) ≠ c by omega, show 2 * c ≠ c by omega]

variable {c : ℕ} {d : ℝ}

/-- **The most that a human can decide.** `2 c` fair delegates, simple majority, and every pair disagrees at the rate `d`: at most `(2 - 1 / c) d`, and this
is reached. The condition on `d` is what fair votes allow. -/
public theorem greatest_decides (hc : 0 < c) (d0 : 0 ≤ d) (d1 : (2 * c - 1) * d ≤ c) :
    IsGreatest {u | ∃ b, Fair c d b ∧ b.decides (c + 1) = u} ((2 - 1 / c) * d) := by
  have c0 : (0 : ℝ) < c := by exact_mod_cast hc
  have c1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have e : (2 - 1 / c) * d = (2 * c - 1) * d / c := by field_simp
  rw [e]
  constructor
  · obtain ⟨b, h⟩ := exists_fair hc (x := (2 * c - 1) * d / c) (y := 0) (z := 1 - (2 * c - 1) * d / c) (d := d)
      (div_nonneg (mul_nonneg (by linarith) d0) c0.le) le_rfl (sub_nonneg.2 ((div_le_one c0).2 d1)) (by ring) (by field_simp; ring)
    exact ⟨b, h⟩
  · rintro _ ⟨b, h, rfl⟩
    have := b.decides_le c
    rw [b.sum_differ, mul_div_cancel_left₀ _ two_ne_zero, sum_differ_fair hc h] at this
    push_cast at this
    rw [le_div_iff₀ c0]
    have : (c : ℝ) * (b.decides (c + 1) * c) ≤ c * ((2 * c - 1) * d) := by linarith
    exact le_of_mul_le_mul_left this c0

/-- **The least that a human can decide**, for the same board. It is zero unless the delegates disagree nearly as often as they can. -/
public theorem least_decides (hc : 0 < c) (d0 : 0 ≤ d) (d1 : (2 * c - 1) * d ≤ c) :
    IsLeast {u | ∃ b, Fair c d b ∧ b.decides (c + 1) = u} (max 0 (1 - c ^ 2 + c * (2 * c - 1) * d)) := by
  have c0 : (0 : ℝ) < c := by exact_mod_cast hc
  have c1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have m : 0 ≤ c * (2 * c - 1) * d := mul_nonneg (mul_nonneg c0.le (by linarith)) d0
  constructor
  · rcases le_total 0 (1 - (c : ℝ) ^ 2 + c * (2 * c - 1) * d) with h | h
    · rw [max_eq_right h]
      exact exists_fair hc h (y := c ^ 2 - c * (2 * c - 1) * d) (z := 0) (by nlinarith) le_rfl (by ring) (by ring)
    · rw [max_eq_left h]
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ c ^ 2 - 1 by nlinarith) with q | q
      · exact exists_fair hc le_rfl (y := 1) (z := 0) zero_le_one le_rfl (by ring) (by linarith)
      · exact exists_fair hc le_rfl (y := c * (2 * c - 1) * d / (c ^ 2 - 1)) (z := 1 - c * (2 * c - 1) * d / (c ^ 2 - 1)) (div_nonneg m q.le)
          (sub_nonneg.2 ((div_le_one q).2 (by linarith))) (by ring) (by field_simp; ring)
  · rintro _ ⟨b, h, rfl⟩
    refine max_le (sum_nonneg fun S _ => by split_ifs; exacts [b.nonneg S, le_rfl]) ?_
    refine le_trans (le_of_eq ?_) (b.le_decides c)
    have : b.mean (fun k => ((k : ℝ) - c) ^ 2) = c ^ 2 - b.mean fun k => (k : ℝ) * ((2 * c : ℕ) - k) := by
      have s : (c : ℝ) ^ 2 = b.mean fun _ => (c : ℝ) ^ 2 := by simp [mean, ← sum_mul, b.sum_one]
      rw [s]; simp only [mean, ← sum_sub_distrib]; exact sum_congr rfl fun S _ => by push_cast; ring
    rw [this, sum_differ_fair hc h]; ring

/-- **Rates of pairs cannot show that the human has influence.** Two boards of four fair delegates, where every pair disagrees half of the time, as if the votes were
independent. On one the human never decides, on the other in 75 percent of the cases. -/
public theorem same_rates_no_influence : (∃ b : Board (2 * 2), Fair 2 (1 / 2) b ∧ b.decides 3 = 0) ∧ ∃ b : Board (2 * 2), Fair 2 (1 / 2) b ∧ b.decides 3 = 3 / 4 := by
  have h1 := (least_decides (c := 2) (d := 1 / 2) two_pos (by norm_num) (by norm_num)).1
  have h2 := (greatest_decides (c := 2) (d := 1 / 2) two_pos (by norm_num) (by norm_num)).1
  norm_num at h1 h2
  exact ⟨h1, h2⟩

end AISafetyAtlas.Knowledge.HumanVote

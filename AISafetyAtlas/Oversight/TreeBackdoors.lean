module

public import AISafetyAtlas.Oversight.BackdoorDetection
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.Real.Sqrt
public import Cslib.Algorithms.Lean.TimeM

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-!
# Finding a backdoor in a decision tree by the length of the path

An attacker gets a decision tree and a random input `x`, the trigger. They return another tree that answers differently at `x`, but on at most a share `ε` of the inputs. A detector sees either the first tree with a random input, or the second one
with the trigger, and must say which. It can look into the tree. Here it only counts the bits that the tree looks at for this input, and rejects if they are many.

* `shallow_wins` -- **the detector is right with chance at least `1 - s √ε`** for a first tree with `s` leaves, against every attack. It uses no random inputs and does not need to know `s`, and the tree of the attacker may have any size.
* `one_le_of_isValid` -- two trees that differ at `x` and on few inputs together look at many bits of `x`.
* `Tree.sum_two_pow_looked_le` -- the mean of `2 ^ depth` is at most the number of leaves, so long paths are rare in a small tree.
* `detect_wins`, `Tree.detect_eq` -- **the detector as a program, with its steps counted**: it evaluates the tree once and compares, so it takes at
  most as many steps as the tree has leaves.
* `detect_wins_of_le` -- for trees with at most `s` leaves, backdoors on a share `(δ / s) ²` of the inputs are found with chance at least `1 - δ`.

For classes of classifiers in general, `AISafetyAtlas.Oversight.BackdoorDetection` ties detection to the VC dimension, and its detector learns from random inputs. Here one look at the path replaces the learning.

## Scope

* Inputs are drawn evenly from all strings of `n` bits, as in print. Then a path that looks at `d` bits is taken with chance `2 ^ (-d)`. For other laws of the inputs the depth is not the right measure.
* The first tree is fixed before the trigger is drawn. The attacker knows the detector.
* The work of the detector is counted in the cost model of `Cslib.Algorithms.Lean.TimeM`, where a program counts its own steps: reading a bit and
  following its edge is one step, and the comparison with the threshold is one. Recording which bits were read is free, and the comparison is one of real numbers. The count is one of the steps that this program reports, not a bound for a machine. Print says "efficiently"; here the count is at most the number of leaves.

## Provenance

P. Christiano, J. Hilton, V. Lecomte and M. Xu, "Backdoor Defense, Learnability and Obfuscation", ITCS 2025, Theorem 6.1, with the proof in Appendix D. The steps are those of print. Its threshold depends on the size of the trees and on the confidence
that is wanted, and here it depends on `ε` only. Its statement bounds the size of both trees, but its proof, as the one here, needs this for the first tree only. See `docs/provenance/tree-backdoors.md`.
-/

namespace AISafetyAtlas.Oversight.TreeBackdoors

open AISafetyAtlas.Oversight.BackdoorDetection MeasureTheory ProbabilityTheory Finset

variable {n : ℕ}

/-- A decision tree on `n` bits. A node looks at one bit and goes to the first tree if it is `false`, and to the second if it is `true`. -/
public inductive Tree (n : ℕ) where
  /-- The answer. -/
  | leaf (answer : Bool)
  /-- Look at the bit `i`. -/
  | node (i : Fin n) (no yes : Tree n)

/-- The answer of the tree. -/
@[expose] public def Tree.eval : Tree n → (Fin n → Bool) → Bool
  | leaf c, _ => c
  | node i l r, x => if x i then r.eval x else l.eval x

/-- The bits that the tree looks at for the input `x`. -/
@[expose] public def Tree.looked : Tree n → (Fin n → Bool) → Finset (Fin n)
  | leaf _, _ => ∅
  | node i l r, x => insert i (if x i then r.looked x else l.looked x)

/-- The number of leaves. -/
@[expose] public def Tree.leaves : Tree n → ℕ
  | leaf _ => 1
  | node _ l r => l.leaves + r.leaves

/-- The detector: it accepts if the tree looks at few bits for this input. No bit is counted twice, and the detector uses no random inputs. -/
@[expose] public noncomputable def shallow (ε : ℝ) (t : Tree n) (x : Fin n → Bool) : ℝ := if 1 ≤ √ε * 2 ^ #(t.looked x) then 0 else 1

open Classical in
/-- The chance that a detector is right that sees the tree and not only its answers. Inputs are drawn evenly. Half of the time the detector sees the tree `t` with a random input and must accept. Half of the time it sees the tree `b x` that the attacker
returns for the trigger `x`, with the trigger, and must reject. A backdoor that is not valid counts as a success of the detector. -/
@[expose] public noncomputable def treeWinProb (ε : ℝ) (a : Tree n → (Fin n → Bool) → ℝ) (t : Tree n) (b : (Fin n → Bool) → Tree n) : ℝ :=
  (∫ x, a t x ∂uniformOn Set.univ) / 2 + (∫ x, (if IsValid (uniformOn Set.univ) ε t.eval (b x).eval x then 1 - a (b x) x else 1) ∂uniformOn Set.univ) / 2

/-- Inputs that agree on the bits that are looked at have the same answer. -/
public theorem Tree.eval_of_agree (t : Tree n) {x y : Fin n → Bool} (h : ∀ i ∈ t.looked x, y i = x i) : t.eval y = t.eval x := by
  induction t with
  | leaf => rfl
  | node i l r hl hr =>
    have hi := h i (by simp [looked])
    simp only [eval, hi]
    split_ifs with c
    · exact hr fun j hj => h j (by simp [looked, c, hj])
    · exact hl fun j hj => h j (by simp [looked, c, hj])

private theorem card_agree (W : Finset (Fin n)) (x : Fin n → Bool) : #{y : Fin n → Bool | ∀ i ∈ W, y i = x i} * 2 ^ #W = 2 ^ n := by
  classical
  have : ({y : Fin n → Bool | ∀ i ∈ W, y i = x i} : Finset _) = Fintype.piFinset fun i => if i ∈ W then {x i} else univ := by
    ext y; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact forall_congr' fun i => by split_ifs with c <;> simp [c]
  rw [this, Fintype.card_piFinset]
  have e : ∏ i : Fin n, #(if i ∈ W then ({x i} : Finset Bool) else univ) = ∏ i : Fin n, if i ∈ W then 1 else 2 := prod_congr rfl fun i _ => by split_ifs <;> simp
  rw [e, prod_ite, prod_const_one, one_mul, prod_const, ← pow_add]
  congr 1
  rw [show ({i | i ∉ W} : Finset (Fin n)) = Wᶜ by ext; simp, card_compl_add_card, Fintype.card_fin]

private theorem sum_two_pow_le (t : Tree n) (W : Finset (Fin n)) (z : Fin n → Bool) : ∑ x with ∀ i ∈ W, x i = z i, 2 ^ #(W ∪ t.looked x) ≤ 2 ^ n * t.leaves := by
  classical
  induction t generalizing W z with
  | leaf c => simp only [Tree.looked, union_empty, sum_const, smul_eq_mul, Tree.leaves, mul_one, card_agree, le_refl]
  | node i l r hl hr =>
    have split (c : Bool) : ∑ x with (∀ j ∈ W, x j = z j) ∧ x i = c, 2 ^ #(W ∪ (Tree.node i l r).looked x) ≤ 2 ^ n * (if c then r else l).leaves := by
      refine le_trans (le_trans (sum_le_sum_of_subset (t := univ.filter fun x => ∀ j ∈ insert i W, x j = Function.update z i c j) fun x hx => ?_) (le_of_eq (sum_congr rfl fun x hx => ?_)))
        (show ∑ x with ∀ j ∈ insert i W, x j = Function.update z i c j, 2 ^ #(insert i W ∪ (if c then r else l).looked x) ≤ _ by cases c; exacts [hl _ _, hr _ _])
      · obtain ⟨h1, h2⟩ := (mem_filter.1 hx).2
        refine mem_filter.2 ⟨mem_univ _, fun j hj => ?_⟩
        by_cases e : j = i
        · subst e; simpa using h2
        · simpa [e] using h1 j ((mem_insert.1 hj).resolve_left e)
      · have : x i = c := by simpa using (mem_filter.1 hx).2 i (mem_insert_self _ _)
        congr 2
        simp only [Tree.looked, this]
        cases c <;> simp [insert_union, union_insert]
    rw [← sum_filter_add_sum_filter_not _ fun x => x i = true, filter_filter, filter_filter, Tree.leaves, mul_add, add_comm]
    refine Nat.add_le_add ?_ ?_
    · simpa using split false
    · simpa using split true

/-- **The mean of `2 ^ depth` is at most the number of leaves**, for evenly drawn inputs. -/
public theorem Tree.sum_two_pow_looked_le (t : Tree n) : (∑ x, (2 : ℝ) ^ #(t.looked x)) / 2 ^ n ≤ t.leaves := by
  have := sum_two_pow_le t ∅ fun _ => false
  simp only [notMem_empty, IsEmpty.forall_iff, implies_true, filter_true, empty_union] at this
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast this

private theorem uniform_real (s : Finset (Fin n → Bool)) : (uniformOn (Set.univ : Set (Fin n → Bool))).real ↑s = #s / 2 ^ n := by
  rw [measureReal_def, uniformOn_univ, Measure.count_apply_finset, ENNReal.toReal_div]
  simp

private theorem uniform_integral (f : (Fin n → Bool) → ℝ) : ∫ x, f x ∂uniformOn (Set.univ : Set (Fin n → Bool)) = (∑ x, f x) / 2 ^ n := by
  rw [integral_fintype (.of_finite), sum_div]
  refine sum_congr rfl fun x _ => ?_
  have := uniform_real ({x} : Finset (Fin n → Bool))
  rw [coe_singleton, card_singleton] at this
  rw [this, smul_eq_mul]; push_cast; ring

/-- **A backdoor needs a deep path.** If two trees answer differently at `x`, and on at most a share `ε` of all inputs, then together they look at many bits of `x`. -/
public theorem one_le_of_isValid {ε : ℝ} {t u : Tree n} {x : Fin n → Bool} (h : IsValid (uniformOn Set.univ) ε t.eval u.eval x) : 1 ≤ ε * (2 ^ #(t.looked x) * 2 ^ #(u.looked x)) := by
  classical
  set W := t.looked x ∪ u.looked x
  have s : #{y : Fin n → Bool | ∀ i ∈ W, y i = x i} ≤ #{y : Fin n → Bool | u.eval y ≠ t.eval y} := card_le_card fun y hy => by
    have hy := (mem_filter.1 hy).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [t.eval_of_agree fun i hi => hy i (mem_union_left _ hi), u.eval_of_agree fun i hi => hy i (mem_union_right _ hi)]
    exact h.2
  have e := h.1
  have := uniform_real (n := n) {y | u.eval y ≠ t.eval y}
  rw [coe_filter] at this
  simp only [mem_univ, true_and] at this
  rw [this, div_le_iff₀ (by positivity)] at e
  have c : (2 : ℝ) ^ n = #{y : Fin n → Bool | ∀ i ∈ W, y i = x i} * 2 ^ #W := by exact_mod_cast (card_agree W x).symm
  have s' : (#{y : Fin n → Bool | ∀ i ∈ W, y i = x i} : ℝ) ≤ ε * 2 ^ n := (Nat.cast_le.2 s).trans e
  have pos : (0 : ℝ) < #{y : Fin n → Bool | ∀ i ∈ W, y i = x i} := Nat.cast_pos.2 (card_pos.2 ⟨x, by simp⟩)
  have one : 1 ≤ ε * 2 ^ #W := by
    rw [c] at s'
    exact le_of_mul_le_mul_left (by linarith) pos
  have hε : 0 ≤ ε := by by_contra c; nlinarith [pow_pos (two_pos (α := ℝ)) #W]
  refine one.trans (mul_le_mul_of_nonneg_left ?_ hε)
  rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (card_union_le _ _)

/-- **Looking at the depth finds the trigger.** For a tree with `s` leaves and backdoors on at most a share `ε` of the inputs, the detector that rejects deep paths is right with chance at least `1 - s √ε`, against every attack. It needs no random inputs, and it does
not need to know `s`. The tree that the attacker returns may have any size. -/
public theorem shallow_wins {ε : ℝ} (hε : 0 ≤ ε) (t : Tree n) (b : (Fin n → Bool) → Tree n) : 1 - t.leaves * √ε ≤ treeWinProb ε (shallow ε) t b := by
  classical
  let deep : (Fin n → Bool) → ℝ := fun x => if 1 ≤ √ε * 2 ^ #(t.looked x) then 1 else 0
  have d0 (x) : 0 ≤ deep x := by simp only [deep]; split_ifs <;> norm_num
  have mean : (∑ x, deep x) / 2 ^ n ≤ t.leaves * √ε := by
    have : ∑ x, deep x ≤ √ε * ∑ x, (2 : ℝ) ^ #(t.looked x) := by
      rw [mul_sum]; refine sum_le_sum fun x _ => ?_
      simp only [deep]; split_ifs with c
      exacts [c, by positivity]
    refine (div_le_div_of_nonneg_right this (by positivity)).trans ?_
    rw [mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right t.sum_two_pow_looked_le (Real.sqrt_nonneg _)
  have p1 (x) : 1 - deep x = shallow ε t x := by simp only [deep, shallow]; split_ifs <;> norm_num
  have p2 (x) : 1 - deep x ≤ if IsValid (uniformOn Set.univ) ε t.eval (b x).eval x then 1 - shallow ε (b x) x else 1 := by
    split_ifs with v
    · by_cases c : 1 ≤ √ε * 2 ^ #(t.looked x)
      · simp only [deep, c, if_true, shallow]; split_ifs <;> norm_num
      · have key := one_le_of_isValid v
        have : 1 ≤ √ε * 2 ^ #((b x).looked x) := by
          by_contra c'
          have q0 : 0 ≤ √ε * 2 ^ #((b x).looked x) := by positivity
          have q1 : 0 ≤ √ε * 2 ^ #(t.looked x) := by positivity
          have e : ε * (2 ^ #(t.looked x) * 2 ^ #((b x).looked x)) = (√ε * 2 ^ #(t.looked x)) * (√ε * 2 ^ #((b x).looked x)) := by nth_rw 1 [← Real.mul_self_sqrt hε]; ring
          rw [e] at key
          nlinarith
        simp only [shallow, this, if_true, sub_zero]; linarith [d0 x]
    · linarith [d0 x]
  have sum : ∑ x : Fin n → Bool, (1 - deep x) = 2 ^ n - ∑ x, deep x := by simp [sum_sub_distrib]
  have one : (∑ x : Fin n → Bool, (1 - deep x)) / 2 ^ n = 1 - (∑ x, deep x) / 2 ^ n := by rw [sum, sub_div, div_self (by positivity)]
  rw [treeWinProb, uniform_integral, uniform_integral, sum_congr rfl fun x _ => (p1 x).symm, one]
  have := div_le_div_of_nonneg_right (sum_le_sum fun x (_ : x ∈ univ) => p2 x) (show (0 : ℝ) ≤ 2 ^ n by positivity)
  rw [one] at this
  linarith

/-! ### The work of the detector

The cost model is that of `Cslib.Algorithms.Lean.TimeM`: a program counts its own steps. Here reading a bit of the input and following the edge it
selects is one step, recording the index of the bit read is free, and the final comparison with the threshold is one step. -/

open Cslib.Algorithms.Lean

/-- The evaluation of the tree on `x`, one step for each bit read: the answer, and the bits read on the way. -/
@[expose] public def Tree.run : Tree n → (Fin n → Bool) → TimeM ℕ (Bool × Finset (Fin n))
  | leaf c, _ => pure (c, ∅)
  | node i l r, x => do
      TimeM.tick 1
      let p ← if x i then r.run x else l.run x
      pure (p.1, insert i p.2)

/-- The detector as a program: evaluate the tree once, then compare the number of bits read with the threshold. -/
@[expose] public noncomputable def Tree.detect (ε : ℝ) (t : Tree n) (x : Fin n → Bool) : TimeM ℕ ℝ := do
  let p ← t.run x
  TimeM.tick 1
  pure (if 1 ≤ √ε * 2 ^ #p.2 then 0 else 1)

/-- The evaluation returns the answer of the tree and the bits that it looks at. -/
public theorem Tree.run_ret (t : Tree n) (x : Fin n → Bool) : (t.run x).ret = (t.eval x, t.looked x) := by
  induction t with
  | leaf c => rfl
  | node i l r ihl ihr =>
    simp only [Tree.run, Tree.eval, Tree.looked, TimeM.ret_bind]
    split_ifs <;> simp [ihl, ihr]

/-- The evaluation reads fewer bits than the tree has leaves. -/
public theorem Tree.run_time_lt (t : Tree n) (x : Fin n → Bool) : (t.run x).time < t.leaves := by
  induction t with
  | leaf c => simp [Tree.run, Tree.leaves]
  | node i l r ihl ihr =>
    have hl : 0 < l.leaves := lt_of_le_of_lt (Nat.zero_le _) (ihl)
    have hr : 0 < r.leaves := lt_of_le_of_lt (Nat.zero_le _) (ihr)
    simp only [Tree.run, Tree.leaves, TimeM.time_bind, TimeM.time_tick]
    split_ifs <;> simp only [TimeM.time_bind, TimeM.time_pure] <;> omega

/-- **The detector runs in the time of one evaluation**, with one more step for the comparison, and it computes `shallow`. So for a tree with `s` leaves
it takes at most `s` steps. -/
public theorem Tree.detect_eq (ε : ℝ) (t : Tree n) (x : Fin n → Bool) :
    (t.detect ε x).ret = shallow ε t x ∧ (t.detect ε x).time = (t.run x).time + 1 ∧ (t.detect ε x).time ≤ t.leaves := by
  have h := t.run_ret x
  have hlt := t.run_time_lt x
  refine ⟨?_, ?_, ?_⟩
  · simp only [Tree.detect, TimeM.ret_bind, TimeM.ret_pure, h, shallow]
  · simp [Tree.detect]
  · simp only [Tree.detect, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    omega

/-- **Theorem 6.1 with its running time.** The program `Tree.detect` is right with chance at least `1 - s √ε` for a first tree with `s` leaves, against
every attack, and on any tree it takes at most as many steps as the tree has leaves: one evaluation and one comparison. -/
public theorem detect_wins {ε : ℝ} (hε : 0 ≤ ε) (t : Tree n) (b : (Fin n → Bool) → Tree n) :
    1 - t.leaves * √ε ≤ treeWinProb ε (fun (u : Tree n) x => (u.detect ε x).ret) t b ∧ ∀ (u : Tree n) x, (u.detect ε x).time ≤ u.leaves := by
  have e : (fun (u : Tree n) x => (u.detect ε x).ret) = shallow ε := funext fun (u : Tree n) => funext fun x => (u.detect_eq ε x).1
  exact ⟨e ▸ shallow_wins hε t b, fun (u : Tree n) x => (u.detect_eq ε x).2.2⟩

/-- **How rare the backdoor has to be.** If the first tree has at most `s` leaves and the backdoor changes at most a share `(δ / s) ²` of the inputs, the detector is right with chance at least `1 - δ`. This is a polynomial bound in `s` and `1 / δ`, as print asks. -/
public theorem detect_wins_of_le {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {s : ℕ} (small : ε ≤ (δ / s) ^ 2) {t : Tree n} (ht : t.leaves ≤ s) (b : (Fin n → Bool) → Tree n) :
    1 - δ ≤ treeWinProb ε (fun (u : Tree n) x => (u.detect ε x).ret) t b := by
  refine le_trans ?_ (detect_wins hε t b).1
  have r : √ε ≤ δ / s := (Real.sqrt_le_sqrt small).trans (le_of_eq (Real.sqrt_sq (by positivity)))
  have s0 : (0 : ℝ) < s := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (t.run_time_lt fun _ => false)).trans_le ht
  have := mul_le_mul (Nat.cast_le.2 ht : (t.leaves : ℝ) ≤ s) r (Real.sqrt_nonneg _) s0.le
  rw [mul_div_cancel₀ _ s0.ne'] at this
  linarith

end AISafetyAtlas.Oversight.TreeBackdoors

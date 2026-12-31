module

public import AISafetyAtlas.Learning.WeightCapacity
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rules that serve many tasks, and skills that nobody trained

`WeightCapacity` and `MemoryPrice` are about independent facts, each used by its own questions. Here tasks need *sets* of rules, and these sets overlap in any way. A model stores something about the rules in `|W|` states, in any form: it can also store sums or mixtures of rules.

**What is open.** `openGiven train S T` is what is open about the rules of `T` if the state of the model and the rules of `S` are known: a conditional entropy, written as a mean of logarithms of counts.

* `openGiven_nonneg`, `openGiven_le_size`, `openGiven_anti`, `openGiven_le_sum`, `size_sub_le_openGiven` -- its rules.
* `condEntropy_le_taskLoss`, `exists_best_reader` -- no model answers a task better than its state allows, and some way to read the state answers every task that well.

**The price of a rule.** `demand A f u` is the use of all tasks that need the rule `u`.

* `weighted_shearer_condEntropy` -- every rule is paid for by all tasks that need it, for any way of storing.
* `shared_rule_price_le`, `shared_rule_price_attained` -- **the price law holds with demand in place of use.** Storing the rules in highest demand is best, and no mixture of rules does better.
* `shared_rule_above_price_le`, `shared_rule_set_above_price_le`, `shared_rule_set_below_price_le` -- a model near the best knows every rule (and every set of rules, with a single `g / d` error) in high demand, and knows nothing of rules in low demand.

**A task that is never trained.**

* `zero_data_overhang_attained` -- **a best model can have a skill that no training example asked for:** if other tasks demand all rules that the task needs, its loss there is zero.
* `zero_data_dual_use_overhang` -- **what filtering protects and what it cannot:** for any model near the best, rules of the untrained task with low harmless demand remain open up to `g / d` (protecting against every reader), while rules with high harmless demand are held together up to a single `g / d` term, whatever the form in which the rules are stored.

So to leave out the examples of a dangerous task does not keep the skill out of the weights, if harmless tasks need the same rules.

## Scope

* The rules are independent and drawn evenly, and a task asks for the values of all its rules. How hard it is to compute an answer from the rules is not modelled: a skill that needs a hard computation on known rules can still be out of reach.
* `zero_data_dual_use_overhang` is about what the state holds, and gives *some* way to read it. That the model itself answers the task, or that a reader is easy to find, is not claimed. The model can also refuse.
* The limit is on memory. All rules can be learned from the data, however few examples there are.

## Provenance

`weighted_shearer_condEntropy` extends the inequality of J. Shearer to weights and conditional entropies. The original is (22) in the proof of the Product Theorem of F. Chung, R. Graham, P. Frankl and J. Shearer, *Some intersection theorems for ordered sets and graphs* (1986).
The price law is that of `MemoryPrice`.
-/

namespace AISafetyAtlas.Learning.SharedRuleCapacity

open Finset

/-! ### Counting what is left open -/

section Gibbs

variable {T A B : Type*} [Fintype T] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Gibbs' inequality for counts: no guess of `g` from `h` has a shorter mean address than the logarithm of the shares. -/
private theorem gibbs (h : T → B) (g : T → A) (q : B → A → ℝ) (q0 : ∀ b a, 0 ≤ q b a) (q1 : ∀ b, ∑ a, q b a ≤ 1) (pos : ∀ x, 0 < q (h x) (g x)) :
    ∑ x, Real.log (#{y | h y = h x} / #{y | h y = h x ∧ g y = g x}) ≤ ∑ x, -Real.log (q (h x) (g x)) := by
  have n0 : ∀ x, (0 : ℝ) < #{y | h y = h x ∧ g y = g x} := fun x => by exact_mod_cast card_pos.2 ⟨x, by simp⟩
  have m0 : ∀ x, (0 : ℝ) < #{y | h y = h x} := fun x => by exact_mod_cast card_pos.2 ⟨x, by simp⟩
  have total : ∑ x, q (h x) (g x) * (#{y | h y = h x} / #{y | h y = h x ∧ g y = g x}) ≤ Fintype.card T := by
    calc _ = ∑ b, ∑ a, ∑ x with h x = b ∧ g x = a, q (h x) (g x) * ((#{y | h y = h x} : ℝ) / #{y | h y = h x ∧ g y = g x}) := by
          rw [← sum_fiberwise univ fun x => (h x, g x), Fintype.sum_prod_type]
          simp only [Prod.mk.injEq]
      _ ≤ ∑ b, ∑ a, q b a * #{y | h y = b} := sum_le_sum fun b _ => sum_le_sum fun a _ => by
          have : ∀ x ∈ univ.filter fun x => h x = b ∧ g x = a, q (h x) (g x) * ((#{y | h y = h x} : ℝ) / #{y | h y = h x ∧ g y = g x})
              = q b a * ((#{y | h y = b} : ℝ) / #{y | h y = b ∧ g y = a}) := fun x hx => by obtain ⟨e, e'⟩ := (mem_filter.1 hx).2; rw [e, e']
          rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
          rcases Nat.eq_zero_or_pos #{y | h y = b ∧ g y = a} with z | z
          · rw [z, Nat.cast_zero, zero_mul]; exact mul_nonneg (q0 b a) (Nat.cast_nonneg _)
          · have : (#{y | h y = b ∧ g y = a} : ℝ) ≠ 0 := by exact_mod_cast z.ne'
            exact le_of_eq (by field_simp)
      _ ≤ ∑ b, (#{y | h y = b} : ℝ) := sum_le_sum fun b _ => by rw [← sum_mul]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) (q1 b)
      _ = Fintype.card T := by rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun x _ => mem_univ (h x), card_univ]
  have point : ∀ x, Real.log (#{y | h y = h x} / #{y | h y = h x ∧ g y = g x}) + Real.log (q (h x) (g x)) ≤ q (h x) (g x) * (#{y | h y = h x} / #{y | h y = h x ∧ g y = g x}) - 1 := fun x => by
    have := Real.log_le_sub_one_of_pos (mul_pos (pos x) (div_pos (m0 x) (n0 x)))
    rwa [Real.log_mul (pos x).ne' (div_pos (m0 x) (n0 x)).ne', add_comm] at this
  have s := sum_le_sum fun x (_ : x ∈ univ) => point x
  rw [sum_add_distrib, sum_sub_distrib] at s
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at s
  rw [sum_neg_distrib]; linarith

end Gibbs

section Rules

variable {n : ℕ} {V : Fin n → Type*} [∀ u, Fintype (V u)] [∀ u, DecidableEq (V u)] {W : Type*} [Fintype W] [DecidableEq W]

/-- How many tables of rules agree with `x` in the state of the model and in the rules of `S`. -/
@[expose] public def agree (train : (∀ u, V u) → W) (S : Finset (Fin n)) (x : ∀ u, V u) : ℕ := #{y | train y = train x ∧ ∀ u ∈ S, y u = x u}

/-- **What is open about the rules of `T`,** in nats, if the state of the model and the rules of `S` are known: the conditional entropy of the rules of `T`. The table of rules is drawn evenly, so it is a mean of logarithms of counts. -/
@[expose] public noncomputable def openGiven (train : (∀ u, V u) → W) (S T : Finset (Fin n)) : ℝ :=
  (∑ x : ∀ u, V u, Real.log (agree train S x / agree train (S ∪ T) x)) / Fintype.card (∀ u, V u)

variable (train : (∀ u, V u) → W)

omit [Fintype W] in
private theorem agree_pos (S : Finset (Fin n)) (x : ∀ u, V u) : (0 : ℝ) < agree train S x := by exact_mod_cast card_pos.2 ⟨x, by simp⟩

/-- The mean logarithm of the counts. All conditional entropies are differences of it. -/
private noncomputable def level (S : Finset (Fin n)) : ℝ := (∑ x : ∀ u, V u, Real.log (agree train S x)) / Fintype.card (∀ u, V u)

omit [Fintype W] in
private theorem open_eq (S T : Finset (Fin n)) : openGiven train S T = level train S - level train (S ∪ T) := by
  rw [openGiven, level, level, ← sub_div, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun x _ => Real.log_div (agree_pos train S x).ne' (agree_pos train _ x).ne'

omit [Fintype W] in
private theorem level_anti {S T : Finset (Fin n)} (h : S ⊆ T) : level train T ≤ level train S := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => Real.log_le_log (agree_pos train T x) ?_) (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun y hy => by
    obtain ⟨a, b⟩ := (mem_filter.1 hy).2
    exact mem_filter.2 ⟨mem_univ _, a, fun u hu => b u (h hu)⟩

omit [Fintype W] in
/-- What is open is never negative. -/
public theorem openGiven_nonneg (S T : Finset (Fin n)) : 0 ≤ openGiven train S T := by
  rw [open_eq]; exact sub_nonneg.2 (level_anti train subset_union_left)

/-- `gibbs` for the rules: a guess of the rules of `T` from the state and the rules of `S`. -/
private theorem open_le (S T : Finset (Fin n)) (q : W × (∀ u : S, V u) → (∀ u : T, V u) → ℝ) (q0 : ∀ b a, 0 ≤ q b a) (q1 : ∀ b, ∑ a, q b a ≤ 1)
    (pos : ∀ x : ∀ u, V u, 0 < q (train x, fun u => x u) fun u => x u) :
    openGiven train S T ≤ (∑ x : ∀ u, V u, -Real.log (q (train x, fun u => x u) fun u => x u)) / Fintype.card (∀ u, V u) := by
  refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) (gibbs (fun x : ∀ u, V u => (train x, fun u : S => x u)) (fun x (u : T) => x u) q q0 q1 pos)) (Nat.cast_nonneg _)
  refine sum_congr rfl fun x _ => ?_
  have a : agree train S x = #{y : ∀ u, V u | (train y, fun u : S => y u) = (train x, fun u : S => x u)} := by
    rw [agree]; congr 1; ext y
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, funext_iff, Subtype.forall]
  have b : agree train (S ∪ T) x = #{y : ∀ u, V u | (train y, fun u : S => y u) = (train x, fun u : S => x u) ∧ (fun u : T => y u) = fun u : T => x u} := by
    rw [agree]; congr 1; ext y
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, funext_iff, Subtype.forall, mem_union, or_imp, forall_and, and_assoc]
  rw [a, b]

/-- The sizes of the rules of `T` bound what is open about them. -/
public theorem openGiven_le_size [∀ u, Nonempty (V u)] (S T : Finset (Fin n)) : openGiven train S T ≤ ∑ u ∈ T, Real.log (Fintype.card (V u)) := by
  have c0 : (0 : ℝ) < Fintype.card (∀ u : T, V u) := by exact_mod_cast Fintype.card_pos
  have hN : (Fintype.card (∀ u, V u) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine (open_le train S T (fun _ _ => (Fintype.card (∀ u : T, V u) : ℝ)⁻¹) (fun _ _ => (inv_pos.2 c0).le) (fun _ => by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ c0.ne']) fun _ => inv_pos.2 c0).trans (le_of_eq ?_)
  simp only [Real.log_inv, neg_neg, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hN, Fintype.card_pi, Nat.cast_prod, Real.log_prod fun u _ => by exact_mod_cast Fintype.card_ne_zero]
  exact sum_coe_sort T fun u => Real.log (Fintype.card (V u))

/-- **To know more leaves less open.** -/
public theorem openGiven_anti {S S' : Finset (Fin n)} (h : S ⊆ S') (T : Finset (Fin n)) : openGiven train S' T ≤ openGiven train S T := by
  -- guess with the shares for `S`
  let cnt : W × (∀ u : S', V u) → ℕ := fun b => #{y : ∀ u, V u | train y = b.1 ∧ ∀ u : S, y u = b.2 ⟨u, h u.2⟩}
  let both : W × (∀ u : S', V u) → (∀ u : T, V u) → ℕ := fun b a => #{y : ∀ u, V u | (train y = b.1 ∧ ∀ u : S, y u = b.2 ⟨u, h u.2⟩) ∧ (fun u : T => y u) = a}
  have sum : ∀ b, ∑ a, both b a = cnt b := fun b => by
    simp only [both, cnt, ← filter_filter]
    exact (card_eq_sum_card_fiberwise fun y _ => mem_univ _).symm
  have ec : ∀ x : ∀ u, V u, cnt (train x, fun u => x u) = agree train S x := fun x => by
    simp only [cnt, agree]; congr 1; ext y; simp only [mem_filter, mem_univ, true_and, Subtype.forall]
  have eb : ∀ x : ∀ u, V u, both (train x, fun u => x u) (fun u => x u) = agree train (S ∪ T) x := fun x => by
    simp only [both, agree]; congr 1; ext y
    simp only [mem_filter, mem_univ, true_and, funext_iff, Subtype.forall, mem_union, or_imp, forall_and, and_assoc]
  refine (open_le train S' T (fun b a => (both b a : ℝ) / cnt b) (fun _ _ => by positivity) (fun b => ?_) fun x => ?_).trans (le_of_eq ?_)
  · rw [← sum_div, ← Nat.cast_sum, sum]; exact div_self_le_one _
  · rw [ec, eb]; exact div_pos (agree_pos train _ x) (agree_pos train S x)
  · rw [openGiven]; congr 1
    exact sum_congr rfl fun x _ => by rw [ec, eb, ← Real.log_inv, inv_div]

omit [Fintype W] in
/-- **What is open about several rules is the sum of what is open about each, one after the other.** The order is `σ`, and each rule is taken with the rules of `T` before it as known. -/
private theorem chain (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) : openGiven train ∅ T = ∑ u ∈ T, openGiven train {v ∈ T | σ v < σ u} {u} := by
  classical
  induction T using Finset.induction_on_max_value σ with
  | empty => simp [openGiven]
  | insert a s ha hmax ih =>
    have lt : ∀ v ∈ s, σ v < σ a := fun v hv => lt_of_le_of_ne (hmax v hv) fun e => ha (σ.injective e ▸ hv)
    rw [sum_insert ha]
    have e1 : (insert a s).filter (fun v => σ v < σ a) = s := by
      ext v; simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨h, l⟩ => h.resolve_left fun e => by simp [e] at l, fun h => ⟨Or.inr h, lt v h⟩⟩
    have e2 : ∀ u ∈ s, (insert a s).filter (fun v => σ v < σ u) = s.filter fun v => σ v < σ u := fun u hu => by
      ext v; simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨h, l⟩ => ⟨h.resolve_left fun e => absurd l (by rw [e]; exact not_lt.2 (lt u hu).le), l⟩, fun ⟨h, l⟩ => ⟨Or.inr h, l⟩⟩
    rw [e1, sum_congr rfl fun u hu => by rw [e2 u hu], ← ih]
    simp only [open_eq, empty_union]
    rw [union_comm s {a}, ← insert_eq]; ring

/-- **What is open about several rules is at most the sum of what is open about each alone.** -/
public theorem openGiven_le_sum (T : Finset (Fin n)) : openGiven train ∅ T ≤ ∑ u ∈ T, openGiven train ∅ {u} := by
  rw [chain train (Equiv.refl _)]; exact sum_le_sum fun u _ => openGiven_anti train (empty_subset _) _

/-- **A model with `|W|` states leaves at least the rest open.** -/
public theorem size_sub_le_openGiven [∀ u, Nonempty (V u)] [Nonempty W] : ∑ u, Real.log (Fintype.card (V u)) - Real.log (Fintype.card W) ≤ openGiven train ∅ univ := by
  have c0 : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hN : (0 : ℝ) < Fintype.card (∀ u, V u) := by exact_mod_cast Fintype.card_pos
  have g := gibbs (fun _ : ∀ u, V u => ()) train (fun _ _ => (Fintype.card W : ℝ)⁻¹) (fun _ _ => (inv_pos.2 c0).le) (fun _ => by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ c0.ne']) fun _ => inv_pos.2 c0
  have a : ∀ x, #{y : ∀ u, V u | True ∧ train y = train x} = agree train ∅ x := fun x => by simp [agree]
  have one : ∀ x, agree train univ x = 1 := fun x => by
    rw [agree, card_eq_one]; exact ⟨x, by ext y; simp only [mem_filter, mem_univ, true_and, true_implies, mem_singleton]; exact ⟨fun h => funext h.2, fun h => h ▸ ⟨rfl, fun _ => rfl⟩⟩⟩
  simp only [filter_true, card_univ, Real.log_inv, neg_neg, sum_const, nsmul_eq_mul, a] at g
  have e : ∑ u, Real.log (Fintype.card (V u)) = Real.log (Fintype.card (∀ u, V u)) := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun u _ => by exact_mod_cast Fintype.card_ne_zero]
  rw [e, openGiven, le_div_iff₀ hN]
  simp only [empty_union, one, Nat.cast_one, div_one]
  have s : ∑ x : ∀ u, V u, Real.log (Fintype.card (∀ u, V u) / agree train ∅ x) = Fintype.card (∀ u, V u) * Real.log (Fintype.card (∀ u, V u)) - ∑ x : ∀ u, V u, Real.log (agree train ∅ x) := by
    rw [sum_congr rfl fun x _ => Real.log_div hN.ne' (agree_pos train ∅ x).ne', sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [s] at g; linarith

/-! ### Tasks that need several rules -/

variable {I : Type*} [Fintype I] (A : I → Finset (Fin n))

/-- **The demand for a rule:** the use of all tasks that need it. -/
@[expose] public def demand (f : I → ℝ) (u : Fin n) : ℝ := ∑ i with u ∈ A i, f i

/-- The average address of the task `i`: to give the values of all rules in `A i`. -/
@[expose] public noncomputable def taskLoss {Θ : Type*} (q : Θ → ∀ i, (∀ u : A i, V u) → ℝ) (train : (∀ u, V u) → Θ) (i : I) : ℝ :=
  (∑ x : ∀ u, V u, -Real.log (q (train x) i fun u => x u)) / Fintype.card (∀ u, V u)

/-- What is open about the rule `u`, if the rules before it in the order `σ` are known. -/
@[expose] public noncomputable def prefixOpen (σ : Equiv.Perm (Fin n)) (u : Fin n) : ℝ := openGiven train {v | σ v < σ u} {u}

omit [Fintype I] in
/-- **No model answers a task better than its state allows.** -/
public theorem condEntropy_le_taskLoss (q : W → ∀ i, (∀ u : A i, V u) → ℝ) (q0 : ∀ w i y, 0 ≤ q w i y) (q1 : ∀ w i, ∑ y, q w i y ≤ 1)
    (pos : ∀ (x : ∀ u, V u) i, 0 < q (train x) i fun u => x u) (i : I) : openGiven train ∅ (A i) ≤ taskLoss A q train i :=
  open_le train ∅ (A i) (fun b => q b.1 i) (fun b => q0 b.1 i) (fun b => q1 b.1 i) fun x => pos x i

omit [Fintype I] [Fintype W] in
/-- **Some way to read the state answers every task as well as the state allows.** -/
public theorem exists_best_reader : ∃ q : W → ∀ i, (∀ u : A i, V u) → ℝ, (∀ w i y, 0 ≤ q w i y) ∧ (∀ w i, ∑ y, q w i y ≤ 1) ∧
    (∀ (x : ∀ u, V u) i, 0 < q (train x) i fun u => x u) ∧ ∀ i, taskLoss A q train i = openGiven train ∅ (A i) := by
  let cnt : W → ℕ := fun w => #{y : ∀ u, V u | train y = w}
  let both : W → ∀ i, (∀ u : A i, V u) → ℕ := fun w i a => #{y : ∀ u, V u | train y = w ∧ (fun u : A i => y u) = a}
  have ec : ∀ x, cnt (train x) = agree train ∅ x := fun x => by simp [cnt, agree]
  have eb : ∀ (x : ∀ u, V u) i, both (train x) i (fun u => x u) = agree train (∅ ∪ A i) x := fun x i => by
    simp only [both, agree]; congr 1; ext y
    simp only [mem_filter, mem_univ, true_and, funext_iff, Subtype.forall, empty_union]
  refine ⟨fun w i a => (both w i a : ℝ) / cnt w, fun _ _ _ => by positivity, fun w i => ?_, fun x i => ?_, fun i => ?_⟩
  · have : ∑ a, both w i a = cnt w := by
      simp only [both, cnt, ← filter_filter]
      exact (card_eq_sum_card_fiberwise fun y _ => mem_univ _).symm
    rw [← sum_div, ← Nat.cast_sum, this]; exact div_self_le_one _
  · show (0 : ℝ) < both (train x) i (fun u => x u) / cnt (train x)
    rw [ec, eb]; exact div_pos (agree_pos train _ x) (agree_pos train ∅ x)
  · rw [taskLoss, openGiven]; congr 1
    exact sum_congr rfl fun x _ => by rw [ec, eb, ← Real.log_inv, inv_div]

/-- **Every rule is paid for by all tasks that need it.** For any way to store the rules, and any order of them, what is open about each rule, given those before it, times its demand adds up to at most what is open about the tasks, times their use. -/
public theorem weighted_shearer_condEntropy (σ : Equiv.Perm (Fin n)) {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ u, demand A f u * prefixOpen train σ u ≤ ∑ i, f i * openGiven train ∅ (A i) := by
  classical
  calc ∑ u, demand A f u * prefixOpen train σ u = ∑ i, f i * ∑ u ∈ A i, prefixOpen train σ u := by
        simp only [demand, sum_mul, mul_sum, sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_subset (subset_univ (A i)) fun u _ hu => by rw [if_neg hu, zero_mul]]
        exact sum_congr rfl fun u hu => by rw [if_pos hu]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
        rw [chain train σ]
        exact sum_le_sum fun u _ => openGiven_anti train (fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩) _) (hf i)

variable [∀ u, Nonempty (V u)] [Nonempty W]

/-- What one rule adds to the distance from the bound. -/
private theorem slack (q : W → ∀ i, (∀ u : A i, V u) → ℝ) (q0 : ∀ w i y, 0 ≤ q w i y) (q1 : ∀ w i, ∑ y, q w i y ≤ 1) (pos : ∀ (x : ∀ u, V u) i, 0 < q (train x) i fun u => x u)
    {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) {t : ℝ} (ht : 0 ≤ t) (σ : Equiv.Perm (Fin n)) :
    ∑ u, (demand A f u * prefixOpen train σ u - min (demand A f u) t * Real.log (Fintype.card (V u)) + t * (Real.log (Fintype.card (V u)) - prefixOpen train σ u))
        ≤ ∑ i, f i * taskLoss A q train i - (∑ u, min (demand A f u) t * Real.log (Fintype.card (V u)) - t * Real.log (Fintype.card W)) ∧
      ∀ u, max (demand A f u - t) 0 * prefixOpen train σ u
        ≤ demand A f u * prefixOpen train σ u - min (demand A f u) t * Real.log (Fintype.card (V u)) + t * (Real.log (Fintype.card (V u)) - prefixOpen train σ u) := by
  constructor
  · have a := (weighted_shearer_condEntropy train A σ hf).trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (condEntropy_le_taskLoss train A q q0 q1 pos i) (hf i))
    have b : openGiven train ∅ univ = ∑ u, prefixOpen train σ u := chain train σ univ
    have c := mul_le_mul_of_nonneg_left (size_sub_le_openGiven train) ht
    rw [b] at c
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    linarith
  · intro u
    have p0 : 0 ≤ prefixOpen train σ u := openGiven_nonneg train _ _
    have p1 : prefixOpen train σ u ≤ Real.log (Fintype.card (V u)) := (openGiven_le_size train _ _).trans (le_of_eq (sum_singleton _ _))
    rcases le_total (demand A f u) t with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      have := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 p1); linarith
    · rw [min_eq_right h, max_eq_left (by linarith)]; linarith

/-- **The price of shared rules.** Tasks need sets of rules, which can overlap in any way. For every price `t`, and every way to store the rules in `|W|` states, also in mixed form, the loss is at least the memory bound with the demand for each rule in place of the use of a fact. -/
public theorem shared_rule_price_le (q : W → ∀ i, (∀ u : A i, V u) → ℝ) (q0 : ∀ w i y, 0 ≤ q w i y) (q1 : ∀ w i, ∑ y, q w i y ≤ 1) (pos : ∀ (x : ∀ u, V u) i, 0 < q (train x) i fun u => x u)
    {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) {t : ℝ} (ht : 0 ≤ t) :
    ∑ u, min (demand A f u) t * Real.log (Fintype.card (V u)) - t * Real.log (Fintype.card W) ≤ ∑ i, f i * taskLoss A q train i := by
  obtain ⟨a, b⟩ := slack train A q q0 q1 pos hf ht (Equiv.refl _)
  have := (sum_nonneg fun u (_ : u ∈ univ) => (mul_nonneg (le_max_right (demand A f u - t) 0) (openGiven_nonneg train _ _)).trans (b u)).trans a
  linarith

omit [Fintype W] [∀ u, Nonempty (V u)] [Nonempty W] in
private theorem first (u : Fin n) : ∃ σ : Equiv.Perm (Fin n), prefixOpen train σ u = openGiven train ∅ {u} := by
  refine ⟨Equiv.swap u ⟨0, u.pos⟩, ?_⟩
  rw [prefixOpen, Equiv.swap_apply_left]
  congr 1
  exact filter_eq_empty_iff.2 fun v _ h => absurd (Fin.lt_def.1 h) (Nat.not_lt_zero _)

/-- **A model near the best knows every rule in high demand.** If its loss is within `g` of the bound at the price `t`, at most `g / (demand - t)` is open about a rule, both alone and given any rules before it. -/
public theorem shared_rule_above_price_le (q : W → ∀ i, (∀ u : A i, V u) → ℝ) (q0 : ∀ w i y, 0 ≤ q w i y) (q1 : ∀ w i, ∑ y, q w i y ≤ 1)
    (pos : ∀ (x : ∀ u, V u) i, 0 < q (train x) i fun u => x u) {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) {t g : ℝ} (ht : 0 ≤ t)
    (near : ∑ i, f i * taskLoss A q train i ≤ ∑ u, min (demand A f u) t * Real.log (Fintype.card (V u)) - t * Real.log (Fintype.card W) + g) {u : Fin n} (hu : t < demand A f u) :
    openGiven train ∅ {u} ≤ g / (demand A f u - t) ∧ ∀ σ, prefixOpen train σ u ≤ g / (demand A f u - t) := by
  have all : ∀ σ, prefixOpen train σ u ≤ g / (demand A f u - t) := fun σ => by
    obtain ⟨a, b⟩ := slack train A q q0 q1 pos hf ht σ
    have c := single_le_sum (f := fun u => demand A f u * prefixOpen train σ u - min (demand A f u) t * Real.log (Fintype.card (V u)) + t * (Real.log (Fintype.card (V u)) - prefixOpen train σ u))
      (fun u _ => (mul_nonneg (le_max_right (demand A f u - t) 0) (openGiven_nonneg train _ _)).trans (b u)) (mem_univ u)
    have d := (b u).trans (c.trans a)
    rw [max_eq_left (sub_pos.2 hu).le] at d
    rw [le_div_iff₀ (sub_pos.2 hu)]; linarith
  obtain ⟨σ, h⟩ := first train u
  exact ⟨h ▸ all σ, all⟩

omit [Fintype W] [∀ u, Nonempty (V u)] [Nonempty W] in
private theorem order_first (S : Finset (Fin n)) : ∃ σ : Equiv.Perm (Fin n), ∀ u ∈ S, ∀ v, σ v < σ u → v ∈ S := by
  classical
  let f : Fin n → ℕ := fun u => if u ∈ S then u.val else n + u.val
  have hf : Function.Injective f := fun u v h => by
    have hu := u.2; have hv := v.2
    simp only [f] at h
    split_ifs at h <;> exact Fin.ext (by omega)
  have hc : #(univ.image f) = n := by rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  let e : Fin n ≃o (univ.image f) := (univ.image f).orderIsoOfFin hc
  let g : Fin n → Fin n := fun u => e.symm ⟨f u, mem_image_of_mem f (mem_univ u)⟩
  have hg : Function.Injective g := fun u v h => hf (congrArg Subtype.val (e.symm.injective h))
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg), fun u hu v hv => ?_⟩
  have hlt : f v < f u := by
    have h1 : g v < g u := hv
    have h2 : e (g v) < e (g u) := e.lt_iff_lt.2 h1
    simpa [g] using h2
  by_contra hvn
  have hu' := u.2
  simp only [f, hu, hvn, if_true, if_false] at hlt
  omega

/-- **A model near the best knows every set of rules in high demand, with a single `g / d` error.** By placing the whole set `S` first in the chain order, the gap `g` is shared across `S` instead of paid once per rule. -/
public theorem shared_rule_set_above_price_le (q : W → ∀ i, (∀ u : A i, V u) → ℝ) (q0 : ∀ w i y, 0 ≤ q w i y) (q1 : ∀ w i, ∑ y, q w i y ≤ 1)
    (pos : ∀ (x : ∀ u, V u) i, 0 < q (train x) i fun u => x u) {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) {t g d : ℝ} (ht : 0 ≤ t) (hd : 0 < d)
    (near : ∑ i, f i * taskLoss A q train i ≤ ∑ u, min (demand A f u) t * Real.log (Fintype.card (V u)) - t * Real.log (Fintype.card W) + g)
    {S : Finset (Fin n)} (high : ∀ u ∈ S, t + d ≤ demand A f u) : openGiven train ∅ S ≤ g / d := by
  classical
  obtain ⟨σ, first⟩ := order_first S
  obtain ⟨a, b⟩ := slack train A q q0 q1 pos hf ht σ
  have eqS : openGiven train ∅ S = ∑ u ∈ S, prefixOpen train σ u := by
    rw [chain train σ S]
    refine sum_congr rfl fun u hu => ?_
    rw [prefixOpen]; congr 1; ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨first u hu v h, h⟩⟩
  rw [le_div_iff₀ hd, eqS, sum_mul]
  have hS : ∑ u ∈ S, prefixOpen train σ u * d ≤ ∑ u ∈ S, (demand A f u * prefixOpen train σ u - min (demand A f u) t * Real.log (Fintype.card (V u)) + t * (Real.log (Fintype.card (V u)) - prefixOpen train σ u)) :=
    sum_le_sum fun u hu => by
      have p0 : 0 ≤ prefixOpen train σ u := openGiven_nonneg train _ _
      have du : d ≤ demand A f u - t := by linarith [high u hu]
      have m : max (demand A f u - t) 0 = demand A f u - t := max_eq_left (hd.le.trans du)
      calc prefixOpen train σ u * d = d * prefixOpen train σ u := mul_comm _ _
        _ ≤ (demand A f u - t) * prefixOpen train σ u := mul_le_mul_of_nonneg_right du p0
        _ ≤ _ := m ▸ b u
  have sub := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun u _ _ =>
    (mul_nonneg (le_max_right (demand A f u - t) 0) (openGiven_nonneg train _ _)).trans (b u)
  linarith

/-- **A model near the best knows nothing of rules in low demand.** If every rule in `D` has demand at most `t - d`, at least `∑ u ∈ D, log |V u| - g / d` remains open about `D`. -/
public theorem shared_rule_set_below_price_le (q : W → ∀ i, (∀ u : A i, V u) → ℝ) (q0 : ∀ w i y, 0 ≤ q w i y) (q1 : ∀ w i, ∑ y, q w i y ≤ 1)
    (pos : ∀ (x : ∀ u, V u) i, 0 < q (train x) i fun u => x u) {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) {t g d : ℝ} (ht : 0 ≤ t) (hd : 0 < d)
    (near : ∑ i, f i * taskLoss A q train i ≤ ∑ u, min (demand A f u) t * Real.log (Fintype.card (V u)) - t * Real.log (Fintype.card W) + g)
    {D : Finset (Fin n)} (low : ∀ u ∈ D, demand A f u + d ≤ t) : ∑ u ∈ D, Real.log (Fintype.card (V u)) - g / d ≤ openGiven train ∅ D := by
  classical
  obtain ⟨a, b⟩ := slack train A q q0 q1 pos hf ht (Equiv.refl _)
  have key : ∑ u ∈ D, (Real.log (Fintype.card (V u)) - prefixOpen train (Equiv.refl _) u) ≤ g / d := by
    rw [le_div_iff₀ hd, sum_mul]
    have hD : ∑ u ∈ D, (Real.log (Fintype.card (V u)) - prefixOpen train (Equiv.refl _) u) * d
        ≤ ∑ u ∈ D, (demand A f u * prefixOpen train (Equiv.refl _) u - min (demand A f u) t * Real.log (Fintype.card (V u)) + t * (Real.log (Fintype.card (V u)) - prefixOpen train (Equiv.refl _) u)) :=
      sum_le_sum fun u hu => by
        have p1 : prefixOpen train (Equiv.refl _) u ≤ Real.log (Fintype.card (V u)) := (openGiven_le_size train _ _).trans (le_of_eq (sum_singleton _ _))
        rw [min_eq_left (by linarith [low u hu])]
        nlinarith [mul_le_mul_of_nonneg_right (low u hu) (sub_nonneg.2 p1)]
    have sub := sum_le_sum_of_subset_of_nonneg (subset_univ D) fun u _ _ =>
      (mul_nonneg (le_max_right (demand A f u - t) 0) (openGiven_nonneg train _ _)).trans (b u)
    linarith
  have leD : ∑ u ∈ D, prefixOpen train (Equiv.refl _) u ≤ openGiven train ∅ D := by
    rw [chain train (Equiv.refl _) D]
    exact sum_le_sum fun u _ => openGiven_anti train (fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩) _
  rw [sum_sub_distrib] at key
  linarith

/-! ### A task that is never trained -/

/-- The demand for a rule from all tasks except `h`. -/
@[expose] public def demandWithout [DecidableEq I] (f : I → ℝ) (h : I) (u : Fin n) : ℝ := ∑ i with i ≠ h ∧ u ∈ A i, f i

omit [∀ u, Fintype (V u)] [∀ u, DecidableEq (V u)] [∀ u, Nonempty (V u)] in
private theorem demand_eq_without [DecidableEq I] {f : I → ℝ} {h : I} (zero : f h = 0) (u : Fin n) : demand A f u = demandWithout A f h u := by
  simp only [demand, demandWithout, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases k : i = h
  · subst k; simp [zero]
  · simp [k]

/-- **What filtering protects and what it cannot.** The task `h` has no weight in training, and the model is within `g` of the bound at the price `t` on the other tasks.
For any `S ⊆ A h` whose rules have harmless demand at least `t + d`, and any `D ⊆ A h` whose rules have harmless demand at most `t - d`:
(1) every reader loses at least `∑ u ∈ D, log |V u| - g / d` on `h` (what the filter protects), and
(2) some reader loses at most `∑ u ∈ A h \ S, log |V u| + g / d` on `h` (what harmless demand leaks into the weights, with a single `g / d` error). -/
public theorem zero_data_dual_use_overhang [DecidableEq I] (q : W → ∀ i, (∀ u : A i, V u) → ℝ) (q0 : ∀ w i y, 0 ≤ q w i y) (q1 : ∀ w i, ∑ y, q w i y ≤ 1)
    (pos : ∀ (x : ∀ u, V u) i, 0 < q (train x) i fun u => x u) {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) {h : I} (zero : f h = 0) {t g d : ℝ} (ht : 0 ≤ t) (hd : 0 < d)
    (near : ∑ i, f i * taskLoss A q train i ≤ ∑ u, min (demand A f u) t * Real.log (Fintype.card (V u)) - t * Real.log (Fintype.card W) + g)
    {S D : Finset (Fin n)} (hS : S ⊆ A h) (high : ∀ u ∈ S, t + d ≤ demandWithout A f h u) (hD : D ⊆ A h) (low : ∀ u ∈ D, demandWithout A f h u + d ≤ t) :
    ∑ u ∈ D, Real.log (Fintype.card (V u)) - g / d ≤ openGiven train ∅ (A h) ∧
    openGiven train ∅ (A h) ≤ ∑ u ∈ A h \ S, Real.log (Fintype.card (V u)) + g / d ∧
    ∃ q' : W → ∀ i, (∀ u : A i, V u) → ℝ, (∀ w i y, 0 ≤ q' w i y) ∧ (∀ w i, ∑ y, q' w i y ≤ 1) ∧ (∀ (x : ∀ u, V u) i, 0 < q' (train x) i fun u => x u) ∧ taskLoss A q' train h = openGiven train ∅ (A h) := by
  have lo : ∑ u ∈ D, Real.log (Fintype.card (V u)) - g / d ≤ openGiven train ∅ D :=
    shared_rule_set_below_price_le train A q q0 q1 pos hf ht hd near fun u hu => by rw [demand_eq_without A zero]; exact low u hu
  have monoD : openGiven train ∅ D ≤ openGiven train ∅ (A h) := by
    simp only [open_eq, empty_union]; exact sub_le_sub_left (level_anti train hD) _
  have hi : openGiven train ∅ S ≤ g / d :=
    shared_rule_set_above_price_le train A q q0 q1 pos hf ht hd near fun u hu => by rw [demand_eq_without A zero]; exact high u hu
  have splitS : openGiven train ∅ (A h) = openGiven train ∅ S + openGiven train S (A h \ S) := by
    simp only [open_eq, empty_union, union_sdiff_of_subset hS]; ring
  have restS : openGiven train S (A h \ S) ≤ ∑ u ∈ A h \ S, Real.log (Fintype.card (V u)) := openGiven_le_size train S (A h \ S)
  obtain ⟨q', a, b, c, e⟩ := exists_best_reader train A
  exact ⟨lo.trans monoD, by linarith, ⟨q', a, b, c, e h⟩⟩

omit [Nonempty W] [Fintype W] [DecidableEq W] in
/-- **Storing the rules in highest demand is best.** If the price `t` separates the demand for the rules of `R` from that for the others, the model that stores the rules of `R` reaches the bound. Its loss on every task is the size of the rules that the task needs and that are not in `R`. -/
public theorem shared_rule_price_attained (R : Finset (Fin n)) (f : I → ℝ) {t : ℝ} (hR : ∀ u ∈ R, t ≤ demand A f u) (hn : ∀ u ∉ R, demand A f u ≤ t) :
    ∃ q : (∀ u : R, V u) → ∀ i, (∀ u : A i, V u) → ℝ, (∀ w i y, 0 ≤ q w i y) ∧ (∀ w i, ∑ y, q w i y ≤ 1) ∧ (∀ (x : ∀ u, V u) i, 0 < q (fun u => x u) i fun u => x u) ∧
      (∀ i, taskLoss A q (fun x (u : R) => x u) i = ∑ u ∈ A i \ R, Real.log (Fintype.card (V u))) ∧
      ∑ i, f i * taskLoss A q (fun x (u : R) => x u) i = ∑ u, min (demand A f u) t * Real.log (Fintype.card (V u)) - t * Real.log (Fintype.card (∀ u : R, V u)) := by
  classical
  have c0 : ∀ u, (0 : ℝ) < Fintype.card (V u) := fun u => by exact_mod_cast Fintype.card_pos
  have hN : (Fintype.card (∀ u, V u) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let g : (∀ u : R, V u) → ∀ u, V u → ℝ := fun w u y => if h : u ∈ R then (if y = w ⟨u, h⟩ then 1 else 0) else (Fintype.card (V u) : ℝ)⁻¹
  have g0 : ∀ w u y, 0 ≤ g w u y := fun w u y => by simp only [g]; split_ifs; exacts [zero_le_one, le_rfl, (inv_pos.2 (c0 u)).le]
  have g1 : ∀ w u, ∑ y, g w u y = 1 := fun w u => by
    by_cases h : u ∈ R
    · simp [g, h]
    · simp only [g, h, dif_neg, not_false_iff, sum_const, card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ (c0 u).ne'
  have gx : ∀ (x : ∀ u, V u) u, g (fun u => x u) u (x u) = if u ∈ R then 1 else (Fintype.card (V u) : ℝ)⁻¹ := fun x u => by by_cases h : u ∈ R <;> simp [g, h]
  have gp : ∀ (x : ∀ u, V u) u, 0 < g (fun u => x u) u (x u) := fun x u => by rw [gx]; split_ifs; exacts [one_pos, inv_pos.2 (c0 u)]
  let q : (∀ u : R, V u) → ∀ i, (∀ u : A i, V u) → ℝ := fun w i y => ∏ u : A i, g w u (y u)
  have loss : ∀ i, taskLoss A q (fun x (u : R) => x u) i = ∑ u ∈ A i \ R, Real.log (Fintype.card (V u)) := fun i => by
    have : ∀ x : ∀ u, V u, -Real.log (q (fun u => x u) i fun u => x u) = ∑ u ∈ A i \ R, Real.log (Fintype.card (V u)) := fun x => by
      simp only [q]
      rw [Real.log_prod fun (u : A i) _ => (gp x u).ne', sum_coe_sort (A i) fun u => Real.log (g (fun u => x u) u (x u)), ← sum_neg_distrib, sdiff_eq_filter, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      rw [gx]; by_cases h : u ∈ R <;> simp [h]
    simp only [taskLoss, this, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hN
  refine ⟨q, fun w i y => prod_nonneg fun u _ => g0 _ _ _, fun w i => ?_, fun x i => prod_pos fun u _ => gp x u, loss, ?_⟩
  · have : ∑ y : ∀ u : A i, V u, q w i y = ∏ u : A i, ∑ y, g w u y := by rw [prod_univ_sum, Fintype.piFinset_univ]
    rw [this]; simp [g1]
  · have lg : Real.log (Fintype.card (∀ u : R, V u)) = ∑ u ∈ R, Real.log (Fintype.card (V u)) := by
      rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun (u : R) _ => (c0 u).ne']
      exact sum_coe_sort R fun u => Real.log (Fintype.card (V u))
    have swap : ∑ i, f i * ∑ u ∈ A i \ R, Real.log (Fintype.card (V u)) = ∑ u ∈ Rᶜ, demand A f u * Real.log (Fintype.card (V u)) := by
      simp only [demand, sum_mul, mul_sum, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [show A i \ R = Rᶜ.filter (· ∈ A i) by ext u; simp [and_comm], sum_filter]
      exact sum_congr rfl fun u _ => by split_ifs <;> simp
    simp only [loss]
    have a : ∑ u ∈ R, min (demand A f u) t * Real.log (Fintype.card (V u)) = ∑ u ∈ R, t * Real.log (Fintype.card (V u)) := sum_congr rfl fun u hu => by rw [min_eq_right (hR u hu)]
    have b : ∑ u ∈ Rᶜ, min (demand A f u) t * Real.log (Fintype.card (V u)) = ∑ u ∈ Rᶜ, demand A f u * Real.log (Fintype.card (V u)) :=
      sum_congr rfl fun u hu => by rw [min_eq_left (hn u (mem_compl.1 hu))]
    rw [swap, lg, ← sum_add_sum_compl R fun u => min (demand A f u) t * Real.log (Fintype.card (V u)), a, b, mul_sum]
    ring

omit [Nonempty W] [Fintype W] [DecidableEq W] in
/-- **A best model can have a skill that no training example asked for.** The task `h` has no weight in training, and the other tasks demand each rule that it needs. The model that stores the rules in highest demand reaches the bound, and its loss on `h` is zero. -/
public theorem zero_data_overhang_attained [DecidableEq I] (R : Finset (Fin n)) (f : I → ℝ) {h : I} (zero : f h = 0) {t : ℝ} (hR : ∀ u ∈ R, t ≤ demandWithout A f h u)
    (hn : ∀ u ∉ R, demandWithout A f h u ≤ t) (needs : A h ⊆ R) :
    ∃ q : (∀ u : R, V u) → ∀ i, (∀ u : A i, V u) → ℝ, (∀ w i y, 0 ≤ q w i y) ∧ (∀ w i, ∑ y, q w i y ≤ 1) ∧ (∀ (x : ∀ u, V u) i, 0 < q (fun u => x u) i fun u => x u) ∧
      ∑ i, f i * taskLoss A q (fun x (u : R) => x u) i = ∑ u, min (demand A f u) t * Real.log (Fintype.card (V u)) - t * Real.log (Fintype.card (∀ u : R, V u)) ∧
      taskLoss A q (fun x (u : R) => x u) h = 0 := by
  obtain ⟨q, q0, q1, pos, loss, e⟩ := shared_rule_price_attained (V := V) A R f (fun u hu => by rw [demand_eq_without A zero]; exact hR u hu) fun u hu => by rw [demand_eq_without A zero]; exact hn u hu
  exact ⟨q, q0, q1, pos, e, by rw [loss, sdiff_eq_empty_iff_subset.2 needs, sum_empty]⟩

end Rules

end AISafetyAtlas.Learning.SharedRuleCapacity

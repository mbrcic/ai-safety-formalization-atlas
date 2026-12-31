module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# What a short address needs: sharp predictions, a program, or a host

The *address* of a text is minus the logarithm of the chance that a model gives it. A long text can have a short address for two reasons: each token is predicted almost surely, or a short program computes the text.

* `length_mul_le` -- **reciting costs in proportion to the length:** at least `n * c`, if no token gets more than `exp (-c)`.
* `softmax_le`, `spread_ge` -- logits that differ by at most `R` cannot be surer than `1 / (1 + (|V| - 1) * exp (-R))`. For a fixed address, `R` has to grow only like `log n`, so the range of the logits is a weak limit.
* `card_computed_le` -- **computing does not avoid the count.** At most `exp b` texts are computed with an address of at most `b`, however long they are.
* `program_le`, `program_lt_rote` -- the address of a computed text is at most that of a program for it, whatever its length. So from some length on, computing beats reciting.
* `guests_le` -- **a fixed host needs a different context for each guest.** What a small model does not hold in its weights has to come in through the context.
* `host_le` -- running a model inside another costs the description of the guest once, and nothing for each token.

## Scope

* `length_mul_le` is about the chance to draw the whole text. Decoding that always takes the most likely token can give a long text exactly although its address is long.
* Programs either give one text or none. Their running time is not counted.
* `guests_le` counts behaviours. That a transformer can in fact be a host is proved elsewhere and not here: R. Qiu and others (arXiv:2411.01992), Theorem 3.1, for all computable functions with a chain of thought of any
  length, and J. Liu, A. Andoni and D. Hsu (arXiv:2605.31423), Theorem 3.1, for all transformers of a given size, with the guest given by the embedding.

## Provenance

The counts are Kraft's inequality and the counting argument of Kolmogorov complexity. `program_le` and `host_le` are the invariance theorem for a mixture.
-/

namespace AISafetyAtlas.Learning.AddressLimits

open Finset

/-- Logits that differ by at most `R` give no token more than `1 / (1 + (|V| - 1) * exp (-R))`. -/
public theorem softmax_le {V : Type*} [Fintype V] (z : V → ℝ) {R : ℝ}
    (hR : ∀ i j, z i - z j ≤ R) (i : V) :
    Real.exp (z i) / ∑ j, Real.exp (z j) ≤ 1 / (1 + (Fintype.card V - 1) * Real.exp (-R)) := by
  classical
  have hV : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have : (1 + (Fintype.card V - 1) * Real.exp (-R)) * Real.exp (z i) ≤ ∑ j, Real.exp (z j) := by
    rw [← add_sum_erase univ _ (mem_univ i), add_mul, one_mul]
    have h : ∑ _j ∈ univ.erase i, Real.exp (-R) * Real.exp (z i) ≤ ∑ j ∈ univ.erase i, Real.exp (z j) :=
      sum_le_sum fun j _ => by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hR i j])
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
      Nat.cast_sub (by exact_mod_cast hV), Nat.cast_one] at h
    linarith
  have c : 0 < 1 + ((Fintype.card V : ℝ) - 1) * Real.exp (-R) := by
    have := mul_nonneg (sub_nonneg.2 hV) (Real.exp_pos (-R)).le
    linarith
  rw [div_le_div_iff₀ (lt_of_lt_of_le (mul_pos c (Real.exp_pos _)) this) c]
  linarith

/-- **Reciting costs in proportion to the length.** If no token gets more than `exp (-c)`, a text of `n` tokens has an address of at least `n * c`. -/
public theorem length_mul_le {n : ℕ} {p : Fin n → ℝ} {c : ℝ} (hp : ∀ i, 0 < p i) (h : ∀ i, p i ≤ Real.exp (-c)) :
    n * c ≤ ∑ i, -Real.log (p i) := by
  have := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) =>
    show c ≤ -Real.log (p i) by linarith [(Real.log_le_iff_le_exp (hp i)).2 (h i)]
  simpa using this

/-- **How sharp the logits must be.** If the logits differ by at most `R` and a text of `n` tokens has an address of at most `b`, then
`(|V| - 1) / (exp (b / n) - 1) ≤ exp R`. So for a fixed address the spread has to grow like `log n`. -/
public theorem spread_ge {V : Type*} [Fintype V] {n : ℕ} (hn : 0 < n) (hV : 2 ≤ Fintype.card V) (z : Fin n → V → ℝ) (x : Fin n → V)
    {R b : ℝ} (hR : ∀ i u v, z i u - z i v ≤ R)
    (hb : ∑ i, -Real.log (Real.exp (z i (x i)) / ∑ v, Real.exp (z i v)) ≤ b) :
    (Fintype.card V - 1) / (Real.exp (b / n) - 1) ≤ Real.exp R := by
  have hV' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  set D := 1 + ((Fintype.card V : ℝ) - 1) * Real.exp (-R)
  have pos : 0 < ((Fintype.card V : ℝ) - 1) * Real.exp (-R) := mul_pos (by linarith) (Real.exp_pos _)
  have D0 : 0 < D := by simp only [D]; linarith
  have l := length_mul_le (c := Real.log D)
    (p := fun i => Real.exp (z i (x i)) / ∑ v, Real.exp (z i v))
    (fun i => div_pos (Real.exp_pos _) (sum_pos (fun v _ => Real.exp_pos _) ⟨x i, mem_univ _⟩))
    fun i => by
      rw [Real.exp_neg, Real.exp_log D0, ← one_div]
      exact softmax_le (z i) (hR i) (x i)
  have : Real.log D ≤ b / n := by rw [le_div_iff₀ n0]; linarith
  have h := (Real.log_le_iff_le_exp D0).1 this
  have g : ((Fintype.card V : ℝ) - 1) * Real.exp (-R) ≤ Real.exp (b / n) - 1 := by
    simp only [D] at h; linarith
  rw [div_le_iff₀ (lt_of_lt_of_le pos g)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos R)] at g
  linarith

variable {P X : Type*} [Fintype P] [DecidableEq X]
/-- The chance that a program drawn from `q` and then run gives `x`. -/
@[expose] public noncomputable def runProb (q : P → ℝ) (run : P → Option X) (x : X) : ℝ := ∑ p with run p = some x, q p

/-- The chances of the computed texts add up to at most one. -/
public theorem sum_runProb_le (q : P → ℝ) (h0 : ∀ p, 0 ≤ q p) (h1 : ∑ p, q p ≤ 1) (run : P → Option X) (S : Finset X) :
    ∑ x ∈ S, runProb q run x ≤ 1 := by
  classical
  refine le_trans ?_ h1
  simp only [runProb]
  rw [← sum_biUnion]
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => h0 p
  · intro x _ y _ ne
    refine disjoint_left.2 fun p hx hy => ne ?_
    exact Option.some_injective _ ((mem_filter.1 hx).2.symm.trans (mem_filter.1 hy).2)

/-- **Computing does not avoid the count.** At most `exp b` texts are computed with an address of at most `b`, however long they are. -/
public theorem card_computed_le (q : P → ℝ) (h0 : ∀ p, 0 ≤ q p) (h1 : ∑ p, q p ≤ 1) (run : P → Option X)
    (S : Finset X) (b : ℝ) (hS : ∀ x ∈ S, Real.exp (-b) ≤ runProb q run x) : (#S : ℝ) ≤ Real.exp b := by
  have h : (#S : ℝ) * Real.exp (-b) ≤ 1 := by
    rw [← nsmul_eq_mul]; exact (card_nsmul_le_sum S _ _ hS).trans (sum_runProb_le q h0 h1 run S)
  rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos b), one_mul] at h

/-- A computed text has an address no longer than that of any program for it. Its length does not matter. -/
public theorem program_le (q : P → ℝ) (h0 : ∀ p, 0 ≤ q p) (run : P → Option X) {p : P} {x : X} (hp : 0 < q p)
    (h : run p = some x) : -Real.log (runProb q run x) ≤ -Real.log (q p) :=
  neg_le_neg <| Real.log_le_log hp <| single_le_sum (f := q) (fun r _ => h0 r) (mem_filter.2 ⟨mem_univ _, h⟩)

/-- **From some length on, computing beats reciting:** as soon as `n * c` is more than the address of one program. -/
public theorem program_lt_rote (q : P → ℝ) (h0 : ∀ p, 0 ≤ q p) (run : P → Option X) {p : P} {x : X} (hp : 0 < q p)
    (h : run p = some x) {n : ℕ} {t : Fin n → ℝ} {c : ℝ} (ht : ∀ i, 0 < t i) (hc : ∀ i, t i ≤ Real.exp (-c))
    (long : -Real.log (q p) < n * c) : -Real.log (runProb q run x) < ∑ i, -Real.log (t i) :=
  ((program_le q h0 run hp h).trans_lt long).trans_le (length_mul_le ht hc)

/-- **A fixed host needs a different context for each guest.** A host with fixed weights that can behave like each of `|G|` different models has at least that many contexts. -/
public theorem guests_le {G C B : Type*} [Fintype G] [Fintype C] (guest : G → B) (distinct : Function.Injective guest)
    (host : C → B) (imitates : ∀ g, ∃ c, host c = guest g) : Fintype.card G ≤ Fintype.card C := by
  choose p hp using imitates
  exact Fintype.card_le_of_injective p fun a b h => distinct (by rw [← hp a, ← hp b, h])

/-- **Running a model inside another costs its description once.** With the context `c` drawn from `r`, an address in the host is at most that of the context plus that in the guest. -/
public theorem host_le {C Y : Type*} [Fintype C] (r : C → ℝ) (r0 : ∀ c, 0 ≤ r c) (host : C → Y → ℝ) (h0 : ∀ c y, 0 ≤ host c y)
    {c : C} {y : Y} (rc : 0 < r c) (hc : 0 < host c y) :
    -Real.log (∑ d, r d * host d y) ≤ -Real.log (r c) + -Real.log (host c y) := by
  rw [← neg_add, ← Real.log_mul rc.ne' hc.ne']
  exact neg_le_neg <| Real.log_le_log (mul_pos rc hc) <|
    single_le_sum (f := fun d => r d * host d y) (fun d _ => mul_nonneg (r0 d) (h0 d y)) (mem_univ c)

end AISafetyAtlas.Learning.AddressLimits

/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Reaching what you do not know by asking

You want a result that needs expert knowledge. The model has the knowledge and you do not, so you cannot write the prompt that an expert would write. But you can ask: what is this
technique, what does it need, what comes next. Each reply stays in the context, and the next question can use its words.

`C` is the set of contexts and `can c` the questions that you are able to ask in the context `c`, with the words you know and the words that are there. `K c q c'` is the chance that the
question `q` takes the conversation from `c` to `c'`. In each turn you ask one question, get `k` replies and keep the one from which you can get furthest.
`reach K can G k n c` is the chance to be in a context of `G` after `n` turns. In `unguided K can G n c` nobody steers: the question is drawn evenly and the first reply is kept.

* `reach_pos_iff` -- **what you must know at the start.** You can get there exactly if there is a chain of contexts from yours to the goal in which you are able to ask each next
  question. You do not need the words of the goal. You need the first question, and each reply must give you the words for the next one.
* `reach_le` -- **what your part is worth.** With at most `b` questions to choose from and `k` replies in each turn, `n` turns multiply the chance of the unguided conversation by at most
  `(b * k) ^ n`. So you add at most `n * (log₂ b + log₂ k)` bits, and the rest must already be in the model.
* `le_reach_prod`, `le_reach` -- **why small steps work.** If step `i` of such a chain has a chance of at least `p i`, you get there with a chance of at least the product
  of `1 - (1 - p i) ^ k`, and with one bound `p` for all steps at least `(1 - (1 - p) ^ k) ^ n`.
  `one_sub_le_reach`: `k ≥ log (n / δ) / p` replies in each turn are enough to fail with a chance of at most `δ`. That is about `n / p` replies in all, up to the logarithm,
  where an unguided conversation can need `(1 / p) ^ n`.

## Scope

You recognize the reply that leads further, although you could not have written it. That is the one skill the statements ask for, and `reach` assumes that it is perfect. The model's
reply depends only on the context, so it does not matter whether you or the model wrote the words there. The goal is a set of contexts, and whether what they say is true is a separate
question: a false reply that looks right leads to a wrong context. The number of contexts is finite. Nothing here says that a chain of likely steps exists for a given goal.

## Provenance

M. Brcic, *Modern Algorithm Design*, section 10.8.8, notes that a goal of 40 bits needs about 4,096 tries if each of four steps can be checked, and a trillion if only the end can. B. Prystawski,
M. Li and N. Goodman, *Why think step by step? Reasoning emerges from the locality of experience* (NeurIPS 2023), show that a model trained on local samples estimates a distant relation better through the steps between. J. Liu
and others, *Generated knowledge prompting* (ACL 2022), let a model write down knowledge first and then answer with it. M.-F. Balcan and others, *Verify to amplify* (preprint, 2026), learn a
verifier of single steps and use it in the same way, with at most `(1 / α) ln (N L / δ)` rounds in each of `L` steps (Theorem 4.2 and Algorithm 6). Here the person takes the place of the verifier.
-/

namespace AISafetyAtlas.Control.Bootstrapping

open Finset

variable {C Q : Type*} [Fintype C]

/-- The mean of the best value of `f` among `k` independent replies with the chances `μ`. -/
@[expose] public noncomputable def pick (k : ℕ) (μ f : C → ℝ) : ℝ := ∑ x : Fin k → C, (∏ i, μ (x i)) * ⨆ i, f (x i)

/-- The chance to be in a context of `G` after `n` turns, if in each turn you ask the best question that you can ask and keep the best of `k` replies. -/
@[expose] public noncomputable def reach (K : C → Q → C → ℝ) (can : C → Finset Q) (G : Set C) [DecidablePred (· ∈ G)] (k : ℕ) : ℕ → C → ℝ
  | 0, c => if c ∈ G then 1 else 0
  | n + 1, c => ⨆ q : can c, pick k (K c q) (reach K can G k n)

/-- The same if nobody steers: in each turn the question is drawn evenly from those you can ask, and the first reply is kept. -/
@[expose] public noncomputable def unguided (K : C → Q → C → ℝ) (can : C → Finset Q) (G : Set C) [DecidablePred (· ∈ G)] : ℕ → C → ℝ
  | 0, c => if c ∈ G then 1 else 0
  | n + 1, c => (∑ q ∈ can c, ∑ c', K c q c' * unguided K can G n c') / #(can c)

/-! ### The best of `k` replies -/

private theorem sum_prod_eq_pow (k : ℕ) (g : C → ℝ) : ∑ x : Fin k → C, ∏ i, g (x i) = (∑ c, g c) ^ k := by
  classical
  have := (prod_univ_sum (fun _ : Fin k => (univ : Finset C)) fun _ c => g c).symm
  simpa [Fintype.piFinset_univ] using this

private theorem sum_prod_mul (k : ℕ) {μ : C → ℝ} (one : ∑ c, μ c = 1) (f : C → ℝ) (i : Fin k) :
    ∑ x : Fin k → C, (∏ j, μ (x j)) * f (x i) = ∑ c, μ c * f c := by
  classical
  have h := prod_univ_sum (fun _ : Fin k => (univ : Finset C)) fun j c => μ c * if j = i then f c else 1
  rw [Fintype.piFinset_univ] at h
  calc _ = ∑ x : Fin k → C, ∏ j, (μ (x j) * if j = i then f (x j) else 1) := by
        refine sum_congr rfl fun x _ => ?_
        rw [prod_mul_distrib, prod_ite_eq' univ i fun j => f (x j), if_pos (mem_univ _)]
    _ = ∏ j : Fin k, ∑ c, (μ c * if j = i then f c else 1) := h.symm
    _ = ∏ j : Fin k, if j = i then ∑ c, μ c * f c else 1 := prod_congr rfl fun j _ => by split_ifs <;> simp [one]
    _ = _ := by rw [prod_ite_eq' univ i, if_pos (mem_univ _)]

omit [Fintype C] in
private theorem le_best {k : ℕ} (f : C → ℝ) (x : Fin k → C) (i : Fin k) : f (x i) ≤ ⨆ i, f (x i) :=
  le_ciSup (f := fun i => f (x i)) (Set.finite_range _).bddAbove i

omit [Fintype C] in
private theorem best_nonneg {k : ℕ} {f : C → ℝ} (hf : ∀ c, 0 ≤ f c) (x : Fin k → C) : 0 ≤ ⨆ i, f (x i) := Real.iSup_nonneg fun _ => hf _

private theorem pick_nonneg {k : ℕ} {μ f : C → ℝ} (hμ : ∀ c, 0 ≤ μ c) (hf : ∀ c, 0 ≤ f c) : 0 ≤ pick k μ f :=
  sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => hμ _) (best_nonneg hf x)

/-- Keeping the best of `k` replies is worth at most a factor of `k`. -/
public theorem pick_le {k : ℕ} {μ f : C → ℝ} (hμ : ∀ c, 0 ≤ μ c) (one : ∑ c, μ c = 1) (hf : ∀ c, 0 ≤ f c) : pick k μ f ≤ k * ∑ c, μ c * f c := by
  calc pick k μ f ≤ ∑ x : Fin k → C, (∏ i, μ (x i)) * ∑ i, f (x i) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => hμ _)
        exact Real.iSup_le (fun i => single_le_sum (f := fun i => f (x i)) (fun _ _ => hf _) (mem_univ i)) (sum_nonneg fun _ _ => hf _)
    _ = ∑ i : Fin k, ∑ x : Fin k → C, (∏ j, μ (x j)) * f (x i) := by
        simp only [mul_sum]
        exact sum_comm
    _ = _ := by simp [sum_prod_mul k one f]

/-- If one reply has the chance `μ a`, it is among `k` replies with the chance `1 - (1 - μ a) ^ k`. -/
public theorem le_pick (k : ℕ) {μ f : C → ℝ} (hμ : ∀ c, 0 ≤ μ c) (one : ∑ c, μ c = 1) (hf : ∀ c, 0 ≤ f c) (a : C) : (1 - (1 - μ a) ^ k) * f a ≤ pick k μ f := by
  classical
  have miss : ∑ x : Fin k → C, ∏ i, (if x i = a then 0 else μ (x i)) = (1 - μ a) ^ k := by
    rw [sum_prod_eq_pow k fun c => if c = a then 0 else μ c]
    congr 1
    have := sum_erase_eq_sub (f := μ) (mem_univ a)
    rw [one] at this
    rw [← this, ← filter_ne', sum_filter]
    exact sum_congr rfl fun c _ => by by_cases h : c = a <;> simp [h]
  have all : ∑ x : Fin k → C, ∏ i, μ (x i) = 1 := by rw [sum_prod_eq_pow, one, one_pow]
  rw [← miss, ← all, ← sum_sub_distrib, sum_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases h : ∃ i, x i = a
  · obtain ⟨i, hi⟩ := h
    have zero : ∏ i, (if x i = a then 0 else μ (x i)) = 0 := prod_eq_zero (mem_univ i) (if_pos hi)
    rw [zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (hi ▸ le_best f x i) (prod_nonneg fun _ _ => hμ _)
  · rw [prod_congr rfl fun i _ => if_neg fun hi => h ⟨i, hi⟩, sub_self, zero_mul]
    exact mul_nonneg (prod_nonneg fun _ _ => hμ _) (best_nonneg hf x)

/-! ### The conversation -/

section

variable {K : C → Q → C → ℝ} {can : C → Finset Q} {G : Set C} [DecidablePred (· ∈ G)] {k : ℕ}

/-- The chance is not negative. -/
public theorem reach_nonneg (hK : ∀ c q c', 0 ≤ K c q c') (n : ℕ) (c : C) : 0 ≤ reach K can G k n c := by
  induction n generalizing c with
  | zero => rw [reach]; split_ifs <;> norm_num
  | succ n ih => rw [reach]; exact Real.iSup_nonneg fun q => pick_nonneg (hK c q) ih

/-- The chance without steering is not negative. -/
public theorem unguided_nonneg (hK : ∀ c q c', 0 ≤ K c q c') (n : ℕ) (c : C) : 0 ≤ unguided K can G n c := by
  induction n generalizing c with
  | zero => rw [unguided]; split_ifs <;> norm_num
  | succ n ih => rw [unguided]; exact div_nonneg (sum_nonneg fun q _ => sum_nonneg fun c' _ => mul_nonneg (hK c q c') (ih c')) (Nat.cast_nonneg _)

private theorem pick_le_reach (n : ℕ) {c : C} {q : Q} (hq : q ∈ can c) : pick k (K c q) (reach K can G k n) ≤ reach K can G k (n + 1) c :=
  le_ciSup (f := fun q : can c => pick k (K c q) (reach K can G k n)) (Set.finite_range _).bddAbove ⟨q, hq⟩

/-- **What your part of a conversation is worth.** With at most `b` questions to choose from and `k` replies to choose from in each turn, `n` turns multiply the chance of the unguided
conversation by at most `(b * k) ^ n`. -/
public theorem reach_le {b : ℕ} (hK : ∀ c q c', 0 ≤ K c q c') (one : ∀ c q, ∑ c', K c q c' = 1) (few : ∀ c, #(can c) ≤ b) (n : ℕ) (c : C) :
    reach K can G k n c ≤ (b * k) ^ n * unguided K can G n c := by
  induction n generalizing c with
  | zero => simp [reach, unguided]
  | succ n ih =>
    have a0 := unguided_nonneg (can := can) (G := G) hK n
    have right : 0 ≤ (b * k : ℝ) ^ (n + 1) * unguided K can G (n + 1) c := mul_nonneg (by positivity) (unguided_nonneg hK _ c)
    rw [reach]
    refine Real.iSup_le (fun ⟨q, hq⟩ => ?_) right
    have pos : (0 : ℝ) < #(can c) := by exact_mod_cast card_pos.2 ⟨q, hq⟩
    have each : ∑ c', K c q c' * unguided K can G n c' ≤ b * unguided K can G (n + 1) c := by
      calc _ ≤ ∑ q ∈ can c, ∑ c', K c q c' * unguided K can G n c' :=
            single_le_sum (f := fun q => ∑ c', K c q c' * unguided K can G n c') (fun q _ => sum_nonneg fun c' _ => mul_nonneg (hK c q c') (a0 c')) hq
        _ = #(can c) * unguided K can G (n + 1) c := by rw [unguided, mul_div_cancel₀ _ pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast few c) (unguided_nonneg hK _ c)
    calc pick k (K c q) (reach K can G k n) ≤ k * ∑ c', K c q c' * reach K can G k n c' := pick_le (hK c q) (one c q) (reach_nonneg hK n)
      _ ≤ k * ∑ c', K c q c' * ((b * k) ^ n * unguided K can G n c') :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun c' _ => mul_le_mul_of_nonneg_left (ih c') (hK c q c')) (Nat.cast_nonneg _)
      _ = k * (b * k) ^ n * ∑ c', K c q c' * unguided K can G n c' := by
          simp only [mul_sum]
          exact sum_congr rfl fun c' _ => by ring
      _ ≤ k * (b * k) ^ n * (b * unguided K can G (n + 1) c) := mul_le_mul_of_nonneg_left each (by positivity)
      _ = _ := by ring

/-- **Why small steps work, with steps of any difficulty.** If the contexts `s 0, …, s n` lead to the goal, you can ask the question `q i` in the context `s i`, and it leads
to `s (i + 1)` with a chance of at least `p i`, then you get there with a chance of at least the product of `1 - (1 - p i) ^ k`. -/
public theorem le_reach_prod {p : ℕ → ℝ} (hK : ∀ c q c', 0 ≤ K c q c') (one : ∀ c q, ∑ c', K c q c' = 1) (p0 : ∀ i, 0 ≤ p i) (p1 : ∀ i, p i ≤ 1) {n : ℕ} (s : ℕ → C)
    (q : ℕ → Q) (goal : s n ∈ G) (able : ∀ i < n, q i ∈ can (s i)) (likely : ∀ i < n, p i ≤ K (s i) (q i) (s (i + 1))) :
    ∏ i ∈ range n, (1 - (1 - p i) ^ k) ≤ reach K can G k n (s 0) := by
  induction n generalizing s q p with
  | zero => simp [reach, goal]
  | succ n ih =>
    have next := ih (p := fun i => p (i + 1)) (fun i => p0 _) (fun i => p1 _) (fun i => s (i + 1)) (fun i => q (i + 1)) goal
      (fun i hi => able _ (by omega)) fun i hi => likely _ (by omega)
    have small : K (s 0) (q 0) (s 1) ≤ 1 := one (s 0) (q 0) ▸ single_le_sum (fun c _ => hK _ _ c) (mem_univ (s 1))
    have base (i : ℕ) : 0 ≤ 1 - (1 - p i) ^ k := sub_nonneg.2 (pow_le_one₀ (by linarith [p1 i]) (by linarith [p0 i]))
    have step : 1 - (1 - p 0) ^ k ≤ 1 - (1 - K (s 0) (q 0) (s 1)) ^ k :=
      sub_le_sub_left (pow_le_pow_left₀ (by linarith) (by linarith [likely 0 (by omega)]) k) 1
    calc ∏ i ∈ range (n + 1), (1 - (1 - p i) ^ k) = (1 - (1 - p 0) ^ k) * ∏ i ∈ range n, (1 - (1 - p (i + 1)) ^ k) := by
          rw [prod_range_succ']; ring
      _ ≤ (1 - (1 - K (s 0) (q 0) (s 1)) ^ k) * reach K can G k n (s 1) :=
          mul_le_mul step next (prod_nonneg fun i _ => base (i + 1)) ((base 0).trans step)
      _ ≤ pick k (K (s 0) (q 0)) (reach K can G k n) := le_pick k (hK _ _) (one _ _) (reach_nonneg hK n) _
      _ ≤ _ := pick_le_reach n (able 0 (by omega))

/-- **Why small steps work.** If the contexts `s 0, …, s n` lead to the goal, you can ask the question `q i` in the context `s i`, and it leads to `s (i + 1)` with a chance of at
least `p`, then you get there with a chance of at least `(1 - (1 - p) ^ k) ^ n`. -/
public theorem le_reach {p : ℝ} (hK : ∀ c q c', 0 ≤ K c q c') (one : ∀ c q, ∑ c', K c q c' = 1) (p0 : 0 ≤ p) (p1 : p ≤ 1) {n : ℕ} (s : ℕ → C) (q : ℕ → Q) (goal : s n ∈ G)
    (able : ∀ i < n, q i ∈ can (s i)) (likely : ∀ i < n, p ≤ K (s i) (q i) (s (i + 1))) : (1 - (1 - p) ^ k) ^ n ≤ reach K can G k n (s 0) := by
  simpa using le_reach_prod (p := fun _ => p) hK one (fun _ => p0) (fun _ => p1) s q goal able likely

/-- **How many replies are enough.** With `k ≥ log (n / δ) / p` replies in each turn, a chain of `n` steps that each have a chance of at least `p` fails with a chance of at most `δ`. -/
public theorem one_sub_le_reach {p δ : ℝ} (hK : ∀ c q c', 0 ≤ K c q c') (one : ∀ c q, ∑ c', K c q c' = 1) (p0 : 0 < p) (p1 : p ≤ 1) (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) (s : ℕ → C)
    (q : ℕ → Q) (goal : s n ∈ G) (able : ∀ i < n, q i ∈ can (s i)) (likely : ∀ i < n, p ≤ K (s i) (q i) (s (i + 1))) (enough : Real.log (n / δ) / p ≤ k) :
    1 - δ ≤ reach K can G k n (s 0) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have miss : (1 - p) ^ k ≤ δ / n := by
    calc (1 - p) ^ k ≤ Real.exp (-p) ^ k := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) k
      _ = Real.exp (-(k * p)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (n / δ)) := Real.exp_le_exp.2 (neg_le_neg ((div_le_iff₀ p0).1 enough))
      _ = δ / n := by rw [Real.exp_neg, Real.exp_log (div_pos n0 hδ), inv_div]
  have bern := one_add_mul_le_pow (a := -(1 - p) ^ k) (by linarith [pow_le_one₀ (n := k) (by linarith : 0 ≤ 1 - p) (by linarith)]) n
  calc 1 - δ = 1 + n * -(δ / n) := by rw [mul_neg, mul_div_cancel₀ _ n0.ne']; ring
    _ ≤ 1 + n * -(1 - p) ^ k := by gcongr
    _ ≤ (1 + -(1 - p) ^ k) ^ n := bern
    _ = (1 - (1 - p) ^ k) ^ n := by rw [← sub_eq_add_neg]
    _ ≤ _ := le_reach hK one p0.le p1 s q goal able likely

/-- **What you must know at the start.** With at least one reply in each turn, you can reach the goal in `n` turns exactly if a chain of contexts leads there from yours, and in each of them you are able to
ask a question that can lead to the next. -/
public theorem reach_pos_iff (hK : ∀ c q c', 0 ≤ K c q c') (one : ∀ c q, ∑ c', K c q c' = 1) (hk : 0 < k) (n : ℕ) (c : C) :
    0 < reach K can G k n c ↔ ∃ s : ℕ → C, s 0 = c ∧ s n ∈ G ∧ ∀ i < n, ∃ q ∈ can (s i), 0 < K (s i) q (s (i + 1)) := by
  induction n generalizing c with
  | zero =>
    constructor
    · intro h
      refine ⟨fun _ => c, rfl, ?_, by omega⟩
      by_contra out
      simp [reach, out] at h
    · rintro ⟨s, rfl, goal, -⟩
      simp [reach, goal]
  | succ n ih =>
    constructor
    · intro h
      have : ∃ q ∈ can c, 0 < pick k (K c q) (reach K can G k n) := by
        by_contra none
        push Not at none
        rw [reach] at h
        exact absurd h (not_lt.2 (Real.iSup_le (fun ⟨q, hq⟩ => none q hq) le_rfl))
      obtain ⟨q, hq, h⟩ := this
      have total := h.trans_le (pick_le (hK c q) (one c q) (reach_nonneg hK n))
      have : ∃ c', 0 < K c q c' * reach K can G k n c' := by
        by_contra none
        push Not at none
        exact absurd total (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sum_nonpos fun c' _ => none c')))
      obtain ⟨c', h'⟩ := this
      have kpos : 0 < K c q c' := (hK c q c').lt_of_ne fun e => by simp [← e] at h'
      obtain ⟨s, rfl, goal, chain⟩ := (ih c').1 (pos_of_mul_pos_right h' kpos.le)
      refine ⟨fun i => Nat.casesOn i c s, rfl, goal, fun i hi => ?_⟩
      cases i with
      | zero => exact ⟨q, hq, kpos⟩
      | succ i => exact chain i (by omega)
    · rintro ⟨s, rfl, goal, chain⟩
      obtain ⟨q, hq, kpos⟩ := chain 0 (by omega)
      have next := (ih (s 1)).2 ⟨fun i => s (i + 1), rfl, goal, fun i hi => chain _ (by omega)⟩
      have small : K (s 0) q (s 1) ≤ 1 := one (s 0) q ▸ single_le_sum (fun c _ => hK _ _ c) (mem_univ (s 1))
      have : (1 - K (s 0) q (s 1)) ^ k < 1 := pow_lt_one₀ (by linarith) (by linarith) hk.ne'
      exact (mul_pos (by linarith) next).trans_le ((le_pick k (hK _ _) (one _ _) (reach_nonneg hK n) _).trans (pick_le_reach n hq))

end

end AISafetyAtlas.Control.Bootstrapping

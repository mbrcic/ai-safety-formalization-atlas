module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Real.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Ask where many paths meet: the errors over all budgets add up to a finite sum

Points walk through a graph of depth `k` by a random map, and the mean value of their end points is estimated. The map can only be learned by asking for its value at one vertex after another. To follow `m` random points
costs `m k` questions, and has a mean squared error of about `1 / m`, which adds up to infinity over all budgets `m`. The estimator here follows all points at once, through a mixture of two maps: at vertices that more
than `a` of the points have reached, the true map is asked, and at all others a simulated map with the same law is used, which costs nothing.

* `error_le` -- **the mean squared error is at most `6 a / N`** for `N` points, for any graph and any depth.
* `chance_over_le` -- **a run rarely asks far more than the mean:** more than `3 (μ + k log (e / ν))` questions with a chance of at most `ν` (Lemma 4.4 of the source).
* `stage_error_le` -- **one stage of the source:** with the threshold `α`, the mean squared error is at most `6 α`, and `7 α` if runs that would ask too much answer `0` (Lemma 4.5).
* `card_queried_le` -- in each layer at most `N / a` questions are asked, whatever the maps are.
* `mix_congr` -- the estimate depends on the true map only at the vertices that are asked.
* `exists_thresholds` -- with a threshold for each budget, the errors over all budgets add up to at most `6`, and with budget `m` at most `m k` questions are asked on average.
* `exists_capped` -- **with at most `m k` questions in every run, the errors over all budgets add up to at most `17`.** The estimate depends on the true maps only: one simulated map is fixed for each budget.
* `exists_graph_estimates` -- the same for one random map on a graph (`IsGraph`), where paths may have different lengths.

## Why it holds

*The error.* It is twice the difference of two mean products, over pairs of points: both on simulated paths, or one of them on its true path. The two differ only for a pair whose paths first meet where at most `a` points are
(`A_sub_B_le`). For this the simulated end and the true end are never negatively correlated (`M_mul_M_le_B`): before the two paths meet they are independent, and where they meet a square appears. The chance of this is at most the chance of another event, in which `y` too is on its simulated path: until the two paths meet, at most `a` points join the group of `y` in each step
(`light_le_slow`). Few pairs do this (`sum_slow_le`). A group whose size has grown by more than `a` in one step is closed. In all other cases, of all groups that join at most the largest has more than `a` points, so each
point pays only once for a large group.

*The questions.* Over all thresholds `a = 0, 1, …`, a vertex with `c` points is asked `c` times. So the mean numbers of questions add up to `k N`, and the thresholds that belong to the budgets add up to at most `N`.

*The cap.* The estimator is set to ask at most half of its budget on average, and it stops with the answer `0` before a layer that would take it over the budget. This is rare (`over_le`), as the vertices of one layer do not tend to have many points at the same
time (`expect_prod_le`). To see this, the layers are read from the end: each vertex sends all its points to one place, so the end points compete for them. The chance of a stop is at most `exp (-0.193 m)`, which adds up to at most `5` over all budgets.

## Scope

* The errors are means over the draw of the maps, whose values are independent and have known laws. Nothing holds for one given map.
* Only questions count. The estimator follows all points, so nothing is said about time.

## Provenance

The estimator and the statement are those of Theorem 1.2 of A. Basu and others, "Outperforming Monte Carlo in the average case using mechanistic estimators" (Alignment Research Center, 2026). The proof here takes another way at three
points: the step from the true to the simulated path is an inequality between two events, the thresholds are chosen by a sum over all of them and not in stages, and the cap rests on an induction from the last layer. See `docs/provenance/heavy-queries.md`.
-/

namespace AISafetyAtlas.Learning.HeavyQueries

open Finset

set_option linter.unusedSectionVars false

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] {k : ℕ}

/-! ### The estimator -/

/-- The mean of `F` over random maps, one for each layer. The value at each vertex `v` of layer `i` is drawn by itself, with the chances `q i v`. -/
@[expose] public def expect (q : Fin k → V → V → ℝ) (F : (Fin k → V → V) → ℝ) : ℝ := ∑ f : Fin k → V → V, (∏ i, ∏ v, q i v (f i v)) * F f

/-- The chances are not negative and add up to `1`. -/
@[expose] public def IsLaw (q : Fin k → V → V → ℝ) : Prop := ∀ i v, (∀ u, 0 ≤ q i v u) ∧ ∑ u, q i v u = 1

/-- Follow the maps from the vertex `v` through all layers. -/
@[expose] public def follow : {k : ℕ} → (Fin k → V → V) → V → V
  | 0, _, v => v
  | _ + 1, f, v => follow (Fin.tail f) (f 0 v)

/-- How many sources are at the vertex `v`, if source `x` is at `h x`. -/
@[expose] public def count (h : S → V) (v : V) : ℕ := #{x | h x = v}

/-- One step of the estimator: where more than `a` sources are, the true map `f` is asked. Elsewhere the simulated map `g` is used. -/
@[expose] public def step (a : ℕ) (f g : V → V) (h : S → V) (x : S) : V := if a < count h (h x) then f (h x) else g (h x)

/-- Where the sources end, if each layer is passed by `step`. -/
@[expose] public def mix (a : ℕ) : {k : ℕ} → (Fin k → V → V) → (Fin k → V → V) → (S → V) → S → V
  | 0, _, _, h => h
  | _ + 1, f, g, h => mix a (Fin.tail f) (Fin.tail g) (step a (f 0) (g 0) h)

/-- The vertices of each layer at which the true map is asked. -/
@[expose] public def queried (a : ℕ) : {k : ℕ} → (Fin k → V → V) → (Fin k → V → V) → (S → V) → Fin k → Finset V
  | 0, _, _, _ => Fin.elim0
  | _ + 1, f, g, h => Fin.cons (univ.filter fun v => a < count h v) (queried a (Fin.tail f) (Fin.tail g) (step a (f 0) (g 0) h))

/-- The mean value of the vertices at which the sources are. -/
@[expose] public noncomputable def average (s : V → ℝ) (h : S → V) : ℝ := (∑ x, s (h x)) / Fintype.card S

/-- **The estimator sees the true maps only where it asks.** If other maps agree at all vertices that were asked, the end points and the questions are the same. -/
public theorem mix_congr (a : ℕ) {f f' g : Fin k → V → V} {h : S → V} (e : ∀ i, ∀ v ∈ queried a f g h i, f' i v = f i v) : mix a f' g h = mix a f g h ∧ queried a f' g h = queried a f g h := by
  induction k generalizing h with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have s : step a (f' 0) (g 0) h = step a (f 0) (g 0) h := by
      funext x
      simp only [step]
      split_ifs with c
      · exact e 0 _ (by simp [queried, c])
      · rfl
    have := ih (f := Fin.tail f) (f' := Fin.tail f') (g := Fin.tail g) (h := step a (f 0) (g 0) h) fun i v hv => e i.succ v (by simpa [queried] using hv)
    simp only [mix, queried, s, this, and_self]

/-! ### Means over one layer -/

private def one (r : V → V → ℝ) (F : (V → V) → ℝ) : ℝ := ∑ f : V → V, (∏ v, r v (f v)) * F f

private def Law (r : V → V → ℝ) : Prop := ∀ v, (∀ u, 0 ≤ r v u) ∧ ∑ u, r v u = 1

variable {r : V → V → ℝ}

private theorem one_const (h : Law r) (c : ℝ) : one r (fun _ => c) = c := by
  rw [one, ← sum_mul]
  have := (prod_univ_sum (fun _ : V => (univ : Finset V)) fun v u => r v u).symm
  rw [Fintype.piFinset_univ] at this
  rw [this, prod_congr rfl fun v _ => (h v).2]; simp

private theorem one_mono (h : Law r) {F G : (V → V) → ℝ} (e : ∀ f, F f ≤ G f) : one r F ≤ one r G :=
  sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (e f) (prod_nonneg fun v _ => (h v).1 _)

private theorem one_sub (F G : (V → V) → ℝ) : one r (fun f => F f - G f) = one r F - one r G := by simp only [one, mul_sub, sum_sub_distrib]

private theorem one_add (F G : (V → V) → ℝ) : one r (fun f => F f + G f) = one r F + one r G := by simp only [one, mul_add, sum_add_distrib]

private theorem one_mul_left (c : ℝ) (F : (V → V) → ℝ) : one r (fun f => c * F f) = c * one r F := by simp only [one, mul_sum]; exact sum_congr rfl fun f _ => by ring

private theorem one_sum {κ : Type*} (s : Finset κ) (F : κ → (V → V) → ℝ) : one r (fun f => ∑ i ∈ s, F i f) = ∑ i ∈ s, one r (F i) := by simp only [one, mul_sum]; exact sum_comm

/-- Two independent maps may be exchanged on any fixed set of vertices. -/
private theorem one_swap (r : V → V → ℝ) (P : V → Prop) [DecidablePred P] (F : (V → V) → (V → V) → ℝ) :
    one r (fun f => one r fun g => F f g) = one r fun f => one r fun g => F (fun v => if P v then f v else g v) (fun v => if P v then g v else f v) := by
  simp only [one, mul_sum, ← sum_product', univ_product_univ]
  let e : (V → V) × (V → V) → (V → V) × (V → V) := fun p => (fun v => if P v then p.1 v else p.2 v, fun v => if P v then p.2 v else p.1 v)
  have inv : Function.Involutive e := fun p => by ext v <;> simp only [e] <;> split_ifs <;> rfl
  rw [← Equiv.sum_comp inv.toPerm]
  refine sum_congr rfl fun p _ => ?_
  change (∏ v, r v ((e p).1 v)) * ((∏ v, r v ((e p).2 v)) * F (e p).1 (e p).2) = _
  rw [← mul_assoc, ← mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun v _ => by simp only [e]; split_ifs <;> ring

/-- One value may be drawn anew. -/
private theorem one_update (h : Law r) (b : V) (F : (V → V) → ℝ) : one r F = one r fun f => one r fun g => F fun v => if v ≠ b then f v else g v := by
  rw [← one_swap r (· ≠ b) fun f _ => F f]
  simp only [one_const h]

private theorem expect_succ (q : Fin (k + 1) → V → V → ℝ) (F : (Fin (k + 1) → V → V) → ℝ) : expect q F = one (q 0) fun f => expect (Fin.tail q) fun f' => F (Fin.cons f f') := by
  simp only [expect, one, mul_sum]
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => V → V).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun f _ => sum_congr rfl fun f' _ => ?_
  change (∏ i, ∏ v, q i v ((Fin.cons f f' : Fin (k + 1) → V → V) i v)) * F (Fin.cons f f') = _
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]; ring

private theorem expect_one (q : Fin k → V → V → ℝ) (r : V → V → ℝ) (F : (Fin k → V → V) → (V → V) → ℝ) : expect q (fun f => one r (F f)) = one r fun g => expect q fun f => F f g := by
  simp only [expect, one, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun f _ => sum_congr rfl fun g _ => by ring

private theorem expect_two_succ (q : Fin (k + 1) → V → V → ℝ) (F : (Fin (k + 1) → V → V) → (Fin (k + 1) → V → V) → ℝ) :
    expect q (fun f => expect q fun g => F f g) = one (q 0) fun f => one (q 0) fun g => expect (Fin.tail q) fun f' => expect (Fin.tail q) fun g' => F (Fin.cons f f') (Fin.cons g g') := by
  rw [expect_succ]
  simp only [expect_succ q, expect_one]

variable {q : Fin k → V → V → ℝ}

private theorem IsLaw.zero {q : Fin (k + 1) → V → V → ℝ} (h : IsLaw q) : Law (q 0) := h 0

private theorem IsLaw.tail {q : Fin (k + 1) → V → V → ℝ} (h : IsLaw q) : IsLaw (Fin.tail q) := fun i => h i.succ

/-! ### The law of the simulated and of the true end points -/

/-- After exchanging the two maps where few sources are, the estimator follows one map `H`, and the truth follows `H` where many sources are and another map `G` elsewhere. -/
private theorem two_succ (a : ℕ) (q : Fin (k + 1) → V → V → ℝ) (Φ : (S → V) → (S → V) → ℝ) (h z : S → V) :
    expect q (fun f => expect q fun g => Φ (mix a f g h) (follow f ∘ z)) = one (q 0) fun H => one (q 0) fun G => expect (Fin.tail q) fun f => expect (Fin.tail q) fun g =>
      Φ (mix a f g (H ∘ h)) (follow f ∘ fun x => if a < count h (z x) then H (z x) else G (z x)) := by
  rw [expect_two_succ, one_swap (q 0) fun v => a < count h v]
  have e (f : V → V) (g : V → V) : step a (fun v => if a < count h v then f v else g v) (fun v => if a < count h v then g v else f v) h = f ∘ h := by
    funext x; simp only [step, Function.comp]; split_ifs <;> rfl
  simp only [mix, Fin.tail_cons, Fin.cons_zero, e]
  rfl

variable (s : V → ℝ)

/-- The mean product of the values at the ends of two paths of one map. -/
private def A : {k : ℕ} → (Fin k → V → V → ℝ) → V → V → ℝ
  | 0, _, u, w => s u * s w
  | _ + 1, q, u, w => one (q 0) fun H => A (Fin.tail q) (H u) (H w)

/-- The mean product of the value at the simulated end of source `x` and of that at the true end of a path that is at `b`. -/
private def B (a : ℕ) (x : S) : {k : ℕ} → (Fin k → V → V → ℝ) → (S → V) → V → ℝ
  | 0, _, h, b => s (h x) * s b
  | _ + 1, q, h, b => one (q 0) fun H => one (q 0) fun G => B a x (Fin.tail q) (H ∘ h) (if a < count h b then H b else G b)

private theorem expect_nil (q : Fin 0 → V → V → ℝ) (F : (Fin 0 → V → V) → ℝ) : expect q F = F Fin.elim0 := by
  simp only [expect, univ_eq_empty, prod_empty, one_mul]
  rw [Fintype.sum_unique]; congr 1

private theorem expect_mono (hq : IsLaw q) {F G : (Fin k → V → V) → ℝ} (e : ∀ f, F f ≤ G f) : expect q F ≤ expect q G :=
  sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (e f) (prod_nonneg fun i _ => prod_nonneg fun v _ => (hq i v).1 _)

private theorem expect_const (hq : IsLaw q) (c : ℝ) : expect q (fun _ => c) = c := by
  have := (prod_univ_sum (fun _ : Fin k => (univ : Finset (V → V))) fun i (f : V → V) => ∏ v, q i v (f v)).symm
  rw [Fintype.piFinset_univ] at this
  rw [expect, ← sum_mul, this, prod_congr rfl fun i _ => by simpa [one] using one_const (hq i) 1]; simp

private theorem expect_nonneg (hq : IsLaw q) {F : (Fin k → V → V) → ℝ} (e : ∀ f, 0 ≤ F f) : 0 ≤ expect q F := by rw [← expect_const hq 0]; exact expect_mono hq e

private theorem expect_add (F G : (Fin k → V → V) → ℝ) : expect q (fun f => F f + G f) = expect q F + expect q G := by simp only [expect, mul_add, sum_add_distrib]

private theorem expect_mul_left (c : ℝ) (F : (Fin k → V → V) → ℝ) : expect q (fun f => c * F f) = c * expect q F := by simp only [expect, mul_sum]; exact sum_congr rfl fun f _ => by ring

private theorem expect_sum {κ : Type*} (s : Finset κ) (F : κ → (Fin k → V → V) → ℝ) : expect q (fun f => ∑ i ∈ s, F i f) = ∑ i ∈ s, expect q (F i) := by simp only [expect, mul_sum]; exact sum_comm

private theorem expect_true (hq : IsLaw q) (u w : V) : expect q (fun f => expect q fun _ => s (follow f u) * s (follow f w)) = A s q u w := by
  induction k generalizing u w with
  | zero => simp only [expect_nil]; rfl
  | succ k ih =>
    rw [expect_two_succ]
    refine (congrArg (one (q 0)) (funext fun f => ?_)).trans (rfl : one (q 0) (fun H => A s (Fin.tail q) (H u) (H w)) = _)
    exact (congrArg (one (q 0)) (funext fun g => ih hq.tail (f u) (f w))).trans (one_const hq.zero _)

private theorem expect_mix (hq : IsLaw q) (a : ℕ) (h : S → V) (x y : S) : expect q (fun f => expect q fun g => s (mix a f g h x) * s (mix a f g h y)) = A s q (h x) (h y) := by
  induction k generalizing h with
  | zero => simp only [expect_nil]; rfl
  | succ k ih =>
    refine (two_succ a q (fun e _ => s (e x) * s (e y)) h h).trans ((congrArg (one (q 0)) (funext fun H => ?_)).trans (rfl : one (q 0) (fun H => A s (Fin.tail q) (H (h x)) (H (h y))) = _))
    exact (congrArg (one (q 0)) (funext fun G => ih hq.tail (H ∘ h))).trans (one_const hq.zero _)

private theorem expect_both (a : ℕ) (h z : S → V) (x y : S) : expect q (fun f => expect q fun g => s (mix a f g h x) * s (follow f (z y))) = B s a x q h (z y) := by
  induction k generalizing h z with
  | zero => simp only [expect_nil]; rfl
  | succ k ih =>
    refine (two_succ a q (fun e e' => s (e x) * s (e' y)) h z).trans ?_
    exact congrArg (one (q 0)) (funext fun H => congrArg (one (q 0)) (funext fun G => ih (H ∘ h) fun x => if a < count h (z x) then H (z x) else G (z x)))

/-! ### Paths that meet where few sources are -/

/-- The chance that the simulated path of `x` and the true path at `b` first meet at a vertex with at most `a` sources. -/
private def light (a : ℕ) (x : S) : {k : ℕ} → (Fin k → V → V → ℝ) → (S → V) → V → ℝ
  | 0, _, h, b => if h x = b then (if a < count h b then 0 else 1) else 0
  | _ + 1, q, h, b => if h x = b then (if a < count h b then 0 else 1) else
      one (q 0) fun H => one (q 0) fun G => light a x (Fin.tail q) (H ∘ h) (if a < count h b then H b else G b)

private theorem count_comp (H : V → V) (h : S → V) (b : V) : count h b ≤ count (H ∘ h) (H b) :=
  card_le_card fun x hx => by simp only [mem_filter, mem_univ, true_and, Function.comp] at hx ⊢; rw [hx]

private theorem light_nonneg (hq : IsLaw q) (a : ℕ) (x : S) (h : S → V) (b : V) : 0 ≤ light a x q h b := by
  induction k generalizing h b with
  | zero => simp only [light]; split_ifs <;> norm_num
  | succ k ih =>
    simp only [light]
    split_ifs
    any_goals norm_num
    all_goals
      rw [← one_const hq.zero 0]; refine one_mono hq.zero fun H => ?_
      rw [← one_const hq.zero 0]; exact one_mono hq.zero fun G => ih hq.tail _ _

/-- Where many sources are, the true path stays with them, so it does not meet another path at a vertex with few. -/
private theorem light_heavy (hq : IsLaw q) {a : ℕ} (x : S) {h : S → V} {b : V} (hb : a < count h b) : light a x q h b = 0 := by
  induction k generalizing h b with
  | zero => simp [light, hb]
  | succ k ih =>
    simp only [light, hb, if_true]
    split_ifs
    · rfl
    · simp only [fun H : V → V => ih hq.tail (hb.trans_le (count_comp H h b)), one_const hq.zero]

variable {s}

private theorem abs_one_le (hr : Law r) {F : (V → V) → ℝ} (h : ∀ f, |F f| ≤ 1) : |one r F| ≤ 1 := by
  rw [abs_le]; constructor
  · rw [← one_const hr (-1)]; exact one_mono hr fun f => (abs_le.1 (h f)).1
  · rw [← one_const hr 1]; exact one_mono hr fun f => (abs_le.1 (h f)).2

private theorem abs_A_le (hs : ∀ v, |s v| ≤ 1) (hq : IsLaw q) (u w : V) : |A s q u w| ≤ 1 := by
  induction k generalizing u w with
  | zero => simp only [A, abs_mul]; exact mul_le_one₀ (hs u) (abs_nonneg _) (hs w)
  | succ k ih => exact abs_one_le hq.zero fun H => ih hq.tail _ _

private theorem B_heavy (hq : IsLaw q) {a : ℕ} {x : S} {h : S → V} (hb : a < count h (h x)) : B s a x q h (h x) = A s q (h x) (h x) := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    simp only [B, A, hb, if_true, one_const hq.zero]
    congr 1; funext H
    exact ih hq.tail (h := H ∘ h) (hb.trans_le (count_comp H h _))

/-- The mean value at the end of the path from a vertex. -/
private def M (s : V → ℝ) : {k : ℕ} → (Fin k → V → V → ℝ) → V → ℝ
  | 0, _, v => s v
  | _ + 1, q, v => one (q 0) fun H => M s (Fin.tail q) (H v)

/-- At two different vertices the draws are independent. -/
private theorem one_pair (hr : Law r) {u w : V} (ne : u ≠ w) (φ ψ : V → ℝ) : one r (fun H => φ (H u) * ψ (H w)) = one r (fun H => φ (H u)) * one r fun H => ψ (H w) := by
  rw [one_update hr w]
  simp only [ne, ne_eq, not_false_eq_true, if_true, not_true_eq_false, if_false, one_mul_left]
  rw [mul_comm, ← one_mul_left]; exact congrArg _ (funext fun f => mul_comm _ _)

/-- A mean square is at least the square of the mean. -/
private theorem sq_one_le (hr : Law r) (F : (V → V) → ℝ) : one r F * one r F ≤ one r fun H => F H * F H := by
  set c := one r F
  have : 0 ≤ one r fun H => (F H - c) ^ 2 := by rw [← one_const hr 0]; exact one_mono hr fun H => sq_nonneg _
  have e : (one r fun H => (F H - c) ^ 2) = (one r fun H => F H * F H) - c * c := by
    rw [show (fun H => (F H - c) ^ 2) = fun H => (F H * F H - (2 * c) * F H) + c * c by funext H; ring, one_add, one_sub, one_mul_left, one_const hr]; ring
  linarith

private theorem sq_M_le_A (hq : IsLaw q) (v : V) : M s q v * M s q v ≤ A s q v v := by
  induction k generalizing v with
  | zero => exact le_rfl
  | succ k ih => exact (sq_one_le hq.zero _).trans (one_mono hq.zero fun H => ih hq.tail _)

/-- **The simulated end and the true end are never negatively correlated.** Before the two paths meet they are independent, and where they meet a square appears. -/
private theorem M_mul_M_le_B (hq : IsLaw q) (a : ℕ) (x : S) (h : S → V) (b : V) : M s q (h x) * M s q b ≤ B s a x q h b := by
  induction k generalizing h b with
  | zero => exact le_rfl
  | succ k ih =>
    by_cases c : a < count h b
    · by_cases e : h x = b
      · subst e; rw [B_heavy hq c]; exact sq_M_le_A hq _
      · simp only [M, B, c, if_true, one_const hq.zero]
        rw [← one_pair hq.zero e]
        exact one_mono hq.zero fun H => ih hq.tail (H ∘ h) (H b)
    · simp only [B, c, if_false]
      have : M s q (h x) * M s q b = one (q 0) fun H => one (q 0) fun G => M s (Fin.tail q) (H (h x)) * M s (Fin.tail q) (G b) := by
        simp only [one_mul_left]
        rw [show (fun H : V → V => M s (Fin.tail q) (H (h x)) * one (q 0) fun G => M s (Fin.tail q) (G b)) = fun H => (one (q 0) fun G => M s (Fin.tail q) (G b)) * M s (Fin.tail q) (H (h x)) from funext fun H => mul_comm _ _, one_mul_left, mul_comm]; rfl
      rw [this]
      exact one_mono hq.zero fun H => one_mono hq.zero fun G => ih hq.tail (H ∘ h) (G b)

/-- What the estimator loses on one pair of sources is paid by first meetings where few sources are. -/
private theorem A_sub_B_le (hs : ∀ v, |s v| ≤ 1) (hq : IsLaw q) (a : ℕ) (x : S) (h : S → V) (b : V) : A s q (h x) b - B s a x q h b ≤ light a x q h b := by
  induction k generalizing h b with
  | zero =>
    have : A s q (h x) b - B s a x q h b = 0 := sub_self _
    rw [this]; exact light_nonneg hq a x h b
  | succ k ih =>
    by_cases e : h x = b
    · subst e
      by_cases c : a < count h (h x)
      · rw [B_heavy hq c, light_heavy hq x c]; simp
      · have a1 := (abs_le.1 (abs_A_le hs hq (h x) (h x))).2
        have b1 := (mul_self_nonneg _).trans (M_mul_M_le_B (s := s) hq a x h (h x))
        simp only [light, c, if_true, if_false]; linarith
    · have split : A s q (h x) b = one (q 0) fun H => one (q 0) fun G => A s (Fin.tail q) (H (h x)) (if a < count h b then H b else G b) := by
        by_cases c : a < count h b
        · simp only [c, if_true, one_const hq.zero]; rfl
        · simp only [c, if_false, A]
          rw [one_update hq.zero b]
          simp [e]
      rw [split]
      simp only [B, light, e, if_false]
      rw [← one_sub]
      refine one_mono hq.zero fun H => ?_
      rw [← one_sub]
      exact one_mono hq.zero fun G => ih hq.tail (H ∘ h) _

/-! ### Counting pairs that meet slowly

The true path of `y` is compared with the simulated one. Then the sources that join the group of `y` at a step are at most `a`, at each step until `x` joins. -/

/-- The chance that the simulated paths of `x` and `y` meet, and that at each step until then at most `a` sources join the group of `y`. -/
private def slow (a : ℕ) (x y : S) : {k : ℕ} → (Fin k → V → V → ℝ) → (S → V) → ℝ
  | 0, _, _ => 0
  | _ + 1, q, h => one (q 0) fun H => if count (H ∘ h) (H (h y)) ≤ count h (h y) + a then (if H (h x) = H (h y) then 1 else slow a x y (Fin.tail q) (H ∘ h)) else 0

private theorem slow_nonneg (hq : IsLaw q) (a : ℕ) (x y : S) (h : S → V) : 0 ≤ slow a x y q h := by
  induction k generalizing h with
  | zero => exact le_rfl
  | succ k ih =>
    rw [← one_const hq.zero 0]; refine one_mono hq.zero fun H => ?_
    split_ifs
    exacts [zero_le_one, ih hq.tail _, le_rfl]

/-- The true path at `b` is replaced by the simulated path of the source `y`: the map at `b` is drawn anew, and the sources that are not in the group of `y` are where they were. -/
private theorem light_le_slow (hq : IsLaw q) {a : ℕ} {x y : S} {h h' : S → V} {b : V} (hy : h' y = b) (rel : ∀ w, h' w ≠ b → h w = h' w) (ne : h' x ≠ b) : light a x q h b ≤ slow a x y q h' := by
  induction k generalizing h h' b with
  | zero => simp [light, slow, rel x ne, ne]
  | succ k ih =>
    by_cases c : a < count h b
    · rw [light_heavy hq x c]; exact slow_nonneg hq a x y h'
    simp only [light, rel x ne, ne, c, if_false, slow]
    refine le_of_le_of_eq ?_ (one_update hq.zero b _).symm
    refine one_mono hq.zero fun H => one_mono hq.zero fun G => ?_
    let K : V → V := fun v => if v ≠ b then H v else G v
    have Kb : K b = G b := by simp [K]
    have Kn {v : V} (hv : v ≠ b) : K v = H v := by simp [K, hv]
    change light a x (Fin.tail q) (H ∘ h) (G b) ≤ if count (K ∘ h') (K (h' y)) ≤ count h' (h' y) + a then (if K (h' x) = K (h' y) then 1 else slow a x y (Fin.tail q) (K ∘ h')) else 0
    rw [hy, Kb, Kn ne]
    by_cases c' : a < count (H ∘ h) (G b)
    · rw [light_heavy hq.tail x c']; split_ifs
      exacts [zero_le_one, slow_nonneg hq.tail a x y _, le_rfl]
    have few : count (K ∘ h') (G b) ≤ count h' b + a := by
      classical
      refine le_trans (card_le_card (t := univ.filter (fun w => h' w = b) ∪ univ.filter fun w => (H ∘ h) w = G b) fun w hw => ?_) ((card_union_le _ _).trans (Nat.add_le_add le_rfl (not_lt.1 c')))
      simp only [mem_filter, mem_univ, true_and, Function.comp, mem_union] at hw ⊢
      by_cases e : h' w = b
      · exact .inl e
      · rw [Kn e] at hw; rw [rel w e]; exact .inr hw
    rw [if_pos few]
    split_ifs with m
    · cases k <;> simp only [light, Function.comp, rel x ne, m, if_true, c', if_false, le_refl]
    · refine ih hq.tail (by simp [hy, Kb]) (fun w hw => ?_) (by simpa [Kn ne] using m)
      have e : h' w ≠ b := fun e => hw (by simp [e, Kb])
      simp only [Function.comp, Kn e, rel w e]

private theorem count_add_le {h : S → V} {H : V → V} {u w : S} (ne : h u ≠ h w) (e : H (h u) = H (h w)) : count h (h u) + count h (h w) ≤ count (H ∘ h) (H (h u)) := by
  classical
  rw [count, count, ← card_union_of_disjoint (disjoint_filter.2 fun x _ a b => ne (a.symm.trans b))]
  refine card_le_card fun x hx => ?_
  simp only [mem_union, mem_filter, mem_univ, true_and, Function.comp] at hx ⊢
  rcases hx with hx | hx <;> rw [hx]
  exact e.symm

/-- Sources that are in small groups, or in a group with a member of `U`. -/
private def alive (a : ℕ) (h : S → V) (U : Finset S) : Finset S := univ.filter fun w => count h (h w) ≤ a ∨ ∃ y ∈ U, h y = h w

private theorem sum_count_le {a : ℕ} {h : S → V} {T : Finset S} (inv : ∀ v, #{y ∈ T | h y = v} ≤ 2 * a) :
    ∑ y ∈ T, count h (h y) ≤ a * #T + 2 * a * #(univ.filter fun w => a < count h (h w) ∧ ∃ y ∈ T, h y = h w) := by
  classical
  rw [← sum_filter_add_sum_filter_not T fun y => count h (h y) ≤ a]
  refine Nat.add_le_add ?_ ?_
  · refine (sum_le_card_nsmul _ _ a fun y hy => (mem_filter.1 hy).2).trans ?_
    rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (card_filter_le _ _)
  · have e : ∑ y ∈ T with ¬count h (h y) ≤ a, count h (h y) = ∑ w, #{y ∈ T | ¬count h (h y) ≤ a ∧ h y = h w} := by
      have cc (v : V) : count h v = ∑ w, if h w = v then 1 else 0 := by rw [count, card_filter]
      simp only [card_filter, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      by_cases c : count h (h y) ≤ a
      · simp [c]
      · rw [if_pos c]
        exact (cc _).trans (sum_congr rfl fun w _ => by simp only [c, not_false_eq_true, true_and, eq_comm])
    rw [e, ← sum_filter_add_sum_filter_not univ fun w => a < count h (h w) ∧ ∃ y ∈ T, h y = h w]
    have z : ∑ w with ¬(a < count h (h w) ∧ ∃ y ∈ T, h y = h w), #{y ∈ T | ¬count h (h y) ≤ a ∧ h y = h w} = 0 := by
      refine sum_eq_zero fun w hw => card_eq_zero.2 (filter_eq_empty_iff.2 fun y hy c => (mem_filter.1 hw).2 ⟨?_, y, hy, c.2⟩)
      rw [← c.2]; exact not_le.1 c.1
    rw [z, add_zero]
    refine (sum_le_card_nsmul _ _ (2 * a) fun w _ => (card_le_card fun y hy => ?_).trans (inv (h w))).trans (by rw [smul_eq_mul, mul_comm])
    simp only [mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.2⟩

/-- The members of `U` whose group grows by at most `a` at the step `H`. -/
private def stay (a : ℕ) (h : S → V) (H : V → V) (U : Finset S) : Finset S := U.filter fun y => count (H ∘ h) (H (h y)) ≤ count h (h y) + a

private theorem stay_inv {a : ℕ} {h : S → V} {U : Finset S} (inv : ∀ v, #{y ∈ U | h y = v} ≤ 2 * a) (H : V → V) (v : V) : #{y ∈ stay a h H U | (H ∘ h) y = v} ≤ 2 * a := by
  by_cases e : ∃ y ∈ stay a h H U, ∃ z ∈ stay a h H U, H (h y) = v ∧ H (h z) = v ∧ h y ≠ h z
  · obtain ⟨y, hy, z, hz, ey, ez, ne⟩ := e
    have c := count_add_le ne (ey.trans ez.symm)
    have c1 := (mem_filter.1 hy).2
    have c2 := (mem_filter.1 hz).2
    rw [ey] at c c1; rw [ez] at c2
    refine le_trans (card_le_card (t := univ.filter fun w => (H ∘ h) w = v) fun w hw => ?_) (show count (H ∘ h) v ≤ 2 * a by omega)
    simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact hw.2
  · push Not at e
    by_cases n : ∃ y ∈ stay a h H U, H (h y) = v
    · obtain ⟨y, hy, ey⟩ := n
      refine le_trans (card_le_card fun w hw => ?_) (inv (h y))
      simp only [mem_filter, Function.comp] at hw ⊢
      exact ⟨(mem_filter.1 hw.1).1, e w hw.1 y hy hw.2 ey⟩
    · exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun y hy c => n ⟨y, hy, c⟩)).le.trans (Nat.zero_le _)

/-- Who leaves `U` pays for the size of its group, once and for all. -/
private theorem stay_pays [DecidableEq S] {a : ℕ} {h : S → V} {U : Finset S} (inv : ∀ v, #{y ∈ U | h y = v} ≤ 2 * a) (H : V → V) :
    ∑ y ∈ U \ stay a h H U, count h (h y) + a * #(stay a h H U) + 2 * a * #(alive a (H ∘ h) (stay a h H U)) ≤ a * #U + 2 * a * #(alive a h U) := by
  set T := U \ stay a h H U with hT
  let D : Finset S := univ.filter fun w => a < count h (h w) ∧ ∃ y ∈ T, h y = h w
  have s1 : ∑ y ∈ T, count h (h y) ≤ a * #T + 2 * a * #D :=
    sum_count_le fun v => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (inv v)
  have s2 : #T + #(stay a h H U) = #U := card_sdiff_add_card_eq_card (filter_subset _ _)
  -- a group that meets a member of `U'` from another group is small
  have small {y w : S} (hy : y ∈ stay a h H U) (e : H (h y) = H (h w)) (ne : h y ≠ h w) : count h (h w) ≤ a := by
    have := count_add_le ne e
    have := (mem_filter.1 hy).2
    omega
  have s3 : #D + #(alive a (H ∘ h) (stay a h H U)) ≤ #(alive a h U) := by
    rw [← card_union_of_disjoint]
    · refine card_le_card (union_subset (fun w hw => ?_) fun w hw => ?_)
      · obtain ⟨-, -, y, hy, e⟩ := mem_filter.1 hw
        exact mem_filter.2 ⟨mem_univ _, .inr ⟨y, (mem_sdiff.1 hy).1, e⟩⟩
      · refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rcases (mem_filter.1 hw).2 with c | ⟨y, hy, e⟩
        · exact .inl ((count_comp H h (h w)).trans c)
        · by_cases ne : h y = h w
          · exact .inr ⟨y, (mem_filter.1 hy).1, ne⟩
          · exact .inl (small hy e ne)
    · refine disjoint_left.2 fun w hw hw' => ?_
      obtain ⟨-, big, y, hy, e⟩ := mem_filter.1 hw
      rcases (mem_filter.1 hw').2 with c | ⟨z, hz, ez⟩
      · exact absurd ((count_comp H h (h w)).trans c) (not_le.2 big)
      · by_cases ne : h z = h w
        · refine (mem_sdiff.1 hy).2 (mem_filter.2 ⟨(mem_sdiff.1 hy).1, ?_⟩)
          have := (mem_filter.1 hz).2
          rwa [ne, ← e] at this
        · exact absurd (small hz ez ne) (not_le.2 big)
  calc _ ≤ a * #T + 2 * a * #D + a * #(stay a h H U) + 2 * a * #(alive a (H ∘ h) (stay a h H U)) := by omega
    _ = a * (#T + #(stay a h H U)) + 2 * a * (#D + #(alive a (H ∘ h) (stay a h H U))) := by ring
    _ ≤ _ := by rw [s2]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ s3) _

private theorem sum_slow_le (hq : IsLaw q) {a : ℕ} {h : S → V} {U : Finset S} (inv : ∀ v, #{y ∈ U | h y = v} ≤ 2 * a) :
    ∑ y ∈ U, ∑ x with h x ≠ h y, slow a x y q h ≤ a * #U + 2 * a * #(alive a h U) - ∑ y ∈ U, (count h (h y) : ℝ) := by
  classical
  induction k generalizing h U with
  | zero =>
    have := sum_count_le inv
    have m : #(univ.filter fun w => a < count h (h w) ∧ ∃ y ∈ U, h y = h w) ≤ #(alive a h U) := card_le_card fun w hw => by
      simp only [alive, mem_filter, mem_univ, true_and] at hw ⊢; exact .inr hw.2
    have : ∑ y ∈ U, count h (h y) ≤ a * #U + 2 * a * #(alive a h U) := this.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ m) _)
    have : (∑ y ∈ U, (count h (h y) : ℝ)) ≤ a * #U + 2 * a * #(alive a h U) := by exact_mod_cast this
    simp only [slow, sum_const_zero]; linarith
  | succ k ih =>
    simp only [slow, ← one_sum]
    rw [← one_const hq.zero (_ - _)]
    refine one_mono hq.zero fun H => ?_
    have r (y : S) (hy : y ∈ stay a h H U) : ∑ x with h x ≠ h y, (if count (H ∘ h) (H (h y)) ≤ count h (h y) + a then (if H (h x) = H (h y) then 1 else slow a x y (Fin.tail q) (H ∘ h)) else 0) =
        (count (H ∘ h) (H (h y)) - count h (h y) : ℝ) + ∑ x with (H ∘ h) x ≠ (H ∘ h) y, slow a x y (Fin.tail q) (H ∘ h) := by
      simp only [(mem_filter.1 hy).2, if_true]
      rw [← sum_filter_add_sum_filter_not (univ.filter fun x => h x ≠ h y) fun x => H (h x) = H (h y), filter_filter, filter_filter]
      congr 1
      · rw [sum_congr rfl (g := fun _ => (1 : ℝ)) fun x hx => if_pos (mem_filter.1 hx).2.2, sum_const, nsmul_eq_mul, mul_one, eq_sub_iff_add_eq, count, count]
        norm_cast
        rw [← card_union_of_disjoint (disjoint_filter.2 fun x _ a b => a.1 b)]
        congr 1; ext x
        simp only [mem_union, mem_filter, mem_univ, true_and, Function.comp]
        constructor
        · rintro (c | c)
          exacts [c.2, by rw [c]]
        · intro c; by_cases d : h x = h y
          exacts [.inr d, .inl ⟨d, c⟩]
      · refine sum_congr ?_ fun x hx => if_neg (mem_filter.1 hx).2
        ext x; simp only [mem_filter, mem_univ, true_and, Function.comp]
        exact ⟨fun c => c.2, fun c => ⟨fun d => c (by rw [d]), c⟩⟩
    have z (y : S) (hy : y ∈ U \ stay a h H U) : ∑ x with h x ≠ h y, (if count (H ∘ h) (H (h y)) ≤ count h (h y) + a then (if H (h x) = H (h y) then 1 else slow a x y (Fin.tail q) (H ∘ h)) else 0) = 0 :=
      sum_eq_zero fun x _ => if_neg fun c => (mem_sdiff.1 hy).2 (mem_filter.2 ⟨(mem_sdiff.1 hy).1, c⟩)
    have sub : stay a h H U ⊆ U := filter_subset _ _
    have p := stay_pays inv H
    have p' : (∑ y ∈ U \ stay a h H U, (count h (h y) : ℝ)) + a * #(stay a h H U) + 2 * a * #(alive a (H ∘ h) (stay a h H U)) ≤ a * #U + 2 * a * #(alive a h U) := by exact_mod_cast p
    have i := ih hq.tail (stay_inv inv H)
    rw [← sum_sdiff sub, sum_congr rfl z, sum_const_zero, zero_add, sum_congr rfl r, sum_add_distrib, sum_sub_distrib]
    rw [← sum_sdiff sub (f := fun y => (count h (h y) : ℝ))]
    simp only [Function.comp] at i ⊢
    linarith

/-- **Few pairs of sources meet for the first time where few sources are.** -/
private theorem sum_light_le (hq : IsLaw q) (a : ℕ) (h : S → V) : ∑ y, ∑ x, light a x q h (h y) ≤ 3 * a * Fintype.card S := by
  classical
  let U : Finset S := univ.filter fun y => count h (h y) ≤ a
  have inv (v : V) : #{y ∈ U | h y = v} ≤ 2 * a := by
    by_cases n : ∃ y ∈ U, h y = v
    · obtain ⟨y, hy, e⟩ := n
      have := (mem_filter.1 hy).2
      refine le_trans (card_le_card (t := univ.filter fun w => h w = v) fun w hw => ?_) (show count h v ≤ 2 * a by rw [← e]; omega)
      simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact hw.2
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun y hy c => n ⟨y, hy, c⟩)]; exact Nat.zero_le _
  have r (y : S) : ∑ x, light a x q h (h y) ≤ if y ∈ U then count h (h y) + ∑ x with h x ≠ h y, slow a x y q h else 0 := by
    split_ifs with hy
    · rw [← sum_filter_add_sum_filter_not univ fun x => h x = h y]
      refine add_le_add ?_ (sum_le_sum fun x hx => light_le_slow hq rfl (fun _ _ => rfl) (mem_filter.1 hx).2)
      refine (sum_le_card_nsmul _ _ 1 fun x hx => ?_).trans (by rw [nsmul_eq_mul, mul_one]; rfl)
      cases k <;> simp only [light, (mem_filter.1 hx).2, if_true] <;> split_ifs <;> norm_num
    · refine (sum_eq_zero fun x _ => light_heavy hq x (not_le.1 fun c => hy (mem_filter.2 ⟨mem_univ _, c⟩))).le
  refine (sum_le_sum fun y _ => r y).trans ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_add_distrib]
  have := sum_slow_le hq inv
  have c1 : (#U : ℝ) ≤ Fintype.card S := by exact_mod_cast card_le_univ U
  have c2 : (#(alive a h U) : ℝ) ≤ Fintype.card S := by exact_mod_cast card_le_univ _
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  nlinarith [mul_le_mul_of_nonneg_left c1 a0, mul_le_mul_of_nonneg_left c2 a0]

/-! ### The error, and the questions -/

/-- The mean squared error, over the true maps `f` and the simulated maps `g`. -/
@[expose] public noncomputable def error (q : Fin k → V → V → ℝ) (a : ℕ) (s : V → ℝ) (h : S → V) : ℝ :=
  expect q fun f => expect q fun g => (average s (fun x => follow f (h x)) - average s (mix a f g h)) ^ 2

/-- The mean number of questions that the estimator asks. -/
@[expose] public noncomputable def questions (q : Fin k → V → V → ℝ) (a : ℕ) (h : S → V) : ℝ := expect q fun f => expect q fun g => ∑ i, (#(queried a f g h i) : ℝ)

/-- **The error of one stage.** Vertices with more than `a` of the `N` sources are asked, all others are simulated. The mean squared error is at most `6 a / N`, for any number of layers and vertices. -/
public theorem error_le (hq : IsLaw q) (a : ℕ) {s : V → ℝ} (hs : ∀ v, |s v| ≤ 1) (h : S → V) : error q a s h ≤ 6 * (a / Fintype.card S) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [error, average, expect]
  have N0 : (0 : ℝ) < Fintype.card S := Nat.cast_pos.2 Fintype.card_pos
  have e (f g : Fin k → V → V) : (average s (fun x => follow f (h x)) - average s (mix a f g h)) ^ 2 = ∑ y, ∑ x, 1 / (Fintype.card S : ℝ) ^ 2 * (s (follow f (h x)) * s (follow f (h y)) +
      s (mix a f g h x) * s (mix a f g h y) - 2 * (s (mix a f g h x) * s (follow f (h y)))) := by
    simp only [← mul_sum, sum_sub_distrib, sum_add_distrib, average]
    simp only [← sum_mul, ← mul_sum]
    field_simp; ring
  have lin (F : S → S → (Fin k → V → V) → (Fin k → V → V) → ℝ) : (expect q fun f => expect q fun g => ∑ y, ∑ x, F y x f g) = ∑ y, ∑ x, expect q fun f => expect q fun g => F y x f g := by
    simp only [expect, mul_sum]
    rw [sum_congr rfl fun f _ => sum_comm, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_congr rfl fun f _ => sum_comm, sum_comm]
  have lin' (c : ℝ) (F G K : (Fin k → V → V) → (Fin k → V → V) → ℝ) : (expect q fun f => expect q fun g => c * (F f g + G f g - 2 * K f g)) =
      c * ((expect q fun f => expect q fun g => F f g) + (expect q fun f => expect q fun g => G f g) - 2 * expect q fun f => expect q fun g => K f g) := by
    simp only [expect, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun f _ => sum_congr rfl fun g _ => by ring
  simp only [error, e, lin, lin', expect_true s hq, expect_mix s hq, expect_both s a h h]
  have t (y x : S) : 1 / (Fintype.card S : ℝ) ^ 2 * (A s q (h x) (h y) + A s q (h x) (h y) - 2 * B s a x q h (h y)) ≤ 2 / (Fintype.card S : ℝ) ^ 2 * light a x q h (h y) := by
    have := mul_le_mul_of_nonneg_left (A_sub_B_le hs hq a x h (h y)) (show 0 ≤ 2 / (Fintype.card S : ℝ) ^ 2 by positivity)
    calc _ = 2 / (Fintype.card S : ℝ) ^ 2 * (A s q (h x) (h y) - B s a x q h (h y)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  refine (sum_le_sum fun y _ => sum_le_sum fun x _ => t y x).trans ?_
  simp only [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_light_le hq a h) (by positivity)).trans (le_of_eq ?_)
  field_simp; ring

private theorem sum_count (h : S → V) : ∑ v, count h v = Fintype.card S := by
  simp only [count]; rw [← card_eq_sum_card_fiberwise (s := univ) (t := univ) fun _ _ => mem_univ _]; rfl

/-- In each layer at most `N / a` questions are asked, whatever the maps are. -/
public theorem card_queried_le (a : ℕ) (f g : Fin k → V → V) (h : S → V) (i : Fin k) : a * #(queried a f g h i) ≤ Fintype.card S := by
  induction k generalizing h with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [queried, Fin.cons_zero, ← sum_count h, mul_comm, ← smul_eq_mul]
      exact (card_nsmul_le_sum _ _ a fun v hv => (mem_filter.1 hv).2.le).trans (sum_le_sum_of_subset (filter_subset _ _))
    · rw [queried, Fin.cons_succ]; exact ih _ _ _ i

private theorem questions_succ {q : Fin (k + 1) → V → V → ℝ} (hq : IsLaw q) (a : ℕ) (h : S → V) : questions q a h = #(univ.filter fun v => a < count h v) + one (q 0) fun H => questions (Fin.tail q) a (H ∘ h) := by
  have ex (c : ℝ) (F : (Fin k → V → V) → (Fin k → V → V) → ℝ) : (expect (Fin.tail q) fun f => expect (Fin.tail q) fun g => c + F f g) = c + expect (Fin.tail q) fun f => expect (Fin.tail q) fun g => F f g := by
    have w (c : ℝ) : expect (Fin.tail q) (fun _ => c) = c := by
      have := (prod_univ_sum (fun _ : Fin k => (univ : Finset (V → V))) fun i (f : V → V) => ∏ v, Fin.tail q i v (f v)).symm
      rw [Fintype.piFinset_univ] at this
      rw [expect, ← sum_mul, this, prod_congr rfl fun i _ => by simpa [one] using one_const (hq.tail i) 1]; simp
    have ad (F G : (Fin k → V → V) → ℝ) : expect (Fin.tail q) (fun f => F f + G f) = expect (Fin.tail q) F + expect (Fin.tail q) G := by simp only [expect, mul_add, sum_add_distrib]
    simp only [ad, w]
  rw [questions, expect_two_succ]
  simp only [queried, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, ex, one_add, one_const hq.zero]
  congr 1
  rw [one_swap (q 0) fun v => a < count h v]
  have e (f : V → V) (g : V → V) : step a (fun v => if a < count h v then f v else g v) (fun v => if a < count h v then g v else f v) h = f ∘ h := by
    funext x; simp only [step, Function.comp]; split_ifs <;> rfl
  simp only [e, one_const hq.zero]; rfl

/-- The questions over all thresholds add up to one for each source and layer. -/
private theorem sum_questions (hq : IsLaw q) (h : S → V) {M : ℕ} (hM : Fintype.card S ≤ M) : ∑ a ∈ range M, questions q a h = k * Fintype.card S := by
  induction k generalizing h with
  | zero => simp [questions, expect]
  | succ k ih =>
    simp only [questions_succ hq, sum_add_distrib, ← one_sum, ih hq.tail, one_const hq.zero]
    have : ∑ a ∈ range M, #(univ.filter fun v => a < count h v) = Fintype.card S := by
      simp only [card_filter]
      rw [sum_comm, ← sum_count h]
      refine sum_congr rfl fun v _ => ?_
      rw [← card_filter]
      have c : count h v ≤ M := (card_le_univ _).trans hM
      rw [show (range M).filter (fun a => a < count h v) = range (count h v) by ext a; simp only [mem_filter, mem_range]; omega, card_range]
    rw [← Nat.cast_sum, this]; push_cast; ring

private theorem questions_nonneg (hq : IsLaw q) (a : ℕ) (h : S → V) : 0 ≤ questions q a h :=
  have w (f : Fin k → V → V) : 0 ≤ ∏ i, ∏ v, q i v (f i v) := prod_nonneg fun i _ => prod_nonneg fun v _ => (hq i v).1 _
  sum_nonneg fun f _ => mul_nonneg (w f) (sum_nonneg fun g _ => mul_nonneg (w g) (sum_nonneg fun _ _ => Nat.cast_nonneg _))

/-- Thresholds that ask at most a share `t` of the budget, on average. -/
private theorem exists_small (hq : IsLaw q) (h : S → V) {t : ℝ} (ht : 0 < t) : ∃ a : ℕ → ℕ, (∀ m, questions q (a m) h ≤ t * (m * k)) ∧ ∀ M, t * ∑ m ∈ range M, (a (m + 1) : ℝ) ≤ Fintype.card S := by
  classical
  set N := Fintype.card S with hN
  have zero : questions q N h = 0 := by
    have a1 := sum_questions hq h (M := N + 1) (by omega)
    rw [sum_range_succ, sum_questions hq h le_rfl] at a1; linarith
  have ex (m : ℕ) : ∃ a, questions q a h ≤ t * (m * k) := ⟨N, by rw [zero]; positivity⟩
  refine ⟨fun m => Nat.find (ex m), fun m => Nat.find_spec (ex m), fun M => ?_⟩
  have le (m : ℕ) : Nat.find (ex m) ≤ #{b ∈ range N | t * (m * k) < questions q b h} := by
    have : Nat.find (ex m) ≤ N := Nat.find_min' _ (by rw [zero]; positivity)
    rw [← card_range (Nat.find (ex m))]
    refine card_le_card fun b hb => mem_filter.2 ⟨mem_range.2 ((mem_range.1 hb).trans_le this), not_le.1 (Nat.find_min (ex m) (mem_range.1 hb))⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have z (m : ℕ) : Nat.find (ex (m + 1)) = 0 := (Nat.find_eq_zero _).2 (by
      have := (sum_questions hq h (M := N + 1) (by omega)).trans (by simp [hk] : (k : ℝ) * Fintype.card S = 0)
      rw [sum_eq_zero_iff_of_nonneg fun a _ => questions_nonneg hq a h] at this
      rw [this 0 (by simp)]; positivity)
    simp only [z, Nat.cast_zero, sum_const_zero, mul_zero]; positivity
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have few (w : ℝ) (hw : 0 ≤ w) : t * (#{m ∈ range M | t * (((m + 1 : ℕ) : ℝ) * k) < w} : ℝ) * k ≤ w := by
    have tk := mul_pos ht hk'
    have : (#{m ∈ range M | t * (((m + 1 : ℕ) : ℝ) * k) < w} : ℝ) ≤ w / (t * k) := by
      refine le_trans ?_ (Nat.floor_le (div_nonneg hw tk.le))
      rw [← card_range ⌊w / (t * k)⌋₊]
      refine Nat.cast_le.2 (card_le_card fun m hm => mem_range.2 (Nat.lt_of_succ_le (Nat.le_floor ((le_div_iff₀ tk).2 ?_))))
      have := (mem_filter.1 hm).2; push_cast at this ⊢; linarith
    rw [le_div_iff₀ tk] at this; linarith
  refine le_of_mul_le_mul_right ?_ hk'
  calc (t * ∑ m ∈ range M, (Nat.find (ex (m + 1)) : ℝ)) * k ≤ (t * ∑ m ∈ range M, (#{b ∈ range N | t * (((m + 1 : ℕ) : ℝ) * k) < questions q b h} : ℝ)) * k := by
        rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sum_le_sum fun m _ => Nat.cast_le.2 (le (m + 1))) hk'.le) ht.le
    _ = ∑ b ∈ range N, t * (#{m ∈ range M | t * (((m + 1 : ℕ) : ℝ) * k) < questions q b h} : ℝ) * k := by
        rw [← sum_mul, ← mul_sum]; congr 2
        simp only [card_filter]; push_cast; exact sum_comm
    _ ≤ ∑ b ∈ range N, questions q b h := sum_le_sum fun b _ => few _ (questions_nonneg hq b h)
    _ = N * k := by rw [sum_questions hq h le_rfl, mul_comm]

/-- **Asking where many sources are has a finite sum of errors.** A point goes through `k` layers of random maps, whose values are independent and have known laws. The mean value of the end points of `N` sources is estimated. For each `m` there is a
threshold `a m` for which the estimator asks at most `m k` values of the maps on average, as many as `m` paths have, and the mean squared errors over all `m` add up to at most `6`. The bound does not depend on the number of layers,
vertices and sources. -/
public theorem exists_thresholds (hq : IsLaw q) {s : V → ℝ} (hs : ∀ v, |s v| ≤ 1) (h : S → V) : ∃ a : ℕ → ℕ, (∀ m, questions q (a m) h ≤ m * k) ∧ (∀ m, error q (a m) s h ≤ 6 * (a m / Fintype.card S)) ∧
    ∀ M, ∑ m ∈ range M, error q (a (m + 1)) s h ≤ 6 := by
  obtain ⟨a, h1, h2⟩ := exists_small hq h one_pos
  refine ⟨a, fun m => by simpa using h1 m, fun m => error_le hq _ hs h, fun M => (sum_le_sum fun m _ => error_le hq _ hs h).trans ?_⟩
  rw [← mul_sum, ← sum_div]
  have := h2 M
  rw [one_mul] at this
  linarith [div_le_one_of_le₀ this (Nat.cast_nonneg _)]

/-! ### End points compete for the paths

Seen from the end, each vertex sends all its points to one place only. So if many points are at one vertex, this does not make it more likely that many are at another one. -/

private theorem prod_add_sum_le {κ : Type*} [DecidableEq κ] (T : Finset κ) {x y : κ → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) : ∏ i ∈ T, x i + ∑ i ∈ T, y i * ∏ j ∈ T.erase i, x j ≤ ∏ i ∈ T, (x i + y i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi, erase_insert hi]
    have e : ∑ j ∈ T, y j * ∏ l ∈ (insert i T).erase j, x l = x i * ∑ j ∈ T, y j * ∏ l ∈ T.erase j, x l := by
      rw [mul_sum]; refine sum_congr rfl fun j hj => ?_
      have ne : i ≠ j := fun e => hi (e ▸ hj)
      rw [erase_insert_of_ne ne, prod_insert (fun h => hi (mem_of_mem_erase h))]; ring
    rw [e]
    have p : ∏ j ∈ T, x j ≤ ∏ j ∈ T, (x j + y j) := prod_le_prod (fun j _ => hx j) fun j _ => le_add_of_nonneg_right (hy j)
    nlinarith [mul_le_mul_of_nonneg_left ih (hx i), mul_le_mul_of_nonneg_left p (hy i)]

private theorem one_point (h : Law r) (b : V) (F : (V → V) → ℝ) : one r F = ∑ u, r b u * one r fun f => F (Function.update f b u) := by
  rw [one_update h b]
  have e (f g : V → V) : (fun v => if v ≠ b then f v else g v) = Function.update f b (g b) := by
    funext v; by_cases c : v = b
    · subst c; simp
    · simp [c]
  simp only [e]
  have m (G : V → ℝ) : one r (fun g => G (g b)) = ∑ u, r b u * G u := by
    have p := (prod_univ_sum (fun _ : V => (univ : Finset V)) fun v u => r v u * if v = b then G u else 1).symm
    rw [Fintype.piFinset_univ] at p
    refine (sum_congr rfl fun g _ => ?_).trans (p.trans ?_)
    · rw [prod_mul_distrib, prod_ite_eq' univ b fun v => G (g v), if_pos (mem_univ b)]
    · rw [← mul_prod_erase univ _ (mem_univ b), prod_eq_one fun v hv => ?_, mul_one]
      · simp
      · simp only [if_neg (ne_of_mem_erase hv), mul_one]; exact (h v).2
  simp only [fun f => m fun u => F (Function.update f b u), one_sum, one_mul_left]

private theorem one_prod_le (h : Law r) (l : V → V) (T : Finset V) {φ : V → Finset V → ℝ} (h0 : ∀ v W, 0 ≤ φ v W) (mono : ∀ v, Monotone (φ v)) :
    one r (fun f => ∏ v, φ v {w ∈ T | l (f w) = v}) ≤ ∏ v, one r fun f => φ v {w ∈ T | l (f w) = v} := by
  induction T using Finset.induction_on generalizing φ with
  | empty => simp [one_const h]
  | insert b T hb ih =>
    have ins (f : V → V) (u v : V) : ({w ∈ insert b T | l (Function.update f b u w) = v} : Finset V) = if l u = v then insert b {w ∈ T | l (f w) = v} else {w ∈ T | l (f w) = v} := by
      have e : ({w ∈ T | l (Function.update f b u w) = v} : Finset V) = {w ∈ T | l (f w) = v} := filter_congr fun w hw => by rw [Function.update_of_ne fun e : w = b => hb (by rwa [← e])]
      rw [filter_insert, Function.update_self, e]
    set x : V → ℝ := fun v => one r fun f => φ v {w ∈ T | l (f w) = v}
    set z : V → ℝ := fun v => one r fun f => φ v (insert b {w ∈ T | l (f w) = v})
    have x0 (v) : 0 ≤ x v := by rw [← one_const h 0]; exact one_mono h fun f => h0 _ _
    have xz (v) : x v ≤ z v := one_mono h fun f => mono v (subset_insert _ _)
    have left (u : V) : one r (fun f => ∏ v, φ v {w ∈ insert b T | l (Function.update f b u w) = v}) ≤ ∏ v, x v + (z (l u) - x (l u)) * ∏ v ∈ univ.erase (l u), x v := by
      simp only [ins]
      have := ih (φ := fun v W => if l u = v then φ v (insert b W) else φ v W) (fun v W => by split_ifs <;> exact h0 _ _) fun v W W' s => by
        dsimp only; split_ifs
        exacts [mono v (insert_subset_insert _ s), mono v s]
      refine le_trans (le_of_eq (congrArg (one r) (funext fun f => prod_congr rfl fun v _ => by split_ifs <;> rfl))) (this.trans (le_of_eq ?_))
      rw [← mul_prod_erase univ _ (mem_univ (l u)), ← mul_prod_erase univ x (mem_univ (l u))]
      have : ∏ v ∈ univ.erase (l u), one r (fun f => if l u = v then φ v (insert b {w ∈ T | l (f w) = v}) else φ v {w ∈ T | l (f w) = v}) = ∏ v ∈ univ.erase (l u), x v :=
        prod_congr rfl fun v hv => by simp only [if_neg (ne_of_mem_erase hv).symm]; rfl
      rw [this]; simp only [if_true]
      change z (l u) * _ = _; ring
    have right (v : V) : one r (fun f => φ v {w ∈ insert b T | l (f w) = v}) = x v + (∑ u, if l u = v then r b u else 0) * (z v - x v) := by
      rw [one_point h b]
      simp only [ins]
      have e (u : V) : r b u * one r (fun f => φ v (if l u = v then insert b {w ∈ T | l (f w) = v} else {w ∈ T | l (f w) = v})) = r b u * x v + (if l u = v then r b u else 0) * (z v - x v) := by
        split_ifs
        · change r b u * z v = _; ring
        · change r b u * x v = _; ring
      rw [sum_congr rfl fun u _ => e u, sum_add_distrib, ← sum_mul, ← sum_mul, (h b).2, one_mul]
    rw [one_point h b, prod_congr rfl fun v _ => right v]
    refine (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (left u) ((h b).1 u)).trans (le_trans (le_of_eq ?_) (prod_add_sum_le univ x0 fun v => mul_nonneg (sum_nonneg fun u _ => ?_) (sub_nonneg.2 (xz v))))
    · simp only [mul_add, sum_add_distrib, ← sum_mul, (h b).2, one_mul]
      congr 1
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_eq_single (l u) (fun v _ ne => by simp [ne.symm]) (by simp)]
      simp; ring
    · split_ifs
      exacts [(h b).1 u, le_rfl]

/-- The vertex that the path from `v` has reached before layer `i`. -/
private def before : {k : ℕ} → (Fin k → V → V) → Fin k → V → V
  | 0, _ => Fin.elim0
  | _ + 1, f => Fin.cons id fun i => before (Fin.tail f) i ∘ f 0

/-- **End points compete.** Each `φ v` grows with the set of vertices whose paths have reached `v`. The mean of the product is at most the product of the means. -/
private theorem expect_prod_le (hq : IsLaw q) (i : Fin k) {φ : V → Finset V → ℝ} (h0 : ∀ v W, 0 ≤ φ v W) (mono : ∀ v, Monotone (φ v)) :
    expect q (fun f => ∏ v, φ v {w | before f i w = v}) ≤ ∏ v, expect q fun f => φ v {w | before f i w = v} := by
  induction k generalizing φ with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [before, Fin.cons_zero, expect_const hq, le_refl]
    · simp only [before, Fin.cons_succ, expect_succ q, Fin.tail_cons, Fin.cons_zero, Function.comp, ← expect_one]
      refine (expect_mono hq.tail fun f => one_prod_le hq.zero (before f i) univ h0 mono).trans ?_
      have e (f : Fin k → V → V) (v : V) : one (q 0) (fun g => φ v {w | before f i (g w) = v}) = one (q 0) fun g => φ v {w | g w ∈ ({u | before f i u = v} : Finset V)} := by simp
      simp only [e]
      exact ih hq.tail i (φ := fun v W => one (q 0) fun g => φ v {w | g w ∈ W}) (fun v W => by rw [← one_const hq.zero 0]; exact one_mono hq.zero fun g => h0 _ _)
        fun v W W' s => one_mono hq.zero fun g => mono v fun w hw => by simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact s hw

private theorem abs_average_le {s : V → ℝ} (hs : ∀ v, |s v| ≤ 1) (h : S → V) : |average s h| ≤ 1 := by
  rw [average, abs_div, Nat.abs_cast]
  refine div_le_one_of_le₀ ((abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  exact (sum_le_card_nsmul _ _ 1 fun x _ => hs _).trans (by simp)

/-! ### A run that asks far too much is rare -/

private def heavy (a : ℕ) (h : S → V) : Finset V := univ.filter fun v => a < count h v

/-- The number of questions in one run. -/
private def total (a : ℕ) (f g : Fin k → V → V) (h : S → V) : ℕ := ∑ i, #(queried a f g h i)

private theorem total_law (hq : IsLaw q) (a : ℕ) (h : S → V) (F : ℕ → ℝ) : expect q (fun f => expect q fun g => F (total a f g h)) = expect q fun H => F (∑ i, #(heavy a (before H i ∘ h))) := by
  induction k generalizing h F with
  | zero => simp only [expect_nil, total, univ_eq_empty, sum_empty]
  | succ k ih =>
    rw [expect_two_succ, one_swap (q 0) fun v => a < count h v, expect_succ]
    have e (f : V → V) (g : V → V) : step a (fun v => if a < count h v then f v else g v) (fun v => if a < count h v then g v else f v) h = f ∘ h := by
      funext x; simp only [step, Function.comp]; split_ifs <;> rfl
    have l (f g : V → V) (f' g' : Fin k → V → V) : F (total a (Fin.cons (fun v => if a < count h v then f v else g v) f' : Fin (k + 1) → V → V) (Fin.cons (fun v => if a < count h v then g v else f v) g') h) = F (#(heavy a h) + total a f' g' (f ∘ h)) := by
      simp only [total, queried, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, e]; rfl
    simp only [l, ih hq.tail _ fun n => F (#(heavy a h) + n), one_const hq.zero]
    simp only [before, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]
    rfl

private theorem two_pow_le (hq : IsLaw q) (a : ℕ) (h : S → V) (i : Fin k) : expect q (fun H => (2 : ℝ) ^ #(heavy a (before H i ∘ h))) ≤ Real.exp (expect q fun H => (#(heavy a (before H i ∘ h)) : ℝ)) := by
  let φ : V → Finset V → ℝ := fun _ W => 1 + if a < #{x | h x ∈ W} then 1 else 0
  have c (H : Fin k → V → V) (v : V) : #{x | h x ∈ ({w | before H i w = v} : Finset V)} = count (before H i ∘ h) v := by simp [count]
  have e (H : Fin k → V → V) : (2 : ℝ) ^ #(heavy a (before H i ∘ h)) = ∏ v, φ v {w | before H i w = v} := by
    simp only [φ, c, heavy]
    rw [prod_congr rfl fun v _ => show (1 + if a < count (before H i ∘ h) v then (1 : ℝ) else 0) = if a < count (before H i ∘ h) v then 2 else 1 by split_ifs <;> norm_num, prod_ite, prod_const, prod_const_one, mul_one]
  simp only [e]
  refine (expect_prod_le hq i (fun v W => by simp only [φ]; positivity) fun v W W' s => ?_).trans ?_
  · simp only [φ]
    have : #{x | h x ∈ W} ≤ #{x | h x ∈ W'} := card_le_card fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact s hx
    split_ifs <;> first | (exfalso; omega) | norm_num
  · have m : expect q (fun H => (#(heavy a (before H i ∘ h)) : ℝ)) = ∑ v, expect q fun H => if a < count (before H i ∘ h) v then (1 : ℝ) else 0 := by
      rw [← expect_sum]; simp only [heavy, card_filter]; push_cast; rfl
    rw [m, Real.exp_sum]
    refine prod_le_prod (fun v _ => expect_nonneg hq fun H => by simp only [φ]; positivity) fun v _ => ?_
    simp only [φ, c, expect_add, expect_const hq]
    rw [add_comm]; exact Real.add_one_le_exp _

private theorem questions_eq (hq : IsLaw q) (a : ℕ) (h : S → V) : questions q a h = ∑ i, expect q fun H => (#(heavy a (before H i ∘ h)) : ℝ) := by
  have := total_law hq a h fun n => (n : ℝ)
  simp only [total, Nat.cast_sum] at this
  rw [questions, this, expect_sum]

/-- The chance that a run asks more than `b` questions falls quickly with `b / k`. -/
private theorem tail_le (hq : IsLaw q) (hk : 0 < k) (a : ℕ) (h : S → V) (b : ℝ) :
    expect q (fun f => expect q fun g => if b < (total a f g h : ℝ) then (1 : ℝ) else 0) ≤ Real.exp (-((b * Real.log 2 - questions q a h) / k)) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [total_law hq a h fun n => if b < (n : ℝ) then (1 : ℝ) else 0]
  set μ : Fin k → ℝ := fun i => expect q fun H => (#(heavy a (before H i ∘ h)) : ℝ)
  have hμ : ∑ i, μ i = questions q a h := (questions_eq hq a h).symm
  have l2 := Real.log_two_gt_d9
  have p (H : Fin k → V → V) : (if b < ((∑ i, #(heavy a (before H i ∘ h)) : ℕ) : ℝ) then (1 : ℝ) else 0) ≤
      Real.exp (-((b * Real.log 2 - questions q a h) / k)) * ∑ i, (k : ℝ)⁻¹ * Real.exp (#(heavy a (before H i ∘ h)) * Real.log 2 - μ i) := by
    have pos : 0 ≤ Real.exp (-((b * Real.log 2 - questions q a h) / k)) * ∑ i, (k : ℝ)⁻¹ * Real.exp (#(heavy a (before H i ∘ h)) * Real.log 2 - μ i) := by positivity
    split_ifs with c
    · have j := convexOn_exp.map_sum_le (t := univ) (w := fun _ : Fin k => (k : ℝ)⁻¹) (p := fun i => #(heavy a (before H i ∘ h)) * Real.log 2 - μ i) (fun _ _ => by positivity) (by simp [hk.ne']) fun _ _ => Set.mem_univ _
      simp only [smul_eq_mul] at j
      refine le_trans ?_ (mul_le_mul_of_nonneg_left j (Real.exp_nonneg _))
      rw [← Real.exp_add, ← mul_sum, sum_sub_distrib, ← sum_mul, hμ]
      refine Real.one_le_exp ?_
      have c' : b ≤ ∑ i, (#(heavy a (before H i ∘ h)) : ℝ) := by push_cast at c; exact c.le
      have := mul_le_mul_of_nonneg_right c' (show 0 ≤ Real.log 2 by linarith)
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right this (questions q a h)) (inv_nonneg.2 hk'.le)
      rw [div_eq_inv_mul]; linarith
    · exact pos
  refine (expect_mono hq p).trans ?_
  rw [expect_mul_left, expect_sum]
  refine mul_le_of_le_one_right (Real.exp_nonneg _) ?_
  have t (i : Fin k) : expect q (fun H => (k : ℝ)⁻¹ * Real.exp (#(heavy a (before H i ∘ h)) * Real.log 2 - μ i)) ≤ (k : ℝ)⁻¹ := by
    rw [expect_mul_left]
    refine mul_le_of_le_one_right (by positivity) ?_
    have e (n : ℕ) : Real.exp (n * Real.log 2 - μ i) = Real.exp (-μ i) * 2 ^ n := by rw [sub_eq_neg_add, Real.exp_add, mul_comm (n : ℝ), Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
    simp only [e, expect_mul_left]
    refine (mul_le_mul_of_nonneg_left (two_pow_le hq a h i) (Real.exp_nonneg _)).trans (le_of_eq ?_)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine (sum_le_sum fun i _ => t i).trans (le_of_eq ?_)
  simp [hk.ne']

/-- The chance that a run asks more than `m k` questions falls quickly with `m`, if it asks at most half of that on average. -/
private theorem over_le (hq : IsLaw q) (a : ℕ) (h : S → V) {m : ℕ} (hm : questions q a h ≤ 1 / 2 * (m * k)) :
    expect q (fun f => expect q fun g => if m * k < total a f g h then (1 : ℝ) else 0) ≤ Real.exp (-(0.193 * m)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [expect_nil, total, Real.exp_nonneg]
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have t := tail_le hq hk a h ((m * k : ℕ) : ℝ)
  simp only [Nat.cast_lt] at t
  refine t.trans (Real.exp_le_exp.2 (neg_le_neg ((le_div_iff₀ hk').2 ?_)))
  have l2 := Real.log_two_gt_d9
  have mk0 : (0 : ℝ) ≤ m * k := by positivity
  push_cast; nlinarith

/-- **A run rarely asks far more than the mean** (Lemma 4.4 of the source). The chance that a run asks more than `3 (μ + k log (e / ν))` questions is at most `ν`, where `μ` is the mean number of questions. -/
public theorem chance_over_le (hq : IsLaw q) (a : ℕ) (h : S → V) {ν : ℝ} (ν0 : 0 < ν) (ν1 : ν ≤ 1) {b : ℝ} (hb : 3 * (questions q a h + k * Real.log (Real.exp 1 / ν)) ≤ b) :
    expect q (fun f => expect q fun g => if b < ((∑ i, #(queried a f g h i) : ℕ) : ℝ) then (1 : ℝ) else 0) ≤ ν := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have b0 : 0 ≤ b := le_trans (by have := questions_nonneg hq a h; simpa using this) hb
    simp [expect_nil, not_lt.2 b0, ν0.le]
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  refine (tail_le hq hk a h b).trans ?_
  rw [← Real.exp_log ν0, Real.exp_le_exp, neg_le, le_div_iff₀ hk']
  rw [Real.log_div (Real.exp_ne_zero _) ν0.ne', Real.log_exp] at hb
  have l2 := Real.log_two_gt_d9
  have q0 := questions_nonneg hq a h
  have l0 : 0 ≤ -Real.log ν := neg_nonneg.2 (Real.log_nonpos ν0.le ν1)
  have kl := mul_nonneg hk'.le l0
  have := mul_le_mul_of_nonneg_right hb (show 0 ≤ Real.log 2 by linarith)
  nlinarith [mul_nonneg q0 (show 0 ≤ Real.log 2 - 0.69 by linarith), mul_nonneg kl (show 0 ≤ Real.log 2 - 0.69 by linarith), mul_nonneg hk'.le (show 0 ≤ Real.log 2 - 0.69 by linarith)]

/-- **One stage of the source, with its cap** (Lemma 4.5). Vertices that carry more than a share `α` of the sources are asked. A run that would ask more than `3 (μ + k log (e / α))` questions gives the answer `0` instead. The mean squared error is at most `7 α`. Without the cap it is at most `6 α` (`error_le`). -/
public theorem stage_error_le (hq : IsLaw q) {s : V → ℝ} (hs : ∀ v, |s v| ≤ 1) (h : S → V) {α : ℝ} (α0 : 0 < α) (α1 : α ≤ 1) {b : ℕ}
    (hb : 3 * (questions q ⌊α * Fintype.card S⌋₊ h + k * Real.log (Real.exp 1 / α)) ≤ b) :
    error q ⌊α * Fintype.card S⌋₊ s h ≤ 6 * α ∧
    expect q (fun f => expect q fun g => (average s (fun x => follow f (h x)) - if ∑ i, #(queried ⌊α * Fintype.card S⌋₊ f g h i) ≤ b then average s (mix ⌊α * Fintype.card S⌋₊ f g h) else 0) ^ 2) ≤ 7 * α := by
  set a := ⌊α * Fintype.card S⌋₊
  have e : error q a s h ≤ 6 * α := by
    refine (error_le hq a hs h).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact div_le_of_le_mul₀ (Nat.cast_nonneg _) α0.le (Nat.floor_le (by positivity))
  refine ⟨e, ?_⟩
  have c := chance_over_le hq a h α0 α1 hb
  simp only [Nat.cast_lt] at c
  refine le_trans ?_ ((add_le_add e c).trans (by linarith))
  rw [error, ← expect_add]
  refine expect_mono hq fun f => ?_
  rw [← expect_add]
  refine expect_mono hq fun g => ?_
  by_cases c : ∑ i, #(queried a f g h i) ≤ b
  · rw [if_pos c, if_neg (not_lt.2 c), add_zero]
  · rw [if_neg c, if_pos (not_le.1 c), sub_zero]
    have := (sq_le_one_iff_abs_le_one _).2 (abs_average_le hs fun x => follow f (h x))
    nlinarith [sq_nonneg (average s (fun x => follow f (h x)) - average s (mix a f g h))]

/-! ### An estimator that never asks too much -/

/-- The questions of a run that stops before the layer that would take it over `b` questions. -/
private def upTo (a : ℕ) : {k : ℕ} → ℕ → (Fin k → V → V) → (Fin k → V → V) → (S → V) → Fin k → Finset V
  | 0, _, _, _, _ => Fin.elim0
  | _ + 1, b, f, g, h => if #(heavy a h) ≤ b then Fin.cons (heavy a h) (upTo a (b - #(heavy a h)) (Fin.tail f) (Fin.tail g) (step a (f 0) (g 0) h)) else fun _ => ∅

private theorem card_upTo_le (a b : ℕ) (f g : Fin k → V → V) (h : S → V) : ∑ i, #(upTo a b f g h i) ≤ b := by
  induction k generalizing b h with
  | zero => simp
  | succ k ih =>
    simp only [upTo]
    split_ifs with c
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have := ih (b - #(heavy a h)) (Fin.tail f) (Fin.tail g) (step a (f 0) (g 0) h)
      omega
    · simp

private theorem total_succ (a : ℕ) (f g : Fin (k + 1) → V → V) (h : S → V) : total a f g h = #(heavy a h) + total a (Fin.tail f) (Fin.tail g) (step a (f 0) (g 0) h) := by
  simp only [total, queried, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; rfl

private theorem upTo_congr (a : ℕ) {b : ℕ} {f f' g : Fin k → V → V} {h : S → V} (e : ∀ i, ∀ v ∈ upTo a b f g h i, f' i v = f i v) :
    upTo a b f' g h = upTo a b f g h ∧ (total a f' g h ≤ b ↔ total a f g h ≤ b) ∧ (total a f g h ≤ b → mix a f' g h = mix a f g h) := by
  induction k generalizing b h with
  | zero => exact ⟨rfl, Iff.rfl, fun _ => rfl⟩
  | succ k ih =>
    by_cases c : #(heavy a h) ≤ b
    · simp only [upTo, c, if_true] at e ⊢
      have s : step a (f' 0) (g 0) h = step a (f 0) (g 0) h := by
        funext x
        simp only [step]
        split_ifs with c
        · exact e 0 _ (by simp [heavy, c])
        · rfl
      have := ih (f := Fin.tail f) (f' := Fin.tail f') (g := Fin.tail g) (h := step a (f 0) (g 0) h) (b := b - #(heavy a h)) fun i v hv => e i.succ v (by simpa using hv)
      rw [total_succ, total_succ, s, this.1]
      refine ⟨rfl, ?_, fun k => ?_⟩
      · have := this.2.1; omega
      · simp only [mix, s]; exact this.2.2 (by omega)
    · rw [total_succ, total_succ]
      simp only [upTo, c, if_false]
      exact ⟨trivial, by omega, fun k => by omega⟩

/-- The questions of a layer depend only on the answers in the layers before it. -/
private theorem upTo_layer (a : ℕ) {b : ℕ} {f f' g : Fin k → V → V} {h : S → V} {i : Fin k} (e : ∀ j < i, ∀ v ∈ upTo a b f g h j, f' j v = f j v) :
    upTo a b f' g h i = upTo a b f g h i := by
  induction k generalizing b h with
  | zero => exact i.elim0
  | succ k ih =>
    by_cases c : #(heavy a h) ≤ b
    · simp only [upTo, c, if_true] at e ⊢
      refine Fin.cases (fun _ => rfl) (fun i e => ?_) i e
      have s : step a (f' 0) (g 0) h = step a (f 0) (g 0) h := by
        funext x
        simp only [step]
        split_ifs with c
        · exact e 0 (Fin.succ_pos i) _ (by simp [heavy, c])
        · rfl
      simp only [Fin.cons_succ, s]
      exact ih fun j hj v hv => e j.succ (Fin.succ_lt_succ_iff.2 hj) v (by simpa using hv)
    · simp only [upTo, c, if_false]

private theorem exists_le_expect (hq : IsLaw q) (F : (Fin k → V → V) → ℝ) : ∃ g, F g ≤ expect q F := by
  have : Nonempty (Fin k → V → V) := ⟨fun _ => id⟩
  obtain ⟨g, hg⟩ := Finite.exists_min F
  exact ⟨g, by rw [← expect_const hq (F g)]; exact expect_mono hq hg⟩

private theorem sum_exp_le (M : ℕ) : ∑ m ∈ range M, Real.exp (-(0.193 * ((m + 1 : ℕ) : ℝ))) ≤ 5 := by
  set r := Real.exp (-0.193)
  have r0 : 0 < r := Real.exp_pos _
  have r1 : r ≤ 5 / 6 := by
    have : (6 / 5 : ℝ) ≤ Real.exp 0.193 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.193 by norm_num); norm_num at this ⊢; linarith
    rw [show r = (Real.exp 0.193)⁻¹ from Real.exp_neg _, show (5 / 6 : ℝ) = (6 / 5)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) this
  have e (m : ℕ) : Real.exp (-(0.193 * ((m + 1 : ℕ) : ℝ))) = r ^ (m + 1) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have : ∀ M : ℕ, ∑ m ∈ range M, (5 / 6 : ℝ) ^ (m + 1) = 5 - 5 * (5 / 6) ^ M := fun M => by
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ, ih]; ring
  refine (sum_le_sum fun m _ => (e m).le.trans (pow_le_pow_left₀ r0.le r1 _)).trans ?_
  rw [this]; linarith [pow_pos (show (0 : ℝ) < 5 / 6 by norm_num) M]

/-- **Never more than `m k` questions.** For each budget `m` there is an estimate that depends on the true maps only. It asks at most `m k` values of the maps in every run, and depends on nothing else: other maps with the same values there give the same
estimate and the same questions. The questions can be asked one layer after another: which vertices of a layer are asked depends only on the answers in the layers before it. The mean squared errors over all budgets add up to at most `17`. -/
public theorem exists_capped (hq : IsLaw q) {s : V → ℝ} (hs : ∀ v, |s v| ≤ 1) (h : S → V) :
    ∃ (estimate : ℕ → (Fin k → V → V) → ℝ) (asked : ℕ → (Fin k → V → V) → Fin k → Finset V),
      (∀ m f f', (∀ i, ∀ v ∈ asked m f i, f' i v = f i v) → estimate m f' = estimate m f ∧ asked m f' = asked m f) ∧
      (∀ m f f' i, (∀ j < i, ∀ v ∈ asked m f j, f' j v = f j v) → asked m f' i = asked m f i) ∧
      (∀ m f, ∑ i, #(asked m f i) ≤ m * k) ∧
      ∀ M, ∑ m ∈ range M, expect q (fun f => (average s (fun x => follow f (h x)) - estimate (m + 1) f) ^ 2) ≤ 17 := by
  classical
  obtain ⟨a, h1, h2⟩ := exists_small hq h (t := 1 / 2) (by norm_num)
  let est : ℕ → (Fin k → V → V) → (Fin k → V → V) → ℝ := fun m f g => if total (a m) f g h ≤ m * k then average s (mix (a m) f g h) else 0
  have err (m : ℕ) : expect q (fun f => expect q fun g => (average s (fun x => follow f (h x)) - est m f g) ^ 2) ≤ 6 * (a m / Fintype.card S) + Real.exp (-(0.193 * m)) := by
    refine le_trans ?_ (add_le_add (error_le hq (a m) hs h) (over_le hq (a m) h (h1 m)))
    rw [error, ← expect_add]
    refine expect_mono hq fun f => ?_
    rw [← expect_add]
    refine expect_mono hq fun g => ?_
    simp only [est]
    by_cases c : total (a m) f g h ≤ m * k
    · rw [if_pos c, if_neg (not_lt.2 c), add_zero]
    · rw [if_neg c, if_pos (not_le.1 c), sub_zero]
      have := (sq_le_one_iff_abs_le_one _).2 (abs_average_le hs fun x => follow f (h x))
      nlinarith [sq_nonneg (average s (fun x => follow f (h x)) - average s (mix (a m) f g h))]
  have swap (F : (Fin k → V → V) → (Fin k → V → V) → ℝ) : expect q (fun f => expect q fun g => F f g) = expect q fun g => expect q fun f => F f g := by
    simp only [expect, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun f _ => sum_congr rfl fun g _ => by ring
  choose g hg using fun m => exists_le_expect hq fun g => expect q fun f => (average s (fun x => follow f (h x)) - est m f g) ^ 2
  refine ⟨fun m f => est m f (g m), fun m f => upTo (a m) (m * k) f (g m) h, fun m f f' e => ?_, fun m f f' i e => upTo_layer (a m) e, fun m f => card_upTo_le _ _ _ _ _, fun M => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := upTo_congr (a m) e
    refine ⟨?_, e1⟩
    simp only [est]
    by_cases c : total (a m) f (g m) h ≤ m * k
    · rw [if_pos c, if_pos (e2.2 c), e3 c]
    · rw [if_neg c, if_neg fun k => c (e2.1 k)]
  · refine (sum_le_sum fun m _ => ((hg (m + 1)).trans (swap _).ge).trans (err (m + 1))).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← sum_div]
    have : (∑ m ∈ range M, (a (m + 1) : ℝ)) / Fintype.card S ≤ 2 := div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) (by linarith [h2 M])
    linarith [sum_exp_le M]

/-! ### One random map on a graph -/

/-- A graph of depth `k`. From the vertex `v` the next vertex is drawn with the chances `p v`. It has a higher level, and a point at level `k` or above stays where it is. -/
public structure IsGraph (k : ℕ) (level : V → ℕ) (p : V → V → ℝ) : Prop where
  nonneg : ∀ v u, 0 ≤ p v u
  sum_eq_one : ∀ v, ∑ u, p v u = 1
  up : ∀ v u, level v < k → p v u ≠ 0 → level v < level u
  stay : ∀ v, k ≤ level v → p v v = 1

/-- The mean of `F` over one random map, whose value at each vertex `v` is drawn by itself with the chances `p v`. -/
@[expose] public def mapMean (p : V → V → ℝ) (F : (V → V) → ℝ) : ℝ := ∑ f : V → V, (∏ v, p v (f v)) * F f

variable {level : V → ℕ} {p : V → V → ℝ}

/-- The map of each layer: it moves the points of that level, and the others wait. -/
private def spread (level : V → ℕ) (f : V → V) (i : Fin k) (v : V) : V := if level v = i then f v else v

private def spreadLaw (level : V → ℕ) (p : V → V → ℝ) (i : Fin k) (v u : V) : ℝ := if level v = i then p v u else if u = v then 1 else 0

private theorem IsGraph.law (h : IsGraph k level p) : IsLaw (spreadLaw (k := k) level p) := fun i v => by
  simp only [spreadLaw]
  split_ifs
  · exact ⟨h.nonneg v, h.sum_eq_one v⟩
  · exact ⟨fun u => by split_ifs <;> norm_num, by simp⟩

private theorem IsGraph.eq_of_ne (h : IsGraph k level p) {v u : V} (hv : k ≤ level v) (hu : p v u ≠ 0) : u = v := by
  by_contra ne
  have := add_le_sum (f := p v) (fun w _ => h.nonneg v w) (mem_univ v) (mem_univ u) (Ne.symm ne)
  rw [h.sum_eq_one, h.stay v hv] at this
  exact hu (le_antisymm (by linarith) (h.nonneg v u))

private theorem IsGraph.expect_spread (h : IsGraph k level p) (F : (Fin k → V → V) → ℝ) : expect (spreadLaw level p) F = mapMean p fun f => F (spread level f) := by
  have w {f : V → V} (hf : ∏ v, p v (f v) ≠ 0) : ∏ i : Fin k, ∏ v, spreadLaw level p i v (spread level f i v) = ∏ v, p v (f v) := by
    rw [prod_comm]
    refine prod_congr rfl fun v _ => ?_
    by_cases c : level v < k
    · rw [prod_eq_single ⟨level v, c⟩ (fun i _ ne => ?_) (by simp)]
      · simp [spreadLaw, spread]
      · have : level v ≠ i := fun e => ne (Fin.ext e.symm)
        simp [spreadLaw, spread, this]
    · have e := h.eq_of_ne (not_lt.1 c) (prod_ne_zero_iff.1 hf v (mem_univ v))
      rw [e, h.stay v (not_lt.1 c)]
      refine prod_eq_one fun i _ => ?_
      have : level v ≠ i := fun e => c (e ▸ i.2)
      simp [spreadLaw, spread, this]
  symm
  refine sum_bij_ne_zero (fun f _ _ => spread level f) (fun _ _ _ => mem_univ _) (fun f _ hf g _ hg e => ?_) (fun φ _ hφ => ?_) fun f _ hf => ?_
  · funext v
    by_cases c : level v < k
    · simpa [spread] using congrFun (congrFun e ⟨level v, c⟩) v
    · rw [h.eq_of_ne (not_lt.1 c) (prod_ne_zero_iff.1 (left_ne_zero_of_mul hf) v (mem_univ v)), h.eq_of_ne (not_lt.1 c) (prod_ne_zero_iff.1 (left_ne_zero_of_mul hg) v (mem_univ v))]
  · have nz (i : Fin k) (v : V) : spreadLaw level p i v (φ i v) ≠ 0 := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul hφ) i (mem_univ i)) v (mem_univ v)
    let f : V → V := fun v => if c : level v < k then φ ⟨level v, c⟩ v else v
    have e : spread level f = φ := by
      funext i v
      by_cases c : level v = i
      · have : level v < k := c ▸ i.2
        simp only [spread, c, if_true, f, i.2, dif_pos]
      · have := nz i v
        simp only [spreadLaw, c, if_false, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at this
        simp [spread, c, this]
    have f0 : ∏ v, p v (f v) ≠ 0 := prod_ne_zero_iff.2 fun v _ => by
      by_cases c : level v < k
      · have := nz ⟨level v, c⟩ v
        simpa [spreadLaw, f, c] using this
      · simp [f, c, h.stay v (not_lt.1 c)]
    exact ⟨f, mem_univ _, mul_ne_zero f0 (by simpa only [e] using right_ne_zero_of_mul hφ), e⟩
  · rw [w (left_ne_zero_of_mul hf)]

private theorem level_iterate {f : V → V} (up : ∀ v, level v < k → level v < level (f v)) (stay : ∀ v, k ≤ level v → f v = v) (n : ℕ) (v : V) : min k (level v + n) ≤ level (f^[n] v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases c : level (f^[n] v) < k
    · have := up _ c; omega
    · rw [stay _ (not_lt.1 c)]; omega

private theorem follow_spread {f : V → V} (up : ∀ v, level v < k → level v < level (f v)) (stay : ∀ v, k ≤ level v → f v = v) {n j : ℕ} (e : j + n = k) {v : V} (hv : j ≤ level v) :
    follow (fun (i : Fin n) u => if level u = j + i then f u else u) v = f^[n] v := by
  induction n generalizing j v with
  | zero => rfl
  | succ n ih =>
    have t : Fin.tail (fun (i : Fin (n + 1)) u => if level u = j + i then f u else u) = fun (i : Fin n) u => if level u = (j + 1) + i then f u else u := by
      funext i u; simp only [Fin.tail, Fin.val_succ, add_assoc, add_comm 1]
    simp only [follow, t, Fin.val_zero, add_zero]
    by_cases c : level v = j
    · rw [if_pos c, ih (by omega) (by have := up v (by omega); omega), Function.iterate_succ_apply]
    · rw [if_neg c, ih (by omega) (by omega), Function.iterate_succ_apply', stay]
      have := level_iterate up stay n v; omega

/-- **One random map on a graph.** Points walk through a graph of depth `k` by one random map `f`, whose values are drawn by themselves with known chances. The mean value of the end points `f^[k] x` of all sources is estimated.
For each budget `m` there is an estimate that asks for the values of `f` at the vertices `asked m f` only: another map with the same values there gives the same estimate and the same questions. It is a procedure that asks and then goes on:
which vertices of a level are asked depends only on the answers at lower levels. It asks at most `m k` questions in every run, as many as `m` walks do, and the mean squared errors over all budgets add up to at most `17`, for any graph. -/
public theorem exists_graph_estimates (hp : IsGraph k level p) {s : V → ℝ} (hs : ∀ v, |s v| ≤ 1) (h : S → V) :
    ∃ (estimate : ℕ → (V → V) → ℝ) (asked : ℕ → (V → V) → Finset V),
      (∀ m f f', (∀ v ∈ asked m f, f' v = f v) → estimate m f' = estimate m f ∧ asked m f' = asked m f) ∧
      (∀ m f f' (i : ℕ), (∀ v ∈ asked m f, level v < i → f' v = f v) → ∀ v, level v = i → (v ∈ asked m f' ↔ v ∈ asked m f)) ∧
      (∀ m f, #(asked m f) ≤ m * k) ∧
      ∀ M, ∑ m ∈ range M, mapMean p (fun f => (average s (fun x => f^[k] (h x)) - estimate (m + 1) f) ^ 2) ≤ 17 := by
  classical
  obtain ⟨est, asked, h1, h1', h2, h3⟩ := exists_capped hp.law hs h
  refine ⟨fun m f => est m (spread level f), fun m f => univ.filter fun v => ∃ i : Fin k, level v = i ∧ v ∈ asked m (spread level f) i, fun m f f' e => ?_, fun m f f' i e v hv => ?_, fun m f => ?_, fun M => ?_⟩
  · have := h1 m (spread level f) (spread level f') fun i v hv => by
      simp only [spread]
      split_ifs with c
      · exact e v (mem_filter.2 ⟨mem_univ _, i, c, hv⟩)
      · rfl
    simp only [this.1, this.2, and_self]
  · simp only [mem_filter, mem_univ, true_and]
    refine exists_congr fun j => and_congr_right fun hj => ?_
    rw [h1' m (spread level f) (spread level f') j fun l hl u hu => ?_]
    simp only [spread]
    split_ifs with c
    · exact e u (mem_filter.2 ⟨mem_univ _, l, c, hu⟩) (by have := Fin.lt_def.1 hl; omega)
    · rfl
  · refine le_trans (le_trans (card_le_card fun v hv => ?_) card_biUnion_le) (h2 m (spread level f))
    obtain ⟨-, i, -, hi⟩ := mem_filter.1 hv
    exact mem_biUnion.2 ⟨i, mem_univ _, hi⟩
  · refine le_trans (le_of_eq (sum_congr rfl fun m _ => ?_)) (h3 M)
    rw [hp.expect_spread]
    refine sum_congr rfl fun f _ => ?_
    by_cases f0 : ∏ v, p v (f v) = 0
    · rw [f0, zero_mul, zero_mul]
    have pf (v : V) : p v (f v) ≠ 0 := prod_ne_zero_iff.1 f0 v (mem_univ v)
    have e (x : S) : follow (spread (k := k) level f) (h x) = f^[k] (h x) := by
      have := follow_spread (k := k) (fun v c => hp.up v _ c (pf v)) (fun v c => hp.eq_of_ne c (pf v)) (zero_add k) (Nat.zero_le (level (h x)))
      simp only [zero_add] at this
      exact this
    simp only [e]

end AISafetyAtlas.Learning.HeavyQueries

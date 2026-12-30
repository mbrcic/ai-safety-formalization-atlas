module

public import AISafetyAtlas.Control.GoodRegulator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An agent that is nearly as good nearly has a model

`memory_as_good_iff` says that an agent which keeps only a memory `m x` of what it saw is as good as one that keeps all of `x`, in every simple
task, exactly if the memory tells the chances of the states. Real agents are only nearly as good. Here is the version with numbers.

The tasks are yes-or-no tasks about an event `E`: treat the state as in `E`, and fail with the chance `u` if it is not, or treat it as
outside `E`, and fail with the chance `v` if it is in `E`. The model error of the memory for `E` is the mean square of the difference between
the chance of `E` given the signal and given the memory (`modelError`).

* `modelError_le_of_loss` -- **nearly as good, so nearly a model.** If the memory costs at most `ε` more failures in each yes-or-no task about `E`,
  its model error for `E` is at most `3 / 2 * ε`. The numbers of signals, memories and states do not matter.
* `modelError_le_of_entropy` -- the same if the agent keeps the entropy of the outcome low, as in the theorem of Conant and Ashby. The
  bound is `6 / log 3 * ε`, with `ε` in nats.
* `average_loss` -- **an exact measure.** Draw the task evenly, `u = b` and `v = 1 - b`. What the memory costs on average is half of its
  model error. So it is not needed that the agent is good in every task.
* `exists_law_le` -- **nearly a model, so nearly as good**, in every task with any actions and outcomes.
* `good_at_all` -- the two together: an agent whose memory is nearly as good in yes-or-no tasks about single states can be nearly as good
  in every task.

## Scope

* All sets are finite, and there is one decision after one signal. The task is not known when the memory is made.
* The costs compare the best use of the memory with the best use of the signal. An agent that uses its memory badly loses more than its
  model error shows, never less.
* The model is what one can compute from the memory. Nothing says that the agent stores it in a form that can be read.
* `good_at_all` has a square root and the number of states in it, so `ε` must be small. No claim is made that this bound is the best one.

## Provenance

J. Wentworth asks when a memory must hold a model (*Fixing the good regulator theorem*, 2021). That a squared error is an average over
yes-or-no decisions is known for forecasts: M. Schervish, *A general method for comparing probability assessors* (1989), known here from
later papers. L. Hu and Y. Wu, *Calibration error for decision making* (FOCS 2024), bound the loss over all bounded tasks from below by the
squared calibration error and from above by twice its root. J. Richens and others, *General agents contain world models* (ICML 2025), recover the
transitions of an environment from an agent with a regret bound, and K. Yamin and others, *What must generalist agents remember?*
(preprint, 2026), show that memories must differ where two domains need different actions. The proofs here are elementary, and no novelty is
claimed.
-/

namespace AISafetyAtlas.Control.GoodRegulator

open Finset MeasureTheory

variable {X S R Z M : Type*} [Fintype X] [Fintype S] [Fintype R] [Fintype Z]

/-- The chance of the signal `x`. -/
@[expose] public def mass (w : X → S → ℝ) (x : X) : ℝ := ∑ s, w x s

/-- The chance of the signal `x` together with the event `E`. -/
@[expose] public def on (w : X → S → ℝ) (E : Finset S) (x : X) : ℝ := ∑ s ∈ E, w x s

/-- The chances of states and memories: what is left of the signal is `m x`. -/
@[expose] public def forget [DecidableEq M] (w : X → S → ℝ) (m : X → M) (μ : M) (s : S) : ℝ := ∑ x with m x = μ, w x s

/-- The chance of `E` given the signal. -/
@[expose] public noncomputable def post (w : X → S → ℝ) (E : Finset S) (x : X) : ℝ := on w E x / mass w x

/-- **The model error** of a memory for the event `E`: the mean square of the difference between the chance of `E` given the signal and
given the memory. -/
@[expose] public noncomputable def modelError [DecidableEq M] (w : X → S → ℝ) (m : X → M) (E : Finset S) : ℝ :=
  ∑ x, mass w x * (post w E x - post (forget w m) E (m x)) ^ 2

/-- **A yes-or-no task.** The action `0` treats the state as in `E`, and fails with the chance `u` if it is not. The action `1` treats it as
outside `E`, and fails with the chance `v` if it is in `E`. The outcome `1` is a failure. -/
@[expose] public def trial [DecidableEq S] (E : Finset S) (u v : ℝ) (r : Fin 2) (s : S) : Fin 2 → ℝ :=
  let f := if r = 0 then (if s ∈ E then 0 else u) else if s ∈ E then v else 0
  ![1 - f, f]

/-- The least chance of a failure in a yes-or-no task. -/
@[expose] public noncomputable def leastFail (w : X → S → ℝ) (E : Finset S) (u v : ℝ) : ℝ :=
  ∑ x, min (u * (mass w x - on w E x)) (v * on w E x)

variable {w : X → S → ℝ} {E : Finset S} {u v : ℝ}

omit [Fintype X] [Fintype S] in
public theorem on_nonneg (hw : ∀ x s, 0 ≤ w x s) (x : X) : 0 ≤ on w E x := sum_nonneg fun s _ => hw x s

omit [Fintype X] in
public theorem on_le_mass (hw : ∀ x s, 0 ≤ w x s) (x : X) : on w E x ≤ mass w x :=
  sum_le_sum_of_subset_of_nonneg (subset_univ E) fun s _ _ => hw x s

omit [Fintype S] in
public theorem effects_trial [DecidableEq S] (h0 : 0 ≤ u) (h1 : u ≤ 1) (h2 : 0 ≤ v) (h3 : v ≤ 1) : Effects (trial E u v) := by
  intro r s
  have f : 0 ≤ (if r = 0 then (if s ∈ E then 0 else u) else if s ∈ E then v else 0) ∧
      (if r = 0 then (if s ∈ E then 0 else u) else if s ∈ E then v else 0) ≤ 1 := by
    split_ifs <;> constructor <;> linarith
  refine ⟨fun i => ?_, by simp [trial, Fin.sum_univ_two]⟩
  fin_cases i
  · simpa [trial] using f.2
  · simpa [trial] using f.1

/-- The chance of a failure. -/
public theorem law_trial [DecidableEq S] (π : X → Fin 2 → ℝ) :
    law w (trial E u v) π 1 = ∑ x, (π x 0 * (u * (mass w x - on w E x)) + π x 1 * (v * on w E x)) := by
  refine sum_congr rfl fun x _ => ?_
  have a : ∑ s, w x s * trial E u v 1 s 1 = v * on w E x := by
    simp [trial, on, mul_sum, sum_ite_mem, mul_comm]
  have b : ∑ s, w x s * trial E u v 0 s 1 = u * (mass w x - on w E x) := by
    have : ∀ s, w x s * trial E u v 0 s 1 = u * w x s - if s ∈ E then u * w x s else 0 := fun s => by
      by_cases h : s ∈ E <;> simp [trial, h, mul_comm]
    rw [sum_congr rfl fun s _ => this s, sum_sub_distrib, sum_ite_mem, univ_inter, ← mul_sum, ← mul_sum, mass, on]; ring
  rw [Fin.sum_univ_two, a, b]

/-- `leastFail` is the least chance of a failure, over all regulators. -/
public theorem isLeast_leastFail [DecidableEq S] (w : X → S → ℝ) (E : Finset S) (u v : ℝ) :
    IsLeast ((fun π => law w (trial E u v) π 1) '' Policies X (Fin 2)) (leastFail w E u v) := by
  constructor
  · refine ⟨act fun x => if u * (mass w x - on w E x) ≤ v * on w E x then 0 else 1, act_mem _, ?_⟩
    simp only [law_trial]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : u * (mass w x - on w E x) ≤ v * on w E x
    · simp [act, h]
    · simp [act, h, (not_le.1 h).le]
  · rintro _ ⟨π, hπ, rfl⟩
    simp only [law_trial]
    refine sum_le_sum fun x _ => ?_
    have h := (hπ x).2
    rw [Fin.sum_univ_two] at h
    have h0 := (hπ x).1 0; have h1 := (hπ x).1 1
    calc min (u * (mass w x - on w E x)) (v * on w E x)
        = π x 0 * min (u * (mass w x - on w E x)) (v * on w E x) + π x 1 * min (u * (mass w x - on w E x)) (v * on w E x) := by
          rw [← add_mul, h, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) h0) (mul_le_mul_of_nonneg_left (min_le_right _ _) h1)

/-! ## Forgetting -/

section Forget

variable [Fintype M] [DecidableEq M] {m : X → M}

omit [Fintype Z] in
/-- A regulator that keeps the memory is one that sees the memory. -/
public theorem law_forget (W : R → S → Z → ℝ) (σ : M → R → ℝ) : law (forget w m) W σ = law w W (σ ∘ m) := by
  funext z
  simp only [law, forget]
  rw [← sum_fiberwise (s := univ) (g := m)]
  refine sum_congr rfl fun μ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp only [sum_mul]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun x hx => by rw [Function.comp_apply, (mem_filter.1 hx).2]

public theorem joint_forget (hw : Joint w) : Joint (forget w m) := by
  refine ⟨fun μ s => sum_nonneg fun x _ => hw.1 x s, ?_⟩
  simp only [forget]
  rw [← hw.2, ← sum_fiberwise (s := univ) (g := m)]
  exact sum_congr rfl fun μ _ => sum_comm

omit [Fintype M] in
private theorem mass_forget (μ : M) : mass (forget w m) μ = ∑ x with m x = μ, mass w x := sum_comm

omit [Fintype S] [Fintype M] in
private theorem on_forget (μ : M) : on (forget w m) E μ = ∑ x with m x = μ, on w E x := sum_comm

/-- What the event leaves open: twice the average of `leastFail` over the tasks with `u + v = 1`. -/
private noncomputable def unsure (w : X → S → ℝ) (E : Finset S) : ℝ := ∑ x, on w E x * (mass w x - on w E x) / mass w x

omit [Fintype X] in
private theorem on_eq (hw : ∀ x s, 0 ≤ w x s) (x : X) : on w E x = mass w x * post w E x := by
  unfold post
  by_cases h : mass w x = 0
  · rw [h, zero_mul]; exact le_antisymm (h ▸ on_le_mass hw x) (on_nonneg hw x)
  · field_simp

omit [Fintype X] in
private theorem unsure_eq (hw : ∀ x s, 0 ≤ w x s) (x : X) :
    on w E x * (mass w x - on w E x) / mass w x = on w E x - mass w x * post w E x ^ 2 := by
  by_cases h : mass w x = 0
  · rw [on_eq hw, h]; simp
  · unfold post; field_simp

/-- The variance splits. -/
private theorem modelError_eq (hw : ∀ x s, 0 ≤ w x s) (m : X → M) (E : Finset S) : modelError w m E = unsure (forget w m) E - unsure w E := by
  have hv : ∀ μ s, 0 ≤ forget w m μ s := fun μ s => sum_nonneg fun x _ => hw x s
  have a : ∑ μ, on (forget w m) E μ = ∑ x, on w E x := by
    simp only [on_forget]; exact sum_fiberwise (s := univ) (g := m) _
  have b : ∑ μ, mass (forget w m) μ * post (forget w m) E μ ^ 2 = ∑ x, mass w x * post (forget w m) E (m x) ^ 2 := by
    rw [← sum_fiberwise (s := univ) (g := m)]
    refine sum_congr rfl fun μ _ => ?_
    rw [mass_forget, sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
  have c : ∑ μ, mass (forget w m) μ * post (forget w m) E μ ^ 2 = ∑ x, mass w x * post w E x * post (forget w m) E (m x) := by
    rw [← sum_fiberwise (s := univ) (g := m)]
    refine sum_congr rfl fun μ _ => ?_
    rw [sq, ← mul_assoc, ← on_eq hv, on_forget, sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2, ← on_eq hw]
  have f : modelError w m E = ∑ x, mass w x * post w E x ^ 2 - 2 * ∑ x, mass w x * post w E x * post (forget w m) E (m x) +
      ∑ x, mass w x * post (forget w m) E (m x) ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  simp only [unsure]
  rw [sum_congr rfl fun μ _ => unsure_eq hv μ, sum_congr rfl fun x _ => unsure_eq hw x, sum_sub_distrib, sum_sub_distrib, f, a, ← c, ← b]
  ring

end Forget

/-! ## Averages over yes-or-no tasks -/

private theorem integral_min {p q : ℝ} (hq : 0 ≤ q) (hp : q ≤ p) :
    ∫ b in (0 : ℝ)..1, min (b * (p - q)) ((1 - b) * q) = q * (p - q) / p / 2 := by
  rcases hq.eq_or_lt with h | h
  · subst h
    have : Set.EqOn (fun b : ℝ => min (b * (p - 0)) ((1 - b) * 0)) (fun _ => 0) (Set.uIcc 0 1) := fun b hb => by
      rw [Set.uIcc_of_le zero_le_one] at hb
      simp [mul_nonneg hb.1 hp]
    rw [intervalIntegral.integral_congr this]; simp
  have p0 : 0 < p := h.trans_le hp
  have a0 : 0 ≤ q / p := by positivity
  have a1 : q / p ≤ 1 := (div_le_one p0).2 hp
  have c : Continuous fun b : ℝ => min (b * (p - q)) ((1 - b) * q) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 (q / p)) (c.intervalIntegrable (q / p) 1)]
  have l : Set.EqOn (fun b : ℝ => min (b * (p - q)) ((1 - b) * q)) (fun b => b * (p - q)) (Set.uIcc 0 (q / p)) := fun b hb => by
    rw [Set.uIcc_of_le a0] at hb
    have := (le_div_iff₀ p0).1 hb.2
    exact min_eq_left (by linarith)
  have r : Set.EqOn (fun b : ℝ => min (b * (p - q)) ((1 - b) * q)) (fun b => q - b * q) (Set.uIcc (q / p) 1) := fun b hb => by
    rw [Set.uIcc_of_le a1] at hb
    have := (div_le_iff₀ p0).1 hb.1
    exact (min_eq_right (by linarith)).trans (by ring)
  rw [intervalIntegral.integral_congr l, intervalIntegral.integral_congr r,
    intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_mul_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

private theorem continuous_leastFail : Continuous fun b : ℝ => leastFail w E b (1 - b) := by unfold leastFail; fun_prop

private theorem integral_leastFail (hw : ∀ x s, 0 ≤ w x s) : ∫ b in (0 : ℝ)..1, leastFail w E b (1 - b) = unsure w E / 2 := by
  unfold leastFail unsure
  rw [intervalIntegral.integral_finsetSum fun x _ => Continuous.intervalIntegrable (by fun_prop) _ _, sum_div]
  exact sum_congr rfl fun x _ => integral_min (on_nonneg hw x) (on_le_mass hw x)

variable [Fintype M] [DecidableEq M] {m : X → M} {ε : ℝ}

/-- **The model error is an average loss.** In the task with failure chances `b` for a false alarm and `1 - b` for a miss, compare the best
regulator that keeps the memory with the best one that keeps the signal. For `b` drawn evenly from `0` to `1`, the average difference is
half of the model error. -/
public theorem average_loss (hw : ∀ x s, 0 ≤ w x s) (m : X → M) (E : Finset S) :
    ∫ b in (0 : ℝ)..1, (leastFail (forget w m) E b (1 - b) - leastFail w E b (1 - b)) = modelError w m E / 2 := by
  rw [intervalIntegral.integral_sub (continuous_leastFail.intervalIntegrable _ _) (continuous_leastFail.intervalIntegrable _ _),
    integral_leastFail hw, integral_leastFail (w := forget w m) fun μ s => sum_nonneg fun x _ => hw x s, modelError_eq hw]
  ring

private theorem leastFail_smul (c b : ℝ) (hc : 0 ≤ c) : leastFail w E (c * b) (c * (1 - b)) = c * leastFail w E b (1 - b) := by
  unfold leastFail
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by rw [mul_assoc, mul_assoc, mul_min_of_nonneg _ _ hc]

private theorem integral_max : ∫ b in (0 : ℝ)..1, max b (1 - b) = 3 / 4 := by
  have c : Continuous fun b : ℝ => max b (1 - b) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 (1 / 2)) (c.intervalIntegrable (1 / 2) 1)]
  have l : Set.EqOn (fun b : ℝ => max b (1 - b)) (fun b => 1 - b) (Set.uIcc 0 (1 / 2)) := fun b hb => by
    rw [Set.uIcc_of_le (by norm_num)] at hb
    exact max_eq_right (by linarith [hb.2])
  have r : Set.EqOn (fun b : ℝ => max b (1 - b)) (fun b => b) (Set.uIcc (1 / 2) 1) := fun b hb => by
    rw [Set.uIcc_of_le (by norm_num)] at hb
    exact max_eq_left (by linarith [hb.1])
  rw [intervalIntegral.integral_congr l, intervalIntegral.integral_congr r, intervalIntegral.integral_sub (by simp) (by simp)]
  simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- If the loss is at most `K * max b (1 - b)` for each `b`, the model error is at most `3 / 2 * K`. -/
private theorem modelError_le_of_forall (hw : ∀ x s, 0 ≤ w x s) {K : ℝ}
    (h : ∀ b ∈ Set.Icc (0 : ℝ) 1, leastFail (forget w m) E b (1 - b) - leastFail w E b (1 - b) ≤ K * max b (1 - b)) :
    modelError w m E ≤ 3 / 2 * K := by
  have a := average_loss hw m E
  have b := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one' ℝ) ((continuous_leastFail.sub continuous_leastFail).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) h
  rw [intervalIntegral.integral_const_mul, integral_max] at b
  simp only [Pi.sub_apply] at b
  linarith

/-- The scale that makes the worse of the two failure chances `t`. -/
private theorem scale {b t : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    0 < max b (1 - b) ∧ 0 ≤ t / max b (1 - b) * b ∧ t / max b (1 - b) * b ≤ t ∧ 0 ≤ t / max b (1 - b) * (1 - b) ∧
      t / max b (1 - b) * (1 - b) ≤ t := by
  have h : 0 < max b (1 - b) := by
    rcases le_total b (1 / 2) with h | h
    · exact lt_max_of_lt_right (by linarith)
    · exact lt_max_of_lt_left (by linarith)
  have n := div_nonneg ht h.le
  refine ⟨h, mul_nonneg n hb.1, ?_, mul_nonneg n (by linarith [hb.2]), ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ h]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) ht
  · rw [div_mul_eq_mul_div, div_le_iff₀ h]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) ht

/-- **Nearly as good, so nearly a model.** In every yes-or-no task about `E`, some regulator that keeps only `m x` fails at most `ε` more
often than any regulator that keeps the whole signal. Then the model error of the memory for `E` is at most `3 / 2 * ε`. -/
public theorem modelError_le_of_loss [DecidableEq S] (hw : Joint w)
    (good : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ π ∈ Policies X (Fin 2), ∃ σ ∈ Policies M (Fin 2),
      law w (trial E u v) (σ ∘ m) 1 ≤ law w (trial E u v) π 1 + ε) : modelError w m E ≤ 3 / 2 * ε := by
  refine modelError_le_of_forall hw.1 fun b hb => ?_
  obtain ⟨h, a0, a1, b0, b1⟩ := scale hb zero_le_one
  obtain ⟨π, hπ, e⟩ := (isLeast_leastFail w E (1 / max b (1 - b) * b) (1 / max b (1 - b) * (1 - b))).1
  obtain ⟨σ, hσ, l⟩ := good _ ⟨a0, a1⟩ _ ⟨b0, b1⟩ π hπ
  have f := (isLeast_leastFail (forget w m) E (1 / max b (1 - b) * b) (1 / max b (1 - b) * (1 - b))).2 ⟨σ, hσ, rfl⟩
  simp only [law_forget] at f e
  rw [e] at l
  have := f.trans l
  rw [leastFail_smul _ _ (by positivity), leastFail_smul _ _ (by positivity)] at this
  have k : 1 / max b (1 - b) * (leastFail (forget w m) E b (1 - b) - leastFail w E b (1 - b)) ≤ ε := by linarith
  rwa [one_div, inv_mul_le_iff₀ h, mul_comm] at k

/-! ## The same for entropy -/

private theorem entropy_two (p : Fin 2 → ℝ) (hp : p ∈ stdSimplex ℝ (Fin 2)) :
    entropy p = Real.negMulLog (1 - p 1) + Real.negMulLog (p 1) := by
  have := hp.2
  rw [Fin.sum_univ_two] at this
  rw [entropy, Fin.sum_univ_two, show p 0 = 1 - p 1 by linarith]

/-- Below a quarter, entropy rises by at least `log 3` for each unit. -/
private theorem entropy_rise {p q : ℝ} (h0 : 0 ≤ p) (h : p ≤ q) (h1 : q ≤ 1 / 4) :
    Real.log 3 * (q - p) ≤
      (Real.negMulLog (1 - q) + Real.negMulLog q) - (Real.negMulLog (1 - p) + Real.negMulLog p) := by
  rcases (h0.trans h).eq_or_lt with e | q0
  · have : p = 0 := le_antisymm (h.trans e.ge) h0
    subst this; subst e; simp
  -- Gibbs' inequality in one coordinate
  have g {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : Real.negMulLog a ≤ -a * Real.log b + b - a := by
    rcases ha.eq_or_lt with e | a0
    · subst e; simpa using hb.le
    have := Real.log_le_sub_one_of_pos (div_pos hb a0)
    rw [Real.log_div hb.ne' a0.ne'] at this
    have := mul_le_mul_of_nonneg_left this ha
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ a0.ne'] at this
    simp only [Real.negMulLog]; linarith
  have a := g h0 q0
  have b := g (a := 1 - p) (b := 1 - q) (by linarith) (by linarith)
  have l : Real.log 3 ≤ Real.log (1 - q) - Real.log q := by
    rw [← Real.log_div (by linarith) q0.ne']
    exact Real.log_le_log (by norm_num) ((le_div_iff₀ q0).2 (by linarith))
  have := mul_le_mul_of_nonneg_right l (sub_nonneg.2 h)
  simp only [Real.negMulLog] at a b ⊢
  linarith

/-- **The same for entropy.** In every yes-or-no task about `E` some regulator that keeps only `m x` has an entropy of the outcome that is at
most `ε` nats above that of any regulator that keeps the whole signal. Then the model error for `E` is at most `6 / log 3 * ε`. -/
public theorem modelError_le_of_entropy [DecidableEq S] (hw : Joint w)
    (good : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ π ∈ Policies X (Fin 2), ∃ σ ∈ Policies M (Fin 2),
      entropy (law w (trial E u v) (σ ∘ m)) ≤ entropy (law w (trial E u v) π) + ε) : modelError w m E ≤ 6 / Real.log 3 * ε := by
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have := modelError_le_of_forall (m := m) (E := E) (K := 4 / Real.log 3 * ε) hw.1 fun b hb => ?_
  · calc _ ≤ _ := this
      _ = _ := by ring
  obtain ⟨h, a0, a1, b0, b1⟩ := scale (t := 1 / 4) hb (by norm_num)
  set u := 1 / 4 / max b (1 - b) * b
  set v := 1 / 4 / max b (1 - b) * (1 - b)
  have hW : Effects (trial E u v) := effects_trial a0 (by linarith) b0 (by linarith)
  obtain ⟨π, hπ, e⟩ := (isLeast_leastFail w E u v).1
  obtain ⟨σ, hσ, l⟩ := good u ⟨a0, by linarith⟩ v ⟨b0, by linarith⟩ π hπ
  have f := (isLeast_leastFail (forget w m) E u v).2 ⟨σ, hσ, rfl⟩
  have hτ : σ ∘ m ∈ Policies X (Fin 2) := fun x => hσ (m x)
  have g := (isLeast_leastFail w E u v).2 ⟨σ ∘ m, hτ, rfl⟩
  simp only [law_forget] at f e g
  have low := (law_mem hw hW hπ).1 1
  have high : law w (trial E u v) (σ ∘ m) 1 ≤ 1 / 4 := by
    rw [law_trial]
    calc _ ≤ ∑ x, 1 / 4 * mass w x := by
          refine sum_le_sum fun x _ => ?_
          have s := (hτ x).2
          rw [Fin.sum_univ_two] at s
          have o0 := on_nonneg (E := E) hw.1 x; have o1 := on_le_mass (E := E) hw.1 x
          have k0 : u * (mass w x - on w E x) ≤ 1 / 4 * mass w x :=
            (mul_le_mul_of_nonneg_right a1 (by linarith)).trans (by linarith)
          have k1 : v * on w E x ≤ 1 / 4 * mass w x := (mul_le_mul_of_nonneg_right b1 o0).trans (by linarith)
          calc _ ≤ (σ ∘ m) x 0 * (1 / 4 * mass w x) + (σ ∘ m) x 1 * (1 / 4 * mass w x) :=
                add_le_add (mul_le_mul_of_nonneg_left k0 ((hτ x).1 0)) (mul_le_mul_of_nonneg_left k1 ((hτ x).1 1))
            _ = _ := by rw [← add_mul, s, one_mul]
      _ = 1 / 4 := by rw [← mul_sum]; simp only [mass, hw.2, mul_one]
  rw [entropy_two _ (law_mem hw hW hτ), entropy_two _ (law_mem hw hW hπ), e] at l
  have r := entropy_rise (e ▸ low) g high
  have s : Real.log 3 * (leastFail (forget w m) E u v - leastFail w E u v) ≤ ε :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right f _) l3.le).trans (r.trans (by linarith))
  rw [leastFail_smul _ _ (by positivity), leastFail_smul _ _ (by positivity)] at s
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ l3]
  have t := mul_le_mul_of_nonneg_right s (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) h.le)
  calc _ = Real.log 3 * (1 / 4 / max b (1 - b) * leastFail (forget w m) E b (1 - b) -
        1 / 4 / max b (1 - b) * leastFail w E b (1 - b)) * (4 * max b (1 - b)) := by field_simp
    _ ≤ _ := t
    _ = _ := by ring

/-! ## Nearly a model, so nearly as good -/

/-- **A memory that is nearly a model is nearly as good in every task.** For each task and each regulator that keeps the signal, some
regulator that keeps only the memory has each outcome at most `1 / 2 * ∑ s, √(modelError w m {s})` more often. -/
public theorem exists_law_le [DecidableEq S] [Nonempty R] (hw : Joint w) (m : X → M) {W : R → S → Z → ℝ} (hW : Effects W) {π : X → R → ℝ}
    (hπ : π ∈ Policies X R) : ∃ σ ∈ Policies M R, ∀ z, law w W (σ ∘ m) z ≤ law w W π z + 1 / 2 * ∑ s, √(modelError w m {s}) := by
  classical
  have hv := joint_forget (m := m) hw
  -- the chances that one would infer from the memory
  let q : X → S → ℝ := fun x s => mass w x * post (forget w m) {s} (m x)
  have P0 : ∀ x, 0 ≤ mass w x := fun x => sum_nonneg fun s _ => hw.1 x s
  have q0 : ∀ x s, 0 ≤ q x s := fun x s =>
    mul_nonneg (P0 x) (div_nonneg (on_nonneg hv.1 _) (sum_nonneg fun s _ => hv.1 _ s))
  have single (w' : M → S → ℝ) (μ : M) (s : S) : on w' {s} μ = w' μ s := by simp [on]
  have total (x : X) : ∑ s, q x s = mass w x := by
    by_cases h : mass w x = 0
    · simp [q, h]
    have c : mass (forget w m) (m x) ≠ 0 := by
      rw [mass_forget]
      exact (lt_of_lt_of_le ((P0 x).lt_of_ne' h) (single_le_sum (f := mass w) (fun y _ => P0 y) (by simp))).ne'
    simp only [q, post, single, ← mul_sum, ← sum_div]
    rw [show ∑ s, forget w m (m x) s = mass (forget w m) (m x) from rfl, div_self c, mul_one]
  have hq : HoldsModel q m := ⟨fun μ s => post (forget w m) {s} μ, fun x s => by rw [total]⟩
  obtain ⟨σ, hσ, e⟩ := exists_law_eq_of_model q0 hq W hπ
  have same : forget q m = forget w m := by
    funext μ s
    have : forget q m μ s = mass (forget w m) μ * post (forget w m) {s} μ := by
      rw [mass_forget, sum_mul]
      exact sum_congr rfl fun x hx => by simp only [q, (mem_filter.1 hx).2]
    rw [this, ← on_eq hv.1, single]
  refine ⟨σ, hσ, fun z => ?_⟩
  have e' : law w W (σ ∘ m) = law q W π := by rw [← e, ← law_forget, ← law_forget, same]
  rw [e']
  -- the two joint laws differ by at most the sum of absolute differences, half of it upwards
  have up : law q W π z - law w W π z ≤ ∑ x, ∑ s, 1 / 2 * |w x s - q x s| := by
    simp only [law]
    rw [← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    have half (r : R) : ∑ s, q x s * W r s z - ∑ s, w x s * W r s z ≤ ∑ s, 1 / 2 * |w x s - q x s| := by
      have z0 : ∑ s, (q x s - w x s) * (1 / 2) = 0 := by rw [← sum_mul, sum_sub_distrib, total]; simp [mass]
      rw [← sum_sub_distrib, ← sub_zero (∑ s, (q x s * W r s z - w x s * W r s z)), ← z0, ← sum_sub_distrib]
      refine sum_le_sum fun s _ => ?_
      have w0 := (hW r s).1 z
      have w1 : W r s z ≤ 1 := by rw [← (hW r s).2]; exact single_le_sum (f := W r s) (fun i _ => (hW r s).1 i) (mem_univ z)
      calc _ = (q x s - w x s) * (W r s z - 1 / 2) := by ring
        _ ≤ |q x s - w x s| * |W r s z - 1 / 2| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ |q x s - w x s| * (1 / 2) := mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
        _ = _ := by rw [abs_sub_comm]; ring
    rw [← sum_sub_distrib]
    calc _ = ∑ r, π x r * (∑ s, q x s * W r s z - ∑ s, w x s * W r s z) := sum_congr rfl fun r _ => by ring
      _ ≤ ∑ r, π x r * ∑ s, 1 / 2 * |w x s - q x s| := sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (half r) ((hπ x).1 r)
      _ = _ := by rw [← sum_mul, (hπ x).2, one_mul]
  have cs (s : S) : ∑ x, |w x s - q x s| ≤ √(modelError w m {s}) := by
    apply Real.le_sqrt_of_sq_le
    have t (x : X) : |w x s - q x s| = √(mass w x) * (√(mass w x) * |post w {s} x - post (forget w m) {s} (m x)|) := by
      rw [← mul_assoc, Real.mul_self_sqrt (P0 x)]
      have : w x s = mass w x * post w {s} x := by rw [← on_eq hw.1]; simp [on]
      simp only [q]
      conv_lhs => rw [this]
      rw [← mul_sub, abs_mul, abs_of_nonneg (P0 x)]
    rw [sum_congr rfl fun x _ => t x]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
    simp only [mul_pow, Real.sq_sqrt (P0 _), sq_abs]
    rw [show ∑ x, mass w x = 1 from hw.2, one_mul, modelError]
  have : ∑ x, ∑ s, 1 / 2 * |w x s - q x s| ≤ 1 / 2 * ∑ s, √(modelError w m {s}) := by
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun s _ => by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (cs s) (by norm_num)
  linarith

/-- **Nearly as good at simple tasks, so nearly as good at all.** In every yes-or-no task about a single state, some regulator that keeps
only the memory fails at most `ε` more often than any other. Then in every task, with any actions and outcomes, some regulator that keeps only
the memory has each outcome at most `card S / 2 * √(3 / 2 * ε)` more often than a given regulator that keeps the signal. -/
public theorem good_at_all [DecidableEq S] [Nonempty R] (hw : Joint w)
    (good : ∀ s : S, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ π ∈ Policies X (Fin 2), ∃ σ ∈ Policies M (Fin 2),
      law w (trial {s} u v) (σ ∘ m) 1 ≤ law w (trial {s} u v) π 1 + ε)
    {W : R → S → Z → ℝ} (hW : Effects W) {π : X → R → ℝ} (hπ : π ∈ Policies X R) :
    ∃ σ ∈ Policies M R, ∀ z, law w W (σ ∘ m) z ≤ law w W π z + Fintype.card S / 2 * √(3 / 2 * ε) := by
  obtain ⟨σ, hσ, h⟩ := exists_law_le hw m hW hπ
  refine ⟨σ, hσ, fun z => (h z).trans ?_⟩
  have : ∑ s, √(modelError w m {s}) ≤ ∑ _s : S, √(3 / 2 * ε) := sum_le_sum fun s _ => Real.sqrt_le_sqrt (modelError_le_of_loss hw (good s))
  rw [sum_const, card_univ, nsmul_eq_mul] at this
  linarith

end AISafetyAtlas.Control.GoodRegulator

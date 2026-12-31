module

public import AISafetyAtlas.Control.NearlyGoodRegulator
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# What it costs to keep only a memory

An agent sees a signal `x`, keeps only `m x`, and then acts. The state `s` and the action `r` give the loss `ℓ r s`. How much more does it lose than an agent that keeps all of `x`? One number, the price
of the memory for this task, answers this exactly. The other modules on models and memories ask when this price is zero or small.

* `price_isLeast`, `price_le_of_random` -- **the price is exact:** the least extra loss of any agent that keeps `m x`, also if it acts at random.
* `price_eq_zero_iff` -- **when nothing is lost:** exactly if all signals with the same memory have a best action in common. With several tasks this is asked for each. No best action has to be unique, as
  is supposed in `JustInTimeModel.serves_iff`.
* `price_comp` -- **prices add up along a chain.** If a helper keeps `m x` and you keep only `g (m x)`, the price is what the helper lost plus what you lose of the helper's view. So a report, a summary of the
  report and a reply to a question each have their own share.
* `price_all_tasks_iff` -- **nothing is lost in any task with two actions, exactly if the memory holds a model:** the chances of the states can be read off from it. Then nothing is lost in any task.
* `price_le_error` -- **a memory that is nearly a model is nearly free:** for losses between 0 and 1 the price is at most the mean distance between the chances of the states given the signal and given the
  memory. From below, the model error of `NearlyGoodRegulator.average_loss` is twice the mean price of the yes-or-no tasks.

So there is no need to ask whether an agent "has a world model". Ask for the price of what it keeps, in the tasks that matter. It is zero for a full model, can be zero for much less, and says how much
each step of a chain of summaries costs.

## Scope

* All sets are finite, with one decision after one signal and known chances. The loss is an expected loss. `GoodRegulator`, `DelegatedModel` and `JustInTimeModel` also allow a cost that is concave in the
  chances of the outcomes, such as entropy, and are not cases of the theorems here in that respect.
* The price compares best uses. An agent that uses its memory badly loses more.
* `price_le_error` is an upper bound, and not the best one for each task.

## Provenance

The comparison of signals by the loss in all tasks is due to D. Blackwell (1953). That a memory for all tasks must hold a model is from J. Wentworth, *Fixing the good regulator theorem* (2021).
-/

namespace AISafetyAtlas.Control.PriceOfForgetting

open Finset AISafetyAtlas.Control.GoodRegulator

variable {X S R M K : Type*} [Fintype X] [Fintype S] [Fintype R] [Nonempty R] [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K]

/-- The mean loss of the action `r` at the signal `x`, times the chance of the signal. -/
@[expose] public def cost (w : X → S → ℝ) (ℓ : R → S → ℝ) (x : X) (r : R) : ℝ := ∑ s, w x s * ℓ r s

/-- The least mean loss of an agent that sees the signal. -/
@[expose] public noncomputable def least (w : X → S → ℝ) (ℓ : R → S → ℝ) : ℝ := ∑ x, univ.inf' univ_nonempty (cost w ℓ x)

/-- **The price of the memory `m`** in the task `ℓ`: the least mean loss with the memory, less the least mean loss with the signal. -/
@[expose] public noncomputable def price (w : X → S → ℝ) (ℓ : R → S → ℝ) (m : X → M) : ℝ := least (forget w m) ℓ - least w ℓ

variable {w : X → S → ℝ} {ℓ : R → S → ℝ} {m : X → M}

omit [Fintype R] [Nonempty R] [Fintype M] in
private theorem cost_forget (μ : M) (r : R) : cost (forget w m) ℓ μ r = ∑ x with m x = μ, cost w ℓ x r := by
  simp only [cost, forget, sum_mul]; exact sum_comm

omit [Fintype R] [Nonempty R] in
private theorem sum_cells (f : X → ℝ) : ∑ μ : M, ∑ x with m x = μ, f x = ∑ x, f x := sum_fiberwise (s := univ) (g := m) (f := f)

private theorem price_eq (w : X → S → ℝ) (ℓ : R → S → ℝ) (m : X → M) :
    price w ℓ m = ∑ μ, (univ.inf' univ_nonempty (cost (forget w m) ℓ μ) - ∑ x with m x = μ, univ.inf' univ_nonempty (cost w ℓ x)) := by
  rw [sum_sub_distrib, sum_cells]; rfl

omit [Fintype M] in
private theorem cell_nonneg (w : X → S → ℝ) (ℓ : R → S → ℝ) (m : X → M) (μ : M) :
    0 ≤ univ.inf' univ_nonempty (cost (forget w m) ℓ μ) - ∑ x with m x = μ, univ.inf' univ_nonempty (cost w ℓ x) := by
  rw [sub_nonneg, le_inf'_iff]
  intro r _
  rw [cost_forget]
  exact sum_le_sum fun x _ => inf'_le _ (mem_univ r)

/-- A memory never helps against the full signal. -/
public theorem price_nonneg (w : X → S → ℝ) (ℓ : R → S → ℝ) (m : X → M) : 0 ≤ price w ℓ m := by
  rw [price_eq]; exact sum_nonneg fun μ _ => cell_nonneg w ℓ m μ

/-- An agent that keeps the memory and acts at random loses at least the price more. -/
public theorem price_le_of_random (w : X → S → ℝ) (ℓ : R → S → ℝ) (m : X → M) {σ : M → R → ℝ} (hσ : σ ∈ Policies M R) :
    price w ℓ m ≤ ∑ x, ∑ r, σ (m x) r * cost w ℓ x r - least w ℓ := by
  refine sub_le_sub_right ?_ _
  have e : ∑ x, ∑ r, σ (m x) r * cost w ℓ x r = ∑ μ, ∑ r, σ μ r * cost (forget w m) ℓ μ r := by
    rw [← sum_cells (m := m)]
    refine sum_congr rfl fun μ _ => ?_
    simp only [cost_forget, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
  rw [e]
  refine sum_le_sum fun μ _ => ?_
  calc univ.inf' univ_nonempty (cost (forget w m) ℓ μ) = ∑ r, σ μ r * univ.inf' univ_nonempty (cost (forget w m) ℓ μ) := by rw [← sum_mul, (hσ μ).2, one_mul]
    _ ≤ _ := sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ r)) ((hσ μ).1 r)

/-- **The price is exact.** It is the least extra loss of an agent that takes the action `σ (m x)`. -/
public theorem price_isLeast (w : X → S → ℝ) (ℓ : R → S → ℝ) (m : X → M) : IsLeast (Set.range fun σ : M → R => ∑ x, cost w ℓ x (σ (m x)) - least w ℓ) (price w ℓ m) := by
  have e (σ : M → R) : ∑ x, cost w ℓ x (σ (m x)) = ∑ μ, cost (forget w m) ℓ μ (σ μ) := by
    rw [← sum_cells (m := m)]
    exact sum_congr rfl fun μ _ => by rw [cost_forget]; exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
  constructor
  · choose σ _ hσ using fun μ => exists_mem_eq_inf' (univ_nonempty (α := R)) (cost (forget w m) ℓ μ)
    exact ⟨σ, by simp only [e, price, least, hσ]⟩
  · rintro _ ⟨σ, rfl⟩
    simp only [e]
    exact sub_le_sub_right (sum_le_sum fun μ _ => inf'_le _ (mem_univ _)) _

/-- **When a memory is free.** Exactly if for each value of the memory one action is best at all signals with this value. -/
public theorem price_eq_zero_iff (w : X → S → ℝ) (ℓ : R → S → ℝ) (m : X → M) : price w ℓ m = 0 ↔ ∀ μ, ∃ r, ∀ x, m x = μ → ∀ r', cost w ℓ x r ≤ cost w ℓ x r' := by
  rw [price_eq, sum_eq_zero_iff_of_nonneg fun μ _ => cell_nonneg w ℓ m μ]
  constructor
  · intro h μ
    obtain ⟨r, _, hr⟩ := exists_mem_eq_inf' (univ_nonempty (α := R)) (cost (forget w m) ℓ μ)
    have z := h μ (mem_univ μ)
    rw [hr, cost_forget, ← sum_sub_distrib, sum_eq_zero_iff_of_nonneg fun x _ => sub_nonneg.2 (inf'_le _ (mem_univ r))] at z
    exact ⟨r, fun x hx r' => (sub_eq_zero.1 (z x (by simp [hx]))).trans_le (inf'_le _ (mem_univ r'))⟩
  · intro h μ _
    obtain ⟨r, hr⟩ := h μ
    refine le_antisymm (sub_nonpos.2 ?_) (cell_nonneg w ℓ m μ)
    refine (inf'_le _ (mem_univ r)).trans ?_
    rw [cost_forget]
    exact sum_le_sum fun x hx => le_inf' _ _ fun r' _ => hr x (mem_filter.1 hx).2 r'

omit [Fintype K] [Fintype S] in
private theorem forget_forget (g : M → K) : forget (forget w m) g = forget w (g ∘ m) := by
  funext k s
  simp only [forget, Function.comp_apply]
  rw [← sum_fiberwise (s := univ.filter fun x => g (m x) = k) (g := m), sum_filter]
  refine sum_congr rfl fun μ _ => ?_
  split_ifs with h
  · refine sum_congr ?_ fun _ _ => rfl
    ext x; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun e => ⟨e ▸ h, e⟩, fun e => e.2⟩
  · refine (sum_eq_zero fun x hx => ?_).symm
    simp only [mem_filter, mem_univ, true_and] at hx
    exact absurd (hx.2 ▸ hx.1) h

/-- **Prices add up along a chain.** Keep `m x` of the signal, and then only `g (m x)`: the price is that of the first step plus that of the second one, for an agent that sees the first memory. -/
public theorem price_comp (w : X → S → ℝ) (ℓ : R → S → ℝ) (m : X → M) (g : M → K) : price w ℓ (g ∘ m) = price w ℓ m + price (forget w m) ℓ g := by
  simp only [price, forget_forget]; ring

/-- **A memory that holds a model is free in every task.** -/
public theorem price_eq_zero_of_model (hw : ∀ x s, 0 ≤ w x s) (h : HoldsModel w m) (ℓ : R → S → ℝ) : price w ℓ m = 0 := by
  obtain ⟨model, e⟩ := h
  refine (price_eq_zero_iff w ℓ m).2 fun μ => ?_
  obtain ⟨r, _, hr⟩ := exists_min_image univ (fun r => ∑ s, model μ s * ℓ r s) univ_nonempty
  have c (x) (hx : m x = μ) (r : R) : cost w ℓ x r = (∑ t, w x t) * ∑ s, model μ s * ℓ r s := by
    rw [cost, mul_sum]; exact sum_congr rfl fun s _ => by rw [← mul_assoc, ← hx, ← e]
  exact ⟨r, fun x hx r' => by rw [c x hx, c x hx]; exact mul_le_mul_of_nonneg_left (hr r' (mem_univ r')) (sum_nonneg fun t _ => hw x t)⟩

/-- The loss of a yes-or-no task about the event `E`: `u` for a false yes, `v` for a false no. -/
@[expose] public def yesNo [DecidableEq S] (E : Finset S) (u v : ℝ) (r : Fin 2) (s : S) : ℝ := trial E u v r s 1

omit [Nonempty R] [Fintype R] [Fintype M] [DecidableEq M] in
/-- The least mean loss in a yes-or-no task is the least chance of a failure. -/
public theorem least_yesNo [DecidableEq S] (w : X → S → ℝ) (E : Finset S) (u v : ℝ) : least w (yesNo E u v) = leastFail w E u v := by
  refine sum_congr rfl fun x _ => ?_
  have c0 : cost w (yesNo E u v) x 0 = u * (mass w x - on w E x) := by
    have : mass w x - on w E x = ∑ s with s ∉ E, w x s := by
      rw [mass, on, sub_eq_iff_eq_add, ← sum_filter_add_sum_filter_not univ (· ∈ E), add_comm]; simp
    rw [this, mul_sum, sum_filter]
    exact sum_congr rfl fun s _ => by by_cases h : s ∈ E <;> simp [yesNo, trial, h, mul_comm]
  have c1 : cost w (yesNo E u v) x 1 = v * on w E x := by
    have : on w E x = ∑ s, if s ∈ E then w x s else 0 := by rw [sum_ite_mem, univ_inter, on]
    rw [this, mul_sum]
    exact sum_congr rfl fun s _ => by by_cases h : s ∈ E <;> simp [yesNo, trial, h, mul_comm]
  refine le_antisymm (le_min (c0 ▸ inf'_le _ (mem_univ 0)) (c1 ▸ inf'_le _ (mem_univ 1))) (le_inf' _ _ fun r _ => ?_)
  fin_cases r
  · exact (min_le_left _ _).trans c0.ge
  · exact (min_le_right _ _).trans c1.ge

omit [Nonempty R] [Fintype R] in
/-- **Free in every task, exactly if the memory holds a model.** Tasks with two actions are enough. -/
public theorem price_all_tasks_iff [DecidableEq S] (hw : ∀ x s, 0 ≤ w x s) (m : X → M) : (∀ ℓ : Fin 2 → S → ℝ, price w ℓ m = 0) ↔ HoldsModel w m := by
  refine ⟨fun free => ⟨fun μ s => post (forget w m) {s} μ, fun x s => ?_⟩, fun h ℓ => price_eq_zero_of_model hw h ℓ⟩
  have zero : modelError w m {s} = 0 := by
    have a := average_loss hw m {s}
    have z (b : ℝ) : leastFail (forget w m) {s} b (1 - b) - leastFail w {s} b (1 - b) = 0 := by
      have := free (yesNo {s} b (1 - b)); rwa [price, least_yesNo, least_yesNo] at this
    simp only [z, intervalIntegral.integral_zero] at a
    linarith
  have mass0 (y : X) : 0 ≤ mass w y := sum_nonneg fun s _ => hw y s
  rw [modelError, sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (mass0 y) (sq_nonneg _)] at zero
  change w x s = mass w x * _
  rcases (mass0 x).eq_or_lt with h | h
  · have : w x s = 0 := (sum_eq_zero_iff_of_nonneg fun s _ => hw x s).1 h.symm s (mem_univ s)
    rw [← h, this, zero_mul]
  · have := (mul_eq_zero.1 (zero x (mem_univ x))).resolve_left h.ne'
    rw [sq_eq_zero_iff, sub_eq_zero] at this
    change _ = _ * post (forget w m) {s} (m x)
    rw [← this, post, mul_div_cancel₀ _ h.ne', on, sum_singleton]

/-- What the memory says about the state, spread over the signals: the chance of the signal times the chance of the state given the memory. -/
@[expose] public noncomputable def recalled (w : X → S → ℝ) (m : X → M) (x : X) (s : S) : ℝ := mass w x * (forget w m (m x) s / mass (forget w m) (m x))

/-- **A memory that is nearly a model is nearly free.** For losses between 0 and 1 the price is at most the total distance between the true chances and those that the memory gives. -/
public theorem price_le_error (hw : ∀ x s, 0 ≤ w x s) (hℓ : ∀ r s, ℓ r s ∈ Set.Icc (0 : ℝ) 1) (m : X → M) : price w ℓ m ≤ ∑ x, ∑ s, |w x s - recalled w m x s| := by
  -- act as is best for the memory
  choose σ _ hσ using fun μ => exists_min_image univ (cost (forget w m) ℓ μ) (univ_nonempty (α := R))
  choose ρ _ hρ using fun x => exists_mem_eq_inf' (univ_nonempty (α := R)) (cost w ℓ x)
  have g0 (μ) : 0 ≤ mass (forget w m) μ := sum_nonneg fun s _ => sum_nonneg fun x _ => hw x s
  refine ((price_isLeast w ℓ m).2 ⟨σ, rfl⟩).trans ?_
  simp only [least, hρ, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  have best : ∑ s, recalled w m x s * (ℓ (σ (m x)) s - ℓ (ρ x) s) ≤ 0 := by
    have e : ∑ s, recalled w m x s * (ℓ (σ (m x)) s - ℓ (ρ x) s) =
        mass w x / mass (forget w m) (m x) * (cost (forget w m) ℓ (m x) (σ (m x)) - cost (forget w m) ℓ (m x) (ρ x)) := by
      simp only [cost, recalled, ← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun s _ => by ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sum_nonneg fun s _ => hw x s) (g0 _)) (sub_nonpos.2 (hσ (m x) (ρ x) (mem_univ _)))
  calc cost w ℓ x (σ (m x)) - cost w ℓ x (ρ x) = ∑ s, (w x s - recalled w m x s) * (ℓ (σ (m x)) s - ℓ (ρ x) s) + ∑ s, recalled w m x s * (ℓ (σ (m x)) s - ℓ (ρ x) s) := by
        simp only [cost, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring
    _ ≤ ∑ s, |w x s - recalled w m x s| + 0 := add_le_add (sum_le_sum fun s _ => ?_) best
    _ = _ := add_zero _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;> linarith [(hℓ (σ (m x)) s).1, (hℓ (σ (m x)) s).2, (hℓ (ρ x) s).1, (hℓ (ρ x) s).2]

end AISafetyAtlas.Control.PriceOfForgetting

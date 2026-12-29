module

public import AISafetyAtlas.Control.PriceOfForgetting

import Mathlib.Tactic

/-!
# The price of a memory, in small cases

A coin has two sides, and the signal shows which one is up.

* `forget_the_coin` -- an agent that keeps nothing loses one half in the task to name the side: that is the price.
* `free_if_all_is_equal` -- in a task where every action is equally good, nothing is lost. No best action is unique here.
* `coin_needs_a_model` -- so to keep nothing is no model, by the theorem on all tasks.
* `some_task_shows_it` -- and some task with two actions has a price.
* `ask_the_helper` -- if a helper holds a model, all that you lose is what the reply leaves out.
* `random_does_not_help` -- an agent that keeps nothing and guesses at random loses at least one half too.
* `nearly` -- a memory whose chances are off by at most 1 percent in total costs at most 1 percent, in every task with losses between 0 and 1.
-/

namespace AISafetyAtlas.Examples.Control.PriceOfForgetting

open AISafetyAtlas.Control.PriceOfForgetting AISafetyAtlas.Control.GoodRegulator Finset

/-- A fair coin that the agent sees. -/
@[expose] public noncomputable def coin (x s : Bool) : ℝ := if x = s then 1 / 2 else 0

/-- Name the side: a wrong name loses 1. -/
@[expose] public def nameIt (r s : Bool) : ℝ := if r = s then 0 else 1

/-- Keep nothing. -/
@[expose] public def nothing (_ : Bool) : Unit := ()

private theorem coin_nonneg : ∀ x s, 0 ≤ coin x s := fun x s => by unfold coin; split_ifs <;> norm_num

private theorem seen_free : least coin nameIt = 0 := by
  refine sum_eq_zero fun x _ => le_antisymm ?_ (le_inf' _ _ fun r _ => sum_nonneg fun s _ => mul_nonneg (coin_nonneg x s) (by unfold nameIt; split_ifs <;> norm_num))
  refine (inf'_le _ (mem_univ x)).trans (le_of_eq ?_)
  cases x <;> simp [cost, coin, nameIt]

/-- **To forget the coin costs one half.** -/
public theorem forget_the_coin : price coin nameIt nothing = 1 / 2 := by
  obtain ⟨σ, h⟩ := (price_isLeast coin nameIt nothing).1
  rw [← h]; dsimp only; rw [seen_free]
  rcases e : σ () with _ | _ <;> simp [cost, coin, nameIt, nothing, e]

/-- **Nothing is lost if all actions are equally good.** -/
public theorem free_if_all_is_equal : price coin (fun (_ : Bool) _ => 1) nothing = 0 := (price_eq_zero_iff _ _ _).2 fun _ => ⟨true, fun _ _ _ => le_rfl⟩

/-- **To keep nothing is not a model of the coin.** -/
public theorem coin_needs_a_model : ¬HoldsModel coin nothing := fun h => by
  have := price_eq_zero_of_model coin_nonneg h nameIt
  rw [forget_the_coin] at this; norm_num at this

/-- **And some task with two actions shows it.** -/
public theorem some_task_shows_it : ∃ ℓ : Fin 2 → Bool → ℝ, 0 < price coin ℓ nothing := by
  by_contra no
  push Not at no
  exact coin_needs_a_model ((price_all_tasks_iff coin_nonneg nothing).1 fun ℓ => le_antisymm (no ℓ) (price_nonneg _ _ _))

/-- **Ask a helper that holds a model,** and keep only its reply: what you lose is only what the reply leaves out of the helper's view. -/
public theorem ask_the_helper {X S R M K : Type*} [Fintype X] [Fintype S] [Fintype R] [Nonempty R] [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] {w : X → S → ℝ}
    (hw : ∀ x s, 0 ≤ w x s) {helper : X → M} (h : HoldsModel w helper) (reply : M → K) (ℓ : R → S → ℝ) : price w ℓ (reply ∘ helper) = price (forget w helper) ℓ reply := by
  rw [price_comp, price_eq_zero_of_model hw h, zero_add]

/-- **To guess at random does not help.** -/
public theorem random_does_not_help : 1 / 2 ≤ ∑ x, ∑ r, (1 / 2 : ℝ) * cost coin nameIt x r := by
  have := price_le_of_random coin nameIt nothing (σ := fun _ _ => 1 / 2) fun _ => ⟨fun _ => by norm_num, by simp⟩
  rwa [forget_the_coin, seen_free, sub_zero] at this

/-- **Nearly a model.** -/
public theorem nearly {X S R M : Type*} [Fintype X] [Fintype S] [Fintype R] [Nonempty R] [Fintype M] [DecidableEq M] {w : X → S → ℝ} (hw : ∀ x s, 0 ≤ w x s) (m : X → M)
    (close : ∑ x, ∑ s, |w x s - recalled w m x s| ≤ 1 / 100) (ℓ : R → S → ℝ) (hℓ : ∀ r s, ℓ r s ∈ Set.Icc (0 : ℝ) 1) : price w ℓ m ≤ 1 / 100 :=
  (price_le_error hw hℓ m).trans close

end AISafetyAtlas.Examples.Control.PriceOfForgetting

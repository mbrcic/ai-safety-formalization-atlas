/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/
module

public import AISafetyAtlas.Control.GoodRegulator
public import AISafetyAtlas.Knowledge

/-!
# A model for the tasks at hand

`GoodRegulator.memory_as_good_iff` says what a memory must hold if you must be good at *every* task: the chances of the states, which is a full model. Usually you have a few tasks. What must you hold,
or get from somebody who has the model, for just these?

* `serves_iff` -- **the table of best actions, and nothing more.** Let each of the given tasks have one best action for each signal. A memory is good at all of them if and only if it tells apart any two signals that
  have different best actions in one of the tasks.
  `serves_iff_knowable` says it with `Knowable`: the best actions can be known from the memory.
* `card_rows_le`, `exists_memory_card_rows` -- so the smallest memory has exactly as many values as the table has different rows.
* `card_rows_le_pow` -- with `n` tasks and `r` actions that is at most `r ^ n`, however large the full model is.
* `serves_mono` -- a memory for more tasks also serves fewer.

The full model is the case in which all tasks are given, and a single reply that names an action is the case of one task (`DelegatedModel.exists_reply`). A model that is got just in time lies between.

## Scope

As in `GoodRegulator`: finite sets, one decision after one signal, known chances, and any cost of the outcome chances. The best action must be unique (`OnlyBest`) for each signal that occurs. If two actions are equally good,
a smaller memory can be enough, and only the direction from right to left of `serves_iff` is left. The tasks are known when the memory is formed.

## Provenance

The question for all tasks is from J. Wentworth, *Fixing the good regulator theorem* (2021). That a model need only be right for the tasks at hand is an idea of C. Grimm, A. Barreto, S. Singh and D. Silver, *The value equivalence
principle for model-based reinforcement learning* (NeurIPS 2020): two models are equivalent for a set of policies and functions if they give the same Bellman updates. The statement here, for one decision and a memory, is an elementary fact on functions that factor through another. No novelty is claimed.
-/

namespace AISafetyAtlas.Control.JustInTimeModel

open Finset AISafetyAtlas.Control.GoodRegulator

variable {X S R Z M I : Type*} [Fintype X] [Fintype S] [Fintype R] [Fintype Z] [DecidableEq R] {F : (Z → ℝ) → ℝ} {w : X → S → ℝ} {W : I → R → S → Z → ℝ} {h : I → X → R}

/-- The signal `x` occurs. -/
@[expose] public def Occurs (w : X → S → ℝ) (x : X) : Prop := 0 < ∑ s, w x s

/-- `h` gives the best actions in the task `V`, and for each signal that occurs no other action is best. -/
@[expose] public def OnlyBest (F : (Z → ℝ) → ℝ) (w : X → S → ℝ) (V : R → S → Z → ℝ) (h : X → R) : Prop :=
  IsBest F w V (act h) ∧ ∀ π ∈ Policies X R, IsBest F w V π → ∀ x, Occurs w x → π x = act h x

/-- A regulator that keeps only `m x` can be best in each of the tasks `W i`. -/
@[expose] public def ServesTasks (F : (Z → ℝ) → ℝ) (w : X → S → ℝ) (W : I → R → S → Z → ℝ) (m : X → M) : Prop := ∀ i, ∃ σ ∈ Policies M R, IsBest F w (W i) (σ ∘ m)

omit [Fintype Z] in
/-- **What a memory must hold for the tasks at hand.** It must tell apart two signals exactly if one of the tasks has different best actions for them. -/
public theorem serves_iff [Nonempty R] (hw : ∀ x s, 0 ≤ w x s) (only : ∀ i, OnlyBest F w (W i) (h i)) (m : X → M) :
    ServesTasks F w W m ↔ ∀ x y, Occurs w x → Occurs w y → m x = m y → ∀ i, h i x = h i y := by
  classical
  constructor
  · intro serves x y hx hy e i
    obtain ⟨σ, hσ, best⟩ := serves i
    have a := (only i).2 _ (fun x => hσ (m x)) best
    have := (a x hx).symm.trans ((congrArg σ e).trans (a y hy))
    by_contra ne
    have := congrFun this (h i x)
    simp [act, ne] at this
  · intro apart i
    rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
    · exact ⟨act fun _ => Classical.arbitrary R, act_mem _, by convert (only i).1⟩
    let g : M → R := fun μ => if q : ∃ x, m x = μ ∧ Occurs w x then h i q.choose else h i x₀
    have same (x : X) (hx : Occurs w x) : g (m x) = h i x := by
      have q : ∃ y, m y = m x ∧ Occurs w y := ⟨x, rfl, hx⟩
      simp only [g, dif_pos q]
      exact apart _ _ q.choose_spec.2 hx q.choose_spec.1 i
    refine ⟨act g, act_mem g, ?_⟩
    have l : law w (W i) (act g ∘ m) = law w (W i) (act (h i)) := by
      funext z
      change law w (W i) (act (g ∘ m)) z = _
      rw [law_act, law_act]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : Occurs w x
      · rw [Function.comp_apply, same x hx]
      · have z0 : ∀ s, w x s = 0 := fun s =>
          (sum_eq_zero_iff_of_nonneg fun t _ => hw x t).1 (le_antisymm (not_lt.1 hx) (sum_nonneg fun t _ => hw x t)) s (mem_univ s)
        simp [z0]
    intro π hπ
    have := (only i).1 hπ
    simp only [Set.mem_ofPred_eq, l] at this ⊢
    exact this

omit [Fintype Z] in
/-- The same with `Knowable`: the memory is good at the given tasks exactly if the best actions can be known from it, for the signals that occur. -/
public theorem serves_iff_knowable [Nonempty R] (hw : ∀ x s, 0 ≤ w x s) (only : ∀ i, OnlyBest F w (W i) (h i)) (m : X → M) :
    ServesTasks F w W m ↔ Knowledge.Knowable (fun x : {x // Occurs w x} => m x) fun x i => h i x := by
  rw [serves_iff hw only, Knowledge.knowable_iff_no_collision]
  exact ⟨fun H x y e => funext (H x y x.2 y.2 e), fun H x y hx hy e i => congrFun (H ⟨x, hx⟩ ⟨y, hy⟩ e) i⟩

open Classical in
/-- The different rows of the table of best actions, for the signals that occur. -/
@[expose] public noncomputable def actionRows (w : X → S → ℝ) (h : I → X → R) : Finset (I → R) := {x | Occurs w x}.toFinset.image fun x i => h i x

omit [Fintype Z] in
/-- A memory that is good at the given tasks has at least as many values as the table has different rows. -/
public theorem card_rows_le [Nonempty R] [Fintype M] (hw : ∀ x s, 0 ≤ w x s) (only : ∀ i, OnlyBest F w (W i) (h i)) {m : X → M} (serves : ServesTasks F w W m) : #(actionRows w h) ≤ Fintype.card M := by
  classical
  have apart := (serves_iff hw only m).1 serves
  rcases isEmpty_or_nonempty X with _ | _
  · simp [actionRows]
  have pre : ∀ r ∈ actionRows w h, ∃ x, Occurs w x ∧ (fun i => h i x) = r := fun r hr => by simpa [actionRows] using hr
  choose! x hx using pre
  refine (card_le_card_of_injOn (fun r => m (x r)) (fun _ _ => mem_coe.2 (mem_univ _)) fun r hr r' hr' e => ?_).trans_eq card_univ
  rw [← (hx r hr).2, ← (hx r' hr').2]
  exact funext (apart _ _ (hx r hr).1 (hx r' hr').1 e)

omit [Fintype Z] in
/-- **The smallest memory for the tasks at hand.** Some memory with exactly as many values as the table has different rows is good at all of them. -/
public theorem exists_memory_card_rows [Nonempty R] (hw : Joint w) (only : ∀ i, OnlyBest F w (W i) (h i)) : ∃ m : X → Fin #(actionRows w h), ServesTasks F w W m := by
  classical
  have mem (x : X) (hx : Occurs w x) : (fun i => h i x) ∈ actionRows w h := by simpa [actionRows] using ⟨x, hx, rfl⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x, Occurs w x := by
    by_contra! none
    have : ∑ x, ∑ s, w x s ≤ 0 := sum_nonpos fun x _ => not_lt.1 (none x)
    linarith [hw.2]
  refine ⟨fun x => (actionRows w h).equivFin (if hx : Occurs w x then ⟨_, mem x hx⟩ else ⟨_, mem x₀ hx₀⟩), (serves_iff hw.1 only _).2 fun x y hx hy e i => ?_⟩
  have e := (actionRows w h).equivFin.injective e
  simp only [dif_pos hx, dif_pos hy, Subtype.mk.injEq] at e
  exact congrFun e i

omit [DecidableEq R] in
/-- With `n` tasks and `r` actions the table has at most `r ^ n` different rows, however many signals and states there are. -/
public theorem card_rows_le_pow [Fintype I] : #(actionRows w h) ≤ Fintype.card R ^ Fintype.card I := by
  classical
  exact (card_le_univ _).trans_eq (by rw [Fintype.card_fun])

omit [Fintype Z] [DecidableEq R] in
/-- A memory for more tasks also serves fewer. -/
public theorem serves_mono {J : Type*} (f : J → I) {m : X → M} (serves : ServesTasks F w W m) : ServesTasks F w (W ∘ f) m := fun j => serves (f j)

end AISafetyAtlas.Control.JustInTimeModel

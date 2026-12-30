/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/
module

public import AISafetyAtlas.Control.GoodRegulator

/-!
# A model that somebody else holds

Conant and Ashby say that a good regulator is a model of its system. Read for a memory (`GoodRegulator.memory_as_good_iff`): if you must be good at every task and learn the task only later, your
memory must hold a model. That is a model that you have beforehand. But you may also have a helper, such as a language model, that you can ask when the task is there.

* `helper_as_good_iff` -- **the model may be somewhere else, and one bit for each task is enough.** You remember nothing. For each task with two actions the helper gives one yes-or-no reply
  and you do what it says. This is as good as any regulator that sees everything, in every such task, if and only if the *helper's* memory holds a model.
* `exists_reply` -- for a task with the actions `R`, one reply that names an action is enough.
* `conversation_as_good_iff` -- **somebody must hold it.** You know `m x`, and you may ask any questions, one after the other, and use the replies as you like. You are as good as any regulator in every task if and only
  if what you know and what the helper would answer, taken together, hold a model. Neither part needs to.
* `exists_context_and_reply` -- if they do, then for each task it is enough to tell the helper what you know and to get back one action.
* `card_le_of_holdsModel` -- what you save. A memory that holds a model needs a different value for each different belief about the state. A reply needs one value for each action.

So the law of Conant and Ashby holds for you and the helper together. What you need yourself is the task, what only you know, and the skill to ask.

## Scope

As in `GoodRegulator`: finite sets, one decision after one signal, known chances. The helper answers truthfully from its memory. If its memory is only nearly a model, `exists_law_le` in
`NearlyGoodRegulator` bounds the loss by the helper's model error. How to get to a question that you cannot yet
ask, and what a helper is worth that may lie, are not treated.

## Provenance

R. Conant and W. R. Ashby, *Every good regulator of a system must be a model of that system* (1970), and J. Wentworth, *Fixing the good regulator theorem* (2021), for the memory. The statements here follow from
those in `GoodRegulator`. No novelty is claimed.
-/

namespace AISafetyAtlas.Control.DelegatedModel

open Finset AISafetyAtlas.Control.GoodRegulator

variable {X S R Z M H Q A : Type*} [Fintype X] [Fintype S] [Fintype R] [Fintype Z] {w : X → S → ℝ}

/-- **One reply for each task.** If the helper's memory `h x` holds a model, then for each task some reply, which names an action and depends only on the helper's memory, is as good as any regulator that sees the
whole signal. You do what the reply says. -/
public theorem exists_reply [Fintype H] [DecidableEq R] [Nonempty R] {F : (Z → ℝ) → ℝ} (hF : StrictConcaveOn ℝ (stdSimplex ℝ Z) F) (hc : ContinuousOn F (stdSimplex ℝ Z)) (hw : Joint w)
    {h : X → H} (hh : HoldsModel w h) {W : R → S → Z → ℝ} (hW : Effects W) : ∃ reply : H → R, IsBest F w W (act (reply ∘ h)) :=
  exists_mapping_of_model hF hc hw hW hh

/-- **The model may be somewhere else.** You remember nothing and do what a yes-or-no reply of the helper says. This is as good as any regulator that sees the whole signal, in every task with two actions and two outcomes, if and only
if the helper's memory holds a model. -/
public theorem helper_as_good_iff [Fintype H] {F : (Fin 2 → ℝ) → ℝ} (hF : StrictConcaveOn ℝ (stdSimplex ℝ (Fin 2)) F) (hc : ContinuousOn F (stdSimplex ℝ (Fin 2))) (hw : Joint w) (h : X → H) :
    (∀ W : Fin 2 → S → Fin 2 → ℝ, Effects W → ∃ reply : H → Fin 2, IsBest F w W (act (reply ∘ h))) ↔ HoldsModel w h := by
  constructor
  · intro good
    refine (memory_as_good_iff hF hc hw h).1 fun W hW π hπ => ?_
    obtain ⟨reply, best⟩ := good W hW
    exact ⟨act reply, act_mem reply, best hπ⟩
  · intro hh W hW
    exact exists_reply hF hc hw hh hW

/-- **Somebody must hold the model.** You know `m x`, and `answer q x` is what the helper replies to the question `q`. You may ask any questions, in any order, and use the replies as you like, so your action depends on `m x` and on the
replies. You are as good as any regulator that sees the whole signal, in every task with two actions and two outcomes, if and only if what you know and what the helper would reply hold a model together. -/
public theorem conversation_as_good_iff {F : (Fin 2 → ℝ) → ℝ} (hF : StrictConcaveOn ℝ (stdSimplex ℝ (Fin 2)) F) (hc : ContinuousOn F (stdSimplex ℝ (Fin 2))) (hw : Joint w) (m : X → M)
    (answer : Q → X → A) :
    (∀ W : Fin 2 → S → Fin 2 → ℝ, Effects W → ∀ π ∈ Policies X (Fin 2), ∃ σ : M → (Q → A) → Fin 2 → ℝ, (∀ μ f, σ μ f ∈ stdSimplex ℝ (Fin 2)) ∧
        F (law w W fun x => σ (m x) fun q => answer q x) ≤ F (law w W π)) ↔
      HoldsModel w fun x => (m x, fun q => answer q x) := by
  rw [← memory_as_good_iff hF hc hw]
  constructor
  · intro good W hW π hπ
    obtain ⟨σ, hσ, le⟩ := good W hW π hπ
    exact ⟨fun p => σ p.1 p.2, fun p => hσ p.1 p.2, le⟩
  · intro good W hW π hπ
    obtain ⟨σ, hσ, le⟩ := good W hW π hπ
    exact ⟨fun μ f => σ (μ, f), fun μ f => hσ (μ, f), le⟩

/-- **Tell what you know, and get back one action.** If what you know and the helper's memory hold a model together, then for each task the helper's reply to `m x` can name a best action. -/
public theorem exists_context_and_reply [Fintype M] [Fintype H] [DecidableEq R] [Nonempty R] {F : (Z → ℝ) → ℝ} (hF : StrictConcaveOn ℝ (stdSimplex ℝ Z) F) (hc : ContinuousOn F (stdSimplex ℝ Z)) (hw : Joint w)
    {m : X → M} {h : X → H} (both : HoldsModel w fun x => (m x, h x)) {W : R → S → Z → ℝ} (hW : Effects W) :
    ∃ reply : M → H → R, IsBest F w W (act fun x => reply (m x) (h x)) := by
  obtain ⟨reply, best⟩ := exists_reply hF hc hw both hW
  exact ⟨fun μ η => reply (μ, η), best⟩

omit [Fintype X] in
/-- **What a model costs you.** If the signals in `T` occur and any two of them give different chances of the states, a memory that holds a model has at least as many values as `T` has signals. -/
public theorem card_le_of_holdsModel [Fintype M] {m : X → M} (hm : HoldsModel w m) {T : Finset X} (occurs : ∀ x ∈ T, 0 < ∑ s, w x s)
    (differ : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ s, w x s / ∑ t, w x t ≠ w y s / ∑ t, w y t) : #T ≤ Fintype.card M := by
  classical
  obtain ⟨model, hm⟩ := hm
  have read : ∀ x ∈ T, ∀ s, w x s / ∑ t, w x t = model (m x) s := fun x hx s => by
    rw [div_eq_iff (occurs x hx).ne', mul_comm]
    exact hm x s
  refine (card_le_card_of_injOn m (fun _ _ => mem_coe.2 (mem_univ _)) fun x hx y hy same => ?_).trans_eq card_univ
  by_contra ne
  obtain ⟨s, hs⟩ := differ x hx y hy ne
  exact hs (by rw [read x hx, read y hy, same])

end AISafetyAtlas.Control.DelegatedModel

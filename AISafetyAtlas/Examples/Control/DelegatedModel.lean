/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/
module

public import AISafetyAtlas.Control.DelegatedModel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# You and a helper: two small cases

* `halves`: the state is whether two facts agree. You know one fact and the helper knows the other. Neither of you holds a model (`you_alone`, `helper_alone`), and together you do (`together`). So you tell your
  fact and get back one action (`one_exchange`), and a conversation is as good as seeing everything (`by_conversation`). The helper cannot do it alone, whatever it replies (`helper_not_enough`).
* `big`: 1024 equally likely states that the signal shows. A memory that is good in every task needs 1024 values (`big_memory`). With a helper, one yes-or-no reply for each task is enough and you
  remember nothing (`big_reply`).
-/

namespace AISafetyAtlas.Examples.Control.DelegatedModel

open Finset AISafetyAtlas.Control.GoodRegulator AISafetyAtlas.Control.DelegatedModel

/-- Two facts, each true half the time. The state is whether they differ. -/
@[expose] public noncomputable def halves (x : Bool × Bool) (s : Bool) : ℝ := if xor x.1 x.2 = s then 1 / 4 else 0

public theorem joint_halves : Joint halves :=
  ⟨fun x s => by unfold halves; split_ifs <;> norm_num, by simp [halves, Fintype.sum_prod_type]; norm_num⟩

private theorem halves_mass (x : Bool × Bool) : ∑ t, halves x t = 1 / 4 := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> simp [halves]

/-- Your fact alone is not a model. -/
public theorem you_alone : ¬ HoldsModel halves Prod.fst := by
  rintro ⟨model, h⟩
  have a := h (true, true) true
  have b := h (true, false) true
  simp [halves] at a b
  linarith

/-- The helper's fact alone is not a model. -/
public theorem helper_alone : ¬ HoldsModel halves Prod.snd := by
  rintro ⟨model, h⟩
  have a := h (true, true) true
  have b := h (false, true) true
  simp [halves] at a b
  linarith

/-- Together you hold a model. -/
public theorem together : HoldsModel halves fun x => (x.1, x.2) :=
  ⟨fun p s => if xor p.1 p.2 = s then 1 else 0, fun x s => by rw [halves_mass]; simp [halves]⟩

/-- You tell your fact, and the reply names a best action. -/
public theorem one_exchange {W : Fin 2 → Bool → Fin 2 → ℝ} (hW : Effects W) : ∃ reply : Bool → Bool → Fin 2, IsBest entropy halves W (act fun x => reply x.1 x.2) :=
  exists_context_and_reply strictConcaveOn_entropy continuous_entropy.continuousOn joint_halves together hW

/-- If you do not tell your fact, there is a task in which no reply of the helper is good enough. -/
public theorem helper_not_enough : ∃ W : Fin 2 → Bool → Fin 2 → ℝ, Effects W ∧ ∀ reply : Bool → Fin 2, ¬ IsBest entropy halves W (act (reply ∘ Prod.snd)) := by
  by_contra! good
  exact helper_alone ((helper_as_good_iff strictConcaveOn_entropy continuous_entropy.continuousOn joint_halves Prod.snd).1 good)

/-- You keep your fact and ask for the helper's fact. Then you are as good as any regulator that sees both. -/
public theorem by_conversation (W : Fin 2 → Bool → Fin 2 → ℝ) (hW : Effects W) (π : Bool × Bool → Fin 2 → ℝ) (hπ : π ∈ Policies (Bool × Bool) (Fin 2)) :
    ∃ σ : Bool → (Unit → Bool) → Fin 2 → ℝ, (∀ μ f, σ μ f ∈ stdSimplex ℝ (Fin 2)) ∧ entropy (law halves W fun x => σ x.1 fun _ => x.2) ≤ entropy (law halves W π) :=
  (conversation_as_good_iff strictConcaveOn_entropy continuous_entropy.continuousOn joint_halves Prod.fst fun (_ : Unit) x => x.2).2
    ⟨fun p s => if xor p.1 (p.2 ()) = s then 1 else 0, fun x s => by rw [halves_mass]; simp [halves]⟩ W hW π hπ

/-- Each of 1024 states with the same chance. -/
@[expose] public noncomputable def even (_ : Fin 1024) : ℝ := 1 / 1024

/-- The signal shows the state. -/
@[expose] public noncomputable def big : Fin 1024 → Fin 1024 → ℝ := seen even

private theorem even_mem : even ∈ stdSimplex ℝ (Fin 1024) := ⟨fun _ => by norm_num [even], by simp [even]⟩

/-- A memory that holds a model has at least 1024 values. -/
public theorem big_memory {M : Type*} [Fintype M] {m : Fin 1024 → M} (hm : HoldsModel big m) : 1024 ≤ Fintype.card M := by
  have mass (x : Fin 1024) : ∑ s, big x s = 1 / 1024 := by simp [big, seen, even]
  have := card_le_of_holdsModel hm (T := univ) (fun x _ => by rw [mass]; norm_num) fun x _ y _ ne => ⟨x, by
    rw [mass, mass]
    simp [big, seen, even, ne.symm]⟩
  simpa using this

/-- For each task one yes-or-no reply of a helper that sees the state is enough. -/
public theorem big_reply {W : Fin 2 → Fin 1024 → Fin 2 → ℝ} (hW : Effects W) : ∃ reply : Fin 1024 → Fin 2, IsBest entropy big W (act (reply ∘ id)) :=
  exists_reply strictConcaveOn_entropy continuous_entropy.continuousOn (joint_seen even_mem) ⟨fun x s => if x = s then 1 else 0, fun x s => by simp [seen, even]⟩ hW

end AISafetyAtlas.Examples.Control.DelegatedModel

/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/
module

public import AISafetyAtlas.Control.JustInTimeModel
public import AISafetyAtlas.Examples.Control.DelegatedModel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Two questions about a thing with 1024 possible states

The signal shows one of 1024 equally likely states, as in `Examples.Control.DelegatedModel`. In each task you must name a yes-or-no property of the state, and the cost is the chance to be wrong. Then the right answer is
the only best action (`only_best`). For two tasks, whether the state is even and whether it is below 512, a memory with four values is enough (`four_values`), and no smaller one is (`not_three`). A memory that is good at every task
needs 1024 (`Examples.Control.DelegatedModel.big_memory`).
-/

namespace AISafetyAtlas.Examples.Control.JustInTimeModel

open Finset AISafetyAtlas.Control.GoodRegulator AISafetyAtlas.Control.JustInTimeModel AISafetyAtlas.Examples.Control.DelegatedModel

/-- Naming the property `f` of the state: the outcome `1` is a wrong answer. -/
@[expose] public def naming (f : Fin 1024 → Fin 2) (r : Fin 2) (s : Fin 1024) : Fin 2 → ℝ := Pi.single (if r = f s then 0 else 1) 1

/-- The cost is the chance of a wrong answer. -/
@[expose] public def missed (q : Fin 2 → ℝ) : ℝ := q 1

private theorem law_naming (f : Fin 1024 → Fin 2) {π : Fin 1024 → Fin 2 → ℝ} (hπ : π ∈ Policies (Fin 1024) (Fin 2)) : missed (law big (naming f) π) = ∑ x, (1 - π x (f x)) * (1 / 1024) := by
  simp only [missed, law]
  apply sum_congr rfl
  intro x _
  have one := (hπ x).2
  have (r : Fin 2) : ∑ s, big x s * naming f r s 1 = if r = f x then 0 else 1 / 1024 := by
    simp only [big, seen, even, naming, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    split_ifs <;> simp
  simp only [this]
  rw [Fin.sum_univ_two] at one ⊢
  generalize f x = y
  fin_cases y <;> simp <;> linarith

private theorem occurs (x : Fin 1024) : Occurs big x := by simp [Occurs, big, seen, even]

private theorem even_mem' : even ∈ stdSimplex ℝ (Fin 1024) := ⟨fun _ => by norm_num [even], by simp [even]⟩

/-- The right answer is the only best action. -/
public theorem only_best (f : Fin 1024 → Fin 2) : OnlyBest missed big (naming f) f := by
  have zero : missed (law big (naming f) (act f)) = 0 := by rw [law_naming f (act_mem f)]; simp [act]
  have le1 {π : Fin 1024 → Fin 2 → ℝ} (hπ : π ∈ Policies (Fin 1024) (Fin 2)) (x : Fin 1024) : 0 ≤ (1 - π x (f x)) * (1 / 1024) := by
    have : π x (f x) ≤ 1 := by rw [← (hπ x).2]; exact single_le_sum (f := π x) (fun r _ => (hπ x).1 r) (mem_univ _)
    exact mul_nonneg (by linarith) (by norm_num)
  refine ⟨fun π hπ => ?_, fun π hπ best x _ => ?_⟩
  · simp only [Set.mem_ofPred_eq, zero, law_naming f hπ]
    exact sum_nonneg fun x _ => le1 hπ x
  · have b := best (act_mem f)
    simp only [Set.mem_ofPred_eq, zero, law_naming f hπ] at b
    have z := (sum_eq_zero_iff_of_nonneg fun x _ => le1 hπ x).1 (le_antisymm b (sum_nonneg fun x _ => le1 hπ x)) x (mem_univ x)
    have o : π x (f x) = 1 := by linarith
    have one := (hπ x).2
    funext r
    rw [Fin.sum_univ_two] at one
    simp only [act]
    generalize f x = y at o ⊢
    fin_cases y <;> fin_cases r <;> simp at o ⊢ <;> linarith

/-- Is the state even? Is it below 512? -/
@[expose] public def two (i : Fin 2) (s : Fin 1024) : Fin 2 := if i = 0 then (if s.val % 2 = 0 then 1 else 0) else if s.val < 512 then 1 else 0

private theorem joint_big : Joint big := joint_seen even_mem'

/-- Four values are enough for the two tasks. -/
public theorem four_values : ∃ n ≤ 4, ∃ m : Fin 1024 → Fin n, ServesTasks missed big (fun i => naming (two i)) m :=
  ⟨_, by simpa using card_rows_le_pow (w := big) (h := two), exists_memory_card_rows joint_big fun i => only_best (two i)⟩

/-- Three are not. -/
public theorem not_three {m : Fin 1024 → Fin 3} : ¬ ServesTasks missed big (fun i => naming (two i)) m := by
  classical
  intro serves
  have apart := (serves_iff joint_big.1 (fun i => only_best (two i)) m).1 serves
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin 4 => m (![0, 1, 512, 513] k)) (by simp)
  have a := apart _ _ (occurs _) (occurs _) e
  have a0 := a 0; have a1 := a 1
  fin_cases i <;> fin_cases j <;> simp [two] at ne a0 a1

/-- So every memory that serves both has at least four values, and the memory for both serves the first one alone. -/
public theorem at_least_rows {n : ℕ} {m : Fin 1024 → Fin n} (serves : ServesTasks missed big (fun i => naming (two i)) m) :
    #(actionRows big two) ≤ n ∧ ServesTasks missed big ((fun i => naming (two i)) ∘ fun _ : Unit => 0) m :=
  ⟨by simpa using card_rows_le joint_big.1 (fun i => only_best (two i)) serves, serves_mono _ serves⟩

/-- From such a memory both properties can be known. -/
public theorem both_known {n : ℕ} {m : Fin 1024 → Fin n} (serves : ServesTasks missed big (fun i => naming (two i)) m) :
    Knowledge.Knowable (fun x : {x // Occurs big x} => m x) fun x i => two i x :=
  (serves_iff_knowable joint_big.1 (fun i => only_best (two i)) m).1 serves

end AISafetyAtlas.Examples.Control.JustInTimeModel

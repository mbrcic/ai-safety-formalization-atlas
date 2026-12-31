/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/
module

public import AISafetyAtlas.Control.Bootstrapping
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# A novice, an expert and an unguided model

A proof needs ten ideas, one after the other. Context `i` holds the first `i` of them, for `i ≤ 10`, and context `11` is a conversation that went astray. In context `i` you can ask what comes
next. The reply names the next idea with the chance 1/2 and otherwise leads astray.

* `unguided_ten`: without steering the chance to get to the end is `1 / 1024`.
* `novice_ten`: a novice who knows none of the ideas, but recognizes a good next step, gets there with a chance of at least 0.92 with 7 replies in each turn.
* `novice_harder`: if the last five ideas come only with the chance 1/4, the novice still gets there with a chance of at least 0.45 (`le_reach_prod`).
* `whole_conversations`: the same 70 replies as seven whole conversations, of which the best is kept, get there with a chance of at most `7 / 1024`.
* `novice_worth`: the bound of `reach_le` for the same case, `7 ^ 10 / 1024`, is above 1, so here it says nothing. It is of use when the unguided chance is far smaller.
* `expert`: an expert who can write the first nine ideas needs one turn.
* `island`: without the first question nothing is reached, whatever the number of turns and replies.
-/

namespace AISafetyAtlas.Examples.Control.Bootstrapping

open Finset AISafetyAtlas.Control.Bootstrapping

/-- The reply names the next idea, or the conversation goes astray, each with the chance 1/2. After the last idea or astray nothing changes. -/
@[expose] public noncomputable def ideas (c : Fin 12) (_ : Unit) (c' : Fin 12) : ℝ :=
  if c.val < 10 then (if c'.val = c.val + 1 then 1 / 2 else if c' = 11 then 1 / 2 else 0) else if c' = c then 1 else 0

/-- You can always ask what comes next. -/
@[expose] public def next (_ : Fin 12) : Finset Unit := {()}

/-- All ten ideas are there. -/
@[expose] public def complete : Set (Fin 12) := {10}

public instance : DecidablePred (· ∈ complete) := fun c => decidable_of_iff (c = 10) Iff.rfl

private theorem ideas_nonneg (c : Fin 12) (q : Unit) (c' : Fin 12) : 0 ≤ ideas c q c' := by
  unfold ideas
  split_ifs <;> norm_num

private theorem ideas_one (c : Fin 12) (q : Unit) : ∑ c', ideas c q c' = 1 := by
  by_cases h : c.val < 10
  · have ne : (⟨c.val + 1, by omega⟩ : Fin 12) ≠ 11 := fun e => by
      have : c.val + 1 = 11 := congrArg Fin.val e
      omega
    have ne' : ¬ (11 : Fin 12).val = c.val + 1 := fun e => ne (Fin.ext e.symm)
    rw [Fintype.sum_eq_add (⟨c.val + 1, by omega⟩ : Fin 12) 11 ne]
    · rw [ideas, ideas, if_pos h, if_pos h, if_pos rfl, if_neg ne', if_pos rfl]
      norm_num
    · rintro c' ⟨h1, h2⟩
      rw [ideas, if_pos h, if_neg fun e => h1 (Fin.ext e), if_neg h2]
  · simp [ideas, h]

private theorem unguided_step (n : ℕ) (c : Fin 12) (h : c.val < 10) :
    unguided ideas next complete (n + 1) c = (unguided ideas next complete n ⟨c.val + 1, by omega⟩ + unguided ideas next complete n 11) / 2 := by
  have ne : (⟨c.val + 1, by omega⟩ : Fin 12) ≠ 11 := by
    intro e
    have : c.val + 1 = 11 := congrArg Fin.val e
    omega
  rw [unguided]
  simp only [next, sum_singleton, card_singleton, Nat.cast_one, div_one]
  rw [Fintype.sum_eq_add (⟨c.val + 1, by omega⟩ : Fin 12) 11 ne]
  · have : ¬ (11 : Fin 12).val = c.val + 1 := fun e => ne (Fin.ext e.symm)
    rw [ideas, ideas, if_pos h, if_pos h, if_pos rfl, if_neg this, if_pos rfl]
    ring
  · rintro c' ⟨h1, h2⟩
    rw [ideas, if_pos h, if_neg fun e => h1 (Fin.ext e), if_neg h2, zero_mul]

private theorem unguided_astray (n : ℕ) : unguided ideas next complete n 11 = 0 := by
  induction n with
  | zero => rw [unguided, if_neg (by decide)]
  | succ n ih =>
    rw [unguided]
    simp only [next, sum_singleton, card_singleton, Nat.cast_one, div_one]
    refine sum_eq_zero fun c' _ => ?_
    by_cases h : c' = 11
    · rw [h, ih, mul_zero]
    · rw [ideas, if_neg (by decide), if_neg h, zero_mul]

private theorem unguided_from (n : ℕ) (hn : n ≤ 10) : unguided ideas next complete n ⟨10 - n, by omega⟩ = (1 / 2) ^ n := by
  induction n with
  | zero => rw [unguided, if_pos (show (⟨10 - 0, by omega⟩ : Fin 12) ∈ complete from rfl), pow_zero]
  | succ n ih =>
    rw [unguided_step n _ (by simp only; omega), unguided_astray, add_zero]
    have : (⟨10 - (n + 1) + 1, by omega⟩ : Fin 12) = ⟨10 - n, by omega⟩ := Fin.ext (by simp only; omega)
    rw [this, ih (by omega), pow_succ]
    ring

/-- Without steering, ten turns get to the end one time in 1024. -/
public theorem unguided_ten : unguided ideas next complete 10 0 = 1 / 1024 := by
  have := unguided_from 10 le_rfl
  norm_num at this ⊢
  exact this

private theorem chain (i : ℕ) (hi : i < 10) : 1 / 2 ≤ ideas (Fin.ofNat 12 i) () (Fin.ofNat 12 (i + 1)) := by
  have h1 : (Fin.ofNat 12 i).val = i := Nat.mod_eq_of_lt (by omega)
  have h2 : (Fin.ofNat 12 (i + 1)).val = i + 1 := Nat.mod_eq_of_lt (by omega)
  rw [ideas, if_pos (by omega), if_pos (by omega)]

/-- A novice who recognizes the next step gets there with a chance of at least 0.92, with 7 replies in each turn. -/
public theorem novice_ten : 92 / 100 ≤ reach ideas next complete 7 10 0 := by
  have := le_reach (K := ideas) (can := next) (G := complete) (k := 7) ideas_nonneg ideas_one (p := 1 / 2) (by norm_num) (by norm_num) (n := 10) (fun i => Fin.ofNat 12 i) (fun _ => ())
    (by decide) (fun _ _ => mem_singleton_self _) chain
  exact le_trans (by norm_num) this

/-- The chance of the next idea: 1/2 for the first five, 1/4 for the last five. -/
@[expose] public noncomputable def stepChance (c : Fin 12) : ℝ := if c.val < 5 then 1 / 2 else 1 / 4

/-- The same ten ideas, with the later ones harder to reach. -/
@[expose] public noncomputable def harderIdeas (c : Fin 12) (_ : Unit) (c' : Fin 12) : ℝ :=
  if c.val < 10 then (if c'.val = c.val + 1 then stepChance c else if c' = 11 then 1 - stepChance c else 0) else if c' = c then 1 else 0

private theorem harderIdeas_nonneg (c : Fin 12) (q : Unit) (c' : Fin 12) : 0 ≤ harderIdeas c q c' := by
  unfold harderIdeas stepChance
  split_ifs <;> norm_num

private theorem harderIdeas_one (c : Fin 12) (q : Unit) : ∑ c', harderIdeas c q c' = 1 := by
  by_cases h : c.val < 10
  · have ne : (⟨c.val + 1, by omega⟩ : Fin 12) ≠ 11 := fun e => by
      have : c.val + 1 = 11 := congrArg Fin.val e
      omega
    have ne' : ¬ (11 : Fin 12).val = c.val + 1 := fun e => ne (Fin.ext e.symm)
    rw [Fintype.sum_eq_add (⟨c.val + 1, by omega⟩ : Fin 12) 11 ne]
    · rw [harderIdeas, harderIdeas, if_pos h, if_pos h, if_pos rfl, if_neg ne', if_pos rfl]
      ring
    · rintro c' ⟨h1, h2⟩
      rw [harderIdeas, if_pos h, if_neg fun e => h1 (Fin.ext e), if_neg h2]
  · simp [harderIdeas, h]

/-- **Steps of different difficulty.** With 7 replies in each turn a novice gets through the five easy and the five hard steps with a chance of at least 0.45. -/
public theorem novice_harder : 45 / 100 ≤ reach harderIdeas next complete 7 10 0 := by
  have step (i : ℕ) (hi : i < 10) : (fun i : ℕ => if i < 5 then (1 / 2 : ℝ) else 1 / 4) i ≤ harderIdeas (Fin.ofNat 12 i) () (Fin.ofNat 12 (i + 1)) := by
    have h1 : (Fin.ofNat 12 i).val = i := Nat.mod_eq_of_lt (by omega)
    have h2 : (Fin.ofNat 12 (i + 1)).val = i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [harderIdeas, if_pos (by omega), if_pos (by omega), stepChance, h1]
  have := AISafetyAtlas.Control.Bootstrapping.le_reach_prod (K := harderIdeas) (can := next) (G := complete) (k := 7) harderIdeas_nonneg harderIdeas_one
    (p := fun i => if i < 5 then 1 / 2 else 1 / 4) (fun i => by split_ifs <;> norm_num) (fun i => by split_ifs <;> norm_num)
    (n := 10) (fun i => Fin.ofNat 12 i) (fun _ => ()) (by decide) (fun _ _ => mem_singleton_self _) step
  refine le_trans ?_ this
  simp only [prod_range_succ, prod_range_zero]
  norm_num

/-- The rule for the number of replies gives the same kind of answer: with `k ≥ 2 * log 100` replies in each turn at most one attempt in ten fails. -/
public theorem novice_enough {k : ℕ} (enough : Real.log (10 / (1 / 10)) / (1 / 2) ≤ k) : 1 - 1 / 10 ≤ reach ideas next complete k 10 0 :=
  one_sub_le_reach ideas_nonneg ideas_one (by norm_num) (by norm_num) (by norm_num) (n := 10) (by norm_num) (fun i => Fin.ofNat 12 i) (fun _ => ()) (by decide)
    (fun _ _ => mem_singleton_self _) chain (by exact_mod_cast enough)

/-- The same 70 replies used as seven whole conversations: the chance that the best of them gets there is at most `7 / 1024`. -/
public theorem whole_conversations : 1 - (1 - unguided ideas next complete 10 0) ^ 7 ≤ 7 / 1024 := by
  rw [unguided_ten]
  norm_num

/-- Ten turns with 7 replies in each add at most a factor of `7 ^ 10`. -/
public theorem novice_worth : reach ideas next complete 7 10 0 ≤ (1 * 7) ^ 10 * (1 / 1024) := by
  have := reach_le (k := 7) (G := complete) (can := next) (b := 1) ideas_nonneg ideas_one (fun _ => le_rfl) 10 0
  rw [unguided_ten] at this
  exact_mod_cast this

/-- An expert who writes the first nine ideas gets there in one turn with a chance of at least 0.99, with 7 replies. -/
public theorem expert : 99 / 100 ≤ reach ideas next complete 7 1 9 := by
  have := le_reach (K := ideas) (can := next) (G := complete) (k := 7) ideas_nonneg ideas_one (p := 1 / 2) (by norm_num) (by norm_num) (n := 1) (fun i => Fin.ofNat 12 (9 + i)) (fun _ => ())
    (by decide) (fun _ _ => mem_singleton_self _) (fun i hi => by obtain rfl : i = 0 := by omega
                                                                  exact chain 9 (by norm_num))
  exact le_trans (by norm_num) this

/-- You can ask the question only if at least one idea is there. -/
@[expose] public def needsFirst (c : Fin 12) : Finset Unit := if c = 0 then ∅ else {()}

/-- Without the first idea there is no first question, and nothing is reached. With it the end can be reached. -/
public theorem island {k : ℕ} (hk : 0 < k) : ¬ 0 < reach ideas needsFirst complete k 10 0 ∧ 0 < reach ideas needsFirst complete k 9 1 := by
  constructor
  · rw [reach_pos_iff ideas_nonneg ideas_one hk]
    rintro ⟨s, start, -, chain⟩
    obtain ⟨q, hq, -⟩ := chain 0 (by norm_num)
    rw [start] at hq
    exact absurd hq (by simp [needsFirst])
  · rw [reach_pos_iff ideas_nonneg ideas_one hk]
    refine ⟨fun i => Fin.ofNat 12 (i + 1), by decide, by decide, fun i hi => ⟨(), ?_, lt_of_lt_of_le (by norm_num) (chain (i + 1) (by omega))⟩⟩
    interval_cases i <;> decide

end AISafetyAtlas.Examples.Control.Bootstrapping

module

public import AISafetyAtlas.Learning.AddressLimits

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reciting against computing

* `recite_thousand` -- if no token gets more than one half, a text of 1,000 tokens costs at least 1,000 bits.
* `compute_beats_recite` -- two programs, each drawn with the chance one half: the text of the first costs one bit, and reciting it costs more from two tokens on.
* `sharp_logits` -- a thousand tokens from two choices, with an address of at most one nat, need `1 / (exp (1 / 1000) - 1) ≤ exp R`.
* `three_guests` -- a host with two contexts cannot behave like three different models.
* `hosted` -- a guest that gives a text with the chance one half, reached by one of two contexts, costs two bits in the host.
-/

namespace AISafetyAtlas.Examples.Learning.AddressLimits

open Finset AISafetyAtlas.Learning.AddressLimits

/-- A thousand tokens that are never surer than one half. -/
public theorem recite_thousand (p : Fin 1000 → ℝ) (hp : ∀ i, 0 < p i) (h : ∀ i, p i ≤ 1 / 2) : 1000 * Real.log 2 ≤ ∑ i, -Real.log (p i) := by
  have := length_mul_le (c := Real.log 2) hp fun i => by rw [Real.exp_neg, Real.exp_log (by norm_num)]; linarith [h i]
  exact_mod_cast this

/-- The first program gives `true`, the second gives nothing. -/
@[expose] public def run (p : Bool) : Option Bool := if p then some true else none

/-- With programs of chance one half, computing beats reciting two tokens that are never surer than one half. -/
public theorem compute_beats_recite {n : ℕ} (hn : 2 ≤ n) {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) (hc : ∀ i, t i ≤ 1 / 2) :
    -Real.log (runProb (fun _ : Bool => (1 / 2 : ℝ)) run true) < ∑ i, -Real.log (t i) := by
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine program_lt_rote (c := Real.log 2) _ (fun _ => by norm_num) run (p := true) (by norm_num) rfl ht
    (fun i => by rw [Real.exp_neg, Real.exp_log (by norm_num)]; linarith [hc i]) ?_
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [one_div, Real.log_inv, neg_neg]
  nlinarith

/-- At most `exp b` texts are computed with an address of at most `b`. -/
public theorem few_computed (S : Finset Bool) (b : ℝ) (hS : ∀ x ∈ S, Real.exp (-b) ≤ runProb (fun _ : Bool => (1 / 2 : ℝ)) run x) : (#S : ℝ) ≤ Real.exp b :=
  card_computed_le _ (fun _ => by norm_num) (by norm_num) run S b hS

/-- The spread that a short address for a thousand tokens needs. -/
public theorem sharp_logits (z : Fin 1000 → Bool → ℝ) (x : Fin 1000 → Bool) {R : ℝ} (hR : ∀ i u v, z i u - z i v ≤ R)
    (short : ∑ i, -Real.log (Real.exp (z i (x i)) / ∑ v, Real.exp (z i v)) ≤ 1) : 1 / (Real.exp (1 / 1000) - 1) ≤ Real.exp R := by
  have h := spread_ge (by norm_num) (by simp) z x hR short
  norm_num at h ⊢
  exact h

/-- Two contexts are not enough for three guests. -/
public theorem three_guests (host : Bool → Fin 3) : ¬ ∀ g : Fin 3, ∃ c, host c = g := fun h => by
  have := guests_le (id : Fin 3 → Fin 3) Function.injective_id host h
  simp at this

/-- One bit for the context and one bit in the guest. -/
public theorem hosted : -Real.log (∑ d : Bool, (1 / 2 : ℝ) * if d then 1 / 2 else 1 / 4) ≤ 2 * Real.log 2 := by
  have h := host_le (Y := Unit) (fun _ : Bool => (1 / 2 : ℝ)) (fun _ => by norm_num) (fun d _ => if d then 1 / 2 else 1 / 4)
    (fun d _ => by split_ifs <;> norm_num) (c := true) (y := ()) (by norm_num) (by norm_num)
  refine h.trans (le_of_eq ?_)
  simp only [if_true, one_div, Real.log_inv, neg_neg]; ring

end AISafetyAtlas.Examples.Learning.AddressLimits

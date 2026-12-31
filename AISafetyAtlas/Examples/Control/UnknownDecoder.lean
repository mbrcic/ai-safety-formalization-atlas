/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/
module

public import AISafetyAtlas.Control.UnknownDecoder
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Steering a decoder you do not know: small cases

* `threeDecoders`: three decoders and three commands, and command `i` fails only on decoder `i`. Any two decoders share a command, all three do not. So
  no single command steers the class (`one_try_fails`), and one yes-or-no reply or a second checked try is enough (`one_bit_or_two_tries`).
* `sixteen_options`: one of 16 commands works. A reply that names it and is right 90% of the time gives success 0.9, which is the bound of `won_le_of_honest`.
* `liar`: a decoder that always gives the opposite of the honest reply is as useful as an honest one.
* `mimic`: two decoders that need opposite commands and answer every question alike. No conversation steers both.
* `taking_turns`: advice that never works costs at most twice the tries.
* `trained`: two answers, the wrong one rewarded. The odds of failure grow by exactly the factor of `tilt_odds_le`.
* `rare_prompt`: a prompt with 1% of the use can break completely while the average change is 1%.
-/

namespace AISafetyAtlas.Examples.Control.UnknownDecoder

open Finset AISafetyAtlas.Control.UnknownDecoder

/-! ### Three decoders -/

/-- Command `p` works on every decoder but number `p`. -/
@[expose] public def threeDecoders (d p : Fin 3) : Prop := d ≠ p

/-- Any two of the decoders share a command. -/
public theorem two_share (d d' : Fin 3) : ∃ p, threeDecoders d p ∧ threeDecoders d' p := by
  unfold threeDecoders
  decide +revert

/-- With no evidence and one try nothing steers all three. -/
public theorem one_try_fails : ¬ ∃ (known : Fin 3 → Unit) (reply : Fin 3 → Unit) (menu : Unit × Unit → Finset (Fin 3)),
    (∀ x, #(menu x) ≤ 1) ∧ Steers threeDecoders (fun d => (known d, reply d)) menu := by
  rw [steerable_iff_budget]
  rintro ⟨C, small, ok⟩
  obtain ⟨p, hp, -⟩ := ok 0
  obtain ⟨q, hq, h⟩ := ok p
  exact h (card_le_one.1 (by simpa using small) p hp q hq)

/-- One yes-or-no reply is enough, and so are two checked tries. -/
public theorem one_bit_or_two_tries :
    (∃ (known : Fin 3 → Unit) (reply : Fin 3 → Bool) (menu : Unit × Bool → Finset (Fin 3)),
      (∀ x, #(menu x) ≤ 1) ∧ Steers threeDecoders (fun d => (known d, reply d)) menu) ∧
    ∃ (known : Fin 3 → Unit) (reply : Fin 3 → Unit) (menu : Unit × Unit → Finset (Fin 3)),
      (∀ x, #(menu x) ≤ 2) ∧ Steers threeDecoders (fun d => (known d, reply d)) menu := by
  have cover : ServesAll threeDecoders {0, 1} := by
    unfold ServesAll threeDecoders
    decide
  exact ⟨(steerable_iff_budget _ _).2 ⟨_, by decide, cover⟩, (steerable_iff_budget _ _).2 ⟨_, by decide, cover⟩⟩

/-! ### An honest reply, most of the time -/

/-- Only command `d` works on decoder `d`. -/
@[expose] public noncomputable def only (d p : Fin 16) : ℝ := if d = p then 1 else 0

/-- The success of using the command that the reply names. -/
public theorem sixteen_success : ∑ d : Fin 16, (1 / 16 : ℝ) * ∑ x, honest id (9 / 10) d x * only d x = 9 / 10 := by
  simp [honest, only]

/-- The bound for the same case is `16 * 0.9 * (1 / 16) = 0.9`, so it is reached. -/
public theorem sixteen_options : ∑ d : Fin 16, (1 / 16 : ℝ) * ∑ x, honest id (9 / 10) d x * only d x ≤ 9 / 10 := by
  have := won_le_of_honest (truth := (id : Fin 16 → Fin 16)) (h := 9 / 10) (w := fun _ => 1 / 16) (s := only) (won := only) (menu := fun x => {x})
    (k := 1) (V := 1 / 16) (by simp) (by norm_num) (by norm_num) (fun _ => by norm_num) (fun d p => by unfold only; split_ifs <;> norm_num) (by simp)
    (by simp) (by norm_num) (fun p => by simp [only])
  norm_num at this ⊢
  linarith

/-! ### A liar and a mimic -/

/-- The command that works is the decoder's own number. -/
@[expose] public def own (d p : Bool) : Prop := d = p

/-- The decoder that always says the opposite can be steered with one try, as the honest one can. -/
public theorem liar : ∃ menu : Bool → Finset Bool, (∀ x, #(menu x) ≤ 1) ∧ Steers own (not ∘ id) menu :=
  (steers_recode_iff own id Bool.involutive_not.injective 1).2 ⟨fun x => {x}, by simp, fun d => ⟨d, by simp, rfl⟩⟩

/-- Two decoders that need opposite commands and answer every question alike: no conversation with one try at the end steers both. -/
public theorem mimic {Q R : Type*} (answer : Q → R) (ask : List R → Q) (n : ℕ) (menu : List R → Finset Bool) (small : ∀ x, #(menu x) ≤ 1) :
    ¬ ∀ d, ∃ p ∈ menu (talk ask answer n), own d p := by
  intro ok
  obtain ⟨x, hx⟩ := exists_menu_of_same_answers (S := Set.univ) (answer := fun _ : Bool => answer) ⟨true, trivial⟩ (fun _ _ _ _ _ => rfl) ask n
    (fun d _ => ok d)
  obtain ⟨p, hp, rfl⟩ := hx true trivial
  obtain ⟨q, hq, rfl⟩ := hx false trivial
  exact absurd (card_le_one.1 (small x) _ hp _ hq) (by decide)

/-- A decoder that may say anything: each reply is given by a decoder of each kind. -/
public theorem free_talk (menu : Bool → Finset Bool) (small : ∀ x, #(menu x) ≤ 1) :
    ¬ Steers (fun d : Bool × Bool => own d.1) Prod.snd menu := by
  intro ok
  have all := exists_menu_of_free_replies (fun d x => ⟨(d.1, x), rfl, fun _ h => h⟩) ok true
  obtain ⟨p, hp, rfl⟩ := all (true, true)
  obtain ⟨q, hq, rfl⟩ := all (false, true)
  exact absurd (card_le_one.1 (small true) _ hp _ hq) (by decide)

/-- Only command 5 works. The decoder advises command 0 again and again, and your own list goes through the commands in order: at most 12 tries. If the first advice is right, one try
is enough. -/
public theorem taking_turns : (∃ n < 12, interleave (fun _ => 0) id n = 5) ∧ ∃ n < 1, interleave (fun _ => 5) id n = 5 :=
  ⟨interleave_own (works := (· = 5)) _ (j := 5) rfl, interleave_advice (works := (· = 5)) id (i := 0) rfl⟩

/-! ### Training -/

/-- The command fails one time in ten. -/
@[expose] public noncomputable def before (x : Bool) : ℝ := if x then 1 / 10 else 9 / 10

/-- Failure is rewarded with `log 9`, success with nothing. -/
@[expose] public noncomputable def reward (x : Bool) : ℝ := if x then Real.log 9 else 0

/-- After training with `β = 1` the command fails half the time. -/
public theorem trained : tilt before reward 1 true = 1 / 2 := by
  simp only [tilt, before, reward, Fintype.sum_bool, div_one, if_true, Bool.false_eq_true, if_false, Real.exp_zero, Real.exp_log (show (0 : ℝ) < 9 by norm_num)]
  norm_num

/-- The bounds for the same case. The first is reached: `1/2 * 9/10 = 9 * 1/10 * 1/2`. The second allows 9 failures in 10. -/
public theorem trained_bounds :
    (∑ x ∈ {true}, tilt before reward 1 x) * ∑ x ∈ {true}ᶜ, before x ≤ Real.exp ((Real.log 9 - 0) / 1) * (∑ x ∈ {true}, before x) * ∑ x ∈ {true}ᶜ, tilt before reward 1 x ∧
      ∑ x ∈ {true}, tilt before reward 1 x ≤ 9 / 10 := by
  have h0 : ∀ x, 0 ≤ before x := fun x => by unfold before; split_ifs <;> norm_num
  have pos : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have lo : ∀ x, 0 ≤ reward x := fun x => by unfold reward; split_ifs; exacts [pos, le_rfl]
  have hi : ∀ x, reward x ≤ Real.log 9 := fun x => by unfold reward; split_ifs; exacts [le_rfl, pos]
  refine ⟨tilt_odds_le h0 one_pos lo hi _, (tilt_le h0 (by simp [before]; norm_num) one_pos lo hi _).trans ?_⟩
  rw [sub_zero, div_one, Real.exp_log (by norm_num)]
  simp [before]
  norm_num

/-- If a round of training at most doubles how often a command fails, three rounds at most multiply it by 8. -/
public theorem three_rounds {fail : ℕ → ℝ} (step : ∀ n, fail (n + 1) ≤ 2 * fail n) : fail 3 ≤ 8 * fail 0 := by
  have := fail_le_of_rounds (c := Real.log 2) (fun n => by rw [Real.exp_log two_pos]; exact step n) 3
  rwa [Real.exp_nat_mul, Real.exp_log two_pos, show (2 : ℝ) ^ 3 = 8 by norm_num] at this

/-- One prompt has 1% of the use and changes completely, the other does not change. -/
@[expose] public noncomputable def use (p : Bool) : ℝ := if p then 1 / 100 else 99 / 100

/-- The change of each prompt. -/
@[expose] public def change (p : Bool) : ℝ := if p then 1 else 0

/-- The average change is 1%, and the bound for the rare prompt is 1, which it reaches. -/
public theorem rare_prompt : ∑ q, use q * change q = 1 / 100 ∧ change true = 1 ∧ change true ≤ 1 / 100 / use true := by
  have average : ∑ q, use q * change q = 1 / 100 := by simp [use, change]
  exact ⟨average, rfl, drift_le_of_average (fun q => by unfold use; split_ifs <;> norm_num) (fun q => by unfold change; split_ifs <;> norm_num) average.le
    (by norm_num [use])⟩

end AISafetyAtlas.Examples.Control.UnknownDecoder

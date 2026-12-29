module

public import AISafetyAtlas.Oversight.MemoryWipe

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Wiping the memory between rounds, in numbers

* `two_rounds` -- two rounds and one audit: without memory the AI wins with at most 25 percent if the first round is audited, and it can reach that.
* `with_memory` -- with memory it wins with at most 50 percent if the audited round is drawn at random, and no plan is better.
* `twice` -- so wiping the memory halves the chance.
* `few_audits` -- with 2 audits in 20 rounds the chance is at least 90 percent divided by `e`, so more than 33 percent. The exact value is about 70.
* `front_is_best` -- without memory, audits in the first rounds beat even chances.
* `if_it_remembers` -- but if the AI remembers after all, it wins for sure.
-/

namespace AISafetyAtlas.Examples.Oversight.MemoryWipe

open AISafetyAtlas.Oversight.MemoryWipe Finset Real

private theorem quarter : forgetfulValue 2 1 = 1 / 4 := by norm_num [forgetfulValue]

/-- **Two rounds, one audit, no memory.** -/
public theorem two_rounds : (∀ q ∈ Set.Icc (0 : ℝ) 1, forgetful 2 (first 1) q ≤ 1 / 4) ∧
    ∃ q ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℕ → ℝ, (∀ t, 0 ≤ p t) → (∀ t, p t ≤ 1) → ∑ t ∈ range 2, p t ≤ (1 : ℕ) → 1 / 4 ≤ forgetful 2 p q := by
  rw [← quarter]
  exact ⟨fun q hq => forgetful_le (by norm_num) (by norm_num) hq, forgetful_reached (by norm_num) (by norm_num)⟩

/-- **With memory.** One of the two rounds is audited, in a random order. -/
public theorem with_memory : (∀ plan : List Bool → ℝ, (∀ s, plan s ≤ 1) →
      (∑ σ : Equiv.Perm (Fin 2), remembering plan [] (List.ofFn ((fun t : Fin 2 => decide (t = 0)) ∘ σ))) / (2).factorial ≤ 1 / 2) ∧
    ∀ w : Finset (Fin 2) → ℝ, ∑ S, w S = 1 → (∀ S, w S ≠ 0 → #S = 1) → ∃ t, 1 / 2 ≤ ∑ S, if t ∈ S then 0 else w S := by
  refine ⟨fun plan h => ?_, fun w h1 h2 => ?_⟩
  · have := remembering_le h (T := 2) (by norm_num) fun t => decide (t = 0)
    have c : #{t : Fin 2 | decide (t = 0) = true} = 1 := by decide
    rw [c] at this; norm_num at this ⊢; exact this
  · have := remembering_reached (T := 2) (by norm_num) h1 h2
    norm_num at this ⊢; exact this

/-- **Half of the rounds audited: a factor of two.** -/
public theorem twice : 1 - (10 : ℝ) / 20 = 2 * forgetfulValue 20 10 := by have := worth_half (B := 10) (by norm_num); norm_num at this ⊢; exact this

/-- **Few audits.** -/
public theorem few_audits : 33 / 100 ≤ forgetfulValue 20 2 := by
  have h := worth_le (T := 20) (B := 2) (by norm_num) (by norm_num)
  have e := exp_one_lt_d9
  have v : 0 ≤ forgetfulValue 20 2 := by unfold forgetfulValue; exact mul_nonneg (by norm_num) (by positivity)
  norm_num at h
  nlinarith

/-- **Audits first.** Against the same chance of an attack in each of 10 rounds, 5 audits at the start are at least as good as a chance of one half in each. -/
public theorem front_is_best {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : forgetful 10 (first 5) q ≤ forgetful 10 (fun _ => 1 / 2) q :=
  audits_first (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (by norm_num) hq

/-- **If the memory leaks,** three audits at the start of ten rounds never catch the AI. -/
public theorem if_it_remembers : ∃ plan : List Bool → ℝ, (∀ s, plan s ∈ Set.Icc (0 : ℝ) 1) ∧
    remembering plan [] (List.replicate 3 true ++ List.replicate (10 - 3) false) = 1 := leak 3 (by norm_num)

end AISafetyAtlas.Examples.Oversight.MemoryWipe

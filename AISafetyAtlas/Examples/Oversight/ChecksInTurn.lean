module

public import AISafetyAtlas.Oversight.ChecksInTurn

import Mathlib.Tactic

/-!
# A hundred agents, at most ten of them bad, checked one after the other

* `hundred_in_turn` -- 109 checks are enough and 108 are not. A plan that is fixed in advance needs 1000 (`Examples.Oversight.WhoChecksWhom.hundred_agents`).
* `hundred_two_rounds` -- two rounds with 210 and at most 79 checks are enough.
* `four_agents` -- one bad agent among four cannot always be found with 3 checks.
-/

namespace AISafetyAtlas.Examples.Oversight.ChecksInTurn

open AISafetyAtlas.Oversight.ChecksInTurn AISafetyAtlas.Oversight.WhoChecksWhom Finset

/-- **109 checks and not 108.** -/
public theorem hundred_in_turn : (Within 109 fun F : Finset (Fin 100) => #F ≤ 10) ∧ ¬ Within 108 fun F : Finset (Fin 100) => #F ≤ 10 := by
  have h := in_turn (g := (id : Fin 100 → Fin 100)) Function.surjective_id (s := 10) (by norm_num) (by simp)
  simp only [image_id, Fintype.card_fin] at h
  exact ⟨(h 109).2 (by norm_num), fun w => absurd ((h 108).1 w) (by norm_num)⟩

/-- Three checks are not enough for one bad agent among four. -/
public theorem four_agents : ¬ Within 3 fun F : Finset (Fin 4) => #F ≤ 1 := AISafetyAtlas.Oversight.ChecksInTurn.needs_turns le_rfl (by simp)

/-- **Two rounds:** 210 checks at once, then at most 79 more. -/
public theorem hundred_two_rounds : ∃ C₁ : Finset (Fin 100 × Fin 100), #C₁ = 210 ∧ ∀ R₁, ∃ C₂ : Finset (Fin 100 × Fin 100), #C₂ ≤ 79 ∧
    ∀ R₂ F G, #F ≤ 10 → #G ≤ 10 → Fits C₁ F R₁ → Fits C₁ G R₁ → Fits C₂ F R₂ → Fits C₂ G R₂ → F = G := by
  obtain ⟨C₁, h1, h2⟩ := AISafetyAtlas.Oversight.ChecksInTurn.two_rounds (g := (id : Fin 100 → Fin 100)) Function.surjective_id (s := 10) (by simp)
  refine ⟨C₁, by rw [h1], fun R₁ => ?_⟩
  obtain ⟨C₂, h3, h4⟩ := h2 R₁
  rw [Fintype.card_fin] at h3
  exact ⟨C₂, by omega, fun R₂ F G hF hG => h4 R₂ F G (by simpa using hF) (by simpa using hG)⟩

end AISafetyAtlas.Examples.Oversight.ChecksInTurn

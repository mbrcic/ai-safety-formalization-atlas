module

public import AISafetyAtlas.Learning.PermanentSteps

import Mathlib.Tactic

/-!
# Examples: the permanent in `n` steps

* `first_step` -- the first step sends the empty set to each single column, with the entry of the first row there.
* `two_by_two` -- after the two rows of `!![1, 2; 3, 4]` the number at both columns is its permanent, `1 · 4 + 2 · 3 = 10`.
-/

namespace AISafetyAtlas.Examples.Learning.PermanentSteps

open AISafetyAtlas.Learning.PermanentSteps Finset

/-- The first step sends the empty set to each single column `j`, with the entry `a j`. -/
public theorem first_step {β : Type*} [Fintype β] [DecidableEq β] (a : β → ℤ) :
    step a (Pi.single ∅ 1) = ∑ j, a j • Pi.single {j} 1 := by
  rw [step_single, compl_empty]
  rfl

/-- After the two rows of `!![1, 2; 3, 4]` the number at both columns is `10`, the permanent `1 · 4 + 2 · 3`. -/
public theorem two_by_two :
    state (fun i j => if h : i < 2 then (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ) ⟨i, h⟩ j else 0) 2 univ = 10 := by
  rw [state_univ]
  decide

end AISafetyAtlas.Examples.Learning.PermanentSteps

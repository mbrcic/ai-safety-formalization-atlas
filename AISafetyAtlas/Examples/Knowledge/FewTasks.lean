module

public import AISafetyAtlas.Knowledge.FewTasks

import Mathlib.Tactic

/-!
# Few tasks per worker, in numbers

* `three_tasks` -- with up to three tasks per worker, gross losses that differ by one sixteenth cannot be told apart, however many workers take part.
* `both_are_populations` -- the two populations are laws, with the same average.
* `five_tasks_hide` -- with five tasks, 9.4 percent looks like 6.3 percent.
* `one_worker` -- the records of one worker have the same chances.
-/

namespace AISafetyAtlas.Examples.Knowledge.FewTasks

open AISafetyAtlas.Knowledge.FewTasks Finset

/-- **Three tasks per worker.** -/
public theorem three_tasks : loss 2 (oddSkills 2) - loss 2 (evenSkills 2) = 1 / 16 ∧
    ∀ (u W : ℕ) (φ : (Fin W → Fin (u + 1) × Fin (3 + 1)) → ℝ), verdict 2 (evenSkills 2) u 3 W φ = verdict 2 (oddSkills 2) u 3 W φ := by
  refine ⟨?_, fun u W φ => no_study (by norm_num) u W φ⟩
  have := (loss_gap (m := 2) (by norm_num)).1
  norm_num [Nat.choose] at this; linarith

/-- **Both are populations, with the same average.** -/
public theorem both_are_populations : ∑ k ∈ range (2 * 3 + 1), evenSkills 3 k = 1 ∧ ∑ k ∈ range (2 * 3 + 1), oddSkills 3 k = 1 ∧
    ∑ k ∈ range (2 * 3 + 1), evenSkills 3 k * skill 3 k = ∑ k ∈ range (2 * 3 + 1), oddSkills 3 k * skill 3 k :=
  ⟨(populations (by norm_num)).2.1, (populations (by norm_num)).2.2, (same_average (by norm_num)).1.trans (same_average (by norm_num)).2.symm⟩

/-- **Five tasks hide three points.** -/
public theorem five_tasks_hide : 3 / 100 < loss 3 (evenSkills 3) - loss 3 (oddSkills 3) := by
  rw [five_tasks.1, five_tasks.2.1]; norm_num

/-- **One worker, 10 tasks without the tool and 5 with it.** -/
public theorem one_worker (x y : ℕ) : record 3 (evenSkills 3) 10 5 x y = record 3 (oddSkills 3) 10 5 x y := same_records (by norm_num) 10 x y

end AISafetyAtlas.Examples.Knowledge.FewTasks

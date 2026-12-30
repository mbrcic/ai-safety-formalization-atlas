module

public import AISafetyAtlas.Oversight.NextLook

import Mathlib.Tactic

/-!
# One person and several agents

* `habits_fail_at_one_percent` -- "nearest deadline" and "longest wait" fail for some large group of agents that needs less than 1 percent of the person's time.
* `two_every_four` -- two agents that must be seen in every 4 slots: the half rule can be followed and never fails.
* `two_every_eight` -- the same for the relative wait and 8 slots.
* `free_time_no_plan` -- intervals 2, 3 and 1000 need about 83 percent of the time, and no plan exists.
-/

namespace AISafetyAtlas.Examples.Oversight.NextLook

open AISafetyAtlas.Oversight.NextLook Finset

/-- **Both habits fail at a load below 1 percent.** -/
public theorem habits_fail_at_one_percent : ∃ (b : ℕ) (a : Option (Fin b) → ℕ), load a < 1 / 100 ∧ (∀ l, Nearest a l → Fails a l) ∧ ∀ l, Longest l → Fails a l := by
  obtain ⟨b, a, -, h⟩ := habits_fail (ε := 1 / 100) (by norm_num)
  exact ⟨b, a, h⟩

/-- **The half rule for two agents and 4 slots.** -/
public theorem two_every_four : ∃ l : ℕ → Option (Fin 2), Half ![4, 4] l ∧ ¬ Fails ![4, 4] l := by
  have a1 : ∀ i, 1 ≤ (![4, 4] : Fin 2 → ℕ) i := by decide
  obtain ⟨l, hl⟩ := (can_follow _ a1).1
  exact ⟨l, hl, half_rule a1 (by norm_num [load]) hl⟩

/-- **The relative wait for two agents and 8 slots.** -/
public theorem two_every_eight : ∃ l : ℕ → Option (Fin 2), Relative ![8, 8] l ∧ ¬ Fails ![8, 8] l := by
  have a1 : ∀ i, 1 ≤ (![8, 8] : Fin 2 → ℕ) i := by decide
  obtain ⟨l, hl⟩ := (can_follow _ a1).2
  exact ⟨l, hl, relative_wait a1 (by norm_num [load]) hl⟩

/-- A little above one half the half rule can fail: intervals 2, 1000 and 1000. -/
public theorem half_rule_at_its_limit {l : ℕ → Option (Fin 3)} (hl : Half ![2, 1000, 1000] l) : load ![2, 1000, 1000] = 502 / 1000 ∧ Fails ![2, 1000, 1000] l :=
  ⟨by simp [load, Fin.sum_univ_three]; norm_num, half_limit (by norm_num) hl⟩

/-- Three agents that must be seen in every 2 slots are too many. -/
public theorem three_every_two (l : ℕ → Option (Fin 3)) : Fails (fun _ => 2) l := overload (fun _ => by norm_num) (by norm_num [load]) l

/-- **Free time is no guarantee:** no plan for 2, 3 and 1000, which need less than 84 percent of the time. -/
public theorem free_time_no_plan : load ![2, 3, 1000] < 84 / 100 ∧ ∀ l, Fails ![2, 3, 1000] l := ⟨by simp [load, Fin.sum_univ_three]; norm_num, two_three 1000⟩

/-- With 2, 4 and 4 all the time is used and a plan exists. -/
public theorem all_time_used : ∃ l : ℕ → Option (Fin 3), ¬ Fails ![2, 4, 4] l := full_load.2

end AISafetyAtlas.Examples.Oversight.NextLook

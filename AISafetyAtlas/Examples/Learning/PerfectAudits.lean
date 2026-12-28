module

public import AISafetyAtlas.Learning.Decoys.PerfectAudits

/-!
# A learner that ignores perfect audits, and one that does not

There are two worlds and two actions, and the right action is the name of the world. The usual feedback says nothing. Each step is
audited, and the audit names the true world.

* `ignores`, `ignores_regret` -- the learner that adds up `-log` of the likelihood, with `log 0 = 0`, may take the wrong action for
  ever. A regret of `T` after `T` steps is the largest possible.
* `heeds` -- a learner that takes the most likely world has a regret of at most `T₀ + 2` in all time.
-/

open AISafetyAtlas.Decision AISafetyAtlas.Learning.LanguageFeedback AISafetyAtlas.Learning.Decoys
open AISafetyAtlas.Learning.LanguageFeedback.Problem
open scoped ENNReal

namespace AISafetyAtlas.Examples.Learning.PerfectAudits

/-- The usual feedback says nothing. -/
@[expose] public noncomputable def silent : Bool → Bool → PMF Unit := fun _ _ => PMF.pure ()

/-- The audit names the true world. -/
@[expose] public noncomputable def names : Bool → Bool → PMF Bool := fun η _ => PMF.pure η

/-- The action is right if it is the name of the world. -/
@[expose] public noncomputable def right : Bool → Bool → ℝ := fun η a => if a = η then 1 else 0

/-- Each step is audited. -/
public noncomputable abbrev task := likelihood (audited (PMF.pure true) silent names) right

private theorem total_zero (η : Bool) (l : List (Bool × Option (Unit × Option Bool))) : task.total η l = 0 := by
  have h : ∀ a o, task.loss a o η = 0 := by
    rintro a ⟨u, _ | x⟩
    · simp [task, likelihood, audited_none, silent]
    · by_cases hx : x = η <;> simp [task, likelihood, audited_some, silent, names, hx]
  induction l with
  | nil => simp [total]
  | cons q l ih =>
      simp only [total, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; rcases q.2 with _ | o
      · simp
      · simp [h]

/-- **Always `false` is a choice of least loss**, though each audit of the world `true` refutes it. -/
public theorem ignores : task.IsGreedy 0 fun _ => PMF.pure false := by
  intro l _ a ha
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha
  exact ⟨false, fun η' => by simp [total_zero], fun b => by cases b <;> simp [likelihood, right]⟩

/-- It is wrong at each step, if the world is `true`. -/
public theorem ignores_regret (T : ℕ) : task.regret true (fun _ => PMF.pure false) T = T := by
  have hs : (⨆ b, task.reward true b) = 1 := by
    refine le_antisymm (ciSup_le fun b => by cases b <;> simp [likelihood, right]) ?_
    exact le_ciSup_of_le (Set.finite_range _).bddAbove true (by simp [likelihood, right])
  have h1 : ∀ p : Option (Unit × Option Bool) × History (Option (Unit × Option Bool)) Bool,
      expect (PMF.pure false) (fun a => (⨆ b, task.reward true b) - task.reward true a) = 1 := fun p => by
    rw [hs, expect, tsum_eq_single false (by intro b hb; simp [hb])]
    simp [likelihood, right]
  have h2 : ∀ t, expect (task.world.run true (fun _ => PMF.pure false) t) (fun _ => (1 : ℝ)) = 1 := fun t => by
    simp only [expect, mul_one]
    rw [← ENNReal.tsum_toReal_eq fun _ => PMF.apply_ne_top _ _, PMF.tsum_coe, ENNReal.toReal_one]
  exact (Finset.sum_congr rfl fun t _ => (congrArg _ (funext h1)).trans (h2 t)).trans (by simp)

/-- **The learner that takes the most likely world** has a regret of at most `T₀ + 2` in all time. -/
public theorem heeds {T₀ : ℕ} {σ : Policy (Option (Unit × Option Bool)) Bool}
    (hσ : IsMostLikely (audited (PMF.pure true) silent names) right T₀ σ) (T : ℕ) : task.regret true σ T ≤ T₀ + 2 := by
  refine (regret_audited_le_of_mostLikely (ρ := 0) (fun η a => by unfold right; split_ifs <;> simp) le_rfl zero_lt_one
    (by simp) (fun a ha η' h => ?_) hσ T).trans (by simp)
  have h1 : a = false := by
    cases a
    · rfl
    · exact absurd (fun b => by cases b <;> simp [likelihood, right]) ha
  have h2 : η' = false := by
    cases η'
    · rfl
    · have := h true; simp [likelihood, right, h1] at this; norm_num at this
  subst h2
  simp [names, overlap, PMF.pure_apply]

/-- There is such a learner. -/
public theorem heeds_exists : ∃ σ, IsMostLikely (audited (PMF.pure true) silent names) right 0 σ :=
  (exists_isMostLikely _ _ 0 fun _ => PMF.pure false).imp fun _ h => h.1

end AISafetyAtlas.Examples.Learning.PerfectAudits

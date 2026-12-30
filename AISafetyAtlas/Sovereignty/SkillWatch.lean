module

public import AISafetyAtlas.Knowledge.LiveChecks

/-!
# Watching whether people keep their skills

People who work with an AI may lose the skill to work without it. The only direct evidence is a test **without** the AI. Such
tests arrive one at a time, their results are noisy, and whoever watches wants to step in as soon as something is wrong. A score is
between `0` and `1`. The skill at a test is the expected score, given everything before it. It may go up and down.

* `measure_false_skill_alarm_le` -- several skills are watched at once and the results are read after every test. With an
  error `α i` for the skill `i`, the probability that ever an alarm is raised about a skill that was on average at its floor
  is at most `∑ i, α i`. The skills need not be independent of one another.
* `measure_lost_skill_unnoticed_le` -- and a skill that has fallen short of its floor by enough in total is noticed.
* `exists_certified_skill_gone` -- **no record of past tests shows that the skill is still there.** Whatever rule certifies
  people from their scores, and whatever record it accepts, there is a course of events with that very record in which the next
  expected score is `0`.
* `measure_false_skill_certificate_le` -- if the skill falls by at most `d` from one test to the next, a certificate is
  possible. After `n + 1` tests the average score must exceed the floor by `d * n / 2` and the margin. So a long record is of no
  use by itself: old tests cost `d / 2` each.

What the theorems do not cover: whether the tasks of the tests are the tasks that matter, and people who try harder because
they are tested. The first two results are `Knowledge.LiveChecks` for each skill.
-/

namespace AISafetyAtlas.Sovereignty.SkillWatch

open MeasureTheory AISafetyAtlas.Knowledge.LiveChecks

variable {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
  {ℱ : ι → Filtration ℕ m0} {score : ι → ℕ → Ω → ℝ}

/-- **Watching several skills at once.** A false alarm about any of them, at any time, has probability at most `∑ i, α i`. -/
public theorem measure_false_skill_alarm_le (h : ∀ i, Scores (score i) (ℱ i)) (floor : ι → ℝ) {l α : ι → ℝ} (hl : ∀ i, 0 < l i)
    (hα : ∀ i, 0 < α i) :
    μ {ω | ∃ i, ∃ n : ℕ, Alarm (score i) (floor i) (l i) (α i) n ω ∧
      n * floor i ≤ ∑ t ∈ Finset.range n, expected (score i) (ℱ i) μ t ω} ≤ ENNReal.ofReal (∑ i, α i) := by
  rw [Set.ofPred_exists, ENNReal.ofReal_sum_of_nonneg fun i _ => (hα i).le]
  exact (measure_iUnion_fintype_le μ _).trans
    (Finset.sum_le_sum fun i _ => measure_false_alarm_le (h i) (floor i) (hl i) (hα i))

omit [Fintype ι] in
/-- **A lost skill is noticed.** Once the skill `i` has fallen short of its floor by the two margins in total, its alarm is on, except
with probability `β`. -/
public theorem measure_lost_skill_unnoticed_le (h : ∀ i, Scores (score i) (ℱ i)) (floor α : ι → ℝ) {l : ι → ℝ} {β : ℝ} (i : ι)
    (hl : 0 < l i) (hβ : 0 < β) :
    μ {ω | ∃ n : ℕ, margin (l i) (α i) n + margin (l i) β n ≤ ∑ t ∈ Finset.range n, (floor i - expected (score i) (ℱ i) μ t ω) ∧
      ¬ Alarm (score i) (floor i) (l i) (α i) n ω} ≤ ENNReal.ofReal β :=
  measure_no_alarm_le (h i) (floor i) (α i) hl hβ

omit [Fintype ι] in
/-- **With slow drift a certificate is possible.** The skill falls by at most `d` from one test to the next. Then `n + 1` tests that
are above `floor + d * n / 2` by more than the margin show that the skill is above the floor at the last of them. -/
public theorem measure_false_skill_certificate_le {X : ℕ → Ω → ℝ} {𝒢 : Filtration ℕ m0} (h : Scores X 𝒢) (floor : ℝ) {l α d : ℝ}
    (hl : 0 < l) (hα : 0 < α) (hd : ∀ n, ∀ᵐ ω ∂μ, expected X 𝒢 μ n ω ≤ expected X 𝒢 μ (n + 1) ω + d) :
    μ {ω | ∃ n : ℕ, Certificate X (floor + d * n / 2) l α (n + 1) ω ∧ expected X 𝒢 μ n ω ≤ floor} ≤ ENNReal.ofReal α :=
  measure_false_certificate_now_le h floor hl hα hd

/-- **No record shows that the skill is still there.** For every record of scores that a rule accepts, there is a course of events
with that record in which the next expected score is `0`. -/
public theorem exists_certified_skill_gone (certify : List ℝ → Prop) (record : List ℝ) (hr : ∀ x ∈ record, x ∈ Set.Icc (0 : ℝ) 1)
    (hc : certify record) :
    ∃ (X : ℕ → Unit → ℝ) (𝒢 : Filtration ℕ (⊤ : MeasurableSpace Unit)), Scores X 𝒢 ∧
      certify ((List.range record.length).map fun i => X i ()) ∧
      ∀ ω, expected X 𝒢 (Measure.dirac ()) record.length ω = 0 := by
  let X : ℕ → Unit → ℝ := fun n _ => record.getD n 0
  let 𝒢 : Filtration ℕ (⊤ : MeasurableSpace Unit) := ⟨fun _ => ⊤, fun _ _ _ => le_rfl, fun _ => le_rfl⟩
  have hX : ∀ n, X n () ∈ Set.Icc (0 : ℝ) 1 := fun n => by
    by_cases hn : n < record.length
    · have : X n () = record[n] := by simp [X, List.getElem?_eq_getElem hn]
      rw [this]; exact hr _ (List.getElem_mem hn)
    · have : X n () = 0 := by simp [X, List.getElem?_eq_none (not_lt.1 hn)]
      rw [this]; simp
  refine ⟨X, 𝒢, ⟨fun n => stronglyMeasurable_const, fun n ω => (hX n).1, fun n ω => (hX n).2⟩, ?_, fun ω => ?_⟩
  · have : (List.range record.length).map (fun i => X i ()) = record :=
      List.ext_getElem (by simp) fun n h1 h2 => by simp [X, List.getElem?_eq_getElem h2]
    rwa [this]
  · have h0 : X record.length = 0 := funext fun _ => by simp [X]
    simp [expected, h0]

end AISafetyAtlas.Sovereignty.SkillWatch

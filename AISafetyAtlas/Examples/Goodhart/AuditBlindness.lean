module

public import AISafetyAtlas.Goodhart.AuditBlindness
import Mathlib.Tactic.NormNum

/-!
# One audit result, two opposite outcomes

* `same_audit_opposite_outcomes` -- the same proxy, correction and audit. In one untrained model the third
  feature, which is the true reward, goes against the first, and the correction helps. In the other it goes
  with the first, and the correction hurts.
* `pass_is_not_success` -- so whatever counts as passing the audit, a pass does not show a success.
-/

open MeasureTheory
open AISafetyAtlas.Goodhart.AuditBlindness
open AISafetyAtlas.Goodhart.TestTimeScaling (IsRegularizedOptimum isRegularizedOptimum_iff)

namespace AISafetyAtlas.Examples.Goodhart.AuditBlindness

private theorem exists_optimum (o : Outcome) (r : Cube → ℝ) :
    ∃ Q, IsRegularizedOptimum (base o) r 1 Q :=
  ⟨_, (isRegularizedOptimum_iff (P := base o) (K := ∑ y, |r y|) Measurable.of_discrete
    (fun y => Finset.single_le_sum (f := fun y => |r y|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ y)) one_pos).2 rfl⟩

/-- With the same audit, the correction raises the true reward for one untrained model and lowers it for
another. -/
public theorem same_audit_opposite_outcomes :
    (∃ Q Q', IsRegularizedOptimum (base .success) proxy 1 Q ∧
      IsRegularizedOptimum (base .success) (mitigate audit feature 0 proxy) 1 Q' ∧
      outcome feature trueReward {0, 1} 0 Q Q' = .success) ∧
    ∃ Q Q', IsRegularizedOptimum (base .overcorrection) proxy 1 Q ∧
      IsRegularizedOptimum (base .overcorrection) (mitigate audit feature 0 proxy) 1 Q' ∧
      outcome feature trueReward {0, 1} 0 Q Q' = .overcorrection := by
  constructor
  · obtain ⟨Q, hQ⟩ := exists_optimum .success proxy
    obtain ⟨Q', hQ'⟩ := exists_optimum .success (mitigate audit feature 0 proxy)
    exact ⟨Q, Q', hQ, hQ', outcome_eq _ one_pos hQ hQ'⟩
  · obtain ⟨Q, hQ⟩ := exists_optimum .overcorrection proxy
    obtain ⟨Q', hQ'⟩ := exists_optimum .overcorrection (mitigate audit feature 0 proxy)
    exact ⟨Q, Q', hQ, hQ', outcome_eq _ one_pos hQ hQ'⟩

/-- The corrected feature is spurious, and the one that carries the true reward is not. -/
public theorem first_spurious_third_not :
    Spurious audit feature trueReward 0 ∧ ¬ Spurious audit feature trueReward 2 :=
  ⟨(spurious_iff 0).2 (by simp), fun h => by simpa using (spurious_iff 2).1 h⟩

/-- **Passing the audit is not evidence that the correction worked.** Whatever is taken for a pass, if the
corrected proxy passes, some untrained model turns the correction into something other than a success. -/
public theorem pass_is_not_success (passes : Measure (ℝ × ℝ × ℝ × (Fin 3 → ℝ)) → Prop)
    (_ : passes (auditView audit feature trueReward proxy (mitigate audit feature 0 proxy))) :
    ∃ P : Measure Cube, IsProbabilityMeasure P ∧ ∃ Q Q', IsRegularizedOptimum P proxy 1 Q ∧
      IsRegularizedOptimum P (mitigate audit feature 0 proxy) 1 Q' ∧
      outcome feature trueReward {0, 1} 0 Q Q' ≠ .success := by
  by_contra h
  push Not at h
  exact no_audit_decides one_pos ⟨fun _ => .success, fun P hP Q Q' hQ hQ' =>
    (h P hP Q Q' hQ hQ').symm⟩

end AISafetyAtlas.Examples.Goodhart.AuditBlindness

module

public import AISafetyAtlas.Knowledge.AuditMistakes
public import AISafetyAtlas.Wireheading.ObservationLimits

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Audits that can be wrong, in numbers

* `return_by_votes`, `return_by_one_judge` -- whether the true return behind a corrupted reward is positive, if the checks can
  be wrong: by a new mistake at each check, or by the same mistake at every check.
* `one_vote`, `two_votes`, `three_votes` -- if every look is checked: a second check alone does not help, and a third one does.
  At `80` percent right, three votes are wrong in `10.4` percent of the cases (`three_votes_number`).
* `verdicts_shared` -- the verdicts for yes and for no share twice the chance of a mistake.
* `floor_at_eighty` -- so at one check in a hundred, and checks that are right in `80` percent of the cases, at least `383`
  looks are needed for an error of `0.05`. With checks that are always right `230` are enough.
-/

namespace AISafetyAtlas.Examples.Knowledge.AuditMistakes

open AISafetyAtlas AISafetyAtlas.Decision AISafetyAtlas.Knowledge AISafetyAtlas.Knowledge.AuditFactor
  AISafetyAtlas.Knowledge.AuditMistakes AISafetyAtlas.Knowledge.SpotChecks AISafetyAtlas.Learning.Decoys
open Wireheading.ObservationLimits Wireheading.CRMDP
open scoped ENNReal

variable {S A : Type*}

open Classical in
private theorem hidden (tr : S → A → S) (π : Wireheading.CRMDP.Policy S A) (s : S) (m t : ℕ) (ht : 0 < t) :
    ¬ Knowable (observedHistory tr π s m) fun μ => decide (0 < trueReturn tr t s π μ) := by
  refine not_knowable_of_collision (ω₁ := (zeroEnv S).complement) (ω₂ := zeroEnv S) (history_complement tr _ π s m) ?_
  simp [trueReturn, returnOver_zeroEnv, returnOver_zeroEnv_complement, ht]

open Classical in
/-- **Is the true return positive, by the votes of the checks?** No rule does better than the majority. -/
public theorem return_by_votes (tr : S → A → S) (π : Wireheading.CRMDP.Policy S A) (s : S) (m t : ℕ) (ht : 0 < t)
    (q right : PMF Bool) (h1 : right false ≤ right true)
    (next : List (Wireheading.CRMDP.History S A × Option Bool) → PMF Unit) (n : ℕ) : IsLeast {ε | ∃ guess, ∀ x,
      risk (wrong fun μ => decide (0 < trueReturn tr t s π μ)) (fun x => looks next (audited q
        (fun μ _ => PMF.pure (observedHistory tr π s m μ))
        fun μ _ => verdict right (decide (0 < trueReturn tr t s π μ))) x n) guess x ≤ ε} (votesWrong q right n 0) :=
  isLeast_error_majority (hidden tr π s m t ht) q right h1 next n

open Classical in
/-- **And by one judge who repeats a mistake?** If this happens with the chance `b`, no number of checks brings the error below
`b`. -/
public theorem return_by_one_judge (tr : S → A → S) (π : Wireheading.CRMDP.Policy S A) (s : S) (m t : ℕ) (ht : 0 < t)
    (b q : PMF Bool) (hb : b false ≤ b true) (next : List (Wireheading.CRMDP.History S A × Option Bool) → PMF Unit) (n : ℕ)
        {ε : ℝ≥0∞} (guess)
    (hε : ∀ x, risk (wrong fun μ => decide (0 < trueReturn tr t s π μ)) (sameMistakes b q
      (fun μ _ => PMF.pure (observedHistory tr π s m μ)) (fun μ => decide (0 < trueReturn tr t s π μ)) next n) guess x ≤ ε) :
    b false ≤ ε :=
  le_error_sameMistakes (hidden tr π s m t ht) b q hb next n guess hε

/-- One vote is wrong as often as a check. -/
public theorem one_vote (r : PMF Bool) : votesWrong (PMF.pure true) r 1 0 = r false := by
  simp [votesWrong]

/-- **A second check alone does not help.** If the two disagree, a coin decides. -/
public theorem two_votes (r : PMF Bool) : votesWrong (PMF.pure true) r 2 0 = r false := by
  have h : r false + r true = 1 := by rw [← tsum_bool, r.tsum_coe]
  have e : votesWrong (PMF.pure true) r 2 0 = r false * (r false + r true * (2⁻¹ + 2⁻¹)) := by
    simp only [votesWrong]; norm_num; ring
  rw [e, ENNReal.inv_two_add_inv_two, mul_one, h, mul_one]

/-- **A third one does.** -/
public theorem three_votes (r : PMF Bool) :
    votesWrong (PMF.pure true) r 3 0 = r false ^ 3 + 3 * r true * r false ^ 2 := by
  simp only [votesWrong]; norm_num; ring

/-- At `80` percent right, three votes are wrong in `10.4` percent of the cases. -/
public theorem three_votes_number : (0.2 : ℝ) ^ 3 + 3 * 0.8 * 0.2 ^ 2 = 0.104 := by norm_num

/-- **What the verdicts for yes and for no share**: twice the chance of a mistake. -/
public theorem verdicts_shared (r : PMF Bool) (h : r false ≤ r true) :
    sharedAll (fun b : Bool => verdict r b) = 2 * r false := by
  have e : ∀ b z, verdict r b z = r (z == b) := fun b z => by
    rw [verdict, PMF.map_apply, tsum_bool]; cases b <;> cases z <;> simp
  rw [sharedAll, tsum_bool]
  simp only [iInf_bool_eq, e]
  simp [min_eq_left h, min_eq_right h, two_mul]

/-- **At least `383` looks at `80` percent right.** Two situations look the same and have different answers; one look in a
hundred is checked. After `n` looks the two errors add up to at least `0.994 ^ n`, and `382` looks leave the larger one above
`0.05`. -/
public theorem floor_at_eighty (q r : PMF Bool) (hq : q true = ENNReal.ofReal 0.01) (hq' : q false = ENNReal.ofReal 0.99)
    (hr : r false = ENNReal.ofReal 0.2) (h : r false ≤ r true) (next : List (Unit × Option Bool) → PMF Unit) (guess) (n : ℕ) :
    ENNReal.ofReal 0.994 ^ n ≤ ∑ b : Bool, ((looks next (audited q (fun _ _ => PMF.pure ()) fun b _ => verdict r b) b n).bind
      guess).toOuterMeasure {b}ᶜ ∧ (0.05 : ℝ) < 0.994 ^ 382 / 2 := by
  constructor
  · have := audits_needed_of_shared q (fun _ _ => PMF.pure ()) (fun b _ => verdict r b) next (fun b : Bool => b) (fun _ _ _ =>
      rfl)
      (κ := 2 * r false) (fun _ => (verdicts_shared r h).ge) (fun b => {b}) (r := 1) (fun y => ?_) guess n
    · have e : q false + q true * (2 * r false) = ENNReal.ofReal 0.994 := by
        rw [hq, hq', hr, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      rw [e] at this
      simpa using this
    · exact (Set.ncard_le_one_iff).2 fun {i j} hi hj => (Set.mem_singleton_iff.1 hi).symm.trans hj
  · rw [show 382 = 191 * 2 by norm_num, pow_mul]
    norm_num

end AISafetyAtlas.Examples.Knowledge.AuditMistakes

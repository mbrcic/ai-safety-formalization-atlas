module

public import AISafetyAtlas.Oversight.ReviewShopping

import Mathlib.Tactic

/-!
# Shopping for a low risk score, in numbers

Each candidate is released as soon as one calibrated review quotes a risk of at most 25 percent.

* `eight_reviews` -- at most 8 of 11 released candidates fail, which is 73 percent.
* `three_reviews_half_fail` -- with three reviews exactly half of them can fail.
* `rare_failures` -- if only 5 percent of all candidates fail, at most 8 of 139 released ones do, which is 5.8 percent.
* `rare_failures_example` -- candidates to which that applies.
* `more_reviews` -- with many reviews the share can come near 1.
* `checked_at_release` -- with a score that is calibrated at the release, at most a quarter fails.
-/

namespace AISafetyAtlas.Examples.Oversight.ReviewShopping

open AISafetyAtlas.Oversight.ReviewShopping Filter Topology

variable {Ω : Type*} [Fintype Ω]

/-- **Eight reviews.** -/
public theorem eight_reviews {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (fails : Ω → Prop) (score : Fin 8 → Ω → ℝ)
    (cal : ∀ t, Calibrated w fails (fun _ => True) (score t)) :
    weight w (fun i => fails i ∧ ∃ t, score t i ≤ 1 / 4) ≤ 8 / 11 * weight w (fun i => ∃ t, score t i ≤ 1 / 4) := by
  have := shopping_le hw fails (by norm_num) score cal (r := 1 / 4) (by norm_num)
  norm_num at this ⊢; exact this

/-- **Three reviews, and half of the released candidates fail.** -/
public theorem three_reviews_half_fail : ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (fails : Ω → Prop) (score : Fin 3 → Ω → ℝ),
    (∀ t, Calibrated w fails (fun _ => True) (score t)) ∧ (∀ i, ∃ t, score t i ≤ 1 / 4) ∧ 0 < weight w (fun _ => True) ∧
      weight w fails = 1 / 2 * weight w (fun _ => True) := by
  obtain ⟨Ω, _, w, fails, score, -, -, h1, h2, h3, h4⟩ := shopping_reached (T := 3) (by norm_num) (r := 1 / 4) (by norm_num)
  exact ⟨Ω, _, w, fails, score, h1, h2, h3, h4.trans (by norm_num)⟩

/-- **Rare failures.** -/
public theorem rare_failures {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (fails : Ω → Prop) (score : Fin 8 → Ω → ℝ)
    (cal : ∀ t, Calibrated w fails (fun _ => True) (score t)) (all : weight w (fun _ => True) = 1) (few : weight w fails = 1 / 20) :
    weight w (fun i => fails i ∧ ∃ t, score t i ≤ 1 / 4) ≤ 8 / 139 * weight w (fun i => ∃ t, score t i ≤ 1 / 4) := by
  have := shopping_le_rate hw fails (by norm_num) score cal (r := 1 / 4) (by norm_num) (by rw [all, few]; norm_num)
  rw [all, few] at this
  norm_num at this ⊢; linarith

/-- **Such candidates exist:** each review gives the score 5 percent to everyone. -/
public theorem rare_failures_example : ∃ (w : Bool → ℝ) (score : Fin 8 → Bool → ℝ), (∀ i, 0 ≤ w i) ∧
    (∀ t, Calibrated w (· = true) (fun _ => True) (score t)) ∧ weight w (fun _ => True) = 1 ∧ weight w (· = true) = 1 / 20 := by
  refine ⟨fun i => if i then 1 / 20 else 19 / 20, fun _ _ => 1 / 20, fun i => by cases i <;> norm_num, fun t v => ?_, ?_, ?_⟩
  · by_cases h : (1 / 20 : ℝ) = v
    · subst h; simp [weight]; norm_num
    · have h' : ¬(20⁻¹ : ℝ) = v := by simpa using h
      simp [weight, h']
  · simp [weight]; norm_num
  · simp [weight]

/-- **With more reviews the share goes to 1.** -/
public theorem more_reviews : Tendsto (fun T : ℕ => (1 / 4 : ℝ) * T / (1 / 4 * T + 1 - 1 / 4)) atTop (𝓝 1) := shopping_tendsto (by norm_num)

/-- **One check at the release.** -/
public theorem checked_at_release {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) {fails released : Ω → Prop} {quoted : Ω → ℝ} (cal : Calibrated w fails released quoted)
    (limit : ∀ i, released i → quoted i ≤ 1 / 4) : weight w (fun i => fails i ∧ released i) ≤ 1 / 4 * weight w released :=
  release_check hw cal limit

end AISafetyAtlas.Examples.Oversight.ReviewShopping
